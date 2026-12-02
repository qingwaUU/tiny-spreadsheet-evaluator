const fs=require('node:fs');
const V='#VALUE!', R='#REF!', N='#NUM!', NA='#N/A', D='#DIV/0!', U='#NAME?', C='#CIRC!';
const day=86400000, epoch=Date.UTC(1899,11,30);
const bands=['= <> < > <= >=','&','+ -','* /','^'].map(s=>s.split(' '));
function address(s){
 const m=/^\$?([A-Z])\$?([1-9]\d{0,2})$/.exec(s);
 return m ? 26*m[2]+m[1].charCodeAt(0)-65 : 0;
}
function parse(s){
 const ts=s.match(/"(?:[^"]|"")*"|\d+(?:\.\d+)?|\$?[A-Z_][\w.$]*|<>|<=|>=|\S/gi)??[];
 let i=0;
 const take=s=>ts[i]===s&&++i;
 function need(s){if(!take(s))throw V;}
 function atom(){
  if(take('+'))return ['pos',atom()];
  if(take('-'))return ['neg',atom()];
  if(take('(')){
   const x=expr(0);
   need(')');
   return x;
  }
  const raw=ts[i++];
  if(!raw)throw V;
  if(raw[0]==='"')return ['v',raw.slice(1,-1).replace(/""/g,'"')];
  if(/^\d/.test(raw))return ['v',+raw];
  const s=raw.toUpperCase();
  if(/^[A-Z_]/.test(s)&&take('(')){
   const call=['call',s];
   if(!take(')')){
    do call.push(expr(0));while(take(','));
    need(')');
   }
   return call;
  }
  if(s==='TRUE'||s==='FALSE')return ['v',s==='TRUE'];
  const range=take(':'), a=address(s), b=range?address(ts[i++]?.toUpperCase()):a;
  if(!a||!b)return ['err',U];
  const r=a/26|0,t=b/26|0,x=a%26,y=b%26;
  return ['box',26*Math.min(r,t)+Math.min(x,y),Math.abs(r-t)+1,Math.abs(x-y)+1,range];
 }
 function expr(level){
  if(level===bands.length){
   let x=atom();
   while(take('%'))x=['%',x];
   return x;
  }
  let x=expr(level+1);
  while(bands[level].includes(ts[i]))x=[ts[i++],x,expr(level+1)];
  return x;
 }
 const x=expr(0);
 if(i!==ts.length)throw V;
 return x;
}
function num(x){
 if(typeof x!=='string')return +x;
 x=x.trim();
 if(!/^[+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?%?$/i.test(x))throw V;
 return x.endsWith('%')?+x.slice(0,-1)/100:+x;
}
function bool(x){
 if(typeof x!=='string')return !!x;
 if(/^true$/i.test(x))return true;
 if(/^false$/i.test(x))return false;
 throw V;
}
function text(x){
 if(typeof x==='number')return String(+x.toPrecision(15));
 return typeof x==='boolean'?(x?'TRUE':'FALSE'):x??'';
}
const zero={string:'',boolean:false};
function cmp(a,b){
 a??=zero[typeof b]??0;
 b??=zero[typeof a]??0;
 if(typeof a!==typeof b)return typeof a==='number'||typeof b==='boolean'?-1:1;
 if(typeof a==='string'){a=a.toLowerCase();b=b.toLowerCase();}
 return +(a>b)-+(a<b);
}
function finite(x){if(!Number.isFinite(x))throw N;return x;}
const arity={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,
 DATE:33,YEAR:11,MONTH:11,DAY:11,SUM:0,AVERAGE:0,MIN:0,MAX:0,COUNT:0,CONCAT:0};
function* cells([,start,h,w]){
 for(let r=0;r<h;r++)for(let c=0;c<w;c++)yield start+26*r+c;
}
function book(input){
 const ast=new Map(), values=new Map();
 for(const line of input.split(/\r?\n/)){
  const tab=line.indexOf('\t');
  if(tab<0)continue;
  const id=address(line.slice(0,tab)), s=line.slice(tab+1);
  if(s[0]==='='){
   try{ast.set(id,parse(s.slice(1)));}catch{ast.set(id,['err',V]);}
  }else values.set(id,s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s);
 }
 function link(x,ids){
  if(x[0]==='box'){
   for(const id of cells(x))if(ast.has(id))ids.add(id);
  }else for(const part of x)if(Array.isArray(part))link(part,ids);
 }
 const edges=new Map();
 for(const [id,x] of ast)link(x,edges.set(id,new Set()).get(id));
 for(const id of ast.keys()){
  const seen=new Set(edges.get(id));
  for(const next of seen){
   if(next===id){values.set(id,[C]);break;}
   for(const edge of edges.get(next))seen.add(edge);
  }
 }
 function read(id){
  if(!values.has(id)&&ast.has(id)){
   try{values.set(id,ev(ast.get(id)));}catch(e){values.set(id,[e]);}
  }
  const v=values.get(id)??null;
  if(Array.isArray(v))throw v[0];
  return v;
 }
 function ev([op,a,b,...tail]){
  switch(op){
   case 'v':return a;
   case 'err':throw a;
   case 'box':if(tail[1])throw V;return read(a);
   case 'call':return call(a,b?[b,...tail]:[]);
  }
  const x=ev(a);
  if(!b)return op==='pos'?x:op==='neg'?-num(x):num(x)/100;
  if(op==='&')return text(x)+text(ev(b));
  const k=bands[0].indexOf(op);
  if(k>=0){
   const c=cmp(x,ev(b));
   return [c===0,c!==0,c<0,c>0,c<=0,c>=0][k];
  }
  const l=num(x),r=num(ev(b));
  if(op==='/'&&!r)throw D;
  if(op==='^'&&!l&&r<=0)throw r?D:N;
  return finite(op==='+'?l+r:op==='-'?l-r:op==='*'?l*r:op==='/'?l/r:l**r);
 }
 function call(fn,args){
  if(!Object.hasOwn(arity,fn))throw U;
  const rule=arity[fn], len=args.length;
  if(rule&&(len<(rule/10|0)||len>rule%10))throw V;
  const arg=i=>ev(args[i]), int=i=>Math.trunc(num(arg(i)));
  switch(fn){
   case 'IF':return bool(arg(0))?arg(1):args[2]?arg(2):false;
   case 'LEN':return text(arg(0)).length;
   case 'LEFT':case 'RIGHT':{
    const s=text(arg(0)), n=args[1]?int(1):1;
    if(n<0)throw V;
    return fn==='LEFT'?s.slice(0,n):s.slice(Math.max(0,s.length-n));
   }
   case 'DATE':case 'YEAR':case 'MONTH':case 'DAY':{
    let serial;
    if(fn==='DATE'){
     const y=int(0),m=int(1),d=int(2);
     if(y<1900||y>9999)throw N;
     serial=(Date.UTC(y,m-1,d)-epoch)/day;
    }else serial=Math.floor(num(arg(0)));
    if(!(serial>=61&&serial<=2958465))throw N;
    if(fn==='DATE')return serial;
    return +new Date(epoch+serial*day).toISOString().slice(0,10).split('-')[
     ['YEAR','MONTH','DAY'].indexOf(fn)];
   }
   case 'INDEX':case 'MATCH':case 'VLOOKUP':{
    const index=fn==='INDEX', match=fn==='MATCH';
    const key=index?null:arg(0);
    if(!index&&key===null)throw NA;
    const [kind,start,h,w]=args[+!index];
    if(kind!=='box')throw V;
    if(index){
     let r=int(1),c=args[2]?int(2):1;
     if(!args[2]&&h===1&&w>1)[r,c]=[1,r];
     if(r<1||c<1)throw V;
     if(!(r<=h&&c<=w))throw R;
     return read(start+26*(r-1)+c-1);
    }
    const col=match?1:int(2), mode=args[match?2:3]?
     (match?Math.sign(int(2)):+bool(arg(3))):1;
    if(col<1||col>w)throw col<1?V:R;
    if(match&&h>1&&w>1)throw NA;
    const stride=match&&h===1?1:26;
    let best=-1;
    for(let i=0;i<(stride===1?w:h);i++){
     let x;
     try{x=read(start+i*stride);}catch{continue;}
     if(x===null||typeof x!==typeof key)continue;
     const c=cmp(x,key);
     if(mode===0&&c)continue;
     if(c*mode>0)break;
     best=i;
     if(!mode)break;
    }
    if(best<0)throw NA;
    return match?best+1:read(start+26*best+col-1);
   }
  }
  let s='',result=0,n=0;
  const combine=fn==='MIN'?Math.min:fn==='MAX'?Math.max:null;
  for(const x of args){
   const box=x[0]==='box';
   for(const id of box?cells(x):[0]){
    try{
     const v=box?read(id):ev(x);
     if(fn==='CONCAT')s+=text(v);
     else if(typeof v==='number'||!box&&(fn!=='COUNT'||v!==null)){
      const z=num(v);
      result=combine?(n?combine(result,z):z):result+z;
      n++;
     }
    }catch(e){if(fn!=='COUNT')throw e;}
   }
  }
  switch(fn){
   case 'CONCAT':return s;
   case 'COUNT':return n;
   case 'AVERAGE':if(!n)throw D;return finite(result)/n;
   default:return combine?result:finite(result);
  }
 }
 return [...ast.keys()].map(id=>{
  let s;
  try{
   const x=read(id);
   s=typeof x==='string'?JSON.stringify(x):typeof x==='boolean'?text(x):x??0;
  }catch(e){s=e;}
  return String.fromCharCode(65+id%26)+(id/26|0)+'\t'+s+'\n';
 }).join('');
}
const {MAKEFUN_INPUT_DIR:input='/input',MAKEFUN_OUTPUT_DIR:output='/output'}=process.env;
for(const id of fs.readdirSync(input)){
 const dir=output+'/'+id;
 fs.mkdirSync(dir,{recursive:true});
 fs.writeFileSync(dir+'/values.txt',book(fs.readFileSync(input+'/'+id+'/workbook.txt','utf8')));
}
