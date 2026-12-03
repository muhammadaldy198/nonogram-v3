import{readFileSync as R,readdirSync as D,mkdirSync as M,writeFileSync as Wf}from'fs';
const IN=process.env.MAKEFUN_INPUT_DIR||'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const{log,exp,max,min,abs}=Math;
// bp ranks cells, exact lines judge them
function auto(cl){const m=cl.length,base=[0];
for(let b=0;b<m;b++)base.push(base[b]+cl[b]+1);
const S=base[m]+1,E=new Int16Array(S).fill(-1),F=new Int16Array(S).fill(-1);
for(let b=0;b<m;b++){E[base[b]]=base[b];F[base[b]]=base[b]+1;
for(let r=1;r<cl[b];r++)F[base[b]+r]=base[b]+r+1;
E[base[b]+cl[b]]=base[b+1]}
E[base[m]]=base[m];
return{S,E,F,ends:m?[base[m],base[m-1]+cl[m-1]]:[0]}}
function solve(W,H,rw,co){
const N=W*H,ls=[],pp=new Int32Array(N*2);
for(let y=0;y<H;y++)ls.push({c:Int32Array.from({length:W},(_,x)=>y*W+x),a:auto(rw[y])});
for(let x=0;x<W;x++)ls.push({c:Int32Array.from({length:H},(_,y)=>y*W+x),a:auto(co[x])});
ls.forEach((L,li)=>{L.msg=new Float64Array(L.c.length);
L.c.forEach(p=>pp[p*2+(li<H?0:1)]=li)});
const fl=rw.flat().reduce((a,b)=>a+b,0);
const bel=new Float64Array(N).fill(log(fl/(N-fl)));
const A=new Float64Array(72*96),B=new Float64Array(72*96),U=new Float64Array(72);
function bp(rd){for(let r=0;r<rd;r++){
const sn=Float64Array.from(bel);
for(const L of ls){
const n=L.c.length,{S,E,F,ends}=L.a;
for(let i=0;i<n;i++)U[i]=sn[L.c[i]]-L.msg[i];
A.fill(0,0,(n+1)*S);B.fill(0,0,(n+1)*S);A[0]=1;
for(let i=0;i<n;i++){const w1=1/(1+exp(-U[i])),w0=1-w1;let sum=0;
for(let s=0;s<S;s++){const fv=A[i*S+s];if(!fv)continue;
if(E[s]>=0)A[(i+1)*S+E[s]]+=fv*w0;
if(F[s]>=0)A[(i+1)*S+F[s]]+=fv*w1}
for(let s=0;s<S;s++)sum+=A[(i+1)*S+s];
if(sum>0)for(let s=0;s<S;s++)A[(i+1)*S+s]/=sum}
for(const e of ends)B[n*S+e]=1;
for(let i=n-1;i>=0;i--){const w1=1/(1+exp(-U[i])),w0=1-w1;let sum=0;
for(let s=0;s<S;s++)
B[i*S+s]=(E[s]>=0?w0*B[(i+1)*S+E[s]]:0)+(F[s]>=0?w1*B[(i+1)*S+F[s]]:0),sum+=B[i*S+s];
if(sum>0)for(let s=0;s<S;s++)B[i*S+s]/=sum}
for(let i=0;i<n;i++){let p0=0,p1=0;
for(let s=0;s<S;s++){const fv=A[i*S+s];if(!fv)continue;
if(E[s]>=0)p0+=fv*B[(i+1)*S+E[s]];
if(F[s]>=0)p1+=fv*B[(i+1)*S+F[s]]}
let v=max(-4,min(4,log((p1+1e-12)/(p0+1e-12))));
const d=(v-L.msg[i])*0.5;L.msg[i]+=d;bel[L.c[i]]+=d}}}}
const P=new Uint8Array(72*96),Q=new Uint8Array(72*96);
function prop(g,qu){
const inq=new Uint8Array(ls.length),q=[];
for(const li of qu)if(!inq[li]){inq[li]=1;q.push(li)}
while(q.length){const li=q.pop();inq[li]=0;
const L=ls[li],n=L.c.length,{S,E,F,ends}=L.a;
P.fill(0,0,(n+1)*S);Q.fill(0,0,(n+1)*S);P[0]=1;
for(let i=0;i<n;i++){const v=g[L.c[i]];
for(let s=0;s<S;s++)if(P[i*S+s]){
if(v!==1&&E[s]>=0)P[(i+1)*S+E[s]]=1;
if(v!==0&&F[s]>=0)P[(i+1)*S+F[s]]=1}}
for(const e of ends)Q[n*S+e]=1;
for(let i=n-1;i>=0;i--){const v=g[L.c[i]];
for(let s=0;s<S;s++)
if((v!==1&&E[s]>=0&&Q[(i+1)*S+E[s]])||(v!==0&&F[s]>=0&&Q[(i+1)*S+F[s]]))Q[i*S+s]=1}
if(!Q[0])return false;
for(let i=0;i<n;i++){const p=L.c[i];if(g[p]>=0)continue;
let canE=0,canF=0;
for(let s=0;s<S;s++)if(P[i*S+s]&&Q[i*S+s]){
if(E[s]>=0&&Q[(i+1)*S+E[s]])canE=1;
if(F[s]>=0&&Q[(i+1)*S+F[s]])canF=1}
if(!canE&&!canF)return false;
if(canE^canF){g[p]=canF?1:0;
const o=pp[p*2+(li<H?1:0)];
if(!inq[o]){inq[o]=1;q.push(o)}}}}
return true}
let nd=0;
function dfs(g){if(++nd>8000)return null;
let best=-1,bs=-1;
for(let p=0;p<N;p++)if(g[p]<0){
const a=abs(bel[p]);if(a>bs){bs=a;best=p}}
if(best<0)return g;
const first=bel[best]>0?1:0;
for(const v of[first,1-first]){
const h=Int8Array.from(g);h[best]=v;
if(prop(h,[pp[best*2],pp[best*2+1]])){
const r=dfs(h);if(r)return r;
if(nd>8000)return null}}
return null}
const g0=new Int8Array(N).fill(-1);
if(!prop(g0,ls.map((_,i)=>i)))return null;
const un=g0.reduce((s,v)=>s+(v<0),0);
if(un>60)bp(40);
let r=dfs(Int8Array.from(g0));
if(!r&&un>60){bp(50);nd=0;r=dfs(Int8Array.from(g0))}
if(r)return r;
const g=Int8Array.from(bel,v=>v>0?1:0);
for(let p=0;p<N;p++)if(g0[p]>=0)g[p]=g0[p];
return g}
for(const id of D(IN).sort()){
const t=R(IN+'/'+id+'/puzzle.txt','utf8').trim().split('\n');
const[W,H]=t[0].split(' ').map(Number);
const cl=s=>s.trim().split(/\s+/).map(Number).filter(x=>x);
const g=solve(W,H,t.slice(1,1+H).map(cl),t.slice(1+H,1+H+W).map(cl));
let out='';
for(let y=0;y<H;y++){for(let x=0;x<W;x++)out+=g&&g[y*W+x]===1?'#':'.';out+='\n'}
M(OUT+'/'+id,{recursive:true});
Wf(OUT+'/'+id+'/solution.txt',out)}
