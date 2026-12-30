(function(){
"use strict";
const $=id=>document.getElementById(id), T=window.THREE;
const loadTxt=t=>{const e=$("loadtxt");if(e)e.textContent=t;}, loadBar=p=>{const e=$("loadbar");if(e)e.style.width=p+"%";};
if(!T){loadTxt("No se pudo cargar Three.js. Revisa tu conexión a Internet y recarga la página.");return;}
const clamp=(n,a,b)=>n<a?a:n>b?b:n, lerp=(a,b,t)=>a+(b-a)*t, wrap=a=>Math.atan2(Math.sin(a),Math.cos(a));
const smooth=t=>{t=clamp(t,0,1);return t*t*(3-2*t);};
const rng=seed=>()=>{seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};
const lin=h=>{const c=new T.Color(h);return[c.r,c.g,c.b];};
const store={get(k,d){try{const v=localStorage.getItem(k);return v?JSON.parse(v):d;}catch(e){return d;}},set(k,v){try{localStorage.setItem(k,JSON.stringify(v));return true;}catch(e){return false;}},del(k){try{localStorage.removeItem(k);}catch(e){}}};
// Cuaterniones [x,y,z,w]
const qAx=(x,y,z,a)=>{const s=Math.sin(a/2);return[x*s,y*s,z*s,Math.cos(a/2)];};
const qMul=(a,b)=>[a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]];
const qUp=(x,y,z)=>{const l=Math.hypot(x,y,z)||1;x/=l;y/=l;z/=l;const r=y+1;if(r<1e-6)return[1,0,0,0];const q=[z,0,-x,r],n=Math.hypot(q[0],q[1],q[2],q[3]);return[q[0]/n,q[1]/n,q[2]/n,q[3]/n];};
const qRot=(q,x,y,z,o)=>{const qx=q[0],qy=q[1],qz=q[2],qw=q[3];const tx=2*(qy*z-qz*y),ty=2*(qz*x-qx*z),tz=2*(qx*y-qy*x);o[0]=x+qw*tx+(qy*tz-qz*ty);o[1]=y+qw*ty+(qz*tx-qx*tz);o[2]=z+qw*tz+(qx*ty-qy*tx);return o;};
function setInst(m,i,px,py,pz,q,sx,sy,sz){const te=m.instanceMatrix.array,o=i*16,x=q[0],y=q[1],z=q[2],w=q[3];
 const x2=x+x,y2=y+y,z2=z+z,xx=x*x2,xy=x*y2,xz=x*z2,yy=y*y2,yz=y*z2,zz=z*z2,wx=w*x2,wy=w*y2,wz=w*z2;
 te[o]=(1-(yy+zz))*sx;te[o+1]=(xy+wz)*sx;te[o+2]=(xz-wy)*sx;te[o+3]=0;te[o+4]=(xy-wz)*sy;te[o+5]=(1-(xx+zz))*sy;te[o+6]=(yz+wx)*sy;te[o+7]=0;
 te[o+8]=(xz+wy)*sz;te[o+9]=(yz-wx)*sz;te[o+10]=(1-(xx+yy))*sz;te[o+11]=0;te[o+12]=px;te[o+13]=py;te[o+14]=pz;te[o+15]=1;}
const Q0=[0,0,0,1];
function setCol(m,i,c){const a=m.instanceColor.array;a[i*3]=c[0];a[i*3+1]=c[1];a[i*3+2]=c[2];}
function mkInst(g,mat,cap,color){const m=new T.InstancedMesh(g,mat,cap);m.frustumCulled=false;m.count=0;
 if(color)m.instanceColor=new T.InstancedBufferAttribute(new Float32Array(cap*3).fill(1),3);return m;}
function touch(m){m.instanceMatrix.needsUpdate=true;if(m.instanceColor)m.instanceColor.needsUpdate=true;}

// ---------- Kit de geometría (todo con arrays, sin depender de Matrix4) ----------
const cyl=(a,b,h,s=8)=>new T.CylinderGeometry(a,b,h,s,1), cone=(r,h,s=8)=>new T.ConeGeometry(r,h,s,1), ico=(r,d=1)=>new T.IcosahedronGeometry(r,d), bx=(w,h,d)=>new T.BoxGeometry(w,h,d);
function raw(g){const P=g.attributes.position.array,N=g.attributes.normal.array,U=g.attributes.uv?g.attributes.uv.array:null,I=g.index?g.index.array:null;
 const n=I?I.length:P.length/3,p=new Float32Array(n*3),nn=new Float32Array(n*3),u=new Float32Array(n*2);
 for(let k=0;k<n;k++){const i=I?I[k]:k;p[k*3]=P[i*3];p[k*3+1]=P[i*3+1];p[k*3+2]=P[i*3+2];nn[k*3]=N[i*3];nn[k*3+1]=N[i*3+1];nn[k*3+2]=N[i*3+2];if(U){u[k*2]=U[i*2];u[k*2+1]=U[i*2+1];}}
 return{p,n:nn,u};}
// part(geo, pos, color, scale, rot, uvMode)
const pt=(g,p,c,s,r)=>({g,p:p||[0,0,0],c:c===undefined?0xffffff:c,s:s||[1,1,1],r:r||[0,0,0]});
function merge(parts){const raws=parts.map(o=>raw(o.g));let tot=0;raws.forEach(r=>tot+=r.p.length/3);
 const pos=new Float32Array(tot*3),nor=new Float32Array(tot*3),uv=new Float32Array(tot*2),col=new Float32Array(tot*3);let off=0;
 parts.forEach((o,pi)=>{const r=raws[pi],cnt=r.p.length/3,[px,py,pz]=o.p,[rx,ry,rz]=o.r,[sx,sy,sz]=o.s,cc=lin(o.c);
  const a=Math.cos(rx),b=Math.sin(rx),c=Math.cos(ry),d=Math.sin(ry),e=Math.cos(rz),f=Math.sin(rz),ae=a*e,af=a*f,be=b*e,bf=b*f;
  const m11=c*e,m12=-c*f,m13=d,m21=af+be*d,m22=ae-bf*d,m23=-b*c,m31=bf-ae*d,m32=be+af*d,m33=a*c;
  for(let k=0;k<cnt;k++){const X=r.p[k*3]*sx,Y=r.p[k*3+1]*sy,Z=r.p[k*3+2]*sz,j=(off+k)*3;
   pos[j]=m11*X+m12*Y+m13*Z+px;pos[j+1]=m21*X+m22*Y+m23*Z+py;pos[j+2]=m31*X+m32*Y+m33*Z+pz;
   const nx=r.n[k*3]/sx,ny=r.n[k*3+1]/sy,nz=r.n[k*3+2]/sz;let ox=m11*nx+m12*ny+m13*nz,oy=m21*nx+m22*ny+m23*nz,oz=m31*nx+m32*ny+m33*nz;const l=Math.hypot(ox,oy,oz)||1;
   nor[j]=ox/l;nor[j+1]=oy/l;nor[j+2]=oz/l;col[j]=cc[0];col[j+1]=cc[1];col[j+2]=cc[2];uv[(off+k)*2]=r.u[k*2];uv[(off+k)*2+1]=r.u[k*2+1];}
  off+=cnt;o.g.dispose&&o.g.dispose();});
 const g=new T.BufferGeometry();g.setAttribute("position",new T.BufferAttribute(pos,3));g.setAttribute("normal",new T.BufferAttribute(nor,3));
 g.setAttribute("uv",new T.BufferAttribute(uv,2));g.setAttribute("color",new T.BufferAttribute(col,3));g.userData.shared=true;return g;}
const matV=(r=.85,m=0)=>new T.MeshStandardMaterial({vertexColors:true,roughness:r,metalness:m});
const matC=(c,r=.8,m=0)=>new T.MeshStandardMaterial({color:c,roughness:r,metalness:m});
function canvasTex(w,h,draw,srgb=true){const c=document.createElement("canvas");c.width=w;c.height=h;draw(c.getContext("2d"),c);const t=new T.CanvasTexture(c);if(srgb)t.colorSpace=T.SRGBColorSpace;return t;}

// ---------- Zonas ----------
const LEN=480,NZ=8,EDGE=.2,PEAK=66;
const ZONES=[
{name:"Ciudad Alta",ground:0x74777d,verge:.1,sky:0x4f9fe0,hor:0xcfe6f0,fog:0xbcd8e6,fogD:.0085,sun:0xfff1d0,sunI:2.3,hs:0xdcefff,hg:0x6b6b72,hi:1.9,night:0,amp:.12,lake:0,crater:0,neon:0xffd36a,tn:5,trees:{oak:3,bush:2},gn:0,fn:0,build:["tower","setback","slim","shop"],bn:7,surf:"asphalt"},
{name:"Puerto Industrial",ground:0x77705f,verge:.3,sky:0x7f9db3,hor:0xdac9a4,fog:0xcbbf9f,fogD:.011,sun:0xffe0b0,sunI:2,hs:0xe8e0c8,hg:0x5d584d,hi:1.8,night:.1,amp:.2,lake:0,crater:0,neon:0xff8a3d,tn:6,trees:{rock:3,bush:2},gn:0,fn:0,build:["warehouse","factory"],bn:6,surf:"asphalt"},
{name:"Pradera",ground:0x6fa04f,verge:.5,sky:0x6a6db0,hor:0xf6b46a,fog:0xe8b98a,fogD:.0085,sun:0xff9f55,sunI:2.4,hs:0xffd9b0,hg:0x607a48,hi:1.7,night:.15,amp:1,lake:0,crater:0,neon:0xff9b54,tn:22,trees:{oak:6,bush:6,rock:1},gn:150,fn:55,build:["windmill","barn"],bn:1,surf:"grass"},
{name:"Bosque",ground:0x3f6a3b,verge:.45,sky:0x0e1a38,hor:0x2b4a63,fog:0x30475a,fogD:.014,sun:0x9db8ff,sunI:.9,hs:0x5870a0,hg:0x1d3322,hi:1.1,night:.75,amp:.9,lake:0,crater:0,neon:0x7fd0ff,tn:55,trees:{pine:30,oak:10,bush:8,rock:2},gn:100,fn:8,build:[],bn:0,surf:"grass"},
{name:"Zona Rural",ground:0x9a8a5e,verge:.7,sky:0xaab4b8,hor:0xd7d6cc,fog:0xcfd0c5,fogD:.022,sun:0xfff0d6,sunI:1.4,hs:0xeeeeee,hg:0x6d6a55,hi:1.6,night:0,amp:.8,lake:0,crater:0,neon:0xe0b060,tn:14,trees:{oak:5,dead:3,bush:5,rock:1},gn:110,fn:15,build:["barn","windmill"],bn:2,surf:"dirt"},
{name:"Costa Acuática",ground:0xd9c48f,verge:.3,sky:0x3f93d8,hor:0xbfe7f5,fog:0xa5d4ea,fogD:.01,sun:0xe8f4ff,sunI:2.2,hs:0xcfe9ff,hg:0x8f8a6a,hi:1.9,night:0,amp:.5,lake:1,crater:0,neon:0x40e0ff,tn:16,trees:{palm:11,bush:3,rock:2},gn:40,fn:20,build:[],bn:0,surf:"dirt"},
{name:"Zona Lunar",ground:0x8b8f98,verge:.1,sky:0x03040c,hor:0x161a2c,fog:0x10131f,fogD:.007,sun:0xc9d6ee,sunI:1.8,hs:0x7d8fb6,hg:0x2e3240,hi:.9,night:1,amp:.9,lake:0,crater:1,neon:0xb0c8ff,tn:26,trees:{crystal:8,rock:18},gn:0,fn:0,build:[],bn:0,surf:"dirt"},
{name:"Zona Galáctica",ground:0x2a1b4d,verge:.1,sky:0x080319,hor:0x3b1366,fog:0x1d0c3a,fogD:.011,sun:0xb28aff,sunI:1.2,hs:0x8f6bff,hg:0x1a2f55,hi:1.2,night:1,amp:1.3,lake:0,crater:0,neon:0xff3df2,tn:30,trees:{glow:20,crystal:6,rock:3,platform:3},gn:0,fn:0,build:[],bn:0,surf:"dirt"}];
function blend(d){if(d<=0)return{a:0,b:0,wa:1};if(d>=LEN*NZ)return{a:NZ-1,b:NZ-1,wa:1};const k=Math.floor(d/LEN),f=d/LEN-k;
 if(f<EDGE&&k>0)return{a:k,b:k-1,wa:smooth(.5+f/(2*EDGE))};if(f>1-EDGE&&k<NZ-1)return{a:k,b:k+1,wa:1-smooth((f-1+EDGE)/(2*EDGE))};return{a:k,b:k,wa:1};}
const zIdx=d=>clamp(Math.floor(d/LEN),0,NZ-1);

// ---------- Relieve ----------
const hash2=(i,j,k)=>{const n=Math.sin(i*127.1+j*311.7+k*74.7)*43758.5453;return n-Math.floor(n);};
function craterDip(x,z){const CS=120,ci=Math.floor(x/CS),cj=Math.floor(z/CS);let s=0;
 for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){const a=ci+i,b=cj+j,px=(a+.2+.6*hash2(a,b,1))*CS,pz=(b+.2+.6*hash2(a,b,2))*CS,R=20+22*hash2(a,b,3),dp=5+6*hash2(a,b,4),r=Math.hypot(x-px,z-pz)/R;
  if(r<1)s+=dp*(1-r*r);else if(r<1.6)s-=dp*.28*Math.exp(-(((r-1.05)/.22)**2));}return s;}
function relief(x,z){const zb=blend(-z),A=ZONES[zb.a],B=ZONES[zb.b],wb=1-zb.wa,d=Math.max(0,-z),ax=Math.abs(x);
 let h=PEAK*(.5+.5*Math.cos(2*Math.PI*d/LEN));
 const noise=11*Math.sin(x*.022)*Math.cos(z*.017)+5*Math.sin(z*.032+x*.014)+2*Math.cos(x*.081-z*.041);
 h+=smooth((ax-7)/46)*(A.amp*zb.wa+B.amp*wb)*noise;
 const lake=A.lake*zb.wa+B.lake*wb;if(lake>.001)h+=(-6+1.2*Math.sin(x*.05+z*.03)-h)*lake*smooth((ax-14)/66);
 const cr=A.crater*zb.wa+B.crater*wb;if(cr>.001)h-=cr*craterDip(x,z)*smooth((ax-14)/10);return h;}
function surfaceAt(x,z){const ax=Math.abs(x),zb=blend(-z),zn=ZONES[zb.wa>=.5?zb.a:zb.b];if(ax<6)return"asphalt";if(ax<12)return zn.surf==="asphalt"?"asphalt":"dirt";return zn.surf;}
const GRID=4;
function sample(x,z){const ix=Math.floor(x/GRID),iz=Math.floor(z/GRID),ax=ix*GRID,az=iz*GRID,u=(x-ax)/GRID,v=(z-az)/GRID;
 const a=relief(ax,az),b=relief(ax+GRID,az),c=relief(ax,az+GRID),d=relief(ax+GRID,az+GRID);
 return u+v<=1?{h:a+(b-a)*u+(c-a)*v,nx:(b-a)/GRID,nz:(c-a)/GRID}:{h:d+(c-d)*(1-u)+(b-d)*(1-v),nx:(d-c)/GRID,nz:(d-b)/GRID};}
function nextTarget(z){const k=Math.min(NZ,Math.floor(-z/LEN)+1);return{x:0,z:-k*LEN,name:ZONES[Math.min(k,NZ-1)].name};}
// ---------- Vegetación y edificios (instanciados por chunk) ----------
const Veg=(function(){
 let SP=null,buildMat=null;
 const bb=(w,h,d,plain)=>{const g=bx(w,h,d),uv=g.attributes.uv.array,cu=Math.max(1,Math.round(w/3)),cd=Math.max(1,Math.round(d/3)),cv=Math.max(1,Math.round(h/3.2));
  for(let i=0;i<uv.length/2;i++){const f=i>>2;if(plain||f===2||f===3){uv[i*2]=.01;uv[i*2+1]=.01;}else{uv[i*2]*=(f<2?cd:cu)/8;uv[i*2+1]*=cv/8;}}return g;};
 function winTex(){let seed=7;const rn=()=>(seed=(seed*16807)%2147483647)/2147483647;
  const a=canvasTex(512,512,c=>{c.fillStyle="#fff";c.fillRect(0,0,512,512);for(let i=0;i<8;i++)for(let j=0;j<8;j++){c.fillStyle="#4d5a6b";c.fillRect(i*64+15,j*64+11,34,42);c.fillStyle="#d8d8d8";c.fillRect(i*64+8,j*64+56,48,4);}});
  const b=canvasTex(512,512,c=>{c.fillStyle="#000";c.fillRect(0,0,512,512);for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(rn()<.45){c.fillStyle=rn()<.8?"#ffd98a":"#9fe8ff";c.fillRect(i*64+17,j*64+13,30,38);}});
  for(const t of[a,b])t.wrapS=t.wrapT=T.RepeatWrapping;return[a,b];}
 function rockGeo(){const g=new T.IcosahedronGeometry(1,2),p=g.attributes.position.array,col=new Float32Array(p.length);
  for(let i=0;i<p.length;i+=3){const x=p[i],y=p[i+1],z=p[i+2],f=1+.25*Math.sin(x*3.1+y*1.7)*Math.cos(z*2.9-x*1.3)+.12*Math.sin(x*7.3)*Math.sin(z*6.1+y*4);
   p[i]=x*f;p[i+1]=Math.max(y*f,-.45);p[i+2]=z*f;const gr=.5+.8*(f-1);col[i]=gr;col[i+1]=gr*.97;col[i+2]=gr*.93;}
  g.setAttribute("color",new T.BufferAttribute(col,3));g.computeVertexNormals();g.userData.shared=true;return g;}
 function init(){if(SP)return;const[wm,we]=winTex();
  buildMat=new T.MeshStandardMaterial({vertexColors:true,map:wm,emissiveMap:we,emissive:0xffffff,emissiveIntensity:.1,roughness:.8,metalness:.05});
  const mV=matV(.88),mCr=matV(.2,.3),mGl=new T.MeshBasicMaterial({vertexColors:true});
  const gt=canvasTex(128,128,c=>{for(let i=0;i<16;i++){const x=8+i*7.4,l=Math.sin(i*12.9)*18,t=120+(i*53)%135;c.fillStyle=`rgb(${t},${t},${t})`;c.beginPath();c.moveTo(x-4,128);c.lineTo(x+l,128-60-(i*37)%55);c.lineTo(x+4,128);c.fill();}});
  const ft=canvasTex(128,128,c=>{c.strokeStyle="#aaa";c.lineWidth=4;c.beginPath();c.moveTo(64,128);c.lineTo(64,60);c.stroke();c.fillStyle="#fff";for(let k=0;k<6;k++){c.beginPath();c.arc(64+Math.cos(k*1.047)*15,46+Math.sin(k*1.047)*15,11,0,7);c.fill();}c.fillStyle="#ffe9a0";c.beginPath();c.arc(64,46,9,0,7);c.fill();});
  const mGr=new T.MeshStandardMaterial({map:gt,alphaTest:.5,side:T.DoubleSide,roughness:1}),mFl=new T.MeshStandardMaterial({map:ft,alphaTest:.5,side:T.DoubleSide,roughness:1});
  const planes=(w,h,n)=>merge(Array.from({length:n},(_,i)=>pt(new T.PlaneGeometry(w,h),[0,h/2,0],0xffffff,[1,1,1],[0,i*Math.PI/n,0])));
  const palm=[];for(let i=0;i<6;i++)palm.push(pt(cyl(.2-.012*i,.22-.012*i,1,6),[.05*i*i,.5+i*.98,0],i%2?0x8a6a45:0x7b5c3a,[1,1,1],[0,0,-.05*i]));
  for(let k=0;k<8;k++){const a=k*Math.PI/4;palm.push(pt(cone(.5,3.4,4),[1.25+Math.cos(a)*1.4,5.95,-Math.sin(a)*1.4],k%2?0x2f8f3a:0x3aa046,[1,1,.35],[0,a,-1.25]));}
  for(let k=0;k<3;k++)palm.push(pt(ico(.22,0),[1.2+k*.16,5.7,k*.15-.15],0x4a3320));
  const B={
   tower:[pt(bb(14.4,8,14.4,1),[0,-4,0],0x777a80),pt(bb(14,34,14),[0,17,0],0xb7bcc4),pt(bb(14.6,.5,14.6,1),[0,11,0],0x9aa0a9),pt(bb(15,.8,15,1),[0,34.4,0],0x8d939c),pt(bb(4,2.4,4,1),[2,35.8,2],0x70757e),pt(cyl(.08,.12,7,5),[-3,38.5,-3],0xcfd3d8)],
   setback:[pt(bb(20.4,8,20.4,1),[0,-4,0],0x8a7a63),pt(bb(20,16,20),[0,8,0],0xc9b79c),pt(bb(20.8,.6,20.8,1),[0,16.3,0],0x8a7a63),pt(bb(13,22,13),[0,27.3,0],0xd8c8ac),pt(bb(13.8,.8,13.8,1),[0,38.7,0],0x8a7a63),pt(cone(.5,9,6),[0,43.5,0],0xdadada)],
   slim:[pt(bb(9.4,8,9.4,1),[0,-4,0],0x2f4a5c),pt(bb(9,52,9),[0,26,0],0x6fa6c4),pt(bb(10,1,10,1),[0,52.5,0],0x2f4a5c),pt(bb(6,3,6,1),[0,54.5,0],0x3c5a70),pt(cyl(.08,.14,9,5),[0,61,0],0xd0d4d8)],
   shop:[pt(bb(18.4,8,14.4,1),[0,-4,0],0x7b4a35),pt(bb(18,9,14),[0,4.5,0],0xd9a46a),pt(bb(18.4,.3,3,1),[0,3.6,7.8],0xc2433d,[1,1,1],[.35,0,0]),pt(bb(2.2,3,.2,1),[0,1.5,7.05],0x3a2a22),pt(bb(18.6,.5,14.6,1),[0,9.2,0],0x7b4a35),pt(bb(5,1.4,.3,1),[-5,5.6,7.2],0xffcf4a)],
   warehouse:[pt(bb(26.4,8,16.4,1),[0,-4,0],0x777c80),pt(bb(26,9,16),[0,4.5,0],0x9aa0a3),pt(bb(13.4,.4,17,1),[-6.5,10.3,0],0x5b6770,[1,1,1],[0,0,.2]),pt(bb(13.4,.4,17,1),[6.5,10.3,0],0x5b6770,[1,1,1],[0,0,-.2]),pt(bb(6,6,.3,1),[0,3,8.1],0x596b78)],
   factory:[pt(bb(18.4,8,14.4,1),[0,-4,0],0x6e4a3b),pt(bb(18,10,14),[0,5,0],0xa7745e),pt(cyl(.9,1.3,22,8),[-6,21,-3],0xb4b4b4),pt(cyl(1.02,1.02,1.4,8),[-6,29,-3],0xc0392b),pt(cyl(.8,1.1,18,8),[-3,19,-3],0xb4b4b4),pt(cyl(2.5,2.5,6,12),[11,3,4],0x8f9aa3)],
   barn:[pt(bb(10.4,8,14.4,1),[0,-4,0],0x7a2a25),pt(bb(10,6,14,1),[0,3,0],0xa83a32),pt(bb(7,2.4,13.6,1),[0,7.2,0],0xa83a32),pt(bb(5.9,.35,14.8,1),[-2.5,7.4,0],0x4a4a4a,[1,1,1],[0,0,.5]),pt(bb(5.9,.35,14.8,1),[2.5,7.4,0],0x4a4a4a,[1,1,1],[0,0,-.5]),pt(bb(4,4.5,.3,1),[0,2.3,7.1],0xf0e6d0)],
   windmill:[pt(cyl(1.6,2.6,13,10),[0,6.5,0],0xe8e0d0),pt(cone(2,2.2,10),[0,14.1,0],0x7a3b2b),pt(ico(.5,0),[0,12.8,2.1],0x444444),...[0,1,2,3].map(k=>pt(bb(1,9,.15,1),[-4.8*Math.sin(k*Math.PI/2),12.8+4.8*Math.cos(k*Math.PI/2),2.4],0xf2ead8,[1,1,1],[0,0,k*Math.PI/2]))]};
  const legs=(x,zs,h,c,rt=.04,rb=.032)=>[-1,1].flatMap(sx=>zs.map(z=>pt(cyl(rt,rb,h,5),[sx*x,h/2,z],c)));
  SP={
   pine:{g:merge([pt(cyl(.28,.45,3.4),[0,1.7,0],0x5a3d28),pt(cone(2.3,3.4),[0,4.2,0],0x1f5a35),pt(cone(1.85,3),[0,5.9,0],0x256b3d),pt(cone(1.35,2.6),[0,7.4,0],0x2c7a45),pt(cone(.8,1.6),[0,8.8,0],0x358a50)]),m:mV,s:[.8,1.5]},
   oak:{g:merge([pt(cyl(.4,.6,3.4),[0,1.7,0],0x6b4a30),pt(cyl(.12,.2,1.8),[.7,3.6,0],0x6b4a30,[1,1,1],[0,0,-.7]),pt(cyl(.12,.2,1.8),[-.7,3.6,0],0x6b4a30,[1,1,1],[0,0,.7]),pt(ico(2.1),[0,5,0],0x3f8a3a,[1,.78,1]),pt(ico(1.7),[1.5,4.6,.4],0x4a9a42,[1,.75,1]),pt(ico(1.6),[-1.4,4.7,-.5],0x387a35,[1,.75,1]),pt(ico(1.5),[.2,6.1,.2],0x58a84c,[1,.75,1]),pt(ico(1.3),[-.3,4.4,1.6],0x448f3c,[1,.75,1])]),m:mV,s:[.8,1.4]},
   palm:{g:merge(palm),m:mV,s:[.85,1.3]},
   bush:{g:merge([pt(ico(.7),[0,.5,0],0x3f7f3a,[1.1,.8,1.1]),pt(ico(.55),[.6,.4,.2],0x4e9246,[1,.8,1]),pt(ico(.5),[-.5,.4,-.3],0x356d33,[1,.8,1])]),m:mV,s:[.7,1.6]},
   dead:{g:merge([pt(cyl(.15,.4,5.2),[0,2.6,0],0x6f6458),pt(cyl(.05,.12,2),[.7,3.6,0],0x7b6f61,[1,1,1],[0,0,-.9]),pt(cyl(.05,.12,2),[-.7,4.2,0],0x7b6f61,[1,1,1],[0,0,.9]),pt(cyl(.05,.12,2),[0,4.6,.7],0x7b6f61,[1,1,1],[.9,0,0])]),m:mV,s:[.8,1.3]},
   crystal:{g:merge([pt(cone(.45,3.4,5),[0,1.6,0],0xa9d8ff),pt(cone(.35,2.4,5),[.6,1,.2],0xc9b8ff,[1,1,1],[0,0,-.4]),pt(cone(.3,2,5),[-.5,.9,.3],0x9ff0e4,[1,1,1],[0,0,.45]),pt(cone(.28,1.6,5),[.1,.7,-.6],0xffd0f0,[1,1,1],[.5,0,0])]),m:mCr,s:[.7,2.2]},
   glow:{g:merge([pt(cyl(.05,.12,3.2,5),[0,1.6,0],0xaaaaaa),pt(ico(.5),[0,3.4,0]),pt(ico(.22,0),[.5,2.4,.1]),pt(ico(.18,0),[-.4,1.8,.3])]),m:mGl,s:[.7,1.8]},
   rock:{g:rockGeo(),m:mV,s:[.8,3.2]},
   platform:{g:merge([pt(cyl(7,6,1.2,10),[0,0,0],0x39345c),pt(cyl(7.2,7.2,.25,10),[0,.65,0],0x7a5cff),pt(cone(5.5,6,8),[0,-3.6,0],0x2a2552,[1,1,1],[Math.PI,0,0]),pt(cone(.5,2.4,5),[4,1.8,0],0x40f0ff),pt(cone(.5,2.4,5),[-4,1.8,1],0xff40e0)]),m:mV,s:[.8,1.5]},
   grass:{g:planes(1.1,.9,3),m:mGr,s:[.6,1.4]},flower:{g:planes(.5,.7,2),m:mFl,s:[.6,1.2]}};
  for(const k in B)SP[k]={g:merge(B[k]),m:buildMat,s:[.9,1.15],building:true};}
 const pick=(w,r)=>{let t=0;for(const k in w)t+=w[k];if(!t)return null;let u=r*t;for(const k in w){u-=w[k];if(u<=0)return k;}return null;};
 const FL=[0xff5d8f,0xffd23f,0xffffff,0xb06bff,0xff8a3d],hsl=(h,s,l)=>{const c=new T.Color().setHSL(h,s,l);return[c.r,c.g,c.b];};
 const tint=(k,r,r2)=>k==="grass"?hsl(.22+.08*r,.5,.38+.2*r2):k==="flower"?lin(FL[Math.floor(r*FL.length)%FL.length]):k==="glow"?hsl([.5,.85,.3][Math.floor(r*3)%3]+.04*r2,1,.55):hsl(.08*r,.12,.78+.3*r2);
 function populate(group,cx,cz,o){init();const SIZE=o.size,ox=cx*SIZE,oz=cz*SIZE,rnd=rng((cx*73856093)^(cz*19349663)),bk=Object.create(null);
  const zoneAt=z=>{const b=blend(-z);return ZONES[rnd()<b.wa?b.a:b.b];};
  const add=(k,x,z,y0)=>{const sp=SP[k],s=sp.s[0]+(sp.s[1]-sp.s[0])*rnd();let y;
   if(sp.building)y=Math.min(sample(x,z).h,sample(x-8,z-8).h,sample(x+8,z-8).h,sample(x-8,z+8).h,sample(x+8,z+8).h)-.3;else y=sample(x,z).h+(y0||0);
   (bk[k]||(bk[k]=[])).push({x,y,z,s,r:rnd()*6.283,a:rnd(),b:rnd()});};
  for(let i=0;i<60;i++){const x=ox+rnd()*SIZE,z=oz+rnd()*SIZE,zn=zoneAt(z),u=rnd(),v=rnd();if(Math.abs(x)<13||u>zn.tn/60*o.density)continue;const k=pick(zn.trees,v);if(k)add(k,x,z,k==="platform"?16+rnd()*20:0);}
  for(let i=0;i<200;i++){const x=ox+rnd()*SIZE,z=oz+rnd()*SIZE,zn=zoneAt(z);if(Math.abs(x)>=13&&rnd()<zn.gn/200*o.density)add("grass",x,z);}
  for(let i=0;i<80;i++){const x=ox+rnd()*SIZE,z=oz+rnd()*SIZE,zn=zoneAt(z);if(Math.abs(x)>=13&&rnd()<zn.fn/80*o.density)add("flower",x,z);}
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){const x=ox+16+32*i+(rnd()-.5)*16,z=oz+16+32*j+(rnd()-.5)*16,zn=zoneAt(z),u=rnd(),v=rnd();
   if(!zn.build.length||Math.abs(x)<30||u>zn.bn/9*Math.min(1,o.density+.3))continue;add(zn.build[Math.floor(v*zn.build.length)],x,z);}
  for(const k in bk){const it=bk[k],sp=SP[k],im=mkInst(sp.g,sp.m,it.length,true);
   it.forEach((a,i)=>{let sx=a.s,sy=a.s,sz=a.s;if(k==="rock"){sx=a.s*(.8+.5*a.a);sy=a.s*(.6+.5*a.b);sz=sx;}
    setInst(im,i,a.x-ox,a.y,a.z-oz,qAx(0,1,0,a.r),sx,sy,sz);setCol(im,i,tint(k,a.a,a.b));});
   im.count=it.length;touch(im);group.add(im);}}
 return{populate,setNight:n=>{if(buildMat)buildMat.emissiveIntensity=.1+n;}};})();

// ---------- Mundo: chunks, agua ----------
const WATER_Y=-1,WZ0=-2920,WZ1=-2360;
function makeWorld(scene,radius,density){
 const chunks=new Map(),SIZE=96,CELLS=24;
 const terrainMat=new T.MeshStandardMaterial({vertexColors:true,roughness:.97}),paintMat=matC(0xffd57f,.8);
 const roadC=new T.Color(0x4c515c),earth=new T.Color(0xa38865),gC=ZONES.map(z=>new T.Color(z.ground)),vC=ZONES.map(z=>new T.Color(z.ground).lerp(earth,z.verge));
 const gateG=new T.TorusGeometry(5.2,.22,8,36);gateG.userData.shared=true;const gateM=ZONES.map(z=>new T.MeshBasicMaterial({color:z.neon}));
 const tint=new T.Color();
 const wm=new T.ShaderMaterial({transparent:true,depthWrite:false,uniforms:{uTime:{value:0},uSky:{value:new T.Color(0x9fd0f0)},uDeep:{value:new T.Color(0x0b4a6e)},uFog:{value:new T.Color(0xa5d4ea)},uFogD:{value:.01},uSun:{value:new T.Vector3(-25,30,12).normalize()},uSunCol:{value:new T.Color(0xffffff)},uZmin:{value:WZ0},uZmax:{value:WZ1}},
  vertexShader:"varying vec3 vW;void main(){vec4 w=modelMatrix*vec4(position,1.);vW=w.xyz;gl_Position=projectionMatrix*viewMatrix*w;}",
  fragmentShader:`uniform float uTime,uFogD,uZmin,uZmax;uniform vec3 uSky,uDeep,uFog,uSun,uSunCol;varying vec3 vW;
   float hh(vec2 p){return sin(p.x*.8+uTime*1.3)+sin(p.y*1.1-uTime*1.7)+sin((p.x+p.y)*.5+uTime*.9)+.5*sin(p.x*2.3-p.y*1.9+uTime*2.1);}
   void main(){if(vW.z<uZmin||vW.z>uZmax)discard;vec2 p=vW.xz;float e=.2;float hx=hh(p+vec2(e,0.))-hh(p),hz=hh(p+vec2(0.,e))-hh(p);
    vec3 n=normalize(vec3(-hx*.5,1.,-hz*.5));vec3 v=normalize(cameraPosition-vW);float fr=pow(1.-max(dot(n,v),0.),3.);
    vec3 col=mix(uDeep,uSky,fr*.8+.12);vec3 r=reflect(-v,n);col+=uSunCol*pow(max(dot(r,uSun),0.),90.)*1.4;
    col+=vec3(smoothstep(2.6,3.4,hh(p*1.7+uTime*.3)))*.22;float dist=length(cameraPosition-vW);col=mix(col,uFog,1.-exp(-uFogD*uFogD*dist*dist));
    gl_FragColor=vec4(col,.78+fr*.2);
    #include <tonemapping_fragment>
    #include <colorspace_fragment>
   }`});
 const water=new T.Mesh(new T.PlaneGeometry(1400,1400),wm);water.rotation.x=-Math.PI/2;water.position.y=WATER_Y;water.frustumCulled=false;water.renderOrder=2;scene.add(water);
 let lx=1e9,lz=1e9;
 function build(cx,cz){const group=new T.Group(),ox=cx*SIZE,oz=cz*SIZE,n=(CELLS+1)*(CELLS+1);
  const pos=new Float32Array(n*3),col=new Float32Array(n*3),nor=new Float32Array(n*3),ind=[];let k=0;
  for(let j=0;j<=CELLS;j++)for(let i=0;i<=CELLS;i++,k++){const x=ox+i*GRID,z=oz+j*GRID;pos[k*3]=x-ox;pos[k*3+1]=relief(x,z);pos[k*3+2]=z-oz;
   const dx=(relief(x+GRID,z)-relief(x-GRID,z))/(2*GRID),dz=(relief(x,z+GRID)-relief(x,z-GRID))/(2*GRID),l=Math.hypot(dx,1,dz);nor[k*3]=-dx/l;nor[k*3+1]=1/l;nor[k*3+2]=-dz/l;
   const zb=blend(-z),wb=1-zb.wa,ax=Math.abs(x);
   if(ax<=4)tint.copy(roadC);else if(ax<=12)tint.copy(vC[zb.a]).lerp(vC[zb.b],wb);else tint.copy(gC[zb.a]).lerp(gC[zb.b],wb);
   tint.multiplyScalar(.95+.05*Math.sin(x*13.13+z*7.3)+.05*Math.sin(x*.03)*Math.sin(z*.027));col[k*3]=tint.r;col[k*3+1]=tint.g;col[k*3+2]=tint.b;
   if(i<CELLS&&j<CELLS){const a=j*(CELLS+1)+i,b=a+1,c=a+CELLS+1,d=c+1;ind.push(a,c,b,b,c,d);}}
  const geo=new T.BufferGeometry();geo.setAttribute("position",new T.BufferAttribute(pos,3));geo.setAttribute("normal",new T.BufferAttribute(nor,3));geo.setAttribute("color",new T.BufferAttribute(col,3));geo.setIndex(ind);
  group.add(new T.Mesh(geo,terrainMat));
  if(cx===0||cx===-1){const l=cx===-1?-.09:0,r=cx===-1?0:.09,pp=[];
   for(let z=oz;z<oz+SIZE;z+=8){const v=(x,q)=>[x-ox,sample(x,q).h+.022,q-oz],a=v(l,z),b=v(r,z),c=v(l,z+3),d=v(r,z+3);pp.push(...a,...c,...b,...b,...c,...d);}
   const lg=new T.BufferGeometry();lg.setAttribute("position",new T.Float32BufferAttribute(pp,3));lg.computeVertexNormals();group.add(new T.Mesh(lg,paintMat));}
  if(cx===0)for(let q=1;q<NZ;q++){const gz=-q*LEN;if(gz>=oz&&gz<oz+SIZE){const ring=new T.Mesh(gateG,gateM[q]);ring.position.set(-ox,sample(0,gz).h+5.3,gz-oz);group.add(ring);}}
  group.position.set(ox,0,oz);Veg.populate(group,cx,cz,{size:SIZE,density});scene.add(group);return group;}
 function update(x,z,time){water.position.x=Math.round(x/50)*50;water.position.z=Math.round(z/50)*50;water.visible=z>WZ0-400&&z<WZ1+400;wm.uniforms.uTime.value=time||0;
  const cx=Math.floor(x/SIZE),cz=Math.floor(z/SIZE);if(cx===lx&&cz===lz)return;lx=cx;lz=cz;
  for(const[id,ch]of chunks){const[ix,iz]=id.split(",").map(Number);if(Math.abs(ix-cx)<=radius&&Math.abs(iz-cz)<=radius)continue;scene.remove(ch);
   ch.traverse(o=>{if(o.isInstancedMesh)o.dispose();else if(o.geometry&&!o.geometry.userData.shared)o.geometry.dispose();});chunks.delete(id);}
  for(let dz=-radius;dz<=radius;dz++)for(let dx=-radius;dx<=radius;dx++){const id=(cx+dx)+","+(cz+dz);if(!chunks.has(id))chunks.set(id,build(cx+dx,cz+dz));}}
 return{update,water,get count(){return chunks.size;}};}

// ---------- Cielo y atmósfera ----------
function makeSky(scene,camera,low){
 const dome=new T.Mesh(new T.SphereGeometry(150,24,12),new T.ShaderMaterial({side:T.BackSide,depthWrite:false,fog:false,uniforms:{uTop:{value:new T.Color()},uHor:{value:new T.Color()}},
  vertexShader:"varying vec3 vP;void main(){vP=position;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}",
  fragmentShader:"uniform vec3 uTop,uHor;varying vec3 vP;void main(){float y=normalize(vP).y;gl_FragColor=vec4(mix(uHor,uTop,pow(clamp(y,0.,1.),.55)),1.);\n#include <colorspace_fragment>\n}"}));
 dome.renderOrder=-10;scene.add(dome);
 const sp=[];for(let i=0;i<450;i++){const a=Math.random()*6.283,y=Math.random()*.95+.05,r=Math.sqrt(1-y*y)*140;sp.push(Math.cos(a)*r,y*140,Math.sin(a)*r);}
 const sg=new T.BufferGeometry();sg.setAttribute("position",new T.Float32BufferAttribute(sp,3));
 const stars=new T.Points(sg,new T.PointsMaterial({color:0xffffff,size:2,sizeAttenuation:false,transparent:true,opacity:0,fog:false,depthWrite:false}));scene.add(stars);
 const cloudTex=canvasTex(128,128,c=>{for(let i=0;i<7;i++){const g=c.createRadialGradient(30+i*11,70-(i%3)*8,2,30+i*11,70-(i%3)*8,36);g.addColorStop(0,"rgba(255,255,255,.7)");g.addColorStop(1,"rgba(255,255,255,0)");c.fillStyle=g;c.fillRect(0,0,128,128);}});
 const clouds=new T.Group(),cm=[];for(let i=0;i<(low?6:12);i++){const m=new T.SpriteMaterial({map:cloudTex,transparent:true,depthWrite:false,fog:false,opacity:.8}),s=new T.Sprite(m),a=i*2.4;s.position.set(Math.cos(a)*110,25+(i%4)*8,Math.sin(a)*110);s.scale.set(55,30,1);clouds.add(s);cm.push(m);}scene.add(clouds);
 const halo=canvasTex(128,128,c=>{const g=c.createRadialGradient(64,64,2,64,64,62);g.addColorStop(0,"rgba(255,255,255,1)");g.addColorStop(.25,"rgba(255,255,255,.8)");g.addColorStop(1,"rgba(255,255,255,0)");c.fillStyle=g;c.fillRect(0,0,128,128);});
 const sun=new T.Sprite(new T.SpriteMaterial({map:halo,transparent:true,depthWrite:false,fog:false}));sun.scale.set(42,42,1);scene.add(sun);
 const sd=[-25,30,12],sl=Math.hypot(...sd),sdir=sd.map(v=>v/sl),A=new T.Color(),B=new T.Color();
 const mix=(a,b,k,o,w)=>o.set(a[k]).lerp(B.set(b[k]),w);
 function update(d,cam,ex,time){const zb=blend(d),za=ZONES[zb.a],zc=ZONES[zb.b],w=1-zb.wa,num=k=>za[k]*zb.wa+zc[k]*w;
  mix(za,zc,"sky",dome.material.uniforms.uTop.value,w);mix(za,zc,"hor",dome.material.uniforms.uHor.value,w);
  mix(za,zc,"fog",ex.scene.fog.color,w);ex.scene.fog.density=num("fogD")*(ex.low?1.3:1);
  mix(za,zc,"hs",ex.hemi.color,w);mix(za,zc,"hg",ex.hemi.groundColor,w);ex.hemi.intensity=num("hi");mix(za,zc,"sun",ex.sun.color,w);ex.sun.intensity=num("sunI");
  const night=num("night");stars.material.opacity=night;cm.forEach(m=>{m.opacity=.85*(1-.75*night);});sun.material.color.copy(ex.sun.color);
  const p=cam.position;dome.position.copy(p);stars.position.copy(p);clouds.position.copy(p);sun.position.set(p.x+sdir[0]*135,p.y+sdir[1]*135,p.z+sdir[2]*135);clouds.rotation.y=time*.004;
  Veg.setNight(night);
  if(ex.water){const u=ex.water.material.uniforms;mix(za,zc,"hor",u.uSky.value,w);mix(za,zc,"fog",u.uFog.value,w);u.uFogD.value=ex.scene.fog.density;u.uSunCol.value.copy(ex.sun.color);}
  return night;}
 return{update};}
// ---------- Tabla y skater (personaje articulado con IK) ----------
const DECK_HEIGHT=.083;
function makeBoard(parent){
 const g=new T.Group();g.position.y=DECK_HEIGHT;parent.add(g);
 const HL=.41,HW=.1,FL=.29,N=28,sh=new T.Shape(),w=z=>{const a=Math.abs(z);return a<=FL?HW:HW*Math.sqrt(Math.max(0,1-((a-FL)/(HL-FL))**2));};
 const zs=[];for(let i=0;i<=N;i++)zs.push(-HL+.004+(2*HL-.008)*i/N);
 zs.forEach((z,i)=>{if(i===0)sh.moveTo(-w(z),z);else sh.lineTo(-w(z),z);});for(let i=N;i>=0;i--)sh.lineTo(w(zs[i]),zs[i]);sh.closePath();
 const dg=new T.ExtrudeGeometry(sh,{depth:.014,bevelEnabled:false,steps:1,curveSegments:1});
 const P=dg.attributes.position.array;
 for(let i=0;i<P.length;i+=3){const X=P[i],Y=P[i+1],Zt=P[i+2],nz=-Y,k=Math.pow(Math.max(0,Math.abs(nz)-.27)/.14,2)*.045;P[i]=X;P[i+1]=Zt+k-.007;P[i+2]=nz;}
 dg.computeVertexNormals();
 const col=new Float32Array(P.length);dg.setAttribute("color",new T.BufferAttribute(col,3));
 function paint(hex){const N2=dg.attributes.normal.array,c=lin(hex),wood=lin(0xd9b58a),tip=lin(0xf4f1e8),logo=lin(0xffd54a);
  for(let i=0;i<P.length;i+=3){const ny=N2[i+1],x=P[i],z=P[i+2],a=Math.abs(z);let r;
   if(ny>.5){const v=.05+.012*Math.sin(x*180+z*140);r=[v,v,v+.004];}
   else if(ny<-.5){r=c;if(a>.33)r=tip;else if(a>.18&&a<.215)r=tip;else if(Math.hypot(x*2.4,z)<.07)r=logo;}
   else r=wood;col[i]=r[0];col[i+1]=r[1];col[i+2]=r[2];}dg.attributes.color.needsUpdate=true;}
 paint(0xe88739);
 const deck=new T.Mesh(dg,matV(.6));g.add(deck);
 const hw=[];for(const z of[-.24,.24]){hw.push(pt(bx(.05,.008,.08),[0,-.011,z],0x9aa4ad),pt(bx(.17,.014,.026),[0,-.03,z],0xb8c0c8),pt(cyl(.007,.007,.2,6),[0,-.04,z],0x6b747c,[1,1,1],[0,0,Math.PI/2]),pt(cyl(.012,.016,.03,8),[0,-.022,z],0x39414a));
  for(const sx of[-1,1]){hw.push(pt(cyl(.038,.038,.034,14),[sx*.1,-.045,z],0xf4ddad,[1,1,1],[0,0,Math.PI/2]),pt(cyl(.021,.021,.038,10),[sx*.1,-.045,z],0xc9503a,[1,1,1],[0,0,Math.PI/2]));}}
 const hard=new T.Mesh(merge(hw),matV(.45,.3));g.add(hard);
 return{group:g,deck,setDeck:paint};}

function makeRig(parent,outfit){
 const grp=new T.Group();parent.add(grp);
 const M={jacket:matC(outfit.jacket,.6),jeans:matC(outfit.jeans,.85),shoes:matC(outfit.shoes,.7),skin:matC(outfit.skin,.7),helmet:matC(outfit.helmet,.45),
  jacketVC:matV(.6),sole:matC(0xf2eadb,.9),dark:matC(0x20242c,.5)};
 M.jacketVC.color=M.jacket.color;
 const headMat=matV(.7);headMat.color=M.skin.color;
 const add=(geo,mat,o=grp)=>{const m=new T.Mesh(geo,mat);o.add(m);return m;};
 const sph=(r,w=10,h=8)=>new T.SphereGeometry(r,w,h);
 const seg=(mat,ra,rb)=>add(new T.CylinderGeometry(rb,ra,1,10,1),mat);
 const ball=(mat,r)=>add(sph(r,12,9),mat);
 const legs=[0,1].map(()=>({th:seg(M.jeans,.088,.072),sn:seg(M.jeans,.07,.052),kn:ball(M.jeans,.074),up:null,so:null,sg:new T.Group(),hip:[0,0,0],kp:[0,0,0],ft:[0,0,0],tg:[0,0,0]}));
 for(const L of legs){grp.add(L.sg);const u=add(sph(1,12,8),M.shoes,L.sg);u.scale.set(.16,.075,.085);const so=add(bx(.34,.03,.14),M.sole,L.sg);so.position.set(.02,-.065,0);
  const toe=add(sph(1,8,6),M.dark,L.sg);toe.scale.set(.04,.05,.07);toe.position.set(.145,-.02,0);}
 const arms=[-1,1].map(side=>({side,up:seg(M.jacket,.062,.05),fo:seg(M.jacket,.05,.04),el:ball(M.jacket,.052),hd:ball(M.skin,.045),sh:[0,0,0],ep:[0,0,0],hp:[0,0,0],tg:[0,0,0]}));
 const prof=[[0,-.04],[.15,-.02],[.17,.08],[.15,.2],[.17,.34],[.2,.46],[.17,.54],[.08,.58],[0,.59]].map(a=>new T.Vector2(a[0],a[1]));
 const lg=new T.LatheGeometry(prof,16);const lp=lg.attributes.position.array;for(let i=0;i<lp.length;i+=3){lp[i]*=.62;lp[i+2]*=1.12;}lg.computeVertexNormals();
 const torso=new T.Group();grp.add(torso);
 add(merge([pt(lg,[0,0,0],0xffffff),pt(new T.TorusGeometry(.085,.028,8,14),[0,.57,0],0xffffff,[1,1,1],[Math.PI/2,0,0]),pt(new T.TorusGeometry(.2,.012,6,18),[0,.33,0],0x20242c,[.62,1,1.12],[Math.PI/2,0,0]),pt(new T.TorusGeometry(.16,.012,6,18),[0,.06,0],0x20242c,[.62,1,1.12],[Math.PI/2,0,0])]),M.jacketVC,torso);
 const pel=add(sph(1,12,8),M.jeans,torso);pel.scale.set(.12,.1,.17);
 const neck=seg(M.skin,.05,.045);
 const head=new T.Group();grp.add(head);
 add(merge([pt(sph(.12,16,12),[0,0,0],0xffffff,[1,1.08,.95]),pt(sph(.085,12,8),[.035,-.07,0],0xffffff),pt(sph(.02,8,6),[.12,-.01,0],0xffffff),pt(sph(.028,8,6),[-.01,-.01,.12],0xffffff),pt(sph(.028,8,6),[-.01,-.01,-.12],0xffffff),
  pt(sph(.015,8,6),[.105,.03,.045],0x050505),pt(sph(.015,8,6),[.105,.03,-.045],0x050505),pt(bx(.012,.01,.04),[.112,.058,.045],0x2b1b12),pt(bx(.012,.01,.04),[.112,.058,-.045],0x2b1b12),
  pt(bx(.012,.008,.05),[.1,-.06,0],0xc9807a),pt(sph(.13,12,8),[-.035,-.01,0],0x2b1b12)]),headMat,head);
 add(merge([pt(new T.SphereGeometry(.14,16,8,0,Math.PI*2,0,Math.PI/2),[-.01,.025,0],0xffffff),pt(bx(.13,.016,.17),[.13,.035,0],0xffffff)]),M.helmet,head);
 const st={air:0,land:0,push:0,fall:0,phase:0,wg:true,turn:0,grab:0};
 const UPQ=[0,0,0,1],H=[0,0,0],q1=[0,0,0,1],tmp=[0,0,0],pole=[1,0,0],ft=[0,0,0];
 function place(m,A,B){const dx=B[0]-A[0],dy=B[1]-A[1],dz=B[2]-A[2],l=Math.max(1e-4,Math.hypot(dx,dy,dz)),q=qUp(dx,dy,dz);
  m.position.set((A[0]+B[0])/2,(A[1]+B[1])/2,(A[2]+B[2])/2);m.quaternion.set(q[0],q[1],q[2],q[3]);m.scale.set(1,l,1);}
 function ik(A,B,l1,l2,po,out,end){let dx=B[0]-A[0],dy=B[1]-A[1],dz=B[2]-A[2],L0=Math.hypot(dx,dy,dz)||1e-4;const L=clamp(L0,Math.abs(l1-l2)+.01,l1+l2-.002);dx/=L0;dy/=L0;dz/=L0;
  end[0]=A[0]+dx*L;end[1]=A[1]+dy*L;end[2]=A[2]+dz*L;const a=(l1*l1-l2*l2+L*L)/(2*L),h=Math.sqrt(Math.max(0,l1*l1-a*a)),dp=po[0]*dx+po[1]*dy+po[2]*dz;
  let px=po[0]-dx*dp,py=po[1]-dy*dp,pz=po[2]-dz*dp,pl=Math.hypot(px,py,pz);if(pl<1e-6){px=1;py=0;pz=0;pl=1;}px/=pl;py/=pl;pz/=pl;
  out[0]=A[0]+dx*a+px*h;out[1]=A[1]+dy*a+py*h;out[2]=A[2]+dz*a+pz*h;}
 function animate(s,inp,dt,time){dt=clamp(dt,0,.05);const k=1-Math.exp(-10*dt),speed=Math.hypot(s.vx,s.vz);
  st.air+=((s.grounded?0:1)-st.air)*k;if(!st.wg&&s.grounded)st.land=.5;st.wg=s.grounded;st.land=Math.max(0,st.land-dt*2.5);
  const pushing=inp.push>.3&&s.grounded&&!s.fall&&speed<9?1:0;st.push+=(pushing-st.push)*k;if(pushing)st.phase=(st.phase+dt*1.2)%1;
  st.fall+=((s.fall>0?1:0)-st.fall)*k;st.turn+=((inp.turn||0)-st.turn)*k;
  const gid=s.trick&&s.trick.id>=4?s.trick.id-3:0;st.grab+=((gid?1:0)-st.grab)*k;
  const crouch=clamp(.22+Math.min(.3,speed*.02)+st.air*.35+st.land+st.fall*.5+st.push*.4+st.grab*.2,0,1);
  const hipY=.93+(.72-.93)*crouch-.06*st.push,lean=crouch*.45+Math.min(.15,speed*.01)+st.fall*.3;
  H[0]=.02-lean*.05;H[1]=hipY;H[2]=0;
  const qa=qAx(0,1,0,.25+st.turn*.3),qb=qAx(0,0,1,-lean),q=qMul(qa,qb);q1[0]=q[0];q1[1]=q[1];q1[2]=q[2];q1[3]=q[3];
  torso.position.set(H[0],H[1],H[2]);torso.quaternion.set(q[0],q[1],q[2],q[3]);
  legs.forEach((L,i)=>{const rear=i===1,z=rear?.24:-.24;L.hip[0]=H[0];L.hip[1]=H[1]-.02;L.hip[2]=z*.37;
   L.tg[0]=.02;L.tg[1]=.2+st.grab*.2+st.air*.04;L.tg[2]=z;
   if(rear&&st.push>.01){const u=st.phase;if(u<.4){ft[0]=.05;ft[1]=.1;ft[2]=.3+u/.4*.28;}else if(u<.8){const v=(u-.4)/.4;ft[0]=.05;ft[1]=.1+.3*Math.sin(Math.PI*v);ft[2]=.58+(.24-.58)*v;}else{ft[0]=L.tg[0];ft[1]=L.tg[1];ft[2]=L.tg[2];}
    for(let j=0;j<3;j++)L.tg[j]+=(ft[j]-L.tg[j])*st.push;}
   pole[0]=1;pole[1]=.05;pole[2]=0;ik(L.hip,L.tg,.42,.42,pole,L.kp,L.ft);place(L.th,L.hip,L.kp);place(L.sn,L.kp,L.ft);
   L.kn.position.set(L.kp[0],L.kp[1],L.kp[2]);L.sg.position.set(L.ft[0]+.03,L.ft[1]-.01,L.ft[2]);});
  const flail=st.fall,spread=st.air*.5+flail;
  arms.forEach(a=>{const side=a.side,sw=Math.sin(time*9+side)*flail;qRot(q1,0,.5,.2*side,tmp);a.sh[0]=tmp[0]+H[0];a.sh[1]=tmp[1]+H[1];a.sh[2]=tmp[2]+H[2];
   let lx=.16-st.air*.08,ly=.22+spread*.3+sw*.3,lz=.36+spread*.26;
   if(side<0&&st.push>.01){lx+=.16*st.push;lz-=.1*st.push;}if(side>0&&st.push>.01){lx-=.1*st.push;ly-=.1*st.push;}
   qRot(q1,lx,ly,lz*side,tmp);a.tg[0]=tmp[0]+H[0];a.tg[1]=tmp[1]+H[1];a.tg[2]=tmp[2]+H[2];
   if(st.grab>.01&&side>0){const gx=.09,gy=.11,gz=gid===2?-.36:.04;a.tg[0]+=(gx-a.tg[0])*st.grab;a.tg[1]+=(gy-a.tg[1])*st.grab;a.tg[2]+=(gz-a.tg[2])*st.grab;}
   qRot(q1,-.35,-.6,.5*side,pole);ik(a.sh,a.tg,.32,.3,pole,a.ep,a.hp);place(a.up,a.sh,a.ep);place(a.fo,a.ep,a.hp);a.el.position.set(a.ep[0],a.ep[1],a.ep[2]);a.hd.position.set(a.hp[0],a.hp[1],a.hp[2]);});
  const nA=[0,0,0],nB=[0,0,0];qRot(q1,.015,.54,0,tmp);nA[0]=tmp[0]+H[0];nA[1]=tmp[1]+H[1];nA[2]=tmp[2]+H[2];qRot(q1,.03,.67,0,tmp);nB[0]=tmp[0]+H[0];nB[1]=tmp[1]+H[1];nB[2]=tmp[2]+H[2];
  place(neck,nA,nB);head.position.set(nB[0]+.01,nB[1]+.1,nB[2]);head.rotation.set(0,Math.PI/2*.9-st.turn*.25,-lean*.4+st.fall*.3*Math.sin(time*7));}
 function setOutfit(o){M.jacket.color.setHex(o.jacket);M.jeans.color.setHex(o.jeans);M.shoes.color.setHex(o.shoes);M.skin.color.setHex(o.skin);M.helmet.color.setHex(o.helmet);}
 return{animate,group:grp,mats:M,setOutfit};}

// ---------- Física ----------
const TRICKS=[{name:"Kickflip",duration:.52,points:120},{name:"Heelflip",duration:.58,points:150},{name:"Shove-it",duration:.43,points:90},{name:"360 Spin",duration:.6,points:180},{name:"Grab",duration:.7,points:130},{name:"Nose Grab",duration:.7,points:160}];
const SURF={asphalt:{roll:.31,grip:13,push:7.3},dirt:{roll:.83,grip:7,push:5.2},grass:{roll:1.75,grip:5,push:4.5}};
const mods={accel:1,roll:1,grip:1,turn:1,top:1,drag:1};
const Phys={
 create(){return{x:0,y:sample(0,0).h,z:0,vx:0,vy:0,vz:0,yaw:0,grounded:true,drifting:false,lastGround:0,jumpBuffer:0,trickBuffer:null,trick:null,fall:0,score:0,pending:0,driftTime:0,surface:"asphalt",maxSpeed:0,pets:0,npcWins:0};},
 reset(s){const{score,maxSpeed,pets,npcWins}=s;Object.assign(s,Phys.create(),{score,maxSpeed,pets,npcWins});},
 step(s,inp,dt,notify){
  s.jumpBuffer=inp.jump?.14:Math.max(0,s.jumpBuffer-dt);
  if(Number.isInteger(inp.trick)&&TRICKS[inp.trick])s.trickBuffer={id:inp.trick,left:.18};else if(s.trickBuffer&&(s.trickBuffer.left-=dt)<=0)s.trickBuffer=null;
  if(s.fall>0){s.fall=Math.max(0,s.fall-dt);s.jumpBuffer=0;s.trickBuffer=null;return;}
  const loc=sample(s.x,s.z);s.surface=surfaceAt(s.x,s.z);const gp=SURF[s.surface],old=Math.hypot(s.vx,s.vz),turn=clamp(inp.turn||0,-1,1),push=clamp(inp.push||0,-1,1);
  s.lastGround=s.grounded?.09:Math.max(0,s.lastGround-dt);
  if(s.jumpBuffer>0&&s.lastGround>0){s.vy=(s.grounded?loc.nx*s.vx+loc.nz*s.vz:s.vy)+5.2;s.grounded=false;s.lastGround=s.jumpBuffer=0;notify("Ollie");}
  s.drifting=Boolean(s.grounded&&inp.drift&&old>2.2);
  const rate=s.grounded?(s.drifting?2.5:1.7)*mods.turn*Math.min(1,old/2+.28)/(1+old*.024):1.15;s.yaw=wrap(s.yaw+turn*dt*rate);
  if(s.grounded){const fx=Math.sin(s.yaw),fz=-Math.cos(s.yaw),rx=-fz,rz=fx,gr=9.81/(1+loc.nx**2+loc.nz**2);
   s.vx-=gr*loc.nx*dt;s.vz-=gr*loc.nz*dt;let f=s.vx*fx+s.vz*fz+Math.max(0,push)*gp.push*mods.accel*dt;
   const lat=(s.vx*rx+s.vz*rz)*Math.exp(-(s.drifting?1.8:gp.grip*mods.grip)*dt);
   const drag=gp.roll*mods.roll+.0013*mods.drag*old**2+(s.drifting?2.4:0)+Math.max(0,-push)*10;
   f=Math.sign(f)*Math.max(0,Math.abs(f)-drag*dt);s.vx=fx*f+rx*lat;s.vz=fz*f+rz*lat;
   if(s.drifting&&Math.abs(turn)>.25)s.driftTime+=dt;else if(s.driftTime>0){if(s.driftTime>=.26){const p=Math.round(s.driftTime*80);s.score+=p;notify("Derrape +"+p);}s.driftTime=0;}}
  let speed=Math.hypot(s.vx,s.vz);const cap=42*mods.top;if(speed>cap){s.vx*=cap/speed;s.vz*=cap/speed;speed=cap;}
  const nx=s.x+s.vx*dt,nz=s.z+s.vz*dt,nxt=sample(nx,nz);
  if(s.grounded){const ty=loc.nx*s.vx+loc.nz*s.vz;if(nxt.h<s.y+ty*dt-.06&&speed>5){s.grounded=false;s.vy=ty;}else{s.y=nxt.h;s.vy=0;}}
  s.x=nx;s.z=nz;
  if(!s.grounded){
   if(!s.trick&&s.trickBuffer){s.trick={id:s.trickBuffer.id,time:0};s.trickBuffer=null;notify(TRICKS[s.trick.id].name);}
   if(s.trick&&(s.trick.time+=dt)>=TRICKS[s.trick.id].duration){s.pending+=TRICKS[s.trick.id].points;s.trick=null;}
   s.vy-=9.81*dt;s.y+=s.vy*dt;
   if(s.y<=nxt.h){const sideways=speed>4&&Math.abs(wrap(Math.atan2(s.vx,-s.vz)-s.yaw))>1.12;s.y=nxt.h;s.vy=0;s.grounded=true;s.lastGround=.09;s.trickBuffer=null;
    if(s.trick||sideways){s.fall=.95;s.vx=s.vz=0;s.score=Math.max(0,s.score-25);notify("Caída · -25");}
    else if(s.pending){s.score+=s.pending;notify("Aterrizaje limpio +"+s.pending);}else notify("Aterrizaje limpio");
    s.trick=null;s.pending=0;}}
  const kmh=speed*3.6;if(s.maxSpeed<100&&kmh>=100)notify("¡100 km/h!");s.maxSpeed=Math.max(s.maxSpeed,kmh);}};
// ---------- Tráfico, semáforos y carretera interactiva ----------
const CARS=[{id:"sedan",L:4.5,W:1.82,hb:.78,hc:.55,c0:-.2,c1:.28,r:.33},{id:"hatch",L:3.8,W:1.7,hb:.8,hc:.62,c0:-.42,c1:.18,r:.31},{id:"suv",L:4.7,W:1.95,hb:.98,hc:.7,c0:-.45,c1:.25,r:.4},{id:"van",L:5.2,W:2,hb:1.05,hc:1,c0:-.5,c1:.32,r:.38},{id:"sports",L:4.3,W:1.9,hb:.62,hc:.42,c0:-.12,c1:.2,r:.32}];
const ext=(sh,dep,bev)=>pt(new T.ExtrudeGeometry(sh,{depth:dep,bevelEnabled:bev,bevelSize:.05,bevelThickness:.05,bevelSegments:1,curveSegments:6}),[dep/2,0,0],0xffffff,[1,1,1],[0,-Math.PI/2,0]);
function carParts(m){const{L,W:Wd,hb,hc,c0,c1,r}=m,bs=new T.Shape();
 bs.moveTo(-L/2,.28);bs.lineTo(L/2,.28);bs.lineTo(L/2,hb*.72);bs.quadraticCurveTo(L/2-.1,hb,L*.3,hb);bs.lineTo(-L*.4,hb);bs.quadraticCurveTo(-L/2,hb,-L/2,hb*.78);bs.closePath();
 const x0=c0*L,x1=c1*L,w=x1-x0,ra=x0+w*.18,rb=x1-w*.3,cab=new T.Shape();cab.moveTo(x0,hb-.02);cab.lineTo(ra,hb+hc);cab.lineTo(rb,hb+hc);cab.lineTo(x1,hb-.02);cab.closePath();
 const paint=[ext(bs,Wd-.1,true),pt(bx(Wd*.86,.06,rb-ra),[0,hb+hc+.02,(ra+rb)/2])],glass=[ext(cab,Wd*.9,false)],det=[],lights=[];
 for(const sx of[-1,1])for(const sz of[-1,1]){det.push(pt(cyl(r,r,.26,12),[sx*(Wd/2-.1),r,sz*L*.31],0x1b1b1b,[1,1,1],[0,0,Math.PI/2]),pt(cyl(r*.55,r*.55,.28,10),[sx*(Wd/2-.09),r,sz*L*.31],0xc8ccd2,[1,1,1],[0,0,Math.PI/2]),pt(bx(.12,.1,.18),[sx*(Wd/2+.03),hb+.04,x1-.3],0x222222));
  lights.push(pt(bx(.28,.12,.06),[sx*Wd*.34,hb*.62,L/2+.02],0xfff2c0),pt(bx(.28,.12,.06),[sx*Wd*.34,hb*.7,-L/2-.02],0xff2222));}
 for(const sz of[-1,1])det.push(pt(bx(Wd*.96,.2,.18),[0,.42,sz*(L/2-.05)],0x2a2a2a),pt(bx(.5,.13,.03),[0,.5,sz*(L/2+.06)],0xf4f4f0));
 det.push(pt(bx(Wd*.5,.14,.04),[0,.58,L/2+.03],0x181818));return{paint,det,glass,lights};}
function roverParts(){const det=[],lights=[];for(const sx of[-1,1]){for(const z of[-1.3,0,1.3])det.push(pt(cyl(.42,.42,.3,12),[sx*1.15,.42,z],0x2b2b2b,[1,1,1],[0,0,Math.PI/2]));lights.push(pt(bx(.3,.12,.06),[sx*.6,1,1.62],0xfff2c0));}
 det.push(pt(bx(2.4,.05,1.4),[0,1.42,-.4],0x1f3c78),pt(cyl(.04,.04,1.4,5),[.7,2,-1.2],0xcccccc),pt(cone(.35,.2,8),[.7,2.7,-1.2],0xdddddd,[1,1,1],[Math.PI,0,0]));
 return{paint:[pt(bx(2,.7,3.2),[0,1,0])],det,glass:[pt(bx(1.3,.35,.06),[0,1.15,1.62])],lights};}
function podParts(){const pts=[[0,0],[1.6,.1],[2.3,.4],[2,.7],[1,.9],[0,.95]].map(a=>new T.Vector2(a[0],a[1]));
 return{paint:[pt(new T.LatheGeometry(pts,16),[0,.3,0])],det:[pt(cyl(1.2,.6,.35,10),[0,.15,0],0x201c3a)],glass:[pt(new T.SphereGeometry(.9,12,8,0,Math.PI*2,0,Math.PI/2),[0,1.2,0])],lights:[pt(new T.TorusGeometry(2.15,.07,6,24),[0,.7,0],0x40e0ff,[1,1,1],[Math.PI/2,0,0])]};}
const CAR_MODELS=[...CARS.map(c=>({...c,kind:"car",len:c.L,wid:c.W,parts:()=>carParts(c)})),{id:"rover",kind:"rover",len:3.2,wid:2.6,parts:roverParts},{id:"pod",kind:"pod",len:4.6,wid:4.6,parts:podParts}];
const TRAFFIC=[{n:14,m:["sedan","hatch","suv","van","sports"]},{n:10,m:["van","suv","sedan"]},{n:4,m:["sedan","hatch"]},{n:3,m:["suv","hatch"]},{n:4,m:["van","hatch","suv"]},{n:5,m:["sports","hatch","sedan"]},{n:3,m:["rover"]},{n:3,m:["pod"]}];
const PAINTS=[0xd23b3b,0x2f6fd0,0xf0f0f0,0x222222,0xe8b82e,0x3a9a5b,0x8a8f98,0xff7a2f].map(lin);
const LAMP_SP=[36,36,72,72,72,36,0,0],SIGCOL={dark:lin(0x1a1a1a),r:lin(0xff2b2b),y:lin(0xffc22b),g:lin(0x37e86a)};
function makeTraffic(scene,low){
 const POOL=low?14:30,rnd=rng(4242);let shake=0,prevZ=null,started=false,sigKey="";
 const mats={paint:matV(.35,.5),det:matV(.8),glass:new T.MeshStandardMaterial({color:0x223344,transparent:true,opacity:.55,roughness:.1,metalness:.6}),lights:new T.MeshBasicMaterial({vertexColors:true}),head:new T.MeshBasicMaterial({color:0x555555})};
 const add=m=>{scene.add(m);return m;};
 for(const m of CAR_MODELS){const p=m.parts();m.mesh={paint:add(mkInst(merge(p.paint),mats.paint,POOL,true)),det:add(mkInst(merge(p.det),mats.det,POOL)),glass:add(mkInst(merge(p.glass),mats.glass,POOL)),lights:add(mkInst(merge(p.lights),mats.lights,POOL))};}
 const byId=Object.fromEntries(CAR_MODELS.map(m=>[m.id,m])),cars=Array.from({length:POOL},()=>({on:false,ph:Math.random()*6}));
 // Elementos fijos de la carretera
 const items=[],bumps=[],holes=[],walks=[];
 for(let n=0,d=24;d<3840;n++,d+=12){const sp=LAMP_SP[zIdx(d)];if(sp&&n%(sp/12)===0){items.push({k:"lamp",x:6.3,z:-d,yaw:0,maxA:1.45,r2:.9});if(sp===36)items.push({k:"lamp",x:-6.3,z:-d,yaw:Math.PI,maxA:1.45,r2:.9});}}
 for(let d=70,i=0;d<2880;d+=110,i++)items.push({k:"sign",x:i%2?-6.7:6.7,z:-d,yaw:i%2?Math.PI/2:-Math.PI/2,maxA:.8,r2:.7});
 for(let d=55;d<3000;d+=95){const zi=zIdx(d);if(zi!==0&&zi!==1&&zi!==4)continue;const sd=rnd()<.5?-1:1,x0=sd*(3.4+rnd());for(let j=0;j<3;j++)items.push({k:"cone",x:x0,z:-d-j*1.4,yaw:0,r2:.8});}
 for(let d=100;d<2880;d+=150)if([0,1,2,4,5].includes(zIdx(d)))bumps.push({z:-d});
 for(let d=40;d<2880;d+=55)holes.push({x:(rnd()-.5)*6.4,z:-d-rnd()*20,hit:false});
 for(let k=0;k<8;k++)walks.push(60+120*k);
 const poleG=merge([pt(cyl(.09,.13,6.2,7),[0,3.1,0],0x6b727a),pt(bx(1.7,.1,.1),[-.85,6.15,0],0x6b727a)]),headG=merge([pt(bx(.9,.16,.36),[-1.6,6.1,0],0xffffff)]);
 const signG=merge([pt(cyl(.05,.05,2.6,6),[0,1.3,0],0x8a8f95),pt(cyl(.38,.38,.05,8),[0,2.5,.05],0xc4202a,[1,1,1],[Math.PI/2,0,0]),pt(bx(.5,.1,.02),[0,2.5,.09],0xffffff)]);
 const coneG=merge([pt(cone(.17,.6,8),[0,.35,0],0xff6a1a),pt(bx(.5,.05,.5),[0,.03,0],0x222222),pt(cyl(.12,.14,.1,8),[0,.33,0],0xffffff)]);
 const cnt={lamp:0,sign:0,cone:0};items.forEach(it=>{it.i=cnt[it.k]++;});
 const IM={lamp:add(mkInst(poleG,mats.det,Math.max(1,cnt.lamp))),head:add(mkInst(headG,mats.head,Math.max(1,cnt.lamp))),sign:add(mkInst(signG,mats.det,Math.max(1,cnt.sign))),cone:add(mkInst(coneG,mats.det,Math.max(1,cnt.cone)))};
 for(const m of Object.values(IM))m.count=m.instanceMatrix.count;
 const write=it=>{let q=qAx(0,1,0,it.yaw);if(it.k==="cone")q=qMul(qMul(qAx(0,0,1,it.rz),qAx(1,0,0,it.rx)),q);else if(it.ang)q=qMul(qAx(it.dz,0,-it.dx,it.ang),q);
  setInst(it.m1,it.i,it.x,it.y,it.z,q,1,1,1);if(it.m2)setInst(it.m2,it.i,it.x,it.y,it.z,q,1,1,1);touch(it.m1);if(it.m2)touch(it.m2);};
 for(const it of items){it.m1=it.k==="lamp"?IM.lamp:it.k==="sign"?IM.sign:IM.cone;it.m2=it.k==="lamp"?IM.head:null;it.y=sample(it.x,it.z).h;it.x0=it.x;it.y0=it.y;it.z0=it.z;it.state=0;it.ang=0;it.rx=0;it.rz=0;it.dx=0;it.dz=1;write(it);}
 const bumpG=new T.CylinderGeometry(.45,.45,8,10,8,false,0,Math.PI),bp=bumpG.attributes.position.array,bc=new Float32Array(bp.length);
 for(let i=0;i<bp.length;i+=3){const x=bp[i],y=bp[i+1],z=bp[i+2];bp[i]=-y;bp[i+1]=x*.22;bp[i+2]=z;const on=Math.floor((-y+4)/1)%2;bc[i]=on?.95:.08;bc[i+1]=on?.8:.08;bc[i+2]=on?.1:.08;}
 bumpG.setAttribute("color",new T.BufferAttribute(bc,3));bumpG.computeVertexNormals();
 const bumpM=add(mkInst(bumpG,mats.det,Math.max(1,bumps.length)));bumpM.count=bumps.length;
 const holeM=add(mkInst(new T.CircleGeometry(.7,14),new T.MeshStandardMaterial({color:0x1a1b1f,roughness:1,polygonOffset:true,polygonOffsetFactor:-2}),Math.max(1,holes.length)));holeM.count=holes.length;
 const stripeM=add(mkInst(bx(.5,.03,3),new T.MeshStandardMaterial({color:0xf2f2f2,roughness:.9,polygonOffset:true,polygonOffsetFactor:-2}),walks.length*8));stripeM.count=walks.length*8;
 const grounded=(m,i,x,z,yaw,lift,flat)=>{const g=sample(x,z);let q=flat?qAx(1,0,0,-Math.PI/2):[0,0,0,1];q=qMul(qUp(-g.nx,1,-g.nz),qMul(qAx(0,1,0,yaw),q));setInst(m,i,x,g.h+lift,z,q,1,1,1);};
 bumps.forEach((b,i)=>grounded(bumpM,i,0,b.z,0,.02,false));holes.forEach((h,i)=>grounded(holeM,i,h.x,h.z,0,.03,true));
 let si=0;for(const d of walks)for(let k=-3.5;k<=3.5;k+=1)grounded(stripeM,si++,k,-d,0,.04,false);touch(bumpM);touch(holeM);touch(stripeM);
 const postM=add(mkInst(merge([pt(cyl(.07,.09,4.6,7),[0,2.3,0],0x30343a),pt(bx(.42,1.15,.4),[0,4.2,.25],0x15171a)]),mats.det,walks.length*2)),lampM=add(mkInst(new T.SphereGeometry(.13,8,6),new T.MeshBasicMaterial(),walks.length*6,true));
 postM.count=walks.length*2;lampM.count=walks.length*6;const posts=[];let li=0,pi=0;
 for(const d of walks)for(const dir of[-1,1]){const x=dir<0?5.6:-5.6,z=-d,h=sample(x,z).h,yaw=dir<0?0:Math.PI,q=qAx(0,1,0,yaw);setInst(postM,pi++,x,h,z,q,1,1,1);
  for(let j=0;j<3;j++){const lz=.53,ly=4.55-j*.35,c=Math.cos(yaw),s=Math.sin(yaw);setInst(lampM,li,x+s*lz,h+ly,z+c*lz,Q0,1,1,1);posts.push({dir,j,li});li++;}}
 touch(postM);touch(lampM);
 const signalState=t=>{const c=t%24;return[c<10?"g":c<12?"y":"r",c<12?"r":c<22?"g":"y"];};
 const stopZ=(d,dir)=>dir<0?-d+5:-d-5;
 function spawn(c,pz,first){for(let t=0;t<12;t++){const sg=Math.random()<.5?-1:1,z=pz+(first?(Math.random()*2-1)*220:sg*(120+Math.random()*120));if(Math.abs(z-pz)<30)continue;
   const zi=clamp(zIdx(-z),0,7),tr=TRAFFIC[zi];if(Math.random()>tr.n/14)continue;const m=byId[tr.m[Math.floor(Math.random()*tr.m.length)]],dir=Math.random()<.5?-1:1;
   if(cars.some(o=>o.on&&o.dir===dir&&Math.abs(o.z-z)<14))continue;
   const cruise=(zi<=1?9:m.kind==="rover"?5:m.kind==="pod"?8:12)*(.85+Math.random()*.3);
   Object.assign(c,{on:true,m,dir,z,x:-dir*2+(Math.random()-.5)*.5,len:m.len,wid:m.wid,v:cruise*.8,cruise,hit:0,color:m.kind==="rover"?lin(0xe6e6e6):m.kind==="pod"?lin([0x7a5cff,0x40f0ff,0xff40e0][t%3]):PAINTS[Math.floor(Math.random()*PAINTS.length)]});return;}c.on=false;}
 function update(s,dt,time,notify,night){
  if(!started){started=true;cars.forEach(c=>spawn(c,s.z,true));}
  const speed=Math.hypot(s.vx,s.vz),ph=sample(s.x,s.z).h,air=s.y-ph;
  mats.head.color.setHex(0x555555).lerp(new T.Color(0xffd9a0),night);mats.lights.color.setScalar(.55+.45*night);
  const[stA,stB]=signalState(time),key=stA+stB;
  if(key!==sigKey){sigKey=key;for(const p of posts){const st=p.dir<0?stA:stB,on=[st==="r",st==="y",st==="g"][p.j];setCol(lampM,p.li,on?SIGCOL[["r","y","g"][p.j]]:SIGCOL.dark);}touch(lampM);}
  const counts=CAR_MODELS.map(()=>0);
  for(const c of cars){if(!c.on){if(Math.random()<.02)spawn(c,s.z,false);continue;}
   if(Math.abs(c.z-s.z)>270){c.on=false;continue;}
   const zi=clamp(zIdx(-c.z),0,7);let vt=c.cruise;
   for(const o of cars){if(o===c||!o.on||o.dir!==c.dir)continue;const gap=(o.z-c.z)*c.dir-(o.len+c.len)/2;if(gap>0&&gap<30)vt=Math.min(vt,Math.max(0,(gap-2.5)/1.1));}
   if(zi<=1)for(const d of walks){const st=c.dir<0?stA:stB,dist=(stopZ(d,c.dir)-c.z)*c.dir;if(dist>.5&&dist<32&&st!=="g"&&!(st==="y"&&dist<9))vt=Math.min(vt,Math.max(0,(dist-c.len/2-1.5)/1.3));}
   const rel=(s.z-c.z)*c.dir;if(rel>0&&rel<16&&Math.abs(s.x-c.x)<2.2&&air<2)vt=Math.min(vt,Math.max(0,(rel-5)/1.4));
   c.v+=clamp(vt-c.v,-10*dt,2.5*dt);c.z+=c.dir*c.v*dt;const sm=sample(c.x,c.z);
   if(c.hit>0)c.hit-=dt;else if(!s.fall&&Math.abs(s.z-c.z)<c.len/2+.45&&Math.abs(s.x-c.x)<c.wid/2+.4&&s.y-sm.h<1.2&&(speed>1||c.v>1)){c.hit=1.5;c.v=0;s.fall=.95;s.vx=s.vz=0;s.trick=null;s.score=Math.max(0,s.score-25);notify("Choque con coche · -25");}
   let q=qAx(0,1,0,c.dir<0?Math.PI:0);if(c.m.kind!=="pod")q=qMul(q,qAx(1,0,0,-Math.atan(c.dir*sm.nz)));
   const i=counts[CAR_MODELS.indexOf(c.m)]++,y=sm.h+(c.m.kind==="pod"?1.3+Math.sin(time*2+c.ph)*.15:0);
   for(const k in c.m.mesh)setInst(c.m.mesh[k],i,c.x,y,c.z,q,1,1,1);setCol(c.m.mesh.paint,i,c.color);}
  CAR_MODELS.forEach((m,mi)=>{for(const k in m.mesh){m.mesh[k].count=counts[mi];touch(m.mesh[k]);}});
  for(const it of items){const dx=it.x-s.x,dz=it.z-s.z;
   if(it.state===0&&it.k!=="cone"){if(dx*dx+dz*dz<it.r2&&speed>2.5&&air<1.6){const l=Math.hypot(dx,dz)||1;it.dx=dx/l;it.dz=dz/l;it.state=1;it.t=0;const b=it.k==="lamp"?20:10;s.score+=b;notify(it.k==="lamp"?"Farola derribada +"+b:"Señal doblada +"+b);}}
   else if(it.k==="cone"&&it.state===0){if(dx*dx+dz*dz<1&&speed>2&&air<1.6){const l=Math.hypot(dx,dz)||1;it.vx=dx/l*(4+speed*.4);it.vz=dz/l*(4+speed*.4);it.vy=3+speed*.15;it.sx=(Math.random()-.5)*16;it.sz=(Math.random()-.5)*16;it.state=1;s.score+=5;notify("Conos esparcidos +5");}}
   if(it.state===1&&it.k!=="cone"){it.t=Math.min(1,it.t+dt/.9);it.ang=it.maxA*(it.k==="lamp"?it.t*it.t:1-(1-it.t)**2);write(it);if(it.t>=1)it.state=2;}
   else if(it.state===1){it.vy-=9.8*dt;it.x+=it.vx*dt;it.z+=it.vz*dt;it.y+=it.vy*dt;it.rx+=it.sx*dt;it.rz+=it.sz*dt;const g=sample(it.x,it.z).h;
    if(it.y<=g){it.y=g;it.vy=Math.abs(it.vy)>1.5?-it.vy*.35:0;it.vx*=.85;it.vz*=.85;it.sx*=.6;it.sz*=.6;}
    if(it.vy===0&&Math.hypot(it.vx,it.vz)<.3){it.state=2;it.rx=0;it.rz=Math.PI/2;it.y=g+.12;}write(it);}
   else if(it.state===2&&Math.abs(it.z0-s.z)>200){Object.assign(it,{state:0,ang:0,rx:0,rz:0,x:it.x0,y:it.y0,z:it.z0,vy:0});write(it);}}
  if(prevZ!==null)for(const b of bumps)if((prevZ-b.z)*(s.z-b.z)<0&&Math.abs(s.x)<4.5&&s.grounded&&speed>6){s.vy=Math.min(5,speed*.2);s.grounded=false;notify("Badén · salto");}
  for(const h of holes){const d=Math.hypot(h.x-s.x,h.z-s.z);if(!h.hit&&d<.9&&s.grounded&&speed>3){h.hit=true;shake=.22;s.vx*=.9;s.vz*=.9;notify("Bache");}else if(h.hit&&d>3)h.hit=false;}
  prevZ=s.z;shake*=Math.exp(-6*dt);}
 return{update,get shake(){return shake;}};}
// ---------- Partículas ----------
function makeFX(scene){const N=120,pos=new Float32Array(N*3),col=new Float32Array(N*3),vel=new Float32Array(N*3),life=new Float32Array(N);
 for(let i=0;i<N;i++)pos[i*3+1]=-9999;const g=new T.BufferGeometry(),pa=new T.BufferAttribute(pos,3),ca=new T.BufferAttribute(col,3);g.setAttribute("position",pa);g.setAttribute("color",ca);
 const pts=new T.Points(g,new T.PointsMaterial({size:.28,vertexColors:true,transparent:true,depthWrite:false}));pts.frustumCulled=false;scene.add(pts);let head=0;
 return{burst(x,y,z,color,n=14,sp=3){const c=lin(color);for(let k=0;k<n;k++){const i=head++%N,a=Math.random()*6.283,r=Math.random()*sp;
   pos[i*3]=x;pos[i*3+1]=y;pos[i*3+2]=z;vel[i*3]=Math.cos(a)*r*.6;vel[i*3+1]=sp*(.5+Math.random());vel[i*3+2]=Math.sin(a)*r*.6;col[i*3]=c[0];col[i*3+1]=c[1];col[i*3+2]=c[2];life[i]=.9;}},
  update(dt){for(let i=0;i<N;i++)if(life[i]>0){life[i]-=dt;vel[i*3+1]-=6*dt;for(let k=0;k<3;k++)pos[i*3+k]+=vel[i*3+k]*dt;if(life[i]<=0)pos[i*3+1]=-9999;}pa.needsUpdate=ca.needsUpdate=true;}};}

// ---------- Animales ----------
const lg4=(x,zs,h,c,rt=.04,rb=.032)=>[-1,1].flatMap(sx=>zs.map(z=>pt(cyl(rt,rb,h,5),[sx*x,h/2,z],c)));
const AG={
 dog:()=>merge([pt(ico(1),[0,.42,0],0xb98a55,[.2,.19,.4]),pt(ico(1),[0,.36,.05],0xe8d3b0,[.17,.13,.3]),pt(ico(1),[0,.62,.4],0xb98a55,[.14,.13,.16]),pt(bx(.1,.08,.14),[0,.58,.55],0x3a2a1c),pt(ico(.03,0),[0,.6,.62],0x111111),pt(bx(.04,.12,.08),[.1,.68,.38],0x6b4a2a,[1,1,1],[0,0,-.3]),pt(bx(.04,.12,.08),[-.1,.68,.38],0x6b4a2a,[1,1,1],[0,0,.3]),pt(cyl(.025,.04,.3,5),[0,.55,-.45],0xb98a55,[1,1,1],[-.9,0,0]),...lg4(.1,[.22,-.22],.34,0xa07845)]),
 cow:()=>merge([pt(ico(1),[0,1,0],0xf4f4f0,[.5,.5,1]),pt(ico(1),[.42,1.12,.25],0x1a1a1a,[.18,.26,.3]),pt(ico(1),[-.4,1.15,-.3],0x1a1a1a,[.2,.24,.34]),pt(ico(1),[0,1.2,1.08],0xf4f4f0,[.2,.2,.28]),pt(ico(1),[0,1.1,1.34],0xf0a8a8,[.14,.1,.1]),pt(cone(.04,.16,5),[.14,1.45,1.05],0xe8e0c8,[1,1,1],[0,0,-.5]),pt(cone(.04,.16,5),[-.14,1.45,1.05],0xe8e0c8,[1,1,1],[0,0,.5]),pt(ico(1),[0,.62,-.15],0xf0a8a8,[.14,.1,.2]),pt(cyl(.02,.03,.8,4),[0,.95,-1],0x1a1a1a,[1,1,1],[.15,0,0]),...lg4(.3,[.65,-.65],.8,0xe8e8e2,.09,.075)]),
 sheep:()=>merge([pt(ico(1),[0,.72,0],0xf1ece0,[.42,.38,.55]),pt(ico(.28),[.25,.85,.2],0xf5f1e6),pt(ico(.28),[-.25,.85,-.2],0xf5f1e6),pt(ico(.3),[0,.95,-.1],0xf5f1e6),pt(ico(1),[0,.8,.6],0x2b2622,[.14,.17,.2]),pt(bx(.2,.04,.08),[.18,.84,.56],0x2b2622,[1,1,1],[0,0,-.3]),pt(bx(.2,.04,.08),[-.18,.84,.56],0x2b2622,[1,1,1],[0,0,.3]),...lg4(.16,[.28,-.28],.45,0x2b2622)]),
 deer:()=>merge([pt(ico(1),[0,1,0],0x9a6a3c,[.26,.3,.62]),pt(ico(1),[0,.86,0],0xd9bf93,[.2,.14,.5]),pt(cyl(.07,.1,.6,6),[0,1.35,.55],0x9a6a3c,[1,1,1],[.5,0,0]),pt(ico(1),[0,1.65,.8],0x9a6a3c,[.1,.12,.2]),pt(cyl(.012,.02,.5,4),[.07,1.95,.75],0xd9c9a3,[1,1,1],[0,0,-.3]),pt(cyl(.012,.02,.5,4),[-.07,1.95,.75],0xd9c9a3,[1,1,1],[0,0,.3]),pt(ico(.08,0),[0,1.05,-.62],0xffffff),...lg4(.13,[.4,-.4],.95,0x7a5430,.04,.028)]),
 rabbit:()=>merge([pt(ico(1),[0,.2,0],0xcfc6b8,[.13,.14,.2]),pt(ico(1),[0,.3,.2],0xcfc6b8,[.09,.09,.1]),pt(ico(1),[.04,.5,.17],0xe0d6c8,[.025,.14,.02]),pt(ico(1),[-.04,.5,.17],0xe0d6c8,[.025,.14,.02]),pt(ico(.05,0),[0,.22,-.2],0xffffff),pt(ico(1),[.09,.1,-.08],0xb8ae9f,[.04,.08,.12]),pt(ico(1),[-.09,.1,-.08],0xb8ae9f,[.04,.08,.12])]),
 bird:()=>merge([pt(ico(1),[0,0,0],0xffffff,[.09,.08,.16]),pt(ico(.06),[0,.05,.15],0xffffff),pt(cone(.02,.07,4),[0,.04,.23],0xffb347,[1,1,1],[Math.PI/2,0,0]),pt(bx(.08,.01,.12),[0,0,-.2],0xffffff,[1,1,1],[.2,0,0])]),
 fish:()=>merge([pt(ico(1),[0,0,0],0xffffff,[.06,.08,.2]),pt(bx(.015,.12,.1),[0,0,-.24],0xffffff),pt(bx(.015,.07,.1),[0,.09,0],0xffffff),pt(ico(.012,0),[.045,.02,.12],0x111111)]),
 alien:()=>merge([pt(ico(1),[0,.75,0],0xffffff,[.22,.34,.18]),pt(ico(1),[0,1.28,0],0xffffff,[.3,.27,.25]),pt(ico(1),[.12,1.3,.2],0x111111,[.08,.12,.03]),pt(ico(1),[-.12,1.3,.2],0x111111,[.08,.12,.03]),pt(cyl(.012,.012,.35,4),[.1,1.62,0],0xffffff,[1,1,1],[0,0,-.3]),pt(ico(.05,0),[.16,1.8,0],0xffffaa),pt(cyl(.012,.012,.35,4),[-.1,1.62,0],0xffffff,[1,1,1],[0,0,.3]),pt(ico(.05,0),[-.16,1.8,0],0xffffaa),pt(cyl(.025,.02,.5,5),[.28,.8,0],0xffffff,[1,1,1],[0,0,-.5]),pt(cyl(.025,.02,.5,5),[-.28,.8,0],0xffffff,[1,1,1],[0,0,.5]),pt(cyl(.05,.035,.45,5),[.09,.22,0],0xffffff),pt(cyl(.05,.035,.45,5),[-.09,.22,0],0xffffff)])};
const ASP={dog:{walk:1.4,flee:5.5,step:9,bob:.03,sc:[.9,1.15],r:.7,pet:{pts:20,msg:"Perro feliz · impulso",boost:1,col:0xff7aa8}},cow:{walk:.7,flee:3.2,step:4,bob:.02,sc:[.95,1.1],r:1.5,pet:{pts:25,msg:"La vaca muge tranquila",col:0xffd9a0}},
 sheep:{walk:.8,flee:4,step:5,bob:.03,sc:[.9,1.1],r:1,pet:{pts:15,msg:"Oveja suave",col:0xffffff}},deer:{walk:1.2,flee:8,step:8,bob:.05,sc:[.9,1.15],r:1.1,pet:{pts:30,msg:"El ciervo se deja acariciar",col:0xb8ffb0}},
 rabbit:{walk:1,flee:6,step:10,bob:.18,sc:[.9,1.2],r:.5,pet:{pts:15,msg:"Conejo juguetón",boost:1,col:0xffb3d1}},bird:{walk:5,flee:5,step:0,bob:0,sc:[.9,1.4],r:0,fly:1},fish:{walk:0,flee:0,step:0,bob:0,sc:[.9,1.5],r:0,water:1},
 alien:{walk:1.1,flee:4,step:6,bob:.06,sc:[.9,1.2],r:.8,pet:{pts:50,msg:"El alien brilla · bonus",col:0x9fffe0}}};
const ANI=[{dog:3,bird:3},{bird:3,dog:2},{cow:4,sheep:5,rabbit:3,bird:3,dog:1},{deer:4,rabbit:4,bird:3},{cow:3,sheep:3,dog:2,bird:2},{bird:4,fish:6},{alien:4},{alien:5}];
const pickW=t=>{let s=0;for(const k in t)s+=t[k];let u=Math.random()*s;for(const k in t){u-=t[k];if(u<=0)return k;}return null;};
function makeAnimals(scene,low,fx){
 const POOL=low?20:40,mat=matV(.9);
 for(const id in ASP){const sp=ASP[id];sp.mesh=scene.add(sp.m=mkInst(AG[id](),mat,POOL,true))&&sp.m;if(sp.fly){const w=sx=>merge([pt(bx(.36,.02,.2),[sx*.18,0,0],0xffffff)]);sp.wl=mkInst(w(-1),mat,POOL,true);sp.wr=mkInst(w(1),mat,POOL,true);scene.add(sp.wl,sp.wr);}}
 const ani=Array.from({length:POOL},()=>({on:false}));let started=false;
 const hsl=(h,s,l)=>{const c=new T.Color().setHSL(h,s,l);return[c.r,c.g,c.b];};
 const tint=(id,zi)=>id==="bird"?hsl([.6,0,.12,.33][Math.floor(Math.random()*4)],.6,.55):id==="fish"?hsl(.5+Math.random()*.12,.7,.6):id==="alien"?(zi===6?lin(0xaac4d8):hsl(.3+Math.random()*.6,1,.6)):hsl(0,0,.8+Math.random()*.3);
 function spawn(a,s,first){for(let t=0;t<16;t++){const ang=Math.random()*6.283,r=first?30+Math.random()*190:110+Math.random()*130,x=s.x+Math.cos(ang)*r,z=s.z+Math.sin(ang)*r,zi=clamp(zIdx(-z),0,7),id=pickW(ANI[zi]),sp=ASP[id],h=sample(x,z).h;
   if(sp.water){if(zi!==5||h>-3)continue;}else if(Math.abs(x)<9||h<-1)continue;const yaw=Math.random()*6.283;
   Object.assign(a,{on:true,id,x,z,yaw,yawT:yaw,t:Math.random()*3,flee:0,pause:0,hop:0,hit:0,cd:0,petT:0,ph:Math.random()*6,s:sp.sc[0]+(sp.sc[1]-sp.sc[0])*Math.random(),alt:4+Math.random()*5,jt:Math.random()*4,jp:-1,color:tint(id,zi)});return;}a.on=false;}
 function update(s,dt,time,notify){fx.update(dt);if(!started){started=true;ani.forEach(a=>spawn(a,s,true));}
  const speed=Math.hypot(s.vx,s.vz),air=s.y-sample(s.x,s.z).h,cen={cow:[0,0,0],sheep:[0,0,0]},cnt={};for(const id in ASP)cnt[id]=0;
  for(const a of ani)if(a.on&&cen[a.id]){cen[a.id][0]+=a.x;cen[a.id][1]+=a.z;cen[a.id][2]++;}
  for(const a of ani){if(!a.on){if(Math.random()<.03)spawn(a,s,false);continue;}
   const sp=ASP[a.id],dx=s.x-a.x,dz=s.z-a.z,d=Math.hypot(dx,dz);if(d>280){a.on=false;continue;}
   if(a.cd>0)a.cd-=dt;if(a.petT>0)a.petT-=dt;if(a.hit>0)a.hit-=dt;if(a.hop>0)a.hop=Math.max(0,a.hop-dt);let y,roll=0,pitch=0;
   if(sp.water){if(a.jp<0){a.jt-=dt;if(a.jt<=0){a.jp=0;fx.burst(a.x,-1,a.z,0xcfefff,8,2);}continue;}a.jp+=dt;const u=a.jp/1.1;
    if(u>=1){a.jp=-1;a.jt=3+Math.random()*4;fx.burst(a.x,-1,a.z,0xcfefff,12,2.5);continue;}a.x+=Math.sin(a.yaw)*1.2*dt;a.z+=Math.cos(a.yaw)*1.2*dt;y=-1+6.4*u*(1-u);pitch=(u-.5)*1.6;}
   else{const gy=sample(a.x,a.z).h;
    if(!sp.fly&&d<9&&speed>4&&air<2&&a.flee<=0){a.flee=3;if(a.cd<=0){a.cd=8;s.score+=3;notify("Animal asustado +3");}}
    if(!sp.fly&&d<sp.r+.5&&speed>3&&air<1&&a.hit<=0){a.hit=1.5;a.hop=.6;a.flee=4;s.vx*=.82;s.vz*=.82;s.score+=5;notify("¡Cuidado! Animal esquivado +5");fx.burst(a.x,gy+.6,a.z,0xffe28a,10,3);}
    a.t-=dt;
    if(a.flee>0){a.flee-=dt;a.yawT=Math.atan2(-dx,-dz);}
    else if(a.t<=0){a.t=2+Math.random()*3;a.yawT=a.yaw+(Math.random()-.5)*2.4;a.pause=Math.random()<.3?1.5:0;const c=cen[a.id];if(c&&c[2]>1&&Math.hypot(c[0]/c[2]-a.x,c[1]/c[2]-a.z)>12)a.yawT=Math.atan2(c[0]/c[2]-a.x,c[1]/c[2]-a.z);}
    if(a.pause>0)a.pause-=dt;if(!sp.fly&&Math.abs(a.x)<7){a.yawT=Math.atan2(Math.sign(a.x)||1,0);a.t=1.2;}if(sp.fly&&d>150)a.yawT=Math.atan2(dx,dz);
    a.yaw+=wrap(a.yawT-a.yaw)*Math.min(1,4*dt);const v=a.flee>0?sp.flee:a.pause>0?0:sp.walk,nx=a.x+Math.sin(a.yaw)*v*dt,nz=a.z+Math.cos(a.yaw)*v*dt;
    if(!sp.fly&&sample(nx,nz).h<-1.2){a.yaw+=Math.PI;a.yawT=a.yaw;}else{a.x=nx;a.z=nz;}
    const g2=sample(a.x,a.z).h;if(sp.fly)y=g2+a.alt+Math.sin(time*1.3+a.ph)*.6;
    else{y=g2+(v>.2?Math.abs(Math.sin(time*sp.step+a.ph))*sp.bob:0)+(a.hop>0?Math.sin((1-a.hop/.6)*Math.PI)*.9:0);roll=v>.2?Math.sin(time*sp.step+a.ph)*.06:0;}}
   let q=qAx(0,1,0,a.yaw);if(roll)q=qMul(q,qAx(0,0,1,roll));if(pitch)q=qMul(q,qAx(1,0,0,pitch));
   const i=cnt[a.id]++;setInst(sp.m,i,a.x,y,a.z,q,a.s,a.s,a.s);setCol(sp.m,i,a.color);
   if(sp.fly){const ang=Math.sin(time*18+a.ph)*.8,o=[0,0,0];for(const[m,sx]of[[sp.wr,1],[sp.wl,-1]]){qRot(q,sx*.07*a.s,.03*a.s,0,o);setInst(m,i,a.x+o[0],y+o[1],a.z+o[2],qMul(q,qAx(0,0,1,sx*ang)),a.s,a.s,a.s);setCol(m,i,a.color);}}}
  for(const id in ASP){const sp=ASP[id];for(const m of[sp.m,sp.wl,sp.wr])if(m){m.count=cnt[id];touch(m);}}}
 function tryPet(s,notify){if(Math.hypot(s.vx,s.vz)>3.5)return false;let best=null,bd=3.6;
  for(const a of ani){if(!a.on||ASP[a.id].fly||ASP[a.id].water)continue;const d=Math.hypot(a.x-s.x,a.z-s.z);if(d<bd){bd=d;best=a;}}
  if(!best)return false;const p=ASP[best.id].pet;if(best.petT>0){notify("Ya lo acariciaste · espera un poco");return true;}
  best.petT=20;best.hop=.6;best.flee=0;best.pause=2;s.score+=p.pts;s.pets=(s.pets||0)+1;fx.burst(best.x,sample(best.x,best.z).h+1,best.z,p.col,14,2.5);
  if(p.boost){s.vx+=Math.sin(s.yaw)*5;s.vz-=Math.cos(s.yaw)*5;}notify(p.msg+" +"+p.pts);return true;}
 return{update,tryPet};}
// ---------- Skaters NPC, diálogo y retos ----------
const OUTFITS=[{jacket:0xd9453b,jeans:0x2b3a55,skin:0xc98b62,helmet:0x222222,shoes:0xf4f4f0},{jacket:0x2f8f9d,jeans:0x3a3a3a,skin:0x8a5a3c,helmet:0xe9a144,shoes:0xffffff},{jacket:0xf1c40f,jeans:0x1f2a44,skin:0xf0c8a0,helmet:0x2f6fd0,shoes:0x222222},
 {jacket:0x7b4fd0,jeans:0x6b6b72,skin:0x5c3a28,helmet:0xf0f0f0,shoes:0xe8e8e8},{jacket:0x3aa65b,jeans:0x4a3a2a,skin:0xd9a77a,helmet:0xc4202a,shoes:0x111111},{jacket:0xf0f0f0,jeans:0x1b1b1b,skin:0xa8704c,helmet:0x3a9a5b,shoes:0xff7a2f}];
const DECKS=[0xe88739,0x2d7880,0xc4202a,0x7a5cff,0xf0f0f0,0x3a9a5b];
const NPC_NAMES=["Nico","Lola","Rafa","Yari","Kike","Mía","Toño","Zuri","Dani","Xime","Beto","Luz","Chino","Vale","Omar","Nina"];
const STYLES=[{greet:["¿Tú eres el que baja más rápido? Ya veremos.","Buena tabla. ¿Y buenas piernas?"],win:"Tsk... esta me la cobro luego.",lose:"Jaja, te comí el polvo."},
 {greet:["Tranqui, la vida es una bajada larga.","Hey, qué bueno verte por aquí."],win:"¡Qué buen flow! Bien jugado.",lose:"No pasa nada, la próxima sale."},
 {greet:["Mira esto, nadie hace el kickflip como yo.","¿Vienes a verme brillar?"],win:"Vale, hoy te luciste tú.",lose:"¿Viste? Eso es estilo."},
 {greet:["Ay, no sé si debería retarte...","Eh... hola. ¿Quieres competir? Pero suave, ¿sí?"],win:"¡Uf, qué miedo! Ganaste.",lose:"¡¿Gané?! No me lo creo."}];
function makeNPCs(scene,low,fx){
 const dlgEl=$("dialog"),chEl=$("challenge"),ba=$("dlg-a"),bb=$("dlg-b"),bc=$("dlg-c");
 const POOLN=low?3:5,npcs=[];
 for(let zone=0;zone<NZ;zone++)for(let k=0;k<(low?1:2);k++){const i=npcs.length,d0=zone*LEN+70+k*190+Math.random()*30,side=i%2?-1:1;
  npcs.push({name:NPC_NAMES[i],zone,variant:i%OUTFITS.length,style:STYLES[i%4],kind:i%2?"trick":"race",side,x:side*3.75,z:-d0,zA:-(d0+150),zB:-d0,dir:-1,v:4,vmax:14+Math.random()*6,skill:.95+Math.random()*.2,state:"patrol",tr:null,dist:999});}
 npcs.forEach(n=>{n.sprite=new T.Sprite(new T.SpriteMaterial({map:canvasTex(256,64,c=>{c.font="bold 34px system-ui";c.textAlign="center";c.fillStyle="#0009";c.fillRect(40,8,176,48);c.fillStyle="#fff";c.fillText(n.name,128,45);}),transparent:true,depthWrite:false,fog:false}));n.sprite.scale.set(2.4,.6,1);n.sprite.visible=false;scene.add(n.sprite);});
 const rigs=Array.from({length:POOLN},()=>{const g=new T.Group();scene.add(g);g.visible=false;const b=makeBoard(g),r=makeRig(g,OUTFITS[0]);return{g,b,r,npc:null};});
 let dlg=null,ch=null,lastS=null,say=()=>{};
 const speak=(n,t)=>say(n.name+": "+t);
 function open(n){dlg={npc:n};const desc=n.kind==="race"?"Te reto a una carrera de 250 m hacia abajo por la carretera. ¿Aceptas?":"A ver si consigues 250 puntos en 30 segundos. ¿Te animas?";
  $("dlg-name").textContent=n.name;$("dlg-text").textContent=n.style.greet[Math.floor(Math.random()*n.style.greet.length)]+" "+desc;bb.disabled=lastS.score<50;dlgEl.hidden=false;}
 function close(){dlg=null;dlgEl.hidden=true;}
 function accept(bet){if(!dlg)return;const n=dlg.npc,s=lastS;if(bet&&s.score<50)return;if(bet)s.score-=50;
  ch=n.kind==="race"?{type:"race",npc:n,bet:bet?50:0,cd:3,t:0,finishZ:s.z-250}:{type:"trick",npc:n,bet:bet?50:0,t:0,limit:30,score0:s.score,goal:250};
  if(ch.type==="race"){n.state="race";n.dir=-1;n.v=0;n.z=s.z+2;n.x=clamp(s.x+2.2,-3.9,3.9);}close();}
 function reject(){if(dlg){speak(dlg.npc,"Otra vez será.");close();}}
 ba.onclick=()=>accept(false);bb.onclick=()=>accept(true);bc.onclick=reject;
 window.addEventListener("keydown",e=>{if(dlg&&(e.code==="Escape"||e.code==="KeyQ"))reject();});
 function finish(win,why){const n=ch.npc,s=lastS,reward=(ch.type==="race"?150:200)+(win&&ch.bet?100:0);
  if(win){s.score+=reward+ch.bet;s.npcWins=(s.npcWins||0)+1;speak(n,n.style.win+" · +"+reward);fx.burst(s.x,s.y+1.5,s.z,0xffd54a,22,4);}else speak(n,why||n.style.lose);
  if(n.state==="race"){n.state="patrol";n.zA=n.z-150;n.zB=n.z+10;n.x=n.side*3.75;n.dir=-1;n.v=6;}ch=null;chEl.hidden=true;}
 function updCh(s,dt){if(!ch)return;const n=ch.npc;chEl.hidden=false;
  if(ch.type==="race"){if(ch.cd>0){ch.cd-=dt;chEl.textContent="Carrera vs "+n.name+" · "+Math.ceil(ch.cd);return;}ch.t+=dt;
   chEl.textContent="Carrera vs "+n.name+" · meta en "+Math.max(0,Math.round(s.z-ch.finishZ))+" m · "+ch.t.toFixed(1)+" s";
   if(s.z<=ch.finishZ)finish(true);else if(n.z<=ch.finishZ)finish(false);else if(ch.t>70)finish(false,"Se acabó el tiempo.");}
  else{ch.t+=dt;const g=Math.max(0,s.score-ch.score0);chEl.textContent="Reto de "+n.name+" · "+g+"/"+ch.goal+" pts · "+Math.max(0,ch.limit-ch.t).toFixed(0)+" s";if(g>=ch.goal)finish(true);else if(ch.t>=ch.limit)finish(false);}}
 function interact(s,notify){lastS=s;say=notify;if(dlg){accept(false);return true;}if(ch){notify("Termina tu reto primero");return true;}
  let best=null,bd=5;for(const n of npcs){const d=Math.hypot(n.x-s.x,n.z-s.z);if(d<bd){bd=d;best=n;}}if(!best)return false;
  if(Math.hypot(s.vx,s.vz)>8){notify("Frena un poco para hablar");return true;}open(best);return true;}
 const fakeS={vx:0,vz:0,grounded:true,fall:0,trick:null};
 function update(s,dt,time,notify){lastS=s;say=notify;let near=null,nd=5;
  for(const n of npcs){const sm=sample(n.x,n.z),racing=n.state==="race";
   if(!(racing&&ch&&ch.cd>0)){n.v+=(-9.81*n.dir*sm.nz*.6-.0013*n.v*n.v-.5+1.4*(racing?n.skill:1))*dt;n.v=clamp(n.v,racing?0:3,racing?32:n.vmax);n.z+=n.dir*n.v*dt;}
   if(!racing){if(n.z<=n.zA)n.dir=1;else if(n.z>=n.zB)n.dir=-1;}
   if(n.tr){n.tr.t+=dt;if(n.tr.t>=.65)n.tr=null;}else if(!racing&&n.v>6&&Math.random()<dt*.25)n.tr={t:0,kind:Math.floor(Math.random()*3)};
   n.dist=Math.hypot(n.x-s.x,n.z-s.z);n.sprite.visible=n.dist<45;n.sprite.position.set(n.x,sample(n.x,n.z).h+2.6,n.z);if(n.dist<nd){nd=n.dist;near=n;}}
  const order=npcs.filter(n=>n.dist<70).sort((a,b)=>a.dist-b.dist).slice(0,POOLN);
  for(const r of rigs)if(r.npc&&!order.includes(r.npc)){r.npc=null;r.g.visible=false;}
  for(const n of order){let r=rigs.find(x=>x.npc===n);if(!r){r=rigs.find(x=>!x.npc);if(!r)continue;r.npc=n;r.r.setOutfit(OUTFITS[n.variant]);r.b.setDeck(DECKS[n.variant]);r.g.visible=true;}
   const sm=sample(n.x,n.z);let hop=0,fy=0,fz=0;if(n.tr){const u=n.tr.t/.65;hop=Math.sin(Math.PI*u)*.75;const a=u*Math.PI*2;if(n.tr.kind===2)fy=a;else fz=n.tr.kind?-a:a;}
   const q=qMul(qAx(0,1,0,n.dir<0?0:Math.PI),qAx(1,0,0,-Math.atan(n.dir*sm.nz)));r.g.position.set(n.x,sm.h+hop,n.z);r.g.quaternion.set(q[0],q[1],q[2],q[3]);
   fakeS.vz=n.dir*n.v;fakeS.grounded=!n.tr;r.r.animate(fakeS,{push:n.v<6?1:0,turn:0},dt,time);r.b.group.rotation.set(0,fy,fz);}
  updCh(s,dt);if(!ch&&!dlg){if(near){chEl.hidden=false;chEl.textContent="E · hablar con "+near.name;}else chEl.hidden=true;}}
 return{update,interact};}
// ---------- Progreso: monedas, misiones, carreras, tienda, logros, descubrimiento ----------
const SAVE_KEY="costa-libre.v3";
const zd=(k,o)=>k*LEN+o;
const MISSIONS=[
{id:"m01",zone:0,name:"Hora punta",desc:"Alcanza 80 km/h",type:"speed",goal:80,coins:30,rep:30},{id:"m02",zone:0,name:"Demolición urbana",desc:"Derriba 3 farolas, señales o conos",type:"smash",goal:3,coins:40,rep:30},
{id:"m03",zone:1,name:"Show en el puerto",desc:"Aterriza 3 trucos limpios",type:"tricks",goal:3,coins:40,rep:35},{id:"m04",zone:1,name:"Mirador del muelle",desc:"Llega al mirador marcado",type:"poi",d:810,x:9,label:"Mirador del muelle",coins:35,rep:35},
{id:"m05",zone:2,name:"Amigos del campo",desc:"Acaricia 2 animales (E)",type:"pets",goal:2,coins:40,rep:40},{id:"m06",zone:2,name:"Bajada dorada",desc:"Alcanza 100 km/h",type:"speed",goal:100,coins:60,rep:50},
{id:"m07",zone:3,name:"Luciérnagas de oro",desc:"Recoge 6 monedas",type:"coins",goal:6,coins:45,rep:40},{id:"m08",zone:3,name:"Humo de neumático",desc:"Derrapa 4 s en total",type:"drift",goal:4,coins:45,rep:40},
{id:"m09",zone:4,name:"Salto del granero",desc:"Mantente 1,5 s en el aire",type:"air",goal:1.5,coins:60,rep:50},{id:"m10",zone:4,name:"Combo rural",desc:"Gana 300 puntos",type:"points",goal:300,coins:55,rep:45},
{id:"m11",zone:5,name:"Muelle de madera",desc:"Llega al muelle marcado",type:"poi",d:2700,x:-9,label:"Muelle de madera",coins:50,rep:45},{id:"m12",zone:5,name:"Reto en la costa",desc:"Gana un reto de un skater (E)",type:"npc",goal:1,coins:70,rep:55},
{id:"m13",zone:6,name:"Velocidad lunar",desc:"Alcanza 110 km/h",type:"speed",goal:110,coins:80,rep:60},{id:"m14",zone:6,name:"Salto de cráter",desc:"Mantente 1,8 s en el aire",type:"air",goal:1.8,coins:80,rep:60},
{id:"m15",zone:7,name:"Hiperdescenso",desc:"Alcanza 120 km/h",type:"speed",goal:120,coins:100,rep:70},{id:"m16",zone:7,name:"Polvo de estrellas",desc:"Recoge 10 monedas",type:"coins",goal:10,coins:90,rep:65}];
const RACES=[[0,"Descenso Skyline",80,60,["Nico","Lola"]],[2,"Pradera al atardecer",120,70,["Rafa","Yari"]],[3,"Carrera del Bosque",150,80,["Kike","Mía"]],[4,"Camino Rural",180,90,["Toño","Zuri"]],[5,"Costa Veloz",220,100,["Dani","Xime"]],[7,"Salto Galáctico",300,130,["Beto","Luz"]]]
 .map(([k,name,coins,rep,rivals],i)=>({id:"r"+(i+1),zone:k,name,coins,rep,rivals,d0:zd(k,30),d1:zd(k,290),cps:[zd(k,110),zd(k,200)]}));
const SKATES=[{id:"clasica",name:"Clásica",price:0,lvl:1,deck:0xe88739,mods:{},info:"equilibrada"},{id:"callejera",name:"Callejera",price:150,lvl:1,deck:0x2d7880,mods:{accel:1.08,grip:1.1,turn:1.1},info:"ágil"},
{id:"cruiser",name:"Cruiser",price:250,lvl:2,deck:0xc4202a,mods:{roll:.8,turn:.95},info:"rueda mejor"},{id:"longboard",name:"Longboard",price:400,lvl:2,deck:0x3a9a5b,mods:{top:1.08,turn:.85,roll:.75},info:"rápida, gira poco"},
{id:"derrape",name:"Derrapadora",price:500,lvl:3,deck:0xf0f0f0,mods:{grip:.8,turn:1.25},info:"derrapa mucho"},{id:"ligera",name:"Ligera",price:350,lvl:3,deck:0xf1c40f,mods:{accel:1.2,top:.98},info:"arranca fuerte"},
{id:"tierra",name:"Todo terreno",price:450,lvl:3,deck:0x8a6a45,mods:{roll:.7},info:"poco roce"},{id:"descenso",name:"Descenso Pro",price:700,lvl:4,deck:0x222222,mods:{top:1.15,drag:.85,turn:.8},info:"máxima velocidad"},
{id:"lunar",name:"Lunar",price:1100,lvl:5,deck:0x9fb4d8,mods:{top:1.1,accel:1.1},info:"veloz y ágil"},{id:"galactica",name:"Galáctica",price:2000,lvl:6,deck:0xff3df2,mods:{top:1.2,accel:1.2,grip:1.05},info:"la mejor"}];
const ACCS=[{id:"j1",part:"jacket",name:"Chaqueta roja",color:0xc4202a,price:60},{id:"j2",part:"jacket",name:"Chaqueta amarilla",color:0xf1c40f,price:60},{id:"j3",part:"jacket",name:"Chaqueta morada",color:0x7b4fd0,price:80},
{id:"h1",part:"helmet",name:"Casco negro",color:0x222222,price:40},{id:"h2",part:"helmet",name:"Casco azul",color:0x2f6fd0,price:40},{id:"h3",part:"helmet",name:"Casco blanco",color:0xf0f0f0,price:40}];
const defSave=()=>({coins:0,rep:0,zrep:Array(8).fill(0),missions:{},races:{},owned:["clasica"],skate:"clasica",accOwned:[],acc:{},ach:{},collected:[],stats:{tricks:0,smash:0},disc:{}});
function loadSave(){const d=defSave(),j=store.get(SAVE_KEY,null);return j&&typeof j==="object"?{...d,...j,stats:{...d.stats,...(j.stats||{})}}:d;}

function makeProgress(scene,low,fx,player){
 const save=loadSave(),collected=new Set(save.collected),zname=k=>ZONES[k].name;
 let lastS=null,say=()=>{},active=null,race=null,marked=null,tab="misiones",open=false,air=0,drift=0,coinsGot=0,dirty=false,saveT=0,achT=0,hudKey="",curZone=-1,bannerT=0;
 const level=()=>1+Math.floor(Math.sqrt(save.rep/40)),doneCount=()=>Object.keys(save.missions).length,wins=()=>Object.values(save.races).reduce((a,r)=>a+r.wins,0);
 const ACH=[{id:"a1",name:"Primer paso",desc:"Completa 1 misión",ok:()=>doneCount()>=1},{id:"a2",name:"Mensajero",desc:"Completa 5 misiones",ok:()=>doneCount()>=5},{id:"a3",name:"Ganador",desc:"Gana una carrera",ok:()=>wins()>=1},
 {id:"a4",name:"Coleccionista",desc:"Recoge 50 monedas del mundo",ok:()=>collected.size>=50},{id:"a5",name:"Velocidad pura",desc:"Supera 100 km/h",ok:()=>lastS&&lastS.maxSpeed>=100},{id:"a6",name:"Acróbata",desc:"10 trucos limpios",ok:()=>save.stats.tricks>=10},
 {id:"a7",name:"Veterano",desc:"Llega al nivel 5",ok:()=>level()>=5},{id:"a8",name:"Amigo animal",desc:"Acaricia 3 animales",ok:()=>lastS&&(lastS.pets||0)>=3}];
 const addRep=(n,zone)=>{const b=level();save.rep+=n;save.zrep[zone]+=n;dirty=true;if(level()>b)say("¡Nivel "+level()+"! Revisa la tienda");};
 const persist=()=>{save.collected=[...collected];store.set(SAVE_KEY,save);dirty=false;};
 function applySkate(){const sk=SKATES.find(k=>k.id===save.skate)||SKATES[0];Object.assign(mods,{accel:1,roll:1,grip:1,turn:1,top:1,drag:1},sk.mods);player.board.setDeck(sk.deck);}
 function applyAcc(){for(const p of["jacket","helmet"]){const a=ACCS.find(x=>x.id===save.acc[p]);if(a)player.rig.mats[p].color.setHex(a.color);}}
 applySkate();applyAcc();addEventListener("beforeunload",persist);document.addEventListener("visibilitychange",()=>{if(document.hidden)persist();});
 // Monedas
 const rn=rng(777),coins=[];
 for(let k=0;k<NZ;k++){for(let i=0;i<40;i++)coins.push({x:Math.sin(i*.7+k)*2.6,z:-zd(k,20+i*11+rn()*5),lift:i%7===3?1.3:.6,v:1});
  for(let i=0;i<10;i++){const sd=rn()<.5?-1:1;coins.push({x:sd*(k===5?9+rn()*3:18+rn()*50),z:-zd(k,30+rn()*420),lift:.6,v:5,secret:true});}}
 coins.forEach(c=>{c.y=sample(c.x,c.z).h;});
 const coinM=mkInst(new T.TorusGeometry(.28,.07,8,16),new T.MeshStandardMaterial({color:0xffc545,emissive:0x9b4400,emissiveIntensity:.35,metalness:.5,roughness:.3}),coins.length);coinM.count=coins.length;scene.add(coinM);
 coins.forEach((c,i)=>{if(collected.has(i))setInst(coinM,i,0,-9999,0,Q0,0,0,0);else setInst(coinM,i,c.x,c.y+c.lift+.4,c.z,Q0,1,1,1);});touch(coinM);
 // Marcadores
 const cyan=new T.MeshBasicMaterial({color:0x40e0ff,transparent:true,opacity:.35,depthWrite:false});
 for(const r of RACES)for(const sx of[-5.5,5.5]){const b=new T.Mesh(new T.CylinderGeometry(.25,.25,14,8),cyan);b.position.set(sx,sample(sx,-r.d0).h+7,-r.d0);scene.add(b);}
 const poiBeam=new T.Mesh(new T.CylinderGeometry(.4,.4,30,8),new T.MeshBasicMaterial({color:0xff40e0,transparent:true,opacity:.4,depthWrite:false}));poiBeam.visible=false;scene.add(poiBeam);
 const ringMat=new T.MeshBasicMaterial({color:0xffd54a}),rings=[0,1,2].map(()=>{const m=new T.Mesh(new T.TorusGeometry(5,.2,8,32),ringMat);m.visible=false;scene.add(m);return m;});
 const rivals=[0,1].map(()=>{const cone=new T.Mesh(new T.ConeGeometry(.5,1.2,8),new T.MeshBasicMaterial({color:0x40e0ff}));cone.rotation.x=Math.PI;cone.visible=false;
  const sp=new T.Sprite(new T.SpriteMaterial({transparent:true,depthWrite:false,fog:false}));sp.scale.set(2.6,.65,1);sp.visible=false;scene.add(cone,sp);return{cone,sp};});
 const nameTex=t=>canvasTex(256,64,c=>{c.font="bold 34px system-ui";c.textAlign="center";c.fillStyle="#0009";c.fillRect(30,8,196,48);c.fillStyle="#7fe9ff";c.fillText(t,128,45);});
 // UI
 const hud=document.createElement("div");hud.id="mission-hud";hud.className="pn";const btn=document.createElement("button");btn.id="menu-btn";btn.className="bt";btn.textContent="Misiones / Tienda (O)";
 const panel=document.createElement("section");panel.className="sheet";panel.hidden=true;document.body.append(hud,btn,panel);
 function render(){const head=`<div class="mh"><b>Nivel ${level()} · Rep ${save.rep} · Monedas ${save.coins}</b><button class="bt" data-act="close">Cerrar</button></div><div class="tabs">${["misiones","carreras","tienda","logros","diario"].map(t=>`<button class="bt ${tab===t?"on":""}" data-act="tab" data-id="${t}">${t}</button>`).join("")}</div>`;let b="";
  if(tab==="misiones")b=MISSIONS.map(m=>`<div class="row"><span><b>${m.name}</b> · ${zname(m.zone)}<br><small>${m.desc} · +${m.coins} monedas</small></span>${save.missions[m.id]?"✔":active&&active.id===m.id?"Activa":`<button class="bt" data-act="mission" data-id="${m.id}">Activar</button>`}</div>`).join("");
  if(tab==="carreras")b=RACES.map(r=>{const rc=save.races[r.id];return`<div class="row"><span><b>${r.name}</b> · ${zname(r.zone)}<br><small>Mejor: ${rc&&rc.best?rc.best+" s":"—"} · Victorias: ${rc?rc.wins:0} · hasta +${r.coins}</small></span><button class="bt" data-act="mark" data-id="${r.id}">Marcar salida</button></div>`;}).join("");
  if(tab==="tienda")b="<b>Skates</b>"+SKATES.map(k=>{const own=save.owned.includes(k.id);const a=own?(save.skate===k.id?"Equipada":`<button class="bt" data-act="equip" data-id="${k.id}">Equipar</button>`):level()<k.lvl?"Nivel "+k.lvl:`<button class="bt" data-act="buy" data-id="${k.id}">${k.price} monedas</button>`;return`<div class="row"><span><b>${k.name}</b> <small>${k.info}</small></span>${a}</div>`;}).join("")
   +"<br><b>Accesorios</b>"+ACCS.map(a=>{const own=save.accOwned.includes(a.id);const x=own?(save.acc[a.part]===a.id?"Puesto":`<button class="bt" data-act="wear" data-id="${a.id}">Ponerse</button>`):`<button class="bt" data-act="buyacc" data-id="${a.id}">${a.price} monedas</button>`;return`<div class="row"><span>${a.name}</span>${x}</div>`;}).join("");
  if(tab==="logros")b=ACH.map(a=>`<div class="row"><span><b>${a.name}</b><br><small>${a.desc}</small></span>${save.ach[a.id]?"✔ +25":"—"}</div>`).join("");
  if(tab==="diario")b=ZONES.map((z,i)=>{const e=save.disc[i],pct=e?Math.round(e.cells.length/20*100):0;return`<div class="zrow${e?"":" off"}"><span>${e?z.name:"??? Zona sin descubrir"}</span><span>${pct}% · rep ${save.zrep[i]} · misiones ${MISSIONS.filter(m=>m.zone===i&&save.missions[m.id]).length}/2</span><i><b style="width:${pct}%"></b></i></div>`;}).join("");
  panel.innerHTML=head+b;}
 const toggle=v=>{open=v===undefined?!open:v;panel.hidden=!open;if(open)render();};
 btn.addEventListener("click",()=>toggle());addEventListener("keydown",e=>{if(e.code==="KeyO"&&!e.repeat)toggle();});
 panel.addEventListener("click",e=>{const b=e.target.closest("[data-act]");if(!b)return;const id=b.dataset.id;
  switch(b.dataset.act){case"close":toggle(false);return;case"tab":tab=id;break;case"mission":if(lastS)activate(id);break;case"mark":marked=id;say("Salida marcada en el waypoint");break;
   case"equip":save.skate=id;applySkate();dirty=true;break;
   case"buy":{const k=SKATES.find(x=>x.id===id);if(level()<k.lvl)say("Necesitas nivel "+k.lvl);else if(save.coins<k.price)say("Monedas insuficientes");else{save.coins-=k.price;save.owned.push(id);save.skate=id;applySkate();dirty=true;say("Compraste "+k.name);}break;}
   case"buyacc":{const a=ACCS.find(x=>x.id===id);if(save.coins<a.price)say("Monedas insuficientes");else{save.coins-=a.price;save.accOwned.push(id);save.acc[a.part]=id;applyAcc();dirty=true;}break;}
   case"wear":{const a=ACCS.find(x=>x.id===id);save.acc[a.part]=id;applyAcc();dirty=true;break;}}render();});
 function activate(id){const m=MISSIONS.find(x=>x.id===id),s=lastS;if(!m||save.missions[id])return;
  active={...m,base:{score:s.score,coins:coinsGot,pets:s.pets||0,smash:save.stats.smash,tricks:save.stats.tricks,npc:s.npcWins||0}};air=drift=0;poiBeam.visible=m.type==="poi";
  if(poiBeam.visible)poiBeam.position.set(m.x,sample(m.x,-m.d).h+15,-m.d);say("Misión activa: "+m.name);}
 function progress(m,s,zone){if(m.type==="poi"){const d=Math.hypot(s.x-m.x,s.z+m.d);return{text:Math.round(d)+" m",done:d<14};}
  if(zone!==m.zone)return{text:"ve a "+zname(m.zone),done:false};const b=m.base;
  const val={speed:Math.hypot(s.vx,s.vz)*3.6,air,drift,points:Math.max(0,s.score-b.score),coins:coinsGot-b.coins,pets:(s.pets||0)-b.pets,smash:save.stats.smash-b.smash,tricks:save.stats.tricks-b.tricks,npc:(s.npcWins||0)-b.npc}[m.type];
  const dec=m.type==="air"||m.type==="drift";return{text:(dec?val.toFixed(1):Math.round(val))+"/"+m.goal+(m.type==="speed"?" km/h":""),done:val>=m.goal};}
 function completeMission(m,s){save.missions[m.id]=true;save.coins+=m.coins;addRep(m.rep,m.zone);dirty=true;fx.burst(s.x,s.y+1.5,s.z,0xffd54a,24,4);say("Misión completada: "+m.name+" · +"+m.coins+" monedas");active=null;poiBeam.visible=false;}
 function startRace(r){race={r,t:0,cd:3,cp:0,finishZ:-r.d1,cps:r.cps.map(d=>-d),riders:r.rivals.map((n,i)=>({name:n,z:-r.d0,x:i?2.5:-2.5,v:0,skill:.95+Math.random()*.2,fin:null}))};
  [...race.cps,race.finishZ].forEach((z,j)=>{rings[j].position.set(0,sample(0,z).h+5.2,z);rings[j].visible=true;});
  race.riders.forEach((q,i)=>{rivals[i].sp.material.map=nameTex(q.name);rivals[i].sp.material.needsUpdate=true;rivals[i].cone.visible=rivals[i].sp.visible=true;});say("Carrera «"+r.name+"» · prepárate");}
 function endRace(){race=null;rings.forEach(m=>{m.visible=false;});rivals.forEach(v=>{v.cone.visible=v.sp.visible=false;});}
 function finishRace(s){const r=race.r,t=race.t,ahead=race.riders.filter(q=>q.fin!==null&&q.fin<t).length,pos=1+ahead,f=[1,.5,.2][ahead]??.2,gain=Math.round(r.coins*f),rc=save.races[r.id]||(save.races[r.id]={best:null,wins:0});
  if(rc.best===null||t<rc.best)rc.best=+t.toFixed(2);if(pos===1)rc.wins++;save.coins+=gain;addRep(Math.round(r.rep*f),r.zone);dirty=true;fx.burst(s.x,s.y+1.5,s.z,0xffd54a,22,4);
  say("Carrera terminada · puesto "+pos+"/3 · "+t.toFixed(1)+" s · +"+gain+" monedas");endRace();}
 function interact(s,notify){lastS=s;say=notify;if(race){notify("Ya estás en carrera");return true;}for(const r of RACES)if(Math.hypot(s.x,s.z+r.d0)<14){startRace(r);return true;}return false;}
 function target(){if(race)return{x:0,z:race.cp<race.cps.length?race.cps[race.cp]:race.finishZ,label:race.cp<race.cps.length?"Checkpoint":"Meta"};
  if(active&&active.type==="poi")return{x:active.x,z:-active.d,label:active.label};const r=RACES.find(x=>x.id===marked);return r?{x:0,z:-r.d0,label:"Salida: "+r.name}:null;}
 function onMessage(t){if(/Aterrizaje limpio \+/.test(t)){save.stats.tricks++;dirty=true;}if(/Farola derribada|Señal doblada|Conos esparcidos/.test(t)){save.stats.smash++;dirty=true;}}
 function update(s,dt,time,notify){lastS=s;say=notify;const zone=clamp(zIdx(-s.z),0,7);
  for(let i=0;i<coins.length;i++){const c=coins[i];if(collected.has(i)||Math.abs(c.z-s.z)>170)continue;const cy=c.y+c.lift+.4+Math.sin(time*3+i)*.08;
   setInst(coinM,i,c.x,cy,c.z,qAx(0,1,0,time*2+i),1,1,1);
   if(Math.abs(c.x-s.x)<1.3&&Math.abs(c.z-s.z)<1.3&&Math.abs(cy-(s.y+.5))<1.1){collected.add(i);setInst(coinM,i,0,-9999,0,Q0,0,0,0);save.coins+=c.v;coinsGot++;addRep(c.secret?4:1,zIdx(-c.z));dirty=true;fx.burst(c.x,cy,c.z,0xffd54a,8,2);if(c.secret)notify("Moneda secreta +5");}}
  touch(coinM);air=s.grounded?0:air+dt;if(s.drifting)drift+=dt;
  if(zone!==curZone){curZone=zone;$("zone-name").textContent=zname(zone);const e=save.disc[zone]||(save.disc[zone]={cells:[],first:false}),first=!e.first;
   if(first){e.first=true;s.score+=100;dirty=true;}const bn=$("zone-banner");bn.innerHTML=zname(zone)+"<small>"+(first?"Zona descubierta · +100 puntos":"Zona conocida")+"</small>";bn.hidden=false;bannerT=3.2;}
  if(bannerT>0&&(bannerT-=dt)<=0)$("zone-banner").hidden=true;
  {const e=save.disc[zone],cell=Math.min(19,Math.floor((Math.max(0,-s.z)%LEN)/(LEN/20)));if(e&&!e.cells.includes(cell)){e.cells.push(cell);dirty=true;}}
  let line="";
  if(active){const pr=progress(active,s,zone);if(pr.done)completeMission(active,s);else line+="<br><b>"+active.name+"</b>: "+pr.text;}
  if(race){const r=race.r;
   if(race.cd>0){race.cd-=dt;line+="<br>Carrera «"+r.name+"» · "+Math.ceil(race.cd);}
   else{race.t+=dt;race.riders.forEach((q,i)=>{const sm=sample(q.x,q.z);q.v=clamp(q.v+(9.81*sm.nz*.6-.0013*q.v*q.v-.5+1.4*q.skill)*dt,0,30);q.z-=q.v*dt;if(q.fin===null&&q.z<=race.finishZ)q.fin=race.t;
     rivals[i].cone.position.set(q.x,sm.h+2.4,q.z);rivals[i].sp.position.set(q.x,sm.h+3.6,q.z);});
    while(race.cp<race.cps.length&&s.z<=race.cps[race.cp]){notify(Math.abs(s.x)<12?"Checkpoint":"Checkpoint (fuera de ruta)");race.cp++;}
    const pos=1+race.riders.filter(q=>q.fin!==null||q.z<s.z).length;line+="<br>«"+r.name+"» · puesto "+pos+"/3 · CP "+race.cp+"/"+race.cps.length+" · "+race.t.toFixed(1)+" s";
    if(s.z<=race.finishZ)finishRace(s);else if(race.t>100||zone!==r.zone){notify("Carrera cancelada");endRace();}}
   if(race)rings.forEach((m,j)=>{m.visible=j>=race.cp;});}
  else{const nr=RACES.find(r=>Math.hypot(s.x,s.z+r.d0)<14);if(nr)line+="<br>E · iniciar «"+nr.name+"»"+(save.races[nr.id]&&save.races[nr.id].best?" (mejor "+save.races[nr.id].best+" s)":"");}
  const html="Monedas <b>"+save.coins+"</b> · Nv "+level()+" · Rep "+save.rep+line;if(html!==hudKey){hudKey=html;hud.innerHTML=html;}
  if((achT+=dt)>1){achT=0;for(const a of ACH)if(!save.ach[a.id]&&a.ok()){save.ach[a.id]=true;save.coins+=25;dirty=true;notify("Logro: "+a.name+" · +25 monedas");}}
  if((saveT+=dt)>5){saveT=0;if(dirty)persist();}}
 return{update,interact,onMessage,target,toggle,persist,get open(){return open;},save};}
// ---------- p8: arranque, ajustes, audio, QA, entrada y bucle principal ----------
const SETTINGS_KEY="costa-libre.settings.v2",REPORT_KEY="costa-libre.qa.v2",AUTORUN_KEY="costa-libre.qa.autorun",RESET_KEY="costa-libre.reset.next";
const lsGet=k=>{try{return localStorage.getItem(k);}catch(e){return null;}},lsSet=(k,v)=>{try{localStorage.setItem(k,v);}catch(e){}},lsDel=k=>{try{localStorage.removeItem(k);}catch(e){}};
const cfg=Object.assign({quality:"auto",camera:1,master:.7,music:.35,sfx:.8,ambient:.5,touch:"auto",jump:"Space"},store.get(SETTINGS_KEY,{}));
const profile=(function(){const n=navigator,d=window.screen,ua=n.userAgent||"",android=/Android/i.test(ua),
 mobile=android&&(/Mobile/i.test(ua)||Math.min(d.width||1e9,d.height||1e9)<=600),ram=Number.isFinite(n.deviceMemory)?n.deviceMemory:null,cores=Number.isFinite(n.hardwareConcurrency)?n.hardwareConcurrency:null;
 return{android,mobile,ram,cores,low:mobile&&((ram!==null&&ram<=2)||(cores!==null&&cores<=4))};})();
const qaRun=lsGet(AUTORUN_KEY)==="1";
const LOW=qaRun||cfg.quality==="low"||(cfg.quality==="auto"&&profile.low);
const QUAL={low:{ratio:.75,far:174,radius:2,dens:.4},medium:{ratio:1,far:215,radius:3,dens:.7},high:{ratio:1.25,far:265,radius:3,dens:1},ultra:{ratio:1.5,far:300,radius:3,dens:1}};
const startQ=LOW?"low":cfg.quality==="auto"?"high":cfg.quality;
const heapMB=()=>{const n=performance.memory&&performance.memory.usedJSHeapSize;return Number.isFinite(n)?n/1e6:null;};
const statusEl=$("status");

let renderer;
try{renderer=new T.WebGLRenderer({antialias:!LOW,powerPreference:"low-power"});}
catch(e){loadTxt("No se pudo iniciar WebGL. Prueba otro navegador o activa la aceleración gráfica.");return;}
renderer.toneMapping=T.ACESFilmicToneMapping;renderer.toneMappingExposure=1.16;
$("game").append(renderer.domElement);
const scene=new T.Scene();scene.background=new T.Color(0x4f9fe0);scene.fog=new T.FogExp2(0xbcd8e6,.0085);
const camera=new T.PerspectiveCamera(58,1,.1,QUAL[startQ].far);
const hemi=new T.HemisphereLight(0xdcefff,0x6b6b72,1.9),sun=new T.DirectionalLight(0xfff1d0,2.3);sun.position.set(-25,30,12);scene.add(hemi,sun);

// ----- Calidad -----
let emergency=false,paused=true;
function applyQuality(){const mode=emergency?"low":cfg.quality==="auto"?(LOW?"low":"high"):cfg.quality,q=QUAL[mode]||QUAL.high;
 renderer.setPixelRatio(emergency?.6:Math.min(q.ratio,window.devicePixelRatio||1));camera.far=emergency?140:q.far;camera.updateProjectionMatrix();resize();
 document.body.classList.toggle("touch",cfg.touch==="on"||(cfg.touch!=="off"&&(navigator.maxTouchPoints>0||matchMedia("(pointer: coarse)").matches)));}
function resize(){const v=$("game"),w=Math.max(1,v.clientWidth),h=Math.max(1,v.clientHeight);camera.aspect=w/h;camera.fov=camera.aspect<.85?69:58;camera.updateProjectionMatrix();renderer.setSize(w,h,false);}
addEventListener("resize",resize);

// ----- Audio procedural -----
const audio=(function(){let ctx,roll,wind,brake,master,mus,sfx,amb,sf,nextNote=0,note=0;
 function unlock(){try{if(ctx){if(ctx.state!=="running")ctx.resume();return;}const A=window.AudioContext||window.webkitAudioContext;if(!A)return;ctx=new A();
  const bus=d=>{const g=ctx.createGain();g.connect(d);return g;};master=bus(ctx.destination);mus=bus(master);sfx=bus(master);amb=bus(master);
  const b=ctx.createBuffer(1,ctx.sampleRate,ctx.sampleRate),d=b.getChannelData(0);let v=0;for(let i=0;i<d.length;i++){v=(v+.14*(Math.random()*2-1))*.9;d[i]=v;}
  const nz=ctx.createBufferSource();nz.buffer=b;nz.loop=true;
  const path=(dest,hz)=>{const f=ctx.createBiquadFilter();f.type="lowpass";f.frequency.value=hz;const g=bus(dest);g.gain.value=0;nz.connect(f);f.connect(g);return[f,g];};
  const r1=path(sfx,400),r2=path(amb,210),r3=path(sfx,1700);sf=r1[0];roll=r1[1];wind=r2[1];brake=r3[1];nz.start();ctx.resume();}catch(e){}}
 function tone(hz,end,sec,gain,dest,type){if(!ctx||ctx.state!=="running"||!dest)return;const t=ctx.currentTime,o=ctx.createOscillator(),g=ctx.createGain();
  o.type=type||"sine";o.frequency.setValueAtTime(hz,t);o.frequency.exponentialRampToValueAtTime(end,t+sec);g.gain.setValueAtTime(.001,t);g.gain.linearRampToValueAtTime(gain,t+.018);g.gain.exponentialRampToValueAtTime(.001,t+sec);
  o.connect(g);g.connect(dest);o.start(t);o.stop(t+sec);}
 function event(t){if(/Ollie|Badén/.test(t))tone(180,95,.12,.13,sfx,"triangle");else if(/Caída|Choque|Bache|Cuidado/.test(t))tone(120,35,.29,.21,sfx,"triangle");
  else if(/Aterrizaje/.test(t))tone(120,55,.11,.13,sfx,"triangle");else if(/Moneda|Logro|completada|terminada|Nivel|descubierta/.test(t))tone(660,990,.28,.12,sfx,"triangle");
  else if(/Kickflip|Heelflip|Shove|360|Grab/.test(t))tone(480,260,.14,.09,sfx);else if(/Farola|Señal|Conos/.test(t))tone(220,70,.2,.12,sfx,"square");
  else if(/Perro|vaca|Oveja|ciervo|Conejo|alien/i.test(t))tone(400,620,.16,.08,sfx);}
 function update(s,zone,isPaused,dt){if(!ctx||ctx.state!=="running"||!roll)return;const t=ctx.currentTime,sp=Math.hypot(s.vx,s.vz),set=(p,v)=>p.setTargetAtTime(v,t,.075);
  set(master.gain,isPaused?0:cfg.master);set(mus.gain,cfg.music);set(sfx.gain,cfg.sfx);set(amb.gain,cfg.ambient);
  set(roll.gain,s.grounded&&!s.fall?Math.min(.95,sp*.036):0);set(brake.gain,s.drifting?Math.min(.8,sp*.045):0);set(wind.gain,zone===6?.02:.12+Math.min(.55,sp*.013));
  set(sf.frequency,({asphalt:520,dirt:960,grass:280}[s.surface]||420)+sp*13);
  if(!isPaused&&cfg.music>0&&t>=nextNote){const roots=[110,98,130.81,82.41,98,146.83,73.42,110],iv=[1,1.5,1.25,2,1.5,1.125][note++%6],hz=(roots[zone]||110)*iv;tone(hz,hz,.64,.08,mus);nextNote=t+.72;}}
 return{unlock,event,update};})();
addEventListener("pointerdown",audio.unlock);addEventListener("keydown",audio.unlock);

// ----- Estado, mensajes y entrada -----
const s=Phys.create();
let progress=null,sky=null,world=null,traffic=null,animals=null,npcs=null,rig=null,boardObj=null,player=null,tilt=null,shadow=null;
let jump=false,trick=null,cameraMode=0,messageTime=0,qa=null,overlay=false,lastReport=store.get(REPORT_KEY,null),warning="";
const idleMsg=()=>LOW?"Calidad LOW activa · sigue el asfalto hacia el norte":"Sigue el asfalto hacia el norte · O: misiones y tienda · E: interactuar";
function message(text){statusEl.textContent=text;messageTime=2.4;if(progress)progress.onMessage(text);audio.event(text);}
const keys=new Set(),touchKeys=new Set(),supported=new Set(["KeyW","KeyA","KeyS","KeyD","ArrowUp","ArrowDown","ArrowLeft","ArrowRight","ShiftLeft","ShiftRight","Space","Digit1","Digit2","Digit3","Digit4","Digit5","Digit6","KeyC","KeyR","KeyE","KeyM","KeyK","KeyX"]);
const mapKey=c=>c===cfg.jump?"Space":c==="Space"&&cfg.jump!=="Space"?"":c;
const down=(...cs)=>cs.some(c=>keys.has(c)||touchKeys.has(c));
let stickId=null,stickX=0,stickY=0;const stick=$("stick"),knob=$("knob");
function pressed(code){if(paused||(progress&&progress.open))return;
 if(code==="Space")jump=true;if(/^Digit[1-6]$/.test(code))trick=Number(code.slice(5))-1;if(code==="KeyC")cameraMode=1-cameraMode;
 if(code==="KeyM")toggleMap();
 if(code==="KeyR"){Phys.reset(s);jump=false;trick=null;camera.position.set(0,2.8,5);target.set(0,1,-1.5);message("De vuelta al inicio · conservas puntos y monedas");}
 if(code==="KeyE"&&!npcs.interact(s,message)&&!animals.tryPet(s,message))progress.interact(s,message);}
addEventListener("keydown",e=>{if(e.code==="F3"){e.preventDefault();overlay=!overlay;perfEl.hidden=!overlay&&!qa;return;}
 if(e.code==="Escape"){if($("dialog").hidden===false)return;e.preventDefault();if(progress&&progress.open){progress.toggle(false);return;}togglePause();return;}
 const code=mapKey(e.code);if(!code||!supported.has(code)||e.ctrlKey||e.metaKey||e.altKey)return;
 if(e.code==="Space"&&e.target instanceof HTMLButtonElement)return;e.preventDefault();if(!e.repeat&&!keys.has(code))pressed(code);keys.add(code);});
addEventListener("keyup",e=>keys.delete(mapKey(e.code)));
function centerStick(){stickId=null;stickX=stickY=0;knob.style.transform="translate(-50%, -50%)";}
function moveStick(e){if(e.pointerId!==stickId)return;const r=stick.getBoundingClientRect(),rad=r.width*.35,dx=(e.clientX-r.left-r.width/2)/rad,dy=(e.clientY-r.top-r.height/2)/rad,len=Math.hypot(dx,dy),lim=Math.max(1,len),st=clamp((len-.16)/.84,0,1);
 stickX=len?dx/len*st:0;stickY=len?dy/len*st:0;knob.style.transform="translate(calc(-50% + "+dx/lim*rad+"px), calc(-50% + "+dy/lim*rad+"px))";}
stick.addEventListener("pointerdown",e=>{if(stickId!==null)return;stickId=e.pointerId;stick.setPointerCapture(stickId);moveStick(e);});stick.addEventListener("pointermove",moveStick);
for(const n of["pointerup","pointercancel","lostpointercapture"])stick.addEventListener(n,e=>{if(e.pointerId===stickId)centerStick();});
const tbs=[...document.querySelectorAll("[data-control]")],bp=new Map();
for(const b of tbs){const code=b.dataset.control;
 b.addEventListener("pointerdown",e=>{if(bp.has(b))return;e.preventDefault();bp.set(b,e.pointerId);b.setPointerCapture(e.pointerId);touchKeys.add(code);b.classList.add("active");pressed(code);});
 for(const n of["pointerup","pointercancel","lostpointercapture"])b.addEventListener(n,e=>{if(bp.get(b)!==e.pointerId)return;bp.delete(b);touchKeys.delete(code);b.classList.remove("active");});}
function releaseInputs(){keys.clear();touchKeys.clear();bp.clear();tbs.forEach(b=>b.classList.remove("active"));centerStick();jump=false;trick=null;}
addEventListener("blur",releaseInputs);document.addEventListener("visibilitychange",()=>{if(document.hidden){releaseInputs();if(qa){qa=null;warning="Prueba interrumpida. Inicia la prueba de nuevo.";}}});

// ----- Minimapa y HUD -----
const mm=$("minimap"),mctx=mm.getContext("2d");function toggleMap(){mm.hidden=!mm.hidden;$("map-toggle").setAttribute("aria-expanded",String(!mm.hidden));}
$("map-toggle").addEventListener("click",toggleMap);
function drawHUD(){const h=(s.yaw*180/Math.PI+360)%360;$("compass").textContent=["N","NE","E","SE","S","SO","O","NO"][Math.round(h/45)%8]+" · "+String(Math.round(h)%360).padStart(3,"0")+"°";
 const g=(progress&&progress.target())||nextTarget(s.z),dx=g.x-s.x,dz=g.z-s.z,dist=Math.hypot(dx,dz);
 $("waypoint").textContent=(g.label||"Aro de "+g.name)+" · "+Math.round(dist)+" m";$("surface").textContent=({asphalt:"Asfalto",dirt:"Tierra",grass:"Hierba"}[s.surface]||"")+" · máx. "+Math.round(s.maxSpeed)+" km/h";
 if(!mctx||mm.hidden)return;const zi=zIdx(-s.z),m=80,k=.68,road=m-s.x*k;
 mctx.fillStyle="#"+ZONES[zi].ground.toString(16).padStart(6,"0");mctx.fillRect(0,0,160,160);mctx.fillStyle="#0003";mctx.fillRect(0,0,160,160);
 mctx.fillStyle="#ab9270";mctx.fillRect(road-12*k,0,24*k,160);mctx.fillStyle="#48515b";mctx.fillRect(road-6*k,0,12*k,160);mctx.fillStyle="#fcda78";mctx.fillRect(road-.65,0,1.3,160);
 mctx.fillStyle="#fff";for(let q=0;q<=NZ;q++){const y=m+(-q*LEN-s.z)*k;if(y>-2&&y<162)mctx.fillRect(0,y,160,1.5);}
 const edge=Math.max(1,Math.max(Math.abs(dx),Math.abs(dz))*k/66);mctx.beginPath();mctx.arc(m+dx*k/edge,m+dz*k/edge,4.5,0,Math.PI*2);mctx.fillStyle="#fcda78";mctx.fill();
 mctx.save();mctx.translate(m,m);mctx.rotate(s.yaw);mctx.fillStyle="#f4ffff";mctx.beginPath();mctx.moveTo(0,-9);mctx.lineTo(5,6);mctx.lineTo(0,3);mctx.lineTo(-5,6);mctx.closePath();mctx.fill();mctx.restore();
 mctx.fillStyle="#fff";mctx.font="bold 11px system-ui";mctx.fillText("N",7,14);}

// ----- Menú de ajustes, pausa y QA -----
const menu=document.createElement("section");menu.id="menu-main";menu.className="sheet";menu.hidden=true;document.body.append(menu);
const perfEl=document.createElement("output");perfEl.id="perf";perfEl.className="pn";perfEl.hidden=true;document.body.append(perfEl);
const pauseBtn=document.createElement("button");pauseBtn.id="pause-btn";pauseBtn.className="bt";pauseBtn.textContent="Pausa (Esc)";document.body.append(pauseBtn);
const opt=(v,t,cur)=>"<option value=\""+v+"\""+(cur===v?" selected":"")+">"+t+"</option>";
function reportText(){const r=lastReport;if(!r)return"QA / Rendimiento: no hay informe guardado todavía.";
 return["QA / Rendimiento · "+r.date,r.verdict,"FPS medio "+r.fps+" · mín. "+r.min+" · máx. "+r.max,"Cuadro medio "+r.ms+" ms · draw calls pico "+r.calls+" · triángulos pico "+r.tris,
  "Heap JS pico: "+(r.mb===null?"no disponible":r.mb+" MB")+" (no incluye la GPU)"].concat(r.notes).join("\n");}
function renderMenu(){menu.innerHTML="<div class=\"mh\"><b>Costa Libre</b><button class=\"bt\" data-a=\"play\">Jugar</button></div>"
 +"<div class=\"row\"><span>Calidad</span><select data-p=\"quality\">"+["auto","low","medium","high","ultra"].map(v=>opt(v,v,cfg.quality)).join("")+"</select></div>"
 +"<div class=\"row\"><span>Tiempo de cámara</span><input data-p=\"camera\" type=\"range\" min=\".5\" max=\"2\" step=\".1\" value=\""+cfg.camera+"\"></div>"
 +[["master","General"],["music","Música"],["sfx","Efectos"],["ambient","Ambiente"]].map(a=>"<div class=\"row\"><span>"+a[1]+"</span><input data-p=\""+a[0]+"\" type=\"range\" min=\"0\" max=\"1\" step=\".05\" value=\""+cfg[a[0]]+"\"></div>").join("")
 +"<div class=\"row\"><span>Controles táctiles</span><select data-p=\"touch\">"+opt("auto","Automático",cfg.touch)+opt("on","Mostrar",cfg.touch)+opt("off","Ocultar",cfg.touch)+"</select></div>"
 +"<div class=\"row\"><span>Tecla de ollie</span><select data-p=\"jump\">"+opt("Space","Espacio",cfg.jump)+opt("KeyK","K",cfg.jump)+opt("KeyX","X",cfg.jump)+"</select></div>"
 +"<div class=\"row\"><span>Cambiar la calidad base requiere recargar</span><button class=\"bt\" data-a=\"reload\">Aplicar y recargar</button></div>"
 +"<div class=\"row\"><button class=\"bt\" data-a=\"progress\">Misiones / Tienda / Diario</button><button class=\"bt\" data-a=\"overlay\">Métricas (F3)</button></div>"
 +"<div class=\"row\"><button class=\"bt\" data-a=\"test\">Simular test en Galaxy A03 (2 GB)</button><button class=\"bt\" data-a=\"normal\">Salir del perfil QA</button></div>"
 +"<div class=\"row\"><button class=\"bt\" data-a=\"reset\">Reiniciar progreso</button></div><pre id=\"qa-report\">"+reportText()+"</pre>"
 +"<small>Teclas: WASD/flechas · Espacio ollie · Mayús derrape · 1-6 trucos · C cámara · R inicio · E interactuar · O misiones · M mapa · F3 métricas · Esc pausa</small>";}
function setPaused(v){paused=v;menu.hidden=!v;if(v){releaseInputs();renderMenu();}}
function togglePause(){if(qa){qa=null;warning="Prueba interrumpida.";}setPaused(!paused);}
pauseBtn.addEventListener("click",togglePause);
menu.addEventListener("input",e=>{const p=e.target.dataset&&e.target.dataset.p;if(!p)return;cfg[p]=e.target.type==="range"?e.target.valueAsNumber:e.target.value;store.set(SETTINGS_KEY,cfg);if(p==="touch")applyQuality();if(p==="quality")applyQuality();});
menu.addEventListener("click",e=>{const a=e.target.closest("[data-a]");if(!a)return;const act=a.dataset.a;
 if(act==="play")setPaused(false);
 if(act==="reload")location.reload();
 if(act==="progress"){setPaused(false);progress.toggle(true);}
 if(act==="overlay"){overlay=!overlay;perfEl.hidden=!overlay&&!qa;}
 if(act==="test"){lsSet(AUTORUN_KEY,"1");location.reload();}
 if(act==="normal"){lsDel(AUTORUN_KEY);emergency=false;warning="";location.reload();}
 if(act==="reset"&&confirm("¿Borrar misiones, monedas, skates y diario de zonas?")){lsSet(RESET_KEY,"1");location.reload();}});

function qaStart(){qa={warm:2,el:0,n:0,min:0,max:0,calls:0,tris:0,mb:null};overlay=true;perfEl.hidden=false;warning="Calidad auto-ajustada a LOW por rendimiento del dispositivo.";setPaused(false);}
function qaFinish(){const q=qa,fps=q.n/q.el,notes=[];
 if(fps<30)notes.push(fps<25?"FPS <25: reduce geometría visible y resolución.":"FPS <30: aceptable, pero reduce densidad o distancia de visión.");
 if(q.calls>300)notes.push("Draw calls >300: agrupa geometría.");if(q.mb>200)notes.push("Heap JS >200 MB: revisa recursos y cachés.");
 if(q.mb===null)notes.push("Este navegador no informa el heap JS.");if(emergency)notes.push("La resolución bajó durante la prueba por presión de memoria.");if(!notes.length)notes.push("Sin alertas en los umbrales medidos.");
 lastReport={date:new Date().toLocaleString("es"),fps:+fps.toFixed(1),min:q.min,max:q.max,ms:+(1000/fps).toFixed(2),calls:q.calls,tris:q.tris,mb:q.mb===null?null:Math.round(q.mb),notes,
  verdict:fps>=25&&q.calls<=300&&!(q.mb>200)?"APTO según el perfil de prueba":"NO APTO · requiere optimización"};
 console.info("Costa Libre — QA Android Low-End",lastReport);store.set(REPORT_KEY,lastReport);lsDel(AUTORUN_KEY);qa=null;setPaused(true);}
let frames=[],lastHUD=0,lastHeap=0,session=0;
function perfFrame(raw,now){if(document.hidden||paused||!(raw>0))return;session+=raw;const info=renderer.info.render;
 if(now-lastHeap>=1000){lastHeap=now;const mb=heapMB();if(mb!==null){if(qa&&qa.warm<=0)qa.mb=Math.max(qa.mb||0,mb);
   if(mb>300&&!emergency){emergency=true;applyQuality();}if(mb>500)warning="Memoria crítica (>500 MB). Cierra otras pestañas.";else if(mb>300)warning="Heap >300 MB. Resolución reducida.";}}
 if(qa){if(qa.warm>0)qa.warm-=raw;else{qa.el+=raw;qa.n++;const f=Math.round(1/raw);qa.min=qa.n===1?f:Math.min(qa.min,f);qa.max=Math.max(qa.max,f);qa.calls=Math.max(qa.calls,info.calls);qa.tris=Math.max(qa.tris,info.triangles);if(qa.el>=30)qaFinish();}}
 if(!overlay&&!qa)return;frames.push({now,raw});while(frames.length&&frames[0].now<now-60000)frames.shift();if(now-lastHUD<350)return;lastHUD=now;
 const rc=frames.filter(f=>f.now>=now-1000),fps=rc.length/rc.reduce((a,f)=>a+f.raw,0),mn=frames.reduce((a,f)=>Math.min(a,1/f.raw),Infinity),mb=heapMB();perfEl.hidden=false;
 perfEl.textContent=fps.toFixed(0)+" FPS · mín. 60 s "+Math.round(mn)+" · "+info.calls+" calls · "+info.triangles+" tris · "+(mb===null?"heap n/d":mb.toFixed(0)+" MB JS")+" · "+Math.floor(session)+" s"+(qa?" · QA "+Math.ceil(30-qa.el)+" s":"")+(warning?" · "+warning:"");}

// ----- Arranque por fases (muestra progreso y errores) -----
const nextFrame=()=>new Promise(r=>requestAnimationFrame(()=>setTimeout(r,0)));
const target=new T.Vector3(0,1,-1.5),camGoal=new T.Vector3(),camLook=new T.Vector3();
const gradeUp=new T.Vector3(0,1,0),gradeN=new T.Vector3(),grade=new T.Quaternion(),spinQ=new T.Quaternion(),bankQ=new T.Quaternion(),bankAxis=new T.Vector3(0,0,1);
const speedOut=$("speed"),scoreOut=$("score"),coinsOut=$("coins");
async function boot(){
 if(lsGet(RESET_KEY)==="1"){lsDel(RESET_KEY);lsDel(SAVE_KEY);}
 loadTxt("Creando el mundo…");loadBar(10);await nextFrame();
 const Q=QUAL[startQ];world=makeWorld(scene,Q.radius,Q.dens);world.update(s.x,s.z,0);loadBar(45);await nextFrame();
 loadTxt("Creando skater y cielo…");
 player=new T.Group();scene.add(player);tilt=new T.Group();player.add(tilt);boardObj=makeBoard(tilt);const rider=new T.Group();tilt.add(rider);
 rig=makeRig(rider,{jacket:0x157e7e,jeans:0x273650,shoes:0xf5ebd6,skin:0xac6c49,helmet:0xe9a144});
 shadow=new T.Mesh(new T.CircleGeometry(1,28),new T.MeshBasicMaterial({color:0x222836,transparent:true,opacity:.24,depthWrite:false}));scene.add(shadow);
 sky=makeSky(scene,camera,LOW);sky.update(0,camera,{scene,hemi,sun,water:world.water,low:LOW},0);loadBar(60);await nextFrame();
 loadTxt("Creando tráfico, animales y skaters…");const fx=makeFX(scene);
 traffic=makeTraffic(scene,LOW);animals=makeAnimals(scene,LOW,fx);npcs=makeNPCs(scene,LOW,fx);loadBar(85);await nextFrame();
 loadTxt("Cargando misiones y progreso…");progress=makeProgress(scene,LOW,fx,{board:boardObj,rig});loadBar(100);
 $("qa-state").textContent=(LOW?"LOW":"Normal")+(qaRun?" · modo QA":"")+(profile.ram?" · "+profile.ram+" GB":"");
 applyQuality();camera.position.set(0,2.8,5);camera.lookAt(target);statusEl.textContent=idleMsg();
 await nextFrame();const ld=$("load");if(ld)ld.hidden=true;window.__clStarted=true;
 setPaused(true);if(qaRun)qaStart();
 requestAnimationFrame(tick);}

// ----- Bucle principal -----
const STEP=1/120;let prev=performance.now(),carry=0,uiT=0,ctxLost=false,qaT=0;
renderer.domElement.addEventListener("webglcontextlost",e=>{e.preventDefault();ctxLost=true;releaseInputs();statusEl.textContent="WebGL interrumpido. Si no se recupera, recarga la página.";});
renderer.domElement.addEventListener("webglcontextrestored",()=>{ctxLost=false;message("WebGL recuperado");});
function tick(now){requestAnimationFrame(tick);const raw=Math.max(0,(now-prev)/1000),dt=Math.min(.05,raw);prev=now;if(ctxLost||document.hidden){carry=0;return;}
 const time=now/1000,zone=zIdx(-s.z),isPaused=paused||progress.open;
 if(isPaused){carry=0;audio.update(s,zone,true,dt);renderer.render(scene,camera);return;}
 carry+=dt;
 let turn=clamp(Number(down("KeyD","ArrowRight"))-Number(down("KeyA","ArrowLeft"))+stickX,-1,1),push=clamp(Number(down("KeyW","ArrowUp"))-Number(down("KeyS","ArrowDown"))-stickY,-1,1);
 if(qa){const want=-clamp(s.x*.05,-.4,.4);turn=clamp((want-s.yaw)*2,-1,1);push=1;qaT+=dt;if(s.grounded&&qaT>3.5){qaT=0;jump=true;if(Math.random()<.5)trick=Math.floor(Math.random()*6);}}
 while(carry>=STEP){Phys.step(s,{turn,push,jump,trick,drift:down("ShiftLeft","ShiftRight")},STEP,message);jump=false;trick=null;carry-=STEP;}
 world.update(s.x,s.z,time);const loc=sample(s.x,s.z);
 player.position.set(s.x,s.y,s.z);gradeN.set(s.grounded?-loc.nx:0,1,s.grounded?-loc.nz:0).normalize();grade.setFromUnitVectors(gradeUp,gradeN);
 spinQ.setFromAxisAngle(gradeUp,-s.yaw);bankQ.setFromAxisAngle(bankAxis,s.fall?Math.sin(Math.PI*s.fall/.95)*1.37:0);player.quaternion.copy(grade).multiply(spinQ).multiply(bankQ);
 const bg=boardObj.group;bg.rotation.set(0,0,0);tilt.rotation.set(0,0,0);
 if(s.trick){const id=s.trick.id,pr=s.trick.time/TRICKS[id].duration,a=pr*Math.PI*2;
  if(id===0)bg.rotation.z=a;else if(id===1)bg.rotation.z=-a;else if(id===2)bg.rotation.y=a;else if(id===3)tilt.rotation.y=a;else if(id===4)bg.rotation.x=-.15*Math.sin(Math.PI*pr);else bg.rotation.x=-.3*Math.sin(Math.PI*pr);}
 else if(!s.grounded)bg.rotation.x=-.2*clamp(s.vy/5.2,-1,1);
 const sm=1-Math.exp(-9*dt);rig.group.parent.rotation.z+=(-turn*(s.drifting?.22:.105)-rig.group.parent.rotation.z)*sm;
 rig.animate(s,{push,turn},dt,time);
 const alt=Math.max(0,s.y-loc.h);shadow.position.set(s.x,loc.h+.025,s.z);gradeN.set(-loc.nx,1,-loc.nz).normalize();shadow.quaternion.setFromUnitVectors(bankAxis,gradeN);
 shadow.scale.set(.55+alt*.18,.35+alt*.15,1);shadow.material.opacity=.24/(1+alt);
 const night=sky.update(-s.z,camera,{scene,hemi,sun,water:world.water,low:LOW},time);
 traffic.update(s,dt,time,message,night);animals.update(s,dt,time,message);npcs.update(s,dt,time,message);progress.update(s,dt,time,message);
 const dist=cameraMode?7.4:4.8,fx_=Math.sin(s.yaw),fz_=-Math.cos(s.yaw),cx=s.x-fx_*dist,cz=s.z-fz_*dist;
 camGoal.set(cx,Math.max(s.y+(cameraMode?4.7:2.6),sample(cx,cz).h+1.3),cz);camLook.set(s.x+fx_*1.6,s.y+.95,s.z+fz_*1.6);
 camera.position.lerp(camGoal,1-Math.exp(-6*cfg.camera*dt));camera.position.y=Math.max(camera.position.y,sample(camera.position.x,camera.position.z).h+.5);
 target.lerp(camLook,1-Math.exp(-10*dt));camera.lookAt(target);if(traffic.shake>.002)camera.position.y+=traffic.shake*Math.sin(now*.07);
 if(messageTime>0){messageTime-=dt;if(messageTime<=0)statusEl.textContent=idleMsg();}
 uiT+=dt;if(uiT>=.08){uiT=0;speedOut.value=String(Math.round(Math.hypot(s.vx,s.vz)*3.6));scoreOut.value=String(s.score);coinsOut.value=String(progress.save.coins);drawHUD();}
 audio.update(s,zone,false,dt);renderer.render(scene,camera);perfFrame(raw,now);}

applyQuality();
boot().catch(e=>{loadTxt("Error al iniciar: "+(e&&e.message?e.message:e));console.error(e);});
})();
