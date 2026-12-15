/* Full-precision atlas geometry and rendering, isolated from the UI thread. */
'use strict';
const scope=typeof self==='object'?self:globalThis;
let atlas=null,canvas=null,forceRecorder=false;
function decodeAtlas(buffer,onPoint=null){
  const b=new Uint8Array(buffer),dv=new DataView(b.buffer,b.byteOffset,b.byteLength);
  if(new TextDecoder().decode(b.subarray(0,8))!=='ATLAS14\0')throw new Error('Invalid atlas header');
  const headerSize=dv.getUint32(8,true),meta=JSON.parse(new TextDecoder().decode(b.subarray(12,12+headerSize)));
  let at=12+headerSize;
  const commandCount=dv.getUint32(at,true),codeCount=dv.getUint32(at+4,true),floatCount=dv.getUint32(at+8,true);
  const commands=at+12,codes=commands+commandCount*4,floats=codes+codeCount*4;
  if(floats+floatCount*8!==b.length||codeCount!==meta.points*2)throw new Error('Truncated atlas');
  let ci=0,pi=0,fi=0,point=0,hash=2166136261,lastInteger=0;
  const xy=new Float64Array(meta.points*2),records=[];
  const command=()=>{if(ci>=commandCount)throw new Error('Invalid path');return dv.getUint32(commands+4*ci++,true)};
  function component(previous,scale){
    const i=pi++;
    const code=(b[codes+i]|b[codes+codeCount+i]<<8|b[codes+2*codeCount+i]<<16|b[codes+3*codeCount+i]<<24)>>>0;
    if(code){
      const z=code-1,n=previous+((z>>>1)^-(z&1));
      hash=Math.imul(hash^(n>>>0),16777619)>>>0;
      lastInteger=n;return n/scale;
    }
    const offset=floats+fi++*8;
    hash=Math.imul(hash^dv.getUint32(offset,true),16777619)>>>0;
    hash=Math.imul(hash^dv.getUint32(offset+4,true),16777619)>>>0;
    lastInteger=previous;return dv.getFloat64(offset,true);
  }
  for(let id=0;id<meta.paths;id++){
    const type=command(),style=command(),ringCount=command(),rings=[];
    let minX=Infinity,minY=Infinity,maxX=-Infinity,maxY=-Infinity;
    for(let r=0;r<ringCount;r++){
      const scale=10**command(),length=command(),start=point;
      let prevX=0,prevY=0,rMinX=Infinity,rMinY=Infinity,rMaxX=-Infinity,rMaxY=-Infinity;
      for(let j=0;j<length;j++){
        const lon=component(prevX,scale);prevX=lastInteger;const lat=component(prevY,scale);prevY=lastInteger;
        if(onPoint)onPoint(lon,lat);
        const x=lon/360+.5,sin=Math.sin(Math.max(-85.0511287798,Math.min(85.0511287798,lat))*Math.PI/180);
        const y=.5-Math.log((1+sin)/(1-sin))/(4*Math.PI);
        xy[point*2]=x;xy[point*2+1]=y;point++;
        rMinX=Math.min(rMinX,x);rMaxX=Math.max(rMaxX,x);rMinY=Math.min(rMinY,y);rMaxY=Math.max(rMaxY,y);
      }
      rings.push({start,length,minX:rMinX,minY:rMinY,maxX:rMaxX,maxY:rMaxY});
      minX=Math.min(minX,rMinX);minY=Math.min(minY,rMinY);maxX=Math.max(maxX,rMaxX);maxY=Math.max(maxY,rMaxY);
    }
    records.push({type,style,rings,minX,minY,maxX,maxY});
  }
  if(ci!==commandCount||pi!==codeCount||fi!==floatCount||point!==meta.points||hash!==meta.checksum)throw new Error('Geometry integrity mismatch');
  return {meta,xy,records};
}
function intersects(a,b){return a.minX<=b.maxX&&a.maxX>=b.minX&&a.minY<=b.maxY&&a.maxY>=b.minY}
function railWidth(zoom){
  if(zoom<=3)return .9;
  if(zoom<=5)return .9+(zoom-3)*.3;
  if(zoom<6)return 1.5+(zoom-5)*.4;
  if(zoom<7)return 1.9+(zoom-6)*.3;
  return 2.2;
}
// Уровни детализации контуров: на мелком масштабе миллионы точек сливаются в одну —
// рисуем только те, что отстоят от предыдущей хотя бы на полпикселя этого масштаба.
const LOD_ZOOMS=[4,5.5,7,8.5];
function lodLevel(zoom){const i=LOD_ZOOMS.findIndex(z=>zoom<=z);return i<0?LOD_ZOOMS.length:i}
function cachedPolygon(record,level=LOD_ZOOMS.length){
  record.paths||(record.paths=[]);
  if(record.paths[level])return record.paths[level];
  const path=new Path2D(),tol=level<LOD_ZOOMS.length?.5/(256*2**LOD_ZOOMS[level]):0;
  for(const ring of record.rings){
    if(tol&&ring.maxX-ring.minX<tol*2&&ring.maxY-ring.minY<tol*2)continue;   // островок меньше пикселя
    const first=ring.start*2;let lx=atlas.xy[first],ly=atlas.xy[first+1];path.moveTo(lx,ly);
    for(let i=1;i<ring.length;i++){
      const p=(ring.start+i)*2,x=atlas.xy[p],y=atlas.xy[p+1];
      if(tol&&i<ring.length-1&&Math.abs(x-lx)<tol&&Math.abs(y-ly)<tol)continue;
      path.lineTo(x,y);lx=x;ly=y;
    }
    path.closePath();
  }
  return record.paths[level]=path;
}
function clipRing(input,rect){
  let points=input;
  for(let edge=0;edge<4&&points.length;edge++){
    const out=new Float64Array(points.length*2+8);let size=0;
    let ax=points[points.length-2],ay=points[points.length-1];
    const axis=edge<2?0:1,limit=edge===0?rect.minX:edge===1?rect.maxX:edge===2?rect.minY:rect.maxY;
    const inside=(x,y)=>(edge===0||edge===2)?(axis?y:x)>=limit:(axis?y:x)<=limit;
    let wasInside=inside(ax,ay);
    for(let i=0;i<points.length;i+=2){
      const bx=points[i],by=points[i+1],isInside=inside(bx,by);
      if(isInside!==wasInside){
        const t=(limit-(axis?ay:ax))/((axis?by:bx)-(axis?ay:ax));
        out[size++]=axis?ax+t*(bx-ax):limit;out[size++]=axis?limit:ay+t*(by-ay);
      }
      if(isInside){out[size++]=bx;out[size++]=by}
      ax=bx;ay=by;wasInside=isInside;
    }
    points=out.subarray(0,size);
  }
  return points;
}
class Recorder {
  constructor(minStep=0){this.operations=[];this.path=[];this.globalAlpha=1;this.dash=[];this.minStep=minStep}
  beginPath(){this.path=[];this.encoded=null;this.endX=this.endY=this.lastX=this.lastY=undefined}
  flush(){if(this.endX!==undefined&&(this.endX!==this.lastX||this.endY!==this.lastY)){this.path.push(1,this.endX,this.endY);this.lastX=this.endX;this.lastY=this.endY}}
  moveTo(x,y){this.flush();this.path.push(0,x,y);this.lastX=this.endX=x;this.lastY=this.endY=y}
  lineTo(x,y){this.endX=x;this.endY=y;if(!this.minStep||Math.hypot(x-this.lastX,y-this.lastY)>=this.minStep){this.path.push(1,x,y);this.lastX=x;this.lastY=y}}
  closePath(){this.path.push(2,0,0)}
  setLineDash(dash){this.dash=dash}
  fill(){this.operations.push({points:(this.encoded||(this.encoded=new Float32Array(this.path))),fill:this.fillStyle,alpha:this.globalAlpha})}
  stroke(){this.flush();this.operations.push({points:(this.encoded||(this.encoded=new Float32Array(this.path))),stroke:this.strokeStyle,width:this.lineWidth,dash:this.dash,alpha:this.globalAlpha})}
}
function paint(view){
  const start=performance.now(),size=256*2**view.zoom;
  const rect={minX:view.x/size,minY:view.y/size,maxX:(view.x+view.width)/size,maxY:(view.y+view.height)/size};
  let canBitmap=typeof OffscreenCanvas==='function'&&!forceRecorder&&!view.linesOnly;
  let ctx;
  if(canBitmap){
    if(!canvas)canvas=new OffscreenCanvas(1,1);
    canvas.width=Math.ceil(view.width*view.dpr);canvas.height=Math.ceil(view.height*view.dpr);
    ctx=canvas.getContext('2d',{alpha:false});
    if(ctx)ctx.setTransform(view.dpr,0,0,view.dpr,0,0);else{canBitmap=false;forceRecorder=true}
  }
  if(!canBitmap)ctx=new Recorder();
  if(!view.linesOnly){ctx.fillStyle=atlas.meta.water;ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(view.width,0);ctx.lineTo(view.width,view.height);ctx.lineTo(0,view.height);ctx.closePath();ctx.fill()}
  ctx.lineJoin='round';ctx.lineCap='round';
  const visible=atlas.records.filter(record=>intersects(record,rect));
  let drawnPoints=0;
  for(const record of visible){
    if(record.type>1||view.linesOnly)continue;
    const country=record.type===0?atlas.meta.countries[record.style]:null;
    if(canBitmap && view.zoom<=10 && typeof Path2D==='function'){
      const path=cachedPolygon(record,lodLevel(view.zoom));
      ctx.setTransform(view.dpr*size,0,0,view.dpr*size,-view.x*view.dpr,-view.y*view.dpr);
      ctx.fillStyle=country?country.c:atlas.meta.water;ctx.globalAlpha=1;ctx.fill(path,'evenodd');
      if(country){ctx.strokeStyle=country.detailed===false?'#929292':country.c;ctx.lineWidth=(country.detailed===false?.45:.65)*(view.strokeScale||1)/size;ctx.setLineDash([]);ctx.stroke(path)}
      ctx.setTransform(view.dpr,0,0,view.dpr,0,0);
      continue;
    }
    ctx.beginPath();
    for(const ring of record.rings){
      if(!intersects(ring,rect))continue;
      const original=atlas.xy.subarray(ring.start*2,(ring.start+ring.length)*2);
      const contained=ring.minX>=rect.minX&&ring.maxX<=rect.maxX&&ring.minY>=rect.minY&&ring.maxY<=rect.maxY;
      const points=contained?original:clipRing(original,rect);
      if(points.length<6)continue;
      ctx.moveTo(points[0]*size-view.x,points[1]*size-view.y);
      for(let i=2;i<points.length;i+=2)ctx.lineTo(points[i]*size-view.x,points[i+1]*size-view.y);
      ctx.closePath();drawnPoints+=points.length/2;
    }
    ctx.fillStyle=country?country.c:atlas.meta.water;ctx.globalAlpha=1;ctx.fill('evenodd');
    if(country){ctx.strokeStyle=country.detailed===false?'#929292':country.c;ctx.lineWidth=(country.detailed===false?.45:.65)*(view.strokeScale||1);ctx.setLineDash([]);ctx.stroke()}
  }
  const groups=new Map();
  const extra=view.vectorLines&&view.zoom>=4?.25:0;
  const lineRect={minX:rect.minX-(rect.maxX-rect.minX)*extra,minY:rect.minY-(rect.maxY-rect.minY)*extra,maxX:rect.maxX+(rect.maxX-rect.minX)*extra,maxY:rect.maxY+(rect.maxY-rect.minY)*extra};
  const lineRecords=view.vectorLines?atlas.records.filter(record=>record.type>=2&&intersects(record,lineRect)):visible;
  for(const record of lineRecords){
    if(view.omitLines||record.type<2||record.type===3||(record.type===2&&(view.styleZoom??view.zoom)<5))continue;
    const key=record.type+':'+record.style;
    if(!groups.has(key))groups.set(key,[]);groups.get(key).push(record);
  }
  function lines(record,ctx,rect=lineRect){
    for(const ring of record.rings){
      if(ring.minX>=rect.minX&&ring.maxX<=rect.maxX&&ring.minY>=rect.minY&&ring.maxY<=rect.maxY){
        const first=ring.start*2;ctx.moveTo(atlas.xy[first]*size-view.x,atlas.xy[first+1]*size-view.y);
        for(let i=1;i<ring.length;i++){const p=(ring.start+i)*2;ctx.lineTo(atlas.xy[p]*size-view.x,atlas.xy[p+1]*size-view.y)}
        drawnPoints+=ring.length;continue;
      }
      let lastX=NaN,lastY=NaN;
      for(let i=1;i<ring.length;i++){
        const a=(ring.start+i-1)*2,b=a+2,ax=atlas.xy[a],ay=atlas.xy[a+1],bx=atlas.xy[b],by=atlas.xy[b+1];
        let low=0,high=1,valid=true;
        const dx=bx-ax,dy=by-ay;
        const p=[-dx,dx,-dy,dy],q=[ax-rect.minX,rect.maxX-ax,ay-rect.minY,rect.maxY-ay];
        for(let side=0;side<4;side++){
          if(p[side]===0){if(q[side]<0){valid=false;break}}
          else{const t=q[side]/p[side];if(p[side]<0)low=Math.max(low,t);else high=Math.min(high,t);if(low>high){valid=false;break}}
        }
        if(!valid){lastX=lastY=NaN;continue}
        const x1=(ax+low*dx)*size-view.x,y1=(ay+low*dy)*size-view.y;
        const x2=(ax+high*dx)*size-view.x,y2=(ay+high*dy)*size-view.y;
        if(x1!==lastX||y1!==lastY)ctx.moveTo(x1,y1);
        ctx.lineTo(x2,y2);lastX=x2;lastY=y2;drawnPoints++;
      }
    }
  }
  const vectorLines=[];
  for(const records of groups.values()){
    const first=records[0],ink=view.vectorLines?new Recorder(view.zoom<9?.4:0):ctx;ink.beginPath();
    for(const record of records)lines(record,ink);
    {const ctx=ink;
    if(first.type===2){ctx.strokeStyle=atlas.meta.water;ctx.lineWidth=view.strokeScale||1;ctx.globalAlpha=.9;ctx.setLineDash([])}
    else{
      const road=Math.floor(first.style/3),kind=first.style%3,ferry=kind===1;
      const styleZoom=view.styleZoom??view.zoom;
      const w=railWidth(styleZoom);
      ctx.strokeStyle=ferry?'#94c2d6':atlas.meta.colors[road];
      const otherScale=road===atlas.meta.roads.length-1?.6+.4*Math.max(0,Math.min(1,styleZoom-6)):1;
      ctx.lineWidth=ferry?1.1:kind===2?Math.max(2.4,w):w*otherScale;
      ctx.lineWidth*=view.strokeScale||1;
      ctx.globalAlpha=ferry?1:.8+.2*Math.max(0,Math.min(1,styleZoom-4));ctx.setLineDash(ferry?[6*(view.strokeScale||1),7*(view.strokeScale||1)]:[]);
    }
    ctx.stroke();
    }
    if(view.vectorLines){
      for(const op of ink.operations){
        op.kind=first.type===2?'river':first.style%3===1?'ferry':first.style%3===2?'bridge':'rail';
        op.other=first.type===4&&Math.floor(first.style/3)===atlas.meta.roads.length-1;
        vectorLines.push(op);
      }
    }
  }
  const frameView=view.vectorLines?{...view,vectorBounds:{x:lineRect.minX*size,y:lineRect.minY*size,width:(lineRect.maxX-lineRect.minX)*size,height:(lineRect.maxY-lineRect.minY)*size}}:view;
  const result={type:'frame',id:view.id,global:!!view.global,view:frameView,vectorLines,ms:performance.now()-start,drawnPoints};
  const vectors=vectorLines.map(op=>op.points.buffer);
  if(view.linesOnly)scope.postMessage(result,vectors);
  else if(canBitmap){
    let bitmap;
    try{bitmap=canvas.transferToImageBitmap()}
    catch(error){                                   // не хватило памяти под кадр: тот же кадр почётче не нужен
      canvas=null;if(view.dpr>1)return paint({...view,dpr:1});throw error;
    }
    scope.postMessage({...result,bitmap},[bitmap,...vectors])}
  else{const operations=ctx.operations;scope.postMessage({...result,operations},[...new Set([...operations.map(op=>op.points.buffer),...vectors])])}
}
async function unpack(buffer,encrypted,key){
  let data=buffer;
  if(encrypted){
    const bytes=Uint8Array.from(atob(key.replace(/-/g,'+').replace(/_/g,'/')),c=>c.charCodeAt(0));
    const ck=await crypto.subtle.importKey('raw',bytes,'AES-GCM',false,['decrypt']);
    data=await crypto.subtle.decrypt({name:'AES-GCM',iv:new Uint8Array(buffer,0,12)},ck,buffer.slice(12));
  }
  if(typeof DecompressionStream==='function')return new Response(new Blob([data]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
  if(!scope.fflate)importScripts('fflate-0.8.2.js');
  return scope.fflate.gunzipSync(new Uint8Array(data)).buffer;
}
scope.onmessage=async event=>{
  const message=event.data;
  try{
    if(message.type==='init'){
      forceRecorder=!!message.forceRecorder;
      scope.postMessage({type:'phase',text:'Подготавливаем всю карту…'});
      const start=performance.now();
      const plain=await unpack(message.buffer,message.encrypted,message.key);atlas=decodeAtlas(plain);
      if(!forceRecorder && typeof OffscreenCanvas==='function' && typeof Path2D==='function'){
        for(const record of atlas.records)if(record.type<2)cachedPolygon(record,0);   // остальные уровни — по мере надобности
      }
      atlas.meta.usedRoads=[...new Set(atlas.records.filter(r=>r.type===4).map(r=>Math.floor(r.style/3)))];
      scope.postMessage({type:'ready',meta:atlas.meta,decodeMs:performance.now()-start});
      const world=256*2**message.globalView.zoom;
      const bounds=atlas.records.reduce((b,r)=>({minX:Math.min(b.minX,r.minX),minY:Math.min(b.minY,r.minY),maxX:Math.max(b.maxX,r.maxX),maxY:Math.max(b.maxY,r.maxY)}),{minX:1,minY:1,maxX:0,maxY:0});
      const globalView={...message.globalView,x:Math.floor(bounds.minX*world)-2,y:Math.floor(bounds.minY*world)-2,width:Math.ceil((bounds.maxX-bounds.minX)*world)+4,height:Math.ceil((bounds.maxY-bounds.minY)*world)+4,styleZoom:3,strokeScale:2**(message.globalView.zoom-3),omitLines:true};
      if(!message.preRenderedGlobal)paint(globalView);
      paint(message.view);
    }else if(message.type==='view'&&atlas)paint(message.view);
  }catch(error){scope.postMessage({type:'error',message:error.message,frame:message.type==='view'})}
};
if(typeof module==='object')module.exports={decodeAtlas,clipRing,railWidth};
