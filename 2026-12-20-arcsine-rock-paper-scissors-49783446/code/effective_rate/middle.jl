# Middle part of the contour: l on the ray arg l=55 deg, RHO0<=|l|<=0.8, then on the segment from 0.8e^{i55} to e^{i45} (z=-i), in both charts
# (chart 1: l itself; chart 2: l=1/conj(l_true), i.e. z -> -conj z).  Absolute values inside the V-integral and the sum over m.
isdefined(Main,:RHO0) || include("near1.jl")
using Serialization
const Wp=cisd(45.0); const CC=civ(0.4400,0.4540)
"p^k for p=(1-w)/(1+w), using |p^k|<=max|p|^k when that is better"
function pk(p::Disk,k::Int,lm::Float64)
    k==0 && return o; r=p; res=nothing; n=k
    while n>0; if isodd(n); res= res===nothing ? r : res*r; end; n>>=1; n>0 && (r=r*r); end
    b=exp(max(k*lm,-600.0))*(1+1e-9); (b<res.r || !isfinite(res.r)) ? ball(b) : res
end
"w and w^2 at (l,t); big=true: the argument s is 1/t"
function ww(l2,l4,s,big)
    a=1+l4; s2=s*s; w2= big ? (2*l2*s2+a)*inv(a*s2+2*l2) : (2*l2+s2*a)*inv(a+2*l2*s2); w=sqrt(w2); w,w*w
end
"enclosures for (I_A/theta, I_B/theta) in chart 1 and chart 2; theta=V (|t|<=1) or 1/V (|t|>=1)"
function ints(l::Disk,m::Int,s::Disk,big::Bool,pre)
    (l2,l4,rt,lam,zp)=pre; s2=s*s; w,w2=ww(l2,l4,s,big); iw=inv(1+w); p=2*iw-1; lm=pmaxlog(w); pm=pk(p,m,lm); p2m=pm*pm; P1=pk(p,m-1,lm); P2=p2m*p; ka=l*inv(w)
    iD=inv((1+P2)+ka*(1-P2)); X=lam*(2m-1)/2; Xp=lam*(2m+3)/2; q=exp(-(2*X)); pp=exp(-Xp); qp=pp*pp; sg=isodd(m) ? -1 : 1; il2=inv(1-l2)
    if !big
        V=s*inv(l); V2=V*V; dX=inv((1+q)^2+V2*(1-q)^2); dXp=inv((1+qp)^2+V2*(1-qp)^2); iV=inv(1+V2); R=(1+l2*s2)*inv(1+s2)^2; K=V2*iV*dX
        kE=ka*(1+V2)*(1+l2)*il2*inv(1-s2); BR=((1+V2)*il2*(1+qp)-2*V2*inv(rt)*pp)*dXp; b1=iV*(1+l2*s2)*inv((1-s2)*(1+s2)); g=l2+s2; gq=g*inv(1+s2); b2=V2*iV; Rg=R*g; RR=R
    else
        v=l*s; v2=v*v; dX=inv(v2*(1+q)^2+(1-q)^2); dXp=inv(v2*(1+qp)^2+(1-qp)^2); iV=inv(1+v2); R=s2*(s2+l2)*inv(1+s2)^2; K=iV*dX
        kE=ka*(1+l2*s2)*(1+l2)*il2*inv(l2*(s2-1)); BR=((1+v2)*il2*(1+qp)-2*inv(rt)*pp)*dXp; b1=iV*s2*(s2+l2)*inv((s2-1)*(s2+1)); gq=(l2*s2+1)*inv(1+s2); b2=iV; Rg=(s2+l2)*(l2*s2+1)*inv(1+s2)^2; RR=R
    end
    E1=exp(-(lam*(m-1)))*(1-exp(-(2*lam*m))); w2f=(1+w2)*iw; tp=2*inv(DPI)
    A1=tp*zp*K*2*E1*R*(w2f*inv(w))*(((1-p2m)+ka*(1+p2m)+2*kE*pm)*iD)
    B1=tp*inv(zp)*rt*inv(l)*b1*((1+l)*2*iw*pm*iD)*2*pp*BR
    A2=tp*zp*K*2*E1*R*w2f*(((1+p2m)+ka*(1-p2m)+2*sg*gq*inv(1+l2)*(1-l2)*(w2f*iw)*P1)*iD)
    B2=2*(1+l2)*inv(rt)*b2*zp*zp*(w2f*iw)*P1*2*(1+l)*iw*iD*2*pp*dXp*(-sg*il2*(1-qp)*Rg+2*pp*l*inv(rt)*RR)*inv(DPI)
    mag(A1),mag(B1),mag(A2),mag(B2)
end
pre(l)=(l2=l*l; l4=l2*l2; rt=sqrt(1-l2); (l2,l4,rt,log((1+l)*inv(1-l)),(1-l2)*inv(1+l2)))
const TMAX=8.0
function tint(l,m,p,big,k,hh,depth=0)          # int over the u-cell [k hh,(k+1) hh] of |I| (u=log|t| or log|1/t|)
    s=rexp((k+0.5)*hh)*cisd(big ? -AL : AL)*Disk(1+0im,(exp(hh/2)-1)*UP); d=nothing
    try; d=ints(l,m,s,big,p); catch er; (er isa Undefined && depth<9) || rethrow(); end
    if d===nothing || (depth<4 && maximum(d)>4.0/m)
        a=tint(l,m,p,big,2k,hh/2,depth+1); b=tint(l,m,p,big,2k+1,hh/2,depth+1); return a.+b
    end
    th=exp((k+1)*hh)*(big ? mag(l) : 1/mig(l)); d.*(hh*th*1.0001)
end
"sum over m<=MM of the four integrals at the l-cell; the ends |log|t||>TMAX are included when ends=true (I/theta on a disk around 0)"
function Smid(l::Disk;hh=0.1,tmax=TMAX,ends=true)
    p=pre(l); a=real(p[4].c)-p[4].r; MM=min(400,ceil(Int,14/a)+3); S=(0.0,0.0,0.0,0.0)
    for m in 1:MM, big in (false,true)
        for k in round(Int,-tmax/hh):-1; S=S.+tint(l,m,p,big,k,hh); end
        ends || continue; d=ints(l,m,ball(exp(-tmax)),big,p); S=S.+d.*(exp(-tmax)*(big ? mag(l) : 1/mig(l))*1.0001)
    end
    F,lo= ends ? Sfar(l,MM) : Sfar(l,MM;kmin=round(Int,-tmax/hh),withends=false); S=S.+F.*(exp(-lo*MM)/(-expm1(-lo))*1.001)          # all m>MM
    S,MM,a
end
polys(l)=(l2=l*l; (mag((1+l2)*inv(2*l*(1+l))-CC*(1+l2)*inv(2*l2)),mag((1+l2)*inv(l*(1+l))-inv(Disk(2))-CC*(1+l2)*inv(2*l2)),mag((1+l2)*inv(2*(1+l))-CC*(1+l2)/2),mag((1+l2)*inv(1+l)-inv(Disk(2))-CC*(1+l2)/2)))
const L8=0.8*e55.c; const SEG=(L8-Wp.c)/abs(L8-Wp.c); const D8=abs(L8-Wp.c)
"D/w finite and nonzero, Re w>0, for l in the cell, all t on the ray (|log|t||<=TMAX and the ends), m=1..MM"
function regular(l::Disk,big,k,hh,depth=0)
    s=rexp((k+0.5)*hh)*cisd(big ? -AL : AL)*Disk(1+0im,(exp(hh/2)-1)*UP)
    try; regpoint(l,s,big); return true
    catch er; er isa Undefined || rethrow(); depth>=6 && return false; end
    if depth%2==0; return regular(l,big,2k,hh/2,depth+1) && regular(l,big,2k+1,hh/2,depth+1); end
    for d in ((1+1im)/2,(1-1im)/2,(-1+1im)/2,(-1-1im)/2); regular(Disk(l.c+l.r*d,l.r*0.70711*UP),big,k,hh,depth+1) || return false; end; true
end
function regpoint(l,s,big)
    l2=l*l; l4=l2*l2; w,w2=ww(l2,l4,s,big); real(w.c)>w.r || throw(Undefined("Re w")); iw=inv(1+w); p=2*iw-1; lm=pmaxlog(w); ka=l*inv(w); lam=log((1+l)*inv(1-l)); a=real(lam.c)-lam.r; a>0 && imag(lam.c)+lam.r<2.74*a || throw(Undefined("Re lam"))      # arg(lambda)<70 deg
    inv(1-s*s); inv(1+s*s); inv(1+l2)
    M=min(400,ceil(Int,14/a)+3); for m in 1:M; P2=pk(p,2m+1,lm); inv((1+P2)+ka*(1-P2)); end; lowD(w,ka,M)      # lowD: all m>M
end
function mainmid(N0)
    # path cells: (disk, length)
    cells=Tuple{Disk,Float64}[]; r=RHO0*(1-1e-9); while r<0.8; r2=min(0.8,r*1.02); push!(cells,(Disk((r+r2)/2*e55.c,(r2-r)/2*UP+1e-15),r2-r)); r=r2; end
    d=D8; dmin=1e-6; while d>dmin; d2=max(dmin,d/1.04); push!(cells,(Disk(Wp.c+SEG*(d+d2)/2,(d-d2)/2*UP+1e-15),d-d2)); d=d2; end
    n=length(cells); C=Vector{Any}(undef,n); Threads.@threads :dynamic for i in 1:n; C[i]=Smid(cells[i][1]); end
    J=zeros(4); pick=(1,div(n,8),div(n,4),div(n,2),n)
    for i in 1:n
        l,dl=cells[i]; S=C[i][1].+polys(l); l2=l*l; dz=4*mag(l)*mag(inv(1+l2))^2*dl; zlow=(1+4*max(0.0,-real(l2.c)-l2.r)/mag(1+l2)^2)*(1-1e-12)       # |z|^2=1-4 Re(l^2)/|1+l^2|^2
        w=exp(-(N0+1)/2*log(zlow))*dz/3.14159265; J.+=w.*S; i in pick && println("|l|=",round(abs(l.c),digits=4)," S+poly ",round.(S,digits=3)," M=",C[i][2]," weight ",round(w,sigdigits=3))
    end
    println("cells ",n,"  J_mid chart1 A,B, chart2 A,B: ",J); println("J_mid A ",J[1]+J[3],"  B ",J[2]+J[4]," (up to distance 1e-6 from l=e^{i45})")
    S,_,_=Smid(Disk(Wp.c,1.1e-6);tmax=3.5,ends=false); println("|l-e^{i45}|<=1e-6, |log|t||<=3.5: S ",S); serialize("middle.jls",(JA=J[1]+J[3],JB=J[2]+J[4],S=S))
end
function mainreg()
    cells=Disk[]
    for i in 0:59, j in 0:7; r1=0.18*(0.81/0.18)^(i/60); r2=0.18*(0.81/0.18)^((i+1)/60); push!(cells,Disk((r1+r2)/2*cisd(45+1.25*(j+0.5)).c,((r2-r1)/2+0.0110*r2)*UP)); end
    d=0.262; while d>1e-4; d2=d/1.05; for j in 0:7; push!(cells,Disk(Wp.c*(1-(d+d2)/2*cisd(-35+4.625*(j+0.5)).c),((d-d2)/2+0.0405*d)*UP)); end; d=d2; end
    ok=fill(false,length(cells)); Threads.@threads :dynamic for i in eachindex(cells)
        l=cells[i]; good=true; for big in (false,true); for k in -80:-1; good=good && regular(l,big,k,0.1); end
            good=good && (try regpoint(l,ball(exp(-8.0)),big); true catch er; er isa Undefined || rethrow(); false end); end; ok[i]=good; end
    # 0.9e-6<=|l e^{-i45}-1|<=1.06e-4 with |log|t||<=3.6 only; for the other t see the text
    near=Disk[]; d=1.06e-4; while d>0.9e-6; d2=d/1.05; for j in 0:7; push!(near,Disk(Wp.c*(1-(d+d2)/2*cisd(-35+4.625*(j+0.5)).c),((d-d2)/2+0.0405*d)*UP)); end; d=d2; end
    ok2=fill(false,length(near)); Threads.@threads :dynamic for i in eachindex(near); ok2[i]=all(regular(near[i],big,k,0.1) for big in (false,true) for k in -36:-1); end
    println("cells near e^{i45}: ",length(near)," all regular for |log|t||<=3.6: ",all(ok2)," failures ",count(!,ok2))
    println("region cells ",length(cells)," all regular: ",all(ok)," failures ",count(!,ok)," ",[round(cells[i].c,digits=4) for i in findall(!,ok)[1:min(end,6)]])
end
include("far.jl")
if abspath(PROGRAM_FILE)==@__FILE__; ARGS[1]=="path" ? mainmid(length(ARGS)>=2 ? parse(Int,ARGS[2]) : 2500) : ARGS[1]=="region" ? mainreg() : mainfar(); end
