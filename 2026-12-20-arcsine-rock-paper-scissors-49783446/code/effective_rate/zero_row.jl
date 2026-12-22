# x in [0,X0], X0=0.002: bounds T0A,T0B for |T_A|,|T_B| uniformly in eps in (0,2/3].  Integrals of absolute values over u-cells.
# q1=S^2/(x^2+S^2), b=xS/(x^2+S^2), kap=x e/W are treated as unknown elements of explicit sets (no x/S cancellation needed).
isdefined(Main,:RHO0) || include("near1.jl")
const X0=0.002
# 1/(1+s e^{i75}), s>=0 lies on the circle through 0 and 1 seen under angle 75 deg: centre 1/2 -+ i cot(75)/2, radius 1/(2 sin 75)
const Q1=Disk(complex(0.5,-0.13397460),0.5176382)
bmax(s)= s<=X0 ? 0.6303 : (r=s/X0; r/sqrt(1+0.5176r^2+r^4)*1.0001)
function cell0(ea,eb,S,slo;value=false)
    x=civ(0.0,X0); ep=E1(civ(ea,eb),o); e=e55; T=e*S; T2=T*T
    q1= slo>0.1 ? inv(1+(x*x)*inv(S*S)) : Q1
    l=x*ep*e/2; l2=l*l; l4=l2*l2; ac=ser_atanhc(l2); mu=x*e*ac; mux=e*ac; t2=ep*ep*T2/4; B=1+l4+2*l2*t2
    A=2*(x*x)*(e*e)+(1+l4)*T2; Wv= try sqrt(A.v*inv(B.v)) catch er; er isa Undefined || rethrow(); ball(sqrt(mag(A.v)/mig(B.v))*UP) end
    kv=ball(min(0.73,slo>0.05 ? X0/mig(Wv)*UP : 1.0)); k2=kv*kv; iB=inv(B)
    tw=(B.v-2*k2)*inv(1+l4.v)                                            # T^2/W^2
    lw=(tw*iB.v*(4*(x^2*(x*x)*(ep.v^3)*(e*e)*(e*e))/16)-B.e*iB.v)/2          # W_eps/W ; (l^4)_eps=4 l^4/eps=4 x^4 eps^3 e^4/16
    W=E1(Wv,Wv*lw); k=E1(kv,-(kv*lw)); w=ep*W/2; w2=w*w
    ws=mag(w.v)<0.5; Y= ws ? W*ser_atanhc(w2) : W*athcs(w)
    P=pexp(Y,1-ep/2,ep,w); P1=pexp(Y,1-3*ep/2,ep,w); P2=pexp(Y,2,ep,w); iw=inv(1+w); iD=inv((1+P2)+k*(1-P2)); S2=S*S
    X=mu*(1-ep); L=mu*(1-ep/2); shX=mux*(1-ep)*sinhc(X); shL=mux*(1-ep/2)*sinhc(L); R=(1+l2*t2)*inv(1+t2)^2; w2f=(1+w2)*iw
    g=B-k*k-l4*(B-2*k*k)*inv(1+l4)
    IA=(1-l2)*inv(1+l2)*q1*S*shL*inv(cosh(X)^2+S2*shX^2)*R*2*w2f*iD*(k*ac*((1-P*P)+k*(1+P*P))+2*ac*g*(1-l2)*inv((1+l2)*(1+t2))*(w2f*iw)*P1)/DPI
    W0=try sqrt(2*(x*x)*(e*e)+T2) catch er; er isa Undefined || rethrow(); ball(sqrt(mag(2*(x*x)*(e*e)+T2))*UP) end
    k0=ball(min(0.72,slo>0.05 ? X0/mig(W0)*UP : 1.0)); P0=exp(-(W0*ac)); iD0=inv((1+P0*P0)+k0*(1-P0*P0)); sh=mux*sinhc(mu); d0=inv(cosh(mu)^2+S2*sh^2)
    I0A=2*q1*S*sh*d0*iD0*(k0*((1-P0*P0)+k0*(1+P0*P0))+2*(1-k0*k0)*P0)/DPI
    Xp=mu*(1+ep); shXp=mux*(1+ep)*sinhc(Xp); chXp=cosh(Xp); rt=csqrt(1-l2); pre=2*(1-l2)*inv(1+l2)*ac*rt
    cB=pre*inv(chXp^2+S2*shXp^2)*R*2*(1+l)*iD*(w2f*iw*iw)*P1/DPI
    c0=4*d0*iD0*P0/DPI
    G=cB*inv(rt)-c0
    H=cB*(mux^2*(1+3*ep/2)*(1+ep/2)/2*sinhc(mu*(1+3*ep/2)/2)*sinhc(mu*(1+ep/2)/2)+ep*ep*e*e/4*inv(1-l2)*chXp)-c0*(mux^2/2*sinhc(mu/2)^2)
    value && return mag((IA-I0A).v),mag(G.v),mag(H.v)*X0*mag(S)
    mag((IA-I0A).e),mag(G.e),mag(H.e)*X0*mag(S),mag(IA.v),mag(I0A.v),mag(cB.v*inv(rt.v)),mag(H.v)
end
const MZ=24; const ZROW=true
"bounds for |T_A|,|T_B| (without the curvature term) for x in [0,X0]: exactly at eps=1/(m+1/2), m=1..MZ, and sup over eps<=1/(MZ+1/2)"
function zerorow()
    rad=Disk(1+0im,0.0257); hh=0.05; radc=Disk(1+0im,0.0513); CL=CLarge(0.0,X0,cisd(AL)*radc)
    function total(ea,eb,value,hh,rad)
        a=b=0.0; d=cell0(ea,eb,ball(0.05),0.0;value); a+=d[1]*X0/0.05; d=cell0(ea,eb,ball(1.06X0),0.0;value); b+=2*d[2]+d[3]
        for k in floor(Int,log(X0)/hh):ceil(Int,log(2RT/EPS1)/hh)
            slo=exp(k*hh); eb*slo/2>RT && continue
            if eb<=1.001EPS1 && slo>0.8SIGL; a+=hh*CL/slo; continue; end
            d=cell0(ea,eb,rexp((k+0.5)*hh)*PH*rad,slo*0.999;value); a+=hh*d[1]; b+=hh*(bmax(slo*0.999)*d[2]+d[3])
        end
        a,b
    end
    ZA=zeros(MZ+1); ZB=zeros(MZ+1)
    for m in 1:MZ
        ep=1/(m+0.5); a,b=total(ep*(1-1e-15),ep*(1+1e-15),true,hh,rad); ta,tb=tailsum(0.0,X0,ep*(1-1e-15),ep*(1+1e-15),RT); ZA[m]=(a/ep+ta)*1.0001; ZB[m]=(b/ep+tb)*1.0001
    end
    E0=vcat(0.0,exp.(range(log(EPS1),log(1/(MZ+0.5)),length=110)))
    da=db=0.0
    for i in 1:length(E0)-1
        ea,eb=E0[i],E0[i+1]; a,b=total(ea,eb,false,hh,rad); ta,tb=tailsum(0.0,X0,ea,eb,i==1 ? RT : RT*ea/eb); i==1 && (ta+=CL*1.05/exp(KMAX*h))
        da=max(da,a); db=max(db,b); ZA[end]=max(ZA[end],(da+ta)*1.0001); ZB[end]=max(ZB[end],(db+tb)*1.0001)      # da,db: running sup of the derivative
    end
    # the same derivative bound continued to larger eps: running sup over eps'<=eps
    ra,rb=da,db; e1=1/(MZ+0.5)
    for m in MZ:-1:1
        e2=1/(m+0.5); np=max(1,ceil(Int,log(e2/e1)/0.05)); gr=exp.(range(log(e1*(1-1e-14)),log(e2*(1+1e-14)),length=np+1))
        for i in 1:np; a,b=total(gr[i],gr[i+1],false,hh,rad); ra=max(ra,a); rb=max(rb,b); end
        ta,tb=tailsum(0.0,X0,e2*(1-1e-14),e2*(1+1e-14),RT); ZA[m]=min(ZA[m],(ra+ta)*1.0001); ZB[m]=min(ZB[m],(rb+tb)*1.0001); e1=e2
    end
    ZA,ZB
end
if abspath(PROGRAM_FILE)==@__FILE__; ZA,ZB=zerorow(); println(round.(ZA,digits=3)); println(round.(ZB,digits=4)); end
if abspath(PROGRAM_FILE)==@__FILE__; using Serialization; serialize("zero_row.jls",(ZA=ZA,ZB=ZB)); end
