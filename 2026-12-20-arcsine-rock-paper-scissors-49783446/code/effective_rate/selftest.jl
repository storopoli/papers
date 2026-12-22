# Independent checks of the rigorous code against 60-digit arithmetic (random points; these are tests, not part of the proof).
isdefined(Main,:TMAX) || include("middle.jl"); include("zero_row.jl")
using Random, Serialization; say(a...)=(println(a...); flush(stdout))
setprecision(BigFloat,200); const CB=Complex{BigFloat}; Random.seed!(1); const ncheck=Ref(0); const nbad=Ref(0); const worst=Ref(0.0)
bpi=BigFloat(pi); inside(a::Disk)=CB(a.c)+BigFloat(a.r)*sqrt(rand())*cis(2bpi*rand())
function chk(name,v::CB,d::Disk; tol=0.0); ncheck[]+=1; q=Float64(abs(v-CB(d.c)))/(d.r+tol); worst[]=max(worst[],q); q>1 && (nbad[]+=1; say("BAD ",name," ",q)); end
# 1. arithmetic
for it in 1:15000
    a=Disk(complex(randn(),randn())*exp(3randn()),exp(-25rand())*abs(randn())); b=Disk(complex(randn(),randn())*exp(3randn()),exp(-25rand())*abs(randn())); x=inside(a); y=inside(b)
    for (f,F) in ((+,+),(-,-),(*,*),(/,/)); try; chk(string(f),F(x,y),f(a,b)); catch er; er isa Undefined || rethrow(); end; end
    for f in (exp,sinh,cosh,sqrt,log,inv); (f in (exp,sinh,cosh) && mag(a)>300) && continue; try; chk(string(f),f(x),f(a)); catch er; er isa Undefined || rethrow(); end; end
    if mag(a)<0.55; chk("atanhc",abs(x)<1e-20 ? one(x) : (s=sqrt(x); atanh(s)/s),ser_atanhc(a)); end
    mag(a)<300 && abs(x)>1e-20 && (try; chk("sinhc",sinh(x)/x,sinhc(a)); catch er; er isa Undefined || rethrow(); end)
end
say("arithmetic: ",ncheck[]," checks, ",nbad[]," failures, worst ratio ",worst[])
# 2. exact integrands, written from the formulas of the text (chart 1 and chart 2)
function exact(l::CB,t::CB,m)
    l2=l^2; t2=t^2; V=t/l; V2=V^2; lam=log((1+l)/(1-l)); z=(1-l2)/(1+l2); w=sqrt((2l2+t2*(1+l2^2))/(1+l2^2+2l2*t2)); p=(1-w)/(1+w); k=l/w; D=(1+p^(2m+1))+k*(1-p^(2m+1)); X=lam*(m-big(1)/2); Y=lam*(m+big(3)/2); c=cosh(lam/2)
    R=(1+l2*t2)/(1+t2)^2; E=(1+V2)*(1+l2)/((1-l2)*(1-t2)); f=(1+w^2)/(1+w)
    A=2/bpi*z*V2/(1+V2)*sinh(lam*m)/(cosh(X)^2+V2*sinh(X)^2)*R*f/w*((1-p^(2m))+k*(1+p^(2m))+2k*E*p^m)/D
    B=2/bpi*(1+l2*t2)/((1+V2)*(1-t2^2))*(1+l)*2p^m/((1+w)*D)*sqrt(1-l2)/(l*z)*((1+V2)*cosh(Y)/(1-l2)-V2*c)/(cosh(Y)^2+V2*sinh(Y)^2)
    A,B
end
"the same two integrands at (1/l,1/t), as densities in W=t/l, with (-1)^m removed: obtained from exact() by substitution only"
function exact2(l::CB,t::CB,m); W=t/l; a,b=exact(1/l,1/t,m); s=(-1)^m; -s*a*(-1/W^2),-s*b*(-1/W^2); end
f0(mu,V)=(o2=2+V^2; q=sqrt(o2); 2/bpi*V^2*sinh(mu)/((1+V^2)*(cosh(mu)^2+V^2*sinh(mu)^2))*(q*sinh(q*mu)+cosh(q*mu)-1+o2)/(q*(q*cosh(q*mu)+sinh(q*mu))))
g0(mu,V)=(q=sqrt(2+V^2); 2/bpi*(V^2*(cosh(mu)-1)+cosh(mu))/((1+V^2)*(cosh(mu)^2+V^2*sinh(mu)^2))*q/(q*cosh(q*mu)+sinh(q*mu)))
E5=cis(bpi*55/180); PHb=cis(bpi*(-75//2)/180)
ncheck[]=0; worst[]=0.0
sgnfix=Ref((0,0))
for it in 1:4000
    m=rand(1:rand((3,30,300))); rho=exp(log(1e-5)+rand()*log(0.17/1e-5)); l=rho*E5; x=2rho*(m+0.5); x>40 && continue; sig=exp(log(x)-4+rand()*(log(6*(m+0.5))-log(x)+4)); S=sig*PHb; V=S/x; t=l*V; lam=log((1+l)/(1-l)); mu=lam*(m+big(1)/2)
    xd=Disk(x); epd=inv(Disk(m+0.5)); Sd=Disk(ComplexF64(S),4U*sig); c=common(xd,epd,Sd,e55,false); c0=common0(xd,Sd,e55,c.ac); lb=CB(big(x)/(2*(m+big(1)/2)))*E5; tb=lb*S/x; lamb=log((1+lb)/(1-lb)); mub=lamb*(m+big(1)/2)
    a,b=exact(lb,tb,m)
    chk("IA_plus",a*V*lamb/2,IA_plus(xd,epd,Sd,e55,c);tol=1e-15); chk("IB_plus",b*V*lamb/2,IB_plus(xd,epd,Sd,e55,c);tol=1e-15)
    chk("IA_zero",f0(mub,V)*V,IA_zero(xd,Sd,e55,c0);tol=1e-15); chk("IB_zero",g0(mub,V)*V,IB_zero(xd,Sd,e55,c0);tol=1e-15)
    a,b=exact2(lb,tb,m); X=lamb*(m-big(1)/2); K=2/bpi*(1-lb^2)/(1+lb^2)*V^2/(1+V^2)*sinh(lamb*m)/(cosh(X)^2+V^2*sinh(X)^2)
    A,B=I_minus(xd,epd,Sd,e55,c,isodd(m) ? -1 : 1,x>1.5)
    if it==1 || sgnfix[]==(0,0); sgnfix[]=(abs(a*V-K*V-CB(A.c))<1e-8 ? 1 : -1, abs(b*V-CB(B.c))<1e-8 ? 1 : -1); say("orientation signs of the chart-2 substitution ",sgnfix[]); end
    chk("I_minus A",sgnfix[][1]*a*V-K*V,A;tol=1e-15*(1+Float64(abs(K*V)))); chk("I_minus B",sgnfix[][2]*b*V,B;tol=1e-15)
end
say("integrands near z=+-1: ",ncheck[]," checks, ",nbad[]," failures, worst ratio ",worst[])
# 3. middle.jl: absolute values
ncheck[]=0; wr=0.0
for it in 1:4000
    global wr; m=rand(1:15); d=rand(); l0= rand()<0.5 ? (0.18+0.62rand())*e55.c : Wp.c+SEG*D8*exp(-10rand()); l=Disk(l0,abs(l0)*0.01*rand()); lb=inside(l); bg=rand(Bool); s=exp(-6rand())*cis(big(pi)*(bg ? -35//2 : 35//2)/180); sd=Disk(ComplexF64(s),1e-15); tb= bg ? 1/s : s; V=tb/lb
    r=try ints(l,m,sd,bg,pre(l)) catch er; er isa Undefined || rethrow(); continue end; a1,b1=exact(lb,tb,m); a2,b2=exact2(lb,tb,m); j= bg ? abs(V)^2 : big(1.0)
    for (v,bd) in ((a1,r[1]),(b1,r[2]),(a2,r[3]),(b2,r[4])); ncheck[]+=1; q=Float64(abs(v)*j)/bd; wr=max(wr,q); q>1+1e-12 && (nbad[]+=1; say("BAD ints ",(m,l0,s,q))); end
    fr=try intsfar(l,m-1,sd,bg,pre(l),real(pre(l)[4].c)-pre(l)[4].r) catch er; er isa Undefined || rethrow(); continue end; e=exp((real(pre(l)[4].c)-pre(l)[4].r)*(m-1))
    for (v,bd) in ((a1,fr[1]),(b1,fr[2]),(a2,fr[3]),(b2,fr[4])); ncheck[]+=1; q=Float64(abs(v)*j)*e/bd; wr=max(wr,q); q>1+1e-12 && (nbad[]+=1; say("BAD intsfar ",(m,l0,s,q))); end
end
say("middle integrands: ",ncheck[]," checks, ",nbad[]," failures, worst |exact|/bound ",wr)
# 4. dT encloses the eps-derivative of I-I0 at fixed x,S
ncheck[]=0; worst[]=0.0
gen(x,ep,S)=(m=1/ep-big(1)/2; l=x*ep*E5/2; V=S/x; t=l*V; l2=l^2;t2=t^2;V2=V^2; lam=log((1+l)/(1-l)); mu=lam/ep; w=sqrt((2l2+t2*(1+l2^2))/(1+l2^2+2l2*t2)); om=log((1+w)/(1-w)); imag(om)<-1 && (om+=2im*bpi); pw(k)=exp(-k*om); k=l/w; D=(1+pw(2m+1))+k*(1-pw(2m+1)); X=lam*(m-big(1)/2); Y=lam*(m+big(3)/2); z=(1-l2)/(1+l2);
    A=lam/2*V*2/bpi*z*V2/(1+V2)*sinh(lam*m)/(cosh(X)^2+V2*sinh(X)^2)*(1+l2*t2)/(1+t2)^2*(1+w^2)/(1+w)/w*((1-pw(2m))+k*(1+pw(2m))+2k*(1+V2)*(1+l2)/((1-l2)*(1-t2))*pw(m))/D;
    B=lam/2*V*2/bpi*(1+l2*t2)/((1+V2)*(1-t2^2))*(1+l)*2pw(m)/((1+w)*D)*sqrt(1-l2)/(l*z)*((1+V2)*cosh(Y)/(1-l2)-V2*cosh(lam/2))/(cosh(Y)^2+V2*sinh(Y)^2); (A-f0(mu,V)*V,B-g0(mu,V)*V))
for it in 1:1500
    j=rand(1:length(XE)-1); i=rand(1:NE); xa,xb,ea,eb=XE[j],XE[j+1],EE[i],EE[i+1]; xa*eb/2>0.18 && continue; k=rand(floor(Int,(log(xa)-9)/h):KMAX); sig=exp(k*h); eb*sig/2>RT && continue; (i==1 && sig>SIGL) && continue
    da,db=dT(xa,xb,ea,eb,rexp(k*h)*PH,sig); x=xa+(xb-xa)*big(rand()); ep=ea+(eb-ea)*big(rand())+big(1e-12); hh=ep*big(10.0)^-15; S=exp(big(k*h))*PHb; u=gen(x,ep+hh,S); v=gen(x,ep-hh,S); chk("dT A",(u[1]-v[1])/2hh,da;tol=1e-13); chk("dT B",(u[2]-v[2])/2hh,db;tol=1e-13)
end
for it in 1:300      # the large-sigma bound in the first eps cell
    j=rand(1:length(XE)-1); xa,xb=XE[j],XE[j+1]; ep=EPS1*big(exp(-6rand())); sig=exp(log(SIGL)+rand()*(log(6/Float64(ep))-log(SIGL))); sig<SIGL && continue; x=xa+(xb-xa)*big(rand()); hh=ep*big(10.0)^-15; S=big(sig)*PHb; u=gen(x,ep+hh,S); v=gen(x,ep-hh,S); chk("CLarge",(u[1]-v[1])/2hh,ball(CLarge(xa,xb,cisd(AL))/sig))
end
say("eps-derivatives: ",ncheck[]," checks, ",nbad[]," failures, worst ratio ",worst[])
# 5. the tables bound the true |F_m - average of f0|/eps
const TT=deserialize("near1_table.jls"); const ZZ=deserialize("zero_row.jls"); const SM=deserialize("smallm.jls")
f0i(mu,g)=(s=big(0.0)im; for n in floor(Int,(log(Float64(abs(mu)))-12)/0.1):60; S=exp(big(n)/10)*PHb; s+=g(mu,S/abs(mu))*S/abs(mu); end; s/10)
function trueT(x,m)
    l=big(x)/(2m+1)*E5; lam=log((1+l)/(1-l)); a=b=big(0.0)im
    for n in floor(Int,(log(x)-12)/0.1):90; V=exp(big(n)/10)*PHb/x; u=exact(l,l*V,m); a+=u[1]*V/10*lam/2; b+=u[2]*V/10*lam/2; end
    nd=[(-sqrt(big(3)/5),big(5)/18),(big(0),big(4)/9),(sqrt(big(3)/5),big(5)/18)]; K=4      # composite 3-point Gauss rule on [m,m+1]
    for q in 0:K-1, (g,w) in nd; y=m+(q+(1+g)/2)/K; a-=w/K*f0i(lam*y,f0); b-=w/K*f0i(lam*y,g0); end
    Float64(abs(a))*(m+0.5),Float64(abs(b))*(m+0.5)
end
wa=wb=0.0; n5=0
for it in 1:120
    global wa,wb,n5; m=rand(1:rand((3,12,60,400,3000))); x=exp(log(1e-4)+rand()*log(3e5)); (x>30 || x/(2m+1)>0.18) && continue; a,b=trueT(x,m); n5+=1
    if x<X0; cv=CURV0/(m+0.5)/24/(1-0.5/(m+0.5))^2; A=ZZ.ZA[min(m,MZ+1)]+cv; B=ZZ.ZB[min(m,MZ+1)]+cv
    elseif m<=12; j=searchsortedlast(SM.XS,x); A,B=SM.A[m,j],SM.B[m,j]
    else; j=searchsortedlast(XE,x); i=searchsortedlast(EE,1/(m+0.5)); A,B=TT.TA[j,i],TT.TB[j,i]; end
    wa=max(wa,a/A); wb=max(wb,b/B); (a>A || b>B) && (nbad[]+=1; say("BAD table ",(x,m,a,A,b,B)))
end
say("tables: ",n5," points, worst true/bound ",(wa,wb))
# 6. the hand estimates
qb=0.0; for it in 1:3000        # near z=+-i: |D|>=|w'|/2 for small |t|, |D|>=1/2 for small 1/|t|
    global qb; l=cis(big(pi)/4)*(1-exp(-15-30big(rand()))*cis(big(pi)*(-35+37rand())/180)); s=exp(-3.5-25big(rand())); bg=rand(Bool); t=(bg ? 1/s : s)*cis(big(pi)*35/360); w=sqrt((2l^2+t^2*(1+l^4))/(1+l^4+2l^2*t^2)); m=rand(1:rand((2,50,10^4))); p=(1-w)/(1+w); D=(1+p^(2m+1))+l/w*(1-p^(2m+1)); qb=max(qb,Float64((bg ? big(0.5) : abs(1/w)/2)/abs(D)))
end
say("near z=+-i: max of bound/true ",qb); qb>1 && (nbad[]+=1)
qA=qB=0.0; q2=0.0
for it in 1:24                 # rho<=1e-12
    global qA,qB,q2; rho=big(10.0)^(-12-10rand()); l=rho*E5; lam=log((1+l)/(1-l)); x=big(30+60rand()); m=round(BigInt,x/(2rho)); X=lam*(m-big(1)/2); a=b=big(0.0)im
    for n in -300:300; V=exp(big(n)/10)*PHb; abs(l*V)>1e3 && continue; u=exact(l,l*V,m); mu=lam*(m+big(1)/2); a+=(u[1]*lam/2-f0(mu,V))*V/10; b+=(u[2]*lam/2-g0(mu,V))*V/10; end
    qA=max(qA,Float64(abs(a)/(sqrt(rho)*exp(-x/4)))); qB=max(qB,Float64(abs(b)/(sqrt(rho)*exp(-x/4))))
    x=exp(big(log(1e-11)+rand()*log(3e12))); m=max(1,round(BigInt,x/(2rho))); x=2rho*m; s=0.0; for n in -300:600; V=exp(big(n)/10)*PHb; t=l*V; abs(t)>1e3 && continue; u=exact2(l,t,m); s+=Float64(abs(u[1]*V)+abs(u[2]*V))/10; end; q2=max(q2,s*Float64(exp(x/4)))
end
say("rho<=1e-12: constants needed in the comparison lemma ",(qA,qB)," (claimed 1e4), in the crude bound near z=-1 ",q2," (claimed 1e6)"); max(qA,qB)<1e4 && q2<1e6 || (nbad[]+=1)
say(nbad[]==0 ? "ALL TESTS PASSED" : "FAILURES: $(nbad[])")
