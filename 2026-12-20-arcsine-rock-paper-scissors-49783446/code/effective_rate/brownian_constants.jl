# Constants for the two limit integrands I0_A, I0_B (functions of x and S):
#  (1) error of the trapezoid sums (step h, nodes x e^-9 <= |S| <= 1500) for f0, g0 and for mu^2 f0'', mu^2 g0'';
#  (2) sup |mu^2 f0''|, |mu^2 g0''| for 0<|mu|<=0.0031.
include("near1.jl")
# (1) L1 norm of I0 on every ray of the strip, for |x| in [XL,XU], arg x in [-6,7.2] deg, arg S in [-55.5,-18.3] deg.
# This contains x' with |x'-x|<=|x|/10 and both choices of nodes (S fixed, or V=S/x fixed).  By Cauchy's formula the error E(x)
# of the trapezoid sum satisfies |x^2 E''(x)|<=200 sup|E(x')|.
const XL=0.00104; const XU=51.0
"(I0_A, I0_B) as functions of x and V=S/x with the exponentials factored out; x and V are disks or jets"
function I0V(x,V)
    V2=V*V; mu=x*e55; p=exp(-mu); q=p*p; i=inv((1+q)^2+V2*(1-q)^2); r=csqrt(2+V2); P=exp(-(mu*r)); k=inv(r); iV=inv(1+V2); iD=inv((1+P*P)+k*(1-P*P))
    2*V2*iV*V*2*p*(1-q)*i*(k*((1+k)+(k-1)*(P*P))+2*(k*k)*(1+V2)*P)*iD/DPI,(V*2*p*(1-p)^2+V*iV*4*q)*i*4*P*iD/DPI
end
function l1cell(xm,ax)          # |x| in xm e^{+-0.04}, arg x in ax+-0.6 deg
    x=Disk(xm)*cisd(ax)*Disk(1+0im,0.0423); mA=mB=0.0
    a,b=I0V(x,ball(0.32)); MA=mag(a)/0.32; MB=mag(b)/0.32          # I0 vanishes at V=0, so |I0|<=M|V| for |V|<=0.32
    for a in -55.5:1.2:-18.4
        A=0.32MA; B=0.32MB
        for n in floor(Int,log(0.3*xm)/h):ceil(Int,log(1500.0)/h)-1
            S=rexp((n+0.5)*h)*cisd(a+0.6)*Disk(1+0im,0.0525)
            if xm>1; a1,b1=I0V(x,S*inv(x)); else; c=common0(x,S,e55,o); a1=IA_zero(x,S,e55,c); b1=IB_zero(x,S,e55,c); end; A+=h*mag(a1); B+=h*mag(b1)
        end
        mA=max(mA,A); mB=max(mB,B)
    end
    # |S|>=1500, s=1/S: |I0_A|<=UA/|S|^2, I0_B<=1e-100
    s2=ball(1/1500^2); mu=x*e55; p=exp(-mu); q=p*p; F= xm>1 ? x*2*p*(1-q)*inv(s2*(x*x)*(1+q)^2+(1-q)^2) : e55*sinhc(mu)*inv(s2*cosh(mu)^2+(e55*sinhc(mu))^2)
    UA=mag(2*inv(1+x*x*s2)*F*x*e55*inv(csqrt(2*(x*x)*(e55*e55)*s2+e55*e55))/DPI)*1.001+1e-90
    (mA+UA/1500^2,mB,MA,MB,UA)
end
"lower-end bound for x^2 d^2/dx^2 of the integrands: M with |x^2 I0_xx|<=M|V| for |V|<=0.3, for both choices of nodes"
function lowdd(xm)
    x=J2(Disk(xm)*cisd(0.6)*Disk(1+0im,0.0423),cisd(0.6),z0); V=J2(ball(0.3),z0,z0); m=(0.0,0.0)
    for W in (V,ball(0.3*xm)*inv(x)); W=J2(ball(0.32),W.d,W.dd); A,B=I0V(x,W); m=max.(m,(mag(A.dd)*xm^2*1.134/0.3,mag(B.dd)*xm^2*1.134/0.3)); end
    m
end
function part1()
    xs=exp.(log(XL)+0.04:0.08:log(XU)+0.05); R=Matrix{NTuple{5,Float64}}(undef,length(xs),11)
    Threads.@threads :dynamic for i in eachindex(xs); for j in 1:11; R[i,j]=l1cell(xs[i],-6.0+1.2*(j-0.5)); end; end
    LA,LB,la,lb,UA=[maximum(getindex.(R,q)) for q in 1:5]; dd=[lowdd(x) for x in xs]; da=maximum(first,dd); db=maximum(last,dd)
    low=exp(-8.89)*h/(1-exp(-h)); up=1.1*h/(1-exp(-2h))/1500^2       # sums of |S/x| over |S|<|x|e^-8.89 and of 1/|S|^2 over |S|>=1500
    println("L1 norms ",(LA,LB),"  lower ends ",(la,lb)," upper end ",UA," second derivatives, lower ends ",(da,db))
    v=(2TRAP*LA+la*low+UA*up,2TRAP*LB+lb*low+1e-80); w=(200*(2TRAP*LA+UA*up)+da*low,200*2TRAP*LB+db*low+1e-80)
    println("errors for f0,g0: ",v,"   for mu^2 f0'', mu^2 g0'': ",w); println("needed: f0,g0 <= ",ERR0,"  second derivatives <= ",ERR2,"  : ",maximum(v)<=ERR0 && maximum(w)<=ERR2)
end
"the same L1 norm for |mu|<=1.03*1.2*0.0031 and arg x within 12.8 deg of [0,1.2] deg, uniformly down to mu=0 (used in smallmu)"
function l1small()
    x=civ(0.0,1.03*1.2*0.0031)*Disk(1+0im,0.228); S0=0.02; mA=mB=0.0
    # |2+V^2|>=2 sin(124.5 deg), so |k|<=0.78; |b|=|V/(1+V^2)|, int |b| du <= 2.5 and |b|<=r/sqrt(1-1.14r^2+r^4)
    for a in -AL-20-12.0:3.0:-AL-20+11.0
        rot=cisd(a+1.5)*Disk(1+0im,0.0585)
        fun(S,k)=(T=e55*S; W2=2*(x*x)*(e55*e55)+T*T; W= try sqrt(W2) catch er; er isa Undefined || rethrow(); ball(sqrt(mag(W2))*UP) end; P=exp(-W); mu=x*e55; sh=e55*sinhc(mu); d0=inv(cosh(mu)^2+S*S*sh^2); iD=inv((1+P*P)+k*(1-P*P));
            (mag(2*S*sh*d0*iD*(k*((1-P*P)+k*(1+P*P))+2*(1-k*k)*P)/DPI),mag(4*d0*iD*P/DPI),mag(4*d0*iD*P/DPI*x*S*(e55*e55/2*sinhc(mu/2)^2))))
        p=fun(ball(1.12S0),ball(0.78)); A=2.0*p[1]; B=2.5*p[2]+2*p[3]
        for n in floor(Int,log(S0)/h):ceil(Int,log(1500.0)/h)-1
            sl=exp(n*h); k=ball(min(0.78,mag(x)/(0.8*sl))); p=fun(rexp((n+0.5)*h)*rot,k); r=sl/mag(x); A+=h*1.05*p[1]; B+=h*(1.08*p[2]+p[3])
        end
        mA=max(mA,A); mB=max(mB,B)
    end
    mA+0.01,mB+0.01      # |S|>=1500
end
# (2) f0-1/2 and g0-1 on the discs |mu'-mu|<=0.2|mu|, |mu|<=0.0031; then |mu^2 f0''|<=50 sup|f0-1/2|
include("m0.jl")
if abspath(PROGRAM_FILE)==@__FILE__
    println("curvature near 0: |mu^2 f0''|, |mu^2 g0''| <= ",50 .*smallmu(1.2*0.0031,0.2)," (needed <= ",CURV0,")")
    println("L1 norms for small mu: ",l1small()," (needed 2 TRAP L1 <= ",ERR0,")")
    part1()
end
