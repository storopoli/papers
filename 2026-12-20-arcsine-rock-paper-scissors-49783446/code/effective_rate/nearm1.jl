# near z=-1: l=rho e^{i55} is 1/(conjugate of the original l).  Q=const+sum_m (-1)^m Qt_m; Qt^A_m=H_m+int A du, Qt^B_m=int B du.
isdefined(Main,:RHO0) || include("near1.jl"); using Serialization
@inline function minuscell(x,ep,S,ws,sgns,low=false)
    try
        c=common(x,ep,S,e55,ws); a=b=0.0
        for s in sgns; A,B=I_minus(x,ep,S,e55,c,s,real(x.c)>1.5,low); a=max(a,mag(A)); b=max(b,mag(B)); end; return a,b
    catch er; er isa Undefined || rethrow(); return Inf,Inf; end
end
"int |A| du, int |B| du for x in [xa,xb], eps in [ea,eb] over |t|<=3, u-cells of width hh"
function Mcell(xa,xb,ea,eb,sgns,hh,rt=3.0)
    x=civ(xa,xb); ep=civ(ea,eb); rad=Disk(1+0im,(exp(hh/2)-1)*UP); a,b=(1.0001*exp(-9)/0.2).*minuscell(x,ep,ball(0.2xa),true,sgns,true)     # |S|<xa e^-9: the integrands vanish at S=0
    for k in floor(Int,(log(xa)-9)/hh):ceil(Int,log(2rt/ea)/hh)
        slo=exp(k*hh); ea*slo/2>rt && break
        S=rexp((k+0.5)*hh)*PH*rad; d=minuscell(x,ep,S,eb*max(slo*1.1,2xb)*0.55<0.4,sgns)
        if !(isfinite(d[1]) && isfinite(d[2]))          # refine the u-cell
            d=(0.0,0.0); for q in 0:7; S=rexp((k+(q+0.5)/8)*hh)*PH*Disk(1+0im,(exp(hh/16)-1)*UP); e=minuscell(x,ep,S,eb*max(slo*1.1,2xb)*0.55<0.4,sgns); d=d.+e./8; end
        end
        a+=hh*d[1]; b+=hh*d[2]
    end
    a,b
end
# tail |t|=r>=3 at alpha=17.5 deg, integer m: |A|<=K(1+R*4.69|w|^2), |B| see text
function tailm(r,xa,xb,ea,eb)
    rho=min(xb*eb/2,RHO0*1.07)*UP; amp(k)=(y=0.542*xa*k; y<1e-6 ? 1.0 : sinh(min(y,500.0))/y); sg(k)=1.084*r*k*amp(k)
    s=sg(1-eb); s1=sg(1+ea); g=1+rho^2*r^2; t4=1+1.638r^2+r^4; y=2rho^2*r^2; dn=max(0.5735,y-1.0)-1.1*rho^4; w2=(r^2*(1+rho^4)+2rho^2)/dn
    K=0.6367*1.03*1.009*(s*(1+rho)*eb+r*eb^2)/(0.992*s^2-eb^2)
    K*(1+g/t4*4.69*w2),1.81*g/t4*((r^2+0.04)*s1*eb+r*eb^2)/(0.992*s1^2-eb^2)
end
tailmsum(xa,xb,ea,eb,rt=3.0)=(a=b=0.0; for j in 0:120; q=tailm(rt*exp(j*h),xa,xb,ea,eb); a+=h*q[1]; b+=h*q[2]; end; (a*1.0001,b*1.0001))
const CC=civ(0.4400,0.4540)      # contains c_A and c_B
"|constants - c/(1-z)| + |alternating part of sum (-1)^m H_m| for A, and |constants - c/(1-z)| for B, rho in [ra,rb]"
function geo(ra,rb)
    # sum_m (-1)^m H_m = z'[-1/2 - l/2 + sinh(lam/2) sum (-1)^m g(X_m)], z'=(1-l^2)/(1+l^2), g=2e^{-3X}/(1-e^{-2X}),
    # and |sum (-1)^m g(X_m)| <= int_{X_1}^oo |g'||dX| <= GV/|X_1|, X_1=lam/2
    l=civ(ra,rb)*e55; l2=l*l; zp=(1-l2)*inv(1+l2); ac=ser_atanhc(l2)
    mag((1+l2)*inv(2*(1+l))-zp*(1+l)/2-CC*(1+l2)/2)+mag(zp)*GV[]*mag(inv(csqrt(1-l2)*ac)),mag((1+l2)*inv(1+l)-inv(Disk(2))-CC*(1+l2)/2)
end
const GV=Ref(0.0)
function setGV()
    best=0.0
    for k in 0:1999, q in 1:4      # |X| in [0,20], arg X in [55,56.2]
        X=civ(k*0.01,(k+1)*0.01)*cisd(0.15+0.3(q-1))*Disk(1+0im,0.0027)*e55
        # X^2 g'(X): g=e^{-2X}/sinh X; g'=-e^{-2X}(2 sinh X+cosh X)/sinh^2 X ; X^2/sinh^2 X=1/sinhc^2
        best=max(best,mag(exp(-2*X)*(2*sinh(X)+cosh(X))*inv(sinhc(X))*inv(sinhc(X))))
    end
    GV[]=best*1.0001+20^2*4*exp(-3*0.55*20)
end
"bound for |Q-const| on rho in [ra,rb]: (A remainder sum, geometric part, B sum)"
function Cm(ra,rb;hh=0.1,rel=0.03,M1=40)
    m=1; A=B=0.0; tA=0.0
    while 2ra*(m+0.5)<30.0
        blk= m<=M1 ? 1 : max(1,ceil(Int,rel*m)); m1=m+blk-1; ea,eb=1/(m1+0.5)*(1-1e-15),1/(m+0.5)*(1+1e-15); xa,xb=2ra*(m+0.5),2rb*(m1+0.5)
        rt= m<=20 ? 12.0 : 3.0; a,b=Mcell(xa,xb,ea,eb,blk==1 ? (iseven(m) ? (1,) : (-1,)) : (1,-1),hh,rt); t=tailmsum(xa,xb,ea,eb,rt)
        A+=blk*(a+t[1]); B+=blk*(b+t[2]); tA+=blk*t[1]; m=m1+1
    end
    g=geo(ra,rb); A+g[1],B+g[2],A,B
end
function mainm(N0)
    setGV(); R=vcat(exp.(range(log(1e-12),log(1e-6),length=300)),exp.(range(log(1e-6),log(0.01),length=310))[2:end],exp.(range(log(0.01),log(RHO0*(1-1e-9)),length=200))[2:end]); nr=length(R)-1; C=Vector{NTuple{4,Float64}}(undef,nr)
    Threads.@threads :dynamic for i in nr:-1:1; C[i]=Cm(R[i],R[i+1];hh= R[i]<0.004 ? 0.1 : 0.03,rel=0.03); end
    for r in (1e-12,1e-9,1e-6,1e-4,1e-3,.003,.01,.03,.05,.1,.15); i=clamp(searchsortedlast(R,r*1.0001),1,nr); println("rho'=",r," S_A ",round(C[i][1],digits=3)," S_B ",round(C[i][2],digits=3)); end
    JA=JB=0.0
    for i in 1:nr
        a,b=R[i],R[i+1]; g(r)=((1+r^4+2r^2*0.3420201)/(1+r^4-2r^2*0.3420201)); wt=exp(-(N0+1)/2*log(g(a)))*(1+1e-10); d=4/3.14159265*(b-a)*b/(1-0.6840403*b^2)*wt; JA+=d*C[i][1]; JB+=d*C[i][2]
    end
    println("N0=",N0," near z=-1, 1e-12<=rho'<=",RHO0,": J_A ",JA,"  J_B ",JB); serialize("nearm1.jls",(;JA,JB,rhoS=maximum(R[i+1]*C[i][1] for i in 1:nr if R[i]<1e-9)))
end
if abspath(PROGRAM_FILE)==@__FILE__; mainm(length(ARGS)>=1 ? parse(Int,ARGS[1]) : 2500); end
