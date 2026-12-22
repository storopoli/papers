# Rigorous upper bounds for |T_A|,|T_B| on cells of (x,eps):  T=(F-average of f0 over the cell)/eps, near z=1.
include("disks.jl"); include("jets.jl"); include("integrands.jl")
const ERR0=1e-3; const ERR2=0.03; const CURV0=6.0       # verified in brownian_constants.jl
const TH=55.0; const AL=17.5; const HW=12.0; const e55=cisd(TH); const o=Disk(1); const z0=Disk(0)
const RHO0=0.18; const h=0.1; const DH=civ(0.1,0.1); const RT=3.0; const EPS1=5e-4; const PH=cisd(AL-TH)
const TRAP=1/(exp(2*3.14159*(HW*3.14159/180)/0.1)-1)*1.0001       # error = TRAP*(|f|_{L1, upper edge}+|f|_{L1, lower edge})
edges(a,b,step)=(v=[a]; while v[end]<b; push!(v,min(b,v[end]+step(v[end]))); end; v)
const XE=edges(0.002,30.0,x->x<0.4 ? 0.03x : min(0.012x,0.024*exp(max(0,x-5)/6),0.2))
const EE=vcat(0.0,exp.(range(log(EPS1),log(2/3+1e-12),length=111)))
union2(a::Disk,b::Disk)=(c=(a.c+b.c)/2; Disk(c,max(hy(a.c-c)+a.r,hy(b.c-c)+b.r)*UP+TINY))
"disk containing d/deps (I-I0) for all (x,eps) in the cell; splits the cell when the enclosure is undefined"
function dT(xa,xb,ea,eb,S::Disk,sig::Float64,depth=0)
    try
        xc=Disk((xa+xb)/2); ec=Disk((ea+eb)/2); ws=eb*max(sig,2xb)*0.55<0.4; hx=(xb-xa)/2*UP+4U*xb; he=(eb-ea)/2*UP+4U*eb
        xE=E1(xc,z0); eE=E1(ec,o); c=common(xE,eE,S,e55,ws); c0=common0(xE,S,e55,c.ac)
        a1=(IA_plus(xE,eE,S,e55,c)-IA_zero(xE,S,e55,c0)).e; b1=(IB_plus(xE,eE,S,e55,c)-IB_zero(xE,S,e55,c0)).e
        xQ=Q(civ(xa,xb),z0,o,z0,z0); eQ=Q(civ(ea,eb),o,z0,z0,z0); c=common(xQ,eQ,S,e55,ws); c0=common0(xQ,S,e55,c.ac)
        a=IA_plus(xQ,eQ,S,e55,c)-IA_zero(xQ,S,e55,c0); b=IB_plus(xQ,eQ,S,e55,c)-IB_zero(xQ,S,e55,c0)
        return a1+ball((he*mag(a.ee)+hx*mag(a.ex))*UP),b1+ball((he*mag(b.ee)+hx*mag(b.ex))*UP)
    catch err
        (err isa Undefined && depth<6) || rethrow()
        xm=(xa+xb)/2; em=(ea+eb)/2
        r=[dT(p...,S,sig,depth+1) for p in ((xa,xm,ea,em),(xm,xb,ea,em),(xa,xm,em,eb),(xm,xb,em,eb))]
        return reduce(union2,first.(r)),reduce(union2,last.(r))
    end
end
# Tail lemma: |t|=r>=2.8, |alpha-17.5 deg|<=12 deg, rho<=0.25(1+..), integer m>=1, nu=m+1/2=1/eps in the cell.
# Bounds for (|I_A|+|I0_A|)/eps and (|I_B|+|I0_B|)/eps.  Re(lambda)>=1.084 rho, 55<=arg lambda<=56.2 deg.
function tail(r,xa,xb,ea,eb)
    rho=min(xb*eb/2,RHO0*1.07)*UP; amp(k)=(y=0.542*xa*k; y<1e-6 ? 1.0 : sinh(min(y,500.0))/y)
    sg(k)=1.084*r*k*amp(k)                                    # lower bound for eps |V sinh(Re lambda k nu)|
    den(s)=0.992*s*s-eb^2; g=1+rho^2*r^2; P=exp(-1.65r/eb)
    s=sg(1-eb); s0=sg(1.0); s1=sg(1+ea); a1=0.542*xa*(1+ea); ch=cosh(min(0.575*xb*(1+eb),600.0))  # Re lambda<=1.15 rho
    A=0.3184*1.0435*1.009*(s*(1+rho)+r*eb)/den(s)*g/(1+1.03r^2+r^4)*(6.7rho+5.55)
    A0=0.6425*s0/den(s0)*(1.02rho/r+2.25P)
    B=0.661*1.009*(xb/2)/r*g/(r^4-1)*2.6*(3.24*s1^2/(1+cosh(min(a1,600.0)))+eb^2*(1+r^2)*ch)/den(s1)
    B0=4.34*(xb/2)/r*P
    (A+A0)*1.0001,(B+B0)*1.0001
end
tailsum(xa,xb,ea,eb,r0)=(sa=sb=0.0; for j in 0:100; a,b=tail(r0*exp(j*h),xa,xb,ea,eb); sa+=h*a;sb+=h*b; end; (sa*1.0001,sb*1.0001))
const NE=length(EE)-1; const SIGL=0.7/EPS1; const KMAX=ceil(Int,log(2RT/EPS1)/h)
# sigma>=0.8*SIGL, |t|<=3, eps<=EPS1: |d/deps(I_A-I0_A)|<=CL/sigma.  (Y(1-3eps/2) has real part >300, so all P-terms are <1e-100: ball(1e-90).)
function CLarge(xa,xb,al)      # al: disk containing exp(i*alpha)
    best=0.0; x=E1(civ(xa,xb),z0); e=e55; psi=al*cisd(-TH); eta=civ(0.0,1.25/SIGL); n=40; p2=psi*psi; al2=al*al
    for q in 1:n
        tr=E1(civ(3(q-1)/n,3q/n),o); ep=2*(tr*eta); l=x*ep*e/2; l2=l*l; l4=l2*l2; ac=ser_atanhc(l2); mu=x*e*ac; mux=e*ac
        t=tr*al; t2=t*t; W1=csqrt((2*((x*eta)^2*(e*e))+al2*(1+l4))/(1+l4+2*l2*t2)); w=tr*W1
        X=mu*(1-ep); L=mu*(1-ep/2); shX=mux*(1-ep)*sinhc(X); shL=mux*(1-ep/2)*sinhc(L); f=inv(1+(x*eta)^2/p2)
        I=(1-l2)/(1+l2)*f*psi*shL/((eta*cosh(X))^2+p2*shX^2)*(1+l2*t2)/(1+t2)^2*2*mu*(1+w*w)/((1+w)*W1)
        W0=csqrt(2*((x*eta)^2*(e*e))+al2); sh=mux*sinhc(mu)
        I0=2*f*psi*sh/((eta*cosh(mu))^2+p2*sh^2)*(x*e)/W0
        best=max(best,mag((I-I0).e/DPI)/2)
    end
    best*1.0001+1e-80
end
# Table CV[k]: upper bounds for sup |mu^2 f0''|, |mu^2 g0''| over |mu| in [e^{kd},e^{(k+1)d}], 55<=arg mu<=56.2 deg.
const DC=0.005; const CK0=floor(Int,log(0.0012)/DC); const CK1=ceil(Int,log(45.0)/DC)
function curvcell(k)
    xc=exp((k+0.5)*DC); mA=mB=0.0; iv=inv(Disk(xc))
    for q in 1:8
        w=cisd(0.075+0.15(q-1))                      # arg mu = 55 + 0.075+0.15(q-1), +-0.075 deg = +-0.00131 rad
        x=J2(Disk(xc)*w*Disk(1+0im,0.0029),w,z0); best=(Inf,Inf)
        for fixedV in (false,true)
            sA=sB=z0; kr= fixedV ? (-92:ceil(Int,(log(1500.0)-log(xc))/h)) : (floor(Int,(log(xc)-9)/h):ceil(Int,log(1500.0)/h))
            for n in kr
                S= fixedV ? x*(rexp(n*h)*PH) : J2(rexp(n*h)*PH,z0,z0)
                c0=common0(x,S,e55,o); sA+=IA_zero(x,S,e55,c0).dd; sB+=IB_zero(x,S,e55,c0).dd
            end
            best=min.(best,(h*mag(sA),h*mag(sB)))
        end
        mA=max(mA,best[1]); mB=max(mB,best[2])
    end
    (mA*xc^2*1.006+ERR2,mB*xc^2*1.006+ERR2)
end
curvtable()=(T=Vector{NTuple{2,Float64}}(undef,CK1-CK0+1); Threads.@threads for k in CK0:CK1; T[k-CK0+1]=curvcell(k); end; T)
"sup over |mu| in [a,b]"
function curvsup(CV,a,b); k0=max(1,floor(Int,log(a)/DC)-CK0+1-1); k1=min(length(CV),floor(Int,log(b)/DC)-CK0+1+1); (maximum(first,view(CV,k0:k1)),maximum(last,view(CV,k0:k1))); end
const ANG=[cisd(AL-HW+4.0*(q-0.5))*Disk(1+0im,0.063) for q in 1:6]          # cover the strip |alpha-AL|<=HW by 6 sectors of +-2 deg (radius 0.063>=exp(hypot(0.05,0.03491))-1 also covers a u-cell of width 0.1)
"L1 bound over the strip (max over sectors) of |I-I0| for (x,eps) in cell"
function strip(xa,xb,ea,eb,kmin,deriv)
    x=civ(xa,xb); ep=civ(ea,eb); mA=mB=0.0
    for q in 1:6
        a=b=0.0
        for k in kmin:KMAX
            sig=exp((k+0.5)*h); eb*exp(k*h)/2>RT && continue       # the rest has |t|>=RT*ea/eb>=2.8: tail lemma
            S=rexp((k+0.5)*h)*ANG[q]*cisd(-TH)            # u-cell [kh,(k+1)h]
            if deriv && sig>0.8SIGL; a+=h*CLarge(xa,xb,ANG[q])/exp(k*h); b+=1e-60; continue; end
            da,db=cellval(xa,xb,ea,eb,S,sig,deriv); a+=h*mag(da); b+=h*mag(db)
        end
        deriv && (a+=1.1*CLarge(xa,xb,ANG[q])/exp(KMAX*h))      # |t|<=RT beyond the last u-cell
        mA=max(mA,a); mB=max(mB,b)
    end
    mA*1.0001,mB*1.0001
end
function cellval(xa,xb,ea,eb,S,sig,deriv,depth=0)
    try
        ws=eb*max(sig,2xb)*0.55<0.4
        if deriv; x=E1(civ(xa,xb),z0); ep=E1(civ(ea,eb),o); c=common(x,ep,S,e55,ws); c0=common0(x,S,e55,c.ac)
            return (IA_plus(x,ep,S,e55,c)-IA_zero(x,S,e55,c0)).e,(IB_plus(x,ep,S,e55,c)-IB_zero(x,S,e55,c0)).e
        else; x=civ(xa,xb); ep=civ(ea,eb); c=common(x,ep,S,e55,ws); c0=common0(x,S,e55,c.ac)
            return IA_plus(x,ep,S,e55,c)-IA_zero(x,S,e55,c0),IB_plus(x,ep,S,e55,c)-IB_zero(x,S,e55,c0)
        end
    catch err
        (err isa Undefined && depth<8) || rethrow(); xm=(xa+xb)/2; em=(ea+eb)/2; g=S/Disk(1); a=b=nothing
        # split S as well: four sub-disks covering S
        for (p,q,r,s) in ((xa,xm,ea,em),(xm,xb,ea,em),(xa,xm,em,eb),(xm,xb,em,eb)), d in ((1+1im)/2,(1-1im)/2,(-1+1im)/2,(-1-1im)/2)
            u,v=cellval(p,q,r,s,Disk(S.c+S.r*d,S.r*0.70711*UP),sig,deriv,depth+1)
            a= a===nothing ? u : union2(a,u); b= b===nothing ? v : union2(b,v)
        end
        return a,b
    end
end
const INFO=Ref(70)
function rowx(j,CV)
    xa,xb=XE[j],XE[j+1]
    imax=NE; while imax>1 && xa*EE[imax]/2>RHO0; imax-=1; end
    kmin=floor(Int,(log(xa)-9)/h); nk=KMAX-kmin+1
    CL=CLarge(xa,xb,cisd(AL)); DA=fill(z0,nk,imax); DB=fill(z0,nk,imax)
    for i in 1:imax, k in kmin:KMAX
        sig=exp(k*h); EE[i+1]*sig/2>RT && continue
        if i==1 && sig>SIGL; DA[k-kmin+1,1]=ball(CL/sig*1.0001); DB[k-kmin+1,1]=ball(1e-60); continue; end
        DA[k-kmin+1,i],DB[k-kmin+1,i]=dT(xa,xb,EE[i],EE[i+1],rexp(k*h)*PH,sig)
    end
    # lower tail: |D(S)|<=M|S|/R for |S|<=R (Schwarz), M from the disk |S|<=R
    R=min(xa/2,0.5)*0.8; q=exp((kmin-1)*h)/R/(1-exp(-h))*h*1.0001; TA=fill(Inf,NE); TB=fill(Inf,NE); info=zeros(8)
    strips=[(0.0,0.0) for i in 1:imax]; strips[1]=strip(xa,xb,0.0,EPS1,kmin,true)
    for i in 2:imax; strips[i]=strip(xa,xb,EE[i],EE[i+1],kmin,false)./EE[i]; end
    CA=fill(z0,nk);CB=fill(z0,nk); low=0.0
    for i in 1:imax
        ea,eb=EE[i],EE[i+1]; cAs=cBs=SA=SB=z0
        for k in 1:nk
            eb*exp((k+kmin-1)*h)/2>RT && continue
            cAs+=CA[k]; cBs+=CB[k]; SA+=DA[k,i]; SB+=DB[k,i]
        end
        d=civ(eb-ea,eb-ea); for k in 1:nk; CA[k]+=DA[k,i]*d; CB[k]+=DB[k,i]*d; end
        comb(C,S)=(s=h*mag(S)*1.0000001; i==1 ? s : (c=h*mag(C)/ea*1.0000001; c+(1-ea/eb)*max(0.0,s-c)))
        ta,tb=tailsum(xa,xb,ea,eb,i==1 ? RT : RT*ea/eb); i==1 && (ta+=CL*h/exp(KMAX*h)/(1-exp(-h)))
        a,b=dT(xa,xb,ea,eb,ball(R),R); low=max(low,(mag(a)+mag(b))*q); lo=low     # derivative averaged over [0,eps] <= running max
        cc=eb/24/(1-eb/2)^2; cA,cB=curvsup(CV,0.98xa*(1-eb/2),1.03xb*(1+eb/2))
        ia=comb(cAs,SA); ib=comb(cBs,SB); sa=2TRAP*(strips[i][1]+ta+lo); sb=2TRAP*(strips[i][2]+tb+lo)     # L1 norm: |t|<=RT, tail, lower end
        TA[i]=(ia+ta+lo+sa+cc*cA)*1.0001; TB[i]=(ib+tb+lo+sb+cc*cB)*1.0001
        i==INFO[] && (info.=(ia,ta,lo,sa,cc*cA,tb,sb,cc*cB))
    end
    TA,TB,info
end
if abspath(PROGRAM_FILE)==@__FILE__
  println("x cells ",length(XE)-1," eps cells ",NE," TRAP ",TRAP)
  tt=@elapsed CV=curvtable(); println("curvature table ",tt," ",[(x,round.(curvsup(CV,x,x),digits=3)) for x in (.01,.1,.5,1.,2.,4.,8.,20.)])
  for x in (0.0101,0.05,0.5,1.0,2.0,6.0,20.0)
    j=searchsortedlast(XE,x); t=@elapsed (TA,TB,info)=rowx(j,CV)
    f(T)=[round(T[i],digits=3) for i in (1,2,20,40,60,70,80,90,100,105,111)]
    println("x=",round(XE[j],digits=3)," dx ",round(XE[j+1]-XE[j],digits=4)," time ",round(t,digits=2)); println("   A ",f(TA)); println("   B ",f(TB)); println("   parts ",round.(info,sigdigits=2))
  end
end
