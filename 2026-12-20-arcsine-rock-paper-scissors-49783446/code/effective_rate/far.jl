# Included by middle.jl; `julia middle.jl far` runs mainfar().
# Terms with large m.  For l on the path and every m>M: |Q_m| <= C e^{-a(m-1)}, a=Re(lambda), in both charts, for both games.
# All exponentials (p^m, e^{-lambda m}, ...) are replaced by discs around 0 that contain them for every m>M.
"as ints() of middle.jl, but the value bounds sup_{m>M} e^{a(m-1)}|I_m|/theta; lo is a lower bound of a"
function intsfar(l::Disk,M::Int,s::Disk,big::Bool,pre,lo)
    (l2,l4,rt,lam,zp)=pre; s2=s*s; w,w2=ww(l2,l4,s,big); real(w.c)>=w.r || throw(Undefined("Re w")); iw=inv(1+w); lm=pmaxlog(w); ka=l*inv(w); b(k)=ball(exp(max(-650.0,lm*k))*(1+1e-9)); e(k)=ball(exp(max(-650.0,-lo*k))*(1+1e-9))
    p=2*iw-1; pm=b(M+1); p2m=b(2M+2); P1=b(M); P2=b(2M+3); q=e(2M+1); pp=e(M+2.5); qp=e(2M+5); il2=inv(1-l2)
    iD=ball(1/lowD(w,ka,M)) 
    if !big
        V=s*inv(l); V2=V*V; dX=inv((1+q)^2+V2*(1-q)^2); dXp=inv((1+qp)^2+V2*(1-qp)^2); iV=inv(1+V2); R=(1+l2*s2)*inv(1+s2)^2; K=V2*iV*dX
        kE=ka*(1+V2)*(1+l2)*il2*inv(1-s2); BR=((1+V2)*il2*(1+qp)-2*V2*inv(rt)*pp)*dXp; b1=iV*(1+l2*s2)*inv((1-s2)*(1+s2)); g=l2+s2; gq=g*inv(1+s2); b2=V2*iV; Rg=R*g
    else
        v=l*s; v2=v*v; dX=inv(v2*(1+q)^2+(1-q)^2); dXp=inv(v2*(1+qp)^2+(1-qp)^2); iV=inv(1+v2); R=s2*(s2+l2)*inv(1+s2)^2; K=iV*dX
        kE=ka*(1+l2*s2)*(1+l2)*il2*inv(l2*(s2-1)); BR=((1+v2)*il2*(1+qp)-2*inv(rt)*pp)*dXp; b1=iV*s2*(s2+l2)*inv((s2-1)*(s2+1)); gq=(l2*s2+1)*inv(1+s2); b2=iV; Rg=(s2+l2)*(l2*s2+1)*inv(1+s2)^2
    end
    E=1+e(2M+2); w2f=(1+w2)*iw; tp=2*inv(DPI); epp=ball(1.0)      # |e^{a(m-1)} e^{-lambda(m+3/2)}|<=1
    A1=tp*zp*K*2*E*R*(w2f*inv(w))*(((1+p2m)+ka*(1+p2m)+2*kE*pm)*iD)
    B1=tp*inv(zp)*rt*inv(l)*b1*((1+l)*2*iw*pm*iD)*2*epp*BR
    A2=tp*zp*K*2*E*R*w2f*(((1+p2m)+ka*(1+p2m)+2*ball(1.0)*gq*inv(1+l2)*(1-l2)*(w2f*iw)*P1)*iD)
    A2=ball(mag(A2)+mag(tp*zp*K*2*E))                              # also the subtracted main part H_m
    B2=2*(1+l2)*inv(rt)*b2*zp*zp*(w2f*iw)*P1*2*(1+l)*iw*iD*2*epp*dXp*(ball(1.0)*il2*(1+qp)*Rg+2*pp*l*inv(rt)*R)*inv(DPI)
    mag(A1),mag(B1),mag(A2),mag(B2)
end
"lower bound for |(1+P2)+ka(1-P2)| when |P2|<=r=|p|^{2M+3}<=1: |1+ka|-r|1-ka| or (1-r)-|ka|(1+r)"
function lowD(w,ka,M)
    y=pmaxlog(w)*(2M+3); r=exp(max(-650.0,y))*(1+1e-9); d=max(mig(1+ka)-r*mag(1-ka),-expm1(y)*(1-1e-9)-mag(ka)*(1+r))
    d>0 || throw(Undefined("D")); d*(1-1e-9)
end
"int over u=log|t| of the four integrands, sup over m>M"
function Sfar(l::Disk,M;hh=0.1,kmin=floor(Int,(log(mig(l))-12)/hh),withends=true)
    p=pre(l); lo=real(p[4].c)-p[4].r; lo>0 || throw(Undefined("Re lam")); S=(0.0,0.0,0.0,0.0)
    for big in (false,true)
        for k in kmin:-1; S=S.+tfar(l,M,p,lo,big,k,hh); end
        withends && (S=S.+ends(l,M,p,lo,big,exp(kmin*hh)))
    end
    S,lo
end
ends(l,M,p,lo,big,r)=(d=intsfar(l,M,ball(r),big,p,lo); d.*(r*(big ? mag(l) : 1/mig(l))*1.0001))
function tfar(l,M,p,lo,big,k,hh,depth=0)
    s=rexp((k+0.5)*hh)*cisd(big ? -AL : AL)*Disk(1+0im,(exp(hh/2)-1)*UP); d=nothing
    try; d=intsfar(l,M,s,big,p,lo); catch er; (er isa Undefined && depth<9) || rethrow(); end
    d===nothing && return tfar(l,M,p,lo,big,2k,hh/2,depth+1).+tfar(l,M,p,lo,big,2k+1,hh/2,depth+1)
    d.*(hh*exp((k+1)*hh)*(big ? mag(l) : 1/mig(l))*1.0001)
end

"C0 with |f0(mu)|, |g0(mu)| <= C0 e^{-Re mu} for |mu|>=29, 55<=arg mu<=56.2 deg"
function f0far()
    A=B=0.0; q=ball(exp(-2*29*0.556)); tp=2*inv(DPI); m=cisd(55.6)*Disk(1+0im,0.0106)
    for k in -120:120
        V=rexp((k+0.5)*h)*PH*Disk(1+0im,0.0513); V2=V*V; r=sqrt(2+V2); y=m*r; P=ball(exp(-29*(real(y.c)-y.r))*1.001); ka=inv(r); iD=inv((1+P*P)+ka*(1-P*P)); i=inv((1+q)^2+V2*(1-q)^2); iV=inv(1+V2)
        A+=h*mag(tp*V2*iV*V*2*(1+q)*i*(ka*((1+ka)+(1+ka)*(P*P))+2*(ka*ka)*(1+V2)*P)*iD); B+=h*mag(tp*(V*2*(1+ball(1e-6))^2+V*iV*4*ball(1e-6))*i*2*P*iD)
    end
    A+=1e-3; B+=1e-3; A,B       # |u|>=12: the integrands are below 10 min(|V|,1/|V|)
end
"contribution of x=2 rho nu>30 to the two parts of the contour near z=+-1, RMIN<=rho<=RHO0"
function mainfar()
    R=exp.(range(log(1e-12),log(RHO0),length=600)); n=length(R)-1; J=zeros(4,n); SS=zeros(4,n)
    Threads.@threads :dynamic for i in 1:n
        ra,rb=R[i],R[i+1]; l=civ(ra,rb)*e55; M=floor(Int,15/rb-0.5)-1; S,lo=Sfar(l,M); U=collect(S).*(exp(-lo*M)/(-expm1(-lo))*1.001); J[:,i]=U.*(4/3.14159265*(rb-ra)*rb/(1-0.6840403*rb^2)); SS[:,i]=collect(S).*rb
    end
    C0=f0far(); f=2/(2*1.14)*2/0.556/2*exp(-0.556*29.0)*(log(RHO0/1e-12)*4/3.14159*1.05)*2
    println("sup rho*S over the cells (chart 1 A,B, chart 2 A,B): ",maximum(SS,dims=2)[:]); println("f0 tail constants ",C0)
    println("contribution of x>30: chart 1 A,B, chart 2 A,B ",sum(J,dims=2)[:],"   f0,g0 parts ",C0.*f); T=sum(J,dims=2); serialize("far.jls",(JA=T[1]+T[3]+C0[1]*f,JB=T[2]+T[4]+C0[2]*f))
end
