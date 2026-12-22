# Integrands in the scaled variables.  l = (x eps/2) e, e=exp(i th); S = sigma e^{i psi}; V=S/x; t=l V=(eps/2) e S.
# Everything is generic in the number type (ComplexF64, Acb, truncated polynomials over Acb).
ser_atanhc(u::Complex)= (s=zero(u); for k in 14:-1:0; s=s*u+1/(2k+1); end; s)
# branch of artanh continued across [1,oo) from above
artanh_up(w::Complex)=(log(1+w)-log(im*(1-w))+im*pi/2)/2
csqrt(z::Complex)=sqrt(z)
pexp(Y::Complex,f,ep,w)=exp(-Y*f)
athcs(w::Complex)=artanh_up(w)/w
"common sub-expressions"
function common(x,ep,S,e,wsmall::Bool)
    l=x*ep*e/2; l2=l*l; l4=l2*l2; ac=ser_atanhc(l2); mu=x*e*ac; mux=e*ac
    T=e*S; t2=ep*ep*T*T/4; S2=S*S; x2=x*x
    What=csqrt((2*x2*e*e+T*T*(1+l4))/(1+l4+2*l2*t2)); w=ep*What/2; w2=w*w
    Y= wsmall ? What*ser_atanhc(w2) : What*athcs(w)
    (;l,l2,l4,ac,mu,mux,t2,S2,x2,What,w,w2,Y)
end
"near z=1, game A: F_A=(lam/2)Q_m = int IA du"
function IA_plus(x,ep,S,e,c)
    P=pexp(c.Y,1-ep/2,ep,c.w); P1=pexp(c.Y,1-3*ep/2,ep,c.w); P2=pexp(c.Y,2,ep,c.w); xe=x*e; W=c.What
    X=c.mu*(1-ep); L=c.mu*(1-ep/2); shX=c.mux*(1-ep)*sinhc(X); shL=c.mux*(1-ep/2)*sinhc(L)
    K=c.S2/(c.x2+c.S2)*S*shL/(cosh(X)^2+c.S2*shX^2)
    D=(W+xe)+(W-xe)*P2
    N=c.mu*((W+xe)+(xe-W)*P*P)+2*c.mux*e*(c.x2+c.S2)*(1-c.l2)*((1+c.w2)*inv(1+c.w)^2)*inv((1+c.l2)*(1+c.t2))*P1
    (1-c.l2)/(1+c.l2)*K*((1+c.l2*c.t2)*inv(1+c.t2)^2)*2*((1+c.w2)*inv(1+c.w))*(inv(W)*N*inv(D))/PI(x)
end
"Brownian counterpart at the same V, argument mu(x,eps)"
function common0(x,S,e,ac)
    T=e*S; W=csqrt(2*x*x*e*e+T*T); Y=W*ac; (;ac,mu=x*e*ac,mux=e*ac,S2=S*S,x2=x*x,What=W,P=exp(-Y))
end
function IA_zero(x,S,e,c)
    xe=x*e; W=c.What; sh=c.mux*sinhc(c.mu); P=c.P
    2*c.S2/(c.x2+c.S2)*S*sh/(cosh(c.mu)^2+c.S2*sh^2)*(xe*((W+xe)+(xe-W)*P*P)+2*e*e*(c.x2+c.S2)*P)/(W*((W+xe)+(W-xe)*P*P))/PI(x)
end
"near z=1, game B"
function IB_plus(x,ep,S,e,c)
    P1=pexp(c.Y,1-3*ep/2,ep,c.w); P2=pexp(c.Y,2,ep,c.w); xe=x*e; W=c.What
    Xp=c.mu*(1+ep); shXp=c.mux*(1+ep)*sinhc(Xp); chXp=cosh(Xp); rt=csqrt(1-c.l2)   # cosh(lam/2)=1/rt
    a1=c.mu*(1+3*ep/2)/2; a2=c.mu*(1+ep/2)/2
    # [cosh Xp/(1-l^2)-cosh(lam/2)]/x + x cosh(lam/2)/(x^2+S^2)
    br=x*(c.mux^2*(1+3*ep/2)*(1+ep/2)/2*sinhc(a1)*sinhc(a2)+ep*ep*e*e/4/(1-c.l2)*chXp)+x/((c.x2+c.S2)*rt)
    pre=2*(1-c.l2)/(1+c.l2)*c.ac*rt                 # 2/(cosh(lam) sinhc(lam/2))
    pre*S*br/(chXp^2+c.S2*shXp^2)*(1+c.l2*c.t2)*inv(1+c.t2)^2*2*(1+c.l)*W/((W+xe)+(W-xe)*P2)*((1+c.w2)*inv(1+c.w)^3)*P1/PI(x)
end
function IB_zero(x,S,e,c)
    xe=x*e; W=c.What; sh=c.mux*sinhc(c.mu); P=c.P
    br=x*c.mux^2/2*sinhc(c.mu/2)^2+x/(c.x2+c.S2)
    2*S*br/(cosh(c.mu)^2+c.S2*sh^2)*2*W*P/((W+xe)+(W-xe)*P*P)/PI(x)
end
"near z=-1 (l=1/l_true conj.), s=(-1)^m: A remainder K*(factor-1), and B, both for (-1)^m Q_m; big: exponentials factored out"
function I_minus(x,ep,S,e,c,s,big=false,low=false)
    P=pexp(c.Y,1-ep/2,ep,c.w); P1=pexp(c.Y,1-3*ep/2,ep,c.w); P2=pexp(c.Y,2,ep,c.w); xe=x*e; W=c.What; rt=csqrt(1-c.l2); iw=inv(1+c.w)
    X=c.mu*(1-ep); L=c.mu*(1-ep/2); Xp=c.mu*(1+ep); g=ep*ep*e*e/4*(c.x2+c.S2)            # l^2+t^2
    if big
        V2=c.S2/c.x2; q=exp(-2*X); Kf=S/x*2*exp(-(c.mu*(1-3*ep/2)))*(1-exp(-2*L))*inv((1+q)^2+V2*(1-q)^2)
        p=exp(-Xp); q=p*p; Bf=2*p*(-s*g/(1-c.l2)*(1-q)+2*p*c.l/rt)*inv((1+q)^2+V2*(1-q)^2)
    else
        shX=c.mux*(1-ep)*sinhc(X); shL=c.mux*(1-ep/2)*sinhc(L); Kf=S*shL*inv(cosh(X)^2+c.S2*shX^2)
        shXp=c.mux*(1+ep)*sinhc(Xp); Bf=(-s*g/(1-c.l2)*x*shXp+c.l/rt)*inv(cosh(Xp)^2+c.S2*shXp^2)
    end
    q1= low ? c.S2*inv(c.x2+c.S2) : inv(1+c.x2/c.S2); K=2*(1-c.l2)*inv(1+c.l2)*q1*Kf/PI(x); R=(1+c.l2*c.t2)*inv(1+c.t2)^2; w2f=(1+c.w2)*iw
    D=(1+P2)+xe/W*(1-P2)                                             # D/W
    q=(1-c.l2)*inv(1+c.t2)*w2f*iw*P1                                 # P/(1-t^2) * (1+l^2)
    N=(1+P*P)+xe/W*(1-P*P)+2*s*g/(1+c.l2)*q                          # N/W
    A=K*(R*w2f*N*inv(D)-1)
    B=2*(1+c.l2)*inv(rt)*S/x*q1*R*((1-c.l2)*inv(1+c.l2))^2*(w2f*iw)*P1*2*(1+c.l)*iw*inv(D)*Bf/PI(x)
    A,B
end
PI(x::Complex)=Float64(pi)
