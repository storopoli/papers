# the m=0 terms near z=1:  l*D_0^A = (1+l^2)/(2(1+l)) - (1/ac) int_0^1 f0(lam y) dy,  l*D_0^B = (1+l^2)/(1+l) - l/2 - (1/ac) int_0^1 g0(lam y) dy
isdefined(Main,:ZROW) || include("zero_row.jl")
const YM=0.002
"bounds for sup |f0(mu)-1/2|, |g0(mu)-1| over |mu|<=1.03 ym, |arg mu-55 deg|<=1.2 deg + asin(ra)"
function smallmu(ym=YM,ra=0.0)
    x=civ(0.0,1.03ym)*Disk(1+0im,0.022+1.03ra); two=2*inv(DPI); a=z0; al=0.0; bl=0.0; S0=0.02
    function parts(S)   # I0_A/(q1), coefficient c of b in I0_B, remaining part of I0_B
        T=e55*S; A=2*(x*x)*(e55*e55)+T*T; W=ball(sqrt(mag(A))*UP); P=exp(-W); k=ball(0.73); iD=inv((1+P*P)+k*(1-P*P)); mu=x*e55; sh=e55*sinhc(mu); d0=inv(cosh(mu)^2+S*S*sh^2)
        2*S*sh*d0*iD*(k*((1-P*P)+k*(1+P*P))+2*(1-k*k)*P)/DPI,4*d0*iD*P/DPI,4*d0*iD*P/DPI*x*S*(e55*e55/2*sinhc(mu/2)^2)
    end
    p=parts(ball(S0*1.11)); al=1.04*mag(p[1])/0.9; bl=2.1*mag(p[2]-two)+mag(p[3])*11     # sigma<S0: |I0_A|<=M sigma/R summed (geometric), h*sum|b|<=2.1
    for k in ceil(Int,log(S0)/h):ceil(Int,log(1500.0)/h)
        S=rexp(k*h)*PH; W=sqrt(2*(x*x)*(e55*e55)+e55*e55*S*S); mu=x*e55; sh=e55*sinhc(mu); P=exp(-W); xe=x*e55; iW=inv(W); d0=inv(cosh(mu)^2+S*S*sh^2); iD=inv((1+P*P)+xe*iW*(1-P*P))
        a+=2*inv(1+x*x*inv(S*S))*S*sh*d0*iD*iW*(xe*((1-P*P)+xe*iW*(1+P*P))+2*(e55*e55)*(x*x+S*S)*iW*P)/DPI
        c=4*d0*iD*P/DPI; s=exp(k*h); r=s*0.999/(1.03ym); bm=r/sqrt(1-0.37r^2+r^4)*1.0001
        bl+=h*(bm*mag(c-two)+mag(c*x*S*(e55*e55/2*sinhc(mu/2)^2)))
    end
    mag(DH*a-inv(Disk(2)))+al+ERR0,bl+ERR0
end
function f0y(lx::Disk,y0,y1)      # f0(lam y), g0(lam y), y in [y0,y1], lam=lx*e55
    A=B=nothing; r=(y1-y0)/2*UP; x1=E1(lx*Disk((y0+y1)/2),lx); x2=E1(lx*civ(y0,y1),lx); m=mag(x1.v); s=[z0,z0,z0,z0]
    for n in floor(Int,(log(m)-9)/h):ceil(Int,log(1500.0)/h)
        S=rexp(n*h)*PH; c=common0(x1,S,e55,o); s[1]+=IA_zero(x1,S,e55,c).v; s[2]+=IB_zero(x1,S,e55,c).v; c=common0(x2,S,e55,o); s[3]+=ball(mag(IA_zero(x2,S,e55,c).e)); s[4]+=ball(mag(IB_zero(x2,S,e55,c).e))
    end
    DH*s[1]+ball(h*r*mag(s[3])+ERR0),DH*s[2]+ball(h*r*mag(s[4])+ERR0)       # ERR0: trapezoid error, truncated ends
end
function D0(ra,rb,sm)
    l=civ(ra,rb)*e55; l2=l*l; ac=ser_atanhc(l2); iac=inv(ac); lx=2*civ(ra,rb)*ac; ym=min(1.0,YM/mag(lx))
    IAs=Disk(ym)*(inv(Disk(2))+ball(sm[1])); IBs=Disk(ym)*(1+ball(sm[2])); y=ym
    while y<1.0; y1=min(1.0,y*1.06); a,b=f0y(lx,y,y1); w=civ(y1-y,y1-y); IAs+=w*a; IBs+=w*b; y=y1; end
    mag((1+l2)*inv(2*(1+l))-iac*IAs),mag((1+l2)*inv(1+l)-l/2-iac*IBs)
end
if abspath(PROGRAM_FILE)==@__FILE__
    sm=smallmu(); println("small mu: ",sm)
    for r in (.0012,.01,.04,.1,.17); t=@elapsed d=D0(r,1.02r,sm); println(r," D0 bounds ",round.(d,digits=4)," time ",round(t,digits=2)); end
end
