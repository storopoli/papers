# T_m(x)=(F_m-average of f0 over [m,m+1])/eps at eps=1/(m+1/2) exactly, m<=MS, on x cells: value at the cell centre + x-derivative over the cell
include("near1.jl"); using Serialization
const MS=12; const RM=12.0
const XS=edges(0.002,2*RHO0*(MS+0.5)*1.001,x->min(0.02x,0.04))
function nodeval(xa,xb,ep::Disk,S,sig,depth=0)
    try
        ws=mag(ep)*max(sig,2xb)*0.55<0.4; e1=E1(ep,z0)
        function both(x); c=common(x,e1,S,e55,ws); c0=common0(x,S,e55,c.ac); IA_plus(x,e1,S,e55,c)-IA_zero(x,S,e55,c0),IB_plus(x,e1,S,e55,c)-IB_zero(x,S,e55,c0); end
        xc=(xa+xb)/2; hx=(xb-xa)/2*UP+4U*xb; a0,b0=both(E1(Disk(xc),o)); a,b=both(E1(civ(xa,xb),o))
        return a0.v+ball(hx*mag(a.e)*UP),b0.v+ball(hx*mag(b.e)*UP)
    catch er
        (er isa Undefined && depth<8) || rethrow(); xm=(xa+xb)/2
        p=nodeval(xa,xm,ep,S,sig,depth+1); q=nodeval(xm,xb,ep,S,sig,depth+1); return union2(p[1],q[1]),union2(p[2],q[2])
    end
end
function stripm(xa,xb,ep0,kmin)
    mA=mB=0.0; ea,eb=ep0*(1-1e-15),ep0*(1+1e-15)
    for q in 1:6
        a=b=0.0
        for k in kmin:KMAX; sig=exp((k+0.5)*h); eb*exp(k*h)/2>RT && break; da,db=cellval(xa,xb,ea,eb,rexp((k+0.5)*h)*ANG[q]*cisd(-TH),sig,false); a+=h*mag(da); b+=h*mag(db); end
        mA=max(mA,a); mB=max(mB,b)
    end
    mA*1.0001,mB*1.0001
end
function rowm(m,xa,xb,CV)
    ep=inv(Disk(m+0.5)); ep0=1/(m+0.5); ea,eb=ep0*(1-1e-15),ep0*(1+1e-15); kmin=floor(Int,(log(xa)-9)/h); sA=sB=z0
    for k in kmin:KMAX
        sig=exp(k*h); eb*sig/2>RM && break
        a,b=nodeval(xa,xb,ep,rexp(k*h)*PH,sig); sA+=a; sB+=b
    end
    R=min(xa/2,0.5)*0.8; q=exp((kmin-1)*h)/R/(1-exp(-h))*h*1.0001; a,b=nodeval(xa,xb,ep,ball(R),R); lo=(mag(a)+mag(b))*q
    st=stripm(xa,xb,ep0,kmin); t0=tailsum(xa,xb,ea,eb,RT); t=tailsum(xa,xb,ea,eb,RM); cc=eb/24/(1-eb/2)^2; cv=curvsup(CV,0.98xa*(1-eb/2),1.03xb*(1+eb/2))
    f(s,j)=((h*mag(s)*1.0000001+lo)/ep0+t[j]+2TRAP*((st[j]+lo)/ep0+t0[j])+cc*cv[j])*1.0001
    f(sA,1),f(sB,2)
end
if abspath(PROGRAM_FILE)==@__FILE__
    CV=curvtable(); nx=length(XS)-1; A=fill(Inf,MS,nx); B=fill(Inf,MS,nx)
    Threads.@threads :dynamic for j in nx:-1:1; for m in 1:MS; XS[j]>2RHO0*(m+0.5) && continue; A[m,j],B[m,j]=rowm(m,XS[j],XS[j+1],CV); end; end
    serialize("smallm.jls",(XS=XS,A=A,B=B)); println("x cells ",nx)
    for m in (1,2,4,10), x in (.01,.12,.5,.8,2.0,4.0); x>2RHO0*(m+.5) && continue; j=searchsortedlast(XS,x); println(m," ",x," A ",round(A[m,j],digits=4)," B ",round(B[m,j],digits=4)); end
end
