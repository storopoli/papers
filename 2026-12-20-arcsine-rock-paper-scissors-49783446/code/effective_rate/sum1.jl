# Part of the contour integral near z=1:  J1 = (1/pi) int_{ray, rho<=RHO0} |Q-c/(1-z)| |z|^{-N0-1} |dz|
include("m0.jl"); using Serialization
const N0=length(ARGS)>=1 ? parse(Int,ARGS[1]) : 2500
const RMIN=1e-12; const TT=deserialize("near1_table.jls"); const ZZ=deserialize("zero_row.jls"); const SM=deserialize("smallm.jls")
@assert TT.XE==XE && TT.EE==EE
"sup of T over x in [xa,xb], eps in [ea,eb]"
function look(T,xa,xb,ea,eb)
    j0=max(1,searchsortedlast(XE,xa*(1-1e-12))); j1=min(length(XE)-1,searchsortedfirst(XE,xb*(1+1e-12))-1); i0=max(1,searchsortedlast(EE,ea*(1-1e-12))); i1=min(NE,searchsortedfirst(EE,eb*(1+1e-12))-1)
    m=0.0; for i in i0:max(i0,i1), j in j0:max(j0,j1); m=max(m,T[j,i]); end; m
end
function looks(T,m,xa,xb); j0=max(1,searchsortedlast(SM.XS,xa*(1-1e-12))); j1=min(length(SM.XS)-1,searchsortedfirst(SM.XS,xb*(1+1e-12))-1); maximum(view(T,m,j0:max(j0,j1))); end
function C1(ra,rb,sm)        # bound for rho*|E|, E=Q-2c/lambda^2, on rho in [ra,rb], terms with x<=30
    l2=civ(ra,rb)^2*(e55*e55); iac=mag(inv(ser_atanhc(l2))); d=D0(ra,rb,sm); m=1; sA=sB=0.0
    while 2ra*(m+0.5)<30.0
        blk= m<100 ? 1 : ceil(Int,0.004m); m1=m+blk-1; n0=m+0.5; n1=m1+0.5; w= blk==1 ? 1/n0 : log((m1+1)/m)*1.0000001   # sum 1/nu <= log((m1+1)/m)
        xa,xb=2ra*n0*(1-1e-14),2rb*n1*(1+1e-14); ta=tb=0.0
        if xa<X0; cv=CURV0/n0/24/(1-0.5/n0)^2*1.0001; ta=ZZ.ZA[min(m,MZ+1)]+cv; tb=ZZ.ZB[min(m,MZ+1)]+cv; end      # cv: curvature term for |mu|<=0.0031
        if xb>X0
            xl=max(xa,X0); xh=min(xb,30.0)
            if m<=12; ta=max(ta,looks(SM.A,m,xl,xh)); tb=max(tb,looks(SM.B,m,xl,xh)); else; ta=max(ta,look(TT.TA,xl,xh,1/n1,1/n0)); tb=max(tb,look(TT.TB,xl,xh,1/n1,1/n0)); end
        end
        sA+=w*ta; sB+=w*tb; m=m1+1
    end
    d[1]+iac*sA,d[2]+iac*sB,d[1],d[2]
end
function main1()
    sm=smallmu(); R=vcat(exp.(range(log(RMIN),log(1e-3),length=140)),exp.(range(log(1e-3),log(RHO0*(1-1e-9)),length=260))[2:end]); nr=length(R)-1; C=Vector{NTuple{4,Float64}}(undef,nr)
    Threads.@threads :dynamic for i in 1:nr; C[i]=C1(R[i],R[i+1],sm); end
    for r in (RMIN,1e-9,1e-6,1e-3,.003,.01,.03,.05,.1,.15); i=searchsortedlast(R,r*1.0001); i=clamp(i,1,nr); println("rho=",r," C_A ",round(C[i][1],digits=4)," C_B ",round(C[i][2],digits=4)," m=0 parts ",round.(C[i][3:4],digits=4)); end
    JA=JB=0.0; Jc=0.0
    for i in 1:nr
        a,b=R[i],R[i+1]; g(r)=((1+r^4+2r^2*0.3420201)/(1+r^4-2r^2*0.3420201)); wt=exp(-(N0+1)/2*log(g(a)))*(1+1e-10)      # |z| increases with rho
        d=4/3.14159265*(b-a)/(1-0.6840403*b^2)*wt; JA+=d*C[i][1]; JB+=d*C[i][2]
        u=civ(a,b)^2*(e55*e55); Jc+=d*b*mag((inv(ser_atanhc(u)^2)-1-u)*inv(2*u))
    end
    println("N0=",N0,"  rho>=",RMIN,": J1_A ",JA,"  J1_B ",JB,"  c-term (to be multiplied by c<0.46) ",Jc)
    serialize("sum1.jls",(;JA,JB,Jc))
end
if abspath(PROGRAM_FILE)==@__FILE__; main1(); end
