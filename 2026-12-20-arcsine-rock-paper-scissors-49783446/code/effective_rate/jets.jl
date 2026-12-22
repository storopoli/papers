# Q = c + e E + x X + (ee/2) E^2 + ex E X  (Taylor coefficients in derivative normalisation), over Disks
struct Q; v::Disk; e::Disk; x::Disk; ee::Disk; ex::Disk; end
struct E1; v::Disk; e::Disk; end
struct J2; v::Disk; d::Disk; dd::Disk; end
const TP=Union{Q,E1,J2}
Base.:+(a::Q,b::Q)=Q(a.v+b.v,a.e+b.e,a.x+b.x,a.ee+b.ee,a.ex+b.ex); Base.:-(a::Q,b::Q)=Q(a.v-b.v,a.e-b.e,a.x-b.x,a.ee-b.ee,a.ex-b.ex); Base.:-(a::Q)=Q(-a.v,-a.e,-a.x,-a.ee,-a.ex)
Base.:*(a::Q,b::Q)=Q(a.v*b.v,a.v*b.e+a.e*b.v,a.v*b.x+a.x*b.v,a.v*b.ee+2*(a.e*b.e)+a.ee*b.v,a.v*b.ex+a.ex*b.v+a.e*b.x+a.x*b.e)
Base.:+(a::E1,b::E1)=E1(a.v+b.v,a.e+b.e); Base.:-(a::E1,b::E1)=E1(a.v-b.v,a.e-b.e); Base.:-(a::E1)=E1(-a.v,-a.e)
Base.:*(a::E1,b::E1)=E1(a.v*b.v,a.v*b.e+a.e*b.v)
Base.:+(a::J2,b::J2)=J2(a.v+b.v,a.d+b.d,a.dd+b.dd); Base.:-(a::J2,b::J2)=J2(a.v-b.v,a.d-b.d,a.dd-b.dd); Base.:-(a::J2)=J2(-a.v,-a.d,-a.dd)
Base.:*(a::J2,b::J2)=J2(a.v*b.v,a.v*b.d+a.d*b.v,a.v*b.dd+2*(a.d*b.d)+a.dd*b.v)
const SC=Union{Integer,Disk}
Base.:+(a::Q,b::SC)=Q(a.v+b,a.e,a.x,a.ee,a.ex); Base.:+(a::E1,b::SC)=E1(a.v+b,a.e); Base.:+(a::J2,b::SC)=J2(a.v+b,a.d,a.dd)
Base.:+(b::SC,a::TP)=a+b; Base.:-(a::TP,b::SC)=a+(-b); Base.:-(b::SC,a::TP)=(-a)+b
Base.:*(a::Q,b::SC)=Q(a.v*b,a.e*b,a.x*b,a.ee*b,a.ex*b); Base.:*(a::E1,b::SC)=E1(a.v*b,a.e*b); Base.:*(a::J2,b::SC)=J2(a.v*b,a.d*b,a.dd*b)
Base.:*(b::SC,a::TP)=a*b
chain(a::Q,f,g,h)=Q(f,g*a.e,g*a.x,h*(a.e*a.e)+g*a.ee,h*(a.e*a.x)+g*a.ex); chain(a::E1,f,g,h)=E1(f,g*a.e); chain(a::J2,f,g,h)=J2(f,g*a.d,h*(a.d*a.d)+g*a.dd)
Base.inv(a::TP)=(i=inv(a.v); i2=i*i; chain(a,i,-i2,2*(i2*i)))
Base.:/(a::TP,b::TP)=a*inv(b); Base.:/(a::SC,b::TP)=inv(b)*a; Base.:/(a::TP,b::Integer)=a*inv(Disk(b)); Base.:/(a::TP,b::Disk)=a*inv(b)
Base.exp(a::TP)=(f=exp(a.v); chain(a,f,f,f)); Base.cosh(a::TP)=((s,c)=shch(a.v); chain(a,c,s,c))
Base.literal_pow(::typeof(^),a::TP,::Val{2})=a*a; Base.literal_pow(::typeof(^),a::TP,::Val{3})=a*a*a
ball(r)=Disk(0im,r)
const INVODD=ntuple(k->inv(Disk(2k-1)),42)          # 1/(2k-1), k=1.. : coefficient of u^(k-1)
function series3(u::Disk,K)      # f=sum_{k>=0} u^k/(2k+1), f', f''
    f=Disk(0);g=Disk(0);h=Disk(0)
    for k in K:-1:0; h=h*u+2*g; g=g*u+f; f=f*u+INVODD[k+1]; end
    r=mag(u); r<0.6 || throw(Undefined("series"))
    t=r^(K+1)/(1-r); t1=(K+1)*r^K/(1-r)^2; t2=2*(K+1)*K*r^(K-1)/(1-r)^3
    f+ball(t*1.001),g+ball(t1*1.001),h+ball(t2*1.001)
end
atK(r)= r<0.003 ? 6 : r<0.02 ? 9 : r<0.08 ? 13 : r<0.2 ? 22 : 40
ser_atanhc(a::TP)=chain(a,series3(a.v,atK(mag(a.v)))...); ser_atanhc(a::Disk)=series3(a,atK(mag(a)))[1]
const INVFAC=ntuple(k->inv(Disk(ComplexF64(Float64(factorial(big(2k-1)))),Float64(factorial(big(2k-1)))*2U)),16)
function sinhc3(z::Disk)
    r=mag(z)
    if r<1.0
        u=z*z; f,g,h=(Disk(0),Disk(0),Disk(0)); for k in 11:-1:0; h=h*u+2*g; g=g*u+f; f=f*u+INVFAC[k+1]; end
        f+=ball(1e-24); g+=ball(1e-22); h+=ball(1e-20); return f,2*(z*g),2*g+4*(u*h)
    end
    sh,ch=shch(z); i=inv(z); s=sh*i; d=(ch-s)*i; s,d,s-2*(d*i)
end
sinhc(a::TP)=chain(a,sinhc3(a.v)...); sinhc(a::Disk)=sinhc3(a)[1]
const DPI=Disk(complex(Float64(pi)),2.0^-51); const DI=Disk(1.0im,0.0)
function artanh3(w::Disk); f=(log(1+w)-log(DI*(1-w))+DI*DPI/2)/2; g=inv(1-w*w); f,g,2*(w*(g*g)); end
artanh_up(a::TP)=chain(a,artanh3(a.v)...); artanh_up(a::Disk)=artanh3(a)[1]
csqrt(a::TP)=(s=sqrt(a.v); i=inv(s); chain(a,s,i/2,-(i*i*i)/4)); csqrt(a::Disk)=sqrt(a)
PI(x)=DPI
"cos(d deg)+i sin(d deg), d exactly representable"
cisd(d)=(a=d*Float64(pi)/180; (s,c)=sincos(a); Disk(complex(c,s),16U8))
rexp(u)=(s=exp(u); Disk(complex(s),s*4U8))

# artanh(w)/w on the branch artanh_up, for w away from 0; value in mean-value form
athc0(w::Disk)=artanh3(w)[1]*inv(w)
function athc3(w::Disk)
    i=inv(w); q=inv(1-w*w); f=artanh3(w)[1]*i; g=(q-f)*i; fm=athc0(Disk(w.c,0.0))+ball(mag(g)*w.r*UP)
    fm.r<f.r && (f=fm; g=(q-f)*i); f,g,2*((w*(q*q)-g)*i)
end
athc(a::TP)=chain(a,athc3(a.v)...); athc(a::Disk)=athc3(a)[1]

# p^(nu*f)=exp(-Y f), p=(1-w)/(1+w), nu=1/eps: also |p^(nu f)|<=max|p|^(f_min/eps_max) when Re w>0; keep the smaller enclosure
val(a::Disk)=a; val(a::TP)=a.v
function pmaxlog(w::Disk)          # upper bound for log|p| on the disk (<=0), 0 if Re w may be <=0
    rw=real(w.c)-w.r; rw>0 || return 0.0; q=4*rw/(hy(1+w.c)+w.r)^2*(1-1e-12); q>=1 ? -40.0 : log1p(-q)/2*(1-1e-12)
end
function pexp0(Yv::Disk,f::Disk,ep::Disk,w::Disk)
    e1= try exp(-(Yv*f)) catch er; er isa Undefined || rethrow(); ball(Inf) end
    lb=pmaxlog(w)*max(0.0,real(f.c)-f.r)/mag(ep); b=exp(max(lb,-680.0))*(1+1e-10); b<e1.r || !(isfinite(e1.r)) ? ball(b) : e1
end
pexp(Y::Disk,f::Disk,ep::Disk,w::Disk)=pexp0(Y,f,ep,w)
pexp(Y::TP,f::TP,ep::TP,w::TP)=(a=-(Y*f); v=pexp0(Y.v,f.v,ep.v,w.v); chain(a,v,v,v))
pexp(Y::TP,f::Integer,ep::TP,w::TP)=(a=-(Y*f); v=pexp0(Y.v,Disk(f),ep.v,w.v); chain(a,v,v,v))
pexp(Y::Disk,f::Integer,ep::Disk,w::Disk)=pexp0(Y,Disk(f),ep,w)

athcs(a::TP)=athc(a); athcs(a::Disk)=try athc(a) catch er; er isa Undefined || rethrow(); ball(Inf) end   # pexp then uses |p| alone
