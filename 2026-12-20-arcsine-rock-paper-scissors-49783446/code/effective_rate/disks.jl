# Rigorous complex disk arithmetic in Float64: Disk(c,r) is the set |z-c|<=r.
# Each operation adds to r a bound for its own rounding error.  Additions, multiplications,
# divisions and square roots of reals are IEEE-correct; for exp, sincos, log, atan, sinh, cosh of
# Float64 we assume a relative error below U8=2^-49 (the library claims about 2^-52).
struct Disk; c::ComplexF64; r::Float64; end
const U=2.0^-53; const U8=2.0^-49; const UP=1+2.0^-46; const TINY=1e-290
struct Undefined <: Exception; msg::String; end
@inline ab(z::ComplexF64)=(abs(real(z))+abs(imag(z)))                 # >= |z|, cheap
# the squares may underflow for |z|<1e-145; then use cruder bounds
@inline hy(z::ComplexF64)=(n=real(z)^2+imag(z)^2; (n>1e-290 ? sqrt(n) : ab(z))*UP)                # >= |z|
@inline hyl(z::ComplexF64)=(n=real(z)^2+imag(z)^2; n>1e-290 ? sqrt(n)*(2-UP) : 0.0)               # <= |z|
Disk(x::Real)=Disk(complex(Float64(x)),0.0)                           # only for exactly representable x
mag(a::Disk)=(hy(a.c)+a.r)*UP
mig(a::Disk)=max(0.0,(hyl(a.c)-a.r)*(2-UP))
"disk containing the real interval [a,b]"
function civ(a::Float64,b::Float64); m=(a+b)/2; Disk(complex(m),max(b-m,m-a)*UP+2U*abs(m)); end
@inline Base.:+(a::Disk,b::Disk)=(c=a.c+b.c; Disk(c,(a.r+b.r+2U*ab(c))*UP+TINY))
@inline Base.:-(a::Disk,b::Disk)=(c=a.c-b.c; Disk(c,(a.r+b.r+2U*ab(c))*UP+TINY))
@inline Base.:-(a::Disk)=Disk(-a.c,a.r)
@inline function Base.:*(a::Disk,b::Disk)
    ma=hy(a.c); mb=hy(b.c); Disk(a.c*b.c,(ma*b.r+mb*a.r+a.r*b.r+8U*ma*mb)*UP+TINY)
end
@inline Base.:+(a::Disk,b::Integer)=a+Disk(b); @inline Base.:+(b::Integer,a::Disk)=a+b
@inline Base.:-(a::Disk,b::Integer)=a-Disk(b); @inline Base.:-(b::Integer,a::Disk)=Disk(b)-a
@inline Base.:*(a::Disk,b::Integer)=(@assert abs(b)<2^20; Disk(a.c*b,(a.r*abs(b)+2U*ab(a.c)*abs(b))*UP+TINY)); @inline Base.:*(b::Integer,a::Disk)=a*b
@inline function Base.inv(a::Disk)
    lo=mig(a); lo>0 || throw(Undefined("inv")); n=real(a.c)^2+imag(a.c)^2; c=complex(real(a.c)/n,-imag(a.c)/n)
    Disk(c,(a.r/(hyl(a.c)*lo)+16U*ab(c))*UP+TINY)
end
@inline Base.:/(a::Disk,b::Disk)=a*inv(b); @inline Base.:/(a::Disk,b::Integer)=a*inv(Disk(b)); @inline Base.:/(b::Integer,a::Disk)=inv(a)*b
@inline Base.literal_pow(::typeof(^),a::Disk,::Val{2})=a*a
@inline Base.literal_pow(::typeof(^),a::Disk,::Val{3})=a*a*a
const EXPMAX=600.0
expm1up(r)= r<1e-3 ? r*(1+r)*UP : (exp(r)-1)*(1+2U8)+4U8*exp(r)
function Base.exp(a::Disk)
    x=real(a.c); x<EXPMAX || throw(Undefined("exp")); m=exp(max(x,-700.0)); s,co=sincos(imag(a.c))
    if x< -690; x+a.r<EXPMAX || throw(Undefined("exp")); return Disk(0im,exp(max(x+a.r,-690.0))*1.001); end
    Disk(complex(m*co,m*s),m*(1+4U8)*(expm1up(a.r)+4U8)*UP+TINY)
end
function shch(a::Disk)     # (sinh, cosh)
    x=real(a.c); abs(x)<EXPMAX || throw(Undefined("sinh")); s,co=sincos(imag(a.c)); sh=sinh(x);ch=cosh(x)
    S=complex(sh*co,ch*s); C=complex(ch*co,sh*s); e=8U8*ch
    sr=expm1up(a.r); cr= a.r<1e-3 ? a.r^2*UP : (cosh(a.r)-1)*(1+2U8)+4U8*cosh(a.r)   # sinh r <= e^r-1 ; cosh r -1
    mS=hy(S)+e; mC=hy(C)+e
    Disk(S,(mS*cr+mC*sr+e)*UP+TINY),Disk(C,(mC*cr+mS*sr+e)*UP+TINY)
end
Base.sinh(a::Disk)=shch(a)[1]; Base.cosh(a::Disk)=shch(a)[2]
function Base.sqrt(a::Disk)    # principal branch; the disk must avoid (-oo,0]
    x,y=real(a.c),imag(a.c); (x>a.r*UP || abs(y)>a.r*UP) || throw(Undefined("sqrt"))
    s=sqrt(a.c); m=hyl(a.c); q=a.r/m*UP; q<1 || throw(Undefined("sqrt"))
    # a posteriori: |sqrt(z)-s| <= |z-s^2|/|s| for the root in the same half-plane
    res=(hy(a.c-s*s)+16U*hy(a.c))/hyl(s)
    Disk(s,(res+hy(s)*min(q,q/2*(1+q)))*UP+TINY)      # 1-sqrt(1-q)<=min(q,q(1+q)/2)
end
function Base.log(a::Disk)     # principal branch
    x,y=real(a.c),imag(a.c); (x>a.r*UP || abs(y)>a.r*UP) || throw(Undefined("log"))
    q=a.r/hyl(a.c)*UP; q<1 || throw(Undefined("log")); L=complex(log(x^2+y^2)/2,atan(y,x))
    Disk(L,(-log1p(-q)*(1+4U8)+8U8*(ab(L)+1))*UP+TINY)
end
