# Checks that the density estimator of Purohit, Schultz & Kofke (2019, eqs. 13-18), integrated over q,
# equals our CDF identity. Non-Gaussian target, deliberately wrong Gaussian reference, no sampling.
# Their periodic-box boundary constant is replaced by the one for tails that vanish at infinity.
using Printf
# erf-free: build everything on a fine grid by the trapezoid rule
φ(t)=exp(-t^2/2)/sqrt(2π)
dx=5e-4; x=collect(-14:dx:14)
cum(y)=(c=similar(y); c[1]=0.0; for i in 2:length(y); c[i]=c[i-1]+(y[i]+y[i-1])/2*dx; end; c)
trap(y)=(sum(y)-(y[1]+y[end])/2)*dx
w(t)=.35φ((t+1.2)/.7)/.7+.65φ((t-1)/1.1)/1.1
dw(t)=.35φ((t+1.2)/.7)/.7*(-(t+1.2)/.49)+.65φ((t-1)/1.1)/1.1*(-(t-1)/1.21)
p=w.(x); s=dw.(x)./p
m,sd=.4,1.6; ρ=φ.((x.-m)./sd)./sd; F=cum(ρ).+0.0; r=-(x.-m)./sd^2   # wrong reference on purpose
H(a)=a>0 ? 1.0 : a==0 ? .5 : 0.0
idx(q)=round(Int,(q+14)/dx)+1
f(k)=(min.(F,F[k]).-F.*F[k])./ρ
vel(k)=ρ[k].*(H.(x.-x[k]).-F)./ρ
ours(k)=F[k]-trap(p.*f(k).*(s.-r))
psk(k)=ρ[k]-trap(p.*vel(k).*(s.-r))
# trust region: reference tail must dominate, so restrict q to [-9,3]
ks=idx(-9.0):10:idx(3.0); d=[psk(k) for k in ks]
C=zeros(length(ks)); for i in 2:length(ks); C[i]=C[i-1]+(d[i]+d[i-1])/2*10dx; end
P=cum(p)
for q in (-2.,-1.,0.,1.,2.5)
  k=idx(q); i=findfirst(==(k),ks)
  @printf("q=%5.1f  density: PSK %.5f true %.5f | CDF: integrated PSK %.5f  ours %.5f  true %.5f\n",q,d[i],p[k],C[i],ours(k),P[k])
end
k=idx(.7); D=(f(k+1).-f(k-1))./(2dx); V=vel(k); ok=(abs.(x).<6).&(abs.(x.-x[k]).>.01)
@printf("max|∂f_q/∂q - PSK velocity| = %.2e (velocity scale %.3f)\n",maximum(abs.(D.-V)[ok]),maximum(abs.(V[ok])))
