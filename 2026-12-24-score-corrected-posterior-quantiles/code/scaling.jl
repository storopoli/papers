include("nuts.jl"); include("est.jl"); using .Core, .Est, Random, Statistics, LinearAlgebra, Printf
BLAS.set_num_threads(1)
# More data, bigger gain: Bayesian logistic regression, d = 5, our own NUTS, variance over 40 segments
# of 500 draws.  usage: julia scaling.jl <number of observations>  (prints one TSV row: observations,
# geometric-mean gain, Fisher divergence D, worst variance per draw of the method and of the basic form in
# Theorem 4, bound (π/8) D, gradients per draw). The paper uses 100, 400, 1600 and 6400.
job(n) = begin
    rng=Xoshiro(n); d=5; A=randn(rng,n,d); A[:,1].=1; β=[0.5,-1,0.7,0,0.3]; y=Float64.(rand(rng,n).<1 ./(1 .+exp.(-A*β)))
    tgt(q)=(η=A*q; μ=1 ./(1 .+exp.(-η)); (dot(y,η)-sum(log1p.(exp.(η)))-sum(abs2,q)/12.5, A'*(y.-μ).-q./6.25))
    r=Core.nuts(rng,tgt,zeros(d);warmup=600,N=20_000); X,G=r.Q,r.G; vr=Float64[]; bd=Float64[]
    Σ=cov(X;dims=2); m=mean(X;dims=2); E=G.+Σ\(X.-m); DF=mean(sum(E.*(Σ*E);dims=1))
    for j in 1:d; qs=[quantile(X[j,:],p) for p in (0.05,0.5,0.95)]
        R=40; a=zeros(3,R); b=zeros(3,R)
        for k in 1:R; I=(k-1)*500+1:k*500; o=Est.estimate(X[:,I],G[:,I],j,(),qs); a[:,k]=o[1]; b[:,k]=o[3]; end
        append!(vr,vec(var(a;dims=2)./var(b;dims=2))); append!(bd,vec(var(b;dims=2)))
    end
    (n,exp(mean(log.(vr))),DF,maximum(bd)*500,basic(X,G,Σ,vec(m)),π/8*DF,r.gs/20_000)
end
Φ(z)=(k=4000; a=-12.0; h=(z-a)/k; h/3*sum((i==0||i==k ? 1 : isodd(i) ? 4 : 2)*exp(-(a+i*h)^2/2)/sqrt(2π) for i in 0:k))   # Simpson
"Largest variance of a single draw's value in the basic form of Theorem 4: reference N(m, Σ), no regression."
function basic(X,G,Σ,m)
    w=0.0
    for j in axes(X,1); s=sqrt(Σ[j,j]); z=(X[j,:].-m[j])./s; e=vec(Σ[:,j]'G)./s.+z; Fz=Φ.(z); ϕ=exp.(-z.^2 ./2)./sqrt(2π)
        for p in (0.05,0.5,0.95); Fq=Φ((quantile(X[j,:],p)-m[j])/s); w=max(w,var(Fq.-(min.(Fz,Fq).-Fz.*Fq)./ϕ.*e)); end
    end; w
end
x = job(parse(Int, ARGS[1])); @printf("%d\t%.4g\t%.4g\t%.4g\t%.4g\t%.4g\t%.1f\n", x...)
