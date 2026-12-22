# Upper bounds for Q_n (probability that the first-named player loses, ties counted one half) for all n<=N, in Float64.
# Usage: julia -t 8 finite_dp.jl 2500 420 ../../data/finite_dp_2500.csv   (N, M, output; about 45 minutes; the summary is in data/finite_dp_2500.txt)
# The path is split at the first maximum, of height m and time u.  Only products and sums of non-negative numbers occur, and
# every result at length n=u+L is reached by a chain of at most 5n rounded operations if n>=M+16: u in pre!, 3L/2+1 in post!, L+2 for the
# partial sums pl, u+2 for the sum over j, n/2+1 for the sum over L (per height, in qm), M+12 for the sum over m and the threads.
# Halving is exact.  So the relative error is below 5n*2^-53*1.01 < 1e-11 (n<=10^4); underflow costs less than 1e-290.  Heights m>M are counted as losses: P(max>M)<=2 exp(-M^2/(2n)) (reflection and Hoeffding).
const N=parse(Int,ARGS[1]); const M=parse(Int,ARGS[2]); const OFF=div(N,2)+4
# pre[j+1,u] = P(first visit to m at time u, j = #{1<=k<=u : c(S_k)})
function pre!(pre,W,m,c)
    fill!(pre,0.0); fill!(W,0.0); W[1,OFF]=1.0
    for u in 1:N
        lo=max(-u,m-(N-u)); isodd(lo+u) && (lo+=1)
        for s in lo:2:min(m-1,u)
            k=c(s) ? 1 : 0; t=view(W,:,s+OFF); a=view(W,:,s-1+OFF)
            if s==m-1; @inbounds @simd ivdep for j in 1:u; t[j+k]=0.5*a[j]; end
            else; b=view(W,:,s+1+OFF); @inbounds @simd ivdep for j in 1:u; t[j+k]=0.5*(a[j]+b[j]); end; end
            k==1 && (t[1]=0.0); k==0 && (t[u+1]=0.0)
        end
        if u>=m && iseven(u-m)
            k=c(m) ? 1 : 0; t=view(pre,:,u); a=view(W,:,m-1+OFF); @inbounds @simd ivdep for j in 1:u; t[j+k]=0.5*a[j]; end
        end
    end
end
# post[i+1,L+1] = P(a walk of length L from m stays <=m, i = #{1<=k<=L : c(S_k)})
function post!(post,W,m,c)
    fill!(post,0.0); fill!(W,0.0); W[1,1]=1.0; post[1,1]=1.0
    for L in 1:N-m
        o=view(post,:,L+1)
        for d in (L&1):2:L
            k=c(m-d) ? 1 : 0; t=view(W,:,d+1); b=view(W,:,d+2)
            if d==0; @inbounds @simd ivdep for i in 1:L; t[i+k]=0.5*b[i]; end
            else; a=view(W,:,d); @inbounds @simd ivdep for i in 1:L; t[i+k]=0.5*(a[i]+b[i]); end; end
            k==1 && (t[1]=0.0); k==0 && (t[L+1]=0.0)
            @inbounds @simd ivdep for i in 1:L+1; o[i]+=t[i]; end
        end
    end
end
function main()
    Q=zeros(2,N); win=zeros(2,N); lk=ReentrantLock(); jobs=Channel{Int}(M); foreach(m->put!(jobs,m),1:M); close(jobs)
    Threads.@sync for _ in 1:Threads.nthreads()
      Threads.@spawn begin
        pre=zeros(N+2,N); post=zeros(N+2,N+1); W1=zeros(N+2,OFF+M+4); W2=zeros(N+2,N+4); q=zeros(2,N); w=zeros(2,N); qm=zeros(N); wm=zeros(N); pl=zeros(N+3); pw=zeros(N+3)
        for m in jobs, (g,cp,cq) in ((1,s->s<=0,s->s>0),(2,s->s>=0,s->s<0))
            pre!(pre,W1,m,cp); post!(post,W2,m,cq); fill!(qm,0.0); fill!(wm,0.0)
            for L in 0:N-m
                # game A: the favoured player loses if i<j; game B: if i>j.  pl[j+1]=P(loss|j)+P(tie|j)/2, pw the same for the win
                a=0.0; for j in 0:N-L; x= j<=L ? post[j+1,L+1] : 0.0; pl[j+1]=a+0.5x; a+=x; end
                a=0.0; for j in L+1:N-L; pw[j+1]=0.0; end; for j in L:-1:0; x=post[j+1,L+1]; pw[j+1]=a+0.5x; a+=x; end
                g==2 && ((pl,pw)=(pw,pl))
                for u in m:2:N-L
                    x=0.0; y=0.0; @inbounds @simd for j in 1:u+1; p=pre[j,u]; x+=p*pl[j]; y+=p*pw[j]; end
                    qm[u+L]+=x; wm[u+L]+=y
                end
            end
            for n in 1:N; q[g,n]+=qm[n]; w[g,n]+=wm[n]; end
        end
        lock(lk) do; Q.+=q; win.+=w; end
      end
    end
    # m=0: a tie in game A, a loss in game B; P(max=0 at length n)=binom(n,floor(n/2))/2^n
    c=1.0; for n in 1:N; isodd(n) && (c*=n/(n+1)); Q[1,n]+=c/2; win[1,n]+=c/2; Q[2,n]+=c; end
    open(ARGS[3],"w") do io; println(io,"n,QA,QB"); for n in 1:N; println(io,n,",",Q[1,n],",",Q[2,n]); end; end
    up(g,n)=Q[g,n]*(1+1e-11)+2exp(-M^2/(2n))+1e-14
    println("largest |Q+win-1| (a check, includes the omitted heights): ",maximum(abs(Q[g,n]+win[g,n]-1) for g in 1:2 for n in 1:N))
    for g in 1:2, a in (7,501); r=a:N; a<=N && (v=maximum(up(g,n) for n in r); n=argmax(n->up(g,n),r); println("game ","AB"[g],": Q_n <= ",v," for ",a,"<=n<=",N,", largest at n=",n,"; below 15/32: ",v<15/32)); end
end
main()
