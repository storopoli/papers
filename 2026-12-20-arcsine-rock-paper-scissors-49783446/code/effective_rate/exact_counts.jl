# Exact win and loss counts of the two games for the simple random walk, 1 <= n <= N.
# Usage: julia -t 6 --project=. exact_counts.jl 500 ../../data/exact_counts_500.csv      All arithmetic is in fixed-width unsigned integers of
# more than N bits; every number that occurs is at most 2^N, so there is no overflow.
using BitIntegers
BitIntegers.@define_integers 576
const N=parse(Int,ARGS[1]); const FL=length(ARGS)>=3 && ARGS[3]=="float"; const U= FL ? Float64 : N<=120 ? UInt128 : N<=250 ? UInt256 : N<=500 ? UInt512 : UInt576
@assert N<=570
# out[j+1,u+1] = number of paths that first reach m at time u with j = #{1<=k<=u : c(S_k)}
function pre!(out,cur,nxt,m,c)
    fill!(out,0); m==0 && (out[1,1]=1; return)
    fill!(cur,0); fill!(nxt,0); off=N+1; cur[1,off]=1
    for u in 1:N
        fill!(nxt,0)
        for s in max(-u,m-(N-u)):min(m,u)          # only heights from which m can still be reached
            iseven(s+u) || continue
            k=c(s) ? 1 : 0; tgt= s==m ? view(out,:,u+1) : view(nxt,:,s+off)
            for d in (-1,1)
                r=s+d; (r>=m || abs(r)>u-1) && continue
                src=view(cur,:,r+off); @inbounds @simd for j in 1:u; tgt[j+k]+=src[j]; end
            end
        end
        cur,nxt=nxt,cur
    end
end
# out[i+1,L+1] = number of paths of length L from m that stay <= m with i = #{1<=k<=L : c(S_k)}
function post!(out,cur,nxt,m,c)
    fill!(out,0); fill!(cur,0); cur[1,1]=1; out[1,1]=1
    for L in 1:N-m
        fill!(nxt,0)
        for d in (L&1):2:L
            k=c(m-d) ? 1 : 0; tgt=view(nxt,:,d+1)
            for e in (-1,1)
                r=d+e; (r<0||r>L-1) && continue
                src=view(cur,:,r+1); @inbounds @simd for i in 1:L; tgt[i+k]+=src[i]; end
            end
            o=view(out,:,L+1); @inbounds @simd for i in 1:L+1; o[i]+=tgt[i]; end
        end
        cur,nxt=nxt,cur
    end
end
function main()
    tot=zeros(U,4,N); lk=ReentrantLock(); jobs=Channel{Int}(N+1); foreach(m->put!(jobs,m),0:N); close(jobs)
    Threads.@sync for _ in 1:Threads.nthreads()
      Threads.@spawn begin
        pf=zeros(U,N+3); sf=zeros(U,N+3); pre=zeros(U,N+2,N+1); post=zeros(U,N+2,N+1); c1=zeros(U,N+2,2N+2); c2=zeros(U,N+2,2N+2); t=zeros(U,4,N)
        for m in jobs, (g,cp,cq) in ((1,s->s<=0,s->s>0),(2,s->s>=0,s->s<0))
            pre!(pre,c1,c2,m,cp); post!(post,c1,c2,m,cq)
            for L in 0:N-m
                # pf[j+1] = #{i < j}, sf[j+1] = #{i > j}; additions only
                pf[1]=0; for j in 1:N-L; pf[j+1]=pf[j]+(j-1<=L ? post[j,L+1] : zero(U)); end
                fill!(sf,0); for j in L-1:-1:0; sf[j+1]=sf[j+2]+post[j+2,L+1]; end
                for u in (m==0 ? (0:0) : (m:2:N-L))
                    n=u+L; n==0 && continue
                    w=zero(U); l=zero(U)
                    @inbounds @simd for j in 1:u+1; p=pre[j,u+1]; w+=p*sf[j]; l+=p*pf[j]; end
                    t[2g-1,n]+=w; t[2g,n]+=l
                end
            end
        end
        lock(lk) do; tot.+=t; end
      end
    end
    # game 1: i>j is Alice's win. game 2: i<j is Bob's win (j counts S>=0 before the peak)
    open(ARGS[2],"w") do io
        println(io,"n,A>B,B>A,B>C,C>B")
        for n in 1:N; println(io,n,",",tot[1,n],",",tot[2,n],",",tot[4,n],",",tot[3,n]); end
    end
    ok=all(3:N) do n; a=big(tot[1,n])-big(tot[2,n]); b=big(tot[4,n])-big(tot[3,n]); 16a>=big(2)^n && 16b>=big(2)^n; end
    println("n<=$N: both margins >= 1/16 for 3<=n: ",ok)
end
main()
