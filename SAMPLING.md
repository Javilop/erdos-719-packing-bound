# Owner sampling in the packing bound

The [paper](paper.pdf) uses a static sample before starting the adaptive process. The Lean proof here covers the distance-two argument of §9, the conditional means, equation (13), both tails after it, and the sum over the type I classes at the start of §13. The [six checks of the statements](AuditSample.lean) show the assumptions explicitly.

## The margin at the start of §13

Up to version 1.0.0 the second tail estimate of §12 in the paper assumed $M\ge4\mu$, and the application in §13 repeated the proof with $\mu\le (1/4+o(1))M$. Version 1.0.1 of the paper states the following single explicit version, which covers both applications. For a sum $X$ of nonnegative weights bounded individually by $H>0$, put $\mu=\mathbb E X$. Under the four-read hypothesis,

$$
7\mu\le 2M,\quad 4H\le M
\quad\Longrightarrow\quad
\Pr(X\ge M)\le \frac{\mu}{H}\exp\left(-\frac{M}{8H}\right).
$$

Take $a=\mu(e-1)/(4H)$ and $b=M/(4H)$. Applying (13) with $v=1/(4H)$ to the centred exponential gives

$$
(e^b-1)\Pr(X\ge M)\le e^a-1\le ae^a .
$$

Since $e-1<7/4$, we have $2a\le b$ and $2a\le\mu/H$. Also $b\ge1$ implies $e^b-1\ge e^b/2$. This gives the displayed inequality even at mean zero. The [Lean proof](Moment.lean) uses no independence between the individual summands.

For the type I checks use $A=A_f$, $H=2$, $M=A/4-2$. If $A\ge224d+64$, then $7(A/16+2d)\le 2M$ and $M\ge8$. A neighbour sum in a top has mean at most $A/16+2d$. For a star use $j\le A/16$, which holds for all sufficiently large $k$ under the parameter choices of the paper. The self weight is at most two. Thus the probability that any class reaches $A/4$ is at most

$$
\frac12\exp(-A/128)\sum_C\mu_C .
$$

There is no factor counting the classes. This matters because the number of tops is not bounded in terms of the rank. See [the union estimate](Initial.lean) and [the final conditional statement](Cond.lean).

## How to read the formal argument

1. [Owners](Owners.lean) treats rows as finite sets. A free owner $D$ misses at least two elements of the focal row $F$. A common neighbour $B$ of the same size must be obtained by deleting one element of $F\setminus D$ and adding one element of $D\setminus F$. If any such neighbour exists both differences have size two. There are at most four choices. This proves the incidence bound used after conditioning.
2. [ReadFour](ReadFour.lean) averages over a finite list of independent variables by updating coordinates. Each variable may occur in at most four factors. Its basic Hölder step normalizes the conditional moments, applies the arithmetic-geometric mean inequality with ones for missing factors, then averages. The induction integrates the other coordinates first.
3. [Moment](Moment.lean) applies that inequality to $e^{vZ_g}$, with $0\le Z_g\le H$. Convexity on the interval between $0$ and $4vH$ and $1+x\le e^x$ give (13). [Initial](Initial.lean) also proves the first tail, with exponent $-\min(r,r^2/\mu)/(16H)$ for positive $\mu,r$.
4. [Cond](Cond.lean) sets each retained owner of $F$ to true in the starting configuration and samples the remaining relevant owners once each. The probability of true is called $r$ in this file and $s$ in the paper. A neighbour with weight $z_g$ has mean $z_g r^{m_g}$, where $m_g$ counts its resampled owners. This is $y_g/s^a$ in §9, with $a$ the number of common owners. The theorem includes an arbitrary choice of classes and the self weight.

## Scope of the checks

The proof takes the bounds on the class means, the individual weights and the parameter inequalities as hypotheses. It concerns the original conditional sample. Pruning costs elsewhere, continuous-time selection, stopping times and the final combinatorial theorem still require the written argument. The supplied conditional model samples fresh independent coordinates with the others held fixed. No conditioning on subsequent survival is used.

The [audit](verify_sample.py) checks the named public theorems and their axioms, checks six explicit signatures and rejects 31 altered signatures at their proof lines. The unchanged versions must pass with the same transparency setting. A rejected alteration shows the existing term does not prove that particular changed statement. It does not establish that the alteration is mathematically false. The build replays Cond with its imports in a fresh kernel. Run the commands in the [README](README.md) to include this check alongside the earlier tests.
