# 93hp3h · A verification route through the probability argument

**Paper.** [A packing bound for face covers](https://github.com/Javilop/erdos-719-packing-bound/blob/499c46034bc4572a89bd5736bd15f2ae0b95c163/paper.tex) at the [submitted revision](https://github.com/Javilop/erdos-719-packing-bound/tree/499c46034bc4572a89bd5736bd15f2ae0b95c163), lines below. The TeX has not changed at 05b9d6f. [Review](https://erdosproblemaday.com/submission/93hp3h). For the later formal work see [SAMPLING.md](https://github.com/Javilop/erdos-719-packing-bound/blob/448f027e2b21522fc15ed443426cdcaede87681c/SAMPLING.md), [signatures](https://github.com/Javilop/erdos-719-packing-bound/blob/448f027e2b21522fc15ed443426cdcaede87681c/AuditSample.lean) and [run](https://github.com/Javilop/erdos-719-packing-bound/actions/runs/51641656252).

The missing implication is Theorem 1. For a finite family of distinct $k$-sets with maximum face-disjoint packing of size $m$, a cover by $(k-1)$-faces exists of size at most $(k-10^{-47}\sqrt{k\log k})m$ for all sufficiently large $k$. The argument below supplies a conservative **sufficient** range $L=\log k\ge1000$ for checking the inequalities. No assertion about a least threshold or the problem at small ranks is intended. This proof has no input from the small packing cutoffs in the other papers. The reviewed one-line decomposition deduction is unchanged.

## 1. The proof in four inequalities

Use the notation of the paper. Write $h=10^{-80}$, $B=kh$, $U=\sqrt{BL}$ and $z=10^{-7}U$. The empty family is trivial. Assume $\tau>(k-z)m$.

1. Equations (1)–(3) save at least $(B-k^{-99}-h(2+2z))m$ by marking base faces. Equations (4)–(7) bound all repairs by $\sum_f y_f P_f$, with $\sum_f y_f\le Bm/2$.
2. In tests $j=1,10$, independently sample each packing owner at rate $s=h/j$. Retain each eligible row $f$ if all its $b_f$ owners were sampled. Its conditional starting weight is $z_f=y_f/s^{b_f}$. A packing of retained rows replaces their sampled owners, hence its expected size is at most $sm$. The adaptive selection lower bound in §§4–6 below gives (8) from this upper bound.
3. Equation (9), with $\lambda=10^{-5}L/U$, gives a repair price at most $(1-\lambda)S_1+9.5\lambda S_{10}-Y_1+7Bm/W_0$. Here $Y_j$ is the sum of input weights in test $j$, $W_0=10^{17}LU$ and $S_j=\sum y_f W_j(f)$. For $u>W_0$ monotonicity gives $W_1\ge W_0/2$, and $S_1\le1.001Bm$ pays for that tail. The positive part is used only via $x_+\ge x$ when summing.
4. Substitution of (8) gives a saving against $Bm$ of at least $(0.0481\cdot10^{-5}-2\cdot10^{-11})Um>2zm$. Indeed $3000\delta B/U=3\cdot10^{-9}/L$, $7B/(W_0U)=7/(10^{17}L^2)$ and the coefficient of $Y_1$ is negative. The remaining marking losses are below $.01zm$. An expected saving above $zm$ contradicts the assumption.

All constants below can be checked on the half-line. For a proposed lower bound on $c k^a L^b$, it suffices that $a\ge0$, $a+b/1000\ge0$ and the bound hold upon replacing $k$ by $10^{400}$ and $L$ by $1000$. Indeed the logarithmic derivative with respect to $L$ is $a+b/L$, and $e^5>100$ by the Taylor polynomial through degree 7. The accompanying arithmetic check applies this rule after clearing rational exponents. It only checks comparisons, not probability arguments.

## 2. First marking, prices and comparison (lines 99–292)

| Lines | What to check | Reason |
|---|---|---|
| 99–129 | The private tips permit paired savings even in a row touching several owners. | For $U_i=B'-i+x_i$ owning a hypothetical uncovered row $B'$, tips $y_i$ must be outside $B'$. Each of these owners has at least two private alternatives after excluding the omission of $x_i$. A private row with $y_i=x_l$ cannot omit $l$. Thus $y_i=x_l,\ y_l=x_i$ needs unequal omissions, and equal tips forbid reciprocal omissions. The former pairs are a matching, with at most one fixed end per equal-tip class. In such a class only one reciprocal option can be lost. Any $a$ remaining lists supply $\ge 2a-1$ incidences of unordered omission pairs, with multiplicity $\le2$. Hall gives at least $a$ distinct pairs. This augments the packing. Counting protected faces gives (1). |
| 130–162 | Drop marks of probability about $h$ with a cap $t=\lceil B+20U\rceil$. | Every jointly marked subfamily of faces of one row omits points of the same colour. Conditioning on that common colour and then the independent target gives $h^b$. Symmetry gives $(t)_b/(k)_b$. With $a=10U/B\le1$ the binomial tail exponent is at most $Ba^2-20Ua=-100L$. The marginal loss is at most $k^{-99}m$. For $b\ge200U$ the logarithmic sum in line 160 gives $p_b\ge b^2/(5B)$ by $t\le1.1 B$, $\log(t/B)\le21U/B$ and $b-1\ge .99 b$. |
| 164–186 | The second marking caps the repair cost for arbitrarily small dual weights. | In the two-colour trial the binomial bound at $a=.1$ gives tail $\le e^{-k/100}$. Thus $\pi\ge2/5$ and $(2\pi)^{-k}\le1+k^{-6}$. The intermediate coin is valid. With no payment, $X_f\le13k/15<7k/8$. The subtracted $10^{-k}$ in (4) therefore costs a relative factor at most $(4/5)^k$ when it matters. The first marking is independent of payment, with no row-independence assumption. |
| 188–218 | A common choice of supporting slopes works on all faces. | For the compact convex set of all possible coordinate gradients, separation from the normal feasibility cone as on line 198 would give a feasible direction of strictly negative right derivative. This proves (5), including equality on all positive coordinates. Testing the one-variable minimum at $.9k$ and at $1-X/k=\exp(-v_f/(k-1))$ gives (6). Every contact meets at least two base constraints. |
| 220–277 | Obtain (9) pointwise. | For $u>2.5k$ the uniform $.9k$ cap suffices. For smaller $u$, $W_1-P_f\ge .9G(u)+.08(p_b)_+-2$ since $W_0=o(k)$ (here $2W_0<k/100$) and $p_b\ge-2k^{-6}$. If $u\ge2b\log10$, the second test is eligible and has argument at least $.4$ times the first. With $x=(u+G(u))/k$ the quotient $W_1/(10W_{10})$ is at most $(1+e^{-x}+e^{-2x}+e^{-3x})^{-1}<.93$. Otherwise split at $20L$ and $200U$. For $b<200U$ and $u>20L$ the term $\lambda W_1$ is at most $.01L<.9L/20-3$. For $b\ge200U$ use $.08p_b\ge.016 b^2/B$ and $bL/U\le b^2/(200B)$. For $u\le20L$ the fixed bonus 6 suffices because $L^2/U<.001$. |

## 3. Sample pruning and the four-read hypothesis (lines 294–442)

Keep the conditioning explicit. The test only restricts the initial set of contacts. In test 10 use $u_f>b_f\log 10$ so $w_f=u_f-b_f\log j>0$. In test 1, $w_f\ge-2k^{-6}$. In either case $z_f=e^{-w_f}\le2$. Suppress rows omitted by (12) **at pruning**. All tests read the original retained family before taking the union of deletions.

* Condition on retaining $f$. An adjacent row shares its unique common star and common top. A still-free owner is at distance at least two from $f$. It can affect at most four neighbours, by deleting and adding one from each of two differences of size two. If $g$ shares $a$ owners with $f$, its conditional mean weight is $y_g/s^a$. The ordinary star bounds are $P_v^*=1$ externally or $j$ on base faces. The excess coincidences are determined by the extra tip of a shared owner. There are at most $kb_f$ exceptional neighbours and at most $b_f^2$ sharing two owners.
* For (10) reverse the direction. Conditioning on the retention of one or two neighbours of a type II or III row fixes at most four of its owners. If $w_f>20L$, its weight is at most $k^{-20}$ anyway. Otherwise $b_f\ge d=\lceil40L\rceil$ forces the factor $s^{d-4}$. This gives the bound $2k^{-20}$ **without** conditioning on $f$ as well.
* With $Z_f=z_f\mathbf1_{\rm retained}$, the expected lost weight from the first deletion in §10 is at most $2k^{-18}Y_j$. For the second, condition first on a type I row. Its expected neighbour load is bounded by $k+9d+2dB+2d^2\le300 kL$. A type I top load $x>A/8$ gives ordered distinct pair weight at least $x(x-2)>1$. Each pair determines one top and at most $k$ further rows. Apply (10) given that pair. The two losses together are below $k^{-15} Bm$. These are aggregate bounds, not pointwise survival estimates.
* In (11) sort an exceptional pair by $\ell_f=\log(s^2/y_f)$, giving both possible charges to the member with smaller $\ell$. Group the other by $n=\lfloor(\ell_f)_+\rfloor$. The joint product has mean $y_g y_f/s^a$. Dividing by $k y_g$ and using $a\le1$ externally and $a\le2$ on base faces gives the series on lines 371–375. Its sum is at most $10^9(s+1/k)<10^{-6}$ by $e^{1-n}\le3\cdot2^{-n}$.
* For (12), put $n=\lfloor a_f\rfloor$ and $\alpha_n=10^{-8}/(n+1)^2$. A responsible top forces $\alpha_n<64s$, hence $n\ge10^{30}$. The inequality $y_g/s\le2s\le\alpha_n k/32$ follows uniformly from $n\le20L+12$. Thus at most $32/(s\alpha_n)$ responsible tops contain $g$, since the other weights summed over tops have total at most $k/s$. Distribute each top's charge in proportion to $y_g/s$. The ratio to $y_g$ is bounded by the series on line 392, which is dominated termwise by $2^{-n}$ starting at $n=1000$.
* For (13), integrate successive independent free coordinates. Hölder with exponent four, padding with ones, bounds the exponential moment by the product of the fourth norms. The chord of $e^{4vx}$ on $[0,H]$ gives $\exp(\mu(e^{4vH}-1)/(4H))$. The usual excess bound is $\exp[-\min(r,r^2/\mu)/(16H)]$. For many classes retain the prefactor. If $7\mu\le2M$ and $M\ge4H$, setting $a=\mu(e-1)/(4H)$ and $b=M/(4H)$ gives $2a\le\min(b,\mu/H)$ and $(e^b-1)\Pr(X\ge M)\le ae^a$. Hence $\Pr(X\ge M)\le(\mu/H)e^{-M/(8H)}$. This includes the borderline application in §13 where $M\ge4\mu$ alone is insufficient.

Here are numerical margins for the original conditional sample. $Q=k^{1/10}$, $A=10^6(1+LQ)$, $A_f=10^{-8}k/a_f^2\ge10^{-11}k/L^2$, $\rho_f=.01/a_f\ge10^{-4}/L$ and $\delta=10^{-12}/U$. All exponents in the last column are at least $100L$.

| Check | Bound before applying (13) | Exponent lower bound |
|---|---|---|
| I, closed | Subtract self weight at most 2. The excess is at least $(k+\mu_f)\rho_f/8$ over mean $\le k+\mu_f+9d$. | $k\rho_f^2/4096$ |
| I, classes | $M=A_f/4-2$, $\mu\le A_f/16+2d$, $A_f\ge224d+64$, $H=2$. | $A_f/256$ |
| II/III, degree | Exclude exceptional type I. Mean at most $k+2(j-1)B+2k^{-18}$, threshold $1.4k$. | $k/10000$ |
| II/III, classes | Star in measured sum or top of other II/III rows. Mean at most $10+2k^{-19}$, threshold at least $A/8-2$. | $A/256$ |
| II/III, small star weights | $H=k^{-20}$. After subtracting self the excess is at least $\delta/8$ over mean at most 11. | $k^{20}\delta^2/11264$ |

For the ordinary class tests sum the prefactors via the total neighbour mean at most $600kL$ (count stars and tops separately). There are just $k$ small-weight star tests. These local failure probabilities together are below $k^{-12}$. For II/III, writing $J_f$ for pruning survival, line 440 can use the explicit upper bound
$$
\mathbb E[J_f H_f(0)\mid f\text{ retained}]\le k+2(j-1)B+4.
$$
This adds at most one for exceptional type I neighbours and two for self. No division by a survival probability is used.

## 4. Suppressed dynamics, with the exit convention (lines 437–535)

Between removals the growth equations are locally Lipschitz. Each row leaves at most once. Its weight is bounded by the scheduled level in (15), at most $Q$ and at most $k^{-10}$ in type III. Thus a dominating marked Poisson clock exists for each finite instance on the bounded time interval $[0,4L]$.

With the pruned sample fixed, suppress selections in $N[f]$ and the private departure of $f$. Run an independent unit exponential against the accumulated suppressed rate. While $f$ lives the missing rate is $K_f=H_f+(K_f-H_f)$, and choosing a suppressed event proportional to its instantaneous rate at the ring restores the original first-event law. Only the selection of $f$ counts towards its probability. Since $q_f(t)=z_f\exp(\int_0^t K_f-d_f t)$, the probability of choosing $f$ is exactly $z_f\mathbb E_f\int_0^{\tau_f} e^{-d_ft}dt$. Each row gets its own comparison law. All probabilities added at the end refer to the **same original process**.

For a live proper neighbour $g$, the removed hazard mass $R_g$ is the weight of the two closed neighbourhoods' intersection. It is bounded by the sum of the common star and common top loads. A permitted random event affects at most four proper neighbours of $f$, by distance two. For $x_g=\alpha\beta_g q_g$ and a set $D$ of affected terms, apply AM–GM to $1/(1+x_g)$ padded with ones to four entries. The relative product jump is at most $-\sum_{g\in D}x_g/(4(1+x_g))$. This cancels the continuous derivative if $(\log\beta_g)'\le d_g-R_g$. The linear sum cancels directly. A deterministic departure can only decrease each observable.

For a bounded stop, freeze before the deterministic removals at the first qualifying level and include a random jump when that jump stops the process. In the Poisson construction, integrate over the time and independent mark of one distinguished candidate. Deleting it leaves the preceding history unchanged. The factor $n$ for its possible positions converts the $n$-event Poisson weight into the intensity times the $(n-1)$-event weight. Thus expected jump changes up to the stop equal the integral of their predictable rates, including when a candidate crosses the stop by a jump. Continuous level times tie a random candidate with probability zero. This proves the stopped inequalities in (18), also for piecewise absolutely continuous factors with adapted derivatives.

At the first crossing of a live sum $X$ through $M$, if the factors are at least $b$ and individual weights at most $Q'$, the two exponents in (19) are
$$
N=\alpha X(0)/4,\qquad D=\alpha bM/(4(1+\alpha b Q')).
$$
Stop at the crossing or the horizon unconditionally. Nonnegativity gives a bound for the intersection with the event on the factors. For $D\ge1$ this bound is at most $2\min(1,N)e^{N-D}$. This last form allows summation over arbitrarily many tops.

For I take $\beta_g=e^{-2A_ft}$, permissible until $f$ exits. Its scheduled time is $a_f/K_f$, so the exponent loss is below $.001\rho_f$. For the degree use $\alpha=\rho_f/(100Q)$, $M=K_f-Q$, $Q'=Q$. Since $Q\le k\rho_f/100$, the gap $D-N\ge k\rho_f^2/(1000Q)$. For classes use $\alpha=1/(4Q)$, $M=A_f-Q$, $X(0)\le A_f/4$. Here $D-N\ge A_f/(32Q)$. Both gaps exceed $100L$, and all class starting loads sum to at most $2K_f\le 1204kL$. The suppressed premature-exit probability is below $k^{-12}$.

## 5. Integrated loads for types II and III (lines 537–619)

Let $t_0=5W_0/k$, $\theta=k/(QL^6)$, $c_0=1-L^{-5}$. The small quantities needed here satisfy
$$
t_0/\delta=5\cdot10^{-51}L^2,\quad
2At_0\le.01/L^6,\quad 88AL/k\le .001\delta/L,\quad
4Q/k\le.001\delta/L .
$$
For each class by $f$ use **proper neighbours with $w_g>20L$**. With $r_g=\min(R-t,4\log(Q/q_g)/k)$ we have $r_g'\le-1$ almost everywhere, $\theta r_g q_g\le4/L^6$ and $R_g r_g\le2At_0$. Apply the four-jump bound of §4 above to the integral-times-product in lines 560–571. The bracket there is bounded above by
$$
1-L^{-5}+(-1+.01/L^6)/(1+4/L^6)<0.
$$
The predictable jump argument still applies if the minimum defining $r_g$ changes branch. At the endpoint $r_g=0$, the direct product derivative in line 569 requires no division by $r_g$.

Take at most $2L^3$ horizons with spacing at most $\delta/(1000L)$ ending at $t_0$. At each horizon $R$ stop also at $\tau_f$. For a star, the target $jR+\delta/(10L)$ multiplied by $c_0$ exceeds $R X(0)$ by at least $\delta/(20L)$, since $X(0)\le j+\delta/4$ and $(10L^{-5}+\delta/4)t_0 L/\delta<.002$. For a top the same difference holds with target $\delta/(10L)$ and $X(0)\le k^{-19}$. The probability bound has exponent gap at least $\theta\delta/(80L)>100L$. Keep the numerator factor $\theta R X(0)/4$ for tops, whose sum is at most $3\theta t_0k/8<k^2$. Stars number $k$. The union has probability below $k^{-12}$.

Use the next mesh point. This adds at most $.01\delta/L$ for a star. The rows with $w_g\le20L$ disappear by $88L/k$, costing at most $88AL/k$ in a class integral. Integration of the focal row itself costs at most $4Q/k$. Thus on the good event the bounds in (20) hold with error **$.12\delta/L$ per class**. Before $t_0$ this bounds the integral of $R_g$ by $jt+.24\delta/L$ for a type II or III neighbour. For I, its own lifespan at most $22L/k$ bounds this integral by $44AL/k$. After $t_0$ only type III remains, and the star barrier and size of the common top give $R_g\le j+\delta+(k+1)k^{-10}<d_g$. Consequently the factors in line 585 satisfy their drift condition on all paths and are at least $b_*=\exp(-\delta/L)$ on the good event.

The following are lower bounds on $D-N$ in (19) **jointly** with that event.

| Barrier | $Q',\alpha,M$ | Gap |
|---|---|---|
| Degree through $t_0$ | $Q,1/(10Q),2k-Q$ with $X(0)\le1.5k$ | $k/(200Q)$ |
| Ordinary class through $t_0$ | $Q,1/(4Q),A-Q$ with $X(0)\le A/4$ | $A/(32Q)$ |
| Type III star throughout | $k^{-10},k^2,P_v^*+\delta-k^{-10}$ with $X(0)\le P_v^*+\delta/4$ | $k^2\delta/8$ |

Each exceeds $100L$ using $k^{-8}<\delta/1000$. Summing ordinary class starting loads costs at most $3k$. After $t_0$ the surviving stars bound $H_f$ by $k+2(j-1)B+\delta k<2k$ and all tops have load $\le(k+1)k^{-10}$. Total probability of failure of (20) or a premature exit is below $k^{-12}$, uniformly given the pruned sample. The joint-event formulation avoids conditioning the drift bound on future success.

Now average over the sample conditional on retention of $f$. Put $E=$ survival of pruning, success of (20), and reaching the scheduled log growth. For any stop up to exit the linear observable of (18) gives
$$
\mathbb E[\mathbf1_E H_f]\le Q+e^{\delta/L}\big(k+2(j-1)B+4\big)
\le K_0=k(1+10\delta)+4(j-1)B.
$$
The first term includes self, the second uses the §3 initial expectation above. A deleted sample contributes zero. This is the unconditional-in-success estimate needed at the next step.

## 6. The inverse clock and both packing estimates (lines 621–691)

Let $b=b(f)$ be the scheduled log growth, distinct from $b_f$. Stop the inverse clock at exit on bad paths too. On $E$, its derivative is $x=1/\max(k/4,H_f)$ almost everywhere. The excess over the tangent in (23) is exactly $H_f(x-1/K_0)^2$ for $H_f\ge k/4$. Below that floor it is at least $2/k$, enough for the asserted quadratic term. For levels beyond $u_*=\min(b,2kt_0)$ the clock has already run for at least $t_0$, hence $x\ge1/K_0$. The signed error $\Delta$ in line 641 has absolute value at most $8t_0\le .0008$. For $D(t)=\int_0^t e^{-d_fa}da$, Taylor at $b/K_0$ loses at most $12 e^{-d_f b/K_0}\Delta^2$ since $d_f\le11$. By Cauchy and $12u_*\le k/8$, the curvature in (23) absorbs this loss. This proves (24) without a uniform upper bound on the untruncated logarithmic cost.

At each inverse level use the preceding estimate on $\mathbb E[\mathbf1_E H_f]$. With $p_f=\Pr(E^c\mid f\text{ retained})$, the integrated deficit costs at most $p_f e^{-d_f b/K_0}u_*/K_0\le p_f D(b/K_0)$. Losing the baseline off $E$ costs one further factor $p_f$, giving (25). All stopping times and weights are bounded for a fixed finite instance.

* For II use $b=w_f+L/10\ge w_f+G(w_f)$. For III use $b\ge(1-1/T)w_f$ unless cut off at $kL$, in which case $e^{-d_fkL/K_0}\le k^{-.9}\le\delta/100$. Concavity yields the factors in §22, since $1/T=10^{-4}\delta$. In (16) the retention probability times $z_f$ is exactly $y_f$. Use $\max(0,1-2p_f)$ before reducing the coefficient. Summing the resulting loss costs at most $2k(k^{-15}Bm+2k^{-12}Y_j)$ using §3 and §5.
* For I the same calculation with $d_f=0$ gives, after multiplying by $k$, at least $(1-k^{-12})k a_f/((k+\mu_f)(1+\rho_f))$ per unit of retained starting weight when not pruned. This exceeds $W_j(f)+5-a_f\mu_f/k$ by $a_f\rho_f=.01$ and $W_j(f)\le a_f-6$. The aggregate losses from exceptional pairs and omitted tops are each at most $10^{-6}Y_j$. Local pruning losses beyond these are at most $22Lk^{-12}Y_j$.
* Therefore $(1-1000\delta-.001\mathbf1_{j=10})S_j\le Bm/j+2\cdot10^{-6}Y_j+k^{-5}Bm$. For $j=1$ use $k^{-5}<\delta/10$ and $\delta<10^{-10}$. For $j=10$ use $Y_j\le Bm/2$ and $1.002\cdot.999/10=.1000998$. These imply both inequalities in (8). Section 1 above now finishes the assertion.

## 7. Scope of the checks

The original four Python checks were rerun, including 2,190 joint marking tests and the owner-geometry controls. They illustrate the inequalities. The later Lean development covers the four-read estimate, conditional means, the tails and the class union estimate with explicit hypotheses. It does not formalize the continuous-time law or the whole theorem. The companion script `python3 packing-constants.py` checks 63 inequalities and three negative controls by exact rational arithmetic. The argument for the theorem remains a written proof. The older case calculations in some scripts are unnecessary for the final coefficients.

Prepared with OpenAI Codex using the paper, the author's existing checks and an earlier reading by Claude. No human peer review is asserted.
