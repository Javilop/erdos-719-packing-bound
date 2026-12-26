# A packing bound for face covers

**Javi Lopez · December 2026**

For a hypergraph of rank r, set k = r + 1 and take as rows the vertex sets spanning simplices. If a maximum packing contains m edge-disjoint simplices, the decomposition into these simplices and the remaining single edges saves at least (10⁻⁴⁷ √(k log k) − 1)m parts below the extremal simplex-free edge count for sufficiently large k.

This is a partial result on [Erdős–Sauer #719](https://www.erdosproblems.com/719). It strengthens the [earlier logarithmic saving](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/logarithm.pdf). The theorem supplies an asymptotic saving. It does not specify a better numerical rank threshold.

For every finite family of k-sets at sufficiently large rank, the covering number by faces is at most `(k − 10⁻⁴⁷ √(k log k)) ν`, where ν is the maximum size of a face-disjoint packing and the logarithm is natural. The rank threshold is independent of the family. The decomposition consequence is Corollary 2 on page 1. This is an asymptotic result.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Earlier work](https://github.com/Javilop/erdos-719)

## Checking the conditional sample

The [sampling guide](SAMPLING.md) proves the version of the tail estimate used at the start of §13. It keeps the factor involving the mean even when the mean is slightly larger than a quarter of the threshold. In particular it allows the sum over all tops regardless of their number. The [six expanded signatures](AuditSample.lean) include the exponential moment calculation, the two tails and the type I union bound. Since version 1.0.1, §12 of the paper states this tail bound under $7\mu\le2M$ and $M\ge4H$, and §13 checks both conditions.

## Where the square-root saving comes from

Reader’s guide to [*A packing bound for face covers*](https://github.com/Javilop/erdos-719-packing-bound/blob/499c46034bc4572a89bd5736bd15f2ae0b95c163/paper.pdf), Erdős #719. Section numbers match PDF pages.

**Start with (9) on page 7 and its proof on page 8.** Write $m=\nu$, $L=\log k$, $h=10^{-80}$, $B=kh$ and $U=\sqrt{BL}$. For sufficiently large $k$, the first marking saves about $Bm$ faces before repairs, by (3). The key is to retain a fraction of order $L/U$ of that saving. This gives $(L/U)Bm=Um$.

**Where the fraction comes from.** In [§§7–8, (9)](https://github.com/Javilop/erdos-719-packing-bound/blob/499c46034bc4572a89bd5736bd15f2ae0b95c163/paper.tex#L244-L277), compare the repair price $P_f$ from (6) with the two packing credits $W_1,W_{10}$. For a contact with weight $y_f>0$, set $u=\log(h^b/y_f)$. The decisive case has $b<200U$ owners and $20L<u<2b\log 10$. Then $W_1\le400U\log 10+L/20$, so

$$
10^{-5}(L/U)W_1 < 0.01L < 0.9G(u)-3.
$$

The bonus $G(u)=L/20$ is earned by allowing type II rows an extra $L/10$ of log growth in §14, (15). Follow (16), (22) and (25) to the first display of §22 for its conversion into credit. In the same low-price regime with $b\ge200U$, §4 after (3) gives $p_b\ge b^2/(5B)$ instead. For $2b\log 10\le u\le2.5k$, the ratio at the top of §8 makes the positive part in (9) vanish.

**What would fail with only a logarithmic gain?** Weakening the theorem alone breaks nothing. Replacing $U$ by $L$ in the marking cap $t=\lceil B+20U\rceil$ does break §4, “First use”. With $t=\lceil B+20L\rceil$, the standardized binomial threshold tends to zero for fixed $h$. The tail tends to $1/2$, so the claimed $k^{-100}$ estimate fails before (3).

Keeping the cap but removing the growing bonus breaks (9) itself. Test its scalar comparison at $b=\lfloor U\rfloor$, $u=U$. Then $W_{10}=0$ and $p_b=-\log(1+2k^{-6})$, since each falling-factorial ratio $(t-i)/(k-i)$ exceeds $h$ for $0\le i<b$. This tests the scalar estimate without asserting that such a contact must occur. A bounded bonus gives $W_1-P_f=O(1)$ by (6), while the required extra term is asymptotic to $10^{-5}L$.

**Final accounting.** [§8, last three displays](https://github.com/Javilop/erdos-719-packing-bound/blob/499c46034bc4572a89bd5736bd15f2ae0b95c163/paper.tex#L279-L292) combine (8) and (9). The retained coefficient is $10^{-5}(1-9.5\cdot1.002/10)=4.81\cdot10^{-7}$ before lower-order losses. This leaves $2zm$ before the protected-face deduction in (3), and hence $zm$ net, with $z=10^{-7}U=10^{-47}\sqrt{k\log k}$. A fraction of order $L/B$ would yield only order $Lm$ before errors, insufficient even to absorb the $3000\delta Bm$ allowance in (8), where $\delta=10^{-12}/U$.

The probability estimates and the construction of the two packing tests are proved in the paper. See [Formal scope](#formal-scope) for the inequalities checked separately in Lean.

## Verification

Run `bash -euo pipefail verify.sh` in this directory with Python 3.10 or later and standard shell utilities. It verifies all file hashes, reruns the checks in the order below and compares their output with [the certificate](certificate.txt). The proof in the paper does not depend on these tests.

- `colour.py` counts all colouring profiles with orbit multiplicities for small ranks, and uses rational bounds for the two prices and bonus changes.
- `geometry.py` verifies the common-neighbour and owner counts on finite representatives.
- `adaptive.py` checks the charges, integrated load estimates, curvature and budget margins on exact inputs.
- `products.py` independently checks product jumps, pointwise inverse bounds and integrated comparisons.

The tests include changes that are required to break particular inequalities. The negative controls concern the proof, with no counterexample to the theorem implied.

A separate [verification guide](VERIFICATION-GUIDE-93hp3h.md) follows the probability argument for Theorem 1. Its companion [packing-constants.py](packing-constants.py) checks 63 of the guide's inequalities and three negative controls in exact rational arithmetic: run `python3 packing-constants.py`.

## Formal scope

Use Lean 4.36.0 and the pinned Mathlib. Run from the project root.

```sh
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
WITH_LEAN=1 bash verify.sh
```

[GitHub Actions](https://github.com/Javilop/erdos-719-packing-bound/actions/workflows/check.yml) checks 15 original algebraic statements with [lean.txt](lean.txt), three incorrect variants, and 44 additional axiom reports including six sampling signatures and 31 altered versions. Four proof roots undergo fresh kernel replay, including their imports.

- [ReadFour](ReadFour.lean) proves the inequality for independent owner choices when each coordinate affects at most four factors.
- [Moment](Moment.lean) and [Initial](Initial.lean) give (13), both probability bounds and the sum over type I classes.
- [Owners](Owners.lean) and [Cond](Cond.lean) prove the incidence bound, the conditional means and the class estimate in terms of actual finite rows.
- `CappedRates.lean` checks the four-factor product inequality, a drift implication and elementary comparisons, including a separate lower bound when the first test is nearly tight.
- `InverseLoad.lean` checks the two cases of the inverse inequality with the rank normalized to one, and implications used for the second-order term and losses.
- `PackingBudget.lean` checks the final two budget divisions and the direct combination in Section 8. In `combine`, M represents Bm and eta represents L/U. The assumptions allow the two asymptotically negligible errors to be bounded by eta times M divided by 100 million.

The formal work covers the specified algebra and static sampling steps. The adaptive selection, other pruning costs, verification of the asymptotic parameters and proof of the complete packing theorem remain written arguments.

## Authorship

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively in mathematical research, proof development, review, writing, software and verification. The bibliography and attribution on pages 23 and 24 distinguish the earlier work.

[Code license](LICENSE) · [Text and data license](LICENSE-DATA)
