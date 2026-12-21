# A packing bound for face covers

**Javi Lopez · December 2026**

For a hypergraph of rank r, set k = r + 1 and take as rows the vertex sets spanning simplices. If a maximum packing contains m edge-disjoint simplices, the decomposition into these simplices and the remaining single edges saves at least (10⁻⁴⁷ √(k log k) − 1)m parts below the extremal simplex-free edge count for sufficiently large k.

This is a partial result on [Erdős–Sauer #719](https://www.erdosproblems.com/719). It strengthens the [earlier logarithmic saving](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/logarithm.pdf). The theorem supplies an asymptotic saving. It does not specify a better numerical rank threshold.

For every finite family of k-sets at sufficiently large rank, the covering number by faces is at most `(k − 10⁻⁴⁷ √(k log k)) ν`, where ν is the maximum size of a face-disjoint packing and the logarithm is natural. The rank threshold is independent of the family. The decomposition consequence is Corollary 2 on page 1. This is an asymptotic result.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Earlier work](https://github.com/Javilop/erdos-719)

## Verification

Run `bash -euo pipefail verify.sh` in this directory with Python 3.10 or later and standard shell utilities. It verifies all file hashes, reruns the checks in the order below and compares their output with [the certificate](certificate.txt). The proof in the paper does not depend on these tests.

- `colour.py` counts all colouring profiles with orbit multiplicities for small ranks, and uses rational bounds for the two prices and bonus changes.
- `geometry.py` verifies the common-neighbour and owner counts on finite representatives.
- `adaptive.py` checks the charges, integrated load estimates, curvature and budget margins on exact inputs.
- `products.py` independently checks product jumps, pointwise inverse bounds and integrated comparisons.

The tests include changes that are required to break particular inequalities. The negative controls concern the proof, with no counterexample to the theorem implied.

## Formal scope

Use Lean 4.36.0 and the pinned Mathlib. Run from the project root.

```sh
lake exe cache get Mathlib.Tactic.Linarith
WITH_LEAN=1 bash verify.sh
```

[GitHub Actions](https://github.com/Javilop/erdos-719-packing-bound/actions/workflows/check.yml) builds the three modules, compares axiom reports for fifteen algebraic lemmas with [lean.txt](lean.txt), runs three deliberately false variants and replays all three modules using the fresh Lean kernel checker.

- `CappedRates.lean` checks the four-factor product inequality, a drift implication and elementary comparisons, including a separate lower bound when the first test is nearly tight.
- `InverseLoad.lean` checks the two cases of the inverse inequality with the rank normalized to one, and implications used for the second-order term and losses.
- `PackingBudget.lean` checks the final two budget divisions and the direct combination in Section 8. In `combine`, M represents Bm and eta represents L/U. The assumptions allow the two asymptotically negligible errors to be bounded by eta times M divided by 100 million.

The formal statements begin with algebraic hypotheses. The random process, probability estimates and complete theorem are established in the written argument.

## Authorship

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively in mathematical research, proof development, review, writing, software and verification. The bibliography and attribution on pages 23 and 24 distinguish the earlier work.

[Code license](LICENSE) · [Text and data license](LICENSE-DATA)
