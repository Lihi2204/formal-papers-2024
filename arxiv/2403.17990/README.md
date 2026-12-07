# Noncommutative Hölder Inequality for Weak Schatten Classes (`arXiv:2403.17990`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yi C. Huang and Sijie Luo, *On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class* (`arXiv:2403.17990`, publication date `2024-03-26`; no `vN` version suffix is recorded in the staged metadata `SOURCE_LICENSE.txt`).

## Formalization Notes

Compiled source checked: `HuaY-LuoSJ-HolderSchatten.ltx` (Yi C. Huang and Sijie Luo, *On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class*, `arXiv:2403.17990`, publication date `2024-03-26` per `SOURCE_LICENSE.txt`; no `vN` version suffix is recorded in the staged metadata).

### 1. Section 2 Sharpness-Proof Discrepancy (`HuaY-LuoSJ-HolderSchatten.ltx`, lines 394–396)

#### Compiled source statement

In Section 2 (*Proof of Theorem 1.4*, lines 394–396), the paper writes:

> For the sharpness of the Hölder inequality, it suffices to note that in above reasoning, the inequality is saturated by the particular choices where $T$ (resp. $S$) is given by the rank $n$ diagonal operator with diagonal values $\{k^{-1/p}\}_{1\leq k\leq n}$ (resp. $\{k^{-1/q}\}_{1\leq k\leq n}$).

#### Note

For any $p, q, r > 0$ satisfying $1/r = 1/p + 1/q$ and any finite rank $n \ge 1$, the inequality $\|TS\|'_{r,\infty} \le \|T\|'_{p,\infty} \|S\|'_{q,\infty}$ is **not** saturated by these rank-$n$ choices:

1. **Aligned rank-$n$ diagonal operators give an exact strict ratio**: If $T = \mathrm{diag}(k^{-1/p})_{1 \le k \le n}$ and $S = \mathrm{diag}(k^{-1/q})_{1 \le k \le n}$ with respect to the same orthonormal basis ordering, then $TS = \mathrm{diag}(k^{-1/r})_{1 \le k \le n}$ has $\|T\|_{p,\infty} = \|S\|_{q,\infty} = \|TS\|_{r,\infty} = 1$. In the renormalized quasi-norms, $\|T\|'_{p,\infty} = p^{1/p}$, $\|S\|'_{q,\infty} = q^{1/q}$, and $\|TS\|'_{r,\infty} = r^{1/r}$, so
   $$\|TS\|'_{r,\infty} = \frac{r^{1/r}}{p^{1/p} q^{1/q}} \|T\|'_{p,\infty} \|S\|'_{q,\infty} < \|T\|'_{p,\infty} \|S\|'_{q,\infty},$$
   because $\frac{p^{1/p} q^{1/q}}{r^{1/r}} = \frac{(p+q)^{1/p+1/q}}{q^{1/p} p^{1/q}} > 1$ for all $p, q > 0$.
2. **Every pair of operators with those finite singular-value spectra gives strict inequality**: Even without assuming common eigenbasis alignment (or diagonalizability), any bounded operators $T, S$ with singular values $\mu(m, T) = (m+1)^{-1/p}$ and $\mu(m, S) = (m+1)^{-1/q}$ for $0 \le m < n$ and $0$ for $m \ge n$ satisfy $\|T \circ S\|'_{r,\infty} < \|T\|'_{p,\infty} \|S\|'_{q,\infty}$ strictly. Setting $\alpha = r/p \in (0, 1)$, $\beta = r/q$, and $j_1 = \lfloor \alpha(m+1) \rfloor$, $j_2 = m - j_1$ for each $0 \le m < n$ gives $j_1 + 1 > \alpha(m+1)$ strictly and $j_2 + 1 \ge \beta(m+1)$, whence
   $$(m+1)^{1/r} \mu(m, T \circ S) \le (m+1)^{1/r} \mu(j_1, T)\mu(j_2, S) < \frac{p^{1/p} q^{1/q}}{r^{1/r}}$$
   for all $0 \le m < n$, while $\mu(m, T \circ S) = 0$ for $m \ge n$. Taking the finite maximum over $0 \le m < n$ yields strict inequality.

#### Compiling Lean 4 counterexamples

- `ContinuousLinearMap.aligned_diag_renormWeakSchattenNorm_eq_lt` (`Papers/arxiv_2403_17990/SharpnessAndErrata.lean`): proves the exact ratio $r^{1/r}/(p^{1/p}q^{1/q})$ and strict inequality `<` for aligned rank-$n$ diagonal operators `diagRankOp` on any Hilbert space carrying an $n$-tuple of orthonormal vectors (`hn : 0 < n`).
- `ContinuousLinearMap.aligned_diag_lp_strict_suboptimal` (`Papers/arxiv_2403_17990/SharpnessAndErrata.lean`): concrete specialization on $\ell^2(\mathbb{N}, \mathbb{C})$ using `lp.diagonalCLM` on `lp.finInvRpowSeq p n` and `lp.finInvRpowSeq q n`.
- `ContinuousLinearMap.finiteRank_diag_strict_ineq_of_singularValues` (`Papers/arxiv_2403_17990/SharpnessAndErrata.lean`): proves strict inequality `<` for *arbitrary* bounded operators $T, S$ on any normed space having those finite singular-value spectra for any $n \ge 1$.

#### Repaired asymptotic sharpness argument and theorems

The constant `1` in Theorem 1.4 (and equivalently `sukochevZaninConst p q` in Theorem 1.3) is indeed optimal on every infinite-dimensional Hilbert space, proved asymptotically as $n \to \infty$ after reversing one diagonal ordering:
- Take $T_n = \mathrm{diag}(k^{-1/p})_{1 \le k \le n}$ and $S_n = \mathrm{diag}((n + 1 - k)^{-1/q})_{1 \le k \le n}$ along the same orthonormal sequence. Then $\|T_n\|'_{p,\infty} = p^{1/p}$ and $\|S_n\|'_{q,\infty} = q^{1/q}$ are unchanged, while weighted AM-GM with weights $\alpha = r/p$ and $\beta = r/q$ gives
  $$k^{-1/p}(n + 1 - k)^{-1/q} \ge \frac{p^{1/p} q^{1/q}}{r^{1/r}} (n + 1)^{-1/r} \qquad (1 \le k \le n),$$
  so the $n$-th singular value of $T_n S_n$ satisfies $\mu(n - 1, T_n S_n) \ge \frac{p^{1/p} q^{1/q}}{r^{1/r}} (n + 1)^{-1/r}$ and hence
  $$\|T_n S_n\|'_{r,\infty} \ge \left(\frac{n}{n+1}\right)^{1/r} \|T_n\|'_{p,\infty} \|S_n\|'_{q,\infty}.$$
  Since $\left(\frac{n}{n+1}\right)^{1/r} \to 1$ as $n \to \infty$, no constant $C < 1$ holds uniformly.
- Formalized in `ContinuousLinearMap.invRpow_mul_revInvRpow_ge`, `ContinuousLinearMap.weakSchattenNorm_diagRankOp_inv_comp_rev_ge`, and `lp.weakSchattenNorm_diagonalCLM_finInvRpowSeq_comp_finRevInvRpowSeq_ge` (`Papers/arxiv_2403_17990/DiagonalModel.lean`), together with `ContinuousLinearMap.renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge`, `ContinuousLinearMap.exists_comp_renormWeakSchattenNorm_gt_of_lt_one`, `ContinuousLinearMap.renormWeakSchattenNorm_comp_constant_optimal`, `ContinuousLinearMap.theorem_FZ`, and `ContinuousLinearMap.theorem_FZ_lp` (`Papers/arxiv_2403_17990/SharpnessAndErrata.lean`).

## Source & Attribution

- **Title**: *On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class*
- **Authors / Creators**: Yi C. Huang (`ORCID: 0000-0002-1297-7674`) and Sijie Luo
- **Copyright**: Copyright © 2024 Yi C. Huang and Sijie Luo (retained under CC BY 4.0; the LaTeX article template header in `HuaY-LuoSJ-HolderSchatten.ltx` also notes `Copyright by Yi HUANG`)
- **Source**: [https://arxiv.org/abs/2403.17990](https://arxiv.org/abs/2403.17990) (`arXiv:2403.17990v1`, `math.FA`, publication date `2024-03-26`; no DOI supplied)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and adapted formalization are provided without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 legal code.
- **Adaptation / Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2403_17990.lean`, `Papers/arxiv_2403_17990/*.lean`, and `README.md`) is an AI-generated adaptation derived from the source LaTeX preprint `HuaY-LuoSJ-HolderSchatten.ltx`.
- **Non-Endorsement**: No endorsement of this adapted formalization or any statements herein by the original authors or licensors is implied.

## Mathematical Scope

- **Scope of inequalities vs. optimality**:
  - **Inequalities and ideal closure**: The pointwise step-function estimate, the renormalized weak Schatten Hölder inequality $\|T \circ S\|'_{r,\infty} \le \|T\|'_{p,\infty} \|S\|'_{q,\infty}$, ideal closure $\mathcal{S}_{p,\infty} \circ \mathcal{S}_{q,\infty} \subseteq \mathcal{S}_{r,\infty}$, and the Sukochev–Zanin weak Schatten Hölder inequality hold for bounded linear operators (`ContinuousLinearMap`) between arbitrary normed spaces over any `NontriviallyNormedField` (`RenormalizedHolder.lean`).
  - **Optimality and refutation of Simon's conjecture**: Optimality of constant `1` in the renormalized Hölder inequality (`theorem_FZ`), optimality of `sukochevZaninConst p q` in Theorem 1.3 (`sukochevZanin_holder`), and refutation of Simon's conjecture (`not_simonWeakSchattenHolderProp`) are proved on every infinite-dimensional `RCLike` (resp. complex) Hilbert space `H` assuming `hInf : ¬ FiniteDimensional`, with no separability restriction; on fixed finite-dimensional Hilbert spaces, operators have bounded rank and satisfy strict inequality (`finiteRank_diag_strict_ineq_of_singularValues`). Concrete instantiations and an infinite-rank non-Schatten-$p$ witness are proved on `ℓ²(ℕ, ℂ)` (`theorem_FZ_lp`, `not_simonWeakSchattenHolderConjecture`, `theorem_FZ_infiniteRank_witness_lp`).
- **Repaired Section 2 sharpness proof**: The source paper's Section 2 sharpness claim (that aligned rank-$n$ diagonal operators $\{k^{-1/p}\}_{1 \le k \le n}$ and $\{k^{-1/q}\}_{1 \le k \le n}$ saturate the inequality) is refuted for every finite $n \ge 1$ and repaired via asymptotic reversal ($n \to \infty$); see `## Formalization Notes`.

## Module Overview & Source Correspondence

- **Root umbrella**: [`../arxiv_2403_17990.lean`](Papers/arxiv_2403_17990/) (`Papers.arxiv_2403_17990`)
- **Modules**:
  - [`SingularValueStep.lean`](Papers/arxiv_2403_17990/SingularValueStep.lean) — Section 1 setup (`HuaY-LuoSJ-HolderSchatten.ltx`, lines 331–358):
    - Eigenvalue characterization of singular values of $|T| = \sqrt{T^*T}$ (`isCompactOperator_modulus_iff`, `singularValue_eq_decreasingRearrangement_modulus_eigenvalues`).
    - Step function $\mu(t, T) = \sum_{k=0}^\infty \mu(k, T)\mathbf{1}_{[k,k+1)}(t)$ (`singularValueStepNN`, `singularValueStep`, `singularValueStep_eq_tsum_indicator`) and sub-index property (Eq. (1.1), `singularValueStep_comp_add_le_mul`).
    - Bridge between `weakSchattenStepENorm` and `weakSchattenENorm`/`weakSchattenNorm`, `sSup` characterization, and compactness in $\mathcal{S}_{p,\infty}$ (`weakSchattenStepENorm_eq_weakSchattenENorm`, `weakSchattenNorm_eq_sSup_singularValueStep`, `MemWeakSchatten.isCompactOperator`).
    - Conjecture 1.2 of B. Simon (`SimonWeakSchattenHolderProp`, `SimonWeakSchattenHolderConjecture`).
  - [`RenormalizedHolder.lean`](Papers/arxiv_2403_17990/RenormalizedHolder.lean) — Section 1 main theorems & Section 2 pointwise proof (`HuaY-LuoSJ-HolderSchatten.ltx`, lines 361–393):
    - Sukochev–Zanin constant identity $\frac{(p+q)^{1/p+1/q}}{q^{1/p}p^{1/q}} = \frac{p^{1/p}q^{1/q}}{r^{1/r}}$ (`sukochevZaninConst`, `sukochevZaninConst_eq`, `one_lt_sukochevZaninConst`).
    - Renormalized quantity (Eq. (1.2), `renormWeakSchattenENorm`, `renormWeakSchattenNorm`, `renormWeakSchattenENorm_eq_iSup_div`, `renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm`, `renormWeakSchattenNorm_eq_sSup`, `renormWeakSchattenNorm_eq_sSup_div`, homogeneity, adjoint/modulus invariance).
    - Section 2 pointwise bound `rpow_mul_singularValueStep_div_comp_le`, renormalized Hölder inequality (`renormWeakSchattenENorm_comp_le`, `MemWeakSchatten.comp_of_inv_add`, `renormWeakSchattenNorm_comp_le`), and Theorem 1.3 (`sukochevZanin_weakSchattenENorm_comp_le`, `sukochevZanin_weakSchattenNorm_comp_le`).
  - [`DiagonalModel.lean`](Papers/arxiv_2403_17990/DiagonalModel.lean) — Finite-rank diagonal operators and `ℓ²(ℕ, ℂ)` realizations (`HuaY-LuoSJ-HolderSchatten.ltx`, lines 394–396):
    - `diagRankOp` and exact singular values (`singularValue_diagRankOp_of_antitone`, `singularValue_diagRankOp_of_monotone`, `le_singularValue_diagRankOp_last`).
    - Canonical aligned and reversed finite-rank sequences (`invRpowNNSeq`, `revInvRpowNNSeq`), weighted AM-GM pointwise lower bound (`invRpow_mul_revInvRpow_ge`), reversed product lower bound (`weakSchattenNorm_diagRankOp_inv_comp_rev_ge`), and aligned product norm (`weakSchattenNorm_diagRankOp_inv_comp_aligned`).
    - Concrete `ℓ²(ℕ, ℂ)` diagonal multiplier specializations via `lp.diagonalCLM` (`lp.finInvRpowSeq`, `lp.finRevInvRpowSeq`, `lp.infInvRpowSeq`).
  - [`SharpnessAndErrata.lean`](Papers/arxiv_2403_17990/SharpnessAndErrata.lean) — Optimality, Simon refutation, non-vacuity, and Section 2 counterexamples:
    - Asymptotic lower bound `renormWeakSchattenNorm_diagRankOp_inv_comp_rev_ge`, optimality of constant `1` (`exists_comp_renormWeakSchattenNorm_gt_of_lt_one`, `renormWeakSchattenNorm_comp_constant_optimal`, `theorem_FZ`, `theorem_FZ_lp`), and optimality of `sukochevZaninConst p q` (`exists_comp_weakSchattenNorm_gt_of_lt_sukochevZaninConst`, `sukochevZanin_constant_optimal`, `sukochevZanin_holder`).
    - Disproof of Simon's conjecture (`not_simonWeakSchattenHolderProp`, `not_simonWeakSchattenHolderConjecture`).
    - Infinite-rank non-Schatten-$p$ witness on `ℓ²(ℕ, ℂ)` (`theorem_FZ_infiniteRank_witness_lp`).
    - Finite-rank strict-inequality counterexamples (`aligned_diag_renormWeakSchattenNorm_eq_lt`, `aligned_diag_lp_strict_suboptimal`, `finiteRank_diag_strict_ineq_of_singularValues`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2403_17990'
```
