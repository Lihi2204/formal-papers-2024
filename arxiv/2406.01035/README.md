# Explicit Inverse of Symmetric Tridiagonal Near-Toeplitz Matrices (`arXiv:2406.01035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing
Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, *Explicit inverse of symmetric,
tridiagonal near Toeplitz matrices with strictly diagonally dominant Toeplitz part*
(`arXiv:2406.01035v1`, 2024). Every item cites the compiled `main.tex` of `arXiv:2406.01035v1`,
includes a compiling Lean 4 counterexample on canonical `Matrix (Fin n) (Fin n) ℝ` carriers
satisfying all standing assumptions of the paper ($n \ge 3$, $|b| > 2$), and points to the
amended theorem proved in the formalization.

---

### 1. Nonsingularity Connectives in Lemma 3.1 and Lemma 4.1

- **Source location (`arXiv:2406.01035v1`)**:
  - Section 3, Lemma 3.1 (`main.tex` lines 377–379): states that for
    $b > 2$ (and standing $n \ge 3$), $\widetilde{T}_n$ is nonsingular if
    $\widetilde{b} \neq b - \frac{\gamma_{n+1}}{\gamma_n + \gamma_1} := \widetilde{b}_1$ **or**
    $\widetilde{b} \neq b - \frac{\gamma_{n+1}}{\gamma_n - \gamma_1} := \widetilde{b}_2$.
  - Section 4, Lemma 4.1 (`Nonsingularity`, `main.tex` lines 830–832): states that for $b < -2$
    (and standing $n \ge 3$), $\widetilde{T}_n$ is nonsingular if
    $\widetilde{b} = b - \frac{\gamma_{n+1}}{\gamma_n + \gamma_1} := \widetilde{b}_1$ **or**
    $\widetilde{b} = b - \frac{\gamma_{n+1}}{\gamma_n - \gamma_1} := \widetilde{b}_2$.
- **Mathematical note**:
  As shown in the paper's own proofs (`main.tex` lines 383–385 and 836–838), the Woodbury
  capacitance determinant $\Delta$ vanishes precisely on the two-element set
  $\{\widetilde{b}_1, \widetilde{b}_2\}$, with $\widetilde{b}_1 \neq \widetilde{b}_2$.
  - In Lemma 3.1, because $\widetilde{b}_2 < \widetilde{b}_1$, the literal disjunction
    $\widetilde{b} \neq \widetilde{b}_1 \lor \widetilde{b} \neq \widetilde{b}_2$ holds for every
    $\widetilde{b} \in \mathbb{R}$: in particular, at $n = 3$, $b = 3 > 2$, and
    $\widetilde{b} = 0 = \widetilde{b}_2 \neq \frac{2}{3} = \widetilde{b}_1$, the first and third
    rows of $\widetilde{T}_3(3, 0)$ both equal $(0, -1, 0)$, so $\widetilde{T}_3(3, 0)$ is
    singular.
  - In Lemma 4.1, `=` is printed in place of `\neq` (and `or` in place of `and`): at $n = 3$,
    $b = -3 < -2$, and $\widetilde{b} = 0 = \widetilde{b}_2$, $\widetilde{T}_3(-3, 0)$ is
    singular.
- **Lean counterexamples** (`Papers/arxiv_2406_01035/CompactInverse.lean`):
  - `Papers.arxiv_2406_01035.not_isUnit_nearToeplitzTridiag_three_three_zero`: proves
    `(0 : ℝ) ≠ nearToeplitzCritOne 3 3 ∧ ¬IsUnit (nearToeplitzTridiag 3 3 0)`.
  - `Papers.arxiv_2406_01035.not_isUnit_nearToeplitzTridiag_of_eq_crit_neg` and
    `Papers.arxiv_2406_01035.not_isUnit_nearToeplitzTridiag_three_neg_three_zero`: prove
    `nearToeplitzCritTwo 3 (-3) = 0 ∧ ¬IsUnit (nearToeplitzTridiag 3 (-3) 0)`.
- **Amended statements** (`Papers/arxiv_2406_01035/CompactInverse.lean`):
  - `Papers.arxiv_2406_01035.isUnit_nearToeplitzTridiag_iff_ne_crit`,
    `Papers.arxiv_2406_01035.isUnit_nearToeplitzTridiag_iff_ne_crit_pos`, and
    `Papers.arxiv_2406_01035.isUnit_nearToeplitzTridiag_iff_ne_crit_neg`: prove that for all $n \ge 3$ and
    $|b| > 2$, $\widetilde{T}_n(b, \widetilde{b})$ is nonsingular if and only if
    $\widetilde{b} \neq \widetilde{b}_1 \land \widetilde{b} \neq \widetilde{b}_2$.

---

### 2. Row-Sum Preamble Domain, Midpoint Convention, and $n = 3$ Equality in Lemma 3.7 and Theorem 3.8

- **Source location (`arXiv:2406.01035v1`)**:
  - Section 3.2, Lemma 3.7 (`main.tex` lines 516–524) and Theorem 3.8
    (`main.tex` lines 547–566).
- **Mathematical note**:
  1. **Strict upper inequality at $n = 3$ in Theorem 3.8(iii)**: Theorem 3.8(iii) states strict
     inequality $R(i) < \frac{b + 1}{\widetilde{b} b - 2}$ for $\frac{2}{b} < \widetilde{b} < b - 1$.
     In the proof (`main.tex` lines 602–606), Lemma 2.3 gives the non-strict
     inequality $b - \frac{2}{b} \le \frac{\gamma_{n+1}}{\gamma_n + \gamma_1}$, which holds with
     equality at $n = 3$. Consequently, at $n = 3$, $b = 3 > 2$, and $\widetilde{b} = 1 \ge 1$
     (where $\frac{2}{3} < 1 < 2$), we have
     $\widetilde{T}_3(3, 1) (4, 3, 4)^T = (1, 1, 1)^T$, so the first row sum equals
     $R(1) = 4 = \frac{3 + 1}{1 \cdot 3 - 2} = \frac{b + 1}{\widetilde{b} b - 2}$. For $n \ge 4$,
     strict inequality $R(i) < \frac{b + 1}{\widetilde{b} b - 2}$ holds.
  2. **Preamble restriction $\widetilde{b} \ge 1$ vs. subcases (iii)–(iv)**: Both Lemma 3.7 and
     Theorem 3.8 carry $\widetilde{b} \ge 1$ in their preamble while including subcases
     $\widetilde{b} < \widetilde{b}_1$ (Lemma 3.7(iv)) and $\widetilde{b} < r_2$ (Theorem 3.8(iv)),
     as well as $\frac{2}{b} < \widetilde{b} < b - 1$ (Theorem 3.8(iii)). Because
     $r_2 < \widetilde{b}_1 \le \frac{2}{b} < 1$ for all $b > 2$ and $n \ge 3$, no real
     $\widetilde{b}$ satisfies both $\widetilde{b} \ge 1$ and $\widetilde{b} < \widetilde{b}_1$
     (or $\widetilde{b} < r_2$). Replacing $\widetilde{b} \ge 1$ by nonsingularity of
     $\widetilde{T}_n$ makes every subcase non-vacuous.
  3. **Midpoint $i = (n + 1)/2$ for even $n$ in Lemma 3.7**: The calculus proof of Lemma 3.7
     (`main.tex` lines 526–544) differentiates the continuous profile $x \mapsto R(x)$ on $[1, n]$,
     whose extremum is uniquely at $x = (n + 1)/2$. When $n$ is odd, $(n + 1)/2$ is a matrix row
     index; when $n$ is even (e.g., $n = 4, b = 3, \widetilde{b} = 3 > b - 1$), $(n + 1)/2 = 5/2$
     is a half-integer and every discrete row sum satisfies $R(i) \le R(2) = R(3) < R(5/2)$, with
     discrete extrema attained at the central rows $\lfloor(n+1)/2\rfloor$ and
     $\lceil(n+1)/2\rceil$.
- **Lean counterexamples** (`Papers/arxiv_2406_01035/PositiveBounds.lean`):
  - `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_three_three_one_eq`: proves that at $n = 3, b = 3,
    \widetilde{b} = 1$, row `0 : Fin 3` has exact row sum $((3 : \mathbb{R}) + 1) / (1 \cdot 3 - 2) = 4$.
  - `Papers.arxiv_2406_01035.not_exists_one_le_and_lt_nearToeplitzCritOne` and
    `Papers.arxiv_2406_01035.not_exists_one_le_and_lt_tridiagRootTwo`: prove the mutual inconsistency of
    $1 \le \widetilde{b}$ with $\widetilde{b} < \widetilde{b}_1$ and $\widetilde{b} < r_2$.
  - `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_lt_profile_mid_of_even`: proves that for $n = 4,
    b = 3, \widetilde{b} = 3$, every discrete row sum is strictly less than $R(5/2)$.
- **Amended statements** (`Papers/arxiv_2406_01035/PositiveBounds.lean`):
  - `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_bounds_mid` ($\le$ for all $n \ge 3$) and
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_lt_of_four_le` ($<$ for all $n \ge 4$), together with
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_bounds_gt`,
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_eq_const`, and
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_bounds_lt_rootTwo`.
  - Continuous-profile extrema (`Papers.arxiv_2406_01035.nearToeplitzRowSumProfile_bounds_gt`,
    `Papers.arxiv_2406_01035.nearToeplitzRowSumProfile_eq_const`, `Papers.arxiv_2406_01035.nearToeplitzRowSumProfile_bounds_mid`,
    `Papers.arxiv_2406_01035.nearToeplitzRowSumProfile_bounds_lt_critOne`) and discrete row extrema
    (`Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_extrema_gt`,
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_extrema_mid`,
    `Papers.arxiv_2406_01035.sum_nearToeplitzTridiag_inv_row_extrema_lt_critOne`).

---

### 3. Half-Integer Term $\gamma_{(n+1)/2}$ for $b < -2$ and Even $n$ in Theorems 4.2, 4.4, and 4.5

- **Source location (`arXiv:2406.01035v1`)**:
  - Section 4, Theorem 4.2 (`Trace`, `main.tex` lines 841–848), Theorem 4.4 (`Upper Bound 1`,
    `main.tex` lines 890–899), and Theorem 4.5 (`Upper Bound 2`, `main.tex` lines 918–924).
- **Mathematical note**:
  For $b < -2$, both roots $r_1 = \frac{1}{2}(b + \sqrt{b^2 - 4})$ and
  $r_2 = \frac{1}{2}(b - \sqrt{b^2 - 4})$ are strictly negative real numbers ($r_2 < -1 < r_1 < 0$).
  - When $n \ge 3$ is **odd**, $(n + 1)/2$ is a positive integer, $\gamma_{(n+1)/2}$ is an ordinary
    integer power difference, and Theorems 4.2, 4.4, and 4.5 all hold verbatim over $\mathbb{R}$.
  - When $n \ge 4$ is **even**, $(n + 1)/2$ is a half-integer and $r_1^{n+1} \neq r_2^{n+1}$ are
    distinct negative real numbers:
    1. In $\mathbb{C}$, for *every* choice of square roots $w_1^2 = r_1^{n+1} < 0$ and
       $w_2^2 = r_2^{n+1} < 0$, $w_1 - w_2$ is purely imaginary and nonzero, so the stated
       expressions in Theorem 4.4 ($\widetilde{b} < b + 1$) and Theorem 4.5 ($\widetilde{b} > -1$)
       are non-real.
    2. In Theorem 4.2, under the principal complex power $z^{(n+1)/2} = \exp(\frac{n+1}{2}\mathrm{Log}\,z)$,
       $r_1^{(n+1)/2} r_2^{(n+1)/2} = (-1)^{n+1} = -1$ (rather than $+1$) when $n$ is even, so
       $\gamma_{(n+1)/2}^2 + 2 = r_1^{n+1} + r_2^{n+1} + 4$. At $n = 4$, $b = -3$, $\widetilde{b} = -3$
       ($K_1 = 1, K_2 = 0$), Theorem 4.2's principal-branch formula gives $-86/55$, whereas
       $\mathrm{Tr}(\widetilde{T}_4(-3, -3)^{-1}) = -18/11 = -90/55$.
  Replacing $\gamma_{(n+1)/2}^2 + 2$ in Theorem 4.2 by $r_1^{n+1} + r_2^{n+1} = (-1)^{n+1}(\gamma_{(n+1)/2, +}^2 + 2)$
  and replacing $\gamma_{(n+1)/2} / \gamma_{n+1}$ in Theorems 4.4 and 4.5 by
  $\gamma_{(n+1)/2, +} / \gamma_{n+1, +}$ (with $b_+ = -b > 2$, matching `main.tex` lines 868, 908,
  and 930 as well as Table 2 at $n = 50$) yields real formulas valid for all $n \ge 3$.
- **Lean counterexamples** (`Papers/arxiv_2406_01035/Trace.lean`,
  `Papers/arxiv_2406_01035/NegativeBounds.lean`):
  - `Papers.arxiv_2406_01035.complex_half_power_diff_im_ne_zero_of_even`,
    `Papers.arxiv_2406_01035.upper_bound_three_four_neg_three_neg_four_im_ne_zero`, and
    `Papers.arxiv_2406_01035.upper_bound_four_four_neg_three_zero_im_ne_zero`: prove non-reality in $\mathbb{C}$ for
    every choice of square-root branches when $n$ is even.
  - `Papers.arxiv_2406_01035.trace_nearToeplitzTridiag_four_neg_three` and
    `Papers.arxiv_2406_01035.trace_nearToeplitzTridiag_four_neg_three_cpow_ne`: prove
    $\mathrm{Tr}(\widetilde{T}_4(-3, -3)^{-1}) = -18/11$ versus $-86/55$ from principal complex
    powers.
- **Repaired and odd-$n$ statements** (`Papers/arxiv_2406_01035/Trace.lean`,
  `Papers/arxiv_2406_01035/NegativeBounds.lean`):
  - Odd-$n$ verbatim theorems: `Papers.arxiv_2406_01035.trace_nearToeplitzTridiag_inv_neg_of_odd`,
    `Papers.arxiv_2406_01035.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_odd`, and
    `Papers.arxiv_2406_01035.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd`.
  - All-$n \ge 3$ real theorems: `Papers.arxiv_2406_01035.trace_nearToeplitzTridiag_inv_neg_repaired`,
    `Papers.arxiv_2406_01035.trace_nearToeplitzTridiag_inv_neg_eq_pos_gamma`,
    `Papers.arxiv_2406_01035.linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_repaired`, and
    `Papers.arxiv_2406_01035.linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_repaired`.

## Source & Attribution

- **Title**: *Explicit inverse of symmetric, tridiagonal near Toeplitz matrices with strictly diagonally dominant Toeplitz part*
- **Authors**: Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek
- **Source**: https://arxiv.org/abs/2406.01035 (`arXiv:2406.01035v1`, `math.NA`, June 3, 2024)
- **Copyright**: Copyright © 2024 Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2406.01035.lean` and `Papers/arxiv-2406.01035/` together with this `README.md` constitute an AI-generated formalization adapted from `arXiv:2406.01035v1`.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or licensors.

---

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, and theorems of `arXiv:2406.01035v1` in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproved conditional assumptions.

The paper studies $n \times n$ ($n \ge 3$) real symmetric tridiagonal near-Toeplitz matrices
$$\widetilde{T}_n(b, \widetilde{b}) = T_n(b) + (\widetilde{b} - b) U U^T,$$
where $T_n(b) = \mathrm{tridiag}(-1, b, -1)$ has strictly diagonally dominant interior parameter $|b| > 2$ and corner diagonal entries perturbed to $\widetilde{b} \in \mathbb{R}$ (including non-diagonally-dominant corners $|\widetilde{b}| < 1$). Using the Sherman–Morrison–Woodbury formula and the characteristic roots $r_{1,2} = \frac{1}{2}(b \pm \sqrt{b^2 - 4})$ with $\gamma_k = r_1^k - r_2^k$, the formalization establishes:
1. Closed-form entries of $T_n(b)^{-1}$ and the factored compact entry formula for $\widetilde{T}_n(b, \widetilde{b})^{-1}$, together with exact nonsingularity criteria via the two critical corner values $\widetilde{b}_1, \widetilde{b}_2$.
2. Exact trace formulas and row-sum formulas for $\widetilde{T}_n(b, \widetilde{b})^{-1}$ across both strictly diagonally dominant regimes $b > 2$ and $b < -2$.
3. Entrywise positivity of $\widetilde{T}_n(b, \widetilde{b})^{-1}$ for $b > 2$, $\widetilde{b} \ge 1$, two-sided row-sum bounds, and explicit upper bounds on the matrix $\ell^\infty$ operator norm $\|\widetilde{T}_n(b, \widetilde{b})^{-1}\|_\infty$ across all four regimes ($b > 2$ with $\widetilde{b} \ge 1$ or $\widetilde{b} < 1$, and $b < -2$ with $\widetilde{b} \le -1$ or $\widetilde{b} > -1$).
4. Banach contraction and unique fixed-point solvability for nonlinear finite-difference boundary-value systems $\widehat{T}_n \boldsymbol{u} = h^2 f(\boldsymbol{u})$, instantiated on the Section 5 Fisher problem parameter regimes ($n = 20, b = \widetilde{b} = 4$ from Table 1 and $n = 50, b = \widetilde{b} = -4$ from Table 2; plotting scripts and empirical iteration counts in Section 5 are numerical illustrations rather than additional theorems).

Minor statement discrepancies in `arXiv:2406.01035v1` — each accompanied by a compiling counterexample and a sharp proved repair — are documented in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.01035v1`) | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2406.01035.lean` | Re-exports all six submodules |
| Section 1 (Eqs. 1.2–1.11) | `Papers/arxiv-2406.01035/NearToeplitz.lean` | `toeplitzTridiag`, `nearToeplitzTridiag`, `scaledNearToeplitzTridiag`, rank-$2$ decomposition (`nearToeplitzTridiag_eq_add_rankTwo`), Woodbury inverse/entry/trace/row-sum formulas, alternating-sign conjugation (`b ↦ -b`), positive definiteness, and nonlinear BVP fixed-point contraction (`existsUnique_mulVec_eq_smul_of_norm_inv_lt`) |
| Section 2 & Appendices A, C | `Papers/arxiv-2406.01035/Gamma.lean` | `tridiagRootOne`, `tridiagRootTwo`, `tridiagGamma`, `tridiagGammaReal`, Lemma 2.1 (`tridiagGamma_add_sub_two`, `tridiagGamma_ratio_bounds`, `tridiagGamma_mul_sub_mul`), Lemma 2.2 (`sum_Icc_tridiagGamma`, `sum_Icc_mul_tridiagGamma`), Lemma 2.3 (`tridiagGamma_succ_div_add_bounds`), Lemma 3.4 (`sum_Icc_tridiagGamma_sq_add_rev_sq`), and symmetric-sum extremum identities |
| Section 2 (Eq. 2.1), Section 3.0, Section 4 (Lemma 4.1, Theorem 4.3), Appendix B | `Papers/arxiv-2406.01035/CompactInverse.lean` | Exact $T_n^{-1}$ entries (`toeplitzTridiag_inv_apply`), `nearToeplitzCritOne` / `nearToeplitzCritTwo`, sharp nonsingularity criteria (`isUnit_nearToeplitzTridiag_iff_ne_crit_pos`, `isUnit_nearToeplitzTridiag_iff_ne_crit_neg`), compact $\widetilde{T}_n^{-1}$ entries (`nearToeplitzTridiag_inv_apply_compact`), and exact row-sum formulas (`sum_nearToeplitzTridiag_inv_row_pos`, `sum_nearToeplitzTridiag_inv_row_neg`) |
| Section 3.1 (Lemma 3.3, Theorem 3.5) & Section 4 (Theorem 4.2) | `Papers/arxiv-2406.01035/Trace.lean` | Trace of $T_n^{-1}$ (`trace_toeplitzTridiag_inv_pos`), trace of $\widetilde{T}_n^{-1}$ for $b > 2$ (`trace_nearToeplitzTridiag_inv_pos`), and trace for $b < -2$ (`trace_nearToeplitzTridiag_inv_neg_of_odd`, `trace_nearToeplitzTridiag_inv_neg_repaired`, `trace_nearToeplitzTridiag_inv_neg_eq_pos_gamma`) |
| Section 3.2 (Lemmas 3.6–3.7, Theorem 3.8) & Section 3.3 (Theorems 3.9–3.10, Eq. 3.16) | `Papers/arxiv-2406.01035/PositiveBounds.lean` | Entrywise positivity (`nearToeplitzTridiag_inv_apply_pos`), continuous and discrete row-sum extrema, two-sided row-sum bounds (`sum_nearToeplitzTridiag_inv_row_bounds_gt`, `..._eq_const`, `..._bounds_mid`, `..._bounds_lt_rootTwo`), and $\ell^\infty$ operator-norm bounds (`linfty_opNorm_nearToeplitzTridiag_inv_le_of_one_le`, `linfty_opNorm_nearToeplitzTridiag_inv_le_of_lt_one`) |
| Section 4 (Theorems 4.4–4.5) & Section 5 (Tables 1–2 Fisher benchmarks) | `Papers/arxiv-2406.01035/NegativeBounds.lean` | Diagonal-parity sign alternation, $b < -2$ $\ell^\infty$ operator-norm bounds (`linfty_opNorm_nearToeplitzTridiag_inv_le_of_le_neg_one_odd`, `..._repaired`, `linfty_opNorm_nearToeplitzTridiag_inv_le_of_gt_neg_one_odd`, `..._repaired`), and Fisher fixed-point contraction witnesses (`existsUnique_fisher_fixedPoint_table_one`, `existsUnique_fisher_fixedPoint_table_two`) |

---

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2406_01035'
```
