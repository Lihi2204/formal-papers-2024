module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import Papers.arxiv_2407_12540.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Modified Patankar Linear Multistep Methods: Positivity, Conservativity, and Stability

Matrix-theoretic properties of the Modified Patankar Linear Multistep (MPLM) step operator,
unconditional componentwise positivity and linear invariant conservation of MPLM trajectories
together with hypothesis-sharpness counterexamples for source discrepancies, and algebraic
pre-consistency,
coefficient non-negativity, and Dahlquist root-condition verification for MPE, the schemes of
Zhu et al., and all Table 1 MPLM-$k(p)$ methods up to order 6.

## Main declarations

* **Step matrix and single-step operator API**:
  `Papers.arxiv_2407_12540.exists_alpha_pos_of_sum_alpha_eq_one`,
  `Papers.arxiv_2407_12540.stepMatrix_diag_eq`,
  `Papers.arxiv_2407_12540.stepMatrix_diag_ge_one`,
  `Papers.arxiv_2407_12540.stepMatrix_diag_pos`,
  `Papers.arxiv_2407_12540.stepMatrix_offDiag_nonpos`,
  `Papers.arxiv_2407_12540.stepMatrix_isZMatrix`,
  `Papers.arxiv_2407_12540.stepMatrix_transpose_isZMatrix`,
  `Papers.arxiv_2407_12540.stepMatrix_sum_col`,
  `Papers.arxiv_2407_12540.stepMatrix_offDiagColSum_eq`,
  `Papers.arxiv_2407_12540.stepMatrix_isStrictlyColDiagDominant`,
  `Papers.arxiv_2407_12540.stepMatrix_isPMatrix`,
  `Papers.arxiv_2407_12540.stepMatrix_isNonsingularMMatrix`,
  `Papers.arxiv_2407_12540.stepMatrix_isMonotone`, `Papers.arxiv_2407_12540.stepMatrix_isUnit`,
  `Papers.arxiv_2407_12540.stepMatrix_inv_nonneg`,
  `Papers.arxiv_2407_12540.stepMatrix_inv_sum_col`,
  `Papers.arxiv_2407_12540.stepMatrix_inv_apply_le_one`,
  `Papers.arxiv_2407_12540.stepMatrix_inv_mulVec_pos`, `Papers.arxiv_2407_12540.mplmStep_pos`,
  `Papers.arxiv_2407_12540.mplmStep_sum_eq`,
  `Papers.arxiv_2407_12540.mplmStep_apply_le_sum`,
  `Papers.arxiv_2407_12540.stepMatrix_mulVec_apply`,
  `Papers.arxiv_2407_12540.stepMatrix_mulVec_mplmStep`,
  `Papers.arxiv_2407_12540.mplmStep_eq_componentwise_iff`,
  `Papers.arxiv_2407_12540.stepMatrix_mulVec_sub_mplmStep_eq_localTruncationError`.
* **Discrete positivity and sharpness witnesses**:
  `Papers.arxiv_2407_12540.mplmIterate_pos`,
  `Papers.arxiv_2407_12540.mplmIterate_pos_of_sum_alpha_eq_one`,
  `Papers.arxiv_2407_12540.exists_not_isPositivePDS_mplmIterate_pos`,
  `Papers.arxiv_2407_12540.exists_alpha_zero_not_mplmIterate_pos`.
* **Discrete mass conservation and sharpness witnesses**:
  `Papers.arxiv_2407_12540.mplmIterate_sum_eq`,
  `Papers.arxiv_2407_12540.sum_mplmIterate_sub_eq_zero`,
  `Papers.arxiv_2407_12540.exists_nonpos_init_not_conservative`,
  `Papers.arxiv_2407_12540.exists_sum_alpha_ne_one_not_conservative`.
* **Concrete methods: non-negativity, pre-consistency, and Dahlquist root condition**:
  `Papers.arxiv_2407_12540.instNonnegCoeffsMpeMethod`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsZhu22Printed`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsZhu22Repaired`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsZhu33Method`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsMplm22`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsMplm43`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsMplm54`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsMplm75`,
  `Papers.arxiv_2407_12540.instNonnegCoeffsMplm106`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mpeMethod`,
  `Papers.arxiv_2407_12540.lmPreConsistent_zhu22Printed`,
  `Papers.arxiv_2407_12540.not_lmPreConsistent_zhu22Printed_two`,
  `Papers.arxiv_2407_12540.lmPreConsistent_zhu22Repaired`,
  `Papers.arxiv_2407_12540.lmPreConsistent_zhu33Method`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mplm22`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mplm43`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mplm54`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mplm75`,
  `Papers.arxiv_2407_12540.lmPreConsistent_mplm106`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mpeMethod`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_zhu22Repaired`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_zhu33Method`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mplm22`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mplm43`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mplm54`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mplm75`,
  `Papers.arxiv_2407_12540.satisfiesDahlquistRootCondition_mplm106`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 2:
    `stepMatrix_diag_ge_one`, `stepMatrix_offDiag_nonpos`, `stepMatrix_isZMatrix`,
    `stepMatrix_transpose_isZMatrix`, `stepMatrix_sum_col`,
    `stepMatrix_isStrictlyColDiagDominant`, `stepMatrix_isPMatrix`,
    `stepMatrix_isNonsingularMMatrix`, `stepMatrix_isMonotone`, `stepMatrix_inv_sum_col`,
    `stepMatrix_inv_apply_le_one`, `stepMatrix_inv_mulVec_pos`, `mplmStep_pos`,
    `mplmStep_sum_eq`, `mplmStep_apply_le_sum`, `stepMatrix_mulVec_apply`,
    `stepMatrix_mulVec_mplmStep`, `mplmStep_eq_componentwise_iff`.
  - Section 2, positivity:
    `mplmIterate_pos`, `mplmIterate_pos_of_sum_alpha_eq_one`,
    `exists_not_isPositivePDS_mplmIterate_pos`, `exists_alpha_zero_not_mplmIterate_pos`.
  - Section 2, conservativity:
    `mplmIterate_sum_eq`, `sum_mplmIterate_sub_eq_zero`,
    `exists_nonpos_init_not_conservative`, `exists_sum_alpha_ne_one_not_conservative`.
  - Section 2 & Table 1 (`\label{eq:Pre_Consistency}`, Zhu et al. schemes):
    `NonnegCoeffs` instances, `LMPreConsistent` theorems, `not_lmPreConsistent_zhu22Printed_two`,
    and `SatisfiesDahlquistRootCondition` theorems.
  - Section 3:
    `stepMatrix_mulVec_sub_mplmStep_eq_localTruncationError`.

## Formalization Notes

* **Erratum 1 (line 208)**: The printed 3-step method of Zhu et al. (`zhu22Printed`,
  $\bm{\beta} = (0, 3/2, 0)^{\mathsf{T}}$) is only order-1 pre-consistent
  (`lmPreConsistent_zhu22Printed`) and fails order-2 pre-consistency
  (`not_lmPreConsistent_zhu22Printed_two`); the repaired SSP coefficients `zhu22Repaired`
  ($\bm{\beta} = (3/2, 0, 0)^{\mathsf{T}}$) satisfy `lmPreConsistent_zhu22Repaired` and the
  Dahlquist root condition (`satisfiesDahlquistRootCondition_zhu22Repaired`).
* **Erratum 2a (`\label{lem:positivity}`, lines 228–235)**: Continuous trajectory positivity
  `\eqref{eq: pos_cont}` (`IsPositivePDS`) is unused in the proof and unnecessary
  (`exists_not_isPositivePDS_mplmIterate_pos`), while at least one strictly positive state weight
  $\exists r, \alpha_r > 0$ (implied by $\sum_r \alpha_r = 1$) is required to avoid $\bm{y}^k = 0$
  (`exists_alpha_zero_not_mplmIterate_pos`). Also, $M_{ji} \le 0$ rather than strict $M_{ji} < 0$
  holds at line 245 when $p_{ji} = 0$ or $\beta_r = 0$, and strict column diagonal dominance holds
  for all $h \ge 0$.
* **Erratum 2b (`\label{lem:conservativity}`, lines 259–265)**: Because `\eqref{cond:b}`
  (`IsFullyConservative`) restricts $p_{ij}(\bm{z}) = d_{ji}(\bm{z})$ to strictly positive vectors
  $\bm{z} > 0$, discrete conservation requires strictly positive starting vectors $\bm{y}^m > 0$
  (`exists_nonpos_init_not_conservative`) as well as $\sum_r \alpha_r = 1$
  (`exists_sum_alpha_ne_one_not_conservative`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2407_12540

/-! ### 1. Step Matrix and Single-Step Operator API -/

/-- Any `MPLMMethod` whose state weights sum to `1` has at least one strictly positive weight
$\alpha_r > 0$. -/
lemma exists_alpha_pos_of_sum_alpha_eq_one {k : ℕ} {M : MPLMMethod k}
    (hα_sum : ∑ r : Fin k, M.alpha r = 1) :
    ∃ r : Fin k, 0 < M.alpha r := by
  by_contra hno
  push Not at hno
  have hle : ∑ r : Fin k, M.alpha r ≤ 0 := Finset.sum_nonpos fun r _ ↦ hno r
  linarith

/-- On strictly positive past states of a fully conservative PDS, the $j$-th diagonal entry of
`M.stepMatrix pds h σ x` equals $1 + h \sum_r \beta_r (\sum_l d_{jl}(x^r)) \sigma_j^{-1}$. -/
lemma stepMatrix_diag_eq {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    [IsFullyConservative pds] (h : ℝ) (σ : Fin N → ℝ) {x : Fin k → Fin N → ℝ}
    (hx : ∀ r l, 0 < x r l) (j : Fin N) :
    M.stepMatrix pds h σ x j j =
      1 + h * ∑ r : Fin k, M.beta r * ((∑ l : Fin N, pds.dest (x r) j l) * (σ j)⁻¹) := by
  rw [MPLMMethod.stepMatrix_apply]
  simp only [↓reduceIte]
  have hsum :
      ∑ r : Fin k, M.beta r * ((pds.prod (x r) j j - ∑ l : Fin N, pds.dest (x r) j l) * (σ j)⁻¹) =
        -(∑ r : Fin k, M.beta r * ((∑ l : Fin N, pds.dest (x r) j l) * (σ j)⁻¹)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(IsFullyConservative.conservative (x r) (hx r) j j).2.1]
    ring
  rw [hsum]
  ring

/-- Every diagonal entry of `M.stepMatrix pds h σ x` is at least `1` whenever $h \ge 0$,
coefficients and PDS rates are non-negative, `pds` is fully conservative, and `x`, `σ` are
componentwise positive. -/
theorem stepMatrix_diag_ge_one {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (j : Fin N) :
    1 ≤ M.stepMatrix pds h σ x j j := by
  rw [stepMatrix_diag_eq M pds h σ hx j]
  have hnonneg :
      0 ≤ h * ∑ r : Fin k, M.beta r * ((∑ l : Fin N, pds.dest (x r) j l) * (σ j)⁻¹) := by
    refine mul_nonneg hh (Finset.sum_nonneg fun r _ ↦ mul_nonneg (NonnegCoeffs.beta_nonneg r) ?_)
    refine mul_nonneg (Finset.sum_nonneg fun l _ ↦ ?_) (inv_nonneg.mpr (hσ j).le)
    exact (IsNonnegPDS.nonneg (x r) (fun m ↦ (hx r m).le) j l).2
  linarith

/-- Every diagonal entry of `M.stepMatrix pds h σ x` is strictly positive under non-negative step
size, non-negative coefficients and rates, full conservativity, and positive states and PWDs. -/
theorem stepMatrix_diag_pos {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (j : Fin N) :
    0 < M.stepMatrix pds h σ x j j :=
  lt_of_lt_of_le zero_lt_one (stepMatrix_diag_ge_one M pds hh hx hσ j)

/-- Off-diagonal entries of `M.stepMatrix pds h σ x` are non-positive when $h \ge 0$, method
coefficients and PDS rates are non-negative, and `x`, `σ` are positive. -/
theorem stepMatrix_offDiag_nonpos {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    {i j : Fin N} (hij : i ≠ j) :
    M.stepMatrix pds h σ x i j ≤ 0 := by
  rw [MPLMMethod.stepMatrix_apply]
  simp only [hij, ↓reduceIte, sub_zero, zero_sub, neg_nonpos]
  refine mul_nonneg hh (Finset.sum_nonneg fun r _ ↦ mul_nonneg (NonnegCoeffs.beta_nonneg r) ?_)
  exact mul_nonneg (IsNonnegPDS.nonneg (x r) (fun m ↦ (hx r m).le) i j).1
    (inv_nonneg.mpr (hσ j).le)

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is a Z-matrix. -/
theorem stepMatrix_isZMatrix {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun _ _ hij ↦ stepMatrix_offDiag_nonpos M pds hh hx hσ hij

/-- The transposed MPLM step matrix `(M.stepMatrix pds h σ x)ᵀ` is a Z-matrix. -/
theorem stepMatrix_transpose_isZMatrix {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x)ᵀ.IsZMatrix :=
  (stepMatrix_isZMatrix M pds hh hx hσ).transpose

/-- Every column sum of `M.stepMatrix pds h σ x` equals `1` on positive past states of a fully
conservative PDS. -/
theorem stepMatrix_sum_col {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    [IsFullyConservative pds] (h : ℝ) (σ : Fin N → ℝ) {x : Fin k → Fin N → ℝ}
    (hx : ∀ r l, 0 < x r l) (j : Fin N) :
    ∑ i : Fin N, M.stepMatrix pds h σ x i j = 1 := by
  have hinner : ∀ r : Fin k,
      ∑ i : Fin N,
        M.beta r *
          ((pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
            (σ j)⁻¹) = 0 := by
    intro r
    have hsub :
        ∑ i : Fin N,
          (pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hprod : ∑ i : Fin N, pds.prod (x r) i j = ∑ i : Fin N, pds.dest (x r) j i :=
        Finset.sum_congr rfl fun i _ ↦ (IsFullyConservative.conservative (x r) (hx r) i j).1
      rw [hprod, sub_self]
    calc ∑ i : Fin N,
          M.beta r *
            ((pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
              (σ j)⁻¹)
        = M.beta r *
            ((∑ i : Fin N,
              (pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0)) *
              (σ j)⁻¹) := by
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = 0 := by rw [hsub, zero_mul, mul_zero]
  simp only [MPLMMethod.stepMatrix_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq' Finset.univ j, Finset.sum_comm]
  simp only [Finset.mem_univ, ↓reduceIte, hinner, Finset.sum_const_zero, mul_zero, sub_zero]

/-- The $j$-th off-diagonal $\ell_1$ column sum of `M.stepMatrix pds h σ x` equals
`M.stepMatrix pds h σ x j j - 1`. -/
lemma stepMatrix_offDiagColSum_eq {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (j : Fin N) :
    (M.stepMatrix pds h σ x).offDiagColSum j = M.stepMatrix pds h σ x j j - 1 := by
  let A := M.stepMatrix pds h σ x
  rw [Matrix.offDiagColSum_def]
  have hneg : ∑ i ∈ Finset.univ.erase j, ‖A i j‖ = -∑ i ∈ Finset.univ.erase j, A i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Real.norm_eq_abs, abs_of_nonpos (stepMatrix_offDiag_nonpos M pds hh hx hσ hij)]
  have hsplit : A j j + ∑ i ∈ Finset.univ.erase j, A i j = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ A i j) (Finset.mem_univ j)]
    exact stepMatrix_sum_col M pds h σ hx j
  linarith

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is strictly column diagonally dominant for every
$h \ge 0$ (including $h = 0$). -/
theorem stepMatrix_isStrictlyColDiagDominant {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro j
  rw [stepMatrix_offDiagColSum_eq M pds hh hx hσ j, Real.norm_eq_abs,
    abs_of_pos (stepMatrix_diag_pos M pds hh hx hσ j)]
  linarith

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is a P-matrix. -/
theorem stepMatrix_isPMatrix {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos
    (stepMatrix_isStrictlyColDiagDominant M pds hh hx hσ)
    (stepMatrix_diag_pos M pds hh hx hσ)

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is a nonsingular M-matrix. -/
theorem stepMatrix_isNonsingularMMatrix {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨stepMatrix_isZMatrix M pds hh hx hσ, stepMatrix_isPMatrix M pds hh hx hσ⟩

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is a monotone matrix (invertible with entrywise
non-negative inverse). -/
theorem stepMatrix_isMonotone {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    (M.stepMatrix pds h σ x).IsMonotone :=
  (stepMatrix_isNonsingularMMatrix M pds hh hx hσ).isMonotone

/-- The MPLM step matrix `M.stepMatrix pds h σ x` is a unit in `Matrix (Fin N) (Fin N) ℝ`. -/
lemma stepMatrix_isUnit {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j) :
    IsUnit (M.stepMatrix pds h σ x) :=
  (stepMatrix_isMonotone M pds hh hx hσ).isUnit

/-- Every entry of `(M.stepMatrix pds h σ x)⁻¹` is non-negative. -/
lemma stepMatrix_inv_nonneg {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (i j : Fin N) :
    0 ≤ (M.stepMatrix pds h σ x)⁻¹ i j :=
  (stepMatrix_isMonotone M pds hh hx hσ).inv_apply_nonneg i j

/-- Every column sum of `(M.stepMatrix pds h σ x)⁻¹` equals `1`. -/
theorem stepMatrix_inv_sum_col {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (j : Fin N) :
    ∑ i : Fin N, (M.stepMatrix pds h σ x)⁻¹ i j = 1 := by
  let A := M.stepMatrix pds h σ x
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (stepMatrix_isUnit M pds hh hx hσ)
  calc ∑ i : Fin N, A⁻¹ i j
      = ∑ i : Fin N, (∑ m : Fin N, A m i) * A⁻¹ i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [stepMatrix_sum_col M pds h σ hx i, one_mul]
    _ = ∑ i : Fin N, ∑ m : Fin N, A m i * A⁻¹ i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ m : Fin N, ∑ i : Fin N, A m i * A⁻¹ i j := Finset.sum_comm
    _ = ∑ m : Fin N, (A * A⁻¹) m j := rfl
    _ = ∑ m : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) m j := by
          rw [Matrix.mul_nonsing_inv A hdet]
    _ = 1 := by simp [Matrix.one_apply]

/-- Every entry of `(M.stepMatrix pds h σ x)⁻¹` lies in `[0, 1]`, bounded above by `1`. -/
theorem stepMatrix_inv_apply_le_one {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (i j : Fin N) :
    (M.stepMatrix pds h σ x)⁻¹ i j ≤ 1 := by
  calc (M.stepMatrix pds h σ x)⁻¹ i j
      ≤ ∑ m : Fin N, (M.stepMatrix pds h σ x)⁻¹ m j :=
        Finset.single_le_sum (fun m _ ↦ stepMatrix_inv_nonneg M pds hh hx hσ m j)
          (Finset.mem_univ i)
    _ = 1 := stepMatrix_inv_sum_col M pds hh hx hσ j

/-- Multiplying any componentwise positive vector `v` by `(M.stepMatrix pds h σ x)⁻¹` yields a
componentwise positive vector. -/
theorem stepMatrix_inv_mulVec_pos {k N : ℕ} (M : MPLMMethod k) [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds] {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    {v : Fin N → ℝ} (hv : ∀ j, 0 < v j) (i : Fin N) :
    0 < ((M.stepMatrix pds h σ x)⁻¹ *ᵥ v) i := by
  let A := M.stepMatrix pds h σ x
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (stepMatrix_isUnit M pds hh hx hσ)
  have hex_pos : ∃ m : Fin N, 0 < A⁻¹ i m := by
    by_contra hno
    push Not at hno
    have hzero : ∀ m : Fin N, A⁻¹ i m = 0 := fun m ↦
      le_antisymm (hno m) (stepMatrix_inv_nonneg M pds hh hx hσ i m)
    have h1 : (A⁻¹ * A) i i = 1 := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_apply_eq]
    have h0 : (A⁻¹ * A) i i = 0 := by simp [Matrix.mul_apply, hzero]
    linarith
  obtain ⟨m₀, hm₀⟩ := hex_pos
  simp only [Matrix.mulVec, dotProduct]
  exact lt_of_lt_of_le (mul_pos hm₀ (hv m₀))
    (Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (stepMatrix_inv_nonneg M pds hh hx hσ i m) (hv m).le)
      (Finset.mem_univ m₀))

/-- Single-step positivity: if `M` has non-negative coefficients with at least one positive weight
$\alpha_r > 0$, then `M.mplmStep pds h σ x` is componentwise strictly positive on positive states
and PWDs for all $h \ge 0$. -/
theorem mplmStep_pos {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_pos : ∃ r : Fin k, 0 < M.alpha r) {h : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l) (hσ : ∀ j, 0 < σ j)
    (i : Fin N) :
    0 < M.mplmStep pds h σ x i := by
  rw [MPLMMethod.mplmStep_apply]
  refine stepMatrix_inv_mulVec_pos M pds hh hx hσ (fun j ↦ ?_) i
  obtain ⟨r₀, hr₀⟩ := hα_pos
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (mul_pos hr₀ (hx r₀ j))
    (Finset.single_le_sum
      (fun r _ ↦ mul_nonneg (NonnegCoeffs.alpha_nonneg r) (hx r j).le)
      (Finset.mem_univ r₀))

/-- Single-step mass conservation: if $\sum_r \alpha_r = 1$ and each past vector $x^r > 0$ has
component sum $\eta$, then `M.mplmStep pds h σ x` has component sum $\eta$. -/
theorem mplmStep_sum_eq {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_sum : ∑ r : Fin k, M.alpha r = 1) {h η : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l)
    (hx_sum : ∀ r : Fin k, ∑ l : Fin N, x r l = η) (hσ : ∀ j, 0 < σ j) :
    ∑ i : Fin N, M.mplmStep pds h σ x i = η := by
  let A := M.stepMatrix pds h σ x
  let v : Fin N → ℝ := ∑ r : Fin k, M.alpha r • x r
  have hv_sum : ∑ j : Fin N, v j = η := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc ∑ r : Fin k, ∑ j : Fin N, M.alpha r * x r j
        = ∑ r : Fin k, M.alpha r * ∑ j : Fin N, x r j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin k, M.alpha r * η :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hx_sum r]
      _ = (∑ r : Fin k, M.alpha r) * η := (Finset.sum_mul _ _ _).symm
      _ = η := by rw [hα_sum, one_mul]
  calc ∑ i : Fin N, M.mplmStep pds h σ x i
      = ∑ i : Fin N, ∑ j : Fin N, A⁻¹ i j * v j := by
          simp only [MPLMMethod.mplmStep_apply, Matrix.mulVec, dotProduct, A, v]
    _ = ∑ j : Fin N, ∑ i : Fin N, A⁻¹ i j * v j := Finset.sum_comm
    _ = ∑ j : Fin N, (∑ i : Fin N, A⁻¹ i j) * v j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin N, v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [stepMatrix_inv_sum_col M pds hh hx hσ j, one_mul]
    _ = η := hv_sum

/-- Each coordinate of `M.mplmStep pds h σ x` is bounded above by the conserved mass $\eta$. -/
theorem mplmStep_apply_le_sum {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_sum : ∑ r : Fin k, M.alpha r = 1) {h η : ℝ} (hh : 0 ≤ h)
    {σ : Fin N → ℝ} {x : Fin k → Fin N → ℝ} (hx : ∀ r l, 0 < x r l)
    (hx_sum : ∀ r : Fin k, ∑ l : Fin N, x r l = η) (hσ : ∀ j, 0 < σ j) (i : Fin N) :
    M.mplmStep pds h σ x i ≤ η := by
  have hα_pos := exists_alpha_pos_of_sum_alpha_eq_one hα_sum
  calc M.mplmStep pds h σ x i
      ≤ ∑ j : Fin N, M.mplmStep pds h σ x j :=
        Finset.single_le_sum (fun j _ ↦ (mplmStep_pos pds hα_pos hh hx hσ j).le)
          (Finset.mem_univ i)
    _ = η := mplmStep_sum_eq pds hα_sum hh hx hx_sum hσ

/-- Componentwise evaluation of `M.stepMatrix pds h σ x *ᵥ y`: multiplying the MPLM step matrix
on a vector `y` yields
$y_i - h \sum_{r=1}^k \beta_r \sum_{j=1}^N
(p_{ij}(x^r) y_j / \sigma_j - d_{ij}(x^r) y_i / \sigma_i)$. -/
lemma stepMatrix_mulVec_apply {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    (h : ℝ) (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) (y : Fin N → ℝ) (i : Fin N) :
    (M.stepMatrix pds h σ x *ᵥ y) i =
      y i - h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
        (pds.prod (x r) i j * (y j / σ j) - pds.dest (x r) i j * (y i / σ i)) := by
  have hinner : ∀ r : Fin k,
      ∑ j : Fin N,
        (pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
          (σ j)⁻¹ * y j =
        ∑ j : Fin N,
          (pds.prod (x r) i j * (y j / σ j) - pds.dest (x r) i j * (y i / σ i)) := by
    intro r
    have hrewrite : ∀ j : Fin N,
        (pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
          (σ j)⁻¹ * y j =
          pds.prod (x r) i j * (y j / σ j) -
            (if i = j then (∑ l : Fin N, pds.dest (x r) i l) * (y i / σ i) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, div_eq_mul_inv]
        ring
      · simp only [hij, ↓reduceIte, sub_zero, div_eq_mul_inv]
        ring
    rw [Finset.sum_congr rfl fun j _ ↦ hrewrite j, Finset.sum_sub_distrib,
      Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_mul,
      ← Finset.sum_sub_distrib]
  calc (M.stepMatrix pds h σ x *ᵥ y) i
      = ∑ j : Fin N, M.stepMatrix pds h σ x i j * y j := rfl
    _ = ∑ j : Fin N,
          ((if i = j then (1 : ℝ) else 0) * y j -
            h * (∑ r : Fin k, M.beta r *
              ((pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
                (σ j)⁻¹)) * y j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MPLMMethod.stepMatrix_apply, sub_mul]
    _ = (∑ j : Fin N, if i = j then y j else 0) -
          h * ∑ j : Fin N, ∑ r : Fin k, M.beta r *
            ((pds.prod (x r) i j - if i = j then ∑ l : Fin N, pds.dest (x r) i l else 0) *
              (σ j)⁻¹ * y j) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = y i - h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (x r) i j * (y j / σ j) - pds.dest (x r) i j * (y i / σ i)) := by
        rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_comm]
        congr 2
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.mul_sum, hinner r]

/-- Left multiplication of `M.mplmStep pds h σ x` by `M.stepMatrix pds h σ x` recovers the
weighted past-state vector $\sum_{r=1}^k \alpha_r \bm{x}^r$ whenever the step matrix is
invertible. -/
theorem stepMatrix_mulVec_mplmStep {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    (h : ℝ) (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ)
    (hunit : IsUnit (M.stepMatrix pds h σ x)) :
    M.stepMatrix pds h σ x *ᵥ M.mplmStep pds h σ x = ∑ r : Fin k, M.alpha r • x r := by
  have hdet : IsUnit (M.stepMatrix pds h σ x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [MPLMMethod.mplmStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Equivalence between the compact matrix step `y = M.mplmStep pds h σ x` and the componentwise
Modified Patankar Linear Multistep recurrence whenever `M.stepMatrix pds h σ x` is invertible. -/
theorem mplmStep_eq_componentwise_iff {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    (h : ℝ) (σ : Fin N → ℝ) (x : Fin k → Fin N → ℝ) (y : Fin N → ℝ)
    (hunit : IsUnit (M.stepMatrix pds h σ x)) :
    y = M.mplmStep pds h σ x ↔
      ∀ i : Fin N,
        y i = (∑ r : Fin k, M.alpha r * x r i) +
          h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
            (pds.prod (x r) i j * (y j / σ j) - pds.dest (x r) i j * (y i / σ i)) := by
  have hdet : IsUnit (M.stepMatrix pds h σ x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hlin : y = M.mplmStep pds h σ x ↔
      M.stepMatrix pds h σ x *ᵥ y = ∑ r : Fin k, M.alpha r • x r := by
    constructor
    · intro hy
      rw [hy, stepMatrix_mulVec_mplmStep M pds h σ x hunit]
    · intro hmul
      calc y = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = ((M.stepMatrix pds h σ x)⁻¹ * M.stepMatrix pds h σ x) *ᵥ y := by
            rw [Matrix.nonsing_inv_mul _ hdet]
        _ = (M.stepMatrix pds h σ x)⁻¹ *ᵥ (M.stepMatrix pds h σ x *ᵥ y) := by
            rw [Matrix.mulVec_mulVec]
        _ = M.mplmStep pds h σ x := by
            rw [hmul, MPLMMethod.mplmStep_def]
  rw [hlin, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [stepMatrix_mulVec_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add]

/-- Exact matrix identity for the local truncation error: multiplying the step matrix at the past
window `past` against the step residual `y (n * h) - M.mplmStep pds h (σ past) past` equals
`M.localTruncationError pds σ y h n` whenever the step matrix is invertible. -/
theorem stepMatrix_mulVec_sub_mplmStep_eq_localTruncationError {k N : ℕ} (M : MPLMMethod k)
    (pds : ProdDestruction N) (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ)
    (h : ℝ) (n : ℕ)
    (hunit : IsUnit (M.stepMatrix pds h
      (σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)))
      (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)))) :
    (let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h);
      M.stepMatrix pds h (σ past) past *ᵥ (y ((n : ℝ) * h) - M.mplmStep pds h (σ past) past)) =
      M.localTruncationError pds σ y h n := by
  let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
  change M.stepMatrix pds h (σ past) past *ᵥ
      (y ((n : ℝ) * h) - M.mplmStep pds h (σ past) past) =
    M.localTruncationError pds σ y h n
  rw [Matrix.mulVec_sub, stepMatrix_mulVec_mplmStep M pds h (σ past) past hunit]
  ext i
  rw [Pi.sub_apply, stepMatrix_mulVec_apply, MPLMMethod.localTruncationError_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sub_right_comm _ _ _

/-! ### 2. Unconditional Trajectory Positivity and Sharpness Disproofs -/

/-- Unconditional positivity of MPLM trajectories: for any step size $h \ge 0$, any method `M` with
non-negative coefficients and at least one positive weight $\alpha_r > 0$, any non-negative fully
conservative PDS, positive PWDs on positive histories, and strictly positive starting vectors
`y_init`, every iterate `M.mplmIterate pds h σ y_init n` is componentwise strictly positive. -/
theorem mplmIterate_pos {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_pos : ∃ r : Fin k, 0 < M.alpha r)
    {h : ℝ} {σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ} {y_init : Fin k → Fin N → ℝ}
    (hσ : ∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i)
    (hy_init : ∀ m l, 0 < y_init m l) (hh : 0 ≤ h) :
    ∀ n l, 0 < M.mplmIterate pds h σ y_init n l := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l
    by_cases hn : n < k
    · rw [MPLMMethod.mplmIterate_lt M pds h σ y_init hn]
      exact hy_init ⟨n, hn⟩ l
    · have hge : k ≤ n := Nat.le_of_not_lt hn
      rw [MPLMMethod.mplmIterate_ge M pds h σ y_init hge]
      have hprev : ∀ r : Fin k, ∀ m : Fin N,
          0 < M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ)) m :=
        fun r m ↦ ih (n - 1 - (r : ℕ)) (by have := r.isLt; omega) m
      exact mplmStep_pos pds hα_pos hh hprev (hσ n _ hprev) l

/-- Unconditional positivity of MPLM trajectories under the pre-consistency normalization
$\sum_{r=1}^k \alpha_r = 1$. -/
theorem mplmIterate_pos_of_sum_alpha_eq_one {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_sum : ∑ r : Fin k, M.alpha r = 1)
    {h : ℝ} {σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ} {y_init : Fin k → Fin N → ℝ}
    (hσ : ∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i)
    (hy_init : ∀ m l, 0 < y_init m l) (hh : 0 ≤ h) :
    ∀ n l, 0 < M.mplmIterate pds h σ y_init n l :=
  mplmIterate_pos pds (exists_alpha_pos_of_sum_alpha_eq_one hα_sum) hσ hy_init hh

private lemma isPositivePDS_zero (N : ℕ) : IsPositivePDS (⟨0, 0⟩ : ProdDestruction N) where
  pos_of_pos {T} _ {y y₀} hy hy₀ t ht i := by
    have hy' := isODETrajectory_iff.mp hy
    have hderiv : ∀ u ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ y s i) 0 (Set.Icc 0 T) u := by
      intro u hu
      have h := hasDerivWithinAt_pi.mp (hy'.2 u hu) i
      simpa using h
    have hcont : ContinuousOn (fun s ↦ y s i) (Set.Icc 0 T) :=
      fun u hu ↦ (hderiv u hu).continuousWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont
      (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset) (fun _ _ ↦ le_rfl)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have hle := hmono h0_mem ht ht.1
    have hy0i : y 0 i = y₀ i := congrFun hy'.1 i
    linarith [hy₀ i]

/-- Sharpness witness for continuous positivity in discrete positivity: there exists a 2-component
PDS (`p_{01} = d_{10} = 1`, zero elsewhere) satisfying `IsNonnegPDS` and `IsFullyConservative` that
fails `IsPositivePDS` (its exact linear trajectory from `(1, 1)` reaches `(3, -1)` at `t = 2`), yet
every MPLM scheme with non-negative coefficients and $\exists r, \alpha_r > 0$ still produces
strictly positive discrete trajectories for all $h \ge 0$. -/
theorem exists_not_isPositivePDS_mplmIterate_pos :
    ∃ pds : ProdDestruction 2,
      IsNonnegPDS pds ∧ IsFullyConservative pds ∧ ¬ IsPositivePDS pds ∧
        ∀ (k : ℕ) (M : MPLMMethod k), NonnegCoeffs M → (∃ r : Fin k, 0 < M.alpha r) →
          ∀ (h : ℝ) (σ : ℕ → (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ)
            (y_init : Fin k → Fin 2 → ℝ),
            (∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i) →
            (∀ m l, 0 < y_init m l) → 0 ≤ h →
            ∀ n l, 0 < M.mplmIterate pds h σ y_init n l := by
  let pds : ProdDestruction 2 :=
    { prod := fun _ i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      dest := fun _ i j ↦ if i = 1 ∧ j = 0 then 1 else 0 }
  have hnn : IsNonnegPDS pds :=
    ⟨fun _ _ i j ↦ by dsimp [pds]; split_ifs <;> norm_num⟩
  have hfc : IsFullyConservative pds :=
    ⟨fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [pds]⟩
  have hnot_pos : ¬ IsPositivePDS pds := by
    intro hpos
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 1 - t]
    let y₀ : Fin 2 → ℝ := ![1, 1]
    have hy : pds.IsODETrajectory y y₀ (Set.Icc 0 2) := by
      rw [isODETrajectory_iff]
      refine ⟨by ext i; fin_cases i <;> simp [y, y₀], fun t _ ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta]
        have hrhs : pds.rhsVec (y t) 0 = 0 + 1 := by simp [pds]
        rw [hrhs]
        exact ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).hasDerivWithinAt
      · simp only [Fin.mk_one]
        have hrhs : pds.rhsVec (y t) 1 = 0 - 1 := by simp [pds]
        rw [hrhs]
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt
    have hy₀ : ∀ i : Fin 2, 0 < y₀ i := fun i ↦ by fin_cases i <;> norm_num [y₀]
    have h2 := @IsPositivePDS.pos_of_pos 2 pds hpos 2 (by norm_num) y y₀ hy hy₀ 2
      ⟨by norm_num, le_rfl⟩ 1
    norm_num [y] at h2
  refine ⟨pds, hnn, hfc, hnot_pos, fun k M hM hα h σ y_init hσ hy_init hh ↦ ?_⟩
  exact @mplmIterate_pos k 2 M hM pds hnn hfc hα h σ y_init hσ hy_init hh

/-- Sharpness witness for `∃ r, 0 < M.alpha r` in discrete positivity: the 1-step method
`M = ⟨![0], ![1]⟩` has non-negative coefficients (with $\beta_1 = 1 > 0$), and on a 2-component PDS
satisfying `IsNonnegPDS`, `IsFullyConservative`, and `IsPositivePDS` with positive PWDs and
positive initial state, yields $\bm{y}^1 = 0$ for every $h > 0$. -/
theorem exists_alpha_zero_not_mplmIterate_pos :
    ∃ (M : MPLMMethod 1) (pds : ProdDestruction 2)
      (σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ) (y_init : Fin 1 → Fin 2 → ℝ),
      NonnegCoeffs M ∧ IsNonnegPDS pds ∧ IsFullyConservative pds ∧ IsPositivePDS pds ∧
        (∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i) ∧
        (∀ m l, 0 < y_init m l) ∧
        ∀ h : ℝ, 0 < h →
          M.mplmIterate pds h σ y_init 1 = 0 ∧
            ¬ ∀ n l, 0 < M.mplmIterate pds h σ y_init n l := by
  let M : MPLMMethod 1 := ⟨![0], ![1]⟩
  let pds : ProdDestruction 2 := ⟨0, 0⟩
  let σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let y_init : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hM : NonnegCoeffs M :=
    { alpha_nonneg := fun r ↦ by fin_cases r; norm_num [M]
      beta_nonneg := fun r ↦ by fin_cases r; norm_num [M] }
  have hnn : IsNonnegPDS pds := ⟨fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hfc : IsFullyConservative pds := ⟨fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  have hpos : IsPositivePDS pds := isPositivePDS_zero 2
  refine ⟨M, pds, σ, y_init, hM, hnn, hfc, hpos,
    fun _ _ _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun h _ ↦ ?_⟩
  have hy1 : M.mplmIterate pds h σ y_init 1 = 0 := by
    rw [MPLMMethod.mplmIterate_ge M pds h σ y_init le_rfl]
    ext i; rw [MPLMMethod.mplmStep_apply]
    have hv0 : (∑ r : Fin 1, M.alpha r •
        M.mplmIterate pds h σ y_init (1 - 1 - (r : ℕ))) = 0 := by ext j; simp [M]
    rw [hv0, Matrix.mulVec_zero, Pi.zero_apply]
  refine ⟨hy1, fun hall ↦ ?_⟩
  have h01 := hall 1 0; rw [hy1] at h01; exact lt_irrefl 0 h01

/-! ### 3. Unconditional Discrete Conservativity and Sharpness Disproofs -/

/-- Unconditional mass conservation of MPLM trajectories: if `M` has non-negative coefficients with
$\sum_r \alpha_r = 1$, `pds` is non-negative and fully conservative, PWDs are positive on positive
histories, and all starting vectors `y_init m` are componentwise strictly positive with total sum
$\eta$, then every iterate `M.mplmIterate pds h σ y_init n` has total sum $\eta$ for all $h \ge 0$.
-/
theorem mplmIterate_sum_eq {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_sum : ∑ r : Fin k, M.alpha r = 1)
    {h η : ℝ} {σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ} {y_init : Fin k → Fin N → ℝ}
    (hσ : ∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i)
    (hy_pos : ∀ m l, 0 < y_init m l) (hy_sum : ∀ m, ∑ i : Fin N, y_init m i = η) (hh : 0 ≤ h) :
    ∀ n : ℕ, ∑ i : Fin N, M.mplmIterate pds h σ y_init n i = η := by
  have hpos_all := mplmIterate_pos_of_sum_alpha_eq_one pds hα_sum hσ hy_pos hh
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · rw [MPLMMethod.mplmIterate_lt M pds h σ y_init hn]
      exact hy_sum ⟨n, hn⟩
    · have hge : k ≤ n := Nat.le_of_not_lt hn
      rw [MPLMMethod.mplmIterate_ge M pds h σ y_init hge]
      have hprev_pos : ∀ r : Fin k, ∀ l : Fin N,
          0 < M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ)) l :=
        fun r l ↦ hpos_all (n - 1 - (r : ℕ)) l
      have hprev_sum : ∀ r : Fin k,
          ∑ l : Fin N, M.mplmIterate pds h σ y_init (n - 1 - (r : ℕ)) l = η :=
        fun r ↦ ih (n - 1 - (r : ℕ)) (by have := r.isLt; omega)
      exact mplmStep_sum_eq pds hα_sum hh hprev_pos hprev_sum (hσ n _ hprev_pos)

/-- Linear invariant conservation in difference form
$\bm{e}^{\mathsf{T}}(\bm{y}^n - \bm{y}^0) = 0$ along MPLM trajectories. -/
theorem sum_mplmIterate_sub_eq_zero {k N : ℕ} {M : MPLMMethod k} [NonnegCoeffs M]
    (pds : ProdDestruction N) [IsNonnegPDS pds] [IsFullyConservative pds]
    (hα_sum : ∑ r : Fin k, M.alpha r = 1)
    {h η : ℝ} {σ : ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ} {y_init : Fin k → Fin N → ℝ}
    (hσ : ∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i)
    (hy_pos : ∀ m l, 0 < y_init m l) (hy_sum : ∀ m, ∑ i : Fin N, y_init m i = η) (hh : 0 ≤ h)
    (n : ℕ) :
    ∑ i : Fin N, (M.mplmIterate pds h σ y_init n i - M.mplmIterate pds h σ y_init 0 i) = 0 := by
  rw [Finset.sum_sub_distrib, mplmIterate_sum_eq pds hα_sum hσ hy_pos hy_sum hh n,
    mplmIterate_sum_eq pds hα_sum hσ hy_pos hy_sum hh 0, sub_self]

/-- Sharpness witness for strict positivity of starting values in discrete conservativity: there
exists a 2-component PDS that vanishes on strictly positive states (satisfying `IsNonnegPDS`,
`IsFullyConservative`, and `IsPositivePDS`) and has $p_{01}(y) = 1$ on boundary states, such that
starting `mpeMethod` from the non-negative boundary state `y_init 0 = ![0, 1]` of mass `1` yields
mass `2 ≠ 1` at step `1`. -/
theorem exists_nonpos_init_not_conservative :
    ∃ (pds : ProdDestruction 2) (σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ)
      (y_init : Fin 1 → Fin 2 → ℝ),
      IsNonnegPDS pds ∧ IsFullyConservative pds ∧ IsPositivePDS pds ∧
        (∀ n x, ∀ i, 0 < σ n x i) ∧
        (∀ m l, 0 ≤ y_init m l) ∧
        (∀ m, ∑ i : Fin 2, y_init m i = 1) ∧
        ∑ i : Fin 2, mpeMethod.mplmIterate pds 1 σ y_init 1 i ≠ 1 := by
  classical
  let pds : ProdDestruction 2 :=
    { prod := fun y i j ↦ if (0 < y 0 ∧ 0 < y 1) then 0 else if i = 0 ∧ j = 1 then 1 else 0
      dest := fun _ _ _ ↦ 0 }
  let σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let y_init : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hnn : IsNonnegPDS pds :=
    ⟨fun _ _ _ _ ↦ ⟨by dsimp [pds]; split_ifs <;> norm_num, le_rfl⟩⟩
  have hfc : IsFullyConservative pds :=
    ⟨fun z hz i j ↦ by
      have hz01 : 0 < z 0 ∧ 0 < z 1 := ⟨hz 0, hz 1⟩
      simp [pds, hz01]⟩
  have hpos : IsPositivePDS pds :=
    { pos_of_pos := fun {T} _ {y y₀} hy hy₀ t ht i ↦ by
        have hy' := isODETrajectory_iff.mp hy
        have hderiv : ∀ u ∈ Set.Icc 0 T,
            HasDerivWithinAt (fun s ↦ y s i) (pds.rhsVec (y u) i) (Set.Icc 0 T) u :=
          fun u hu ↦ hasDerivWithinAt_pi.mp (hy'.2 u hu) i
        have hcont : ContinuousOn (fun s ↦ y s i) (Set.Icc 0 T) :=
          fun u hu ↦ (hderiv u hu).continuousWithinAt
        have hrhs_nn : ∀ u ∈ interior (Set.Icc 0 T), 0 ≤ pds.rhsVec (y u) i := by
          intro u _
          rw [ProdDestruction.rhsVec_apply]
          have hdest0 : ∑ j : Fin 2, pds.dest (y u) i j = 0 := by simp [pds]
          rw [hdest0, sub_zero]
          refine Finset.sum_nonneg fun j _ ↦ ?_
          dsimp [pds]; split_ifs <;> norm_num
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont
          (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset) hrhs_nn
        have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
        have hle := hmono h0_mem ht ht.1
        have hy0i : y 0 i = y₀ i := congrFun hy'.1 i
        linarith [hy₀ i] }
  refine ⟨pds, σ, y_init, hnn, hfc, hpos, fun _ _ _ ↦ zero_lt_one,
    fun _ l ↦ by fin_cases l <;> norm_num [y_init],
    fun _ ↦ by norm_num [y_init, Fin.sum_univ_two], ?_⟩
  rw [MPLMMethod.mplmIterate_ge mpeMethod pds 1 σ y_init le_rfl]
  let prev : Fin 1 → Fin 2 → ℝ := fun r ↦ mpeMethod.mplmIterate pds 1 σ y_init (1 - 1 - (r : ℕ))
  have hprev0 : prev 0 = ![0, 1] := by
    dsimp [prev]
    rw [MPLMMethod.mplmIterate_lt mpeMethod pds 1 σ y_init (by omega : 0 < 1)]
  let A := mpeMethod.stepMatrix pds 1 (σ 1 prev) prev
  have hA00 : A 0 0 = 1 := by simp [A, MPLMMethod.stepMatrix_apply, pds, σ]
  have hA01 : A 0 1 = -1 := by simp [A, MPLMMethod.stepMatrix_apply, hprev0, pds, σ]
  have hA10 : A 1 0 = 0 := by simp [A, MPLMMethod.stepMatrix_apply, pds, σ]
  have hA11 : A 1 1 = 1 := by simp [A, MPLMMethod.stepMatrix_apply, pds, σ]
  have hdet_eq : A.det = 1 := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]
    norm_num
  have hdet : IsUnit A.det := by rw [hdet_eq]; exact isUnit_one
  have hrhs_vec : (∑ r : Fin 1, mpeMethod.alpha r • prev r) = ![0, 1] := by
    ext i; fin_cases i <;> simp [hprev0]
  have hAw : A *ᵥ ![1, 1] = ![0, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
  have hstep : mpeMethod.mplmStep pds 1 (σ 1 prev) prev = ![1, 1] := by
    ext i
    rw [MPLMMethod.mplmStep_apply]
    change (A⁻¹ *ᵥ (∑ r : Fin 1, mpeMethod.alpha r • prev r)) i = (![1, 1] : Fin 2 → ℝ) i
    rw [hrhs_vec, ← hAw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  rw [hstep]
  norm_num [Fin.sum_univ_two]

/-- Sharpness witness for $\sum_r \alpha_r = 1$ in discrete conservativity: the 1-step method
`M = ⟨![2], ![0]⟩` satisfies `NonnegCoeffs` and $\exists r, \alpha_r > 0$, yet on a positive fully
conservative 2-component PDS with positive starting values of mass `1`, yields mass `2 ≠ 1` at
step `1` for every $h \ge 0$. -/
theorem exists_sum_alpha_ne_one_not_conservative :
    ∃ (M : MPLMMethod 1) (pds : ProdDestruction 2)
      (σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ) (y_init : Fin 1 → Fin 2 → ℝ),
      NonnegCoeffs M ∧ (∃ r : Fin 1, 0 < M.alpha r) ∧
        IsNonnegPDS pds ∧ IsFullyConservative pds ∧ IsPositivePDS pds ∧
        (∀ n x, (∀ r l, 0 < x r l) → ∀ i, 0 < σ n x i) ∧
        (∀ m l, 0 < y_init m l) ∧
        (∀ m, ∑ i : Fin 2, y_init m i = 1) ∧
        ∀ h : ℝ, 0 ≤ h →
          ∑ i : Fin 2, M.mplmIterate pds h σ y_init 1 i = 2 ∧
            ∑ i : Fin 2, M.mplmIterate pds h σ y_init 1 i ≠ 1 := by
  let M : MPLMMethod 1 := ⟨![2], ![0]⟩
  let pds : ProdDestruction 2 := ⟨0, 0⟩
  let σ : ℕ → (Fin 1 → Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let y_init : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  have hM : NonnegCoeffs M :=
    { alpha_nonneg := fun r ↦ by fin_cases r; norm_num [M]
      beta_nonneg := fun r ↦ by fin_cases r; norm_num [M] }
  have hnn : IsNonnegPDS pds := ⟨fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hfc : IsFullyConservative pds := ⟨fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  have hpos : IsPositivePDS pds := isPositivePDS_zero 2
  refine ⟨M, pds, σ, y_init, hM, ⟨0, by norm_num [M]⟩, hnn, hfc, hpos,
    fun _ _ _ _ ↦ zero_lt_one,
    fun _ l ↦ by fin_cases l <;> norm_num [y_init],
    fun _ ↦ by norm_num [y_init, Fin.sum_univ_two], fun h _ ↦ ?_⟩
  rw [MPLMMethod.mplmIterate_ge M pds h σ y_init le_rfl]
  let prev : Fin 1 → Fin 2 → ℝ := fun r ↦ M.mplmIterate pds h σ y_init (1 - 1 - (r : ℕ))
  have hprev0 : prev 0 = ![1 / 2, 1 / 2] := by
    dsimp [prev]
    rw [MPLMMethod.mplmIterate_lt M pds h σ y_init (by omega : 0 < 1)]
  have hA1 : M.stepMatrix pds h (σ 1 prev) prev = 1 := by
    ext i j
    simp [MPLMMethod.stepMatrix_apply, M, Matrix.one_apply]
  have hsum2 : ∑ i : Fin 2, M.mplmStep pds h (σ 1 prev) prev i = 2 := by
    simp only [MPLMMethod.mplmStep_apply, hA1, inv_one, Matrix.one_mulVec]
    norm_num [Fin.sum_univ_two, hprev0, M]
  exact ⟨hsum2, by linarith⟩

/-! ### 4. Concrete Schemes: Non-Negativity, Pre-Consistency, and Dahlquist Root Condition -/

section ConcreteNonneg

/-- Non-negativity of all coefficients of `mpeMethod`. -/
instance instNonnegCoeffsMpeMethod : NonnegCoeffs mpeMethod where
  alpha_nonneg r := by fin_cases r; norm_num
  beta_nonneg r := by fin_cases r; norm_num

/-- Non-negativity of all coefficients of `zhu22Printed`. -/
instance instNonnegCoeffsZhu22Printed : NonnegCoeffs zhu22Printed where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `zhu22Repaired`. -/
instance instNonnegCoeffsZhu22Repaired : NonnegCoeffs zhu22Repaired where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `zhu33Method`. -/
instance instNonnegCoeffsZhu33Method : NonnegCoeffs zhu33Method where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `mplm22`. -/
instance instNonnegCoeffsMplm22 : NonnegCoeffs mplm22 where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `mplm43`. -/
instance instNonnegCoeffsMplm43 : NonnegCoeffs mplm43 where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `mplm54`. -/
instance instNonnegCoeffsMplm54 : NonnegCoeffs mplm54 where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `mplm75`. -/
instance instNonnegCoeffsMplm75 : NonnegCoeffs mplm75 where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

/-- Non-negativity of all coefficients of `mplm106`. -/
instance instNonnegCoeffsMplm106 : NonnegCoeffs mplm106 where
  alpha_nonneg r := by fin_cases r <;> norm_num
  beta_nonneg r := by fin_cases r <;> norm_num

end ConcreteNonneg

section ConcretePreConsistency

/-- Modified Patankar Euler (`mpeMethod`) satisfies order-1 pre-consistency. -/
theorem lmPreConsistent_mpeMethod : mpeMethod.LMPreConsistent 1 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num, fun q h1 hq ↦ ?_⟩
  interval_cases q
  norm_num

/-- The literal printed 3-step method `zhu22Printed` satisfies order-1 pre-consistency. -/
theorem lmPreConsistent_zhu22Printed : zhu22Printed.LMPreConsistent 1 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_three], fun q h1 hq ↦ ?_⟩
  interval_cases q
  norm_num [Fin.sum_univ_three]

/-- Erratum 1 disproof: the literal printed coefficients `zhu22Printed` fail order-2
pre-consistency (its $q = 2$ residual equals $-3 \ne 0$). -/
theorem not_lmPreConsistent_zhu22Printed_two : ¬ zhu22Printed.LMPreConsistent 2 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  rintro ⟨_, hq⟩
  have h2 := hq 2 (by omega) le_rfl
  norm_num [Fin.sum_univ_three] at h2

/-- The repaired 3-step method `zhu22Repaired` of Zhu et al. satisfies order-2 pre-consistency. -/
theorem lmPreConsistent_zhu22Repaired : zhu22Repaired.LMPreConsistent 2 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_three], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_three]

/-- The 4-step method `zhu33Method` of Zhu et al. satisfies order-3 pre-consistency. -/
theorem lmPreConsistent_zhu33Method : zhu33Method.LMPreConsistent 3 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_four], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_four]

/-- Table 1 method `mplm22` satisfies order-2 pre-consistency. -/
theorem lmPreConsistent_mplm22 : mplm22.LMPreConsistent 2 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_two], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_two]

/-- Table 1 method `mplm43` satisfies order-3 pre-consistency. -/
theorem lmPreConsistent_mplm43 : mplm43.LMPreConsistent 3 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_four], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_four]

/-- Table 1 method `mplm54` satisfies order-4 pre-consistency. -/
theorem lmPreConsistent_mplm54 : mplm54.LMPreConsistent 4 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_five], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_five]

/-- Table 1 method `mplm75` satisfies order-5 pre-consistency. -/
theorem lmPreConsistent_mplm75 : mplm75.LMPreConsistent 5 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_succ], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

/-- Table 1 method `mplm106` satisfies order-6 pre-consistency. -/
theorem lmPreConsistent_mplm106 : mplm106.LMPreConsistent 6 := by
  rw [MPLMMethod.lmPreConsistent_iff]
  refine ⟨by norm_num [Fin.sum_univ_succ], fun q h1 hq ↦ ?_⟩
  interval_cases q <;> norm_num [Fin.sum_univ_succ]

end ConcretePreConsistency

section ConcreteDahlquist

private lemma satisfiesDahlquistRootCondition_X_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    LinearMultistep.SatisfiesDahlquistRootCondition (Polynomial.X ^ k - 1 : ℝ[X]) := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hζ
  have hnorm_pow : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
  have hnorm_eq : ‖ζ‖ = 1 := by
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · have hlt' : ‖ζ‖ ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (norm_nonneg ζ) (by omega)
      rw [one_pow, hnorm_pow] at hlt'
      exact False.elim (lt_irrefl 1 hlt')
    · exact heq
    · have hgt' : 1 ^ k < ‖ζ‖ ^ k := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow, hnorm_pow] at hgt'
      exact False.elim (lt_irrefl 1 hgt')
  refine ⟨hnorm_eq.le, fun _ hderiv0 ↦ ?_⟩
  rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
    Polynomial.derivative_X_pow, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X] at hderiv0
  have hnorm_deriv : ‖(algebraMap ℝ ℂ (k : ℝ)) * ζ ^ (k - 1)‖ = (k : ℝ) := by
    rw [Complex.coe_algebraMap, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg k.cast_nonneg, norm_pow, hnorm_eq, one_pow, mul_one]
  rw [hderiv0, norm_zero] at hnorm_deriv
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith

private lemma rhoPoly_eq_X_pow_sub_one {k : ℕ} (hk : 1 ≤ k) (M : MPLMMethod k)
    (hlast : M.alpha ⟨k - 1, by omega⟩ = 1)
    (hinit : ∀ r : Fin k, (r : ℕ) < k - 1 → M.alpha r = 0) :
    M.toLinearMultistep.rhoPoly = Polynomial.X ^ k - 1 := by
  ext n
  by_cases hnk : n < k
  · have hcoeff := M.toLinearMultistep.coeff_rhoPoly ⟨n, by omega⟩
    simp only [MPLMMethod.toLinearMultistep_alpha, hnk, ↓reduceDIte] at hcoeff
    rw [hcoeff, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp only [show ¬(0 = k) by omega, ↓reduceIte, zero_sub, neg_inj]
      simpa using hlast
    · have hlt : k - 1 - n < k - 1 := by omega
      rw [hinit ⟨k - 1 - n, by omega⟩ hlt]
      simp [show n ≠ k by omega, show n ≠ 0 by omega]
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hnk) with hn_eq | hklt
    · subst hn_eq
      have hcoeff := M.toLinearMultistep.coeff_rhoPoly (Fin.last k)
      have hlast_alpha : M.toLinearMultistep.alpha (Fin.last k) = 1 := by
        simp [MPLMMethod.toLinearMultistep_alpha]
      rw [Fin.val_last, hlast_alpha] at hcoeff
      rw [hcoeff, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one]
      simp [show k ≠ 0 by omega]
    · rw [M.toLinearMultistep.coeff_rhoPoly_of_gt hklt, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp [show n ≠ k by omega, show n ≠ 0 by omega]

private lemma satisfiesDahlquistRootCondition_of_alpha_last_eq_one {k : ℕ} (hk : 1 ≤ k)
    (M : MPLMMethod k) (hlast : M.alpha ⟨k - 1, by omega⟩ = 1)
    (hinit : ∀ r : Fin k, (r : ℕ) < k - 1 → M.alpha r = 0) :
    LinearMultistep.SatisfiesDahlquistRootCondition M.toLinearMultistep.rhoPoly := by
  rw [rhoPoly_eq_X_pow_sub_one hk M hlast hinit]
  exact satisfiesDahlquistRootCondition_X_pow_sub_one hk

private lemma norm_lt_one_of_quadratic_eq_zero {a b c : ℝ} {ζ : ℂ} (ha : 0 < a) (hca : c < a)
    (hdisc : b ^ 2 - 4 * a * c < 0)
    (hquad : (a : ℂ) * ζ ^ 2 + (b : ℂ) * ζ + (c : ℂ) = 0) :
    ‖ζ‖ < 1 := by
  let w : ℂ := ((2 * a : ℝ) : ℂ) * ζ + (b : ℂ)
  have hw_id : w ^ 2 =
      ((4 * a : ℝ) : ℂ) * ((a : ℂ) * ζ ^ 2 + (b : ℂ) * ζ + (c : ℂ)) +
        ((b ^ 2 - 4 * a * c : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
  rw [hquad, mul_zero, zero_add] at hw_id
  have hre : w.re * w.re - w.im * w.im = b ^ 2 - 4 * a * c := by
    simpa [sq, Complex.mul_re] using congrArg Complex.re hw_id
  have him : w.re * w.im + w.im * w.re = 0 := by
    simpa [sq, Complex.mul_im] using congrArg Complex.im hw_id
  have hprod : w.re * w.im = 0 := by linarith
  have hw_re : w.re = 0 := by
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact h0
    · nlinarith [sq_nonneg w.re]
  have hw_re_val : w.re = 2 * a * ζ.re + b := by simp [w]
  have hw_im_val : w.im = 2 * a * ζ.im := by simp [w]
  have hsq_norm : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hre_sq : (2 * a * ζ.re) * (2 * a * ζ.re) = b ^ 2 := by
    have h0 : 2 * a * ζ.re = -b := by linarith [hw_re, hw_re_val]
    rw [h0]; ring
  have him_sq : (2 * a * ζ.im) * (2 * a * ζ.im) = 4 * a * c - b ^ 2 := by
    rw [hw_re, zero_mul, zero_sub] at hre; rw [← hw_im_val]; linarith
  have hnorm_scaled : 4 * a ^ 2 * ‖ζ‖ ^ 2 = 4 * a * c := by
    calc 4 * a ^ 2 * ‖ζ‖ ^ 2
        = (2 * a * ζ.re) * (2 * a * ζ.re) + (2 * a * ζ.im) * (2 * a * ζ.im) := by
          rw [hsq_norm]; ring
      _ = b ^ 2 + (4 * a * c - b ^ 2) := by rw [hre_sq, him_sq]
      _ = 4 * a * c := by ring
  have ha2_pos : 0 < 4 * a ^ 2 := by positivity
  have h4ac_lt : 4 * a * c < 4 * a ^ 2 * 1 := by nlinarith
  have hlt_sq : ‖ζ‖ ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    have hge_scaled : 4 * a ^ 2 * 1 ≤ 4 * a ^ 2 * ‖ζ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hge ha2_pos.le
    linarith
  nlinarith [norm_nonneg ζ]

private lemma aeval_rhoPoly {k : ℕ} (M : MPLMMethod k) (ζ : ℂ) :
    Polynomial.aeval ζ M.toLinearMultistep.rhoPoly =
      ∑ j : Fin (k + 1), (M.toLinearMultistep.alpha j : ℂ) * ζ ^ (j : ℕ) := by
  rw [LinearMultistep.rhoPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, map_pow, Polynomial.aeval_X]

private lemma aeval_one_derivative_rhoPoly {k : ℕ} (M : MPLMMethod k) :
    Polynomial.aeval (1 : ℂ) M.toLinearMultistep.rhoPoly.derivative =
      ∑ j : Fin (k + 1), (M.toLinearMultistep.alpha j : ℂ) * (j : ℂ) := by
  rw [LinearMultistep.rhoPoly_def, Polynomial.derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow]
  simp only [map_mul, Polynomial.aeval_C, Complex.coe_algebraMap, map_pow, Polynomial.aeval_X,
    one_pow, mul_one, Complex.ofReal_natCast]

/-- The first generating polynomial of `mpeMethod` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mpeMethod :
    LinearMultistep.SatisfiesDahlquistRootCondition mpeMethod.toLinearMultistep.rhoPoly :=
  satisfiesDahlquistRootCondition_of_alpha_last_eq_one le_rfl mpeMethod (by norm_num)
    (fun r hr ↦ by omega)

/-- The first generating polynomial of `zhu22Repaired` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_zhu22Repaired :
    LinearMultistep.SatisfiesDahlquistRootCondition zhu22Repaired.toLinearMultistep.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  have heval : Polynomial.aeval ζ zhu22Repaired.toLinearMultistep.rhoPoly =
      ζ ^ 3 - (3 / 4 : ℂ) * ζ ^ 2 - (1 / 4 : ℂ) := by
    rw [aeval_rhoPoly]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      MPLMMethod.toLinearMultistep_alpha, zhu22Repaired_alpha]
    norm_num; ring
  rw [heval] at hζ
  have hfac : (ζ - 1) * ((4 : ℂ) * ζ ^ 2 + (1 : ℂ) * ζ + (1 : ℂ)) = 0 := by
    linear_combination 4 * hζ
  rcases mul_eq_zero.mp hfac with h1 | hquad
  · have hζ1 : ζ = 1 := sub_eq_zero.mp h1
    subst hζ1
    refine ⟨by simp, fun _ ↦ ?_⟩
    rw [aeval_one_derivative_rhoPoly]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      MPLMMethod.toLinearMultistep_alpha, zhu22Repaired_alpha]
    norm_num
  · have hlt : ‖ζ‖ < 1 :=
      norm_lt_one_of_quadratic_eq_zero (a := 4) (b := 1) (c := 1) (by norm_num) (by norm_num)
        (by norm_num) (by simpa using hquad)
    exact ⟨hlt.le, fun hnorm1 ↦ False.elim (hlt.ne hnorm1)⟩

/-- The first generating polynomial of `zhu33Method` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_zhu33Method :
    LinearMultistep.SatisfiesDahlquistRootCondition zhu33Method.toLinearMultistep.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  have heval : Polynomial.aeval ζ zhu33Method.toLinearMultistep.rhoPoly =
      ζ ^ 4 - (16 / 27 : ℂ) * ζ ^ 3 - (11 / 27 : ℂ) := by
    rw [aeval_rhoPoly]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      MPLMMethod.toLinearMultistep_alpha, zhu33Method_alpha]
    norm_num; ring
  rw [heval] at hζ
  have h27 : (27 : ℂ) * ζ ^ 4 = (16 : ℂ) * ζ ^ 3 + 11 := by linear_combination 27 * hζ
  have hnorm_le : ‖ζ‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have htri : 27 * ‖ζ‖ ^ 4 ≤ 16 * ‖ζ‖ ^ 3 + 11 := by
      have h1 : ‖(27 : ℂ) * ζ ^ 4‖ = 27 * ‖ζ‖ ^ 4 := by simp [norm_pow]
      have h2 : ‖(16 : ℂ) * ζ ^ 3 + 11‖ ≤ 16 * ‖ζ‖ ^ 3 + 11 := by
        calc ‖(16 : ℂ) * ζ ^ 3 + 11‖
            ≤ ‖(16 : ℂ) * ζ ^ 3‖ + ‖(11 : ℂ)‖ := norm_add_le _ _
          _ = 16 * ‖ζ‖ ^ 3 + 11 := by norm_num [norm_mul, norm_pow]
      rw [h27] at h1
      linarith
    have hpos_poly : 0 < (‖ζ‖ - 1) * (27 * ‖ζ‖ ^ 3 + 11 * ‖ζ‖ ^ 2 + 11 * ‖ζ‖ + 11) :=
      mul_pos (by linarith) (by nlinarith [sq_nonneg ‖ζ‖])
    nlinarith
  refine ⟨hnorm_le, fun hnorm1 ↦ ?_⟩
  let u : ℂ := ζ ^ 3
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_pow, hnorm1]
  have hu_sq : u.re * u.re + u.im * u.im = 1 := by
    have h := Complex.sq_norm u
    rw [hu_norm, one_pow, Complex.normSq_apply] at h
    exact h.symm
  have hlhs_sq : Complex.normSq ((27 : ℂ) * ζ ^ 4) = 729 := by
    rw [← Complex.sq_norm]
    have h1 : ‖(27 : ℂ) * ζ ^ 4‖ = 27 := by simp [norm_pow, hnorm1]
    rw [h1]; norm_num
  have hrhs_sq : Complex.normSq ((16 : ℂ) * u + 11) =
      (16 * u.re + 11) * (16 * u.re + 11) + (16 * u.im) * (16 * u.im) := by
    rw [Complex.normSq_apply]; simp
  have heq_sq : (16 * u.re + 11) * (16 * u.re + 11) + (16 * u.im) * (16 * u.im) = 729 := by
    rw [← hrhs_sq, ← hlhs_sq, h27]
  have hu_re : u.re = 1 := by nlinarith [hu_sq, heq_sq]
  have hu_im : u.im = 0 := by nlinarith [hu_sq, hu_re, sq_nonneg u.im]
  have hu1 : u = 1 := Complex.ext hu_re hu_im
  have hζ1 : ζ = 1 := by
    have h4 : ζ ^ 4 = u * ζ := by dsimp [u]; ring
    rw [h4] at h27
    change (27 : ℂ) * (u * ζ) = 16 * u + 11 at h27
    rw [hu1, one_mul, mul_one] at h27
    linear_combination (1 / 27 : ℂ) * h27
  subst hζ1
  rw [aeval_one_derivative_rhoPoly]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    MPLMMethod.toLinearMultistep_alpha, zhu33Method_alpha]
  norm_num

/-- The first generating polynomial of `mplm22` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mplm22 :
    LinearMultistep.SatisfiesDahlquistRootCondition mplm22.toLinearMultistep.rhoPoly :=
  satisfiesDahlquistRootCondition_of_alpha_last_eq_one (by omega) mplm22 (by norm_num)
    (fun r hr ↦ by fin_cases r <;> simp at hr ⊢)

/-- The first generating polynomial of `mplm43` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mplm43 :
    LinearMultistep.SatisfiesDahlquistRootCondition mplm43.toLinearMultistep.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  have heval : Polynomial.aeval ζ mplm43.toLinearMultistep.rhoPoly =
      ζ ^ 4 - (1 / 4 : ℂ) * ζ ^ 3 - (3 / 4 : ℂ) * ζ := by
    rw [aeval_rhoPoly]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      MPLMMethod.toLinearMultistep_alpha, mplm43_alpha]
    norm_num; ring
  rw [heval] at hζ
  have hfac : ζ * (ζ - 1) * ((4 : ℂ) * ζ ^ 2 + (3 : ℂ) * ζ + (3 : ℂ)) = 0 := by
    linear_combination 4 * hζ
  rcases mul_eq_zero.mp hfac with h01 | hquad
  · rcases mul_eq_zero.mp h01 with rfl | h1
    · exact ⟨by simp, fun hnorm1 ↦ by simp at hnorm1⟩
    · have hζ1 : ζ = 1 := sub_eq_zero.mp h1
      subst hζ1
      refine ⟨by simp, fun _ ↦ ?_⟩
      rw [aeval_one_derivative_rhoPoly]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        MPLMMethod.toLinearMultistep_alpha, mplm43_alpha]
      norm_num
  · have hlt : ‖ζ‖ < 1 :=
      norm_lt_one_of_quadratic_eq_zero (a := 4) (b := 3) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by simpa using hquad)
    exact ⟨hlt.le, fun hnorm1 ↦ False.elim (hlt.ne hnorm1)⟩

/-- The first generating polynomial of `mplm54` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mplm54 :
    LinearMultistep.SatisfiesDahlquistRootCondition mplm54.toLinearMultistep.rhoPoly :=
  satisfiesDahlquistRootCondition_of_alpha_last_eq_one (by omega) mplm54 (by norm_num)
    (fun r hr ↦ by fin_cases r <;> simp at hr ⊢)

/-- The first generating polynomial of `mplm75` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mplm75 :
    LinearMultistep.SatisfiesDahlquistRootCondition mplm75.toLinearMultistep.rhoPoly :=
  satisfiesDahlquistRootCondition_of_alpha_last_eq_one (by omega) mplm75 (by norm_num)
    (fun r hr ↦ by fin_cases r <;> simp at hr ⊢)

/-- The first generating polynomial of `mplm106` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_mplm106 :
    LinearMultistep.SatisfiesDahlquistRootCondition mplm106.toLinearMultistep.rhoPoly :=
  satisfiesDahlquistRootCondition_of_alpha_last_eq_one (by omega) mplm106 (by norm_num)
    (fun r hr ↦ by fin_cases r <;> simp at hr ⊢)

end ConcreteDahlquist

end Papers.arxiv_2407_12540
