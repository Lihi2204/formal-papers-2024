module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "K-biframes in Hilbert spaces", arXiv:2402.08997, https://arxiv.org/abs/2402.08997. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2402_08997.Defs
public import Papers.arxiv_2402_08997.Preliminaries

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Properties and Operator Characterizations of `$K$`-Biframes

This module formalizes Section 3 of Abdelilah Karara and Mohamed Rossafi,
*$K$-biframes in Hilbert spaces* (`arXiv:2402.08997`):

* Specializations of `$K$`-biframes to `$K$`-frames, `$C$-controlled `$K$`-frames, and
  `$(C_1, C_2)$`-controlled `$K$`-frames (Remark 3.2).
* Explicit finite-dimensional (`\mathbb{C}^4`) and infinite-dimensional (`\ell^2`) `$K$`-biframe
  examples, including the Parseval reciprocal-weight `$1$`-biframe and the unilateral-shift
  non-example (Examples 3.3, 3.5, and 3.13).
* Symmetry `(X, Y)_K ↔ (Y, X)_K`, additive perturbation by a `$K$`-frame, closure under linear
  combinations and right compositions / finite products of `$K$`, and inheritance from ordinary
  biframes (Theorems 3.6, 3.8, 3.10, Proposition 3.7, and Corollary 3.9).
* Loewner-order characterization `A K K† ≤ S_{X,Y}`, Douglas square-root factorization
  `K = S_{X,Y}^{1/2} U`, and range-inclusion monotonicity `T.range ≤ K.range`
  (Theorems 3.11, 3.12, and Proposition 3.14).
* Positive operator perturbation `(X + T^n X, Y + T^n Y)_K` under commutation
  `Commute (biframeCLM X Y) T` (repaired Theorem 3.15).

## Main declarations (`Papers.arxiv_2402_08997`)

* `isKBiframeWith_self_iff_isKFrameWith`, `isKFrame_of_isKBiframe_self`,
  `isControlledKFrame_of_isKBiframe`, `isBiControlledKFrame_of_isKBiframe` (Remark 3.2).
* `fourDimExampleOp`, `fourDimExampleX`, `fourDimExampleY`, `isKBiframeWith_fourDimExample`,
  `isKBiframe_euclideanFourExample` (Example 3.3).
* `reciprocalWeightedLeft`, `reciprocalWeightedRight`, `isParsevalKBiframe_reciprocalWeighted`,
  `isParsevalKBiframe_reciprocalWeighted_l2` (Example 3.5).
* `isKBiframeWith_comm`, `isKBiframe_comm` (Theorem 3.6).
* `isKBiframeWith_add`, `isKBiframe_add_of_isKFrame` (Proposition 3.7).
* `isKBiframe_smul_add_smul`, `isKBiframe_comp_right`, `isKBiframe_linearComb_and_comp`,
  `isKBiframe_finset_sum`, `isKBiframe_sum_and_listProd` (Theorem 3.8 & Corollary 3.9).
* `isKBiframe_of_isBiframe_of_one_le_norm`, `IsBiframe.isKBiframe` (Theorem 3.10).
* `isKBiframe_iff_exists_smul_comp_adjoint_le_biframeCLM` (Theorem 3.11).
* `isKBiframe_iff_exists_eq_cfcSqrt_biframeCLM_comp` (Theorem 3.12).
* `rightShiftL2`, `leftShiftL2`, `shiftBiframeLeft`, `shiftBiframeRight`,
  `isParsevalKBiframe_shiftBiframe`, `not_isKBiframe_leftShiftL2_shiftBiframe` (Example 3.13).
* `isKBiframe_of_range_le` (Proposition 3.14).
* `isKBiframe_add_pow_comp_of_isPositive_of_commute`,
  `isKBiframe_add_comp_of_isPositive_of_commute` (repaired Theorem 3.15).

## Source correspondence (`arXiv:2402.08997`)

* Section 3, Remark 3.2: `isKFrame_of_isKBiframe_self`, `isControlledKFrame_of_isKBiframe`,
  `isBiControlledKFrame_of_isKBiframe`.
* Section 3, Example 3.3: `fourDimExampleOp`, `fourDimExampleX`, `fourDimExampleY`,
  `isKBiframeWith_fourDimExample`, `isKBiframe_fourDimExample`,
  `isKBiframeWith_euclideanFourExample`, `isKBiframe_euclideanFourExample`.
* Section 3, Example 3.5: `reciprocalWeightedLeft`, `reciprocalWeightedRight`,
  `eq_one_of_forall_apply_hilbertBasis`, `isParsevalKBiframe_reciprocalWeighted`,
  `isKBiframe_reciprocalWeighted`, `isParsevalKBiframe_reciprocalWeighted_l2`.
* Section 3, Theorem 3.6: `isKBiframeWith_comm`, `isKBiframe_comm`.
* Section 3, Proposition 3.7: `isKBiframeWith_add`, `isKBiframe_add_of_isKFrame`.
* Section 3, Theorem 3.8: `isKBiframe_smul_add_smul`, `isKBiframe_comp_right`,
  `isKBiframe_linearComb_and_comp`.
* Section 3, Corollary 3.9: `isKBiframe_finset_sum`, `isKBiframe_sum_and_listProd`.
* Section 3, Theorem 3.10: `isKBiframe_of_isBiframe_of_one_le_norm`, `IsBiframe.isKBiframe`.
* Section 3, Theorem 3.11:
  `isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper`,
  `isKBiframe_iff_exists_smul_comp_adjoint_le_biframeCLM`.
* Section 3, Theorem 3.12: `adjoint_cfcSqrt_biframeCLM`,
  `isKBiframe_iff_exists_eq_cfcSqrt_comp_of_upper`,
  `isKBiframe_iff_exists_eq_cfcSqrt_biframeCLM_comp`.
* Section 3, Example 3.13: `rightShiftL2`, `leftShiftL2`, `shiftBiframeLeft`, `shiftBiframeRight`,
  `isParsevalKBiframe_shiftBiframe`, `isKBiframe_shiftBiframe`,
  `not_range_leftShiftL2_le_rightShiftL2`, `not_isKBiframe_leftShiftL2_shiftBiframe`.
* Section 3, Proposition 3.14: `isKBiframe_of_range_le`.
* Section 3, Theorem 3.15 (repaired): `isKBiframe_add_pow_comp_of_isPositive_of_commute`,
  `isKBiframe_add_comp_of_isPositive_of_commute`.

## Formalization Notes

* Example 3.3 (`arXiv:2402.08997`, lines 166–189) claims lower bound `A = 1` (writing
  `‖K^* x‖` without square); for `x = e₃` (0-indexed `e 2`), the biframe sum is `3` while
  `‖K† e₃‖² = 9`. The sharp lower bound is `1 / 3` (`isKBiframeWith_fourDimExample`).
* Theorem 3.15 (`arXiv:2402.08997`, lines 464–488) omits a commutativity assumption between
  the biframe operator `S_{X,Y}` and the positive operator `T` (the proof assumes
  `S T^* + T S ≥ 0`). Here the theorem is formalized with `Commute (biframeCLM X Y) T`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2402_08997

section Remark32

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric pair `(X, X)` is a `K`-biframe with bounds `(A, B)` if and only if `X` is a
`K`-frame with bounds `(A, B)`. -/
theorem isKBiframeWith_self_iff_isKFrameWith (K : H →L[ℂ] H) (X : ι → H) (A B : ℝ) :
    IsKBiframeWith K X X A B ↔ IsKFrameWith K X A B := by
  simp only [isKBiframeWith_iff, isKFrameWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hterm : (fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, X i⟫_ℂ) =
      fun i ↦ ((‖⟪X i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext i
    rw [← inner_conj_symm x (X i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hterm, Complex.summable_ofReal]
  refine and_congr_right fun hsum ↦ ?_
  have hts : (∑' i, ((‖⟪X i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      ((∑' i, ‖⟪X i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.map_tsum hsum).symm
  rw [hts]
  exact_mod_cast Iff.rfl

/-- A symmetric pair `(X, X)` is a `K`-biframe if and only if `X` is a `K`-frame. -/
theorem isKBiframe_self_iff_isKFrame (K : H →L[ℂ] H) (X : ι → H) :
    IsKBiframe K X X ↔ IsKFrame K X := by
  simp only [isKBiframe_iff, isKFrame_iff, isKBiframeWith_self_iff_isKFrameWith]

/-- If `(X, X)` is a `K`-biframe for `H`, then `X` is a `K`-frame for `H`. -/
theorem isKFrame_of_isKBiframe_self {K : H →L[ℂ] H} {X : ι → H}
    (h : IsKBiframe K X X) : IsKFrame K X :=
  (isKBiframe_self_iff_isKFrame K X).mp h

/-- Equivalence between `(X, C ∘ X)` being an `(A, B)`-`K`-biframe and `X` being a
`C`-controlled `(A, B)`-`K`-frame. -/
theorem isKBiframeWith_comp_iff_isControlledKFrameWith (K : H →L[ℂ] H) (C : H ≃L[ℂ] H)
    (X : ι → H) (A B : ℝ) :
    IsKBiframeWith K X (fun i ↦ C (X i)) A B ↔ IsControlledKFrameWith K C X A B := by
  simp only [isKBiframeWith_iff, isControlledKFrameWith_iff]

/-- If `(X, C ∘ X)` is a `K`-biframe for some invertible `C : H ≃L[ℂ] H`, then `X` is a
`C`-controlled `K`-frame for `H`. -/
theorem isControlledKFrame_of_isKBiframe {K : H →L[ℂ] H} {C : H ≃L[ℂ] H} {X : ι → H}
    (h : IsKBiframe K X (fun i ↦ C (X i))) : IsControlledKFrame K C X := by
  simpa only [isKBiframe_iff, isControlledKFrame_iff,
    isKBiframeWith_comp_iff_isControlledKFrameWith] using h

/-- Equivalence between `(C₁ ∘ X, C₂ ∘ X)` being an `(A, B)`-`K`-biframe and `X` being a
`(C₁, C₂)`-controlled `(A, B)`-`K`-frame. -/
theorem isKBiframeWith_comp_comp_iff_isBiControlledKFrameWith (K : H →L[ℂ] H)
    (C₁ C₂ : H ≃L[ℂ] H) (X : ι → H) (A B : ℝ) :
    IsKBiframeWith K (fun i ↦ C₁ (X i)) (fun i ↦ C₂ (X i)) A B ↔
      IsBiControlledKFrameWith K C₁ C₂ X A B := by
  simp only [isKBiframeWith_iff, isBiControlledKFrameWith_iff]

/-- If `(C₁ ∘ X, C₂ ∘ X)` is a `K`-biframe for invertible `C₁, C₂ : H ≃L[ℂ] H`, then `X` is a
`(C₁, C₂)`-controlled `K`-frame for `H`. -/
theorem isBiControlledKFrame_of_isKBiframe {K : H →L[ℂ] H} {C₁ C₂ : H ≃L[ℂ] H} {X : ι → H}
    (h : IsKBiframe K (fun i ↦ C₁ (X i)) (fun i ↦ C₂ (X i))) : IsBiControlledKFrame K C₁ C₂ X := by
  simpa only [isKBiframe_iff, isBiControlledKFrame_iff,
    isKBiframeWith_comp_comp_iff_isBiControlledKFrameWith] using h

end Remark32

section Example33

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded linear operator on a 4-dimensional Hilbert space with orthonormal basis `e` mapping
`e 0 ↦ e 0`, `e 1 ↦ e 0`, `e 2 ↦ 2 • e 1`, and `e 3 ↦ 3 • e 2`. -/
def fourDimExampleOp (e : OrthonormalBasis (Fin 4) ℂ H) : H →L[ℂ] H :=
  (innerSL ℂ (e 0) + innerSL ℂ (e 1)).smulRight (e 0)
    + (innerSL ℂ (e 2)).smulRight ((2 : ℂ) • e 1)
    + (innerSL ℂ (e 3)).smulRight ((3 : ℂ) • e 2)

@[simp]
theorem fourDimExampleOp_apply (e : OrthonormalBasis (Fin 4) ℂ H) (x : H) :
    fourDimExampleOp e x =
      (⟪e 0, x⟫_ℂ + ⟪e 1, x⟫_ℂ) • e 0
        + ⟪e 2, x⟫_ℂ • ((2 : ℂ) • e 1)
        + ⟪e 3, x⟫_ℂ • ((3 : ℂ) • e 2) :=
  rfl

/-- Evaluation of `fourDimExampleOp e` on the four basis vectors `e 0, e 1, e 2, e 3`. -/
theorem fourDimExampleOp_apply_basis (e : OrthonormalBasis (Fin 4) ℂ H) :
    fourDimExampleOp e (e 0) = e 0 ∧
      fourDimExampleOp e (e 1) = e 0 ∧
      fourDimExampleOp e (e 2) = (2 : ℂ) • e 1 ∧
      fourDimExampleOp e (e 3) = (3 : ℂ) • e 2 := by
  have he (i j : Fin 4) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := e.inner_eq_ite i j
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fourDimExampleOp_apply, he]

/-- Left family `{e 0, e 0, 2 • e 1, 3 • e 2}` of the four-dimensional `K`-biframe example. -/
def fourDimExampleX (e : OrthonormalBasis (Fin 4) ℂ H) : Fin 4 → H :=
  ![e 0, e 0, (2 : ℂ) • e 1, (3 : ℂ) • e 2]

/-- Right family `{e 0, e 0, e 1, e 2}` of the four-dimensional `K`-biframe example. -/
def fourDimExampleY (e : OrthonormalBasis (Fin 4) ℂ H) : Fin 4 → H :=
  ![e 0, e 0, e 1, e 2]

@[simp]
theorem fourDimExampleX_apply (e : OrthonormalBasis (Fin 4) ℂ H) :
    fourDimExampleX e 0 = e 0 ∧ fourDimExampleX e 1 = e 0 ∧
      fourDimExampleX e 2 = (2 : ℂ) • e 1 ∧ fourDimExampleX e 3 = (3 : ℂ) • e 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp]
theorem fourDimExampleY_apply (e : OrthonormalBasis (Fin 4) ℂ H) :
    fourDimExampleY e 0 = e 0 ∧ fourDimExampleY e 1 = e 0 ∧
      fourDimExampleY e 2 = e 1 ∧ fourDimExampleY e 3 = e 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma tsum_fourDimExample (e : OrthonormalBasis (Fin 4) ℂ H) (x : H) :
    (∑' i : Fin 4, ⟪fourDimExampleX e i, x⟫_ℂ * ⟪x, fourDimExampleY e i⟫_ℂ) =
      ((2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 3 * ‖⟪e 2, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [tsum_fintype, Fin.sum_univ_four]
  simp only [fourDimExampleX, fourDimExampleY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hc (u : H) : ⟪u, x⟫_ℂ * ⟪x, u⟫_ℂ = ((‖⟪u, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm x u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [inner_smul_left, map_ofNat]
  calc ⟪e 0, x⟫_ℂ * ⟪x, e 0⟫_ℂ + ⟪e 0, x⟫_ℂ * ⟪x, e 0⟫_ℂ +
        2 * ⟪e 1, x⟫_ℂ * ⟪x, e 1⟫_ℂ + 3 * ⟪e 2, x⟫_ℂ * ⟪x, e 2⟫_ℂ
      = (⟪e 0, x⟫_ℂ * ⟪x, e 0⟫_ℂ) + (⟪e 0, x⟫_ℂ * ⟪x, e 0⟫_ℂ) +
          (2 : ℂ) * (⟪e 1, x⟫_ℂ * ⟪x, e 1⟫_ℂ) + (3 : ℂ) * (⟪e 2, x⟫_ℂ * ⟪x, e 2⟫_ℂ) := by ring
    _ = ((‖⟪e 0, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) + ((‖⟪e 0, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) +
          (2 : ℂ) * ((‖⟪e 1, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) +
          (3 : ℂ) * ((‖⟪e 2, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by simp only [hc]
    _ = ((2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 3 * ‖⟪e 2, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring

variable [CompleteSpace H]

private lemma adjoint_fourDimExampleOp_apply (e : OrthonormalBasis (Fin 4) ℂ H) (x : H) :
    (fourDimExampleOp e).adjoint x =
      ⟪e 0, x⟫_ℂ • (e 0 + e 1)
        + (2 * ⟪e 1, x⟫_ℂ) • e 2
        + (3 * ⟪e 2, x⟫_ℂ) • e 3 := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, fourDimExampleOp_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_add,
    conj_ofNat, inner_conj_symm]
  ring

private lemma norm_sq_adjoint_fourDimExampleOp (e : OrthonormalBasis (Fin 4) ℂ H) (x : H) :
    ‖(fourDimExampleOp e).adjoint x‖ ^ 2 =
      2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 4 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 9 * ‖⟪e 2, x⟫_ℂ‖ ^ 2 := by
  rw [← e.sum_sq_norm_inner_right, Fin.sum_univ_four]
  have he (i j : Fin 4) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := e.inner_eq_ite i j
  have h0 : ⟪e 0, (fourDimExampleOp e).adjoint x⟫_ℂ = ⟪e 0, x⟫_ℂ := by
    simp [adjoint_fourDimExampleOp_apply, inner_add_right, inner_smul_right, he]
  have h1 : ⟪e 1, (fourDimExampleOp e).adjoint x⟫_ℂ = ⟪e 0, x⟫_ℂ := by
    simp [adjoint_fourDimExampleOp_apply, inner_add_right, inner_smul_right, he]
  have h2 : ⟪e 2, (fourDimExampleOp e).adjoint x⟫_ℂ = 2 * ⟪e 1, x⟫_ℂ := by
    simp [adjoint_fourDimExampleOp_apply, inner_add_right, inner_smul_right, he]
  have h3 : ⟪e 3, (fourDimExampleOp e).adjoint x⟫_ℂ = 3 * ⟪e 2, x⟫_ℂ := by
    simp [adjoint_fourDimExampleOp_apply, inner_add_right, inner_smul_right, he]
  rw [h0, h1, h2, h3]
  simp only [norm_mul, RCLike.norm_ofNat, mul_pow]
  ring

/-- On any 4-dimensional Hilbert space with orthonormal basis `e`, the pair
`(fourDimExampleX e, fourDimExampleY e)` is a `(fourDimExampleOp e)`-biframe with sharp bounds
`1 / 3` and `3`. -/
theorem isKBiframeWith_fourDimExample (e : OrthonormalBasis (Fin 4) ℂ H) :
    IsKBiframeWith (fourDimExampleOp e) (fourDimExampleX e) (fourDimExampleY e) (1 / 3) 3 := by
  rw [isKBiframeWith_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [tsum_fourDimExample, norm_sq_adjoint_fourDimExampleOp]
    have h0 : 0 ≤ ‖⟪e 0, x⟫_ℂ‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖⟪e 1, x⟫_ℂ‖ ^ 2 := sq_nonneg _
    exact_mod_cast show (1 / 3 : ℝ) *
        (2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 4 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 9 * ‖⟪e 2, x⟫_ℂ‖ ^ 2) ≤
        2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 3 * ‖⟪e 2, x⟫_ℂ‖ ^ 2 by linarith
  · rw [tsum_fourDimExample]
    have hx : ‖x‖ ^ 2 =
        ‖⟪e 0, x⟫_ℂ‖ ^ 2 + ‖⟪e 1, x⟫_ℂ‖ ^ 2 + ‖⟪e 2, x⟫_ℂ‖ ^ 2 + ‖⟪e 3, x⟫_ℂ‖ ^ 2 := by
      rw [← e.sum_sq_norm_inner_right, Fin.sum_univ_four]
    rw [hx]
    have h0 : 0 ≤ ‖⟪e 0, x⟫_ℂ‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖⟪e 1, x⟫_ℂ‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖⟪e 3, x⟫_ℂ‖ ^ 2 := sq_nonneg _
    exact_mod_cast show
        2 * ‖⟪e 0, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪e 1, x⟫_ℂ‖ ^ 2 + 3 * ‖⟪e 2, x⟫_ℂ‖ ^ 2 ≤
        3 * (‖⟪e 0, x⟫_ℂ‖ ^ 2 + ‖⟪e 1, x⟫_ℂ‖ ^ 2 + ‖⟪e 2, x⟫_ℂ‖ ^ 2 + ‖⟪e 3, x⟫_ℂ‖ ^ 2) by
      linarith

/-- On any 4-dimensional Hilbert space with orthonormal basis `e`,
`(fourDimExampleX e, fourDimExampleY e)` is a `(fourDimExampleOp e)`-biframe. -/
theorem isKBiframe_fourDimExample (e : OrthonormalBasis (Fin 4) ℂ H) :
    IsKBiframe (fourDimExampleOp e) (fourDimExampleX e) (fourDimExampleY e) :=
  (isKBiframeWith_fourDimExample e).isKBiframe

/-- Concrete realization of the four-dimensional `K`-biframe example on `EuclideanSpace ℂ (Fin 4)`
with sharp bounds `1 / 3` and `3`. -/
theorem isKBiframeWith_euclideanFourExample :
    let b := EuclideanSpace.basisFun (Fin 4) ℂ
    IsKBiframeWith (fourDimExampleOp b) (fourDimExampleX b) (fourDimExampleY b) (1 / 3) 3 :=
  isKBiframeWith_fourDimExample (EuclideanSpace.basisFun (Fin 4) ℂ)

/-- Concrete realization of the four-dimensional `K`-biframe example on `EuclideanSpace ℂ (Fin 4)`.
-/
theorem isKBiframe_euclideanFourExample :
    let b := EuclideanSpace.basisFun (Fin 4) ℂ
    IsKBiframe (fourDimExampleOp b) (fourDimExampleX b) (fourDimExampleY b) :=
  isKBiframe_fourDimExample (EuclideanSpace.basisFun (Fin 4) ℂ)

end Example33

section Example35

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left reciprocal-weighted sequence `i ↦ (i + 1) • e i` along a Hilbert basis `e : ℕ → H`. -/
def reciprocalWeightedLeft (e : HilbertBasis ℕ ℂ H) (i : ℕ) : H :=
  (((i + 1 : ℕ) : ℝ) : ℂ) • e i

/-- Right reciprocal-weighted sequence `i ↦ (i + 1)⁻¹ • e i` along a Hilbert basis `e : ℕ → H`. -/
def reciprocalWeightedRight (e : HilbertBasis ℕ ℂ H) (i : ℕ) : H :=
  ((((i + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • e i

@[simp]
theorem reciprocalWeightedLeft_apply (e : HilbertBasis ℕ ℂ H) (i : ℕ) :
    reciprocalWeightedLeft e i = (((i + 1 : ℕ) : ℝ) : ℂ) • e i := rfl

@[simp]
theorem reciprocalWeightedRight_apply (e : HilbertBasis ℕ ℂ H) (i : ℕ) :
    reciprocalWeightedRight e i = ((((i + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • e i := rfl

/-- If a bounded operator `K : H →L[ℂ] H` fixes every vector of a Hilbert basis `e`, then `K = 1`.
-/
theorem eq_one_of_forall_apply_hilbertBasis (e : HilbertBasis ℕ ℂ H) {K : H →L[ℂ] H}
    (hK : ∀ i : ℕ, K (e i) = e i) : K = 1 := by
  ext x
  have hx := e.hasSum_repr x
  have hKx := hx.mapL K
  have hfun : (fun i ↦ K (e.repr x i • e i)) = fun i ↦ e.repr x i • e i := by
    ext i
    rw [map_smul, hK i]
  rw [hfun] at hKx
  exact hKx.unique hx

variable [CompleteSpace H]

/-- The pair `(reciprocalWeightedLeft e, reciprocalWeightedRight e)` is a Parseval `1`-biframe. -/
theorem isParsevalKBiframe_reciprocalWeighted (e : HilbertBasis ℕ ℂ H) :
    IsParsevalKBiframe (1 : H →L[ℂ] H)
      (reciprocalWeightedLeft e) (reciprocalWeightedRight e) := by
  rw [isParsevalKBiframe_iff, isTightKBiframe_iff]
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  have hterm : (fun i ↦ ⟪reciprocalWeightedLeft e i, x⟫_ℂ * ⟪x, reciprocalWeightedRight e i⟫_ℂ) =
      fun i ↦ ⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ := by
    ext i
    simp only [reciprocalWeightedLeft_apply, reciprocalWeightedRight_apply, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    have hne : (((i + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Nat.succ_pos i)).ne'
    push_cast at hne
    calc (((i + 1 : ℕ) : ℝ) : ℂ) * ⟪e i, x⟫_ℂ *
          (((((i + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ⟪x, e i⟫_ℂ)
        = ((((i + 1 : ℕ) : ℝ) : ℂ) * ((((i + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) *
            (⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ) := by ring
      _ = 1 * (⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ) := by push_cast; rw [mul_inv_cancel₀ hne]
      _ = ⟪x, e i⟫_ℂ * ⟪e i, x⟫_ℂ := one_mul _
  have hs := e.hasSum_inner_mul_inner x x
  rw [hterm]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, one_mul, ContinuousLinearMap.adjoint_one, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- For any bounded operator `K : H →L[ℂ] H` fixing a Hilbert basis `e`,
`(reciprocalWeightedLeft e, reciprocalWeightedRight e)` is a Parseval `K`-biframe. -/
theorem isParsevalKBiframe_reciprocalWeighted_of_eq (e : HilbertBasis ℕ ℂ H) {K : H →L[ℂ] H}
    (hK : ∀ i : ℕ, K (e i) = e i) :
    IsParsevalKBiframe K (reciprocalWeightedLeft e) (reciprocalWeightedRight e) := by
  rw [eq_one_of_forall_apply_hilbertBasis e hK]
  exact isParsevalKBiframe_reciprocalWeighted e

/-- The pair `(reciprocalWeightedLeft e, reciprocalWeightedRight e)` is a `1`-biframe. -/
theorem isKBiframe_reciprocalWeighted (e : HilbertBasis ℕ ℂ H) :
    IsKBiframe (1 : H →L[ℂ] H) (reciprocalWeightedLeft e) (reciprocalWeightedRight e) :=
  (isParsevalKBiframe_reciprocalWeighted e).isKBiframe

/-- Concrete realization of the reciprocal-weighted Parseval `1`-biframe on `ℓ²(ℕ, ℂ)`. -/
theorem isParsevalKBiframe_reciprocalWeighted_l2 :
    let e : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
    IsParsevalKBiframe (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))
      (reciprocalWeightedLeft e) (reciprocalWeightedRight e) :=
  isParsevalKBiframe_reciprocalWeighted default

end Example35

section SymmetryAndPerturbation

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma summable_and_tsum_swap_of_nonneg {u v : ι → H} {x : H}
    (hs : Summable (fun i ↦ ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ))
    (h0 : (0 : ℂ) ≤ ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) :
    Summable (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) ∧
      (∑' i, ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ := by
  have hconj : (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) =
      fun i ↦ (starRingEnd ℂ) (⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) := by
    ext i
    rw [map_mul, mul_comm, inner_conj_symm, inner_conj_symm]
  have hsum : Summable (fun i ↦ ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ) := by
    rw [hconj]
    exact summable_star_iff.mpr hs
  have htsum : ∑' i, ⟪v i, x⟫_ℂ * ⟪x, u i⟫_ℂ = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ := by
    rw [hconj]
    calc ∑' i, (starRingEnd ℂ) (⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ)
        = (starRingEnd ℂ) (∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ) := tsum_star.symm
      _ = ∑' i, ⟪u i, x⟫_ℂ * ⟪x, v i⟫_ℂ :=
          Complex.conj_eq_iff_im.mpr (Complex.le_def.mp h0).2.symm
  exact ⟨hsum, htsum⟩

variable [CompleteSpace H]

private lemma isKBiframeWith_symm_of {K : H →L[ℂ] H} {X Y : ι → H} {A B : ℝ}
    (h : IsKBiframeWith K X Y A B) : IsKBiframeWith K Y X A B := by
  rw [isKBiframeWith_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun x ↦ ?_⟩
  have h0 : (0 : ℂ) ≤ ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ := by
    have hnn : (0 : ℂ) ≤ ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast mul_nonneg h.1.le (sq_nonneg _)
    exact hnn.trans (h.2.2 x).2.1
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_swap_of_nonneg (h.2.2 x).1 h0
  rw [htsum]
  exact ⟨hsum, (h.2.2 x).2.1, (h.2.2 x).2.2⟩

/-- Symmetry of `(A, B)`-`K`-biframes: `(X, Y)` is an `(A, B)`-`K`-biframe iff `(Y, X)` is. -/
theorem isKBiframeWith_comm (K : H →L[ℂ] H) (X Y : ι → H) (A B : ℝ) :
    IsKBiframeWith K X Y A B ↔ IsKBiframeWith K Y X A B :=
  ⟨isKBiframeWith_symm_of, isKBiframeWith_symm_of⟩

/-- Symmetry of `K`-biframes: `(X, Y)` is a `K`-biframe iff `(Y, X)` is a `K`-biframe. -/
theorem isKBiframe_comm (K : H →L[ℂ] H) (X Y : ι → H) :
    IsKBiframe K X Y ↔ IsKBiframe K Y X := by
  simp only [isKBiframe_iff, isKBiframeWith_comm]

/-- Additive perturbation of a `K`-biframe `(X, Y)` by a `K`-frame `Z` with explicit bounds. -/
theorem isKBiframeWith_add {K : H →L[ℂ] H} {X Y Z : ι → H}
    {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : ℝ}
    (hZ : IsKFrameWith K Z A₀ B₀) (hXY : IsKBiframeWith K X Y A₁ B₁)
    (hZY : IsKBiframeWith K Z Y A₂ B₂) (hXZ : IsKBiframeWith K X Z A₃ B₃) :
    IsKBiframeWith K (Z + X) (Y + Z)
      (A₁ + A₂ + A₃ + A₀) (B₁ + B₂ + B₃ + B₀) := by
  rw [isKFrameWith_iff] at hZ
  rw [isKBiframeWith_iff] at hXY hZY hXZ ⊢
  refine ⟨by linarith [hZ.1, hXY.1, hZY.1, hXZ.1],
    by linarith [hZ.2.1, hXY.2.1, hZY.2.1, hXZ.2.1], fun x ↦ ?_⟩
  have hs0r : Summable (fun i ↦ ‖⟪Z i, x⟫_ℂ‖ ^ 2) := (hZ.2.2 x).1
  have hs0 : Summable (fun i ↦ ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hs0r
  have hs1 := (hXY.2.2 x).1
  have hs2 := (hZY.2.2 x).1
  have hs3 := (hXZ.2.2 x).1
  have hsplit : (fun i ↦ ⟪(Z + X) i, x⟫_ℂ * ⟪x, (Y + Z) i⟫_ℂ) =
      fun i ↦ ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ + ⟪Z i, x⟫_ℂ * ⟪x, Y i⟫_ℂ +
        ⟪X i, x⟫_ℂ * ⟪x, Z i⟫_ℂ + ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext i
    have hzz : ⟪Z i, x⟫_ℂ * ⟪x, Z i⟫_ℂ = ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (Z i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Pi.add_apply, inner_add_left, inner_add_right]
    calc (⟪Z i, x⟫_ℂ + ⟪X i, x⟫_ℂ) * (⟪x, Y i⟫_ℂ + ⟪x, Z i⟫_ℂ)
        = ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ + ⟪Z i, x⟫_ℂ * ⟪x, Y i⟫_ℂ +
            ⟪X i, x⟫_ℂ * ⟪x, Z i⟫_ℂ + ⟪Z i, x⟫_ℂ * ⟪x, Z i⟫_ℂ := by ring
      _ = ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ + ⟪Z i, x⟫_ℂ * ⟪x, Y i⟫_ℂ +
            ⟪X i, x⟫_ℂ * ⟪x, Z i⟫_ℂ + ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
  have hsum : Summable (fun i ↦ ⟪(Z + X) i, x⟫_ℂ * ⟪x, (Y + Z) i⟫_ℂ) := by
    rw [hsplit]
    exact ((hs1.add hs2).add hs3).add hs0
  have htsum : ∑' i, ⟪(Z + X) i, x⟫_ℂ * ⟪x, (Y + Z) i⟫_ℂ =
      (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) + (∑' i, ⟪Z i, x⟫_ℂ * ⟪x, Y i⟫_ℂ) +
        (∑' i, ⟪X i, x⟫_ℂ * ⟪x, Z i⟫_ℂ) + ∑' i, ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsplit, ((hs1.add hs2).add hs3).tsum_add hs0, (hs1.add hs2).tsum_add hs3,
      hs1.tsum_add hs2]
  have hZ_eq : (∑' i, ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      ((∑' i, ‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.map_tsum hs0r).symm
  have hZ_lo : ((A₀ * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ∑' i, ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZ_eq]
    exact_mod_cast (hZ.2.2 x).2.1
  have hZ_hi : (∑' i, ((‖⟪Z i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ≤ ((B₀ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZ_eq]
    exact_mod_cast (hZ.2.2 x).2.2
  refine ⟨hsum, ?_, ?_⟩
  · rw [htsum]
    have hadd := add_le_add
      (add_le_add (add_le_add (hXY.2.2 x).2.1 (hZY.2.2 x).2.1) (hXZ.2.2 x).2.1) hZ_lo
    refine le_trans ?_ hadd
    push_cast
    exact le_of_eq (by ring)
  · rw [htsum]
    have hadd := add_le_add
      (add_le_add (add_le_add (hXY.2.2 x).2.2 (hZY.2.2 x).2.2) (hXZ.2.2 x).2.2) hZ_hi
    refine le_trans hadd ?_
    push_cast
    exact le_of_eq (by ring)

/-- If `Z` is a `K`-frame and `(X, Y)`, `(Z, Y)`, `(X, Z)` are `K`-biframes for `H`, then
`(Z + X, Y + Z)` is a `K`-biframe for `H`. -/
theorem isKBiframe_add_of_isKFrame {K : H →L[ℂ] H} {X Y Z : ι → H}
    (hZ : IsKFrame K Z) (hXY : IsKBiframe K X Y)
    (hZY : IsKBiframe K Z Y) (hXZ : IsKBiframe K X Z) :
    IsKBiframe K (Z + X) (Y + Z) := by
  obtain ⟨A₀, B₀, hZ0⟩ := isKFrame_iff.mp hZ
  obtain ⟨A₁, B₁, hXY0⟩ := isKBiframe_iff.mp hXY
  obtain ⟨A₂, B₂, hZY0⟩ := isKBiframe_iff.mp hZY
  obtain ⟨A₃, B₃, hXZ0⟩ := isKBiframe_iff.mp hXZ
  exact (isKBiframeWith_add hZ0 hXY0 hZY0 hXZ0).isKBiframe

end SymmetryAndPerturbation

section OperatorLinearCombAndComp

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `(X, Y)` is both a `K₁`-biframe and a `K₂`-biframe, then `(X, Y)` is an
`(α₁ • K₁ + α₂ • K₂)`-biframe for arbitrary scalars `α₁, α₂ : ℂ`. -/
theorem isKBiframe_smul_add_smul {K₁ K₂ : H →L[ℂ] H} {X Y : ι → H}
    (h1 : IsKBiframe K₁ X Y) (h2 : IsKBiframe K₂ X Y) (α₁ α₂ : ℂ) :
    IsKBiframe (α₁ • K₁ + α₂ • K₂) X Y := by
  obtain ⟨A₁, B₁, hA₁, hAB₁, h1x⟩ := isKBiframe_iff.mp h1
  obtain ⟨A₂, B₂, hA₂, _, h2x⟩ := isKBiframe_iff.mp h2
  let C : ℝ := 2 * (‖α₁‖ ^ 2 / A₁ + ‖α₂‖ ^ 2 / A₂) + 1
  have hC1 : 1 ≤ C := by
    have : 0 ≤ 2 * (‖α₁‖ ^ 2 / A₁ + ‖α₂‖ ^ 2 / A₂) := by positivity
    linarith
  have hCpos : 0 < C := by linarith
  let A : ℝ := min B₁ C⁻¹
  have hB₁pos : 0 < B₁ := hA₁.trans_le hAB₁
  have hApos : 0 < A := lt_min hB₁pos (inv_pos.mpr hCpos)
  refine isKBiframe_iff.mpr ⟨A, B₁, isKBiframeWith_iff.mpr ⟨hApos, min_le_left _ _, fun x ↦ ?_⟩⟩
  refine ⟨(h1x x).1, ?_, (h1x x).2.2⟩
  set S : ℂ := ∑' i, ⟪X i, x⟫_ℂ * ⟪x, Y i⟫_ℂ
  have h1nn : (0 : ℂ) ≤ ((A₁ * ‖K₁.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_nonneg hA₁.le (sq_nonneg _)
  have hS0 : (0 : ℂ) ≤ S := h1nn.trans (h1x x).2.1
  have hSim : S.im = 0 := (Complex.le_def.mp hS0).2.symm
  have hSre : (S.re : ℂ) = S := Complex.ext rfl (by rw [Complex.ofReal_im, hSim])
  have hle1 : A₁ * ‖K₁.adjoint x‖ ^ 2 ≤ S.re := by
    have := (Complex.le_def.mp (h1x x).2.1).1
    simpa only [Complex.ofReal_re] using this
  have hle2 : A₂ * ‖K₂.adjoint x‖ ^ 2 ≤ S.re := by
    have := (Complex.le_def.mp (h2x x).2.1).1
    simpa only [Complex.ofReal_re] using this
  have hnorm_adj : ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ≤
      ‖α₁‖ * ‖K₁.adjoint x‖ + ‖α₂‖ * ‖K₂.adjoint x‖ := by
    rw [map_add ContinuousLinearMap.adjoint, map_smulₛₗ ContinuousLinearMap.adjoint,
      map_smulₛₗ ContinuousLinearMap.adjoint, add_apply, smul_apply, smul_apply]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_conj]
    exact le_rfl
  have hsq : ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤
      2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
    have h2 : (‖α₁‖ * ‖K₁.adjoint x‖ + ‖α₂‖ * ‖K₂.adjoint x‖) ^ 2 ≤
        2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) := by
      have hd : 0 ≤ (‖α₁‖ * ‖K₁.adjoint x‖ - ‖α₂‖ * ‖K₂.adjoint x‖) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans h2
  have hk1 : ‖K₁.adjoint x‖ ^ 2 ≤ S.re / A₁ := (le_div_iff₀' hA₁).mpr hle1
  have hk2 : ‖K₂.adjoint x‖ ^ 2 ≤ S.re / A₂ := (le_div_iff₀' hA₂).mpr hle2
  have hcomb : ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤ C * S.re := by
    have hSnn : 0 ≤ S.re := (Complex.le_def.mp hS0).1
    have hlin : 2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint x‖ ^ 2) ≤
        2 * (‖α₁‖ ^ 2 * (S.re / A₁) + ‖α₂‖ ^ 2 * (S.re / A₂)) := by
      gcongr
    have hCeq : 2 * (‖α₁‖ ^ 2 * (S.re / A₁) + ‖α₂‖ ^ 2 * (S.re / A₂)) ≤ C * S.re := by
      have : 2 * (‖α₁‖ ^ 2 * (S.re / A₁) + ‖α₂‖ ^ 2 * (S.re / A₂)) =
          (2 * (‖α₁‖ ^ 2 / A₁ + ‖α₂‖ ^ 2 / A₂)) * S.re := by ring
      rw [this]
      have hleC : 2 * (‖α₁‖ ^ 2 / A₁ + ‖α₂‖ ^ 2 / A₂) ≤ C := by dsimp [C]; linarith
      exact mul_le_mul_of_nonneg_right hleC hSnn
    exact hsq.trans (hlin.trans hCeq)
  have hreal : A * ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 ≤ S.re := by
    calc A * ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2
        ≤ C⁻¹ * ‖(α₁ • K₁ + α₂ • K₂).adjoint x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ C⁻¹ * (C * S.re) := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hCpos.le)
      _ = S.re := by rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  rw [← hSre]
  exact_mod_cast hreal

/-- If `(X, Y)` is a `K`-biframe, then `(X, Y)` is an `(α • K)`-biframe for any `α : ℂ`. -/
theorem isKBiframe_smul {K : H →L[ℂ] H} {X Y : ι → H} (h : IsKBiframe K X Y) (α : ℂ) :
    IsKBiframe (α • K) X Y := by
  simpa only [zero_smul, add_zero] using isKBiframe_smul_add_smul h h α 0

/-- If `(X, Y)` is a `K₁`-biframe, then `(X, Y)` is a `(K₁ ∘L K₂)`-biframe for any `K₂`. -/
theorem isKBiframe_comp_right {K₁ : H →L[ℂ] H} {X Y : ι → H}
    (h1 : IsKBiframe K₁ X Y) (K₂ : H →L[ℂ] H) :
    IsKBiframe (K₁ ∘L K₂) X Y := by
  obtain ⟨A₁, B₁, hA₁, hAB₁, h1x⟩ := isKBiframe_iff.mp h1
  let D : ℝ := ‖K₂‖ ^ 2 + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [sq_nonneg ‖K₂‖]
  have hDpos : 0 < D := by linarith
  let A : ℝ := A₁ / D
  have hApos : 0 < A := div_pos hA₁ hDpos
  have hAB : A ≤ B₁ := (div_le_self hA₁.le hD1).trans hAB₁
  refine isKBiframe_iff.mpr ⟨A, B₁, isKBiframeWith_iff.mpr ⟨hApos, hAB, fun x ↦ ?_⟩⟩
  refine ⟨(h1x x).1, ?_, (h1x x).2.2⟩
  have hnorm : ‖(K₁ ∘L K₂).adjoint x‖ ≤ ‖K₂‖ * ‖K₁.adjoint x‖ := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    simpa only [LinearIsometryEquiv.norm_map] using K₂.adjoint.le_opNorm (K₁.adjoint x)
  have hsq : ‖(K₁ ∘L K₂).adjoint x‖ ^ 2 ≤ D * ‖K₁.adjoint x‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow] at hpow
    have hmul : ‖K₂‖ ^ 2 * ‖K₁.adjoint x‖ ^ 2 ≤ D * ‖K₁.adjoint x‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp [D]; linarith
    exact hpow.trans hmul
  have hreal : ((A * ‖(K₁ ∘L K₂).adjoint x‖ ^ 2 : ℝ) : ℂ) ≤
      ((A₁ * ‖K₁.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast show A * ‖(K₁ ∘L K₂).adjoint x‖ ^ 2 ≤ A₁ * ‖K₁.adjoint x‖ ^ 2 by
      calc A * ‖(K₁ ∘L K₂).adjoint x‖ ^ 2
          ≤ A * (D * ‖K₁.adjoint x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hApos.le
        _ = A₁ * ‖K₁.adjoint x‖ ^ 2 := by
            dsimp [A]
            rw [← mul_assoc, div_mul_cancel₀ _ hDpos.ne']
  exact hreal.trans (h1x x).2.1

/-- If `(X, Y)` is both a `K₁`-biframe and a `K₂`-biframe, then `(X, Y)` is an
`(α₁ • K₁ + α₂ • K₂)`-biframe and a `(K₁ ∘L K₂)`-biframe. -/
theorem isKBiframe_linearComb_and_comp {K₁ K₂ : H →L[ℂ] H} {X Y : ι → H}
    (h1 : IsKBiframe K₁ X Y) (h2 : IsKBiframe K₂ X Y) (α₁ α₂ : ℂ) :
    IsKBiframe (α₁ • K₁ + α₂ • K₂) X Y ∧ IsKBiframe (K₁ ∘L K₂) X Y :=
  ⟨isKBiframe_smul_add_smul h1 h2 α₁ α₂, isKBiframe_comp_right h1 K₂⟩

/-- For any nonempty finite index set `s`, if `(X, Y)` is a `K j`-biframe for each `j ∈ s`, then
`(X, Y)` is a `(∑ j ∈ s, α j • K j)`-biframe. -/
theorem isKBiframe_finset_sum {ι' : Type*} (s : Finset ι') (hs : s.Nonempty)
    (K : ι' → (H →L[ℂ] H)) (α : ι' → ℂ) {X Y : ι → H}
    (hK : ∀ j ∈ s, IsKBiframe (K j) X Y) :
    IsKBiframe (∑ j ∈ s, α j • K j) X Y := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.sum_singleton]
    exact isKBiframe_smul (hK a (Finset.mem_singleton_self a)) (α a)
  | cons a s' ha hs' ih =>
    rw [Finset.sum_cons]
    have haK : IsKBiframe (K a) X Y := hK a (Finset.mem_cons_self a s')
    have hsK : IsKBiframe (∑ j ∈ s', α j • K j) X Y :=
      ih fun j hj ↦ hK j (Finset.mem_cons_of_mem hj)
    have hsmul : IsKBiframe ((1 : ℂ) • (α a • K a) + (1 : ℂ) • (∑ j ∈ s', α j • K j)) X Y :=
      isKBiframe_smul_add_smul (isKBiframe_smul haK (α a)) hsK 1 1
    simpa only [one_smul] using hsmul

/-- For `2 ≤ n`, if `(X, Y)` is a `K j`-biframe for every `j : Fin n`, then `(X, Y)` is both a
`(∑ j, α j • K j)`-biframe and a `((List.ofFn K).prod)`-biframe. -/
theorem isKBiframe_sum_and_listProd {n : ℕ} (hn : 2 ≤ n)
    (K : Fin n → (H →L[ℂ] H)) (α : Fin n → ℂ) {X Y : ι → H}
    (hK : ∀ j : Fin n, IsKBiframe (K j) X Y) :
    IsKBiframe (∑ j : Fin n, α j • K j) X Y ∧ IsKBiframe ((List.ofFn K).prod) X Y := by
  have hn0 : 0 < n := by omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  refine ⟨isKBiframe_finset_sum Finset.univ hne K α fun j _ ↦ hK j, ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  subst hm
  rw [List.ofFn_succ, List.prod_cons, ContinuousLinearMap.mul_def]
  exact isKBiframe_comp_right (hK 0) (List.ofFn (fun i ↦ K i.succ)).prod

end OperatorLinearCombAndComp

section OrdinaryBiframeToKBiframe

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every ordinary biframe is a `K`-biframe for every bounded operator `K` satisfying `1 ≤ ‖K‖`. -/
theorem isKBiframe_of_isBiframe_of_one_le_norm {K : H →L[ℂ] H} {X Y : ι → H}
    (hK : 1 ≤ ‖K‖) (hXY : IsBiframe X Y) : IsKBiframe K X Y := by
  obtain ⟨A, B, hA, hAB, hbound⟩ := isKBiframe_iff.mp hXY.isKBiframe_one
  have hKpos : 0 < ‖K‖ := lt_of_lt_of_le zero_lt_one hK
  have hKsq1 : 1 ≤ ‖K‖ ^ 2 := one_le_pow₀ hK
  have hKsq_pos : 0 < ‖K‖ ^ 2 := sq_pos_of_pos hKpos
  let A' : ℝ := A / ‖K‖ ^ 2
  have hA'pos : 0 < A' := div_pos hA hKsq_pos
  have hA'le : A' ≤ B := (div_le_self hA.le hKsq1).trans hAB
  refine isKBiframe_iff.mpr ⟨A', B, isKBiframeWith_iff.mpr ⟨hA'pos, hA'le, fun x ↦ ?_⟩⟩
  refine ⟨(hbound x).1, ?_, (hbound x).2.2⟩
  have hnorm : ‖K.adjoint x‖ ≤ ‖K‖ * ‖x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using K.adjoint.le_opNorm x
  have hsq : ‖K.adjoint x‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hreal : ((A' * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ((A * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast show A' * ‖K.adjoint x‖ ^ 2 ≤ A * ‖x‖ ^ 2 by
      calc A' * ‖K.adjoint x‖ ^ 2
          ≤ A' * (‖K‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hA'pos.le
        _ = A * ‖x‖ ^ 2 := by
            dsimp [A']
            rw [← mul_assoc, div_mul_cancel₀ _ hKsq_pos.ne']
  have h1x := (hbound x).2.1
  simp only [ContinuousLinearMap.adjoint_one, one_apply_eq_self] at h1x
  exact hreal.trans h1x

/-- Unconditionally, every ordinary biframe is a `K`-biframe for every `K : H →L[ℂ] H`. -/
theorem IsBiframe.isKBiframe {X Y : ι → H} (hXY : IsBiframe X Y) (K : H →L[ℂ] H) :
    IsKBiframe K X Y := by
  have hcomp : (1 : H →L[ℂ] H) ∘L K = K := by ext x; simp
  rw [← hcomp]
  exact isKBiframe_comp_right hXY.isKBiframe_one K

end OrdinaryBiframeToKBiframe

section LoewnerAndDouglasCharacterization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_ofReal_smul_self_comp_adjoint (A : ℝ) (K : H →L[ℂ] H) :
    IsSelfAdjoint ((A : ℂ) • (K ∘L K.adjoint)) := by
  have hK : IsSelfAdjoint (K ∘L K.adjoint) := (isPositive_self_comp_adjoint K).isSelfAdjoint
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hK.star_eq]

private lemma inner_ofReal_smul_self_comp_adjoint (A : ℝ) (K : H →L[ℂ] H) (x : H) :
    ⟪((A : ℂ) • (K ∘L K.adjoint)) x, x⟫_ℂ = ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right K (K.adjoint x) x, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Under any upper biframe bound on `(X, Y)`, `(X, Y)` is a `K`-biframe if and only if
`((A : ℂ) • (K ∘L K.adjoint)) ≤ biframeCLM X Y` for some `A > 0`. -/
theorem isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper {K : H →L[ℂ] H} {X Y : ι → H}
    (hupper : ∃ B : ℝ, IsUpperBiframeWith X Y B) :
    IsKBiframe K X Y ↔
      ∃ A : ℝ, 0 < A ∧ ((A : ℂ) • (K ∘L K.adjoint)) ≤ biframeCLM X Y := by
  constructor
  · rintro ⟨A, B, hAB⟩
    have hAB' : IsKBiframeWith K X Y A B := isKBiframeWith_iff.mpr hAB
    have hub := hAB'.isUpperBiframeWith
    refine ⟨A, hAB'.1, ?_⟩
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨(isSelfAdjoint_biframeCLM X Y).sub (isSelfAdjoint_ofReal_smul_self_comp_adjoint A K),
      fun x ↦ ?_⟩
    rw [sub_apply, inner_sub_left, inner_biframeCLM_left hub x,
      inner_ofReal_smul_self_comp_adjoint, sub_nonneg]
    exact (hAB'.2.2 x).2.1
  · rintro ⟨A, hApos, hle⟩
    obtain ⟨B, hB⟩ := hupper
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff'] at hle
    refine isKBiframe_iff.mpr ⟨A, max A B, isKBiframeWith_iff.mpr ⟨hApos, le_max_left _ _,
      fun x ↦ ⟨(hB.2 x).1, ?_, ?_⟩⟩⟩
    · have hx := hle.2 x
      rw [sub_apply, inner_sub_left, inner_biframeCLM_left hB x,
        inner_ofReal_smul_self_comp_adjoint, sub_nonneg] at hx
      exact hx
    · refine (hB.2 x).2.2.trans ?_
      exact_mod_cast mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)

/-- A biframe `(X, Y)` is a `K`-biframe if and only if there exists `A > 0` such that
`((A : ℂ) • (K ∘L K.adjoint)) ≤ biframeCLM X Y` in the Loewner order. -/
theorem isKBiframe_iff_exists_smul_comp_adjoint_le_biframeCLM {K : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsBiframe X Y) :
    IsKBiframe K X Y ↔
      ∃ A : ℝ, 0 < A ∧ ((A : ℂ) • (K ∘L K.adjoint)) ≤ biframeCLM X Y :=
  isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper hXY.isKBiframe_one.exists_isUpperBiframeWith

/-- The positive square root `CFC.sqrt (biframeCLM X Y)` is unconditionally self-adjoint. -/
theorem adjoint_cfcSqrt_biframeCLM (X Y : ι → H) :
    (CFC.sqrt (biframeCLM X Y)).adjoint = CFC.sqrt (biframeCLM X Y) :=
  ContinuousLinearMap.adjoint_cfcSqrt (biframeCLM X Y)

/-- Under any upper biframe bound on `(X, Y)`, `(X, Y)` is a `K`-biframe if and only if `K`
factors through `CFC.sqrt (biframeCLM X Y)` as `K = CFC.sqrt (biframeCLM X Y) ∘L U`. -/
theorem isKBiframe_iff_exists_eq_cfcSqrt_comp_of_upper {K : H →L[ℂ] H} {X Y : ι → H}
    (hupper : ∃ B : ℝ, IsUpperBiframeWith X Y B) :
    IsKBiframe K X Y ↔
      ∃ U : H →L[ℂ] H, K = CFC.sqrt (biframeCLM X Y) ∘L U := by
  rw [isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper hupper]
  have hsqrt : CFC.sqrt (biframeCLM X Y) ∘L (CFC.sqrt (biframeCLM X Y)).adjoint =
      biframeCLM X Y := by
    rw [adjoint_cfcSqrt_biframeCLM,
      ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (biframeCLM_nonneg X Y)]
  have hdouglas := (douglas_three_way_tfae K (CFC.sqrt (biframeCLM X Y))).out 2 3
  rw [hsqrt] at hdouglas
  rw [← hdouglas]
  constructor
  · rintro ⟨A, hApos, hle⟩
    refine ⟨Real.sqrt A⁻¹, Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (inv_nonneg.mpr hApos.le)]
    have hinv_nn : (0 : ℂ) ≤ ((A⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_nonneg.mpr hApos.le
    have hsmul : ((A⁻¹ : ℝ) : ℂ) • ((A : ℂ) • (K ∘L K.adjoint)) ≤
        ((A⁻¹ : ℝ) : ℂ) • biframeCLM X Y :=
      smul_le_smul_of_nonneg_left hle hinv_nn
    have hid : ((A⁻¹ : ℝ) : ℂ) • ((A : ℂ) • (K ∘L K.adjoint)) = K ∘L K.adjoint := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hApos.ne', Complex.ofReal_one,
        one_smul]
    rwa [hid] at hsmul
  · rintro ⟨c, _, hle⟩
    have hcpos : 0 < c ^ 2 + 1 := by positivity
    refine ⟨(c ^ 2 + 1)⁻¹, inv_pos.mpr hcpos, ?_⟩
    have hS0 : 0 ≤ biframeCLM X Y := biframeCLM_nonneg X Y
    have hmono : ((c ^ 2 : ℝ) : ℂ) • biframeCLM X Y ≤
        ((c ^ 2 + 1 : ℝ) : ℂ) • biframeCLM X Y := by
      refine smul_le_smul_of_nonneg_right ?_ hS0
      exact_mod_cast show c ^ 2 ≤ c ^ 2 + 1 by linarith
    have hcinv_nn : (0 : ℂ) ≤ (((c ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr hcpos.le
    have hsmul := smul_le_smul_of_nonneg_left (hle.trans hmono) hcinv_nn
    have hid : (((c ^ 2 + 1)⁻¹ : ℝ) : ℂ) • (((c ^ 2 + 1 : ℝ) : ℂ) • biframeCLM X Y) =
        biframeCLM X Y := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one,
        one_smul]
    rwa [hid] at hsmul

/-- A biframe `(X, Y)` is a `K`-biframe if and only if `K = CFC.sqrt (biframeCLM X Y) ∘L U` for
some bounded operator `U : H →L[ℂ] H`. -/
theorem isKBiframe_iff_exists_eq_cfcSqrt_biframeCLM_comp {K : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsBiframe X Y) :
    IsKBiframe K X Y ↔
      ∃ U : H →L[ℂ] H, K = CFC.sqrt (biframeCLM X Y) ∘L U :=
  isKBiframe_iff_exists_eq_cfcSqrt_comp_of_upper hXY.isKBiframe_one.exists_isUpperBiframeWith

end LoewnerAndDouglasCharacterization

section Example313

/-- Underlying sequence of the unilateral right shift `e i ↦ e (i + 1)` on `ℓ²(ℕ, ℂ)`. -/
def rightShiftSeq (x : ℓ²(ℕ, ℂ)) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

/-- Membership in `ℓ²(ℕ, ℂ)` for the right-shifted sequence `rightShiftSeq x`. -/
lemma memℓp_two_rightShift (x : ℓ²(ℕ, ℂ)) : Memℓp (rightShiftSeq x) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hs : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp x).summable h2
  rw [← summable_nat_add_iff 1]
  simpa only [rightShiftSeq] using hs

private lemma norm_rightShift_sq_eq (x : ℓ²(ℕ, ℂ)) :
    ∑' n : ℕ, ‖rightShiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun n : ℕ ↦ ‖rightShiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_two_rightShift x).summable h2
  rw [hs.tsum_eq_zero_add]
  have h0 : ‖rightShiftSeq x 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by simp [rightShiftSeq]
  rw [h0, zero_add]
  simp only [rightShiftSeq]
  exact (lp.norm_rpow_eq_tsum h2 x).symm

/-- Unilateral right shift `e i ↦ e (i + 1)` on `ℓ²(ℕ, ℂ)`. -/
def rightShiftL2 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨rightShiftSeq x, memℓp_two_rightShift x⟩
      map_add' := fun x y ↦ by
        ext n
        change rightShiftSeq (x + y) n = rightShiftSeq x n + rightShiftSeq y n
        cases n with
        | zero => simp [rightShiftSeq]
        | succ m => rfl
      map_smul' := fun c x ↦ by
        ext n
        cases n with
        | zero => simp [rightShiftSeq, lp.coeFn_smul]
        | succ m => simp [rightShiftSeq, lp.coeFn_smul] }
    1
    (fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hnorm : ‖(⟨rightShiftSeq x, memℓp_two_rightShift x⟩ : ℓ²(ℕ, ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa only [hp, Real.rpow_two] using
          (lp.norm_rpow_eq_tsum h2
            (⟨rightShiftSeq x, memℓp_two_rightShift x⟩ : ℓ²(ℕ, ℂ))).trans
            (norm_rightShift_sq_eq x)
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm).le)

@[simp]
theorem rightShiftL2_apply_zero (x : ℓ²(ℕ, ℂ)) : rightShiftL2 x 0 = 0 := rfl

@[simp]
theorem rightShiftL2_apply_succ (x : ℓ²(ℕ, ℂ)) (n : ℕ) :
    rightShiftL2 x (n + 1) = x n := rfl

/-- Underlying sequence of the unilateral left shift `e 0 ↦ 0`, `e (i + 1) ↦ e i` on
`ℓ²(ℕ, ℂ)`. -/
def leftShiftSeq (x : ℓ²(ℕ, ℂ)) (n : ℕ) : ℂ := x (n + 1)

/-- Membership in `ℓ²(ℕ, ℂ)` for the left-shifted sequence `leftShiftSeq x`. -/
lemma memℓp_two_leftShift (x : ℓ²(ℕ, ℂ)) : Memℓp (leftShiftSeq x) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  exact memℓp_gen ((summable_nat_add_iff 1).mpr ((lp.memℓp x).summable h2))

/-- Unilateral left shift `e 0 ↦ 0`, `e (i + 1) ↦ e i` on `ℓ²(ℕ, ℂ)`. -/
def leftShiftL2 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨leftShiftSeq x, memℓp_two_leftShift x⟩
      map_add' := fun x y ↦ by
        ext n
        rfl
      map_smul' := fun c x ↦ by
        ext n
        simp [leftShiftSeq, lp.coeFn_smul] }
    1
    (fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp x).summable h2
      have hsum : ‖(⟨leftShiftSeq x, memℓp_two_leftShift x⟩ : ℓ²(ℕ, ℂ))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        calc ‖(⟨leftShiftSeq x, memℓp_two_leftShift x⟩ : ℓ²(ℕ, ℂ))‖ ^ 2
            = ∑' n : ℕ, ‖leftShiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal := by
              simpa only [hp, Real.rpow_two] using
                lp.norm_rpow_eq_tsum h2 (⟨leftShiftSeq x, memℓp_two_leftShift x⟩ : ℓ²(ℕ, ℂ))
          _ ≤ ‖x 0‖ ^ (2 : ℝ≥0∞).toReal + ∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal :=
              le_add_of_nonneg_left (by positivity)
          _ = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal := hs.tsum_eq_zero_add.symm
          _ = ‖x‖ ^ 2 := by
              simpa only [hp, Real.rpow_two] using (lp.norm_rpow_eq_tsum h2 x).symm
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsum)

@[simp]
theorem leftShiftL2_apply (x : ℓ²(ℕ, ℂ)) (n : ℕ) : leftShiftL2 x n = x (n + 1) := rfl

/-- The left shift `leftShiftL2` is the Hilbert-space adjoint of `rightShiftL2`. -/
theorem leftShiftL2_eq_adjoint_rightShiftL2 : leftShiftL2 = rightShiftL2.adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff leftShiftL2 rightShiftL2).mpr fun x y ↦ ?_
  simp only [lp.inner_eq_tsum]
  have hs : Summable (fun n ↦ ⟪x n, rightShiftL2 y n⟫_ℂ) := lp.summable_inner x (rightShiftL2 y)
  rw [hs.tsum_eq_zero_add, rightShiftL2_apply_zero, inner_zero_right, zero_add]
  simp only [leftShiftL2_apply, rightShiftL2_apply_succ]

/-- Action of `rightShiftL2` on standard basis vectors `lp.single 2 i 1`. -/
@[simp]
theorem rightShiftL2_single (i : ℕ) :
    rightShiftL2 (lp.single 2 i (1 : ℂ)) = lp.single 2 (i + 1) (1 : ℂ) := by
  ext n
  cases n with
  | zero => simp [lp.single_apply]
  | succ m =>
    simp only [rightShiftL2_apply_succ, lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

/-- Action of `leftShiftL2` on `lp.single 2 0 1` and `lp.single 2 (i + 1) 1`. -/
@[simp]
theorem leftShiftL2_single_zero :
    leftShiftL2 (lp.single 2 0 (1 : ℂ)) = 0 := by
  ext n
  simp [lp.single_apply]

@[simp]
theorem leftShiftL2_single_succ (i : ℕ) :
    leftShiftL2 (lp.single 2 (i + 1) (1 : ℂ)) = lp.single 2 i (1 : ℂ) := by
  ext n
  simp only [leftShiftL2_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Left family `i ↦ (1 / 2) • rightShiftL2 (e_i)` on `ℓ²(ℕ, ℂ)`. -/
def shiftBiframeLeft (i : ℕ) : ℓ²(ℕ, ℂ) :=
  (1 / 2 : ℂ) • rightShiftL2 (lp.single 2 i (1 : ℂ))

/-- Right family `i ↦ 2 • rightShiftL2 (e_i)` on `ℓ²(ℕ, ℂ)`. -/
def shiftBiframeRight (i : ℕ) : ℓ²(ℕ, ℂ) :=
  (2 : ℂ) • rightShiftL2 (lp.single 2 i (1 : ℂ))

@[simp]
theorem shiftBiframeLeft_apply (i : ℕ) :
    shiftBiframeLeft i = (1 / 2 : ℂ) • rightShiftL2 (lp.single 2 i (1 : ℂ)) := rfl

@[simp]
theorem shiftBiframeRight_apply (i : ℕ) :
    shiftBiframeRight i = (2 : ℂ) • rightShiftL2 (lp.single 2 i (1 : ℂ)) := rfl

/-- The pair `(shiftBiframeLeft, shiftBiframeRight)` is a Parseval `rightShiftL2`-biframe on
`ℓ²(ℕ, ℂ)`. -/
theorem isParsevalKBiframe_shiftBiframe :
    IsParsevalKBiframe rightShiftL2 shiftBiframeLeft shiftBiframeRight := by
  rw [isParsevalKBiframe_iff, isTightKBiframe_iff]
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  let e : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
  have he (i : ℕ) : lp.single 2 i (1 : ℂ) = e i := e.repr_symm_single i
  have hterm : (fun i ↦ ⟪shiftBiframeLeft i, x⟫_ℂ * ⟪x, shiftBiframeRight i⟫_ℂ) =
      fun i ↦ ⟪rightShiftL2.adjoint x, e i⟫_ℂ * ⟪e i, rightShiftL2.adjoint x⟫_ℂ := by
    ext i
    simp only [shiftBiframeLeft_apply, shiftBiframeRight_apply, inner_smul_left,
      inner_smul_right, he]
    have hconj : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, conj_ofNat]
    have h1 : ⟪rightShiftL2 (e i), x⟫_ℂ = ⟪e i, rightShiftL2.adjoint x⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right rightShiftL2 (e i) x).symm
    have h2 : ⟪x, rightShiftL2 (e i)⟫_ℂ = ⟪rightShiftL2.adjoint x, e i⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left rightShiftL2 (e i) x).symm
    rw [hconj, h1, h2]
    ring
  have hs := e.hasSum_inner_mul_inner (rightShiftL2.adjoint x) (rightShiftL2.adjoint x)
  rw [hterm]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, one_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The pair `(shiftBiframeLeft, shiftBiframeRight)` is a `rightShiftL2`-biframe on `ℓ²(ℕ, ℂ)`. -/
theorem isKBiframe_shiftBiframe :
    IsKBiframe rightShiftL2 shiftBiframeLeft shiftBiframeRight :=
  isParsevalKBiframe_shiftBiframe.isKBiframe

/-- The basis vector `e_0` lies in the range of `leftShiftL2`. -/
theorem single_zero_mem_range_leftShiftL2 :
    lp.single 2 0 (1 : ℂ) ∈ leftShiftL2.range :=
  ⟨lp.single 2 1 (1 : ℂ), leftShiftL2_single_succ 0⟩

/-- The basis vector `e_0` does not lie in the range of `rightShiftL2`. -/
theorem single_zero_notMem_range_rightShiftL2 :
    lp.single 2 0 (1 : ℂ) ∉ rightShiftL2.range := by
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun f : ℓ²(ℕ, ℂ) ↦ f 0) hx
  simp only [lp.single_apply_self] at h0
  exact zero_ne_one h0

/-- The range of `leftShiftL2` is not contained in the range of `rightShiftL2`. -/
theorem not_range_leftShiftL2_le_rightShiftL2 :
    ¬ leftShiftL2.range ≤ rightShiftL2.range :=
  fun hle ↦ single_zero_notMem_range_rightShiftL2 (hle single_zero_mem_range_leftShiftL2)

/-- The `rightShiftL2`-biframe `(shiftBiframeLeft, shiftBiframeRight)` is not a
`leftShiftL2`-biframe on `ℓ²(ℕ, ℂ)`. -/
theorem not_isKBiframe_leftShiftL2_shiftBiframe :
    ¬ IsKBiframe leftShiftL2 shiftBiframeLeft shiftBiframeRight := by
  intro hT
  obtain ⟨A, B, hAB⟩ := isKBiframe_iff.mp hT
  have hAB' : IsKBiframeWith leftShiftL2 shiftBiframeLeft shiftBiframeRight A B :=
    isKBiframeWith_iff.mpr hAB
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have hparseval := (isTightKBiframe_iff.mp
    (isParsevalKBiframe_iff.mp isParsevalKBiframe_shiftBiframe)).2 e0
  have hsum0 : (∑' i, ⟪shiftBiframeLeft i, e0⟫_ℂ * ⟪e0, shiftBiframeRight i⟫_ℂ) = 0 := by
    rw [hparseval.2, ← leftShiftL2_eq_adjoint_rightShiftL2, leftShiftL2_single_zero, norm_zero]
    simp
  have hadj : leftShiftL2.adjoint e0 = lp.single 2 1 (1 : ℂ) := by
    rw [leftShiftL2_eq_adjoint_rightShiftL2, ContinuousLinearMap.adjoint_adjoint,
      rightShiftL2_single]
  have hnorm1 : ‖leftShiftL2.adjoint e0‖ = 1 := by
    rw [hadj]
    simp [lp.norm_single]
  have hle := ((isKBiframeWith_iff.mp hAB').2.2 e0).2.1
  rw [hsum0, hnorm1, one_pow, mul_one] at hle
  have hreal : A ≤ 0 := by exact_mod_cast hle
  linarith [hAB'.1]

end Example313

section RangeInclusion

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `(X, Y)` is a `K`-biframe and `T.range ≤ K.range`, then `(X, Y)` is a `T`-biframe. -/
theorem isKBiframe_of_range_le {K T : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsKBiframe K X Y) (hTK : T.range ≤ K.range) : IsKBiframe T X Y := by
  obtain ⟨A, B, hA, hAB, hbound⟩ := isKBiframe_iff.mp hXY
  have hloew := (douglas_three_way_tfae T K).out 1 2 |>.mp hTK
  obtain ⟨c, _, hTT⟩ := hloew
  let D : ℝ := c ^ 2 + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [sq_nonneg c]
  have hDpos : 0 < D := by linarith
  let A' : ℝ := A / D
  have hA'pos : 0 < A' := div_pos hA hDpos
  have hA'B : A' ≤ B := (div_le_self hA.le hD1).trans hAB
  refine isKBiframe_iff.mpr ⟨A', B, isKBiframeWith_iff.mpr ⟨hA'pos, hA'B, fun x ↦ ?_⟩⟩
  refine ⟨(hbound x).1, ?_, (hbound x).2.2⟩
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff'] at hTT
  have hnorm_le : ‖T.adjoint x‖ ^ 2 ≤ c ^ 2 * ‖K.adjoint x‖ ^ 2 := by
    have hsub : 0 ≤ ((c ^ 2 * ‖K.adjoint x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
      convert hTT.2 x using 1
      rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_right K (K.adjoint x) x,
        ← ContinuousLinearMap.adjoint_inner_right T (T.adjoint x) x,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hreal : 0 ≤ c ^ 2 * ‖K.adjoint x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 := by
      exact_mod_cast hsub
    linarith
  have hD_le : ‖T.adjoint x‖ ^ 2 ≤ D * ‖K.adjoint x‖ ^ 2 := by
    refine hnorm_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    dsimp [D]; linarith
  have hreal : ((A' * ‖T.adjoint x‖ ^ 2 : ℝ) : ℂ) ≤ ((A * ‖K.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast show A' * ‖T.adjoint x‖ ^ 2 ≤ A * ‖K.adjoint x‖ ^ 2 by
      calc A' * ‖T.adjoint x‖ ^ 2
          ≤ A' * (D * ‖K.adjoint x‖ ^ 2) := mul_le_mul_of_nonneg_left hD_le hA'pos.le
        _ = A * ‖K.adjoint x‖ ^ 2 := by
            dsimp [A']
            rw [← mul_assoc, div_mul_cancel₀ _ hDpos.ne']
  exact hreal.trans (hbound x).2.1

end RangeInclusion

section PositivePerturbation

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_pow_eq (T : H →L[ℂ] H) (n : ℕ) : (T ^ n).adjoint = T.adjoint ^ n := by
  induction n with
  | zero => simp [ContinuousLinearMap.adjoint_one]
  | succ n ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih,
      ← ContinuousLinearMap.mul_def]

/-- Every natural power `T ^ n` of a positive operator `T` is positive. -/
theorem isPositive_pow_of_isPositive {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    (T ^ n).IsPositive := by
  let k : ℕ := n / 2
  have hadj : (T ^ k).adjoint = T ^ k := by
    rw [adjoint_pow_eq, hT.isSelfAdjoint.adjoint_eq]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmk : k = m := by dsimp [k]; omega
    rw [hm, ← two_mul, pow_mul', pow_two, ContinuousLinearMap.mul_def, ← hmk]
    nth_rw 2 [← hadj]
    exact ContinuousLinearMap.isPositive_self_comp_adjoint (T ^ k)
  · have hmk : k = m := by dsimp [k]; omega
    have hpow : T ^ n = (T ^ k) ∘L T ∘L (T ^ k).adjoint := by
      rw [hadj, hm, hmk, show 2 * m + 1 = m + 1 + m by omega, pow_add, pow_add, pow_one,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [hpow]
    exact hT.conj_adjoint (T ^ k)

/-- If `S ≥ 0`, `R` is positive, and `S` commutes with `R`, then
`S ≤ (1 + R) ∘L S ∘L (1 + R).adjoint` in the Loewner order. -/
theorem le_one_add_comp_self_comp_one_add_adjoint {S R : H →L[ℂ] H}
    (hS : 0 ≤ S) (hR : R.IsPositive) (hcomm : Commute S R) :
    S ≤ (1 + R) ∘L S ∘L (1 + R).adjoint := by
  have hSpos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
  have hRadj : R.adjoint = R := hR.isSelfAdjoint.adjoint_eq
  have hcomm_sqrt : Commute R (CFC.sqrt S) :=
    (Commute.cfcₙ_nnreal hcomm NNReal.sqrt).symm
  have hRS_pos : (R ∘L S).IsPositive := by
    have hrew : R ∘L S = CFC.sqrt S ∘L R ∘L (CFC.sqrt S).adjoint := by
      rw [ContinuousLinearMap.adjoint_cfcSqrt,
        ← ContinuousLinearMap.comp_assoc,
        show CFC.sqrt S ∘L R = R ∘L CFC.sqrt S from hcomm_sqrt.symm.eq,
        ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hS]
    rw [hrew]
    exact hR.conj_adjoint (CFC.sqrt S)
  have hRSR_pos : (R ∘L S ∘L R).IsPositive := by
    nth_rw 2 [← hRadj]
    exact hSpos.conj_adjoint R
  have hdiff : (1 + R) ∘L S ∘L (1 + R).adjoint - S =
      (R ∘L S) + (R ∘L S) + (R ∘L S ∘L R) := by
    rw [map_add ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_one, hRadj]
    simp only [← ContinuousLinearMap.mul_def]
    have hSR : S * R = R * S := hcomm.eq
    calc (1 + R) * S * (1 + R) - S
        = (S + R * S) * (1 + R) - S := by rw [add_mul, one_mul]
      _ = S + R * S + (S * R + R * S * R) - S := by rw [mul_add, mul_one, add_mul]
      _ = R * S + S * R + R * (S * R) := by rw [mul_assoc]; abel
      _ = R * S + R * S + R * (S * R) := by nth_rw 1 [hSR]
  rw [ContinuousLinearMap.le_def, hdiff]
  exact (hRS_pos.add hRS_pos).add hRSR_pos

/-- Pushing a family pair `(X, Y)` forward by `1 + R` preserves upper biframe bounds and
conjugates the biframe operator: `biframeCLM ((1 + R) ∘ X) ((1 + R) ∘ Y) = (1 + R) ∘L
biframeCLM X Y ∘L (1 + R).adjoint`. -/
theorem isUpperBiframeWith_add_comp_and_biframeCLM_eq {X Y : ι → H} {B : ℝ}
    (hXY : IsUpperBiframeWith X Y B) (R : H →L[ℂ] H) :
    IsUpperBiframeWith (fun i ↦ X i + R (X i)) (fun i ↦ Y i + R (Y i))
        (B * ‖1 + R‖ ^ 2) ∧
      biframeCLM (fun i ↦ X i + R (X i)) (fun i ↦ Y i + R (Y i)) =
        (1 + R) ∘L biframeCLM X Y ∘L (1 + R).adjoint := by
  let M : H →L[ℂ] H := 1 + R
  have hM (u : H) : u + R u = M u := rfl
  have hterm (x : H) : (fun i ↦ ⟪X i + R (X i), x⟫_ℂ * ⟪x, Y i + R (Y i)⟫_ℂ) =
      fun i ↦ ⟪X i, M.adjoint x⟫_ℂ * ⟪M.adjoint x, Y i⟫_ℂ := by
    ext i
    rw [hM, hM, ← ContinuousLinearMap.adjoint_inner_right M (X i) x,
      (ContinuousLinearMap.adjoint_inner_left M (Y i) x).symm]
  have hub : IsUpperBiframeWith (fun i ↦ X i + R (X i)) (fun i ↦ Y i + R (Y i))
      (B * ‖M‖ ^ 2) := by
    rw [isUpperBiframeWith_iff]
    refine ⟨mul_nonneg hXY.1 (sq_nonneg _), fun x ↦ ?_⟩
    rw [hterm x]
    refine ⟨(hXY.2 (M.adjoint x)).1, (hXY.2 (M.adjoint x)).2.1, ?_⟩
    refine (hXY.2 (M.adjoint x)).2.2.trans ?_
    have hnorm : ‖M.adjoint x‖ ≤ ‖M‖ * ‖x‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using M.adjoint.le_opNorm x
    have hsq : ‖M.adjoint x‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact_mod_cast show B * ‖M.adjoint x‖ ^ 2 ≤ B * ‖M‖ ^ 2 * ‖x‖ ^ 2 by
      calc B * ‖M.adjoint x‖ ^ 2
          ≤ B * (‖M‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hXY.1
        _ = B * ‖M‖ ^ 2 * ‖x‖ ^ 2 := by ring
  refine ⟨hub, ?_⟩
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun x ↦ ?_
  rw [inner_biframeCLM_right hub x, hterm x, ← inner_biframeCLM_right hXY (M.adjoint x),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.adjoint_inner_left M (biframeCLM X Y (M.adjoint x)) x

/-- If `(X, Y)` is a `K`-biframe and `T` is a positive operator commuting with `biframeCLM X Y`,
then `(X + T^n ∘ X, Y + T^n ∘ Y)` is a `K`-biframe for every `n : ℕ`. -/
theorem isKBiframe_add_pow_comp_of_isPositive_of_commute {K T : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsKBiframe K X Y) (hT : T.IsPositive) (hcomm : Commute (biframeCLM X Y) T)
    (n : ℕ) :
    IsKBiframe K (fun i ↦ X i + (T ^ n) (X i)) (fun i ↦ Y i + (T ^ n) (Y i)) := by
  obtain ⟨B, hB⟩ := hXY.exists_isUpperBiframeWith
  obtain ⟨hub', hclm⟩ := isUpperBiframeWith_add_comp_and_biframeCLM_eq hB (T ^ n)
  rw [isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper ⟨B, hB⟩] at hXY
  obtain ⟨A, hApos, hAK⟩ := hXY
  have hTn_pos : (T ^ n).IsPositive := isPositive_pow_of_isPositive hT n
  have hcomm_n : Commute (biframeCLM X Y) (T ^ n) := hcomm.pow_right n
  have hle_S : biframeCLM X Y ≤ (1 + T ^ n) ∘L biframeCLM X Y ∘L (1 + T ^ n).adjoint :=
    le_one_add_comp_self_comp_one_add_adjoint (biframeCLM_nonneg X Y) hTn_pos hcomm_n
  rw [← hclm] at hle_S
  rw [isKBiframe_iff_exists_smul_comp_adjoint_le_of_upper ⟨_, hub'⟩]
  exact ⟨A, hApos, hAK.trans hle_S⟩

/-- If `(X, Y)` is a `K`-biframe and `T` is a positive operator commuting with `biframeCLM X Y`,
then `(X + T ∘ X, Y + T ∘ Y)` is a `K`-biframe. -/
theorem isKBiframe_add_comp_of_isPositive_of_commute {K T : H →L[ℂ] H} {X Y : ι → H}
    (hXY : IsKBiframe K X Y) (hT : T.IsPositive) (hcomm : Commute (biframeCLM X Y) T) :
    IsKBiframe K (fun i ↦ X i + T (X i)) (fun i ↦ Y i + T (Y i)) := by
  simpa only [pow_one] using isKBiframe_add_pow_comp_of_isPositive_of_commute hXY hT hcomm 1

end PositivePerturbation

end Papers.arxiv_2402_08997

end
