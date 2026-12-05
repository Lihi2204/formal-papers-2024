module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "Operators for
   matrix-valued Riesz bases over LCA groups", arXiv:2410.09446,
   https://arxiv.org/abs/2410.09446, DOI: https://doi.org/10.1007/s00025-025-02541-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2410_09446.MatrixBases
public import Papers.arxiv_2410_09446.PositiveOperators

/-!
# Dual Matrix-Valued Riesz Bases, Positivity Characterization, and Counterexamples

Theory of dual matrix-valued Riesz bases on `MatrixL2 G μ s r` inside `Papers.arxiv_2410_09446`,
characterization of positive bijective matrix-adjointable operators via dual Riesz basis pairs,
the matrix transpose separation witness on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$, and
position-operator and norm-rescaling boundary analyses on `(0, 1)` and `(1, 2)`.

## Main declarations

* `dualMatrixRieszBasis`, `isMatrixAdjointable_symm_adjoint`,
  `IsMatrixOrthonormalBasis.hasSum_dualMatrixRieszBasis`,
  `IsMatrixOrthonormalBasis.isMatrixRieszBasis_dualMatrixRieszBasis`,
  `IsMatrixOrthonormalBasis.matrixInner_dualMatrixRieszBasis`, `IsDualMatrixRieszPair`,
  `IsDualMatrixRieszPair.symm`, `IsDualMatrixRieszPair.eq_dualMatrixRieszBasis`,
  `isDualMatrixRieszPair_self_of_isMatrixOrthonormalBasis`.
* `transposeMatCLM`, `transposeOp`, `bijective_transposeOp`, `adjoint_transposeOp`,
  `transposeOp_realDiagMatrixOrthonormalBasis`,
  `isDualMatrixRieszPair_realDiagMatrixOrthonormalBasis`, `not_isMatrixAdjointable_transposeOp`,
  `not_isPositive_transposeOp`.
* `isPositive_iff_maps_dual_of_exists_basis`, `isPositive_iff_maps_dual`.
* `unitIntervalFourierBasis`, `posOpZeroOne`, `sqrtPosOpZeroOne`,
  `not_surjective_posOpZeroOne`, `not_bijective_posOpZeroOne`,
  `not_isMatrixFrame_posOpZeroOne`, `not_isMatrixRieszBasis_posOpZeroOne`,
  `not_surjective_sqrtPosOpZeroOne`, `not_bijective_sqrtPosOpZeroOne`,
  `not_isMatrixFrame_sqrtPosOpZeroOne`, `not_isMatrixRieszBasis_sqrtPosOpZeroOne`,
  `shiftedFourierBasis`, `posOpOneTwo`, `sqrtPosOpOneTwo`, `bijective_posOpOneTwo`,
  `bijective_sqrtPosOpOneTwo`, `isMatrixRieszBasis_posOpOneTwo`,
  `isMatrixRieszBasis_sqrtPosOpOneTwo`.
* `not_isMatrixRieszBasis_thsa2_at_zero`, `not_isMatrixRieszBasis_thsa2_sub_at_zero`,
  `not_isMatrixRieszBasis_clarefii_omega3_at_one`,
  `not_isMatrixRieszBasis_clarefii_omega4_at_one`,
  `not_isMatrixRieszBasis_clarefii_omega1_at_I`,
  `not_isMatrixRieszBasis_clarefii_omega2_at_I`.

## Source correspondence

* `main.tex`:
  * `\label{expo}` (lines 302–372): `unitIntervalFourierBasis`, `posOpZeroOne`, `sqrtPosOpZeroOne`,
    `not_bijective_posOpZeroOne`, `not_isMatrixRieszBasis_posOpZeroOne`,
    `not_bijective_sqrtPosOpZeroOne`, `not_isMatrixRieszBasis_sqrtPosOpZeroOne`,
    `shiftedFourierBasis`, `posOpOneTwo`, `sqrtPosOpOneTwo`, `isMatrixRieszBasis_posOpOneTwo`,
    `isMatrixRieszBasis_sqrtPosOpOneTwo`.
  * `\label{thsa2}` and `\label{clarefii}` boundary analysis (lines 439–459):
    `not_isMatrixRieszBasis_thsa2_at_zero`, `not_isMatrixRieszBasis_thsa2_sub_at_zero`,
    `not_isMatrixRieszBasis_clarefii_omega3_at_one`,
    `not_isMatrixRieszBasis_clarefii_omega4_at_one`,
    `not_isMatrixRieszBasis_clarefii_omega1_at_I`, `not_isMatrixRieszBasis_clarefii_omega2_at_I`.
  * Dual matrix-valued Riesz bases (lines 461–477): `dualMatrixRieszBasis`,
    `isMatrixAdjointable_symm_adjoint`, `IsMatrixOrthonormalBasis.hasSum_dualMatrixRieszBasis`,
    `IsMatrixOrthonormalBasis.isMatrixRieszBasis_dualMatrixRieszBasis`,
    `IsMatrixOrthonormalBasis.matrixInner_dualMatrixRieszBasis`, `IsDualMatrixRieszPair`,
    `IsDualMatrixRieszPair.eq_dualMatrixRieszBasis`.
  * `\label{exH}` (lines 479–505): `transposeOp`, `bijective_transposeOp`, `adjoint_transposeOp`,
    `transposeOp_realDiagMatrixOrthonormalBasis`,
    `isDualMatrixRieszPair_realDiagMatrixOrthonormalBasis`, `not_isMatrixAdjointable_transposeOp`,
    `not_isPositive_transposeOp`.
  * `\label{mainthmI}` (lines 508–533): `isPositive_iff_maps_dual_of_exists_basis`,
    `isPositive_iff_maps_dual`.

## Formalization Notes

* Statement discrepancy in `\label{expo}` (`main.tex`, lines 302–372): on `(0, 1)`, `ξ ↦ ξ`
  vanishes as `ξ → 0⁺`, so `posOpZeroOne` and `sqrtPosOpZeroOne` fail surjectivity, bijectivity,
  the frame lower bound, and the Riesz-basis property on `L²((0, 1), ℂ^{2 × 2})`. Shifting to
  `(1, 2)` bounds `ξ` below by `1`, restoring bijectivity and yielding matrix-valued Riesz bases
  for both `posOpOneTwo` and `sqrtPosOpOneTwo`.
* Statement discrepancies in `\label{thsa2}` and `\label{clarefii}` (`main.tex`, lines 439–459):
  at `T = 0` in `\label{thsa2}`, `T = 1` in `\Omega_3, \Omega_4` of `\label{clarefii}`, and
  `T = i • 1` in `\Omega_1, \Omega_2` of `\label{clarefii}`, the unnormalized operator numerators
  `T ± I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2)`,
  `T - T† ∓ CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2)`, and
  `T + T† ± I • CFC.sqrt (‖T + T†‖ ^ 2 • 1 - (T + T†) ^ 2)` vanish identically alongside their
  norm denominators, so no scalar normalization can produce a matrix-valued Riesz basis.
* Finite-group boundary in `\label{mainthmI}` (`main.tex`, lines 508–533): over a finite discrete
  locally compact abelian group `G` with `s ≠ 0`, `MatrixL2 G μ s r` is finite-dimensional and
  admits no `ℕ`-indexed matrix-valued orthonormal or Riesz basis
  (`not_isMatrixOrthonormalBasis_of_finite`), so the forward implication of `\label{mainthmI}`
  requires `[Infinite G]` (while the converse holds unconditionally whenever a dual Riesz basis
  pair exists).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_09446

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2410_09446

/-! ### 1. Dual Matrix-Valued Riesz Bases -/

section DualRieszBases
variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- Given a bijective bounded `ℂ`-linear operator `U` on `MatrixL2 G μ s r` and a family
`E : ι → MatrixL2 G μ s r`, `dualMatrixRieszBasis U hU E` applies `(U⁻¹)†` to each `E k`. -/
@[expose] def dualMatrixRieszBasis {ι : Type*} (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
    (hU : Function.Bijective U) (E : ι → MatrixL2 G μ s r) (k : ι) : MatrixL2 G μ s r :=
  let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU.1)
    (LinearMap.range_eq_top.mpr hU.2)
  ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) (E k)

/-- Definitional formula for `MeasureTheory.dualMatrixRieszBasis`. -/
theorem dualMatrixRieszBasis_def {ι : Type*} (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
    (hU : Function.Bijective U) (E : ι → MatrixL2 G μ s r) (k : ι) :
    dualMatrixRieszBasis U hU E k =
      let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU.1)
        (LinearMap.range_eq_top.mpr hU.2)
      ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) (E k) := rfl

@[simp, grind =]
theorem dualMatrixRieszBasis_one {ι : Type*}
    (h1 : Function.Bijective (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r))
    (E : ι → MatrixL2 G μ s r) (k : ι) : dualMatrixRieszBasis 1 h1 E k = E k := by
  let eU := ContinuousLinearEquiv.ofBijective 1 (LinearMap.ker_eq_bot.mpr h1.1)
    (LinearMap.range_eq_top.mpr h1.2)
  have heU_symm : (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) = 1 := by
    ext1 x; exact eU.injective (eU.apply_symm_apply x)
  change ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) (E k) = E k
  rw [heU_symm, ContinuousLinearMap.adjoint_one]; rfl

/-- For a bijective matrix-adjointable operator `U`, `(eU.symm)†` is matrix-adjointable, bijective,
and satisfies `matrixInner (((eU.symm)†) f) g = matrixInner f (eU.symm g)`. -/
theorem isMatrixAdjointable_symm_adjoint {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
      (LinearMap.range_eq_top.mpr hU_bij.2)
    IsMatrixAdjointable ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) ∧
      Function.Bijective ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) ∧
      ∀ f g : MatrixL2 G μ s r,
        matrixInner (((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) f) g =
          matrixInner f ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) g) := by
  intro eU
  let invU : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r := eU.symm
  have hadj := IsMatrixAdjointable.adjoint.mpr (IsMatrixAdjointable.symm eU hU_adj)
  have hunit : IsUnit invU := ContinuousLinearMap.isUnit_iff_bijective.mpr eU.symm.bijective
  have hstar : star invU = invU† := star_eq_adjoint _
  refine ⟨hadj, by rw [← hstar]; exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit.star,
    fun f g ↦ by simpa only [ContinuousLinearMap.adjoint_adjoint] using hadj f g⟩

/-- Dual Riesz series expansion of `f : MatrixL2 G μ s r` along `dualMatrixRieszBasis`. -/
theorem IsMatrixOrthonormalBasis.hasSum_dualMatrixRieszBasis {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) (f : MatrixL2 G μ s r) :
    HasSum (fun k ↦ matrixInner f (dualMatrixRieszBasis U hU_bij E k) • U (E k)) f := by
  let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
    (LinearMap.range_eq_top.mpr hU_bij.2)
  have hsymm_adj := IsMatrixAdjointable.symm eU hU_adj
  have h1 := U.hasSum (hE.2.2 (eU.symm f))
  have hUf : U (eU.symm f) = f := eU.apply_symm_apply f
  rw [hUf] at h1
  exact h1.congr_fun fun k ↦ by
    rw [hU_adj.map_matrix_smul]; exact congrArg (· • U (E k)) (hsymm_adj f (E k)).symm

/-- `dualMatrixRieszBasis U hU_bij E` is a matrix-valued Riesz basis. -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis_dualMatrixRieszBasis {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    IsMatrixRieszBasis (dualMatrixRieszBasis U hU_bij E) :=
  let ⟨hadj, hbij, _⟩ := isMatrixAdjointable_symm_adjoint hU_bij hU_adj
  hE.isMatrixRieszBasis_map hbij hadj

/-- Biorthogonality between `U (E k)` and `dualMatrixRieszBasis U hU_bij E j`. -/
theorem IsMatrixOrthonormalBasis.matrixInner_dualMatrixRieszBasis {ι : Type*} [DecidableEq ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) (k j : ι) :
    matrixInner (U (E k)) (dualMatrixRieszBasis U hU_bij E j) = if k = j then 1 else 0 := by
  obtain ⟨-, -, hrel⟩ := isMatrixAdjointable_symm_adjoint hU_bij hU_adj
  let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
    (LinearMap.range_eq_top.mpr hU_bij.2)
  have heU_left : (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (U (E k)) = E k :=
    eU.symm_apply_apply (E k)
  rw [← matrixInner_conjTranspose (U (E k)), dualMatrixRieszBasis_def, hrel (E j) (U (E k)),
    heU_left, matrixInner_conjTranspose, hE.matrixInner_eq_ite k j]

/-- Two indexed families `F, G_ : ι → MatrixL2 G μ s r` form a **dual matrix-valued Riesz basis
pair** if `F k = U (E k)` and `G_ k = dualMatrixRieszBasis U hU E k` for some matrix-valued
orthonormal basis `E` and bijective matrix-adjointable operator `U`. -/
@[expose] def IsDualMatrixRieszPair {ι : Type*} (F G_ : ι → MatrixL2 G μ s r) : Prop :=
  ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (E : ι → MatrixL2 G μ s r)
    (hU : Function.Bijective U), IsMatrixOrthonormalBasis E ∧ IsMatrixAdjointable U ∧
      (∀ k, F k = U (E k)) ∧ (∀ k, G_ k = dualMatrixRieszBasis U hU E k)

/-- Definitional formula for `MeasureTheory.IsDualMatrixRieszPair`. -/
theorem isDualMatrixRieszPair_def {ι : Type*} (F G_ : ι → MatrixL2 G μ s r) :
    IsDualMatrixRieszPair F G_ = ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
      (E : ι → MatrixL2 G μ s r) (hU : Function.Bijective U),
      IsMatrixOrthonormalBasis E ∧ IsMatrixAdjointable U ∧
        (∀ k, F k = U (E k)) ∧ (∀ k, G_ k = dualMatrixRieszBasis U hU E k) := rfl

@[simp, grind =]
theorem isDualMatrixRieszPair_iff {ι : Type*} {F G_ : ι → MatrixL2 G μ s r} :
    IsDualMatrixRieszPair F G_ ↔ ∃ (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
      (E : ι → MatrixL2 G μ s r) (hU : Function.Bijective U),
      IsMatrixOrthonormalBasis E ∧ IsMatrixAdjointable U ∧
        (∀ k, F k = U (E k)) ∧ (∀ k, G_ k = dualMatrixRieszBasis U hU E k) := Iff.rfl

/-- Symmetry of `IsDualMatrixRieszPair`. -/
theorem IsDualMatrixRieszPair.symm {ι : Type*} {F G_ : ι → MatrixL2 G μ s r}
    (h : IsDualMatrixRieszPair F G_) : IsDualMatrixRieszPair G_ F := by
  rcases h with ⟨U, E, hU_bij, hE, hU_adj, hF, hG⟩
  let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
    (LinearMap.range_eq_top.mpr hU_bij.2)
  obtain ⟨hV_adj, hV_bij, -⟩ := isMatrixAdjointable_symm_adjoint hU_bij hU_adj
  set V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r :=
    ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†)
  let eV := ContinuousLinearEquiv.ofBijective V (LinearMap.ker_eq_bot.mpr hV_bij.1)
    (LinearMap.range_eq_top.mpr hV_bij.2)
  have heV_symm : (eV.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) = U† := by
    have hcomp : U.comp (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) = 1 := by
      ext1 y; exact eU.apply_symm_apply y
    ext1 x; apply eV.injective
    have h1 : V.comp (U†) = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_one]
    have hVx : eV ((U†) x) = x := by
      change V ((U†) x) = x
      simpa using congrArg (fun T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r ↦ T x) h1
    exact (eV.apply_symm_apply x).trans hVx.symm
  refine ⟨V, E, hV_bij, hE, hV_adj, hG, fun k ↦ ?_⟩
  rw [hF k, dualMatrixRieszBasis_def]
  change U (E k) = ((eV.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) (E k)
  rw [heV_symm, ContinuousLinearMap.adjoint_adjoint]

/-- The first component of a dual matrix-valued Riesz basis pair is a matrix-valued Riesz basis. -/
theorem IsDualMatrixRieszPair.isMatrixRieszBasis_fst {ι : Type*}
    {F G_ : ι → MatrixL2 G μ s r} (h : IsDualMatrixRieszPair F G_) : IsMatrixRieszBasis F := by
  rcases h with ⟨U, E, hU_bij, hE, hU_adj, hF, -⟩; exact ⟨U, E, hE, hU_bij, hU_adj, hF⟩

/-- The second component of a dual matrix-valued Riesz basis pair is a matrix-valued Riesz basis. -/
theorem IsDualMatrixRieszPair.isMatrixRieszBasis_snd {ι : Type*}
    {F G_ : ι → MatrixL2 G μ s r} (h : IsDualMatrixRieszPair F G_) : IsMatrixRieszBasis G_ :=
  h.symm.isMatrixRieszBasis_fst

/-- Series expansion `HasSum (fun k ↦ matrixInner f (G_ k) • F k) f` for a dual Riesz pair. -/
theorem IsDualMatrixRieszPair.hasSum {ι : Type*}
    {F G_ : ι → MatrixL2 G μ s r} (h : IsDualMatrixRieszPair F G_) (f : MatrixL2 G μ s r) :
    HasSum (fun k ↦ matrixInner f (G_ k) • F k) f := by
  rcases h with ⟨U, E, hU_bij, hE, hU_adj, hF, hG⟩
  exact (hE.hasSum_dualMatrixRieszBasis hU_bij hU_adj f).congr_fun fun k ↦ by rw [hF k, hG k]

/-- Biorthogonality `matrixInner (F k) (G_ j) = if k = j then 1 else 0` for a dual Riesz pair. -/
theorem IsDualMatrixRieszPair.biorthogonal {ι : Type*} [DecidableEq ι]
    {F G_ : ι → MatrixL2 G μ s r} (h : IsDualMatrixRieszPair F G_) (k j : ι) :
    matrixInner (F k) (G_ j) = if k = j then 1 else 0 := by
  rcases h with ⟨U, E, hU_bij, hE, hU_adj, hF, hG⟩
  rw [hF k, hG j]; exact hE.matrixInner_dualMatrixRieszBasis hU_bij hU_adj k j

/-- Canonical uniqueness of the dual matrix-valued Riesz basis. -/
theorem IsDualMatrixRieszPair.eq_dualMatrixRieszBasis {ι : Type*} {F G₁ G₂ : ι → MatrixL2 G μ s r}
    (h₁ : IsDualMatrixRieszPair F G₁) (h₂ : IsDualMatrixRieszPair F G₂) : G₁ = G₂ := by
  classical
  funext j
  refine ((hasSum_ite_eq j (G₁ j)).congr_fun fun k ↦ ?_).unique (h₁.symm.hasSum (G₂ j))
  rw [← matrixInner_conjTranspose (G₂ j) (F k), h₂.biorthogonal k j]
  split_ifs with hkj
  · subst hkj; rw [Matrix.conjTranspose_one, one_smul]
  · rw [Matrix.conjTranspose_zero, zero_smul]

/-- Every matrix-valued orthonormal basis forms a dual matrix-valued Riesz basis pair with itself.
-/
theorem isDualMatrixRieszPair_self_of_isMatrixOrthonormalBasis {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) : IsDualMatrixRieszPair E E :=
  have h1 : Function.Bijective (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
    Function.bijective_id
  ⟨1, E, h1, hE, isMatrixAdjointable_one, fun _ ↦ rfl,
    fun k ↦ (dualMatrixRieszBasis_one h1 E k).symm⟩

end DualRieszBases

/-! ### 2. Matrix Transpose Separation Witness on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section TransposeExample

/-- Continuous `ℂ`-linear matrix transpose map `A ↦ Aᵀ` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def transposeMatCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A } 1 fun A ↦ by
      rw [one_mul, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
      refine le_of_eq (congrArg (· ^ (1 / 2 : ℝ)) ?_)
      simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply]; ring

/-- Definitional formula for `MeasureTheory.transposeMatCLM`. -/
theorem transposeMatCLM_def (A : Matrix (Fin 2) (Fin 2) ℂ) : transposeMatCLM A = Aᵀ := rfl

@[simp, grind =]
theorem transposeMatCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    transposeMatCLM A i j = A j i := rfl

private lemma inner_transposeMatCLM (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪transposeMatCLM A, B⟫_ℂ = ⟪A, transposeMatCLM B⟫_ℂ := by
  simp only [Matrix.frobenius_inner_def, Fin.sum_univ_two, transposeMatCLM_apply]; ring

/-- Pointwise matrix-transpose operator on `MatrixL2 ℝ volume 2 2`. -/
@[expose] def transposeOp : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 :=
  transposeMatCLM.compLpL 2 volume

/-- Definitional formula for `MeasureTheory.transposeOp`. -/
theorem transposeOp_def : transposeOp = transposeMatCLM.compLpL 2 volume := rfl

private lemma coeFn_transposeOp (f : MatrixL2 ℝ volume 2 2) :
    ⇑(transposeOp f) =ᵐ[volume] fun x ↦ transposeMatCLM (f x) := transposeMatCLM.coeFn_compLpL f

@[simp, grind =]
theorem matrixEntryLpCLM_transposeOp (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2) :
    matrixEntryLpCLM i j (transposeOp f) = matrixEntryLpCLM j i f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_matrixEntryLpCLM i j (transposeOp f), coeFn_transposeOp f,
    coeFn_matrixEntryLpCLM j i f] with x h1 h2 h3
  rw [h1, h2, transposeMatCLM_apply, h3]

/-- Applying `transposeOp` twice recovers the original matrix-valued function. -/
@[simp, grind =]
theorem transposeOp_apply_self (f : MatrixL2 ℝ volume 2 2) : transposeOp (transposeOp f) = f := by
  apply matrixL2EntryEquiv.injective; ext i j : 2; simp

/-- `transposeOp` is an involution (`transposeOp * transposeOp = 1`). -/
@[simp, grind =]
theorem transposeOp_mul_self : transposeOp * transposeOp = 1 := by
  ext1 f; exact transposeOp_apply_self f

/-- `transposeOp` is bijective on `MatrixL2 ℝ volume 2 2`. -/
theorem bijective_transposeOp : Function.Bijective transposeOp :=
  Function.Involutive.bijective transposeOp_apply_self

/-- `transposeOp` is Hilbert self-adjoint (`transposeOp† = transposeOp`). -/
@[simp, grind =]
theorem adjoint_transposeOp : transposeOp† = transposeOp := by
  ext1 g; refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_transposeOp f, coeFn_transposeOp g] with x hf hg
  rw [hf, hg, inner_transposeMatCLM]

@[simp, grind =]
theorem transposeOp_diagMatrixL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    transposeOp (diagMatrixL2 2 f) = diagMatrixL2 2 f := by
  apply matrixL2EntryEquiv.injective; ext i j : 2; simp [eq_comm]

/-- `transposeOp` fixes every element of `realDiagMatrixOrthonormalBasis`. -/
@[simp, grind =]
theorem transposeOp_realDiagMatrixOrthonormalBasis (k : ℕ) :
    transposeOp (realDiagMatrixOrthonormalBasis k) = realDiagMatrixOrthonormalBasis k :=
  transposeOp_diagMatrixL2 _

/-- `realDiagMatrixOrthonormalBasis` forms a dual matrix-valued Riesz basis pair with itself. -/
theorem isDualMatrixRieszPair_realDiagMatrixOrthonormalBasis :
    IsDualMatrixRieszPair realDiagMatrixOrthonormalBasis realDiagMatrixOrthonormalBasis :=
  isDualMatrixRieszPair_self_of_isMatrixOrthonormalBasis
    isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis

private def unitIooLp : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ioo (by simp : (volume : Measure ℝ) (Set.Ioo 0 1) ≠ ⊤) 1

private lemma inner_unitIooLp_self : ⟪unitIooLp, unitIooLp⟫_ℂ = 1 := by
  have hnorm : ‖unitIooLp‖ = 1 := by
    rw [unitIooLp, norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [Measure.real]
  rw [inner_self_eq_norm_sq_to_K, hnorm]; simp

/-- `transposeOp` is not adjointable with respect to the matrix-valued inner product. -/
theorem not_isMatrixAdjointable_transposeOp : ¬ IsMatrixAdjointable transposeOp := by
  intro hadj
  let f : MatrixL2 ℝ volume 2 2 := matrixSingleLpCLM 0 1 unitIooLp
  let g : MatrixL2 ℝ volume 2 2 := matrixSingleLpCLM 0 0 unitIooLp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq := congr_fun₂ (isMatrixAdjointable_iff.mp hadj f g) 1 0
  rw [adjoint_transposeOp] at heq
  simp only [matrixInner_apply, Fin.sum_univ_two, matrixL2EntryEquiv_apply,
    matrixEntryLpCLM_transposeOp, f, g, matrixEntryLpCLM_matrixSingleLpCLM, h10, and_self,
    and_false, false_and, ↓reduceIte, inner_zero_right, add_zero, inner_unitIooLp_self] at heq
  exact one_ne_zero heq

/-- Although `transposeOp` maps `realDiagMatrixOrthonormalBasis` to its dual Riesz basis,
`transposeOp` is not a positive operator on `MatrixL2 ℝ volume 2 2`. -/
theorem not_isPositive_transposeOp : ¬ transposeOp.IsPositive := by
  intro hpos
  let f : MatrixL2 ℝ volume 2 2 :=
    matrixSingleLpCLM 0 1 unitIooLp - matrixSingleLpCLM 1 0 unitIooLp +
      matrixSingleLpCLM 1 1 unitIooLp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf00 : matrixEntryLpCLM 0 0 f = 0 := by simp [f, h10.symm]
  have hf01 : matrixEntryLpCLM 0 1 f = unitIooLp := by simp [f, h10.symm]
  have hf10 : matrixEntryLpCLM 1 0 f = -unitIooLp := by simp [f, h10]
  have hf11 : matrixEntryLpCLM 1 1 f = unitIooLp := by simp [f, h10]
  have hinner : ⟪transposeOp f, f⟫_ℂ = -1 := by
    rw [← inner_matrixL2EntryEquiv (transposeOp f) f]
    simp_rw [Matrix.frobenius_inner_def, matrixL2EntryEquiv_apply, matrixEntryLpCLM_transposeOp,
      Fin.sum_univ_two]
    rw [hf00, hf01, hf10, hf11]
    simp only [inner_zero_left, inner_neg_left, inner_neg_right, inner_unitIooLp_self]; ring
  have hnonneg : 0 ≤ RCLike.re ⟪transposeOp f, f⟫_ℂ := hpos.re_inner_nonneg_left f
  rw [hinner] at hnonneg; norm_num at hnonneg

end TransposeExample

/-! ### 3. Characterization of Positive Matrix-Adjointable Operators via Dual Riesz Bases -/

section PositivityCharacterization
attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal

private lemma isMatrixAdjointable_cfcSqrt {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {s r : ℕ} {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T) :
    IsMatrixAdjointable (CFC.sqrt T) := by
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_cfcSqrt hT_pos
  have hp_adj := (ContinuousLinearMap.adjoint.continuous.tendsto (CFC.sqrt T)).comp hp
  exact isMatrixAdjointable_of_tendsto_apply (fun k ↦ hT_adj.aeval (p k))
    (fun x ↦ ((ContinuousLinearMap.apply ℂ _ x).continuous.tendsto _).comp hp)
    (fun y ↦ ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto _).comp hp_adj)

/-- Given an `ι`-indexed matrix-valued orthonormal basis `E₀` of `MatrixL2 G μ s r`, a bijective
matrix-adjointable bounded `ℂ`-linear operator `T` is positive if and only if there exists a dual
matrix-valued Riesz basis pair `(F, G_)` indexed by `ι` such that `T (F k) = G_ k` for every `k`. -/
theorem isPositive_iff_maps_dual_of_exists_basis {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {s r : ℕ} {ι : Type*} (E₀ : ι → MatrixL2 G μ s r) (hE₀ : IsMatrixOrthonormalBasis E₀)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_bij : Function.Bijective T) (hT_adj : IsMatrixAdjointable T) :
    T.IsPositive ↔
      ∃ (F G_ : ι → MatrixL2 G μ s r), IsDualMatrixRieszPair F G_ ∧ ∀ k, T (F k) = G_ k := by
  constructor
  · intro hT_pos
    set W : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r := CFC.sqrt T
    have hW_pos := isPositive_cfcSqrt hT_pos
    have hW_bij := bijective_cfcSqrt_of_bijective hT_pos hT_bij
    have hW_adj := isMatrixAdjointable_cfcSqrt hT_pos hT_adj
    let eW := ContinuousLinearEquiv.ofBijective W (LinearMap.ker_eq_bot.mpr hW_bij.1)
      (LinearMap.range_eq_top.mpr hW_bij.2)
    have hsymm_sa : ((eW.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) =
        (eW.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
      (isPositive_symm_of_isPositive (e := eW) hW_pos).isSelfAdjoint.adjoint_eq
    refine ⟨dualMatrixRieszBasis W hW_bij E₀, fun k ↦ W (E₀ k),
      IsDualMatrixRieszPair.symm ⟨W, E₀, hW_bij, hE₀, hW_adj, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun k ↦ ?_⟩
    have hqk : dualMatrixRieszBasis W hW_bij E₀ k = eW.symm (E₀ k) := by
      change ((eW.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) (E₀ k) = eW.symm (E₀ k)
      rw [hsymm_sa]; rfl
    have hWW : W (W (eW.symm (E₀ k))) = T (eW.symm (E₀ k)) := by
      change (CFC.sqrt T ∘L CFC.sqrt T) (eW.symm (E₀ k)) = T (eW.symm (E₀ k))
      exact DFunLike.congr_fun (cfcSqrt_comp_self hT_pos) (eW.symm (E₀ k))
    rw [hqk, ← hWW]; exact congrArg W (eW.apply_symm_apply (E₀ k))
  · rintro ⟨F, G_, ⟨U, E, hU_bij, hE, hU_adj, hF, hG⟩, hTFG⟩
    let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
      (LinearMap.range_eq_top.mpr hU_bij.2)
    obtain ⟨hadj_inv, -, -⟩ := isMatrixAdjointable_symm_adjoint hU_bij hU_adj
    have hTU : T.comp U = ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) :=
      hE.eq_of_isMatrixAdjointable (hT_adj.comp hU_adj) hadj_inv fun k ↦ by
        rw [ContinuousLinearMap.comp_apply, ← hF k, hTFG k, hG k, dualMatrixRieszBasis_def]
    have hT_eq : T = ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) *
        (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := by
      ext1 f
      calc
        T f = (T.comp U) (eU.symm f) := congrArg T (eU.apply_symm_apply f).symm
        _ = (((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) *
              (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) f := by rw [hTU]; rfl
    rw [hT_eq]; exact isPositive_adjoint_mul_self _

/-- Over an infinite metrizable $\sigma$-compact locally compact abelian group `G` equipped with an
additive Haar measure `μ` and `r ≠ 0`, a bijective matrix-adjointable bounded `ℂ`-linear operator
`T` on `MatrixL2 G μ s r` is positive if and only if `T` maps an `ℕ`-indexed matrix-valued Riesz
basis of `MatrixL2 G μ s r` to its dual matrix-valued Riesz basis. -/
theorem isPositive_iff_maps_dual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G] [SigmaCompactSpace G]
    [Infinite G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    (s r : ℕ) [NeZero r] {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_bij : Function.Bijective T) (hT_adj : IsMatrixAdjointable T) :
    T.IsPositive ↔
      ∃ (F G_ : ℕ → MatrixL2 G μ s r), IsDualMatrixRieszPair F G_ ∧ ∀ k, T (F k) = G_ k := by
  obtain ⟨E₀, hE₀⟩ := exists_isMatrixOrthonormalBasis μ s r
  exact isPositive_iff_maps_dual_of_exists_basis E₀ hE₀ hT_bij hT_adj

end PositivityCharacterization

/-! ### 4. Fourier Bases on Unit-Length Intervals and Position-Operator Analysis -/

section IntervalFourierAndMultipliers
private instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma volume_addCircle_one :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma measurePreserving_mk_Ioo (a b : ℝ) (hab : b = a + 1) :
    MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioo a b)) (AddCircle.haarAddCircle (T := 1)) := by
  rw [hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← volume_addCircle_one]
  exact AddCircle.measurePreserving_mk 1 a

private lemma surjective_compMeasurePreserving_Ioo (a b : ℝ) (hab : b = a + 1) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
      ((↑) : ℝ → AddCircle (1 : ℝ)) (measurePreserving_mk_Ioo a b hab)) := fun f ↦ by
  have hmp := measurePreserving_mk_Ioo a b hab
  have hμ : (volume : Measure ℝ).restrict (Set.Ioo a b) =
      (volume : Measure ℝ).restrict (Set.Ioc a (a + 1)) :=
    hab ▸ Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hf_mem : MemLp f 2 (volume.restrict (Set.Ioc a (a + 1))) := hμ ▸ Lp.memLp f
  have hg_mem : MemLp (AddCircle.liftIoc 1 a f) 2 (AddCircle.haarAddCircle (T := 1)) :=
    volume_addCircle_one ▸ hf_mem.memLp_liftIoc
  refine ⟨hg_mem.toLp (AddCircle.liftIoc 1 a f), Lp.ext_iff.mpr ?_⟩
  change ⇑(Lp.compMeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ)) hmp
      (hg_mem.toLp (AddCircle.liftIoc 1 a f))) =ᵐ[volume.restrict (Set.Ioo a b)] ⇑f
  filter_upwards [(Lp.coeFn_compMeasurePreserving _ hmp).trans
      ((MemLp.coeFn_toLp hg_mem).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae),
    ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  rw [hx, Function.comp_apply]
  exact AddCircle.liftIoc_coe_apply (Set.Ioo_subset_Ioc_self (hab ▸ hx_mem))

private def addCircleToIntervalL2Equiv (a b : ℝ) (hab : b = a + 1) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ ((↑) : ℝ → AddCircle (1 : ℝ)) (measurePreserving_mk_Ioo a b hab))
    (surjective_compMeasurePreserving_Ioo a b hab)

private def intervalFourierBasisAux (a b : ℝ) (hab : b = a + 1) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  HilbertBasis.ofRepr
    ((addCircleToIntervalL2Equiv a b hab).symm.trans (fourierBasis (T := 1)).repr)

private lemma coeFn_intervalFourierBasisAux (a b : ℝ) (hab : b = a + 1) (k : ℤ) :
    ⇑(intervalFourierBasisAux a b hab k) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * ξ) := by
  have hmp := measurePreserving_mk_Ioo a b hab
  let e := addCircleToIntervalL2Equiv a b hab
  have h1' : intervalFourierBasisAux a b hab k = e (fourierBasis (T := 1) k) := by
    rw [← HilbertBasis.repr_symm_single (intervalFourierBasisAux a b hab) k]
    change (e.symm.trans (fourierBasis (T := 1)).repr).symm (lp.single 2 k (1 : ℂ)) = _
    apply (e.symm.trans (fourierBasis (T := 1)).repr).injective
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
      e.symm_apply_apply, HilbertBasis.repr_self]
  have happly : intervalFourierBasisAux a b hab k =
      Lp.compMeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ)) hmp (fourierBasis (T := 1) k) :=
    h1'.trans (congrFun (LinearIsometryEquiv.coe_ofSurjective _
      (surjective_compMeasurePreserving_Ioo a b hab)) (fourierBasis (T := 1) k))
  rw [happly]
  have hf_ae : ⇑(fourierBasis (T := 1) k) =ᵐ[AddCircle.haarAddCircle (T := 1)] @fourier 1 k := by
    rw [coe_fourierBasis]; exact coeFn_fourierLp 2 k
  filter_upwards [(Lp.coeFn_compMeasurePreserving (fourierBasis (T := 1) k) hmp).trans
    (hf_ae.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae)] with ξ hξ
  rw [hξ, Function.comp_apply, fourier_coe_apply]; simp

/-- The `ℤ`-indexed Fourier Hilbert basis on `(0, 1)` induced by `fourierBasis` on `AddCircle 1`. -/
def unitIntervalFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  intervalFourierBasisAux 0 1 (by norm_num)

/-- Almost-everywhere formula `ξ ↦ exp(2π i k ξ)` for `unitIntervalFourierBasis k` on `(0, 1)`. -/
theorem coeFn_unitIntervalFourierBasis (k : ℤ) :
    ⇑(unitIntervalFourierBasis k) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * ξ) :=
  coeFn_intervalFourierBasisAux 0 1 (by norm_num) k

/-- Diagonal lift of `unitIntervalFourierBasis` as a matrix-valued orthonormal basis on `(0, 1)`. -/
theorem isMatrixOrthonormalBasis_diag_unitIntervalFourierBasis :
    IsMatrixOrthonormalBasis (fun k : ℤ ↦ diagMatrixL2 2 (unitIntervalFourierBasis k)) :=
  IsMatrixOrthonormalBasis.diag_of_hilbertBasis 2 unitIntervalFourierBasis

/-- The `ℤ`-indexed Fourier Hilbert basis on `(1, 2)` induced by `fourierBasis` on `AddCircle 1`. -/
def shiftedFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (1 : ℝ) 2))) :=
  intervalFourierBasisAux 1 2 (by norm_num)

/-- Almost-everywhere formula `ξ ↦ exp(2π i k ξ)` for `shiftedFourierBasis k` on `(1, 2)`. -/
theorem coeFn_shiftedFourierBasis (k : ℤ) :
    ⇑(shiftedFourierBasis k) =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)]
      fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * ξ) :=
  coeFn_intervalFourierBasisAux 1 2 (by norm_num) k

/-- Diagonal lift of `shiftedFourierBasis` as a matrix-valued orthonormal basis on `(1, 2)`. -/
theorem isMatrixOrthonormalBasis_diag_shiftedFourierBasis :
    IsMatrixOrthonormalBasis (fun k : ℤ ↦ diagMatrixL2 2 (shiftedFourierBasis k)) :=
  IsMatrixOrthonormalBasis.diag_of_hilbertBasis 2 shiftedFourierBasis

private lemma memLp_real_smul {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}
    {m : G → ℝ} (hm : Measurable m) {C : ℝ} (hbd : ∀ x, |m x| ≤ C) (f : MatrixL2 G μ s r) :
    MemLp (fun x ↦ (m x : ℂ) • f x) 2 μ := by
  have hm_c := (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable (μ := μ)
  refine (Lp.memLp f).of_le_mul (c := C) (hm_c.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg (f x))

private lemma norm_toLp_le_of_ae_le_mul {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}
    {g : G → Matrix (Fin s) (Fin r) ℂ} (hg : MemLp g 2 μ) (f : MatrixL2 G μ s r)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C * ‖f x‖) : ‖hg.toLp g‖ ≤ C * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  let c : ℝ≥0 := Real.toNNReal C
  have hc_coe : (c : ℝ) = C := Real.coe_toNNReal C hC
  have hnn : ∀ᵐ x ∂μ, ‖g x‖₊ ≤ c * ‖f x‖₊ := by
    filter_upwards [hbd] with x hx
    exact NNReal.coe_le_coe.mp (by simpa [NNReal.coe_mul, hc_coe] using hx)
  have he := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hg.aestronglyMeasurable hnn 2
  have hfin : c • eLpNorm (⇑f) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top f).ne
  simpa [ENNReal.smul_def, ENNReal.toReal_mul, hc_coe] using ENNReal.toReal_mono hfin he

private def clampIoo (a b : ℝ) (m : ℝ → ℝ) (ξ : ℝ) : ℝ := if ξ ∈ Set.Ioo a b then m ξ else 0

private lemma measurable_clampIoo {a b : ℝ} {m : ℝ → ℝ} (hm : Measurable m) :
    Measurable (clampIoo a b m) := hm.piecewise measurableSet_Ioo measurable_const

private lemma abs_clampIoo_le {a b C : ℝ} {m : ℝ → ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ξ ∈ Set.Ioo a b, |m ξ| ≤ C) (ξ : ℝ) : |clampIoo a b m ξ| ≤ C := by
  dsimp only [clampIoo]; split_ifs with h; exacts [hbd ξ h, by simpa using hC]

private def intervalRealMulOp {s r : ℕ} (a b : ℝ) (m : ℝ → ℝ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ ξ ∈ Set.Ioo a b, |m ξ| ≤ C) :
    MatrixL2 ℝ (volume.restrict (Set.Ioo a b)) s r →L[ℂ]
      MatrixL2 ℝ (volume.restrict (Set.Ioo a b)) s r :=
  let hm' := measurable_clampIoo (a := a) (b := b) hm
  let hbd' := abs_clampIoo_le hC hbd
  let F (f : MatrixL2 ℝ (volume.restrict (Set.Ioo a b)) s r) :=
    (memLp_real_smul hm' hbd' f).toLp (fun x ↦ (clampIoo a b m x : ℂ) • f x)
  have hF (f) : ⇑(F f) =ᵐ[volume.restrict (Set.Ioo a b)] fun x ↦ (clampIoo a b m x : ℂ) • f x :=
    MemLp.coeFn_toLp (memLp_real_smul hm' hbd' f)
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun f g ↦ Lp.ext_iff.mpr <| by
        filter_upwards [hF (f + g), Lp.coeFn_add (F f) (F g), hF f, hF g, Lp.coeFn_add f g]
          with x hfg hadd hf hg hfg0
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg0, Pi.add_apply, smul_add]
      map_smul' := fun c f ↦ Lp.ext_iff.mpr <| by
        filter_upwards [hF (c • f), Lp.coeFn_smul c (F f), hF f, Lp.coeFn_smul c f]
          with x hcf hsmul hf hcf0
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hcf0, Pi.smul_apply,
          smul_comm (clampIoo a b m x : ℂ) c (f x)] }
    C fun f ↦ norm_toLp_le_of_ae_le_mul (memLp_real_smul hm' hbd' f) f hC
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd' x) (norm_nonneg (f x)))

private lemma coeFn_intervalRealMulOp {s r : ℕ} (a b : ℝ) (m : ℝ → ℝ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ ξ ∈ Set.Ioo a b, |m ξ| ≤ C)
    (f : MatrixL2 ℝ (volume.restrict (Set.Ioo a b)) s r) :
    ⇑(intervalRealMulOp a b m hm C hC hbd f) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun ξ ↦ (m ξ : ℂ) • f ξ := by
  have happly : intervalRealMulOp a b m hm C hC hbd f =
      (memLp_real_smul (measurable_clampIoo hm) (abs_clampIoo_le hC hbd) f).toLp
        (fun x ↦ (clampIoo a b m x : ℂ) • f x) := rfl
  rw [happly]
  filter_upwards [MemLp.coeFn_toLp (memLp_real_smul (measurable_clampIoo hm)
    (abs_clampIoo_le hC hbd) f), ae_restrict_mem measurableSet_Ioo] with ξ hξ hmem
  simpa only [clampIoo, hmem, ↓reduceIte] using hξ

private lemma isPositive_and_adj_intervalRealMulOp {s r : ℕ} (a b : ℝ) (m : ℝ → ℝ)
    (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ ξ ∈ Set.Ioo a b, |m ξ| ≤ C)
    (hnonneg : ∀ ξ ∈ Set.Ioo a b, 0 ≤ m ξ) :
    (intervalRealMulOp (s := s) (r := r) a b m hm C hC hbd).IsPositive ∧
      IsMatrixAdjointable (intervalRealMulOp (s := s) (r := r) a b m hm C hC hbd) := by
  set T := intervalRealMulOp (s := s) (r := r) a b m hm C hC hbd
  have hmi : ∀ f g, matrixInner (T f) g = matrixInner f (T g) := fun f g ↦ by
    rw [matrixInner_def, matrixInner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_intervalRealMulOp a b m hm C hC hbd f,
      coeFn_intervalRealMulOp a b m hm C hC hbd g] with ξ hf hg
    rw [hf, hg, Matrix.smul_mul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul]
  have hadj_eq : T† = T := by
    ext1 g; refine ext_inner_left ℂ fun f ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← trace_matrixInner g (T f),
      ← trace_matrixInner (T g) f, hmi]
  refine ⟨ContinuousLinearMap.isPositive_def'.mpr ⟨by rw [IsSelfAdjoint, star_eq_adjoint, hadj_eq],
    fun f ↦ ?_⟩, fun f g ↦ by rw [hadj_eq, hmi]⟩
  change 0 ≤ RCLike.re ⟪T f, f⟫_ℂ
  have hre := (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner (T f) f)
  simp only [RCLike.reCLM_apply] at hre
  rw [L2.inner_def, ← hre]; refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_intervalRealMulOp a b m hm C hC hbd f,
    ae_restrict_mem measurableSet_Ioo] with ξ hx hmem
  simp only [Pi.zero_apply]; rw [hx, inner_smul_left, Complex.conj_ofReal]
  change 0 ≤ ((m ξ : ℂ) * ⟪f ξ, f ξ⟫_ℂ).re
  rw [Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  exact mul_nonneg (hnonneg ξ hmem) (sq_nonneg _)

private lemma injective_of_selfAdjoint_surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hUsa : IsSelfAdjoint U) (hsurj : Function.Surjective U) : Function.Injective U := by
  intro x₁ x₂ hx
  have hsub : U (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
  obtain ⟨z, hz⟩ := hsurj (x₁ - x₂)
  have h0 : ⟪x₁ - x₂, x₁ - x₂⟫_ℂ = 0 := by
    calc
      ⟪x₁ - x₂, x₁ - x₂⟫_ℂ = ⟪x₁ - x₂, U z⟫_ℂ := by rw [hz]
      _ = ⟪(U†) (x₁ - x₂), z⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left U z _).symm
      _ = ⟪U (x₁ - x₂), z⟫_ℂ := by rw [hUsa.adjoint_eq]
      _ = 0 := by rw [hsub, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-! #### 4A. Position Operators on `(0, 1)` and Counterexamples -/

/-- Position operator `f ↦ (ξ ↦ ξ • f ξ)` on `(0, 1)`. -/
def posOpZeroOne : MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2 →L[ℂ]
    MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2 :=
  intervalRealMulOp 0 1 id measurable_id 1 zero_le_one fun ξ h ↦ by
    rw [id, abs_of_pos h.1]; exact h.2.le

/-- Almost-everywhere evaluation `(posOpZeroOne f) ξ = (ξ : ℂ) • f ξ` on `(0, 1)`. -/
theorem coeFn_posOpZeroOne (f : MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2) :
    ⇑(posOpZeroOne f) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun ξ : ℝ ↦ (ξ : ℂ) • f ξ :=
  coeFn_intervalRealMulOp 0 1 id measurable_id 1 zero_le_one _ f

/-- Square-root position operator `f ↦ (ξ ↦ √ξ • f ξ)` on `(0, 1)`. -/
def sqrtPosOpZeroOne : MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2 →L[ℂ]
    MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2 :=
  intervalRealMulOp 0 1 Real.sqrt Real.continuous_sqrt.measurable 1 zero_le_one fun ξ h ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ξ)]; exact Real.sqrt_le_one.mpr h.2.le

/-- Almost-everywhere evaluation `(sqrtPosOpZeroOne f) ξ = (Real.sqrt ξ : ℂ) • f ξ` on `(0, 1)`. -/
theorem coeFn_sqrtPosOpZeroOne (f : MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2) :
    ⇑(sqrtPosOpZeroOne f) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun ξ : ℝ ↦ (Real.sqrt ξ : ℂ) • f ξ :=
  coeFn_intervalRealMulOp 0 1 Real.sqrt Real.continuous_sqrt.measurable 1 zero_le_one _ f

/-- `posOpZeroOne` is a positive operator. -/
theorem isPositive_posOpZeroOne : posOpZeroOne.IsPositive :=
  (isPositive_and_adj_intervalRealMulOp 0 1 id measurable_id 1 zero_le_one _ fun _ h ↦ h.1.le).1

/-- `posOpZeroOne` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_posOpZeroOne : IsMatrixAdjointable posOpZeroOne :=
  (isPositive_and_adj_intervalRealMulOp 0 1 id measurable_id 1 zero_le_one _ fun _ h ↦ h.1.le).2

/-- `sqrtPosOpZeroOne` is a positive operator. -/
theorem isPositive_sqrtPosOpZeroOne : sqrtPosOpZeroOne.IsPositive :=
  (isPositive_and_adj_intervalRealMulOp 0 1 Real.sqrt Real.continuous_sqrt.measurable 1
    zero_le_one _ fun ξ _ ↦ Real.sqrt_nonneg ξ).1

/-- `sqrtPosOpZeroOne` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_sqrtPosOpZeroOne : IsMatrixAdjointable sqrtPosOpZeroOne :=
  (isPositive_and_adj_intervalRealMulOp 0 1 Real.sqrt Real.continuous_sqrt.measurable 1
    zero_le_one _ fun ξ _ ↦ Real.sqrt_nonneg ξ).2

/-- The square of `sqrtPosOpZeroOne` equals `posOpZeroOne`. -/
@[simp, grind =]
theorem sqrtPosOpZeroOne_sq : sqrtPosOpZeroOne ^ 2 = posOpZeroOne := by
  ext1 f; rw [sq, mul_apply_eq_comp, Lp.ext_iff]
  filter_upwards [coeFn_sqrtPosOpZeroOne (sqrtPosOpZeroOne f), coeFn_sqrtPosOpZeroOne f,
    coeFn_posOpZeroOne f, ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 h3 hmem
  rw [h1, h2, h3, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hmem.1.le]

attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal in
/-- `sqrtPosOpZeroOne` coincides with `CFC.sqrt posOpZeroOne`. -/
theorem sqrtPosOpZeroOne_eq_cfcSqrt : sqrtPosOpZeroOne = CFC.sqrt posOpZeroOne :=
  eq_cfcSqrt_of_isPositive_sq_eq isPositive_posOpZeroOne
    isPositive_sqrtPosOpZeroOne sqrtPosOpZeroOne_sq

private lemma vanishing_mul_counterexample
    {U : MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2 →L[ℂ]
      MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2}
    (hU_pos : U.IsPositive) (hU_adj : IsMatrixAdjointable U) {m : ℝ → ℝ}
    (hm : ∀ f, ⇑(U f) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun ξ ↦ (m ξ : ℂ) • f ξ)
    (hvanish : ∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, |m ξ| ≤ ε) :
    ¬ IsMatrixFrame (fun k : ℤ ↦ U (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ IsMatrixRieszBasis (fun k : ℤ ↦ U (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ Function.Bijective U ∧ ¬ Function.Surjective U := by
  have hnf : ¬ IsMatrixFrame (fun k : ℤ ↦ U (diagMatrixL2 2 (unitIntervalFourierBasis k))) := by
    rintro ⟨A, B, hA, -, hbd⟩
    let μ01 := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    have hε : 0 < Real.sqrt (A / 2) := Real.sqrt_pos.mpr (half_pos hA)
    obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ_bd⟩ := hvanish (Real.sqrt (A / 2)) hε
    have hμ_apply : μ01 (Set.Ioo 0 δ) = ENNReal.ofReal δ := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ1.le), Real.volume_Ioo, sub_zero]
    have hfin : μ01 (Set.Ioo 0 δ) ≠ ⊤ := hμ_apply ▸ ENNReal.ofReal_ne_top
    let φ : Lp ℂ 2 μ01 := indicatorConstLp 2 measurableSet_Ioo hfin (1 : ℂ)
    let f : MatrixL2 ℝ μ01 2 2 := matrixSingleLpCLM 0 0 φ
    have hφ_pos : 0 < ‖φ‖ := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Measure.real,
        hμ_apply, ENNReal.toReal_ofReal hδ0.le, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_pos.mpr hδ0
    have hf_pos : 0 < ‖f‖ := hφ_pos.trans_le <| by
      simpa [f, matrixL2EntryEquiv_apply] using
        Matrix.norm_apply_le_frobenius_norm (matrixL2EntryEquiv f) 0 0
    have hae_bd : ∀ᵐ ξ ∂μ01, ‖(U f) ξ‖ ≤ Real.sqrt (A / 2) * ‖f ξ‖ := by
      filter_upwards [hm f, coeFn_matrixSingleLpCLM (s := 2) (r := 2) 0 0 φ,
        indicatorConstLp_coeFn (s := Set.Ioo (0 : ℝ) δ) (p := 2) (μ := μ01)
          (hs := measurableSet_Ioo) (hμs := hfin) (c := (1 : ℂ))] with ξ hUf hfξ hφξ
      rw [hUf, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : ξ ∈ Set.Ioo (0 : ℝ) δ
      · exact mul_le_mul_of_nonneg_right (hδ_bd ξ hx) (norm_nonneg (f ξ))
      · have hf0 : f ξ = 0 := by
          rw [hfξ, hφξ, Set.indicator_of_notMem hx]; ext i j; simp [Matrix.single]
        simp [hf0]
    have hnorm_le : ‖U f‖ ≤ Real.sqrt (A / 2) * ‖f‖ := by
      have h1 := norm_toLp_le_of_ae_le_mul (Lp.memLp (U f)) f hε.le hae_bd
      rwa [Lp.toLp_coeFn (U f) (Lp.memLp (U f))] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow, Real.sq_sqrt (half_pos hA).le] at hsq
    have hUsa : U† = U := hU_pos.isSelfAdjoint.adjoint_eq
    have heq : ∀ k : ℤ, matrixInner f (U (diagMatrixL2 2 (unitIntervalFourierBasis k))) =
        matrixInner (U f) (diagMatrixL2 2 (unitIntervalFourierBasis k)) := fun k ↦ by
      rw [← matrixInner_conjTranspose f, hU_adj _ f, hUsa, matrixInner_conjTranspose]
    have htsum : (∑' k : ℤ,
        ‖matrixInner f (U (diagMatrixL2 2 (unitIntervalFourierBasis k)))‖ ^ 2) = ‖U f‖ ^ 2 := by
      simp_rw [heq]
      exact isMatrixOrthonormalBasis_diag_unitIntervalFourierBasis.tsum_norm_matrixInner_sq (U f)
    have hle := (hbd f).2.1; rw [htsum] at hle
    nlinarith [sq_pos_of_pos hf_pos]
  have hnr : ¬ IsMatrixRieszBasis (fun k : ℤ ↦ U (diagMatrixL2 2 (unitIntervalFourierBasis k))) :=
    fun hR ↦ hnf hR.isMatrixFrame
  have hnb : ¬ Function.Bijective U := fun hbij ↦
    hnr (isMatrixOrthonormalBasis_diag_unitIntervalFourierBasis.isMatrixRieszBasis_map hbij hU_adj)
  exact ⟨hnf, hnr, hnb, fun hs ↦ hnb ⟨injective_of_selfAdjoint_surjective hU_pos.isSelfAdjoint hs,
    hs⟩⟩

private lemma posOpZeroOne_counterexample :
    ¬ IsMatrixFrame (fun k : ℤ ↦ posOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ IsMatrixRieszBasis
        (fun k : ℤ ↦ posOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ Function.Bijective posOpZeroOne ∧ ¬ Function.Surjective posOpZeroOne :=
  vanishing_mul_counterexample isPositive_posOpZeroOne isMatrixAdjointable_posOpZeroOne
    coeFn_posOpZeroOne fun ε hε ↦ ⟨min (1 / 2) ε,
      ⟨lt_min (by norm_num) hε, min_lt_of_left_lt (by norm_num)⟩,
      fun _ hξ ↦ (abs_of_pos hξ.1).trans_le (hξ.2.le.trans (min_le_right _ _))⟩

/-- The image of the diagonal Fourier basis on `(0, 1)` under `posOpZeroOne` is not a frame. -/
theorem not_isMatrixFrame_posOpZeroOne :
    ¬ IsMatrixFrame (fun k : ℤ ↦ posOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) :=
  posOpZeroOne_counterexample.1

/-- The image of the diagonal Fourier basis on `(0, 1)` under `posOpZeroOne` is not a Riesz
basis. -/
theorem not_isMatrixRieszBasis_posOpZeroOne :
    ¬ IsMatrixRieszBasis (fun k : ℤ ↦ posOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) :=
  posOpZeroOne_counterexample.2.1

/-- `posOpZeroOne` is not bijective on `MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2`. -/
theorem not_bijective_posOpZeroOne : ¬ Function.Bijective posOpZeroOne :=
  posOpZeroOne_counterexample.2.2.1

/-- `posOpZeroOne` is not surjective on `MatrixL2 ℝ (volume.restrict (Set.Ioo (0 : ℝ) 1)) 2 2`. -/
theorem not_surjective_posOpZeroOne : ¬ Function.Surjective posOpZeroOne :=
  posOpZeroOne_counterexample.2.2.2

private lemma sqrtPosOpZeroOne_counterexample :
    ¬ IsMatrixFrame (fun k : ℤ ↦ sqrtPosOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ IsMatrixRieszBasis
        (fun k : ℤ ↦ sqrtPosOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) ∧
      ¬ Function.Bijective sqrtPosOpZeroOne ∧ ¬ Function.Surjective sqrtPosOpZeroOne :=
  vanishing_mul_counterexample isPositive_sqrtPosOpZeroOne isMatrixAdjointable_sqrtPosOpZeroOne
    coeFn_sqrtPosOpZeroOne fun ε hε ↦ ⟨min (1 / 2) (ε ^ 2),
      ⟨lt_min (by norm_num) (sq_pos_of_pos hε), min_lt_of_left_lt (by norm_num)⟩, fun ξ hξ ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg ξ)]
        exact (Real.sqrt_le_sqrt (hξ.2.le.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq hε.le)⟩

/-- The image of the diagonal Fourier basis on `(0, 1)` under `sqrtPosOpZeroOne` is not a frame. -/
theorem not_isMatrixFrame_sqrtPosOpZeroOne :
    ¬ IsMatrixFrame
      (fun k : ℤ ↦ sqrtPosOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) :=
  sqrtPosOpZeroOne_counterexample.1

/-- The image of the diagonal Fourier basis on `(0, 1)` under `sqrtPosOpZeroOne` is not a Riesz
basis. -/
theorem not_isMatrixRieszBasis_sqrtPosOpZeroOne :
    ¬ IsMatrixRieszBasis
      (fun k : ℤ ↦ sqrtPosOpZeroOne (diagMatrixL2 2 (unitIntervalFourierBasis k))) :=
  sqrtPosOpZeroOne_counterexample.2.1

/-- `sqrtPosOpZeroOne` is not bijective on `(0, 1)`. -/
theorem not_bijective_sqrtPosOpZeroOne : ¬ Function.Bijective sqrtPosOpZeroOne :=
  sqrtPosOpZeroOne_counterexample.2.2.1

/-- `sqrtPosOpZeroOne` is not surjective on `(0, 1)`. -/
theorem not_surjective_sqrtPosOpZeroOne : ¬ Function.Surjective sqrtPosOpZeroOne :=
  sqrtPosOpZeroOne_counterexample.2.2.2

/-! #### 4B. Repaired Position Operators and Riesz Bases on `(1, 2)` -/

/-- Shifted position operator `f ↦ (ξ ↦ ξ • f ξ)` on `(1, 2)`. -/
def posOpOneTwo : MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2 →L[ℂ]
    MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2 :=
  intervalRealMulOp 1 2 id measurable_id 2 zero_le_two fun ξ h ↦ by
    rw [id, abs_of_pos (zero_lt_one.trans h.1)]; exact h.2.le

/-- Almost-everywhere evaluation `(posOpOneTwo f) ξ = (ξ : ℂ) • f ξ` on `(1, 2)`. -/
theorem coeFn_posOpOneTwo (f : MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2) :
    ⇑(posOpOneTwo f) =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] fun ξ : ℝ ↦ (ξ : ℂ) • f ξ :=
  coeFn_intervalRealMulOp 1 2 id measurable_id 2 zero_le_two _ f

/-- Square-root position operator `f ↦ (ξ ↦ √ξ • f ξ)` on `(1, 2)`. -/
def sqrtPosOpOneTwo : MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2 →L[ℂ]
    MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2 :=
  intervalRealMulOp 1 2 Real.sqrt Real.continuous_sqrt.measurable 2 zero_le_two fun ξ h ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ξ)]
    have h4 : ξ ≤ 2 ^ 2 := by linarith [h.2]
    exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq zero_le_two)

/-- Almost-everywhere evaluation `(sqrtPosOpOneTwo f) ξ = (Real.sqrt ξ : ℂ) • f ξ` on `(1, 2)`. -/
theorem coeFn_sqrtPosOpOneTwo (f : MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2) :
    ⇑(sqrtPosOpOneTwo f) =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)]
      fun ξ : ℝ ↦ (Real.sqrt ξ : ℂ) • f ξ :=
  coeFn_intervalRealMulOp 1 2 Real.sqrt Real.continuous_sqrt.measurable 2 zero_le_two _ f

/-- `posOpOneTwo` is a positive operator. -/
theorem isPositive_posOpOneTwo : posOpOneTwo.IsPositive :=
  (isPositive_and_adj_intervalRealMulOp 1 2 id measurable_id 2 zero_le_two _
    fun _ h ↦ (zero_lt_one.trans h.1).le).1

/-- `posOpOneTwo` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_posOpOneTwo : IsMatrixAdjointable posOpOneTwo :=
  (isPositive_and_adj_intervalRealMulOp 1 2 id measurable_id 2 zero_le_two _
    fun _ h ↦ (zero_lt_one.trans h.1).le).2

/-- `sqrtPosOpOneTwo` is a positive operator. -/
theorem isPositive_sqrtPosOpOneTwo : sqrtPosOpOneTwo.IsPositive :=
  (isPositive_and_adj_intervalRealMulOp 1 2 Real.sqrt Real.continuous_sqrt.measurable 2
    zero_le_two _ fun ξ _ ↦ Real.sqrt_nonneg ξ).1

/-- `sqrtPosOpOneTwo` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_sqrtPosOpOneTwo : IsMatrixAdjointable sqrtPosOpOneTwo :=
  (isPositive_and_adj_intervalRealMulOp 1 2 Real.sqrt Real.continuous_sqrt.measurable 2
    zero_le_two _ fun ξ _ ↦ Real.sqrt_nonneg ξ).2

/-- The square of `sqrtPosOpOneTwo` equals `posOpOneTwo`. -/
@[simp, grind =]
theorem sqrtPosOpOneTwo_sq : sqrtPosOpOneTwo ^ 2 = posOpOneTwo := by
  ext1 f; rw [sq, mul_apply_eq_comp, Lp.ext_iff]
  filter_upwards [coeFn_sqrtPosOpOneTwo (sqrtPosOpOneTwo f), coeFn_sqrtPosOpOneTwo f,
    coeFn_posOpOneTwo f, ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 h3 hmem
  rw [h1, h2, h3, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (zero_lt_one.trans hmem.1).le]

attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal in
/-- `sqrtPosOpOneTwo` coincides with `CFC.sqrt posOpOneTwo`. -/
theorem sqrtPosOpOneTwo_eq_cfcSqrt : sqrtPosOpOneTwo = CFC.sqrt posOpOneTwo :=
  eq_cfcSqrt_of_isPositive_sq_eq isPositive_posOpOneTwo
    isPositive_sqrtPosOpOneTwo sqrtPosOpOneTwo_sq

/-- `posOpOneTwo` is bijective on `MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2`. -/
theorem bijective_posOpOneTwo : Function.Bijective posOpOneTwo := by
  have habs_inv : ∀ ξ ∈ Set.Ioo (1 : ℝ) 2, |ξ⁻¹| ≤ 1 := fun ξ h ↦ by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans h.1))]; exact inv_le_one_of_one_le₀ h.1.le
  let invOp := intervalRealMulOp (s := 2) (r := 2) 1 2 Inv.inv measurable_inv 1 zero_le_one habs_inv
  refine Function.bijective_iff_has_inverse.mpr ⟨invOp, fun f ↦ Lp.ext_iff.mpr ?_,
    fun f ↦ Lp.ext_iff.mpr ?_⟩
  · filter_upwards [coeFn_intervalRealMulOp 1 2 Inv.inv measurable_inv 1 zero_le_one habs_inv
        (posOpOneTwo f), coeFn_posOpOneTwo f, ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 hmem
    rw [h1, h2, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hmem.1).ne'), one_smul]
  · filter_upwards [coeFn_posOpOneTwo (invOp f),
      coeFn_intervalRealMulOp 1 2 Inv.inv measurable_inv 1 zero_le_one habs_inv f,
      ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 hmem
    rw [h1, h2, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hmem.1).ne'), one_smul]

attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal in
/-- `sqrtPosOpOneTwo` is bijective on `MatrixL2 ℝ (volume.restrict (Set.Ioo (1 : ℝ) 2)) 2 2`. -/
theorem bijective_sqrtPosOpOneTwo : Function.Bijective sqrtPosOpOneTwo :=
  sqrtPosOpOneTwo_eq_cfcSqrt ▸ bijective_cfcSqrt_of_bijective
    isPositive_posOpOneTwo bijective_posOpOneTwo

/-- On `(1, 2)`, the image of the diagonal Fourier basis under `posOpOneTwo` is a Riesz basis. -/
theorem isMatrixRieszBasis_posOpOneTwo :
    IsMatrixRieszBasis (fun k : ℤ ↦ posOpOneTwo (diagMatrixL2 2 (shiftedFourierBasis k))) :=
  isMatrixOrthonormalBasis_diag_shiftedFourierBasis.isMatrixRieszBasis_map
    bijective_posOpOneTwo isMatrixAdjointable_posOpOneTwo

/-- On `(1, 2)`, the image of the diagonal Fourier basis under `sqrtPosOpOneTwo` is a Riesz
basis. -/
theorem isMatrixRieszBasis_sqrtPosOpOneTwo :
    IsMatrixRieszBasis (fun k : ℤ ↦ sqrtPosOpOneTwo (diagMatrixL2 2 (shiftedFourierBasis k))) :=
  isMatrixOrthonormalBasis_diag_shiftedFourierBasis.isMatrixRieszBasis_map
    bijective_sqrtPosOpOneTwo isMatrixAdjointable_sqrtPosOpOneTwo

end IntervalFourierAndMultipliers

/-! ### 5. Vanishing-Numerator Boundary Witnesses for Rescaled Unitary Formulas -/

section NormRescalingCounterexamples
attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal

private lemma not_isMatrixRieszBasis_zero_family :
    ¬ IsMatrixRieszBasis (fun _ : ℕ ↦ (0 : MatrixL2 ℝ volume 2 2)) := by
  intro hR
  obtain ⟨A, B, hA, -, hbd⟩ := hR.isMatrixFrame
  let f : MatrixL2 ℝ volume 2 2 := realDiagMatrixOrthonormalBasis 0
  have hf_sq : ‖f‖ ^ 2 = 2 := by
    rw [← re_trace_matrixInner_self, isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis.1 0]
    simp
  have hle := (hbd f).2.1
  simp only [matrixInner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, hf_sq] at hle
  linarith

/-- At `T = 0`, the unnormalized operator numerator `T + I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2)`
vanishes identically, so no scalar normalization maps `realDiagMatrixOrthonormalBasis` to a
matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_thsa2_at_zero :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 0
    IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨by rw [IsSelfAdjoint, star_eq_adjoint]; exact map_zero _,
    isMatrixAdjointable_zero, ?_⟩
  simpa [T] using not_isMatrixRieszBasis_zero_family

/-- At `T = 0`, the unnormalized operator numerator `T - I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2)`
vanishes identically, so no scalar normalization maps `realDiagMatrixOrthonormalBasis` to a
matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_thsa2_sub_at_zero :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 0
    IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨by rw [IsSelfAdjoint, star_eq_adjoint]; exact map_zero _,
    isMatrixAdjointable_zero, ?_⟩
  simpa [T] using not_isMatrixRieszBasis_zero_family

/-- At `T = 1`, the unnormalized operator numerator
`T - T† - CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2)` of `Ω₃` vanishes identically, so no scalar
normalization maps `realDiagMatrixOrthonormalBasis` to a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_clarefii_omega3_at_one :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 1
    Function.Bijective T ∧ IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((-Complex.I / (‖T - T†‖ : ℂ)) •
        (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨Function.bijective_id, IsSelfAdjoint.one _, isMatrixAdjointable_one, ?_⟩
  simpa [T, ContinuousLinearMap.adjoint_one] using not_isMatrixRieszBasis_zero_family

/-- At `T = 1`, the unnormalized operator numerator
`T - T† + CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2)` of `Ω₄` vanishes identically, so no scalar
normalization maps `realDiagMatrixOrthonormalBasis` to a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_clarefii_omega4_at_one :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 1
    Function.Bijective T ∧ IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((-Complex.I / (‖T - T†‖ : ℂ)) •
        (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨Function.bijective_id, IsSelfAdjoint.one _, isMatrixAdjointable_one, ?_⟩
  simpa [T, ContinuousLinearMap.adjoint_one] using not_isMatrixRieszBasis_zero_family

private lemma bijective_I_smul_one :
    Function.Bijective (Complex.I • (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(-Complex.I) • (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2),
      fun f ↦ by simp [smul_smul], fun f ↦ by simp [smul_smul]⟩

private lemma add_adjoint_I_smul_one :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := Complex.I • 1
    T + T† = 0 := by
  intro T; simp [T, map_smulₛₗ, ContinuousLinearMap.adjoint_one]

/-- At `T = I • 1`, the unnormalized operator numerator
`T + T† + I • CFC.sqrt (‖T + T†‖ ^ 2 • 1 - (T + T†) ^ 2)` of `Ω₁` vanishes identically, so no
scalar normalization maps `realDiagMatrixOrthonormalBasis` to a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_clarefii_omega1_at_I :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := Complex.I • 1
    Function.Bijective T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T + T†‖ : ℂ)) •
        (T + T† + Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨bijective_I_smul_one, isMatrixAdjointable_one.smul Complex.I, ?_⟩
  have hsum : T + T† = 0 := add_adjoint_I_smul_one
  simpa [hsum] using not_isMatrixRieszBasis_zero_family

/-- At `T = I • 1`, the unnormalized operator numerator
`T + T† - I • CFC.sqrt (‖T + T†‖ ^ 2 • 1 - (T + T†) ^ 2)` of `Ω₂` vanishes identically, so no
scalar normalization maps `realDiagMatrixOrthonormalBasis` to a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_clarefii_omega2_at_I :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := Complex.I • 1
    Function.Bijective T ∧ IsMatrixAdjointable T ∧ ¬ IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T + T†‖ : ℂ)) •
        (T + T† - Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2)))
        (realDiagMatrixOrthonormalBasis k)) := by
  intro T; refine ⟨bijective_I_smul_one, isMatrixAdjointable_one.smul Complex.I, ?_⟩
  have hsum : T + T† = 0 := add_adjoint_I_smul_one
  simpa [hsum] using not_isMatrixRieszBasis_zero_family

end NormRescalingCounterexamples

end Papers.arxiv_2410_09446

end
