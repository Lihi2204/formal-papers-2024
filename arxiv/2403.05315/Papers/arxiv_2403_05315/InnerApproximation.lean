module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v2, https://arxiv.org/abs/2403.05315v2, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05315.ChebyshevPrelims
public import Papers.arxiv_2403_05315.QmiSets

import PaperLib.Analysis.Matrix.CompactSVD
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Inner-Ball Approximations and Affine-Hull Inradii of QMI-Induced Matrix Sets

Develops closed-form formulas for the largest unitarily invariant norm ball contained inside the
affine hull of a two-sided matrix contraction image `{L * S * R | S * Sᵀ ≤ 1}`, a strict
quadratic matrix inequality (QMI) set `qmiSet q p M`, and a two-sided linear transformation
`{ΘL * Z * ΘR | Z ∈ qmiSet q p M}`. Includes compiling sharpness counterexamples for the
singleton-collapse boundary cases alongside positive non-vacuity and empty-interior witnesses.

## Main declarations

- **Affine hull and inner-ball characterization for two-sided contractions**:
  `Matrix.aff_twoSidedContraction_eq_range`,
  `Matrix.affineSpan_twoSidedContraction_nontrivial`, `Matrix.lem_ball_in`,
  `Matrix.isGreatest_inradius_twoSidedContraction`,
  `Matrix.seminormInradius_twoSidedContraction`.
- **Affine-hull inradius of strict QMI-induced sets**:
  `Matrix.minNonzeroSingularValue_inv_cfc_sqrt_eq_singularValues_sub_one`,
  `Matrix.th_2_isGreatest`, `Matrix.th_2`, `Matrix.th_2_of_isNormalized`.
- **Affine-hull inradius of two-sided QMI images**:
  `Matrix.prop_3_7_rad_in_isGreatest`, `Matrix.prop_3_7_rad_in`,
  `Matrix.prop_3_7_rad_in_of_isNormalized`.
- **Singleton-collapse counterexamples**:
  `Matrix.exists_counterexample_lem_ball_in`,
  `Matrix.exists_counterexample_th_2`,
  `Matrix.exists_counterexample_prop_3_7_rad_in`.
- **Concrete positive and empty-interior witnesses**:
  `Matrix.seminormInradius_ellipsoidPi_opSeminorm`,
  `Matrix.singularSchurInradiusPi`, `Matrix.singularSchurInradiusPi_def`,
  `Matrix.singularSchurInradiusPi_mem_piSetStrict`,
  `Matrix.seminormInradius_singularSchurInradiusPi_opSeminorm`,
  `Matrix.seminormInradius_ellipseInR3_opSeminorm`.

## Source correspondence

Formalizes the inner-ball approximation results in Section 3 (lines 600–758) of A. Shakouri,
H. J. van Waarde, and M. K. Camlibel, *Chebyshev centers and radii for sets induced by quadratic
matrix inequalities* (`arXiv:2403.05315`, `sn-article.tex`):

- `\label{lem:ball_in}` (`\label{eq:lem:ball_in}`): `Matrix.aff_twoSidedContraction_eq_range`,
  `Matrix.lem_ball_in`, `Matrix.isGreatest_inradius_twoSidedContraction`,
  `Matrix.seminormInradius_twoSidedContraction`.
- `\label{th:2}`: `Matrix.minNonzeroSingularValue_inv_cfc_sqrt_eq_singularValues_sub_one`,
  `Matrix.th_2_isGreatest`, `Matrix.th_2`, `Matrix.th_2_of_isNormalized`.
- `\label{prop:3.7}` eq. (16) (`\label{eq:prop:3.7-4}`): `Matrix.prop_3_7_rad_in_isGreatest`,
  `Matrix.prop_3_7_rad_in`, `Matrix.prop_3_7_rad_in_of_isNormalized`.
- Figure 3 ellipsoid and lower-dimensional ellipse examples (line 624):
  `Matrix.seminormInradius_ellipsoidPi_opSeminorm`,
  `Matrix.seminormInradius_singularSchurInradiusPi_opSeminorm`,
  `Matrix.seminormInradius_ellipseInR3_opSeminorm`.
-/

@[expose] public section

noncomputable section

open Module Set
open scoped InnerProductSpace MatrixOrder Pointwise

namespace Papers.arxiv_2403_05315

open Metric TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### 1. Affine Hull and Inner-Ball Characterization for Two-Sided Contractions -/

section TwoSidedContractions

private lemma zero_mem_contractionSet {p q : ℕ} :
    (0 : Matrix (Fin p) (Fin q) ℝ) ∈ {S : Matrix (Fin p) (Fin q) ℝ | S * Sᵀ ≤ 1} := by
  rw [Set.mem_ofPred_eq, Matrix.zero_mul, Matrix.le_iff, sub_zero]
  exact PosSemidef.one

private lemma mul_vecMulVec_mul {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (u : Fin p → ℝ) (v : Fin q → ℝ) (R : Matrix (Fin q) (Fin r) ℝ) :
    L * vecMulVec u v * R = vecMulVec (L *ᵥ u) (Rᵀ *ᵥ v) := by
  ext i m
  rw [mul_vecMulVec, Matrix.mul_apply, vecMulVec_apply]
  simp only [vecMulVec_apply, mul_assoc, ← Finset.mul_sum, mulVec, dotProduct, transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (v k) (R k m)

private lemma toMatrixSeminorm_eq_zero_of_forall {l r : ℕ}
    {N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l))}
    (hN : ∀ A, N A = 0 → A = 0) :
    ∀ X : Matrix (Fin l) (Fin r) ℝ, N.toMatrixSeminorm X = 0 → X = 0 :=
  fun X hX ↦ Matrix.toEuclideanLin.injective <| by
    rw [map_zero]
    exact hN X.toEuclideanLin
      (by rwa [TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply] at hX)

private lemma first_comp_minDimEquiv (l r : ℕ) :
    ((fun i : Fin (min l r) ↦ if i.1 = 0 then (1 : ℝ) else 0) ∘ minDimEquiv l r) =
      fun i ↦ if i.1 = 0 then 1 else 0 :=
  funext fun _ ↦ rfl

private lemma matrixGauge_first_eq_one_of_isNormalized {l r : ℕ}
    {N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l))} (hN : IsNormalized N) :
    matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) = 1 := by
  rw [matrixGauge_apply, first_comp_minDimEquiv]
  exact (isNormalized_def N).mp hN |>.2

private lemma toMatrixSeminorm_vecMulVec_of_dotProduct_eq_one {l r : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l)))
    {u : Fin l → ℝ} {v : Fin r → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    N.toMatrixSeminorm (vecMulVec u v) =
      matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) := by
  have hl : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
    subst hl0; linarith [show u ⬝ᵥ u = 0 by simp [dotProduct]]
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; linarith [show v ⬝ᵥ v = 0 by simp [dotProduct]]
  have hdim : 0 < min (finrank ℝ (EuclideanSpace ℝ (Fin r)))
      (finrank ℝ (EuclideanSpace ℝ (Fin l))) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using lt_min hr hl
  have hortho_u : Orthonormal ℝ (fun _ : Fin 1 ↦ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin l))) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simpa only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      mul_comm] using hu
  have hortho_v : Orthonormal ℝ (fun _ : Fin 1 ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r))) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simpa only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      mul_comm] using hv
  let f₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin r)) ⟨0, hdim.trans_le (min_le_left _ _)⟩
  let e₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin l)) ⟨0, hdim.trans_le (min_le_right _ _)⟩
  have hortho_f₀ : Orthonormal ℝ (fun _ : Fin 1 ↦ f₀) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [f₀]
  have hortho_e₀ : Orthonormal ℝ (fun _ : Fin 1 ↦ e₀) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [e₀]
  have hlin : (vecMulVec u v).toEuclideanLin =
      LinearMap.diagonalSum ℝ (fun _ : Fin 1 ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r)))
        (fun _ : Fin 1 ↦ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin l))) (fun _ ↦ 1) := by
    ext x i
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, vecMulVec_apply,
      LinearMap.diagonalSum_apply, Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id_eq, one_smul,
      PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have horbit := LinearMap.diagonalSum_mem_twoSidedUnitaryOrbit
    hortho_f₀ hortho_v hortho_e₀ hortho_u (fun _ : Fin 1 ↦ (1 : ℝ))
  have hN_eq : N (vecMulVec u v).toEuclideanLin =
      N (InnerProductSpace.rankOne ℝ e₀ f₀).toLinearMap := by
    rw [hlin, N.map_eq_of_mem_twoSidedUnitaryOrbit horbit, LinearMap.diagonalSum_def,
      Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id_eq, one_smul]
  have hgauge : N.gauge (fun i ↦ if i.1 = 0 then 1 else 0) =
      N (InnerProductSpace.rankOne ℝ e₀ f₀).toLinearMap := by
    let vf := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin r)) ∘
      Fin.castLE (min_le_left (finrank ℝ (EuclideanSpace ℝ (Fin r)))
        (finrank ℝ (EuclideanSpace ℝ (Fin l))))
    let wf := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin l)) ∘
      Fin.castLE (min_le_right (finrank ℝ (EuclideanSpace ℝ (Fin r)))
        (finrank ℝ (EuclideanSpace ℝ (Fin l))))
    have hvf : Orthonormal ℝ vf :=
      (stdOrthonormalBasis ℝ _).orthonormal.comp _ (Fin.castLE_injective _)
    have hwf : Orthonormal ℝ wf :=
      (stdOrthonormalBasis ℝ _).orthonormal.comp _ (Fin.castLE_injective _)
    rw [TauCeti.UnitarilyInvariantSeminorm.gauge_apply _ hvf hwf]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hdim⟩]
    · simp [vf, wf, e₀, f₀]
    · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hj0]
    · exact fun hi ↦ absurd (Finset.mem_univ _) hi
  rw [TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply, hN_eq,
    matrixGauge_apply, first_comp_minDimEquiv, hgauge]

/-- The affine hull of the two-sided contraction image `{L * S * R | S * Sᵀ ≤ 1}` coincides with
the linear range `Set.range (fun T ↦ L * T * R)`. -/
theorem aff_twoSidedContraction_eq_range {l p q r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    (affineSpan ℝ ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) ''
        {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin l) (Fin r) ℝ)) =
      Set.range (fun T : Matrix (Fin p) (Fin q) ℝ ↦ L * T * R) := by
  open scoped Matrix.Norms.L2Operator in
  let 𝓧 : Set (Matrix (Fin l) (Fin r) ℝ) :=
    (fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) '' {S | S * Sᵀ ≤ 1}
  let Φ : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin l) (Fin r) ℝ :=
    { toFun := fun T ↦ L * T * R
      map_add' := fun T₁ T₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c T ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  refine Subset.antisymm ?_ ?_
  · exact fun X hX ↦ (affineSpan_le.mpr (by rintro _ ⟨S, _, rfl⟩; exact ⟨S, rfl⟩) :
      affineSpan ℝ 𝓧 ≤ (LinearMap.range Φ).toAffineSubspace) hX
  · rintro _ ⟨T, rfl⟩
    have h0_mem : (0 : Matrix (Fin l) (Fin r) ℝ) ∈ affineSpan ℝ 𝓧 :=
      subset_affineSpan ℝ 𝓧 ⟨0, zero_mem_contractionSet, by simp⟩
    let c : ℝ := ‖T‖ + 1
    have hc_pos : 0 < c := by positivity
    let S : Matrix (Fin p) (Fin q) ℝ := c⁻¹ • T
    have hS_mem : S ∈ {S : Matrix (Fin p) (Fin q) ℝ | S * Sᵀ ≤ 1} := by
      rw [Set.mem_ofPred_eq, ← l2_opNorm_le_one_iff_mul_transpose_le_one, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]
      dsimp only [c]; linarith
    have hline := AffineMap.lineMap_mem c h0_mem (subset_affineSpan ℝ 𝓧 ⟨S, hS_mem, rfl⟩)
    have heq : AffineMap.lineMap (0 : Matrix (Fin l) (Fin r) ℝ) (L * S * R) c = L * T * R := by
      simp only [AffineMap.lineMap_apply_module, smul_zero, zero_add, S, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    dsimp only
    rwa [← heq]

/-- When `L ≠ 0` and `R ≠ 0`, the affine hull of `{L * S * R | S * Sᵀ ≤ 1}` is nontrivial. -/
theorem affineSpan_twoSidedContraction_nontrivial {l p q r : ℕ}
    {L : Matrix (Fin l) (Fin p) ℝ} {R : Matrix (Fin q) (Fin r) ℝ}
    (hL : L ≠ 0) (hR : R ≠ 0) :
    (affineSpan ℝ ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) ''
        {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin l) (Fin r) ℝ)).Nontrivial := by
  rw [aff_twoSidedContraction_eq_range]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hL
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin p, L i₀ j₀ ≠ 0 := Function.ne_iff.mp hi₀
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hR
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin r, R k₀ m₀ ≠ 0 := Function.ne_iff.mp hk₀
  let T : Matrix (Fin p) (Fin q) ℝ := vecMulVec (Pi.single j₀ 1) (Pi.single k₀ 1)
  refine ⟨0, ⟨0, by simp⟩, L * T * R, ⟨T, rfl⟩, fun h ↦ ?_⟩
  have hentry := congrFun (congrFun h.symm i₀) m₀
  rw [mul_vecMulVec_mul, vecMulVec_apply, mulVec_single, mulVec_single] at hentry
  simp only [transpose_apply, op_smul_eq_smul, one_smul, col_apply, Matrix.zero_apply] at hentry
  exact mul_ne_zero hj₀ hm₀ hentry

private lemma dotProduct_mulVec_le_one_of_contraction {p q : ℕ}
    {S : Matrix (Fin p) (Fin q) ℝ} (hS : S * Sᵀ ≤ 1) {v : Fin p → ℝ} {u : Fin q → ℝ}
    (hv : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u = 1) : v ⬝ᵥ (S *ᵥ u) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  let v' : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  let u' : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u
  have hv_norm : ‖v'‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, EuclideanSpace.norm_sq_eq]; simp only [v', Real.norm_eq_abs, sq_abs]
    simpa only [sq, dotProduct] using hv
  have hu_norm : ‖u'‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, EuclideanSpace.norm_sq_eq]; simp only [u', Real.norm_eq_abs, sq_abs]
    simpa only [sq, dotProduct] using hu
  have hinner : v ⬝ᵥ (S *ᵥ u) = ⟪v', S.toEuclideanLin u'⟫_ℝ := by
    simp only [v', u', toEuclideanLin, toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm]
  rw [hinner]
  calc ⟪v', S.toEuclideanLin u'⟫_ℝ
      ≤ ‖v'‖ * ‖S.toEuclideanLin u'‖ := real_inner_le_norm _ _
    _ ≤ ‖v'‖ * (‖S‖ * ‖u'‖) :=
        mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec u') (norm_nonneg _)
    _ = ‖S‖ := by rw [hv_norm, hu_norm, one_mul, mul_one]
    _ ≤ 1 := (l2_opNorm_le_one_iff_mul_transpose_le_one S).mpr hS

/-- For nonzero `L` and `R`, a faithful unitarily invariant norm `N`, and `0 ≤ ρ`, the affine-hull
ball `seminormClosedBall N.toMatrixSeminorm 0 ρ ∩ aff {L * S * R | S * Sᵀ ≤ 1}` is contained in
`{L * S * R | S * Sᵀ ≤ 1}` if and only if
`ρ ≤ L.minNonzeroSingularValue * R.minNonzeroSingularValue * matrixGauge N e₁`. -/
theorem lem_ball_in {l p q r : ℕ} {L : Matrix (Fin l) (Fin p) ℝ} {R : Matrix (Fin q) (Fin r) ℝ}
    (hL : L ≠ 0) (hR : R ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l)))
    (hN : ∀ A, N A = 0 → A = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.seminormClosedBall N.toMatrixSeminorm 0 ρ ∩
        (affineSpan ℝ ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) ''
          {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin l) (Fin r) ℝ)) ⊆
      (fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) '' {S | S * Sᵀ ≤ 1} ↔
      ρ ≤ L.minNonzeroSingularValue * R.minNonzeroSingularValue *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) := by
  open scoped Matrix.Norms.L2Operator in
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hL (Subsingleton.elim _ _)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hR (Subsingleton.elim _ _)
  have hmin : 0 < min l r := lt_min hl hr
  have : NeZero (min l r) := ⟨hmin.ne'⟩
  let e₀ : Fin (min l r) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  have he₀ : e₀ = Pi.single 0 1 := by
    ext i; by_cases hi : i.1 = 0
    · simp [e₀, (Fin.ext hi : i = 0)]
    · simp [e₀, show i ≠ 0 from fun h ↦ hi (congrArg Fin.val h)]
  have hg_pos : 0 < matrixGauge N e₀ := by
    rw [he₀]; exact matrixGauge_pos_single_zero N (toMatrixSeminorm_eq_zero_of_forall hN)
  have hσL : 0 < L.minNonzeroSingularValue := minNonzeroSingularValue_pos_iff.mpr hL
  have hσR : 0 < R.minNonzeroSingularValue := minNonzeroSingularValue_pos_iff.mpr hR
  constructor
  · intro hsub
    obtain ⟨uL, vL, huL, hvL, hLv, hLTu⟩ := exists_singularVectors_minNonzeroSingularValue hL
    obtain ⟨uR, vR, huR, hvR, hRv, hRTu⟩ := exists_singularVectors_minNonzeroSingularValue hR
    let c : ℝ := 1 / (L.minNonzeroSingularValue * R.minNonzeroSingularValue * matrixGauge N e₀)
    let T : Matrix (Fin p) (Fin q) ℝ := c • vecMulVec vL uR
    have hLTR : L * T * R = (1 / matrixGauge N e₀) • vecMulVec uL vR := by
      have hmul : L * vecMulVec vL uR * R =
          (L.minNonzeroSingularValue * R.minNonzeroSingularValue) • vecMulVec uL vR := by
        rw [mul_vecMulVec_mul, hLv, hRTu]; ext i m
        simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
      dsimp only [T, c]; rw [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]; congr 1
      have := hσL.ne'; have := hσR.ne'; field_simp
    have hnorm_LTR : N.toMatrixSeminorm (L * T * R) = 1 := by
      rw [hLTR, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
        toMatrixSeminorm_vecMulVec_of_dotProduct_eq_one N huL hvR]
      exact one_div_mul_cancel hg_pos.ne'
    let Y : Matrix (Fin l) (Fin r) ℝ := ρ • (L * T * R)
    have hY_ball : Y ∈ Metric.seminormClosedBall N.toMatrixSeminorm 0 ρ := by
      rw [Metric.mem_seminormClosedBall, sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hρ,
        hnorm_LTR, mul_one]
    have hY_aff : Y ∈ (affineSpan ℝ ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) ''
        {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin l) (Fin r) ℝ)) := by
      rw [aff_twoSidedContraction_eq_range]
      exact ⟨ρ • T, by simp [Y, Matrix.mul_smul, Matrix.smul_mul]⟩
    obtain ⟨S, hS, hLSR⟩ := hsub ⟨hY_ball, hY_aff⟩
    have hpair_rhs : uL ⬝ᵥ (Y *ᵥ vR) = ρ / matrixGauge N e₀ := by
      have hY_eq : Y = (ρ / matrixGauge N e₀) • vecMulVec uL vR := by
        dsimp only [Y]; rw [hLTR, smul_smul, mul_one_div]
      rw [hY_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hvmv : vecMulVec uL vR *ᵥ vR = uL := by
        ext i; change ∑ j : Fin r, (uL i * vR j) * vR j = uL i
        simp only [mul_assoc, ← Finset.mul_sum]
        change uL i * (vR ⬝ᵥ vR) = uL i; rw [hvR, mul_one]
      rw [hvmv, huL, mul_one]
    have hpair_lhs : uL ⬝ᵥ ((L * S * R) *ᵥ vR) =
        L.minNonzeroSingularValue * R.minNonzeroSingularValue * (vL ⬝ᵥ (S *ᵥ uR)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hRv, mulVec_smul, mulVec_smul, dotProduct_smul,
        dotProduct_mulVec, ← mulVec_transpose, hLTu, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    refine (div_le_iff₀ hg_pos).mp ?_
    rw [← hpair_rhs, ← hLSR, hpair_lhs]
    exact mul_le_of_le_one_right (mul_nonneg hσL.le hσR.le)
      (dotProduct_mulVec_le_one_of_contraction hS hvL huR)
  · intro hρ_le X ⟨hX_ball, hX_aff⟩
    rw [Metric.mem_seminormClosedBall, sub_zero] at hX_ball
    rw [aff_twoSidedContraction_eq_range] at hX_aff
    obtain ⟨W, rfl⟩ := hX_aff
    let X₀ : Matrix (Fin l) (Fin r) ℝ := L * W * R
    have hX₀_op : ‖X₀‖ * matrixGauge N e₀ ≤ N.toMatrixSeminorm X₀ := by
      have hD := isOrderedThinSVD_canonicalThinSVD X₀
      have hop : ‖X₀‖ = X₀.toEuclideanLin.singularValues (0 : Fin (min l r)) := by
        rw [l2_opNorm_def, LinearEquiv.trans_apply, ← hD.singularValues_zero_eq_l2_opNorm hmin,
          hD.singularValues_eq ⟨0, hmin⟩]; rfl
      have hle := (isSymmetricGauge_matrixGauge N).abs_mul_single_zero_le
        (fun i : Fin (min l r) ↦ X₀.toEuclideanLin.singularValues i) 0
      rwa [abs_of_nonneg (X₀.toEuclideanLin.singularValues_nonneg _), ← he₀,
        ← toMatrixSeminorm_eq_matrixGauge_singularValues N X₀, ← hop] at hle
    have hX₀_bound : ‖X₀‖ ≤ L.minNonzeroSingularValue * R.minNonzeroSingularValue :=
      le_of_mul_le_mul_right (hX₀_op.trans (hX_ball.trans hρ_le)) hg_pos
    let S : Matrix (Fin p) (Fin q) ℝ := L.pinv * X₀ * R.pinv
    have hS_norm : ‖S‖ ≤ 1 := by
      calc ‖S‖ ≤ ‖L.pinv * X₀‖ * ‖R.pinv‖ := l2_opNorm_mul _ _
        _ ≤ ‖L.pinv‖ * ‖X₀‖ * ‖R.pinv‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
        _ = L.minNonzeroSingularValue⁻¹ * ‖X₀‖ * R.minNonzeroSingularValue⁻¹ := by
            rw [l2_opNorm_pinv_eq_inv_minNonzeroSingularValue,
              l2_opNorm_pinv_eq_inv_minNonzeroSingularValue]
        _ ≤ L.minNonzeroSingularValue⁻¹ *
              (L.minNonzeroSingularValue * R.minNonzeroSingularValue) *
              R.minNonzeroSingularValue⁻¹ := by gcongr
        _ = 1 := by have := hσL.ne'; have := hσR.ne'; field_simp
    refine ⟨S, (l2_opNorm_le_one_iff_mul_transpose_le_one S).mp hS_norm, ?_⟩
    calc L * S * R
        = (L * L.pinv * L) * W * (R * R.pinv * R) := by simp only [S, X₀, Matrix.mul_assoc]
      _ = L * W * R := by rw [mul_pinv_mul_self, mul_pinv_mul_self]

/-- For nonzero `L` and `R` and a faithful unitarily invariant norm `N`, the set of nonnegative
radii `ρ` whose affine-hull ball lies inside `{L * S * R | S * Sᵀ ≤ 1}` attains its maximum at
`L.minNonzeroSingularValue * R.minNonzeroSingularValue * matrixGauge N e₁`. -/
theorem isGreatest_inradius_twoSidedContraction {l p q r : ℕ}
    {L : Matrix (Fin l) (Fin p) ℝ} {R : Matrix (Fin q) (Fin r) ℝ}
    (hL : L ≠ 0) (hR : R ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l)))
    (hN : ∀ A, N A = 0 → A = 0) :
    IsGreatest
      {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N.toMatrixSeminorm 0 ρ ∩
          (affineSpan ℝ ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) ''
            {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin l) (Fin r) ℝ)) ⊆
        (fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) '' {S | S * Sᵀ ≤ 1}}
      (L.minNonzeroSingularValue * R.minNonzeroSingularValue *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  have hr₀ : 0 ≤ L.minNonzeroSingularValue * R.minNonzeroSingularValue *
      matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) :=
    mul_nonneg (mul_nonneg L.minNonzeroSingularValue_nonneg R.minNonzeroSingularValue_nonneg)
      (apply_nonneg (matrixGauge N) _)
  refine ⟨⟨hr₀, (lem_ball_in hL hR N hN hr₀).mpr le_rfl⟩, ?_⟩
  rintro ρ ⟨hρ, hsub⟩
  exact (lem_ball_in hL hR N hN hρ).mp hsub

/-- Closed-form affine-hull inradius of `{L * S * R | S * Sᵀ ≤ 1}` about `0` when `L ≠ 0` and
`R ≠ 0`. -/
theorem seminormInradius_twoSidedContraction {l p q r : ℕ}
    {L : Matrix (Fin l) (Fin p) ℝ} {R : Matrix (Fin q) (Fin r) ℝ}
    (hL : L ≠ 0) (hR : R ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l)))
    (hN : ∀ A, N A = 0 → A = 0) :
    Metric.seminormInradius N.toMatrixSeminorm
        ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * R) '' {S | S * Sᵀ ≤ 1}) 0 =
      L.minNonzeroSingularValue * R.minNonzeroSingularValue *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) := by
  rw [Metric.seminormInradius_def]
  exact (isGreatest_inradius_twoSidedContraction hL hR N hN).csSup_eq

end TwoSidedContractions

/-! ### 2. Inner-Ball Radius of Strict QMI-Induced Sets -/

section TheoremTwo

private lemma vadd_inradius_set_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (x₀ : E) (𝓧 : Set E) :
    {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N x₀ ρ ∩ (affineSpan ℝ (x₀ +ᵥ 𝓧) : Set E) ⊆ x₀ +ᵥ 𝓧} =
      {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N 0 ρ ∩ (affineSpan ℝ 𝓧 : Set E) ⊆ 𝓧} := by
  ext ρ; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  have haff : (affineSpan ℝ (x₀ +ᵥ 𝓧) : Set E) = x₀ +ᵥ (affineSpan ℝ 𝓧 : Set E) := by
    rw [← AffineSubspace.pointwise_vadd_span, AffineSubspace.coe_pointwise_vadd]
  have hball : Metric.seminormClosedBall N x₀ ρ = x₀ +ᵥ Metric.seminormClosedBall N 0 ρ := by
    rw [Metric.seminormClosedBall_vadd, add_zero]
  rw [haff, hball, ← vadd_set_inter]; exact vadd_set_subset_vadd_set_iff

/-- For a positive-definite real `p × p` matrix `A` (`p ≥ 1`), `(CFC.sqrt A)⁻¹` has full rank `p`,
so its smallest nonzero singular value equals its `(p - 1)`-th (last) singular value. -/
theorem minNonzeroSingularValue_inv_cfc_sqrt_eq_singularValues_sub_one {p : ℕ} [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹.minNonzeroSingularValue =
      (CFC.sqrt A)⁻¹.toEuclideanLin.singularValues (p - 1) := by
  have hdet : IsUnit (CFC.sqrt A).det := (isUnit_iff_isUnit_det _).mp hA.cfc_sqrt.isUnit
  have hrank : (CFC.sqrt A)⁻¹.rank = p := le_antisymm
    (by simpa using (CFC.sqrt A)⁻¹.rank_le_card_height)
    (by
      have h1 := Matrix.rank_mul_le_left (CFC.sqrt A)⁻¹ (CFC.sqrt A)
      rwa [Matrix.nonsing_inv_mul _ hdet, Matrix.rank_one, Fintype.card_fin] at h1)
  simp only [minNonzeroSingularValue_def, hrank, (NeZero.pos p).ne', ↓reduceIte]

private lemma inv_cfc_sqrt_ne_zero {p : ℕ} [NeZero p] {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) : (CFC.sqrt A)⁻¹ ≠ 0 := fun h0 ↦ by
  have hmul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.cfc_sqrt.isUnit)
  rw [h0, Matrix.zero_mul] at hmul
  simpa using congrFun (congrFun hmul ⟨0, NeZero.pos p⟩) ⟨0, NeZero.pos p⟩

private lemma cfc_sqrt_ne_zero_of_posSemidef {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ}
    (hQ : Q.PosSemidef) (hne : Q ≠ 0) : CFC.sqrt Q ≠ 0 := fun h0 ↦ by
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  rw [h0, Matrix.zero_mul] at hsq; exact hne hsq.symm

/-- For `[NeZero p]`, `M ∈ PiSetStrict q p` with `schurComplement₂₂ M ≠ 0`, and a faithful
unitarily invariant norm `N`, the inner-ball radius of `qmiSet q p M` around `qmiCenter M` attains
its maximum at
`(CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue *
  (CFC.sqrt (-M.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (p - 1) * matrixGauge N e₁`. -/
theorem th_2_isGreatest {q p : ℕ} [NeZero p]
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (hS : schurComplement₂₂ M ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin p))) (hN : ∀ A, N A = 0 → A = 0) :
    IsGreatest
      {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N.toMatrixSeminorm (qmiCenter M) ρ ∩
          (affineSpan ℝ (qmiSet q p M) : Set (Matrix (Fin p) (Fin q) ℝ)) ⊆
        qmiSet q p M}
      ((CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue *
        (CFC.sqrt (-M.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (p - 1) *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  have h22 : (-M.toBlocks₂₂).PosDef := (mem_piSetStrict_iff.mp hM).2
  have hQ_psd := PiSet.schurComplement₂₂_posSemidef (mem_piSetStrict_iff.mp hM).1
  rw [qmiSet_eq_vadd_contraction_image hM, vadd_inradius_set_eq,
    ← minNonzeroSingularValue_inv_cfc_sqrt_eq_singularValues_sub_one h22,
    mul_comm (CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue]
  exact isGreatest_inradius_twoSidedContraction (inv_cfc_sqrt_ne_zero h22)
    (cfc_sqrt_ne_zero_of_posSemidef hQ_psd hS) N hN

/-- Closed-form affine-hull inradius of `qmiSet q p M` around `qmiCenter M` for `[NeZero p]`,
`M ∈ PiSetStrict q p` with `schurComplement₂₂ M ≠ 0`, and a faithful unitarily invariant norm `N`.
-/
theorem th_2 {q p : ℕ} [NeZero p]
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (hS : schurComplement₂₂ M ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin p))) (hN : ∀ A, N A = 0 → A = 0) :
    Metric.seminormInradius N.toMatrixSeminorm (qmiSet q p M) (qmiCenter M) =
      (CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue *
        (CFC.sqrt (-M.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (p - 1) *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) := by
  rw [Metric.seminormInradius_def]; exact (th_2_isGreatest hM hS N hN).csSup_eq

/-- Normalized-norm specialization of `Matrix.th_2`: when `IsNormalized N`, the gauge factor `g(e₁)`
equals `1`. -/
theorem th_2_of_isNormalized {q p : ℕ} [NeZero p]
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (hS : schurComplement₂₂ M ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin p))) (hN : IsNormalized N) :
    Metric.seminormInradius N.toMatrixSeminorm (qmiSet q p M) (qmiCenter M) =
      (CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue *
        (CFC.sqrt (-M.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (p - 1) := by
  rw [th_2 hM hS N hN.forall_eq_zero, matrixGauge_first_eq_one_of_isNormalized hN, mul_one]

end TheoremTwo

/-! ### 3. Inner-Ball Radius of Two-Sided QMI Images -/

section Prop37RadIn

private lemma image_twoSided_qmiSet_eq_vadd {l p q r : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    (ΘL : Matrix (Fin l) (Fin p) ℝ) (ΘR : Matrix (Fin q) (Fin r) ℝ) :
    (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ ΘL * Z * ΘR) '' qmiSet q p M =
      (ΘL * qmiCenter M * ΘR) +ᵥ
        ((fun S : Matrix (Fin p) (Fin q) ℝ ↦
          (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹) * S * (CFC.sqrt (schurComplement₂₂ M) * ΘR)) ''
          {S | S * Sᵀ ≤ 1}) := by
  ext W; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add]
  constructor
  · rintro ⟨Z, hZ, rfl⟩; obtain ⟨S, hS, rfl⟩ := (prop_qmi_c hM Z).mp hZ
    exact ⟨_, ⟨S, hS, rfl⟩, by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact ⟨qmiCenter M + (CFC.sqrt (-M.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ M),
      (prop_qmi_c hM _).mpr ⟨S, hS, rfl⟩,
      by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩

private lemma mul_inv_cfc_sqrt_ne_zero {l p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) {ΘL : Matrix (Fin l) (Fin p) ℝ} (hL : ΘL ≠ 0) :
    ΘL * (CFC.sqrt A)⁻¹ ≠ 0 := fun h0 ↦ by
  have hdet : IsUnit (CFC.sqrt A).det := (isUnit_iff_isUnit_det _).mp hA.cfc_sqrt.isUnit
  have hmul := congrArg (· * CFC.sqrt A) h0
  rw [Matrix.zero_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one] at hmul
  exact hL hmul

/-- For `M ∈ PiSetStrict q p`, `ΘL ≠ 0`, `CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0`, and a faithful
unitarily invariant norm `N`, the inner-ball radius of `{ΘL * Z * ΘR | Z ∈ qmiSet q p M}` around
`ΘL * qmiCenter M * ΘR` attains its maximum at
`(ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹).minNonzeroSingularValue *
  (CFC.sqrt (schurComplement₂₂ M) * ΘR).minNonzeroSingularValue * matrixGauge N e₁`. -/
theorem prop_3_7_rad_in_isGreatest {l p q r : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    {ΘL : Matrix (Fin l) (Fin p) ℝ} {ΘR : Matrix (Fin q) (Fin r) ℝ}
    (hL : ΘL ≠ 0) (hR : CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l))) (hN : ∀ A, N A = 0 → A = 0) :
    IsGreatest
      {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N.toMatrixSeminorm (ΘL * qmiCenter M * ΘR) ρ ∩
          (affineSpan ℝ ((fun Z : Matrix (Fin p) (Fin q) ℝ ↦ ΘL * Z * ΘR) ''
            qmiSet q p M) : Set (Matrix (Fin l) (Fin r) ℝ)) ⊆
        (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ ΘL * Z * ΘR) '' qmiSet q p M}
      ((ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹).minNonzeroSingularValue *
        (CFC.sqrt (schurComplement₂₂ M) * ΘR).minNonzeroSingularValue *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  rw [image_twoSided_qmiSet_eq_vadd hM ΘL ΘR, vadd_inradius_set_eq]
  exact isGreatest_inradius_twoSidedContraction
    (mul_inv_cfc_sqrt_ne_zero (mem_piSetStrict_iff.mp hM).2 hL) hR N hN

/-- Closed-form affine-hull inradius of `{ΘL * Z * ΘR | Z ∈ qmiSet q p M}` around
`ΘL * qmiCenter M * ΘR` under `M ∈ PiSetStrict q p`, `ΘL ≠ 0`,
`CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0`, and faithful `N`. -/
theorem prop_3_7_rad_in {l p q r : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    {ΘL : Matrix (Fin l) (Fin p) ℝ} {ΘR : Matrix (Fin q) (Fin r) ℝ}
    (hL : ΘL ≠ 0) (hR : CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l))) (hN : ∀ A, N A = 0 → A = 0) :
    Metric.seminormInradius N.toMatrixSeminorm
        ((fun Z : Matrix (Fin p) (Fin q) ℝ ↦ ΘL * Z * ΘR) '' qmiSet q p M)
        (ΘL * qmiCenter M * ΘR) =
      (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹).minNonzeroSingularValue *
        (CFC.sqrt (schurComplement₂₂ M) * ΘR).minNonzeroSingularValue *
        matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0) := by
  rw [Metric.seminormInradius_def]; exact (prop_3_7_rad_in_isGreatest hM hL hR N hN).csSup_eq

/-- Normalized-norm specialization of `Matrix.prop_3_7_rad_in`: when `IsNormalized N`, the gauge
factor `g(e₁)` equals `1`. -/
theorem prop_3_7_rad_in_of_isNormalized {l p q r : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    {ΘL : Matrix (Fin l) (Fin p) ℝ} {ΘR : Matrix (Fin q) (Fin r) ℝ}
    (hL : ΘL ≠ 0) (hR : CFC.sqrt (schurComplement₂₂ M) * ΘR ≠ 0)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin l))) (hN : IsNormalized N) :
    Metric.seminormInradius N.toMatrixSeminorm
        ((fun Z : Matrix (Fin p) (Fin q) ℝ ↦ ΘL * Z * ΘR) '' qmiSet q p M)
        (ΘL * qmiCenter M * ΘR) =
      (ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹).minNonzeroSingularValue *
        (CFC.sqrt (schurComplement₂₂ M) * ΘR).minNonzeroSingularValue := by
  rw [prop_3_7_rad_in hM hL hR N hN.forall_eq_zero,
    matrixGauge_first_eq_one_of_isNormalized hN, mul_one]

end Prop37RadIn

/-! ### 4. Compiling Counterexamples to the Unguarded Singleton-Collapse Cases -/

section Counterexamples

private lemma inradius_set_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (c : E) :
    {ρ : ℝ | 0 ≤ ρ ∧
        Metric.seminormClosedBall N c ρ ∩ (affineSpan ℝ ({c} : Set E) : Set E) ⊆ {c}} =
      Set.Ici 0 := by
  ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
  intro _ y ⟨_, hy_aff⟩
  have hspan : (affineSpan ℝ ({c} : Set E) : Set E) = {c} := by simp
  rwa [hspan] at hy_aff

private lemma not_bddAbove_Ici_zero : ¬ BddAbove (Set.Ici (0 : ℝ)) := by
  rintro ⟨B, hB⟩
  have h1 : max B 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    simp only [Set.mem_Ici]; linarith [le_max_right B 0]
  linarith [hB h1, le_max_left B 0]

private lemma eq_zero_of_transpose_mul_self_eq_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (h : Bᵀ * B = 0) : B = 0 := by
  ext i j
  have hdiag : (Bᵀ * B) j j = 0 := by rw [h, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ k : Fin m, B k j ^ 2 = 0 := by simpa only [transpose_apply, ← sq] using hdiag
  exact sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun k _ ↦ sq_nonneg (B k j)) (Finset.mem_univ i)).trans hsum.le)
    (sq_nonneg _))

private lemma vadd_contraction_mul_zero {p q l r : ℕ} (L : Matrix (Fin l) (Fin p) ℝ) :
    (0 : Matrix (Fin l) (Fin r) ℝ) +ᵥ
      ((fun S : Matrix (Fin p) (Fin q) ℝ ↦ L * S * (0 : Matrix (Fin q) (Fin r) ℝ)) ''
        {S | S * Sᵀ ≤ 1}) = {0} := by
  ext W
  simp only [Set.mem_vadd_set, Set.mem_image, Set.mem_ofPred_eq, vadd_eq_add, zero_add,
    Matrix.mul_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨_, _, hW⟩, hW'⟩ ↦ hW'.symm.trans hW.symm,
    fun hW ↦ ⟨0, ⟨0, zero_mem_contractionSet, rfl⟩, hW.symm⟩⟩

/-- Counterexample on `2 × 2` real matrices with the normalized spectral norm showing that when
`L = 0` (even with `R = 1 ≠ 0` and `ρ = 1 > 0`), the unguarded two-sided contraction ball-inclusion
equivalence fails because `B(0, ρ) ∩ aff 𝓧 = {0} ⊆ 𝓧` holds while `σ_*(L) σ_*(R) g(e₁) = 0`. -/
theorem exists_counterexample_lem_ball_in :
    ∃ (L R : Matrix (Fin 2) (Fin 2) ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ),
      IsNormalized N ∧ (∀ A, N A = 0 → A = 0) ∧ 0 ≤ ρ ∧
        ¬ (Metric.seminormClosedBall N.toMatrixSeminorm 0 ρ ∩
            (affineSpan ℝ ((fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ L * S * R) ''
              {S | S * Sᵀ ≤ 1}) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆
          (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ L * S * R) '' {S | S * Sᵀ ≤ 1} ↔
          ρ ≤ L.minNonzeroSingularValue * R.minNonzeroSingularValue *
            matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hN : IsNormalized N :=
    isNormalized_opNorm (by simp [finrank_euclideanSpace])
  refine ⟨0, 1, N, 1, hN, hN.forall_eq_zero, zero_le_one, ?_⟩
  have hset : ((fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) * S * 1) ''
      {S | S * Sᵀ ≤ 1}) = {0} := by
    ext X; simp only [Matrix.zero_mul, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hX⟩ ↦ hX.symm, fun hX ↦ ⟨0, zero_mem_contractionSet, hX.symm⟩⟩
  rw [hset, minNonzeroSingularValue_zero, zero_mul, zero_mul]
  have hmem : (1 : ℝ) ∈ {ρ : ℝ | 0 ≤ ρ ∧ Metric.seminormClosedBall N.toMatrixSeminorm 0 ρ ∩
      (affineSpan ℝ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ)) : Set _) ⊆ {0}} := by
    rw [inradius_set_singleton]; exact zero_le_one
  exact fun hiff ↦ by linarith [hiff.mp hmem.2]

/-- Counterexample on `2 × 2` strict QMI matrices (`M ∈ PiSetStrict 2 2`) with the normalized
spectral norm showing that when `schurComplement₂₂ M = 0`, every `ρ ≥ 0` satisfies the affine-hull
ball inclusion, so the set of admissible inner radii is unbounded above (`Set.Ici 0`) and does not
attain a maximum at `σ_*((M|M₂₂)^{1/2}) σ_p((-M₂₂)^{-1/2}) g(e₁) = 0`. -/
theorem exists_counterexample_th_2 :
    ∃ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      M ∈ PiSetStrict 2 2 ∧ IsNormalized N ∧ (∀ A, N A = 0 → A = 0) ∧
        ¬ BddAbove {ρ : ℝ | 0 ≤ ρ ∧
          Metric.seminormClosedBall N.toMatrixSeminorm (qmiCenter M) ρ ∩
            (affineSpan ℝ (qmiSet 2 2 M) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ qmiSet 2 2 M} ∧
        ¬ IsGreatest {ρ : ℝ | 0 ≤ ρ ∧
          Metric.seminormClosedBall N.toMatrixSeminorm (qmiCenter M) ρ ∩
            (affineSpan ℝ (qmiSet 2 2 M) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ qmiSet 2 2 M}
          ((CFC.sqrt (schurComplement₂₂ M)).minNonzeroSingularValue *
            (CFC.sqrt (-M.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (2 - 1) *
            matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 0 0 0 (-1)
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hN : IsNormalized N :=
    isNormalized_opNorm (by simp [finrank_euclideanSpace])
  have hM : M ∈ PiSetStrict 2 2 := mem_piSetStrict_of_posDef
    (isSymm_fromBlocks_iff.mpr ⟨isSymm_zero, transpose_zero, transpose_zero, isSymm_one.neg⟩)
    (by simp [M, PosDef.one]) (by simp [M, PosSemidef.zero])
  have hschur : schurComplement₂₂ M = 0 := by rw [schurComplement₂₂_fromBlocks]; simp
  have hcenter : qmiCenter M = 0 := by rw [qmiCenter_def]; simp [M]
  have hqmi : qmiSet 2 2 M = {0} := by
    rw [qmiSet_eq_vadd_contraction_image hM, hcenter, hschur, CFC.sqrt_zero]
    exact vadd_contraction_mul_zero _
  refine ⟨M, N, hM, hN, hN.forall_eq_zero, ?_, fun hgreat ↦ ?_⟩
  · rw [hcenter, hqmi, inradius_set_singleton]; exact not_bddAbove_Ici_zero
  · have hb := hgreat.bddAbove; rw [hcenter, hqmi, inradius_set_singleton] at hb
    exact not_bddAbove_Ici_zero hb

/-- Counterexample on `2 × 2` matrices with `M ∈ PiSetStrict 2 2`, `schurComplement₂₂ M ≠ 0`,
`ΘL ≠ 0`, `ΘR ≠ 0`, and the normalized spectral norm, where
`CFC.sqrt (schurComplement₂₂ M) * ΘR = 0` causes `{ΘL * Z * ΘR | Z ∈ qmiSet 2 2 M}` to collapse to
a singleton so the admissible inner-radius set is unbounded above (`Set.Ici 0`) and has no greatest
element. -/
theorem exists_counterexample_prop_3_7_rad_in :
    ∃ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (ΘL ΘR : Matrix (Fin 2) (Fin 2) ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      M ∈ PiSetStrict 2 2 ∧ schurComplement₂₂ M ≠ 0 ∧ ΘL ≠ 0 ∧ ΘR ≠ 0 ∧
        IsNormalized N ∧ (∀ A, N A = 0 → A = 0) ∧
        ¬ BddAbove {ρ : ℝ | 0 ≤ ρ ∧
          Metric.seminormClosedBall N.toMatrixSeminorm (ΘL * qmiCenter M * ΘR) ρ ∩
            (affineSpan ℝ ((fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ ΘL * Z * ΘR) ''
              qmiSet 2 2 M) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆
          (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ ΘL * Z * ΘR) '' qmiSet 2 2 M} ∧
        ¬ IsGreatest {ρ : ℝ | 0 ≤ ρ ∧
          Metric.seminormClosedBall N.toMatrixSeminorm (ΘL * qmiCenter M * ΘR) ρ ∩
            (affineSpan ℝ ((fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ ΘL * Z * ΘR) ''
              qmiSet 2 2 M) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆
          (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ ΘL * Z * ΘR) '' qmiSet 2 2 M}
          ((ΘL * (CFC.sqrt (-M.toBlocks₂₂))⁻¹).minNonzeroSingularValue *
            (CFC.sqrt (schurComplement₂₂ M) * ΘR).minNonzeroSingularValue *
            matrixGauge N (fun i ↦ if i.1 = 0 then 1 else 0)) := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i.1 = 0 then 1 else 0
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Q₀ 0 0 (-1)
  let ΘL : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ΘR : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i.1 = 0 then 0 else 1
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hN : IsNormalized N :=
    isNormalized_opNorm (by simp [finrank_euclideanSpace])
  have hQ₀_psd : Q₀.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM : M ∈ PiSetStrict 2 2 := mem_piSetStrict_of_posDef
    (isSymm_fromBlocks_iff.mpr ⟨isSymm_diagonal _, transpose_zero, transpose_zero, isSymm_one.neg⟩)
    (by simp [M, PosDef.one]) (by simpa [M] using hQ₀_psd)
  have hschur : schurComplement₂₂ M = Q₀ := by rw [schurComplement₂₂_fromBlocks]; simp
  have hS_ne : schurComplement₂₂ M ≠ 0 := by
    rw [hschur]; intro h0; simpa [Q₀] using congrFun (congrFun h0 0) 0
  have hL_ne : ΘL ≠ 0 := fun h0 ↦ by simpa [ΘL] using congrFun (congrFun h0 0) 0
  have hR_ne : ΘR ≠ 0 := fun h0 ↦ by simpa [ΘR] using congrFun (congrFun h0 1) 1
  have hsqrt_mul_zero : CFC.sqrt (schurComplement₂₂ M) * ΘR = 0 := by
    rw [hschur]; refine eq_zero_of_transpose_mul_self_eq_zero ?_
    have hsymm : (CFC.sqrt Q₀)ᵀ = CFC.sqrt Q₀ := by
      rw [← conjTranspose_eq_transpose_of_trivial,
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₀)).isHermitian.eq]
    have hQΘ : Q₀ * ΘR = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q₀, ΘR]
    calc (CFC.sqrt Q₀ * ΘR)ᵀ * (CFC.sqrt Q₀ * ΘR)
        = ΘRᵀ * (CFC.sqrt Q₀ * CFC.sqrt Q₀) * ΘR := by
            simp only [transpose_mul, hsymm, Matrix.mul_assoc]
      _ = ΘRᵀ * (Q₀ * ΘR) := by rw [CFC.sqrt_mul_sqrt_self Q₀ hQ₀_psd.nonneg, Matrix.mul_assoc]
      _ = 0 := by rw [hQΘ, Matrix.mul_zero]
  have hcenter : ΘL * qmiCenter M * ΘR = 0 := by rw [qmiCenter_def]; simp [M, ΘL]
  have himg : ((fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ ΘL * Z * ΘR) '' qmiSet 2 2 M) = {0} := by
    rw [image_twoSided_qmiSet_eq_vadd hM ΘL ΘR, hcenter, hsqrt_mul_zero]
    exact vadd_contraction_mul_zero _
  refine ⟨M, ΘL, ΘR, N, hM, hS_ne, hL_ne, hR_ne, hN, hN.forall_eq_zero, ?_, fun hgreat ↦ ?_⟩
  · rw [hcenter, himg, inradius_set_singleton]; exact not_bddAbove_Ici_zero
  · have hb := hgreat.bddAbove; rw [hcenter, himg, inradius_set_singleton] at hb
    exact not_bddAbove_Ici_zero hb

end Counterexamples

/-! ### 5. Positive Ellipsoid and Singular-Schur Empty-Interior Witnesses -/

section PositiveWitnesses

private lemma cfc_sqrt_diagonal_sq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal fun i ↦ d i ^ 2) = diagonal d := by
  refine CFC.sqrt_unique ?_ (PosSemidef.diagonal hd).nonneg
  rw [diagonal_mul_diagonal]; congr 1; ext i; exact (sq (d i)).symm

private lemma singularValues_diagonal_of_perm {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (σ : Equiv.Perm (Fin n)) (hanti : Antitone (d ∘ σ)) (i : Fin n) :
    (diagonal d).toEuclideanLin.singularValues i = d (σ i) := by
  have hnorm (j : Fin n) : ‖d j‖ = d j := Real.norm_of_nonneg (hd j)
  simpa only [toEuclideanLin_eq_toLin_orthonormal, Function.comp_apply, hnorm] using
    singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d σ
      (by intro a b hab; simpa only [Function.comp_apply, hnorm] using hanti hab) i

private lemma minNonzeroSingularValue_diagonal_of_perm {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (σ : Equiv.Perm (Fin n)) (hanti : Antitone (d ∘ σ))
    (k : Fin n) (hpos : 0 < d (σ k)) (hzero : ∀ j : Fin n, k < j → d (σ j) = 0) :
    (diagonal d).minNonzeroSingularValue = d (σ k) := by
  have hsv (i : Fin n) := singularValues_diagonal_of_perm d hd σ hanti i
  have hk_lt : (k : ℕ) < (diagonal d).rank := by
    rw [rank_eq_finrank_range_toEuclideanLin, ← LinearMap.singularValues_pos_iff_lt_finrank_range,
      hsv k]; exact hpos
  have hr_le : (diagonal d).rank ≤ (k : ℕ) + 1 := by
    by_contra! hgt
    let j : Fin n := ⟨(k : ℕ) + 1, hgt.trans_le (by simpa using (diagonal d).rank_le_card_height)⟩
    have hj_pos : 0 < (diagonal d).toEuclideanLin.singularValues j := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
      exact hgt
    rw [hsv j, hzero j (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))] at hj_pos
    exact lt_irrefl 0 hj_pos
  rw [minNonzeroSingularValue_def, show (diagonal d).rank = (k : ℕ) + 1 by omega]
  simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hsv k

private lemma ellipsoidPi_schurComplement₂₂ : schurComplement₂₂ ellipsoidPi = 1 := by
  rw [ellipsoidPi_def, schurComplement₂₂_fromBlocks]; simp

private lemma cfc_sqrt_one_finOne : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  CFC.sqrt_unique (Matrix.mul_one 1) PosSemidef.one.nonneg

private lemma ellipsoidPi_inv_sqrt_toBlocks₂₂ :
    (CFC.sqrt (-ellipsoidPi.toBlocks₂₂))⁻¹ =
      diagonal (fun i : Fin 3 ↦ if i.1 = 0 then 2 else if i.1 = 1 then 3 else 4) := by
  let s : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 1 / 2 else if i.1 = 1 then 1 / 3 else 1 / 4
  have h22 : -ellipsoidPi.toBlocks₂₂ = diagonal (fun i ↦ s i ^ 2) := by
    rw [ellipsoidPi_def, toBlocks_fromBlocks₂₂, neg_neg]; congr 1; ext i
    fin_cases i <;> simp [s] <;> norm_num
  rw [h22, cfc_sqrt_diagonal_sq (fun i ↦ by fin_cases i <;> simp [s])]
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [s]

private lemma minNonzeroSingularValue_one_finOne :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).minNonzeroSingularValue = 1 := by
  rw [← diagonal_one]
  exact minNonzeroSingularValue_diagonal_of_perm _ (fun _ ↦ zero_le_one) (Equiv.refl _)
    (fun _ _ _ ↦ le_rfl) 0 zero_lt_one (fun j hj ↦ by fin_cases j; omega)

private lemma interior_eq_empty_of_forall_apply_eq_zero {p q : ℕ}
    {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (i₀ : Fin p) (j₀ : Fin q)
    (h0 : ∀ Z ∈ 𝓧, Z i₀ j₀ = 0) : interior 𝓧 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun Z hZ ↦ ?_
  let E : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  have hcont : Continuous (fun t : ℝ ↦ Z + t • E) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ Z + t • E) (nhds 0) (nhds Z) := by
    simpa only [zero_smul, add_zero] using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (htend (mem_interior_iff_mem_nhds.mp hZ))
  have hmem := hδ (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h1 := h0 _ hmem; have h2 := h0 Z (interior_subset hZ)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h2, zero_add, E, Matrix.of_apply,
    and_self, ↓reduceIte, mul_one] at h1
  linarith

/-- Spectral inner-ball radius of the 3D ellipsoid `ellipsoidPi` (`z₀²/4 + z₁²/9 + z₂²/16 ≤ 1`):
the largest Euclidean sphere inscribed in the ellipsoid has radius `min {2, 3, 4} = 2`. -/
theorem seminormInradius_ellipsoidPi_opSeminorm :
    Metric.seminormInradius (opSeminorm 3 1) (qmiSet 1 3 ellipsoidPi) (qmiCenter ellipsoidPi) =
      2 := by
  have hS : schurComplement₂₂ ellipsoidPi ≠ 0 := by
    rw [ellipsoidPi_schurComplement₂₂]; intro h0; simpa using congrFun (congrFun h0 0) 0
  have hN : IsNormalized (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))) :=
    isNormalized_opNorm (by simp)
  rw [opSeminorm_def, th_2_of_isNormalized ellipsoidPi_mem_piSetStrict hS _ hN,
    ellipsoidPi_schurComplement₂₂, cfc_sqrt_one_finOne, minNonzeroSingularValue_one_finOne,
    one_mul, ellipsoidPi_inv_sqrt_toBlocks₂₂]
  let d : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 then 3 else 4
  simpa [d] using singularValues_diagonal_of_perm d
    (fun i ↦ by fin_cases i <;> simp [d]) Fin.revPerm
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d, Fin.revPerm] at hij ⊢ <;> norm_num)
    ⟨2, by omega⟩

/-- Block QMI matrix in `PiSetStrict 3 2` with rank-deficient nonzero Schur complement
`diagonal ![9, 4, 0]`, yielding a compact QMI-induced set in `Matrix (Fin 2) (Fin 3) ℝ` with empty
interior yet strictly positive affine-hull inradius. -/
def singularSchurInradiusPi : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fromBlocks (diagonal fun j : Fin 3 ↦ if j.1 = 0 then 9 else if j.1 = 1 then 4 else 0) 0 0
    (-diagonal fun i : Fin 2 ↦ if i.1 = 0 then 1 / 4 else 1)

/-- Definitional expansion of `Matrix.singularSchurInradiusPi`. -/
theorem singularSchurInradiusPi_def :
    singularSchurInradiusPi =
      fromBlocks (diagonal fun j : Fin 3 ↦ if j.1 = 0 then 9 else if j.1 = 1 then 4 else 0) 0 0
        (-diagonal fun i : Fin 2 ↦ if i.1 = 0 then 1 / 4 else 1) := rfl

/-- `Matrix.singularSchurInradiusPi` belongs to `Matrix.PiSetStrict 3 2`. -/
theorem singularSchurInradiusPi_mem_piSetStrict :
    singularSchurInradiusPi ∈ PiSetStrict 3 2 :=
  mem_piSetStrict_of_posDef
    (by rw [singularSchurInradiusPi_def, isSymm_fromBlocks_iff]
        exact ⟨isSymm_diagonal _, transpose_zero, transpose_zero, (isSymm_diagonal _).neg⟩)
    (by rw [singularSchurInradiusPi_def, toBlocks_fromBlocks₂₂, neg_neg]
        exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)
    (by rw [singularSchurInradiusPi_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
          toBlocks_fromBlocks₂₁, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
        exact PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num)

/-- Non-vacuity witness on `PiSetStrict 3 2` with singular nonzero Schur complement:
`qmiSet 3 2 singularSchurInradiusPi` has empty interior in `Matrix (Fin 2) (Fin 3) ℝ`, yet its
spectral affine-hull inradius equals `2 > 0`. -/
theorem seminormInradius_singularSchurInradiusPi_opSeminorm :
    schurComplement₂₂ singularSchurInradiusPi ≠ 0 ∧
      (schurComplement₂₂ singularSchurInradiusPi).det = 0 ∧
      interior (qmiSet 3 2 singularSchurInradiusPi) = ∅ ∧
      Metric.seminormInradius (opSeminorm 2 3) (qmiSet 3 2 singularSchurInradiusPi)
        (qmiCenter singularSchurInradiusPi) = 2 := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    diagonal fun j : Fin 3 ↦ if j.1 = 0 then 9 else if j.1 = 1 then 4 else 0
  have hschur : schurComplement₂₂ singularSchurInradiusPi = Q := by
    rw [singularSchurInradiusPi_def, schurComplement₂₂_fromBlocks]; simp [Q]
  have hS_ne : schurComplement₂₂ singularSchurInradiusPi ≠ 0 := by
    rw [hschur]; intro h0; simpa [Q] using congrFun (congrFun h0 0) 0
  have hS_det : (schurComplement₂₂ singularSchurInradiusPi).det = 0 := by
    rw [hschur, det_diagonal, Fin.prod_univ_three]; simp
  have hcenter : qmiCenter singularSchurInradiusPi = 0 := by
    rw [qmiCenter_def, singularSchurInradiusPi_def, toBlocks_fromBlocks₂₁, Matrix.mul_zero]
  let dR : Fin 3 → ℝ := fun j ↦ if j.1 = 0 then 3 else if j.1 = 1 then 2 else 0
  have hsqrtQ : CFC.sqrt Q = diagonal dR := by
    have hQ_sq : Q = diagonal (fun j ↦ dR j ^ 2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, dR] <;> norm_num
    rw [hQ_sq]; exact cfc_sqrt_diagonal_sq fun j ↦ by fin_cases j <;> simp [dR]
  have hint : interior (qmiSet 3 2 singularSchurInradiusPi) = ∅ :=
    interior_eq_empty_of_forall_apply_eq_zero 0 2 fun Z hZ ↦ by
      obtain ⟨S, _, hZ_eq⟩ := (prop_qmi_c singularSchurInradiusPi_mem_piSetStrict Z).mp hZ
      rw [hZ_eq, hcenter, zero_add, hschur, hsqrtQ]; simp [dR, Matrix.mul_apply, Fin.sum_univ_three]
  have hrad : Metric.seminormInradius (opSeminorm 2 3) (qmiSet 3 2 singularSchurInradiusPi)
      (qmiCenter singularSchurInradiusPi) = 2 := by
    have hN : IsNormalized (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))) :=
      isNormalized_opNorm (by simp)
    rw [opSeminorm_def,
      th_2_of_isNormalized singularSchurInradiusPi_mem_piSetStrict hS_ne _ hN, hschur, hsqrtQ]
    have hminR : (diagonal dR).minNonzeroSingularValue = 2 :=
      minNonzeroSingularValue_diagonal_of_perm dR
        (fun j ↦ by fin_cases j <;> simp [dR]) (Equiv.refl _)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [dR] at hij ⊢; norm_num)
        1 (by simp [dR]) (fun j hj ↦ by fin_cases j <;> simp [dR] at hj ⊢)
    let dL : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
    have hinvD : (CFC.sqrt (-singularSchurInradiusPi.toBlocks₂₂))⁻¹ = diagonal dL := by
      let s₂ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 / 2 else 1
      have h22 : -singularSchurInradiusPi.toBlocks₂₂ = diagonal (fun i ↦ s₂ i ^ 2) := by
        rw [singularSchurInradiusPi_def, toBlocks_fromBlocks₂₂, neg_neg]
        ext i j; fin_cases i <;> fin_cases j <;> simp [s₂]; norm_num
      rw [h22, cfc_sqrt_diagonal_sq (fun i ↦ by fin_cases i <;> simp [s₂])]
      refine Matrix.inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [s₂, dL]
    have hsingL : (diagonal dL).toEuclideanLin.singularValues (2 - 1) = 1 := by
      simpa [dL] using singularValues_diagonal_of_perm dL
        (fun i ↦ by fin_cases i <;> simp [dL]) (Equiv.refl _)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [dL] at hij ⊢) ⟨1, by omega⟩
    rw [hminR, hinvD, hsingL, mul_one]
  exact ⟨hS_ne, hS_det, hint, hrad⟩

/-- Lower-dimensional ellipse `{z₀ = 0, z₁²/9 + z₂²/16 ≤ 1}` in `ℝ³` obtained as the projection
`(fun Z ↦ ΘL * Z * 1) '' qmiSet 1 3 ellipsoidPi`: the set has empty interior in `ℝ³`, while its
spectral affine-hull inradius equals `min {3, 4} = 3` (the radius of the largest inscribed circle).
-/
theorem seminormInradius_ellipseInR3_opSeminorm :
    let ΘL : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ if i.1 = 0 then 0 else 1
    let ΘR : Matrix (Fin 1) (Fin 1) ℝ := 1
    let 𝓔 : Set (Matrix (Fin 3) (Fin 1) ℝ) := (fun Z ↦ ΘL * Z * ΘR) '' qmiSet 1 3 ellipsoidPi
    𝓔 = {Z : Matrix (Fin 3) (Fin 1) ℝ |
        Z 0 0 = 0 ∧ Z 1 0 ^ 2 / 9 + Z 2 0 ^ 2 / 16 ≤ 1} ∧
      interior 𝓔 = ∅ ∧
      Metric.seminormInradius (opSeminorm 3 1) 𝓔 (ΘL * qmiCenter ellipsoidPi * ΘR) = 3 := by
  intro ΘL ΘR 𝓔
  have h𝓔_eq : 𝓔 = {Z : Matrix (Fin 3) (Fin 1) ℝ |
      Z 0 0 = 0 ∧ Z 1 0 ^ 2 / 9 + Z 2 0 ^ 2 / 16 ≤ 1} := by
    ext Z
    simp only [𝓔, ΘL, ΘR, Matrix.mul_one, Set.mem_image, mem_qmiSet_ellipsoidPi_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W, hW, rfl⟩
      simp only [diagonal_mul, Fin.val_zero, ↓reduceIte, zero_mul, Fin.val_one, one_ne_zero,
        one_mul, Fin.val_two, OfNat.ofNat_ne_zero, true_and]
      linarith [sq_nonneg (W 0 0)]
    · rintro ⟨hZ0, hZle⟩
      refine ⟨Z, by rw [hZ0]; linarith, ?_⟩
      ext i j; fin_cases j; fin_cases i <;> simp [diagonal_mul, hZ0]
  have hint : interior 𝓔 = ∅ := by
    rw [h𝓔_eq]; exact interior_eq_empty_of_forall_apply_eq_zero 0 0 fun Z hZ ↦ hZ.1
  have hrad : Metric.seminormInradius (opSeminorm 3 1) 𝓔 (ΘL * qmiCenter ellipsoidPi * ΘR) = 3 := by
    have hL_ne : ΘL ≠ 0 := fun h0 ↦ by simpa [ΘL] using congrFun (congrFun h0 1) 1
    have hR_eq : CFC.sqrt (schurComplement₂₂ ellipsoidPi) * ΘR = 1 := by
      rw [ellipsoidPi_schurComplement₂₂, cfc_sqrt_one_finOne, Matrix.one_mul]
    have hR_ne : CFC.sqrt (schurComplement₂₂ ellipsoidPi) * ΘR ≠ 0 := by
      rw [hR_eq]; intro h0; simpa using congrFun (congrFun h0 0) 0
    have hN : IsNormalized (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))) :=
      isNormalized_opNorm (by simp)
    rw [opSeminorm_def,
      prop_3_7_rad_in_of_isNormalized ellipsoidPi_mem_piSetStrict hL_ne hR_ne _ hN,
      hR_eq, minNonzeroSingularValue_one_finOne, mul_one, ellipsoidPi_inv_sqrt_toBlocks₂₂]
    let dA : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 3 else 4
    have hmul : ΘL * diagonal (fun i : Fin 3 ↦ if i.1 = 0 then 2 else if i.1 = 1 then 3 else 4) =
        diagonal dA := by ext i j; fin_cases i <;> fin_cases j <;> simp [ΘL, dA]
    rw [hmul]
    exact minNonzeroSingularValue_diagonal_of_perm dA
      (fun i ↦ by fin_cases i <;> simp [dA]) Fin.revPerm
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [dA, Fin.revPerm] at hij ⊢; norm_num)
      1 (by simp [dA, Fin.revPerm])
      (fun j hj ↦ by fin_cases j <;> simp [dA, Fin.revPerm] at hj ⊢)
  exact ⟨h𝓔_eq, hint, hrad⟩

end PositiveWitnesses


end Papers.arxiv_2403_05315

end
