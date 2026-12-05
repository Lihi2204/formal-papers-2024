module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11503.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Multivariate Gaussian Determinant and Derivative Identities (`arXiv:2408.11503v1`)

Establishes the multivariate Gaussian determinant integral, second-moment integrability against a
positive-definite Gaussian density, parametric differentiation of `(det (M - 2 γ B))^{-1/2}` at
`γ = 0`, and finite-sum derivative companions used to derive Eq. `(GF5)` from Eq. `(GF2)`.

All results are proved strictly under standard Lean axioms.

## Main declarations

- `integral_exp_neg_half_inner_posDef` — evaluation of `∫ y, exp(-(1/2) ⟪y, M y⟫)` for `M.PosDef`.
- `integrable_inner_mul_exp_neg_half_inner_posDef` — integrability of
  `y ↦ ⟪y, B y⟫ exp(-(1/2) ⟪y, M y⟫)` when `M.PosDef`.
- `hasDerivAt_det_sub_two_smul_rpow_neg_half`, `deriv_det_sub_two_smul_rpow_neg_half` —
  derivative of `γ ↦ (det (M - 2 γ B))^{-1/2}` at `γ = 0` in terms of the Gaussian second moment.
- `hasDerivAt_finset_sum`, `deriv_finset_sum`,
  `hasDerivAt_sum_const_mul_det_sub_two_smul_rpow_neg_half`,
  `deriv_sum_const_mul_det_sub_two_smul_rpow_neg_half` — finite-sum differentiation companions.

## Source correspondence

- `Poly_repul_F.tex`: Gaussian determinant evaluation and
  differentiation identity linking Eq. `(GF2)` to Eq. `(GF5)`.
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real Topology
open MeasureTheory

public section

private lemma toEuclideanCLM_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y = Matrix.toEuclideanLin A y :=
  rfl

private lemma inner_toEuclideanLin_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M B : Matrix ι ι ℝ) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    ⟪y, Matrix.toEuclideanLin (M - c • B) y⟫_ℝ =
      ⟪y, Matrix.toEuclideanLin M y⟫_ℝ - c * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ := by
  simp_rw [← toEuclideanCLM_apply_eq]
  rw [map_sub, map_smul, sub_apply, smul_apply, inner_sub_right, inner_smul_right]

private lemma abs_inner_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    |⟪y, Matrix.toEuclideanLin B y⟫_ℝ| ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ * ‖y‖ ^ 2 := by
  rw [← toEuclideanCLM_apply_eq]
  calc
    |⟪y, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B y⟫_ℝ|
        ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y)
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ * ‖y‖ ^ 2 := by ring

private lemma posDef_exists_pos_le_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : EuclideanSpace ℝ ι, c * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanLin M y⟫_ℝ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hy : y = 0 := Subsingleton.elim y 0
    simp [hy]
  · let b := hM.1.eigenvectorBasis
    set c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.1.eigenvalues
      dsimp [c₀]
      rw [hj]
      exact hM.eigenvalues_pos j
    refine ⟨c₀, hc₀_pos, fun y ↦ ?_⟩
    let coords : EuclideanSpace ℝ ι := b.repr y
    have hy_repr : y = ∑ j, coords j • b j := by
      rw [b.sum_repr_symm]
      exact (b.repr.symm_apply_apply y).symm
    have hquad : ⟪y, Matrix.toEuclideanLin M y⟫_ℝ =
        ∑ j, hM.1.eigenvalues j * ‖coords j‖ ^ 2 := by
      conv_lhs => rw [hy_repr]
      rw [hM.1.inner_toEuclideanLin_sum_smul_eigenvectorBasis coords]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hnorm : ‖coords‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [b.repr.norm_map y]
    rw [hquad, ← hnorm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : c₀ ≤ hM.1.eigenvalues j := Finset.inf'_le _ (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)

private lemma integrable_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-a * ‖y‖ ^ 2)) := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hprod : (fun x : ι → ℝ ↦ Real.exp (-a * ‖e x‖ ^ 2)) =
      fun x : ι → ℝ ↦ ∏ i, Real.exp (-a * x i ^ 2) := by
    ext x
    have hnorm : ‖e x‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum, ← Real.exp_sum]
  rw [show (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-a * ‖y‖ ^ 2)) ∘ ⇑e =
      fun x : ι → ℝ ↦ ∏ i, Real.exp (-a * x i ^ 2) by
    ext x
    exact congrFun hprod x]
  exact MeasureTheory.Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq ha)

private lemma integrable_norm_sq_mul_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : Integrable (fun y : EuclideanSpace ℝ ι ↦ (2 / a) * Real.exp (-(a / 2) * ‖y‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq ha2).const_mul (2 / a)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  have hnonneg : 0 ≤ ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hexp_le : (a / 2) * ‖y‖ ^ 2 ≤ Real.exp ((a / 2) * ‖y‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * ‖y‖ ^ 2)]
  have hmul : (a / 2) * (‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2)) ≤
      Real.exp ((a / 2) * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2) := by
    calc
      (a / 2) * (‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2))
          = ((a / 2) * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2) := by ring
      _ ≤ Real.exp ((a / 2) * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
  have hexp_sum : Real.exp ((a / 2) * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2) =
      Real.exp (-(a / 2) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_sum] at hmul
  calc
    ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2)
        = (2 / a) * ((a / 2) * (‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2))) := by
          field_simp [ha.ne']
    _ ≤ (2 / a) * Real.exp (-(a / 2) * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Multivariate Gaussian integral of a positive-definite quadratic form on `EuclideanSpace ℝ ι`:
`∫ y, exp(-(1/2) ⟪y, M y⟫) = (2π)^{|ι|/2} (det M)^{-1/2}`. -/
theorem integral_exp_neg_half_inner_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) := by
  let b := hM.1.eigenvectorBasis
  have h1 : ∫ y : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) =
      ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪b.repr.symm x, Matrix.toEuclideanLin M (b.repr.symm x)⟫_ℝ) :=
    (b.measurePreserving_repr_symm.integral_comp'
      (f := b.repr.symm.toMeasurableEquiv) _).symm
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm
  have h2 : ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪b.repr.symm x, Matrix.toEuclideanLin M (b.repr.symm x)⟫_ℝ) =
      ∫ c : ι → ℝ,
        Real.exp (-(1 / 2 : ℝ) *
          ⟪b.repr.symm (e c), Matrix.toEuclideanLin M (b.repr.symm (e c))⟫_ℝ) :=
    (hmp.integral_comp' _).symm
  have hquad : ∀ c : ι → ℝ,
      Real.exp (-(1 / 2 : ℝ) *
        ⟪b.repr.symm (e c), Matrix.toEuclideanLin M (b.repr.symm (e c))⟫_ℝ) =
      ∏ j : ι, Real.exp (-(hM.1.eigenvalues j / 2) * c j ^ 2) := by
    intro c
    have hrepr : b.repr.symm (e c) = ∑ j : ι, c j • b j := by
      rw [← b.sum_repr_symm]
      rfl
    rw [hrepr, hM.1.inner_toEuclideanLin_sum_smul_eigenvectorBasis c, Finset.mul_sum,
      ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2]
  simp_rw [hquad]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ ↦ ℝ)
    fun j x ↦ Real.exp (-(hM.1.eigenvalues j / 2) * x ^ 2)]
  simp_rw [integral_gaussian]
  have hterm : ∀ j : ι,
      √(Real.pi / (hM.1.eigenvalues j / 2)) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) * hM.1.eigenvalues j ^ (-(1 / 2 : ℝ)) := by
    intro j
    have hlam : 0 < hM.1.eigenvalues j := hM.eigenvalues_pos j
    rw [show Real.pi / (hM.1.eigenvalues j / 2) = (2 * Real.pi) * (hM.1.eigenvalues j)⁻¹ by
      field_simp [hlam.ne']]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_neg_eq_inv_rpow]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hpi : ((2 * Real.pi) ^ (1 / 2 : ℝ)) ^ Fintype.card ι =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) (Fintype.card ι),
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hdet_eq : M.det = ∏ j : ι, hM.1.eigenvalues j := by
    simpa [RCLike.ofReal_real_eq_id] using hM.1.det_eq_prod_eigenvalues
  have hdet : (∏ j : ι, hM.1.eigenvalues j ^ (-(1 / 2 : ℝ))) = M.det ^ (-(1 / 2 : ℝ)) := by
    rw [Real.finsetProd_rpow Finset.univ hM.1.eigenvalues
      (fun j _ ↦ (hM.eigenvalues_pos j).le) (-(1 / 2 : ℝ)), ← hdet_eq]
  rw [hpi, hdet]

/-- Integrability of the quadratic form `y ↦ ⟪y, B y⟫` against the unnormalized Gaussian density
`exp(-(1/2) ⟪y, M y⟫)` for positive-definite `M`. -/
theorem integrable_inner_mul_exp_neg_half_inner_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (B : Matrix ι ι ℝ) :
    Integrable fun y : EuclideanSpace ℝ ι ↦
      ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := posDef_exists_pos_le_inner hM
  let C : ℝ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖
  have hint : Integrable (fun y : EuclideanSpace ℝ ι ↦
      C * (‖y‖ ^ 2 * Real.exp (-(c₀ / 2) * ‖y‖ ^ 2))) :=
    (integrable_norm_sq_mul_exp_neg_mul_norm_sq (half_pos hc₀_pos)).const_mul C
  have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦
      ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)) := by
    simp_rw [← toEuclideanCLM_apply_eq]
    fun_prop
  refine hint.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hB_bound : |⟪y, Matrix.toEuclideanLin B y⟫_ℝ| ≤ C * ‖y‖ ^ 2 :=
    abs_inner_toEuclideanLin_le B y
  have hexp_bound : Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) ≤
      Real.exp (-(c₀ / 2) * ‖y‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith [hc₀_le y]
  calc
    ‖⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)‖
        = |⟪y, Matrix.toEuclideanLin B y⟫_ℝ| *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ (C * ‖y‖ ^ 2) * Real.exp (-(c₀ / 2) * ‖y‖ ^ 2) :=
        mul_le_mul hB_bound hexp_bound (Real.exp_nonneg _) (by positivity)
    _ = C * (‖y‖ ^ 2 * Real.exp (-(c₀ / 2) * ‖y‖ ^ 2)) := by ring

private lemma posDef_sub_two_smul_of_mem_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι ℝ} (hM : M.PosDef) (hB : B.IsHermitian)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀_le : ∀ y : EuclideanSpace ℝ ι, c₀ * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)
    {γ : ℝ} (hγ : γ ∈ Metric.ball (0 : ℝ)
      (c₀ / (4 * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ + 1)))) :
    (M - (2 * γ) • B).PosDef ∧
      ∀ y : EuclideanSpace ℝ ι,
        (c₀ / 2) * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ := by
  let C : ℝ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖
  have hC : 0 ≤ C := norm_nonneg _
  have hγ_abs : |γ| < c₀ / (4 * (C + 1)) := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hγ
  have hquad : ∀ y : EuclideanSpace ℝ ι,
      (c₀ / 2) * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ := by
    intro y
    have hlin := inner_toEuclideanLin_sub_smul M B (2 * γ) y
    have hB_bound := abs_inner_toEuclideanLin_le B y
    have hpert : (2 * γ) * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ ≤ (c₀ / 2) * ‖y‖ ^ 2 := by
      have h1 : (2 * γ) * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ ≤
          |(2 * γ) * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ| := le_abs_self _
      have h2 : |(2 * γ) * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ| ≤ (2 * |γ|) * (C * ‖y‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hB_bound (by positivity)
      have h3 : (2 * |γ|) * C ≤ c₀ / 2 := by
        have hC1 : 0 < C + 1 := by linarith
        calc
          (2 * |γ|) * C ≤ (2 * (c₀ / (4 * (C + 1)))) * (C + 1) := by
            apply mul_le_mul
            · linarith [hγ_abs]
            · linarith
            · exact hC
            · positivity
          _ = c₀ / 2 := by
            field_simp [hC1.ne']
            norm_num
      calc
        (2 * γ) * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ
            ≤ (2 * |γ|) * (C * ‖y‖ ^ 2) := h1.trans h2
        _ = ((2 * |γ|) * C) * ‖y‖ ^ 2 := by ring
        _ ≤ (c₀ / 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith [hc₀_le y, hpert, hlin]
  refine ⟨?_, hquad⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.1.sub (hB.smul (isSelfAdjoint_iff.mpr rfl)), fun x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hy : y ≠ 0 := fun hy0 ↦ hx (congrArg WithLp.ofLp hy0)
  have hnorm_pos : 0 < (c₀ / 2) * ‖y‖ ^ 2 := by
    have : 0 < ‖y‖ := norm_pos_iff.mpr hy
    positivity
  have hinner : star x ⬝ᵥ (M - (2 * γ) • B).mulVec x =
      ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ := by
    rw [← toEuclideanCLM_apply_eq, Matrix.inner_toEuclideanCLM]
    simp [y, star_trivial]
  rw [hinner]
  exact hnorm_pos.trans_le (hquad y)

/-- Differentiation of the perturbed Gaussian determinant `(det (M - 2 γ B))^{-1/2}` at `γ = 0`
yields the unnormalized second-moment Gaussian integral
`(2π)^{-|ι|/2} ∫ y, ⟪y, B y⟫ exp(-(1/2) ⟪y, M y⟫)`. -/
theorem hasDerivAt_det_sub_two_smul_rpow_neg_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι ℝ} (hM : M.PosDef) (hB : B.IsHermitian) :
    HasDerivAt (fun γ : ℝ ↦ (M - (2 * γ) • B).det ^ (-(1 / 2 : ℝ)))
      ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        ∫ y : EuclideanSpace ℝ ι,
          ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)) 0 := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := posDef_exists_pos_le_inner hM
  let C : ℝ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖
  let δ : ℝ := c₀ / (4 * (C + 1))
  have hδ : 0 < δ := by positivity
  let F : ℝ → EuclideanSpace ℝ ι → ℝ := fun γ y ↦
    Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ +
      γ * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ)
  let F' : ℝ → EuclideanSpace ℝ ι → ℝ := fun γ y ↦
    ⟪y, Matrix.toEuclideanLin B y⟫_ℝ * F γ y
  let bound : EuclideanSpace ℝ ι → ℝ := fun y ↦
    C * (‖y‖ ^ 2 * Real.exp (-(c₀ / 4) * ‖y‖ ^ 2))
  have hF_meas : ∀ᶠ γ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F γ) volume := by
    refine Filter.Eventually.of_forall fun γ ↦ ?_
    have hcont : Continuous (F γ) := by
      dsimp [F]
      simp_rw [← toEuclideanCLM_apply_eq]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have h0 : F 0 = fun y ↦ Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) := by
      ext y
      simp [F]
    rw [h0]
    have hdom : Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-(c₀ / 2) * ‖y‖ ^ 2)) :=
      integrable_exp_neg_mul_norm_sq (half_pos hc₀_pos)
    have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)) := by
      simp_rw [← toEuclideanCLM_apply_eq]
      fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    linarith [hc₀_le y]
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous (F' 0) := by
      dsimp [F', F]
      simp_rw [← toEuclideanCLM_apply_eq]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_norm_sq_mul_exp_neg_mul_norm_sq (by positivity : 0 < c₀ / 4)).const_mul C
  have hball_posDef : ∀ γ ∈ Metric.ball (0 : ℝ) δ,
      (M - (2 * γ) • B).PosDef ∧
        ∀ y : EuclideanSpace ℝ ι,
          (c₀ / 2) * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ :=
    fun γ hγ ↦ posDef_sub_two_smul_of_mem_ball hM hB hc₀_pos hc₀_le hγ
  have h_bound : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ ι)),
      ∀ γ ∈ Metric.ball (0 : ℝ) δ, ‖F' γ y‖ ≤ bound y := by
    filter_upwards with y
    intro γ hγ
    have hq := (hball_posDef γ hγ).2 y
    have hquad_eq : -(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ +
          γ * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ := by
      rw [inner_toEuclideanLin_sub_smul]
      ring
    have hB_bound := abs_inner_toEuclideanLin_le B y
    have hexp_le : F γ y ≤ Real.exp (-(c₀ / 4) * ‖y‖ ^ 2) := by
      dsimp [F]
      rw [hquad_eq]
      apply Real.exp_le_exp.mpr
      linarith [hq]
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      |⟪y, Matrix.toEuclideanLin B y⟫_ℝ| * F γ y
          ≤ (C * ‖y‖ ^ 2) * Real.exp (-(c₀ / 4) * ‖y‖ ^ 2) :=
          mul_le_mul hB_bound hexp_le (Real.exp_nonneg _) (by positivity)
      _ = C * (‖y‖ ^ 2 * Real.exp (-(c₀ / 4) * ‖y‖ ^ 2)) := by ring
  have h_diff : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ ι)),
      ∀ γ ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · y) (F' γ y) γ := by
    filter_upwards with y
    intro γ _
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ +
        t * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ) ⟪y, Matrix.toEuclideanLin B y⟫_ℝ γ := by
      simpa using ((hasDerivAt_id γ).mul_const ⟪y, Matrix.toEuclideanLin B y⟫_ℝ).const_add
        (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)
    have hexp : HasDerivAt (fun t : ℝ ↦ F t y) (F γ y * ⟪y, Matrix.toEuclideanLin B y⟫_ℝ) γ :=
      hlin.exp
    rwa [mul_comm (F γ y)] at hexp
  have hderiv_int : HasDerivAt (fun γ ↦ ∫ y, F γ y) (∫ y, F' 0 y) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hderiv_scaled : HasDerivAt
      (fun γ : ℝ ↦ (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) * ∫ y, F γ y)
      ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        ∫ y : EuclideanSpace ℝ ι,
          ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ)) 0 := by
    have hF'0 : (∫ y, F' 0 y) = ∫ y : EuclideanSpace ℝ ι,
        ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [F', F]
    rw [← hF'0]
    exact hderiv_int.const_mul _
  refine hderiv_scaled.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with γ hγ
  have hF_eq : ∫ y : EuclideanSpace ℝ ι, F γ y =
      ∫ y : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin (M - (2 * γ) • B) y⟫_ℝ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [F]
    rw [inner_toEuclideanLin_sub_smul]
    congr 1
    ring
  rw [hF_eq, integral_exp_neg_half_inner_posDef (hball_posDef γ hγ).1, ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi), neg_add_cancel, Real.rpow_zero, one_mul]

/-- `deriv` form of `hasDerivAt_det_sub_two_smul_rpow_neg_half`. -/
theorem deriv_det_sub_two_smul_rpow_neg_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι ℝ} (hM : M.PosDef) (hB : B.IsHermitian) :
    deriv (fun γ : ℝ ↦ (M - (2 * γ) • B).det ^ (-(1 / 2 : ℝ))) 0 =
      (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        ∫ y : EuclideanSpace ℝ ι,
          ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin M y⟫_ℝ) :=
  (hasDerivAt_det_sub_two_smul_rpow_neg_half hM hB).deriv

/-- Derivative of a pointwise finite sum `γ ↦ ∑ i ∈ s, f i γ` at `x`. -/
theorem hasDerivAt_finset_sum {α : Type*} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Finset α) {f : α → 𝕜 → E} {f' : α → E}
    {x : 𝕜} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun γ : 𝕜 ↦ ∑ i ∈ s, f i γ) (∑ i ∈ s, f' i) x :=
  HasDerivAt.fun_sum hf

/-- `deriv` of a pointwise finite sum `γ ↦ ∑ i ∈ s, f i γ` at `x`. -/
theorem deriv_finset_sum {α : Type*} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Finset α) {f : α → 𝕜 → E} {f' : α → E}
    {x : 𝕜} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    deriv (fun γ : 𝕜 ↦ ∑ i ∈ s, f i γ) x = ∑ i ∈ s, f' i :=
  (hasDerivAt_finset_sum s hf).deriv

/-- Derivative at `γ = 0` of a finite weighted sum of perturbed Gaussian determinants
`∑ i ∈ s, c i * (M i - (2 * γ) • B).det ^ (-(1 / 2))`. -/
theorem hasDerivAt_sum_const_mul_det_sub_two_smul_rpow_neg_half
    {α ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α) (c : α → ℝ)
    (M : α → Matrix ι ι ℝ) (hM : ∀ i ∈ s, (M i).PosDef)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    HasDerivAt (fun γ : ℝ ↦ ∑ i ∈ s, c i * (M i - (2 * γ) • B).det ^ (-(1 / 2 : ℝ)))
      (∑ i ∈ s, c i * ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        ∫ y : EuclideanSpace ℝ ι,
          ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin (M i) y⟫_ℝ))) 0 :=
  hasDerivAt_finset_sum s fun i hi ↦
    (hasDerivAt_det_sub_two_smul_rpow_neg_half (hM i hi) hB).const_mul (c i)

/-- `deriv` at `γ = 0` of a finite weighted sum of perturbed Gaussian determinants
`∑ i ∈ s, c i * (M i - (2 * γ) • B).det ^ (-(1 / 2))`. -/
theorem deriv_sum_const_mul_det_sub_two_smul_rpow_neg_half
    {α ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α) (c : α → ℝ)
    (M : α → Matrix ι ι ℝ) (hM : ∀ i ∈ s, (M i).PosDef)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    deriv (fun γ : ℝ ↦ ∑ i ∈ s, c i * (M i - (2 * γ) • B).det ^ (-(1 / 2 : ℝ))) 0 =
      ∑ i ∈ s, c i * ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
        ∫ y : EuclideanSpace ℝ ι,
          ⟪y, Matrix.toEuclideanLin B y⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanLin (M i) y⟫_ℝ)) :=
  (hasDerivAt_sum_const_mul_det_sub_two_smul_rpow_neg_half s c M hM hB).deriv

end

end Papers.arxiv_2408_11503
