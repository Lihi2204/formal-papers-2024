module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_05462.Model

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre

/-!
# Rescaled Legendre Basis and Tikhonov Regularization for Absorbent Inversion

Formalizes Sections 5.1 and 5.2 (discretization and Tikhonov least-squares minimization) of
Jean-Guy Caputo and Adel Hamdi, *"Tracking disturbances in transmission networks"*
(`arXiv:2411.05462v1`), under standard Lean axioms:

1. **Rescaled Legendre basis on `(0, Tbar)`**: `rescaledLegendre`, explicit low-degree formulas,
   Bonnet recurrence, `L²(0, Tbar)` orthogonality/completeness, and modal `rescaledLegendreCoeff`.
2. **Discretization & Tikhonov minimization**: `absorbentDesignMatrix`, residual system identity
   `absorbent_residual_legendre_design_eq`, positive definiteness of `legendreRegGramMatrix` and
   `blockDiagLegendreGram`, `tikhonovObjective`, `tikhonovNormalMatrix`, and unique minimization.

## Main declarations

* `rescaledLegendre`, `rescaledLegendre_zero`, `rescaledLegendre_one`, `rescaledLegendre_two`,
  `rescaledLegendre_three`, `rescaledLegendre_succ_of_one_le`, `rescaledLegendrePoly`,
  `integral_rescaledLegendre_mul`, `rescaledLegendre_complete`, `rescaledLegendreCoeff`,
  `rescaledLegendreCoeff_sum_finset`, `rescaledLegendreCoeff_sum_range`,
  `rescaledLegendreCoeff_sum_fin`.
* `absorbentDesignMatrix`, `absorbentDesignMatrix_mulVec_apply`,
  `absorbent_residual_legendre_design_eq`, `legendreRegGramMatrix`,
  `posDef_legendreRegGramMatrix`, `blockDiagLegendreGram`, `posDef_blockDiagLegendreGram`,
  `tikhonovObjective`, `tikhonovObjective_eq_quadratic`, `tikhonovNormalMatrix`,
  `posDef_tikhonovNormalMatrix`, `isUnit_tikhonovNormalMatrix`, `tikhonovObjective_sub_eq`,
  `tikhonov_minimizer_iff_normal_eq`, `existsUnique_minimizer_tikhonov`.

## Source correspondence (`ch.tex`)

* Section 5.1: `\label{Legendre_1moins1}`, `\label{Expan_xRm}`.
* Section 5.2: `\label{Residual_LS}`,
  `\label{Min_xi}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.Polynomial Polynomial Set intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2411_05462

/-! ### 1. Rescaled Legendre Basis on `(0, Tbar)` -/

section RescaledLegendre

/-- Rescaled Legendre polynomial `P_ℓ(2 / Tbar * t - 1)` on `(0, Tbar)`. -/
def rescaledLegendre (Tbar : ℝ) (ℓ : ℕ) (t : ℝ) : ℝ :=
  Polynomial.aeval (2 / Tbar * t - 1) (legendre ℓ)

theorem rescaledLegendre_def (Tbar : ℝ) (ℓ : ℕ) (t : ℝ) :
    rescaledLegendre Tbar ℓ t = Polynomial.aeval (2 / Tbar * t - 1) (legendre ℓ) := by
  rfl

@[simp]
theorem rescaledLegendre_zero (Tbar t : ℝ) : rescaledLegendre Tbar 0 t = 1 := by
  simp [rescaledLegendre_def]

theorem rescaledLegendre_one (Tbar t : ℝ) : rescaledLegendre Tbar 1 t = 2 / Tbar * t - 1 := by
  rw [rescaledLegendre_def, legendre_one, Polynomial.aeval_X]

theorem rescaledLegendre_two (Tbar t : ℝ) :
    rescaledLegendre Tbar 2 t = 3 / 2 * (2 / Tbar * t - 1) ^ 2 - 1 / 2 := by
  rw [rescaledLegendre_def, legendre_two]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]

theorem rescaledLegendre_three (Tbar t : ℝ) :
    rescaledLegendre Tbar 3 t = 5 / 2 * (2 / Tbar * t - 1) ^ 3 - 3 / 2 * (2 / Tbar * t - 1) := by
  rw [rescaledLegendre_def, legendre_three]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, Rat.cast_div, Rat.cast_ofNat]

/-- Bonnet three-term recurrence for the rescaled Legendre basis. -/
theorem rescaledLegendre_succ_of_one_le (Tbar : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℝ) :
    rescaledLegendre Tbar (ℓ + 1) t =
      ((2 * (ℓ : ℝ) + 1) / (ℓ + 1)) * (2 / Tbar * t - 1) * rescaledLegendre Tbar ℓ t -
        ((ℓ : ℝ) / (ℓ + 1)) * rescaledLegendre Tbar (ℓ - 1) t := by
  simp only [rescaledLegendre_def]
  exact aeval_legendre_succ_of_one_le_div hℓ (2 / Tbar * t - 1)

/-- Real polynomial `t ↦ rescaledLegendre Tbar ℓ t` in `ℝ[X]`. -/
def rescaledLegendrePoly (Tbar : ℝ) (ℓ : ℕ) : ℝ[X] :=
  ((legendre ℓ).map (algebraMap ℚ ℝ)).comp (Polynomial.C (2 / Tbar) * Polynomial.X - 1)

theorem rescaledLegendrePoly_def (Tbar : ℝ) (ℓ : ℕ) :
    rescaledLegendrePoly Tbar ℓ = ((legendre ℓ).map (algebraMap ℚ ℝ)).comp
      (Polynomial.C (2 / Tbar) * Polynomial.X - 1) := by
  rfl

theorem eval_rescaledLegendrePoly (Tbar : ℝ) (ℓ : ℕ) (t : ℝ) :
    (rescaledLegendrePoly Tbar ℓ).eval t = rescaledLegendre Tbar ℓ t := by
  rw [rescaledLegendrePoly_def, rescaledLegendre_def, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_map, Polynomial.aeval_def]

theorem continuous_rescaledLegendre (Tbar : ℝ) (ℓ : ℕ) :
    Continuous (rescaledLegendre Tbar ℓ) := by
  rw [show rescaledLegendre Tbar ℓ = fun t ↦ (rescaledLegendrePoly Tbar ℓ).eval t from
    funext fun t ↦ (eval_rescaledLegendrePoly Tbar ℓ t).symm]
  exact (rescaledLegendrePoly Tbar ℓ).continuous

theorem measurable_rescaledLegendre (Tbar : ℝ) (ℓ : ℕ) : Measurable (rescaledLegendre Tbar ℓ) :=
  (continuous_rescaledLegendre Tbar ℓ).measurable

/-- `L²(0, Tbar)` orthogonality and squared norms of the rescaled Legendre basis. -/
theorem integral_rescaledLegendre_mul {Tbar : ℝ} (hT : 0 < Tbar) (m n : ℕ) :
    ∫ t in (0 : ℝ)..Tbar, rescaledLegendre Tbar m t * rescaledLegendre Tbar n t =
      if m = n then Tbar / (2 * n + 1 : ℝ) else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun s : ℝ ↦
      Polynomial.aeval s (legendre m) * Polynomial.aeval s (legendre n))
    (a := 0) (b := Tbar) (c := 2 / Tbar) (d := 1) (by positivity)
  have hinv : (2 / Tbar)⁻¹ = Tbar / 2 := by field_simp [hT.ne']
  rw [show 2 / Tbar * 0 - 1 = -1 by ring,
    show 2 / Tbar * Tbar - 1 = 1 by field_simp [hT.ne']; ring,
    smul_eq_mul, Polynomial.integral_aeval_legendre_mul, hinv] at hsub
  change ∫ t in (0 : ℝ)..Tbar, Polynomial.aeval (2 / Tbar * t - 1) (legendre m) *
      Polynomial.aeval (2 / Tbar * t - 1) (legendre n) = _
  rw [hsub]; split_ifs with hmn
  · subst hmn; field_simp [hT.ne']
  · simp

private lemma jacobiWeight_zero_zero (x : ℝ) : Polynomial.jacobiWeight 0 0 x = 1 := by
  simp [Polynomial.jacobiWeight_def]

private lemma intervalIntegrable_affine_comp {Tbar : ℝ} (hT : 0 < Tbar) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Tbar) :
    IntervalIntegrable (fun s : ℝ ↦ g ((Tbar / 2) * (s + 1))) volume (-1) 1 := by
  let φ : ℝ → ℝ := fun s ↦ (Tbar / 2) * (s + 1)
  have hφ_d : ∀ s ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt φ (Tbar / 2) s :=
    fun s _ ↦ (((hasDerivAt_id s).add_const 1).const_mul (Tbar / 2)).congr_deriv (by ring)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := -1) (b := 1)
    (f := φ) (continuous_const.mul (continuous_id.add continuous_const)).continuousOn hφ_d
    (fun _ _ ↦ by positivity) (g := g)
  rw [show φ (-1) = 0 by simp [φ], show φ 1 = Tbar by simp [φ]; ring] at hiff
  have h1 := (hiff.mpr hg).const_mul (Tbar / 2)⁻¹
  rwa [show (fun s ↦ (Tbar / 2)⁻¹ * ((g ∘ φ) s * (Tbar / 2))) = fun s ↦ g (φ s) from by
    ext s; simp only [Function.comp_apply]; field_simp [hT.ne']] at h1

/-- Completeness of `{rescaledLegendre Tbar ℓ}` in `L²(0, Tbar)`. -/
theorem rescaledLegendre_complete {Tbar : ℝ} (hT : 0 < Tbar) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 Tbar)))
    (hzero : ∀ ℓ : ℕ, ∫ t in (0 : ℝ)..Tbar, f t * rescaledLegendre Tbar ℓ t = 0) :
    f =ᵐ[volume.restrict (Ioo 0 Tbar)] 0 := by
  let φ : ℝ → ℝ := fun s ↦ (Tbar / 2) * (s + 1); let g : ℝ → ℝ := fun s ↦ f (φ s)
  have hφ_d : ∀ s ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt φ (Tbar / 2) s :=
    fun s _ ↦ (((hasDerivAt_id s).add_const 1).const_mul (Tbar / 2)).congr_deriv (by ring)
  have hφ_c : ContinuousOn φ (uIcc (-1 : ℝ) 1) :=
    (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
  have hφ_lo : φ (-1) = 0 := by simp [φ]
  have hφ_hi : φ 1 = Tbar := by simp [φ]; ring
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (intervalIntegrable_affine_comp hT ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hf.integrable one_le_two))).1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
  have hg_sq : IntegrableOn (fun s ↦ Polynomial.jacobiWeight 0 0 s * g s ^ 2)
      (Ioo (-1 : ℝ) 1) volume := by
    simpa [jacobiWeight_zero_zero] using (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num)).mp (intervalIntegrable_affine_comp hT
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
          ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)))
  have hg_orth : ∀ ℓ : ℕ, ∫ s in (-1 : ℝ)..1,
      g s * (Polynomial.jacobiPoly ℝ 0 0 ℓ).eval s * Polynomial.jacobiWeight 0 0 s = 0 :=
    fun ℓ ↦ by
      have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := -1) (b := 1)
        (f := φ) hφ_c hφ_d (fun _ _ ↦ by positivity)
        (g := fun t ↦ f t * rescaledLegendre Tbar ℓ t)
      rw [hφ_lo, hφ_hi, hzero ℓ] at hcov
      have hmatch : (fun s : ℝ ↦
          g s * (Polynomial.jacobiPoly ℝ 0 0 ℓ).eval s * Polynomial.jacobiWeight 0 0 s) =
          fun s ↦ (2 / Tbar) *
            (((fun t ↦ f t * rescaledLegendre Tbar ℓ t) ∘ φ) s * (Tbar / 2)) := by
        ext s; have harg : 2 / Tbar * φ s - 1 = s := by dsimp only [φ]; field_simp [hT.ne']; ring
        rw [jacobiWeight_zero_zero, mul_one, ← Polynomial.aeval_legendre_eq_eval_jacobiPoly,
          Function.comp_apply, rescaledLegendre_def, harg]
        change g s * Polynomial.aeval s (legendre ℓ) =
          2 / Tbar * (g s * Polynomial.aeval s (legendre ℓ) * (Tbar / 2))
        field_simp [hT.ne']
      rw [hmatch, intervalIntegral.integral_const_mul, hcov, mul_zero]
  have hg_ae := Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
    (by norm_num) (by norm_num) ((Polynomial.memLp_two_jacobiMeasure_iff 0 0 hg_meas).mpr hg_sq)
    hg_orth
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := -1) (b := 1)
    (f := φ) hφ_c hφ_d (fun _ _ ↦ by positivity) (g := fun t ↦ f t ^ 2)
  rw [hφ_lo, hφ_hi] at hcov
  have hg_sq_zero : ∫ s in (-1 : ℝ)..1, (fun t ↦ f t ^ 2) (φ s) * (Tbar / 2) = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_congr_ae
        (show (fun s : ℝ ↦ f (φ s) ^ 2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 from by
          filter_upwards [hg_ae] with s hs; simp [g, hs])]
    simp
  have hf_sq_ae : (fun t ↦ f t ^ 2) =ᵐ[volume.restrict (Ioo 0 Tbar)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)).mp <| by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
        ← hcov]
      simpa [Function.comp_apply] using hg_sq_zero
  filter_upwards [hf_sq_ae] with t ht; simpa [sq_eq_zero_iff] using ht

/-- `L²(0, Tbar)` Legendre expansion coefficient `(2ℓ + 1) / Tbar * ∫₀^Tbar f(t) P_ℓ(t) dt`. -/
def rescaledLegendreCoeff (Tbar : ℝ) (f : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  ((2 * (ℓ : ℝ) + 1) / Tbar) * ∫ t in (0 : ℝ)..Tbar, f t * rescaledLegendre Tbar ℓ t

theorem rescaledLegendreCoeff_def (Tbar : ℝ) (f : ℝ → ℝ) (ℓ : ℕ) :
    rescaledLegendreCoeff Tbar f ℓ =
      ((2 * (ℓ : ℝ) + 1) / Tbar) * ∫ t in (0 : ℝ)..Tbar, f t * rescaledLegendre Tbar ℓ t := by
  rfl

private lemma rescaledLegendreCoeff_sum_inj {ι : Type*} (s : Finset ι) (idx : ι → ℕ)
    (c : ι → ℝ) {Tbar : ℝ} (hT : 0 < Tbar) (ℓ : ℕ) :
    rescaledLegendreCoeff Tbar (fun t ↦ ∑ k ∈ s, c k * rescaledLegendre Tbar (idx k) t) ℓ =
      ∑ k ∈ s, if idx k = ℓ then c k else 0 := by
  rw [rescaledLegendreCoeff_def]
  have hexp : (fun t : ℝ ↦ (∑ k ∈ s, c k * rescaledLegendre Tbar (idx k) t) *
        rescaledLegendre Tbar ℓ t) =
      fun t ↦ ∑ k ∈ s, c k * (rescaledLegendre Tbar (idx k) t * rescaledLegendre Tbar ℓ t) := by
    ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ s, IntervalIntegrable
      (fun t ↦ c k * (rescaledLegendre Tbar (idx k) t * rescaledLegendre Tbar ℓ t))
      volume 0 Tbar := fun k _ ↦ (continuous_const.mul ((continuous_rescaledLegendre Tbar
    (idx k)).mul (continuous_rescaledLegendre Tbar ℓ))).intervalIntegrable 0 Tbar
  rw [hexp, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_rescaledLegendre_mul hT]
  split_ifs with h
  · have h2l : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hT.ne', h2l]
  · ring

theorem rescaledLegendreCoeff_sum_finset {Tbar : ℝ} (hT : 0 < Tbar) (s : Finset ℕ)
    (c : ℕ → ℝ) (ℓ : ℕ) :
    rescaledLegendreCoeff Tbar (fun t ↦ ∑ k ∈ s, c k * rescaledLegendre Tbar k t) ℓ =
      if ℓ ∈ s then c ℓ else 0 := by
  have h := rescaledLegendreCoeff_sum_inj s id c hT ℓ; dsimp only [id_eq] at h
  have hswap : (∑ k ∈ s, if k = ℓ then c k else 0) = ∑ k ∈ s, if k = ℓ then c ℓ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = ℓ <;> simp [hk]
  rw [h, hswap, Finset.sum_ite_eq']

theorem rescaledLegendreCoeff_sum_range {Tbar : ℝ} (hT : 0 < Tbar) (L : ℕ) (c : ℕ → ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) : rescaledLegendreCoeff Tbar
      (fun t ↦ ∑ k ∈ Finset.range (L + 1), c k * rescaledLegendre Tbar k t) ℓ = c ℓ := by
  rw [rescaledLegendreCoeff_sum_finset hT]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)) h

theorem rescaledLegendreCoeff_sum_fin {Tbar : ℝ} (hT : 0 < Tbar) (L : ℕ) (c : Fin (L + 1) → ℝ)
    (ℓ : Fin (L + 1)) : rescaledLegendreCoeff Tbar
      (fun t ↦ ∑ k : Fin (L + 1), c k * rescaledLegendre Tbar k.1 t) ℓ.1 = c ℓ := by
  rw [rescaledLegendreCoeff_sum_inj Finset.univ Fin.val c hT ℓ.1, Finset.sum_eq_single ℓ]
  · simp
  · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk
  · intro hnot; exact absurd (Finset.mem_univ ℓ) hnot

end RescaledLegendre

/-! ### 2. Discretization Matrix and Tikhonov Minimization -/

section DiscretizationTikhonov

variable {V : Type*}

/-- Discretization design matrix `C` mapping modal Legendre coefficients on `ℰ = V \ S` to
observation-vertex values at sample times `t : Fin Ihat → ℝ`. -/
def absorbentDesignMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (L : ℕ) (Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ) :
    Matrix (Fin Ihat × {n // n ∈ S}) ({m // m ∈ nonObsFinset S} × Fin (L + 1)) ℝ :=
  Matrix.of fun row col ↦
    laplacianMatrix G row.2.1 col.1.1 * rescaledLegendre Tbar col.2.1 (t row.1)

theorem absorbentDesignMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ) :
    absorbentDesignMatrix G S L Tbar t = Matrix.of fun row col ↦
      laplacianMatrix G row.2.1 col.1.1 * rescaledLegendre Tbar col.2.1 (t row.1) := by
  rfl

@[simp, grind =]
theorem absorbentDesignMatrix_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (row : Fin Ihat × {n // n ∈ S}) (col : {m // m ∈ nonObsFinset S} × Fin (L + 1)) :
    absorbentDesignMatrix G S L Tbar t row col =
      laplacianMatrix G row.2.1 col.1.1 * rescaledLegendre Tbar col.2.1 (t row.1) := by
  rfl

theorem absorbentDesignMatrix_mulVec_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (X : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) (i : Fin Ihat) (n : {n // n ∈ S}) :
    (absorbentDesignMatrix G S L Tbar t *ᵥ X) (i, n) =
      ∑ m : {m // m ∈ nonObsFinset S}, ∑ ℓ : Fin (L + 1),
        laplacianMatrix G n.1 m.1 * rescaledLegendre Tbar ℓ.1 (t i) * X (m, ℓ) := by
  simp only [Matrix.mulVec, dotProduct, absorbentDesignMatrix_apply, Fintype.sum_prod_type]

/-- Connection between the residual observation equation `(Residual_LS)`, the modal Legendre
expansion `(Expan_xRm)` on `ℰ = nonObsFinset S`, and the discretized linear system
`C *ᵥ xbar = d^R` in `(xRn_E)`–`(LinearSyst_YG)`. -/
theorem absorbent_residual_legendre_design_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (η Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (XR : ℝ → EuclideanSpace ℝ V) (xbar : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ)
    (hode : ∀ i : Fin Ihat, ∀ n ∈ S,
      deriv (deriv (fun s ↦ XR s n)) (t i) + η * deriv (fun s ↦ XR s n) (t i) -
        laplacianToCLM G (XR (t i)) n = 0)
    (hexp : ∀ i : Fin Ihat, ∀ m : {m // m ∈ nonObsFinset S},
      XR (t i) m.1 = ∑ ℓ : Fin (L + 1), xbar (m, ℓ) * rescaledLegendre Tbar ℓ.1 (t i))
    (i : Fin Ihat) (n : {n // n ∈ S}) :
    (absorbentDesignMatrix G S L Tbar t *ᵥ xbar) (i, n) =
      deriv (deriv (fun s ↦ XR s n.1)) (t i) + η * deriv (fun s ↦ XR s n.1) (t i) -
        ∑ m ∈ S, laplacianMatrix G n.1 m * XR (t i) m := by
  have hsplit : ∑ m : V, laplacianMatrix G n.1 m * XR (t i) m =
      (∑ m ∈ nonObsFinset S, laplacianMatrix G n.1 m * XR (t i) m) +
        ∑ m ∈ S, laplacianMatrix G n.1 m * XR (t i) m := by
    rw [nonObsFinset_def, Finset.sum_sdiff (Finset.subset_univ S)]
  have hlap : laplacianToCLM G (XR (t i)) n.1 =
      ∑ m : V, laplacianMatrix G n.1 m * XR (t i) m := by
    simp only [laplacianToCLM_apply, Matrix.mulVec, dotProduct]
  have hrhs : deriv (deriv (fun s ↦ XR s n.1)) (t i) + η * deriv (fun s ↦ XR s n.1) (t i) -
      ∑ m ∈ S, laplacianMatrix G n.1 m * XR (t i) m =
      ∑ m ∈ nonObsFinset S, laplacianMatrix G n.1 m * XR (t i) m := by
    linarith [hode i n.1 n.2, hlap, hsplit]
  rw [hrhs, absorbentDesignMatrix_mulVec_apply, ← Finset.sum_coe_sort (nonObsFinset S)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hexp i m, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Regularization Gram matrix on `(0, T0)` for the rescaled Legendre basis up to degree `L`. -/
def legendreRegGramMatrix (T0 Tbar : ℝ) (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun p q ↦
    ∫ s in (0 : ℝ)..T0, rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s

theorem legendreRegGramMatrix_def (T0 Tbar : ℝ) (L : ℕ) :
    legendreRegGramMatrix T0 Tbar L = Matrix.of fun p q ↦
      ∫ s in (0 : ℝ)..T0, rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s := by
  rfl

@[simp, grind =]
theorem legendreRegGramMatrix_apply (T0 Tbar : ℝ) (L : ℕ) (p q : Fin (L + 1)) :
    legendreRegGramMatrix T0 Tbar L p q =
      ∫ s in (0 : ℝ)..T0, rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s := by
  rfl

theorem isSymm_legendreRegGramMatrix (T0 Tbar : ℝ) (L : ℕ) :
    (legendreRegGramMatrix T0 Tbar L).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, legendreRegGramMatrix_apply]; congr 1; ext s; ring

theorem isHermitian_legendreRegGramMatrix (T0 Tbar : ℝ) (L : ℕ) :
    (legendreRegGramMatrix T0 Tbar L).IsHermitian := isSymm_legendreRegGramMatrix T0 Tbar L

theorem dotProduct_legendreRegGramMatrix_mulVec (T0 Tbar : ℝ) (L : ℕ) (c : Fin (L + 1) → ℝ) :
    c ⬝ᵥ (legendreRegGramMatrix T0 Tbar L *ᵥ c) =
      ∫ s in (0 : ℝ)..T0, (∑ ℓ : Fin (L + 1), c ℓ * rescaledLegendre Tbar ℓ.1 s) ^ 2 := by
  have hsq : (fun s : ℝ ↦ (∑ ℓ : Fin (L + 1), c ℓ * rescaledLegendre Tbar ℓ.1 s) ^ 2) =
      fun s ↦ ∑ p : Fin (L + 1), ∑ q : Fin (L + 1),
        (c p * c q) * (rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s) := by
    ext s; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin (L + 1))), IntervalIntegrable
      (fun s ↦ ∑ q : Fin (L + 1),
        (c p * c q) * (rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s))
      volume 0 T0 := fun p _ ↦ (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
    ((continuous_rescaledLegendre Tbar p.1).mul
      (continuous_rescaledLegendre Tbar q.1))).intervalIntegrable 0 T0
  rw [hsq, intervalIntegral.integral_finsetSum hint]
  simp only [dotProduct, Matrix.mulVec, legendreRegGramMatrix_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hint_q : ∀ q ∈ (Finset.univ : Finset (Fin (L + 1))), IntervalIntegrable
      (fun s ↦ (c p * c q) * (rescaledLegendre Tbar p.1 s * rescaledLegendre Tbar q.1 s))
      volume 0 T0 := fun q _ ↦ (continuous_const.mul ((continuous_rescaledLegendre Tbar p.1).mul
    (continuous_rescaledLegendre Tbar q.1))).intervalIntegrable 0 T0
  rw [intervalIntegral.integral_finsetSum hint_q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- Strict positive definiteness of the `L²(0, T0)` Legendre Gram matrix for `0 < T0, Tbar`. -/
theorem posDef_legendreRegGramMatrix {T0 Tbar : ℝ} (hT0 : 0 < T0) (hTbar : 0 < Tbar) (L : ℕ) :
    (legendreRegGramMatrix T0 Tbar L).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_legendreRegGramMatrix T0 Tbar L)
    fun c hc ↦ ?_
  rw [star_trivial, dotProduct_legendreRegGramMatrix_mulVec]
  let f : ℝ → ℝ := fun s ↦ ∑ ℓ : Fin (L + 1), c ℓ * rescaledLegendre Tbar ℓ.1 s
  let P : ℝ[X] := ∑ ℓ : Fin (L + 1), Polynomial.C (c ℓ) * rescaledLegendrePoly Tbar ℓ.1
  have hP_eval : ∀ s : ℝ, P.eval s = f s := fun s ↦ by
    simp only [P, f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      eval_rescaledLegendrePoly]
  have hP_ne : P ≠ 0 := by
    intro hP0; obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hc
    have hzero : rescaledLegendreCoeff Tbar f ℓ₀.1 = 0 := by
      have hf0 : ∀ t : ℝ, f t = 0 := fun t ↦ by rw [← hP_eval t, hP0, Polynomial.eval_zero]
      rw [rescaledLegendreCoeff_def, show (fun t ↦ f t * rescaledLegendre Tbar ℓ₀.1 t) =
        fun _ ↦ 0 from funext fun t ↦ by simp [hf0 t]]; simp
    exact hℓ₀ ((rescaledLegendreCoeff_sum_fin hTbar L c ℓ₀).symm.trans hzero)
  have hroots_fin : ∃ s₀ ∈ Ioo 0 T0, f s₀ ≠ 0 := by
    by_contra! hall
    exact (Set.Ioo_infinite hT0) (P.roots.toFinset.finite_toSet.subset fun s hs ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def, hP_eval s]; exact hall s hs)
  obtain ⟨s₀, hs₀, hfs₀⟩ := hroots_fin
  have hcont : ContinuousOn (fun s : ℝ ↦ f s ^ 2) (Icc 0 T0) := ((continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_rescaledLegendre Tbar ℓ.1)).pow 2).continuousOn
  exact intervalIntegral.integral_pos hT0 hcont (fun _ _ ↦ sq_nonneg _)
    ⟨s₀, Ioo_subset_Icc_self hs₀, sq_pos_of_ne_zero hfs₀⟩

/-- Block-diagonal Gram matrix `blockDiag(G_{T^0})` across all non-observation vertices
`m ∈ ℰ`. -/
def blockDiagLegendreGram (S : Finset V) [Fintype V] [DecidableEq V] (L : ℕ) (T0 Tbar : ℝ) :
    Matrix ({m // m ∈ nonObsFinset S} × Fin (L + 1))
      ({m // m ∈ nonObsFinset S} × Fin (L + 1)) ℝ :=
  Matrix.of fun col₁ col₂ ↦
    if col₁.1 = col₂.1 then legendreRegGramMatrix T0 Tbar L col₁.2 col₂.2 else 0

theorem blockDiagLegendreGram_def (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) (T0 Tbar : ℝ) :
    blockDiagLegendreGram S L T0 Tbar = Matrix.of fun col₁ col₂ ↦
      if col₁.1 = col₂.1 then legendreRegGramMatrix T0 Tbar L col₁.2 col₂.2 else 0 := by
  rfl

@[simp, grind =]
theorem blockDiagLegendreGram_apply (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) (T0 Tbar : ℝ) (col₁ col₂ : {m // m ∈ nonObsFinset S} × Fin (L + 1)) :
    blockDiagLegendreGram S L T0 Tbar col₁ col₂ =
      if col₁.1 = col₂.1 then legendreRegGramMatrix T0 Tbar L col₁.2 col₂.2 else 0 := by
  rfl

theorem isSymm_blockDiagLegendreGram (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) (T0 Tbar : ℝ) : (blockDiagLegendreGram S L T0 Tbar).IsSymm := by
  ext col₁ col₂; simp only [Matrix.transpose_apply, blockDiagLegendreGram_apply]
  by_cases h : col₁.1 = col₂.1
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun hne ↦ absurd h.symm hne)]
    exact congrFun (congrFun (isSymm_legendreRegGramMatrix T0 Tbar L).eq col₁.2) col₂.2
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm h)]

theorem isHermitian_blockDiagLegendreGram (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) (T0 Tbar : ℝ) : (blockDiagLegendreGram S L T0 Tbar).IsHermitian :=
  isSymm_blockDiagLegendreGram S L T0 Tbar

theorem dotProduct_blockDiagLegendreGram_mulVec (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) (T0 Tbar : ℝ) (X : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) :
    X ⬝ᵥ (blockDiagLegendreGram S L T0 Tbar *ᵥ X) =
      ∑ m : {m // m ∈ nonObsFinset S},
        (fun ℓ ↦ X (m, ℓ)) ⬝ᵥ (legendreRegGramMatrix T0 Tbar L *ᵥ fun ℓ ↦ X (m, ℓ)) := by
  simp only [dotProduct, Matrix.mulVec, blockDiagLegendreGram_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  have hrow : ∀ p : Fin (L + 1),
      (∑ m₂ : {m // m ∈ nonObsFinset S}, ∑ q : Fin (L + 1),
          (if m₁ = m₂ then legendreRegGramMatrix T0 Tbar L p q else 0) * X (m₂, q)) =
        ∑ q : Fin (L + 1), legendreRegGramMatrix T0 Tbar L p q * X (m₁, q) := fun p ↦ by
    rw [Finset.sum_eq_single m₁]
    · simp
    · intro m₂ _ hm₂; simp [hm₂.symm]
    · intro hnot; exact absurd (Finset.mem_univ m₁) hnot
  simp_rw [hrow]

theorem posDef_blockDiagLegendreGram (S : Finset V) [Fintype V] [DecidableEq V]
    (L : ℕ) {T0 Tbar : ℝ} (hT0 : 0 < T0) (hTbar : 0 < Tbar) :
    (blockDiagLegendreGram S L T0 Tbar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_blockDiagLegendreGram S L T0 Tbar)
    fun X hX ↦ ?_
  rw [star_trivial, dotProduct_blockDiagLegendreGram_mulVec]
  obtain ⟨⟨m₀, ℓ₀⟩, hm₀⟩ := Function.ne_iff.mp hX
  have hgram := posDef_legendreRegGramMatrix hT0 hTbar L
  refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  · simpa only [star_trivial] using hgram.posSemidef.dotProduct_mulVec_nonneg (fun ℓ ↦ X (m, ℓ))
  · simpa only [star_trivial] using hgram.dotProduct_mulVec_pos (fun h0 ↦ hm₀ (congrFun h0 ℓ₀))

/-- Tikhonov-regularized least-squares objective `ζ(X)` on `(0, T0)`. -/
def tikhonovObjective (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ) (α : ℝ)
    (X : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r, ((absorbentDesignMatrix G S L Tbar t *ᵥ X) r - D r) ^ 2 +
    (α / 2) * ∑ m : {m // m ∈ nonObsFinset S},
      ∫ s in (0 : ℝ)..T0, (∑ ℓ : Fin (L + 1), X (m, ℓ) * rescaledLegendre Tbar ℓ.1 s) ^ 2

theorem tikhonovObjective_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ) (α : ℝ)
    (X : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) :
    tikhonovObjective G S L T0 Tbar t D α X =
      (1 / 2 : ℝ) * ∑ r, ((absorbentDesignMatrix G S L Tbar t *ᵥ X) r - D r) ^ 2 +
        (α / 2) * ∑ m : {m // m ∈ nonObsFinset S},
          ∫ s in (0 : ℝ)..T0,
            (∑ ℓ : Fin (L + 1), X (m, ℓ) * rescaledLegendre Tbar ℓ.1 s) ^ 2 := by
  rfl

theorem tikhonovObjective_eq_quadratic (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ) (α : ℝ)
    (X : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) :
    tikhonovObjective G S L T0 Tbar t D α X =
      (1 / 2 : ℝ) * ((absorbentDesignMatrix G S L Tbar t *ᵥ X - D) ⬝ᵥ
          (absorbentDesignMatrix G S L Tbar t *ᵥ X - D)) +
        (α / 2) * (X ⬝ᵥ (blockDiagLegendreGram S L T0 Tbar *ᵥ X)) := by
  rw [tikhonovObjective_def, dotProduct_blockDiagLegendreGram_mulVec]
  congr 1; · congr 1; simp only [dotProduct, Pi.sub_apply, sq]
  · congr 1
    exact Finset.sum_congr rfl fun m _ ↦ (dotProduct_legendreRegGramMatrix_mulVec ..).symm

/-- Normal matrix `Cᵀ * C + α • blockDiag(G_{T^0})` of the Tikhonov problem. -/
def tikhonovNormalMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ) (α : ℝ) :
    Matrix ({m // m ∈ nonObsFinset S} × Fin (L + 1))
      ({m // m ∈ nonObsFinset S} × Fin (L + 1)) ℝ :=
  (absorbentDesignMatrix G S L Tbar t)ᵀ * absorbentDesignMatrix G S L Tbar t +
    α • blockDiagLegendreGram S L T0 Tbar

theorem tikhonovNormalMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ}
    (t : Fin Ihat → ℝ) (α : ℝ) :
    tikhonovNormalMatrix G S L T0 Tbar t α =
      (absorbentDesignMatrix G S L Tbar t)ᵀ * absorbentDesignMatrix G S L Tbar t +
        α • blockDiagLegendreGram S L T0 Tbar := by
  rfl

/-- Strict positive definiteness of the Tikhonov normal matrix
`Cᵀ * C + α • blockDiag(G_{T^0})`. -/
theorem posDef_tikhonovNormalMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) {T0 Tbar α : ℝ} (hα : 0 < α)
    (hT0 : 0 < T0) (hTbar : 0 < Tbar) {Ihat : ℕ} (t : Fin Ihat → ℝ) :
    (tikhonovNormalMatrix G S L T0 Tbar t α).PosDef := by
  rw [tikhonovNormalMatrix_def]
  let C := absorbentDesignMatrix G S L Tbar t; let B := blockDiagLegendreGram S L T0 Tbar
  have hB : (α • B).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial]
      dsimp only [B]; rw [(isSymm_blockDiagLegendreGram S L T0 Tbar).apply]
    · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hα ((posDef_blockDiagLegendreGram S L hT0 hTbar).dotProduct_mulVec_pos hx)
  have hC : (Cᵀ * C).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self C) fun x ↦ ?_
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact hB.posSemidef_add hC

theorem isUnit_tikhonovNormalMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) {T0 Tbar α : ℝ} (hα : 0 < α)
    (hT0 : 0 < T0) (hTbar : 0 < Tbar) {Ihat : ℕ} (t : Fin Ihat → ℝ) :
    IsUnit (tikhonovNormalMatrix G S L T0 Tbar t α) :=
  (posDef_tikhonovNormalMatrix G S L hα hT0 hTbar t).isUnit

theorem tikhonovObjective_sub_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) (T0 Tbar : ℝ) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ) (α : ℝ)
    (X X₀ : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) :
    tikhonovObjective G S L T0 Tbar t D α X - tikhonovObjective G S L T0 Tbar t D α X₀ =
      (X - X₀) ⬝ᵥ (tikhonovNormalMatrix G S L T0 Tbar t α *ᵥ X₀ -
          (absorbentDesignMatrix G S L Tbar t)ᵀ *ᵥ D) +
        (1 / 2 : ℝ) * ((X - X₀) ⬝ᵥ (tikhonovNormalMatrix G S L T0 Tbar t α *ᵥ (X - X₀))) := by
  let C := absorbentDesignMatrix G S L Tbar t; let B := blockDiagLegendreGram S L T0 Tbar
  let H := tikhonovNormalMatrix G S L T0 Tbar t α; let δ := X - X₀
  have hX : X = X₀ + δ := (add_sub_cancel X₀ X).symm
  have hBcomm : X₀ ⬝ᵥ (B *ᵥ δ) = δ ⬝ᵥ (B *ᵥ X₀) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      (isSymm_blockDiagLegendreGram S L T0 Tbar).eq]
  have hC1 : (C *ᵥ X - D) ⬝ᵥ (C *ᵥ X - D) - (C *ᵥ X₀ - D) ⬝ᵥ (C *ᵥ X₀ - D) =
      2 * (δ ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ X₀ - D))) + δ ⬝ᵥ ((Cᵀ * C) *ᵥ δ) := by
    have hcomm : (C *ᵥ X₀ - D) ⬝ᵥ (C *ᵥ δ) = δ ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ X₀ - D)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdd : (C *ᵥ δ) ⬝ᵥ (C *ᵥ δ) = δ ⬝ᵥ ((Cᵀ * C) *ᵥ δ) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec]
    rw [show C *ᵥ X - D = (C *ᵥ X₀ - D) + C *ᵥ δ by rw [hX, Matrix.mulVec_add]; abel,
      dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (C *ᵥ δ), hcomm, hdd]
    ring
  have hB1 : X ⬝ᵥ (B *ᵥ X) - X₀ ⬝ᵥ (B *ᵥ X₀) = 2 * (δ ⬝ᵥ (B *ᵥ X₀)) + δ ⬝ᵥ (B *ᵥ δ) := by
    rw [hX, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hBcomm]; ring
  have hH_mul : H *ᵥ X₀ = Cᵀ *ᵥ (C *ᵥ X₀) + α • (B *ᵥ X₀) := by
    dsimp only [H]; rw [tikhonovNormalMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec]
  have hH_δ : H *ᵥ δ = (Cᵀ * C) *ᵥ δ + α • (B *ᵥ δ) := by
    dsimp only [H]; rw [tikhonovNormalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [tikhonovObjective_eq_quadratic, tikhonovObjective_eq_quadratic]
  change (1 / 2 * ((C *ᵥ X - D) ⬝ᵥ (C *ᵥ X - D)) + α / 2 * (X ⬝ᵥ (B *ᵥ X))) -
      (1 / 2 * ((C *ᵥ X₀ - D) ⬝ᵥ (C *ᵥ X₀ - D)) + α / 2 * (X₀ ⬝ᵥ (B *ᵥ X₀))) =
    δ ⬝ᵥ (H *ᵥ X₀ - Cᵀ *ᵥ D) + 1 / 2 * (δ ⬝ᵥ (H *ᵥ δ))
  have hCsub : Cᵀ *ᵥ (C *ᵥ X₀ - D) = Cᵀ *ᵥ (C *ᵥ X₀) - Cᵀ *ᵥ D := Matrix.mulVec_sub _ _ _
  rw [show (1 / 2 * ((C *ᵥ X - D) ⬝ᵥ (C *ᵥ X - D)) + α / 2 * (X ⬝ᵥ (B *ᵥ X))) -
        (1 / 2 * ((C *ᵥ X₀ - D) ⬝ᵥ (C *ᵥ X₀ - D)) + α / 2 * (X₀ ⬝ᵥ (B *ᵥ X₀))) =
      1 / 2 * ((C *ᵥ X - D) ⬝ᵥ (C *ᵥ X - D) - (C *ᵥ X₀ - D) ⬝ᵥ (C *ᵥ X₀ - D)) +
        α / 2 * (X ⬝ᵥ (B *ᵥ X) - X₀ ⬝ᵥ (B *ᵥ X₀)) by ring,
    hC1, hB1, hH_mul, hH_δ, add_sub_right_comm, ← hCsub,
    dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem tikhonov_minimizer_iff_normal_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) {T0 Tbar α : ℝ} (hα : 0 < α)
    (hT0 : 0 < T0) (hTbar : 0 < Tbar) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ)
    (X₀ : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ) :
    (∀ X, tikhonovObjective G S L T0 Tbar t D α X₀ ≤
        tikhonovObjective G S L T0 Tbar t D α X) ↔
      tikhonovNormalMatrix G S L T0 Tbar t α *ᵥ X₀ =
        (absorbentDesignMatrix G S L Tbar t)ᵀ *ᵥ D := by
  let H := tikhonovNormalMatrix G S L T0 Tbar t α
  have hH : H.PosDef := posDef_tikhonovNormalMatrix G S L hα hT0 hTbar t
  constructor
  · intro hmin; by_contra hne
    let r := H *ᵥ X₀ - (absorbentDesignMatrix G S L Tbar t)ᵀ *ᵥ D
    have hr : r ≠ 0 := sub_ne_zero.mpr hne
    have hrH : 0 < r ⬝ᵥ (H *ᵥ r) := by simpa [star_trivial] using hH.dotProduct_mulVec_pos hr
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
    have hrr : 0 < r ⬝ᵥ r := Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    let ε := (r ⬝ᵥ r) / (r ⬝ᵥ (H *ᵥ r))
    have hle := hmin (X₀ - ε • r)
    have hdiff := tikhonovObjective_sub_eq G S L T0 Tbar t D α (X₀ - ε • r) X₀
    change tikhonovObjective G S L T0 Tbar t D α (X₀ - ε • r) -
        tikhonovObjective G S L T0 Tbar t D α X₀ = ((X₀ - ε • r) - X₀) ⬝ᵥ r +
      1 / 2 * (((X₀ - ε • r) - X₀) ⬝ᵥ (H *ᵥ ((X₀ - ε • r) - X₀))) at hdiff
    rw [show (X₀ - ε • r) - X₀ = (-ε) • r by ext i; simp [neg_mul], Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (-ε) * (r ⬝ᵥ r) + 1 / 2 * ((-ε) * ((-ε) * (r ⬝ᵥ (H *ᵥ r)))) =
        -(1 / 2) * ((r ⬝ᵥ r) ^ 2 / (r ⬝ᵥ (H *ᵥ r))) from by
        dsimp only [ε]; field_simp [hrH.ne']; ring] at hdiff
    have hpos : 0 < (r ⬝ᵥ r) ^ 2 / (r ⬝ᵥ (H *ᵥ r)) := div_pos (sq_pos_of_pos hrr) hrH
    linarith
  · intro hnorm X; have hdiff := tikhonovObjective_sub_eq G S L T0 Tbar t D α X X₀
    rw [hnorm, sub_self, dotProduct_zero, zero_add] at hdiff
    have hnn : 0 ≤ (X - X₀) ⬝ᵥ (H *ᵥ (X - X₀)) := by
      simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (X - X₀)
    linarith

/-- Existence and uniqueness of the Tikhonov-regularized least-squares minimizer. -/
theorem existsUnique_minimizer_tikhonov (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (L : ℕ) {T0 Tbar α : ℝ} (hα : 0 < α)
    (hT0 : 0 < T0) (hTbar : 0 < Tbar) {Ihat : ℕ} (t : Fin Ihat → ℝ)
    (D : (Fin Ihat × {n // n ∈ S}) → ℝ) :
    ∃! X₀ : ({m // m ∈ nonObsFinset S} × Fin (L + 1)) → ℝ,
      ∀ X, tikhonovObjective G S L T0 Tbar t D α X₀ ≤
        tikhonovObjective G S L T0 Tbar t D α X := by
  let H := tikhonovNormalMatrix G S L T0 Tbar t α
  have hH : H.PosDef := posDef_tikhonovNormalMatrix G S L hα hT0 hTbar t
  let X₀ := H⁻¹ *ᵥ ((absorbentDesignMatrix G S L Tbar t)ᵀ *ᵥ D)
  have hnorm : H *ᵥ X₀ = (absorbentDesignMatrix G S L Tbar t)ᵀ *ᵥ D := by
    dsimp only [X₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit),
      Matrix.one_mulVec]
  exact ⟨X₀, (tikhonov_minimizer_iff_normal_eq G S L hα hT0 hTbar t D X₀).mpr hnorm,
    fun X₁ hX₁ ↦ hH.mulVec_injective
      (((tikhonov_minimizer_iff_normal_eq G S L hα hT0 hTbar t D X₁).mp hX₁).trans hnorm.symm)⟩

end DiscretizationTikhonov

end Papers.arxiv_2411_05462

end
