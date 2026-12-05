module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_01962.SphereRescaling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Diagonal Integral Estimates (`arXiv:2404.01962`, Section 3)

This module formalizes Section 3 of `arXiv:2404.01962`: *Existence of solutions
to the generalized dual Minkowski problem* by Mingyang Li, Yannan Liu, and Jian Lu. It proves
the power-reducing formula, the dimension-reducing formula,
and the sharp closed-form spherical integral estimate for positive-definite
diagonal linear maps under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01962.integral_toSphere_diag_comp_perm`
- `Papers.arxiv_2404_01962.lemPRF_power_reducing`
- `Papers.arxiv_2404_01962.lemPRF_diag_power_reducing`
- `Papers.arxiv_2404_01962.lemL_spherical_diag_reduce`
- `Papers.arxiv_2404_01962.lemIntTarget`
- `Papers.arxiv_2404_01962.lemIntTarget_def`
- `Papers.arxiv_2404_01962.lemIntTarget_of_le`
- `Papers.arxiv_2404_01962.lemIntTarget_of_natCast`
- `Papers.arxiv_2404_01962.lemIntTarget_of_not_nat`
- `Papers.arxiv_2404_01962.lemIntTarget_pos`
- `Papers.arxiv_2404_01962.lemInt_diag_sphere_estimate`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section `\label{sec3}`,
  Lemma `\label{lemPRF}` (`\eqref{scm2.2}`), Lemma `\label{lemL}` (`\eqref{@eq:L}`), and
  Lemma `\label{lemInt}` (`\eqref{int}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Diagonal scaling helpers and permutation invariance -/

section Helpers

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    (x : sphere (0 : E) 1) : (x : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere x
  simp [h0] at h1

private lemma diagNorm_sq {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i ↦ s i * x i)‖ ^ 2 = ∑ i : Fin n, (s i * x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]

private lemma diagNorm_pos_of_ne_zero {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 (fun i ↦ s i * x i)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hx ?_
  ext i
  have hi : s i * x i = 0 := by
    have := congrFun (congrArg WithLp.ofLp h0) i
    simpa using this
  exact (mul_eq_zero.mp hi).resolve_left (hs i).ne'

private lemma continuous_diagNorm_rpow {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (p : ℝ) :
    Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ p) := by
  let T := (euclideanDiagScaleEquiv s fun i ↦ (hs i).ne').symm
  have hvec : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      WithLp.toLp 2 (fun i ↦ s i * x.1 i)) := by
    have heq : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        WithLp.toLp 2 (fun i ↦ s i * x.1 i)) = fun x ↦ T x.1 := by
      ext x i
      exact (euclideanDiagScaleEquiv_symm_apply s _ x.1 i).symm
    rw [heq]
    exact T.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact hvec.norm.rpow_const fun x ↦
    Or.inl (diagNorm_pos_of_ne_zero hs (ne_zero_of_mem_sphere x)).ne'

private lemma toSphere_real_univ_pos (n : ℕ) [NeZero n] :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (NeZero.ne n))
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≠ 0 :=
    Measure.toSphere_ne_zero _
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hne) (measure_lt_top _ _).ne

private lemma integral_diagNorm_rpow_pos {n : ℕ} [NeZero n] {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (p : ℝ) :
    0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ p
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont := continuous_diagNorm_rpow hs p
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩ hcont.continuousOn
  set m := ‖WithLp.toLp 2 (fun i ↦ s i * x₀.1 i)‖ ^ p
  have hm_pos : 0 < m := rpow_pos_of_pos (diagNorm_pos_of_ne_zero hs (ne_zero_of_mem_sphere x₀)) p
  have hle : (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, m
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integral_mono (integrable_const m) hcont.integrable_toSphere fun x ↦ hx₀_min (mem_univ x)
  rw [integral_const, smul_eq_mul] at hle
  exact (mul_pos (toSphere_real_univ_pos n) hm_pos).trans_le hle

private lemma integral_toSphere_diag_cast {n m : ℕ} (h : n = m) (s : Fin n → ℝ)
    (s' : Fin m → ℝ) (hs : ∀ i : Fin n, s i = s' (Fin.cast h i)) (p : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s' i * y.1 i)‖ ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  subst h
  congr 1; ext x; congr 2; ext i; simp [hs i]

/-- Coordinate permutation invariance of diagonal spherical norm-power integrals. -/
theorem integral_toSphere_diag_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℝ) (p : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s (σ i) * x.1 i)‖ ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hperm := integral_toSphere_ambient_comp_piLpCongrLeft σ
    (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (fun i ↦ s i * y i)‖ ^ p)
  rw [← hperm]
  congr 1; ext x; congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), diagNorm_sq, diagNorm_sq]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp σ fun i ↦
      (s i * (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x.1) i) ^ 2)
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

end Helpers

/-! ### Section 2: Power-reducing formula (`lemPRF`) -/

section PowerReducing

/-- Power-reducing formula on the unit sphere of `EuclideanSpace ℝ (Fin m)`: for any invertible
linear transformation `T` and any real exponent `γ`,
`∫_{S^{m-1}} ‖T x‖^(-γ) = |det T|⁻¹ * ∫_{S^{m-1}} ‖T⁻¹ x‖^(γ - m)`. -/
theorem lemPRF_power_reducing {m : ℕ} [NeZero m]
    (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (γ : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ‖T x.1‖ ^ (-γ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere =
      |LinearMap.det (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))|⁻¹ *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ‖T.symm x.1‖ ^ (γ - (m : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [E] using Nat.pos_of_ne_zero (NeZero.ne m))
  let H : E → ℝ := fun y ↦ ‖T y‖ ^ (-γ) * ‖y‖ ^ (γ - (m : ℝ))
  have hT_cont : Continuous (fun y : E ↦ T y) := T.toLinearMap.continuous_of_finiteDimensional
  have hH_cont : ContinuousOn H ({0}ᶜ : Set E) := by
    refine ContinuousOn.mul ?_ ?_
    · refine hT_cont.norm.continuousOn.rpow_const fun y hy ↦ Or.inl ?_
      exact norm_ne_zero_iff.mpr ((map_ne_zero_iff T T.injective).mpr hy)
    · refine continuous_norm.continuousOn.rpow_const fun y hy ↦ Or.inl ?_
      exact norm_ne_zero_iff.mpr hy
  have hH_hom : IsPositivelyHomogeneousOffZero (-(Module.finrank ℝ E : ℝ)) H := by
    intro y hy t ht
    have hfin : (Module.finrank ℝ E : ℝ) = (m : ℝ) := by simp [E]
    simp only [H, map_smul, norm_smul, Real.norm_of_nonneg ht.le, hfin]
    rw [Real.mul_rpow ht.le (norm_nonneg _), Real.mul_rpow ht.le (norm_nonneg _)]
    calc (t ^ (-γ) * ‖T y‖ ^ (-γ)) * (t ^ (γ - (m : ℝ)) * ‖y‖ ^ (γ - (m : ℝ)))
        = (t ^ (-γ) * t ^ (γ - (m : ℝ))) * (‖T y‖ ^ (-γ) * ‖y‖ ^ (γ - (m : ℝ))) := by ring
      _ = t ^ (-γ + (γ - (m : ℝ))) * (‖T y‖ ^ (-γ) * ‖y‖ ^ (γ - (m : ℝ))) := by
            rw [← Real.rpow_add ht]
      _ = t ^ (-(m : ℝ)) * (‖T y‖ ^ (-γ) * ‖y‖ ^ (γ - (m : ℝ))) := by ring_nf
  have hresc := integral_toSphere_comp_linearEquiv_of_continuousOn T.symm hH_cont
    hH_hom
  have hLHS : (fun ω : sphere (0 : E) 1 ↦ H (T.symm ω.1)) =
      fun ω : sphere (0 : E) 1 ↦ ‖T.symm ω.1‖ ^ (γ - (m : ℝ)) := by
    ext ω; simp [H, norm_eq_of_mem_sphere ω]
  have hRHS : (fun η : sphere (0 : E) 1 ↦ H η.1) =
      fun η : sphere (0 : E) 1 ↦ ‖T η.1‖ ^ (-γ) := by
    ext η; simp [H, norm_eq_of_mem_sphere η]
  have hdet_mul : LinearMap.det (T : E →ₗ[ℝ] E) * LinearMap.det (T.symm : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (T : E →ₗ[ℝ] E).comp (T.symm : E →ₗ[ℝ] E) = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.det_id]
  have hdet_ne : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  have hdet_inv : |LinearMap.det (T.symm : E →ₗ[ℝ] E)|⁻¹ = |LinearMap.det (T : E →ₗ[ℝ] E)| := by
    rw [eq_inv_of_mul_eq_one_right hdet_mul, abs_inv, inv_inv]
  rw [hLHS, hRHS, hdet_inv] at hresc
  rw [hresc, inv_mul_cancel_left₀ (abs_ne_zero.mpr hdet_ne)]

/-- Diagonal specialization of the power-reducing formula for positive diagonal weights `s`. -/
theorem lemPRF_diag_power_reducing {m : ℕ} [NeZero m] {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (γ : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-γ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere =
      (∏ i : Fin m, s i)⁻¹ *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          ‖WithLp.toLp 2 (fun i ↦ (s i)⁻¹ * x.1 i)‖ ^ (γ - (m : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  let T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (euclideanDiagScaleEquiv s fun i ↦ (hs i).ne').symm
  have hT_apply : ∀ x : EuclideanSpace ℝ (Fin m), T x = WithLp.toLp 2 (fun i ↦ s i * x i) :=
    fun x ↦ euclideanDiagScaleEquiv_symm_def s (fun i ↦ (hs i).ne') x
  have hTsymm_apply : ∀ x : EuclideanSpace ℝ (Fin m),
      T.symm x = WithLp.toLp 2 (fun i ↦ (s i)⁻¹ * x i) := by
    intro x; ext i; simp [T, div_eq_inv_mul]
  have hdet_T : LinearMap.det (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      ∏ i : Fin m, s i := by
    have hmul : LinearMap.det (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) *
        LinearMap.det (T.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp
          (T.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    have hdet_symm :
        LinearMap.det (T.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
          ∏ i : Fin m, (s i)⁻¹ := by
      simp [T]
    rw [hdet_symm, Finset.prod_inv_distrib] at hmul
    exact eq_inv_of_mul_eq_one_left hmul |>.trans (inv_inv _)
  have hprf := lemPRF_power_reducing T γ
  simp_rw [hT_apply, hTsymm_apply] at hprf
  rw [hdet_T, abs_of_pos (Finset.prod_pos fun i _ ↦ hs i)] at hprf
  exact hprf

end PowerReducing

/-! ### Section 3: Dimension-reducing formula (`lemL`) -/

section DimensionReducing

private lemma intervalIntegrable_cos_rpow_zero_pi_div_two {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ a) volume 0 (Real.pi / 2) := by
  by_cases ha0 : 0 ≤ a
  · refine ContinuousOn.intervalIntegrable_of_Icc (by positivity) ?_
    exact Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr ha0
  · push Not at ha0
    have hbase : IntervalIntegrable (fun θ : ℝ ↦ (2 / Real.pi) ^ a * (Real.pi / 2 - θ) ^ a)
        volume 0 (Real.pi / 2) := by
      have hrpow : IntervalIntegrable (fun u : ℝ ↦ u ^ a) volume 0 (Real.pi / 2) :=
        intervalIntegral.intervalIntegrable_rpow' ha
      have hsub : IntervalIntegrable (fun θ : ℝ ↦ (Real.pi / 2 - θ) ^ a)
          volume 0 (Real.pi / 2) := by
        simpa [sub_zero, sub_self] using (hrpow.comp_sub_left (Real.pi / 2)).symm
      exact hsub.const_mul ((2 / Real.pi) ^ a)
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ Real.cos θ ^ a)
        (volume.restrict (uIoc 0 (Real.pi / 2))) :=
      (Real.continuous_cos.measurable.pow_const a).aestronglyMeasurable
    refine hbase.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.pi / 2)),
      ae_restrict_mem measurableSet_uIoc] with θ hne hθ
    rw [Set.uIoc_of_le (by positivity)] at hθ
    have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hne
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ_lt⟩
    have hsub_pos : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ_lt
    have hsub_le : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith [hθ.1]
    have hjordan : 2 / Real.pi * (Real.pi / 2 - θ) ≤ Real.cos θ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.mul_le_sin hsub_pos.le hsub_le
    rw [Real.norm_of_nonneg (rpow_nonneg hcos_pos.le a)]
    calc Real.cos θ ^ a
        ≤ (2 / Real.pi * (Real.pi / 2 - θ)) ^ a :=
          rpow_le_rpow_of_nonpos (mul_pos (by positivity) hsub_pos) hjordan ha0.le
      _ = (2 / Real.pi) ^ a * (Real.pi / 2 - θ) ^ a :=
          Real.mul_rpow (by positivity) hsub_pos.le

private lemma intervalIntegrable_cos_rpow_neg_pi_div_two {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ a) volume (-Real.pi / 2) (Real.pi / 2) := by
  have hright := intervalIntegrable_cos_rpow_zero_pi_div_two ha
  have hleft : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ a) volume (-Real.pi / 2) 0 := by
    have hcomp := (hright.comp_sub_left 0).symm
    have heq : (fun θ : ℝ ↦ Real.cos (0 - θ) ^ a) = fun θ : ℝ ↦ Real.cos θ ^ a := by
      ext θ; simp [Real.cos_neg]
    simpa [heq, neg_div] using hcomp
  exact hleft.trans hright

private lemma continuous_to_euclideanSpace {X : Type*} [TopologicalSpace X] {m : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : ∀ i : Fin m, Continuous (fun x ↦ f x i)) :
    Continuous f := by
  let Φ : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
  have heq : f = fun x ↦ Φ (fun i ↦ f x i) := by ext x i; rfl
  rw [heq]
  exact Φ.continuous_of_finiteDimensional.comp (continuous_pi hf)

private lemma continuous_sphereSlice_eta {d : ℕ} (θ : ℝ) :
    Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      MeasureTheory.sphereSlice η θ) := by
  refine continuous_induced_rng.mpr (continuous_to_euclideanSpace fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp_rw [Function.comp_apply, MeasureTheory.sphereSlice_last]; exact continuous_const
  · simp_rw [Function.comp_apply, MeasureTheory.sphereSlice_castSucc]
    exact continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)

private lemma continuous_sphereSlice_theta {d : ℕ}
    (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (fun θ : ℝ ↦ MeasureTheory.sphereSlice η θ) := by
  refine continuous_induced_rng.mpr (continuous_to_euclideanSpace fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp_rw [Function.comp_apply, MeasureTheory.sphereSlice_last]; exact Real.continuous_sin
  · simp_rw [Function.comp_apply, MeasureTheory.sphereSlice_castSucc]
    exact Real.continuous_cos.mul continuous_const

private lemma continuous_integral_sphereSlice {d : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hg : Continuous g) :
    Continuous (fun θ : ℝ ↦
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g (MeasureTheory.sphereSlice η θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M)
    (fun θ ↦ (hg.comp (continuous_sphereSlice_eta θ)).aestronglyMeasurable)
    (fun θ ↦ Eventually.of_forall fun η ↦ hM (MeasureTheory.sphereSlice η θ) (mem_univ _))
    (integrable_const M)
    (Eventually.of_forall fun η ↦ hg.comp (continuous_sphereSlice_theta η))

private lemma diagNorm_sq_sphereSlice {d : ℕ} (s : Fin (d + 2) → ℝ)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (θ : ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ s i * (MeasureTheory.sphereSlice η θ).1 i)‖ ^ 2 =
      Real.cos θ ^ 2 * ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ s i.castSucc * η.1 i)‖ ^ 2 +
        s (Fin.last (d + 1)) ^ 2 * Real.sin θ ^ 2 := by
  rw [diagNorm_sq, diagNorm_sq, Fin.sum_univ_castSucc, MeasureTheory.sphereSlice_last,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.sphereSlice_castSucc]; ring
  · ring

private lemma lemL_step (d : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβd : β < (d + 1 : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin (d + 2) → ℝ), (∀ i, 0 < s i) → Antitone s →
        c * (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ s i.castSucc * η.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere) ≤
            C * (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ s i.castSucc * η.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := by
  let c := ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ d
  let C := ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ ((d : ℝ) - β)
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hc_pos : 0 < c := MeasureTheory.integral_cos_pow_neg_pi_div_two_pos d
  have hC_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ ((d : ℝ) - β))
      volume (-Real.pi / 2) (Real.pi / 2) :=
    intervalIntegrable_cos_rpow_neg_pi_div_two (by linarith)
  have hc_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ d)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    (Real.continuous_cos.pow d).intervalIntegrable _ _
  have hc_le_C : c ≤ C := by
    refine intervalIntegral.integral_mono_ae_restrict hab hc_int hC_int ?_
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-Real.pi / 2)),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.pi / 2)),
      ae_restrict_mem measurableSet_Icc] with θ hne₁ hne₂ hθ
    have hθ_ioo : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨lt_of_le_of_ne hθ.1 hne₁.symm, lt_of_le_of_ne hθ.2 hne₂⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_ioo.1], hθ_ioo.2⟩
    rw [← Real.rpow_natCast (Real.cos θ) d]
    exact Real.rpow_le_rpow_of_exponent_ge hcos_pos (Real.cos_le_one θ) (by linarith)
  refine ⟨c, C, hc_pos, hc_le_C, fun s hs hmono ↦ ?_⟩
  let s' : Fin (d + 1) → ℝ := fun i ↦ s i.castSucc
  have hs' : ∀ i, 0 < s' i := fun i ↦ hs i.castSucc
  let g : sphere (0 : EuclideanSpace ℝ (Fin ((d + 1) + 1))) 1 → ℝ :=
    fun x ↦ ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
  let f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun η ↦ ‖WithLp.toLp 2 (fun i ↦ s' i * η.1 i)‖ ^ (-β)
  have hg_cont : Continuous g := continuous_diagNorm_rpow (n := (d + 1) + 1) hs (-β)
  have hf_cont : Continuous f := continuous_diagNorm_rpow hs' (-β)
  have hslice_eq :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ d *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (MeasureTheory.sphereSlice η θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
    MeasureTheory.integral_toSphere_fin_succ_real d hg_cont.integrable_toSphere
  have hmid_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos θ ^ d *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (MeasureTheory.sphereSlice η θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    ((Real.continuous_cos.pow d).mul (continuous_integral_sphereSlice hg_cont)).intervalIntegrable
      _ _
  set I_sub := ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f η
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  rw [hslice_eq]
  constructor
  · have hlow_eq : c * I_sub = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ d * I_sub := by
      rw [intervalIntegral.integral_mul_const]
    rw [hlow_eq]
    refine intervalIntegral.integral_mono_on hab (hc_int.mul_const I_sub) hmid_int fun θ hθ ↦ ?_
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcos_nn d)
    have hslice_cont : Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        g (MeasureTheory.sphereSlice η θ)) :=
      hg_cont.comp (continuous_sphereSlice_eta θ)
    refine integral_mono hf_cont.integrable_toSphere hslice_cont.integrable_toSphere fun η ↦ ?_
    have hlast_le : s (Fin.last (d + 1)) ^ 2 ≤
        ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦ s' i * η.1 i)‖ ^ 2 := by
      rw [diagNorm_sq]
      have hη_sq : ∑ i : Fin (d + 1), (η.1 i) ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq η.1
        rw [norm_eq_of_mem_sphere η, one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1.symm
      calc s (Fin.last (d + 1)) ^ 2
          = s (Fin.last (d + 1)) ^ 2 * ∑ i : Fin (d + 1), (η.1 i) ^ 2 := by rw [hη_sq, mul_one]
        _ = ∑ i : Fin (d + 1), s (Fin.last (d + 1)) ^ 2 * (η.1 i) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin (d + 1), (s' i * η.1 i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle_i : s (Fin.last (d + 1)) ≤ s' i := hmono (Fin.le_last i.castSucc)
            nlinarith [hs (Fin.last (d + 1))]
    have hnorm_le : ‖WithLp.toLp 2 (fun i ↦ s i * (MeasureTheory.sphereSlice η θ).1 i)‖ ≤
        ‖WithLp.toLp 2 (fun i ↦ s' i * η.1 i)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), diagNorm_sq_sphereSlice]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (Real.sin θ)]
    exact rpow_le_rpow_of_nonpos
      (diagNorm_pos_of_ne_zero hs (ne_zero_of_mem_sphere _)) hnorm_le (by linarith)
  · have hhi_eq : C * I_sub =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ ((d : ℝ) - β) * I_sub := by
      rw [intervalIntegral.integral_mul_const]
    rw [hhi_eq]
    refine intervalIntegral.integral_mono_ae_restrict hab hmid_int (hC_int.mul_const I_sub) ?_
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-Real.pi / 2)),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.pi / 2)),
      ae_restrict_mem measurableSet_Icc] with θ hne₁ hne₂ hθ
    have hθ_ioo : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨lt_of_le_of_ne hθ.1 hne₁.symm, lt_of_le_of_ne hθ.2 hne₂⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_ioo.1], hθ_ioo.2⟩
    have hslice_cont : Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        g (MeasureTheory.sphereSlice η θ)) :=
      hg_cont.comp (continuous_sphereSlice_eta θ)
    have hinner :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (MeasureTheory.sphereSlice η θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ≤
        Real.cos θ ^ (-β) * I_sub := by
      rw [← integral_const_mul]
      refine integral_mono hslice_cont.integrable_toSphere
        (hf_cont.integrable_toSphere.const_mul _) fun η ↦ ?_
      have hnorm_ge : Real.cos θ * ‖WithLp.toLp 2 (fun i ↦ s' i * η.1 i)‖ ≤
          ‖WithLp.toLp 2 (fun i ↦ s i * (MeasureTheory.sphereSlice η θ).1 i)‖ := by
        rw [← sq_le_sq₀ (mul_nonneg hcos_pos.le (norm_nonneg _)) (norm_nonneg _),
          mul_pow, diagNorm_sq_sphereSlice]
        nlinarith [sq_nonneg (s (Fin.last (d + 1))), sq_nonneg (Real.sin θ)]
      have hpos_lhs : 0 < Real.cos θ * ‖WithLp.toLp 2 (fun i ↦ s' i * η.1 i)‖ :=
        mul_pos hcos_pos (diagNorm_pos_of_ne_zero hs' (ne_zero_of_mem_sphere η))
      calc g (MeasureTheory.sphereSlice η θ)
          ≤ (Real.cos θ * ‖WithLp.toLp 2 (fun i ↦ s' i * η.1 i)‖) ^ (-β) :=
            rpow_le_rpow_of_nonpos hpos_lhs hnorm_ge (by linarith)
        _ = Real.cos θ ^ (-β) * f η := Real.mul_rpow hcos_pos.le (norm_nonneg _)
    calc Real.cos θ ^ d *
          (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (MeasureTheory.sphereSlice η θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
        ≤ Real.cos θ ^ d * (Real.cos θ ^ (-β) * I_sub) :=
          mul_le_mul_of_nonneg_left hinner (pow_nonneg hcos_pos.le d)
      _ = (Real.cos θ ^ (d : ℝ) * Real.cos θ ^ (-β)) * I_sub := by
          rw [Real.rpow_natCast]; ring
      _ = Real.cos θ ^ ((d : ℝ) - β) * I_sub := by
          rw [← Real.rpow_add hcos_pos, sub_eq_add_neg]

private lemma lemL_iterate (l : ℕ) (hl : 1 ≤ l) {β : ℝ} (hβ0 : 0 < β) (hβl : β < (l : ℝ)) :
    ∀ k : ℕ, ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin (l + k) → ℝ), (∀ i, 0 < s i) → Antitone s →
        let sTop : Fin l → ℝ := fun i ↦ s (Fin.castLE (Nat.le_add_right l k) i)
        c * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
              ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (l + k))) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (l + k)))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (l + k))) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (l + k)))).toSphere) ≤
            C * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
              ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, 1, zero_lt_one, le_rfl, fun s _ _ ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨c₂, C₂, hc₂_pos, hc₂_le, hih⟩ := ih
    have hlk : 1 ≤ l + k := Nat.le_trans hl (Nat.le_add_right l k)
    let d := l + k - 1
    have hd_eq : d + 1 = l + k := Nat.sub_add_cancel hlk
    have hd2_eq : d + 2 = l + (k + 1) := by omega
    have hβd : β < (d + 1 : ℝ) := by
      have : (l : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast (by omega : l ≤ d + 1)
      linarith
    obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hstep⟩ := lemL_step d hβ0 hβd
    refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁_pos hc₂_pos,
      mul_le_mul hc₁_le hc₂_le hc₂_pos.le (hc₁_pos.le.trans hc₁_le), fun s hs hmono ↦ ?_⟩
    let sD : Fin (d + 2) → ℝ := fun i ↦ s (Fin.cast hd2_eq i)
    have hstep_s := hstep sD (fun i ↦ hs _) (fun i j hij ↦ hmono hij)
    let s' : Fin (l + k) → ℝ := fun i ↦ s (Fin.castLE (Nat.le_succ (l + k)) i)
    have hih_s := hih s' (fun i ↦ hs _) (fun i j hij ↦ hmono hij)
    have htop_I := integral_toSphere_diag_cast hd2_eq sD s (fun _ ↦ rfl) (-β)
    have hmid_I := integral_toSphere_diag_cast hd_eq
      (fun i : Fin (d + 1) ↦ sD i.castSucc) s'
      (fun i ↦ by simp [sD, s', Fin.cast, Fin.castSucc, Fin.castLE]) (-β)
    have htop_eq : (fun i : Fin l ↦ s' (Fin.castLE (Nat.le_add_right l k) i)) =
        (fun i : Fin l ↦ s (Fin.castLE (Nat.le_add_right l (k + 1)) i)) := rfl
    rw [htop_I, hmid_I] at hstep_s
    rw [htop_eq] at hih_s
    constructor
    · calc c₁ * c₂ * _ = c₁ * (c₂ * _) := by ring
        _ ≤ c₁ * _ := mul_le_mul_of_nonneg_left hih_s.1 hc₁_pos.le
        _ ≤ _ := hstep_s.1
    · calc _ ≤ C₁ * _ := hstep_s.2
        _ ≤ C₁ * (C₂ * _) := mul_le_mul_of_nonneg_left hih_s.2 (hc₁_pos.le.trans hc₁_le)
        _ = C₁ * C₂ * _ := by ring

/-- Dimension-reducing formula for positive-definite antitone diagonal maps on `S^{m-1}`:
for any `0 < β < m`, with `l = ⌊β⌋₊ + 1 ≤ m`, the integral of `‖diag(s) x‖ ^ (-β)` over
`S^{m-1}` is comparable up to positive constants depending only on `m` and `β` to the
integral over `S^{l-1}` using only the top `l` weights `s 0, ..., s (l - 1)`. -/
theorem lemL_spherical_diag_reduce (m : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβm : β < (m : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin m → ℝ), (∀ i, 0 < s i) → Antitone s →
        let l := Nat.floor β + 1
        let sTop : Fin l → ℝ :=
          fun i ↦ s (Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt hβ0.le).mpr hβm)) i)
        c * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
              ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) ≤
            C * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
              ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-β)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) := by
  set l := Nat.floor β + 1
  have hl1 : 1 ≤ l := Nat.le_add_left 1 _
  have hlm : l ≤ m := Nat.succ_le_of_lt ((Nat.floor_lt hβ0.le).mpr hβm)
  have hβl : β < (l : ℝ) := by
    have hlt := Nat.lt_floor_add_one β
    push_cast [l]
    linarith
  have hm_eq : l + (m - l) = m := Nat.add_sub_of_le hlm
  obtain ⟨c, C, hc_pos, hc_le, hiter⟩ := lemL_iterate l hl1 hβ0 hβl (m - l)
  refine ⟨c, C, hc_pos, hc_le, fun s hs hmono ↦ ?_⟩
  let s' : Fin (l + (m - l)) → ℝ := fun i ↦ s (Fin.cast hm_eq i)
  have hiter_s := hiter s' (fun i ↦ hs _) (fun i j hij ↦ hmono hij)
  have hI_eq := integral_toSphere_diag_cast hm_eq s' s (fun _ ↦ rfl) (-β)
  have hsTop_eq : (fun i : Fin l ↦ s' (Fin.castLE (Nat.le_add_right l (m - l)) i)) =
      fun i : Fin l ↦ s (Fin.castLE hlm i) := rfl
  rw [hI_eq, hsTop_eq] at hiter_s
  exact hiter_s

end DimensionReducing

/-! ### Section 4: Sharp spherical integral estimate (`lemInt`) -/

section ClosedFormEstimate

/-- Closed-form target expression for the spherical diagonal integral estimate on `S^{n-1}`
with antitone positive diagonal entries `s 0 ≥ ... ≥ s (n - 1) > 0` and exponent `α > 0`. -/
noncomputable def lemIntTarget (n : ℕ) [NeZero n] (s : Fin n → ℝ) (α : ℝ) : ℝ :=
  if (n : ℝ) ≤ α then
    (∏ i : Fin n, s i)⁻¹ *
      s ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ^ ((n : ℝ) - α)
  else if h : 1 ≤ Nat.floor α ∧ Nat.floor α < n ∧ (Nat.floor α : ℝ) = α then
    (∏ i : Fin n, if i.1 < Nat.floor α then s i else 1)⁻¹ *
      (1 + Real.log (s ⟨Nat.floor α - 1, by omega⟩ / s ⟨Nat.floor α, h.2.1⟩))
  else if h : 1 ≤ Nat.ceil α ∧ Nat.ceil α ≤ n then
    (∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1)⁻¹ *
      s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)
  else 0

/-- Definitional unfolding of `lemIntTarget`. -/
theorem lemIntTarget_def (n : ℕ) [NeZero n] (s : Fin n → ℝ) (α : ℝ) :
    lemIntTarget n s α =
      if (n : ℝ) ≤ α then
        (∏ i : Fin n, s i)⁻¹ *
          s ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ^ ((n : ℝ) - α)
      else if h : 1 ≤ Nat.floor α ∧ Nat.floor α < n ∧ (Nat.floor α : ℝ) = α then
        (∏ i : Fin n, if i.1 < Nat.floor α then s i else 1)⁻¹ *
          (1 + Real.log (s ⟨Nat.floor α - 1, by omega⟩ / s ⟨Nat.floor α, h.2.1⟩))
      else if h : 1 ≤ Nat.ceil α ∧ Nat.ceil α ≤ n then
        (∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1)⁻¹ *
          s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)
      else 0 := by
  rw [lemIntTarget]

/-- Evaluation of `lemIntTarget` in the regime `n ≤ α`. -/
theorem lemIntTarget_of_le (n : ℕ) [NeZero n] (s : Fin n → ℝ) {α : ℝ} (hα : (n : ℝ) ≤ α) :
    lemIntTarget n s α =
      (∏ i : Fin n, s i)⁻¹ *
        s ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ^ ((n : ℝ) - α) := by
  rw [lemIntTarget_def]
  simp only [hα, ↓reduceIte]

/-- Evaluation of `lemIntTarget` at an integer exponent `1 ≤ k < n`. -/
theorem lemIntTarget_of_natCast (n : ℕ) [NeZero n] (s : Fin n → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    lemIntTarget n s (k : ℝ) =
      (∏ i : Fin n, if i.1 < k then s i else 1)⁻¹ *
        (1 + Real.log (s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩)) := by
  rw [lemIntTarget_def]
  have hnot_le : ¬ ((n : ℝ) ≤ (k : ℝ)) := not_le.mpr (by exact_mod_cast hkn)
  simp only [hnot_le, ↓reduceIte, Nat.floor_natCast, hk1, hkn, and_self, ↓reduceDIte]

/-- Evaluation of `lemIntTarget` for a non-integer exponent `0 < α < n`. -/
theorem lemIntTarget_of_not_nat (n : ℕ) [NeZero n] (s : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (hnot : ∀ k : ℕ, (k : ℝ) ≠ α) :
    lemIntTarget n s α =
      (∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1)⁻¹ *
        s ⟨Nat.ceil α - 1, by
          have h1 : 1 ≤ Nat.ceil α := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα0).ne'
          have h2 : Nat.ceil α ≤ n := Nat.ceil_le.mpr hαn.le
          omega⟩ ^ ((Nat.ceil α : ℝ) - α) := by
  rw [lemIntTarget_def]
  have hnot_le : ¬ ((n : ℝ) ≤ α) := not_le.mpr hαn
  have hnot_fl : ¬ (1 ≤ Nat.floor α ∧ Nat.floor α < n ∧ (Nat.floor α : ℝ) = α) :=
    fun h ↦ hnot (Nat.floor α) h.2.2
  have hceil : 1 ≤ Nat.ceil α ∧ Nat.ceil α ≤ n :=
    ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα0).ne', Nat.ceil_le.mpr hαn.le⟩
  simp only [hnot_le, ↓reduceIte, hnot_fl, hceil, and_self, ↓reduceDIte]

/-- Positivity of `lemIntTarget` for antitone positive weights `s` and `0 < α`. -/
theorem lemIntTarget_pos (n : ℕ) [NeZero n] {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hmono : Antitone s) {α : ℝ} (hα : 0 < α) :
    0 < lemIntTarget n s α := by
  by_cases hle : (n : ℝ) ≤ α
  · rw [lemIntTarget_of_le n s hle]
    exact mul_pos (inv_pos.mpr (Finset.prod_pos fun i _ ↦ hs i))
      (rpow_pos_of_pos (hs _) _)
  · push Not at hle
    by_cases hnat : ∃ k : ℕ, (k : ℝ) = α
    · obtain ⟨k, rfl⟩ := hnat
      have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
      have hkn : k < n := by exact_mod_cast hle
      rw [lemIntTarget_of_natCast n s hk1 hkn]
      have hprod : 0 < ∏ i : Fin n, if i.1 < k then s i else 1 :=
        Finset.prod_pos fun i _ ↦ by split_ifs <;> [exact hs i; exact zero_lt_one]
      have hratio : 1 ≤ s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩ := by
        rw [one_le_div (hs _)]
        exact hmono (by change k - 1 ≤ k; omega)
      have hlog : 0 ≤ Real.log (s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩) := Real.log_nonneg hratio
      exact mul_pos (inv_pos.mpr hprod) (by linarith)
    · push Not at hnat
      rw [lemIntTarget_of_not_nat n s hα hle hnat]
      have hprod : 0 < ∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1 :=
        Finset.prod_pos fun i _ ↦ by split_ifs <;> [exact hs i; exact zero_lt_one]
      exact mul_pos (inv_pos.mpr hprod) (rpow_pos_of_pos (hs _) _)

private lemma prod_castLE_eq_prod_ite {n l : ℕ} (hl : l ≤ n) (s : Fin n → ℝ) :
    (∏ i : Fin l, s (Fin.castLE hl i)) = ∏ i : Fin n, if i.1 < l then s i else 1 := by
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun i _ ↦ Fin.castLE hl i) (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp [Fin.is_lt]
  · exact Fin.castLE_injective hl h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma integral_toSphere_abs_last_rpow_pos (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |x.1 ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩| ^ p
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero =>
      have h1 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          |x.1 ⟨0, Nat.one_pos⟩| ^ p = 1 := by
        intro x
        have hsq := EuclideanSpace.norm_sq_eq x.1
        rw [norm_eq_of_mem_sphere x, one_pow, Fin.sum_univ_one] at hsq
        have habs : |x.1 0| = 1 := by
          have : |x.1 0| ^ 2 = 1 ^ 2 := by simpa [Real.norm_eq_abs] using hsq.symm
          exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp this
        change |x.1 0| ^ p = 1
        rw [habs, Real.one_rpow]
      simp_rw [h1]
      rw [integral_const, smul_eq_mul, mul_one, MeasureTheory.toSphere_real_univ_fin_one]
      norm_num
    | succ d =>
      have hcont : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          |x.1 (Fin.last (d + 1))| ^ p) := by
        refine (((EuclideanSpace.proj (Fin.last (d + 1))).continuous.comp
          continuous_subtype_val).abs).rpow_const fun _ ↦ Or.inr hp
      have heq_idx :
          (⟨d + 2 - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne (d + 2))) Nat.one_pos⟩ :
            Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      rw [heq_idx, MeasureTheory.integral_toSphere_fin_succ_real d hcont.integrable_toSphere]
      have hslice : ∀ θ : ℝ,
          (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            |(MeasureTheory.sphereSlice η θ).1 (Fin.last (d + 1))| ^ p
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
          |Real.sin θ| ^ p *
            (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real univ := by
        intro θ
        simp_rw [MeasureTheory.sphereSlice_last, integral_const, smul_eq_mul, mul_comm]
      simp_rw [hslice, ← mul_assoc]
      rw [intervalIntegral.integral_mul_const]
      refine mul_pos ?_ (toSphere_real_univ_pos (d + 1))
      have hab : -Real.pi / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
      have hcont_θ : Continuous (fun θ : ℝ ↦ Real.cos θ ^ d * |Real.sin θ| ^ p) :=
        (Real.continuous_cos.pow d).mul (Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr hp)
      refine intervalIntegral.integral_pos hab hcont_θ.continuousOn (fun θ hθ ↦ ?_) ?_
      · have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
        exact mul_nonneg (pow_nonneg hcos_nn d) (rpow_nonneg (abs_nonneg _) p)
      · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        have hcos4 : 0 < Real.cos (Real.pi / 4) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hsin4 : 0 < Real.sin (Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        exact mul_pos (pow_pos hcos4 d) (rpow_pos_of_pos (abs_pos.mpr hsin4.ne') p)

private lemma lemInt_case_ge (n : ℕ) [NeZero n] {α : ℝ} (hα : (n : ℝ) ≤ α) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin n → ℝ), (∀ i, 0 < s i) → Antitone s →
        c * lemIntTarget n s α ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
            C * lemIntTarget n s α := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩
  let p := α - (n : ℝ)
  have hp : 0 ≤ p := sub_nonneg.mpr hα
  let c := ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |x.1 lastIdx| ^ p
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let C := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
  have hc_pos : 0 < c := integral_toSphere_abs_last_rpow_pos n hp
  have hcont_abs : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      |x.1 lastIdx| ^ p) :=
    (((EuclideanSpace.proj lastIdx).continuous.comp continuous_subtype_val).abs).rpow_const
      fun _ ↦ Or.inr hp
  have hc_le_C : c ≤ C := by
    have h1 : c ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      refine integral_mono hcont_abs.integrable_toSphere (integrable_const 1) fun x ↦ ?_
      have hle1 : |x.1 lastIdx| ≤ 1 := by
        calc |x.1 lastIdx| = ‖x.1 lastIdx‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 lastIdx
          _ = 1 := norm_eq_of_mem_sphere x
      exact rpow_le_one (abs_nonneg _) hle1 hp
    simpa [C] using h1
  refine ⟨c, C, hc_pos, hc_le_C, fun s hs hmono ↦ ?_⟩
  rw [lemIntTarget_of_le n s hα, lemPRF_diag_power_reducing hs α]
  have hs_inv_pos : ∀ i, 0 < (s i)⁻¹ := fun i ↦ inv_pos.mpr (hs i)
  have hcont_inv : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖WithLp.toLp 2 (fun i ↦ (s i)⁻¹ * x.1 i)‖ ^ p) :=
    continuous_diagNorm_rpow hs_inv_pos p
  have hpow_eq : ((s lastIdx)⁻¹) ^ p = s lastIdx ^ ((n : ℝ) - α) := by
    rw [Real.inv_rpow (hs lastIdx).le, ← Real.rpow_neg (hs lastIdx).le]
    congr 1; ring
  have hprod_nn : 0 ≤ (∏ i : Fin n, s i)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ (hs i).le)
  constructor
  · calc c * ((∏ i : Fin n, s i)⁻¹ * s lastIdx ^ ((n : ℝ) - α))
        = (∏ i : Fin n, s i)⁻¹ * (s lastIdx ^ ((n : ℝ) - α) * c) := by ring
      _ ≤ (∏ i : Fin n, s i)⁻¹ *
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖WithLp.toLp 2 (fun i ↦ (s i)⁻¹ * x.1 i)‖ ^ p
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
          refine mul_le_mul_of_nonneg_left ?_ hprod_nn
          rw [← hpow_eq, ← integral_const_mul]
          refine integral_mono (hcont_abs.integrable_toSphere.const_mul _)
            hcont_inv.integrable_toSphere fun x ↦ ?_
          rw [← Real.mul_rpow (hs_inv_pos lastIdx).le (abs_nonneg _)]
          refine rpow_le_rpow (mul_nonneg (hs_inv_pos lastIdx).le (abs_nonneg _)) ?_ hp
          rw [← sq_le_sq₀ (mul_nonneg (hs_inv_pos lastIdx).le (abs_nonneg _)) (norm_nonneg _),
            diagNorm_sq]
          have hterm : ((s lastIdx)⁻¹ * |x.1 lastIdx|) ^ 2 = ((s lastIdx)⁻¹ * x.1 lastIdx) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
          rw [hterm]
          exact Finset.single_le_sum (f := fun i ↦ ((s i)⁻¹ * x.1 i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ lastIdx)
  · calc (∏ i : Fin n, s i)⁻¹ *
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖WithLp.toLp 2 (fun i ↦ (s i)⁻¹ * x.1 i)‖ ^ p
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        ≤ (∏ i : Fin n, s i)⁻¹ * (C * s lastIdx ^ ((n : ℝ) - α)) := by
          refine mul_le_mul_of_nonneg_left ?_ hprod_nn
          rw [← hpow_eq]
          have hconst : C * ((s lastIdx)⁻¹) ^ p =
              ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((s lastIdx)⁻¹) ^ p
                ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
            simp [C]
          rw [hconst]
          refine integral_mono hcont_inv.integrable_toSphere (integrable_const _) fun x ↦ ?_
          refine rpow_le_rpow (norm_nonneg _) ?_ hp
          rw [← sq_le_sq₀ (norm_nonneg _) (hs_inv_pos lastIdx).le, diagNorm_sq]
          have hx_sq : ∑ i : Fin n, (x.1 i) ^ 2 = 1 := by
            have h1 := EuclideanSpace.norm_sq_eq x.1
            rw [norm_eq_of_mem_sphere x, one_pow] at h1
            simpa [Real.norm_eq_abs, sq_abs] using h1.symm
          calc ∑ i : Fin n, ((s i)⁻¹ * x.1 i) ^ 2
              ≤ ∑ i : Fin n, ((s lastIdx)⁻¹) ^ 2 * (x.1 i) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [mul_pow]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hle_inv : (s i)⁻¹ ≤ (s lastIdx)⁻¹ := by
                  refine inv_anti₀ (hs lastIdx) (hmono ?_)
                  change i.1 ≤ n - 1
                  omega
                nlinarith [hs_inv_pos i]
            _ = ((s lastIdx)⁻¹) ^ 2 * ∑ i : Fin n, (x.1 i) ^ 2 := by rw [← Finset.mul_sum]
            _ = ((s lastIdx)⁻¹) ^ 2 := by rw [hx_sq, mul_one]
      _ = C * ((∏ i : Fin n, s i)⁻¹ * s lastIdx ^ ((n : ℝ) - α)) := by ring

private lemma integral_inv_linear_eq_log {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    ∫ t in (0 : ℝ)..u, (a * t + b)⁻¹ = a⁻¹ * Real.log (1 + u * (a / b)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ a⁻¹ * Real.log (a * x + b)) (a * t + b)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hu] at ht
    have hpos : 0 < a * t + b := by nlinarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ a * x + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (a * x + b)) (a / (a * t + b)) t :=
      h1.log hpos.ne'
    have h3 := h2.const_mul a⁻¹
    have hval : a⁻¹ * (a / (a * t + b)) = (a * t + b)⁻¹ := by field_simp [ha.ne', hpos.ne']
    rwa [hval] at h3
  have hcont : ContinuousOn (fun t : ℝ ↦ (a * t + b)⁻¹) (Icc 0 u) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have : 0 < a * t + b := by nlinarith [ht.1]
    exact this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hu)]
  have hpos_u : 0 < a * u + b := by nlinarith
  rw [mul_zero, zero_add, ← mul_sub, ← Real.log_div hpos_u.ne' hb.ne']
  congr 2; field_simp [hb.ne']; ring

private lemma sphere_fin_two_diag_inv_eq_integral {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i * z.1 i)‖ ^ (-(1 : ℝ))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
    4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹ := by
  have ha : 0 < a := hb.trans_le hba
  let s2 : Fin 2 → ℝ := ![a, b]
  have hs2 : ∀ i : Fin 2, 0 < s2 i := fun i ↦ by fin_cases i <;> assumption
  have hcont : Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ‖WithLp.toLp 2 (fun i : Fin 2 ↦ s2 i * z.1 i)‖ ^ (-(1 : ℝ))) :=
    continuous_diagNorm_rpow hs2 (-1)
  have hrad_pos : ∀ θ : ℝ, 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hab2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hmin : b ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      nlinarith [sq_nonneg (Real.cos θ)]
    nlinarith
  rw [MeasureTheory.integral_toSphere_fin_succ_real 0 hcont.integrable_toSphere]
  have hslice_val : ∀ θ : ℝ,
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖WithLp.toLp 2 (fun i : Fin 2 ↦ s2 i * (MeasureTheory.sphereSlice η θ).1 i)‖ ^ (-(1 : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) =
      2 * (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    intro θ
    have hpt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖WithLp.toLp 2 (fun i : Fin 2 ↦ s2 i * (MeasureTheory.sphereSlice η θ).1 i)‖ ^ (-(1 : ℝ))
          = (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      intro η
      have hnorm_sq :
          ‖WithLp.toLp 2 (fun i : Fin 2 ↦ s2 i * (MeasureTheory.sphereSlice η θ).1 i)‖ ^ 2 =
          a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        rw [diagNorm_sq_sphereSlice]
        have hη1 : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ s2 i.castSucc * η.1 i)‖ ^ 2 = a ^ 2 := by
          rw [diagNorm_sq, Fin.sum_univ_one]
          have hsq := EuclideanSpace.norm_sq_eq η.1
          rw [norm_eq_of_mem_sphere η, one_pow, Fin.sum_univ_one] at hsq
          have hη0 : (η.1 0) ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
          change (a * η.1 0) ^ 2 = a ^ 2
          rw [mul_pow, hη0, mul_one]
        rw [hη1]
        change Real.cos θ ^ 2 * a ^ 2 + b ^ 2 * Real.sin θ ^ 2 = _
        ring
      have hnorm_eq :
          ‖WithLp.toLp 2 (fun i : Fin 2 ↦ s2 i * (MeasureTheory.sphereSlice η θ).1 i)‖ =
          Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
        rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq, Real.rpow_neg_one]
    simp_rw [hpt, integral_const, smul_eq_mul, MeasureTheory.toSphere_real_univ_fin_one]
  simp_rw [pow_zero, one_mul, hslice_val, intervalIntegral.integral_const_mul]
  have hcont_f : Continuous (fun θ : ℝ ↦
      (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun θ ↦ ?_
    exact (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (μ := volume) (-Real.pi / 2) 0)
    (hcont_f.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
  rw [← hsplit]
  have heven :
      (∫ θ in (-Real.pi / 2)..(0 : ℝ),
        (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹) 0
      (a := 0) (b := Real.pi / 2)
    simp only [zero_sub, neg_zero, ← neg_div] at hcomp
    have heq_fn : (fun θ : ℝ ↦
        (Real.sqrt (a ^ 2 * Real.cos (-θ) ^ 2 + b ^ 2 * Real.sin (-θ) ^ 2))⁻¹) =
        fun θ : ℝ ↦ (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      ext θ; simp [Real.cos_neg, Real.sin_neg]
    rw [heq_fn] at hcomp
    exact hcomp.symm
  rw [heven, ← two_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
    (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hsub
  rw [← hsub]; ring

private lemma sphere_fin_two_diag_inv_estimate :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {a b : ℝ}, 0 < b → b ≤ a →
        c * (a⁻¹ * (1 + Real.log (a / b))) ≤
            (∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i * z.1 i)‖ ^ (-(1 : ℝ))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) ∧
          (∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (![a, b] : Fin 2 → ℝ) i * z.1 i)‖ ^ (-(1 : ℝ))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) ≤
            C * (a⁻¹ * (1 + Real.log (a / b))) := by
  let c₀ := min (Real.log 2 / 2) (1 / 2)
  let κ := min (2 / Real.pi) (Real.cos 1)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1_lt_pi2 : (1 : ℝ) < Real.pi / 2 := by linarith
  have hcos1_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1_lt_pi2⟩
  have hsin1_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
  have hκ_pos : 0 < κ := lt_min (by positivity) hcos1_pos
  have hc₀_pos : 0 < c₀ := lt_min (half_pos (Real.log_pos one_lt_two)) (by norm_num)
  let C₀ := (Real.sqrt 2 / κ) * max (Real.log 2) 1 + (Real.pi / 2 - 1) / Real.sin 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hc_le_C : 4 * c₀ ≤ max (4 * c₀) (4 * C₀) := le_max_left _ _
  refine ⟨4 * c₀, max (4 * c₀) (4 * C₀), by positivity, hc_le_C, fun {a b} hb hba ↦ ?_⟩
  rw [sphere_fin_two_diag_inv_eq_integral hb hba]
  have ha : 0 < a := hb.trans_le hba
  have hM : 1 ≤ a / b := (one_le_div hb).mpr hba
  have hlogM_nn : 0 ≤ Real.log (a / b) := Real.log_nonneg hM
  have hrad_pos' : ∀ t : ℝ, 0 < a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := fun t ↦ by
    have hcs := Real.sin_sq_add_cos_sq t
    have hab2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hmin : b ^ 2 ≤ a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
      nlinarith [sq_nonneg (Real.sin t)]
    nlinarith
  have hcont_g : Continuous (fun t : ℝ ↦
      (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun t ↦ ?_
    exact (Real.sqrt_pos.mpr (hrad_pos' t)).ne'
  constructor
  · have hlow_int :
        a⁻¹ * Real.log (1 + Real.pi / 2 * (a / b)) ≤
          ∫ t in (0 : ℝ)..(Real.pi / 2),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹ := by
      rw [← integral_inv_linear_eq_log ha hb (by positivity)]
      have hcont_lin : ContinuousOn (fun t : ℝ ↦ (a * t + b)⁻¹) (Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
        have : 0 < a * t + b := by nlinarith [ht.1]
        exact this.ne'
      refine intervalIntegral.integral_mono_on (by positivity)
        (hcont_lin.intervalIntegrable_of_Icc (by positivity))
        (hcont_g.intervalIntegrable _ _) fun t ht ↦ ?_
      have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2]⟩
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
      have hsin_le : Real.sin t ≤ t := Real.sin_le ht.1
      have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
      have hsq_le : a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 ≤ (a * t + b) ^ 2 := by
        have h1 : (a * Real.sin t) ^ 2 ≤ (a * t) ^ 2 :=
          sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_left hsin_le ha.le)
        have h2 : (b * Real.cos t) ^ 2 ≤ b ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
        nlinarith [mul_nonneg (mul_nonneg ha.le ht.1) hb.le]
      have hsqrt_le : Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ≤ a * t + b :=
        (Real.sqrt_le_left (by nlinarith [ht.1])).mpr hsq_le
      exact inv_anti₀ (Real.sqrt_pos.mpr (hrad_pos' t)) hsqrt_le
    have hlog_low : c₀ * (1 + Real.log (a / b)) ≤ Real.log (1 + Real.pi / 2 * (a / b)) := by
      have h1 : Real.log 2 ≤ Real.log (1 + Real.pi / 2 * (a / b)) :=
        Real.log_le_log zero_lt_two (by nlinarith)
      have h2 : Real.log (a / b) ≤ Real.log (1 + Real.pi / 2 * (a / b)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hc1 : c₀ ≤ Real.log 2 / 2 := min_le_left _ _
      have hc2 : c₀ ≤ 1 / 2 := min_le_right _ _
      nlinarith
    calc 4 * c₀ * (a⁻¹ * (1 + Real.log (a / b)))
        = 4 * (a⁻¹ * (c₀ * (1 + Real.log (a / b)))) := by ring
      _ ≤ 4 * (a⁻¹ * Real.log (1 + Real.pi / 2 * (a / b))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_low (inv_nonneg.mpr ha.le)) (by norm_num)
      _ ≤ 4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hlow_int (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (4 * c₀) (4 * C₀))
      (mul_nonneg (inv_nonneg.mpr ha.le) (by linarith)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 1) (hcont_g.intervalIntegrable 1 (Real.pi / 2))]
    have hpart1 :
        (∫ t in (0 : ℝ)..(1 : ℝ),
          (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) ≤
        ((Real.sqrt 2 / κ) * max (Real.log 2) 1) * (a⁻¹ * (1 + Real.log (a / b))) := by
      have hcont_lin : ContinuousOn (fun t : ℝ ↦ (Real.sqrt 2 / κ) * (a * t + b)⁻¹) (Icc 0 1) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
        have : 0 < a * t + b := by nlinarith [ht.1]
        exact this.ne'
      have hmono1 :
          (∫ t in (0 : ℝ)..(1 : ℝ),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) ≤
          ∫ t in (0 : ℝ)..(1 : ℝ), (Real.sqrt 2 / κ) * (a * t + b)⁻¹ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont_g.intervalIntegrable 0 1)
          (hcont_lin.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
        have hsin_ge : 2 / Real.pi * t ≤ Real.sin t :=
          Real.mul_le_sin ht.1 (ht.2.trans h1_lt_pi2.le)
        have hcos_ge : Real.cos 1 ≤ Real.cos t :=
          Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith) ht.2
        have hlin_le : κ * (a * t + b) ≤ a * Real.sin t + b * Real.cos t := by
          have hκ1 : κ ≤ 2 / Real.pi := min_le_left _ _
          have hκ2 : κ ≤ Real.cos 1 := min_le_right _ _
          have h1 : κ * (a * t) ≤ a * Real.sin t := by
            have : κ * t ≤ 2 / Real.pi * t := mul_le_mul_of_nonneg_right hκ1 ht.1
            nlinarith
          have h2 : κ * b ≤ b * Real.cos t := by nlinarith
          linarith
        have hpos_lin : 0 < a * t + b := by nlinarith [ht.1]
        have hsqrt_ge :
            (κ / Real.sqrt 2) * (a * t + b) ≤
              Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
          have hsq : ((κ / Real.sqrt 2) * (a * t + b)) ^ 2 ≤
              a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
            have h2 : (a * Real.sin t + b * Real.cos t) ^ 2 ≤
                2 * (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
              nlinarith [sq_nonneg (a * Real.sin t - b * Real.cos t)]
            have h3 : (κ * (a * t + b)) ^ 2 ≤ (a * Real.sin t + b * Real.cos t) ^ 2 := by
              have : 0 ≤ κ * (a * t + b) := mul_nonneg hκ_pos.le hpos_lin.le
              nlinarith
            have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            rw [mul_pow, div_pow, hsq2]
            linarith
          exact (Real.le_sqrt (by positivity) (hrad_pos' t).le).mpr hsq
        have hinv := inv_anti₀
          (mul_pos (div_pos hκ_pos (Real.sqrt_pos.mpr zero_lt_two)) hpos_lin) hsqrt_ge
        calc (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹
            ≤ ((κ / Real.sqrt 2) * (a * t + b))⁻¹ := hinv
          _ = (Real.sqrt 2 / κ) * (a * t + b)⁻¹ := by rw [mul_inv, inv_div]
      rw [intervalIntegral.integral_const_mul, integral_inv_linear_eq_log ha hb zero_le_one,
        one_mul] at hmono1
      have hlog_up : Real.log (1 + a / b) ≤ max (Real.log 2) 1 * (1 + Real.log (a / b)) := by
        have h1 : Real.log (1 + a / b) ≤ Real.log (2 * (a / b)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul two_ne_zero (by positivity)] at h1
        have hm1 : Real.log 2 ≤ max (Real.log 2) 1 := le_max_left _ _
        have hm2 : (1 : ℝ) ≤ max (Real.log 2) 1 := le_max_right _ _
        nlinarith
      calc (∫ t in (0 : ℝ)..(1 : ℝ),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹)
          ≤ Real.sqrt 2 / κ * (a⁻¹ * Real.log (1 + a / b)) := hmono1
        _ ≤ Real.sqrt 2 / κ * (a⁻¹ * (max (Real.log 2) 1 * (1 + Real.log (a / b)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_up (inv_nonneg.mpr ha.le)) (by positivity)
        _ = (Real.sqrt 2 / κ * max (Real.log 2) 1) * (a⁻¹ * (1 + Real.log (a / b))) := by ring
    have hpart2 :
        (∫ t in (1 : ℝ)..(Real.pi / 2),
          (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) ≤
        ((Real.pi / 2 - 1) / Real.sin 1) * (a⁻¹ * (1 + Real.log (a / b))) := by
      have hmono2 :
          (∫ t in (1 : ℝ)..(Real.pi / 2),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) ≤
          ∫ _ in (1 : ℝ)..(Real.pi / 2), (a * Real.sin 1)⁻¹ := by
        refine intervalIntegral.integral_mono_on h1_lt_pi2.le
          (hcont_g.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
        have hsin_ge : Real.sin 1 ≤ Real.sin t :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2 ht.1
        have hsqrt_ge : a * Real.sin 1 ≤
            Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
          refine (Real.le_sqrt (mul_nonneg ha.le hsin1_pos.le) (hrad_pos' t).le).mpr ?_
          have hsq : (a * Real.sin 1) ^ 2 ≤ a ^ 2 * Real.sin t ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
          nlinarith [sq_nonneg (b * Real.cos t)]
        exact inv_anti₀ (mul_pos ha hsin1_pos) hsqrt_ge
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono2
      have h1_le : (1 : ℝ) ≤ 1 + Real.log (a / b) := by linarith
      calc (∫ t in (1 : ℝ)..(Real.pi / 2),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹)
          ≤ (Real.pi / 2 - 1) * (a * Real.sin 1)⁻¹ := hmono2
        _ = ((Real.pi / 2 - 1) / Real.sin 1) * a⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring
        _ ≤ ((Real.pi / 2 - 1) / Real.sin 1) * (a⁻¹ * (1 + Real.log (a / b))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_mul_of_one_le_right (inv_nonneg.mpr ha.le) h1_le
    calc 4 * ((∫ t in (0 : ℝ)..(1 : ℝ),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹) +
          (∫ t in (1 : ℝ)..(Real.pi / 2),
            (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))⁻¹))
        ≤ 4 * (((Real.sqrt 2 / κ) * max (Real.log 2) 1) * (a⁻¹ * (1 + Real.log (a / b))) +
            ((Real.pi / 2 - 1) / Real.sin 1) * (a⁻¹ * (1 + Real.log (a / b)))) := by linarith
      _ = 4 * C₀ * (a⁻¹ * (1 + Real.log (a / b))) := by simp only [C₀]; ring

private lemma lemInt_case_not_nat (n : ℕ) [NeZero n] {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (hnot : ∀ k : ℕ, (k : ℝ) ≠ α) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin n → ℝ), (∀ i, 0 < s i) → Antitone s →
        c * lemIntTarget n s α ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
            C * lemIntTarget n s α := by
  set l := Nat.floor α + 1
  have hln : l ≤ n := Nat.succ_le_of_lt ((Nat.floor_lt hα0.le).mpr hαn)
  have hl1 : 1 ≤ l := Nat.le_add_left 1 _
  have : NeZero l := ⟨by omega⟩
  have hceil_eq : Nat.ceil α = l := by
    have hfl_lt : (Nat.floor α : ℝ) < α :=
      lt_of_le_of_ne (Nat.floor_le hα0.le) (hnot (Nat.floor α))
    have hα_lt : α < (l : ℝ) := by
      have := Nat.lt_floor_add_one α
      push_cast [l]; linarith
    refine le_antisymm (Nat.ceil_le.mpr hα_lt.le) ?_
    have hfl_lt_ceil : Nat.floor α < Nat.ceil α := by
      by_contra hle; push Not at hle
      have : α ≤ (Nat.floor α : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast hle)
      linarith
    omega
  set β := (l : ℝ) - α
  have hβ0 : 0 < β := by
    have := Nat.lt_floor_add_one α
    simp only [β, l]; push_cast; linarith
  have hβ1 : β < 1 := by
    have hfl_lt : (Nat.floor α : ℝ) < α :=
      lt_of_le_of_ne (Nat.floor_le hα0.le) (hnot (Nat.floor α))
    simp only [β, l]; push_cast; linarith
  have hβl : β < (l : ℝ) := hβ1.trans_le (by exact_mod_cast hl1)
  have hfl_β : Nat.floor β = 0 := Nat.floor_eq_zero.mpr hβ1
  obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hred1⟩ := lemL_spherical_diag_reduce n hα0 hαn
  obtain ⟨c₂, C₂, hc₂_pos, hc₂_le, hred2⟩ := lemL_spherical_diag_reduce l hβ0 hβl
  refine ⟨2 * c₁ * c₂, 2 * C₁ * C₂, by positivity, by nlinarith, fun s hs hmono ↦ ?_⟩
  rw [lemIntTarget_of_not_nat n s hα0 hαn hnot]
  have hr1 := hred1 s hs hmono
  let sTop : Fin l → ℝ := fun i ↦ s (Fin.castLE hln i)
  have hsTop : ∀ i, 0 < sTop i := fun i ↦ hs _
  have hmonoTop : Antitone sTop := fun i j hij ↦ hmono hij
  have hprf := lemPRF_diag_power_reducing hsTop α
  have hexp_eq : α - (l : ℝ) = -β := by simp [β]
  rw [hexp_eq] at hprf
  let p : Fin l → ℝ := fun i ↦ (sTop (Fin.rev i))⁻¹
  have hp_pos : ∀ i, 0 < p i := fun i ↦ inv_pos.mpr (hsTop _)
  have hp_anti : Antitone p := fun i j hij ↦
    inv_anti₀ (hsTop _) (hmonoTop (Fin.rev_le_rev.mpr hij))
  have hperm :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ p i * x.1 i)‖ ^ (-β)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ (sTop i)⁻¹ * x.1 i)‖ ^ (-β)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere :=
    integral_toSphere_diag_comp_perm Fin.revPerm (fun i ↦ (sTop i)⁻¹) (-β)
  have hr2 := hred2 p hp_pos hp_anti
  have hfin1_eval :
      (∫ y : sphere (0 : EuclideanSpace ℝ (Fin (Nat.floor β + 1))) 1,
        ‖WithLp.toLp 2 (fun i : Fin (Nat.floor β + 1) ↦
          p (Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt hβ0.le).mpr hβl)) i) * y.1 i)‖ ^ (-β)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Nat.floor β + 1)))).toSphere) =
      2 * s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α) := by
    have h1eq : Nat.floor β + 1 = 1 := by omega
    have hpt : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖WithLp.toLp 2 (fun i : Fin 1 ↦ p ⟨0, by omega⟩ * y.1 i)‖ ^ (-β) =
        s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α) := by
      intro y
      have hsq := EuclideanSpace.norm_sq_eq y.1
      rw [norm_eq_of_mem_sphere y, one_pow, Fin.sum_univ_one] at hsq
      have hy0 : (y.1 0) ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
      have hnorm : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ p ⟨0, by omega⟩ * y.1 i)‖ = p ⟨0, by omega⟩ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (hp_pos _).le, diagNorm_sq, Fin.sum_univ_one,
          mul_pow, hy0, mul_one]
      rw [hnorm]
      have hp0 : p ⟨0, by omega⟩ = (s ⟨Nat.ceil α - 1, by omega⟩)⁻¹ := by
        simp only [p, sTop, Fin.castLE, Fin.rev]
        congr 2; ext; simp [hceil_eq]
      rw [hp0, Real.inv_rpow (hs _).le, Real.rpow_neg (hs _).le, inv_inv]
      simp [β, hceil_eq]
    have hcast := integral_toSphere_diag_cast h1eq
      (fun i : Fin (Nat.floor β + 1) ↦
        p (Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt hβ0.le).mpr hβl)) i))
      (fun _ : Fin 1 ↦ p ⟨0, by omega⟩)
      (fun i ↦ by congr 1; ext; change i.1 = 0; omega) (-β)
    rw [hcast]
    simp_rw [hpt, integral_const, smul_eq_mul, MeasureTheory.toSphere_real_univ_fin_one]
  dsimp only at hr2
  rw [hfin1_eval] at hr2
  have hprod_eq : (∏ i : Fin l, sTop i) = ∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1 := by
    rw [hceil_eq]
    exact prod_castLE_eq_prod_ite hln s
  have hprod_nn : 0 ≤ (∏ i : Fin l, sTop i)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ (hsTop i).le)
  have hI_l_low :
      (∏ i : Fin l, sTop i)⁻¹ * (c₂ * (2 * s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)))
        ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
          ‖WithLp.toLp 2 (fun i ↦ sTop i * x.1 i)‖ ^ (-α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere := by
    rw [hprf, ← hperm]
    exact mul_le_mul_of_nonneg_left hr2.1 hprod_nn
  have hI_l_hi :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ sTop i * x.1 i)‖ ^ (-α)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) ≤
      (∏ i : Fin l, sTop i)⁻¹ *
        (C₂ * (2 * s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α))) := by
    rw [hprf, ← hperm]
    exact mul_le_mul_of_nonneg_left hr2.2 hprod_nn
  constructor
  · calc 2 * c₁ * c₂ * ((∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1)⁻¹ *
            s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α))
        = c₁ * ((∏ i : Fin l, sTop i)⁻¹ *
            (c₂ * (2 * s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)))) := by
          rw [hprod_eq]; ring
      _ ≤ c₁ * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
            ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-α)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) :=
          mul_le_mul_of_nonneg_left hI_l_low hc₁_pos.le
      _ ≤ _ := hr1.1
  · calc _ ≤ C₁ * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
            ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-α)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) := hr1.2
      _ ≤ C₁ * ((∏ i : Fin l, sTop i)⁻¹ *
            (C₂ * (2 * s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)))) :=
          mul_le_mul_of_nonneg_left hI_l_hi (hc₁_pos.le.trans hc₁_le)
      _ = 2 * C₁ * C₂ * ((∏ i : Fin n, if i.1 < Nat.ceil α then s i else 1)⁻¹ *
            s ⟨Nat.ceil α - 1, by omega⟩ ^ ((Nat.ceil α : ℝ) - α)) := by
          rw [hprod_eq]; ring

private lemma lemInt_case_nat (n : ℕ) [NeZero n] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin n → ℝ), (∀ i, 0 < s i) → Antitone s →
        c * lemIntTarget n s (k : ℝ) ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-(k : ℝ))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-(k : ℝ))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
            C * lemIntTarget n s (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkn_r : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  set l := Nat.floor (k : ℝ) + 1
  have hl_eq : l = k + 1 := by simp [l, Nat.floor_natCast]
  have hln : l ≤ n := by omega
  have hl2 : 2 ≤ l := by omega
  have : NeZero l := ⟨by omega⟩
  have h1l : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
  obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hred1⟩ := lemL_spherical_diag_reduce n hk0 hkn_r
  obtain ⟨c₂, C₂, hc₂_pos, hc₂_le, hred2⟩ := lemL_spherical_diag_reduce l zero_lt_one h1l
  obtain ⟨c₃, C₃, hc₃_pos, hc₃_le, hfin2⟩ := sphere_fin_two_diag_inv_estimate
  refine ⟨c₁ * c₂ * c₃, C₁ * C₂ * C₃, by positivity,
    by nlinarith [mul_pos hc₁_pos hc₂_pos,
      mul_le_mul hc₁_le hc₂_le hc₂_pos.le (hc₁_pos.le.trans hc₁_le)],
    fun s hs hmono ↦ ?_⟩
  rw [lemIntTarget_of_natCast n s hk1 hkn]
  have hr1 := hred1 s hs hmono
  let sTop : Fin l → ℝ := fun i ↦ s (Fin.castLE hln i)
  have hsTop : ∀ i, 0 < sTop i := fun i ↦ hs _
  have hmonoTop : Antitone sTop := fun i j hij ↦ hmono hij
  have hprf := lemPRF_diag_power_reducing hsTop (k : ℝ)
  have hexp_eq : (k : ℝ) - (l : ℝ) = -(1 : ℝ) := by rw [hl_eq]; push_cast; ring
  rw [hexp_eq] at hprf
  let p : Fin l → ℝ := fun i ↦ (sTop (Fin.rev i))⁻¹
  have hp_pos : ∀ i, 0 < p i := fun i ↦ inv_pos.mpr (hsTop _)
  have hp_anti : Antitone p := fun i j hij ↦
    inv_anti₀ (hsTop _) (hmonoTop (Fin.rev_le_rev.mpr hij))
  have hperm :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ p i * x.1 i)‖ ^ (-(1 : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ (sTop i)⁻¹ * x.1 i)‖ ^ (-(1 : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere :=
    integral_toSphere_diag_comp_perm Fin.revPerm (fun i ↦ (sTop i)⁻¹) (-1)
  have hr2 := hred2 p hp_pos hp_anti
  set a := (s ⟨k, hkn⟩)⁻¹
  set b := (s ⟨k - 1, by omega⟩)⁻¹
  have hb_pos : 0 < b := inv_pos.mpr (hs _)
  have hba : b ≤ a := inv_anti₀ (hs _) (hmono (by change k - 1 ≤ k; omega))
  have hf2 := hfin2 hb_pos hba
  have h2eq : Nat.floor (1 : ℝ) + 1 = 2 := by simp
  have hp0 : p ⟨0, by omega⟩ = a := by
    simp only [p, sTop, a, Fin.castLE, Fin.rev]
    congr 2; ext; simp [hl_eq]
  have hp1 : p ⟨1, by omega⟩ = b := by
    simp only [p, sTop, b, Fin.castLE, Fin.rev]
    congr 2; ext; simp [hl_eq]
  have hfin2_eq := integral_toSphere_diag_cast h2eq
    (fun i : Fin (Nat.floor (1 : ℝ) + 1) ↦
      p (Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt zero_le_one).mpr h1l)) i))
    (![a, b] : Fin 2 → ℝ) (fun i ↦ by
      have hi : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hi with h0 | h1
      · have hci : Fin.cast h2eq i = 0 := Fin.ext h0
        rw [hci, Matrix.cons_val_zero]
        have hli : Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt zero_le_one).mpr h1l)) i =
            ⟨0, by omega⟩ := Fin.ext h0
        rw [hli, hp0]
      · have hci : Fin.cast h2eq i = 1 := Fin.ext h1
        rw [hci, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hli : Fin.castLE (Nat.succ_le_of_lt ((Nat.floor_lt zero_le_one).mpr h1l)) i =
            ⟨1, by omega⟩ := Fin.ext h1
        rw [hli, hp1]) (-(1 : ℝ))
  dsimp only at hr2
  rw [hfin2_eq] at hr2
  have hprod_split :
      (∏ i : Fin l, sTop i) = (∏ i : Fin n, if i.1 < k then s i else 1) * s ⟨k, hkn⟩ := by
    rw [prod_castLE_eq_prod_ite hln s, hl_eq]
    have hsplit_ite :
        (fun i : Fin n ↦ if i.1 < k + 1 then s i else 1) =
        fun i : Fin n ↦ (if i.1 < k then s i else 1) * (if i = ⟨k, hkn⟩ then s i else 1) := by
      ext i
      by_cases hi1 : i.1 < k
      · have hne : i ≠ ⟨k, hkn⟩ := fun h ↦ by simp [h] at hi1
        have hi2 : i.1 < k + 1 := Nat.lt_succ_of_lt hi1
        simp [hi1, hi2, hne]
      · by_cases hi2 : i = ⟨k, hkn⟩
        · subst hi2; simp
        · have hnot : ¬ (i.1 < k + 1) := fun hlt ↦ hi2 (Fin.ext (by dsimp; omega))
          simp [hi1, hi2, hnot]
    rw [hsplit_ite, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have hcancel :
      (∏ i : Fin l, sTop i)⁻¹ * (a⁻¹ * (1 + Real.log (a / b))) =
        (∏ i : Fin n, if i.1 < k then s i else 1)⁻¹ *
          (1 + Real.log (s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩)) := by
    have hab_div : a / b = s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩ := by
      simp only [a, b]; field_simp [(hs _).ne']
    have ha_inv : a⁻¹ = s ⟨k, hkn⟩ := inv_inv _
    rw [hprod_split, hab_div, ha_inv, mul_inv]
    have hsk_ne : s ⟨k, hkn⟩ ≠ 0 := (hs _).ne'
    field_simp [hsk_ne]
  have hprod_nn : 0 ≤ (∏ i : Fin l, sTop i)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ (hsTop i).le)
  have hI_l_low :
      (∏ i : Fin l, sTop i)⁻¹ * (c₂ * (c₃ * (a⁻¹ * (1 + Real.log (a / b))))) ≤
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
          ‖WithLp.toLp 2 (fun i ↦ sTop i * x.1 i)‖ ^ (-(k : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere := by
    rw [hprf, ← hperm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hf2.1 hc₂_pos.le).trans hr2.1)
      hprod_nn
  have hI_l_hi :
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
        ‖WithLp.toLp 2 (fun i ↦ sTop i * x.1 i)‖ ^ (-(k : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) ≤
      (∏ i : Fin l, sTop i)⁻¹ * (C₂ * (C₃ * (a⁻¹ * (1 + Real.log (a / b))))) := by
    rw [hprf, ← hperm]
    exact mul_le_mul_of_nonneg_left
      (hr2.2.trans (mul_le_mul_of_nonneg_left hf2.2 (hc₂_pos.le.trans hc₂_le))) hprod_nn
  constructor
  · calc c₁ * c₂ * c₃ * ((∏ i : Fin n, if i.1 < k then s i else 1)⁻¹ *
            (1 + Real.log (s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩)))
        = c₁ * ((∏ i : Fin l, sTop i)⁻¹ * (c₂ * (c₃ * (a⁻¹ * (1 + Real.log (a / b)))))) := by
          rw [← hcancel]; ring
      _ ≤ c₁ * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
            ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-(k : ℝ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) :=
          mul_le_mul_of_nonneg_left hI_l_low hc₁_pos.le
      _ ≤ _ := hr1.1
  · calc _ ≤ C₁ * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin l)) 1,
            ‖WithLp.toLp 2 (fun i ↦ sTop i * y.1 i)‖ ^ (-(k : ℝ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin l))).toSphere) := hr1.2
      _ ≤ C₁ * ((∏ i : Fin l, sTop i)⁻¹ * (C₂ * (C₃ * (a⁻¹ * (1 + Real.log (a / b)))))) :=
          mul_le_mul_of_nonneg_left hI_l_hi (hc₁_pos.le.trans hc₁_le)
      _ = C₁ * C₂ * C₃ * ((∏ i : Fin n, if i.1 < k then s i else 1)⁻¹ *
            (1 + Real.log (s ⟨k - 1, by omega⟩ / s ⟨k, hkn⟩))) := by
          rw [← hcancel]; ring

/-- Sharp closed-form estimate for spherical diagonal integrals: for every `n ≥ 1` and `α > 0`,
there exist positive constants `0 < c ≤ C` depending only on `n` and `α` such that for all
antitone positive diagonal weights `s 0 ≥ ... ≥ s (n - 1) > 0`,
`c * lemIntTarget n s α ≤ ∫_{S^{n-1}} ‖diag(s) x‖ ^ (-α) ≤ C * lemIntTarget n s α`. -/
theorem lemInt_diag_sphere_estimate (n : ℕ) [NeZero n] {α : ℝ} (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (s : Fin n → ℝ), (∀ i, 0 < s i) → Antitone s →
        c * lemIntTarget n s α ≤
            (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖WithLp.toLp 2 (fun i ↦ s i * x.1 i)‖ ^ (-α)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ≤
            C * lemIntTarget n s α := by
  by_cases hle : (n : ℝ) ≤ α
  · exact lemInt_case_ge n hle
  · push Not at hle
    by_cases hnat : ∃ k : ℕ, (k : ℝ) = α
    · obtain ⟨k, rfl⟩ := hnat
      have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
      have hkn : k < n := by exact_mod_cast hle
      exact lemInt_case_nat n hk1 hkn
    · push Not at hnat
      exact lemInt_case_not_nat n hα hle hnat

end ClosedFormEstimate

end Papers.arxiv_2404_01962
