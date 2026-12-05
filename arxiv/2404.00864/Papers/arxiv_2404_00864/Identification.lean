module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.IdentificationPolar

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Papers.arxiv_2404_00864.CharFunInversion

/-!
# Identifiability of Multivariate Convolution-$t$ Distributions

This module proves **Theorem `thm:Identify`** (`Convolt.tex` lines 716–723), the distributional
identifiability theorem for multivariate convolution-$t$ distributions from Hansen and Tong
(`arXiv:2404.00864v1`, Section 3.1 and Appendix) under standard Lean axioms.

## Main declarations

* `identifiability_convTMeasure`: **Theorem `thm:Identify`** (`Convolt.tex` lines 716–723) —
  under bijectivity of `Ξ.toEuclideanLin` and `Ξ'.toEuclideanLin`, nonempty clusters,
  `AtMostOneGaussian`, and positive degrees of freedom, equality
  `convTMeasure ι μ Ξ ν = convTMeasure ι' μ' Ξ' ν'` identifies `μ = μ'` and the cluster triplets
  `(n_k, ν_k, Ω_k)` up to a cluster bijection `e : κ ≃ κ'`, where each
  `Ω_k = colBlock Ξ k * (colBlock Ξ k)ᵀ` is symmetric of rank `n_k` and `Ξ * Ξᵀ = ∑ k, Ω_k`.
* `identifiability_convTMeasure_of_det_ne_zero`: square determinant specialization of
  **Theorem `thm:Identify`** (`Convolt.tex` lines 716–723) when `Ξ` and `Ξ'` are presented via
  invertible square submatrices.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2404_00864

section Identification

private lemma tendsto_inv_sq_mul_log_hurstCF_top (s : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.log (hurstCF ⊤ (t * s)))
      atTop (𝓝 (-(s ^ 2 / 2))) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hurstCF_top, Real.log_exp, Real.rpow_neg ht.le,
    show (t ^ (2 : ℝ))⁻¹ = (t ^ 2)⁻¹ by norm_cast]
  field_simp [ht.ne']

private lemma log_hurstCF_coe_eq {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    Real.log (hurstCF (r : WithTop ℝ) (t * s)) =
      Real.log (√(2 * (√r * s * t) / π) * Real.exp (√r * s * t) *
          Real.besselK (r / 2) (√r * s * t)) +
        Real.log (√(π / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))) +
        ((r - 1) / 2) * Real.log (√r * s) + ((r - 1) / 2) * Real.log t - √r * s * t := by
  let x : ℝ := √r * s * t; have hx : 0 < x := by positivity
  let f : ℝ := √(2 * x / π) * Real.exp x * Real.besselK (r / 2) x
  let C : ℝ := √(π / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))
  have hf_pos : 0 < f := by have hK := Real.besselK_pos (r / 2) hx; positivity
  have hC_pos : 0 < C := div_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos (half_pos hr)) (Real.rpow_pos_of_pos two_pos _))
  have hsqrt_prod : √(2 * x / π) * √(π / 2) = x ^ ((1 : ℝ) / 2) := by
    rw [show 2 * x / π = (2 / π) * x by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow x,
      mul_assoc, mul_comm (x ^ ((1 : ℝ) / 2)), ← mul_assoc, ← Real.sqrt_mul (by positivity),
      show (2 / π) * (π / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one, one_mul]
  have hfact : hurstCF (r : WithTop ℝ) (t * s) = f * C * x ^ ((r - 1) / 2) * Real.exp (-x) := by
    rw [hurstCF_coe_of_ne_zero r (mul_pos ht hs).ne',
      show √r * |t * s| = x by rw [abs_of_pos (mul_pos ht hs)]; dsimp [x]; ring]
    dsimp only [f, C]
    calc Real.besselK (r / 2) x * x ^ (r / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))
        = Real.besselK (r / 2) x * (x ^ ((1 : ℝ) / 2) * x ^ ((r - 1) / 2)) /
            (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by rw [← Real.rpow_add hx]; ring_nf
      _ = Real.besselK (r / 2) x * ((√(2 * x / π) * √(π / 2)) * x ^ ((r - 1) / 2)) *
            (Real.exp x * Real.exp (-x)) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by
          rw [hsqrt_prod, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = _ := by ring
  rw [hfact, Real.log_mul (mul_pos (mul_pos hf_pos hC_pos) (Real.rpow_pos_of_pos hx _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hf_pos hC_pos).ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_mul hf_pos.ne' hC_pos.ne', Real.log_rpow hx, Real.log_exp,
    show x = (√r * s) * t from rfl, Real.log_mul (mul_pos (Real.sqrt_pos.mpr hr) hs).ne' ht.ne']
  ring

private lemma tendsto_log_bessel_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ Real.log (√(2 * (√r * s * t) / π) * Real.exp (√r * s * t) *
      Real.besselK (r / 2) (√r * s * t))) atTop (𝓝 0) := by
  have hbes := (Real.tendsto_sqrt_mul_exp_mul_besselK (r / 2)).comp
    (tendsto_id.const_mul_atTop (mul_pos (Real.sqrt_pos.mpr hr) hs))
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hbes
  rw [Real.log_one] at hlog
  exact hlog.congr fun t ↦ by simp only [Function.comp_apply, id_eq, mul_assoc]

private lemma tendsto_inv_mul_log_hurstCF_coe_add {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.log (hurstCF (r : WithTop ℝ) (t * s)) + √r * s * t))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (√(2 * (√r * s * t) / π) *
      Real.exp (√r * s * t) * Real.besselK (r / 2) (√r * s * t))) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul (tendsto_log_bessel_ratio hr hs)
  have hconst : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.log (√(π / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))) +
        ((r - 1) / 2) * Real.log (√r * s))) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const
      (Real.log (√(π / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))) +
        ((r - 1) / 2) * Real.log (√r * s))
  have hlogt : Tendsto (fun t : ℝ ↦ t⁻¹ * (((r - 1) / 2) * Real.log t)) atTop (𝓝 0) := by
    have h0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((r - 1) / 2)
    rw [mul_zero] at h0
    exact h0.congr' (Filter.Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv]; ring)
  have hsum := (h1.add hconst).add hlogt
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [log_hurstCF_coe_eq hr hs ht]; ring

private lemma tendsto_neg_inv_mul_log_hurstCF_coe {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ ↦ -t⁻¹ * Real.log (hurstCF (r : WithTop ℝ) (t * s)))
      atTop (𝓝 (√r * s)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact Tendsto.congr (fun t ↦ by simp) tendsto_const_nhds
  · have hsub := (tendsto_const_nhds (x := √r * s)).sub
      (tendsto_inv_mul_log_hurstCF_coe_add hr hs_pos)
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']; ring

private lemma tendsto_inv_sq_mul_log_hurstCF_coe {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.log (hurstCF (r : WithTop ℝ) (t * s)))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact Tendsto.congr (fun t ↦ by simp) tendsto_const_nhds
  · have h := (tendsto_inv_atTop_zero.mul (tendsto_inv_mul_log_hurstCF_coe_add hr hs_pos)).sub
      (tendsto_inv_atTop_zero.mul_const (√r * s))
    simp only [mul_zero, zero_mul, sub_zero] at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, show (t ^ (2 : ℝ))⁻¹ = (t ^ 2)⁻¹ by norm_cast]
    field_simp [ht.ne']; ring

private lemma eq_of_hurstCF_scale_eq {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : 0 < s) (hs' : 0 < s')
    (heq : ∀ t : ℝ, hurstCF (r : WithTop ℝ) (t * s) = hurstCF (r' : WithTop ℝ) (t * s')) :
    r = r' ∧ s = s' := by
  have hslope_eq : √r * s = √r' * s' := by
    have hl := tendsto_neg_inv_mul_log_hurstCF_coe hr hs.le
    rw [show (fun t : ℝ ↦ -t⁻¹ * Real.log (hurstCF (r : WithTop ℝ) (t * s))) =
      fun t : ℝ ↦ -t⁻¹ * Real.log (hurstCF (r' : WithTop ℝ) (t * s')) from
        funext fun t ↦ by rw [heq t]] at hl
    exact tendsto_nhds_unique hl (tendsto_neg_inv_mul_log_hurstCF_coe hr' hs'.le)
  have hcoeff_eq : (r - 1) / 2 - (r' - 1) / 2 = 0 := by
    let C := Real.log (√(π / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))) +
      ((r - 1) / 2) * Real.log (√r * s) -
      (Real.log (√(π / 2) / (Real.Gamma (r' / 2) * (2 : ℝ) ^ (r' / 2 - 1))) +
        ((r' - 1) / 2) * Real.log (√r' * s'))
    have h0 : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹ * (Real.log (√(2 * (√r * s * t) / π) *
        Real.exp (√r * s * t) * Real.besselK (r / 2) (√r * s * t)) - Real.log (√(2 *
        (√r' * s' * t) / π) * Real.exp (√r' * s' * t) * Real.besselK (r' / 2) (√r' * s' * t)) +
        C) + ((r - 1) / 2 - (r' - 1) / 2)) atTop (𝓝 ((r - 1) / 2 - (r' - 1) / 2)) := by
      have hm := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul
        (((tendsto_log_bessel_ratio hr hs).sub (tendsto_log_bessel_ratio hr' hs')).add
          (tendsto_const_nhds (x := C)))
      simpa using hm.add_const ((r - 1) / 2 - (r' - 1) / 2)
    have hzero : ∀ᶠ t : ℝ in atTop, (Real.log t)⁻¹ * (Real.log (√(2 * (√r * s * t) / π) *
        Real.exp (√r * s * t) * Real.besselK (r / 2) (√r * s * t)) - Real.log (√(2 *
        (√r' * s' * t) / π) * Real.exp (√r' * s' * t) * Real.besselK (r' / 2) (√r' * s' * t)) +
        C) + ((r - 1) / 2 - (r' - 1) / 2) = 0 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hdiff : Real.log (hurstCF (r : WithTop ℝ) (t * s)) -
          Real.log (hurstCF (r' : WithTop ℝ) (t * s')) = 0 := by rw [heq t, sub_self]
      rw [log_hurstCF_coe_eq hr hs ht0, log_hurstCF_coe_eq hr' hs' ht0] at hdiff
      have hrew : Real.log (√(2 * (√r * s * t) / π) * Real.exp (√r * s * t) *
          Real.besselK (r / 2) (√r * s * t)) - Real.log (√(2 * (√r' * s' * t) / π) *
          Real.exp (√r' * s' * t) * Real.besselK (r' / 2) (√r' * s' * t)) + C +
          ((r - 1) / 2 - (r' - 1) / 2) * Real.log t = 0 := by
        dsimp only [C]; rw [hslope_eq] at hdiff ⊢; linarith
      have hdiv := congrArg (fun z : ℝ ↦ (Real.log t)⁻¹ * z) hrew
      rwa [mul_add, mul_left_comm (Real.log t)⁻¹, inv_mul_cancel₀ (Real.log_pos ht1).ne',
        mul_one, mul_zero] at hdiv
    exact tendsto_nhds_unique h0 (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))
  have hr_eq : r = r' := by linarith
  exact ⟨hr_eq, mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne' (hr_eq ▸ hslope_eq)⟩

private lemma tendsto_symm_second_diff_norm_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ[ℝ] F) {u : E} (hu : T u = 0) (v : E) (c : ℝ) :
    Tendsto (fun δ : ℝ ↦ (c * ‖T (u + δ • v)‖ + c * ‖T (u - δ • v)‖ - 2 * (c * ‖T u‖)) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (c * ‖T v‖))) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp only [map_add, map_sub, map_smul, hu, zero_add, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hδ.le, norm_zero, mul_zero, sub_zero]
  field_simp [hδ.ne']; ring

private lemma tendsto_symm_second_diff_norm_ne_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ[ℝ] F) {u : E} (hu : T u ≠ 0) (v : E) (c : ℝ) :
    Tendsto (fun δ : ℝ ↦ (c * ‖T (u + δ • v)‖ + c * ‖T (u - δ • v)‖ - 2 * (c * ‖T u‖)) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun δ ↦ c * √(‖T u‖ ^ 2 + 2 * δ * ⟪T u, T v⟫ + δ ^ 2 * ‖T v‖ ^ 2)
  have hψ_eq : ∀ δ : ℝ, ψ δ = c * ‖T (u + δ • v)‖ := fun δ ↦ by
    dsimp only [ψ]; congr 1
    have hsq : ‖T (u + δ • v)‖ ^ 2 = ‖T u‖ ^ 2 + 2 * δ * ⟪T u, T v⟫ + δ ^ 2 * ‖T v‖ ^ 2 := by
      rw [map_add, map_smul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (T v) (T u)]
      simp only [conj_trivial]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hbase : HasDerivAt (fun δ : ℝ ↦ ‖T u‖ ^ 2 + 2 * δ * ⟪T u, T v⟫ + δ ^ 2 * ‖T v‖ ^ 2)
      (2 * ⟪T u, T v⟫) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ ‖T u‖ ^ 2 + 2 * δ * ⟪T u, T v⟫) (2 * ⟪T u, T v⟫) 0 := by
      simpa [mul_assoc, mul_comm] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪T u, T v⟫)).const_add (‖T u‖ ^ 2)
    have h2 : HasDerivAt (fun δ : ℝ ↦ δ ^ 2 * ‖T v‖ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖T v‖ ^ 2))
    exact (h1.add h2).congr_deriv (by ring)
  have hpos : ‖T u‖ ^ 2 + 2 * (0 : ℝ) * ⟪T u, T v⟫ + (0 : ℝ) ^ 2 * ‖T v‖ ^ 2 ≠ 0 := by
    simpa using (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)).ne'
  let d₀ : ℝ :=
    c * (2 * ⟪T u, T v⟫ / (2 * √(‖T u‖ ^ 2 + 2 * (0 : ℝ) * ⟪T u, T v⟫ + (0 : ℝ) ^ 2 * ‖T v‖ ^ 2)))
  have hdiff : HasDerivAt ψ d₀ 0 := (hbase.sqrt hpos).const_mul c
  have hpos_slope : Tendsto (fun δ : ℝ ↦ (ψ δ - ψ 0) / δ) (𝓝[>] 0) (𝓝 d₀) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hdiff.tendsto_slope_zero_right
  have hneg_tend : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp),
       Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ neg_ne_zero.mpr hδ.ne'⟩
  have hneg_slope : Tendsto (fun δ : ℝ ↦ (ψ (-δ) - ψ 0) / (-δ)) (𝓝[>] 0) (𝓝 d₀) := by
    exact (hdiff.tendsto_slope_zero.comp hneg_tend).congr'
      (Filter.Eventually.of_forall fun δ ↦ by simp [Function.comp_apply, div_eq_inv_mul])
  have hsub := hpos_slope.sub hneg_slope; rw [sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hψ_neg : ψ (-δ) = c * ‖T (u - δ • v)‖ := by rw [hψ_eq (-δ), sub_eq_add_neg, ← neg_smul]
  rw [hψ_eq δ, hψ_neg, hψ_eq 0, zero_smul, add_zero]; field_simp [hδ.ne']; ring

private lemma submodule_le_biUnion_finset_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Submodule ℝ E} {S : ι → Submodule ℝ E}
    (s : Finset ι) (hs : s.Nonempty) (hcov : (W : Set E) ⊆ ⋃ i ∈ s, (S i : Set E)) :
    ∃ i ∈ s, W ≤ S i := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases hs with ⟨a, ha⟩
    by_cases hWa : W ≤ S a
    · exact ⟨a, ha, hWa⟩
    let t := s.erase a
    by_cases ht_emp : t.Nonempty
    · by_cases hcov_t : (W : Set E) ⊆ ⋃ i ∈ t, (S i : Set E)
      · exact (ih t.card (hcard ▸ Finset.card_erase_lt_of_mem ha) t ht_emp hcov_t rfl).imp
          fun i ⟨hit, hWi⟩ ↦ ⟨Finset.erase_subset _ _ hit, hWi⟩
      · exfalso
        obtain ⟨y, hyW, hySa⟩ := IsConcreteLE.not_le_iff_exists.mp hWa
        obtain ⟨x, hxW, hx_not_t⟩ := Set.not_subset.mp hcov_t
        have hxSa : x ∈ S a := by
          have hx_s := hcov hxW
          simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx_s hx_not_t
          rcases hx_s with ⟨i, his, hxi⟩
          by_cases hia : i = a
          · exact hia ▸ hxi
          · exact False.elim (hx_not_t ⟨i, Finset.mem_erase.mpr ⟨hia, his⟩, hxi⟩)
        have huniq : ∀ i ∈ t, ∀ r₁ r₂ : ℝ,
            x + r₁ • y ∈ S i → x + r₂ • y ∈ S i → r₁ = r₂ := fun i hit r₁ r₂ h1 h2 ↦ by
          by_contra hne
          have hyi : y ∈ S i := by
            have hsub : (r₁ - r₂) • y ∈ S i := by
              rw [sub_smul]; simpa using (S i).sub_mem h1 h2
            have hsm := (S i).smul_mem (r₁ - r₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsm
          exact hx_not_t (Set.mem_biUnion hit
            (by simpa using (S i).sub_mem h1 ((S i).smul_mem r₁ hyi)))
        let bad : Finset ℝ :=
          insert 0 (t.image fun i ↦ if h : ∃ r : ℝ, x + r • y ∈ S i then h.choose else 0)
        obtain ⟨r, hr_not_mem⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
        have hr0 : r ≠ 0 := fun h0 ↦ hr_not_mem.2 (h0 ▸ Finset.mem_insert_self 0 _)
        have hxy_cov := hcov (W.add_mem hxW (W.smul_mem r hyW))
        simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hxy_cov
        rcases hxy_cov with ⟨i, his, hxy_i⟩
        by_cases hia : i = a
        · subst hia
          have hyi : y ∈ S i := by
            have := (S i).smul_mem r⁻¹ (by simpa using (S i).sub_mem hxy_i hxSa)
            rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
          exact hySa hyi
        · have hit : i ∈ t := Finset.mem_erase.mpr ⟨hia, his⟩
          have hex : ∃ r' : ℝ, x + r' • y ∈ S i := ⟨r, hxy_i⟩
          refine hr_not_mem.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hit, ?_⟩))
          simp only [hex, ↓reduceDIte]
          exact (huniq i hit r hex.choose hxy_i hex.choose_spec).symm
    · exfalso
      obtain ⟨y, hyW, hySa⟩ := IsConcreteLE.not_le_iff_exists.mp hWa
      have hcov_y := hcov hyW
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hcov_y
      rcases hcov_y with ⟨i, his, hyi⟩
      by_cases hia : i = a
      · exact hySa (hia ▸ hyi)
      · exact ht_emp ⟨i, Finset.mem_erase.mpr ⟨hia, his⟩⟩

private lemma inner_sum_toEuclideanLin {α γ : Type*} [Fintype α] [DecidableEq α]
    (s : Finset γ) (M : γ → Matrix α α ℝ) (u : EuclideanSpace ℝ α) :
    ⟪u, (∑ k ∈ s, M k).toEuclideanLin u⟫ = ∑ k ∈ s, ⟪u, (M k).toEuclideanLin u⟫ := by
  have hlin : (∑ k ∈ s, M k).toEuclideanLin u = ∑ k ∈ s, (M k).toEuclideanLin u := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [hlin, inner_sum]

private lemma tendsto_neg_two_inv_sq_log_prod {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (u : EuclideanSpace ℝ α) :
    Tendsto (fun t : ℝ ↦ -2 * (t ^ (-2 : ℝ) *
        Real.log (∏ k : κ, hurstCF (ν k) ‖(colBlock Ξ k)ᵀ.toEuclideanLin (t • u)‖)))
      atTop (𝓝 ⟪u, (∑ k : κ with ν k = ⊤,
        colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin u⟫) := by
  classical
  let T : (k : κ) → EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ (ι k) :=
    fun k ↦ (colBlock Ξ k)ᵀ.toEuclideanLin
  have hterm : ∀ k : κ,
      Tendsto (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.log (hurstCF (ν k) ‖T k (t • u)‖))
        atTop (𝓝 (if ν k = ⊤ then -(‖T k u‖ ^ 2 / 2) else 0)) := fun k ↦ by
    by_cases hk : ν k = ⊤
    · simp only [hk, ↓reduceIte]; refine (tendsto_inv_sq_mul_log_hurstCF_top ‖T k u‖).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le]
    · simp only [hk, ↓reduceIte]
      have hkr : 0 < (ν k).untop hk :=
        WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν k) hk]; exact hν k)
      refine (tendsto_inv_sq_mul_log_hurstCF_coe hkr (norm_nonneg (T k u))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, WithTop.coe_untop (ν k) hk]
  have hsum := (tendsto_finsetSum Finset.univ (fun k _ ↦ hterm k)).const_mul (-2 : ℝ)
  have hsum_val : -2 * ∑ k ∈ Finset.univ, (if ν k = ⊤ then -(‖T k u‖ ^ 2 / 2) else 0) =
      ⟪u, (∑ k : κ with ν k = ⊤, colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin u⟫ := by
    rw [Finset.mul_sum, inner_sum_toEuclideanLin]
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : ‖T k u‖ ^ 2 = ⟪u, (colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin u⟫ := by
      rw [norm_transpose_colBlock_eq, Real.sq_sqrt (inner_colBlock_mul_transpose_nonneg Ξ k u)]
    rw [← hsq]; ring
  rw [hsum_val] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.log_prod fun k _ ↦ (hurstCF_pos (hν k) _).ne']
  exact congrArg (-2 * ·) (Finset.mul_sum _ _ _).symm

private lemma prod_split_gauss_fin {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) (r : EuclideanSpace ℝ α) :
    (∏ k : κ, hurstCF (ν k) ‖(colBlock Ξ k)ᵀ.toEuclideanLin r‖) =
      Real.exp (-⟪r, (∑ k : κ with ν k = ⊤,
          colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin r⟫ / 2) *
        ∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖(colBlock Ξ k.1)ᵀ.toEuclideanLin r‖ := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : κ ↦ ν k = ⊤)]
  congr 1
  · have hexp : (∏ k ∈ Finset.univ.filter (fun k : κ ↦ ν k = ⊤),
          hurstCF (ν k) ‖(colBlock Ξ k)ᵀ.toEuclideanLin r‖) =
        Real.exp (-∑ k ∈ Finset.univ.filter (fun k : κ ↦ ν k = ⊤),
          ‖(colBlock Ξ k)ᵀ.toEuclideanLin r‖ ^ 2 / 2) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2, hurstCF_top]; ring_nf
    rw [hexp]; congr 1; rw [inner_sum_toEuclideanLin, neg_div, Finset.sum_div]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_transpose_colBlock_eq, Real.sq_sqrt (inner_colBlock_mul_transpose_nonneg Ξ k r)]
  · refine Finset.prod_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl) |>.symm

private lemma tendsto_neg_inv_mul_log_fin_prod {E γ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype γ] {ι₀ : γ → Type*} [∀ j, Fintype (ι₀ j)]
    (T₀ : (j : γ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι₀ j)) {ν₀ : γ → WithTop ℝ}
    (hν₀ : ∀ j, 0 < ν₀ j) (hfin₀ : ∀ j, ν₀ j ≠ ⊤) (u : E) :
    Tendsto (fun t : ℝ ↦ -t⁻¹ * Real.log (∏ j : γ, hurstCF (ν₀ j) ‖T₀ j (t • u)‖)) atTop
      (𝓝 (∑ j : γ, √((ν₀ j).untop (hfin₀ j)) * ‖T₀ j u‖)) := by
  have hterm : ∀ j : γ, Tendsto (fun t : ℝ ↦ -t⁻¹ * Real.log (hurstCF (ν₀ j) ‖T₀ j (t • u)‖))
      atTop (𝓝 (√((ν₀ j).untop (hfin₀ j)) * ‖T₀ j u‖)) := fun j ↦ by
    have hj : 0 < (ν₀ j).untop (hfin₀ j) :=
      WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν₀ j) (hfin₀ j)]; exact hν₀ j)
    refine (tendsto_neg_inv_mul_log_hurstCF_coe hj (norm_nonneg (T₀ j u))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, WithTop.coe_untop (ν₀ j) (hfin₀ j)]
  refine (tendsto_finsetSum Finset.univ (fun j _ ↦ hterm j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.log_prod fun j _ ↦ (hurstCF_pos (hν₀ j) _).ne', Finset.mul_sum]

private lemma tendsto_sum_symm_second_diff {E γ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype γ] {ι₀ : γ → Type*} [∀ j, Fintype (ι₀ j)]
    (T₀ : (j : γ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι₀ j)) (c₀ : γ → ℝ) (u v : E)
    [∀ j, Decidable (T₀ j u = 0)] :
    Tendsto (fun δ : ℝ ↦ ((∑ j : γ, c₀ j * ‖T₀ j (u + δ • v)‖) +
        (∑ j : γ, c₀ j * ‖T₀ j (u - δ • v)‖) - 2 * (∑ j : γ, c₀ j * ‖T₀ j u‖)) / δ)
      (𝓝[>] 0) (𝓝 (2 * ∑ j : γ, if T₀ j u = 0 then c₀ j * ‖T₀ j v‖ else 0)) := by
  have hterm : ∀ j : γ, Tendsto (fun δ : ℝ ↦ (c₀ j * ‖T₀ j (u + δ • v)‖ +
      c₀ j * ‖T₀ j (u - δ • v)‖ - 2 * (c₀ j * ‖T₀ j u‖)) / δ)
      (𝓝[>] 0) (𝓝 (if T₀ j u = 0 then 2 * (c₀ j * ‖T₀ j v‖) else 0)) := fun j ↦ by
    split_ifs with hj
    · exact tendsto_symm_second_diff_norm_zero (T₀ j) hj v (c₀ j)
    · exact tendsto_symm_second_diff_norm_ne_zero (T₀ j) hj v (c₀ j)
  have hsum := tendsto_finsetSum Finset.univ (fun j _ ↦ hterm j)
  have hrew : (∑ j : γ, if T₀ j u = 0 then 2 * (c₀ j * ‖T₀ j v‖) else 0) =
      2 * ∑ j : γ, if T₀ j u = 0 then c₀ j * ‖T₀ j v‖ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hrew] at hsum; refine hsum.congr fun δ ↦ ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]

private lemma exists_mem_ker_iff_sum_pos {E γ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype γ] {ι₀ : γ → Type*} [∀ j, Fintype (ι₀ j)]
    [∀ j, Nonempty (ι₀ j)] (T₀ : (j : γ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι₀ j))
    (hsurj₀ : ∀ j, Function.Surjective (T₀ j)) {c₀ : γ → ℝ} (hc₀ : ∀ j, 0 < c₀ j) (u : E)
    [∀ j, Decidable (T₀ j u = 0)] :
    (∃ j : γ, u ∈ LinearMap.ker (T₀ j)) ↔
      ∃ v : E, 0 < ∑ j : γ, if T₀ j u = 0 then c₀ j * ‖T₀ j v‖ else 0 := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i⟩ := ‹∀ j, Nonempty (ι₀ j)› j
    have : DecidableEq (ι₀ j) := Classical.decEq (ι₀ j)
    obtain ⟨v, hv⟩ := hsurj₀ j (PiLp.single 2 i (1 : ℝ))
    have hvn : ‖T₀ j v‖ = 1 := by rw [hv, PiLp.norm_single, norm_one]
    have hterm : 0 < if T₀ j u = 0 then c₀ j * ‖T₀ j v‖ else 0 := by
      simp only [LinearMap.mem_ker.mp hj, ↓reduceIte, hvn, mul_one]; exact hc₀ j
    refine ⟨v, lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun m ↦ if T₀ m u = 0 then c₀ m * ‖T₀ m v‖ else 0)
      (fun m _ ↦ ?_) (Finset.mem_univ j))⟩
    split_ifs
    · exact mul_nonneg (hc₀ m).le (norm_nonneg _)
    · exact le_rfl
  · rintro ⟨v, hv⟩; by_contra hno
    have hzero : (∑ j : γ, if T₀ j u = 0 then c₀ j * ‖T₀ j v‖ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hj ↦ False.elim (hno ⟨j, hj⟩)
    linarith

private lemma unique_ker_match_of_mem_union_iff {E ι₁ ι₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι₁] [Finite ι₂]
    {K₁ : ι₁ → Submodule ℝ E} {K₂ : ι₂ → Submodule ℝ E}
    (hmem : ∀ u : E, (∃ a : ι₁, u ∈ K₁ a) ↔ (∃ b : ι₂, u ∈ K₂ b))
    (hincomp₁ : ∀ a₁ a₂ : ι₁, a₁ ≠ a₂ → ¬ K₁ a₁ ≤ K₁ a₂)
    (hincomp₂ : ∀ b₁ b₂ : ι₂, b₁ ≠ b₂ → ¬ K₂ b₁ ≤ K₂ b₂) :
    ∀ a : ι₁, ∃! b : ι₂, K₁ a = K₂ b := fun a ↦ by
  have : Fintype ι₁ := Fintype.ofFinite ι₁; have : Fintype ι₂ := Fintype.ofFinite ι₂
  have hcov₂ : (K₁ a : Set E) ⊆ ⋃ b ∈ (Finset.univ : Finset ι₂), (K₂ b : Set E) := fun u hu ↦
    let ⟨b, hb⟩ := (hmem u).mp ⟨a, hu⟩; Set.mem_biUnion (Finset.mem_univ b) hb
  have hne₂ : (Finset.univ : Finset ι₂).Nonempty :=
    let ⟨b, _⟩ := (hmem 0).mp ⟨a, (K₁ a).zero_mem⟩; ⟨b, Finset.mem_univ b⟩
  obtain ⟨b, _, hle₂⟩ := submodule_le_biUnion_finset_iff Finset.univ hne₂ hcov₂
  have hcov₁ : (K₂ b : Set E) ⊆ ⋃ c ∈ (Finset.univ : Finset ι₁), (K₁ c : Set E) := fun u hu ↦
    let ⟨c, hc⟩ := (hmem u).mpr ⟨b, hu⟩; Set.mem_biUnion (Finset.mem_univ c) hc
  obtain ⟨c, _, hle₁⟩ := submodule_le_biUnion_finset_iff Finset.univ ⟨a, Finset.mem_univ a⟩ hcov₁
  have hac : a = c := by by_contra hne; exact hincomp₁ a c hne (hle₂.trans hle₁)
  have hKeq : K₁ a = K₂ b := le_antisymm hle₂ (hac ▸ hle₁)
  refine ⟨b, hKeq, fun b' hb' ↦ ?_⟩
  by_contra hne; exact hincomp₂ b b' (Ne.symm hne) (le_of_eq (hKeq.symm.trans hb'))

private lemma exists_equiv_of_sumCompl {κ κ' : Type*} (p : κ → Prop) (p' : κ' → Prop)
    (e₁ : {k : κ // p k} ≃ {k' : κ' // p' k'})
    (e₂ : {k : κ // ¬ p k} ≃ {k' : κ' // ¬ p' k'}) :
    ∃ e : κ ≃ κ', (∀ (k : κ) (hk : p k), e k = (e₁ ⟨k, hk⟩).1) ∧
      (∀ (k : κ) (hk : ¬ p k), e k = (e₂ ⟨k, hk⟩).1) := by
  classical
  refine ⟨
    { toFun := fun k ↦ if hk : p k then (e₁ ⟨k, hk⟩).1 else (e₂ ⟨k, hk⟩).1
      invFun := fun k' ↦ if hk' : p' k' then (e₁.symm ⟨k', hk'⟩).1 else (e₂.symm ⟨k', hk'⟩).1
      left_inv := fun k ↦ by
        by_cases hk : p k
        · have hk' : p' (e₁ ⟨k, hk⟩).1 := (e₁ ⟨k, hk⟩).2
          simp only [hk, hk', ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hk' : ¬ p' (e₂ ⟨k, hk⟩).1 := (e₂ ⟨k, hk⟩).2
          simp only [hk, hk', ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun k' ↦ by
        by_cases hk' : p' k'
        · have hk : p (e₁.symm ⟨k', hk'⟩).1 := (e₁.symm ⟨k', hk'⟩).2
          simp only [hk', hk, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hk : ¬ p (e₂.symm ⟨k', hk'⟩).1 := (e₂.symm ⟨k', hk'⟩).2
          simp only [hk', hk, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] },
    fun k hk ↦ by simp only [Equiv.coe_fn_mk, hk, ↓reduceDIte],
    fun k hk ↦ by simp only [Equiv.coe_fn_mk, hk, ↓reduceDIte]⟩

private lemma matrix_ne_zero_of_surj {α ι₀ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι₀] [Nonempty ι₀] {T₀ : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ ι₀}
    {M₀ : Matrix α α ℝ} (hsurj : Function.Surjective T₀)
    (hnorm : ∀ u, ‖T₀ u‖ = √⟪u, M₀.toEuclideanLin u⟫) : M₀ ≠ 0 := by
  classical
  intro h0; obtain ⟨i⟩ := ‹Nonempty ι₀›
  obtain ⟨u, hu⟩ := hsurj (WithLp.toLp 2 (Pi.single i 1))
  have h1 : (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ ι₀) = 0 := by
    rw [← hu, ← norm_eq_zero, hnorm u, h0]; simp
  have h1i := congrArg (fun v : EuclideanSpace ℝ ι₀ ↦ v.ofLp i) h1; simp at h1i

private lemma prod_hurstCF_eq_single {α γ : Type*} [Fintype γ] {ι₀ : γ → Type*}
    [∀ j, Fintype (ι₀ j)] (T₀ : (j : γ) → EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ (ι₀ j))
    (ν₀ : γ → WithTop ℝ) (j₀ : γ) (u : EuclideanSpace ℝ α) (t : ℝ)
    (hzero : ∀ j, j ≠ j₀ → T₀ j u = 0) :
    (∏ j : γ, hurstCF (ν₀ j) ‖T₀ j (t • u)‖) = hurstCF (ν₀ j₀) (t * ‖T₀ j₀ u‖) := by
  rw [Finset.prod_eq_single j₀]
  · rw [map_smul, norm_smul, Real.norm_eq_abs]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_mul, hurstCF_neg]
  · intro j _ hjk; simp [map_smul, hzero j hjk]
  · intro hm; exact False.elim (hm (Finset.mem_univ j₀))

private lemma identifiability_gauss_step {α κ κ' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    {ι' : κ' → Type*} [∀ k', Fintype (ι' k')] [∀ k', DecidableEq (ι' k')] [∀ k', Nonempty (ι' k')]
    {μ μ' : EuclideanSpace ℝ α}
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} {Ξ' : Matrix α ((k' : κ') × ι' k') ℝ}
    {ν : κ → WithTop ℝ} {ν' : κ' → WithTop ℝ}
    (hΞt : Function.Bijective Ξᵀ.toEuclideanLin) (hΞ't : Function.Bijective Ξ'ᵀ.toEuclideanLin)
    (hgauss : AtMostOneGaussian ν) (hgauss' : AtMostOneGaussian ν')
    (hν : ∀ k, 0 < ν k) (hν' : ∀ k', 0 < ν' k')
    (hmeas : convTMeasure ι μ Ξ ν = convTMeasure ι' μ' Ξ' ν') :
    μ = μ' ∧
      (∀ r : EuclideanSpace ℝ α,
        (∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖(colBlock Ξ k.1)ᵀ.toEuclideanLin r‖) =
          ∏ k' : {k' : κ' // ν' k' ≠ ⊤},
            hurstCF (ν' k'.1) ‖(colBlock Ξ' k'.1)ᵀ.toEuclideanLin r‖) ∧
      ∃ e_top : {k : κ // ν k = ⊤} ≃ {k' : κ' // ν' k' = ⊤},
        ∀ k : {k : κ // ν k = ⊤},
          Fintype.card (ι k.1) = Fintype.card (ι' (e_top k).1) ∧
          ν k.1 = ν' (e_top k).1 ∧
          colBlock Ξ k.1 * (colBlock Ξ k.1)ᵀ =
            colBlock Ξ' (e_top k).1 * (colBlock Ξ' (e_top k).1)ᵀ := by
  rw [atMostOneGaussian_def ν] at hgauss
  rw [atMostOneGaussian_def ν'] at hgauss'
  let E := EuclideanSpace ℝ α
  let Ω : κ → Matrix α α ℝ := fun k ↦ colBlock Ξ k * (colBlock Ξ k)ᵀ
  let Ω' : κ' → Matrix α α ℝ := fun k' ↦ colBlock Ξ' k' * (colBlock Ξ' k')ᵀ
  let T : (k : κ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι k) := fun k ↦ (colBlock Ξ k)ᵀ.toEuclideanLin
  let T' : (k' : κ') → E →ₗ[ℝ] EuclideanSpace ℝ (ι' k') :=
    fun k' ↦ (colBlock Ξ' k')ᵀ.toEuclideanLin
  let P : E → ℝ := fun r ↦ ∏ k : κ, hurstCF (ν k) ‖T k r‖
  let P' : E → ℝ := fun r ↦ ∏ k' : κ', hurstCF (ν' k') ‖T' k' r‖
  have hP_pos : ∀ r, 0 < P r := fun r ↦ Finset.prod_pos fun k _ ↦ hurstCF_pos (hν k) _
  have hP'_pos : ∀ r, 0 < P' r := fun r ↦ Finset.prod_pos fun k' _ ↦ hurstCF_pos (hν' k') _
  have hcf_eq : ∀ r : E, Complex.exp (Complex.I * ⟪r, μ⟫) * (P r : ℂ) =
      Complex.exp (Complex.I * ⟪r, μ'⟫) * (P' r : ℂ) := fun r ↦ by
    have h1 := congrArg (fun m ↦ charFun m r) hmeas
    rw [charFun_convTMeasure ι μ Ξ hν r, charFun_convTMeasure ι' μ' Ξ' hν' r] at h1
    simpa only [P, P', T, T', ← norm_transpose_colBlock_eq, Complex.ofReal_prod] using h1
  have hP_eq : ∀ r, P r = P' r := fun r ↦ by
    have hn := congrArg norm (hcf_eq r)
    rw [norm_mul, norm_mul,
      show Complex.I * (⟪r, μ⟫ : ℂ) = (⟪r, μ⟫ : ℂ) * Complex.I by ring,
      show Complex.I * (⟪r, μ'⟫ : ℂ) = (⟪r, μ'⟫ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hP_pos r).le,
      Real.norm_of_nonneg (hP'_pos r).le] at hn
    exact hn
  have hμ_eq : μ = μ' := by
    have hexp : ∀ r : E, Complex.exp (Complex.I * ⟪r, μ - μ'⟫) = 1 := fun r ↦ by
      have hc := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hP'_pos r).ne')
        (hP_eq r ▸ hcf_eq r)
      have h2 := congrArg (fun z ↦ z * Complex.exp (-(Complex.I * ⟪r, μ'⟫))) hc
      rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h2
      rwa [show (Complex.I * ⟪r, μ⟫ + -(Complex.I * ⟪r, μ'⟫)) = Complex.I * ⟪r, μ - μ'⟫ by
        simp [inner_sub_right, mul_sub]; ring] at h2
    by_contra hne; let d := μ - μ'
    have hd_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have hin : ⟪((π / 2) / ‖d‖ ^ 2) • d, d⟫ = π / 2 := by
      simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; field_simp [hd_ne]
    have him := congrArg Complex.im (hexp (((π / 2) / ‖d‖ ^ 2) • d))
    rw [hin, show Complex.I * (↑(π / 2) : ℂ) = (↑(π / 2) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im, Complex.one_im, Real.sin_pi_div_two] at him
    linarith
  let Ωgauss := ∑ k : κ with ν k = ⊤, Ω k
  let Ω'gauss := ∑ k' : κ' with ν' k' = ⊤, Ω' k'
  have hΩg_symm : Ωgauss.IsSymm := by
    ext a b; simp [Ωgauss, Ω, Matrix.sum_apply, Matrix.mul_apply, mul_comm]
  have hΩ'g_symm : Ω'gauss.IsSymm := by
    ext a b; simp [Ω'gauss, Ω', Matrix.sum_apply, Matrix.mul_apply, mul_comm]
  have hΩg_eq : Ωgauss = Ω'gauss := by
    refine eq_of_symm_quadForm_eq hΩg_symm hΩ'g_symm fun u ↦ ?_
    have hl := tendsto_neg_two_inv_sq_log_prod Ξ hν u
    rw [show (fun t : ℝ ↦ -2 * (t ^ (-2 : ℝ) * Real.log (∏ k : κ, hurstCF (ν k) ‖T k (t • u)‖))) =
      fun t : ℝ ↦ -2 * (t ^ (-2 : ℝ) * Real.log (∏ k' : κ', hurstCF (ν' k') ‖T' k' (t • u)‖)) from
        funext fun t ↦ by change -2 * (t ^ (-2 : ℝ) * Real.log (P (t • u))) =
          -2 * (t ^ (-2 : ℝ) * Real.log (P' (t • u))); rw [hP_eq (t • u)]] at hl
    exact tendsto_nhds_unique hl (tendsto_neg_two_inv_sq_log_prod Ξ' hν' u)
  obtain ⟨hT_surj, hcard_eq_rank⟩ := surj_transpose_colBlock_of_bijective hΞt
  obtain ⟨hT'_surj, hcard'_eq_rank⟩ := surj_transpose_colBlock_of_bijective hΞ't
  have hΩ_ne_zero : ∀ k, Ω k ≠ 0 :=
    fun k ↦ matrix_ne_zero_of_surj (hT_surj k) (norm_transpose_colBlock_eq Ξ k)
  have hΩ'_ne_zero : ∀ k', Ω' k' ≠ 0 :=
    fun k' ↦ matrix_ne_zero_of_surj (hT'_surj k') (norm_transpose_colBlock_eq Ξ' k')
  have hΩg_unique : ∀ k, ν k = ⊤ → Ωgauss = Ω k := fun k hk ↦ Finset.sum_eq_single k
    (fun j hj hjk ↦ False.elim (hjk (hgauss j k (Finset.mem_filter.mp hj).2 hk)))
    (fun hm ↦ False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))
  have hΩ'g_unique : ∀ k', ν' k' = ⊤ → Ω'gauss = Ω' k' := fun k' hk' ↦ Finset.sum_eq_single k'
    (fun j' hj' hjk' ↦ False.elim (hjk' (hgauss' j' k' (Finset.mem_filter.mp hj').2 hk')))
    (fun hm ↦ False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)))
  have htop_equiv_nonempty : Nonempty {k : κ // ν k = ⊤} ↔ Nonempty {k' : κ' // ν' k' = ⊤} := by
    constructor
    · rintro ⟨⟨k, hk⟩⟩; by_contra hnone
      exact hΩ_ne_zero k ((hΩg_unique k hk).symm.trans (hΩg_eq.trans (Finset.sum_eq_zero
        fun k' hk' ↦ False.elim (hnone ⟨⟨k', (Finset.mem_filter.mp hk').2⟩⟩))))
    · rintro ⟨⟨k', hk'⟩⟩; by_contra hnone
      exact hΩ'_ne_zero k' ((hΩ'g_unique k' hk').symm.trans (hΩg_eq.symm.trans (Finset.sum_eq_zero
        fun k hk ↦ False.elim (hnone ⟨⟨k, (Finset.mem_filter.mp hk).2⟩⟩))))
  have : Subsingleton {k : κ // ν k = ⊤} := ⟨fun a b ↦ Subtype.ext (hgauss a.1 b.1 a.2 b.2)⟩
  have : Subsingleton {k' : κ' // ν' k' = ⊤} := ⟨fun a b ↦ Subtype.ext (hgauss' a.1 b.1 a.2 b.2)⟩
  have : Decidable (Nonempty {k : κ // ν k = ⊤}) := Classical.propDecidable _
  let e_top : {k : κ // ν k = ⊤} ≃ {k' : κ' // ν' k' = ⊤} :=
    if h : Nonempty {k : κ // ν k = ⊤} then
      have : Nonempty {k' : κ' // ν' k' = ⊤} := htop_equiv_nonempty.mp h
      ⟨fun _ ↦ Classical.arbitrary _, fun _ ↦ Classical.arbitrary _,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    else
      have : IsEmpty {k : κ // ν k = ⊤} := not_nonempty_iff.mp h
      have : IsEmpty {k' : κ' // ν' k' = ⊤} := not_nonempty_iff.mp (mt htop_equiv_nonempty.mpr h)
      Equiv.equivOfIsEmpty _ _
  have htop_match : ∀ k : {k : κ // ν k = ⊤},
      Fintype.card (ι k.1) = Fintype.card (ι' (e_top k).1) ∧
      ν k.1 = ν' (e_top k).1 ∧ Ω k.1 = Ω' (e_top k).1 := fun k ↦ by
    have hΩ_eq : Ω k.1 = Ω' (e_top k).1 :=
      (hΩg_unique k.1 k.2).symm.trans (hΩg_eq.trans (hΩ'g_unique (e_top k).1 (e_top k).2))
    refine ⟨?_, k.2.trans (e_top k).2.symm, hΩ_eq⟩
    dsimp only [Ω, Ω'] at hΩ_eq; rw [hcard_eq_rank k.1, hcard'_eq_rank (e_top k).1, hΩ_eq]
  have hG_eq : ∀ r : E, (∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖T k.1 r‖) =
      ∏ k' : {k' : κ' // ν' k' ≠ ⊤}, hurstCF (ν' k'.1) ‖T' k'.1 r‖ := fun r ↦ by
    have h1 := hP_eq r
    rw [show P r = Real.exp (-⟪r, Ωgauss.toEuclideanLin r⟫ / 2) *
          ∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖T k.1 r‖ from prod_split_gauss_fin Ξ ν r,
      show P' r = Real.exp (-⟪r, Ω'gauss.toEuclideanLin r⟫ / 2) *
          ∏ k' : {k' : κ' // ν' k' ≠ ⊤}, hurstCF (ν' k'.1) ‖T' k'.1 r‖ from
        prod_split_gauss_fin Ξ' ν' r, hΩg_eq] at h1
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h1
  exact ⟨hμ_eq, hG_eq, e_top, htop_match⟩

private lemma identifiability_fin_ker_equiv {α κ κ' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    {ι' : κ' → Type*} [∀ k', Fintype (ι' k')] [∀ k', DecidableEq (ι' k')] [∀ k', Nonempty (ι' k')]
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} {Ξ' : Matrix α ((k' : κ') × ι' k') ℝ}
    {ν : κ → WithTop ℝ} {ν' : κ' → WithTop ℝ}
    (hΞt : Function.Bijective Ξᵀ.toEuclideanLin) (hΞ't : Function.Bijective Ξ'ᵀ.toEuclideanLin)
    (hν : ∀ k, 0 < ν k) (hν' : ∀ k', 0 < ν' k')
    (hG_eq : ∀ r : EuclideanSpace ℝ α,
      (∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖(colBlock Ξ k.1)ᵀ.toEuclideanLin r‖) =
        ∏ k' : {k' : κ' // ν' k' ≠ ⊤},
          hurstCF (ν' k'.1) ‖(colBlock Ξ' k'.1)ᵀ.toEuclideanLin r‖) :
    ∃ e_fin : {k : κ // ν k ≠ ⊤} ≃ {k' : κ' // ν' k' ≠ ⊤},
      ∀ k : {k : κ // ν k ≠ ⊤}, LinearMap.ker (colBlock Ξ k.1)ᵀ.toEuclideanLin =
        LinearMap.ker (colBlock Ξ' (e_fin k).1)ᵀ.toEuclideanLin := by
  have (k : κ) (x : EuclideanSpace ℝ (ι k)) : Decidable (x = 0) := Classical.propDecidable _
  have (k' : κ') (x : EuclideanSpace ℝ (ι' k')) : Decidable (x = 0) := Classical.propDecidable _
  let E := EuclideanSpace ℝ α
  let κfin := {k : κ // ν k ≠ ⊤}; let κ'fin := {k' : κ' // ν' k' ≠ ⊤}
  let T : (k : κ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι k) := fun k ↦ (colBlock Ξ k)ᵀ.toEuclideanLin
  let T' : (k' : κ') → E →ₗ[ℝ] EuclideanSpace ℝ (ι' k') :=
    fun k' ↦ (colBlock Ξ' k')ᵀ.toEuclideanLin
  let G : E → ℝ := fun r ↦ ∏ k : κfin, hurstCF (ν k.1) ‖T k.1 r‖
  let G' : E → ℝ := fun r ↦ ∏ k' : κ'fin, hurstCF (ν' k'.1) ‖T' k'.1 r‖
  let rk : κfin → ℝ := fun k ↦ (ν k.1).untop k.2
  let rk' : κ'fin → ℝ := fun k' ↦ (ν' k'.1).untop k'.2
  have hrk : ∀ k, 0 < rk k :=
    fun k ↦ WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν k.1) k.2]; exact hν k.1)
  have hrk' : ∀ k', 0 < rk' k' :=
    fun k' ↦ WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν' k'.1) k'.2]; exact hν' k'.1)
  let h : E → ℝ := fun u ↦ ∑ k : κfin, √(rk k) * ‖T k.1 u‖
  let h' : E → ℝ := fun u ↦ ∑ k' : κ'fin, √(rk' k') * ‖T' k'.1 u‖
  have hh_eq : ∀ u : E, h u = h' u := fun u ↦ by
    have hl := tendsto_neg_inv_mul_log_fin_prod (fun k : κfin ↦ T k.1) (fun k ↦ hν k.1)
      (fun k ↦ k.2) u
    have hr := tendsto_neg_inv_mul_log_fin_prod (fun k' : κ'fin ↦ T' k'.1) (fun k' ↦ hν' k'.1)
      (fun k' ↦ k'.2) u
    have hcongr : (fun t : ℝ ↦ -t⁻¹ * Real.log (G (t • u))) =
        fun t : ℝ ↦ -t⁻¹ * Real.log (G' (t • u)) :=
      funext fun t ↦ by dsimp only [G, G', T, T']; rw [hG_eq (t • u)]
    change Tendsto (fun t : ℝ ↦ -t⁻¹ * Real.log (G (t • u))) atTop (𝓝 (h u)) at hl
    rw [hcongr] at hl; exact tendsto_nhds_unique hl hr
  have hD2_eq : ∀ u v : E, (∑ k : κfin, if T k.1 u = 0 then √(rk k) * ‖T k.1 v‖ else 0) =
      ∑ k' : κ'fin, if T' k'.1 u = 0 then √(rk' k') * ‖T' k'.1 v‖ else 0 := fun u v ↦ by
    have hl := tendsto_sum_symm_second_diff (fun k : κfin ↦ T k.1) (fun k ↦ √(rk k)) u v
    have hr := tendsto_sum_symm_second_diff (fun k' : κ'fin ↦ T' k'.1) (fun k' ↦ √(rk' k')) u v
    have hcongr : (fun δ : ℝ ↦ (h (u + δ • v) + h (u - δ • v) - 2 * h u) / δ) =
        fun δ : ℝ ↦ (h' (u + δ • v) + h' (u - δ • v) - 2 * h' u) / δ :=
      funext fun δ ↦ by rw [hh_eq (u + δ • v), hh_eq (u - δ • v), hh_eq u]
    change Tendsto (fun δ : ℝ ↦ (h (u + δ • v) + h (u - δ • v) - 2 * h u) / δ) (𝓝[>] 0) _ at hl
    rw [hcongr] at hl; linarith [tendsto_nhds_unique hl hr]
  obtain ⟨hT_surj, _⟩ := surj_transpose_colBlock_of_bijective hΞt
  obtain ⟨hT'_surj, _⟩ := surj_transpose_colBlock_of_bijective hΞ't
  let K : κfin → Submodule ℝ E := fun k ↦ LinearMap.ker (T k.1)
  let K' : κ'fin → Submodule ℝ E := fun k' ↦ LinearMap.ker (T' k'.1)
  have hmem_union : ∀ u : E, (∃ k : κfin, u ∈ K k) ↔ (∃ k' : κ'fin, u ∈ K' k') := fun u ↦ by
    have hl := exists_mem_ker_iff_sum_pos (fun k : κfin ↦ T k.1) (fun k ↦ hT_surj k.1)
      (fun k ↦ Real.sqrt_pos.mpr (hrk k)) u
    have hr := exists_mem_ker_iff_sum_pos (fun k' : κ'fin ↦ T' k'.1) (fun k' ↦ hT'_surj k'.1)
      (fun k' ↦ Real.sqrt_pos.mpr (hrk' k')) u
    change (∃ k : κfin, u ∈ K k) ↔ _ at hl; change (∃ k' : κ'fin, u ∈ K' k') ↔ _ at hr
    rw [hl, hr]; exact exists_congr fun v ↦ by rw [hD2_eq u v]
  have hK_incomp : ∀ k₁ k₂ : κfin, k₁ ≠ k₂ → ¬ K k₁ ≤ K k₂ :=
    fun k₁ k₂ hne ↦ ker_colBlock_not_le hΞt (fun h ↦ hne (Subtype.ext h))
  have hK'_incomp : ∀ k'₁ k'₂ : κ'fin, k'₁ ≠ k'₂ → ¬ K' k'₁ ≤ K' k'₂ :=
    fun k'₁ k'₂ hne ↦ ker_colBlock_not_le hΞ't (fun h ↦ hne (Subtype.ext h))
  have hmatch_lr := unique_ker_match_of_mem_union_iff hmem_union hK_incomp hK'_incomp
  have hmatch_rl := unique_ker_match_of_mem_union_iff (fun u ↦ (hmem_union u).symm)
    hK'_incomp hK_incomp
  refine ⟨
    { toFun := fun k ↦ (hmatch_lr k).choose
      invFun := fun k' ↦ (hmatch_rl k').choose
      left_inv := fun k ↦ (hmatch_rl (hmatch_lr k).choose).unique
        (hmatch_rl (hmatch_lr k).choose).choose_spec.1 (hmatch_lr k).choose_spec.1.symm
      right_inv := fun k' ↦ (hmatch_lr (hmatch_rl k').choose).unique
        (hmatch_lr (hmatch_rl k').choose).choose_spec.1 (hmatch_rl k').choose_spec.1.symm },
    fun k ↦ (hmatch_lr k).choose_spec.1⟩

private lemma identifiability_fin_triplet_of_ker_eq {α κ κ' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    {ι' : κ' → Type*} [∀ k', Fintype (ι' k')] [∀ k', DecidableEq (ι' k')]
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} {Ξ' : Matrix α ((k' : κ') × ι' k') ℝ}
    {ν : κ → WithTop ℝ} {ν' : κ' → WithTop ℝ}
    (hΞt : Function.Bijective Ξᵀ.toEuclideanLin) (hΞ't : Function.Bijective Ξ'ᵀ.toEuclideanLin)
    (hν : ∀ k, 0 < ν k) (hν' : ∀ k', 0 < ν' k')
    (hG_eq : ∀ r : EuclideanSpace ℝ α,
      (∏ k : {k : κ // ν k ≠ ⊤}, hurstCF (ν k.1) ‖(colBlock Ξ k.1)ᵀ.toEuclideanLin r‖) =
        ∏ k' : {k' : κ' // ν' k' ≠ ⊤},
          hurstCF (ν' k'.1) ‖(colBlock Ξ' k'.1)ᵀ.toEuclideanLin r‖)
    (e_fin : {k : κ // ν k ≠ ⊤} ≃ {k' : κ' // ν' k' ≠ ⊤})
    (he_fin_ker : ∀ k : {k : κ // ν k ≠ ⊤}, LinearMap.ker (colBlock Ξ k.1)ᵀ.toEuclideanLin =
      LinearMap.ker (colBlock Ξ' (e_fin k).1)ᵀ.toEuclideanLin)
    (k₀ : {k : κ // ν k ≠ ⊤}) :
    Fintype.card (ι k₀.1) = Fintype.card (ι' (e_fin k₀).1) ∧
      ν k₀.1 = ν' (e_fin k₀).1 ∧
      colBlock Ξ k₀.1 * (colBlock Ξ k₀.1)ᵀ =
        colBlock Ξ' (e_fin k₀).1 * (colBlock Ξ' (e_fin k₀).1)ᵀ := by
  let E := EuclideanSpace ℝ α
  let κfin := {k : κ // ν k ≠ ⊤}; let κ'fin := {k' : κ' // ν' k' ≠ ⊤}
  let T : (k : κ) → E →ₗ[ℝ] EuclideanSpace ℝ (ι k) := fun k ↦ (colBlock Ξ k)ᵀ.toEuclideanLin
  let T' : (k' : κ') → E →ₗ[ℝ] EuclideanSpace ℝ (ι' k') :=
    fun k' ↦ (colBlock Ξ' k')ᵀ.toEuclideanLin
  let K : κfin → Submodule ℝ E := fun k ↦ LinearMap.ker (T k.1)
  let K' : κ'fin → Submodule ℝ E := fun k' ↦ LinearMap.ker (T' k'.1)
  let k'₀ := e_fin k₀
  obtain ⟨hT_surj, _⟩ := surj_transpose_colBlock_of_bijective hΞt
  obtain ⟨hT'_surj, _⟩ := surj_transpose_colBlock_of_bijective hΞ't
  have hrk : 0 < (ν k₀.1).untop k₀.2 :=
    WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν k₀.1) k₀.2]; exact hν k₀.1)
  have hrk' : 0 < (ν' k'₀.1).untop k'₀.2 :=
    WithTop.coe_pos.mp (by rw [WithTop.coe_untop (ν' k'₀.1) k'₀.2]; exact hν' k'₀.1)
  have hcard_k₀ : Fintype.card (ι k₀.1) = Fintype.card (ι' k'₀.1) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T k₀.1)
    have h2 := LinearMap.finrank_range_add_finrank_ker (T' k'₀.1)
    dsimp only [T, T', k'₀] at h1 h2
    rw [LinearMap.range_eq_top.mpr (hT_surj k₀.1), finrank_top, finrank_euclideanSpace,
      he_fin_ker k₀] at h1
    rw [LinearMap.range_eq_top.mpr (hT'_surj (e_fin k₀).1), finrank_top,
      finrank_euclideanSpace] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have hcf_single : ∀ u : E, (∀ j : κfin, j ≠ k₀ → u ∈ K j) →
      ∀ t : ℝ, hurstCF (ν k₀.1) (t * ‖T k₀.1 u‖) = hurstCF (ν' k'₀.1) (t * ‖T' k'₀.1 u‖) := by
    intro u hu t
    have hu' : ∀ j' : κ'fin, j' ≠ k'₀ → T' j'.1 u = 0 := fun j' hj' ↦ by
      have hm : u ∈ K (e_fin.symm j') := hu _ fun h ↦ hj' (by simpa [k'₀] using congrArg e_fin h)
      dsimp only [K, T] at hm; rw [he_fin_ker (e_fin.symm j'), Equiv.apply_symm_apply] at hm
      exact hm
    have hGl := prod_hurstCF_eq_single (fun k : κfin ↦ T k.1) (fun k ↦ ν k.1) k₀ u t
      (fun j hj ↦ hu j hj)
    have hGr := prod_hurstCF_eq_single (fun k' : κ'fin ↦ T' k'.1) (fun k' ↦ ν' k'.1) k'₀ u t hu'
    exact hGl.symm.trans ((hG_eq (t • u)).trans hGr)
  have hν_eq : ν k₀.1 = ν' k'₀.1 := by
    obtain ⟨i₀⟩ := ‹∀ j, Nonempty (ι j)› k₀.1
    obtain ⟨u₀, hu₀⟩ := hΞt.surjective (WithLp.toLp 2 (Pi.single (⟨k₀.1, i₀⟩ : (j : κ) × ι j) 1))
    have hu₀_others : ∀ j : κfin, j ≠ k₀ → u₀ ∈ K j := fun j hne ↦ by
      simp only [K, LinearMap.mem_ker, T, toEuclideanLin_transpose_colBlock, hu₀]
      ext i; simp only [toEuclideanLin_transpose_eBlock, WithLp.ofLp_toLp, Pi.single_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
      simp [show (⟨j.1, i⟩ : (l : κ) × ι l) ≠ ⟨k₀.1, i₀⟩ from
        fun h ↦ hne (Subtype.ext (congrArg Sigma.fst h))]
    have hu₀_pos : 0 < ‖T k₀.1 u₀‖ := by
      have heq1 : T k₀.1 u₀ = WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)) := by
        dsimp only [T]
        rw [toEuclideanLin_transpose_colBlock, hu₀, toEuclideanLin_transpose_eBlock]
        ext i; simp [Pi.single_apply]
      rw [heq1]; simp
    have hu₀'_pos : 0 < ‖T' k'₀.1 u₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hm : T k₀.1 u₀ = 0 := by
        rw [← LinearMap.mem_ker]; dsimp only [T]; rw [he_fin_ker k₀]; exact h0
      linarith [norm_eq_zero.mpr hm]
    have heq_r := (eq_of_hurstCF_scale_eq hrk hrk' hu₀_pos hu₀'_pos (fun t ↦ by
      simpa only [WithTop.coe_untop (ν k₀.1) k₀.2, WithTop.coe_untop (ν' k'₀.1) k'₀.2] using
        hcf_single u₀ hu₀_others t)).1
    rw [← WithTop.coe_untop (ν k₀.1) k₀.2, ← WithTop.coe_untop (ν' k'₀.1) k'₀.2, heq_r]
  have hΩ_eq :
      colBlock Ξ k₀.1 * (colBlock Ξ k₀.1)ᵀ = colBlock Ξ' k'₀.1 * (colBlock Ξ' k'₀.1)ᵀ := by
    have hΩ_symm : (colBlock Ξ k₀.1 * (colBlock Ξ k₀.1)ᵀ).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul]
    have hΩ'_symm : (colBlock Ξ' k'₀.1 * (colBlock Ξ' k'₀.1)ᵀ).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul]
    refine eq_of_symm_quadForm_eq hΩ_symm hΩ'_symm fun x ↦ ?_
    obtain ⟨u₁, hu₁⟩ :=
      hΞt.surjective ((JBlock (ι := ι) k₀.1).toEuclideanLin (Ξᵀ.toEuclideanLin x))
    have hu₁_others : ∀ j : κfin, j ≠ k₀ → u₁ ∈ K j := fun j hne ↦ by
      simp only [K, LinearMap.mem_ker, T, toEuclideanLin_transpose_colBlock, hu₁]
      change (Matrix.toLpLin 2 2 (eBlock (ι := ι) j.1)ᵀ ∘ₗ
        Matrix.toLpLin 2 2 (JBlock (ι := ι) k₀.1)) (Ξᵀ.toEuclideanLin x) = 0
      rw [← Matrix.toLpLin_mul_same,
        transpose_eBlock_mul_JBlock_eq_zero (fun h ↦ hne (Subtype.ext h)),
        map_zero, LinearMap.zero_apply]
    have hdiff_ker : x - u₁ ∈ K k₀ := by
      simp only [K, LinearMap.mem_ker, map_sub, sub_eq_zero, T,
        toEuclideanLin_transpose_colBlock, hu₁]
      change _ = (Matrix.toLpLin 2 2 (eBlock (ι := ι) k₀.1)ᵀ ∘ₗ
        Matrix.toLpLin 2 2 (JBlock (ι := ι) k₀.1)) (Ξᵀ.toEuclideanLin x)
      rw [← Matrix.toLpLin_mul_same, transpose_eBlock_mul_JBlock_self]
    have hdiff_ker' : x - u₁ ∈ K' k'₀ := by
      dsimp only [K, K', T, T', k'₀] at hdiff_ker ⊢; rwa [← he_fin_ker k₀]
    have hTx : T k₀.1 x = T k₀.1 u₁ :=
      sub_eq_zero.mp (by simpa [K, LinearMap.mem_ker, map_sub] using hdiff_ker)
    have hT'x : T' k'₀.1 x = T' k'₀.1 u₁ :=
      sub_eq_zero.mp (by simpa [K', LinearMap.mem_ker, map_sub] using hdiff_ker')
    have hnorm_u₁ : ‖T k₀.1 u₁‖ = ‖T' k'₀.1 u₁‖ := by
      by_cases hu₁_0 : T k₀.1 u₁ = 0
      · have hu₁_ker' : T' k'₀.1 u₁ = 0 := by
          rw [← LinearMap.mem_ker]; dsimp only [T', k'₀]; rw [← he_fin_ker k₀]; exact hu₁_0
        rw [hu₁_0, hu₁_ker']; simp
      · have hu₁'_0 : T' k'₀.1 u₁ ≠ 0 := fun h0 ↦ hu₁_0 <| by
          rw [← LinearMap.mem_ker]; dsimp only [T]; rw [he_fin_ker k₀]; exact h0
        exact (eq_of_hurstCF_scale_eq hrk hrk' (norm_pos_iff.mpr hu₁_0)
          (norm_pos_iff.mpr hu₁'_0) (fun t ↦ by
            simpa only [WithTop.coe_untop (ν k₀.1) k₀.2,
              WithTop.coe_untop (ν' k'₀.1) k'₀.2] using hcf_single u₁ hu₁_others t)).2
    have hsq_l :
        ⟪x, (colBlock Ξ k₀.1 * (colBlock Ξ k₀.1)ᵀ).toEuclideanLin x⟫ = ‖T k₀.1 x‖ ^ 2 := by
      rw [norm_transpose_colBlock_eq, Real.sq_sqrt (inner_colBlock_mul_transpose_nonneg Ξ k₀.1 x)]
    have hsq_r : ⟪x, (colBlock Ξ' k'₀.1 * (colBlock Ξ' k'₀.1)ᵀ).toEuclideanLin x⟫ =
        ‖T' k'₀.1 x‖ ^ 2 := by
      rw [norm_transpose_colBlock_eq,
        Real.sq_sqrt (inner_colBlock_mul_transpose_nonneg Ξ' k'₀.1 x)]
    rw [hsq_l, hsq_r, hTx, hT'x, hnorm_u₁]
  exact ⟨hcard_k₀, hν_eq, hΩ_eq⟩

/-- **Theorem `thm:Identify`** (`Convolt.tex` lines 716–723) — distributional identifiability of
multivariate convolution-$t$ laws: under invertibility of `Ξ.toEuclideanLin` and
`Ξ'.toEuclideanLin`, nonempty clusters, `AtMostOneGaussian`, and `0 < ν k`, `0 < ν' k'`, equality
`convTMeasure ι μ Ξ ν = convTMeasure ι' μ' Ξ' ν'` identifies `μ = μ'` and the cluster triplets
`(n_k, ν_k, Ω_k)` up to a cluster bijection `e : κ ≃ κ'`, with each
`Ω_k = colBlock Ξ k * (colBlock Ξ k)ᵀ` symmetric of rank `n_k` and `Ξ * Ξᵀ = ∑ k, Ω_k`. -/
theorem identifiability_convTMeasure {α κ κ' : Type*} [Fintype α]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    {ι' : κ' → Type*} [∀ k', Fintype (ι' k')] [∀ k', DecidableEq (ι' k')] [∀ k', Nonempty (ι' k')]
    {μ μ' : EuclideanSpace ℝ α}
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} {Ξ' : Matrix α ((k' : κ') × ι' k') ℝ}
    {ν : κ → WithTop ℝ} {ν' : κ' → WithTop ℝ}
    (hΞ : Function.Bijective Ξ.toEuclideanLin) (hΞ' : Function.Bijective Ξ'.toEuclideanLin)
    (hgauss : AtMostOneGaussian ν) (hgauss' : AtMostOneGaussian ν')
    (hν : ∀ k, 0 < ν k) (hν' : ∀ k', 0 < ν' k')
    (hmeas : convTMeasure ι μ Ξ ν = convTMeasure ι' μ' Ξ' ν') :
    μ = μ' ∧
      (∃ e : κ ≃ κ', ∀ k : κ,
        Fintype.card (ι k) = Fintype.card (ι' (e k)) ∧
        ν k = ν' (e k) ∧
        colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' (e k) * (colBlock Ξ' (e k))ᵀ) ∧
      (∀ k : κ, (colBlock Ξ k * (colBlock Ξ k)ᵀ).IsSymm ∧
        (colBlock Ξ k * (colBlock Ξ k)ᵀ).rank = Fintype.card (ι k)) ∧
      Ξ * Ξᵀ = ∑ k : κ, colBlock Ξ k * (colBlock Ξ k)ᵀ := by
  have : DecidableEq α := Classical.decEq α
  have hΞt := transpose_toEuclideanLin_bijective hΞ
  have hΞ't := transpose_toEuclideanLin_bijective hΞ'
  obtain ⟨hμ_eq, hG_eq, e_top, htop_match⟩ :=
    identifiability_gauss_step hΞt hΞ't hgauss hgauss' hν hν' hmeas
  obtain ⟨e_fin, he_fin_ker⟩ := identifiability_fin_ker_equiv hΞt hΞ't hν hν' hG_eq
  obtain ⟨e, he_pos, he_neg⟩ :=
    exists_equiv_of_sumCompl (fun k : κ ↦ ν k = ⊤) (fun k' : κ' ↦ ν' k' = ⊤) e_top e_fin
  refine ⟨hμ_eq, ⟨e, fun k ↦ ?_⟩,
    fun k ↦ ⟨by simp [Matrix.IsSymm, Matrix.transpose_mul],
      ((surj_transpose_colBlock_of_bijective hΞt).2 k).symm⟩,
    (sum_colBlock_mul_transpose Ξ).symm⟩
  by_cases hk : ν k = ⊤
  · rw [he_pos k hk]; exact htop_match ⟨k, hk⟩
  · rw [he_neg k hk]
    exact identifiability_fin_triplet_of_ker_eq hΞt hΞ't hν hν' hG_eq e_fin he_fin_ker ⟨k, hk⟩

/-- Square determinant specialization of **Theorem `thm:Identify`** (`Convolt.tex` lines 716–723)
(`identifiability_convTMeasure`) when `Ξ` and `Ξ'` are presented via square invertible matrices
`(Ξ.submatrix id e₁).det ≠ 0` and `(Ξ'.submatrix id e₂).det ≠ 0`. -/
theorem identifiability_convTMeasure_of_det_ne_zero {α κ κ' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    {ι' : κ' → Type*} [∀ k', Fintype (ι' k')] [∀ k', DecidableEq (ι' k')] [∀ k', Nonempty (ι' k')]
    (e₁ : α ≃ (k : κ) × ι k) (e₂ : α ≃ (k' : κ') × ι' k')
    {μ μ' : EuclideanSpace ℝ α}
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} {Ξ' : Matrix α ((k' : κ') × ι' k') ℝ}
    {ν : κ → WithTop ℝ} {ν' : κ' → WithTop ℝ}
    (hΞ : (Ξ.submatrix id e₁).det ≠ 0) (hΞ' : (Ξ'.submatrix id e₂).det ≠ 0)
    (hgauss : AtMostOneGaussian ν) (hgauss' : AtMostOneGaussian ν')
    (hν : ∀ k, 0 < ν k) (hν' : ∀ k', 0 < ν' k')
    (hmeas : convTMeasure ι μ Ξ ν = convTMeasure ι' μ' Ξ' ν') :
    μ = μ' ∧
      (∃ e : κ ≃ κ', ∀ k : κ,
        Fintype.card (ι k) = Fintype.card (ι' (e k)) ∧
        ν k = ν' (e k) ∧
        colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' (e k) * (colBlock Ξ' (e k))ᵀ) ∧
      (∀ k : κ, (colBlock Ξ k * (colBlock Ξ k)ᵀ).IsSymm ∧
        (colBlock Ξ k * (colBlock Ξ k)ᵀ).rank = Fintype.card (ι k)) ∧
      Ξ * Ξᵀ = ∑ k : κ, colBlock Ξ k * (colBlock Ξ k)ᵀ :=
  identifiability_convTMeasure
    (bijective_toEuclideanLin_of_submatrix_det_ne_zero Ξ e₁ hΞ)
    (bijective_toEuclideanLin_of_submatrix_det_ne_zero Ξ' e₂ hΞ')
    hgauss hgauss' hν hν' hmeas

end Identification

end Papers.arxiv_2404_00864
