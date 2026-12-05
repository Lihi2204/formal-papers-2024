module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.KilledBesselPath

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix A (Part I): Bessel Process Generator and Canonical 3D Bessel Bridge

This module formalizes Definitions A.1 and A.2 together with Algorithm 2 Step 4's 3D Bessel bridge
endpoints and continuity from Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».besselProcess_fin_eq_sqrt_sum`,
  `martingale_squaredBesselProcess_fin_sub`, `half_laplacian_norm_fin`,
  `half_laplacian_radial_comp_fin`: Euclidean `n`-dimensional Bessel process and radial generator.
* `Papers.«arxiv-2412.13060».besselBridge3D`, `besselBridge3D_nonneg`,
  `besselBridge3D_zero_of_zero`, `ae_besselBridge3D_zero`, `besselBridge3D_self`,
  `besselBridge3D_self_of_nonneg`,
  `besselBridge3D_eq_norm_algorithm2`, `besselBridge3D_forward_endpoints_mismatch`,
  `besselBridge3D_timeReversed_endpoints`, `ae_continuous_besselBridge3D`: canonical 3D Bessel
  bridge construction, norm identity, forward-vs-time-reversed endpoints, and path continuity.

## Source correspondence

* `arXiv:2412.13060v1`, Algorithm 2 Step 4 (lines 307, 358) and Appendix A, Definitions A.1–A.2
  (lines 756–772).

## Formalization notes

* Algorithm 2 Step 4 (line 358 vs line 307): evaluating the forward 3D Bessel bridge at `s_1` in
  `X^Q_{s_1} = β(s_1) - R_{s_1}` gives `β(0)` at `0` and `β(T) - (β(0) - x_0)` at `T`
  (`besselBridge3D_forward_endpoints_mismatch`), whereas evaluating the time-reversed bridge at
  `T - s_1` recovers `x_0` at `0` and `β(T)` at `T` (`besselBridge3D_timeReversed_endpoints`,
  matching `R_s = β(τ_β - s) - X^Q_{τ_β - s}` on line 307).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Bessel Processes, Radial Generator, and 3D Bessel Bridge (Appendix A) -/

section BesselProcessAppendixA

/-- **Euclidean `n`-dimensional Bessel process**: for `W : Fin n → ℝ≥0 → Ω → ℝ` and starting point
`x : EuclideanSpace ℝ (Fin n)`, `besselProcess x W t ω = √(∑ i : Fin n, (x i + W i t ω)^2)`. -/
theorem besselProcess_fin_eq_sqrt_sum {Ω : Type*} {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    besselProcess x W t ω = Real.sqrt (∑ i : Fin n, (x i + W i t ω) ^ 2) := by
  rw [besselProcess_apply, squaredBesselProcess_apply]

/-- **Compensated squared `n`-dimensional Bessel martingale**: for a filtered independent
`n`-dimensional pre-Brownian motion `W`, `t ↦ R_t^2 - n * t` is a martingale. -/
theorem martingale_squaredBesselProcess_fin_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x : EuclideanSpace ℝ (Fin n)) :
    Martingale (fun t ω ↦ squaredBesselProcess x W t ω - (n : ℝ) * (t : ℝ)) ℱ P := by
  simpa only [Fintype.card_fin] using hW.martingale_squaredBesselProcess_sub x

/-- **Bessel SDE drift via the Euclidean Brownian generator**: for any `y ≠ 0` in
`EuclideanSpace ℝ (Fin n)`, applying `(1 / 2) * Δ` to the radial distance `z ↦ ‖z‖` yields the
Bessel drift `(n - 1) / (2 * ‖y‖)`. -/
theorem half_laplacian_norm_fin {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (1 / 2 : ℝ) * Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y =
      ((n : ℝ) - 1) / (2 * ‖y‖) := by
  have h := EuclideanSpace.half_laplacian_norm_rpow (ι := Fin n) (1 : ℝ) hy
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 : ℝ)) = fun z ↦ ‖z‖ := by
    ext z; exact Real.rpow_one ‖z‖
  rw [hfun, Fintype.card_fin, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one] at h
  rw [h]
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hny]
  ring

private lemma radial_fderiv_norm {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      ((‖y‖⁻¹ : ℝ) • innerSL ℝ y) y := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have hinner := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    refine (hinner.congr_fderiv (by ext v; simp [real_inner_comm, two_mul])).congr_of_eventuallyEq
      (.of_forall fun z ↦ by simp)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  have hcomp := hsqrt.comp_hasFDerivAt y hsq
  have hfun : (Real.sqrt ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq (norm_nonneg y)]
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hny]

/-- **Radial Brownian generator formula**: for any `f : ℝ → ℝ` that is `C²` at `‖y‖` (`y ≠ 0` in
`EuclideanSpace ℝ (Fin n)`), applying `(1 / 2) * Δ` to the radial composition `z ↦ f ‖z‖` yields
`((n - 1) / (2 * ‖y‖)) * deriv f ‖y‖ + (1 / 2) * deriv (deriv f) ‖y‖`, matching the generator of
the `n`-dimensional Bessel SDE `dR_t = ((n - 1) / (2 R_t)) dt + dB_t`. -/
theorem half_laplacian_radial_comp_fin {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f ‖y‖) :
    (1 / 2 : ℝ) * Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) y =
      (((n : ℝ) - 1) / (2 * ‖y‖)) * deriv f ‖y‖ +
        (1 / 2 : ℝ) * deriv (deriv f) ‖y‖ := by
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hny_ne : ‖y‖ ≠ 0 := hny_pos.ne'
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y :=
    contDiffAt_norm ℝ hy
  have hcomp_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) y :=
    hf.comp y hnorm_cd
  rw [EuclideanSpace.laplacian_eq_sum_deriv_deriv_coordUpdateSlice hcomp_cd]
  have hsum_norm := EuclideanSpace.half_sum_deriv_deriv_coordUpdateSlice_norm_rpow (ι := Fin n)
    (1 : ℝ) hy
  have hfun_norm : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (1 : ℝ)) = fun z ↦ ‖z‖ := by
    ext z; exact Real.rpow_one ‖z‖
  rw [hfun_norm, Fintype.card_fin, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one] at hsum_norm
  let γ : Fin n → ℝ → EuclideanSpace ℝ (Fin n) := fun i r ↦
    y + (r - y i) • EuclideanSpace.basisFun (Fin n) ℝ i
  have hγ_self (i : Fin n) : γ i (y i) = y := by simp [γ]
  have hγ_eq (i : Fin n) :
      EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i =
        (fun z ↦ ‖z‖) ∘ γ i := by
    ext r
    rw [Function.comp_apply, EuclideanSpace.coordUpdateSlice_def]
    congr 1; ext j
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, Function.update_apply]
    split_ifs with h
    · subst h; simp
    · simp [h]
  have hslice_eq (i : Fin n) :
      deriv (deriv (EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) y i))
          (y i) =
        deriv (deriv f) ‖y‖ *
            (deriv (EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)
              (y i)) ^ 2 +
          deriv f ‖y‖ *
            deriv (deriv (EuclideanSpace.coordUpdateSlice
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)) (y i) := by
    let g : ℝ → ℝ := EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i
    have hfg : EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) y i =
        f ∘ g := rfl
    have hg0 : g (y i) = ‖y‖ := EuclideanSpace.coordUpdateSlice_self _ y i
    have hγ_cd : ContDiff ℝ 2 (γ i) :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hg_cd : ContDiffAt ℝ 2 g (y i) := by
      rw [show g = (fun z ↦ ‖z‖) ∘ γ i from hγ_eq i]
      exact ((hγ_self i).symm ▸ hnorm_cd).comp (y i) hγ_cd.contDiffAt
    have hg_d1 : ∀ᶠ r in 𝓝 (y i), DifferentiableAt ℝ g r :=
      (hg_cd.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by simp)
    have hf_d1 : ∀ᶠ u in 𝓝 ‖y‖, DifferentiableAt ℝ f u :=
      (hf.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by simp)
    have hfg_d1 : deriv (f ∘ g) =ᶠ[𝓝 (y i)] fun r ↦ deriv f (g r) * deriv g r := by
      filter_upwards [hg_d1, hg_cd.continuousAt.eventually (hg0.symm ▸ hf_d1)] with r hgr hfr
      exact ((hfr.hasDerivAt).comp r hgr.hasDerivAt).deriv
    have hf'_diff : DifferentiableAt ℝ (deriv f) ‖y‖ := by
      have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) ‖y‖ := hf.fderiv_right (m := 1) (by norm_num)
      rw [show deriv f = fun u ↦ fderiv ℝ f u 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact (hf'.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
    have hg'_diff : DifferentiableAt ℝ (deriv g) (y i) := by
      have hg' : ContDiffAt ℝ 1 (fderiv ℝ g) (y i) := hg_cd.fderiv_right (m := 1) (by norm_num)
      rw [show deriv g = fun r ↦ fderiv ℝ g r 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact (hg'.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
    have hprod_deriv : HasDerivAt (fun r ↦ deriv f (g r) * deriv g r)
        ((deriv (deriv f) (g (y i)) * deriv g (y i)) * deriv g (y i) +
          deriv f (g (y i)) * deriv (deriv g) (y i)) (y i) :=
      ((hg0.symm ▸ hf'_diff.hasDerivAt).comp (y i)
        (hg_cd.differentiableAt (by simp)).hasDerivAt).mul hg'_diff.hasDerivAt
    rw [hfg, hfg_d1.deriv_eq, hprod_deriv.deriv, hg0]; ring
  have hfirst_deriv (i : Fin n) :
      deriv (EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i) (y i) =
        y i / ‖y‖ := by
    have hγ_d : HasDerivAt (γ i) (EuclideanSpace.basisFun (Fin n) ℝ i) (y i) := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id (y i)).sub_const (y i)).smul_const
          (EuclideanSpace.basisFun (Fin n) ℝ i)).const_add y
    have hrad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
        ((‖y‖⁻¹ : ℝ) • innerSL ℝ y) (γ i (y i)) := by
      rw [hγ_self i]; exact radial_fderiv_norm hy
    rw [hγ_eq i, (hrad.comp_hasDerivAt (y i) hγ_d).deriv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm, EuclideanSpace.basisFun_inner, div_eq_inv_mul]
  have hsum_sq : ∑ i : Fin n,
      (deriv (EuclideanSpace.coordUpdateSlice (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)
        (y i)) ^ 2 = 1 := by
    simp_rw [hfirst_deriv, div_pow, ← Finset.sum_div]
    have hnsq : ∑ i : Fin n, (y i) ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hnsq, div_self (sq_pos_of_pos hny_pos).ne']
  simp_rw [hslice_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_sq, mul_one, mul_add]
  have hterm : (1 / 2 : ℝ) * (deriv f ‖y‖ *
      ∑ i : Fin n, deriv (deriv (EuclideanSpace.coordUpdateSlice
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)) (y i)) =
      (((n : ℝ) - 1) / (2 * ‖y‖)) * deriv f ‖y‖ := by
    calc (1 / 2 : ℝ) * (deriv f ‖y‖ *
            ∑ i : Fin n, deriv (deriv (EuclideanSpace.coordUpdateSlice
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)) (y i))
        = deriv f ‖y‖ * ((1 / 2 : ℝ) *
            ∑ i : Fin n, deriv (deriv (EuclideanSpace.coordUpdateSlice
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y i)) (y i)) := by ring
      _ = deriv f ‖y‖ * ((1 * (1 + (n : ℝ) - 2) / 2) * ‖y‖⁻¹) := by rw [hsum_norm]
      _ = (((n : ℝ) - 1) / (2 * ‖y‖)) * deriv f ‖y‖ := by field_simp [hny_ne]; ring
  rw [hterm]
  ring

end BesselProcessAppendixA

section BesselBridge3DAppendixA

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Canonical 3D Bessel bridge** from `0` at `t = 0` to `|a|` at `t = T` driven by three
coordinate Brownian motions `W : Fin 3 → ℝ≥0 → Ω → ℝ`:
`√((pinnedBrownianBridge T 0 a (W 0) t ω)^2 + (brownianBridge T (W 1) t ω)^2 +
(brownianBridge T (W 2) t ω)^2)`. -/
def besselBridge3D (T : ℝ≥0) (a : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (pinnedBrownianBridge T 0 a (W 0) t ω ^ 2 +
    brownianBridge T (W 1) t ω ^ 2 + brownianBridge T (W 2) t ω ^ 2)

/-- Definitional unfolding of `besselBridge3D`. -/
theorem besselBridge3D_def (T : ℝ≥0) (a : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) :
    besselBridge3D T a W = fun t ω ↦
      Real.sqrt (pinnedBrownianBridge T 0 a (W 0) t ω ^ 2 +
        brownianBridge T (W 1) t ω ^ 2 + brownianBridge T (W 2) t ω ^ 2) := rfl

/-- Pointwise evaluation of `besselBridge3D`. -/
@[simp, grind =]
theorem besselBridge3D_apply (T : ℝ≥0) (a : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    besselBridge3D T a W t ω =
      Real.sqrt (pinnedBrownianBridge T 0 a (W 0) t ω ^ 2 +
        brownianBridge T (W 1) t ω ^ 2 + brownianBridge T (W 2) t ω ^ 2) := rfl

/-- `besselBridge3D` is everywhere nonnegative. -/
theorem besselBridge3D_nonneg (T : ℝ≥0) (a : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ besselBridge3D T a W t ω :=
  Real.sqrt_nonneg _

/-- Pointwise initial value: if `0 < T` and `W i 0 ω = 0` for all `i : Fin 3`, then
`besselBridge3D T a W 0 ω = 0`. -/
theorem besselBridge3D_zero_of_zero {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    {ω : Ω} (h0 : ∀ i : Fin 3, W i 0 ω = 0) :
    besselBridge3D T a W 0 ω = 0 := by
  have hbb (i : Fin 3) : brownianBridge T (W i) 0 ω = 0 := by
    rw [brownianBridge_of_lt hT, h0 i, NNReal.coe_zero, zero_div, zero_mul, sub_zero]
  rw [besselBridge3D_apply, pinnedBrownianBridge_of_le hT (zero_le (a := T)), hbb 0, hbb 1, hbb 2]
  simp

/-- Almost-sure initial value: under `IsIndepPreBrownian W P` and `0 < T`,
`besselBridge3D T a W 0` vanishes `P`-almost surely. -/
theorem ae_besselBridge3D_zero {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) :
    ∀ᵐ ω ∂P, besselBridge3D T a W 0 ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun i : Fin 3 ↦ (hW.coord i).eval_zero_ae_eq_zero] with ω h0
  exact besselBridge3D_zero_of_zero hT a h0

/-- Terminal value at `t = T`: `besselBridge3D T a W T ω = |a|`. -/
theorem besselBridge3D_self (T : ℝ≥0) (a : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    besselBridge3D T a W T ω = |a| := by
  rw [besselBridge3D_apply, pinnedBrownianBridge_self, brownianBridge_self, brownianBridge_self]
  simp [Real.sqrt_sq_eq_abs]

/-- Terminal value for nonnegative endpoint `0 ≤ a`: `besselBridge3D T a W T ω = a`. -/
theorem besselBridge3D_self_of_nonneg (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    besselBridge3D T a W T ω = a := by
  rw [besselBridge3D_self, abs_of_nonneg ha]

/-- **Euclidean-norm representation of the 3D Bessel bridge**: for `0 < T` and `t ≤ T`,
`besselBridge3D T a W t ω` equals
`‖((t : ℝ) * a / (T : ℝ)) • EuclideanSpace.single 0 1 +
  WithLp.toLp 2 (fun i ↦ brownianBridge T (W i) t ω)‖`. -/
theorem besselBridge3D_eq_norm_algorithm2 {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (a : ℝ)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    besselBridge3D T a W t ω =
      ‖((t : ℝ) * a / (T : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        WithLp.toLp 2 (fun i : Fin 3 ↦ brownianBridge T (W i) t ω)‖ := by
  let v : EuclideanSpace ℝ (Fin 3) :=
    ((t : ℝ) * a / (T : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      WithLp.toLp 2 (fun i : Fin 3 ↦ brownianBridge T (W i) t ω)
  have hsq : ‖v‖ ^ 2 = pinnedBrownianBridge T 0 a (W 0) t ω ^ 2 +
      brownianBridge T (W 1) t ω ^ 2 + brownianBridge T (W 2) t ω ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hv0 : v 0 = pinnedBrownianBridge T 0 a (W 0) t ω := by
      rw [pinnedBrownianBridge_of_le hT ht]
      have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by
        simp [EuclideanSpace.single]
      simp only [v, PiLp.add_apply, PiLp.smul_apply, h0, smul_eq_mul, mul_one, mul_zero, zero_add]
      ring
    have hv1 : v 1 = brownianBridge T (W 1) t ω := by simp [v, EuclideanSpace.single]
    have hv2 : v 2 = brownianBridge T (W 2) t ω := by simp [v, EuclideanSpace.single]
    rw [hv0, hv1, hv2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [besselBridge3D_apply, ← hsq, Real.sqrt_sq (norm_nonneg v)]

/-- **Forward-time 3D Bessel bridge endpoint mismatch**: when `0 < T`, `x₀ < β 0`, and
`W i 0 ω = 0`, subtracting the forward bridge `besselBridge3D T (β 0 - x₀) W t ω` from `β t`
gives `β 0 ≠ x₀` at `t = 0` and `β T - (β 0 - x₀) ≠ β T` at `t = T`. -/
theorem besselBridge3D_forward_endpoints_mismatch {T : ℝ≥0} (hT : 0 < T) {x₀ : ℝ}
    {β : ℝ → ℝ} (hx₀ : x₀ < β 0) {W : Fin 3 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : ∀ i : Fin 3, W i 0 ω = 0) :
    let Xfwd : ℝ≥0 → ℝ := fun t ↦ β (t : ℝ) - besselBridge3D T (β 0 - x₀) W t ω
    Xfwd 0 = β 0 ∧ Xfwd 0 ≠ x₀ ∧
      Xfwd T = β (T : ℝ) - (β 0 - x₀) ∧ Xfwd T ≠ β (T : ℝ) := by
  intro Xfwd
  have hinit : Xfwd 0 = β 0 := by
    change β (0 : ℝ≥0) - besselBridge3D T (β 0 - x₀) W 0 ω = β 0
    rw [NNReal.coe_zero, besselBridge3D_zero_of_zero hT (β 0 - x₀) h0, sub_zero]
  have hterm : Xfwd T = β (T : ℝ) - (β 0 - x₀) := by
    change β (T : ℝ) - besselBridge3D T (β 0 - x₀) W T ω = β (T : ℝ) - (β 0 - x₀)
    rw [besselBridge3D_self_of_nonneg T (sub_pos.mpr hx₀).le]
  exact ⟨hinit, hinit ▸ hx₀.ne', hterm, fun h ↦ by linarith⟩

/-- **Time-reversed 3D Bessel bridge endpoints**: when `0 < T`, `x₀ ≤ β 0`, and `W i 0 ω = 0`,
subtracting the time-reversed bridge `besselBridge3D T (β 0 - x₀) W (T - t) ω` from `β t`
recovers the starting point `x₀` at `t = 0` and the boundary hitting value `β T` at `t = T`. -/
theorem besselBridge3D_timeReversed_endpoints {T : ℝ≥0} (hT : 0 < T) {x₀ : ℝ}
    {β : ℝ → ℝ} (hx₀ : x₀ ≤ β 0) {W : Fin 3 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : ∀ i : Fin 3, W i 0 ω = 0) :
    let Xrev : ℝ≥0 → ℝ := fun t ↦ β (t : ℝ) - besselBridge3D T (β 0 - x₀) W (T - t) ω
    Xrev 0 = x₀ ∧ Xrev T = β (T : ℝ) := by
  intro Xrev
  refine ⟨?_, ?_⟩
  · change β ((0 : ℝ≥0) : ℝ) - besselBridge3D T (β 0 - x₀) W (T - 0) ω = x₀
    rw [NNReal.coe_zero, tsub_zero, besselBridge3D_self_of_nonneg T (sub_nonneg.mpr hx₀)]
    ring
  · change β (T : ℝ) - besselBridge3D T (β 0 - x₀) W (T - T) ω = β (T : ℝ)
    rw [tsub_self, besselBridge3D_zero_of_zero hT (β 0 - x₀) h0, sub_zero]

/-- Under `IsIndepBrownian W P`, `besselBridge3D T a W` has `P`-almost surely continuous paths. -/
theorem ae_continuous_besselBridge3D {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (T : ℝ≥0) (a : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ besselBridge3D T a W t ω) := by
  filter_upwards [ae_continuous_pinnedBrownianBridge (hW.coord_isBrownianReal 0) T 0 a,
    ae_continuous_brownianBridge (hW.coord_isBrownianReal 1) T,
    ae_continuous_brownianBridge (hW.coord_isBrownianReal 2) T] with ω h0 h1 h2
  simp_rw [besselBridge3D_apply]
  exact (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).sqrt


end BesselBridge3DAppendixA

end Papers.arxiv_2412_13060

end
