module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v2),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2409_04131.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar `SO(2)` Quadratic-Form Integral Duality

Elementary trigonometric substitution `u = arctan(r (tan θ)⁻¹)` proving the `2π`-periodic
quadratic-form integral duality over `SO(2)` that underlies Eq. (5) (`[SIKZ]`) in Section 3 of
A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random
isotropic fields* (`arXiv:2409.04131v2`, *Phys. Rev. Fluids* 10, L022602).

## Main declarations

* `Papers.arxiv_2409_04131.integral_quadForm_rpow_symm`: the `SO(2)` integral duality
  `(lam₁ * lam₂) ^ (β / 2) * ∫_0^{2π} (lam₁ cos^2 θ + lam₂ sin^2 θ) ^ ((α - β) / 2) dθ =
   (lam₁ * lam₂) ^ ((α + 1) / 2) * ∫_0^{2π} (lam₁ cos^2 θ + lam₂ sin^2 θ) ^ ((β - α - 2) / 2) dθ`.
* `Papers.arxiv_2409_04131.lintegral_quadForm_rpow_symm`: phase-shifted `ℝ≥0∞` Lebesgue integral
  version over `Set.Ioc 0 (2 * Real.pi)` for arbitrary phase `φ : ℝ`.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v2`), Section 3 (L162–L180):
  elliptic / trigonometric integral symmetry over the `SO(2)` subgroup in the `(p, p+1)` plane.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal Interval
open MeasureTheory Filter Topology

namespace Papers.arxiv_2409_04131

/-! ### 1. Trigonometric `SO(2)` integral duality -/

section TrigIntegral

private lemma quadForm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := by
  have h1 : 0 ≤ a * Real.cos θ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ b * Real.sin θ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  by_cases hc : Real.cos θ = 0
  · have hs : Real.sin θ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hc] at this
      linarith
    rw [hc, hs]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hc)) h2

private lemma unitQuadForm_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    0 < r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  simpa using quadForm_pos (sq_pos_of_pos hr) zero_lt_one θ

private lemma continuous_quadForm_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (γ : ℝ) :
    Continuous fun θ : ℝ ↦ (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ γ :=
  ((continuous_const.mul (Real.continuous_cos.pow 2)).add
    (continuous_const.mul (Real.continuous_sin.pow 2))).rpow_const
      (fun θ ↦ Or.inl (quadForm_pos ha hb θ).ne')

private lemma continuous_unitQuadForm_rpow {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    Continuous fun θ : ℝ ↦ (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ γ :=
  ((continuous_const.mul (Real.continuous_cos.pow 2)).add
    (Real.continuous_sin.pow 2)).rpow_const
      (fun θ ↦ Or.inl (unitQuadForm_pos hr θ).ne')

private lemma quadForm_periodic (a b : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) Real.pi := by
  intro θ
  simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma quadForm_rpow_periodic (a b γ : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ γ) Real.pi := by
  intro θ
  dsimp only
  congr 1
  exact quadForm_periodic a b θ

private lemma intervalIntegral_zero_two_pi_eq_two_mul_Icc {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f Real.pi) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      2 * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ) := by
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + (∫ θ in Real.pi..(2 * Real.pi), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi)
      (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift1 : (∫ θ in Real.pi..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have h := hf_per.intervalIntegral_add_eq Real.pi 0
    simpa [two_mul] using h
  have hshift2 : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
    have h := hf_per.intervalIntegral_add_eq 0 (-(Real.pi / 2))
    have hadd : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    simpa [hadd] using h
  rw [hsplit, hshift1, hshift2]
  ring

private lemma hasDerivAt_arctan_inv_mul_tan_inv {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun x ↦ Real.arctan (r * (Real.tan x)⁻¹))
      (-(r / (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))) θ := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have htan_pos : 0 < Real.tan θ := Real.tan_eq_sin_div_cos θ ▸ div_pos hsin_pos hcos_pos
  have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ :=
    Real.hasDerivAt_tan_of_mem_Ioo hθ_wide
  have hinv : HasDerivAt (fun x ↦ (Real.tan x)⁻¹) (-(1 / Real.cos θ ^ 2) / Real.tan θ ^ 2) θ :=
    htan.inv htan_pos.ne'
  have hmul : HasDerivAt (fun x ↦ r * (Real.tan x)⁻¹)
      (r * (-(1 / Real.cos θ ^ 2) / Real.tan θ ^ 2)) θ :=
    hinv.const_mul r
  have harc := hmul.arctan
  have hdenom_ne : r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := (unitQuadForm_pos hr θ).ne'
  have halg : 1 / (1 + (r * (Real.tan θ)⁻¹) ^ 2) *
      (r * (-(1 / Real.cos θ ^ 2) / Real.tan θ ^ 2)) =
      -(r / (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hr.ne', hcos_pos.ne', hsin_pos.ne', hdenom_ne]
    ring
  rwa [halg] at harc

private lemma integrand_inv_tan_identity {r γ θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (r ^ 2 * Real.cos (Real.arctan (r * (Real.tan θ)⁻¹)) ^ 2 +
        Real.sin (Real.arctan (r * (Real.tan θ)⁻¹)) ^ 2) ^ (-γ - 1) *
      (-(r / (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))) =
      -(r ^ (-2 * γ - 1) * (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ γ) := by
  have hθ_wide : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_wide
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  set t := r * (Real.tan θ)⁻¹
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hcos : Real.cos (Real.arctan t) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1t.le]
  have hsin : Real.sin (Real.arctan t) ^ 2 = t ^ 2 / (1 + t ^ 2) := by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt h1t.le]
  set Q := r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  have hQ : 0 < Q := unitQuadForm_pos hr θ
  have hq : r ^ 2 * Real.cos (Real.arctan t) ^ 2 + Real.sin (Real.arctan t) ^ 2 = r ^ 2 / Q := by
    rw [hcos, hsin]
    have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hQ_ne : r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := hQ.ne'
    have h1t_ne : 1 + (r * (Real.sin θ / Real.cos θ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [t, Q]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hr.ne', hcos_pos.ne', hsin_pos.ne', hQ_ne, h1t_ne]
    rw [hsc]
    ring
  rw [hq, Real.div_rpow (sq_nonneg r) hQ.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  calc
    (r ^ ((2 : ℕ) * (-γ - 1)) / Q ^ (-γ - 1)) * -(r / Q)
      = -((r ^ ((2 : ℝ) * (-γ - 1)) * r ^ (1 : ℝ)) * ((Q ^ (-γ - 1))⁻¹ * Q⁻¹)) := by
          simp only [Nat.cast_ofNat, Real.rpow_one]
          ring
    _ = -(r ^ ((2 : ℝ) * (-γ - 1) + 1) * (Q ^ (-(-γ - 1)) * Q ^ (-1 : ℝ))) := by
          rw [← Real.rpow_add hr, ← Real.rpow_neg hQ.le, Real.rpow_neg_one]
    _ = -(r ^ (-2 * γ - 1) * Q ^ (-(-γ - 1) + -1)) := by
          rw [← Real.rpow_add hQ]
          ring_nf
    _ = -(r ^ (-2 * γ - 1) * Q ^ γ) := by
          ring_nf

private lemma integral_unit_quadForm_rpow_symm {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ γ) =
    r ^ (2 * γ + 1) * (∫ u in (-(Real.pi / 2))..(Real.pi / 2),
      (r ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) ^ (-γ - 1)) := by
  have hcos_sin_swap (e : ℝ) :
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ e) =
      2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ e) := by
    let φ : ℝ → ℝ := fun θ ↦ (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ e
    have hφ : Continuous φ := continuous_unitQuadForm_rpow hr e
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := volume) (-(Real.pi / 2)) 0)
      (hφ.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    have heven : (∫ θ in (-(Real.pi / 2))..(0 : ℝ), φ θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ := by
      have hneg : (∫ x in (-(Real.pi / 2))..(0 : ℝ), φ (-x)) =
          ∫ x in (-(0 : ℝ))..(-(-(Real.pi / 2))), φ x :=
        intervalIntegral.integral_comp_neg φ
      have hφ_neg : (fun x ↦ φ (-x)) = φ := by
        funext x
        simp [φ]
      rw [hφ_neg, neg_zero, neg_neg] at hneg
      exact hneg
    change (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), φ θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ
    rw [hsplit, heven]
    ring
  rw [hcos_sin_swap γ, hcos_sin_swap (-γ - 1)]
  let g : ℝ → ℝ := fun x ↦ (r ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2) ^ γ
  let h : ℝ → ℝ := fun u ↦ (r ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) ^ (-γ - 1)
  let f : ℝ → ℝ := fun θ ↦ Real.arctan (r * (Real.tan θ)⁻¹)
  let f' : ℝ → ℝ := fun θ ↦ -(r / (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))
  have hg_cont : Continuous g := continuous_unitQuadForm_rpow hr γ
  have hh_cont : Continuous h := continuous_unitQuadForm_rpow hr (-γ - 1)
  have h_eq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      (∫ θ in ε..((Real.pi / 2) - ε), g θ) =
      r ^ (2 * γ + 1) * (∫ u in f ((Real.pi / 2) - ε)..f ε, h u) := by
    intro ε hε
    have hab : ε ≤ (Real.pi / 2) - ε := by linarith [hε.1, hε.2]
    have hsub : ∀ θ ∈ Set.uIcc ε ((Real.pi / 2) - ε),
        θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      intro θ hθ
      rw [Set.uIcc_of_le hab] at hθ
      exact ⟨by linarith [hθ.1, hε.1], by linarith [hθ.2, hε.1]⟩
    have hf'_cont : Continuous f' :=
      (continuous_const.div
        ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
        (fun θ ↦ (unitQuadForm_pos hr θ).ne')).neg
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (fun θ hθ ↦ hasDerivAt_arctan_inv_mul_tan_inv hr (hsub θ hθ))
      hf'_cont.continuousOn hh_cont
    have hcongr : (∫ θ in ε..((Real.pi / 2) - ε), (h ∘ f) θ * f' θ) =
        ∫ θ in ε..((Real.pi / 2) - ε), -(r ^ (-2 * γ - 1) * g θ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      exact integrand_inv_tan_identity hr (hsub θ hθ)
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_symm (f ((Real.pi / 2) - ε)) (f ε), neg_inj] at hcomp
    calc
      (∫ θ in ε..((Real.pi / 2) - ε), g θ)
        = r ^ (2 * γ + 1) * (r ^ (-2 * γ - 1) * ∫ θ in ε..((Real.pi / 2) - ε), g θ) := by
          rw [← mul_assoc, ← Real.rpow_add hr]
          have : (2 * γ + 1) + (-2 * γ - 1) = 0 := by ring
          rw [this, Real.rpow_zero, one_mul]
      _ = r ^ (2 * γ + 1) * (∫ u in f ((Real.pi / 2) - ε)..f ε, h u) := by
          rw [hcomp]
  have h_nhds : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h_right_pt : Tendsto (fun ε : ℝ ↦ (Real.pi / 2) - ε)
      (𝓝[>] (0 : ℝ)) (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.sub h_nhds)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ioi, Set.mem_Iio] at hε ⊢
      linarith
  have hf_zero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have htan0 : Tendsto Real.tan (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx
        simp only [Set.mem_Ioi]
        have hx_wide : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        exact Real.tan_eq_sin_div_cos x ▸
          div_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
            (Real.cos_pos_of_mem_Ioo hx_wide)
    have hinv0 : Tendsto (fun x ↦ (Real.tan x)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp htan0
    have hmul0 : Tendsto (fun x ↦ r * (Real.tan x)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop hr hinv0
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hmul0
  have hf_right : Tendsto (fun ε : ℝ ↦ f ((Real.pi / 2) - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ (Real.tan x)⁻¹) (𝓝[<] (Real.pi / 2)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_tan_pi_div_two
    have h2 : Tendsto (fun ε ↦ r * (Real.tan ((Real.pi / 2) - ε))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h1.comp h_right_pt)
    have h3 := Real.continuous_arctan.continuousAt.tendsto.comp h2
    rwa [Real.arctan_zero] at h3
  have hcont_int (φ : ℝ → ℝ) (hφ : Continuous φ) :
      Continuous fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, φ x := by
    have h_eq : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, φ x) =
        fun p ↦ (∫ x in (0 : ℝ)..p.2, φ x) - (∫ x in (0 : ℝ)..p.1, φ x) := by
      ext p
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hφ.intervalIntegrable p.1 0) (hφ.intervalIntegrable 0 p.2),
        intervalIntegral.integral_symm 0 p.1]
      ring
    rw [h_eq]
    exact ((intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0).comp
      continuous_snd).sub
      ((intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0).comp
        continuous_fst)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ θ in ε..((Real.pi / 2) - ε), g θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ)) := by
    have hp : Tendsto (fun ε : ℝ ↦ (ε, (Real.pi / 2) - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (0, Real.pi / 2)) :=
      h_nhds.prodMk_nhds (tendsto_nhds_of_tendsto_nhdsWithin h_right_pt)
    exact (hcont_int g hg_cont).continuousAt.tendsto.comp hp
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      r ^ (2 * γ + 1) * (∫ u in f ((Real.pi / 2) - ε)..f ε, h u))
      (𝓝[>] (0 : ℝ))
      (𝓝 (r ^ (2 * γ + 1) * (∫ u in (0 : ℝ)..(Real.pi / 2), h u))) :=
    tendsto_const_nhds.mul
      ((hcont_int h hh_cont).continuousAt.tendsto.comp (hf_right.prodMk_nhds hf_zero))
  have hev : (fun ε : ℝ ↦ ∫ θ in ε..((Real.pi / 2) - ε), g θ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ r ^ (2 * γ + 1) * (∫ u in f ((Real.pi / 2) - ε)..f ε, h u) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    exact h_eq_eps ε hε
  have hhalf : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) =
      r ^ (2 * γ + 1) * (∫ u in (0 : ℝ)..(Real.pi / 2), h u) :=
    tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  change 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) =
    r ^ (2 * γ + 1) * (2 * ∫ u in (0 : ℝ)..(Real.pi / 2), h u)
  rw [hhalf]
  ring

/-- The `SO(2)` trigonometric integral duality underlying Eq. (5) (`[SIKZ]`): for any
`lam₁, lam₂ > 0` and real exponents `α, β`, swapping `(α, β) ↦ (β - 1, α + 1)` preserves the
weighted `2π`-periodic quadratic-form integral. -/
theorem integral_quadForm_rpow_symm {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (α β : ℝ) :
    (lam₁ * lam₂) ^ (β / 2) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ ((α - β) / 2)) =
    (lam₁ * lam₂) ^ ((α + 1) / 2) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ ((β - α - 2) / 2)) := by
  set r := Real.sqrt (lam₁ / lam₂)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos h₁ h₂)
  have hr_sq : r ^ 2 = lam₁ / lam₂ := Real.sq_sqrt (div_pos h₁ h₂).le
  set γ := (α - β) / 2
  have hγ' : (β - α - 2) / 2 = -γ - 1 := by dsimp only [γ]; ring
  rw [hγ',
    intervalIntegral_zero_two_pi_eq_two_mul_Icc (continuous_quadForm_rpow h₁ h₂ γ)
      (quadForm_rpow_periodic lam₁ lam₂ γ),
    intervalIntegral_zero_two_pi_eq_two_mul_Icc (continuous_quadForm_rpow h₁ h₂ (-γ - 1))
      (quadForm_rpow_periodic lam₁ lam₂ (-γ - 1))]
  have hfactor (e : ℝ) :
      (fun θ : ℝ ↦ (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ e) =
      fun θ : ℝ ↦ lam₂ ^ e * (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ e := by
    funext θ
    have hq : lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2 =
        lam₂ * (r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      rw [hr_sq]
      field_simp [h₂.ne']
    rw [hq, Real.mul_rpow h₂.le (unitQuadForm_pos hr θ).le]
  rw [hfactor γ, hfactor (-γ - 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_unit_quadForm_rpow_symm hr γ]
  have hr_pow : r ^ (2 * γ + 1) = (lam₁ / lam₂) ^ ((2 * γ + 1) / 2) := by
    rw [show r = (lam₁ / lam₂) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul (div_pos h₁ h₂).le]
    congr 1
    ring
  rw [hr_pow, Real.mul_rpow h₁.le h₂.le, Real.mul_rpow h₁.le h₂.le,
    Real.div_rpow h₁.le h₂.le]
  set I := ∫ u in (-(Real.pi / 2))..(Real.pi / 2),
    (r ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) ^ (-γ - 1)
  have hlam₁ : lam₁ ^ (β / 2) * lam₁ ^ ((2 * γ + 1) / 2) = lam₁ ^ ((α + 1) / 2) := by
    rw [← Real.rpow_add h₁]
    congr 1
    dsimp only [γ]
    ring
  have hlam₂ : lam₂ ^ (β / 2) * lam₂ ^ γ * (lam₂ ^ ((2 * γ + 1) / 2))⁻¹ =
      lam₂ ^ ((α + 1) / 2) * lam₂ ^ (-γ - 1) := by
    rw [← Real.rpow_neg h₂.le, ← Real.rpow_add h₂, ← Real.rpow_add h₂, ← Real.rpow_add h₂]
    congr 1
    dsimp only [γ]
    ring
  calc
    lam₁ ^ (β / 2) * lam₂ ^ (β / 2) *
        (2 * (lam₂ ^ γ * ((lam₁ ^ ((2 * γ + 1) / 2) / lam₂ ^ ((2 * γ + 1) / 2)) * I)))
      = 2 * ((lam₁ ^ (β / 2) * lam₁ ^ ((2 * γ + 1) / 2)) *
          (lam₂ ^ (β / 2) * lam₂ ^ γ * (lam₂ ^ ((2 * γ + 1) / 2))⁻¹)) * I := by
        rw [div_eq_mul_inv]
        ring
    _ = 2 * (lam₁ ^ ((α + 1) / 2) * (lam₂ ^ ((α + 1) / 2) * lam₂ ^ (-γ - 1))) * I := by
        rw [hlam₁, hlam₂]
    _ = lam₁ ^ ((α + 1) / 2) * lam₂ ^ ((α + 1) / 2) * (2 * (lam₂ ^ (-γ - 1) * I)) := by
        ring

/-- Phase-shifted `ℝ≥0∞` version of `integral_quadForm_rpow_symm` over `Set.Ioc 0 (2 * Real.pi)`. -/
theorem lintegral_quadForm_rpow_symm {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (φ α β : ℝ) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal ((lam₁ * lam₂) ^ (β / 2) *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((α - β) / 2))) =
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal ((lam₁ * lam₂) ^ ((α + 1) / 2) *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ ((β - α - 2) / 2))) := by
  have hnonneg (e₁ e₂ : ℝ) (θ : ℝ) :
      0 ≤ (lam₁ * lam₂) ^ e₁ *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ e₂ :=
    mul_nonneg (Real.rpow_nonneg (mul_pos h₁ h₂).le _)
      (Real.rpow_nonneg (quadForm_pos h₁ h₂ (θ - φ)).le _)
  have hcont (e₁ e₂ : ℝ) :
      Continuous fun θ : ℝ ↦ (lam₁ * lam₂) ^ e₁ *
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ e₂ :=
    continuous_const.mul
      ((continuous_quadForm_rpow h₁ h₂ e₂).comp (continuous_id.sub continuous_const))
  have h_eq_int (e₁ e₂ : ℝ) :
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal ((lam₁ * lam₂) ^ e₁ *
          (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ e₂)) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lam₁ * lam₂) ^ e₁ *
          (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ e₂) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont e₁ e₂).integrableOn_Ioc) (ae_of_all _ (hnonneg e₁ e₂)),
      intervalIntegral.integral_of_le (by positivity)]
  have h_shift (e₂ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lam₁ * Real.cos (θ - φ) ^ 2 + lam₂ * Real.sin (θ - φ) ^ 2) ^ e₂) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ e₂ := by
    have hper : Function.Periodic
        (fun θ : ℝ ↦ (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ e₂) (2 * Real.pi) := by
      intro θ
      simpa [two_mul, add_assoc] using (quadForm_rpow_periodic lam₁ lam₂ e₂) (θ + Real.pi)
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun θ : ℝ ↦ (lam₁ * Real.cos θ ^ 2 + lam₂ * Real.sin θ ^ 2) ^ e₂) φ
      (a := 0) (b := 2 * Real.pi)
    rw [hsub]
    have hadd : -φ + 2 * Real.pi = 2 * Real.pi - φ := by ring
    have hp := hper.intervalIntegral_add_eq (-φ) 0
    simpa [hadd] using hp
  rw [h_eq_int (β / 2) ((α - β) / 2), h_eq_int ((α + 1) / 2) ((β - α - 2) / 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    h_shift ((α - β) / 2), h_shift ((β - α - 2) / 2),
    integral_quadForm_rpow_symm h₁ h₂ α β]

end TrigIntegral

end Papers.arxiv_2409_04131
