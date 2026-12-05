module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Midpoint Image Membership for $\mathcal{G}(\alpha)$ ($1 < \alpha \le 2$)

Internal midpoint remainder helper for Lemma 2.2(c) in the range
$1 < \alpha \le 2$:
- `integral_one_sub_mul_cpow_mem_image_gt_one`: proves
  $q_\alpha(R\zeta) \in \{(1 - R w)^\alpha : |w| < 1\}$ for $1 < \alpha \le 2$, $0 < R < 1$,
  and $|\zeta| = 1$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

section MidpointImage

private lemma mem_sector_of_norm_sub_lt {z : ℂ} {c θ : ℝ}
    (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    (h : ‖z - (c : ℂ)‖ < c * Real.sin θ) :
    0 < z.re ∧ z ≠ 0 ∧ |z.arg| < θ := by
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hnorm_lt_c : ‖z - (c : ℂ)‖ < c := lt_of_lt_of_le h (by nlinarith)
  have hre : 0 < z.re := by
    have hre_le : |(z - (c : ℂ)).re| ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
    have hsub : (z - (c : ℂ)).re = z.re - c := by simp
    rw [hsub] at hre_le
    linarith [(abs_lt.mp (hre_le.trans_lt hnorm_lt_c)).1]
  have hne : z ≠ 0 := fun hz ↦ by simp [hz] at hre
  have harg_lt : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  refine ⟨hre, hne, ?_⟩
  rcases eq_or_lt_of_le hθ with rfl | hθ_lt
  · exact harg_lt
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsq_sub : (z.re - c) ^ 2 + z.im ^ 2 < (c * Real.sin θ) ^ 2 := by
    have hns : ‖z - (c : ℂ)‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [← hns]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hkey : z.im ^ 2 * Real.cos θ ^ 2 < z.re ^ 2 * Real.sin θ ^ 2 := by
    have hmul : ((z.re - c) ^ 2 + z.im ^ 2) * Real.cos θ ^ 2 <
        (c * Real.sin θ) ^ 2 * Real.cos θ ^ 2 :=
      mul_lt_mul_of_pos_right hsq_sub (sq_pos_of_pos hcos_pos)
    have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [hsc]
    have hid : z.re ^ 2 * Real.sin θ ^ 2 + (z.re - c) ^ 2 * Real.cos θ ^ 2 -
        (c * Real.sin θ) ^ 2 * Real.cos θ ^ 2 = (z.re - c * Real.cos θ ^ 2) ^ 2 := by
      rw [mul_pow, hsin]; ring
    nlinarith [sq_nonneg (z.re - c * Real.cos θ ^ 2)]
  have him_sq : z.im ^ 2 < ‖z‖ ^ 2 * Real.sin θ ^ 2 := by
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns]
    nlinarith [hsc]
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have him_lt : |z.im| < ‖z‖ * Real.sin θ := by
    have h1 : |z.im| ^ 2 < (‖z‖ * Real.sin θ) ^ 2 := by
      rw [sq_abs, mul_pow]; exact him_sq
    nlinarith [abs_nonneg z.im, mul_nonneg (norm_nonneg z) hsin_nonneg]
  have hsin_arg : Real.sin |z.arg| < Real.sin θ := by
    have hsin_eq : Real.sin |z.arg| = |z.im| / ‖z‖ := by
      rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]))]
      rcases le_total 0 z.arg with h0 | h0
      · rw [abs_of_nonneg h0, Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg z)]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg, Complex.sin_arg, abs_div,
          abs_of_nonneg (norm_nonneg z)]
    rw [hsin_eq]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hne)).mpr (by simpa [mul_comm] using him_lt)
  by_contra hle
  push Not at hle
  have hmono := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], hθ⟩ ⟨by linarith [Real.pi_pos], harg_lt.le⟩ hle
  linarith

private lemma hasDerivAt_one_sub_real_mul_cpow' {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) * z) ^ p)
      (-p * z * (1 - (t : ℂ) * z) ^ (p - 1)) t := by
  have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne htz)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) (-z) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const z).const_sub (1 : ℂ)
  simpa [Function.comp_def] using
    (((hasDerivAt_id' (1 - (t : ℂ) * z)).cpow_const hslit (c := p)).scomp t hlin).congr_deriv
      (by rw [smul_eq_mul]; ring)

private lemma re_one_sub_half_cpow_gt_quarter {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 4 : ℝ) < ((1 - z / 2) ^ (α : ℂ)).re := by
  set c : ℂ := 1 - z / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hc_sub : ‖c - 1‖ < 1 / 2 := by
    have heq : c - 1 = -(z / 2) := by simp [c]
    rw [heq, norm_neg, norm_div, Complex.norm_ofNat]
    linarith
  have hsec := mem_sector_of_norm_sub_lt (c := 1) (θ := Real.pi / 6)
    one_pos (by positivity) (by linarith [Real.pi_pos]) (by
      simpa [Real.sin_pi_div_six, one_mul] using hc_sub)
  have hc_re : 0 < c.re := hsec.1
  have hc_ne : c ≠ 0 := hsec.2.1
  have hc_arg : |c.arg| < Real.pi / 6 := hsec.2.2
  have hcpow_re : (c ^ (α : ℂ)).re = ‖c‖ ^ α * Real.cos (α * c.arg) := by
    rw [Complex.cpow_def_of_ne_zero hc_ne, Complex.log]
    have hprod : (↑(Real.log ‖c‖) + ↑c.arg * Complex.I) * (α : ℂ) =
        ((α * Real.log ‖c‖ : ℝ) : ℂ) + ((α * c.arg : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hprod, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hc_ne), mul_comm α]
  have h2arg_le : |α * c.arg| ≤ 2 * |c.arg| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
  have h2arg_lt : 2 * |c.arg| < Real.pi / 3 := by linarith
  have hcos_ge : Real.cos (2 * |c.arg|) ≤ Real.cos (α * c.arg) := by
    rw [← Real.cos_abs (α * c.arg)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2arg_le
  have hcos_two : (1 / 2 : ℝ) < Real.cos (2 * |c.arg|) := by
    rw [← Real.cos_pi_div_three]
    have hle : Real.cos (Real.pi / 3) < Real.cos (2 * |c.arg|) := by
      have h0 : 0 ≤ 2 * |c.arg| := by positivity
      have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
      have hd := Real.strictAntiOn_cos ⟨h0, by linarith⟩ ⟨by linarith [Real.pi_pos], hpi⟩
        h2arg_lt
      exact hd
    exact hle
  have hcos_pos : (1 / 2 : ℝ) < Real.cos (α * c.arg) := hcos_two.trans_le hcos_ge
  rw [hcpow_re]
  by_cases hnorm : 1 ≤ ‖c‖
  · have hrp : 1 ≤ ‖c‖ ^ α := Real.one_le_rpow hnorm (by linarith)
    nlinarith
  · push Not at hnorm
    have hrp : ‖c‖ ^ 2 ≤ ‖c‖ ^ α := by
      rw [← Real.rpow_natCast ‖c‖ 2]
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hc_ne) hnorm.le
        (by norm_num; exact hα2)
    have hcos_sq : ‖c‖ ^ 2 * Real.cos (2 * |c.arg|) = c.re ^ 2 - c.im ^ 2 := by
      have hca : Real.cos (2 * |c.arg|) = Real.cos (2 * c.arg) := by
        rcases le_total 0 c.arg with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
      rw [hca, Real.cos_two_mul, Complex.cos_arg hc_ne]
      have hnsq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hc0 : ‖c‖ ≠ 0 := (norm_pos_iff.mpr hc_ne).ne'
      field_simp [hc0]
      linarith [hnsq]
    have hball : (c.re - 1) ^ 2 + c.im ^ 2 < 1 / 4 := by
      have hnsq : ‖c - 1‖ ^ 2 = (c.re - 1) ^ 2 + c.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      rw [← hnsq]
      nlinarith [norm_nonneg (c - 1)]
    have hre_sq : (1 / 4 : ℝ) < c.re ^ 2 - c.im ^ 2 := by
      nlinarith [sq_nonneg (c.re - 1 / 2)]
    calc
      (1 / 4 : ℝ) < c.re ^ 2 - c.im ^ 2 := hre_sq
      _ = ‖c‖ ^ 2 * Real.cos (2 * |c.arg|) := hcos_sq.symm
      _ ≤ ‖c‖ ^ α * Real.cos (2 * |c.arg|) :=
        mul_le_mul_of_nonneg_right hrp (by linarith)
      _ ≤ ‖c‖ ^ α * Real.cos (α * c.arg) :=
        mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg (norm_nonneg c) α)

private lemma norm_integral_sub_midpoint_le {α R : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hR0 : 0 < R) (hR1 : R < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖(∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * ((R : ℂ) * ζ)) ^ (α : ℂ)) -
      (1 - ((R : ℂ) * ζ) / 2) ^ (α : ℂ)‖ ≤ R ^ 2 / 8 := by
  set z : ℂ := (R : ℂ) * ζ
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ, mul_one]
    exact hR1
  have hz_norm : ‖z‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ, mul_one]
  let f : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) * z) ^ (α : ℂ)
  let f' : ℝ → ℂ := fun t ↦ -(α : ℂ) * z * (1 - (t : ℂ) * z) ^ ((α : ℂ) - 1)
  let g : ℝ → ℂ := fun s ↦ f (1 / 2 + s) + f (1 / 2 - s) - 2 * f (1 / 2)
  let g' : ℝ → ℂ := fun s ↦ f' (1 / 2 + s) - f' (1 / 2 - s)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := fun t ht ↦
    (hasDerivAt_one_sub_real_mul_cpow' hz ht (α : ℂ)).continuousAt.continuousWithinAt
  have hfold : (∫ t in (0 : ℝ)..1, f t) - f (1 / 2) = ∫ s in (0 : ℝ)..(1 / 2 : ℝ), g s := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 : ℝ))
      ((hf_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num))
      ((hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num))
    have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t =
        ∫ s in (0 : ℝ)..(1 / 2 : ℝ), f (1 / 2 - s) := by
      have h := intervalIntegral.integral_comp_sub_left f (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
      rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, show (1 / 2 : ℝ) - 0 = 1 / 2 by ring] at h
      exact h.symm
    have hright : ∫ t in (1 / 2 : ℝ)..1, f t =
        ∫ s in (0 : ℝ)..(1 / 2 : ℝ), f (1 / 2 + s) := by
      have h := intervalIntegral.integral_comp_add_left f (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
      rw [add_zero, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring] at h
      exact h.symm
    have hconst : f (1 / 2) = ∫ _s in (0 : ℝ)..(1 / 2 : ℝ), 2 * f (1 / 2) := by
      simp [intervalIntegral.integral_const]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ f (1 / 2 + s)) volume 0 (1 / 2) := by
      refine (hf_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩).intervalIntegrable_of_Icc
        (by norm_num)
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ f (1 / 2 - s)) volume 0 (1 / 2) := by
      refine (hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
        ⟨by dsimp; linarith [hs.2], by dsimp; linarith [hs.1]⟩).intervalIntegrable_of_Icc
        (by norm_num)
    have hint3 : IntervalIntegrable (fun _ : ℝ ↦ 2 * f (1 / 2)) volume 0 (1 / 2) :=
      intervalIntegrable_const
    rw [← hsplit, hleft, hright, hconst]
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
    ring
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hs_plus : 1 / 2 + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_minus : 1 / 2 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have htz1 : ((1 / 2 + s : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_plus.1, hz_norm]
      exact (mul_le_of_le_one_left hR0.le hs_plus.2).trans_lt hR1
    have htz2 : ((1 / 2 - s : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_minus.1, hz_norm]
      exact (mul_le_of_le_one_left hR0.le hs_minus.2).trans_lt hR1
    have hslit1 : 1 - ((1 / 2 + s : ℝ) : ℂ) * z ∈ Complex.slitPlane :=
      Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne htz1)
    have hslit2 : 1 - ((1 / 2 - s : ℝ) : ℂ) * z ∈ Complex.slitPlane :=
      Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne htz2)
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 - ((1 / 2 + u : ℝ) : ℂ) * z) (-z) s := by
      have ha : HasDerivAt (fun u : ℝ ↦ 1 / 2 + u) 1 s :=
        ((hasDerivAt_const s (1 / 2 : ℝ)).add (hasDerivAt_id' s)).congr_deriv (by ring)
      simpa using (ha.ofReal_comp.mul_const z).const_sub (1 : ℂ)
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - ((1 / 2 - u : ℝ) : ℂ) * z) z s := by
      have hb : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u) (-1) s :=
        ((hasDerivAt_const s (1 / 2 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      simpa using (hb.ofReal_comp.mul_const z).const_sub (1 : ℂ)
    have h1' : HasDerivAt (fun u : ℝ ↦ f (1 / 2 + u)) (f' (1 / 2 + s)) s := by
      simpa [Function.comp_def, f] using
        (((hasDerivAt_id' (1 - ((1 / 2 + s : ℝ) : ℂ) * z)).cpow_const hslit1
          (c := (α : ℂ))).scomp s hadd).congr_deriv (by
            rw [smul_eq_mul]; simp only [f']; ring_nf)
    have h2' : HasDerivAt (fun u : ℝ ↦ f (1 / 2 - u)) (-f' (1 / 2 - s)) s := by
      simpa [Function.comp_def, f] using
        (((hasDerivAt_id' (1 - ((1 / 2 - s : ℝ) : ℂ) * z)).cpow_const hslit2
          (c := (α : ℂ))).scomp s hsub).congr_deriv (by
            rw [smul_eq_mul]; simp only [f']; ring_nf)
    exact ((h1'.add h2').sub (hasDerivAt_const s (2 * f (1 / 2)))).congr_deriv
      (by simp [g']; ring)
  have hg'_cont : ContinuousOn g' (Set.Icc 0 (1 / 2)) := fun s hs ↦ by
    have hs_plus : 1 / 2 + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_minus : 1 / 2 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have c1 := (hasDerivAt_one_sub_real_mul_cpow' hz hs_plus ((α : ℂ) - 1)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
    have c2 := (hasDerivAt_one_sub_real_mul_cpow' hz hs_minus ((α : ℂ) - 1)).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt
    exact ((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).continuousWithinAt
  have hibp : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), g s =
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (((1 / 2 - s : ℝ) : ℂ) * g' s) := by
    let u : ℝ → ℂ := fun s ↦ (s - 1 / 2 : ℝ)
    have hu : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt u 1 s := fun s _ ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 s := by
        simpa using (hasDerivAt_id' s).sub_const (1 / 2 : ℝ)
      simpa [u] using h.ofReal_comp
    have hg_uIcc : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt g (g' s) s := fun s hs ↦
      hg_deriv s (by rwa [Set.uIcc_of_le (by norm_num)] at hs)
    have hint_g' : IntervalIntegrable g' volume 0 (1 / 2) :=
      hg'_cont.intervalIntegrable_of_Icc (by norm_num)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg_uIcc
      intervalIntegrable_const hint_g'
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hu_end : u (1 / 2) = 0 := by simp [u]
    have hu_zero : u 0 = -(1 / 2 : ℂ) := by simp [u]
    rw [hu_end, hu_zero, hg0] at h
    simp only [zero_mul, mul_zero, sub_zero, one_mul] at h
    have heq : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), u s * g' s) =
        -∫ s in (0 : ℝ)..(1 / 2 : ℝ), ((1 / 2 - s : ℝ) : ℂ) * g' s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [u]
      push_cast; ring
    rw [h] at heq
    linear_combination -heq
  have hnorm_g' : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
      ‖g' s‖ ≤ α * (α - 1) * R ^ 2 * (2 * s) * (1 / 2 - s) ^ (α - 2) := by
    intro s hs
    have h12s : 0 < 1 / 2 - s := sub_pos.mpr hs.2
    let φ : ℝ → ℂ := fun w ↦ (1 - (w : ℂ) * z) ^ ((α : ℂ) - 1)
    let φ' : ℝ → ℂ := fun w ↦ -((α : ℂ) - 1) * z * (1 - (w : ℂ) * z) ^ ((α : ℂ) - 2)
    have hφ : ∀ w ∈ Set.Icc (1 / 2 - s) (1 / 2 + s), HasDerivAt φ (φ' w) w := fun w hw ↦ by
      have hw01 : w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by linarith [hs.2]) hw.1, le_trans hw.2 (by linarith [hs.2])⟩
      simpa [φ, φ', show (α : ℂ) - 1 - 1 = (α : ℂ) - 2 by ring] using
        hasDerivAt_one_sub_real_mul_cpow' hz hw01 ((α : ℂ) - 1)
    have hφ'_cont : ContinuousOn φ' (Set.Icc (1 / 2 - s) (1 / 2 + s)) := fun w hw ↦ by
      have hw01 : w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by linarith [hs.2]) hw.1, le_trans hw.2 (by linarith [hs.2])⟩
      exact (continuousAt_const.mul
        (hasDerivAt_one_sub_real_mul_cpow' hz hw01 ((α : ℂ) - 2)).continuousAt).continuousWithinAt
    have hftc : φ (1 / 2 + s) - φ (1 / 2 - s) =
        ∫ w in (1 / 2 - s)..(1 / 2 + s), φ' w :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hs.1])
        (fun w hw ↦ (hφ w hw).continuousAt.continuousWithinAt)
        (fun w hw ↦ hφ w (Ioo_subset_Icc_self hw))
        (hφ'_cont.intervalIntegrable_of_Icc (by linarith [hs.1]))).symm
    have hg'_eq : g' s = -(α : ℂ) * z * (φ (1 / 2 + s) - φ (1 / 2 - s)) := by
      simp only [g', f', φ]; ring
    have hbd_w : ∀ w ∈ Set.Icc (1 / 2 - s) (1 / 2 + s),
        ‖φ' w‖ ≤ (α - 1) * R * (1 / 2 - s) ^ (α - 2) := fun w hw ↦ by
      have hw_le1 : w ≤ 1 / 2 + s := hw.2
      have hw0 : 0 ≤ w := by linarith [hw.1, hs.2]
      have hnorm_ge : 1 / 2 - s ≤ ‖1 - (w : ℂ) * z‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (w : ℂ) * z‖ + ‖(w : ℂ) * z‖ := by
          simpa using norm_add_le (1 - (w : ℂ) * z) ((w : ℂ) * z)
        have hnwz : ‖(w : ℂ) * z‖ ≤ 1 / 2 + s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0, hz_norm]
          exact (mul_le_of_le_one_right hw0 hR1.le).trans hw_le1
        simp only [norm_one] at htri
        linarith
      have h1wz_ne : 1 - (w : ℂ) * z ≠ 0 :=
        norm_pos_iff.mp (h12s.trans_le hnorm_ge)
      have hpow_le : ‖(1 - (w : ℂ) * z) ^ ((α : ℂ) - 2)‖ ≤ (1 / 2 - s) ^ (α - 2) := by
        have hexp : ((α : ℂ) - 2) = ((α - 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hexp, Complex.norm_cpow_of_ne_zero h1wz_ne, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, Real.exp_zero, div_one]
        exact Real.rpow_le_rpow_of_nonpos h12s hnorm_ge (by linarith)
      simp only [φ', norm_mul, norm_neg]
      have hαc : ‖(α : ℂ) - 1‖ = α - 1 := by
        rw [show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [hαc, hz_norm]
      exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by linarith) hR0.le)
    have hint_norm : ‖∫ w in (1 / 2 - s)..(1 / 2 + s), φ' w‖ ≤
        ((α - 1) * R * (1 / 2 - s) ^ (α - 2)) * ((1 / 2 + s) - (1 / 2 - s)) := by
      have hle_ab : (1 / 2 - s) ≤ (1 / 2 + s) := by linarith [hs.1]
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 1 / 2 - s) (b := 1 / 2 + s) (C := (α - 1) * R * (1 / 2 - s) ^ (α - 2))
        fun w hw ↦ hbd_w w (by
          have hsub := Set.uIoc_subset_uIcc hw
          rwa [Set.uIcc_of_le hle_ab] at hsub)
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_ab)] at hres
    rw [hg'_eq, hftc, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ α), hz_norm]
    calc
      α * R * ‖∫ w in (1 / 2 - s)..(1 / 2 + s), φ' w‖ ≤
          α * R * (((α - 1) * R * (1 / 2 - s) ^ (α - 2)) *
            ((1 / 2 + s) - (1 / 2 - s))) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = α * (α - 1) * R ^ 2 * (2 * s) * (1 / 2 - s) ^ (α - 2) := by ring
  let M : ℝ → ℝ := fun s ↦ α * (α - 1) * R ^ 2 * (2 * s) * (1 / 2 - s) ^ (α - 1)
  have hbound_integrand : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
      ‖((1 / 2 - s : ℝ) : ℂ) * g' s‖ ≤ M s := fun s hs ↦ by
    have h12s : 0 < 1 / 2 - s := sub_pos.mpr hs.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h12s.le]
    have h1 := mul_le_mul_of_nonneg_left (hnorm_g' s hs) h12s.le
    have hrp : (1 / 2 - s) * (1 / 2 - s) ^ (α - 2) = (1 / 2 - s) ^ (α - 1) := by
      calc
        (1 / 2 - s) * (1 / 2 - s) ^ (α - 2) =
            (1 / 2 - s) ^ (1 : ℝ) * (1 / 2 - s) ^ (α - 2) := by rw [Real.rpow_one]
        _ = (1 / 2 - s) ^ (1 + (α - 2)) := (Real.rpow_add h12s 1 (α - 2)).symm
        _ = (1 / 2 - s) ^ (α - 1) := by ring_nf
    calc
      (1 / 2 - s) * ‖g' s‖ ≤ (1 / 2 - s) * (α * (α - 1) * R ^ 2 * (2 * s) *
          (1 / 2 - s) ^ (α - 2)) := h1
      _ = α * (α - 1) * R ^ 2 * (2 * s) * ((1 / 2 - s) * (1 / 2 - s) ^ (α - 2)) := by ring
      _ = M s := by rw [hrp]
  have hM_cont : Continuous M :=
    (continuous_const.mul (continuous_const.mul continuous_id)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))
  have hM_int_eq : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), M s =
      ((α - 1) / (α + 1)) * (1 / 2 : ℝ) ^ α * R ^ 2 := by
    let G : ℝ → ℝ := fun s ↦
      -(α * (α - 1) * R ^ 2) * ((1 / 2 - s) ^ α / α - 2 * (1 / 2 - s) ^ (α + 1) / (α + 1))
    have hG_cont : ContinuousOn G (Set.Icc 0 (1 / 2)) := by
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact ((continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (by linarith)).div_const α
      · exact (((continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (by linarith)).const_mul 2).div_const (α + 1)
    have hG_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt G (M s) s := fun s hs ↦ by
      have hpos : 0 < 1 / 2 - s := sub_pos.mpr hs.2
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) s :=
        ((hasDerivAt_const s (1 / 2 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hd1 := (hlin.rpow_const (Or.inl hpos.ne') (p := α)).div_const α
      have hd2 :=
        ((hlin.rpow_const (Or.inl hpos.ne') (p := α + 1)).const_mul 2).div_const (α + 1)
      refine ((hd1.sub hd2).const_mul (-(α * (α - 1) * R ^ 2))).congr_deriv ?_
      have hpow_add : (1 / 2 - s) ^ α = (1 / 2 - s) ^ (α - 1) * (1 / 2 - s) := by
        calc
          (1 / 2 - s) ^ α = (1 / 2 - s) ^ ((α - 1) + 1) := by ring_nf
          _ = (1 / 2 - s) ^ (α - 1) * (1 / 2 - s) ^ (1 : ℝ) := Real.rpow_add hpos (α - 1) 1
          _ = (1 / 2 - s) ^ (α - 1) * (1 / 2 - s) := by rw [Real.rpow_one]
      have hpow_add1 : (1 / 2 - s) ^ (α + 1 - 1) = (1 / 2 - s) ^ α := by
        congr 1; ring
      rw [hpow_add1, hpow_add]
      have hα0 : α ≠ 0 := by linarith
      have hα1' : α + 1 ≠ 0 := by linarith
      dsimp only [M]
      field_simp [hα0, hα1']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hG_cont hG_deriv (hM_cont.intervalIntegrable 0 (1 / 2))
    rw [hftc]
    have h01 : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
    have h00 : (1 / 2 : ℝ) - 0 = 1 / 2 := by ring
    have hz1 : (0 : ℝ) ^ α = 0 := Real.zero_rpow (by linarith)
    have hz2 : (0 : ℝ) ^ (α + 1) = 0 := Real.zero_rpow (by linarith)
    have hpow_succ : (1 / 2 : ℝ) ^ (α + 1) = (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    simp only [G, h01, h00, hz1, hz2, zero_div, mul_zero, sub_self]
    rw [hpow_succ]
    have hα0 : α ≠ 0 := by linarith
    have hα1' : α + 1 ≠ 0 := by linarith
    field_simp [hα0, hα1']
    ring
  have hint_integrand : IntervalIntegrable (fun s : ℝ ↦ ‖((1 / 2 - s : ℝ) : ℂ) * g' s‖)
      volume 0 (1 / 2) := by
    have hc : ContinuousOn (fun s : ℝ ↦ ‖((1 / 2 - s : ℝ) : ℂ) * g' s‖) (Set.Icc 0 (1 / 2)) :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).continuousOn.mul hg'_cont).norm
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  have hbound_Icc : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      ‖((1 / 2 - s : ℝ) : ℂ) * g' s‖ ≤ M s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [M, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
    · exact hbound_integrand s ⟨hs.1, hlt⟩
  have hconst_le : ((α - 1) / (α + 1)) * (1 / 2 : ℝ) ^ α ≤ 1 / 8 := by
    by_cases hmid : α ≤ 3 / 2
    · have hfrac : (α - 1) / (α + 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hrp : (1 / 2 : ℝ) ^ α ≤ 1 / 2 := by
        calc
          (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1.le
          _ = 1 / 2 := Real.rpow_one _
      calc
        ((α - 1) / (α + 1)) * (1 / 2 : ℝ) ^ α ≤ (1 / 4) * (1 / 2) :=
          mul_le_mul hfrac hrp (by positivity) (by norm_num)
        _ = 1 / 8 := by norm_num
    · push Not at hmid
      have hfrac : (α - 1) / (α + 1) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hrp1 : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hmid.le
      have hrp2 : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / 8 := by
        have hsq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      calc
        ((α - 1) / (α + 1)) * (1 / 2 : ℝ) ^ α ≤ (1 / 3) * (3 / 8) :=
          mul_le_mul hfrac (hrp1.trans hrp2) (by positivity) (by norm_num)
        _ = 1 / 8 := by norm_num
  have hnorm_fold : ‖(∫ t in (0 : ℝ)..1, f t) - f (1 / 2)‖ ≤
      ((α - 1) / (α + 1)) * (1 / 2 : ℝ) ^ α * R ^ 2 := by
    rw [hfold, hibp, ← hM_int_eq]
    exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) hint_integrand
        (hM_cont.intervalIntegrable 0 (1 / 2)) hbound_Icc)
  have hf12 : f (1 / 2) = (1 - z / 2) ^ (α : ℂ) := by
    simp only [f]
    congr 2
    push_cast
    ring
  have hres := hnorm_fold.trans (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg R))
  rw [hf12] at hres
  exact hres.trans_eq (by ring)

lemma integral_one_sub_mul_cpow_mem_image_gt_one {α R : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hR0 : 0 < R) (hR1 : R < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * ((R : ℂ) * ζ)) ^ (α : ℂ)) ∈
      (fun w : ℂ ↦ (1 - (R : ℂ) * w) ^ (α : ℂ)) '' Metric.ball 0 1 := by
  set z : ℂ := (R : ℂ) * ζ
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ, mul_one]
    exact hR1
  have hz_norm : ‖z‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hζ, mul_one]
  set q : ℂ := ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z) ^ (α : ℂ)
  set A : ℂ := (1 - z / 2) ^ (α : ℂ)
  have hA_re : (1 / 4 : ℝ) < A.re := re_one_sub_half_cpow_gt_quarter hα1.le hα2 hz
  have hqA : ‖q - A‖ ≤ R ^ 2 / 8 := norm_integral_sub_midpoint_le hα1 hα2 hR0 hR1 hζ
  let γ : ℝ → ℂ := fun t ↦ A + (t : ℂ) * (q - A)
  have hγ_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 8 : ℝ) < (γ t).re := fun t ht ↦ by
    have hdiff : ‖γ t - A‖ < 1 / 8 := by
      have heq : γ t - A = (t : ℂ) * (q - A) := by simp [γ]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * ‖q - A‖ ≤ 1 * (R ^ 2 / 8) := mul_le_mul ht.2 hqA (norm_nonneg _) zero_le_one
      have hRsq : R ^ 2 < 1 := by nlinarith
      linarith
    have hre_le : A.re - (γ t).re ≤ ‖γ t - A‖ := by
      rw [← norm_sub_rev A (γ t)]
      simpa [Complex.sub_re] using Complex.re_le_norm (A - γ t)
    linarith
  have hγ_norm_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 8 : ℝ) < ‖γ t‖ := fun t ht ↦
    (hγ_re t ht).trans_le (Complex.re_le_norm (γ t))
  let p : ℝ := 1 / α
  have hp0 : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := (div_le_one (by linarith : 0 < α)).mpr hα1.le
  have hp_ge_half : (1 / 2 : ℝ) ≤ p := by
    dsimp [p]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (γ s) ^ (p : ℂ))
        ((p : ℂ) * (q - A) * (γ t) ^ ((p : ℂ) - 1)) t := fun t ht ↦ by
    have hlin : HasDerivAt γ (q - A) t := by
      simpa [γ] using ((hasDerivAt_id' t).ofReal_comp.mul_const (q - A)).const_add A
    have hslit : γ t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans (by norm_num) (hγ_re t ht)))
    exact (((hasDerivAt_id (γ t)).cpow_const hslit (c := (p : ℂ))).comp t hlin).congr_deriv
      (by simp only [id_eq]; ring)
  have hcont_deriv : ContinuousOn (fun t : ℝ ↦ (p : ℂ) * (q - A) * (γ t) ^ ((p : ℂ) - 1))
      (Set.Icc 0 1) := fun t ht ↦ by
    have hslit : γ t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_trans (by norm_num) (hγ_re t ht)))
    have hlin : HasDerivAt γ (q - A) t := by
      simpa [γ] using ((hasDerivAt_id' t).ofReal_comp.mul_const (q - A)).const_add A
    have hc := (((hasDerivAt_id (γ t)).cpow_const hslit
      (c := (p : ℂ) - 1)).comp t hlin).continuousAt
    exact (continuousAt_const.mul hc).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hγ_deriv t (Ioo_subset_Icc_self ht))
    (hcont_deriv.intervalIntegrable_of_Icc zero_le_one)
  have hnorm_deriv : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(p : ℂ) * (q - A) * (γ t) ^ ((p : ℂ) - 1)‖ ≤ 3 * R ^ 2 / 8 := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    have hγ_ne : γ t ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) (hγ_norm_ge t ht_icc))
    have hexp : ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hpow_le : ‖(γ t) ^ ((p : ℂ) - 1)‖ ≤ 3 := by
      rw [hexp, Complex.norm_cpow_of_ne_zero hγ_ne, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, Real.exp_zero, div_one]
      have h1 : ‖γ t‖ ^ (p - 1) ≤ (1 / 8 : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (hγ_norm_ge t ht_icc).le (by linarith)
      have h2 : (1 / 8 : ℝ) ^ (p - 1) ≤ (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h3 : (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 := by
        have hsq : ((1 / 8 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((1 / 8 : ℝ) ^ (-(1 / 2 : ℝ))) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      exact h1.trans (h2.trans h3)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
    calc
      p * ‖q - A‖ * ‖(γ t) ^ ((p : ℂ) - 1)‖ ≤ 1 * (R ^ 2 / 8) * 3 := by
        refine mul_le_mul (mul_le_mul hp_le1 hqA (norm_nonneg _) zero_le_one) hpow_le
          (norm_nonneg _) (by positivity)
      _ = 3 * R ^ 2 / 8 := by ring
  have hγ1 : γ 1 = q := by simp [γ]
  have hγ0 : γ 0 = A := by simp [γ]
  have hdiff_norm : ‖q ^ (p : ℂ) - A ^ (p : ℂ)‖ ≤ 3 * R ^ 2 / 8 := by
    rw [← hγ1, ← hγ0, ← hftc]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_deriv
  set c : ℂ := 1 - z / 2
  have hc_sub : ‖c - 1‖ < 1 / 2 := by
    have heq : c - 1 = -(z / 2) := by simp [c]
    rw [heq, norm_neg, norm_div, Complex.norm_ofNat, hz_norm]
    linarith
  have hc_sec := mem_sector_of_norm_sub_lt (c := 1) (θ := Real.pi / 6)
    one_pos (by positivity) (by linarith [Real.pi_pos]) (by
      simpa [Real.sin_pi_div_six, one_mul] using hc_sub)
  have hAp : A ^ (p : ℂ) = c := by
    change (c ^ (α : ℂ)) ^ (p : ℂ) = c
    have him : (Complex.log c * (α : ℂ)).im = α * c.arg := by
      simp [Complex.mul_im, Complex.log_im, mul_comm]
    have hbd : |α * c.arg| < Real.pi := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc
        α * |c.arg| ≤ 2 * (Real.pi / 6) :=
          mul_le_mul hα2 hc_sec.2.2.le (abs_nonneg _) (by norm_num)
        _ = Real.pi / 3 := by ring
        _ < Real.pi := by linarith [Real.pi_pos]
    have hbounds := abs_lt.mp (him ▸ hbd)
    rw [← Complex.cpow_mul (p : ℂ) hbounds.1 hbounds.2.le]
    have hexp : (α : ℂ) * (p : ℂ) = 1 := by
      simp only [p]; push_cast; field_simp [show α ≠ 0 by linarith]
    rw [hexp, Complex.cpow_one]
  set u : ℂ := q ^ (p : ℂ)
  let w : ℂ := (1 - u) / (R : ℂ)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    have h1u : ‖1 - u‖ < R := by
      have heq : 1 - u = z / 2 - (u - c) := by simp [c]; ring
      calc
        ‖1 - u‖ = ‖z / 2 - (u - c)‖ := by rw [heq]
        _ ≤ ‖z / 2‖ + ‖u - c‖ := norm_sub_le _ _
        _ ≤ R / 2 + 3 * R ^ 2 / 8 := by
          rw [norm_div, Complex.norm_ofNat, hz_norm, ← hAp]
          linarith
        _ < R := by nlinarith
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact (div_lt_one hR0).mpr h1u
  refine ⟨w, hw_ball, ?_⟩
  have h1Rw : 1 - (R : ℂ) * w = u := by
    simp only [w]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR0.ne')]
    ring
  dsimp only
  rw [h1Rw]
  have hq_re : (1 / 8 : ℝ) < q.re := by simpa [γ] using hγ_re 1 ⟨zero_le_one, le_rfl⟩
  have hq_arg : |q.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_trans (by norm_num) hq_re))
  have him : (Complex.log q * (p : ℂ)).im = p * q.arg := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  have hbd : |p * q.arg| < Real.pi := by
    rw [abs_mul, abs_of_nonneg hp0.le]
    calc
      p * |q.arg| ≤ 1 * (Real.pi / 2) :=
        mul_le_mul hp_le1 hq_arg.le (abs_nonneg _) zero_le_one
      _ = Real.pi / 2 := one_mul _
      _ < Real.pi := half_lt_self Real.pi_pos
  have hbounds := abs_lt.mp (him ▸ hbd)
  rw [show u ^ (α : ℂ) = (q ^ (p : ℂ)) ^ (α : ℂ) from rfl,
    ← Complex.cpow_mul (α : ℂ) hbounds.1 hbounds.2.le]
  have hexp : (p : ℂ) * (α : ℂ) = 1 := by
    simp only [p]; push_cast; field_simp [show α ≠ 0 by linarith]
  rw [hexp, Complex.cpow_one]

end MidpointImage

end Papers.arxiv_2406_13328
