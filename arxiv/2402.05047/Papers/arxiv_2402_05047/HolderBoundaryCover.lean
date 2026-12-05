module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import Papers.arxiv_2402_05047.ShiftDistanceBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Normalized Finite Hölder Boundary Covers and Iterated-Logarithmic Comparability

This module extracts normalized finite Hölder boundary covers for bounded pseudoconvex domains with
Hölder boundary (`exists_finite_holderBoundary_cover`) and proves the iterated-logarithmic distance
comparability estimates (`log_neg_log_holderGraphDomain_sub_bounds`) from
Section 2 (`\label{eq:2.1}`–`\label{eq:2.5}`) of Tianlong Yu,
*On the log-hyperconvexity index of pseudoconvex Hölder domains* in $\mathbb{C}^n$
(`arXiv:2402.05047`).

## Main declarations

* `Papers.arxiv_2402_05047.log_neg_log_holderGraphDomain_sub_bounds`: iterated-logarithmic
  comparison between shifted local graph boundary distances $d_t(\Phi z)$ and the global boundary
  distance $d_\Omega(z)$.
* `Papers.arxiv_2402_05047.exists_finite_holderBoundary_cover`: finite 1-Lipschitz-normalized
  local Hölder chart cover $U''_j \Subset U'_j \Subset U_j$ of $\partial \Omega$ and an open
  boundary collar, with smooth $C^2_c$ cutoffs $\chi_j$, shifted pseudoconvex graph domains,
  uniform shift bounds, and uniform iterated-logarithmic comparability.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 78–97, 185–196 (`\label{eq:2.1}`–`\label{eq:2.5}`):
    `log_neg_log_holderGraphDomain_sub_bounds`,
    `exists_finite_holderBoundary_cover`.

## Formalization Notes

None.
-/

public section

open Complex Filter InnerProductSpace Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2402_05047

section NormalizedBoundaryCover

private lemma log_neg_log_bounds_of_dist_bounds {γ c d t dt : ℝ}
    (hγ : 1 < γ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (ht0 : 0 < t)
    (hlow : c * d + t ^ γ ≤ dt) (hhigh : dt ≤ d + t)
    (hsum1 : d + t < min (c / 2 ^ γ) (Real.exp (-1)))
    (hsum2 : d + t ^ γ < min c (Real.exp (-1))) :
    (0 < dt ∧ dt < Real.exp (-1)) ∧
      0 ≤ Real.log (-Real.log dt) - Real.log (-Real.log (d + t)) ∧
      Real.log (-Real.log dt) - Real.log (-Real.log (d + t)) ≤ Real.log (γ + 1) ∧
      Real.log (-Real.log dt) ≤ Real.log (-Real.log (d + t ^ γ)) + Real.log 2 := by
  have htγ_pos : 0 < t ^ γ := Real.rpow_pos_of_pos ht0 γ
  have hdt_pos : 0 < dt := (by positivity : 0 < c * d + t ^ γ).trans_le hlow
  have hsum1_exp : d + t < Real.exp (-1) := hsum1.trans_le (min_le_right _ _)
  have hsum1_c : d + t < c / 2 ^ γ := hsum1.trans_le (min_le_left _ _)
  have hsum2_exp : d + t ^ γ < Real.exp (-1) := hsum2.trans_le (min_le_right _ _)
  have hsum2_c : d + t ^ γ < c := hsum2.trans_le (min_le_left _ _)
  have hdt_exp : dt < Real.exp (-1) := hhigh.trans_lt hsum1_exp
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd_lt1 : d < 1 := (by linarith : d ≤ d + t).trans_lt (hsum1_exp.trans hexp_lt1)
  have h_nlog_sum1_gt1 : 1 < -Real.log (d + t) := by
    have := Real.log_lt_log (by linarith) hsum1_exp
    rw [Real.log_exp] at this
    linarith
  have h_nlog_dt_ge : -Real.log (d + t) ≤ -Real.log dt :=
    neg_le_neg (Real.log_le_log hdt_pos hhigh)
  have h_left : 0 ≤ Real.log (-Real.log dt) - Real.log (-Real.log (d + t)) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) h_nlog_dt_ge)
  have hdt_ge_cu : c * (d + t ^ γ) ≤ dt := by
    have : c * (d + t ^ γ) ≤ c * d + t ^ γ := by nlinarith [htγ_pos]
    exact this.trans hlow
  have h_nlog_sum2_gt1 : 1 < -Real.log (d + t ^ γ) := by
    have := Real.log_lt_log (by positivity) hsum2_exp
    rw [Real.log_exp] at this
    linarith
  have h_tγ_bound : Real.log (-Real.log dt) ≤ Real.log (-Real.log (d + t ^ γ)) + Real.log 2 := by
    have hcu_pos : 0 < c * (d + t ^ γ) := by positivity
    have h1 : -Real.log dt ≤ -Real.log (c * (d + t ^ γ)) :=
      neg_le_neg (Real.log_le_log hcu_pos hdt_ge_cu)
    have h2 : -Real.log (c * (d + t ^ γ)) = -Real.log c + -Real.log (d + t ^ γ) := by
      rw [Real.log_mul hc0.ne' (by positivity)]; ring
    have h3 : -Real.log c ≤ -Real.log (d + t ^ γ) :=
      neg_le_neg (Real.log_le_log (by positivity) hsum2_c.le)
    have h4 : -Real.log dt ≤ 2 * (-Real.log (d + t ^ γ)) := by linarith
    calc Real.log (-Real.log dt)
        ≤ Real.log (2 * (-Real.log (d + t ^ γ))) :=
          Real.log_le_log (by linarith) h4
      _ = Real.log (-Real.log (d + t ^ γ)) + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (by linarith), add_comm]
  have h_half_rpow : ((d + t) / 2) ^ γ ≤ d + t ^ γ := by
    have hmax : (d + t) / 2 ≤ max d t := by
      rcases le_total d t with h | h <;> simp [h] <;> linarith
    have hrpow_max : ((d + t) / 2) ^ γ ≤ (max d t) ^ γ :=
      Real.rpow_le_rpow (by positivity) hmax (by linarith)
    rcases le_total d t with h | h
    · rw [max_eq_right h] at hrpow_max
      exact hrpow_max.trans (by linarith)
    · rw [max_eq_left h] at hrpow_max
      rcases hd0.eq_or_lt with rfl | hd_pos
      · simp [Real.zero_rpow (by linarith : γ ≠ 0)] at hrpow_max
        linarith [htγ_pos]
      · have hdγ_le : d ^ γ ≤ d := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt1.le hγ.le
        exact hrpow_max.trans (by linarith [htγ_pos])
  have h_right : Real.log (-Real.log dt) - Real.log (-Real.log (d + t)) ≤ Real.log (γ + 1) := by
    have h2γ_pos : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos two_pos γ
    have hc2_pos : 0 < c / 2 ^ γ := div_pos hc0 h2γ_pos
    have hlow_s : c / 2 ^ γ * (d + t) ^ γ ≤ dt := by
      have hdiv_rpow : ((d + t) / 2) ^ γ = (d + t) ^ γ / 2 ^ γ :=
        Real.div_rpow (by positivity) two_pos.le γ
      have h1 : c * ((d + t) ^ γ / 2 ^ γ) ≤ c * (d + t ^ γ) := by
        rw [← hdiv_rpow]
        exact mul_le_mul_of_nonneg_left h_half_rpow hc0.le
      have h2 : c / 2 ^ γ * (d + t) ^ γ = c * ((d + t) ^ γ / 2 ^ γ) := by ring
      exact (h2.trans_le h1).trans hdt_ge_cu
    have hsγ_pos : 0 < (d + t) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
    have h1 : -Real.log dt ≤ -Real.log (c / 2 ^ γ * (d + t) ^ γ) :=
      neg_le_neg (Real.log_le_log (mul_pos hc2_pos hsγ_pos) hlow_s)
    have h2 : -Real.log (c / 2 ^ γ * (d + t) ^ γ) =
        -Real.log (c / 2 ^ γ) + γ * (-Real.log (d + t)) := by
      rw [Real.log_mul hc2_pos.ne' hsγ_pos.ne', Real.log_rpow (by linarith)]
      ring
    have h3 : -Real.log (c / 2 ^ γ) ≤ -Real.log (d + t) :=
      neg_le_neg (Real.log_le_log (by linarith) hsum1_c.le)
    have h4 : -Real.log dt ≤ (γ + 1) * (-Real.log (d + t)) := by linarith
    have hlog_le : Real.log (-Real.log dt) ≤
        Real.log (-Real.log (d + t)) + Real.log (γ + 1) := by
      calc Real.log (-Real.log dt)
          ≤ Real.log ((γ + 1) * (-Real.log (d + t))) :=
            Real.log_le_log (by linarith) h4
        _ = Real.log (-Real.log (d + t)) + Real.log (γ + 1) := by
            rw [Real.log_mul (by linarith) (by linarith), add_comm]
    linarith
  exact ⟨⟨hdt_pos, hdt_exp⟩, h_left, h_right, h_tγ_bound⟩

/-- **Iterated-logarithmic local-to-global distance comparison.** Suppose a
local chart $\Phi$ maps $z \in \Omega$ to $\Phi(z) \in \Omega_0 \cap B(0, 2 r)$ with bi-Lipschitz
boundary-distance bounds $c \, d_\Omega(z) \le d_0(\Phi z) \le d_\Omega(z)$ ($0 < c \le 1$) and
shifted graph-distance bounds $d_0(\Phi z) + t^\gamma \le d_t(\Phi z) \le d_0(\Phi z) + t$
($\gamma > 1$). When $d_\Omega(z) + t$ and $d_\Omega(z) + t^\gamma$ are sufficiently small,
$0 \le \log(-\log d_t(\Phi z)) - \log(-\log(d_\Omega(z) + t)) \le \log(\gamma + 1)$ and
$\log(-\log d_t(\Phi z)) \le \log(-\log(d_\Omega(z) + t^\gamma)) + \log 2$. -/
theorem log_neg_log_holderGraphDomain_sub_bounds {n : ℕ} {hn : 1 ≤ n} {r γ c t : ℝ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hγ : 1 < γ) (hc0 : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 < t)
    (hc_low : c * Metric.infDist z (frontier Ω) ≤
      Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)))
    (hc_high : Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤
      Metric.infDist z (frontier Ω))
    (hshift_low : Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) + t ^ γ ≤
      Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))
    (hshift_high : Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)) ≤
      Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) + t)
    (hsum1 : Metric.infDist z (frontier Ω) + t < min (c / 2 ^ γ) (Real.exp (-1)))
    (hsum2 : Metric.infDist z (frontier Ω) + t ^ γ < min c (Real.exp (-1))) :
    (0 < Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)) ∧
      Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)) < Real.exp (-1)) ∧
    0 ≤ Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) -
      Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ∧
    Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) -
      Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤ Real.log (γ + 1) ∧
    Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) ≤
      Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) + Real.log 2 :=
  log_neg_log_bounds_of_dist_bounds hγ hc0 hc1 Metric.infDist_nonneg ht0
    (by linarith) (by linarith) hsum1 hsum2

private lemma image_mem_frontier_of_homeo {n : ℕ}
    {U V A : Set (EuclideanSpace ℂ (Fin n))}
    {Φ Ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A)
    (hΦ_cont : ContinuousOn Φ U) (hΨ_cont : ContinuousOn Ψ V)
    (hUV : MapsTo Φ U V) (hleft : LeftInvOn Ψ Φ U) (hright : RightInvOn Ψ Φ V)
    {q : EuclideanSpace ℂ (Fin n)} (hqU : q ∈ U) (hq_fr : q ∈ frontier A) :
    Φ q ∈ frontier (Φ '' (U ∩ A)) := by
  have himg_open : IsOpen (Φ '' (U ∩ A)) := by
    have heq : Φ '' (U ∩ A) = V ∩ Ψ ⁻¹' (U ∩ A) := by
      ext w
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxU, hxA⟩, rfl⟩
        exact ⟨hUV hxU, by simpa only [hleft hxU] using hxU, by simpa only [hleft hxU] using hxA⟩
      · rintro ⟨hwV, hΨU, hΨA⟩
        exact ⟨Ψ w, ⟨hΨU, hΨA⟩, hright hwV⟩
    rw [heq]
    exact hΨ_cont.isOpen_inter_preimage hV (hU.inter hA)
  rw [himg_open.frontier_eq]
  rw [hA.frontier_eq] at hq_fr
  refine ⟨mem_closure_iff_nhds.mpr fun N hN ↦ ?_, ?_⟩
  · have hpre : U ∩ Φ ⁻¹' N ∈ 𝓝 q :=
      Filter.inter_mem (hU.mem_nhds hqU)
        ((hΦ_cont.continuousAt (hU.mem_nhds hqU)).preimage_mem_nhds hN)
    obtain ⟨x, ⟨hxU, hxN⟩, hxA⟩ := mem_closure_iff_nhds.mp hq_fr.1 (U ∩ Φ ⁻¹' N) hpre
    exact ⟨Φ x, hxN, ⟨x, ⟨hxU, hxA⟩, rfl⟩⟩
  · rintro ⟨x, ⟨hxU, hxA⟩, hΦeq⟩
    have hqx : q = x := by
      calc q = Ψ (Φ q) := (hleft hqU).symm
        _ = Ψ (Φ x) := by rw [hΦeq]
        _ = x := hleft hxU
    exact hq_fr.2 (hqx ▸ hxA)

private lemma normalized_chart_dist_bounds {n : ℕ} {hn : 1 ≤ n}
    {Ω U U' : Set (EuclideanSpace ℂ (Fin n))} (hΩ_open : IsOpen Ω) (hU_open : IsOpen U)
    {Φ Φ₀ Ψ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {p : EuclideanSpace ℂ (Fin n)} (hp : p ∈ frontier Ω)
    {r r₀ r₁ s ρ δ δ_th LΨ : ℝ} {MΦ MΨ : ℝ≥0}
    (hs_pos : 0 < s) (hs_eq : s = (MΦ : ℝ)⁻¹) (hMΦ_pos : 0 < (MΦ : ℝ))
    (hr_pos : 0 < r) (hr_eq : r = s * r₁) (hr₁_le_r₀ : 20 * r₁ ≤ 5 * r₀)
    (hLΨ_eq : LΨ = (MΨ : ℝ) * s⁻¹) (hLΨ_pos : 0 < LΨ)
    (hδ_th_pos : 0 < δ_th) (hδ_eq : δ = δ_th / 2)
    (hU'_sub_U : U' ⊆ U) (hΦ_apply : ∀ z, Φ z = (s : ℂ) • Φ₀ z)
    (hΦ₀_lip : LipschitzOnWith MΦ Φ₀ (Metric.closedBall p ρ))
    (hΨ₀_lip : LipschitzOnWith MΨ Ψ₀ (Metric.closedBall 0 (5 * r₀)))
    (hΦ_cont_U : ContinuousOn Φ U) (hΨ_cont_10 : ContinuousOn Ψ (Metric.ball 0 (10 * r)))
    (hU_left : LeftInvOn Ψ Φ U) (hU_right : RightInvOn Ψ Φ (Metric.ball 0 (10 * r)))
    (hΦ_maps : MapsTo Φ U (Metric.ball 0 (10 * r)))
    (hΨ_apply : ∀ w, Ψ w = Ψ₀ ((s⁻¹ : ℂ) • w))
    (hΨ_maps_U : MapsTo Ψ (Metric.ball 0 (10 * r)) U)
    (hcl_U'_ball : closure U' ⊆ Metric.ball p (ρ / 2)) (hρ_pos : 0 < ρ)
    (hδ_th_sub : Metric.thickening δ_th (closure U') ⊆ U ∩ Metric.ball p ρ)
    {β K : ℝ≥0} {g : EuclideanSpace ℂ (Fin n) → ℝ} (hβ0 : 0 < β)
    (hg_hold : HolderOnWith K β g (holderBaseBall hn (10 * r))) (hg0 : g 0 = 0)
    (hEq_U : Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0)
    (hΦ_U'_img : Φ '' U' = Metric.ball 0 (2 * r))
    {z : EuclideanSpace ℂ (Fin n)} (hzU' : z ∈ U') (_hzΩ : z ∈ Ω)
    (hd_lt : Metric.infDist z (frontier Ω) < δ) :
    LΨ⁻¹ * Metric.infDist z (frontier Ω) ≤
      Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ∧
    Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤
      Metric.infDist z (frontier Ω) := by
  have hz_cb_p : z ∈ Metric.closedBall p ρ :=
    closedBall_subset_closedBall (half_le_self hρ_pos.le)
      (ball_subset_closedBall (hcl_U'_ball (subset_closure hzU')))
  have hfrΩ_ne : (frontier Ω).Nonempty := ⟨p, hp⟩
  refine ⟨?_, ?_⟩
  · have hΦz_2r : Φ z ∈ Metric.ball 0 (2 * r) := hΦ_U'_img ▸ mem_image_of_mem Φ hzU'
    have hg_cont : ContinuousOn g (holderBaseBall hn (10 * r)) := hg_hold.continuousOn hβ0
    have h0_fr0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ frontier (holderGraphDomain hn r g 0) := by
      have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈
          frontier (holderGraphDomain hn r g 0) ∩ Metric.ball 0 (10 * r) := by
        rw [frontier_holderGraphDomain_inter_ball hg_cont 0]
        exact ⟨mem_ball_self (by positivity), by simp [hg0]⟩
      exact h0.1
    have hd0_lt : Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) < 2 * r :=
      (Metric.infDist_le_dist_of_mem h0_fr0).trans_lt (by simpa using hΦz_2r)
    suffices Metric.infDist z (frontier Ω) ≤
        LΨ * Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) from
      (inv_mul_le_iff₀ hLΨ_pos).mpr (by linarith)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := min (ε / LΨ) r
    have hε'_pos : 0 < ε' := lt_min (div_pos hε hLΨ_pos) hr_pos
    obtain ⟨w', hw'_fr, hdist_w'⟩ := (Metric.infDist_lt_iff ⟨0, h0_fr0⟩).mp
      (lt_add_of_pos_right (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0))) hε'_pos)
    have hdist_3r : dist (Φ z) w' < 3 * r := by linarith [min_le_right (ε / LΨ) r]
    have hw'_norm : ‖w'‖ < 5 * r := by
      have htri : ‖w'‖ ≤ ‖Φ z‖ + dist (Φ z) w' := by
        rw [dist_comm, dist_eq_norm]; exact norm_le_insert' w' (Φ z)
      linarith [mem_ball_zero_iff.mp hΦz_2r]
    have hw'_b10 : w' ∈ Metric.ball 0 (10 * r) := mem_ball_zero_iff.mpr (by linarith)
    have hΨw'_fr_inter : Ψ w' ∈ frontier (Ψ '' (Metric.ball 0 (10 * r) ∩
        holderGraphDomain hn r g 0)) :=
      image_mem_frontier_of_homeo isOpen_ball hU_open (isOpen_holderGraphDomain hg_cont 0)
        hΨ_cont_10 hΦ_cont_U hΨ_maps_U hU_right hU_left hw'_b10 hw'_fr
    have himg_eq_UΩ : Ψ '' (Metric.ball 0 (10 * r) ∩ holderGraphDomain hn r g 0) = U ∩ Ω := by
      rw [inter_eq_self_of_subset_right (holderGraphDomain_subset_ball hn r g 0), ← hEq_U]
      ext x
      simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa only [hU_left hy.1] using hy,
        fun hx ↦ ⟨Φ x, ⟨x, hx, rfl⟩, hU_left hx.1⟩⟩
    rw [himg_eq_UΩ] at hΨw'_fr_inter
    have hΨw'_U : Ψ w' ∈ U := hΨ_maps_U hw'_b10
    have hΨw'_frΩ : Ψ w' ∈ frontier Ω := by
      rw [(hU_open.inter hΩ_open).frontier_eq] at hΨw'_fr_inter
      rw [hΩ_open.frontier_eq]
      exact ⟨closure_mono inter_subset_right hΨw'_fr_inter.1,
        fun hxΩ ↦ hΨw'_fr_inter.2 ⟨hΨw'_U, hxΩ⟩⟩
    have hr₁_pos : 0 < r₁ := by
      have : 0 < s * r₁ := hr_eq ▸ hr_pos
      exact pos_of_mul_pos_right this hs_pos.le
    have hΨ_lip_dist : dist z (Ψ w') ≤ LΨ * dist (Φ z) w' := by
      have h1 : (s⁻¹ : ℂ) • Φ z ∈ Metric.closedBall 0 (5 * r₀) := by
        rw [mem_closedBall_zero_iff, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
        have hlt := mem_ball_zero_iff.mp hΦz_2r
        have h2r : s⁻¹ * (2 * r) = 2 * r₁ := by rw [hr_eq]; field_simp
        have hlt2 : s⁻¹ * ‖Φ z‖ < 2 * r₁ :=
          (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hs_pos)).trans_eq h2r
        linarith
      have h2 : (s⁻¹ : ℂ) • w' ∈ Metric.closedBall 0 (5 * r₀) := by
        rw [mem_closedBall_zero_iff, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
        have h5r : s⁻¹ * (5 * r) = 5 * r₁ := by rw [hr_eq]; field_simp
        have hlt5 : s⁻¹ * ‖w'‖ < 5 * r₁ :=
          (mul_lt_mul_of_pos_left hw'_norm (inv_pos.mpr hs_pos)).trans_eq h5r
        linarith
      have hz_eq_Ψ : z = Ψ (Φ z) := (hU_left (hU'_sub_U hzU')).symm
      have hlip := hΨ₀_lip.dist_le_mul _ h1 _ h2
      have hscale : dist ((s⁻¹ : ℂ) • Φ z) ((s⁻¹ : ℂ) • w') = s⁻¹ * dist (Φ z) w' := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), ← dist_eq_norm]
      rw [hscale, ← mul_assoc, ← hLΨ_eq] at hlip
      calc
        dist z (Ψ w') = dist (Ψ (Φ z)) (Ψ w') := by rw [← hz_eq_Ψ]
        _ = dist (Ψ₀ ((s⁻¹ : ℂ) • Φ z)) (Ψ₀ ((s⁻¹ : ℂ) • w')) := by rw [hΨ_apply, hΨ_apply]
        _ ≤ LΨ * dist (Φ z) w' := hlip
    have hd_le : Metric.infDist z (frontier Ω) ≤ dist z (Ψ w') :=
      Metric.infDist_le_dist_of_mem hΨw'_frΩ
    have hmul_lt : LΨ * dist (Φ z) w' <
        LΨ * Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) + LΨ * ε' := by
      have := mul_lt_mul_of_pos_left hdist_w' hLΨ_pos
      linarith
    have hε'_LΨ : LΨ * ε' ≤ ε := by
      have : ε' ≤ ε / LΨ := min_le_left _ _
      exact (mul_le_mul_of_nonneg_left this hLΨ_pos.le).trans_eq (mul_div_cancel₀ ε hLΨ_pos.ne')
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := min ε (δ - Metric.infDist z (frontier Ω))
    have hε'_pos : 0 < ε' := lt_min hε (sub_pos.mpr hd_lt)
    obtain ⟨q, hq_fr, hzq_lt⟩ := (Metric.infDist_lt_iff hfrΩ_ne).mp
      (lt_add_of_pos_right (Metric.infDist z (frontier Ω)) hε'_pos)
    have hzq_δ : dist z q < δ_th := by
      have : dist z q < δ := by linarith [min_le_right ε (δ - Metric.infDist z (frontier Ω))]
      linarith [hδ_eq]
    have hq_thick : q ∈ Metric.thickening δ_th (closure U') := by
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      refine ⟨z, subset_closure hzU', ?_⟩
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_lt_ofReal_iff hδ_th_pos |>.mpr hzq_δ
    obtain ⟨hqU, hq_ball_p⟩ := hδ_th_sub hq_thick
    have hq_cb_p : q ∈ Metric.closedBall p ρ := ball_subset_closedBall hq_ball_p
    have hΦq_fr : Φ q ∈ frontier (holderGraphDomain hn r g 0) := by
      rw [← hEq_U]
      exact image_mem_frontier_of_homeo hU_open isOpen_ball hΩ_open
        hΦ_cont_U hΨ_cont_10 hΦ_maps hU_left hU_right hqU hq_fr
    have hΦ_dist : dist (Φ z) (Φ q) ≤ dist z q := by
      have hlip := hΦ₀_lip.dist_le_mul z hz_cb_p q hq_cb_p
      have hscale : dist (Φ z) (Φ q) = s * dist (Φ₀ z) (Φ₀ q) := by
        rw [hΦ_apply z, hΦ_apply q, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs_pos, ← dist_eq_norm]
      rw [hscale]
      calc s * dist (Φ₀ z) (Φ₀ q) ≤ s * ((MΦ : ℝ) * dist z q) :=
            mul_le_mul_of_nonneg_left hlip hs_pos.le
        _ = dist z q := by rw [hs_eq, ← mul_assoc, inv_mul_cancel₀ hMΦ_pos.ne', one_mul]
    have hd0_le : Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤ dist (Φ z) (Φ q) :=
      Metric.infDist_le_dist_of_mem hΦq_fr
    linarith [min_le_left ε (δ - Metric.infDist z (frontier Ω))]

private lemma exists_chart_lipschitz_data {n : ℕ}
    {U₀ : Set (EuclideanSpace ℂ (Fin n))}
    {Φ₀ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {p : EuclideanSpace ℂ (Fin n)} {r₀ : ℝ}
    (hU₀ : IsOpen U₀) (hpU₀ : p ∈ U₀) (hr₀ : 0 < r₀)
    (hΦ₀d : DifferentiableOn ℂ Φ₀ U₀) (hΦ₀p : Φ₀ p = 0)
    (hΨ₀d : DifferentiableOn ℂ Ψ₀ (Metric.ball 0 (10 * r₀)))
    (hleft₀ : LeftInvOn Ψ₀ Φ₀ U₀) :
    ∃ (ρ r₁ : ℝ) (MΦ MΨ : ℝ≥0),
      0 < ρ ∧ Metric.closedBall p ρ ⊆ U₀ ∧
      1 ≤ (MΦ : ℝ) ∧ 1 ≤ (MΨ : ℝ) ∧
      LipschitzOnWith MΦ Φ₀ (Metric.closedBall p ρ) ∧
      LipschitzOnWith MΨ Ψ₀ (Metric.closedBall 0 (5 * r₀)) ∧
      0 < r₁ ∧ 20 * r₁ ≤ 5 * r₀ ∧
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (20 * r₁),
        Ψ₀ w ∈ Metric.ball p (ρ / 2) := by
  have hΨ₀0 : Ψ₀ 0 = p := by simpa only [hΦ₀p] using hleft₀ hpU₀
  obtain ⟨Rp, hRp, hball_p⟩ := Metric.isOpen_iff.mp hU₀ p hpU₀
  let ρ : ℝ := Rp / 2
  have hρ_pos : 0 < ρ := half_pos hRp
  have hcb_p_sub : Metric.closedBall p ρ ⊆ U₀ :=
    (closedBall_subset_ball (half_lt_self hRp)).trans hball_p
  have hΦ₀_cd : ContDiffOn ℂ 1 Φ₀ U₀ :=
    (hΦ₀d.analyticOnNhd_of_finiteDimensional hU₀).contDiffOn hU₀.uniqueDiffOn
  obtain ⟨BΦ, hBΦ⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    (((hΦ₀_cd.continuousOn_fderiv_of_isOpen hU₀ le_rfl).norm).mono hcb_p_sub)
  let MΦ : ℝ≥0 := ⟨max 1 BΦ, by positivity⟩
  have hMΦ_ge1 : (1 : ℝ) ≤ MΦ := le_max_left 1 BΦ
  have hΦ₀_lip : LipschitzOnWith MΦ Φ₀ (Metric.closedBall p ρ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ hΦ₀d.differentiableAt (hU₀.mem_nhds (hcb_p_sub hx)))
      (fun x hx ↦ ?_) (convex_closedBall p ρ)
    change ‖fderiv ℂ Φ₀ x‖ ≤ (MΦ : ℝ)
    have hBx := hBΦ x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hBx
    exact hBx.trans (le_max_right 1 BΦ)
  have hcb_0_sub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (5 * r₀) ⊆
      Metric.ball 0 (10 * r₀) := closedBall_subset_ball (by linarith)
  have hΨ₀_cd : ContDiffOn ℂ 1 Ψ₀ (Metric.ball 0 (10 * r₀)) :=
    (hΨ₀d.analyticOnNhd_of_finiteDimensional isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  obtain ⟨BΨ, hBΨ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (5 * r₀))
      |>.exists_bound_of_continuousOn
    (((hΨ₀_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm).mono hcb_0_sub)
  let MΨ : ℝ≥0 := ⟨max 1 BΨ, by positivity⟩
  have hMΨ_ge1 : (1 : ℝ) ≤ MΨ := le_max_left 1 BΨ
  have hΨ₀_lip : LipschitzOnWith MΨ Ψ₀ (Metric.closedBall 0 (5 * r₀)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w hw ↦ hΨ₀d.differentiableAt (isOpen_ball.mem_nhds (hcb_0_sub hw)))
      (fun w hw ↦ ?_) (convex_closedBall 0 (5 * r₀))
    change ‖fderiv ℂ Ψ₀ w‖ ≤ (MΨ : ℝ)
    have hBw := hBΨ w hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hBw
    exact hBw.trans (le_max_right 1 BΨ)
  let r₁ : ℝ := min (r₀ / 4) (ρ / (80 * (MΨ : ℝ)))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_le_r₀ : 20 * r₁ ≤ 5 * r₀ := by
    linarith [min_le_left (r₀ / 4) (ρ / (80 * (MΨ : ℝ)))]
  refine ⟨ρ, r₁, MΦ, MΨ, hρ_pos, hcb_p_sub, hMΦ_ge1, hMΨ_ge1, hΦ₀_lip, hΨ₀_lip, hr₁_pos,
    hr₁_le_r₀, fun w hw ↦ ?_⟩
  have hw5 : w ∈ Metric.closedBall 0 (5 * r₀) := closedBall_subset_closedBall hr₁_le_r₀ hw
  have h05 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall 0 (5 * r₀) :=
    mem_closedBall_self (by positivity)
  have hdist := hΨ₀_lip.dist_le_mul w hw5 0 h05
  rw [hΨ₀0, dist_zero_right] at hdist
  have hw_le : ‖w‖ ≤ 20 * r₁ := mem_closedBall_zero_iff.mp hw
  have hr₁_ρ : r₁ ≤ ρ / (80 * (MΨ : ℝ)) := min_le_right _ _
  have hmul : (MΨ : ℝ) * (20 * r₁) ≤ ρ / 4 := by
    have : (MΨ : ℝ) * (20 * (ρ / (80 * (MΨ : ℝ)))) = ρ / 4 := by field_simp; ring
    nlinarith
  exact mem_ball.mpr (by nlinarith)

private lemma rescaled_holder_graph_and_pseudoconvex {n : ℕ} {hn : 1 ≤ n}
    {Ω U₀ : Set (EuclideanSpace ℂ (Fin n))} (hΩ_psc : IsPseudoconvex Ω)
    {Φ₀ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {r₀ r₁ s : ℝ} {K₀ β : ℝ≥0} {g₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hU₀ : IsOpen U₀) (_hr₀ : 0 < r₀) (hs_pos : 0 < s) (hr₁_pos : 0 < r₁)
    (hr₁_le_r₀ : 20 * r₁ ≤ 5 * r₀)
    (hΦ₀d : DifferentiableOn ℂ Φ₀ U₀)
    (hΨ₀d : DifferentiableOn ℂ Ψ₀ (Metric.ball 0 (10 * r₀)))
    (hΨ₀_maps : MapsTo Ψ₀ (Metric.ball 0 (10 * r₀)) U₀)
    (hleft₀ : LeftInvOn Ψ₀ Φ₀ U₀) (hright₀ : RightInvOn Ψ₀ Φ₀ (Metric.ball 0 (10 * r₀)))
    (hg₀ : HolderOnWith K₀ β g₀ (holderBaseBall hn (10 * r₀))) (hg₀0 : g₀ 0 = 0)
    (hEq₀ : Φ₀ '' (U₀ ∩ Ω) = holderGraphDomain hn r₀ g₀ 0) :
    let r : ℝ := s * r₁
    let Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ (s : ℂ) • Φ₀ z
    let g : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ s * g₀ ((s⁻¹ : ℂ) • x)
    let U : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ Φ ⁻¹' Metric.ball 0 (10 * r)
    ∃ K : ℝ≥0,
      HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
      Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0 ∧
      ∀ t ∈ Set.Icc 0 (10 * r), IsPseudoconvex (holderGraphDomain hn r g t) := by
  intro r Φ g U
  have hΩ_open : IsOpen Ω := hΩ_psc.isOpen
  have hr_pos : 0 < r := mul_pos hs_pos hr₁_pos
  let Ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ Ψ₀ ((s⁻¹ : ℂ) • w)
  have hΦ_cont_U₀ : ContinuousOn Φ U₀ := hΦ₀d.continuousOn.const_smul (s : ℂ)
  have hΨ_maps_ball : ∀ k : ℝ, k ≤ 20 →
      MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦ (s⁻¹ : ℂ) • w)
        (Metric.ball 0 (k * r)) (Metric.ball 0 (10 * r₀)) := fun k hk w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos)]
    have hkr : s⁻¹ * (k * r) = k * r₁ := by dsimp only [r]; field_simp
    have hlt1 : s⁻¹ * ‖w‖ < k * r₁ :=
      (mul_lt_mul_of_pos_left hw (inv_pos.mpr hs_pos)).trans_eq hkr
    nlinarith [hr₁_pos]
  let U_big : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ Φ ⁻¹' Metric.ball 0 (20 * r)
  have hU_big_open : IsOpen U_big := hΦ_cont_U₀.isOpen_inter_preimage hU₀ isOpen_ball
  have hs_mul_inv : ((s : ℂ) * (s⁻¹ : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hsinv_mul : ((s⁻¹ : ℂ) * (s : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hΦ_big_bihol : IsBiholomorphicOn Φ U_big (Metric.ball 0 (20 * r)) := by
    have hΦd_k : DifferentiableOn ℂ Φ U_big :=
      (hΦ₀d.const_smul (s : ℂ)).mono inter_subset_left
    have hΨd_k : DifferentiableOn ℂ Ψ (Metric.ball 0 (20 * r)) :=
      hΨ₀d.comp ((differentiableOn_id (𝕜 := ℂ)).const_smul (s⁻¹ : ℂ)) (hΨ_maps_ball 20 le_rfl)
    refine IsBiholomorphicOn.of_inv hΦd_k hΨd_k (fun _ hz ↦ hz.2)
      (fun w hw ↦ ?_) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
    · have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball 20 le_rfl hw
      refine ⟨hΨ₀_maps hw0, ?_⟩
      rw [mem_preimage]
      change (s : ℂ) • Φ₀ (Ψ₀ ((s⁻¹ : ℂ) • w)) ∈ Metric.ball 0 (20 * r)
      rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]
      exact hw
    · dsimp only [Φ, Ψ]
      rw [smul_smul, hsinv_mul, one_smul]
      exact hleft₀ hz.1
    · have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball 20 le_rfl hw
      dsimp only [Φ, Ψ]
      rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]
  have hg0 : g 0 = 0 := by simp [g, hg₀0]
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  let sinv_nn : ℝ≥0 := ⟨s⁻¹, (inv_pos.mpr hs_pos).le⟩
  have hg_hold : HolderOnWith (s_nn * (K₀ * sinv_nn ^ (β : ℝ))) β g
      (holderBaseBall hn (10 * r)) := by
    have hlin_lip : LipschitzOnWith sinv_nn (fun x : EuclideanSpace ℂ (Fin n) ↦ (s⁻¹ : ℂ) • x)
        (holderBaseBall hn (10 * r)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), ← dist_eq_norm]
      rfl
    have hmaps_base : MapsTo (fun x ↦ (s⁻¹ : ℂ) • x)
        (holderBaseBall hn (10 * r)) (holderBaseBall hn (10 * r₀)) := fun x hx ↦ by
      obtain ⟨hxb, hxim⟩ := mem_holderBaseBall_iff.mp hx
      refine mem_holderBaseBall_iff.mpr ⟨hΨ_maps_ball 10 (by norm_num) hxb, ?_⟩
      rw [← Complex.ofReal_inv, imLast_smul_ofReal, hxim, mul_zero]
    have hcomp := hg₀.comp hlin_lip.holderOnWith hmaps_base
    rw [mul_one] at hcomp
    intro x hx y hy
    have hmul_lip : LipschitzWith s_nn (fun t : ℝ ↦ s * t) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs_pos]
      rfl
    have hcomp2 := (hmul_lip.holderWith.comp_holderOnWith hcomp) x hx y hy
    change edist (g x) (g y) ≤
        ((s_nn * (K₀ * sinv_nn ^ (β : ℝ)) ^ (1 : ℝ) : ℝ≥0) : ℝ≥0∞) *
          edist x y ^ ((1 : ℝ≥0) * β : ℝ) at hcomp2
    have hcoeff : ((s_nn * (K₀ * sinv_nn ^ (β : ℝ)) ^ (1 : ℝ) : ℝ≥0) : ℝ≥0∞) =
        ((s_nn * (K₀ * sinv_nn ^ (β : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
      congr 1
      ext
      simp [NNReal.rpow_one]
    have hexp : ((1 : ℝ≥0) * β : ℝ) = (β : ℝ) := by simp
    rwa [hcoeff, hexp] at hcomp2
  have hgraph_k : ∀ (k : ℝ), 0 < k → k ≤ 20 →
      Φ '' ((U₀ ∩ Φ ⁻¹' Metric.ball 0 (k * r)) ∩ Ω) =
        {z ∈ Metric.ball 0 (k * r) | imLast hn z < g (realHyperplaneProj hn z)} :=
    fun k _ hk20 ↦ by
      ext w
      simp only [mem_image, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨⟨hzU₀, hzb⟩, hzΩ⟩, rfl⟩
        have hΦ₀z : Φ₀ z ∈ holderGraphDomain hn r₀ g₀ 0 := by
          rw [← hEq₀]
          exact ⟨z, ⟨hzU₀, hzΩ⟩, rfl⟩
        obtain ⟨_, him⟩ := mem_holderGraphDomain_iff.mp hΦ₀z
        rw [add_zero] at him
        refine ⟨hzb, ?_⟩
        dsimp only [Φ, g]
        rw [imLast_smul_ofReal, realHyperplaneProj_smul_ofReal, smul_smul, hsinv_mul, one_smul]
        exact mul_lt_mul_of_pos_left him hs_pos
      · rintro ⟨hwb, hw_lt⟩
        have hw0_b : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball k hk20 hwb
        have hw0_dom : (s⁻¹ : ℂ) • w ∈ holderGraphDomain hn r₀ g₀ 0 := by
          refine mem_holderGraphDomain_iff.mpr ⟨hw0_b, ?_⟩
          rw [add_zero]
          have hinv_im : imLast hn ((s⁻¹ : ℂ) • w) = s⁻¹ * imLast hn w := by
            rw [← Complex.ofReal_inv, imLast_smul_ofReal]
          have hinv_proj : realHyperplaneProj hn ((s⁻¹ : ℂ) • w) =
              (s⁻¹ : ℂ) • realHyperplaneProj hn w := by
            rw [← Complex.ofReal_inv, realHyperplaneProj_smul_ofReal]
          rw [hinv_im, hinv_proj]
          have hlt' := mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr hs_pos)
          dsimp only [g] at hlt'
          rwa [inv_mul_cancel_left₀ hs_pos.ne'] at hlt'
        rw [← hEq₀] at hw0_dom
        obtain ⟨z, ⟨hzU₀, hzΩ⟩, hz_eq⟩ := hw0_dom
        have hΦz : Φ z = w := by
          dsimp only [Φ]
          rw [hz_eq, smul_smul, hs_mul_inv, one_smul]
        exact ⟨z, ⟨⟨hzU₀, hΦz.symm ▸ hwb⟩, hzΩ⟩, hΦz⟩
  have hEq_U : Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0 := by
    rw [hgraph_k 10 (by norm_num) (by norm_num), holderGraphDomain_def]
    simp only [add_zero]
  have hEq_big : Φ '' (U_big ∩ Ω) = holderGraphDomain hn (2 * r) g 0 := by
    have h20 : 10 * (2 * r) = 20 * r := by ring
    change Φ '' ((U₀ ∩ Φ ⁻¹' Metric.ball 0 (20 * r)) ∩ Ω) = holderGraphDomain hn (2 * r) g 0
    rw [holderGraphDomain_def]
    simp only [add_zero, h20]
    exact hgraph_k 20 (by norm_num) le_rfl
  have hpsc_2r : IsPseudoconvex (holderGraphDomain hn (2 * r) g 0) := by
    have hball20_psc : IsPseudoconvex (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (20 * r)) :=
      isPseudoconvex_ball_euclideanSpace 0 (by positivity)
    have hU_big_psc : IsPseudoconvex U_big :=
      (hΦ_big_bihol.isPseudoconvex_iff hU_big_open isOpen_ball).mpr hball20_psc
    have hinter_psc : IsPseudoconvex (U_big ∩ Ω) := hU_big_psc.inter hΩ_psc
    have hΦ_inter_bihol : IsBiholomorphicOn Φ (U_big ∩ Ω) (Φ '' (U_big ∩ Ω)) := by
      obtain ⟨hΦbd, hΦbbij, _, hΨbd, hl, hr_inv⟩ := isBiholomorphicOn_iff.mp hΦ_big_bihol
      have hsub_img : Φ '' (U_big ∩ Ω) ⊆ Metric.ball 0 (20 * r) := by
        rintro _ ⟨z, hz, rfl⟩; exact hΦbbij.mapsTo hz.1
      refine IsBiholomorphicOn.of_inv (hΦbd.mono inter_subset_left) (hΨbd.mono hsub_img)
        (mapsTo_image Φ _) (fun w hw ↦ ?_) (fun z hz ↦ hl hz.1) (fun w hw ↦ hr_inv (hsub_img hw))
      rcases hw with ⟨z, hz, rfl⟩
      rw [hl hz.1]
      exact hz
    have hopen_2r : IsOpen (holderGraphDomain hn (2 * r) g 0) := by
      rw [← hEq_big]
      have hΨ_cont20 : ContinuousOn Ψ (Metric.ball 0 (20 * r)) :=
        hΨ₀d.continuousOn.comp ((continuous_id.const_smul (s⁻¹ : ℂ)).continuousOn)
          (hΨ_maps_ball 20 le_rfl)
      have heq_pre : Φ '' (U_big ∩ Ω) = Metric.ball 0 (20 * r) ∩ Ψ ⁻¹' (U_big ∩ Ω) := by
        ext w
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨z, ⟨hzU, hzΩ⟩, rfl⟩
          have hw20 : Φ z ∈ Metric.ball 0 (20 * r) := hzU.2
          have hΨΦ : Ψ (Φ z) = z := by
            dsimp only [Φ, Ψ]
            rw [smul_smul, hsinv_mul, one_smul]
            exact hleft₀ hzU.1
          exact ⟨hw20, hΨΦ.symm ▸ hzU, hΨΦ.symm ▸ hzΩ⟩
        · rintro ⟨hwb, hΨU, hΨΩ⟩
          have hΦΨ : Φ (Ψ w) = w := by
            have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball 20 le_rfl hwb
            dsimp only [Φ, Ψ]
            rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]
          exact ⟨Ψ w, ⟨hΨU, hΨΩ⟩, hΦΨ⟩
      rw [heq_pre]
      exact hΨ_cont20.isOpen_inter_preimage isOpen_ball (hU_big_open.inter hΩ_open)
    rw [← hEq_big]
    exact (hΦ_inter_bihol.isPseudoconvex_iff (hU_big_open.inter hΩ_open)
      (hEq_big.symm ▸ hopen_2r)).mp hinter_psc
  refine ⟨_, hg_hold, hg0, hEq_U, fun t ht ↦
    isPseudoconvex_holderGraphDomain hr_pos hpsc_2r (by rw [abs_of_nonneg ht.1]; exact ht.2)⟩

private lemma exists_chart_bihol_ball {n : ℕ}
    {U₀ : Set (EuclideanSpace ℂ (Fin n))}
    {Φ₀ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {r₀ r₁ s : ℝ} (hs_pos : 0 < s) (hr₁_pos : 0 < r₁)
    (hΦ₀d : DifferentiableOn ℂ Φ₀ U₀) (hΨ₀d : DifferentiableOn ℂ Ψ₀ (Metric.ball 0 (10 * r₀)))
    (hΨ₀_maps : MapsTo Ψ₀ (Metric.ball 0 (10 * r₀)) U₀)
    (hleft₀ : LeftInvOn Ψ₀ Φ₀ U₀) (hright₀ : RightInvOn Ψ₀ Φ₀ (Metric.ball 0 (10 * r₀)))
    {k : ℝ} (hkr₁ : k * r₁ ≤ 10 * r₀) :
    IsBiholomorphicOn (fun z ↦ (s : ℂ) • Φ₀ z)
      (U₀ ∩ (fun z ↦ (s : ℂ) • Φ₀ z) ⁻¹' Metric.ball 0 (k * (s * r₁)))
      (Metric.ball 0 (k * (s * r₁))) := by
  have hs_mul_inv : ((s : ℂ) * (s⁻¹ : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hsinv_mul : ((s⁻¹ : ℂ) * (s : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hΨ_maps_ball : MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦ (s⁻¹ : ℂ) • w)
      (Metric.ball 0 (k * (s * r₁))) (Metric.ball 0 (10 * r₀)) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos)]
    have hkr : s⁻¹ * (k * (s * r₁)) = k * r₁ := by field_simp
    have hlt1 : s⁻¹ * ‖w‖ < k * r₁ :=
      (mul_lt_mul_of_pos_left hw (inv_pos.mpr hs_pos)).trans_eq hkr
    exact hlt1.trans_le hkr₁
  have hΦd_k : DifferentiableOn ℂ (fun z ↦ (s : ℂ) • Φ₀ z)
      (U₀ ∩ (fun z ↦ (s : ℂ) • Φ₀ z) ⁻¹' Metric.ball 0 (k * (s * r₁))) :=
    (hΦ₀d.const_smul (s : ℂ)).mono inter_subset_left
  have hΨd_k : DifferentiableOn ℂ (fun w ↦ Ψ₀ ((s⁻¹ : ℂ) • w))
      (Metric.ball 0 (k * (s * r₁))) :=
    hΨ₀d.comp ((differentiableOn_id (𝕜 := ℂ)).const_smul (s⁻¹ : ℂ)) hΨ_maps_ball
  refine IsBiholomorphicOn.of_inv hΦd_k hΨd_k (fun _ hz ↦ hz.2)
    (fun w hw ↦ ?_) (fun z hz ↦ ?_) (fun w hw ↦ ?_)
  · have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball hw
    refine ⟨hΨ₀_maps hw0, ?_⟩
    rw [mem_preimage]
    rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]
    exact hw
  · rw [smul_smul, hsinv_mul, one_smul]
    exact hleft₀ hz.1
  · have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball hw
    rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]

private lemma exists_chart_closure_cover {n : ℕ}
    {U₀ : Set (EuclideanSpace ℂ (Fin n))}
    {Φ₀ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {p : EuclideanSpace ℂ (Fin n)} {r₀ r₁ s ρ : ℝ}
    (hs_pos : 0 < s) (hr₁_pos : 0 < r₁) (hr₁_le_r₀ : 20 * r₁ ≤ 5 * r₀)
    (hΨ₀d : DifferentiableOn ℂ Ψ₀ (Metric.ball 0 (10 * r₀)))
    (hΨ₀_maps : MapsTo Ψ₀ (Metric.ball 0 (10 * r₀)) U₀)
    (hleft₀ : LeftInvOn Ψ₀ Φ₀ U₀) (hright₀ : RightInvOn Ψ₀ Φ₀ (Metric.ball 0 (10 * r₀)))
    (hΨ₀_maps_ρ : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (20 * r₁),
      Ψ₀ w ∈ Metric.ball p (ρ / 2)) :
    IsCompact (closure (U₀ ∩ (fun z ↦ (s : ℂ) • Φ₀ z) ⁻¹' Metric.ball 0 (2 * (s * r₁)))) ∧
      closure (U₀ ∩ (fun z ↦ (s : ℂ) • Φ₀ z) ⁻¹' Metric.ball 0 (2 * (s * r₁))) ⊆
        (U₀ ∩ (fun z ↦ (s : ℂ) • Φ₀ z) ⁻¹' Metric.ball 0 (10 * (s * r₁))) ∩
          Metric.ball p (ρ / 2) := by
  let r : ℝ := s * r₁
  let Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ (s : ℂ) • Φ₀ z
  let U : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ Φ ⁻¹' Metric.ball 0 (10 * r)
  let U' : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ Φ ⁻¹' Metric.ball 0 (2 * r)
  change IsCompact (closure U') ∧ closure U' ⊆ U ∩ Metric.ball p (ρ / 2)
  have hcb_2r₁_sub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (2 * r₁) ⊆
      Metric.ball 0 (10 * r₀) :=
    closedBall_subset_ball (by linarith)
  have hcb_img_cpt : IsCompact (Ψ₀ '' Metric.closedBall 0 (2 * r₁)) :=
    (isCompact_closedBall 0 (2 * r₁)).image_of_continuousOn
      (hΨ₀d.continuousOn.mono hcb_2r₁_sub)
  have hcl_U'_sub_img : closure U' ⊆ Ψ₀ '' Metric.closedBall 0 (2 * r₁) := by
    have hU'_sub : U' ⊆ Ψ₀ '' Metric.closedBall 0 (2 * r₁) := fun z hz ↦ by
      refine ⟨Φ₀ z, ?_, hleft₀ hz.1⟩
      rw [mem_closedBall_zero_iff]
      have hz2 : ‖(s : ℂ) • Φ₀ z‖ < 2 * (s * r₁) := mem_ball_zero_iff.mp hz.2
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos] at hz2
      have hz2' : s * ‖Φ₀ z‖ < s * (2 * r₁) := by linarith
      exact (lt_of_mul_lt_mul_left hz2' hs_pos.le).le
    exact hcb_img_cpt.isClosed.closure_subset_iff.mpr hU'_sub
  refine ⟨hcb_img_cpt.of_isClosed_subset isClosed_closure hcl_U'_sub_img, fun z hz ↦ ?_⟩
  obtain ⟨w, hw_cb, rfl⟩ := hcl_U'_sub_img hz
  have hw_10r₀ : w ∈ Metric.ball 0 (10 * r₀) := hcb_2r₁_sub hw_cb
  refine ⟨⟨hΨ₀_maps hw_10r₀, ?_⟩,
    hΨ₀_maps_ρ w (closedBall_subset_closedBall (by linarith) hw_cb)⟩
  rw [mem_preimage]
  change (s : ℂ) • Φ₀ (Ψ₀ w) ∈ Metric.ball 0 (10 * r)
  rw [hright₀ hw_10r₀, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs_pos]
  have hw_norm : ‖w‖ ≤ 2 * r₁ := mem_closedBall_zero_iff.mp hw_cb
  have hlt_10 : s * ‖w‖ < 10 * (s * r₁) := by nlinarith
  exact hlt_10

private lemma exists_chart_bump_cutoffs {n : ℕ}
    {U' : Set (EuclideanSpace ℂ (Fin n))} {p : EuclideanSpace ℂ (Fin n)}
    (hU'_open : IsOpen U') (hpU' : p ∈ U') :
    ∃ (U'' : Set (EuclideanSpace ℂ (Fin n))) (χ : EuclideanSpace ℂ (Fin n) → ℝ),
      p ∈ U'' ∧ IsOpen U'' ∧ IsCompact (closure U'') ∧ closure U'' ⊆ U' ∧
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U' ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ closure U'', χ z = 1) := by
  obtain ⟨dp, hdp_pos, hdp_sub⟩ := Metric.isOpen_iff.mp hU'_open p hpU'
  let r_in : ℝ := dp / 3
  have hr_in_pos : 0 < r_in := by positivity
  let U'' : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball p r_in
  have hcb_2rin_sub : Metric.closedBall p (2 * r_in) ⊆ U' :=
    (closedBall_subset_ball (by dsimp only [r_in]; linarith)).trans hdp_sub
  have hcl_U''_sub : closure U'' ⊆ Metric.closedBall p r_in := closure_ball_subset_closedBall
  have hcl_U''_U' : closure U'' ⊆ U' :=
    hcl_U''_sub.trans ((closedBall_subset_closedBall (by linarith)).trans hcb_2rin_sub)
  have hcpt_cl_U'' : IsCompact (closure U'') :=
    (isCompact_closedBall p r_in).of_isClosed_subset isClosed_closure hcl_U''_sub
  let bump : ContDiffBump p :=
    { rIn := r_in
      rOut := 2 * r_in
      rIn_pos := hr_in_pos
      rIn_lt_rOut := by linarith }
  let χ : EuclideanSpace ℂ (Fin n) → ℝ := bump
  have hχ_tsupp : tsupport χ ⊆ U' := by
    have hsupp_sub : Function.support χ ⊆ Metric.closedBall p (2 * r_in) := by
      dsimp only [χ]
      rw [bump.support_eq]
      exact ball_subset_closedBall
    exact (isClosed_closedBall.closure_subset_iff.mpr hsupp_sub).trans hcb_2rin_sub
  exact ⟨U'', χ, mem_ball_self hr_in_pos, isOpen_ball, hcpt_cl_U'', hcl_U''_U',
    bump.contDiff, bump.hasCompactSupport, hχ_tsupp, fun z ↦ ⟨bump.nonneg, bump.le_one⟩,
    fun z hz ↦ bump.one_of_mem_closedBall (hcl_U''_sub hz)⟩

private lemma exists_chart_scaled_inverse {n : ℕ}
    {U₀ : Set (EuclideanSpace ℂ (Fin n))}
    {Φ₀ Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {r₀ r₁ s : ℝ} (hs_pos : 0 < s) (hr₁_pos : 0 < r₁) (hr₁_le_r₀ : 20 * r₁ ≤ 5 * r₀)
    (hΨ₀d : DifferentiableOn ℂ Ψ₀ (Metric.ball 0 (10 * r₀)))
    (hΨ₀_maps : MapsTo Ψ₀ (Metric.ball 0 (10 * r₀)) U₀)
    (hleft₀ : LeftInvOn Ψ₀ Φ₀ U₀) (hright₀ : RightInvOn Ψ₀ Φ₀ (Metric.ball 0 (10 * r₀))) :
    let r : ℝ := s * r₁
    let Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ (s : ℂ) • Φ₀ z
    let Ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ Ψ₀ ((s⁻¹ : ℂ) • w)
    let U : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ Φ ⁻¹' Metric.ball 0 (10 * r)
    LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ (Metric.ball 0 (10 * r)) ∧
      MapsTo Ψ (Metric.ball 0 (10 * r)) U ∧ ContinuousOn Ψ (Metric.ball 0 (10 * r)) := by
  intro r Φ Ψ U
  have hs_mul_inv : ((s : ℂ) * (s⁻¹ : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hsinv_mul : ((s⁻¹ : ℂ) * (s : ℂ)) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
  have hΨ_maps_ball : MapsTo (fun w : EuclideanSpace ℂ (Fin n) ↦ (s⁻¹ : ℂ) • w)
      (Metric.ball 0 (10 * r)) (Metric.ball 0 (10 * r₀)) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos)]
    have h10r : s⁻¹ * (10 * r) = 10 * r₁ := by dsimp only [r]; field_simp
    have hlt1 : s⁻¹ * ‖w‖ < 10 * r₁ :=
      (mul_lt_mul_of_pos_left hw (inv_pos.mpr hs_pos)).trans_eq h10r
    linarith [hr₁_pos, hr₁_le_r₀]
  have hU_left : LeftInvOn Ψ Φ U := fun x hx ↦ by
    dsimp only [Φ, Ψ]
    rw [smul_smul, hsinv_mul, one_smul]
    exact hleft₀ hx.1
  have hU_right : RightInvOn Ψ Φ (Metric.ball 0 (10 * r)) := fun w hw ↦ by
    have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball hw
    dsimp only [Φ, Ψ]
    rw [hright₀ hw0, smul_smul, hs_mul_inv, one_smul]
  have hΨ_maps_U : MapsTo Ψ (Metric.ball 0 (10 * r)) U := fun w hw ↦ by
    have hw0 : (s⁻¹ : ℂ) • w ∈ Metric.ball 0 (10 * r₀) := hΨ_maps_ball hw
    refine ⟨hΨ₀_maps hw0, ?_⟩
    rw [mem_preimage, hU_right hw]
    exact hw
  have hΨ_cont_10 : ContinuousOn Ψ (Metric.ball 0 (10 * r)) :=
    hΨ₀d.continuousOn.comp ((continuous_id.const_smul (s⁻¹ : ℂ)).continuousOn) hΨ_maps_ball
  exact ⟨hU_left, hU_right, hΨ_maps_U, hΨ_cont_10⟩

private lemma exists_chart_thickening {n : ℕ}
    {U U' : Set (EuclideanSpace ℂ (Fin n))} {p : EuclideanSpace ℂ (Fin n)} {ρ : ℝ}
    (hU_open : IsOpen U) (hc2 : IsCompact (closure U')) (hρ_pos : 0 < ρ)
    (hcl : closure U' ⊆ U ∩ Metric.ball p (ρ / 2)) :
    ∃ δ_th : ℝ, 0 < δ_th ∧ Metric.thickening δ_th (closure U') ⊆ U ∩ Metric.ball p ρ :=
  hc2.exists_thickening_subset_open (hU_open.inter isOpen_ball)
    (hcl.trans (inter_subset_inter_right _ (ball_subset_ball (half_lt_self hρ_pos).le)))

private structure ScaledChartGeom (n : ℕ) where
  Ω : Set (EuclideanSpace ℂ (Fin n))
  U₀ : Set (EuclideanSpace ℂ (Fin n))
  p : EuclideanSpace ℂ (Fin n)
  Φ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
  Ψ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
  r₀ : ℝ
  s : ℝ
  ρ : ℝ
  r₁ : ℝ
  MΦ : ℝ≥0
  MΨ : ℝ≥0
  K₀ : ℝ≥0
  β : ℝ≥0
  g₀ : EuclideanSpace ℂ (Fin n) → ℝ

private noncomputable def ScaledChartGeom.r {n : ℕ} (D : ScaledChartGeom n) : ℝ :=
  D.s * D.r₁

private noncomputable def ScaledChartGeom.Φ {n : ℕ} (D : ScaledChartGeom n)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (D.s : ℂ) • D.Φ₀ z

private noncomputable def ScaledChartGeom.Ψ {n : ℕ} (D : ScaledChartGeom n)
    (w : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  D.Ψ₀ ((D.s⁻¹ : ℂ) • w)

private noncomputable def ScaledChartGeom.U {n : ℕ} (D : ScaledChartGeom n) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  D.U₀ ∩ D.Φ ⁻¹' Metric.ball 0 (10 * D.r)

private noncomputable def ScaledChartGeom.U' {n : ℕ} (D : ScaledChartGeom n) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  D.U₀ ∩ D.Φ ⁻¹' Metric.ball 0 (2 * D.r)

private noncomputable def ScaledChartGeom.g {n : ℕ} (D : ScaledChartGeom n)
    (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  D.s * D.g₀ ((D.s⁻¹ : ℂ) • x)

private noncomputable def ScaledChartGeom.LΨ {n : ℕ} (D : ScaledChartGeom n) : ℝ :=
  (D.MΨ : ℝ) * D.s⁻¹

private lemma ScaledChartGeom.dist_bounds {n : ℕ} {hn : 1 ≤ n} (D : ScaledChartGeom n)
    (hΩ_open : IsOpen D.Ω) (hp : D.p ∈ frontier D.Ω) (hU₀ : IsOpen D.U₀)
    (hβ0 : 0 < D.β) (hs_pos : 0 < D.s) (hs_eq : D.s = (D.MΦ : ℝ)⁻¹)
    (hMΦ_pos : 0 < (D.MΦ : ℝ)) (hLΨ_pos : 0 < D.LΨ)
    (hρ_pos : 0 < D.ρ) (hr₁_pos : 0 < D.r₁) (hr₁_le_r₀ : 20 * D.r₁ ≤ 5 * D.r₀)
    (hΦ₀d : DifferentiableOn ℂ D.Φ₀ D.U₀)
    (hΨ₀d : DifferentiableOn ℂ D.Ψ₀ (Metric.ball 0 (10 * D.r₀)))
    (hΨ₀_maps : MapsTo D.Ψ₀ (Metric.ball 0 (10 * D.r₀)) D.U₀)
    (hleft₀ : LeftInvOn D.Ψ₀ D.Φ₀ D.U₀)
    (hright₀ : RightInvOn D.Ψ₀ D.Φ₀ (Metric.ball 0 (10 * D.r₀)))
    (hΦ₀_lip : LipschitzOnWith D.MΦ D.Φ₀ (Metric.closedBall D.p D.ρ))
    (hΨ₀_lip : LipschitzOnWith D.MΨ D.Ψ₀ (Metric.closedBall 0 (5 * D.r₀)))
    (hΨ₀_maps_ρ : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (20 * D.r₁),
      D.Ψ₀ w ∈ Metric.ball D.p (D.ρ / 2))
    {K : ℝ≥0} {δ_th : ℝ} (hδ_th_pos : 0 < δ_th)
    (hg_hold : HolderOnWith K D.β D.g (holderBaseBall hn (10 * D.r))) (hg0 : D.g 0 = 0)
    (hEq_U : D.Φ '' (D.U ∩ D.Ω) = holderGraphDomain hn D.r D.g 0)
    (hΦ_U'_img : D.Φ '' D.U' = Metric.ball 0 (2 * D.r))
    (hδ_th_sub : Metric.thickening δ_th (closure D.U') ⊆ D.U ∩ Metric.ball D.p D.ρ)
    {z : EuclideanSpace ℂ (Fin n)} (hzU' : z ∈ D.U') (hzΩ : z ∈ D.Ω)
    (hd_lt : Metric.infDist z (frontier D.Ω) < δ_th / 2) :
    D.LΨ⁻¹ * Metric.infDist z (frontier D.Ω) ≤
      Metric.infDist (D.Φ z) (frontier (holderGraphDomain hn D.r D.g 0)) ∧
    Metric.infDist (D.Φ z) (frontier (holderGraphDomain hn D.r D.g 0)) ≤
      Metric.infDist z (frontier D.Ω) := by
  have hr_pos : 0 < D.r := mul_pos hs_pos hr₁_pos
  have hΦ_cont_U₀ : ContinuousOn D.Φ D.U₀ := hΦ₀d.continuousOn.const_smul (D.s : ℂ)
  have hUo : IsOpen D.U := hΦ_cont_U₀.isOpen_inter_preimage hU₀ isOpen_ball
  obtain ⟨hU_left, hU_right, hΨ_maps_U, hΨ_cont_10⟩ :=
    exists_chart_scaled_inverse hs_pos hr₁_pos hr₁_le_r₀ hΨ₀d hΨ₀_maps hleft₀ hright₀
  obtain ⟨_, hcl_U'_sub_U_ball⟩ :=
    exists_chart_closure_cover hs_pos hr₁_pos hr₁_le_r₀ hΨ₀d hΨ₀_maps hleft₀ hright₀ hΨ₀_maps_ρ
  have hsub : D.U' ⊆ D.U := fun z hz ↦
    ⟨hz.1, mem_preimage.mpr (ball_subset_ball (by linarith) (mem_preimage.mp hz.2))⟩
  exact normalized_chart_dist_bounds hΩ_open hUo hp hs_pos hs_eq hMΦ_pos hr_pos
    rfl hr₁_le_r₀ rfl hLΨ_pos hδ_th_pos rfl hsub (fun _ ↦ rfl) hΦ₀_lip hΨ₀_lip
    (hΦ_cont_U₀.mono inter_subset_left) hΨ_cont_10 hU_left hU_right (fun _ hz ↦ hz.2)
    (fun _ ↦ rfl) hΨ_maps_U (fun w hw ↦ (hcl_U'_sub_U_ball hw).2) hρ_pos hδ_th_sub
    hβ0 hg_hold hg0 hEq_U hΦ_U'_img hzU' hzΩ hd_lt

private lemma ScaledChartGeom.exists_normalized_chart {n : ℕ} {hn : 1 ≤ n} (D : ScaledChartGeom n)
    (hΩ_psc : IsPseudoconvex D.Ω) (hp : D.p ∈ frontier D.Ω) (hU₀ : IsOpen D.U₀)
    (hpU₀ : D.p ∈ D.U₀) (hr₀ : 0 < D.r₀) (hβ0 : 0 < D.β)
    (hs_pos : 0 < D.s) (hs_eq : D.s = (D.MΦ : ℝ)⁻¹)
    (hMΦ_ge1 : (1 : ℝ) ≤ D.MΦ) (hMΨ_ge1 : (1 : ℝ) ≤ D.MΨ)
    (hρ_pos : 0 < D.ρ) (hr₁_pos : 0 < D.r₁) (hr₁_le_r₀ : 20 * D.r₁ ≤ 5 * D.r₀)
    (hΦ₀d : DifferentiableOn ℂ D.Φ₀ D.U₀) (hΦ₀p : D.Φ₀ D.p = 0)
    (hΨ₀d : DifferentiableOn ℂ D.Ψ₀ (Metric.ball 0 (10 * D.r₀)))
    (hΨ₀_maps : MapsTo D.Ψ₀ (Metric.ball 0 (10 * D.r₀)) D.U₀)
    (hleft₀ : LeftInvOn D.Ψ₀ D.Φ₀ D.U₀)
    (hright₀ : RightInvOn D.Ψ₀ D.Φ₀ (Metric.ball 0 (10 * D.r₀)))
    (hΦ₀_lip : LipschitzOnWith D.MΦ D.Φ₀ (Metric.closedBall D.p D.ρ))
    (hΨ₀_lip : LipschitzOnWith D.MΨ D.Ψ₀ (Metric.closedBall 0 (5 * D.r₀)))
    (hΨ₀_maps_ρ : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (20 * D.r₁),
      D.Ψ₀ w ∈ Metric.ball D.p (D.ρ / 2))
    (hg₀ : HolderOnWith D.K₀ D.β D.g₀ (holderBaseBall hn (10 * D.r₀))) (hg₀0 : D.g₀ 0 = 0)
    (hEq₀ : D.Φ₀ '' (D.U₀ ∩ D.Ω) = holderGraphDomain hn D.r₀ D.g₀ 0) :
    ∃ (U U' U'' : Set (EuclideanSpace ℂ (Fin n)))
      (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (r c δ : ℝ) (K : ℝ≥0) (g χ : EuclideanSpace ℂ (Fin n) → ℝ),
      D.p ∈ U'' ∧ IsOpen U'' ∧ IsOpen U' ∧ IsOpen U ∧
      IsCompact (closure U'') ∧ closure U'' ⊆ U' ∧
      IsCompact (closure U') ∧ closure U' ⊆ U ∧ U' ⊆ U ∧
      0 < r ∧ 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧
      IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ D.p = 0 ∧
      Φ '' U' = Metric.ball 0 (2 * r) ∧
      HolderOnWith K D.β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
      Φ '' (U ∩ D.Ω) = holderGraphDomain hn r g 0 ∧
      (∀ t ∈ Set.Icc 0 (10 * r), IsPseudoconvex (holderGraphDomain hn r g t)) ∧
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U' ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ closure U'', χ z = 1) ∧
      (∀ z ∈ U' ∩ D.Ω, Metric.infDist z (frontier D.Ω) < δ →
        c * Metric.infDist z (frontier D.Ω) ≤
          Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ∧
        Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤
          Metric.infDist z (frontier D.Ω)) := by
  have hMΦ_pos : 0 < (D.MΦ : ℝ) := zero_lt_one.trans_le hMΦ_ge1
  have hr_pos : 0 < D.r := mul_pos hs_pos hr₁_pos
  obtain ⟨K, hg_hold, hg0, hEq_U, hpsc_all⟩ :=
    rescaled_holder_graph_and_pseudoconvex hΩ_psc hU₀ hr₀ hs_pos hr₁_pos hr₁_le_r₀
      hΦ₀d hΨ₀d hΨ₀_maps hleft₀ hright₀ hg₀ hg₀0 hEq₀
  have hΦ_cont_U₀ : ContinuousOn D.Φ D.U₀ := hΦ₀d.continuousOn.const_smul (D.s : ℂ)
  have hUo : IsOpen D.U := hΦ_cont_U₀.isOpen_inter_preimage hU₀ isOpen_ball
  have hU'o : IsOpen D.U' := hΦ_cont_U₀.isOpen_inter_preimage hU₀ isOpen_ball
  have hΦp : D.Φ D.p = 0 := by simp [ScaledChartGeom.Φ, hΦ₀p]
  have hpU' : D.p ∈ D.U' := by
    refine ⟨hpU₀, ?_⟩
    rw [mem_preimage, hΦp]
    exact mem_ball_self (by positivity)
  have hsub : D.U' ⊆ D.U := fun z hz ↦
    ⟨hz.1, mem_preimage.mpr (ball_subset_ball (by linarith) (mem_preimage.mp hz.2))⟩
  have hΦ_bihol := exists_chart_bihol_ball hs_pos hr₁_pos hΦ₀d hΨ₀d hΨ₀_maps
    hleft₀ hright₀ (by linarith : 10 * D.r₁ ≤ 10 * D.r₀)
  have hΦ_U'_bihol := exists_chart_bihol_ball hs_pos hr₁_pos hΦ₀d hΨ₀d hΨ₀_maps
    hleft₀ hright₀ (by linarith : 2 * D.r₁ ≤ 10 * D.r₀)
  have hΦ_U'_img := (isBiholomorphicOn_iff.mp hΦ_U'_bihol).2.1.image_eq
  obtain ⟨hc2, hcl_U'_sub_U_ball⟩ :=
    exists_chart_closure_cover hs_pos hr₁_pos hr₁_le_r₀ hΨ₀d hΨ₀_maps
      hleft₀ hright₀ hΨ₀_maps_ρ
  have hcl2 : closure D.U' ⊆ D.U := fun z hz ↦ (hcl_U'_sub_U_ball hz).1
  obtain ⟨U'', χ, hpU'', hU''o, hc1, hcl1, hχcd, hχsupp, hχts, hχ01, hχ1⟩ :=
    exists_chart_bump_cutoffs hU'o hpU'
  obtain ⟨δ_th, hδ_th_pos, hδ_th_sub⟩ :=
    exists_chart_thickening hUo hc2 hρ_pos hcl_U'_sub_U_ball
  have hLΨ_ge1 : 1 ≤ D.LΨ := by
    rw [ScaledChartGeom.LΨ, hs_eq, inv_inv]
    exact one_le_mul_of_one_le_of_one_le hMΨ_ge1 hMΦ_ge1
  have hLΨ_pos : 0 < D.LΨ := zero_lt_one.trans_le hLΨ_ge1
  exact ⟨D.U, D.U', U'', D.Φ, D.r, D.LΨ⁻¹, δ_th / 2, K, D.g, χ,
    hpU'', hU''o, hU'o, hUo, hc1, hcl1, hc2, hcl2, hsub, hr_pos,
    inv_pos.mpr hLΨ_pos, inv_le_one_of_one_le₀ hLΨ_ge1, half_pos hδ_th_pos,
    hΦ_bihol, hΦp, hΦ_U'_img, hg_hold, hg0, hEq_U, hpsc_all,
    hχcd, hχsupp, hχts, hχ01, hχ1,
    fun z ⟨hzU', hzΩ⟩ hd_lt ↦ D.dist_bounds hΩ_psc.isOpen hp hU₀ hβ0 hs_pos hs_eq hMΦ_pos
      hLΨ_pos hρ_pos hr₁_pos hr₁_le_r₀ hΦ₀d hΨ₀d hΨ₀_maps hleft₀ hright₀ hΦ₀_lip hΨ₀_lip
      hΨ₀_maps_ρ hδ_th_pos hg_hold hg0 hEq_U hΦ_U'_img hδ_th_sub hzU' hzΩ hd_lt⟩

private lemma exists_normalized_holderBoundary_chart {n : ℕ} {hn : 1 ≤ n}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_psc : IsPseudoconvex Ω)
    {p : EuclideanSpace ℂ (Fin n)} (hp : p ∈ frontier Ω)
    {U₀ : Set (EuclideanSpace ℂ (Fin n))}
    {Φ₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {r₀ : ℝ} {K₀ β : ℝ≥0} {g₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hU₀ : IsOpen U₀) (hpU₀ : p ∈ U₀) (hr₀ : 0 < r₀) (hβ0 : 0 < β) (_hβ1 : β < 1)
    (hΦ₀ : IsBiholomorphicOn Φ₀ U₀ (Metric.ball 0 (10 * r₀))) (hΦ₀p : Φ₀ p = 0)
    (hg₀ : HolderOnWith K₀ β g₀ (holderBaseBall hn (10 * r₀))) (hg₀0 : g₀ 0 = 0)
    (hEq₀ : Φ₀ '' (U₀ ∩ Ω) = holderGraphDomain hn r₀ g₀ 0) :
    ∃ (U U' U'' : Set (EuclideanSpace ℂ (Fin n)))
      (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (r c δ : ℝ) (K : ℝ≥0) (g χ : EuclideanSpace ℂ (Fin n) → ℝ),
      p ∈ U'' ∧ IsOpen U'' ∧ IsOpen U' ∧ IsOpen U ∧
      IsCompact (closure U'') ∧ closure U'' ⊆ U' ∧
      IsCompact (closure U') ∧ closure U' ⊆ U ∧ U' ⊆ U ∧
      0 < r ∧ 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧
      IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ p = 0 ∧
      Φ '' U' = Metric.ball 0 (2 * r) ∧
      HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
      Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0 ∧
      (∀ s ∈ Set.Icc 0 (10 * r), IsPseudoconvex (holderGraphDomain hn r g s)) ∧
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U' ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ closure U'', χ z = 1) ∧
      (∀ z ∈ U' ∩ Ω, Metric.infDist z (frontier Ω) < δ →
        c * Metric.infDist z (frontier Ω) ≤
          Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ∧
        Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤
          Metric.infDist z (frontier Ω)) := by
  obtain ⟨hΦ₀d, _, _⟩ := isBiholomorphicOn_iff.mp hΦ₀
  obtain ⟨Ψ₀, hΨ₀, hleft₀, hright₀⟩ := hΦ₀.exists_symm
  obtain ⟨hΨ₀d, hΨ₀bij, _⟩ := isBiholomorphicOn_iff.mp hΨ₀
  obtain ⟨ρ, r₁, MΦ, MΨ, hρ_pos, _, hMΦ_ge1, hMΨ_ge1, hΦ₀_lip, hΨ₀_lip,
    hr₁_pos, hr₁_le_r₀, hΨ₀_maps_ρ⟩ :=
    exists_chart_lipschitz_data hU₀ hpU₀ hr₀ hΦ₀d hΦ₀p hΨ₀d hleft₀
  have hMΦ_pos : 0 < (MΦ : ℝ) := zero_lt_one.trans_le hMΦ_ge1
  let D : ScaledChartGeom n :=
    { Ω := Ω
      U₀ := U₀
      p := p
      Φ₀ := Φ₀
      Ψ₀ := Ψ₀
      r₀ := r₀
      s := (MΦ : ℝ)⁻¹
      ρ := ρ
      r₁ := r₁
      MΦ := MΦ
      MΨ := MΨ
      K₀ := K₀
      β := β
      g₀ := g₀ }
  exact D.exists_normalized_chart hΩ_psc hp hU₀ hpU₀ hr₀ hβ0 (inv_pos.mpr hMΦ_pos) rfl
    hMΦ_ge1 hMΨ_ge1 hρ_pos hr₁_pos hr₁_le_r₀ hΦ₀d hΦ₀p hΨ₀d hΨ₀bij.mapsTo hleft₀ hright₀
    hΦ₀_lip hΨ₀_lip hΨ₀_maps_ρ hg₀ hg₀0 hEq₀

/-- **Normalized finite Hölder boundary cover and iterated-log distance bounds (`\label{eq:2.1}`–
`\label{eq:2.5}`).** Every nonempty bounded pseudoconvex
domain $\Omega \subseteq \mathbb{C}^n$ with Hölder boundary admits a finite cover of $\partial
\Omega$ (and of an open boundary collar $\{z \in \Omega \mid d_\Omega(z) < \delta_0\}$) by nested
open sets $U''_j \Subset U'_j \Subset U_j$, local biholomorphisms $\Phi_j : U_j \to B(0, 10 r_j)$
with $\Phi_j(U'_j) = B(0, 2 r_j)$ and $\Phi_j(U_j \cap \Omega) = \Omega_{0, j}$, smooth $C^2_c$
cutoff functions $\chi_j$ equal to $1$ on $\overline{U''_j}$ with $\mathrm{tsupport}\, \chi_j
\subseteq U'_j$, a uniform exponent $\gamma > 1$, and positive parameters $t_0, \delta_0, C_3 > 0$
such that all shifted graph domains $\Omega_{s, j}$ ($0 \le s \le 10 r_j$) are pseudoconvex and
equations `(\ref{eq:2.5})` and `(\ref{eq:2.26})` hold uniformly across all $j$. -/
theorem exists_finite_holderBoundary_cover {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω) :
    ∃ (m : ℕ) (_hm : 1 ≤ m)
      (p : Fin m → EuclideanSpace ℂ (Fin n))
      (U U' U'' : Fin m → Set (EuclideanSpace ℂ (Fin n)))
      (Φ : Fin m → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (r : Fin m → ℝ) (K β : Fin m → ℝ≥0)
      (g χ : Fin m → EuclideanSpace ℂ (Fin n) → ℝ)
      (γ t₀ δ₀ C₃ : ℝ),
      1 < γ ∧ 0 < t₀ ∧ 0 < δ₀ ∧ 0 < C₃ ∧
      δ₀ + t₀ < Real.exp (-1) ∧ δ₀ + t₀ ^ γ < Real.exp (-1) ∧
      frontier Ω ⊆ ⋃ j, U'' j ∧
      (∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ₀ → ∃ j, z ∈ U'' j) ∧
      (∀ j, p j ∈ frontier Ω ∧ p j ∈ U'' j ∧
        IsOpen (U'' j) ∧ IsOpen (U' j) ∧ IsOpen (U j) ∧
        IsCompact (closure (U'' j)) ∧ closure (U'' j) ⊆ U' j ∧
        IsCompact (closure (U' j)) ∧ closure (U' j) ⊆ U j ∧ U' j ⊆ U j ∧
        0 < r j ∧ t₀ ≤ r j ∧ 0 < β j ∧ β j < 1 ∧ 2 / (β j : ℝ) ≤ γ ∧
        IsBiholomorphicOn (Φ j) (U j) (Metric.ball 0 (10 * r j)) ∧ Φ j (p j) = 0 ∧
        Φ j '' U' j = Metric.ball 0 (2 * r j) ∧
        HolderOnWith (K j) (β j) (g j) (holderBaseBall hΩ_hold.one_le_dim (10 * r j)) ∧
        g j 0 = 0 ∧
        Φ j '' (U j ∩ Ω) = holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) 0 ∧
        (∀ s ∈ Set.Icc 0 (10 * r j),
          IsPseudoconvex (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) s)) ∧
        ContDiff ℝ 2 (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U' j ∧
        (∀ z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧ (∀ z ∈ closure (U'' j), χ j z = 1)) ∧
      (∀ j, ∀ s ∈ Set.Icc 0 (r j), ∀ t ∈ Set.Ioo 0 t₀,
        t ^ γ ≤ holderRelShiftGap hΩ_hold.one_le_dim (r j) (g j) s t ∧
          holderRelShiftGap hΩ_hold.one_le_dim (r j) (g j) s t ≤ t) ∧
      (∀ j, ∀ t ∈ Set.Ioo 0 t₀, ∀ z ∈ U' j ∩ Ω, Metric.infDist z (frontier Ω) < δ₀ →
        (0 < Metric.infDist (Φ j z)
            (frontier (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) t)) ∧
          Metric.infDist (Φ j z)
            (frontier (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) t)) < Real.exp (-1)) ∧
        0 ≤ Real.log (-Real.log (Metric.infDist (Φ j z)
              (frontier (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) t)))) -
            Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ∧
        Real.log (-Real.log (Metric.infDist (Φ j z)
            (frontier (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) t)))) -
          Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤ C₃ ∧
        Real.log (-Real.log (Metric.infDist (Φ j z)
            (frontier (holderGraphDomain hΩ_hold.one_le_dim (r j) (g j) t)))) ≤
          Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) + Real.log 2) := by
  classical
  let hn : 1 ≤ n := hΩ_hold.one_le_dim
  have hΩ_open : IsOpen Ω := hΩ_psc.isOpen
  have hΩ_proper : Ω ≠ Set.univ := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin n))
    let M : ℝ := max 1 (R + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    intro huniv
    have hmem : (M : ℂ) • imagNormal hn ∈ Metric.ball 0 R := hR (huniv ▸ mem_univ _)
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
      norm_imagNormal, mul_one] at hmem
    linarith [le_max_right 1 (R + 1)]
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_isOpen_of_nonempty_of_ne_univ hΩ_open hΩ_ne hΩ_proper
  have hfr_cpt : IsCompact (frontier Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hall_charts : ∀ q : frontier Ω,
      ∃ (U U' U'' : Set (EuclideanSpace ℂ (Fin n)))
        (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
        (r c δ : ℝ) (K β : ℝ≥0) (g χ : EuclideanSpace ℂ (Fin n) → ℝ),
        q.1 ∈ U'' ∧ IsOpen U'' ∧ IsOpen U' ∧ IsOpen U ∧
        IsCompact (closure U'') ∧ closure U'' ⊆ U' ∧
        IsCompact (closure U') ∧ closure U' ⊆ U ∧ U' ⊆ U ∧
        0 < r ∧ 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧ 0 < β ∧ β < 1 ∧
        IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ q.1 = 0 ∧
        Φ '' U' = Metric.ball 0 (2 * r) ∧
        HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
        Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0 ∧
        (∀ s ∈ Set.Icc 0 (10 * r), IsPseudoconvex (holderGraphDomain hn r g s)) ∧
        ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U' ∧
        (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ closure U'', χ z = 1) ∧
        (∀ z ∈ U' ∩ Ω, Metric.infDist z (frontier Ω) < δ →
          c * Metric.infDist z (frontier Ω) ≤
            Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ∧
          Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g 0)) ≤
            Metric.infDist z (frontier Ω)) := fun ⟨q, hq⟩ ↦ by
    obtain ⟨hn', _, hch⟩ := hasHolderBoundary_iff.mp hΩ_hold
    have hhn_eq : hn' = hn := Subsingleton.elim _ _
    subst hhn_eq
    obtain ⟨U₀, Φ₀, r₀, K₀, β, g₀, hU₀, hqU₀, hr₀, hβ0, hβ1, hΦ₀, hΦ₀q, hg₀, hg₀0, hEq₀⟩ :=
      hch q hq
    obtain ⟨U, U', U'', Φ, r, c, δ, K, g, χ, hrest⟩ :=
      exists_normalized_holderBoundary_chart hΩ_psc hq hU₀ hqU₀ hr₀ hβ0 hβ1 hΦ₀ hΦ₀q hg₀ hg₀0 hEq₀
    obtain ⟨hqU'', hU''o, hU'o, hUo, hc1, hsub1, hc2, hsub2, hsub3, hr, hc0, hc_le1, hδ,
      hrest2⟩ := hrest
    exact ⟨U, U', U'', Φ, r, c, δ, K, β, g, χ, hqU'', hU''o, hU'o, hUo, hc1, hsub1, hc2, hsub2,
      hsub3, hr, hc0, hc_le1, hδ, hβ0, hβ1, hrest2⟩
  choose U_q U'_q U''_q Φ_q r_q c_q δ_q K_q β_q g_q χ_q hspec_q using hall_charts
  obtain ⟨S, hS_cov⟩ := hfr_cpt.elim_finite_subcover U''_q (fun q ↦ (hspec_q q).2.1)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (hspec_q ⟨x, hx⟩).1⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hfr_ne
    obtain ⟨q₀, hq₀⟩ := mem_iUnion₂.mp (hS_cov hx₀)
    exact ⟨q₀, hq₀.1⟩
  let m : ℕ := S.card
  have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hS_ne
  let e : Fin m ≃ S := (S.equivFin).symm
  let idx : Fin m → frontier Ω := fun j ↦ (e j).1
  have hU''_cov : frontier Ω ⊆ ⋃ j : Fin m, U''_q (idx j) := fun x hx ↦ by
    obtain ⟨q, hqS, hxq⟩ := mem_iUnion₂.mp (hS_cov hx)
    exact mem_iUnion.mpr ⟨e.symm ⟨q, hqS⟩, by simpa [idx] using hxq⟩
  obtain ⟨δ_cov, hδ_cov_pos, hδ_cov_sub⟩ := hfr_cpt.exists_thickening_subset_open
    (isOpen_iUnion fun j : Fin m ↦ (hspec_q (idx j)).2.1) hU''_cov
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le zero_lt_one hm_pos⟩, Finset.mem_univ _⟩
  let γ : ℝ := Finset.univ.sup' hfin_ne fun j ↦ 2 / (β_q (idx j) : ℝ)
  have hγ_ge : ∀ j : Fin m, 2 / (β_q (idx j) : ℝ) ≤ γ :=
    fun j ↦ Finset.le_sup' (fun i ↦ 2 / (β_q (idx i) : ℝ)) (Finset.mem_univ j)
  have hγ_gt1 : 1 < γ := by
    let j₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hm_pos⟩
    have hβ0 : 0 < (β_q (idx j₀) : ℝ) :=
      NNReal.coe_pos.mpr (hspec_q (idx j₀)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hβ1 : (β_q (idx j₀) : ℝ) < 1 := by
      exact_mod_cast (hspec_q (idx j₀)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 2 < 2 / (β_q (idx j₀) : ℝ) := (lt_div_iff₀ hβ0).mpr (by linarith)
    linarith [hγ_ge j₀]
  let c_min : ℝ := Finset.univ.inf' hfin_ne fun j ↦ c_q (idx j)
  have hc_min_le : ∀ j : Fin m, c_min ≤ c_q (idx j) :=
    fun j ↦ Finset.inf'_le (fun i ↦ c_q (idx i)) (Finset.mem_univ j)
  have hc_min_pos : 0 < c_min :=
    (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦
      (hspec_q (idx j)).2.2.2.2.2.2.2.2.2.2.1
  have hc_min_le1 : c_min ≤ 1 := by
    let j₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hm_pos⟩
    exact (hc_min_le j₀).trans (hspec_q (idx j₀)).2.2.2.2.2.2.2.2.2.2.2.1
  have hshift_j : ∀ j : Fin m, ∃ t_j : ℝ, 0 < t_j ∧ t_j ≤ r_q (idx j) ∧
      (∀ s ∈ Set.Icc 0 (r_q (idx j)), ∀ t ∈ Set.Ioo 0 t_j,
        t ^ γ ≤ holderRelShiftGap hn (r_q (idx j)) (g_q (idx j)) s t ∧
          holderRelShiftGap hn (r_q (idx j)) (g_q (idx j)) s t ≤ t) ∧
      (∀ s ∈ Set.Icc 0 (r_q (idx j)), ∀ t ∈ Set.Ioo 0 t_j,
        ∀ w ∈ holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) s ∩
          Metric.ball 0 (2 * r_q (idx j)),
          Metric.infDist w (frontier (holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) s)) +
            t ^ γ ≤
            Metric.infDist w (frontier (holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) (s + t))) ∧
          Metric.infDist w (frontier (holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) (s + t))) ≤
            Metric.infDist w (frontier (holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) s)) + t) :=
    fun j ↦ by
      have hj := hspec_q (idx j)
      have hrj : 0 < r_q (idx j) := hj.2.2.2.2.2.2.2.2.2.1
      have hβ0 : 0 < β_q (idx j) := hj.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hβ1 : β_q (idx j) < 1 := hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgj := hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgj0 := hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨t₁, ht₁_pos, ht₁_le, hgap⟩ :=
        holderRelShiftGap_bounds hrj hβ0 hβ1 hgj hgj0 (hγ_ge j)
      obtain ⟨t₂, ht₂_pos, ht₂_le, hdist⟩ :=
        infDist_holderGraphDomain_rpow_bounds hrj hβ0 hβ1 hgj hgj0 (hγ_ge j)
      exact ⟨min t₁ t₂, lt_min ht₁_pos ht₂_pos, (min_le_left _ _).trans ht₁_le,
        fun s hs t ht ↦ hgap s hs t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
        fun s hs t ht w hw ↦ hdist s hs t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ w hw⟩
  choose t_j ht_j_spec using hshift_j
  let B_thresh : ℝ := min (c_min / 2 ^ γ) (min c_min (Real.exp (-1)))
  have hB_pos : 0 < B_thresh :=
    lt_min (div_pos hc_min_pos (Real.rpow_pos_of_pos two_pos γ))
      (lt_min hc_min_pos (Real.exp_pos (-1)))
  let t₀ : ℝ := min (min (1 / 2) (B_thresh / 3))
    (Finset.univ.inf' hfin_ne fun j ↦ t_j j)
  have ht₀_pos : 0 < t₀ :=
    lt_min (lt_min (by norm_num) (by positivity))
      ((Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ (ht_j_spec j).1)
  have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have ht₀_B : t₀ ≤ B_thresh / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have ht₀_rpow_le : t₀ ^ γ ≤ t₀ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_lt1.le hγ_gt1.le
  let δ₀ : ℝ := min (B_thresh / 3)
    (min δ_cov (Finset.univ.inf' hfin_ne fun j ↦ δ_q (idx j)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (by positivity)
      (lt_min hδ_cov_pos
        ((Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦
          (hspec_q (idx j)).2.2.2.2.2.2.2.2.2.2.2.2.1))
  have hδ₀_B : δ₀ ≤ B_thresh / 3 := min_le_left _ _
  have hsum1_lt : δ₀ + t₀ < B_thresh := by linarith
  have hsum2_lt : δ₀ + t₀ ^ γ < B_thresh := by linarith
  let C₃ : ℝ := Real.log (γ + 1)
  have hC₃_pos : 0 < C₃ := Real.log_pos (by linarith)
  refine ⟨m, hm_pos, fun j ↦ (idx j).1, fun j ↦ U_q (idx j), fun j ↦ U'_q (idx j),
    fun j ↦ U''_q (idx j), fun j ↦ Φ_q (idx j), fun j ↦ r_q (idx j),
    fun j ↦ K_q (idx j), fun j ↦ β_q (idx j), fun j ↦ g_q (idx j), fun j ↦ χ_q (idx j),
    γ, t₀, δ₀, C₃, hγ_gt1, ht₀_pos, hδ₀_pos, hC₃_pos,
    hsum1_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
    hsum2_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
    hU''_cov, ?_, ?_, ?_, ?_⟩
  · intro z _ hz_dist
    have hz_cov : Metric.infDist z (frontier Ω) < δ_cov :=
      hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨q, hq_fr, hzq⟩ := (Metric.infDist_lt_iff hfr_ne).mp hz_cov
    have hz_th : z ∈ Metric.thickening δ_cov (frontier Ω) := by
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      exact ⟨q, hq_fr, by rw [edist_dist]; exact ENNReal.ofReal_lt_ofReal_iff hδ_cov_pos |>.mpr hzq⟩
    exact mem_iUnion.mp (hδ_cov_sub hz_th)
  · intro j
    have hj := hspec_q (idx j)
    obtain ⟨hp_in, hU''o, hU'o, hUo, hc1, hsub1, hc2, hsub2, hsub3, hrj, _, _, _,
      hβ0, hβ1, hΦj, hΦjp, hΦjU', hgj, hgj0, hEqj, hpscj, hχcd, hχsupp, hχts, hχ01, hχ1, _⟩ := hj
    have ht₀_tj : t₀ ≤ t_j j :=
      (min_le_right _ _).trans (Finset.inf'_le (fun i ↦ t_j i) (Finset.mem_univ j))
    exact ⟨(idx j).2, hp_in, hU''o, hU'o, hUo, hc1, hsub1, hc2, hsub2, hsub3, hrj,
      ht₀_tj.trans (ht_j_spec j).2.1, hβ0, hβ1, hγ_ge j, hΦj, hΦjp, hΦjU', hgj, hgj0, hEqj,
      hpscj, hχcd, hχsupp, hχts, hχ01, hχ1⟩
  · intro j s hs t ht
    have ht₀_tj : t₀ ≤ t_j j :=
      (min_le_right _ _).trans (Finset.inf'_le (fun i ↦ t_j i) (Finset.mem_univ j))
    exact (ht_j_spec j).2.2.1 s hs t ⟨ht.1, ht.2.trans_le ht₀_tj⟩
  · intro j t ht z hz hd_lt
    have hj := hspec_q (idx j)
    obtain ⟨_, _, _, _, _, _, _, _, hU'_sub_U, hrj, _, _, _, _, _, _, _, hΦjU', _, _,
      hEqj, _, _, _, _, _, _, hcomp_d⟩ := hj
    have hδ₀_δj : δ₀ ≤ δ_q (idx j) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.inf'_le (fun i ↦ δ_q (idx i)) (Finset.mem_univ j)))
    obtain ⟨hd_low_j, hd_high_j⟩ := hcomp_d z hz (hd_lt.trans_le hδ₀_δj)
    have hd_low : c_min * Metric.infDist z (frontier Ω) ≤
        Metric.infDist (Φ_q (idx j) z)
          (frontier (holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) 0)) :=
      (mul_le_mul_of_nonneg_right (hc_min_le j) Metric.infDist_nonneg).trans hd_low_j
    have hΦz_mem : Φ_q (idx j) z ∈
        holderGraphDomain hn (r_q (idx j)) (g_q (idx j)) 0 ∩
          Metric.ball 0 (2 * r_q (idx j)) := by
      refine ⟨?_, ?_⟩
      · rw [← hEqj]
        exact ⟨z, ⟨hU'_sub_U hz.1, hz.2⟩, rfl⟩
      · rw [← hΦjU']
        exact ⟨z, hz.1, rfl⟩
    have ht₀_tj : t₀ ≤ t_j j :=
      (min_le_right _ _).trans (Finset.inf'_le (fun i ↦ t_j i) (Finset.mem_univ j))
    obtain ⟨hsh_low, hsh_high⟩ :=
      (ht_j_spec j).2.2.2 0 ⟨le_rfl, hrj.le⟩ t ⟨ht.1, ht.2.trans_le ht₀_tj⟩ (Φ_q (idx j) z) hΦz_mem
    rw [zero_add] at hsh_low hsh_high
    have ht_rpow_lt : t ^ γ < t₀ ^ γ := Real.rpow_lt_rpow ht.1.le ht.2 (by linarith)
    have hs1 : Metric.infDist z (frontier Ω) + t < min (c_min / 2 ^ γ) (Real.exp (-1)) := by
      have hB1 : B_thresh ≤ min (c_min / 2 ^ γ) (Real.exp (-1)) :=
        min_le_min (le_rfl) (min_le_right _ _)
      linarith [ht.2]
    have hs2 : Metric.infDist z (frontier Ω) + t ^ γ < min c_min (Real.exp (-1)) := by
      have hB2 : B_thresh ≤ min c_min (Real.exp (-1)) := min_le_right _ _
      linarith
    exact log_neg_log_holderGraphDomain_sub_bounds hγ_gt1 hc_min_pos hc_min_le1 ht.1
      hd_low hd_high_j hsh_low hsh_high hs1 hs2

end NormalizedBoundaryCover

end Papers.arxiv_2402_05047
