module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16960.ConformalBoundaryDistance
public import Papers.arxiv_2407_16960.IsothermalNormalVariation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cheng--Yau Conformal Gradient Estimate on Axisymmetric Vacuum Quotient Surfaces

This module combines the boundary-circle conformal distance (`ConformalBoundaryDistance`) and the
2D isothermal normal variation inequality (`IsothermalNormalVariation`) to prove the interior
Cheng--Yau maximum principle (`le_const_div_distBdy_sq_of_driftLaplacian_ge_sq`) on the quotient
2-manifold $(S = S^1_L \times \mathbb{R}^+, q = e^{2\gamma}(dz^2 + d\rho^2))$: any smooth
function $\psi \ge 0$ on $\mathbb{R} \times (0, \infty)$ satisfying
$c_0 \psi^2 \le e^{-2\gamma} L_{\mathrm{cyl}} \psi$ ($c_0 > 0$) obeys
$$\psi(z, \rho) \le \frac{32 / c_0}{(\mathrm{distBdy}\; bh\; z\; \rho)^2}.$$
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_16960

open Filter MeasureTheory Real Set Topology
open scoped ContDiff Topology

namespace PeriodicStationaryAxisymmetricBlackHole

/-- Case 1 ($d(q_0) = 0$) of the interior Cheng--Yau maximum principle on `{q | d q ≤ r₁}`. -/
private theorem chengYau_case_zero
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {ψ : ℝ → ℝ → ℝ} (hψ_smooth : ContDiffOn ℝ ∞ (Function.uncurry ψ) (univ ×ˢ Ioi 0))
    (hψ_nonneg : ∀ z ρ, 0 < ρ → 0 ≤ ψ z ρ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hψ_sub : ∀ z ρ, 0 < ρ →
      c₀ * ψ z ρ ^ 2 ≤ exp (-2 * bh.gamma z ρ) * cylindricalDriftLaplacian ψ z ρ)
    {γ_hat : ℝ × ℝ → ℝ} (hγ_hat_smooth : ContDiff ℝ ∞ γ_hat)
    {U₁ : Set (ℝ × ℝ)} (hγ_hat_eq_U₁ : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2)
    {d : ℝ × ℝ → ℝ} (hd_nn : ∀ q, 0 ≤ d q)
    (hd_tri : ∀ (c : ℝ → ℝ × ℝ) {a b : ℝ}, ContDiff ℝ 1 c → a ≤ b →
      d (c b) ≤ d (c a) +
        ∫ s in a..b, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2))
    {z₀ ρ₀ r₁ : ℝ} (hr₁ : 0 < r₁)
    {q₀ : ℝ × ℝ} (hq₀_U1 : q₀ ∈ U₁) (hq₀_ρ : 0 < q₀.2)
    (hψ_q0_pos : 0 < ψ q₀.1 q₀.2)
    (hq₀_max : ∀ q : ℝ × ℝ, d q ≤ r₁ →
      (r₁ ^ 2 - d q ^ 2) ^ 2 * ψ q.1 q.2 ≤ (r₁ ^ 2 - d q₀ ^ 2) ^ 2 * ψ q₀.1 q₀.2)
    (hd_p0 : d (z₀, ρ₀) = 0) (hr₀_zero : 0 = d q₀) :
    ψ z₀ ρ₀ ≤ (32 / c₀) / r₁ ^ 2 := by
  let G_obj : ℝ × ℝ → ℝ := fun q ↦ (r₁ ^ 2 - d q ^ 2) ^ 2 * ψ q.1 q.2
  have hG_p0 : G_obj (z₀, ρ₀) = r₁ ^ 4 * ψ z₀ ρ₀ := by
    dsimp only [G_obj]; rw [hd_p0]; ring
  have hG_q0_eq : G_obj q₀ = r₁ ^ 4 * ψ q₀.1 q₀.2 := by
    dsimp only [G_obj]; rw [← hr₀_zero]; ring
  have h_ray_bound : ∀ (dx dy : ℝ), dx ^ 2 + dy ^ 2 = 1 →
      r₁ ^ 4 * exp (-2 * bh.gamma q₀.1 q₀.2) *
        (partialZZ ψ q₀.1 q₀.2 * dx ^ 2 + 2 * partialZR ψ q₀.1 q₀.2 * dx * dy +
          partialRR ψ q₀.1 q₀.2 * dy ^ 2) ≤ 16 * r₁ ^ 2 * ψ q₀.1 q₀.2 ∧
      partialZ ψ q₀.1 q₀.2 * dx + partialR ψ q₀.1 q₀.2 * dy = 0 := fun dx dy hdir ↦ by
    let em := exp (-bh.gamma q₀.1 q₀.2)
    let β : ℝ → ℝ × ℝ := fun u ↦ (q₀.1 + u * (em * dx), q₀.2 + u * (em * dy))
    have hβ0 : β 0 = q₀ := by simp [β]
    have hcont_exp : ContinuousAt (fun p : ℝ × ℝ ↦ exp (γ_hat p - γ_hat q₀)) q₀ :=
      (Real.continuous_exp.comp (hγ_hat_smooth.continuous.sub continuous_const)).continuousAt
    have hlt2 : exp (γ_hat q₀ - γ_hat q₀) < 2 := by rw [sub_self, Real.exp_zero]; norm_num
    obtain ⟨δ_q, hδ_q, hball_q⟩ := Metric.eventually_nhds_iff.mp
      (hcont_exp.eventually (gt_mem_nhds hlt2))
    have hβ_cont : Continuous β := by fun_prop
    have h_d_le : ∀ᶠ u in 𝓝 (0 : ℝ), d (β u) ≤ 2 * |u| ∧ d (β u) ≤ r₁ := by
      have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), dist (β u) q₀ < δ_q := by
        have ht := (hβ_cont.continuousAt (x := (0 : ℝ))).tendsto
        rw [hβ0, Metric.tendsto_nhds] at ht
        exact ht δ_q hδ_q
      filter_upwards [h1, Ioo_mem_nhds (neg_lt_zero.mpr (half_pos hr₁)) (half_pos hr₁)]
        with u hu_dist hu_r1
      have hd_u : d (β u) ≤ 2 * |u| := by
        let seg : ℝ → ℝ × ℝ := fun t ↦ (q₀.1 + t * u * (em * dx), q₀.2 + t * u * (em * dy))
        have hseg_cd : ContDiff ℝ 1 seg := by fun_prop
        have hseg0 : seg 0 = q₀ := by simp [seg]
        have hseg1 : seg 1 = β u := by simp [seg, β]
        have htri := hd_tri seg hseg_cd zero_le_one
        rw [hseg0, hseg1, ← hr₀_zero, zero_add] at htri
        refine htri.trans ?_
        calc (∫ s in (0 : ℝ)..1, exp (γ_hat (seg s)) *
              Real.sqrt (deriv (Prod.fst ∘ seg) s ^ 2 + deriv (Prod.snd ∘ seg) s ^ 2))
            ≤ ∫ _ in (0 : ℝ)..1, 2 * |u| := by
              refine intervalIntegral.integral_mono_on zero_le_one
                (((Real.continuous_exp.comp
                  (hγ_hat_smooth.continuous.comp hseg_cd.continuous)).mul
                    (Real.continuous_sqrt.comp
                      ((((contDiff_fst.comp hseg_cd).continuous_deriv le_rfl).pow 2).add
                        (((contDiff_snd.comp hseg_cd).continuous_deriv le_rfl).pow 2))))
                  |>.continuousOn.congr (fun _ _ ↦ rfl) |>.intervalIntegrable_of_Icc zero_le_one)
                intervalIntegrable_const fun s hs ↦ ?_
              have hd1 : deriv (Prod.fst ∘ seg) s = u * (em * dx) := by
                have hd : HasDerivAt (fun t ↦ q₀.1 + t * u * (em * dx)) (u * (em * dx)) s :=
                  ((hasDerivAt_const s q₀.1).fun_add
                    (((hasDerivAt_id s).mul_const u).mul_const (em * dx))).congr_deriv (by ring)
                exact hd.deriv
              have hd2 : deriv (Prod.snd ∘ seg) s = u * (em * dy) := by
                have hd : HasDerivAt (fun t ↦ q₀.2 + t * u * (em * dy)) (u * (em * dy)) s :=
                  ((hasDerivAt_const s q₀.2).fun_add
                    (((hasDerivAt_id s).mul_const u).mul_const (em * dy))).congr_deriv (by ring)
                exact hd.deriv
              rw [hd1, hd2]
              have hsq : (u * (em * dx)) ^ 2 + (u * (em * dy)) ^ 2 =
                  (u * em) ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
              rw [hsq, hdir, mul_one, Real.sqrt_sq_eq_abs, abs_mul,
                abs_of_pos (exp_pos _)]
              have hs_dist : dist (seg s) q₀ < δ_q := by
                have h_eq1 : (seg s).1 - q₀.1 = s * ((β u).1 - q₀.1) := by
                  dsimp only [seg, β]; ring
                have h_eq2 : (seg s).2 - q₀.2 = s * ((β u).2 - q₀.2) := by
                  dsimp only [seg, β]; ring
                rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hu_dist ⊢
                rw [h_eq1, h_eq2, abs_mul, abs_mul, abs_of_nonneg hs.1]
                exact max_lt
                  (lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2)
                    ((le_max_left _ _).trans_lt hu_dist))
                  (lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2)
                    ((le_max_right _ _).trans_lt hu_dist))
              have hexp_le : exp (γ_hat (seg s)) ≤ 2 * exp (bh.gamma q₀.1 q₀.2) := by
                have hlt := hball_q hs_dist
                rw [hγ_hat_eq_U₁ q₀ hq₀_U1, sub_eq_add_neg, Real.exp_add] at hlt
                have := mul_lt_mul_of_pos_right hlt (exp_pos (bh.gamma q₀.1 q₀.2))
                rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
                exact this.le
              have hem_mul : exp (bh.gamma q₀.1 q₀.2) * em = 1 := by
                dsimp only [em]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              calc exp (γ_hat (seg s)) * (|u| * em)
                  ≤ (2 * exp (bh.gamma q₀.1 q₀.2)) * (|u| * em) :=
                    mul_le_mul_of_nonneg_right hexp_le
                      (mul_nonneg (abs_nonneg u) (exp_pos _).le)
                _ = 2 * |u| * (exp (bh.gamma q₀.1 q₀.2) * em) := by ring
                _ = 2 * |u| := by rw [hem_mul, mul_one]
          _ = 2 * |u| := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      refine ⟨hd_u, ?_⟩
      have habs_u : |u| < r₁ / 2 := abs_lt.mpr hu_r1
      linarith
    let g_ray : ℝ → ℝ := fun u ↦ (r₁ ^ 2 - 4 * u ^ 2) ^ 2 * ψ (β u).1 (β u).2
    have hloc_max : IsLocalMax g_ray 0 := by
      filter_upwards [h_d_le, Ioo_mem_nhds (neg_lt_zero.mpr (half_pos hr₁)) (half_pos hr₁),
        (contDiff_snd.comp
          (by fun_prop : ContDiff ℝ 2 β)).continuous.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (hβ0.symm ▸ hq₀_ρ))] with u ⟨hdu, hdu_r1⟩ hu_r1 hu_pos
      have h4u_le : d (β u) ^ 2 ≤ 4 * u ^ 2 := by
        have := pow_le_pow_left₀ (hd_nn (β u)) hdu 2
        rwa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      have h4u_r1 : 0 ≤ r₁ ^ 2 - 4 * u ^ 2 := by
        have habs : |u| < r₁ / 2 := abs_lt.mpr hu_r1
        have := sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hr₁)] : |u| < |r₁ / 2|)
        linarith
      have hphi_le : (r₁ ^ 2 - 4 * u ^ 2) ^ 2 ≤ (r₁ ^ 2 - d (β u) ^ 2) ^ 2 :=
        pow_le_pow_left₀ h4u_r1 (by linarith) 2
      calc g_ray u
          ≤ (r₁ ^ 2 - d (β u) ^ 2) ^ 2 * ψ (β u).1 (β u).2 :=
            mul_le_mul_of_nonneg_right hphi_le (hψ_nonneg _ _ hu_pos)
        _ = G_obj (β u) := rfl
        _ ≤ G_obj q₀ := hq₀_max (β u) hdu_r1
        _ = g_ray 0 := by
            dsimp only [g_ray]
            rw [hβ0, hG_q0_eq]; ring
    have hβ_c2 : ContDiff ℝ 2 β := by fun_prop
    have hd_β1 : deriv (Prod.fst ∘ β) 0 = em * dx := by
      have hd : HasDerivAt (fun u ↦ q₀.1 + u * (em * dx)) (em * dx) 0 :=
        ((hasDerivAt_const (0 : ℝ) q₀.1).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (em * dx))).congr_deriv (by ring)
      exact hd.deriv
    have hd_β2 : deriv (Prod.snd ∘ β) 0 = em * dy := by
      have hd : HasDerivAt (fun u ↦ q₀.2 + u * (em * dy)) (em * dy) 0 :=
        ((hasDerivAt_const (0 : ℝ) q₀.2).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (em * dy))).congr_deriv (by ring)
      exact hd.deriv
    have hdd_β1 : deriv (deriv (Prod.fst ∘ β)) 0 = 0 := by
      have hdeq : deriv (Prod.fst ∘ β) = fun _ ↦ em * dx := funext fun u ↦ by
        have hd : HasDerivAt (fun s ↦ q₀.1 + s * (em * dx)) (em * dx) u :=
          ((hasDerivAt_const u q₀.1).fun_add
            ((hasDerivAt_id u).mul_const (em * dx))).congr_deriv (by ring)
        exact hd.deriv
      rw [hdeq, deriv_const]
    have hdd_β2 : deriv (deriv (Prod.snd ∘ β)) 0 = 0 := by
      have hdeq : deriv (Prod.snd ∘ β) = fun _ ↦ em * dy := funext fun u ↦ by
        have hd : HasDerivAt (fun s ↦ q₀.2 + s * (em * dy)) (em * dy) u :=
          ((hasDerivAt_const u q₀.2).fun_add
            ((hasDerivAt_id u).mul_const (em * dy))).congr_deriv (by ring)
        exact hd.deriv
      rw [hdeq, deriv_const]
    obtain ⟨hd_ψ1, hd_ψ2⟩ := hasDerivAt_first_and_second_along_curve hψ_smooth hβ_c2
      (hβ0.symm ▸ hq₀_ρ)
    rw [hβ0, hd_β1, hd_β2] at hd_ψ1 hd_ψ2
    rw [hdd_β1, hdd_β2, mul_zero, mul_zero, add_zero, add_zero] at hd_ψ2
    let P_poly : ℝ → ℝ := fun u ↦ (r₁ ^ 2 - 4 * u ^ 2) ^ 2
    have hP_d : ∀ u, HasDerivAt P_poly (-16 * u * (r₁ ^ 2 - 4 * u ^ 2)) u := fun u ↦ by
      have h1 : HasDerivAt (fun s ↦ r₁ ^ 2 - 4 * s ^ 2) (-8 * u) u :=
        ((hasDerivAt_const u (r₁ ^ 2)).fun_sub
          ((hasDerivAt_pow 2 u).const_mul 4)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact (h1.fun_pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hP_d2 : HasDerivAt (deriv P_poly) (-16 * r₁ ^ 2) 0 := by
      have hdeq : deriv P_poly = fun u ↦ -16 * u * r₁ ^ 2 + 64 * u ^ 3 := funext fun u ↦
        (hP_d u).deriv.trans (by ring)
      rw [hdeq]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul (-16)).mul_const (r₁ ^ 2)).fun_add
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 64)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, zero_pow two_ne_zero]; ring)
    have hg_d1 : HasDerivAt g_ray
        (r₁ ^ 4 * em * (partialZ ψ q₀.1 q₀.2 * dx + partialR ψ q₀.1 q₀.2 * dy)) 0 :=
      ((hP_d 0).fun_mul hd_ψ1).congr_deriv
        (by dsimp only [P_poly]; rw [hβ0]; ring)
    have hg_d2 : HasDerivAt (deriv g_ray)
        (-16 * r₁ ^ 2 * ψ q₀.1 q₀.2 +
          r₁ ^ 4 * em ^ 2 * (partialZZ ψ q₀.1 q₀.2 * dx ^ 2 +
            2 * partialZR ψ q₀.1 q₀.2 * dx * dy + partialRR ψ q₀.1 q₀.2 * dy ^ 2)) 0 := by
      have hev_dg : deriv g_ray =ᶠ[𝓝 (0 : ℝ)]
          fun u ↦ deriv P_poly u * ψ (β u).1 (β u).2 +
            P_poly u * deriv (fun s ↦ ψ (β s).1 (β s).2) u := by
        filter_upwards [(contDiff_snd.comp hβ_c2).continuous.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (hβ0.symm ▸ hq₀_ρ))] with u hu_pos
        have hψ_diff : DifferentiableAt ℝ (fun s ↦ ψ (β s).1 (β s).2) u :=
          ((hψ_smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
            ⟨trivial, hu_pos⟩)).differentiableAt (by simp)).comp u
            (hβ_c2.differentiable (by norm_num) u)
        exact ((hP_d u).differentiableAt.hasDerivAt.fun_mul hψ_diff.hasDerivAt).deriv
      have hd_prod := ((hP_d2.fun_mul hd_ψ1).fun_add
        ((hP_d 0).fun_mul hd_ψ2)).congr_of_eventuallyEq hev_dg
      refine hd_prod.congr_deriv ?_
      rw [hβ0, (hP_d 0).deriv]
      dsimp only [P_poly]; ring
    obtain ⟨h1_eq, h2_le⟩ := first_and_second_deriv_of_isLocalMax_zero hloc_max hg_d1 hg_d2
    have hem_sq : em ^ 2 = exp (-2 * bh.gamma q₀.1 q₀.2) := by
      dsimp only [em]; rw [← Real.exp_nat_mul, Nat.cast_ofNat]; ring_nf
    have h_first : partialZ ψ q₀.1 q₀.2 * dx + partialR ψ q₀.1 q₀.2 * dy = 0 := by
      have hr1_ne : r₁ ^ 4 * em ≠ 0 := mul_ne_zero (pow_ne_zero 4 hr₁.ne') (exp_pos _).ne'
      exact (mul_eq_zero.mp h1_eq).resolve_left hr1_ne
    rw [hem_sq] at h2_le
    exact ⟨by linarith, h_first⟩
  obtain ⟨h_zz, _⟩ := h_ray_bound 1 0 (by norm_num)
  obtain ⟨h_rr, h_pr0⟩ := h_ray_bound 0 1 (by norm_num)
  simp only [one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero, zero_add]
    at h_zz h_rr h_pr0
  have hsub_q0 := hψ_sub q₀.1 q₀.2 hq₀_ρ
  rw [cylindricalDriftLaplacian_def, h_pr0, mul_zero, add_zero] at hsub_q0
  have hsum : r₁ ^ 4 * (c₀ * ψ q₀.1 q₀.2 ^ 2) ≤ 32 * r₁ ^ 2 * ψ q₀.1 q₀.2 := by
    have := mul_le_mul_of_nonneg_left hsub_q0 (pow_nonneg hr₁.le 4)
    linarith [h_zz, h_rr, this]
  have hprod_le : c₀ * (r₁ ^ 4 * ψ q₀.1 q₀.2) ≤ 32 * r₁ ^ 2 := by nlinarith [hψ_q0_pos]
  have hG_le : c₀ * (r₁ ^ 4 * ψ z₀ ρ₀) ≤ 32 * r₁ ^ 2 := by
    have h1 : G_obj (z₀, ρ₀) ≤ G_obj q₀ := hq₀_max (z₀, ρ₀) (hd_p0.trans_le hr₁.le)
    rw [hG_p0, hG_q0_eq] at h1
    exact (mul_le_mul_of_nonneg_left h1 hc₀.le).trans hprod_le
  rw [le_div_iff₀ (sq_pos_of_pos hr₁), le_div_iff₀' hc₀]
  nlinarith [sq_pos_of_pos hr₁, hG_le]

/-- Differentiability of the conformal energy $v \mapsto E(v)$ of the normal parabola family. -/
private lemma differentiable_normal_variation_energy
    {γ_hat : ℝ × ℝ → ℝ} (hγ_hat_smooth : ContDiff ℝ ∞ γ_hat)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) {σ : ℝ → ℝ × ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) :
    let zf := Prod.fst ∘ σ
    let rf := Prod.snd ∘ σ
    let φ_fn : ℝ → ℝ := fun s ↦ s / r₀
    let Ax := deriv (deriv zf) r₀
    let Ay := deriv (deriv rf) r₀
    let c_v : ℝ → ℝ → ℝ × ℝ := fun v s ↦
      (zf s + v * φ_fn s * (-deriv rf s) + (1 / 2 : ℝ) * v ^ 2 * φ_fn s * (-Ax),
       rf s + v * φ_fn s * deriv zf s + (1 / 2 : ℝ) * v ^ 2 * φ_fn s * (-Ay))
    Differentiable ℝ (fun v ↦
      ∫ s in (0 : ℝ)..r₀, (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s)) *
        (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2)) := by
  intro zf rf φ_fn Ax Ay c_v
  have hzf_cd_loc : ContDiff ℝ ∞ zf := contDiff_fst.comp hσ_smooth
  have hrf_cd_loc : ContDiff ℝ ∞ rf := contDiff_snd.comp hσ_smooth
  let L_E : ℝ → ℝ → ℝ := fun v s ↦ (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s)) *
    (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2)
  have hcv_s : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ c_v p.1 p.2) := by
    have hdzf_c := contDiff_deriv_infty hzf_cd_loc
    have hdrf_c := contDiff_deriv_infty hrf_cd_loc
    dsimp only [c_v, φ_fn]
    exact (((hzf_cd_loc.comp contDiff_snd).add
      ((contDiff_fst.mul (contDiff_snd.div_const r₀)).mul
        (hdrf_c.neg.comp contDiff_snd))).add
      ((((contDiff_const.mul (contDiff_fst.pow 2)).mul
        (contDiff_snd.div_const r₀)).mul contDiff_const))).prodMk
      (((hrf_cd_loc.comp contDiff_snd).add
        ((contDiff_fst.mul (contDiff_snd.div_const r₀)).mul
          (hdzf_c.comp contDiff_snd))).add
        ((((contDiff_const.mul (contDiff_fst.pow 2)).mul
          (contDiff_snd.div_const r₀)).mul contDiff_const)))
  have hd1_eq : ∀ v s, deriv (Prod.fst ∘ c_v v) s =
      deriv zf s + v * (r₀⁻¹ * (-deriv rf s) + (s / r₀) * deriv (fun t ↦ -deriv rf t) s) +
        (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * (-Ax) := fun v s ↦ by
    have hd_φ : HasDerivAt φ_fn r₀⁻¹ s := by
      simpa [φ_fn, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
    have hd : HasDerivAt
        (fun t ↦ zf t + v * φ_fn t * (-deriv rf t) + (1 / 2 : ℝ) * v ^ 2 * φ_fn t * (-Ax))
        (deriv zf s + v * (r₀⁻¹ * (-deriv rf s) + (s / r₀) * deriv (fun t ↦ -deriv rf t) s) +
          (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * (-Ax)) s :=
      (((hzf_cd_loc.differentiable (by simp) s).hasDerivAt.fun_add
        ((hd_φ.const_mul v).fun_mul
          (((contDiff_deriv_infty hrf_cd_loc).neg)
            |>.differentiable (by simp) s).hasDerivAt)).fun_add
        ((hd_φ.const_mul ((1 / 2 : ℝ) * v ^ 2)).mul_const (-Ax))).congr_deriv
        (by dsimp only [φ_fn]; ring)
    exact hd.deriv
  have hd2_eq : ∀ v s, deriv (Prod.snd ∘ c_v v) s =
      deriv rf s + v * (r₀⁻¹ * deriv zf s + (s / r₀) * deriv (deriv zf) s) +
        (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * (-Ay) := fun v s ↦ by
    have hd_φ : HasDerivAt φ_fn r₀⁻¹ s := by
      simpa [φ_fn, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
    have hd : HasDerivAt
        (fun t ↦ rf t + v * φ_fn t * deriv zf t + (1 / 2 : ℝ) * v ^ 2 * φ_fn t * (-Ay))
        (deriv rf s + v * (r₀⁻¹ * deriv zf s + (s / r₀) * deriv (deriv zf) s) +
          (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * (-Ay)) s :=
      (((hrf_cd_loc.differentiable (by simp) s).hasDerivAt.fun_add
        ((hd_φ.const_mul v).fun_mul
          ((contDiff_deriv_infty hzf_cd_loc)
            |>.differentiable (by simp) s).hasDerivAt)).fun_add
        ((hd_φ.const_mul ((1 / 2 : ℝ) * v ^ 2)).mul_const (-Ay))).congr_deriv
        (by dsimp only [φ_fn]; ring)
    exact hd.deriv
  have hLE_smooth : ContDiff ℝ ∞ (Function.uncurry L_E) := by
    have hdzf_c := contDiff_deriv_infty hzf_cd_loc
    have hdrf_c := contDiff_deriv_infty hrf_cd_loc
    have hddzf_c := contDiff_deriv_infty hdzf_c
    have hddrf_c := contDiff_deriv_infty hdrf_c.neg
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (Prod.fst ∘ c_v p.1) p.2) := by
      simp_rw [hd1_eq]
      exact ((hdzf_c.comp contDiff_snd).add
        (contDiff_fst.mul ((contDiff_const.mul (hdrf_c.neg.comp contDiff_snd)).add
          ((contDiff_snd.div_const r₀).mul (hddrf_c.comp contDiff_snd))))).add
        (((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_const).mul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (Prod.snd ∘ c_v p.1) p.2) := by
      simp_rw [hd2_eq]
      exact ((hdrf_c.comp contDiff_snd).add
        (contDiff_fst.mul ((contDiff_const.mul (hdzf_c.comp contDiff_snd)).add
          ((contDiff_snd.div_const r₀).mul (hddzf_c.comp contDiff_snd))))).add
        (((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_const).mul contDiff_const)
    exact (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (hγ_hat_smooth.comp hcv_s)))).mul ((h1.pow 2).add (h2.pow 2))
  intro v₀
  let L_E' : ℝ → ℝ → ℝ := fun v s ↦ fderiv ℝ (Function.uncurry L_E) (v, s) (1, 0)
  have hLE'_c : Continuous (Function.uncurry L_E') :=
    ((hLE_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  obtain ⟨pm, _, hpm⟩ := (isCompact_Icc (a := v₀ - 1) (b := v₀ + 1)).prod
    (isCompact_Icc (a := 0) (b := r₀)) |>.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr hr₀_pos.le))
      hLE'_c.norm.continuousOn
  have heq : (fun v ↦ ∫ s in (0 : ℝ)..r₀, L_E v s) =
      fun v ↦ ∫ s, L_E v s ∂(volume.restrict (Ioc 0 r₀)) :=
    funext fun _ ↦ intervalIntegral.integral_of_le hr₀_pos.le
  change DifferentiableAt ℝ (fun v ↦ ∫ s in (0 : ℝ)..r₀, L_E v s) v₀
  rw [heq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ ‖Function.uncurry L_E' pm‖)
    (Metric.ball_mem_nhds v₀ zero_lt_one)
    (Eventually.of_forall fun v ↦
      (hLE_smooth.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (((hLE_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hLE'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs v hv ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      exact hpm (show (v, s) ∈ Icc (v₀ - 1) (v₀ + 1) ×ˢ Icc 0 r₀ from
        ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hs.1.le, hs.2⟩))
    (integrableOn_const measure_Ioc_lt_top.ne)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s _ v _ ↦ ?_
      have hc : HasDerivAt (fun u : ℝ ↦ (u, s)) (1, 0) v :=
        (hasDerivAt_id v).prodMk (hasDerivAt_const v s)
      exact (hLE_smooth.differentiable (by simp) (v, s)).hasFDerivAt.comp_hasDerivAt v
        hc)).2.differentiableAt

/-- Case 2 ($0 < d(q_0) < r_1$) of the interior Cheng--Yau maximum principle on `{q | d q ≤ r₁}`. -/
private theorem chengYau_case_pos
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {ψ : ℝ → ℝ → ℝ} (hψ_smooth : ContDiffOn ℝ ∞ (Function.uncurry ψ) (univ ×ˢ Ioi 0))
    (hψ_nonneg : ∀ z ρ, 0 < ρ → 0 ≤ ψ z ρ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hψ_sub : ∀ z ρ, 0 < ρ →
      c₀ * ψ z ρ ^ 2 ≤ exp (-2 * bh.gamma z ρ) * cylindricalDriftLaplacian ψ z ρ)
    {γ_hat : ℝ × ℝ → ℝ} (hγ_hat_smooth : ContDiff ℝ ∞ γ_hat)
    {U₁ : Set (ℝ × ℝ)} (hU₁_open : IsOpen U₁) (hU₁_pos : ∀ p ∈ U₁, 0 < p.2)
    (hγ_hat_eq_U₁ : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2)
    {d : ℝ × ℝ → ℝ} (hd_nn : ∀ q, 0 ≤ d q)
    (hd_tri : ∀ (c : ℝ → ℝ × ℝ) {a b : ℝ}, ContDiff ℝ 1 c → a ≤ b →
      d (c b) ≤ d (c a) +
        ∫ s in a..b, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2))
    {z₀ ρ₀ r₁ : ℝ} (hball_in_U1 : ∀ q : ℝ × ℝ, d q ≤ r₁ → q ∈ U₁)
    (hd_p0 : d (z₀, ρ₀) = 0)
    (hr₁ : 0 < r₁)
    {q₀ : ℝ × ℝ} (hq₀_ρ : 0 < q₀.2) (hψ_q0_pos : 0 < ψ q₀.1 q₀.2)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt_r1 : r₀ < r₁)
    (hq₀_max : ∀ q : ℝ × ℝ, d q ≤ r₁ →
      (r₁ ^ 2 - d q ^ 2) ^ 2 * ψ q.1 q.2 ≤ (r₁ ^ 2 - r₀ ^ 2) ^ 2 * ψ q₀.1 q₀.2)
    {σ : ℝ → ℝ × ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = (z₀, ρ₀))
    (hσ_r0 : σ r₀ = q₀) (hσ_min : ∀ s ∈ Icc (0 : ℝ) r₀, d (σ s) = s)
    (hσ_le_s : ∀ s : ℝ, 0 ≤ s → d (σ s) ≤ s)
    (hσ_unit : ∀ s : ℝ, exp (2 * γ_hat (σ s)) *
      (deriv (Prod.fst ∘ σ) s ^ 2 + deriv (Prod.snd ∘ σ) s ^ 2) = 1) :
    ψ z₀ ρ₀ ≤ (32 / c₀) / r₁ ^ 2 := by
  have hσ_in_U1 : ∀ s ∈ Icc (0 : ℝ) r₀, σ s ∈ U₁ := fun s hs ↦
    hball_in_U1 (σ s) ((hσ_min s hs).le.trans (hs.2.trans hr₀_lt_r1.le))
  have hd_len_c : ∀ (c : ℝ → ℝ × ℝ), ContDiff ℝ 1 c →
      ∀ {r : ℝ}, 0 ≤ r → d (c 0) = 0 →
        d (c r) ≤ ∫ s in (0 : ℝ)..r, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2) :=
    fun c hc {r} hr hc0 ↦ by
      have h := hd_tri c hc hr
      rwa [hc0, zero_add] at h
  have hσ_ode := eulerLagrange_of_minimizing_unit_speed bh hγ_hat_smooth hU₁_open hU₁_pos
    hγ_hat_eq_U₁ hd_len_c hr₀_pos hσ_smooth hσ_in_U1
    (by rw [hσ0, hd_p0]) (hσ_min r₀ ⟨hr₀_pos.le, le_rfl⟩) hσ_unit
  let zf := Prod.fst ∘ σ
  let rf := Prod.snd ∘ σ
  let T0x := deriv zf r₀
  let T0y := deriv rf r₀
  let Ax := deriv (deriv zf) r₀
  let Ay := deriv (deriv rf) r₀
  let Δr := r₁ ^ 2 - r₀ ^ 2
  let φ_fn : ℝ → ℝ := fun s ↦ s / r₀
  let c_v : ℝ → ℝ → ℝ × ℝ := fun v s ↦
    (zf s + v * φ_fn s * (-deriv rf s) + (1 / 2 : ℝ) * v ^ 2 * φ_fn s * (-Ax),
     rf s + v * φ_fn s * deriv zf s + (1 / 2 : ℝ) * v ^ 2 * φ_fn s * (-Ay))
  have hE_diff_raw := differentiable_normal_variation_energy hγ_hat_smooth hr₀_pos hσ_smooth
  obtain ⟨E'', hE0_raw, hdE_0_raw, hd2E_0_raw, hE''_flog⟩ :=
    normal_variation_energy_bound bh hγ_hat_smooth hU₁_open hU₁_pos hγ_hat_eq_U₁ hr₀_pos
      hσ_smooth hσ_in_U1 hσ_unit hσ_ode
  set E_fn : ℝ → ℝ := fun v ↦
    ∫ s in (0 : ℝ)..r₀, (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s)) *
      (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2) with hE_fn_def
  have hE0 : E_fn 0 = r₀ / 2 := hE0_raw
  have hdE_0 : HasDerivAt E_fn 0 0 := hdE_0_raw
  have hd2E_0 : HasDerivAt (deriv E_fn) E'' 0 := hd2E_0_raw
  have hE_diff : Differentiable ℝ E_fn := hE_diff_raw
  have hΔr_pos : 0 < Δr := sub_pos.mpr (pow_lt_pow_left₀ hr₀_lt_r1 hr₀_pos.le two_ne_zero)
  -- (2a) Radial test curve `β(u) = σ(r₀ + u)` around `u = 0`
  let β : ℝ → ℝ × ℝ := fun u ↦ σ (r₀ + u)
  let g1 : ℝ → ℝ := fun u ↦ (r₁ ^ 2 - (r₀ + u) ^ 2) ^ 2 * ψ (β u).1 (β u).2
  have hg1_max : IsLocalMax g1 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) (sub_pos.mpr hr₀_lt_r1)]
      with u hu
    have hpos_ru : 0 < r₀ + u := by linarith [hu.1]
    have hlt_ru : r₀ + u < r₁ := by linarith [hu.2]
    have hd_β : d (β u) ≤ r₀ + u := hσ_le_s (r₀ + u) hpos_ru.le
    have hd_β_r1 : d (β u) ≤ r₁ := hd_β.trans hlt_ru.le
    have hβ_ρ : 0 < (β u).2 := hU₁_pos _ (hball_in_U1 (β u) hd_β_r1)
    have hsq_le : d (β u) ^ 2 ≤ (r₀ + u) ^ 2 := pow_le_pow_left₀ (hd_nn _) hd_β 2
    have hpos_diff : 0 ≤ r₁ ^ 2 - (r₀ + u) ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hpos_ru.le hlt_ru.le 2)
    have hphi_le : (r₁ ^ 2 - (r₀ + u) ^ 2) ^ 2 ≤ (r₁ ^ 2 - d (β u) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hpos_diff (by linarith) 2
    calc g1 u
        ≤ (r₁ ^ 2 - d (β u) ^ 2) ^ 2 * ψ (β u).1 (β u).2 :=
          mul_le_mul_of_nonneg_right hphi_le (hψ_nonneg _ _ hβ_ρ)
      _ ≤ (r₁ ^ 2 - r₀ ^ 2) ^ 2 * ψ q₀.1 q₀.2 := hq₀_max (β u) hd_β_r1
      _ = g1 0 := by dsimp only [g1, β]; rw [add_zero, hσ_r0]
  have hβ0 : β 0 = q₀ := by dsimp only [β]; rw [add_zero, hσ_r0]
  have hβ_c2 : ContDiff ℝ 2 β := (hσ_smooth.of_le (by simp)).comp (by fun_prop)
  have hzf_cd_loc : ContDiff ℝ ∞ zf := contDiff_fst.comp hσ_smooth
  have hrf_cd_loc : ContDiff ℝ ∞ rf := contDiff_snd.comp hσ_smooth
  have hd_β1 : deriv (Prod.fst ∘ β) 0 = T0x := by
    change deriv (fun s ↦ zf (r₀ + s)) 0 = deriv zf r₀
    have hd : HasDerivAt (fun s ↦ zf (r₀ + s)) (deriv zf (r₀ + 0) * 1) 0 :=
      (hzf_cd_loc.differentiable (by simp) (r₀ + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add r₀)
    simpa only [add_zero, mul_one] using hd.deriv
  have hd_β2 : deriv (Prod.snd ∘ β) 0 = T0y := by
    change deriv (fun s ↦ rf (r₀ + s)) 0 = deriv rf r₀
    have hd : HasDerivAt (fun s ↦ rf (r₀ + s)) (deriv rf (r₀ + 0) * 1) 0 :=
      (hrf_cd_loc.differentiable (by simp) (r₀ + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add r₀)
    simpa only [add_zero, mul_one] using hd.deriv
  have hdd_β1 : deriv (deriv (Prod.fst ∘ β)) 0 = Ax := by
    have hdeq : deriv (Prod.fst ∘ β) = fun u ↦ deriv zf (r₀ + u) := funext fun u ↦ by
      change deriv (fun s ↦ zf (r₀ + s)) u = deriv zf (r₀ + u)
      have hd : HasDerivAt (fun s ↦ zf (r₀ + s)) (deriv zf (r₀ + u) * 1) u :=
        (hzf_cd_loc.differentiable (by simp) (r₀ + u)).hasDerivAt.comp u
          ((hasDerivAt_id u).const_add r₀)
      simpa only [mul_one] using hd.deriv
    rw [hdeq]
    have hd2 : HasDerivAt (fun u ↦ deriv zf (r₀ + u)) (deriv (deriv zf) (r₀ + 0) * 1) 0 :=
      ((contDiff_deriv_infty hzf_cd_loc).differentiable (by simp) (r₀ + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add r₀)
    simpa only [add_zero, mul_one] using hd2.deriv
  have hdd_β2 : deriv (deriv (Prod.snd ∘ β)) 0 = Ay := by
    have hdeq : deriv (Prod.snd ∘ β) = fun u ↦ deriv rf (r₀ + u) := funext fun u ↦ by
      change deriv (fun s ↦ rf (r₀ + s)) u = deriv rf (r₀ + u)
      have hd : HasDerivAt (fun s ↦ rf (r₀ + s)) (deriv rf (r₀ + u) * 1) u :=
        (hrf_cd_loc.differentiable (by simp) (r₀ + u)).hasDerivAt.comp u
          ((hasDerivAt_id u).const_add r₀)
      simpa only [mul_one] using hd.deriv
    rw [hdeq]
    have hd2 : HasDerivAt (fun u ↦ deriv rf (r₀ + u)) (deriv (deriv rf) (r₀ + 0) * 1) 0 :=
      ((contDiff_deriv_infty hrf_cd_loc).differentiable (by simp) (r₀ + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add r₀)
    simpa only [add_zero, mul_one] using hd2.deriv
  obtain ⟨hd_ψβ1, hd_ψβ2⟩ := hasDerivAt_first_and_second_along_curve hψ_smooth hβ_c2
    (hβ0.symm ▸ hq₀_ρ)
  rw [hβ0, hd_β1, hd_β2] at hd_ψβ1 hd_ψβ2
  rw [hdd_β1, hdd_β2] at hd_ψβ2
  let P1 : ℝ → ℝ := fun u ↦ (r₁ ^ 2 - (r₀ + u) ^ 2) ^ 2
  have hP1_d : ∀ u, HasDerivAt P1 (-4 * (r₀ + u) * (r₁ ^ 2 - (r₀ + u) ^ 2)) u := fun u ↦ by
    have h1 : HasDerivAt (fun s ↦ r₁ ^ 2 - (r₀ + s) ^ 2) (-2 * (r₀ + u)) u :=
      ((hasDerivAt_const u (r₁ ^ 2)).fun_sub
        (((hasDerivAt_id u).const_add r₀).fun_pow 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring)
    exact (h1.fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hP1_d2 : HasDerivAt (deriv P1) (8 * r₀ ^ 2 - 4 * Δr) 0 := by
    have hdeq : deriv P1 = fun u ↦ -4 * r₁ ^ 2 * (r₀ + u) + 4 * (r₀ + u) ^ 3 := funext fun u ↦
      (hP1_d u).deriv.trans (by ring)
    rw [hdeq]
    exact (((((hasDerivAt_id (0 : ℝ)).const_add r₀).const_mul (-4 * r₁ ^ 2))).fun_add
      ((((hasDerivAt_id (0 : ℝ)).const_add r₀).fun_pow 3).const_mul 4)).congr_deriv
      (by dsimp only [Δr, id_eq]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring)
  have hg1_d1 : HasDerivAt g1
      (-4 * r₀ * Δr * ψ q₀.1 q₀.2 +
        Δr ^ 2 * (partialZ ψ q₀.1 q₀.2 * T0x + partialR ψ q₀.1 q₀.2 * T0y)) 0 :=
    ((hP1_d 0).fun_mul hd_ψβ1).congr_deriv
      (by dsimp only [P1, Δr]; rw [hβ0]; ring)
  have hg1_d2 : HasDerivAt (deriv g1)
      ((8 * r₀ ^ 2 - 4 * Δr) * ψ q₀.1 q₀.2 -
        8 * r₀ * Δr * (partialZ ψ q₀.1 q₀.2 * T0x + partialR ψ q₀.1 q₀.2 * T0y) +
        Δr ^ 2 * (partialZZ ψ q₀.1 q₀.2 * T0x ^ 2 +
          2 * partialZR ψ q₀.1 q₀.2 * T0x * T0y + partialRR ψ q₀.1 q₀.2 * T0y ^ 2 +
          partialZ ψ q₀.1 q₀.2 * Ax + partialR ψ q₀.1 q₀.2 * Ay)) 0 := by
    have hev_dg1 : deriv g1 =ᶠ[𝓝 (0 : ℝ)]
        fun u ↦ deriv P1 u * ψ (β u).1 (β u).2 +
          P1 u * deriv (fun s ↦ ψ (β s).1 (β s).2) u := by
      filter_upwards [(contDiff_snd.comp hβ_c2).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hβ0.symm ▸ hq₀_ρ))] with u hu_pos
      have hψ_diff : DifferentiableAt ℝ (fun s ↦ ψ (β s).1 (β s).2) u :=
        ((hψ_smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          ⟨trivial, hu_pos⟩)).differentiableAt (by simp)).comp u
          (hβ_c2.differentiable (by norm_num) u)
      exact ((hP1_d u).differentiableAt.hasDerivAt.fun_mul hψ_diff.hasDerivAt).deriv
    refine (((hP1_d2.fun_mul hd_ψβ1).fun_add
      ((hP1_d 0).fun_mul hd_ψβ2)).congr_of_eventuallyEq hev_dg1).congr_deriv ?_
    rw [hβ0, (hP1_d 0).deriv, hd_ψβ1.deriv]
    dsimp only [P1, Δr]; ring
  obtain ⟨hg1_1, hg1_2⟩ := first_and_second_deriv_of_isLocalMax_zero hg1_max hg1_d1 hg1_d2
  have hgrad_T : partialZ ψ q₀.1 q₀.2 * T0x + partialR ψ q₀.1 q₀.2 * T0y =
      (4 * r₀ / Δr) * ψ q₀.1 q₀.2 := by
    have hmul : Δr * (partialZ ψ q₀.1 q₀.2 * T0x + partialR ψ q₀.1 q₀.2 * T0y) =
        4 * r₀ * ψ q₀.1 q₀.2 := by nlinarith [hg1_1, hΔr_pos]
    rw [div_mul_eq_mul_div, eq_div_iff hΔr_pos.ne']
    linarith [hmul]
  have h_rad_ineq : Δr ^ 2 * (partialZZ ψ q₀.1 q₀.2 * T0x ^ 2 +
      2 * partialZR ψ q₀.1 q₀.2 * T0x * T0y + partialRR ψ q₀.1 q₀.2 * T0y ^ 2 +
      partialZ ψ q₀.1 q₀.2 * Ax + partialR ψ q₀.1 q₀.2 * Ay) ≤
      (24 * r₀ ^ 2 + 4 * Δr) * ψ q₀.1 q₀.2 := by
    rw [hgrad_T] at hg1_2
    have hcancel : 8 * r₀ * Δr * (4 * r₀ / Δr * ψ q₀.1 q₀.2) =
        32 * r₀ ^ 2 * ψ q₀.1 q₀.2 := by field_simp [hΔr_pos.ne']; ring
    linarith
  -- (2b) Normal parabola endpoint curve `α(v) = c_v v r₀`
  let α : ℝ → ℝ × ℝ := fun v ↦
    (q₀.1 + v * (-T0y) + (1 / 2 : ℝ) * v ^ 2 * (-Ax),
     q₀.2 + v * T0x + (1 / 2 : ℝ) * v ^ 2 * (-Ay))
  have hcv_r0 : ∀ v, c_v v r₀ = α v := fun v ↦ by
    dsimp only [c_v, α, φ_fn, T0x, T0y, zf, rf, Function.comp_apply]
    rw [div_self hr₀_pos.ne', mul_one, mul_one, hσ_r0]
  let g2 : ℝ → ℝ := fun v ↦ (r₁ ^ 2 - 2 * r₀ * E_fn v) ^ 2 * ψ (α v).1 (α v).2
  have hg2_max : IsLocalMax g2 0 := by
    have hE_cont : ContinuousAt E_fn 0 := hdE_0.continuousAt
    have h2E_lt : 2 * r₀ * E_fn 0 < r₁ ^ 2 := by
      rw [hE0]; have : 2 * r₀ * (r₀ / 2) = r₀ ^ 2 := by ring
      rw [this]; exact pow_lt_pow_left₀ hr₀_lt_r1 hr₀_pos.le two_ne_zero
    have hα0 : α 0 = q₀ := by simp [α]
    filter_upwards [(hE_cont.const_mul (2 * r₀)).eventually (gt_mem_nhds h2E_lt),
      (contDiff_snd.comp
        (by fun_prop : ContDiff ℝ 2 α)).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hα0.symm ▸ hq₀_ρ))] with v hv_lt hv_pos
    have hc_v_cd : ContDiff ℝ 1 (c_v v) := by
      have hzf_c : ContDiff ℝ 1 zf := hzf_cd_loc.of_le (by simp)
      have hrf_c : ContDiff ℝ 1 rf := hrf_cd_loc.of_le (by simp)
      have hdzf_c : ContDiff ℝ 1 (deriv zf) := (contDiff_deriv_infty hzf_cd_loc).of_le (by simp)
      have hdrf_c : ContDiff ℝ 1 (deriv rf) := (contDiff_deriv_infty hrf_cd_loc).of_le (by simp)
      dsimp only [c_v, φ_fn]; fun_prop
    have hc_v_0 : c_v v 0 = (z₀, ρ₀) := by
      dsimp only [c_v, φ_fn, zf, rf, Function.comp_apply]
      rw [← hσ0]; ext <;> ring
    have hd_α_len := hd_len_c (c_v v) hc_v_cd hr₀_pos.le (by rw [hc_v_0, hd_p0])
    rw [hcv_r0 v] at hd_α_len
    have hcs := sq_integral_le_mul_integral_sq hr₀_pos.le
      (h := fun s ↦ exp (γ_hat (c_v v s)) *
        Real.sqrt (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2))
      (((Real.continuous_exp.comp (hγ_hat_smooth.continuous.comp hc_v_cd.continuous)).mul
        (Real.continuous_sqrt.comp
          ((((contDiff_fst.comp hc_v_cd).continuous_deriv le_rfl).pow 2).add
            (((contDiff_snd.comp hc_v_cd).continuous_deriv le_rfl).pow 2))))
        |>.continuousOn.congr fun _ _ ↦ rfl)
    have hsq_2E : (∫ s in (0 : ℝ)..r₀, (exp (γ_hat (c_v v s)) *
        Real.sqrt (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2)) ^ 2) =
        2 * E_fn v := by
      rw [hE_fn_def]; dsimp only
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
      ring
    rw [hsq_2E] at hcs
    have hd_α_sq : d (α v) ^ 2 ≤ 2 * r₀ * E_fn v :=
      (pow_le_pow_left₀ (hd_nn _) hd_α_len 2).trans (by linarith [hcs])
    have hv_lt_val : 2 * r₀ * E_fn v < r₁ ^ 2 := hv_lt
    have hd_α_r1 : d (α v) ≤ r₁ := by
      have h1 : d (α v) ^ 2 ≤ r₁ ^ 2 := hd_α_sq.trans hv_lt_val.le
      have h2 := sq_le_sq.mp h1
      rwa [abs_of_nonneg (hd_nn (α v)), abs_of_pos hr₁] at h2
    have hphi_le : (r₁ ^ 2 - 2 * r₀ * E_fn v) ^ 2 ≤ (r₁ ^ 2 - d (α v) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hv_lt_val]) (by linarith [hd_α_sq]) 2
    calc g2 v
        ≤ (r₁ ^ 2 - d (α v) ^ 2) ^ 2 * ψ (α v).1 (α v).2 :=
          mul_le_mul_of_nonneg_right hphi_le (hψ_nonneg _ _ hv_pos)
      _ ≤ (r₁ ^ 2 - r₀ ^ 2) ^ 2 * ψ q₀.1 q₀.2 := hq₀_max (α v) hd_α_r1
      _ = g2 0 := by
          dsimp only [g2]
          have hr0_eq2 : 2 * r₀ * E_fn 0 = r₀ ^ 2 := by rw [hE0]; ring
          rw [hr0_eq2, hα0]
  have hα0 : α 0 = q₀ := by simp [α]
  have hα_c2 : ContDiff ℝ 2 α := by fun_prop
  have hd_α_v1 : ∀ v, HasDerivAt
      (fun w ↦ q₀.1 + w * (-T0y) + (1 / 2 : ℝ) * w ^ 2 * (-Ax))
      (-T0y + v * (-Ax)) v := fun v ↦
    (((hasDerivAt_const v q₀.1).fun_add ((hasDerivAt_id v).mul_const (-T0y))).fun_add
      (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const (-Ax))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hd_α_v2 : ∀ v, HasDerivAt
      (fun w ↦ q₀.2 + w * T0x + (1 / 2 : ℝ) * w ^ 2 * (-Ay))
      (T0x + v * (-Ay)) v := fun v ↦
    (((hasDerivAt_const v q₀.2).fun_add ((hasDerivAt_id v).mul_const T0x)).fun_add
      (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const (-Ay))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hd_α1 : deriv (Prod.fst ∘ α) 0 = -T0y := (hd_α_v1 0).deriv.trans (by ring)
  have hd_α2 : deriv (Prod.snd ∘ α) 0 = T0x := (hd_α_v2 0).deriv.trans (by ring)
  have hdd_α1 : deriv (deriv (Prod.fst ∘ α)) 0 = -Ax := by
    rw [show deriv (Prod.fst ∘ α) = fun v ↦ -T0y + v * (-Ax) from
      funext fun v ↦ (hd_α_v1 v).deriv]
    exact (((hasDerivAt_const (0 : ℝ) (-T0y)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (-Ax))).congr_deriv (by ring)).deriv
  have hdd_α2 : deriv (deriv (Prod.snd ∘ α)) 0 = -Ay := by
    rw [show deriv (Prod.snd ∘ α) = fun v ↦ T0x + v * (-Ay) from
      funext fun v ↦ (hd_α_v2 v).deriv]
    exact (((hasDerivAt_const (0 : ℝ) T0x).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (-Ay))).congr_deriv (by ring)).deriv
  obtain ⟨hd_ψα1, hd_ψα2⟩ := hasDerivAt_first_and_second_along_curve hψ_smooth hα_c2
    (hα0.symm ▸ hq₀_ρ)
  rw [hα0, hd_α1, hd_α2] at hd_ψα1 hd_ψα2
  rw [hdd_α1, hdd_α2] at hd_ψα2
  let P2 : ℝ → ℝ := fun v ↦ (r₁ ^ 2 - 2 * r₀ * E_fn v) ^ 2
  have hP2_0 : P2 0 = Δr ^ 2 := by
    dsimp only [P2, Δr]; rw [hE0]; ring
  have hP2_d : ∀ v, HasDerivAt P2 (-4 * r₀ * (r₁ ^ 2 - 2 * r₀ * E_fn v) * deriv E_fn v) v :=
    fun v ↦ by
      have h1 : HasDerivAt (fun w ↦ r₁ ^ 2 - 2 * r₀ * E_fn w) (-2 * r₀ * deriv E_fn v) v :=
        ((hasDerivAt_const v (r₁ ^ 2)).fun_sub
          ((hE_diff v).hasDerivAt.const_mul (2 * r₀))).congr_deriv (by ring)
      exact (h1.fun_pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hP2_d0 : HasDerivAt P2 0 0 := by
    simpa [hdE_0.deriv] using hP2_d 0
  have hP2_d2 : HasDerivAt (deriv P2) (-4 * r₀ * Δr * E'') 0 := by
    have hdeq : deriv P2 = fun v ↦ -4 * r₀ * (r₁ ^ 2 - 2 * r₀ * E_fn v) * deriv E_fn v :=
      funext fun v ↦ (hP2_d v).deriv
    rw [hdeq]
    have ha : HasDerivAt (fun v ↦ -4 * r₀ * (r₁ ^ 2 - 2 * r₀ * E_fn v)) 0 0 :=
      (((hasDerivAt_const (0 : ℝ) (r₁ ^ 2)).fun_sub
        (hdE_0.const_mul (2 * r₀))).const_mul (-4 * r₀)).congr_deriv (by ring)
    exact (ha.fun_mul hd2E_0).congr_deriv
      (by rw [hE0, hdE_0.deriv]; dsimp only [Δr]; ring)
  have hg2_d1 : HasDerivAt g2
      (Δr ^ 2 * (partialZ ψ q₀.1 q₀.2 * (-T0y) + partialR ψ q₀.1 q₀.2 * T0x)) 0 :=
    (hP2_d0.fun_mul hd_ψα1).congr_deriv (by rw [hP2_0, hα0]; ring)
  have hg2_d2 : HasDerivAt (deriv g2)
      (-4 * r₀ * Δr * E'' * ψ q₀.1 q₀.2 +
        Δr ^ 2 * (partialZZ ψ q₀.1 q₀.2 * (-T0y) ^ 2 +
          2 * partialZR ψ q₀.1 q₀.2 * (-T0y) * T0x + partialRR ψ q₀.1 q₀.2 * T0x ^ 2 +
          partialZ ψ q₀.1 q₀.2 * (-Ax) + partialR ψ q₀.1 q₀.2 * (-Ay))) 0 := by
    have hev_dg2 : deriv g2 =ᶠ[𝓝 (0 : ℝ)]
        fun v ↦ deriv P2 v * ψ (α v).1 (α v).2 +
          P2 v * deriv (fun s ↦ ψ (α s).1 (α s).2) v := by
      filter_upwards [(contDiff_snd.comp hα_c2).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hα0.symm ▸ hq₀_ρ))] with v hv_pos
      have hψ_diff : DifferentiableAt ℝ (fun s ↦ ψ (α s).1 (α s).2) v :=
        ((hψ_smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          ⟨trivial, hv_pos⟩)).differentiableAt (by simp)).comp v
          (hα_c2.differentiable (by norm_num) v)
      exact ((hP2_d v).differentiableAt.hasDerivAt.fun_mul hψ_diff.hasDerivAt).deriv
    refine (((hP2_d2.fun_mul hd_ψα1).fun_add
      (hP2_d0.fun_mul hd_ψα2)).congr_of_eventuallyEq hev_dg2).congr_deriv ?_
    rw [hα0, hP2_0, hP2_d0.deriv]; ring
  obtain ⟨hg2_1, hg2_2⟩ := first_and_second_deriv_of_isLocalMax_zero hg2_max hg2_d1 hg2_d2
  have hgrad_N : partialZ ψ q₀.1 q₀.2 * (-T0y) + partialR ψ q₀.1 q₀.2 * T0x = 0 :=
    (mul_eq_zero.mp hg2_1).resolve_left (pow_ne_zero 2 hΔr_pos.ne')
  have h_norm_ineq : Δr ^ 2 * (partialZZ ψ q₀.1 q₀.2 * (-T0y) ^ 2 +
      2 * partialZR ψ q₀.1 q₀.2 * (-T0y) * T0x + partialRR ψ q₀.1 q₀.2 * T0x ^ 2 +
      partialZ ψ q₀.1 q₀.2 * (-Ax) + partialR ψ q₀.1 q₀.2 * (-Ay)) ≤
      4 * r₀ * Δr * E'' * ψ q₀.1 q₀.2 := by linarith
  -- Combine radial + normal + drift!
  have hT_sq : T0x ^ 2 + T0y ^ 2 = exp (-2 * bh.gamma q₀.1 q₀.2) := by
    have hu := hσ_unit r₀
    rw [hγ_hat_eq_U₁ _ (hσ_in_U1 r₀ ⟨hr₀_pos.le, le_rfl⟩), hσ_r0] at hu
    have hm : exp (2 * bh.gamma q₀.1 q₀.2) * exp (-2 * bh.gamma q₀.1 q₀.2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc T0x ^ 2 + T0y ^ 2
        = (exp (2 * bh.gamma q₀.1 q₀.2) * (T0x ^ 2 + T0y ^ 2)) *
            exp (-2 * bh.gamma q₀.1 q₀.2) := by
            linear_combination -(T0x ^ 2 + T0y ^ 2) * hm
      _ = exp (-2 * bh.gamma q₀.1 q₀.2) := by rw [hu, one_mul]
  have hsum_2nd : (partialZZ ψ q₀.1 q₀.2 * T0x ^ 2 +
      2 * partialZR ψ q₀.1 q₀.2 * T0x * T0y + partialRR ψ q₀.1 q₀.2 * T0y ^ 2 +
      partialZ ψ q₀.1 q₀.2 * Ax + partialR ψ q₀.1 q₀.2 * Ay) +
    (partialZZ ψ q₀.1 q₀.2 * (-T0y) ^ 2 +
      2 * partialZR ψ q₀.1 q₀.2 * (-T0y) * T0x + partialRR ψ q₀.1 q₀.2 * T0x ^ 2 +
      partialZ ψ q₀.1 q₀.2 * (-Ax) + partialR ψ q₀.1 q₀.2 * (-Ay)) =
    exp (-2 * bh.gamma q₀.1 q₀.2) *
      (partialZZ ψ q₀.1 q₀.2 + partialRR ψ q₀.1 q₀.2) := by
    rw [← hT_sq]; ring
  have h_pr_decomp : exp (-2 * bh.gamma q₀.1 q₀.2) * partialR ψ q₀.1 q₀.2 =
      (4 * r₀ / Δr) * ψ q₀.1 q₀.2 * T0y := by
    calc exp (-2 * bh.gamma q₀.1 q₀.2) * partialR ψ q₀.1 q₀.2
        = (T0x ^ 2 + T0y ^ 2) * partialR ψ q₀.1 q₀.2 := by rw [hT_sq]
      _ = T0y * (partialZ ψ q₀.1 q₀.2 * T0x + partialR ψ q₀.1 q₀.2 * T0y) +
            T0x * (partialZ ψ q₀.1 q₀.2 * (-T0y) + partialR ψ q₀.1 q₀.2 * T0x) := by ring
      _ = T0y * ((4 * r₀ / Δr) * ψ q₀.1 q₀.2) + T0x * 0 := by rw [hgrad_T, hgrad_N]
      _ = (4 * r₀ / Δr) * ψ q₀.1 q₀.2 * T0y := by ring
  have hrf_r0_eq : rf r₀ = q₀.2 := congrArg Prod.snd hσ_r0
  have h_drift_eq : Δr ^ 2 * (exp (-2 * bh.gamma q₀.1 q₀.2) *
      (q₀.2⁻¹ * partialR ψ q₀.1 q₀.2)) =
      4 * r₀ * Δr * (T0y / rf r₀) * ψ q₀.1 q₀.2 := by
    rw [hrf_r0_eq, show exp (-2 * bh.gamma q₀.1 q₀.2) * (q₀.2⁻¹ * partialR ψ q₀.1 q₀.2) =
      q₀.2⁻¹ * (exp (-2 * bh.gamma q₀.1 q₀.2) * partialR ψ q₀.1 q₀.2) by ring,
      h_pr_decomp]
    field_simp [hΔr_pos.ne', hq₀_ρ.ne']
  have hsub_q0 := hψ_sub q₀.1 q₀.2 hq₀_ρ
  rw [cylindricalDriftLaplacian_def] at hsub_q0
  have h_lhs_le : Δr ^ 2 * (c₀ * ψ q₀.1 q₀.2 ^ 2) ≤
      (24 * r₀ ^ 2 + 4 * Δr + 4 * r₀ * Δr * (E'' + T0y / rf r₀)) * ψ q₀.1 q₀.2 := by
    have h1 := mul_le_mul_of_nonneg_left hsub_q0 (sq_nonneg Δr)
    have h2 : Δr ^ 2 * (exp (-2 * bh.gamma q₀.1 q₀.2) *
        (partialZZ ψ q₀.1 q₀.2 + partialRR ψ q₀.1 q₀.2 +
          q₀.2⁻¹ * partialR ψ q₀.1 q₀.2)) =
        Δr ^ 2 * (exp (-2 * bh.gamma q₀.1 q₀.2) *
          (partialZZ ψ q₀.1 q₀.2 + partialRR ψ q₀.1 q₀.2)) +
        Δr ^ 2 * (exp (-2 * bh.gamma q₀.1 q₀.2) *
          (q₀.2⁻¹ * partialR ψ q₀.1 q₀.2)) := by ring
    rw [h2, ← hsum_2nd, h_drift_eq] at h1
    linarith [h1, h_rad_ineq, h_norm_ineq]
  have h_rhs_le : (24 * r₀ ^ 2 + 4 * Δr + 4 * r₀ * Δr * (E'' + T0y / rf r₀)) * ψ q₀.1 q₀.2 ≤
      24 * r₁ ^ 2 * ψ q₀.1 q₀.2 := by
    refine mul_le_mul_of_nonneg_right ?_ hψ_q0_pos.le
    have h1 : 4 * r₀ * Δr * (E'' + T0y / rf r₀) ≤ 4 * r₀ * Δr * (2 / r₀) :=
      mul_le_mul_of_nonneg_left hE''_flog (by positivity)
    have h2 : 4 * r₀ * Δr * (2 / r₀) = 8 * Δr := by
      calc 4 * r₀ * Δr * (2 / r₀) = 8 * Δr * (r₀ / r₀) := by ring
        _ = 8 * Δr := by rw [div_self hr₀_pos.ne', mul_one]
    have h3 : 24 * r₀ ^ 2 + 4 * Δr + 8 * Δr = 24 * r₁ ^ 2 - 12 * Δr := by
      dsimp only [Δr]; ring
    linarith [h1, h2, h3, hΔr_pos]
  have hG_q0_le : c₀ * (Δr ^ 2 * ψ q₀.1 q₀.2) ≤ 24 * r₁ ^ 2 := by
    have htot : (c₀ * (Δr ^ 2 * ψ q₀.1 q₀.2)) * ψ q₀.1 q₀.2 ≤
        (24 * r₁ ^ 2) * ψ q₀.1 q₀.2 := by
      calc (c₀ * (Δr ^ 2 * ψ q₀.1 q₀.2)) * ψ q₀.1 q₀.2
          = Δr ^ 2 * (c₀ * ψ q₀.1 q₀.2 ^ 2) := by ring
        _ ≤ 24 * r₁ ^ 2 * ψ q₀.1 q₀.2 := h_lhs_le.trans h_rhs_le
    exact le_of_mul_le_mul_right htot hψ_q0_pos
  have hG_p0_le : c₀ * (r₁ ^ 4 * ψ z₀ ρ₀) ≤ 32 * r₁ ^ 2 := by
    have h1 := hq₀_max (z₀, ρ₀) (hd_p0.trans_le hr₁.le)
    rw [hd_p0] at h1
    have h1' : r₁ ^ 4 * ψ z₀ ρ₀ ≤ Δr ^ 2 * ψ q₀.1 q₀.2 := by
      have heq0 : (r₁ ^ 2 - (0 : ℝ) ^ 2) ^ 2 * ψ z₀ ρ₀ = r₁ ^ 4 * ψ z₀ ρ₀ := by ring
      exact heq0 ▸ h1
    exact (mul_le_mul_of_nonneg_left h1' hc₀.le).trans
      (hG_q0_le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r₁)))
  rw [le_div_iff₀ (sq_pos_of_pos hr₁), le_div_iff₀' hc₀]
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hr₁)
  calc c₀ * (ψ z₀ ρ₀ * r₁ ^ 2) * r₁ ^ 2
      = c₀ * (r₁ ^ 4 * ψ z₀ ρ₀) := by ring
    _ ≤ 32 * r₁ ^ 2 := hG_p0_le

/-- **Cheng--Yau conformal gradient estimate** on $(S, q = e^{2\gamma}(dz^2 + d\rho^2))$:
for any smooth function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ on
$\mathbb{R} \times (0, \infty)$ satisfying $\psi \ge 0$ and
$$c_0 \, \psi(z, \rho)^2 \le e^{-2\gamma(z, \rho)} L_{\mathrm{cyl}} \psi(z, \rho)$$
($c_0 > 0$), we have for every $(z_0, \rho_0) \in \mathbb{R} \times (0, \infty)$:
$$\psi(z_0, \rho_0) \le \frac{32 / c_0}{(\mathrm{distBdy}\; bh\; z_0\; \rho_0)^2}.$$ -/
theorem le_const_div_distBdy_sq_of_driftLaplacian_ge_sq
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {ψ : ℝ → ℝ → ℝ} (hψ_smooth : ContDiffOn ℝ ∞ (Function.uncurry ψ) (univ ×ˢ Ioi 0))
    (hψ_nonneg : ∀ z ρ, 0 < ρ → 0 ≤ ψ z ρ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hψ_sub : ∀ z ρ, 0 < ρ →
      c₀ * ψ z ρ ^ 2 ≤ exp (-2 * bh.gamma z ρ) * cylindricalDriftLaplacian ψ z ρ)
    {z₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ψ z₀ ρ₀ ≤ (32 / c₀) / bh.distBdy z₀ ρ₀ ^ 2 := by
  have h_for_r1 : ∀ ε : ℝ, 0 < ε → ε < ρ₀ → ∀ r₁ : ℝ, 0 < r₁ →
      r₁ < bh.distToCircle ε z₀ ρ₀ → ψ z₀ ρ₀ ≤ (32 / c₀) / r₁ ^ 2 := by
    intro ε hε hερ₀ r₁ hr₁ hr₁_lt
    by_cases hψ0_le : ψ z₀ ρ₀ ≤ 0
    · exact hψ0_le.trans (by positivity)
    push Not at hψ0_le
    set r₂ := (r₁ + bh.distToCircle ε z₀ ρ₀) / 2 with hr₂_def
    have hr₁_r₂ : r₁ < r₂ := by linarith [hr₂_def]
    have hr₂_lt : r₂ < bh.distToCircle ε z₀ ρ₀ := by linarith [hr₂_def]
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁_r₂
    obtain ⟨R_max, hρ₀_Rmax, h_complete_R⟩ := bh.q_complete_at_infinity ρ₀ hρ₀ r₂ hr₂_pos
    have hε_Rmax : ε < R_max := lt_trans hερ₀ hρ₀_Rmax
    obtain ⟨r_min, hr_min_mem, hr_min_is⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hε_Rmax.le)
      (bh.continuousOn_circleMinExpGamma.mono fun r hr ↦
        show 0 < r by linarith [hε, (mem_Icc.mp hr).1])
    set c_min := bh.circleMinExpGamma r_min
    have hc_min_pos : 0 < c_min :=
      bh.circleMinExpGamma_pos (by linarith [hε, (mem_Icc.mp hr_min_mem).1])
    have hexp_ge_cmin : ∀ z : ℝ, ∀ r ∈ Icc ε R_max, c_min ≤ exp (bh.gamma z r) :=
      fun z r hr ↦ (hr_min_is hr).trans
        (bh.circleMinExpGamma_le (by linarith [hε, (mem_Icc.mp hr).1]) z)
    set R_z := r₂ / c_min + 1
    have hRz_pos : 0 < R_z := by positivity
    let Q₁ : Set (ℝ × ℝ) := Icc (z₀ - R_z) (z₀ + R_z) ×ˢ Icc ε R_max
    let Q₁_int : Set (ℝ × ℝ) := Ioo (z₀ - R_z) (z₀ + R_z) ×ˢ Ioo ε R_max
    let U₁ : Set (ℝ × ℝ) := Ioo (z₀ - R_z - 1) (z₀ + R_z + 1) ×ˢ Ioo (ε / 2) (R_max + 1)
    have hU₁_open : IsOpen U₁ := isOpen_Ioo.prod isOpen_Ioo
    have hQ₁_int_open : IsOpen Q₁_int := isOpen_Ioo.prod isOpen_Ioo
    have hQ₁_sub_U₁ : Q₁ ⊆ U₁ := fun p hp ↦
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hU₁_pos : ∀ p ∈ U₁, 0 < p.2 := fun p hp ↦ by linarith [hp.2.1]
    let χ_z : ℝ → ℝ := fun z ↦
      Real.smoothTransition (z - (z₀ - R_z - 2)) *
        Real.smoothTransition ((z₀ + R_z + 2) - z)
    let χ_r : ℝ → ℝ := fun r ↦
      Real.smoothTransition ((r - ε / 4) / (ε / 4)) *
        Real.smoothTransition ((R_max + 2) - r)
    let γ_hat : ℝ × ℝ → ℝ := fun p ↦
      if p.2 ≤ ε / 8 then 0 else χ_z p.1 * χ_r p.2 * bh.gamma p.1 p.2
    have hχ_z_cd : ContDiff ℝ ∞ χ_z :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hχ_r_cd : ContDiff ℝ ∞ χ_r :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hχ_r_zero : ∀ r ≤ ε / 4, χ_r r = 0 := fun r hr ↦ by
      dsimp only [χ_r]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)), zero_mul]
    have hγ_hat_smooth : ContDiff ℝ ∞ γ_hat := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp_low : p.2 < 3 * ε / 16
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp_low] with q hq
        dsimp only [γ_hat]
        split_ifs with h1
        · rfl
        · rw [hχ_r_zero q.2 (by linarith [(show q.2 < 3 * ε / 16 from hq)]), mul_zero, zero_mul]
      · have hp_gt : ε / 8 < p.2 := by linarith
        have hopen_gt : IsOpen {q : ℝ × ℝ | ε / 8 < q.2} :=
          isOpen_lt continuous_const continuous_snd
        have hbranch : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ χ_z q.1 * χ_r q.2 * bh.gamma q.1 q.2)
            {q : ℝ × ℝ | ε / 8 < q.2} :=
          (((hχ_z_cd.comp contDiff_fst).mul (hχ_r_cd.comp contDiff_snd)).contDiffOn).mul
            (bh.gamma_smooth.mono fun q hq ↦
              ⟨trivial, Set.mem_Ioi.mpr (by linarith [Set.mem_ofPred_eq.mp hq])⟩)
        refine (hbranch.contDiffAt (hopen_gt.mem_nhds hp_gt)).congr_of_eventuallyEq ?_
        filter_upwards [hopen_gt.mem_nhds hp_gt] with q hq
        dsimp only [γ_hat]
        split_ifs with h1
        · exfalso; linarith [(show ε / 8 < q.2 from hq)]
        · rfl
    have hγ_hat_eq_U₁ : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2 := fun p hp ↦ by
      dsimp only [γ_hat]
      split_ifs with h1
      · exfalso; linarith [hp.2.1]
      · have hcz : χ_z p.1 = 1 := by
          dsimp only [χ_z]
          rw [Real.smoothTransition.one_of_one_le (by linarith [hp.1.1]),
            Real.smoothTransition.one_of_one_le (by linarith [hp.1.2]), mul_one]
        have hcr : χ_r p.2 = 1 := by
          dsimp only [χ_r]
          have h2 : 1 ≤ (p.2 - ε / 4) / (ε / 4) :=
            (le_div_iff₀ (by linarith)).mpr (by linarith [hp.2.1])
          rw [Real.smoothTransition.one_of_one_le h2,
            Real.smoothTransition.one_of_one_le (by linarith [hp.2.2]), mul_one]
        rw [hcz, hcr, one_mul, one_mul]
    let K_supp : Set (ℝ × ℝ) := Icc (z₀ - R_z - 2) (z₀ + R_z + 2) ×ˢ Icc (ε / 4) (R_max + 2)
    obtain ⟨q_max, _, hq_max⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K_supp)
      |>.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr (by linarith)))
        hγ_hat_smooth.continuous.norm.continuousOn
    set M_γ := ‖γ_hat q_max‖
    have hγ_hat_bdd : ∀ q, |γ_hat q| ≤ M_γ := fun q ↦ by
      by_cases hq_in : q ∈ K_supp
      · exact Real.norm_eq_abs (γ_hat q) ▸ hq_max hq_in
      · have hzero : γ_hat q = 0 := by
          dsimp only [γ_hat]
          split_ifs with h1
          · rfl
          · simp only [K_supp, mem_prod, mem_Icc, not_and_or, not_le] at hq_in
            rcases hq_in with (hz1 | hz2) | (hr1 | hr2)
            · dsimp only [χ_z]
              rw [Real.smoothTransition.zero_of_nonpos (x := q.1 - (z₀ - R_z - 2)) (by linarith),
                zero_mul, zero_mul, zero_mul]
            · dsimp only [χ_z]
              rw [Real.smoothTransition.zero_of_nonpos (x := (z₀ + R_z + 2) - q.1) (by linarith),
                mul_zero, zero_mul, zero_mul]
            · rw [hχ_r_zero q.2 hr1.le, mul_zero, zero_mul]
            · dsimp only [χ_r]
              rw [Real.smoothTransition.zero_of_nonpos (x := (R_max + 2) - q.2) (by linarith),
                mul_zero, mul_zero, zero_mul]
        rw [hzero, abs_zero]
        exact norm_nonneg _
    obtain ⟨d, hd_cont, hd_p0, hd_nn, hd_compact, hd_tri, hd_path, hd_geod⟩ :=
      exists_conformalPlaneDistance hγ_hat_smooth (norm_nonneg _) hγ_hat_bdd (z₀, ρ₀)
    have hball_in_Q1 : ∀ q : ℝ × ℝ, d q ≤ r₁ → q ∈ Q₁_int := fun q hq_le ↦ by
      obtain ⟨σ, hσ_cd, hσ0, hσ1, hσ_lt⟩ := hd_path (lt_of_le_of_lt hq_le hr₁_r₂)
      by_contra hnot_q
      let B_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | σ t ∉ Q₁_int}
      have hp0_in : σ 0 ∈ Q₁_int := by
        rw [hσ0]
        exact ⟨⟨by linarith, by linarith⟩, ⟨hερ₀, hρ₀_Rmax⟩⟩
      have h1_mem : (1 : ℝ) ∈ B_exit := ⟨⟨zero_le_one, le_rfl⟩, hσ1.symm ▸ hnot_q⟩
      have hB_closed : IsClosed B_exit :=
        isClosed_Icc.inter (hQ₁_int_open.isClosed_compl.preimage hσ_cd.continuous)
      set t_exit := sInf B_exit
      have ht_mem : t_exit ∈ B_exit := hB_closed.csInf_mem ⟨1, h1_mem⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
      have ht_pos : 0 < t_exit := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ ht_mem.2 (h0 ▸ hp0_in)
      have h_before : ∀ t ∈ Ico (0 : ℝ) t_exit, σ t ∈ Q₁_int := fun t ht ↦ by
        by_contra hout
        have hle := csInf_le (s := B_exit) ⟨0, fun _ hs ↦ hs.1.1⟩
          (show t ∈ B_exit from ⟨⟨ht.1, ht.2.le.trans ht_mem.1.2⟩, hout⟩)
        exact not_lt_of_ge hle ht.2
      have h_on_Icc : ∀ t ∈ Icc (0 : ℝ) t_exit, σ t ∈ Q₁ := fun t ht ↦ by
        have hcl : closure Q₁_int ⊆ Q₁ := closure_minimal
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (isClosed_Icc.prod isClosed_Icc)
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hacc : σ t_exit ∈ closure Q₁_int := by
            have hseq : Tendsto (fun n : ℕ ↦ t_exit - t_exit / (n + 2 : ℝ)) atTop (𝓝 t_exit) := by
              simpa only [sub_zero] using (tendsto_const_nhds (x := t_exit)).sub
                ((tendsto_const_nhds (x := t_exit)).div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
            exact mem_closure_of_tendsto (hσ_cd.continuous.continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n ↦ h_before _ ⟨by
                have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
                exact sub_nonneg.mpr (div_le_self ht_pos.le this),
                sub_lt_self t_exit (div_pos ht_pos (by positivity))⟩)
          exact hcl hacc
        · exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (h_before t ⟨ht.1, hlt⟩)
      let φ_t : ℝ → ℝ := fun s ↦ t_exit * smoothReparam s
      have hφ_mem : ∀ s, φ_t s ∈ Icc (0 : ℝ) t_exit := fun s ↦ by
        have hs := smoothReparam_mem_Icc s
        exact ⟨mul_nonneg ht_pos.le hs.1, mul_le_of_le_one_right ht_pos.le hs.2⟩
      let σ_sub : ℝ → ℝ × ℝ := σ ∘ φ_t
      have hσ_sub_Q1 : ∀ s, σ_sub s ∈ Q₁ := fun s ↦ h_on_Icc (φ_t s) (hφ_mem s)
      have hσ_sub_U1 : ∀ s, σ_sub s ∈ U₁ := fun s ↦ hQ₁_sub_U₁ (hσ_sub_Q1 s)
      have hσ_sub_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (σ_sub s).2 := fun s _ ↦ hU₁_pos _ (hσ_sub_U1 s)
      have hσ_sub_cd : ContDiff ℝ 1 σ_sub :=
        hσ_cd.comp (contDiff_const.mul (contDiff_smoothReparam (n := 1)))
      have hσ_sub_0 : σ_sub 0 = (z₀, ρ₀) := by
        dsimp only [σ_sub, φ_t, Function.comp_apply]
        rw [smoothReparam_zero_of_le (by norm_num), mul_zero, hσ0]
      have hσ_sub_1 : σ_sub 1 = σ t_exit := by
        dsimp only [σ_sub, φ_t, Function.comp_apply]
        rw [smoothReparam_one_of_ge (by norm_num), mul_one]
      have hlen_sub_lt : conformalArcLength bh.gamma σ_sub < r₂ := by
        have hφ_cd : ContDiff ℝ ∞ φ_t := contDiff_const.mul contDiff_smoothReparam
        have hφ_dnn : ∀ s, 0 ≤ deriv φ_t s := fun s ↦ by
          have hd : HasDerivAt φ_t (t_exit * deriv smoothReparam s) s :=
            (((contDiff_smoothReparam (n := 1)).differentiable
              one_ne_zero s).hasDerivAt).const_mul t_exit
          rw [hd.deriv]; exact mul_nonneg ht_pos.le (deriv_smoothReparam_nonneg s)
        let S_hat : ℝ → ℝ := fun u ↦ exp (γ_hat (σ u)) *
          Real.sqrt (deriv (Prod.fst ∘ σ) u ^ 2 + deriv (Prod.snd ∘ σ) u ^ 2)
        have hS_hat_cont : Continuous S_hat :=
          ((Real.continuous_exp.comp (hγ_hat_smooth.continuous.comp hσ_cd.continuous)).mul
            (Real.continuous_sqrt.comp
              ((((contDiff_fst.comp hσ_cd).continuous_deriv le_rfl).pow 2).add
                (((contDiff_snd.comp hσ_cd).continuous_deriv le_rfl).pow 2))))
          |>.congr fun _ ↦ rfl
        have hcomp := intervalIntegral.integral_comp_mul_deriv'
          (f := φ_t) (f' := deriv φ_t) (g := S_hat) (a := 0) (b := 1)
          (fun s _ ↦ (hφ_cd.differentiable (by simp) s).hasDerivAt)
          (hφ_cd.continuous_deriv (by simp)).continuousOn hS_hat_cont.continuousOn
        have hφ0 : φ_t 0 = 0 := by
          dsimp only [φ_t]; rw [smoothReparam_zero_of_le (by norm_num), mul_zero]
        have hφ1 : φ_t 1 = t_exit := by
          dsimp only [φ_t]; rw [smoothReparam_one_of_ge (by norm_num), mul_one]
        rw [hφ0, hφ1] at hcomp
        have heq_sub : conformalArcLength bh.gamma σ_sub = ∫ u in (0 : ℝ)..t_exit, S_hat u := by
          rw [← hcomp, conformalArcLength_def]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hg_eq : bh.gamma (σ_sub s).1 (σ_sub s).2 = γ_hat (σ (φ_t s)) :=
            (hγ_hat_eq_U₁ _ (hσ_sub_U1 s)).symm
          have hd1 : deriv (Prod.fst ∘ σ_sub) s = deriv (Prod.fst ∘ σ) (φ_t s) * deriv φ_t s :=
            deriv_comp s ((contDiff_fst.comp hσ_cd).differentiable one_ne_zero _)
              (hφ_cd.differentiable (by simp) s)
          have hd2 : deriv (Prod.snd ∘ σ_sub) s = deriv (Prod.snd ∘ σ) (φ_t s) * deriv φ_t s :=
            deriv_comp s ((contDiff_snd.comp hσ_cd).differentiable one_ne_zero _)
              (hφ_cd.differentiable (by simp) s)
          rw [hg_eq, hd1, hd2]
          have hsq : (deriv (Prod.fst ∘ σ) (φ_t s) * deriv φ_t s) ^ 2 +
              (deriv (Prod.snd ∘ σ) (φ_t s) * deriv φ_t s) ^ 2 =
              deriv φ_t s ^ 2 * (deriv (Prod.fst ∘ σ) (φ_t s) ^ 2 +
                deriv (Prod.snd ∘ σ) (φ_t s) ^ 2) := by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hφ_dnn s)]
          dsimp only [S_hat, Function.comp_apply]; ring
        rw [heq_sub]
        have hle_full : (∫ u in (0 : ℝ)..t_exit, S_hat u) ≤ ∫ u in (0 : ℝ)..1, S_hat u := by
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hS_hat_cont.intervalIntegrable (μ := volume) 0 t_exit)
            (hS_hat_cont.intervalIntegrable (μ := volume) t_exit 1)
          have hrem_nn : 0 ≤ ∫ u in t_exit..1, S_hat u :=
            intervalIntegral.integral_nonneg ht_mem.1.2 fun _ _ ↦
              mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
          linarith
        exact lt_of_le_of_lt hle_full hσ_lt
      have ht_Q1 : σ t_exit ∈ Q₁ := h_on_Icc t_exit ⟨ht_pos.le, le_rfl⟩
      have ht_not_int : σ t_exit ∉ Q₁_int := ht_mem.2
      by_cases h_rho_low : (σ t_exit).2 = ε
      · have hadm : AdmissibleCurveToCircle ε z₀ ρ₀ σ_sub :=
          ⟨hσ_sub_cd, hσ_sub_pos, hσ_sub_0, by rw [hσ_sub_1, h_rho_low]⟩
        linarith [bh.distToCircle_le_of_admissible hadm, hlen_sub_lt, hr₂_lt]
      · by_cases h_rho_high : (σ t_exit).2 = R_max
        · have hge := h_complete_R σ_sub hσ_sub_cd.contDiffOn hσ_sub_pos
            (by rw [hσ_sub_0]) (by rw [hσ_sub_1, h_rho_high])
          linarith
        · have hz_bdy : |(σ t_exit).1 - z₀| = R_z := by
            have h1 := ht_Q1.1
            have h2 := ht_Q1.2
            have hrho_in : (σ t_exit).2 ∈ Ioo ε R_max :=
              ⟨lt_of_le_of_ne h2.1 (Ne.symm h_rho_low), lt_of_le_of_ne h2.2 h_rho_high⟩
            have hz_not : (σ t_exit).1 ∉ Ioo (z₀ - R_z) (z₀ + R_z) := fun hz_in ↦
              ht_not_int ⟨hz_in, hrho_in⟩
            rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz_not
            rcases hz_not with hzl | hzr
            · have heq : (σ t_exit).1 = z₀ - R_z := le_antisymm hzl h1.1
              rw [heq, sub_sub_cancel_left, abs_neg, abs_of_pos hRz_pos]
            · have heq : (σ t_exit).1 = z₀ + R_z := le_antisymm h1.2 hzr
              rw [heq, add_sub_cancel_left, abs_of_pos hRz_pos]
          have hd_fst : ∀ s, HasDerivAt (Prod.fst ∘ σ_sub) (deriv (Prod.fst ∘ σ_sub) s) s :=
            fun s ↦ ((contDiff_fst.comp hσ_sub_cd).differentiable one_ne_zero s).hasDerivAt
          have hint_fst : IntervalIntegrable (deriv (Prod.fst ∘ σ_sub)) volume 0 1 :=
            (((contDiff_fst.comp hσ_sub_cd).continuous_deriv le_rfl).continuousOn)
              |>.intervalIntegrable_of_Icc zero_le_one
          have hftc_z := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hd_fst s) hint_fst
          have habs_int : R_z ≤ ∫ s in (0 : ℝ)..1, |deriv (Prod.fst ∘ σ_sub) s| := by
            have h1 := intervalIntegral.abs_integral_le_integral_abs
              (μ := volume) (f := deriv (Prod.fst ∘ σ_sub)) zero_le_one
            rwa [hftc_z, Function.comp_apply, Function.comp_apply, hσ_sub_1, hσ_sub_0,
              hz_bdy] at h1
          have hlen_ge : c_min * R_z ≤ conformalArcLength bh.gamma σ_sub := by
            calc c_min * R_z
                ≤ c_min * ∫ s in (0 : ℝ)..1, |deriv (Prod.fst ∘ σ_sub) s| :=
                  mul_le_mul_of_nonneg_left habs_int hc_min_pos.le
              _ = ∫ s in (0 : ℝ)..1, c_min * |deriv (Prod.fst ∘ σ_sub) s| :=
                  (intervalIntegral.integral_const_mul _ _).symm
              _ ≤ conformalArcLength bh.gamma σ_sub := by
                  rw [conformalArcLength_def]
                  refine intervalIntegral.integral_mono_on zero_le_one
                    (hint_fst.abs.const_mul c_min)
                    ((conformalSpeed_continuous bh.gamma bh.gamma_continuous hσ_sub_cd
                      hσ_sub_pos).intervalIntegrable_of_Icc zero_le_one) fun s _ ↦ ?_
                  have hge_c : c_min ≤ exp (bh.gamma (σ_sub s).1 (σ_sub s).2) :=
                    hexp_ge_cmin (σ_sub s).1 (σ_sub s).2 (hσ_sub_Q1 s).2
                  have hge_s : |deriv (Prod.fst ∘ σ_sub) s| ≤
                      Real.sqrt (deriv (Prod.fst ∘ σ_sub) s ^ 2 +
                        deriv (Prod.snd ∘ σ_sub) s ^ 2) := by
                    rw [← Real.sqrt_sq_eq_abs]
                    exact Real.sqrt_le_sqrt
                      (by nlinarith [sq_nonneg (deriv (Prod.snd ∘ σ_sub) s)])
                  exact mul_le_mul hge_c hge_s (abs_nonneg _) (exp_pos _).le
          have hcR : c_min * R_z = r₂ + c_min := by
            dsimp only [R_z]; field_simp [hc_min_pos.ne']
          linarith
    have hball_in_U1 : ∀ q : ℝ × ℝ, d q ≤ r₁ → q ∈ U₁ := fun q hq ↦
      hQ₁_sub_U₁ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hball_in_Q1 q hq))
    let B_ball : Set (ℝ × ℝ) := {q : ℝ × ℝ | d q ≤ r₁}
    have hp0_mem_B : (z₀, ρ₀) ∈ B_ball := by simp [B_ball, hd_p0, hr₁.le]
    let G_obj : ℝ × ℝ → ℝ := fun q ↦ (r₁ ^ 2 - d q ^ 2) ^ 2 * ψ q.1 q.2
    have hG_cont : ContinuousOn G_obj B_ball := by
      refine ((continuousOn_const.sub (hd_cont.continuousOn.pow 2)).pow 2).mul ?_
      exact hψ_smooth.continuousOn.mono fun q hq ↦ ⟨trivial, hU₁_pos q (hball_in_U1 q hq)⟩
    obtain ⟨q₀, hq₀_B, hq₀_max⟩ := (hd_compact r₁).exists_isMaxOn ⟨(z₀, ρ₀), hp0_mem_B⟩ hG_cont
    have hG_p0 : G_obj (z₀, ρ₀) = r₁ ^ 4 * ψ z₀ ρ₀ := by
      dsimp only [G_obj]; rw [hd_p0]; ring
    have hG_q0_pos : 0 < G_obj q₀ :=
      lt_of_lt_of_le (mul_pos (pow_pos hr₁ 4) hψ0_le) (hG_p0 ▸ hq₀_max hp0_mem_B)
    have hq₀_U1 : q₀ ∈ U₁ := hball_in_U1 q₀ hq₀_B
    have hq₀_ρ : 0 < q₀.2 := hU₁_pos q₀ hq₀_U1
    have hψ_q0_pos : 0 < ψ q₀.1 q₀.2 := by
      by_contra hle
      push Not at hle
      have h0 : ψ q₀.1 q₀.2 = 0 := le_antisymm hle (hψ_nonneg q₀.1 q₀.2 hq₀_ρ)
      dsimp only [G_obj] at hG_q0_pos
      rw [h0, mul_zero] at hG_q0_pos
      exact lt_irrefl 0 hG_q0_pos
    have hr₀_lt_r1 : d q₀ < r₁ := by
      refine lt_of_le_of_ne hq₀_B fun heq ↦ ?_
      dsimp only [G_obj] at hG_q0_pos
      rw [heq, sub_self, zero_pow two_ne_zero, zero_mul] at hG_q0_pos
      exact lt_irrefl 0 hG_q0_pos
    rcases (hd_nn q₀).eq_or_lt with hr₀_zero | hr₀_pos
    · exact chengYau_case_zero bh hψ_smooth hψ_nonneg hc₀ hψ_sub hγ_hat_smooth hγ_hat_eq_U₁
        hd_nn hd_tri hr₁ hq₀_U1 hq₀_ρ hψ_q0_pos (fun q hq ↦ hq₀_max hq) hd_p0 hr₀_zero
    · obtain ⟨σ, hσ_smooth, hσ0, hσ_r0, hσ_min, hσ_le_s, hσ_unit⟩ := hd_geod hr₀_pos
      exact chengYau_case_pos bh hψ_smooth hψ_nonneg hc₀ hψ_sub hγ_hat_smooth hU₁_open hU₁_pos
        hγ_hat_eq_U₁ hd_nn hd_tri hball_in_U1 hd_p0 hr₁ hq₀_ρ hψ_q0_pos hr₀_pos hr₀_lt_r1
        (fun q hq ↦ hq₀_max hq) hσ_smooth hσ0 hσ_r0 hσ_min hσ_le_s hσ_unit
  have hd_bdy_pos : 0 < bh.distBdy z₀ ρ₀ := bh.distBdy_pos hρ₀
  rw [le_div_iff₀ (sq_pos_of_pos hd_bdy_pos)]
  by_cases hψ0_zero : ψ z₀ ρ₀ = 0
  · rw [hψ0_zero, zero_mul]; positivity
  have hψ0_pos : 0 < ψ z₀ ρ₀ := lt_of_le_of_ne (hψ_nonneg z₀ ρ₀ hρ₀) (Ne.symm hψ0_zero)
  suffices h_le_sqrt : bh.distBdy z₀ ρ₀ ≤ Real.sqrt ((32 / c₀) / ψ z₀ ρ₀) by
    have hsq := pow_le_pow_left₀ hd_bdy_pos.le h_le_sqrt 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact (le_div_iff₀' hψ0_pos).mp hsq
  rw [bh.distBdy_def]
  have : Nonempty (Ioo (0 : ℝ) ρ₀) := ⟨⟨ρ₀ / 2, half_pos hρ₀, half_lt_self hρ₀⟩⟩
  refine ciSup_le fun ⟨ε, hε0, hερ₀⟩ ↦ ?_
  by_contra h_gt
  push Not at h_gt
  set r₁ := (Real.sqrt ((32 / c₀) / ψ z₀ ρ₀) + bh.distToCircle ε z₀ ρ₀) / 2 with hr₁_def
  have hr₁_gt : Real.sqrt ((32 / c₀) / ψ z₀ ρ₀) < r₁ := by linarith [hr₁_def]
  have hr₁_lt : r₁ < bh.distToCircle ε z₀ ρ₀ := by linarith [hr₁_def]
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (Real.sqrt_nonneg _) hr₁_gt
  have h_est := h_for_r1 ε hε0 hερ₀ r₁ hr₁_pos hr₁_lt
  have hr1_sq_le : r₁ ^ 2 ≤ (32 / c₀) / ψ z₀ ρ₀ := by
    rw [le_div_iff₀' hψ0_pos]
    exact (le_div_iff₀ (sq_pos_of_pos hr₁_pos)).mp h_est
  have hr1_le : r₁ ≤ Real.sqrt ((32 / c₀) / ψ z₀ ρ₀) := by
    rw [← Real.sqrt_sq hr₁_pos.le]
    exact Real.sqrt_le_sqrt hr1_sq_le
  linarith

end PeriodicStationaryAxisymmetricBlackHole

end Papers.arxiv_2407_16960
