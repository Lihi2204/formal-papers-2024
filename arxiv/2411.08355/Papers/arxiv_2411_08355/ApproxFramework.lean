module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.Algorithm

/-!
# SOCO Approximation Framework for Single-Agent and Multi-Agent ROBD

This module formalizes the smoothed online convex optimization (SOCO) approximation framework
quantifying the cumulative effect of per-round objective and iterate errors `(ε₁, ε₂)` on both
single-agent ROBD and coupled heterogeneous multi-agent ROBD from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **Heterogeneous multi-agent approximate ROBD**: `totalCost_approx_coupledF_le_totalCost`,
  `totalCost_approx_coupledF_le_optTotalCost`, `hasAsymptoticCR_approx_coupledF`.
* **Single-agent SOCO carriers and `N = 1` reduction**: `singleAgentPrev`, `singleAgentRobdF`,
  `singleAgentTotalCost`, `singleAgentOptCost`, `crRobd`, `crRobdTight`,
  `coupledF_fin_one_empty`, `totalCost_fin_one_empty`, `optTotalCost_fin_one_empty`.
* **Single-agent ROBD approximation bounds and sharpness**:
  `singleAgentTotalCost_approx_robd_le_totalCost`, `singleAgentTotalCost_approx_robd_le_optCost`,
  `singleAgentTotalCost_approx_tight_le_totalCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_le_totalCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_le_optCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_stabilized_le_totalCost`,
  `singleAgentTotalCost_approx_stabilized_le_optCost`,
  `hasAsymptoticCR_singleAgent_approx_robd`, `singleAgent_approx_lam_one_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec: main_results}` / Subsection "SOCO Approximation framework", Theorem
  `\ref{main_thm: approx_robd_cr}` (`main.tex:753-783`): `singleAgentRobdF`,
  `singleAgentTotalCost`, `singleAgentOptCost`, `singleAgentTotalCost_approx_robd_le_totalCost`,
  `singleAgentTotalCost_approx_robd_le_optCost`, `hasAsymptoticCR_singleAgent_approx_robd`.
* Appendix `\ref{appendix_sec: approx_robd}` (`\eqref{eqn29}`, `\eqref{eqn30}`,
  `main.tex:1453-1498`): `crRobd`, `crRobdTight`,
  `singleAgentTotalCost_approx_tight_le_totalCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_le_totalCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_le_optCost_of_le_robdLambda`,
  `singleAgentTotalCost_approx_stabilized_le_totalCost`,
  `singleAgentTotalCost_approx_stabilized_le_optCost`.
* Appendix `\ref{appendix_ssec: ACORD_CR}` (`\eqref{eqn31}`, `main.tex:1606-1630`):
  `totalCost_approx_coupledF_le_totalCost`, `totalCost_approx_coupledF_le_optTotalCost`,
  `hasAsymptoticCR_approx_coupledF`.

## Formalization Notes

* In `main.tex:1490`, `CR_{ROBD}` is written with `\min\{1/\lambda_1, 1 + \lambda_1/\mu\}` instead
  of `\max\{1/\lambda_1, 1 + \lambda_1/\mu\}` (compare `main.tex:916`).
* In `main.tex:1473` and `1624`, the intermediate pointwise inequality
  `((\mu + \lambda_1)/2) \|x_t - x_t^*\|_2^2 \le 2(H_t + \lambda_1 M_t + H_t^* + \lambda_1 M_t^*)`
  need not hold when `x_t` is far from the minimizer of `f_t`. For `\lambda_1 = robdLambda \mu`
  (and all `0 < \lambda_1 \le robdLambda \mu`), both Theorem `\ref{main_thm: approx_robd_cr}` and
  `\eqref{eqn31}` hold verbatim by scaled-Lyapunov telescoping. For
  `robdLambda \mu < \lambda_1 \le 1` in `main.tex:1486-1493`, the unstabilized condition
  `2 \epsilon_2 \sqrt{\mu + \lambda_1} / \lambda_1 < 1` is insufficient, as witnessed by
  `singleAgent_approx_lam_one_counterexample`; replacing the perturbation ratio with
  `2 \epsilon_2 \sqrt{\mu + \lambda_1} \max(1/\lambda_1, (\mu + \lambda_1)/\mu) < 1` repairs the
  bound across all `\lambda_1 \in (0, 1]`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2411_08355

/-! ### 1. Scaled-Lyapunov Master Bound for Approximate Coupled ROBD -/

section MasterBound

private lemma norm_smul_add_smul_sq_af {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p q : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma coupledF_isMinOn_quad_le {N d r : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev xTil : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsc : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (hmin : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ xTil)
    (y : Fin N → EuclideanSpace ℝ (Fin d)) :
    coupledF f lam β A src tgt xPrev xTil +
        ∑ i : Fin N, ((μ i + lam i) / 2) * ‖y i - xTil i‖ ^ 2 ≤
      coupledF f lam β A src tgt xPrev y := by
  let Q : ℝ := ∑ i : Fin N, ((μ i + lam i) / 2) * ‖y i - xTil i‖ ^ 2
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (1 - s) * Q ≤ coupledF f lam β A src tgt xPrev y -
        coupledF f lam β A src tgt xPrev xTil := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have ha : 0 ≤ 1 - s := sub_nonneg.2 hs.2.le
    have hb : 0 ≤ s := hs.1.le
    have hab : (1 - s) + s = 1 := sub_add_cancel 1 s
    let xs : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (1 - s) • xTil i + s • y i
    have hm : coupledF f lam β A src tgt xPrev xTil ≤ coupledF f lam β A src tgt xPrev xs :=
      hmin (mem_univ xs)
    have hpt : ∀ i : Fin N,
        f i (xs i) + (lam i / 2) * ‖xs i - xPrev i‖ ^ 2 ≤
          (1 - s) * (f i (xTil i) + (lam i / 2) * ‖xTil i - xPrev i‖ ^ 2) +
            s * (f i (y i) + (lam i / 2) * ‖y i - xPrev i‖ ^ 2) -
            (1 - s) * s * (((μ i + lam i) / 2) * ‖y i - xTil i‖ ^ 2) := fun i ↦ by
      have hf_i : f i (xs i) ≤ (1 - s) * f i (xTil i) + s * f i (y i) -
          (1 - s) * s * (μ i / 2 * ‖y i - xTil i‖ ^ 2) := by
        simpa only [xs, smul_eq_mul, norm_sub_rev (xTil i) (y i)] using
          (hsc i).2 (mem_univ (xTil i)) (mem_univ (y i)) ha hb hab
      have hcomb : xs i - xPrev i = (1 - s) • (xTil i - xPrev i) + s • (y i - xPrev i) := by
        dsimp only [xs]; module
      have hdiff : (xTil i - xPrev i) - (y i - xPrev i) = xTil i - y i := by abel
      have hsw_i : (lam i / 2) * ‖xs i - xPrev i‖ ^ 2 =
          (1 - s) * ((lam i / 2) * ‖xTil i - xPrev i‖ ^ 2) +
            s * ((lam i / 2) * ‖y i - xPrev i‖ ^ 2) -
            (1 - s) * s * ((lam i / 2) * ‖y i - xTil i‖ ^ 2) := by
        rw [hcomb, norm_smul_add_smul_sq_af _ _ hab, hdiff, norm_sub_rev (xTil i) (y i)]; ring
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hdis : roundDissimCost A src tgt β xs ≤
        (1 - s) * roundDissimCost A src tgt β xTil + s * roundDissimCost A src tgt β y := by
      simp only [roundDissimCost_def]
      have hedge : ∀ e : E,
          ‖(A e).toEuclideanLin (xs (src e)) - (A e).toEuclideanLin (xs (tgt e))‖ ^ 2 ≤
            (1 - s) *
              ‖(A e).toEuclideanLin (xTil (src e)) - (A e).toEuclideanLin (xTil (tgt e))‖ ^ 2 +
            s * ‖(A e).toEuclideanLin (y (src e)) - (A e).toEuclideanLin (y (tgt e))‖ ^ 2 :=
        fun e ↦ by
          let u := (A e).toEuclideanLin (xTil (src e)) - (A e).toEuclideanLin (xTil (tgt e))
          let v := (A e).toEuclideanLin (y (src e)) - (A e).toEuclideanLin (y (tgt e))
          have hlin : (A e).toEuclideanLin (xs (src e)) - (A e).toEuclideanLin (xs (tgt e)) =
              (1 - s) • u + s • v := by simp only [xs, u, v, map_add, map_smul]; module
          rw [hlin, norm_smul_add_smul_sq_af u v hab]
          exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hedge e)
        (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
      linarith
    simp only [coupledF_def, Finset.sum_add_distrib] at hm ⊢
    exact le_of_mul_le_mul_left (a := s) (by dsimp only [Q]; linarith) hs.1
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) * Q) (𝓝[>] 0) (𝓝 ((1 - 0) * Q)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  linarith [le_of_tendsto hlim hev]

private def approxPotential {N d : ℕ} (μ lam : Fin N → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ((μ i + lam i) / 2) * ‖z i - y i‖ ^ 2

private lemma approxPotential_perturbation {N d : ℕ} {μ lam : Fin N → ℝ} {S ε₂ : ℝ}
    (hcurv_nn : ∀ i, 0 ≤ μ i + lam i) (hS_nn : 0 ≤ S) (hS_sq : ∀ i, μ i + lam i ≤ S ^ 2)
    (hε₂ : 0 ≤ ε₂) {x xTil : Fin N → EuclideanSpace ℝ (Fin d)}
    (hdist : ‖WithLp.toLp 2 x - WithLp.toLp 2 xTil‖ ≤ ε₂)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (1 - ε₂ * S) * approxPotential μ lam x z - ε₂ * S / 2 ≤ approxPotential μ lam xTil z := by
  rcases (mul_nonneg hε₂ hS_nn).eq_or_lt with hc0 | hc_pos
  · rcases mul_eq_zero.1 hc0.symm with rfl | rfl
    · have hxeq : x = xTil := WithLp.toLp_injective 2
        (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hdist (norm_nonneg _))))
      subst hxeq; simp only [zero_mul, sub_zero, one_mul, zero_div, le_refl]
    · have h0 : ∀ i, μ i + lam i = 0 := fun i ↦ by
        have hle := hS_sq i; norm_num at hle; linarith [hcurv_nn i]
      simp only [approxPotential, h0, zero_div, zero_mul, Finset.sum_const_zero, mul_zero,
        sub_zero, le_refl]
  · set c : ℝ := ε₂ * S
    have hε₂_pos : 0 < ε₂ := by
      by_contra hle
      have h0 : ε₂ = 0 := le_antisymm (not_lt.1 hle) hε₂
      simp only [c, h0, zero_mul, lt_self_iff_false] at hc_pos
    have hpt : ∀ i : Fin N,
        (1 - c) * (((μ i + lam i) / 2) * ‖z i - x i‖ ^ 2) -
            (S ^ 2 / (2 * c)) * ‖xTil i - x i‖ ^ 2 ≤
          ((μ i + lam i) / 2) * ‖z i - xTil i‖ ^ 2 := fun i ↦ by
      let di := xTil i - x i
      let ei := x i - z i
      have hsplit : z i - xTil i = -(di + ei) := by dsimp only [di, ei]; abel
      have hze : ‖z i - x i‖ = ‖ei‖ := norm_sub_rev (z i) (x i)
      have hin : -‖di‖ * ‖ei‖ ≤ ⟪di, ei⟫_ℝ := by
        linarith [(abs_le.1 (abs_real_inner_le_norm di ei)).1]
      have hnorm_ge : ‖z i - x i‖ ^ 2 - 2 * ‖di‖ * ‖ei‖ ≤ ‖z i - xTil i‖ ^ 2 := by
        rw [hsplit, norm_neg, norm_add_sq_real, hze]; nlinarith [sq_nonneg ‖di‖]
      have hyoung : -(1 / c) * ‖di‖ ^ 2 - c * ‖ei‖ ^ 2 ≤ -2 * ‖di‖ * ‖ei‖ := by
        have hmul : 2 * c * ‖di‖ * ‖ei‖ ≤ ‖di‖ ^ 2 + c ^ 2 * ‖ei‖ ^ 2 := by
          nlinarith [sq_nonneg (‖di‖ - c * ‖ei‖)]
        have hdiv := (div_le_div_iff_of_pos_right hc_pos).2 hmul
        field_simp [hc_pos.ne'] at hdiv ⊢; linarith
      have hcomb : (1 - c) * ‖z i - x i‖ ^ 2 - (1 / c) * ‖di‖ ^ 2 ≤ ‖z i - xTil i‖ ^ 2 := by
        rw [← hze] at hyoung hnorm_ge; linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb
        (div_nonneg (hcurv_nn i) (by norm_num : (0 : ℝ) ≤ 2))
      have hS_step : ((μ i + lam i) / 2) * ((1 / c) * ‖di‖ ^ 2) ≤
          (S ^ 2 / (2 * c)) * ‖di‖ ^ 2 := by
        have hdiv : (μ i + lam i) / (2 * c) ≤ S ^ 2 / (2 * c) :=
          div_le_div_of_nonneg_right (hS_sq i) (by positivity)
        linarith [mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖di‖),
          show ((μ i + lam i) / 2) * ((1 / c) * ‖di‖ ^ 2) =
            ((μ i + lam i) / (2 * c)) * ‖di‖ ^ 2 by ring]
      linarith [show ((μ i + lam i) / 2) * ((1 - c) * ‖z i - x i‖ ^ 2 - (1 / c) * ‖di‖ ^ 2) =
        (1 - c) * (((μ i + lam i) / 2) * ‖z i - x i‖ ^ 2) -
          ((μ i + lam i) / 2) * ((1 / c) * ‖di‖ ^ 2) by ring]
    have hsum_d : ∑ i : Fin N, ‖xTil i - x i‖ ^ 2 ≤ ε₂ ^ 2 := by
      have hlp : ∑ i : Fin N, ‖xTil i - x i‖ ^ 2 =
          ‖WithLp.toLp 2 x - WithLp.toLp 2 xTil‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change ‖xTil i - x i‖ ^ 2 = ‖x i - xTil i‖ ^ 2; rw [norm_sub_rev]
      rw [hlp]; exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hd_bound : (S ^ 2 / (2 * c)) * ∑ i : Fin N, ‖xTil i - x i‖ ^ 2 ≤ ε₂ * S / 2 := by
      refine (mul_le_mul_of_nonneg_left hsum_d (by positivity)).trans_eq ?_
      dsimp only [c]; field_simp [hc_pos.ne', hε₂_pos.ne']
    dsimp only [approxPotential, c] at hsum hd_bound ⊢
    linarith

private lemma switching_sub_scaled_potential_le {d : ℕ} {μi lami εS w : ℝ}
    (hμ : 0 < μi) (hlam : 0 < lami) (hw_nn : 0 ≤ w) (hw_lt : w < 1)
    (hcurv : εS * (μi + lami) ≤ (w / 2) * μi)
    (xStar_t prev prevStar : EuclideanSpace ℝ (Fin d)) :
    (lami / 2) * ‖xStar_t - prev‖ ^ 2 - (1 - εS) * ((μi + lami) / 2) * ‖prevStar - prev‖ ^ 2 ≤
      (1 / (1 - w / 2)) * (lami * (1 + lami / μi)) *
        ((1 / 2 : ℝ) * ‖xStar_t - prevStar‖ ^ 2) := by
  let Δ : ℝ := ‖xStar_t - prevStar‖
  let D : ℝ := ‖prevStar - prev‖
  have htri : ‖xStar_t - prev‖ ^ 2 ≤ Δ ^ 2 + 2 * Δ * D + D ^ 2 := by
    have h1 : ‖xStar_t - prev‖ ≤ Δ + D := by
      simpa only [Δ, D, sub_add_sub_cancel] using
        norm_add_le (xStar_t - prevStar) (prevStar - prev)
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have hsw : (lami / 2) * ‖xStar_t - prev‖ ^ 2 ≤
      (lami / 2) * Δ ^ 2 + lami * Δ * D + (lami / 2) * D ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ lami / 2)]
  let γ : ℝ := (1 - w / 2) * μi
  have hγ_pos : 0 < γ := mul_pos (by linarith) hμ
  have hslack : γ ≤ (1 - εS) * (μi + lami) - lami := by dsimp only [γ]; linarith
  have hd_term : (lami / 2) * D ^ 2 - (1 - εS) * ((μi + lami) / 2) * D ^ 2 ≤
      -(γ / 2) * D ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hslack (by positivity : 0 ≤ D ^ 2 / 2)]
  have hcomp : lami * Δ * D - (γ / 2) * D ^ 2 ≤ (lami ^ 2 / (2 * γ)) * Δ ^ 2 := by
    have hsq : 0 ≤ (γ / 2) * (D - (lami / γ) * Δ) ^ 2 := by positivity
    have hexp : (lami ^ 2 / (2 * γ)) * Δ ^ 2 - (lami * Δ * D - (γ / 2) * D ^ 2) =
        (γ / 2) * (D - (lami / γ) * Δ) ^ 2 := by field_simp [hγ_pos.ne']; ring
    linarith
  have hcoef : lami + lami ^ 2 / γ ≤ (1 / (1 - w / 2)) * (lami * (1 + lami / μi)) := by
    have hw_pos : 0 < 1 - w / 2 := by linarith
    have hone_le : 1 ≤ 1 / (1 - w / 2) := one_le_one_div hw_pos (by linarith)
    have hrew : lami ^ 2 / γ = (1 / (1 - w / 2)) * (lami ^ 2 / μi) := by
      dsimp only [γ]; field_simp [hw_pos.ne', hμ.ne']
    rw [hrew]
    nlinarith [show (1 / (1 - w / 2)) * lami + (1 / (1 - w / 2)) * (lami ^ 2 / μi) =
      (1 / (1 - w / 2)) * (lami * (1 + lami / μi)) by ring]
  have hcoef_mul : (lami / 2) * Δ ^ 2 + (lami ^ 2 / (2 * γ)) * Δ ^ 2 ≤
      (1 / (1 - w / 2)) * (lami * (1 + lami / μi)) * ((1 / 2 : ℝ) * Δ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (1 / 2 : ℝ) * Δ ^ 2),
      show (lami + lami ^ 2 / γ) * ((1 / 2 : ℝ) * Δ ^ 2) =
        (lami / 2) * Δ ^ 2 + (lami ^ 2 / (2 * γ)) * Δ ^ 2 by
        dsimp only [Δ]; field_simp [hγ_pos.ne']]
  dsimp only [Δ, D] at hsw hd_term hcomp hcoef_mul
  linarith

private lemma sum_sub_prevAction_eq_last {m N d : ℕ}
    (g : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x xStar : Fin (m + 1) → Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin (m + 1), (g (x t) (xStar t) - g (prevAction x x0 t) (prevAction xStar x0 t)) =
      g (x (Fin.last m)) (xStar (Fin.last m)) - g x0 x0 := by
  induction m with
  | zero => rw [Fin.sum_univ_one]; simp only [Fin.last_zero, prevAction_zero]
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ (z : Fin (m + 2) → Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin (m + 1)),
          prevAction z x0 s.castSucc = prevAction (fun r ↦ z r.castSucc) x0 s := fun z s ↦ by
        simp only [prevAction_def, Fin.val_castSucc]; split_ifs <;> rfl
      simp_rw [hcast]
      rw [ih (fun r ↦ x r.castSucc) (fun r ↦ xStar r.castSucc)]
      rw [(Fin.succ_last m).symm, prevAction_succ, prevAction_succ]; ring

private lemma sum_sub_prevAction_nonneg {T N d : ℕ}
    (g : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (hg0 : g x0 x0 = 0) (hgnn : ∀ y z, 0 ≤ g y z)
    (x xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ t : Fin T, (g (x t) (xStar t) - g (prevAction x x0 t) (prevAction xStar x0 t)) := by
  cases T with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  | succ m => rw [sum_sub_prevAction_eq_last g x0 x xStar, hg0, sub_zero]; exact hgnn _ _

private lemma totalCost_approx_coupledF_master {T N d : ℕ} [NeZero N] {r : Fin T → ℕ}
    {E : Fin T → Type*} [∀ t, Fintype (E t)]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ}
    {β ε₁ ε₂ S lamMin cr w : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hlam_pos : ∀ i, 0 < lam i) (hlam_le : ∀ i, lam i ≤ 1)
    (hlamMin_pos : 0 < lamMin) (hlamMin_le : ∀ i, lamMin ≤ lam i)
    (hS_nn : 0 ≤ S) (hS_sq : ∀ i, μ i + lam i ≤ S ^ 2)
    (hcr_inv : 1 / lamMin ≤ cr) (hcr_sw : ∀ i, (lam i * (1 + lam i / μ i)) / lamMin ≤ cr)
    (hw_nn : 0 ≤ w) (hw_lt : w < 1) (hw_u : 2 * ε₂ * S / lamMin ≤ w)
    (hw_curv : ∀ i, (ε₂ * S) * (μ i + lam i) ≤ (w / 2) * μ i)
    (hβ : 0 ≤ β) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hsc : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hf_nn : ∀ t i y, 0 ≤ f t i y)
    (hmin : ∀ t, IsMinOn (coupledF (f t) lam β (A t) (src t) (tgt t) (prevAction x x0 t))
      Set.univ (xTil t))
    (hgap : ∀ t, coupledF (f t) lam β (A t) (src t) (tgt t) (prevAction x x0 t) (x t) -
      coupledF (f t) lam β (A t) (src t) (tgt t) (prevAction x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xTil t)‖ ≤ ε₂)
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 x ≤
      ((cr + w) / (1 - w)) * totalCost f A src tgt β x0 xStar +
        (((ε₂ * S / (2 * lamMin) + ε₁ / lamMin)) / (1 - w)) * (T : ℝ) := by
  have hlamMin_le_one : lamMin ≤ 1 := (hlamMin_le 0).trans (hlam_le 0)
  have hεS_le : ε₂ * S ≤ (w / 2) * lamMin := by
    linarith [(div_le_iff₀ hlamMin_pos).1 hw_u]
  have h1_sub_pos : 0 < 1 - ε₂ * S := by nlinarith
  have hcurv_nn : ∀ i, 0 ≤ μ i + lam i := fun i ↦ add_nonneg (hμ i).le (hlam_pos i).le
  let φTil : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun y z ↦ (1 - ε₂ * S) * approxPotential μ lam y z
  have hφ0 : φTil x0 x0 = 0 := by
    simp only [φTil, approxPotential, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]
  have hφnn : ∀ y z, 0 ≤ φTil y z := fun y z ↦
    mul_nonneg h1_sub_pos.le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (hcurv_nn i) (by norm_num)) (sq_nonneg _))
  have hw2_pos : 0 < 1 - w / 2 := by linarith
  have hcr_pos : 0 ≤ cr := (div_pos zero_lt_one hlamMin_pos).le.trans hcr_inv
  have hround : ∀ t : Fin T,
      lamMin * (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
          roundSwitchingCost (prevAction x x0 t) (x t)) +
        (φTil (x t) (xStar t) - φTil (prevAction x x0 t) (prevAction xStar x0 t)) ≤
      (lamMin * cr / (1 - w / 2)) *
          (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (xStar t) +
            roundSwitchingCost (prevAction xStar x0 t) (xStar t)) +
        (ε₂ * S / 2 + ε₁) := fun t ↦ by
    let prev := prevAction x x0 t
    let prevStar := prevAction xStar x0 t
    have hstepA := coupledF_isMinOn_quad_le (hsc t) hβ (hmin t) (xStar t)
    have hgap_t := hgap t
    rw [coupledF_eq_roundHittingPlusDissim_add, coupledF_eq_roundHittingPlusDissim_add]
      at hstepA hgap_t
    have hpert := approxPotential_perturbation hcurv_nn hS_nn hS_sq hε₂ (hdist t) (xStar t)
    have hlhs_le : lamMin * (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
          roundSwitchingCost prev (x t)) ≤
        roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
          ∑ i : Fin N, (lam i / 2) * ‖x t i - prev i‖ ^ 2 := by
      have hH_nn := roundHittingPlusDissim_nonneg (A := A t) (src := src t) (tgt := tgt t)
        (hf_nn t) hβ (x t)
      have hM_le : lamMin * roundSwitchingCost prev (x t) ≤
          ∑ i : Fin N, (lam i / 2) * ‖x t i - prev i‖ ^ 2 := by
        rw [roundSwitchingCost_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
          nlinarith [hlamMin_le i, sq_nonneg ‖x t i - prev i‖]
      nlinarith
    have hsw_sum : (∑ i : Fin N, (lam i / 2) * ‖xStar t i - prev i‖ ^ 2) - φTil prev prevStar ≤
        (lamMin * cr / (1 - w / 2)) * roundSwitchingCost prevStar (xStar t) := by
      dsimp only [φTil, approxPotential]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, roundSwitchingCost_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := switching_sub_scaled_potential_le (hμ i) (hlam_pos i) hw_nn hw_lt (hw_curv i)
        (xStar t i) (prev i) (prevStar i)
      have hcri : lam i * (1 + lam i / μ i) ≤ lamMin * cr := by
        linarith [(div_le_iff₀ hlamMin_pos).1 (hcr_sw i)]
      have hcoef_le : (1 / (1 - w / 2)) * (lam i * (1 + lam i / μ i)) ≤
          lamMin * cr / (1 - w / 2) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hcri hw2_pos.le
      simpa only [mul_assoc] using hi.trans (mul_le_mul_of_nonneg_right hcoef_le (by positivity))
    have hHstar_le : roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (xStar t) ≤
        (lamMin * cr / (1 - w / 2)) *
          roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (xStar t) := by
      have hHstar_nn := roundHittingPlusDissim_nonneg (A := A t) (src := src t) (tgt := tgt t)
        (hf_nn t) hβ (xStar t)
      have h1_le_div : 1 ≤ lamMin * cr / (1 - w / 2) :=
        (le_div_iff₀ hw2_pos).2 (by linarith [(div_le_iff₀ hlamMin_pos).1 hcr_inv])
      nlinarith
    dsimp only [φTil, approxPotential, prev, prevStar] at hstepA hgap_t hpert hlhs_le hsw_sum ⊢
    linarith
  have hsum_rounds := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hround t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_rounds
  have htele := sum_sub_prevAction_nonneg φTil x0 hφ0 hφnn x xStar
  have hmul_total : lamMin * totalCost f A src tgt β x0 x ≤
      (lamMin * cr / (1 - w / 2)) * totalCost f A src tgt β x0 xStar +
        (T : ℝ) * (ε₂ * S / 2 + ε₁) := by
    rw [totalCost_def, totalCost_def, Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith
  have hdiv_total : totalCost f A src tgt β x0 x ≤
      (cr / (1 - w / 2)) * totalCost f A src tgt β x0 xStar +
        (ε₂ * S / (2 * lamMin) + ε₁ / lamMin) * (T : ℝ) := by
    have h : totalCost f A src tgt β x0 x ≤
        ((lamMin * cr / (1 - w / 2)) * totalCost f A src tgt β x0 xStar +
          (T : ℝ) * (ε₂ * S / 2 + ε₁)) / lamMin := (le_div_iff₀ hlamMin_pos).2 (by linarith)
    have hrew : ((lamMin * cr / (1 - w / 2)) * totalCost f A src tgt β x0 xStar +
          (T : ℝ) * (ε₂ * S / 2 + ε₁)) / lamMin =
        (cr / (1 - w / 2)) * totalCost f A src tgt β x0 xStar +
          (ε₂ * S / (2 * lamMin) + ε₁ / lamMin) * (T : ℝ) := by
      field_simp [hlamMin_pos.ne', hw2_pos.ne']
    linarith
  have hw1_pos : 0 < 1 - w := by linarith
  have hcr_le : cr / (1 - w / 2) ≤ (cr + w) / (1 - w) :=
    (div_le_div_iff₀ hw2_pos hw1_pos).2 (by nlinarith)
  have hadd_nn : 0 ≤ ε₂ * S / (2 * lamMin) + ε₁ / lamMin := by positivity
  have hadd_le : ε₂ * S / (2 * lamMin) + ε₁ / lamMin ≤
      (ε₂ * S / (2 * lamMin) + ε₁ / lamMin) / (1 - w) :=
    (le_div_iff₀ hw1_pos).2 (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hcr_le (totalCost_nonneg hf_nn A src tgt hβ x0 xStar),
    mul_le_mul_of_nonneg_right hadd_le (Nat.cast_nonneg T)]

end MasterBound

/-! ### 2. Heterogeneous Multi-Agent Approximate ROBD Bounds -/

section MultiAgentApprox

variable {T N d : ℕ} [NeZero N] {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]

/-- Cumulative cost guarantee for approximate per-round minimization of `coupledF` with
heterogeneous ROBD parameters `robdLambda (μ i)` against any offline trajectory `xStar`. -/
theorem totalCost_approx_coupledF_le_totalCost
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β ε₁ ε₂ : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β)
    (hu : 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ < 1)
    (hsc : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hf_nn : ∀ t i y, 0 ≤ f t i y)
    (hmin : ∀ t, IsMinOn
      (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t))
      Set.univ (xTil t))
    (hgap : ∀ t,
      coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
          (prevAction x x0 t) (x t) -
        coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)
          (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xTil t)‖ ≤ ε₂)
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 x ≤
      ((crStar (minMu μ) + 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ) /
          (1 - 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ)) *
        totalCost f A src tgt β x0 xStar +
      (((ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / (2 * minRobdLambda μ) +
          ε₁ / minRobdLambda μ)) /
        (1 - 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ)) * (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [totalCost_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      CharP.cast_eq_zero, add_zero, le_refl]
  · let t0 : Fin T := ⟨0, hT⟩
    have hε₁ : 0 ≤ ε₁ := (sub_nonneg.2 (hmin t0 (mem_univ (x t0)))).trans (hgap t0)
    have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans (hdist t0)
    let S : ℝ := Real.sqrt (maxMuPlusRobdLambda μ)
    let lamMin : ℝ := minRobdLambda μ
    let u : ℝ := 2 * ε₂ * S / lamMin
    have hlamMin_pos : 0 < lamMin := minRobdLambda_pos hμ
    have hS_sq : ∀ i, μ i + robdLambda (μ i) ≤ S ^ 2 := fun i ↦ by
      rw [Real.sq_sqrt (maxMuPlusRobdLambda_pos hμ).le]; exact le_maxMuPlusRobdLambda μ i
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε₂)
      (Real.sqrt_nonneg _)) hlamMin_pos.le
    have hcr_eq : 1 / lamMin = crStar (minMu μ) := one_div_minRobdLambda_eq_crStar_minMu hμ
    have hcurv : ∀ i, (ε₂ * S) * (μ i + robdLambda (μ i)) ≤ (u / 2) * μ i := fun i ↦ by
      have hu_mul : ε₂ * S = (u / 2) * lamMin := by dsimp only [u]; field_simp [hlamMin_pos.ne']
      rw [hu_mul]
      have hpos : 0 ≤ μ i + robdLambda (μ i) := add_nonneg (hμ i).le (robdLambda_pos (hμ i)).le
      have hprod : lamMin * (μ i + robdLambda (μ i)) ≤ μ i :=
        (mul_le_mul_of_nonneg_right (minRobdLambda_le μ i) hpos).trans_eq
          (by linear_combination add_robdLambda_mul_robdLambda (hμ i))
      nlinarith
    exact totalCost_approx_coupledF_master hμ (fun i ↦ robdLambda_pos (hμ i))
      (fun i ↦ robdLambda_le_one (hμ i)) hlamMin_pos (minRobdLambda_le μ) (Real.sqrt_nonneg _)
      hS_sq hcr_eq.le (fun i ↦ by rw [robdLambda_mul_add_div (hμ i), hcr_eq]) hu_nn hu le_rfl
      hcurv hβ hε₁ hε₂ hsc hf_nn hmin hgap hdist xStar

/-- Hindsight-optimal cumulative cost bound for approximate per-round minimization of `coupledF`
with heterogeneous ROBD parameters `robdLambda (μ i)`. -/
theorem totalCost_approx_coupledF_le_optTotalCost
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β ε₁ ε₂ : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β)
    (hu : 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ < 1)
    (hsc : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hf_nn : ∀ t i y, 0 ≤ f t i y)
    (hmin : ∀ t, IsMinOn
      (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t))
      Set.univ (xTil t))
    (hgap : ∀ t,
      coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
          (prevAction x x0 t) (x t) -
        coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)
          (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xTil t)‖ ≤ ε₂) :
    totalCost f A src tgt β x0 x ≤
      ((crStar (minMu μ) + 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ) /
          (1 - 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ)) *
        optTotalCost f A src tgt β x0 +
      (((ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / (2 * minRobdLambda μ) +
          ε₁ / minRobdLambda μ)) /
        (1 - 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ)) * (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hopt0 : optTotalCost f A src tgt β x0 = 0 := le_antisymm
      ((optTotalCost_le_totalCost (bddBelow_range_totalCost hf_nn A src tgt hβ x0)
        (fun t ↦ t.elim0)).trans_eq (by simp only [totalCost_def, Finset.univ_eq_empty,
          Finset.sum_empty]))
      (optTotalCost_nonneg hf_nn A src tgt hβ x0)
    simp only [totalCost_def, Finset.univ_eq_empty, Finset.sum_empty, hopt0, mul_zero,
      CharP.cast_eq_zero, add_zero, le_refl]
  · have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans (hdist ⟨0, hT⟩)
    have hu_nn : 0 ≤ 2 * ε₂ * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε₂) (Real.sqrt_nonneg _))
        (minRobdLambda_pos hμ).le
    exact le_mul_optTotalCost_add_of_forall
      (div_nonneg (add_nonneg (crStar_pos (minMu_pos hμ)).le hu_nn) (by linarith))
      (totalCost_approx_coupledF_le_totalCost hμ hβ hu hsc hf_nn hmin hgap hdist)

end MultiAgentApprox

/-! ### 3. Single-Agent SOCO Carriers, ROBD Competitive Ratio, and `N = 1` Reduction -/

section SingleAgentDefs

/-- Single-agent previous action at round `t : Fin T`: `x0` at `t = 0`, and `x (t - 1)` for
`t > 0`. -/
def singleAgentPrev {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Definitional unfolding of `singleAgentPrev`. -/
theorem singleAgentPrev_def {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    singleAgentPrev x x0 t =
      if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  rfl

/-- At round `0`, `singleAgentPrev` returns `x0`. -/
@[simp]
theorem singleAgentPrev_zero {T d : ℕ} [NeZero T] (x : Fin T → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) : singleAgentPrev x x0 0 = x0 := by
  simp only [singleAgentPrev_def, Fin.val_zero, ↓reduceIte]

/-- At successor round `t.succ`, `singleAgentPrev` returns `x t.castSucc`. -/
@[simp]
theorem singleAgentPrev_succ {n d : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    singleAgentPrev x x0 t.succ = x t.castSucc := by
  simp only [singleAgentPrev_def, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]; rfl

/-- Single-agent per-round ROBD surrogate objective `f x + (lam / 2) * ‖x - xPrev‖ ^ 2`. -/
def singleAgentRobdF {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (xPrev x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + (lam / 2) * ‖x - xPrev‖ ^ 2

/-- Definitional unfolding of `singleAgentRobdF`. -/
theorem singleAgentRobdF_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (xPrev x : EuclideanSpace ℝ (Fin d)) :
    singleAgentRobdF f lam xPrev x = f x + (lam / 2) * ‖x - xPrev‖ ^ 2 := by rfl

/-- Single-agent cumulative cost over horizon `T`. -/
def singleAgentTotalCost {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (x : Fin T → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin T, (f t (x t) + (1 / 2 : ℝ) * ‖x t - singleAgentPrev x x0 t‖ ^ 2)

/-- Definitional unfolding of `singleAgentTotalCost`. -/
theorem singleAgentTotalCost_def {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    singleAgentTotalCost f x0 x =
      ∑ t : Fin T, (f t (x t) + (1 / 2 : ℝ) * ‖x t - singleAgentPrev x x0 t‖ ^ 2) := by rfl

/-- Reduction of `coupledF` on `N = 1` with `E = Empty` and `β = 0` to `singleAgentRobdF`. -/
theorem coupledF_fin_one_empty {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (xPrev x : EuclideanSpace ℝ (Fin d)) :
    coupledF (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ lam) 0
      (Empty.elim : Empty → Matrix (Fin r) (Fin d) ℝ) Empty.elim Empty.elim
      (fun _ : Fin 1 ↦ xPrev) (fun _ : Fin 1 ↦ x) =
      singleAgentRobdF f lam xPrev x := by
  simp only [coupledF_def, roundDissimCost_def, Fin.sum_univ_one, Finset.univ_eq_empty,
    Finset.sum_empty, mul_zero, add_zero, singleAgentRobdF_def]

/-- Reduction of `totalCost` on `N = 1` with `E t = Empty` and `β = 0` to
`singleAgentTotalCost`. -/
theorem totalCost_fin_one_empty {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    totalCost (fun t (_ : Fin 1) ↦ f t)
      (fun _ ↦ (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ))
      (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim) 0 (fun _ ↦ x0) (fun t _ ↦ x t) =
      singleAgentTotalCost f x0 x := by
  rw [totalCost_def, singleAgentTotalCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hp : prevAction (fun s (_ : Fin 1) ↦ x s) (fun _ ↦ x0) t 0 = singleAgentPrev x x0 t := by
    simp only [prevAction_def, singleAgentPrev_def]; split_ifs <;> rfl
  simp only [roundHittingPlusDissim_def, roundDissimCost_def, roundSwitchingCost_def,
    Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, hp]

/-- Nonnegativity of `singleAgentTotalCost` when hitting costs are nonnegative. -/
theorem singleAgentTotalCost_nonneg {T d : ℕ} {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t y, 0 ≤ f t y) (x0 : EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    0 ≤ singleAgentTotalCost f x0 x :=
  Finset.sum_nonneg fun t _ ↦ add_nonneg (hf t (x t)) (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Boundedness below of `Set.range (singleAgentTotalCost f x0)` when `0 ≤ f`. -/
theorem bddBelow_range_singleAgentTotalCost {T d : ℕ} {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t y, 0 ≤ f t y) (x0 : EuclideanSpace ℝ (Fin d)) :
    BddBelow (Set.range (singleAgentTotalCost f x0)) :=
  ⟨0, Set.forall_mem_range.2 (singleAgentTotalCost_nonneg hf x0)⟩

/-- Single-agent hindsight optimal cumulative cost `Cost_{OPT}[1, T]`. -/
def singleAgentOptCost {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range (singleAgentTotalCost f x0))

/-- Definitional unfolding of `singleAgentOptCost`. -/
theorem singleAgentOptCost_def {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    singleAgentOptCost f x0 = sInf (Set.range (singleAgentTotalCost f x0)) := by rfl

/-- Reduction of `optTotalCost` on `N = 1` with `E t = Empty` and `β = 0` to
`singleAgentOptCost`. -/
theorem optTotalCost_fin_one_empty {T d : ℕ} (f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    optTotalCost (fun t (_ : Fin 1) ↦ f t)
      (fun _ ↦ (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ))
      (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim) 0 (fun _ ↦ x0) =
      singleAgentOptCost f x0 := by
  rw [optTotalCost_def, singleAgentOptCost_def]
  congr 1; ext c; constructor
  · rintro ⟨x, rfl⟩
    have hfun : x = fun t (_ : Fin 1) ↦ x t 0 := by ext t i; rw [Fin.eq_zero i]
    exact ⟨fun t ↦ x t 0, by rw [hfun, totalCost_fin_one_empty]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun t _ ↦ x t, totalCost_fin_one_empty f x0 x⟩

/-- Hindsight optimality bound `singleAgentOptCost f x0 ≤ singleAgentTotalCost f x0 x`. -/
theorem singleAgentOptCost_le_totalCost {T d : ℕ} {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} (hbdd : BddBelow (Set.range (singleAgentTotalCost f x0)))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    singleAgentOptCost f x0 ≤ singleAgentTotalCost f x0 x :=
  csInf_le hbdd (Set.mem_range_self x)

/-- Nonnegativity of `singleAgentOptCost` when hitting costs are nonnegative. -/
theorem singleAgentOptCost_nonneg {T d : ℕ} {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t y, 0 ≤ f t y) (x0 : EuclideanSpace ℝ (Fin d)) :
    0 ≤ singleAgentOptCost f x0 :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 (singleAgentTotalCost_nonneg hf x0))

/-- Lifting a pointwise single-agent competitive bound against all `xStar` to
`singleAgentOptCost`. -/
theorem le_mul_singleAgentOptCost_add_of_forall {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {x0 : EuclideanSpace ℝ (Fin d)}
    {cAlg cr err : ℝ} (hcr : 0 ≤ cr)
    (hbound : ∀ xStar : Fin T → EuclideanSpace ℝ (Fin d),
      cAlg ≤ cr * singleAgentTotalCost f x0 xStar + err) :
    cAlg ≤ cr * singleAgentOptCost f x0 + err := by
  rw [← optTotalCost_fin_one_empty]
  refine le_mul_optTotalCost_add_of_forall hcr fun xStar ↦ ?_
  have hfun : xStar = fun t (_ : Fin 1) ↦ xStar t 0 := by ext t i; rw [Fin.eq_zero i]
  rw [hfun, totalCost_fin_one_empty]; exact hbound (fun t ↦ xStar t 0)

/-- General ROBD competitive ratio `max (1 / lam) (1 + lam / μ)` for parameter `lam`. -/
def crRobd (μ lam : ℝ) : ℝ := max (1 / lam) (1 + lam / μ)

/-- Definitional unfolding of `crRobd`. -/
theorem crRobd_def (μ lam : ℝ) : crRobd μ lam = max (1 / lam) (1 + lam / μ) := by rfl

/-- Tighter general ROBD competitive ratio `max (1 / lam) (lam * (1 + lam / μ))`. -/
def crRobdTight (μ lam : ℝ) : ℝ := max (1 / lam) (lam * (1 + lam / μ))

/-- Definitional unfolding of `crRobdTight`. -/
theorem crRobdTight_def (μ lam : ℝ) :
    crRobdTight μ lam = max (1 / lam) (lam * (1 + lam / μ)) := by rfl

/-- Dominance `crRobdTight μ lam ≤ crRobd μ lam` for `0 < μ`, `0 < lam`, and `lam ≤ 1`. -/
theorem crRobdTight_le_crRobd {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hle : lam ≤ 1) :
    crRobdTight μ lam ≤ crRobd μ lam := by
  rw [crRobdTight_def, crRobd_def]; refine max_le_max le_rfl ?_
  have hpos : 0 < 1 + lam / μ := by positivity
  nlinarith

/-- For `0 < μ` and `0 < lam ≤ robdLambda μ`, `crRobd μ lam` simplifies to `1 / lam`. -/
theorem crRobd_eq_one_div_of_le_robdLambda {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hle : lam ≤ robdLambda μ) : crRobd μ lam = 1 / lam := by
  rw [crRobd_def, max_eq_left_iff, le_div_iff₀ hlam]
  have hprod : lam * (μ + lam) ≤ μ := by
    have hpos : 0 ≤ μ + lam := by positivity
    nlinarith [robdLambda_pos hμ, add_robdLambda_mul_robdLambda hμ]
  have hrew : (1 + lam / μ) * lam = (lam * (μ + lam)) / μ := by field_simp [hμ.ne']
  rw [hrew, div_le_one hμ]; exact hprod

/-- Evaluation `crRobdTight μ lam = 1 / lam` for `0 < μ` and `0 < lam ≤ robdLambda μ`. -/
theorem crRobdTight_eq_one_div_of_le_robdLambda {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hle : lam ≤ robdLambda μ) : crRobdTight μ lam = 1 / lam :=
  le_antisymm ((crRobdTight_le_crRobd hμ hlam (hle.trans (robdLambda_le_one hμ))).trans_eq
    (crRobd_eq_one_div_of_le_robdLambda hμ hlam hle)) (le_max_left _ _)

/-- At `lam = robdLambda μ`, `crRobd μ (robdLambda μ) = crStar μ`. -/
theorem crRobd_robdLambda {μ : ℝ} (hμ : 0 < μ) : crRobd μ (robdLambda μ) = crStar μ := by
  rw [crRobd_eq_one_div_of_le_robdLambda hμ (robdLambda_pos hμ) le_rfl,
    one_div_robdLambda_eq_crStar hμ]

end SingleAgentDefs

/-! ### 4. Single-Agent ROBD Approximation Theorems, Asymptotic CR, and Sharpness -/

section SingleAgentApprox

private lemma norm_toLp_fin_one {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ a) - WithLp.toLp 2 (fun _ : Fin 1 ↦ b)‖ = ‖a - b‖ := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ a) - WithLp.toLp 2 (fun _ : Fin 1 ↦ b)‖ ^ 2 =
      ‖a - b‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; rfl
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ a) - WithLp.toLp 2 (fun _ : Fin 1 ↦ b)),
    norm_nonneg (a - b)]

/-- Stabilized general-`lam` (`0 < lam ≤ 1`) single-agent ROBD approximation bound against any
offline trajectory `xStar`. -/
theorem singleAgentTotalCost_approx_stabilized_le_totalCost {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hw : 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ) < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) (xStar : Fin T → EuclideanSpace ℝ (Fin d)) :
    let w := 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ)
    singleAgentTotalCost f x0 x ≤
      ((crRobd μ lam + w) / (1 - w)) * singleAgentTotalCost f x0 xStar +
        (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) / (1 - w)) * (T : ℝ) := by
  intro w
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [singleAgentTotalCost_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      CharP.cast_eq_zero, add_zero, le_refl]
  · let t0 : Fin T := ⟨0, hT⟩
    have hε₁ : 0 ≤ ε₁ := (sub_nonneg.2 (hmin t0 (mem_univ (x t0)))).trans (hgap t0)
    have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans (hdist t0)
    let S : ℝ := Real.sqrt (μ + lam)
    have hS_sq : μ + lam ≤ S ^ 2 := (Real.sq_sqrt (by positivity)).ge
    have hw_nn : 0 ≤ w := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε₂)
      (Real.sqrt_nonneg _)) ((div_pos zero_lt_one hlam_pos).le.trans (le_max_left _ _))
    have hw_u : 2 * ε₂ * S / lam ≤ w := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hw_curv : (ε₂ * S) * (μ + lam) ≤ (w / 2) * μ := by
      have hle : 2 * ε₂ * S * ((μ + lam) / μ) ≤ w :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ μ / 2)
      have hrew : 2 * ε₂ * S * ((μ + lam) / μ) * (μ / 2) = (ε₂ * S) * (μ + lam) := by
        field_simp [hμ.ne']
      linarith
    have hprev_eq : ∀ t, prevAction (fun s (_ : Fin 1) ↦ x s) (fun _ ↦ x0) t =
        fun _ ↦ singleAgentPrev x x0 t := fun t ↦ by
      ext _; simp only [prevAction_def, singleAgentPrev_def]; split_ifs <;> rfl
    have hmin1 : ∀ t, IsMinOn
        (coupledF (fun _ : Fin 1 ↦ f t) (fun _ ↦ lam) 0
          (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ) Empty.elim Empty.elim
          (prevAction (fun s (_ : Fin 1) ↦ x s) (fun _ ↦ x0) t))
        Set.univ (fun _ ↦ xTil t) := fun t y _ ↦ by
      change coupledF _ _ _ _ _ _ _ (fun _ ↦ xTil t) ≤ coupledF _ _ _ _ _ _ _ y
      have hy : y = fun _ : Fin 1 ↦ y 0 := by ext i; rw [Fin.eq_zero i]
      rw [hprev_eq t, coupledF_fin_one_empty, hy, coupledF_fin_one_empty]
      exact hmin t (mem_univ (y 0))
    have hgap1 : ∀ t,
        coupledF (fun _ : Fin 1 ↦ f t) (fun _ ↦ lam) 0
          (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ) Empty.elim Empty.elim
          (prevAction (fun s (_ : Fin 1) ↦ x s) (fun _ ↦ x0) t) (fun _ ↦ x t) -
        coupledF (fun _ : Fin 1 ↦ f t) (fun _ ↦ lam) 0
          (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ) Empty.elim Empty.elim
          (prevAction (fun s (_ : Fin 1) ↦ x s) (fun _ ↦ x0) t) (fun _ ↦ xTil t) ≤ ε₁ :=
      fun t ↦ by rw [hprev_eq t, coupledF_fin_one_empty, coupledF_fin_one_empty]; exact hgap t
    have hmaster := totalCost_approx_coupledF_master
      (μ := fun _ : Fin 1 ↦ μ) (lam := fun _ : Fin 1 ↦ lam)
      (A := fun _ ↦ (Empty.elim : Empty → Matrix (Fin 0) (Fin d) ℝ))
      (src := fun _ ↦ Empty.elim) (tgt := fun _ ↦ Empty.elim)
      (fun _ ↦ hμ) (fun _ ↦ hlam_pos) (fun _ ↦ hlam_le) hlam_pos (fun _ ↦ le_rfl)
      (Real.sqrt_nonneg _) (fun _ ↦ hS_sq) (le_max_left (1 / lam) (1 + lam / μ))
      (fun _ ↦ by rw [mul_div_cancel_left₀ _ hlam_pos.ne']; exact le_max_right _ _)
      hw_nn hw hw_u (fun _ ↦ hw_curv) le_rfl hε₁ hε₂
      (fun t _ ↦ hsc t) (fun t _ y ↦ hf_nn t y) hmin1 hgap1
      (fun t ↦ (norm_toLp_fin_one (x t) (xTil t)).trans_le (hdist t)) (fun t _ ↦ xStar t)
    simpa only [totalCost_fin_one_empty, crRobd_def] using hmaster

/-- Stabilized general-`lam` (`0 < lam ≤ 1`) single-agent ROBD approximation bound against
`singleAgentOptCost`. -/
theorem singleAgentTotalCost_approx_stabilized_le_optCost {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hw : 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ) < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) :
    let w := 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ)
    singleAgentTotalCost f x0 x ≤
      ((crRobd μ lam + w) / (1 - w)) * singleAgentOptCost f x0 +
        (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) / (1 - w)) * (T : ℝ) := by
  intro w
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hopt0 : singleAgentOptCost f x0 = 0 := le_antisymm
      ((singleAgentOptCost_le_totalCost (bddBelow_range_singleAgentTotalCost hf_nn x0)
        (fun t ↦ t.elim0)).trans_eq (by simp only [singleAgentTotalCost_def, Finset.univ_eq_empty,
          Finset.sum_empty]))
      (singleAgentOptCost_nonneg hf_nn x0)
    simp only [singleAgentTotalCost_def, Finset.univ_eq_empty, Finset.sum_empty, hopt0, mul_zero,
      CharP.cast_eq_zero, add_zero, le_refl]
  · have hε₂ : 0 ≤ ε₂ := (norm_nonneg _).trans (hdist ⟨0, hT⟩)
    have hcr_pos : 0 ≤ crRobd μ lam := (div_pos zero_lt_one hlam_pos).le.trans (le_max_left _ _)
    have hw_nn : 0 ≤ w := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε₂)
      (Real.sqrt_nonneg _)) ((div_pos zero_lt_one hlam_pos).le.trans (le_max_left _ _))
    exact le_mul_singleAgentOptCost_add_of_forall
      (div_nonneg (add_nonneg hcr_pos hw_nn) (by linarith))
      (singleAgentTotalCost_approx_stabilized_le_totalCost hμ hlam_pos hlam_le hw hsc hf_nn hmin
        hgap hdist)

/-- Exact single-agent ROBD approximation bound with `crRobdTight μ lam` for all
`0 < lam ≤ robdLambda μ`. -/
theorem singleAgentTotalCost_approx_tight_le_totalCost_of_le_robdLambda {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ robdLambda μ)
    (hu : 2 * ε₂ * Real.sqrt (μ + lam) / lam < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) (xStar : Fin T → EuclideanSpace ℝ (Fin d)) :
    singleAgentTotalCost f x0 x ≤
      ((crRobdTight μ lam + 2 * ε₂ * Real.sqrt (μ + lam) / lam) /
          (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) *
        singleAgentTotalCost f x0 xStar +
      (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) /
        (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) * (T : ℝ) := by
  have hmax_eq : max (1 / lam) ((μ + lam) / μ) = 1 / lam := by
    rw [max_eq_left_iff, show (μ + lam) / μ = 1 + lam / μ by field_simp [hμ.ne']]
    have hcr := crRobd_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le
    rw [crRobd_def] at hcr; exact (le_max_right _ _).trans_eq hcr
  have hw_eq : 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ) =
      2 * ε₂ * Real.sqrt (μ + lam) / lam := by rw [hmax_eq]; ring
  have hbound := singleAgentTotalCost_approx_stabilized_le_totalCost hμ hlam_pos
    (hlam_le.trans (robdLambda_le_one hμ)) (hw_eq.trans_lt hu) hsc hf_nn hmin hgap hdist xStar
  dsimp only at hbound
  rwa [hw_eq, crRobd_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le,
    ← crRobdTight_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le] at hbound

/-- Exact single-agent ROBD approximation bound with `crRobd μ lam` for all
`0 < lam ≤ robdLambda μ` against any offline trajectory `xStar`. -/
theorem singleAgentTotalCost_approx_le_totalCost_of_le_robdLambda {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ robdLambda μ)
    (hu : 2 * ε₂ * Real.sqrt (μ + lam) / lam < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) (xStar : Fin T → EuclideanSpace ℝ (Fin d)) :
    singleAgentTotalCost f x0 x ≤
      ((crRobd μ lam + 2 * ε₂ * Real.sqrt (μ + lam) / lam) /
          (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) *
        singleAgentTotalCost f x0 xStar +
      (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) /
        (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) * (T : ℝ) := by
  have h := singleAgentTotalCost_approx_tight_le_totalCost_of_le_robdLambda hμ hlam_pos hlam_le
    hu hsc hf_nn hmin hgap hdist xStar
  rwa [crRobdTight_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le,
    ← crRobd_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le] at h

/-- Exact single-agent ROBD approximation bound with `crRobd μ lam` for all
`0 < lam ≤ robdLambda μ` against `singleAgentOptCost`. -/
theorem singleAgentTotalCost_approx_le_optCost_of_le_robdLambda {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ robdLambda μ)
    (hu : 2 * ε₂ * Real.sqrt (μ + lam) / lam < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) :
    singleAgentTotalCost f x0 x ≤
      ((crRobd μ lam + 2 * ε₂ * Real.sqrt (μ + lam) / lam) /
          (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) *
        singleAgentOptCost f x0 +
      (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) /
        (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) * (T : ℝ) := by
  have hmax_eq : max (1 / lam) ((μ + lam) / μ) = 1 / lam := by
    rw [max_eq_left_iff, show (μ + lam) / μ = 1 + lam / μ by field_simp [hμ.ne']]
    have hcr := crRobd_eq_one_div_of_le_robdLambda hμ hlam_pos hlam_le
    rw [crRobd_def] at hcr; exact (le_max_right _ _).trans_eq hcr
  have hw_eq : 2 * ε₂ * Real.sqrt (μ + lam) * max (1 / lam) ((μ + lam) / μ) =
      2 * ε₂ * Real.sqrt (μ + lam) / lam := by rw [hmax_eq]; ring
  have h := singleAgentTotalCost_approx_stabilized_le_optCost hμ hlam_pos
    (hlam_le.trans (robdLambda_le_one hμ)) (hw_eq.trans_lt hu) hsc hf_nn hmin hgap hdist
  dsimp only at h; rwa [hw_eq] at h

/-- Optimal-parameter (`lam = robdLambda μ`) single-agent ROBD approximation bound against any
offline trajectory `xStar`. -/
theorem singleAgentTotalCost_approx_robd_le_totalCost {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hu : 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t,
      IsMinOn (singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) (xStar : Fin T → EuclideanSpace ℝ (Fin d)) :
    singleAgentTotalCost f x0 x ≤
      ((crStar μ + 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ) /
          (1 - 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ)) *
        singleAgentTotalCost f x0 xStar +
      (((ε₂ * Real.sqrt (μ + robdLambda μ) / (2 * robdLambda μ) + ε₁ / robdLambda μ)) /
        (1 - 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ)) * (T : ℝ) := by
  simpa only [crRobd_robdLambda hμ] using
    singleAgentTotalCost_approx_le_totalCost_of_le_robdLambda hμ (robdLambda_pos hμ) le_rfl hu hsc
      hf_nn hmin hgap hdist xStar

/-- Optimal-parameter (`lam = robdLambda μ`) single-agent ROBD approximation bound against
`singleAgentOptCost`. -/
theorem singleAgentTotalCost_approx_robd_le_optCost {T d : ℕ}
    {f : Fin T → EuclideanSpace ℝ (Fin d) → ℝ} {μ ε₁ ε₂ : ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)} {x xTil : Fin T → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hu : 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ < 1)
    (hsc : ∀ t, StrongConvexOn Set.univ μ (f t)) (hf_nn : ∀ t y, 0 ≤ f t y)
    (hmin : ∀ t,
      IsMinOn (singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t)) Set.univ (xTil t))
    (hgap : ∀ t, singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t) (x t) -
      singleAgentRobdF (f t) (robdLambda μ) (singleAgentPrev x x0 t) (xTil t) ≤ ε₁)
    (hdist : ∀ t, ‖x t - xTil t‖ ≤ ε₂) :
    singleAgentTotalCost f x0 x ≤
      ((crStar μ + 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ) /
          (1 - 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ)) *
        singleAgentOptCost f x0 +
      (((ε₂ * Real.sqrt (μ + robdLambda μ) / (2 * robdLambda μ) + ε₁ / robdLambda μ)) /
        (1 - 2 * ε₂ * Real.sqrt (μ + robdLambda μ) / robdLambda μ)) * (T : ℝ) := by
  simpa only [crRobd_robdLambda hμ] using
    singleAgentTotalCost_approx_le_optCost_of_le_robdLambda hμ (robdLambda_pos hμ) le_rfl hu hsc
      hf_nn hmin hgap hdist

private lemma tendsto_zero_of_mul_natCast_tendsto_zero {g : ℕ → ℝ} (hnn : ∀ T, 1 ≤ T → 0 ≤ g T)
    (hmul : Tendsto (fun T : ℕ ↦ g T * (T : ℝ)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hmul
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [Real.norm_of_nonneg (hnn T hT)]
  nlinarith [hnn T hT, (Nat.one_le_cast.2 hT : (1 : ℝ) ≤ (T : ℝ))]

/-- Instance-independent asymptotic competitive ratio `crStar (minMu μ)` for approximate coupled
multi-agent ROBD whenever `ε₁ T * T → 0` and `ε₂ T * T → 0` on instances with uniformly bounded
origin hitting costs and initial state. -/
theorem hasAsymptoticCR_approx_coupledF {N d : ℕ} [NeZero N] {ι : ℕ → Type*}
    {r : ∀ T, ι T → Fin T → ℕ} {E : ∀ T, ι T → Fin T → Type*} [∀ T inst t, Fintype (E T inst t)]
    {f : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ∀ T (inst : ι T) (t : Fin T), E T inst t → Matrix (Fin (r T inst t)) (Fin d) ℝ}
    {src tgt : ∀ T (inst : ι T) (t : Fin T), E T inst t → Fin N}
    {β : ∀ T, ι T → ℝ} {x0 : ∀ T, ι T → Fin N → EuclideanSpace ℝ (Fin d)}
    {x xTil : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    {μ : Fin N → ℝ} {Mf Ms : ℝ} {ε₁ ε₂ : ℕ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hε₂_nn : ∀ T, 1 ≤ T → 0 ≤ ε₂ T)
    (hu : ∀ T, 1 ≤ T → 2 * ε₂ T * Real.sqrt (maxMuPlusRobdLambda μ) / minRobdLambda μ < 1)
    (hlim₁ : Tendsto (fun T : ℕ ↦ ε₁ T * (T : ℝ)) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun T : ℕ ↦ ε₂ T * (T : ℝ)) atTop (𝓝 0))
    (hβ : ∀ T, 1 ≤ T → ∀ inst, 0 ≤ β T inst)
    (hsc : ∀ T, 1 ≤ T → ∀ inst t i, StrongConvexOn Set.univ (μ i) (f T inst t i))
    (hf_nn : ∀ T, 1 ≤ T → ∀ inst t i y, 0 ≤ f T inst t i y)
    (hf0 : ∀ T, 1 ≤ T → ∀ inst t i, f T inst t i 0 ≤ Mf)
    (hx0 : ∀ T, 1 ≤ T → ∀ inst i, ‖x0 T inst i‖ ≤ Ms)
    (hmin : ∀ T, 1 ≤ T → ∀ inst t, IsMinOn
      (coupledF (f T inst t) (fun i ↦ robdLambda (μ i)) (β T inst) (A T inst t) (src T inst t)
        (tgt T inst t) (prevAction (x T inst) (x0 T inst) t)) Set.univ (xTil T inst t))
    (hgap : ∀ T, 1 ≤ T → ∀ inst t,
      coupledF (f T inst t) (fun i ↦ robdLambda (μ i)) (β T inst) (A T inst t) (src T inst t)
          (tgt T inst t) (prevAction (x T inst) (x0 T inst) t) (x T inst t) -
        coupledF (f T inst t) (fun i ↦ robdLambda (μ i)) (β T inst) (A T inst t) (src T inst t)
          (tgt T inst t) (prevAction (x T inst) (x0 T inst) t) (xTil T inst t) ≤ ε₁ T)
    (hdist : ∀ T, 1 ≤ T → ∀ inst t,
      ‖WithLp.toLp 2 (x T inst t) - WithLp.toLp 2 (xTil T inst t)‖ ≤ ε₂ T) :
    HasAsymptoticCR
      (fun T inst ↦ totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) (β T inst)
        (x0 T inst) (x T inst))
      (fun T inst ↦ optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) (β T inst)
        (x0 T inst))
      (crStar (minMu μ)) := by
  let S : ℝ := Real.sqrt (maxMuPlusRobdLambda μ)
  let lamMin : ℝ := minRobdLambda μ
  have hlamMin_pos : 0 < lamMin := minRobdLambda_pos hμ
  let u : ℕ → ℝ := fun T ↦ 2 * ε₂ T * S / lamMin
  let C0 : ℝ := (N : ℝ) * Mf + (N : ℝ) * (Ms ^ 2 / 2)
  let err : ℕ → ℝ := fun T ↦
    if T = 0 then 0
    else ((crStar (minMu μ) + 1) * (u T * (T : ℝ)) / (1 - u T)) * C0 +
      (((S / (2 * lamMin)) * (ε₂ T * (T : ℝ)) + (1 / lamMin) * (ε₁ T * (T : ℝ))) / (1 - u T))
  rw [hasAsymptoticCR_iff]
  refine ⟨err, ?_, ?_⟩
  · have hε₂_zero := tendsto_zero_of_mul_natCast_tendsto_zero hε₂_nn hlim₂
    have hu_zero : Tendsto u atTop (𝓝 0) := by
      have h := hε₂_zero.const_mul (2 * S / lamMin)
      rw [mul_zero] at h; exact h.congr fun T ↦ by dsimp only [u]; ring
    have h1_sub : Tendsto (fun T ↦ 1 - u T) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hu_zero
    have huT_zero : Tendsto (fun T ↦ u T * (T : ℝ)) atTop (𝓝 0) := by
      have h := hlim₂.const_mul (2 * S / lamMin)
      rw [mul_zero] at h; exact h.congr fun T ↦ by dsimp only [u]; ring
    have hpart1 : Tendsto (fun T ↦ ((crStar (minMu μ) + 1) * (u T * (T : ℝ)) / (1 - u T)) * C0)
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun T ↦ (crStar (minMu μ) + 1) * (u T * (T : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using huT_zero.const_mul (crStar (minMu μ) + 1)
      simpa only [Pi.div_apply, zero_div, zero_mul] using
        (hnum.div h1_sub one_ne_zero).mul_const C0
    have hpart2 : Tendsto (fun T ↦
        ((S / (2 * lamMin)) * (ε₂ T * (T : ℝ)) + (1 / lamMin) * (ε₁ T * (T : ℝ))) / (1 - u T))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun T ↦ (S / (2 * lamMin)) * (ε₂ T * (T : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim₂.const_mul (S / (2 * lamMin))
      have h2 : Tendsto (fun T ↦ (1 / lamMin) * (ε₁ T * (T : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim₁.const_mul (1 / lamMin)
      have hdiv := (h1.add h2).div h1_sub one_ne_zero
      rw [add_zero, zero_div] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have hmain := hpart1.add hpart2
    rw [add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    simp only [err, Nat.pos_iff_ne_zero.1 hT, ↓reduceIte]
  · intro T hT inst
    have hne : T ≠ 0 := Nat.pos_iff_ne_zero.1 hT
    have : NeZero T := ⟨hne⟩
    have hbase := totalCost_approx_coupledF_le_optTotalCost hμ (hβ T hT inst) (hu T hT)
      (hsc T hT inst) (hf_nn T hT inst) (hmin T hT inst) (hgap T hT inst) (hdist T hT inst)
    have hopt_le : optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) (β T inst)
        (x0 T inst) ≤ (T : ℝ) * C0 := by
      refine (optTotalCost_le_totalCost (bddBelow_range_totalCost (hf_nn T hT inst) (A T inst)
        (src T inst) (tgt T inst) (hβ T hT inst) (x0 T inst)) (fun _ _ ↦ 0)).trans ?_
      rw [totalCost_def, Finset.sum_add_distrib]
      have hhit : ∑ t : Fin T, roundHittingPlusDissim (f T inst t) (A T inst t) (src T inst t)
          (tgt T inst t) (β T inst) (fun _ ↦ 0) ≤ (T : ℝ) * ((N : ℝ) * Mf) := by
        calc
          ∑ t : Fin T, roundHittingPlusDissim (f T inst t) (A T inst t) (src T inst t)
              (tgt T inst t) (β T inst) (fun _ ↦ 0)
              ≤ ∑ _t : Fin T, ((N : ℝ) * Mf) := Finset.sum_le_sum fun t _ ↦ by
                rw [roundHittingPlusDissim_def, roundDissimCost_const, add_zero]
                calc
                  ∑ i : Fin N, f T inst t i 0 ≤ ∑ _i : Fin N, Mf :=
                    Finset.sum_le_sum fun i _ ↦ hf0 T hT inst t i
                  _ = (N : ℝ) * Mf := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (T : ℝ) * ((N : ℝ) * Mf) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsw_split : ∀ t : Fin T,
          roundSwitchingCost (prevAction (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (x0 T inst) t)
            (fun _ ↦ 0) = if t = 0 then roundSwitchingCost (x0 T inst) (fun _ ↦ 0) else 0 :=
        fun t ↦ by
          by_cases ht0 : t = 0
          · subst ht0; simp only [prevAction_zero, ↓reduceIte]
          · simp only [prevAction_def, show t.val ≠ 0 from fun hv ↦ ht0 (Fin.ext hv),
              ↓reduceIte, ht0, roundSwitchingCost_self]
      have hsw : ∑ t : Fin T, roundSwitchingCost
          (prevAction (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (x0 T inst) t) (fun _ ↦ 0) ≤
          (N : ℝ) * (Ms ^ 2 / 2) := by
        simp_rw [hsw_split]
        rw [Finset.sum_ite_eq' Finset.univ (0 : Fin T)]
        simp only [Finset.mem_univ, ↓reduceIte, roundSwitchingCost_def]
        calc
          ∑ i : Fin N, (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin d)) - x0 T inst i‖ ^ 2
              ≤ ∑ _i : Fin N, (Ms ^ 2 / 2) := Finset.sum_le_sum fun i _ ↦ by
                rw [zero_sub, norm_neg]
                linarith [pow_le_pow_left₀ (norm_nonneg _) (hx0 T hT inst i) 2]
          _ = (N : ℝ) * (Ms ^ 2 / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C0]
      have h1T : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
      nlinarith [(by positivity : 0 ≤ (N : ℝ) * (Ms ^ 2 / 2))]
    have hu_nn : 0 ≤ u T := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hε₂_nn T hT))
      (Real.sqrt_nonneg _)) hlamMin_pos.le
    have h1_pos : 0 < 1 - u T := by linarith [hu T hT]
    have hcr_decomp : (crStar (minMu μ) + u T) / (1 - u T) =
        crStar (minMu μ) + (crStar (minMu μ) + 1) * u T / (1 - u T) := by
      field_simp [h1_pos.ne']; ring
    have hcr1_nn : 0 ≤ crStar (minMu μ) + 1 := by linarith [crStar_pos (minMu_pos hμ)]
    have hexcess_le := mul_le_mul_of_nonneg_left hopt_le
      (div_nonneg (mul_nonneg hcr1_nn hu_nn) h1_pos.le)
    have herr_eq : err T = ((crStar (minMu μ) + 1) * u T / (1 - u T)) * ((T : ℝ) * C0) +
        (((ε₂ T * S / (2 * lamMin) + ε₁ T / lamMin)) / (1 - u T)) * (T : ℝ) := by
      simp only [err, hne, ↓reduceIte]; field_simp [h1_pos.ne', hlamMin_pos.ne']
    dsimp only [S, lamMin, u] at hcr_decomp hexcess_le herr_eq
    rw [hcr_decomp, add_mul] at hbase
    linarith

/-- Instance-independent asymptotic competitive ratio `crStar μ` for approximate single-agent ROBD
whenever `ε₁ T * T → 0` and `ε₂ T * T → 0` on instances with uniformly bounded origin hitting
costs and initial state. -/
theorem hasAsymptoticCR_singleAgent_approx_robd {d : ℕ} {ι : ℕ → Type*}
    {f : ∀ T, ι T → Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {x0 : ∀ T, ι T → EuclideanSpace ℝ (Fin d)}
    {x xTil : ∀ T, ι T → Fin T → EuclideanSpace ℝ (Fin d)}
    {μ Mf Ms : ℝ} {ε₁ ε₂ : ℕ → ℝ}
    (hμ : 0 < μ) (hε₂_nn : ∀ T, 1 ≤ T → 0 ≤ ε₂ T)
    (hu : ∀ T, 1 ≤ T → 2 * ε₂ T * Real.sqrt (μ + robdLambda μ) / robdLambda μ < 1)
    (hlim₁ : Tendsto (fun T : ℕ ↦ ε₁ T * (T : ℝ)) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun T : ℕ ↦ ε₂ T * (T : ℝ)) atTop (𝓝 0))
    (hsc : ∀ T, 1 ≤ T → ∀ inst t, StrongConvexOn Set.univ μ (f T inst t))
    (hf_nn : ∀ T, 1 ≤ T → ∀ inst t y, 0 ≤ f T inst t y)
    (hf0 : ∀ T, 1 ≤ T → ∀ inst t, f T inst t 0 ≤ Mf)
    (hx0 : ∀ T, 1 ≤ T → ∀ inst, ‖x0 T inst‖ ≤ Ms)
    (hmin : ∀ T, 1 ≤ T → ∀ inst t, IsMinOn
      (singleAgentRobdF (f T inst t) (robdLambda μ)
        (singleAgentPrev (x T inst) (x0 T inst) t)) Set.univ (xTil T inst t))
    (hgap : ∀ T, 1 ≤ T → ∀ inst t,
      singleAgentRobdF (f T inst t) (robdLambda μ)
          (singleAgentPrev (x T inst) (x0 T inst) t) (x T inst t) -
        singleAgentRobdF (f T inst t) (robdLambda μ)
          (singleAgentPrev (x T inst) (x0 T inst) t) (xTil T inst t) ≤ ε₁ T)
    (hdist : ∀ T, 1 ≤ T → ∀ inst t, ‖x T inst t - xTil T inst t‖ ≤ ε₂ T) :
    HasAsymptoticCR
      (fun T inst ↦ singleAgentTotalCost (f T inst) (x0 T inst) (x T inst))
      (fun T inst ↦ singleAgentOptCost (f T inst) (x0 T inst))
      (crStar μ) := by
  have hminMu : minMu (fun _ : Fin 1 ↦ μ) = μ := by
    simp only [minMu_def, Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton]
  have hminLam : minRobdLambda (fun _ : Fin 1 ↦ μ) = robdLambda μ := by
    simp only [minRobdLambda_def, Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton]
  have hmaxCurv : maxMuPlusRobdLambda (fun _ : Fin 1 ↦ μ) = μ + robdLambda μ := by
    simp only [maxMuPlusRobdLambda_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sup'_singleton]
  have hprev_eq : ∀ T inst t, prevAction (fun s (_ : Fin 1) ↦ x T inst s) (fun _ ↦ x0 T inst) t =
      fun _ ↦ singleAgentPrev (x T inst) (x0 T inst) t := fun T inst t ↦ by
    ext _; simp only [prevAction_def, singleAgentPrev_def]; split_ifs <;> rfl
  have hm := hasAsymptoticCR_approx_coupledF (N := 1) (d := d)
    (r := fun _ _ _ ↦ 0) (E := fun _ _ _ ↦ Empty) (f := fun T inst t _ ↦ f T inst t)
    (A := fun _ _ _ ↦ Empty.elim) (src := fun _ _ _ ↦ Empty.elim) (tgt := fun _ _ _ ↦ Empty.elim)
    (β := fun _ _ ↦ 0) (x0 := fun T inst _ ↦ x0 T inst)
    (x := fun T inst t _ ↦ x T inst t) (xTil := fun T inst t _ ↦ xTil T inst t)
    (μ := fun _ : Fin 1 ↦ μ) (Mf := Mf) (Ms := Ms)
    (fun _ ↦ hμ) hε₂_nn
    (fun T hT ↦ by rw [hmaxCurv, hminLam]; exact hu T hT) hlim₁ hlim₂
    (fun _ _ _ ↦ le_rfl) (fun T hT inst t _ ↦ hsc T hT inst t)
    (fun T hT inst t _ y ↦ hf_nn T hT inst t y) (fun T hT inst t _ ↦ hf0 T hT inst t)
    (fun T hT inst _ ↦ hx0 T hT inst)
    (fun T hT inst t y _ ↦ by
      change coupledF _ _ _ _ _ _ _ (fun _ ↦ xTil T inst t) ≤ coupledF _ _ _ _ _ _ _ y
      have hy : y = fun _ : Fin 1 ↦ y 0 := by ext i; rw [Fin.eq_zero i]
      rw [hprev_eq, coupledF_fin_one_empty, hy, coupledF_fin_one_empty]
      exact hmin T hT inst t (mem_univ (y 0)))
    (fun T hT inst t ↦ by
      rw [hprev_eq, coupledF_fin_one_empty, coupledF_fin_one_empty]; exact hgap T hT inst t)
    (fun T hT inst t ↦ (norm_toLp_fin_one _ _).trans_le (hdist T hT inst t))
  simpa only [totalCost_fin_one_empty, optTotalCost_fin_one_empty, hminMu] using hm

/-- Counterexample in `d = 1` (`μ = 49 / 576`, `lam = 1`, `ε₂ = 6 / 25`, `ε₁ = 1 / 32`,
`T = 1500`) showing that for `robdLambda μ < lam ≤ 1`, the unstabilized condition
`2 * ε₂ * √(μ + lam) / lam < 1` is insufficient without `lam ≤ robdLambda μ` or the stabilized
denominator `1 - 2 * ε₂ * √(μ + lam) * max (1 / lam) ((μ + lam) / μ) > 0`. -/
theorem singleAgent_approx_lam_one_counterexample :
    ∃ (T : ℕ) (μ lam ε₁ ε₂ : ℝ) (f : Fin T → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x0 : EuclideanSpace ℝ (Fin 1)) (x xTil : Fin T → EuclideanSpace ℝ (Fin 1)),
      0 < μ ∧ robdLambda μ < lam ∧ lam ≤ 1 ∧ 2 * ε₂ * Real.sqrt (μ + lam) / lam < 1 ∧
      (∀ t, StrongConvexOn Set.univ μ (f t)) ∧ (∀ t y, 0 ≤ f t y) ∧
      (∀ t, IsMinOn (singleAgentRobdF (f t) lam (singleAgentPrev x x0 t)) Set.univ (xTil t)) ∧
      (∀ t, singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (x t) -
        singleAgentRobdF (f t) lam (singleAgentPrev x x0 t) (xTil t) ≤ ε₁) ∧
      (∀ t, ‖x t - xTil t‖ ≤ ε₂) ∧
      ((crRobd μ lam + 2 * ε₂ * Real.sqrt (μ + lam) / lam) /
          (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) * singleAgentOptCost f x0 +
        (((ε₂ * Real.sqrt (μ + lam) / (2 * lam) + ε₁ / lam)) /
          (1 - 2 * ε₂ * Real.sqrt (μ + lam) / lam)) * (T : ℝ) <
        singleAgentTotalCost f x0 x := by
  let T : ℕ := 1500
  let μ : ℝ := 49 / 576
  let lam : ℝ := 1
  let ε₁ : ℝ := 1 / 32
  let ε₂ : ℝ := 6 / 25
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let x0 : EuclideanSpace ℝ (Fin 1) := (150 / 49 : ℝ) • e0
  let x : Fin T → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x0
  let xTil : Fin T → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (3456 / 1225 : ℝ) • e0
  let f : Fin T → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (μ / 2) * ‖y‖ ^ 2
  have hnorm_e0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; norm_num [e0]
    nlinarith [norm_nonneg e0]
  have hnorm_smul : ∀ c : ℝ, ‖c • e0‖ = |c| := fun c ↦ by
    rw [norm_smul, hnorm_e0, Real.norm_eq_abs, mul_one]
  have hnorm_1d : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 = (y 0) ^ 2 := fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hsqrt_curv : Real.sqrt (μ + lam) = 25 / 24 := by
    rw [show μ + lam = (25 / 24 : ℝ) ^ 2 by norm_num [μ, lam], Real.sqrt_sq (by norm_num)]
  have hμ_pos : 0 < μ := by norm_num [μ]
  have hprev_const : ∀ t, singleAgentPrev x x0 t = x0 := fun t ↦ by
    simp only [singleAgentPrev_def, x]; split_ifs <;> rfl
  refine ⟨T, μ, lam, ε₁, ε₂, f, x0, x, xTil, hμ_pos,
    by simpa only [lam] using robdLambda_lt_one hμ_pos, le_rfl,
    by rw [hsqrt_curv]; norm_num [ε₂, lam], ?_, fun _ _ ↦ by dsimp only [f]; positivity,
    ?_, ?_, ?_, ?_⟩
  · intro _; refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ ?_⟩
    simp only [f, smul_eq_mul, norm_smul_add_smul_sq_af y z hab]; linarith
  · intro t y _
    change singleAgentRobdF _ _ _ (xTil t) ≤ singleAgentRobdF _ _ _ y
    rw [hprev_const t]; simp only [singleAgentRobdF_def, f, xTil, x0]
    have hy_sub : ‖y - (150 / 49 : ℝ) • e0‖ ^ 2 = (y 0 - 150 / 49) ^ 2 := by
      rw [hnorm_1d]
      change (y.ofLp 0 - (150 / 49 : ℝ) * 1) ^ 2 = (y.ofLp 0 - 150 / 49) ^ 2
      ring
    rw [hnorm_1d y, hy_sub, ← sub_smul, hnorm_smul, hnorm_smul, sq_abs, sq_abs]
    dsimp only [μ, lam]; linarith [sq_nonneg (y 0 - 3456 / 1225)]
  · intro t; rw [hprev_const t]
    simp only [singleAgentRobdF_def, f, x, xTil, x0, sub_self, norm_zero, ← sub_smul, hnorm_smul,
      sq_abs]
    norm_num [μ, lam, ε₁]
  · intro _; dsimp only [x, xTil, x0]; rw [← sub_smul, hnorm_smul]; norm_num [ε₂]
  · have hcost_x : singleAgentTotalCost f x0 x = (T : ℝ) * (625 / 1568) := by
      rw [singleAgentTotalCost_def]
      have hterm : ∀ t : Fin T, f t (x t) + (1 / 2 : ℝ) * ‖x t - singleAgentPrev x x0 t‖ ^ 2 =
          625 / 1568 := fun t ↦ by
        rw [hprev_const t]; dsimp only [f, x, x0]
        rw [sub_self, norm_zero, hnorm_smul, sq_abs]; norm_num [μ]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hopt_le : singleAgentOptCost f x0 ≤ 11250 / 2401 := by
      refine (singleAgentOptCost_le_totalCost
        (bddBelow_range_singleAgentTotalCost (fun _ _ ↦ by dsimp only [f]; positivity) x0)
        (fun _ ↦ 0)).trans ?_
      rw [singleAgentTotalCost_def]
      have hsplit : ∀ t : Fin T, f t 0 + (1 / 2 : ℝ) *
          ‖(0 : EuclideanSpace ℝ (Fin 1)) - singleAgentPrev (fun _ ↦ 0) x0 t‖ ^ 2 =
          if t = (0 : Fin T) then 11250 / 2401 else 0 := fun t ↦ by
        by_cases ht0 : t = (0 : Fin T)
        · subst ht0; have : NeZero T := ⟨by decide⟩
          rw [singleAgentPrev_zero]; dsimp only [f, x0]
          rw [norm_zero, zero_sub, norm_neg, hnorm_smul, sq_abs]; norm_num [μ]
        · simp only [singleAgentPrev_def, show t.val ≠ 0 from fun hv ↦ ht0 (Fin.ext hv),
            ↓reduceIte, ht0, sub_self, norm_zero, f]; norm_num
      simp_rw [hsplit]; rw [Finset.sum_ite_eq' Finset.univ (0 : Fin T)]
      simp only [Finset.mem_univ, ↓reduceIte, le_refl]
    rw [hcost_x, hsqrt_curv, show crRobd μ lam = 625 / 49 by rw [crRobd_def]; norm_num [μ, lam]]
    have hmul := mul_le_mul_of_nonneg_left hopt_le
      (by norm_num [ε₂, lam] : (0 : ℝ) ≤ (625 / 49 + 2 * ε₂ * (25 / 24) / lam) /
        (1 - 2 * ε₂ * (25 / 24) / lam))
    dsimp only [T, ε₁, ε₂, lam] at hmul ⊢; linarith

end SingleAgentApprox

end Papers.arxiv_2411_08355

end
