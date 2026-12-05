module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.LinearizedEvolution

import Papers.arxiv_2411_07437.Comparison

/-!
# Subsolution and Supersolution Barriers and Spatial Infinity Limit for $[F(p)]$

This module formalizes Section 3 (`The key subsolution and supersolution to [F(p)]`) and the
uniform spatial-infinity convergence property from Section 1 of Needham and Meyer
(`arXiv:2411.07437v1`) in space-first coordinates `(x, t) : ℝ × ℝ` under standard Lean axioms:

1. The preliminary supersolution
   $\overline{u}^+(x, t) = ((1 - p)t + \mathcal{D}(x, t; u_0)^{1 - p})^{1 / (1 - p)}$
   (`Papers.«arxiv-2411.07437».preliminarySupersol`), proved directly from scratch via parabolic
   differentiation, yielding the global upper bound $u \le \overline{u}^+$, the unit-time sandwich
   at $t = 1$, and uniform convergence $u(x, t) \to u_h(t)$ as $|x| \to \infty$ on $[0, T]$.
2. The scaled linear-diffusion subsolution family
   $\underline{u}_\lambda(x, t) = ((1 - p)t + \lambda \mathcal{D}(x, t; u_0))^{1 / (1 - p)}$
   (`Papers.«arxiv-2411.07437».scaledHeatSubsolution`), specialized both to the paper's key
   subsolution $\underline{u}$ with $\lambda = (1 + \|u_0\|_\infty)^{-1}$
   (`Papers.«arxiv-2411.07437».keySubsolution`) and to the sharpened scaling
   $\lambda = (1 + \|u_0\|_\infty)^{-p}$.
3. The key supersolution $\overline{u}(x, t) = u_h(t) + \mathcal{W}(x, t; p, u_0)$
   (`Papers.«arxiv-2411.07437».keySupersolution`) on $\mathbb{R} \times [1, \infty)$ and the
   two-sided comparison sandwich $\underline{u}(x, t) \le u(x, t) \le \overline{u}(x, t)$ for
   $t \ge 1$.

## Main declarations

* `Papers.«arxiv-2411.07437».preliminarySupersol`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_preliminarySupersol`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_preliminarySupersol`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_preliminarySupersol_nonneg`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaSupersol_preliminarySupersol`,
  `Papers.«arxiv-2411.07437».le_preliminarySupersol_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».le_preliminarySupersol_nonneg_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».unit_time_sandwich_of_isSublinearFujitaGlobalSol`.
* `Papers.«arxiv-2411.07437».tendsto_sublinearFujitaGlobalSol_cocompact_uniform`,
  `Papers.«arxiv-2411.07437».tendstoUniformlyOn_sublinearFujitaGlobalSol_cocompact`.
* `Papers.«arxiv-2411.07437».scaledHeatSubsolution`, `Papers.«arxiv-2411.07437».keySubsolution`,
  `Papers.«arxiv-2411.07437».keySubsolution_eq_scaledHeatSubsolution`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_scaledHeatSubsolution`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_scaledHeatSubsolution`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaSubsol_scaledHeatSubsolution`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_keySubsolution`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_keySubsolution`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaSubsol_keySubsolution`,
  `Papers.«arxiv-2411.07437».keySubsolution_le_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaSubsol_scaledHeatSubsolution_rpow_neg`,
  `Papers.«arxiv-2411.07437».scaledHeatSubsolution_rpow_neg_le_of_isSublinearFujitaGlobalSol`.
* `Papers.«arxiv-2411.07437».keySupersolution`, `Papers.«arxiv-2411.07437».keySupersolution_one`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_keySupersolution`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_keySupersolution_nonneg`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaSupersolFrom_keySupersolution`,
  `Papers.«arxiv-2411.07437».keySubsolution_le_and_le_keySupersolution`.

## Source correspondence

* `\label{thm1.1}` (item 3): `tendsto_sublinearFujitaGlobalSol_cocompact_uniform`,
  `tendstoUniformlyOn_sublinearFujitaGlobalSol_cocompact`.
* `\label{sec:subsupsol}`, `\label{lem3.1}`, `\label{eqn3.4}`: `preliminarySupersol`,
  `isParabolicC21Global_preliminarySupersol`, `sublinearFujitaOp_preliminarySupersol`,
  `sublinearFujitaOp_preliminarySupersol_nonneg`, `isSublinearFujitaSupersol_preliminarySupersol`,
  `le_preliminarySupersol_of_isSublinearFujitaGlobalSol`,
  `le_preliminarySupersol_nonneg_of_isSublinearFujitaGlobalSol`,
  `unit_time_sandwich_of_isSublinearFujitaGlobalSol`.
* `\label{lem3.2}`, `\label{eqnusub}`: `scaledHeatSubsolution`, `keySubsolution`,
  `isParabolicC21Global_scaledHeatSubsolution`, `sublinearFujitaOp_scaledHeatSubsolution`,
  `isSublinearFujitaSubsol_scaledHeatSubsolution`, `isParabolicC21Global_keySubsolution`,
  `sublinearFujitaOp_keySubsolution`, `isSublinearFujitaSubsol_keySubsolution`,
  `keySubsolution_le_of_isSublinearFujitaGlobalSol`,
  `isSublinearFujitaSubsol_scaledHeatSubsolution_rpow_neg`,
  `scaledHeatSubsolution_rpow_neg_le_of_isSublinearFujitaGlobalSol`.
* `\label{lem3.3}`, `\label{eqnusup}`: `keySupersolution`, `keySupersolution_one`,
  `isParabolicC21Global_keySupersolution`, `sublinearFujitaOp_keySupersolution_nonneg`,
  `isSublinearFujitaSupersolFrom_keySupersolution`.
* `\label{cor3.1}`, `\label{eqnc}`: `keySubsolution_le_and_le_keySupersolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open Set Filter TauCeti.PDE
open scoped Topology

/-! ### Parabolic Power-Composition Helpers -/

section Helpers

private lemma isParabolicC21Global_linear_time (c : ℝ) :
    IsParabolicC21Global 0 (fun _ t ↦ c * t) := by
  refine IsParabolicC21Global.of_uxx_ut
    (continuous_const.mul continuous_snd).continuousOn
    (fun _ _ ↦ contDiff_const)
    (fun _ t _ ↦ (hasDerivAt_id t).const_mul c |>.differentiableAt)
    (by simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _))
    ?_
  refine (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ c) _).congr fun q _ ↦ ?_
  simp

private lemma isParabolicC21Global_and_derivs_rpow {ψ : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hψ : IsParabolicC21Global 0 ψ) (hpos : ∀ x, ∀ t > 0, 0 < ψ x t) :
    IsParabolicC21Global 0 (fun x t ↦ ψ x t ^ r) ∧
      (∀ x, ∀ t > 0, deriv (fun s ↦ ψ x s ^ r) t = r * ψ x t ^ (r - 1) * deriv (ψ x) t) ∧
      (∀ x, ∀ t > 0,
        deriv (fun y ↦ ψ y t ^ r) x = r * ψ x t ^ (r - 1) * deriv (fun y ↦ ψ y t) x) ∧
      (∀ x, ∀ t > 0,
        deriv (deriv (fun y ↦ ψ y t ^ r)) x =
          r * (r - 1) * ψ x t ^ (r - 2) * deriv (fun y ↦ ψ y t) x ^ 2 +
            r * ψ x t ^ (r - 1) * deriv (deriv (fun y ↦ ψ y t)) x) := by
  have hdt_da : ∀ x, ∀ t > 0,
      HasDerivAt (fun s ↦ ψ x s ^ r) (r * ψ x t ^ (r - 1) * deriv (ψ x) t) t := fun x t ht ↦ by
    refine ((hψ.differentiableAt_time x ht).hasDerivAt.rpow_const
      (Or.inl (hpos x t ht).ne')).congr_deriv ?_
    ring
  have hdx_da : ∀ x, ∀ t > 0,
      HasDerivAt (fun y ↦ ψ y t ^ r) (r * ψ x t ^ (r - 1) * deriv (fun y ↦ ψ y t) x) x :=
    fun x t ht ↦ by
      have hd1 := ((hψ.contDiff_space ht).differentiable (by norm_num) x).hasDerivAt
      exact (hd1.rpow_const (Or.inl (hpos x t ht).ne')).congr_deriv (by ring)
  have hdxx : ∀ x, ∀ t > 0,
      deriv (deriv (fun y ↦ ψ y t ^ r)) x =
        r * (r - 1) * ψ x t ^ (r - 2) * deriv (fun y ↦ ψ y t) x ^ 2 +
          r * ψ x t ^ (r - 1) * deriv (deriv (fun y ↦ ψ y t)) x := fun x t ht ↦ by
    have hfun : deriv (fun y ↦ ψ y t ^ r) =
        fun y ↦ (r * ψ y t ^ (r - 1)) * deriv (fun z ↦ ψ z t) y :=
      funext fun y ↦ (hdx_da y t ht).deriv
    rw [hfun]
    have hd1 := ((hψ.contDiff_space ht).differentiable (by norm_num) x).hasDerivAt
    have hd_pow : HasDerivAt (fun y ↦ r * ψ y t ^ (r - 1))
        (r * (r - 1) * ψ x t ^ (r - 2) * deriv (fun z ↦ ψ z t) x) x := by
      refine ((hd1.rpow_const (p := r - 1)
        (Or.inl (hpos x t ht).ne')).const_mul r).congr_deriv ?_
      rw [show r - 1 - 1 = r - 2 by ring]; ring
    have hd2 : HasDerivAt (deriv (fun z ↦ ψ z t)) (deriv (deriv (fun z ↦ ψ z t)) x) x :=
      ((hψ.contDiff_space ht).differentiable_deriv_two x).hasDerivAt
    exact (hd_pow.mul hd2).deriv.trans (by ring)
  have hcont_Ici : ContinuousOn (Function.uncurry fun x t ↦ ψ x t ^ r)
      (Set.univ ×ˢ Set.Ici 0) :=
    hψ.continuousOn.rpow_const fun _ _ ↦ Or.inr hr.le
  have hcont_Ioi : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0) :=
    hψ.continuousOn.mono (prod_mono le_rfl Ioi_subset_Ici_self)
  have hpow1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ (r - 1))
      (Set.univ ×ˢ Set.Ioi 0) :=
    hcont_Ioi.rpow_const fun q hq ↦ Or.inl (hpos q.1 q.2 hq.2).ne'
  have hpow2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ (r - 2))
      (Set.univ ×ˢ Set.Ioi 0) :=
    hcont_Ioi.rpow_const fun q hq ↦ Or.inl (hpos q.1 q.2 hq.2).ne'
  have huxx_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y q.2 ^ r)) q.1) (Set.univ ×ˢ Set.Ioi 0) := by
    refine ((((continuousOn_const (c := r * (r - 1))).mul hpow2_cont).mul
      (hψ.continuousOn_ux.pow 2)).add
        (((continuousOn_const (c := r)).mul hpow1_cont).mul hψ.continuousOn_uxx)).congr
      fun q hq ↦ hdxx q.1 q.2 hq.2
  have hut_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ q.1 s ^ r) q.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (((continuousOn_const (c := r)).mul hpow1_cont).mul hψ.continuousOn_ut).congr fun q hq ↦
      (hdt_da q.1 q.2 hq.2).deriv
  refine ⟨IsParabolicC21Global.of_uxx_ut hcont_Ici
    (fun t ht ↦ (hψ.contDiff_space ht).rpow_const_of_ne fun y ↦ (hpos y t ht).ne')
    (fun x t ht ↦ (hdt_da x t ht).differentiableAt) huxx_cont hut_cont,
    fun x t ht ↦ (hdt_da x t ht).deriv,
    fun x t ht ↦ (hdx_da x t ht).deriv,
    hdxx⟩

end Helpers

/-! ### 1. Preliminary Supersolution $\overline{u}^+$, Unit-Time Sandwich, and Spatial Limit -/

section PreliminarySupersol

/-- Preliminary supersolution
$$\overline{u}^+(x, t) = \left((1 - p)t + \mathcal{D}(x, t; u_0)^{1 - p}\right)^{\frac{1}{1 - p}}$$
to the sublinear Fujita problem $[F(p)]$. -/
def preliminarySupersol (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p)) ^ (1 / (1 - p))

theorem preliminarySupersol_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    preliminarySupersol p u₀ x t =
      ((1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p)) ^ (1 / (1 - p)) := by rfl

/-- At $t = 0$, the preliminary supersolution $\overline{u}^+(x, 0)$ coincides with $u_0(x)$ for
$p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
@[simp]
theorem preliminarySupersol_zero {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    preliminarySupersol p u₀ x 0 = u₀ x := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  rw [preliminarySupersol_def, mul_zero, zero_add, heatDiffusionSol_zero,
    ← Real.rpow_mul (hu₀.nonneg x), mul_one_div_cancel h1p, Real.rpow_one]

/-- Strict positivity $\overline{u}^+(x, t) > 0$ on $D_\infty$ for $p < 1$ and
$u_0 \in K^+(\mathbb{R})$. -/
theorem preliminarySupersol_pos {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < preliminarySupersol p u₀ x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hD : 0 < heatDiffusionSol u₀ x t := heatDiffusionSol_pos hu₀ x ht
  rw [preliminarySupersol_def]
  exact Real.rpow_pos_of_pos (add_pos (mul_pos h1p ht) (Real.rpow_pos_of_pos hD _)) _

private lemma preliminarySupersol_nonneg {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ preliminarySupersol p u₀ x t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [preliminarySupersol_zero hp₁ hu₀]; exact hu₀.nonneg x
  · exact (preliminarySupersol_pos hp₁ hu₀ x ht_pos).le

/-- Classical global regularity $\overline{u}^+ \in C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$
for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_preliminarySupersol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 0 (preliminarySupersol p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < 1 / (1 - p) := zero_lt_one.trans (one_lt_one_div h1p (sub_lt_self 1 hp₀))
  have hP_reg := (isParabolicC21Global_and_derivs_rpow h1p
    (isParabolicC21Global_heatDiffusionSol hu₀) fun x t ht ↦ heatDiffusionSol_pos hu₀ x ht).1
  have hS_reg := (isParabolicC21Global_linear_time (1 - p)).add hP_reg
  have hV := (isParabolicC21Global_and_derivs_rpow hq hS_reg fun x t ht ↦
    add_pos (mul_pos h1p ht) (Real.rpow_pos_of_pos (heatDiffusionSol_pos hu₀ x ht) _)).1
  have heq : preliminarySupersol p u₀ =
      fun x t ↦ ((1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p)) ^ (1 / (1 - p)) := by rfl
  rw [heq]
  exact hV

/-- Exact parabolic residual identity for $\overline{u}^+$ on $D_\infty$:
$$\mathcal{N}(\overline{u}^+)(x, t) = p (1 - p) t
  \left((1 - p) t + \mathcal{D}(x, t; u_0)^{1 - p}\right)^{\frac{2p - 1}{1 - p}}
  \mathcal{D}(x, t; u_0)^{-p - 1} \mathcal{D}_x(x, t; u_0)^2.$$ -/
theorem sublinearFujitaOp_preliminarySupersol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    sublinearFujitaOp p (preliminarySupersol p u₀) x t =
      p * (1 - p) * t *
        ((1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p)) ^ ((2 * p - 1) / (1 - p)) *
        heatDiffusionSol u₀ x t ^ (-p - 1) *
        deriv (fun y ↦ heatDiffusionSol u₀ y t) x ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < 1 / (1 - p) := zero_lt_one.trans (one_lt_one_div h1p (sub_lt_self 1 hp₀))
  obtain ⟨hP_reg, hP_dt, hP_dx, hP_dxx⟩ := isParabolicC21Global_and_derivs_rpow h1p
    (isParabolicC21Global_heatDiffusionSol hu₀) fun y s hs ↦ heatDiffusionSol_pos hu₀ y hs
  set S : ℝ → ℝ → ℝ := fun y s ↦ (1 - p) * s + heatDiffusionSol u₀ y s ^ (1 - p)
  have hS_pos : ∀ y, ∀ s > 0, 0 < S y s := fun y s hs ↦
    add_pos (mul_pos h1p hs) (Real.rpow_pos_of_pos (heatDiffusionSol_pos hu₀ y hs) _)
  obtain ⟨_, hV_dt, _, hV_dxx⟩ := isParabolicC21Global_and_derivs_rpow hq
    ((isParabolicC21Global_linear_time (1 - p)).add hP_reg) hS_pos
  have hD_pos : 0 < heatDiffusionSol u₀ x t := heatDiffusionSol_pos hu₀ x ht
  have hSt : 0 < S x t := hS_pos x t ht
  have hV_t_eq : preliminarySupersol p u₀ x = fun s ↦ S x s ^ (1 / (1 - p)) :=
    funext fun s ↦ preliminarySupersol_def p u₀ x s
  have hV_x_eq : (fun y ↦ preliminarySupersol p u₀ y t) = fun y ↦ S y t ^ (1 / (1 - p)) :=
    funext fun y ↦ preliminarySupersol_def p u₀ y t
  have hS_dt : deriv (S x) t = (1 - p) + deriv (fun s ↦ heatDiffusionSol u₀ x s ^ (1 - p)) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - p) * s) (1 - p) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - p)
    exact (hd1.fun_add (hP_reg.differentiableAt_time x ht).hasDerivAt).deriv
  have hS_dx : deriv (fun y ↦ S y t) x = deriv (fun y ↦ heatDiffusionSol u₀ y t ^ (1 - p)) x :=
    deriv_const_add _
  have hS_dxx : deriv (deriv (fun y ↦ S y t)) x =
      deriv (deriv (fun y ↦ heatDiffusionSol u₀ y t ^ (1 - p))) x := by
    rw [show deriv (fun y ↦ S y t) = deriv (fun y ↦ heatDiffusionSol u₀ y t ^ (1 - p)) from
      funext fun _ ↦ deriv_const_add _]
  have hreact : sublinearReaction p (preliminarySupersol p u₀ x t) = S x t ^ (p / (1 - p)) := by
    rw [sublinearReaction_of_nonneg (preliminarySupersol_pos hp₁ hu₀ x ht).le,
      preliminarySupersol_def, ← Real.rpow_mul hSt.le, one_div_mul_eq_div]
  have hS_split : S x t ^ (p / (1 - p)) =
      S x t ^ ((2 * p - 1) / (1 - p)) * ((1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p)) := by
    change S x t ^ (p / (1 - p)) = S x t ^ ((2 * p - 1) / (1 - p)) * S x t
    rw [← Real.rpow_add_one hSt.ne']; congr 1; field_simp [h1p.ne']; ring
  have hD_sq : (heatDiffusionSol u₀ x t ^ (-p)) ^ 2 =
      heatDiffusionSol u₀ x t ^ (1 - p) * heatDiffusionSol u₀ x t ^ (-p - 1) := by
    rw [sq, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 1; ring
  rw [sublinearFujitaOp_def, hreact, hV_t_eq, hV_x_eq, hV_dt x t ht, hV_dxx x t ht,
    hS_dt, hS_dx, hS_dxx, hP_dt x t ht, hP_dx x t ht, hP_dxx x t ht,
    deriv_time_heatDiffusionSol hu₀ x ht,
    show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring,
    show 1 / (1 - p) - 2 = (2 * p - 1) / (1 - p) by field_simp [h1p.ne']; ring,
    show 1 - p - 1 = -p by ring, show 1 - p - 2 = -p - 1 by ring]
  set Dp := heatDiffusionSol u₀ x t ^ (1 - p)
  set Dm := heatDiffusionSol u₀ x t ^ (-p)
  set Dm1 := heatDiffusionSol u₀ x t ^ (-p - 1)
  set Dx := deriv (fun y ↦ heatDiffusionSol u₀ y t) x
  set Dxx := deriv (deriv (fun y ↦ heatDiffusionSol u₀ y t)) x
  set Sp := S x t ^ (p / (1 - p))
  set S2 := S x t ^ ((2 * p - 1) / (1 - p))
  have halg : 1 / (1 - p) * Sp * (1 - p + (1 - p) * Dm * Dxx) -
      (1 / (1 - p) * (p / (1 - p)) * S2 * ((1 - p) * Dm * Dx) ^ 2 +
        1 / (1 - p) * Sp * ((1 - p) * (-p) * Dm1 * Dx ^ 2 + (1 - p) * Dm * Dxx)) - Sp =
      p * Sp * Dm1 * Dx ^ 2 - p * S2 * Dm ^ 2 * Dx ^ 2 := by field_simp [h1p.ne']; ring
  rw [halg, show Sp = S2 * ((1 - p) * t + Dp) from hS_split, show Dm ^ 2 = Dp * Dm1 from hD_sq]
  ring

/-- Pointwise differential supersolution inequality $\mathcal{N}(\overline{u}^+)(x, t) \ge 0$ on
$D_\infty$ for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem sublinearFujitaOp_preliminarySupersol_nonneg {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ sublinearFujitaOp p (preliminarySupersol p u₀) x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hD : 0 < heatDiffusionSol u₀ x t := heatDiffusionSol_pos hu₀ x ht
  have hS : 0 < (1 - p) * t + heatDiffusionSol u₀ x t ^ (1 - p) :=
    add_pos (mul_pos h1p ht) (Real.rpow_pos_of_pos hD _)
  rw [sublinearFujitaOp_preliminarySupersol hp₀ hp₁ hu₀ x ht]
  positivity [Real.rpow_pos_of_pos hS ((2 * p - 1) / (1 - p)), Real.rpow_pos_of_pos hD (-p - 1)]

/-- For every $T > 0$, $0 < p < 1$, and $u_0 \in K^+(\mathbb{R})$, `preliminarySupersol p u₀` is a
classical supersolution to $[F(p)]$ on $\overline{D}_T$. -/
theorem isSublinearFujitaSupersol_preliminarySupersol {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsSublinearFujitaSupersol p T u₀ (preliminarySupersol p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hreg := isParabolicC21Global_preliminarySupersol hp₀ hp₁ hu₀
  rw [isSublinearFujitaSupersol_def]
  refine ⟨?_, fun x ↦ (preliminarySupersol_zero hp₁ hu₀ x).ge⟩
  rw [isSublinearPDESupersolSlab_def]
  refine ⟨hT, hreg.toSlab T, ?_, fun x t ht ↦ ?_⟩
  · rw [isBoundedOnSlab_def]
    refine ⟨((1 - p) * T + supNorm u₀ ^ (1 - p)) ^ (1 / (1 - p)), fun x t ht ↦ ?_⟩
    rw [abs_of_nonneg (preliminarySupersol_nonneg hp₁ hu₀ x ht.1), preliminarySupersol_def]
    have hD_nn := heatDiffusionSol_nonneg hu₀ x ht.1
    have hD_le := Real.rpow_le_rpow hD_nn (heatDiffusionSol_le_supNorm hu₀ x ht.1) h1p.le
    exact Real.rpow_le_rpow
      (add_nonneg (mul_nonneg h1p.le ht.1) (Real.rpow_nonneg hD_nn _))
      (add_le_add (mul_le_mul_of_nonneg_left ht.2 h1p.le) hD_le)
      (one_div_nonneg.mpr h1p.le)
  · rw [sublinearFujitaOpSlab_eq_of_global hreg x ht]
    exact sublinearFujitaOp_preliminarySupersol_nonneg hp₀ hp₁ hu₀ x ht.1

/-- Global upper bound on any finite slab $\overline{D}_T$ ($T > 0$): for $0 < p < 1$ and
$u_0 \in K^+(\mathbb{R})$, the global solution $u$ of $[F(p)]$ satisfies
$$u(x, t) \le \left((1 - p)t + \mathcal{D}(x, t; u_0)^{1 - p}\right)^{\frac{1}{1 - p}}$$
for all $x \in \mathbb{R}$ and $t \in [0, T]$. -/
theorem le_preliminarySupersol_of_isSublinearFujitaGlobalSol {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t ≤ preliminarySupersol p u₀ x t :=
  le_of_isSublinearFujitaSupersol hp₀ hp₁ hu₀ hu
    (isSublinearFujitaSupersol_preliminarySupersol hp₀ hp₁ hT hu₀)

/-- Global upper bound on $\overline{D}_\infty$: for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, the
global solution $u$ of $[F(p)]$ satisfies $u(x, t) \le \overline{u}^+(x, t)$ for all
$x \in \mathbb{R}$ and $t \ge 0$. -/
theorem le_preliminarySupersol_nonneg_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ x, ∀ t ≥ 0, u x t ≤ preliminarySupersol p u₀ x t := fun x t ht ↦
  le_preliminarySupersol_of_isSublinearFujitaGlobalSol hp₀ hp₁ (by linarith : 0 < t + 1) hu₀ hu
    x t ⟨ht, by linarith⟩

/-- Unit-time sandwich at $t = 1$: for $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$, and any global
solution $u$ of $[F(p)]$,
$$(1 - p)^{\frac{1}{1 - p}} < u(x, 1) \le
  \left((1 - p) + \Delta(x, u_0)^{1 - p}\right)^{\frac{1}{1 - p}}$$
for all $x \in \mathbb{R}$. -/
theorem unit_time_sandwich_of_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) :
    (1 - p) ^ (1 / (1 - p)) < u x 1 ∧
      u x 1 ≤ ((1 - p) + unitTimeHeatProfile u₀ x ^ (1 - p)) ^ (1 / (1 - p)) := by
  refine ⟨?_, ?_⟩
  · have hlt := homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x 1
      one_pos
    rwa [homogeneousSublinearState_def, mul_one] at hlt
  · have hle := le_preliminarySupersol_nonneg_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x 1
      zero_le_one
    rwa [preliminarySupersol_def, mul_one, ← unitTimeHeatProfile_eq_heatDiffusionSol_one] at hle

/-- Uniform spatial convergence $u(x, t) \to ((1 - p)t)^{1 / (1 - p)}$ as $|x| \to \infty$ on
$[0, T]$ ($\varepsilon$-$R$ form): for any $0 < p < 1$, $T > 0$, $u_0 \in K^+(\mathbb{R})$, global
solution $u$ of $[F(p)]$, and $\varepsilon > 0$, there exists $R > 0$ such that
$|u(x, t) - u_h(t)| < \varepsilon$ whenever $|x| \ge R$ and $t \in [0, T]$. -/
theorem tendsto_sublinearFujitaGlobalSol_cocompact_uniform {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ x : ℝ, R ≤ |x| → ∀ t ∈ Set.Icc 0 T,
      |u x t - homogeneousSublinearState p t| < ε := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < 1 / (1 - p) := one_div_pos.mpr h1p
  set M : ℝ := (1 - p) * T + supNorm u₀ ^ (1 - p)
  have hM : 0 < M := add_pos_of_pos_of_nonneg (mul_pos h1p hT)
    (Real.rpow_nonneg (supNorm_nonneg u₀) _)
  set K : ℝ := (1 / (1 - p)) * M ^ (p / (1 - p))
  have hK : 0 < K := mul_pos hq (Real.rpow_pos_of_pos hM _)
  set δ : ℝ := (ε / K) ^ (1 / (1 - p))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hK) _
  obtain ⟨R, hR, hD_lt⟩ := tendsto_heatDiffusionSol_cocompact_uniform hu₀ hT hδ
  have hu' := hu; rw [isSublinearFujitaGlobalSol_def] at hu'
  refine ⟨R, hR, fun x hx t ht ↦ ?_⟩
  have hlow : homogeneousSublinearState p t ≤ u x t := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [homogeneousSublinearState_zero hp₁, hu'.2.2.1 x]; exact hu₀.nonneg x
    · exact (homogeneousSublinearState_lt_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu
        x t ht_pos).le
  have hup : u x t ≤ preliminarySupersol p u₀ x t :=
    le_preliminarySupersol_of_isSublinearFujitaGlobalSol hp₀ hp₁ hT hu₀ hu x t ht
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  set a : ℝ := (1 - p) * t
  set r : ℝ := heatDiffusionSol u₀ x t ^ (1 - p)
  have ha_nn : 0 ≤ a := mul_nonneg h1p.le ht.1
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (heatDiffusionSol_nonneg hu₀ x ht.1) _
  have har_le_M : a + r ≤ M := add_le_add (mul_le_mul_of_nonneg_left ht.2 h1p.le)
    (Real.rpow_le_rpow (heatDiffusionSol_nonneg hu₀ x ht.1)
      (heatDiffusionSol_le_supNorm hu₀ x ht.1) h1p.le)
  have hmvt : preliminarySupersol p u₀ x t - homogeneousSublinearState p t ≤ K * r := by
    rw [preliminarySupersol_def, homogeneousSublinearState_def]
    change (a + r) ^ (1 / (1 - p)) - a ^ (1 / (1 - p)) ≤ K * r
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · rw [← hr0, add_zero, sub_self, mul_zero]
    · have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (1 / (1 - p))) (Icc a (a + r)) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le
      have hderiv : ∀ z ∈ Ioo a (a + r),
          HasDerivAt (fun w : ℝ ↦ w ^ (1 / (1 - p)))
            ((1 / (1 - p)) * z ^ (p / (1 - p))) z := fun z hz ↦ by
        have hz_pos : 0 < z := ha_nn.trans_lt hz.1
        refine ((hasDerivAt_id z).rpow_const (Or.inl hz_pos.ne')).congr_deriv ?_
        rw [id_eq, one_mul, show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ (1 / (1 - p)))
        (fun z ↦ (1 / (1 - p)) * z ^ (p / (1 - p))) (lt_add_of_pos_right a hr_pos) hcont hderiv
      rw [add_sub_cancel_left, eq_div_iff hr_pos.ne'] at hslope
      have hc_le : (1 / (1 - p)) * c ^ (p / (1 - p)) ≤ K :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ha_nn.trans hc.1.le) (hc.2.le.trans har_le_M)
            (div_nonneg hp₀.le h1p.le)) hq.le
      nlinarith
  have hr_lt : r < ε / K :=
    (Real.rpow_lt_rpow (heatDiffusionSol_nonneg hu₀ x ht.1) (hD_lt x hx t ht) h1p).trans_eq
      (by rw [← Real.rpow_mul (div_pos hε hK).le, one_div_mul_cancel h1p.ne', Real.rpow_one])
  exact ((sub_le_sub_right hup _).trans hmvt).trans_lt
    ((mul_lt_mul_of_pos_left hr_lt hK).trans_eq (mul_div_cancel₀ ε hK.ne'))

/-- Uniform convergence `TendstoUniformlyOn` of any global classical solution $u(x, t)$ of $[F(p)]$
to `homogeneousSublinearState p` along `Filter.cocompact ℝ` on $[0, T]$. -/
theorem tendstoUniformlyOn_sublinearFujitaGlobalSol_cocompact {p T : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    TendstoUniformlyOn (fun x t ↦ u x t) (homogeneousSublinearState p)
      (Filter.cocompact ℝ) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, _, hR⟩ := tendsto_sublinearFujitaGlobalSol_cocompact_uniform hp₀ hp₁ hT hu₀ hu hε
  refine Filter.mem_of_superset (isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact
    fun x hx t ht ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact hR x (le_of_not_ge fun hle ↦ hx (abs_le.mp hle)) t ht

end PreliminarySupersol

/-! ### 2. Scaled Heat Subsolution $\underline{u}_\lambda$ & Key Subsolution $\underline{u}$ -/

section Subsolution

/-- Scaled linear-diffusion subsolution family
$$\underline{u}_\lambda(x, t) =
  \left((1 - p)t + \lambda \mathcal{D}(x, t; u_0)\right)^{\frac{1}{1 - p}}.$$ -/
def scaledHeatSubsolution (p lam : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((1 - p) * t + lam * heatDiffusionSol u₀ x t) ^ (1 / (1 - p))

theorem scaledHeatSubsolution_def (p lam : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    scaledHeatSubsolution p lam u₀ x t =
      ((1 - p) * t + lam * heatDiffusionSol u₀ x t) ^ (1 / (1 - p)) := by rfl

/-- Key subsolution to $[F(p)]$ on $\overline{D}_\infty$:
$$\underline{u}(x, t) =
  \left((1 - p)t + (1 + \|u_0\|_\infty)^{-1} \mathcal{D}(x, t; u_0)\right)^{\frac{1}{1 - p}}.$$ -/
def keySubsolution (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((1 - p) * t + (1 + supNorm u₀)⁻¹ * heatDiffusionSol u₀ x t) ^ (1 / (1 - p))

theorem keySubsolution_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    keySubsolution p u₀ x t =
      ((1 - p) * t + (1 + supNorm u₀)⁻¹ * heatDiffusionSol u₀ x t) ^ (1 / (1 - p)) := by rfl

/-- Identification of `keySubsolution p u₀` with `scaledHeatSubsolution` at scaling factor
$\lambda = (1 + \|u_0\|_\infty)^{-1}$. -/
theorem keySubsolution_eq_scaledHeatSubsolution (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    keySubsolution p u₀ x t = scaledHeatSubsolution p (1 + supNorm u₀)⁻¹ u₀ x t := by rfl

/-- Classical global regularity $\underline{u}_\lambda \in C(\overline{D}_\infty) \cap
C^{2,1}(D_\infty)$ for $p < 1$, $\lambda > 0$, and $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_scaledHeatSubsolution {p lam : ℝ} (hp₁ : p < 1) (hlam : 0 < lam)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 0 (scaledHeatSubsolution p lam u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hS_reg := (isParabolicC21Global_linear_time (1 - p)).add
    ((isParabolicC21Global_heatDiffusionSol hu₀).const_mul lam)
  have hV := (isParabolicC21Global_and_derivs_rpow (one_div_pos.mpr h1p) hS_reg fun x t ht ↦
    add_pos (mul_pos h1p ht) (mul_pos hlam (heatDiffusionSol_pos hu₀ x ht))).1
  have heq : scaledHeatSubsolution p lam u₀ =
      fun x t ↦ ((1 - p) * t + lam * heatDiffusionSol u₀ x t) ^ (1 / (1 - p)) := by rfl
  rw [heq]
  exact hV

/-- Exact parabolic residual identity for $\underline{u}_\lambda$ on $D_\infty$:
$$\mathcal{N}(\underline{u}_\lambda)(x, t) =
  -\frac{p}{(1 - p)^2} \lambda^2 \mathcal{D}_x(x, t; u_0)^2
  \left((1 - p)t + \lambda \mathcal{D}(x, t; u_0)\right)^{\frac{2p - 1}{1 - p}}.$$ -/
theorem sublinearFujitaOp_scaledHeatSubsolution {p lam : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hlam : 0 < lam) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    sublinearFujitaOp p (scaledHeatSubsolution p lam u₀) x t =
      -(p / (1 - p) ^ 2) * lam ^ 2 *
        deriv (fun y ↦ heatDiffusionSol u₀ y t) x ^ 2 *
        ((1 - p) * t + lam * heatDiffusionSol u₀ x t) ^ ((2 * p - 1) / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < 1 / (1 - p) := zero_lt_one.trans (one_lt_one_div h1p (sub_lt_self 1 hp₀))
  have hD_reg := isParabolicC21Global_heatDiffusionSol hu₀
  set S : ℝ → ℝ → ℝ := fun y s ↦ (1 - p) * s + lam * heatDiffusionSol u₀ y s
  have hS_pos : ∀ y, ∀ s > 0, 0 < S y s := fun y s hs ↦
    add_pos (mul_pos h1p hs) (mul_pos hlam (heatDiffusionSol_pos hu₀ y hs))
  obtain ⟨_, hV_dt, _, hV_dxx⟩ := isParabolicC21Global_and_derivs_rpow hq
    ((isParabolicC21Global_linear_time (1 - p)).add (hD_reg.const_mul lam)) hS_pos
  have hSt : 0 < S x t := hS_pos x t ht
  have hV_t_eq : scaledHeatSubsolution p lam u₀ x = fun s ↦ S x s ^ (1 / (1 - p)) :=
    funext fun s ↦ scaledHeatSubsolution_def p lam u₀ x s
  have hV_x_eq : (fun y ↦ scaledHeatSubsolution p lam u₀ y t) = fun y ↦ S y t ^ (1 / (1 - p)) :=
    funext fun y ↦ scaledHeatSubsolution_def p lam u₀ y t
  have hS_dt : deriv (S x) t = (1 - p) + lam * deriv (heatDiffusionSol u₀ x) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - p) * s) (1 - p) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - p)
    exact (hd1.fun_add ((hD_reg.differentiableAt_time x ht).hasDerivAt.const_mul lam)).deriv
  have hS_dx : deriv (fun y ↦ S y t) x = lam * deriv (fun y ↦ heatDiffusionSol u₀ y t) x := by
    rw [show (fun y ↦ S y t) = fun y ↦ (1 - p) * t + lam * heatDiffusionSol u₀ y t from rfl,
      deriv_const_add, deriv_const_mul_field]
  have hS_dxx : deriv (deriv (fun y ↦ S y t)) x =
      lam * deriv (deriv (fun y ↦ heatDiffusionSol u₀ y t)) x := by
    rw [show deriv (fun y ↦ S y t) = fun y ↦ lam * deriv (fun z ↦ heatDiffusionSol u₀ z t) y from
      funext fun y ↦ by
        rw [show (fun z ↦ S z t) = fun z ↦ (1 - p) * t + lam * heatDiffusionSol u₀ z t from rfl,
          deriv_const_add, deriv_const_mul_field], deriv_const_mul_field]
  have hreact : sublinearReaction p (scaledHeatSubsolution p lam u₀ x t) =
      S x t ^ (p / (1 - p)) := by
    rw [sublinearReaction_of_nonneg (by rw [scaledHeatSubsolution_def]; exact
        (Real.rpow_pos_of_pos hSt _).le),
      scaledHeatSubsolution_def, ← Real.rpow_mul hSt.le, one_div_mul_eq_div]
  rw [sublinearFujitaOp_def, hreact, hV_t_eq, hV_x_eq, hV_dt x t ht, hV_dxx x t ht,
    hS_dt, hS_dx, hS_dxx, deriv_time_heatDiffusionSol hu₀ x ht,
    show 1 / (1 - p) - 1 = p / (1 - p) by field_simp [h1p.ne']; ring,
    show 1 / (1 - p) - 2 = (2 * p - 1) / (1 - p) by field_simp [h1p.ne']; ring]
  field_simp [h1p.ne']; ring

/-- For $0 < p < 1$, $\lambda > 0$, $T > 0$, and $u_0 \in K^+(\mathbb{R})$ satisfying
$(\lambda u_0(x))^{1 / (1 - p)} \le u_0(x)$ for all $x \in \mathbb{R}$,
`scaledHeatSubsolution p lam u₀` is a classical subsolution to $[F(p)]$ on $\overline{D}_T$. -/
theorem isSublinearFujitaSubsol_scaledHeatSubsolution {p lam T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hlam : 0 < lam) (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    (hinit : ∀ x, (lam * u₀ x) ^ (1 / (1 - p)) ≤ u₀ x) :
    IsSublinearFujitaSubsol p T u₀ (scaledHeatSubsolution p lam u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hreg := isParabolicC21Global_scaledHeatSubsolution hp₁ hlam hu₀
  rw [isSublinearFujitaSubsol_def]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSublinearPDESubsolSlab_def]
    refine ⟨hT, hreg.toSlab T, ?_, fun x t ht ↦ ?_⟩
    · rw [isBoundedOnSlab_def]
      refine ⟨((1 - p) * T + lam * supNorm u₀) ^ (1 / (1 - p)), fun x t ht ↦ ?_⟩
      have hS_nn : 0 ≤ (1 - p) * t + lam * heatDiffusionSol u₀ x t :=
        add_nonneg (mul_nonneg h1p.le ht.1)
          (mul_nonneg hlam.le (heatDiffusionSol_nonneg hu₀ x ht.1))
      rw [scaledHeatSubsolution_def, abs_of_nonneg (Real.rpow_nonneg hS_nn _)]
      exact Real.rpow_le_rpow hS_nn
        (add_le_add (mul_le_mul_of_nonneg_left ht.2 h1p.le)
          (mul_le_mul_of_nonneg_left (heatDiffusionSol_le_supNorm hu₀ x ht.1) hlam.le))
        (one_div_nonneg.mpr h1p.le)
    · rw [sublinearFujitaOpSlab_eq_of_global hreg x ht,
        sublinearFujitaOp_scaledHeatSubsolution hp₀ hp₁ hlam hu₀ x ht.1]
      have hS_pos : 0 < (1 - p) * t + lam * heatDiffusionSol u₀ x t :=
        add_pos (mul_pos h1p ht.1) (mul_pos hlam (heatDiffusionSol_pos hu₀ x ht.1))
      have hnn : 0 ≤ (p / (1 - p) ^ 2) * lam ^ 2 *
          deriv (fun y ↦ heatDiffusionSol u₀ y t) x ^ 2 *
          ((1 - p) * t + lam * heatDiffusionSol u₀ x t) ^ ((2 * p - 1) / (1 - p)) := by
        positivity [Real.rpow_pos_of_pos hS_pos ((2 * p - 1) / (1 - p))]
      linarith
  · rw [scaledHeatSubsolution_def, mul_zero, zero_add, heatDiffusionSol_zero]
    exact hinit x

private lemma keySubsolution_fun_eq (p : ℝ) (u₀ : ℝ → ℝ) :
    keySubsolution p u₀ = scaledHeatSubsolution p (1 + supNorm u₀)⁻¹ u₀ := by rfl

/-- Classical global regularity $\underline{u} \in C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$
for $p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_keySubsolution {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 0 (keySubsolution p u₀) := by
  rw [keySubsolution_fun_eq]
  exact isParabolicC21Global_scaledHeatSubsolution hp₁
    (inv_pos.mpr (by linarith [supNorm_nonneg u₀])) hu₀

/-- Exact parabolic residual identity for the key subsolution $\underline{u}$ on $D_\infty$:
$$\mathcal{N}(\underline{u})(x, t) =
  -\frac{p}{(1 - p)^2} (1 + \|u_0\|_\infty)^{-2} \mathcal{D}_x(x, t; u_0)^2
  \left((1 - p)t + (1 + \|u_0\|_\infty)^{-1} \mathcal{D}(x, t; u_0)\right)^{\frac{2p - 1}{1 - p}}.$$
-/
theorem sublinearFujitaOp_keySubsolution {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    sublinearFujitaOp p (keySubsolution p u₀) x t =
      -(p / (1 - p) ^ 2) * (1 + supNorm u₀)⁻¹ ^ 2 *
        deriv (fun y ↦ heatDiffusionSol u₀ y t) x ^ 2 *
        ((1 - p) * t + (1 + supNorm u₀)⁻¹ * heatDiffusionSol u₀ x t) ^ ((2 * p - 1) / (1 - p)) := by
  rw [keySubsolution_fun_eq]
  exact sublinearFujitaOp_scaledHeatSubsolution hp₀ hp₁
    (inv_pos.mpr (by linarith [supNorm_nonneg u₀])) hu₀ x ht

private lemma rpow_neg_p_mul_rpow_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) :
    ((1 + supNorm u₀) ^ (-p) * u₀ x) ^ (1 / (1 - p)) ≤ u₀ x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase : 0 < 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  rcases (hu₀.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.zero_rpow (one_div_ne_zero h1p.ne')]
  · have hup : u₀ x ^ p ≤ (1 + supNorm u₀) ^ p :=
      Real.rpow_le_rpow hpos.le (by linarith [hu₀.le_supNorm x]) hp₀.le
    have hprod_le : (1 + supNorm u₀) ^ (-p) * u₀ x ^ p ≤ 1 :=
      (mul_le_mul_of_nonneg_left hup (Real.rpow_pos_of_pos hbase _).le).trans_eq
        (by rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero])
    have hin : (1 + supNorm u₀) ^ (-p) * u₀ x ≤ u₀ x ^ (1 - p) := by
      conv_lhs => rw [show u₀ x = u₀ x ^ p * u₀ x ^ (1 - p) by
        rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one], ← mul_assoc]
      exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hpos _).le hprod_le
    exact (Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hbase _).le hpos.le) hin
      (one_div_nonneg.mpr h1p.le)).trans_eq
        (by rw [← Real.rpow_mul hpos.le, mul_one_div_cancel h1p.ne', Real.rpow_one])

/-- For every $T > 0$, $0 < p < 1$, and $u_0 \in K^+(\mathbb{R})$, `keySubsolution p u₀` is a
classical subsolution to $[F(p)]$ on $\overline{D}_T$. -/
theorem isSublinearFujitaSubsol_keySubsolution {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsSublinearFujitaSubsol p T u₀ (keySubsolution p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase : 1 ≤ 1 + supNorm u₀ := by linarith [supNorm_nonneg u₀]
  rw [keySubsolution_fun_eq]
  refine isSublinearFujitaSubsol_scaledHeatSubsolution hp₀ hp₁
    (inv_pos.mpr (zero_lt_one.trans_le hbase)) hT hu₀ fun x ↦ ?_
  have hinv_le : (1 + supNorm u₀)⁻¹ ≤ (1 + supNorm u₀) ^ (-p) :=
    Real.rpow_neg_one (1 + supNorm u₀) ▸ Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  exact (Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hbase)) (hu₀.nonneg x))
    (mul_le_mul_of_nonneg_right hinv_le (hu₀.nonneg x))
    (one_div_nonneg.mpr h1p.le)).trans (rpow_neg_p_mul_rpow_le hp₀ hp₁ hu₀ x)

/-- Pointwise lower bound on $\overline{D}_\infty$: for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$,
every global solution $u$ of $[F(p)]$ satisfies $\underline{u}(x, t) \le u(x, t)$ for all
$x \in \mathbb{R}$ and $t \ge 0$. -/
theorem keySubsolution_le_of_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    keySubsolution p u₀ x t ≤ u x t :=
  le_of_isSublinearFujitaSubsol hp₀ hp₁ hu₀ hu
    (isSublinearFujitaSubsol_keySubsolution hp₀ hp₁ (by linarith : 0 < t + 1) hu₀)
    x t ⟨ht, by linarith⟩

/-- Sharpened subsolution property with scaling factor $\lambda = (1 + \|u_0\|_\infty)^{-p}$ on
$\overline{D}_T$ for $0 < p < 1$, $T > 0$, and $u_0 \in K^+(\mathbb{R})$. -/
theorem isSublinearFujitaSubsol_scaledHeatSubsolution_rpow_neg {p T : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsSublinearFujitaSubsol p T u₀ (scaledHeatSubsolution p ((1 + supNorm u₀) ^ (-p)) u₀) :=
  isSublinearFujitaSubsol_scaledHeatSubsolution hp₀ hp₁
    (Real.rpow_pos_of_pos (by linarith [supNorm_nonneg u₀]) _) hT hu₀
    (rpow_neg_p_mul_rpow_le hp₀ hp₁ hu₀)

/-- Sharpened global lower bound on $\overline{D}_\infty$: for $0 < p < 1$ and
$u_0 \in K^+(\mathbb{R})$, every global solution $u$ of $[F(p)]$ satisfies
$$\left((1 - p)t + (1 + \|u_0\|_\infty)^{-p} \mathcal{D}(x, t; u_0)\right)^{\frac{1}{1 - p}}
  \le u(x, t)$$
for all $x \in \mathbb{R}$ and $t \ge 0$. -/
theorem scaledHeatSubsolution_rpow_neg_le_of_isSublinearFujitaGlobalSol {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    scaledHeatSubsolution p ((1 + supNorm u₀) ^ (-p)) u₀ x t ≤ u x t :=
  le_of_isSublinearFujitaSubsol hp₀ hp₁ hu₀ hu
    (isSublinearFujitaSubsol_scaledHeatSubsolution_rpow_neg hp₀ hp₁ (by linarith : 0 < t + 1) hu₀)
    x t ⟨ht, by linarith⟩

end Subsolution

/-! ### 3. Key Supersolution $\overline{u}$ and Two-Sided Comparison Sandwich on $t \ge 1$ -/

section KeySupersolution

/-- Key supersolution on $\mathbb{R} \times [1, \infty)$:
$$\overline{u}(x, t) = ((1 - p)t)^{\frac{1}{1 - p}} + \mathcal{W}(x, t; p, u_0).$$ -/
def keySupersolution (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  homogeneousSublinearState p t + linearizedSublinearSol p u₀ x t

theorem keySupersolution_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    keySupersolution p u₀ x t =
      homogeneousSublinearState p t + linearizedSublinearSol p u₀ x t := by rfl

/-- Evaluation of `keySupersolution p u₀` at unit time $t = 1$:
$$\overline{u}(x, 1) = \left((1 - p) + \Delta(x, u_0)^{1 - p}\right)^{\frac{1}{1 - p}}.$$ -/
theorem keySupersolution_one {p : ℝ} {u₀ : ℝ → ℝ} (x : ℝ) :
    keySupersolution p u₀ x 1 =
      ((1 - p) + unitTimeHeatProfile u₀ x ^ (1 - p)) ^ (1 / (1 - p)) := by
  rw [keySupersolution_def, linearizedSublinearSol_one,
    homogeneousSublinearState_one_add_excessInitialProfile]

private lemma keySupersolution_fun_eq (p : ℝ) (u₀ : ℝ → ℝ) :
    keySupersolution p u₀ =
      fun x t ↦ homogeneousSublinearState p t + linearizedSublinearSol p u₀ x t := by rfl

/-- Classical global regularity
$\overline{u} \in C(\mathbb{R} \times [1, \infty)) \cap C^{2,1}(\mathbb{R} \times (1, \infty))$
for $p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_keySupersolution {p : ℝ} (hp₁ : p < 1) {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 1 (keySupersolution p u₀) := by
  rw [keySupersolution_fun_eq]
  exact ((isParabolicC21Global_homogeneousSublinearState hp₁).mono zero_le_one).add
    (isParabolicC21Global_linearizedSublinearSol hp₁ hu₀)

/-- Differential supersolution inequality $\mathcal{N}(\overline{u})(x, t) \ge 0$ on
$\mathbb{R} \times (1, \infty)$ for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem sublinearFujitaOp_keySupersolution_nonneg {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 1 < t) :
    0 ≤ sublinearFujitaOp p (keySupersolution p u₀) x t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hW_reg := isParabolicC21Global_linearizedSublinearSol hp₁ hu₀
  have hdt : deriv (keySupersolution p u₀ x) t =
      ((1 - p) * t) ^ (p / (1 - p)) +
        (deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y t)) x +
          p * ((1 - p) * t)⁻¹ * linearizedSublinearSol p u₀ x t) := by
    rw [congrFun (keySupersolution_fun_eq p u₀) x,
      ((hasDerivAt_homogeneousSublinearState hp₁ ht0).fun_add
        (hW_reg.differentiableAt_time x ht).hasDerivAt).deriv,
      deriv_time_linearizedSublinearSol hp₁ hu₀ x ht]
  have hdxx : deriv (deriv (fun y ↦ keySupersolution p u₀ y t)) x =
      deriv (deriv (fun y ↦ linearizedSublinearSol p u₀ y t)) x := by
    rw [show deriv (fun y ↦ keySupersolution p u₀ y t) =
      deriv (fun y ↦ linearizedSublinearSol p u₀ y t) from funext fun y ↦ by
        rw [show (fun z ↦ keySupersolution p u₀ z t) =
          fun z ↦ homogeneousSublinearState p t + linearizedSublinearSol p u₀ z t from
          funext fun z ↦ keySupersolution_def p u₀ z t, deriv_const_add]]
  have htan := sublinearReaction_add_le hp₀ hp₁ (homogeneousSublinearState_pos hp₁ ht0)
    (linearizedSublinearSol_nonneg hp₁ hu₀ x ht.le)
  have hbp : homogeneousSublinearState p t ^ p = ((1 - p) * t) ^ (p / (1 - p)) := by
    rw [homogeneousSublinearState_def, ← Real.rpow_mul (mul_pos h1p ht0).le, one_div_mul_eq_div]
  have hbp1 : homogeneousSublinearState p t ^ (p - 1) = ((1 - p) * t)⁻¹ := by
    rw [homogeneousSublinearState_def, ← Real.rpow_mul (mul_pos h1p ht0).le,
      show 1 / (1 - p) * (p - 1) = -1 by field_simp [h1p.ne']; ring, Real.rpow_neg_one]
  rw [hbp, hbp1, ← keySupersolution_def p u₀ x t] at htan
  rw [sublinearFujitaOp_def, hdt, hdxx]
  linarith

/-- For every $T > 1$, $0 < p < 1$, $u_0 \in K^+(\mathbb{R})$, and global classical solution $u$
of $[F(p)]$, `keySupersolution p u₀` is a classical supersolution to $[F(p)]$ on
$\mathbb{R} \times [1, T]$ relative to $u$ at $t = 1$. -/
theorem isSublinearFujitaSupersolFrom_keySupersolution {p T : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hT : 1 < T) {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    IsSublinearFujitaSupersolFrom p 1 T u (keySupersolution p u₀) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hreg := isParabolicC21Global_keySupersolution hp₁ hu₀
  have hW_sol := isLinearizedSublinearIVPSol_linearizedSublinearSol hp₀ hp₁ hu₀
  rw [isLinearizedSublinearIVPSol_iff] at hW_sol
  have huh_bdd : IsBoundedOnSlab 1 T (fun _ t ↦ homogeneousSublinearState p t) := by
    rw [isBoundedOnSlab_def]
    refine ⟨homogeneousSublinearState p T, fun _ t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    rw [abs_of_nonneg (homogeneousSublinearState_nonneg hp₁.le ht0),
      homogeneousSublinearState_def, homogeneousSublinearState_def]
    exact Real.rpow_le_rpow (mul_nonneg h1p.le ht0)
      (mul_le_mul_of_nonneg_left ht.2 h1p.le) (one_div_nonneg.mpr h1p.le)
  have hbdd : IsBoundedOnSlab 1 T (keySupersolution p u₀) := by
    rw [keySupersolution_fun_eq p u₀]
    exact huh_bdd.add (hW_sol.2.1 T hT)
  rw [isSublinearFujitaSupersolFrom_def]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSublinearPDESupersolSlab_def]
    refine ⟨hT, hreg.toSlab T, hbdd, fun x t ht ↦ ?_⟩
    rw [sublinearFujitaOpSlab_eq_of_global hreg x ht]
    exact sublinearFujitaOp_keySupersolution_nonneg hp₀ hp₁ hu₀ x ht.1
  · rw [keySupersolution_one]
    exact (unit_time_sandwich_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x).2

/-- Two-sided barrier sandwich on $\mathbb{R} \times [1, \infty)$: for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, and any global classical solution $u$ of $[F(p)]$,
$$\underline{u}(x, t) \le u(x, t) \le \overline{u}(x, t)$$
for all $x \in \mathbb{R}$ and $t \ge 1$. -/
theorem keySubsolution_le_and_le_keySupersolution {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    keySubsolution p u₀ x t ≤ u x t ∧ u x t ≤ keySupersolution p u₀ x t :=
  ⟨keySubsolution_le_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu x (zero_le_one.trans ht),
    le_of_isSublinearFujitaSupersolFrom hp₀ hp₁ zero_le_one hu₀ hu
      (isSublinearFujitaSupersolFrom_keySupersolution hp₀ hp₁ (by linarith : 1 < t + 1) hu₀ hu)
      x t ⟨ht, by linarith⟩⟩

end KeySupersolution

end Papers.arxiv_2411_07437

end
