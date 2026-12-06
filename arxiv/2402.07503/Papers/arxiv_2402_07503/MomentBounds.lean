module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07503.MomentAnalysis

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Fractional-Moment Polynomial Growth Majorant and Ergodic Limit

This module establishes under standard Lean axioms the long-time asymptotic estimates from
Remark `\label{moments_r1}` and Proposition `\label{moments_r}` of Barski–Łochowski
(`arXiv:2402.07503`):

1. **Growth majorant for $a \ge 0$ (`\eqref{bound_growth_of_ep}`, Remark `\label{moments_r1}`)**:
   `AgParams.momentMajorant`, `AgParams.momentODESolution_le_momentMajorant`, and
   `AgParams.momentMajorant_le_const_of_pos`, proving the exact two-branch closed-form majorant
   solving $I'(t) = M e^{\beta t} I(t)^\gamma$ with $I(0) = \max(r_0^p, 1)$,
   $\beta = a(1 - \alpha_g) \le 0$, and $1 - \gamma = (\alpha_g - 1)/p$: uniformly bounded in
   $t \ge 0$ when $a > 0$ ($\beta < 0$, yielding $O(e^{a p t})$ growth of $\mathbb{E}[R(t)^p]$) and
   polynomial of order $t^{p / (\alpha_g - 1)}$ when $a = 0$ ($\beta = 0$).
2. **Ergodic limit for $a < 0$**: `AgParams.tendsto_autonomousMomentSolution_atTop`, proving that
   for $a < 0$, $p \in (1, \alpha_g)$, and any strictly-positive-on-$(0, \infty)$ solution $I_p$,
   $e^{a p t} I_p(t) \to e_p$ as $t \to +\infty$, where $e_p > 0$ is the unique positive root of
   `P.autonomousMomentField p`.

## Main declarations

- `Papers.arxiv_2402_07503.AgParams.momentMajorant`,
  `Papers.arxiv_2402_07503.AgParams.momentMajorant_def`,
  `Papers.arxiv_2402_07503.AgParams.momentMajorant_le_const_of_pos`,
  `Papers.arxiv_2402_07503.AgParams.momentODESolution_le_momentMajorant`.
- `Papers.arxiv_2402_07503.AgParams.tendsto_autonomousMomentSolution_atTop`.

## Source correspondence

Corresponds to Remark `\label{moments_r1}` (equation `\eqref{bound_growth_of_ep}`) and the
ergodic moment limit in Proposition `\label{moments_r}` (`\eqref{pthmoment}`) in Section 3.2 of
`CIR_independent_new12022024.tex` (`arXiv:2402.07503`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_07503

namespace AgParams

/-- Explicit majorant $I(t)$ for $I_p(t)$ from Remark 3.7 (`\label{moments_r1}`) when $a \ge 0$
and $p \in (1, \alpha_g)$, solving $I'(t) = h e^{\beta t} I(t)^\gamma$ with
$I(0) = \max(r_0^p, 1)$, $\beta = a(1 - \alpha_g)$, and $1 - \gamma = (\alpha_g - 1)/p$:
uniformly bounded in $t \ge 0$ when $a > 0$ ($\beta < 0$), and polynomial of order
$t^{p / (\alpha_g - 1)}$ when $a = 0$ ($\beta = 0$). -/
def momentMajorant (P : AgParams) (r₀ p t : ℝ) : ℝ :=
  let θ_gap := (P.α P.lastIdx - 1) / p
  let M := (P.diffCoeff * (p - 1) + P.b) * p +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
  let β := P.a * (1 - P.α P.lastIdx)
  let init := (max (r₀ ^ p) 1) ^ θ_gap
  let base := if β = 0 then init + θ_gap * M * t
    else init - θ_gap * (M / β) * (1 - Real.exp (β * t))
  base ^ (θ_gap⁻¹)

/-- Definitional unfolding of `AgParams.momentMajorant`. -/
theorem momentMajorant_def (P : AgParams) (r₀ p t : ℝ) :
    P.momentMajorant r₀ p t =
      let θ_gap := (P.α P.lastIdx - 1) / p
      let M := (P.diffCoeff * (p - 1) + P.b) * p +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
      let β := P.a * (1 - P.α P.lastIdx)
      let init := (max (r₀ ^ p) 1) ^ θ_gap
      let base := if β = 0 then init + θ_gap * M * t
        else init - θ_gap * (M / β) * (1 - Real.exp (β * t))
      base ^ (θ_gap⁻¹) := rfl

/-- When $a > 0$ ($\beta = a(1 - \alpha_g) < 0$), `P.momentMajorant r₀ p t` is uniformly bounded
for all $t \ge 0$ by the closed-form constant
$\bigl(\max(r_0^p, 1)^{\theta_{\mathrm{gap}}} -
\theta_{\mathrm{gap}} (M / \beta)\bigr)^{\theta_{\mathrm{gap}}^{-1}}$. -/
theorem momentMajorant_le_const_of_pos (P : AgParams) (ha : 0 < P.a) {r₀ p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∀ t ≥ 0, P.momentMajorant r₀ p t ≤
      let θ_gap := (P.α P.lastIdx - 1) / p
      let M := (P.diffCoeff * (p - 1) + P.b) * p +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
      let β := P.a * (1 - P.α P.lastIdx)
      ((max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β)) ^ (θ_gap⁻¹) := by
  intro t ht
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hαg : 1 < P.α P.lastIdx := (P.hα_mem P.lastIdx).1
  let θ_gap : ℝ := (P.α P.lastIdx - 1) / p
  have hθ_gap_pos : 0 < θ_gap := div_pos (by linarith) hp0
  let M : ℝ := (P.diffCoeff * (p - 1) + P.b) * p +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
  have hM_nn : 0 ≤ M := add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le)
    (Finset.sum_nonneg fun k _ ↦ (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le)
  let β : ℝ := P.a * (1 - P.α P.lastIdx)
  have hβ_neg : β < 0 := mul_neg_of_pos_of_neg ha (by linarith)
  have hinit_ge1 : 1 ≤ (max (r₀ ^ p) 1) ^ θ_gap :=
    Real.one_le_rpow (le_max_right _ _) hθ_gap_pos.le
  have hMdiv_nonpos : M / β ≤ 0 := div_nonpos_of_nonneg_of_nonpos hM_nn hβ_neg.le
  have hexp_le1 : Real.exp (β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le ht)
  have hbase_nn : 0 ≤ (max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β) * (1 - Real.exp (β * t)) := by
    have hprod_nonpos : θ_gap * (M / β) * (1 - Real.exp (β * t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hθ_gap_pos.le hMdiv_nonpos)
        (sub_nonneg.mpr hexp_le1)
    linarith
  have hbase_le : (max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β) * (1 - Real.exp (β * t)) ≤
      (max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β) := by
    have hsub : θ_gap * (M / β) * Real.exp (β * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hθ_gap_pos.le hMdiv_nonpos)
        (Real.exp_nonneg _)
    linarith
  rw [momentMajorant_def]
  dsimp only
  rw [ite_eq_right hβ_neg.ne]
  exact Real.rpow_le_rpow hbase_nn hbase_le (inv_pos.mpr hθ_gap_pos).le

/-- When $a \ge 0$ and $p \in (1, \alpha_g)$, every global solution $I_p$ of `P.momentODEField p`
with $I_p(0) = r_0^p$ satisfies $I_p(t) \le \mathrm{momentMajorant}(r_0, p, t)$ (and hence
$e^{a p t} I_p(t) \le e^{a p t} \mathrm{momentMajorant}(r_0, p, t)$) for all $t \ge 0$. -/
theorem momentODESolution_le_momentMajorant (P : AgParams) (ha : 0 ≤ P.a) {r₀ p : ℝ}
    (hr₀ : 0 ≤ r₀) (hp : p ∈ Ioo 1 (P.α P.lastIdx)) {I_p : ℝ → ℝ}
    (hIp : ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p) :
    ∀ t ≥ 0, I_p t ≤ P.momentMajorant r₀ p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hαg : 1 < P.α P.lastIdx := (P.hα_mem P.lastIdx).1
  let θ_gap : ℝ := (P.α P.lastIdx - 1) / p
  have hθ_gap_pos : 0 < θ_gap := div_pos (by linarith) hp0
  have hθ_gap_lt : θ_gap < 1 := (div_lt_one hp0).mpr (by linarith [hp.1, (P.hα_mem P.lastIdx).2])
  let θ_max : ℝ := 1 - θ_gap
  have hθ_max_pos : 0 < θ_max := by linarith
  have hθ_max_eq : θ_max = (p + 1 - P.α P.lastIdx) / p := by
    dsimp [θ_max, θ_gap]; field_simp [hp0.ne']; ring
  let M : ℝ := (P.diffCoeff * (p - 1) + P.b) * p +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
  have hM_nn : 0 ≤ M := add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le)
    (Finset.sum_nonneg fun k _ ↦ (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le)
  let β : ℝ := P.a * (1 - P.α P.lastIdx)
  have hβ_nonpos : β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have hIp_nn : ∀ t ≥ 0, 0 ≤ I_p t := fun t ht ↦ by
    have hmono : MonotoneOn I_p (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hIp.continuousOn
        (fun s hs ↦ (hIp.hasDerivWithinAt (interior_subset hs)).mono interior_subset)
        (fun s _ ↦ P.momentODEField_nonneg hp s (I_p s))
    exact (Real.rpow_nonneg hr₀ p).trans (by simpa [hIp.apply_zero] using hmono le_rfl ht ht)
  let init : ℝ := (max (r₀ ^ p) 1) ^ θ_gap
  have hinit_ge1 : 1 ≤ init := Real.one_le_rpow (le_max_right _ _) hθ_gap_pos.le
  let base : ℝ → ℝ := fun t ↦
    if β = 0 then init + θ_gap * M * t
    else init - θ_gap * (M / β) * (1 - Real.exp (β * t))
  let Φ : ℝ → ℝ := fun t ↦ P.momentMajorant r₀ p t
  have hΦ_eq : ∀ t, Φ t = (base t) ^ (θ_gap⁻¹) := fun _ ↦ rfl
  have hbase_ge1 : ∀ t ≥ 0, 1 ≤ base t := fun t ht ↦ by
    dsimp only [base]
    split_ifs with hβ0
    · nlinarith [mul_nonneg (mul_nonneg hθ_gap_pos.le hM_nn) ht]
    · have hβ_neg : β < 0 := lt_of_le_of_ne hβ_nonpos hβ0
      have hMdiv_nonpos : M / β ≤ 0 := div_nonpos_of_nonneg_of_nonpos hM_nn hβ_neg.le
      have hexp_le1 : Real.exp (β * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le ht)
      have hprod_nonpos : θ_gap * (M / β) * (1 - Real.exp (β * t)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hθ_gap_pos.le hMdiv_nonpos)
          (sub_nonneg.mpr hexp_le1)
      linarith
  have hbase_deriv : ∀ t ≥ 0, HasDerivAt base (θ_gap * M * Real.exp (β * t)) t := fun t _ ↦ by
    by_cases hβ0 : β = 0
    · have hfun : base = fun s : ℝ ↦ init + θ_gap * M * s := by ext s; simp [base, hβ0]
      rw [hfun, hβ0, zero_mul, Real.exp_zero, mul_one]
      exact ((hasDerivAt_const t init).add
        ((hasDerivAt_id t).const_mul (θ_gap * M))).congr_deriv (by simp)
    · have hfun : base = fun s : ℝ ↦ init - θ_gap * (M / β) * (1 - Real.exp (β * s)) := by
        ext s; simp [base, hβ0]
      rw [hfun]
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (β * s)) (Real.exp (β * t) * β) t := by
        simpa [mul_comm] using
          (((hasDerivAt_id t).const_mul β).exp).congr_deriv (by simp [mul_comm])
      have h1sub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (β * s)) (-(Real.exp (β * t) * β)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hexp |>.congr_deriv (by ring)
      have hd := (hasDerivAt_const t init).sub (h1sub.const_mul (θ_gap * (M / β)))
      refine hd.congr_deriv ?_
      field_simp [hβ0]; ring
  have hΦ_deriv : ∀ t ≥ 0, HasDerivAt Φ (M * Real.exp (β * t) * (Φ t) ^ θ_max) t := fun t ht ↦ by
    have hbase_pos : 0 < base t := lt_of_lt_of_le zero_lt_one (hbase_ge1 t ht)
    have hd := (hbase_deriv t ht).rpow_const (p := θ_gap⁻¹) (Or.inl hbase_pos.ne')
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall hΦ_eq)).congr_deriv ?_
    have hpow : (base t) ^ (θ_gap⁻¹ - 1) = (Φ t) ^ θ_max := by
      rw [hΦ_eq, ← Real.rpow_mul hbase_pos.le]
      congr 1
      change θ_gap⁻¹ - 1 = θ_gap⁻¹ * (1 - θ_gap)
      field_simp [hθ_gap_pos.ne']
    rw [hpow]
    field_simp [hθ_gap_pos.ne']
  intro t ht
  have hΦ_ge1 : ∀ s ∈ Icc 0 t, 1 ≤ Φ s := fun s hs ↦ by
    rw [hΦ_eq]
    exact Real.one_le_rpow (hbase_ge1 s hs.1) (inv_pos.mpr hθ_gap_pos).le
  have hlip_F : ∃ K ≥ 0, ∀ s ∈ Ioo 0 t, ∀ y₁ y₂,
      |M * Real.exp (β * s) * (max 1 y₁) ^ θ_max - M * Real.exp (β * s) * (max 1 y₂) ^ θ_max| ≤
        K * |y₁ - y₂| := by
    refine ⟨M * (θ_max * (1 : ℝ) ^ (θ_max - 1)), by positivity, fun s hs y₁ y₂ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hM_nn (Real.exp_nonneg _))]
    have hexp_le1 : Real.exp (β * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_nonpos hs.1.le)
    have hrpow := rpow_max_lipschitz one_pos hθ_max_pos (by linarith) y₁ y₂
    calc M * Real.exp (β * s) * |(max 1 y₁) ^ θ_max - (max 1 y₂) ^ θ_max|
        ≤ M * 1 * (θ_max * (1 : ℝ) ^ (θ_max - 1) * |y₁ - y₂|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 hM_nn) hrpow (abs_nonneg _)
            (mul_nonneg hM_nn zero_le_one)
      _ = M * (θ_max * (1 : ℝ) ^ (θ_max - 1)) * |y₁ - y₂| := by ring
  obtain ⟨K, hK, hlip⟩ := hlip_F
  have hIp_le_Φ : ∀ s ∈ Icc 0 t, I_p s ≤ Φ s := by
    refine ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := K)
      (F := fun s y ↦ M * Real.exp (β * s) * (max 1 y) ^ θ_max) (φ₁ := I_p) (φ₂ := Φ)
      (φ₁' := fun s ↦ P.momentODEField p s (I_p s))
      (φ₂' := fun s ↦ M * Real.exp (β * s) * (Φ s) ^ θ_max)
      hK (hIp.continuousOn_Icc t)
      (fun s hs ↦ (hΦ_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ hIp.hasDerivAt hs.1)
      (fun s hs ↦ hΦ_deriv s hs.1.le)
      (fun s hs y₁ y₂ hy ↦ by
        have h := hlip s hs y₁ y₂
        rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h; exact (le_abs_self _).trans h)
      (fun s hs ↦ ?_)
      (fun s hs ↦ by rw [max_eq_right (hΦ_ge1 s (Ioo_subset_Icc_self hs))])
      (by
        rw [hIp.apply_zero, hΦ_eq]
        have hbase0 : base 0 = init := by
          dsimp only [base]
          split_ifs <;> simp
        rw [hbase0]
        dsimp only [init]
        rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right _ _)),
          mul_inv_cancel₀ hθ_gap_pos.ne', Real.rpow_one]
        exact le_max_left _ _)
    rw [P.momentODEField_of_nonneg p s (hIp_nn s hs.1.le)]
    let u : ℝ := max 1 (I_p s)
    have hu_ge1 : 1 ≤ u := le_max_left _ _
    have hu_ge_Ip : I_p s ≤ u := le_max_right _ _
    have hexp_n1 : Real.exp (-P.a * s) ≤ Real.exp (β * s) :=
      Real.exp_le_exp.mpr (by
        have h1 : P.a * (1 - 2) ≤ P.a * (1 - P.α P.lastIdx) :=
          mul_le_mul_of_nonneg_left (by linarith [(P.hα_mem P.lastIdx).2]) ha
        have h2 : P.a * (1 - 2) * s ≤ P.a * (1 - P.α P.lastIdx) * s :=
          mul_le_mul_of_nonneg_right h1 hs.1.le
        dsimp only [β]; linarith)
    have hterm1 : Real.exp (-P.a * s) * (P.diffCoeff * (p - 1) + P.b) * p *
        (I_p s) ^ ((p - 1) / p) ≤
        ((P.diffCoeff * (p - 1) + P.b) * p) * Real.exp (β * s) * u ^ θ_max := by
      have h1 : (I_p s) ^ ((p - 1) / p) ≤ u ^ ((p - 1) / p) :=
        Real.rpow_le_rpow (hIp_nn s hs.1.le) hu_ge_Ip (div_nonneg (by linarith [hp.1]) hp0.le)
      have h2 : u ^ ((p - 1) / p) ≤ u ^ θ_max :=
        Real.rpow_le_rpow_of_exponent_le hu_ge1 (by
          rw [hθ_max_eq]
          exact div_le_div_of_nonneg_right (by linarith [(P.hα_mem P.lastIdx).2]) hp0.le)
      have hcoeff : 0 ≤ (P.diffCoeff * (p - 1) + P.b) * p :=
        mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le
      calc Real.exp (-P.a * s) * (P.diffCoeff * (p - 1) + P.b) * p * (I_p s) ^ ((p - 1) / p)
          = Real.exp (-P.a * s) * (((P.diffCoeff * (p - 1) + P.b) * p) *
              (I_p s) ^ ((p - 1) / p)) := by ring
        _ ≤ Real.exp (β * s) * (((P.diffCoeff * (p - 1) + P.b) * p) * u ^ θ_max) :=
            mul_le_mul hexp_n1 (mul_le_mul_of_nonneg_left (h1.trans h2) hcoeff)
              (mul_nonneg hcoeff (Real.rpow_nonneg (hIp_nn s hs.1.le) _)) (Real.exp_nonneg _)
        _ = ((P.diffCoeff * (p - 1) + P.b) * p) * Real.exp (β * s) * u ^ θ_max := by ring
    have hterm2 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          Real.exp (P.a * (1 - P.α k) * s) * P.momentCoeff p k * (I_p s) ^ ((p + 1 - P.α k) / p) ≤
        (∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          P.momentCoeff p k) * Real.exp (β * s) * u ^ θ_max := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hexp_k : Real.exp (P.a * (1 - P.α k) * s) ≤ Real.exp (β * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [P.last_le_α k]) ha) hs.1.le)
      have hpow_k : (I_p s) ^ ((p + 1 - P.α k) / p) ≤ u ^ θ_max :=
        (Real.rpow_le_rpow (hIp_nn s hs.1.le) hu_ge_Ip
          (div_nonneg (by linarith [hp.1, (P.hα_mem k).2]) hp0.le)).trans
          (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by
            rw [hθ_max_eq]; exact div_le_div_of_nonneg_right (by linarith [P.last_le_α k]) hp0.le))
      have hck := (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le
      calc Real.exp (P.a * (1 - P.α k) * s) * P.momentCoeff p k * (I_p s) ^ ((p + 1 - P.α k) / p)
          ≤ Real.exp (β * s) * P.momentCoeff p k * u ^ θ_max :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_k hck) hpow_k
              (Real.rpow_nonneg (hIp_nn s hs.1.le) _) (by positivity)
        _ = P.momentCoeff p k * Real.exp (β * s) * u ^ θ_max := by ring
    dsimp [M]; linarith
  exact hIp_le_Φ t ⟨ht, le_rfl⟩

/-- Ergodic fractional-moment limit for $a < 0$: if $p \in (1, \alpha_g)$ and $I_p$ is a global
solution of `P.momentODEField p` with $I_p(0) = r_0^p$ that is strictly positive on $(0, \infty)$
(automatically true when $r_0 > 0$), then $e^{a p t} I_p(t)$ converges as $t \to +\infty$ to the
unique positive equilibrium `e_p` of `P.autonomousMomentField p`. -/
theorem tendsto_autonomousMomentSolution_atTop (P : AgParams) (ha : P.a < 0) {r₀ p : ℝ}
    (hr₀ : 0 ≤ r₀) (hp : p ∈ Ioo 1 (P.α P.lastIdx)) {I_p : ℝ → ℝ}
    (hIp : ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p)
    (hIp_pos : ∀ t > 0, 0 < I_p t) :
    ∃ ep : ℝ, 0 < ep ∧ P.autonomousMomentField p ep = 0 ∧
      Tendsto (fun t ↦ Real.exp (P.a * p * t) * I_p t) atTop (𝓝 ep) := by
  obtain ⟨ep, ⟨hep_pos, hep_zero, hpos_left, hneg_right⟩, _⟩ :=
    P.existsUnique_autonomousMomentRoot ha hp
  refine ⟨ep, hep_pos, hep_zero, ?_⟩
  have hIp_nn : ∀ t ≥ 0, 0 ≤ I_p t := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by rw [← h, hIp.apply_zero]; exact Real.rpow_nonneg hr₀ p)
      fun h ↦ (hIp_pos t h).le
  let E : ℝ → ℝ := fun t ↦ Real.exp (P.a * p * t) * I_p t
  have hE_sol : ODE.IsGlobalODESolutionIci (fun _ e ↦ P.autonomousMomentField p e) (r₀ ^ p) E :=
    (P.isGlobalODESolutionIci_autonomous_iff hp hIp_nn).mp hIp
  have hE_pos : ∀ t > 0, 0 < E t := fun t ht ↦ mul_pos (Real.exp_pos _) (hIp_pos t ht)
  let Ψ := P.autonomousMomentField p
  have hΨ_cont := P.continuous_autonomousMomentField hp
  have hstay_ge : ∀ {c : ℝ}, 0 < c → c < ep → ∀ t₀ ≥ 1, c ≤ E t₀ → ∀ t ≥ t₀, c ≤ E t := by
    intro c hc hcep t₀ ht₀ hcE t ht
    by_contra hlt; push Not at hlt
    let S : Set ℝ := {s ∈ Icc t₀ t | E s ≤ c}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hlt.le⟩
    have hS_closed : IsClosed S := by
      have hsub : ContinuousOn E (Icc t₀ t) :=
        (hE_sol.continuousOn_Icc t).mono (Icc_subset_Icc_left (by linarith))
      have hcl := hsub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := c))
      have hS_eq : S = Icc t₀ t ∩ E ⁻¹' Iic c := by ext s; simp [S]
      rw [hS_eq]
      exact hcl
    let sStar : ℝ := sInf S
    have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne ⟨t₀, fun _ h ↦ h.1.1⟩
    have hE_sStar : E sStar = c := le_antisymm hsStar_mem.2 (by
      rcases hsStar_mem.1.1.eq_or_lt with hEq | hgt
      · simpa [← hEq] using hcE
      · have hsStar_pos : 0 < sStar := by linarith [hsStar_mem.1.1, ht₀]
        have hlim : Tendsto E (𝓝[<] sStar) (𝓝 (E sStar)) :=
          ((hE_sol.continuousOn sStar hsStar_pos.le).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ici_mem_nhds hsStar_pos))).tendsto
        refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hgt) fun r hr ↦ ?_)
        by_contra hle'; push Not at hle'
        have hmem_S : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hsStar_mem.1.2⟩, hle'.le⟩
        exact hr.2.not_ge (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ hmem_S))
    have hd_pos : 0 < Ψ (E sStar) := by rw [hE_sStar]; exact hpos_left c ⟨hc, hcep⟩
    rcases hsStar_mem.1.1.eq_or_lt with hEq | hgt
    · -- Wait! If `sStar = t₀` and `E t₀ = c`, `E` increases strictly just to the right of `t₀`,
      -- so we take the supremum/infimum on `[t₁, t]` where `t₁ = (t₀ + min b t)/2` has `E t₁ > c`!
      have hsStar_lt_t : sStar < t := lt_of_le_of_ne hsStar_mem.1.2 fun hEq' ↦ by
        rw [hEq'] at hE_sStar; linarith
      have hd_at := hE_sol.hasDerivAt (by linarith [hsStar_mem.1.1, ht₀] : 0 < sStar)
      have hev := ((hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi sStar) ↦ ne_of_gt hx))).eventually
          (Ioi_mem_nhds hd_pos)
      obtain ⟨b, hb_gt, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      have hgt_mem : ∀ r ∈ Ioo sStar (min b t), c < E r := fun r hr ↦ by
        have hslope : 0 < slope E sStar r := hb ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
        rw [slope_def_field] at hslope
        have hpos_diff : 0 < r - sStar := sub_pos.mpr hr.1
        have := mul_pos hslope hpos_diff
        rw [div_mul_cancel₀ _ hpos_diff.ne', sub_pos] at this
        exact hE_sStar ▸ this
      let t₁ : ℝ := (sStar + min b t) / 2
      have ht₁_gt : sStar < t₁ := by
        have hlt_m : sStar < min b t := lt_min hb_gt hsStar_lt_t
        dsimp [t₁]; linarith
      have ht₁_lt : t₁ < min b t := by
        have hlt_m : sStar < min b t := lt_min hb_gt hsStar_lt_t
        dsimp [t₁]; linarith
      have ht₁_pos : 0 < t₁ := by linarith [hsStar_mem.1.1, ht₀]
      have ht₁_le_t : t₁ ≤ t := ht₁_lt.le.trans (min_le_right _ _)
      have hc_lt_Et₁ : c < E t₁ := hgt_mem t₁ ⟨ht₁_gt, ht₁_lt⟩
      let S₁ : Set ℝ := {s ∈ Icc t₁ t | E s ≤ c}
      have hS₁_ne : S₁.Nonempty := ⟨t, ⟨ht₁_le_t, le_rfl⟩, hlt.le⟩
      have hS₁_closed : IsClosed S₁ := by
        have hsub : ContinuousOn E (Icc t₁ t) :=
          (hE_sol.continuousOn_Icc t).mono (Icc_subset_Icc_left ht₁_pos.le)
        have hcl := hsub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := c))
        have hS₁_eq : S₁ = Icc t₁ t ∩ E ⁻¹' Iic c := by ext s; simp [S₁]
        rw [hS₁_eq]
        exact hcl
      let s₁ : ℝ := sInf S₁
      have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne ⟨t₁, fun _ h ↦ h.1.1⟩
      have hs₁_gt : t₁ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun hEq1 ↦ by
        have : E t₁ ≤ c := by simpa [← hEq1] using hs₁_mem.2
        linarith
      have hs₁_pos : 0 < s₁ := ht₁_pos.trans hs₁_gt
      have hE_s₁ : E s₁ = c := le_antisymm hs₁_mem.2 (by
        have hlim : Tendsto E (𝓝[<] s₁) (𝓝 (E s₁)) :=
          ((hE_sol.continuousOn s₁ hs₁_pos.le).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ici_mem_nhds hs₁_pos))).tendsto
        refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hs₁_gt) fun r hr ↦ ?_)
        by_contra hle'; push Not at hle'
        have hmem_S₁ : r ∈ S₁ := ⟨⟨hr.1.le, hr.2.le.trans hs₁_mem.1.2⟩, hle'.le⟩
        exact hr.2.not_ge (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem_S₁))
      have hd₁_pos : 0 < Ψ (E s₁) := by rw [hE_s₁]; exact hpos_left c ⟨hc, hcep⟩
      have hd₁_at := hE_sol.hasDerivAt hs₁_pos
      have hev₁ := ((hasDerivAt_iff_tendsto_slope.mp hd₁_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Iio s₁) ↦ ne_of_lt hx))).eventually
          (Ioi_mem_nhds hd₁_pos)
      obtain ⟨r', hr'_slope, hr'_Ioo⟩ := (hev₁.and (Ioo_mem_nhdsLT hs₁_gt)).exists
      rw [slope_def_field] at hr'_slope
      have hEr'_lt : E r' < E s₁ := by
        have hneg : r' - s₁ < 0 := sub_neg.mpr hr'_Ioo.2
        have := mul_neg_of_pos_of_neg hr'_slope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_neg] at this
      have hmem_S₁' : r' ∈ S₁ := ⟨⟨hr'_Ioo.1.le, hr'_Ioo.2.le.trans hs₁_mem.1.2⟩,
        (hEr'_lt.trans_eq hE_s₁).le⟩
      exact hr'_Ioo.2.not_ge (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem_S₁')
    · have hsStar_pos : 0 < sStar := by linarith [hsStar_mem.1.1, ht₀]
      have hd_at := hE_sol.hasDerivAt hsStar_pos
      have hev := ((hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Iio sStar) ↦ ne_of_lt hx))).eventually
          (Ioi_mem_nhds hd_pos)
      obtain ⟨r', hr'_slope, hr'_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hgt)).exists
      rw [slope_def_field] at hr'_slope
      have hEr'_lt : E r' < E sStar := by
        have hneg : r' - sStar < 0 := sub_neg.mpr hr'_Ioo.2
        have := mul_neg_of_pos_of_neg hr'_slope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_neg] at this
      have hmem_S' : r' ∈ S := ⟨⟨hr'_Ioo.1.le, hr'_Ioo.2.le.trans hsStar_mem.1.2⟩,
        (hEr'_lt.trans_eq hE_sStar).le⟩
      exact hr'_Ioo.2.not_ge (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ hmem_S')
  have hstay_le : ∀ {d : ℝ}, ep < d → ∀ t₀ ≥ 1, E t₀ ≤ d → ∀ t ≥ t₀, E t ≤ d := by
    intro d hdep t₀ ht₀ hEd t ht
    by_contra hgt; push Not at hgt
    let S : Set ℝ := {s ∈ Icc t₀ t | d ≤ E s}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hgt.le⟩
    have hS_closed : IsClosed S := by
      have hsub : ContinuousOn E (Icc t₀ t) :=
        (hE_sol.continuousOn_Icc t).mono (Icc_subset_Icc_left (by linarith))
      have hcl := hsub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := d))
      have hS_eq : S = Icc t₀ t ∩ E ⁻¹' Ici d := by ext s; simp [S]
      rw [hS_eq]
      exact hcl
    let sStar : ℝ := sInf S
    have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne ⟨t₀, fun _ h ↦ h.1.1⟩
    have hE_sStar : E sStar = d := le_antisymm (by
      rcases hsStar_mem.1.1.eq_or_lt with hEq | hgt'
      · simpa [← hEq] using hEd
      · have hsStar_pos : 0 < sStar := by linarith [hsStar_mem.1.1, ht₀]
        have hlim : Tendsto E (𝓝[<] sStar) (𝓝 (E sStar)) :=
          ((hE_sol.continuousOn sStar hsStar_pos.le).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ici_mem_nhds hsStar_pos))).tendsto
        refine le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hgt') fun r hr ↦ ?_)
        by_contra hge'; push Not at hge'
        have hmem_S : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hsStar_mem.1.2⟩, hge'.le⟩
        exact hr.2.not_ge (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ hmem_S)) hsStar_mem.2
    have hd_neg : Ψ (E sStar) < 0 := by rw [hE_sStar]; exact hneg_right d hdep
    rcases hsStar_mem.1.1.eq_or_lt with hEq | hgt'
    · have hsStar_lt_t : sStar < t := lt_of_le_of_ne hsStar_mem.1.2 fun hEq' ↦ by
        rw [hEq'] at hE_sStar; linarith
      have hd_at := hE_sol.hasDerivAt (by linarith [hsStar_mem.1.1, ht₀] : 0 < sStar)
      have hev := ((hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi sStar) ↦ ne_of_gt hx))).eventually
          (Iio_mem_nhds hd_neg)
      obtain ⟨b, hb_gt, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      have hlt_mem : ∀ r ∈ Ioo sStar (min b t), E r < d := fun r hr ↦ by
        have hslope : slope E sStar r < 0 := hb ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
        rw [slope_def_field] at hslope
        have hpos_diff : 0 < r - sStar := sub_pos.mpr hr.1
        have := mul_neg_of_neg_of_pos hslope hpos_diff
        rw [div_mul_cancel₀ _ hpos_diff.ne', sub_neg] at this
        exact hE_sStar ▸ this
      let t₁ : ℝ := (sStar + min b t) / 2
      have ht₁_gt : sStar < t₁ := by
        have hlt_m : sStar < min b t := lt_min hb_gt hsStar_lt_t
        dsimp [t₁]; linarith
      have ht₁_lt : t₁ < min b t := by
        have hlt_m : sStar < min b t := lt_min hb_gt hsStar_lt_t
        dsimp [t₁]; linarith
      have ht₁_pos : 0 < t₁ := by linarith [hsStar_mem.1.1, ht₀]
      have ht₁_le_t : t₁ ≤ t := ht₁_lt.le.trans (min_le_right _ _)
      have hEt₁_lt_d : E t₁ < d := hlt_mem t₁ ⟨ht₁_gt, ht₁_lt⟩
      let S₁ : Set ℝ := {s ∈ Icc t₁ t | d ≤ E s}
      have hS₁_ne : S₁.Nonempty := ⟨t, ⟨ht₁_le_t, le_rfl⟩, hgt.le⟩
      have hS₁_closed : IsClosed S₁ := by
        have hsub : ContinuousOn E (Icc t₁ t) :=
          (hE_sol.continuousOn_Icc t).mono (Icc_subset_Icc_left ht₁_pos.le)
        have hcl := hsub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := d))
        have hS₁_eq : S₁ = Icc t₁ t ∩ E ⁻¹' Ici d := by ext s; simp [S₁]
        rw [hS₁_eq]
        exact hcl
      let s₁ : ℝ := sInf S₁
      have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne ⟨t₁, fun _ h ↦ h.1.1⟩
      have hs₁_gt : t₁ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun hEq1 ↦ by
        have : d ≤ E t₁ := by simpa [← hEq1] using hs₁_mem.2
        linarith
      have hs₁_pos : 0 < s₁ := ht₁_pos.trans hs₁_gt
      have hE_s₁ : E s₁ = d := le_antisymm (by
        have hlim : Tendsto E (𝓝[<] s₁) (𝓝 (E s₁)) :=
          ((hE_sol.continuousOn s₁ hs₁_pos.le).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ici_mem_nhds hs₁_pos))).tendsto
        refine le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hs₁_gt) fun r hr ↦ ?_)
        by_contra hge'; push Not at hge'
        have hmem_S₁ : r ∈ S₁ := ⟨⟨hr.1.le, hr.2.le.trans hs₁_mem.1.2⟩, hge'.le⟩
        exact hr.2.not_ge (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem_S₁)) hs₁_mem.2
      have hd₁_neg : Ψ (E s₁) < 0 := by rw [hE_s₁]; exact hneg_right d hdep
      have hd₁_at := hE_sol.hasDerivAt hs₁_pos
      have hev₁ := ((hasDerivAt_iff_tendsto_slope.mp hd₁_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Iio s₁) ↦ ne_of_lt hx))).eventually
          (Iio_mem_nhds hd₁_neg)
      obtain ⟨r', hr'_slope, hr'_Ioo⟩ := (hev₁.and (Ioo_mem_nhdsLT hs₁_gt)).exists
      rw [slope_def_field] at hr'_slope
      have hEr'_gt : E s₁ < E r' := by
        have hneg : r' - s₁ < 0 := sub_neg.mpr hr'_Ioo.2
        have := mul_pos_of_neg_of_neg hr'_slope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_pos] at this
      have hmem_S₁' : r' ∈ S₁ := ⟨⟨hr'_Ioo.1.le, hr'_Ioo.2.le.trans hs₁_mem.1.2⟩,
        (hE_s₁.symm ▸ hEr'_gt).le⟩
      exact hr'_Ioo.2.not_ge (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem_S₁')
    · have hsStar_pos : 0 < sStar := by linarith [hsStar_mem.1.1, ht₀]
      have hd_at := hE_sol.hasDerivAt hsStar_pos
      have hev := ((hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Iio sStar) ↦ ne_of_lt hx))).eventually
          (Iio_mem_nhds hd_neg)
      obtain ⟨r', hr'_slope, hr'_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hgt')).exists
      rw [slope_def_field] at hr'_slope
      have hEr'_gt : E sStar < E r' := by
        have hneg : r' - sStar < 0 := sub_neg.mpr hr'_Ioo.2
        have := mul_pos_of_neg_of_neg hr'_slope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_pos] at this
      have hmem_S' : r' ∈ S := ⟨⟨hr'_Ioo.1.le, hr'_Ioo.2.le.trans hsStar_mem.1.2⟩,
        (hE_sStar.symm ▸ hEr'_gt).le⟩
      exact hr'_Ioo.2.not_ge (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ hmem_S')
  have hreach_ge : ∀ {c : ℝ}, 0 < c → c < ep → ∃ t₀ ≥ 1, c ≤ E t₀ := by
    intro c hc hcep
    by_contra hnone; push Not at hnone
    have hE1 : 0 < E 1 := hE_pos 1 one_pos
    have hc_gt : E 1 < c := hnone 1 le_rfl
    obtain ⟨y_m, hy_m, hmax⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hc_gt.le) hΨ_cont.continuousOn
    let m : ℝ := Ψ y_m
    have hm_pos : 0 < m := hpos_left y_m ⟨hE1.trans_le hy_m.1, hy_m.2.trans_lt hcep⟩
    let T₁ : ℝ := 1 + (c - E 1) / m + 1
    have hT₁ : 1 ≤ T₁ := by
      have hdiv_nn : 0 ≤ (c - E 1) / m := div_nonneg (sub_nonneg.mpr hc_gt.le) hm_pos.le
      dsimp [T₁]; linarith
    have hmono_E : ∀ s ≥ 1, E 1 ≤ E s := fun s hs ↦
      hstay_ge hE1 (hc_gt.trans hcep) 1 le_rfl le_rfl s hs
    have hderiv_ge : ∀ s ∈ Icc 1 T₁, m ≤ Ψ (E s) := fun s hs ↦
      hmax ⟨hmono_E s hs.1, (hnone s hs.1).le⟩
    have hΨ_01 : ContinuousOn (fun s ↦ Ψ (E s)) (Icc 0 1) :=
      (hΨ_cont.comp_continuousOn (hE_sol.continuousOn_Icc T₁)).mono (Icc_subset_Icc_right hT₁)
    have hΨ_1T : ContinuousOn (fun s ↦ Ψ (E s)) (Icc 1 T₁) :=
      (hΨ_cont.comp_continuousOn (hE_sol.continuousOn_Icc T₁)).mono
        (Icc_subset_Icc_left zero_le_one)
    have hftc : E T₁ - E 1 = ∫ s in (1 : ℝ)..T₁, Ψ (E s) := by
      have ht1 := hE_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hE_sol.continuousOn)
        (zero_le_one.trans hT₁)
      have hs1 := hE_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hE_sol.continuousOn)
        zero_le_one
      have hadj : (∫ s in (0 : ℝ)..1, Ψ (E s)) + (∫ s in (1 : ℝ)..T₁, Ψ (E s)) =
          ∫ s in (0 : ℝ)..T₁, Ψ (E s) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hΨ_01.intervalIntegrable_of_Icc zero_le_one)
          (hΨ_1T.intervalIntegrable_of_Icc hT₁)
      have ht1' : E T₁ = r₀ ^ p + ∫ s in (0 : ℝ)..T₁, Ψ (E s) := ht1
      have hs1' : E 1 = r₀ ^ p + ∫ s in (0 : ℝ)..1, Ψ (E s) := hs1
      linarith
    have hlow : m * (T₁ - 1) ≤ E T₁ - E 1 := by
      rw [hftc]
      calc m * (T₁ - 1) = ∫ _ in (1 : ℝ)..T₁, m := by simp; ring
        _ ≤ ∫ s in (1 : ℝ)..T₁, Ψ (E s) :=
          intervalIntegral.integral_mono_on hT₁ intervalIntegrable_const
            (hΨ_1T.intervalIntegrable_of_Icc hT₁) hderiv_ge
    have hET₁_lt : E T₁ < c := hnone T₁ hT₁
    have hdiv : m * (T₁ - 1) = (c - E 1) + m := by
      dsimp [T₁]; rw [show 1 + (c - E 1) / m + 1 - 1 = (c - E 1) / m + 1 by ring]
      field_simp [hm_pos.ne']
    linarith
  have hreach_le : ∀ {d : ℝ}, ep < d → ∃ t₀ ≥ 1, E t₀ ≤ d := by
    intro d hdep
    by_contra hnone; push Not at hnone
    have hd_lt : d < E 1 := hnone 1 le_rfl
    obtain ⟨y_m, hy_m, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hd_lt.le) hΨ_cont.continuousOn
    let M : ℝ := Ψ y_m
    have hM_neg : M < 0 := hneg_right y_m (hdep.trans_le hy_m.1)
    let T₁ : ℝ := 1 + (E 1 - d) / (-M) + 1
    have hT₁ : 1 ≤ T₁ := by
      have hdiv_nn : 0 ≤ (E 1 - d) / (-M) :=
        div_nonneg (sub_nonneg.mpr hd_lt.le) (neg_pos.mpr hM_neg).le
      dsimp [T₁]; linarith
    have hanti_E : ∀ s ≥ 1, E s ≤ E 1 := fun s hs ↦
      hstay_le (hdep.trans hd_lt) 1 le_rfl le_rfl s hs
    have hderiv_le : ∀ s ∈ Icc 1 T₁, Ψ (E s) ≤ M := fun s hs ↦
      hmax ⟨(hnone s hs.1).le, hanti_E s hs.1⟩
    have hΨ_01 : ContinuousOn (fun s ↦ Ψ (E s)) (Icc 0 1) :=
      (hΨ_cont.comp_continuousOn (hE_sol.continuousOn_Icc T₁)).mono (Icc_subset_Icc_right hT₁)
    have hΨ_1T : ContinuousOn (fun s ↦ Ψ (E s)) (Icc 1 T₁) :=
      (hΨ_cont.comp_continuousOn (hE_sol.continuousOn_Icc T₁)).mono
        (Icc_subset_Icc_left zero_le_one)
    have hftc : E T₁ - E 1 = ∫ s in (1 : ℝ)..T₁, Ψ (E s) := by
      have ht1 := hE_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hE_sol.continuousOn)
        (zero_le_one.trans hT₁)
      have hs1 := hE_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hE_sol.continuousOn)
        zero_le_one
      have hadj : (∫ s in (0 : ℝ)..1, Ψ (E s)) + (∫ s in (1 : ℝ)..T₁, Ψ (E s)) =
          ∫ s in (0 : ℝ)..T₁, Ψ (E s) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hΨ_01.intervalIntegrable_of_Icc zero_le_one)
          (hΨ_1T.intervalIntegrable_of_Icc hT₁)
      have ht1' : E T₁ = r₀ ^ p + ∫ s in (0 : ℝ)..T₁, Ψ (E s) := ht1
      have hs1' : E 1 = r₀ ^ p + ∫ s in (0 : ℝ)..1, Ψ (E s) := hs1
      linarith
    have hhigh : E T₁ - E 1 ≤ M * (T₁ - 1) := by
      rw [hftc]
      calc ∫ s in (1 : ℝ)..T₁, Ψ (E s) ≤ ∫ _ in (1 : ℝ)..T₁, M :=
            intervalIntegral.integral_mono_on hT₁ (hΨ_1T.intervalIntegrable_of_Icc hT₁)
              intervalIntegrable_const hderiv_le
        _ = M * (T₁ - 1) := by simp; ring
    have hd_lt_ET₁ : d < E T₁ := hnone T₁ hT₁
    have hdiv : M * (T₁ - 1) = -(E 1 - d) + M := by
      dsimp [T₁]; rw [show 1 + (E 1 - d) / (-M) + 1 - 1 = (E 1 - d) / (-M) + 1 by ring]
      field_simp [hM_neg.ne]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (ep / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hep_pos)
  have hε'_lt : ε' < ep := (min_le_right _ _).trans_lt (half_lt_self hep_pos)
  obtain ⟨t₁, ht₁, hE_ge⟩ := hreach_ge (sub_pos.mpr hε'_lt) (sub_lt_self ep hε'_pos)
  obtain ⟨t₂, ht₂, hE_le⟩ := hreach_le (lt_add_of_pos_right ep hε'_pos)
  refine ⟨max t₁ t₂, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hge := hstay_ge (sub_pos.mpr hε'_lt) (sub_lt_self ep hε'_pos) t₁ ht₁ hE_ge t
    ((le_max_left t₁ t₂).trans ht)
  have hle := hstay_le (lt_add_of_pos_right ep hε'_pos) t₂ ht₂ hE_le t
    ((le_max_right t₁ t₂).trans ht)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

end AgParams

end Papers.arxiv_2402_07503
