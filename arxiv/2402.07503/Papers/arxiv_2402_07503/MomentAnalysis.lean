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

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2402_07503.MomentCore

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Fractional-Moment ODE Existence, Uniqueness, and Comparison

This module develops under standard Lean axioms the core ordinary differential equation existence,
uniqueness, and comparison theory for fractional moments (`\label{moments_r}`) of canonical
$\mathbb{A}_g$ short-rate models:

1. **Vector-field properties & Peano non-uniqueness**: `AgParams.momentODEField_nonneg`,
   `AgParams.isGlobalODESolutionIci_autonomous_iff`, `AgParams.continuous_autonomousMomentField`,
   `AgParams.isGlobalODESolutionIci_momentODEField_zero`, and the Peano non-uniqueness
   counterexample `AgParams.moment_zero_counterexample_of_pos_b` at $r_0 = 0, b > 0$.
2. **Equilibrium & sublinear barrier**: `AgParams.existsUnique_autonomousMomentRoot` ($a < 0$),
   sublinear lower barrier near $0$, and `AgParams.rpow_max_lipschitz`.
3. **Maximal positive solution & comparison**: `AgParams.exists_pos_momentODESolution`,
   `AgParams.existsUnique_momentODESolution_of_pos` ($r_0 > 0$), and
   `AgParams.moment_le_exp_mul_of_integral_ineq`.

## Main declarations

- `Papers.«arxiv-2402.07503».AgParams.isGlobalODESolutionIci_momentODEField_zero`,
  `Papers.«arxiv-2402.07503».AgParams.moment_zero_counterexample_of_pos_b`.
- `Papers.«arxiv-2402.07503».AgParams.existsUnique_autonomousMomentRoot`,
  `Papers.«arxiv-2402.07503».AgParams.exists_pos_momentODESolution`,
  `Papers.«arxiv-2402.07503».AgParams.existsUnique_momentODESolution_of_pos`,
  `Papers.«arxiv-2402.07503».AgParams.moment_le_exp_mul_of_integral_ineq`.

## Source correspondence

Corresponds to Proposition `\label{moments_r}` (equation `\eqref{eqi}`) in Section 3.2 of
`CIR_independent_new12022024.tex` (`arXiv:2402.07503`). See
`MomentBounds` for the explicit growth majorant (`\eqref{bound_growth_of_ep}`) and ergodic limit
(`a < 0`).

## Formalization notes

- In `\label{moments_r}`, ODE `\eqref{eqi}` has sub-Lipschitz fractional powers at $I_p = 0$. When
  $r_0 = 0$ and $b > 0$, $I_p \equiv 0$ solves `\eqref{eqi}`
  (`AgParams.isGlobalODESolutionIci_momentODEField_zero`), whereas any probability law on
  $[0, \infty)$ with positive mean $\mathcal{E}_P(0, t) > 0$ ($t > 0$) has strictly positive
  $p$-th moment (`AgParams.moment_zero_counterexample_of_pos_b`). Selecting the maximal solution
  satisfying $\forall t > 0,\, 0 < I_p(t)$ (`AgParams.exists_pos_momentODESolution`) restores the
  moment bound for all $r_0 \ge 0$.
-/

@[expose] public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_07503

namespace AgParams

/-- `I_p ≡ 0` is a global ODE solution of `P.momentODEField p` on $[0, \infty)$ with initial value
$0$. -/
theorem isGlobalODESolutionIci_momentODEField_zero (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ODE.IsGlobalODESolutionIci (P.momentODEField p) 0 (fun _ ↦ 0) :=
  ⟨continuousOn_const, rfl, fun t _ ↦ by
    simpa [P.momentODEField_zero_right hp t] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)⟩

/-- Peano non-uniqueness counterexample at $r_0 = 0, b > 0$: although $I_p \equiv 0$ solves
`P.momentODEField p` with initial value $0^p = 0$, any nonnegative Borel measure $\mu$ supported
on $[0, \infty)$ with mean $\mathcal{E}_P(0, t) > 0$ ($t > 0$) and integrable $p$-th power has
$\int x^p\,\mu(\mathrm{d}x) > 0 = e^{a p t} \cdot 0$. -/
theorem moment_zero_counterexample_of_pos_b (P : AgParams) (hb_pos : 0 < P.b) {p t : ℝ}
    (ht : 0 < t) {μ : Measure ℝ}
    (hsupp : μ (Iio 0) = 0) (hmean : ∫ x, x ∂μ = P.meanRate 0 t)
    (hmp : Integrable (fun x : ℝ ↦ x ^ p) μ) :
    0 < ∫ x, x ^ p ∂μ ∧ ¬ ∫ x, x ^ p ∂μ ≤ Real.exp (P.a * p * t) * 0 := by
  have hae_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp [not_le]
    rw [hset]; exact hsupp
  have hp_pos : 0 < ∫ x, x ^ p ∂μ := by
    have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ p := hae_nn.mono fun x hx ↦ Real.rpow_nonneg hx p
    have hge : 0 ≤ ∫ x, x ^ p ∂μ := integral_nonneg_of_ae hnn
    refine lt_of_le_of_ne hge fun h0 ↦ ?_
    have hae_zero : (fun x : ℝ ↦ x ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hmp).mp h0.symm
    have hx_zero : (fun x : ℝ ↦ x) =ᵐ[μ] 0 :=
      (hae_nn.and hae_zero).mono fun x ⟨hx, hxp⟩ ↦ by
        rcases hx.eq_or_lt with rfl | hx_pos
        · rfl
        · exact absurd hxp (Real.rpow_pos_of_pos hx_pos p).ne'
    have hm0 : ∫ x, x ∂μ = 0 := by rw [integral_congr_ae hx_zero]; simp
    exact (P.meanRate_pos le_rfl ht (Or.inr hb_pos)).ne' (hmean.symm.trans hm0)
  exact ⟨hp_pos, by simp [not_le.mpr hp_pos]⟩

/-- Nonnegativity of `P.momentODEField p t y` for $p \in (1, \alpha_g)$. -/
lemma momentODEField_nonneg (P : AgParams) {p : ℝ} (hp : p ∈ Ioo 1 (P.α P.lastIdx))
    (t y : ℝ) : 0 ≤ P.momentODEField p t y := by
  rw [momentODEField_def]
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb)) hp0.le)
      (Real.rpow_nonneg (le_max_left 0 y) _)
  · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le)
      (Real.rpow_nonneg (le_max_left 0 y) _)

private lemma autonomous_eq_exp_mul_momentODEField (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    P.autonomousMomentField p (Real.exp (P.a * p * t) * y) =
      P.a * p * (Real.exp (P.a * p * t) * y) +
        Real.exp (P.a * p * t) * P.momentODEField p t y := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hey : 0 ≤ Real.exp (P.a * p * t) * y := mul_nonneg (Real.exp_nonneg _) hy
  rw [autonomousMomentField_def, max_eq_right hey, P.momentODEField_of_nonneg p t hy, mul_add,
    Finset.mul_sum]
  have h1 : (P.diffCoeff * (p - 1) + P.b) * p * (Real.exp (P.a * p * t) * y) ^ ((p - 1) / p) =
      Real.exp (P.a * p * t) *
        (Real.exp (-P.a * t) * (P.diffCoeff * (p - 1) + P.b) * p * y ^ ((p - 1) / p)) := by
    rw [Real.mul_rpow (Real.exp_nonneg _) hy, ← Real.exp_mul,
      show P.a * p * t * ((p - 1) / p) = P.a * p * t + (-P.a * t) by field_simp [hp0.ne']; ring,
      Real.exp_add]
    ring
  have h2 : ∀ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      P.momentCoeff p k * (Real.exp (P.a * p * t) * y) ^ ((p + 1 - P.α k) / p) =
        Real.exp (P.a * p * t) * (Real.exp (P.a * (1 - P.α k) * t) * P.momentCoeff p k *
          y ^ ((p + 1 - P.α k) / p)) := fun k _ ↦ by
    rw [Real.mul_rpow (Real.exp_nonneg _) hy, ← Real.exp_mul,
      show P.a * p * t * ((p + 1 - P.α k) / p) = P.a * p * t + P.a * (1 - P.α k) * t by
        field_simp [hp0.ne']; ring,
      Real.exp_add]
    ring
  rw [h1, Finset.sum_congr rfl h2]; ring

/-- Equivalence between global solutions of `P.momentODEField p` and global solutions of the
autonomous rescaled field `P.autonomousMomentField p` for nonnegative functions. -/
lemma isGlobalODESolutionIci_autonomous_iff (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) {y₀ : ℝ} {I : ℝ → ℝ} (hI_nn : ∀ t ≥ 0, 0 ≤ I t) :
    ODE.IsGlobalODESolutionIci (P.momentODEField p) y₀ I ↔
      ODE.IsGlobalODESolutionIci (fun _ e ↦ P.autonomousMomentField p e) y₀
        (fun t ↦ Real.exp (P.a * p * t) * I t) := by
  constructor
  · intro hI
    refine ⟨(Continuous.continuousOn (by fun_prop)).mul hI.continuousOn,
      by simp [hI.apply_zero], fun t ht ↦ ?_⟩
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (P.a * p * s))
        (P.a * p * Real.exp (P.a * p * t)) (Ici 0) t :=
      ((((hasDerivAt_id t).const_mul (P.a * p)).exp).congr_deriv
        (by simp [mul_comm])).hasDerivWithinAt
    refine (hexp.mul (hI.hasDerivWithinAt ht)).congr_deriv ?_
    change P.a * p * Real.exp (P.a * p * t) * I t +
        Real.exp (P.a * p * t) * P.momentODEField p t (I t) =
      P.autonomousMomentField p (Real.exp (P.a * p * t) * I t)
    rw [P.autonomous_eq_exp_mul_momentODEField hp t (hI_nn t ht)]; ring
  · intro hE
    have hI_eq : ∀ s, I s = Real.exp (-(P.a * p) * s) * (Real.exp (P.a * p * s) * I s) := fun s ↦ by
      rw [← mul_assoc, ← Real.exp_add]; simp
    refine ⟨((Continuous.continuousOn (by fun_prop)).mul hE.continuousOn).congr fun s _ ↦ hI_eq s,
      by simpa using hE.apply_zero, fun t ht ↦ ?_⟩
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-(P.a * p) * s))
        (-(P.a * p) * Real.exp (-(P.a * p) * t)) (Ici 0) t :=
      ((((hasDerivAt_id t).const_mul (-(P.a * p))).exp).congr_deriv
        (by simp [mul_comm])).hasDerivWithinAt
    have hd := (hexp.mul (hE.hasDerivWithinAt ht)).congr (fun s _ ↦ hI_eq s) (hI_eq t)
    refine hd.congr_deriv ?_
    change -(P.a * p) * Real.exp (-(P.a * p) * t) * (Real.exp (P.a * p * t) * I t) +
        Real.exp (-(P.a * p) * t) * P.autonomousMomentField p (Real.exp (P.a * p * t) * I t) =
      P.momentODEField p t (I t)
    rw [P.autonomous_eq_exp_mul_momentODEField hp t (hI_nn t ht)]
    have hcancel : Real.exp (-(P.a * p) * t) * Real.exp (P.a * p * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc -(P.a * p) * Real.exp (-(P.a * p) * t) * (Real.exp (P.a * p * t) * I t) +
          Real.exp (-(P.a * p) * t) *
            (P.a * p * (Real.exp (P.a * p * t) * I t) +
              Real.exp (P.a * p * t) * P.momentODEField p t (I t))
        = (Real.exp (-(P.a * p) * t) * Real.exp (P.a * p * t)) * P.momentODEField p t (I t) := by
          ring
      _ = P.momentODEField p t (I t) := by rw [hcancel, one_mul]

/-- Continuity of `P.autonomousMomentField p` on $\mathbb{R}$. -/
lemma continuous_autonomousMomentField (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) : Continuous (P.autonomousMomentField p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  rw [show P.autonomousMomentField p = fun e ↦ P.autonomousMomentField p e from rfl]
  simp only [autonomousMomentField_def]
  refine ((Continuous.const_mul (continuous_const.max continuous_id) _).add
    ((Continuous.rpow_const (continuous_const.max continuous_id) fun _ ↦
      Or.inr (div_pos (by linarith [hp.1]) hp0).le).const_mul _)).add
    (continuous_finsetSum _ fun k hk ↦ ?_)
  have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
  exact (Continuous.rpow_const (continuous_const.max continuous_id) fun _ ↦
    Or.inr (div_pos (by linarith [hp.1, hk2]) hp0).le).const_mul _

/-- Global Lipschitz bound for $y \mapsto (\max(\delta, y))^\theta$ when $\delta > 0$ and
$\theta \in (0, 1)$. -/
lemma rpow_max_lipschitz {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (u v : ℝ) :
    |(max δ u) ^ θ - (max δ v) ^ θ| ≤ θ * δ ^ (θ - 1) * |u - v| := by
  wlog huv : max δ v ≤ max δ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this v u (le_of_not_ge huv)
  rcases huv.eq_or_lt with heq | hlt
  · rw [heq, sub_self, abs_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
  · have hδv : δ ≤ max δ v := le_max_left δ v
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ θ)
      (fun s : ℝ ↦ θ * s ^ (θ - 1)) hlt
      (fun s hs ↦ (Real.continuousAt_rpow_const s θ
        (Or.inl (hδ.trans_le (hδv.trans hs.1)).ne')).continuousWithinAt)
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hδ.trans (hδv.trans_lt hs.1)).ne'))
    have hdiff : (max δ u) ^ θ - (max δ v) ^ θ = θ * c ^ (θ - 1) * (max δ u - max δ v) :=
      ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hδ.le.trans hδv) hlt.le hθ0.le)), hdiff]
    have hc_le : c ^ (θ - 1) ≤ δ ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ (hδv.trans hc.1.le) (by linarith)
    have hmax_lip : max δ u - max δ v ≤ |u - v| := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      simpa [max_comm δ] using abs_max_sub_max_le_abs u v δ
    calc θ * c ^ (θ - 1) * (max δ u - max δ v)
        ≤ θ * δ ^ (θ - 1) * (max δ u - max δ v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hθ0.le)
            (sub_nonneg.mpr hlt.le)
      _ ≤ θ * δ ^ (θ - 1) * |u - v| :=
          mul_le_mul_of_nonneg_left hmax_lip (mul_nonneg hθ0.le (Real.rpow_nonneg hδ.le _))

private lemma lipschitz_autonomousMomentField_clamped (P : AgParams) {p δ : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hδ : 0 < δ) :
    ∃ K ≥ 0, ∀ u v : ℝ,
      |P.autonomousMomentField p (max δ u) - P.autonomousMomentField p (max δ v)| ≤
        K * |u - v| := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  let K₀ : ℝ := |P.a| * p + |(P.diffCoeff * (p - 1) + P.b) * p| *
      (((p - 1) / p) * δ ^ (((p - 1) / p) - 1)) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      P.momentCoeff p k * (((p + 1 - P.α k) / p) * δ ^ (((p + 1 - P.α k) / p) - 1))
  have hK₀ : 0 ≤ K₀ := by
    refine add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg (by linarith [hp.1]) hp0.le)
        (Real.rpow_nonneg hδ.le _)))) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le
      (mul_nonneg (div_nonneg (by linarith [hp.1, (P.hα_mem k).2]) hp0.le)
        (Real.rpow_nonneg hδ.le _))
  refine ⟨K₀, hK₀, fun u v ↦ ?_⟩
  have hmax0 : ∀ x, max 0 (max δ x) = max δ x :=
    fun x ↦ max_eq_right (hδ.le.trans (le_max_left δ x))
  simp only [autonomousMomentField_def, hmax0]
  have hmax_lip : |max δ u - max δ v| ≤ |u - v| := by
    simpa [max_comm δ] using abs_max_sub_max_le_abs u v δ
  have hlin : |P.a * p * max δ u - P.a * p * max δ v| ≤ |P.a| * p * |u - v| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hp0]
    exact mul_le_mul_of_nonneg_left hmax_lip (by positivity)
  have hsub1 : |(P.diffCoeff * (p - 1) + P.b) * p * (max δ u) ^ ((p - 1) / p) -
      (P.diffCoeff * (p - 1) + P.b) * p * (max δ v) ^ ((p - 1) / p)| ≤
      |(P.diffCoeff * (p - 1) + P.b) * p| *
        (((p - 1) / p) * δ ^ (((p - 1) / p) - 1)) * |u - v| := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_max_lipschitz hδ (div_pos (by linarith [hp.1]) hp0)
      ((div_lt_one hp0).mpr (by linarith)) u v) (abs_nonneg _)
  have hsum : |(∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k * (max δ u) ^ ((p + 1 - P.α k) / p)) -
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k * (max δ v) ^ ((p + 1 - P.α k) / p)| ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k *
          (((p + 1 - P.α k) / p) * δ ^ (((p + 1 - P.α k) / p) - 1))) * |u - v| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
    have hcoeff_pos := P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))
    rw [← mul_sub, abs_mul, abs_of_pos hcoeff_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_max_lipschitz hδ (div_pos (by linarith [hp.1, hk2]) hp0)
      ((div_lt_one hp0).mpr (by linarith [(P.hα_mem k).1])) u v) hcoeff_pos.le
  let A := P.a * p * max δ u - P.a * p * max δ v
  let B := (P.diffCoeff * (p - 1) + P.b) * p * (max δ u) ^ ((p - 1) / p) -
    (P.diffCoeff * (p - 1) + P.b) * p * (max δ v) ^ ((p - 1) / p)
  let C := (∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      P.momentCoeff p k * (max δ u) ^ ((p + 1 - P.α k) / p)) -
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      P.momentCoeff p k * (max δ v) ^ ((p + 1 - P.α k) / p)
  calc _ = |A + B + C| := by dsimp [A, B, C]; ring_nf
    _ ≤ |A| + |B| + |C| := (abs_add_le (A + B) C).trans (add_le_add_left (abs_add_le A B) |C|)
    _ ≤ K₀ * |u - v| := by dsimp [K₀]; linarith

private lemma autonomousMomentField_div_strictAnti (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    StrictAntiOn (fun e : ℝ ↦ P.autonomousMomentField p e / e) (Ioi 0) ∧
      Tendsto (fun e : ℝ ↦ P.autonomousMomentField p e / e) (𝓝[>] 0) atTop ∧
      Tendsto (fun e : ℝ ↦ P.autonomousMomentField p e / e) atTop (𝓝 (P.a * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hquot : ∀ e > (0 : ℝ), P.autonomousMomentField p e / e =
      P.a * p + (P.diffCoeff * (p - 1) + P.b) * p * e ^ (-(1 / p)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          P.momentCoeff p k * e ^ ((1 - P.α k) / p) := fun e he ↦ by
    rw [autonomousMomentField_def, max_eq_right he.le, add_div, add_div,
      mul_div_cancel_right₀ _ he.ne', Finset.sum_div]
    have hpow : ∀ θ : ℝ, e ^ θ / e = e ^ (θ - 1) := fun θ ↦ by rw [← Real.rpow_sub_one he.ne']
    rw [mul_div_assoc, hpow, show (p - 1) / p - 1 = -(1 / p) by field_simp [hp0.ne']; ring]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc, hpow, show (p + 1 - P.α k) / p - 1 = (1 - P.α k) / p by
      field_simp [hp0.ne']; ring]
  have hanti : StrictAntiOn (fun e : ℝ ↦ P.autonomousMomentField p e / e) (Ioi 0) := by
    intro e₁ he₁ e₂ he₂ hlt
    dsimp only
    rw [hquot e₁ he₁, hquot e₂ he₂]
    by_cases h2 : P.α P.firstIdx = 2
    · have hc_pos : 0 < (P.diffCoeff * (p - 1) + P.b) * p := by
        rw [diffCoeff_def]
        change 0 < ((if P.α P.firstIdx = 2 then P.η P.firstIdx else 0) * (p - 1) + P.b) * p
        rw [ite_eq_left h2]
        exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos (P.hη_pos P.firstIdx)
          (by linarith [hp.1])) P.hb) hp0
      have hstrict : (P.diffCoeff * (p - 1) + P.b) * p * e₂ ^ (-(1 / p)) <
          (P.diffCoeff * (p - 1) + P.b) * p * e₁ ^ (-(1 / p)) :=
        mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_neg he₁ hlt (neg_neg_of_pos (one_div_pos.mpr hp0)))
          hc_pos
      have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
            P.momentCoeff p k * e₂ ^ ((1 - P.α k) / p) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
            P.momentCoeff p k * e₁ ^ ((1 - P.α k) / p) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos he₁ hlt.le
            (div_nonpos_of_nonpos_of_nonneg (by linarith [(P.hα_mem k).1]) hp0.le))
          (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le
      linarith
    · have hk₀ : P.firstIdx ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (P.hα_mem P.firstIdx).2 h2⟩
      have hfirst_le : (P.diffCoeff * (p - 1) + P.b) * p * e₂ ^ (-(1 / p)) ≤
          (P.diffCoeff * (p - 1) + P.b) * p * e₁ ^ (-(1 / p)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos he₁ hlt.le (neg_nonpos.mpr (one_div_pos.mpr hp0).le))
          (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le)
      have hsum_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
            P.momentCoeff p k * e₂ ^ ((1 - P.α k) / p) <
          ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
            P.momentCoeff p k * e₁ ^ ((1 - P.α k) / p) :=
        Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos he₁ hlt.le
            (div_nonpos_of_nonpos_of_nonneg (by linarith [(P.hα_mem k).1]) hp0.le))
          (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le)
          ⟨P.firstIdx, hk₀, mul_lt_mul_of_pos_left
            (Real.rpow_lt_rpow_of_neg he₁ hlt
              (div_neg_of_neg_of_pos (by linarith [(P.hα_mem P.firstIdx).1]) hp0))
            (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α P.firstIdx)))⟩
      linarith
  have hzero : Tendsto (fun e : ℝ ↦ P.autonomousMomentField p e / e) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro B
    by_cases h2 : P.α P.firstIdx = 2
    · have hc_pos : 0 < (P.diffCoeff * (p - 1) + P.b) * p := by
        rw [diffCoeff_def]
        change 0 < ((if P.α P.firstIdx = 2 then P.η P.firstIdx else 0) * (p - 1) + P.b) * p
        rw [ite_eq_left h2]
        exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos (P.hη_pos P.firstIdx)
          (by linarith [hp.1])) P.hb) hp0
      have hlim : Tendsto (fun e : ℝ ↦ P.a * p + (P.diffCoeff * (p - 1) + P.b) * p * e ^ (-(1 / p)))
          (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_left _ (P.a * p)
          ((tendsto_rpow_neg_nhdsGT_zero
            (neg_neg_of_pos (one_div_pos.mpr hp0))).const_mul_atTop hc_pos)
      filter_upwards [self_mem_nhdsWithin, hlim.eventually (eventually_ge_atTop B)] with e he hge
      rw [hquot e he]
      refine hge.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le (Real.rpow_nonneg he.le _)))
    · have hk₀ : P.firstIdx ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (P.hα_mem P.firstIdx).2 h2⟩
      have hlim : Tendsto (fun e : ℝ ↦ P.a * p +
          P.momentCoeff p P.firstIdx * e ^ (-((P.α P.firstIdx - 1) / p))) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_left _ (P.a * p)
          ((tendsto_rpow_neg_nhdsGT_zero
            (neg_neg_of_pos (div_pos (by linarith [(P.hα_mem P.firstIdx).1]) hp0))).const_mul_atTop
            (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α P.firstIdx))))
      filter_upwards [self_mem_nhdsWithin, hlim.eventually (eventually_ge_atTop B)] with e he hge
      rw [hquot e he]
      have hterm : P.momentCoeff p P.firstIdx * e ^ (-((P.α P.firstIdx - 1) / p)) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
            P.momentCoeff p k * e ^ ((1 - P.α k) / p) := by
        rw [show -((P.α P.firstIdx - 1) / p) = (1 - P.α P.firstIdx) / p by ring]
        exact Finset.single_le_sum
          (f := fun k : Fin P.g ↦ P.momentCoeff p k * e ^ ((1 - P.α k) / p))
          (fun k _ ↦ mul_nonneg
            (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le (Real.rpow_nonneg he.le _))
          hk₀
      have hfirst_nn : 0 ≤ (P.diffCoeff * (p - 1) + P.b) * p * e ^ (-(1 / p)) :=
        mul_nonneg (mul_nonneg
          (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb)
          hp0.le) (Real.rpow_nonneg he.le _)
      linarith
  have hatTop : Tendsto (fun e : ℝ ↦ P.autonomousMomentField p e / e) atTop (𝓝 (P.a * p)) := by
    have h1 : Tendsto (fun e : ℝ ↦ (P.diffCoeff * (p - 1) + P.b) * p * e ^ (-(1 / p))) atTop
        (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (one_div_pos.mpr hp0)).const_mul _
    have h2 : Tendsto (fun e : ℝ ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k * e ^ ((1 - P.α k) / p)) atTop (𝓝 0) := by
      have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          Tendsto (fun e : ℝ ↦ P.momentCoeff p k * e ^ ((1 - P.α k) / p)) atTop (𝓝 0) :=
        fun k _ ↦ by
          rw [show (fun e : ℝ ↦ P.momentCoeff p k * e ^ ((1 - P.α k) / p)) =
            fun e ↦ P.momentCoeff p k * e ^ (-((P.α k - 1) / p)) from
            funext fun e ↦ by rw [show -((P.α k - 1) / p) = (1 - P.α k) / p by ring]]
          simpa using (tendsto_rpow_neg_atTop
            (div_pos (by linarith [(P.hα_mem k).1]) hp0)).const_mul _
      simpa using tendsto_finsetSum _ hterm
    have htot : Tendsto (fun e : ℝ ↦ P.a * p + (P.diffCoeff * (p - 1) + P.b) * p * e ^ (-(1 / p)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          P.momentCoeff p k * e ^ ((1 - P.α k) / p)) atTop (𝓝 (P.a * p + 0 + 0)) :=
      (tendsto_const_nhds.add h1).add h2
    rw [add_zero, add_zero] at htot
    exact htot.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun e he ↦ (hquot e he).symm)
  exact ⟨hanti, hzero, hatTop⟩

/-- Existence and uniqueness of the positive equilibrium $e_p > 0$ of `P.autonomousMomentField p`
when $a < 0$ and $p \in (1, \alpha_g)$, together with strict positivity on $(0, e_p)$ and strict
negativity on $(e_p, \infty)$. -/
theorem existsUnique_autonomousMomentRoot (P : AgParams) (ha : P.a < 0) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃! ep : ℝ, 0 < ep ∧ P.autonomousMomentField p ep = 0 ∧
      (∀ e ∈ Ioo 0 ep, 0 < P.autonomousMomentField p e) ∧
      (∀ e > ep, P.autonomousMomentField p e < 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨hanti, hzero, hatTop⟩ := P.autonomousMomentField_div_strictAnti hp
  obtain ⟨e₁, he₁_gt, he₁_pos⟩ :=
    ((hzero.eventually (eventually_gt_atTop (0 : ℝ))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  obtain ⟨e₂, he₂_gt_e₁, he₂_lt⟩ :=
    ((eventually_gt_atTop e₁).and
      (hatTop.eventually (gt_mem_nhds (mul_neg_of_neg_of_pos ha hp0)))).exists
  have he₂_pos : 0 < e₂ := he₁_pos.trans he₂_gt_e₁
  let q : ℝ → ℝ := fun e ↦ P.autonomousMomentField p e / e
  have hq_cont : ContinuousOn q (Icc e₁ e₂) :=
    (P.continuous_autonomousMomentField hp).continuousOn.div continuousOn_id
      fun x hx ↦ (he₁_pos.trans_le hx.1).ne'
  obtain ⟨ep, hep_Icc, hq_ep⟩ := intermediate_value_Icc' he₂_gt_e₁.le hq_cont ⟨he₂_lt.le, he₁_gt.le⟩
  have hep_pos : 0 < ep := he₁_pos.trans_le hep_Icc.1
  have hep_zero : P.autonomousMomentField p ep = 0 :=
    (div_eq_zero_iff.mp hq_ep).resolve_right hep_pos.ne'
  have hpos_left : ∀ e ∈ Ioo 0 ep, 0 < P.autonomousMomentField p e := fun e he ↦ by
    have hq_gt : 0 < q e := hq_ep ▸ hanti he.1 hep_pos he.2
    exact (div_pos_iff.mp hq_gt).resolve_right (fun h ↦ by linarith [he.1, h.1]) |>.1
  have hneg_right : ∀ e > ep, P.autonomousMomentField p e < 0 := fun e he ↦ by
    have hq_lt : q e < 0 := hq_ep ▸ hanti hep_pos (hep_pos.trans he) he
    have he_pos : 0 < e := hep_pos.trans he
    calc P.autonomousMomentField p e = q e * e := (div_mul_cancel₀ _ he_pos.ne').symm
      _ < 0 * e := mul_lt_mul_of_pos_right hq_lt he_pos
      _ = 0 := zero_mul e
  refine ⟨ep, ⟨hep_pos, hep_zero, hpos_left, hneg_right⟩, fun y ⟨hy_pos, hy_zero, _, _⟩ ↦ ?_⟩
  rcases lt_trichotomy y ep with hlt | rfl | hgt
  · exact absurd hy_zero (hpos_left y ⟨hy_pos, hlt⟩).ne'
  · rfl
  · exact absurd hy_zero (hneg_right y hgt).ne

private lemma exists_sublinear_lower_bound (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ δ₀ > 0, ∃ c₀ > 0, ∃ θ₀ ∈ Ioo (0 : ℝ) 1,
      (∀ e ∈ Ioc 0 δ₀, c₀ * e ^ θ₀ ≤ P.autonomousMomentField p e) ∧
      (∀ ε ≥ 0, ∀ e ∈ Ioc 0 δ₀, 0 < P.autonomousMomentField p e + ε) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨hanti, hzero, _⟩ := P.autonomousMomentField_div_strictAnti hp
  obtain ⟨δ₁, hδ₁_gt, hδ₁_pos⟩ :=
    ((hzero.eventually (eventually_gt_atTop (|P.a| * p + 1))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have hpos_on : ∀ e ∈ Ioc 0 δ₁, 0 < P.autonomousMomentField p e := fun e he ↦ by
    have hq_ge : |P.a| * p + 1 ≤ P.autonomousMomentField p e / e := by
      rcases he.2.eq_or_lt with rfl | hlt
      · exact hδ₁_gt.le
      · exact hδ₁_gt.le.trans (hanti he.1 hδ₁_pos hlt).le
    have hq_pos : 0 < P.autonomousMomentField p e / e := by
      linarith [abs_nonneg P.a, mul_nonneg (abs_nonneg P.a) hp0.le]
    exact (div_pos_iff.mp hq_pos).resolve_right (fun h ↦ by linarith [he.1, h.1]) |>.1
  by_cases h2 : P.α P.firstIdx = 2
  · let c₁ : ℝ := (P.diffCoeff * (p - 1) + P.b) * p
    have hc₁_pos : 0 < c₁ := by
      dsimp [c₁]; rw [diffCoeff_def]
      change 0 < ((if P.α P.firstIdx = 2 then P.η P.firstIdx else 0) * (p - 1) + P.b) * p
      rw [ite_eq_left h2]
      exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos (P.hη_pos P.firstIdx)
        (by linarith [hp.1])) P.hb) hp0
    let θ₀ : ℝ := (p - 1) / p
    have hθ₀ : θ₀ ∈ Ioo 0 1 :=
      ⟨div_pos (by linarith [hp.1]) hp0, (div_lt_one hp0).mpr (by linarith)⟩
    let δ₀ : ℝ := min δ₁ ((c₁ / (2 * (|P.a| * p + 1))) ^ p)
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (Real.rpow_pos_of_pos (by positivity) p)
    refine ⟨δ₀, hδ₀_pos, c₁ / 2, half_pos hc₁_pos, θ₀, hθ₀, fun e he ↦ ?_,
      fun ε hε e he ↦ add_pos_of_pos_of_nonneg (hpos_on e ⟨he.1, he.2.trans (min_le_left _ _)⟩) hε⟩
    rw [autonomousMomentField_def, max_eq_right he.1.le]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k * e ^ ((p + 1 - P.α k) / p) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le (Real.rpow_nonneg he.1.le _)
    have he_pow : e ^ (1 / p) ≤ c₁ / (2 * (|P.a| * p + 1)) := by
      calc e ^ (1 / p) ≤ ((c₁ / (2 * (|P.a| * p + 1))) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow he.1.le (he.2.trans (min_le_right _ _)) (one_div_pos.mpr hp0).le
        _ = c₁ / (2 * (|P.a| * p + 1)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have ha_le : |P.a| * p * e ≤ (c₁ / 2) * e ^ θ₀ := by
      have he_split : e = e ^ (1 / p) * e ^ θ₀ := by
        rw [← Real.rpow_add he.1, show 1 / p + θ₀ = 1 by dsimp [θ₀]; field_simp [hp0.ne']; ring,
          Real.rpow_one]
      have hθ₀_pos : 0 < e ^ θ₀ := Real.rpow_pos_of_pos he.1 θ₀
      have h1p_nn : 0 ≤ e ^ (1 / p) := Real.rpow_nonneg he.1.le _
      have hap1_pos : 0 < |P.a| * p + 1 := by positivity
      calc |P.a| * p * e = |P.a| * p * (e ^ (1 / p) * e ^ θ₀) := by rw [← he_split]
        _ = (|P.a| * p) * e ^ (1 / p) * e ^ θ₀ := by ring
        _ ≤ (|P.a| * p + 1) * (c₁ / (2 * (|P.a| * p + 1))) * e ^ θ₀ := by
            gcongr; linarith
        _ = (c₁ / 2) * e ^ θ₀ := by field_simp [hap1_pos.ne']
    have hneg_a : -(c₁ / 2) * e ^ θ₀ ≤ P.a * p * e := by
      have habs : -(|P.a| * p * e) ≤ P.a * p * e := by
        have h1 : -|P.a| ≤ P.a := neg_abs_le P.a
        have h2 : -|P.a| * (p * e) ≤ P.a * (p * e) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hp0 he.1).le
        linarith
      linarith
    dsimp [c₁, θ₀] at hneg_a ⊢; linarith
  · have hk₀ : P.firstIdx ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (P.hα_mem P.firstIdx).2 h2⟩
    let c₁ : ℝ := P.momentCoeff p P.firstIdx
    have hc₁_pos : 0 < c₁ := P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α P.firstIdx))
    let θ₀ : ℝ := (p + 1 - P.α P.firstIdx) / p
    have hθ₀ : θ₀ ∈ Ioo 0 1 := ⟨div_pos (by linarith [hp.1, (P.hα_mem P.firstIdx).2]) hp0,
      (div_lt_one hp0).mpr (by linarith [(P.hα_mem P.firstIdx).1])⟩
    let δ₀ : ℝ := min δ₁ ((c₁ / (2 * (|P.a| * p + 1))) ^ ((1 - θ₀)⁻¹))
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨δ₀, hδ₀_pos, c₁ / 2, half_pos hc₁_pos, θ₀, hθ₀, fun e he ↦ ?_,
      fun ε hε e he ↦ add_pos_of_pos_of_nonneg (hpos_on e ⟨he.1, he.2.trans (min_le_left _ _)⟩) hε⟩
    rw [autonomousMomentField_def, max_eq_right he.1.le]
    have hfirst_nn : 0 ≤ (P.diffCoeff * (p - 1) + P.b) * p * e ^ ((p - 1) / p) :=
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb)
        hp0.le) (Real.rpow_nonneg he.1.le _)
    have hsum_ge : c₁ * e ^ θ₀ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
        P.momentCoeff p k * e ^ ((p + 1 - P.α k) / p) := by
      dsimp [c₁, θ₀]
      exact Finset.single_le_sum
        (f := fun k : Fin P.g ↦ P.momentCoeff p k * e ^ ((p + 1 - P.α k) / p))
        (fun k _ ↦ mul_nonneg
          (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le
          (Real.rpow_nonneg he.1.le _)) hk₀
    have he_pow : e ^ (1 - θ₀) ≤ c₁ / (2 * (|P.a| * p + 1)) := by
      calc e ^ (1 - θ₀) ≤ ((c₁ / (2 * (|P.a| * p + 1))) ^ ((1 - θ₀)⁻¹)) ^ (1 - θ₀) :=
            Real.rpow_le_rpow he.1.le (he.2.trans (min_le_right _ _)) (by linarith [hθ₀.2])
        _ = c₁ / (2 * (|P.a| * p + 1)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith [hθ₀.2]),
              Real.rpow_one]
    have ha_le : |P.a| * p * e ≤ (c₁ / 2) * e ^ θ₀ := by
      have he_split : e = e ^ (1 - θ₀) * e ^ θ₀ := by
        rw [← Real.rpow_add he.1, sub_add_cancel, Real.rpow_one]
      have hθ₀_pos : 0 < e ^ θ₀ := Real.rpow_pos_of_pos he.1 θ₀
      have h1t_nn : 0 ≤ e ^ (1 - θ₀) := Real.rpow_nonneg he.1.le _
      have hap1_pos : 0 < |P.a| * p + 1 := by positivity
      calc |P.a| * p * e = |P.a| * p * (e ^ (1 - θ₀) * e ^ θ₀) := by rw [← he_split]
        _ = (|P.a| * p) * e ^ (1 - θ₀) * e ^ θ₀ := by ring
        _ ≤ (|P.a| * p + 1) * (c₁ / (2 * (|P.a| * p + 1))) * e ^ θ₀ := by
            gcongr; linarith
        _ = (c₁ / 2) * e ^ θ₀ := by field_simp [hap1_pos.ne']
    have hneg_a : -(c₁ / 2) * e ^ θ₀ ≤ P.a * p * e := by
      have habs : -(|P.a| * p * e) ≤ P.a * p * e := by
        have h1 : -|P.a| ≤ P.a := neg_abs_le P.a
        have h2 : -|P.a| * (p * e) ≤ P.a * (p * e) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hp0 he.1).le
        linarith
      linarith
    linarith

private lemma exists_perturbed_autonomous_sol (P : AgParams) {p y₀ ε : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hy₀ : 0 ≤ y₀) {δ₀ : ℝ}
    (hpos_δ₀ : ∀ e ∈ Ioc 0 δ₀, 0 < P.autonomousMomentField p e)
    (hε_pos : 0 < ε) (hε_le : ε ≤ δ₀) :
    ∃ E : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ e ↦ P.autonomousMomentField p e + ε) (y₀ + ε) E ∧
      ∀ t ≥ 0, ε ≤ E t := by
  obtain ⟨K, hK, hlip⟩ := P.lipschitz_autonomousMomentField_clamped hp hε_pos
  obtain ⟨E, hE⟩ := ODE.exists_isGlobalODESolutionIci
    (f := fun _ y ↦ P.autonomousMomentField p (max ε y) + ε) (L := fun _ ↦ K)
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by simpa [Real.norm_eq_abs] using hlip u v) (y₀ + ε)
  have hge_ε : ∀ t ≥ 0, ε ≤ E t := fun t ht ↦ by
    have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := t + 1) (K := K)
      (F := fun _ y ↦ P.autonomousMomentField p (max ε y) + ε)
      (φ₁ := fun _ ↦ ε) (φ₂ := E) (φ₁' := fun _ ↦ 0)
      (φ₂' := fun s ↦ P.autonomousMomentField p (max ε (E s)) + ε)
      hK continuousOn_const (hE.continuousOn_Icc (t + 1))
      (fun s _ ↦ hasDerivAt_const s ε) (fun s hs ↦ hE.hasDerivAt hs.1)
      (fun _ _ y₁ y₂ hy ↦ by
        have h := hlip y₁ y₂
        rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
        calc (P.autonomousMomentField p (max ε y₁) + ε) -
                (P.autonomousMomentField p (max ε y₂) + ε)
            = P.autonomousMomentField p (max ε y₁) -
                P.autonomousMomentField p (max ε y₂) := by ring
          _ ≤ |P.autonomousMomentField p (max ε y₁) -
                P.autonomousMomentField p (max ε y₂)| := le_abs_self _
          _ ≤ K * (y₁ - y₂) := h)
      (fun _ _ ↦ by
        rw [max_self]; exact (add_pos (hpos_δ₀ ε ⟨hε_pos, hε_le⟩) hε_pos).le)
      (fun _ _ ↦ le_rfl) (by rw [hE.apply_zero]; linarith)
    exact hcomp t ⟨ht, by linarith⟩
  exact ⟨E, ⟨hE.1, hE.2.1, fun t ht ↦ (hE.hasDerivWithinAt ht).congr_deriv
    (by rw [max_eq_right (hge_ε t ht)])⟩, hge_ε⟩

private lemma lt_perturbed_of_autonomous_integral_ineq (P : AgParams) {p y₀ ε : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hε_pos : 0 < ε) {w E : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : w 0 ≤ y₀)
    (hw_ineq : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      w t - w s ≤ ∫ τ in s..t, P.autonomousMomentField p (w τ))
    (hE : ODE.IsGlobalODESolutionIci (fun _ e ↦ P.autonomousMomentField p e + ε) (y₀ + ε) E) :
    ∀ t ≥ 0, w t < E t := by
  intro t ht
  by_contra hge; push Not at hge
  let S : Set ℝ := {s ∈ Icc 0 t | E s ≤ w s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
  have hS_closed : IsClosed S := by
    have hd_cont : ContinuousOn (fun s ↦ E s - w s) (Icc 0 t) :=
      (hE.continuousOn_Icc t).sub (hw_cont.mono Icc_subset_Ici_self)
    have hcl : IsClosed (Icc 0 t ∩ (fun s ↦ E s - w s) ⁻¹' Iic 0) :=
      hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_eq : S = Icc 0 t ∩ (fun s ↦ E s - w s) ⁻¹' Iic 0 := by
      ext s; simp [S]
    rwa [hS_eq]
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hs ↦ hs.1.1⟩
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by
    have : y₀ + ε ≤ w 0 := by simpa [← h0, hE.apply_zero] using htStar_mem.2
    linarith
  have hlt_before : ∀ s ∈ Ico 0 tStar, w s < E s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact hs.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hle⟩)
  have hEq_star : w tStar = E tStar := by
    refine le_antisymm ?_ htStar_mem.2
    have hlim_w : Tendsto w (𝓝[<] tStar) (𝓝 (w tStar)) :=
      ((hw_cont tStar htStar_mem.1.1).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ici_mem_nhds htStar_pos))).tendsto
    have hlim_E : Tendsto E (𝓝[<] tStar) (𝓝 (E tStar)) :=
      ((hE.continuousOn tStar htStar_mem.1.1).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ici_mem_nhds htStar_pos))).tendsto
    exact le_of_tendsto_of_tendsto hlim_w hlim_E
      (eventually_of_mem (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦ (hlt_before s ⟨hs.1.le, hs.2⟩).le)
  let Ψ := P.autonomousMomentField p
  have hΨ_cont := P.continuous_autonomousMomentField hp
  have hc_w : ContinuousWithinAt (fun s ↦ Ψ (w s)) (Icc 0 tStar) tStar :=
    hΨ_cont.continuousAt.comp_continuousWithinAt
      ((hw_cont tStar htStar_mem.1.1).mono Icc_subset_Ici_self)
  have hc_E : ContinuousWithinAt (fun s ↦ Ψ (E s)) (Icc 0 tStar) tStar :=
    hΨ_cont.continuousAt.comp_continuousWithinAt
      (hE.continuousOn_Icc tStar tStar ⟨htStar_pos.le, le_rfl⟩)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousWithinAt_iff.mp hc_w (ε / 3) (by positivity)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousWithinAt_iff.mp hc_E (ε / 3) (by positivity)
  let s₀ : ℝ := max (tStar / 2) (tStar - min r₁ r₂ / 2)
  have hs₀_pos : 0 < s₀ := lt_max_of_lt_left (half_pos htStar_pos)
  have hs₀_lt : s₀ < tStar := max_lt (half_lt_self htStar_pos)
    (by linarith [lt_min hr₁_pos hr₂_pos])
  have hw_upper : w tStar - w s₀ ≤ (Ψ (E tStar) + ε / 3) * (tStar - s₀) := by
    calc w tStar - w s₀ ≤ ∫ τ in s₀..tStar, Ψ (w τ) := hw_ineq hs₀_pos.le hs₀_lt.le
      _ ≤ ∫ _ in s₀..tStar, (Ψ (E tStar) + ε / 3) := by
          have hw_s₀t : ContinuousOn (fun τ ↦ Ψ (w τ)) (Icc s₀ tStar) :=
            hΨ_cont.comp_continuousOn (hw_cont.mono fun _ h ↦ hs₀_pos.le.trans h.1)
          refine intervalIntegral.integral_mono_on hs₀_lt.le
            (hw_s₀t.intervalIntegrable_of_Icc hs₀_lt.le) intervalIntegrable_const fun τ hτ ↦ ?_
          have hd : dist τ tStar < r₁ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
            have : tStar - min r₁ r₂ / 2 ≤ s₀ := le_max_right _ _
            linarith [min_le_left r₁ r₂, hτ.1, hr₁_pos]
          have h := hr₁ ⟨hs₀_pos.le.trans hτ.1, hτ.2⟩ hd
          rw [Real.dist_eq, abs_lt, hEq_star] at h; linarith
      _ = (Ψ (E tStar) + ε / 3) * (tStar - s₀) := by simp; ring
  have hE_lower : (Ψ (E tStar) + 2 * ε / 3) * (tStar - s₀) ≤ E tStar - E s₀ := by
    have hE_eq : E tStar - E s₀ = ∫ τ in s₀..tStar, (Ψ (E τ) + ε) := by
      have ht1 := hE.eq_add_intervalIntegral
        ((hΨ_cont.comp_continuousOn hE.continuousOn).add continuousOn_const) htStar_pos.le
      have hs1 := hE.eq_add_intervalIntegral
        ((hΨ_cont.comp_continuousOn hE.continuousOn).add continuousOn_const) hs₀_pos.le
      rw [ht1, hs1, add_sub_add_left_eq_sub]
      have hE_0s₀ : ContinuousOn (fun τ ↦ Ψ (E τ) + ε) (Icc 0 s₀) :=
        ((hΨ_cont.comp_continuousOn (hE.continuousOn_Icc tStar)).add
          continuousOn_const).mono (Icc_subset_Icc_right hs₀_lt.le)
      have hE_s₀t : ContinuousOn (fun τ ↦ Ψ (E τ) + ε) (Icc s₀ tStar) :=
        ((hΨ_cont.comp_continuousOn (hE.continuousOn_Icc tStar)).add
          continuousOn_const).mono (Icc_subset_Icc_left hs₀_pos.le)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hE_0s₀.intervalIntegrable_of_Icc (μ := volume) hs₀_pos.le)
        (hE_s₀t.intervalIntegrable_of_Icc (μ := volume) hs₀_lt.le)
      have hadj' : (∫ τ in (0 : ℝ)..s₀, (Ψ (E τ) + ε)) +
          (∫ τ in s₀..tStar, (Ψ (E τ) + ε)) = ∫ τ in (0 : ℝ)..tStar, (Ψ (E τ) + ε) := hadj
      dsimp only [Ψ] at hadj' ⊢
      linarith
    rw [hE_eq]
    calc (Ψ (E tStar) + 2 * ε / 3) * (tStar - s₀)
        = ∫ _ in s₀..tStar, (Ψ (E tStar) + 2 * ε / 3) := by simp; ring
      _ ≤ ∫ τ in s₀..tStar, (Ψ (E τ) + ε) := by
          refine intervalIntegral.integral_mono_on hs₀_lt.le intervalIntegrable_const
            (((hΨ_cont.comp_continuousOn (hE.continuousOn_Icc tStar)).add continuousOn_const).mono
              (Icc_subset_Icc_left hs₀_pos.le) |>.intervalIntegrable_of_Icc hs₀_lt.le) fun τ hτ ↦ ?_
          have hd : dist τ tStar < r₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
            have : tStar - min r₁ r₂ / 2 ≤ s₀ := le_max_right _ _
            linarith [min_le_right r₁ r₂, hτ.1, hr₂_pos]
          have h := hr₂ ⟨hs₀_pos.le.trans hτ.1, hτ.2⟩ hd
          rw [Real.dist_eq, abs_lt] at h; linarith
  have hlt_s₀ : w s₀ < E s₀ := hlt_before s₀ ⟨hs₀_pos.le, hs₀_lt⟩
  nlinarith [sub_pos.mpr hs₀_lt]

private lemma exists_pos_and_dominated_momentODESolution (P : AgParams) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ I_p : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p ∧
      (∀ t > 0, 0 < I_p t) ∧
      (0 < r₀ → ∀ t ≥ 0, 0 < I_p t) ∧
      (∀ J : ℝ → ℝ, ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) J →
        (∀ t > 0, 0 < J t) → EqOn J I_p (Ici 0)) ∧
      (∀ w : ℝ → ℝ, ContinuousOn w (Ici 0) → w 0 ≤ r₀ ^ p →
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          w t - w s ≤ ∫ τ in s..t, P.autonomousMomentField p (w τ)) →
        ∀ t ≥ 0, w t ≤ Real.exp (P.a * p * t) * I_p t) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hy₀ : 0 ≤ r₀ ^ p := Real.rpow_nonneg hr₀ p
  obtain ⟨δ₀, hδ₀_pos, c₀, hc₀_pos, θ₀, hθ₀, hsub_lb, _⟩ := P.exists_sublinear_lower_bound hp
  have hpos_δ₀ : ∀ e ∈ Ioc 0 δ₀, 0 < P.autonomousMomentField p e := fun e he ↦
    (mul_pos hc₀_pos (Real.rpow_pos_of_pos he.1 θ₀)).trans_le (hsub_lb e he)
  let εSeq : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ div_pos hδ₀_pos (by positivity)
  have hε_le : ∀ n : ℕ, εSeq n ≤ δ₀ := fun n ↦
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose ESeq hESeq_sol hESeq_ge using fun n ↦
    P.exists_perturbed_autonomous_sol hp hy₀ hpos_δ₀ (hε_pos n) (hε_le n)
  let Ψ := P.autonomousMomentField p
  have hΨ_cont := P.continuous_autonomousMomentField hp
  have hESeq_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t ≥ 0, ESeq n t ≤ ESeq m t := fun m n hmn t ht ↦ by
    rcases hmn.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hε_lt : εSeq n < εSeq m :=
        div_lt_div_of_pos_left hδ₀_pos (by positivity)
          (by exact_mod_cast Nat.add_lt_add_right hlt 2)
      obtain ⟨K, hK, hlip⟩ := P.lipschitz_autonomousMomentField_clamped hp (hε_pos n)
      have hlt_t := ODE.ode_comparison_lt_of_lt (a := 0) (b := t + 1) (K := K)
        (F := fun _ y ↦ Ψ (max (εSeq n) y) + εSeq m)
        (φ₁ := ESeq n) (φ₂ := ESeq m)
        (φ₁' := fun s ↦ Ψ (ESeq n s) + εSeq n)
        (φ₂' := fun s ↦ Ψ (ESeq m s) + εSeq m)
        hK ((hESeq_sol n).continuousOn_Icc (t + 1)) ((hESeq_sol m).continuousOn_Icc (t + 1))
        (fun s hs ↦ (hESeq_sol n).hasDerivAt hs.1) (fun s hs ↦ (hESeq_sol m).hasDerivAt hs.1)
        (fun _ _ u v ↦ by simpa using hlip u v)
        (fun s hs ↦ by rw [max_eq_right (hESeq_ge n s hs.1.le)]; linarith)
        (fun s hs ↦ by rw [max_eq_right (hε_lt.le.trans (hESeq_ge m s hs.1.le))])
        (by rw [(hESeq_sol n).apply_zero, (hESeq_sol m).apply_zero]; linarith)
      exact (hlt_t t ⟨ht, by linarith⟩).le
  let u : ℝ → ℝ := fun t ↦
    if 0 ≤ t then min δ₀ (((1 - θ₀) * c₀ * t) ^ ((1 - θ₀)⁻¹)) else 0
  have hu_pos : ∀ t > 0, 0 < u t := fun t ht ↦ by
    dsimp only [u]; rw [ite_eq_left ht.le]
    exact lt_min hδ₀_pos
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (by linarith [hθ₀.2]) hc₀_pos) ht) _)
  have hu_cont : ContinuousOn u (Ici 0) := by
    refine ContinuousOn.congr (f := fun t ↦ min δ₀ (((1 - θ₀) * c₀ * t) ^ ((1 - θ₀)⁻¹))) ?_
      fun t ht ↦ ite_eq_left ht
    exact continuousOn_const.inf ((continuousOn_id.const_mul _).rpow_const
      fun _ _ ↦ Or.inr (inv_pos.mpr (by linarith [hθ₀.2])).le)
  have hu_ineq : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → u t - u s ≤ ∫ τ in s..t, Ψ (u τ) := by
    intro s t hs hst
    let g : ℝ → ℝ := fun τ ↦ ((1 - θ₀) * c₀ * max 0 τ) ^ ((1 - θ₀)⁻¹)
    have hg_deriv : ∀ τ > 0, HasDerivAt g (c₀ * (g τ) ^ θ₀) τ := fun τ hτ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 - θ₀) * c₀ * x) ((1 - θ₀) * c₀) τ :=
        ((hasDerivAt_id τ).const_mul ((1 - θ₀) * c₀)).congr_deriv (by simp)
      have hpos_in : 0 < (1 - θ₀) * c₀ * τ := mul_pos (mul_pos (by linarith [hθ₀.2]) hc₀_pos) hτ
      have hd0 : HasDerivAt (fun x : ℝ ↦ ((1 - θ₀) * c₀ * x) ^ ((1 - θ₀)⁻¹))
          (((1 - θ₀) * c₀) * ((1 - θ₀)⁻¹) * ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹ - 1)) τ :=
        hlin.rpow_const (Or.inl hpos_in.ne')
      have hd : HasDerivAt g
          (((1 - θ₀) * c₀) * ((1 - θ₀)⁻¹) * ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹ - 1)) τ :=
        hd0.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hτ) fun x (hx : 0 < x) ↦ by
          dsimp only [g]; rw [max_eq_right hx.le])
      refine hd.congr_deriv ?_
      have h1 : 1 - θ₀ ≠ 0 := by linarith [hθ₀.2]
      have hpow : ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹ - 1) = (g τ) ^ θ₀ := by
        dsimp [g]; rw [max_eq_right hτ.le, ← Real.rpow_mul hpos_in.le]
        congr 1; field_simp [h1]; ring
      rw [hpow]; field_simp [h1]
    let τStar : ℝ := δ₀ ^ (1 - θ₀) / ((1 - θ₀) * c₀)
    have hτStar_pos : 0 < τStar :=
      div_pos (Real.rpow_pos_of_pos hδ₀_pos _) (mul_pos (by linarith [hθ₀.2]) hc₀_pos)
    have hu_eq_g : ∀ τ ∈ Icc (0 : ℝ) τStar, u τ = g τ := fun τ hτ ↦ by
      dsimp only [u]; rw [ite_eq_left hτ.1]
      have hle : (1 - θ₀) * c₀ * τ ≤ δ₀ ^ (1 - θ₀) := by
        have hc_pos : 0 < (1 - θ₀) * c₀ := mul_pos (by linarith [hθ₀.2]) hc₀_pos
        have hm := mul_le_mul_of_nonneg_left hτ.2 hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at hm
      have hle_δ : ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹) ≤ δ₀ := by
        calc ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹)
            ≤ (δ₀ ^ (1 - θ₀)) ^ ((1 - θ₀)⁻¹) :=
              Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by linarith [hθ₀.2]) hc₀_pos.le) hτ.1) hle
                (inv_pos.mpr (by linarith [hθ₀.2])).le
          _ = δ₀ := by
              rw [← Real.rpow_mul hδ₀_pos.le, mul_inv_cancel₀ (by linarith [hθ₀.2]), Real.rpow_one]
      rw [min_eq_right hle_δ]
      dsimp [g]; rw [max_eq_right hτ.1]
    have hu_eq_δ : ∀ τ ≥ τStar, u τ = δ₀ := fun τ hτ ↦ by
      dsimp only [u]; rw [ite_eq_left (hτStar_pos.le.trans hτ), min_eq_left]
      have hge : δ₀ ^ (1 - θ₀) ≤ (1 - θ₀) * c₀ * τ := by
        have hc_pos : 0 < (1 - θ₀) * c₀ := mul_pos (by linarith [hθ₀.2]) hc₀_pos
        have hm := mul_le_mul_of_nonneg_left hτ hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at hm
      calc δ₀ = (δ₀ ^ (1 - θ₀)) ^ ((1 - θ₀)⁻¹) := by
            rw [← Real.rpow_mul hδ₀_pos.le, mul_inv_cancel₀ (by linarith [hθ₀.2]), Real.rpow_one]
        _ ≤ ((1 - θ₀) * c₀ * τ) ^ ((1 - θ₀)⁻¹) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hδ₀_pos.le _) hge
              (inv_pos.mpr (by linarith [hθ₀.2])).le
    have hΨ_nn : ∀ τ ≥ 0, 0 ≤ Ψ (u τ) := fun τ hτ ↦ by
      rcases hτ.eq_or_lt with rfl | hpos
      · have hu0 : u 0 = 0 := by
          dsimp only [u]; rw [ite_eq_left le_rfl, mul_zero,
            Real.zero_rpow (inv_pos.mpr (by linarith [hθ₀.2])).ne', min_eq_right hδ₀_pos.le]
        rw [hu0]; exact (P.autonomousMomentField_zero_right hp).ge
      · refine (hpos_δ₀ (u τ) ⟨hu_pos τ hpos, ?_⟩).le
        dsimp only [u]; rw [ite_eq_left hpos.le]; exact min_le_left _ _
    have hsub_seg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ τStar →
        u b - u a ≤ ∫ τ in a..b, Ψ (u τ) := fun a b ha hab hb ↦ by
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      have hg_cont : ContinuousOn g (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact (((Continuous.continuousOn (by fun_prop : Continuous (fun τ : ℝ ↦ max 0 τ))).const_mul
          _)).rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr (by linarith [hθ₀.2])).le
      have hftc : ∫ τ in a..b, c₀ * (g τ) ^ θ₀ = g b - g a :=
        integral_eq_sub_of_hasDeriv_right hg_cont
          (fun τ hτ ↦ by
            rw [min_eq_left hab, max_eq_right hab] at hτ
            exact (hg_deriv τ (ha.trans_lt hτ.1)).hasDerivWithinAt)
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hab]
            exact ((hg_cont.mono (by rw [uIcc_of_le hab])).rpow_const fun _ _ ↦
              Or.inr hθ₀.1.le).const_mul c₀))
      rw [hu_eq_g b ⟨ha.trans hab, hb⟩, hu_eq_g a ⟨ha, hab.trans hb⟩, ← hftc]
      have hΨ_u_cont : ContinuousOn (fun τ ↦ Ψ (u τ)) (Icc a b) :=
        hΨ_cont.comp_continuousOn (hu_cont.mono fun _ h ↦ ha.trans h.1)
      refine intervalIntegral.integral_mono_on hab
        (ContinuousOn.intervalIntegrable_of_Icc hab
          (((hg_cont.mono (by rw [uIcc_of_le hab])).rpow_const fun _ _ ↦
            Or.inr hθ₀.1.le).const_mul c₀))
        (hΨ_u_cont.intervalIntegrable_of_Icc hab)
        fun τ hτ ↦ ?_
      rcases (ha.trans hτ.1).eq_or_lt with h0 | hpos
      · have hg0 : g τ = 0 := by
          dsimp [g]; rw [← h0, max_self, mul_zero,
            Real.zero_rpow (inv_pos.mpr (by linarith [hθ₀.2])).ne']
        have hu0 : u τ = 0 := by rw [hu_eq_g τ ⟨ha.trans hτ.1, hτ.2.trans hb⟩, hg0]
        rw [hg0, Real.zero_rpow hθ₀.1.ne', mul_zero, hu0]
        exact (P.autonomousMomentField_zero_right hp).ge
      · rw [← hu_eq_g τ ⟨ha.trans hτ.1, hτ.2.trans hb⟩]
        refine hsub_lb (u τ) ⟨hu_pos τ hpos, ?_⟩
        dsimp only [u]; rw [ite_eq_left hpos.le]; exact min_le_left _ _
    rcases le_total t τStar with ht_le | ht_ge
    · exact hsub_seg hs hst ht_le
    · rcases le_total τStar s with hs_ge | hs_le
      · rw [hu_eq_δ t ht_ge, hu_eq_δ s hs_ge, sub_self]
        exact intervalIntegral.integral_nonneg hst fun τ hτ ↦ hΨ_nn τ (hs.trans hτ.1)
      · have h1 := hsub_seg hs hs_le le_rfl
        have h2 : 0 ≤ ∫ τ in τStar..t, Ψ (u τ) :=
          intervalIntegral.integral_nonneg ht_ge fun τ hτ ↦ hΨ_nn τ (hτStar_pos.le.trans hτ.1)
        have hu_sτ : ContinuousOn (fun τ ↦ Ψ (u τ)) (Icc s τStar) :=
          hΨ_cont.comp_continuousOn (hu_cont.mono fun _ h ↦ hs.trans h.1)
        have hu_τt : ContinuousOn (fun τ ↦ Ψ (u τ)) (Icc τStar t) :=
          hΨ_cont.comp_continuousOn (hu_cont.mono fun _ h ↦ hτStar_pos.le.trans h.1)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hu_sτ.intervalIntegrable_of_Icc (μ := volume) hs_le)
          (hu_τt.intervalIntegrable_of_Icc (μ := volume) ht_ge)
        have hadj' : (∫ τ in s..τStar, Ψ (u τ)) + ∫ τ in τStar..t, Ψ (u τ) =
            ∫ τ in s..t, Ψ (u τ) := hadj
        dsimp only [Ψ] at hadj' ⊢
        rw [hu_eq_δ t ht_ge, ← hu_eq_δ τStar le_rfl]
        linarith
  have hu_le_ESeq : ∀ n, ∀ t ≥ 0, u t ≤ ESeq n t := fun n t ht ↦
    (P.lt_perturbed_of_autonomous_integral_ineq hp (hε_pos n) hu_cont
      (by
        dsimp only [u]; rw [ite_eq_left le_rfl, mul_zero,
          Real.zero_rpow (inv_pos.mpr (by linarith [hθ₀.2])).ne', min_eq_right hδ₀_pos.le]
        exact hy₀) hu_ineq (hESeq_sol n) t ht).le
  let Emax : ℝ → ℝ := fun t ↦ if 0 ≤ t then ⨅ n : ℕ, ESeq n t else r₀ ^ p
  have hEmax_bdd : ∀ t ≥ 0, BddBelow (range fun n ↦ ESeq n t) := fun t ht ↦
    ⟨u t, by rintro _ ⟨n, rfl⟩; exact hu_le_ESeq n t ht⟩
  have hESeq_tendsto : ∀ t ≥ 0, Tendsto (fun n ↦ ESeq n t) atTop (𝓝 (Emax t)) := fun t ht ↦ by
    rw [show Emax t = ⨅ n : ℕ, ESeq n t from ite_eq_left ht]
    exact tendsto_atTop_ciInf (fun m n hmn ↦ hESeq_anti hmn t ht) (hEmax_bdd t ht)
  have hu_le_Emax : ∀ t ≥ 0, u t ≤ Emax t := fun t ht ↦ by
    rw [show Emax t = ⨅ n : ℕ, ESeq n t from ite_eq_left ht]
    exact le_ciInf fun n ↦ hu_le_ESeq n t ht
  have hEmax_cont : ContinuousOn Emax (Ici 0) := by
    intro t₀ ht₀
    let T : ℝ := t₀ + 1
    have hT : 0 ≤ T := by dsimp [T]; linarith [Set.mem_Ici.mp ht₀]
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hESeq_sol 0).continuousOn_Icc T)
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨ_cont.continuousOn (s := Icc 0 (max M₀ 0 + 1)))
    let C : ℝ := max L₀ 0 + δ₀ + 1
    have hC_pos : 0 < C := by positivity
    have hESeq_lip : ∀ n, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
        |ESeq n x - ESeq n y| ≤ C * |x - y| := fun n x hx y hy ↦ by
      wlog hxy : x ≤ y generalizing x y
      · rw [abs_sub_comm, abs_sub_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
      have hderiv_bdd : ∀ τ ∈ Icc x y, |Ψ (ESeq n τ) + εSeq n| ≤ C := fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hx.1.trans hτ.1, hτ.2.trans hy.2⟩
        have hEn_le : ESeq n τ ≤ max M₀ 0 + 1 := by
          have h0_le : ESeq n τ ≤ ESeq 0 τ := hESeq_anti (Nat.zero_le n) τ hτT.1
          have hM : |ESeq 0 τ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ τ hτT
          linarith [le_abs_self (ESeq 0 τ), le_max_left M₀ 0]
        have hEn_nn : 0 ≤ ESeq n τ := (hε_pos n).le.trans (hESeq_ge n τ hτT.1)
        have hΨ_le : |Ψ (ESeq n τ)| ≤ L₀ := by
          simpa [Real.norm_eq_abs] using hL₀ (ESeq n τ) ⟨hEn_nn, hEn_le⟩
        have hε_le' : |εSeq n| ≤ δ₀ := by rw [abs_of_pos (hε_pos n)]; exact hε_le n
        calc |Ψ (ESeq n τ) + εSeq n| ≤ |Ψ (ESeq n τ)| + |εSeq n| := abs_add_le _ _
          _ ≤ L₀ + δ₀ := add_le_add hΨ_le hε_le'
          _ ≤ C := by dsimp [C]; linarith [le_max_left L₀ 0]
      have hftc : ESeq n y - ESeq n x = ∫ τ in x..y, (Ψ (ESeq n τ) + εSeq n) := by
        have hy1 := (hESeq_sol n).eq_add_intervalIntegral
          ((hΨ_cont.comp_continuousOn (hESeq_sol n).continuousOn).add continuousOn_const) hy.1
        have hx1 := (hESeq_sol n).eq_add_intervalIntegral
          ((hΨ_cont.comp_continuousOn (hESeq_sol n).continuousOn).add continuousOn_const) hx.1
        have hE0x : ContinuousOn (fun τ ↦ Ψ (ESeq n τ) + εSeq n) (Icc 0 x) :=
          ((hΨ_cont.comp_continuousOn ((hESeq_sol n).continuousOn_Icc y)).add
            continuousOn_const).mono (Icc_subset_Icc_right hxy)
        have hExy : ContinuousOn (fun τ ↦ Ψ (ESeq n τ) + εSeq n) (Icc x y) :=
          ((hΨ_cont.comp_continuousOn ((hESeq_sol n).continuousOn_Icc y)).add
            continuousOn_const).mono (Icc_subset_Icc_left hx.1)
        have hadj : (∫ τ in (0 : ℝ)..x, (Ψ (ESeq n τ) + εSeq n)) +
            (∫ τ in x..y, (Ψ (ESeq n τ) + εSeq n)) =
            ∫ τ in (0 : ℝ)..y, (Ψ (ESeq n τ) + εSeq n) :=
          intervalIntegral.integral_add_adjacent_intervals
            (hE0x.intervalIntegrable_of_Icc hx.1) (hExy.intervalIntegrable_of_Icc hxy)
        have hy1' : ESeq n y = (r₀ ^ p + εSeq n) + ∫ τ in (0 : ℝ)..y, (Ψ (ESeq n τ) + εSeq n) :=
          hy1
        have hx1' : ESeq n x = (r₀ ^ p + εSeq n) + ∫ τ in (0 : ℝ)..x, (Ψ (ESeq n τ) + εSeq n) :=
          hx1
        linarith
      rw [abs_sub_comm, hftc, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
        ← Real.norm_eq_abs]
      calc ‖∫ τ in x..y, (Ψ (ESeq n τ) + εSeq n)‖
          ≤ C * |y - x| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [uIoc_of_le hxy] at hτ
            simpa [Real.norm_eq_abs] using hderiv_bdd τ ⟨hτ.1.le, hτ.2⟩
        _ = C * (y - x) := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hEmax_lip : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |Emax x - Emax y| ≤ C * |x - y| :=
      fun x hx y hy ↦ le_of_tendsto_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp
          ((hESeq_tendsto x hx.1).sub (hESeq_tendsto y hy.1)))
        tendsto_const_nhds (Eventually.of_forall fun n ↦ hESeq_lip n x hx y hy)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (2 * C)), lt_min one_pos (div_pos hε (by positivity)), fun x hx hdist ↦ ?_⟩
    have hxT : x ∈ Icc 0 T := by
      rw [Real.dist_eq] at hdist
      exact ⟨hx, by dsimp [T]; linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).2]⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |Emax x - Emax t₀| ≤ C * |x - t₀| := hEmax_lip x hxT t₀ ⟨ht₀, by dsimp [T]; linarith⟩
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  have hEmax_int : ∀ t ∈ Ici 0, Emax t = r₀ ^ p + ∫ τ in (0 : ℝ)..t, Ψ (Emax τ) := fun t ht ↦ by
    obtain ⟨M₀, hM₀⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn ((hESeq_sol 0).continuousOn_Icc t)
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨ_cont.continuousOn (s := Icc 0 (max M₀ 0 + 1)))
    have hε_lim : Tendsto εSeq atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hint_lim : Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..t, (Ψ (ESeq n τ) + εSeq n)) atTop
        (𝓝 (∫ τ in (0 : ℝ)..t, Ψ (Emax τ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max L₀ 0 + δ₀) (Eventually.of_forall fun n ↦
          (((hΨ_cont.comp_continuousOn ((hESeq_sol n).continuousOn_Icc t)).add
            continuousOn_const).mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self))
            |>.aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun τ hτ ↦ ?_)
        intervalIntegrable_const (Eventually.of_forall fun τ hτ ↦ ?_)
      · rw [uIoc_of_le ht] at hτ
        have h0_le : ESeq n τ ≤ ESeq 0 τ := hESeq_anti (Nat.zero_le n) τ hτ.1.le
        have hM : |ESeq 0 τ| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ τ ⟨hτ.1.le, hτ.2⟩
        have hEn_nn : 0 ≤ ESeq n τ := (hε_pos n).le.trans (hESeq_ge n τ hτ.1.le)
        have hΨ_le : |Ψ (ESeq n τ)| ≤ L₀ := by
          simpa [Real.norm_eq_abs] using
            hL₀ (ESeq n τ) ⟨hEn_nn, by linarith [le_abs_self (ESeq 0 τ), le_max_left M₀ 0]⟩
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (hΨ_le.trans (le_max_left L₀ 0))
          (by rw [abs_of_pos (hε_pos n)]; exact hε_le n))
      · rw [uIoc_of_le ht] at hτ
        simpa using (hΨ_cont.continuousAt.tendsto.comp (hESeq_tendsto τ hτ.1.le)).add hε_lim
    have hrhs_lim : Tendsto (fun n ↦ (r₀ ^ p + εSeq n) + ∫ τ in (0 : ℝ)..t, (Ψ (ESeq n τ) + εSeq n))
        atTop (𝓝 (r₀ ^ p + ∫ τ in (0 : ℝ)..t, Ψ (Emax τ))) := by
      simpa using (tendsto_const_nhds.add hε_lim).add hint_lim
    exact tendsto_nhds_unique (hESeq_tendsto t ht) (hrhs_lim.congr fun n ↦
      ((hESeq_sol n).eq_add_intervalIntegral
        ((hΨ_cont.comp_continuousOn (hESeq_sol n).continuousOn).add continuousOn_const) ht).symm)
  have hEmax_sol : ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ e) (r₀ ^ p) Emax :=
    ODE.isGlobalODESolutionIci_of_eq_add_intervalIntegral hEmax_cont
      (hΨ_cont.comp_continuousOn hEmax_cont) hEmax_int
  let I_p : ℝ → ℝ := fun t ↦ Real.exp (-(P.a * p) * t) * Emax t
  have hu_nn : ∀ t ≥ 0, 0 ≤ u t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hpos
    · dsimp only [u]; rw [ite_eq_left le_rfl, mul_zero,
        Real.zero_rpow (inv_pos.mpr (by linarith [hθ₀.2])).ne', min_eq_right hδ₀_pos.le]
    · exact (hu_pos t hpos).le
  have hIp_nn : ∀ t ≥ 0, 0 ≤ I_p t := fun t ht ↦
    mul_nonneg (Real.exp_nonneg _) ((hu_nn t ht).trans (hu_le_Emax t ht))
  have hIp_sol : ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p := by
    refine (P.isGlobalODESolutionIci_autonomous_iff hp hIp_nn).mpr ?_
    have hE_eq : (fun t ↦ Real.exp (P.a * p * t) * I_p t) = Emax := funext fun s ↦ by
      dsimp [I_p]; rw [← mul_assoc, ← Real.exp_add]; simp
    simpa [hE_eq] using hEmax_sol
  have hIp_pos : ∀ t > 0, 0 < I_p t := fun t ht ↦
    mul_pos (Real.exp_pos _) ((hu_pos t ht).trans_le (hu_le_Emax t ht.le))
  have hIp_pos_r₀ : 0 < r₀ → ∀ t ≥ 0, 0 < I_p t := fun hr₀_pos t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hIp_sol.apply_zero]; exact Real.rpow_pos_of_pos hr₀_pos p
    · exact hIp_pos t ht_pos
  have hdom : ∀ w : ℝ → ℝ, ContinuousOn w (Ici 0) → w 0 ≤ r₀ ^ p →
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → w t - w s ≤ ∫ τ in s..t, Ψ (w τ)) →
      ∀ t ≥ 0, w t ≤ Real.exp (P.a * p * t) * I_p t := fun w hw_cont hw0 hw_ineq t ht ↦ by
    have hE_eq : Real.exp (P.a * p * t) * I_p t = Emax t := by
      dsimp [I_p]; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hE_eq]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hESeq_tendsto t ht)
      (Eventually.of_forall fun n ↦
        (P.lt_perturbed_of_autonomous_integral_ineq hp (hε_pos n) hw_cont hw0 hw_ineq
          (hESeq_sol n) t ht).le)
  refine ⟨I_p, hIp_sol, hIp_pos, hIp_pos_r₀, fun J hJ hJ_pos ↦ ?_, hdom⟩
  have hJ_nn : ∀ t ≥ 0, 0 ≤ J t := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by rw [← h, hJ.apply_zero]; exact hy₀) fun h ↦ (hJ_pos t h).le
  let EJ : ℝ → ℝ := fun t ↦ Real.exp (P.a * p * t) * J t
  have hEJ_sol : ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ e) (r₀ ^ p) EJ :=
    (P.isGlobalODESolutionIci_autonomous_iff hp hJ_nn).mp hJ
  have hEJ_pos : ∀ t > 0, 0 < EJ t := fun t ht ↦ mul_pos (Real.exp_pos _) (hJ_pos t ht)
  have hEJ_le_Emax : ∀ t ≥ 0, EJ t ≤ Emax t := fun t ht ↦ by
    rw [show Emax t = ⨅ n : ℕ, ESeq n t from ite_eq_left ht]
    refine le_ciInf fun n ↦ (P.lt_perturbed_of_autonomous_integral_ineq hp (hε_pos n)
      hEJ_sol.continuousOn (by rw [hEJ_sol.apply_zero]) (fun s₁ s₂ hs₁ hs₁₂ ↦ ?_)
      (hESeq_sol n) t ht).le
    have ht1 := hEJ_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hEJ_sol.continuousOn)
      (hs₁.trans hs₁₂)
    have hs1 := hEJ_sol.eq_add_intervalIntegral (hΨ_cont.comp_continuousOn hEJ_sol.continuousOn) hs₁
    have hEJ_0s₁ : ContinuousOn (fun τ ↦ Ψ (EJ τ)) (Icc 0 s₁) :=
      (hΨ_cont.comp_continuousOn (hEJ_sol.continuousOn_Icc s₂)).mono (Icc_subset_Icc_right hs₁₂)
    have hEJ_s₁s₂ : ContinuousOn (fun τ ↦ Ψ (EJ τ)) (Icc s₁ s₂) :=
      (hΨ_cont.comp_continuousOn (hEJ_sol.continuousOn_Icc s₂)).mono (Icc_subset_Icc_left hs₁)
    have hadj : (∫ τ in (0 : ℝ)..s₁, Ψ (EJ τ)) + (∫ τ in s₁..s₂, Ψ (EJ τ)) =
        ∫ τ in (0 : ℝ)..s₂, Ψ (EJ τ) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hEJ_0s₁.intervalIntegrable_of_Icc hs₁) (hEJ_s₁s₂.intervalIntegrable_of_Icc hs₁₂)
    have ht1' : EJ s₂ = r₀ ^ p + ∫ τ in (0 : ℝ)..s₂, Ψ (EJ τ) := ht1
    have hs1' : EJ s₁ = r₀ ^ p + ∫ τ in (0 : ℝ)..s₁, Ψ (EJ τ) := hs1
    change EJ s₂ - EJ s₁ ≤ ∫ τ in s₁..s₂, Ψ (EJ τ)
    linarith
  have huniq_from : ∀ {τ : ℝ}, 0 ≤ τ → 0 < EJ τ → EJ τ = Emax τ → ∀ t ≥ τ, EJ t = Emax t := by
    intro τ hτ hEJτ hEqτ t ht
    let δ_min : ℝ := min (EJ τ) δ₀ / 2
    have hδ_min_pos : 0 < δ_min := half_pos (lt_min hEJτ hδ₀_pos)
    have hstay : ∀ {Y : ℝ → ℝ}, ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ e) (r₀ ^ p) Y →
        Y τ = EJ τ → ∀ s ≥ τ, δ_min ≤ Y s := by
      intro Y hY hYτ s hs
      by_contra hlt; push Not at hlt
      let S : Set ℝ := {r ∈ Icc τ s | Y r ≤ δ_min}
      have hS_ne : S.Nonempty := ⟨s, ⟨hs, le_rfl⟩, hlt.le⟩
      have hS_closed : IsClosed S := by
        have hsub : ContinuousOn Y (Icc τ s) :=
          (hY.continuousOn_Icc s).mono (Icc_subset_Icc_left hτ)
        have hcl := hsub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := δ_min))
        have hS_eq : S = Icc τ s ∩ Y ⁻¹' Iic δ_min := by ext r; simp [S]
        rw [hS_eq]
        exact hcl
      let rStar : ℝ := sInf S
      have hrStar_mem : rStar ∈ S := hS_closed.csInf_mem hS_ne ⟨τ, fun _ hr ↦ hr.1.1⟩
      have hrStar_gt : τ < rStar := lt_of_le_of_ne hrStar_mem.1.1 fun hEq ↦ by
        have : EJ τ ≤ δ_min := by simpa [← hEq, hYτ] using hrStar_mem.2
        dsimp [δ_min] at this; linarith [min_le_left (EJ τ) δ₀]
      have hY_eq : Y rStar = δ_min := le_antisymm hrStar_mem.2 (by
        have hlim : Tendsto Y (𝓝[<] rStar) (𝓝 (Y rStar)) :=
          ((hY.continuousOn rStar (hτ.trans hrStar_gt.le)).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ici_mem_nhds (hτ.trans_lt hrStar_gt)))).tendsto
        refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hrStar_gt) fun r hr ↦ ?_)
        by_contra hle'; push Not at hle'
        have hmem_S : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hrStar_mem.1.2⟩, hle'.le⟩
        exact hr.2.not_ge (csInf_le ⟨τ, fun _ h ↦ h.1.1⟩ hmem_S))
      have hd_pos : 0 < Ψ (Y rStar) := by
        rw [hY_eq]
        exact hpos_δ₀ δ_min ⟨hδ_min_pos, by dsimp [δ_min]; linarith [min_le_right (EJ τ) δ₀]⟩
      have hd_at := hY.hasDerivAt (hτ.trans_lt hrStar_gt)
      have hev := ((hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono _ (fun x (hx : x ∈ Iio rStar) ↦ ne_of_lt hx))).eventually
          (Ioi_mem_nhds hd_pos)
      obtain ⟨r', hr'_slope, hr'_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hrStar_gt)).exists
      rw [slope_def_field] at hr'_slope
      have hYr'_lt : Y r' < Y rStar := by
        have hneg : r' - rStar < 0 := sub_neg.mpr hr'_Ioo.2
        have := mul_neg_of_pos_of_neg hr'_slope hneg
        rwa [div_mul_cancel₀ _ hneg.ne, sub_neg] at this
      have hmem_S' : r' ∈ S := ⟨⟨hr'_Ioo.1.le, hr'_Ioo.2.le.trans hrStar_mem.1.2⟩,
        (hYr'_lt.trans_eq hY_eq).le⟩
      exact hr'_Ioo.2.not_ge (csInf_le ⟨τ, fun _ h ↦ h.1.1⟩ hmem_S')
    obtain ⟨K, _, hlip⟩ := P.lipschitz_autonomousMomentField_clamped hp hδ_min_pos
    have hsol_sh : ∀ {Y : ℝ → ℝ}, ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ e) (r₀ ^ p) Y →
        (∀ s ≥ τ, δ_min ≤ Y s) →
        ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ (max δ_min e)) (Y τ) (fun s ↦ Y (τ + s)) :=
      fun {Y} hY hY_ge ↦ ⟨hY.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        (fun s (hs : 0 ≤ s) ↦ add_nonneg hτ hs), by simp, fun s hs ↦ by
          have hmaps : MapsTo (fun u ↦ τ + u) (Ici 0) (Ici 0) :=
            fun u (hu : 0 ≤ u) ↦ add_nonneg hτ hu
          have hd := (hY.hasDerivWithinAt (add_nonneg hτ hs)).comp s
            (((hasDerivAt_id s).const_add τ).hasDerivWithinAt) hmaps
          rw [mul_one] at hd
          refine hd.congr_deriv ?_
          change Ψ (Y (τ + s)) = Ψ (max δ_min (Y (τ + s)))
          rw [max_eq_right (hY_ge (τ + s) (le_add_of_nonneg_right hs))]⟩
    have heq_sh := ODE.eqOn_of_isGlobalODESolutionIci
      (f := fun _ e ↦ Ψ (max δ_min e)) (L := fun _ ↦ K) continuousOn_const
      (fun _ _ u v ↦ by simpa [Real.norm_eq_abs] using hlip u v)
      (hsol_sh hEJ_sol (hstay hEJ_sol rfl))
      (hEqτ ▸ hsol_sh hEmax_sol (hstay hEmax_sol hEqτ.symm)) (sub_nonneg.mpr ht)
    simpa [add_sub_cancel] using heq_sh
  have hEJ_eq_Emax : ∀ t ≥ 0, EJ t = Emax t := by
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · have h0_lim : Tendsto Emax (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp0.ne', hEmax_sol.apply_zero] using
          (hEmax_sol.continuousOn 0 le_rfl).mono Ioi_subset_Ici_self |>.tendsto
      obtain ⟨r₀_nbhd, hr₀_nbhd_pos, hr₀_nbhd⟩ :=
        Metric.continuousWithinAt_iff.mp (hEmax_sol.continuousOn 0 le_rfl) δ₀ hδ₀_pos
      let τ₀ : ℝ := r₀_nbhd / 2
      have hτ₀_pos : 0 < τ₀ := half_pos hr₀_nbhd_pos
      have hEmax_le_δ₀ : ∀ s ∈ Ioc 0 τ₀, Emax s ≤ δ₀ := fun s hs ↦ by
        have hd : dist s 0 < r₀_nbhd := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; dsimp [τ₀] at hs; linarith [hs.2]
        have h := hr₀_nbhd hs.1.le hd
        have hE_eq_s : Emax s = Real.exp (P.a * p * s) * I_p s := by
          dsimp [I_p]; rw [← mul_assoc, ← Real.exp_add]; simp
        have hE_pos_s : 0 < Emax s := hE_eq_s ▸ mul_pos (Real.exp_pos _) (hIp_pos s hs.1)
        rw [Real.dist_eq, hEmax_sol.apply_zero, Real.zero_rpow hp0.ne', sub_zero,
          abs_of_pos hE_pos_s] at h
        exact h.le
      have hsep_ident : ∀ {Y : ℝ → ℝ}, ODE.IsGlobalODESolutionIci (fun _ e ↦ Ψ e) (0 ^ p) Y →
          (∀ s ∈ Ioc 0 τ₀, Y s ∈ Ioc 0 δ₀) →
          ∀ s t, 0 < s → s ≤ t → t ≤ τ₀ → ∫ y in (Y s)..(Y t), (Ψ y)⁻¹ = t - s := by
        intro Y hY hY_mem s t hs hst htτ
        have hmono_Y : MonotoneOn Y (Icc s t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
            ((hY.continuousOn_Icc t).mono (Icc_subset_Icc_left hs.le))
            (fun r hr ↦ by
              have hr_i : r ∈ Ioo s t := by rwa [interior_Icc] at hr
              exact (hY.hasDerivAt (hs.trans hr_i.1)).differentiableAt.differentiableWithinAt)
            fun r hr ↦ ?_
          have hr_i : r ∈ Ioo s t := by rwa [interior_Icc] at hr
          rw [(hY.hasDerivAt (hs.trans hr_i.1)).deriv]
          exact (hpos_δ₀ (Y r) (hY_mem r ⟨hs.trans hr_i.1, hr_i.2.le.trans htτ⟩)).le
        have hYs_pos : 0 < Y s := (hY_mem s ⟨hs, hst.trans htτ⟩).1
        have hYt_le : Y t ≤ δ₀ := (hY_mem t ⟨hs.trans_le hst, htτ⟩).2
        let F : ℝ → ℝ := fun r ↦ ∫ y in (Y s)..(Y r), (Ψ y)⁻¹
        have hΨ_inv_cont : ContinuousOn (fun y ↦ (Ψ y)⁻¹) (Icc (Y s) δ₀) :=
          hΨ_cont.continuousOn.inv₀ fun y hy ↦ (hpos_δ₀ y ⟨hYs_pos.trans_le hy.1, hy.2⟩).ne'
        have hF_deriv : ∀ r ∈ Icc s t, HasDerivWithinAt F (1 : ℝ) (Icc s t) r := fun r hr ↦ by
          have hYr_mem : Y r ∈ Icc (Y s) δ₀ :=
            ⟨hmono_Y ⟨le_rfl, hst⟩ hr hr.1, (hmono_Y hr ⟨hst, le_rfl⟩ hr.2).trans hYt_le⟩
          have : Fact (Y r ∈ Icc (Y s) δ₀) := ⟨hYr_mem⟩
          have hprim : HasDerivWithinAt (fun z ↦ ∫ y in (Y s)..z, (Ψ y)⁻¹) ((Ψ (Y r))⁻¹)
              (Icc (Y s) δ₀) (Y r) :=
            integral_hasDerivWithinAt_right
              (hΨ_inv_cont.mono (by rw [uIcc_of_le hYr_mem.1]; exact Icc_subset_Icc_right hYr_mem.2)
                |>.intervalIntegrable)
              (hΨ_inv_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (Y r))
              (hΨ_inv_cont (Y r) hYr_mem)
          have hcomp := hprim.comp r ((hY.hasDerivAt (hs.trans_le hr.1)).hasDerivWithinAt)
            fun x hx ↦ ⟨hmono_Y ⟨le_rfl, hst⟩ hx hx.1, (hmono_Y hx ⟨hst, le_rfl⟩ hx.2).trans hYt_le⟩
          exact hcomp.congr_deriv
            (inv_mul_cancel₀ (hpos_δ₀ (Y r) ⟨hYs_pos.trans_le hYr_mem.1, hYr_mem.2⟩).ne')
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (by rw [uIcc_of_le hst]; exact fun r hr ↦ (hF_deriv r hr).continuousWithinAt)
          (fun r hr ↦ by
            rw [min_eq_left hst, max_eq_right hst] at hr
            exact ((hF_deriv r ⟨hr.1.le, hr.2.le⟩).hasDerivAt
              (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt)
          intervalIntegrable_const
        simp only [F, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_const,
          smul_eq_mul, mul_one] at hftc
        exact hftc.symm
      have hτ_eq' : ∀ t ∈ Ioc 0 τ₀, EJ t = Emax t := fun t ht ↦ by
        have hint_zero : ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ = 0 := by
          have hnn : 0 ≤ ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ :=
            intervalIntegral.integral_nonneg (hEJ_le_Emax t ht.1.le) fun y hy ↦
              inv_nonneg.mpr (hpos_δ₀ y ⟨(hEJ_pos t ht.1).trans_le hy.1,
                hy.2.trans (hEmax_le_δ₀ t ht)⟩).le
          have hlim_rhs : Tendsto (fun s : ℝ ↦ (c₀⁻¹ / (1 - θ₀)) * (Emax s) ^ (1 - θ₀))
              (𝓝[>] 0) (𝓝 0) := by
            have h1 : Tendsto (fun s : ℝ ↦ (Emax s) ^ (1 - θ₀)) (𝓝[>] 0)
                (𝓝 ((0 : ℝ) ^ (1 - θ₀))) :=
              (Real.continuousAt_rpow_const 0 (1 - θ₀)
                (Or.inr (by linarith [hθ₀.2]))).tendsto.comp h0_lim
            rw [Real.zero_rpow (by linarith [hθ₀.2])] at h1
            simpa using h1.const_mul (c₀⁻¹ / (1 - θ₀))
          have hle_const : ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ ≤ 0 := by
            refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
              (eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun s hs ↦ ?_)
            have h1 := hsep_ident hEJ_sol
              (fun r hr ↦ ⟨hEJ_pos r hr.1, (hEJ_le_Emax r hr.1.le).trans (hEmax_le_δ₀ r hr)⟩)
              s t hs.1 hs.2.le ht.2
            have h2 := hsep_ident hEmax_sol
              (fun r hr ↦ ⟨(hEJ_pos r hr.1).trans_le (hEJ_le_Emax r hr.1.le), hEmax_le_δ₀ r hr⟩)
              s t hs.1 hs.2.le ht.2
            have hcont_inv : ∀ a b, 0 < a → a ≤ b → b ≤ δ₀ →
                IntervalIntegrable (fun y ↦ (Ψ y)⁻¹) volume a b := fun a b ha hab hb ↦
              (hΨ_cont.continuousOn.inv₀ fun y (hy : y ∈ Icc a b) ↦
                (hpos_δ₀ y ⟨ha.trans_le hy.1, hy.2.trans hb⟩).ne').intervalIntegrable_of_Icc hab
            have hEJs_pos : 0 < EJ s := hEJ_pos s hs.1
            have hEJt_pos : 0 < EJ t := hEJ_pos t ht.1
            have hEms_le : Emax s ≤ δ₀ := hEmax_le_δ₀ s ⟨hs.1, hs.2.le.trans ht.2⟩
            have hEmt_le : Emax t ≤ δ₀ := hEmax_le_δ₀ t ht
            have hEJs_le_t : EJ s ≤ EJ t := by
              by_contra hgt; push Not at hgt
              have hi : ∫ y in (EJ t)..(EJ s), (Ψ y)⁻¹ ≤ 0 := by
                rw [intervalIntegral.integral_symm]; linarith [hs.2]
              obtain ⟨y₀_m, hy₀_m, hmax⟩ := isCompact_Icc.exists_isMaxOn
                (nonempty_Icc.mpr hgt.le) hΨ_cont.continuousOn
              have hipos : 0 < ∫ y in (EJ t)..(EJ s), (Ψ y)⁻¹ := by
                calc (0 : ℝ) < (Ψ y₀_m)⁻¹ * (EJ s - EJ t) := mul_pos (inv_pos.mpr
                      (hpos_δ₀ y₀_m ⟨hEJt_pos.trans_le hy₀_m.1,
                        hy₀_m.2.trans ((hEJ_le_Emax s hs.1.le).trans hEms_le)⟩)) (sub_pos.mpr hgt)
                  _ = ∫ _ in (EJ t)..(EJ s), (Ψ y₀_m)⁻¹ := by simp; ring
                  _ ≤ ∫ y in (EJ t)..(EJ s), (Ψ y)⁻¹ :=
                    intervalIntegral.integral_mono_on hgt.le intervalIntegrable_const
                      (hcont_inv _ _ hEJt_pos hgt.le ((hEJ_le_Emax s hs.1.le).trans hEms_le))
                      fun y hy ↦ inv_anti₀ (hpos_δ₀ y ⟨hEJt_pos.trans_le hy.1,
                        hy.2.trans ((hEJ_le_Emax s hs.1.le).trans hEms_le)⟩) (hmax hy)
              linarith
            have hEms_le_t : Emax s ≤ Emax t := by
              by_contra hgt; push Not at hgt
              have hi : ∫ y in (Emax t)..(Emax s), (Ψ y)⁻¹ ≤ 0 := by
                rw [intervalIntegral.integral_symm]; linarith [hs.2]
              obtain ⟨y₀_m, hy₀_m, hmax⟩ := isCompact_Icc.exists_isMaxOn
                (nonempty_Icc.mpr hgt.le) hΨ_cont.continuousOn
              have hipos : 0 < ∫ y in (Emax t)..(Emax s), (Ψ y)⁻¹ := by
                calc (0 : ℝ) < (Ψ y₀_m)⁻¹ * (Emax s - Emax t) := mul_pos (inv_pos.mpr
                      (hpos_δ₀ y₀_m ⟨(hEJt_pos.trans_le (hEJ_le_Emax t ht.1.le)).trans_le hy₀_m.1,
                        hy₀_m.2.trans hEms_le⟩)) (sub_pos.mpr hgt)
                  _ = ∫ _ in (Emax t)..(Emax s), (Ψ y₀_m)⁻¹ := by simp; ring
                  _ ≤ ∫ y in (Emax t)..(Emax s), (Ψ y)⁻¹ :=
                    intervalIntegral.integral_mono_on hgt.le intervalIntegrable_const
                      (hcont_inv _ _ (hEJt_pos.trans_le (hEJ_le_Emax t ht.1.le)) hgt.le hEms_le)
                      fun y hy ↦ inv_anti₀ (hpos_δ₀ y
                        ⟨(hEJt_pos.trans_le (hEJ_le_Emax t ht.1.le)).trans_le hy.1,
                          hy.2.trans hEms_le⟩) (hmax hy)
              linarith
            have hadj1 := intervalIntegral.integral_add_adjacent_intervals
              (hcont_inv _ _ hEJs_pos hEJs_le_t ((hEJ_le_Emax t ht.1.le).trans hEmt_le))
              (hcont_inv _ _ hEJt_pos (hEJ_le_Emax t ht.1.le) hEmt_le)
            have hadj2 := intervalIntegral.integral_add_adjacent_intervals
              (hcont_inv _ _ hEJs_pos (hEJ_le_Emax s hs.1.le) hEms_le)
              (hcont_inv _ _ (hEJs_pos.trans_le (hEJ_le_Emax s hs.1.le)) hEms_le_t hEmt_le)
            have heq_int : ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ = ∫ y in (EJ s)..(Emax s), (Ψ y)⁻¹ := by
              linarith [hadj1, hadj2, h1, h2]
            rw [heq_int]
            have hEms_nn : 0 ≤ Emax s := (hEJs_pos.trans_le (hEJ_le_Emax s hs.1.le)).le
            have hpow_int :
                IntervalIntegrable (fun y : ℝ ↦ c₀⁻¹ * y ^ (-θ₀)) volume 0 (Emax s) := by
              refine IntervalIntegrable.const_mul ?_ _
              rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hEms_nn]
              exact (integrableOn_Ioo_rpow_iff (hEJs_pos.trans_le (hEJ_le_Emax s hs.1.le))).mpr
                (by linarith [hθ₀.2])
            calc ∫ y in (EJ s)..(Emax s), (Ψ y)⁻¹
                ≤ ∫ y in (EJ s)..(Emax s), c₀⁻¹ * y ^ (-θ₀) := by
                  refine intervalIntegral.integral_mono_on (hEJ_le_Emax s hs.1.le)
                    (hcont_inv _ _ hEJs_pos (hEJ_le_Emax s hs.1.le) hEms_le)
                    (hpow_int.mono_set (by
                      rw [uIcc_of_le (hEJ_le_Emax s hs.1.le), uIcc_of_le hEms_nn]
                      exact Icc_subset_Icc hEJs_pos.le le_rfl)) fun y hy ↦ ?_
                  have hy_pos : 0 < y := hEJs_pos.trans_le hy.1
                  rw [Real.rpow_neg hy_pos.le]
                  calc (Ψ y)⁻¹ ≤ (c₀ * y ^ θ₀)⁻¹ :=
                        inv_anti₀ (mul_pos hc₀_pos (Real.rpow_pos_of_pos hy_pos θ₀))
                          (hsub_lb y ⟨hy_pos, hy.2.trans hEms_le⟩)
                    _ = c₀⁻¹ * (y ^ θ₀)⁻¹ := by rw [mul_inv, mul_comm c₀⁻¹]
              _ ≤ ∫ y in (0 : ℝ)..(Emax s), c₀⁻¹ * y ^ (-θ₀) := by
                  have hadj0 := intervalIntegral.integral_add_adjacent_intervals
                    (hpow_int.mono_set (by
                      rw [uIcc_of_le hEJs_pos.le, uIcc_of_le hEms_nn]
                      exact Icc_subset_Icc_right (hEJ_le_Emax s hs.1.le)))
                    (hpow_int.mono_set (by
                      rw [uIcc_of_le (hEJ_le_Emax s hs.1.le), uIcc_of_le hEms_nn]
                      exact Icc_subset_Icc_left hEJs_pos.le))
                  have hnn0 : 0 ≤ ∫ y in (0 : ℝ)..(EJ s), c₀⁻¹ * y ^ (-θ₀) :=
                    intervalIntegral.integral_nonneg hEJs_pos.le fun y hy ↦
                      mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (Real.rpow_nonneg hy.1 _)
                  linarith
              _ = (c₀⁻¹ / (1 - θ₀)) * (Emax s) ^ (1 - θ₀) := by
                  rw [intervalIntegral.integral_const_mul,
                    integral_rpow (Or.inl (by linarith [hθ₀.2] : -1 < -θ₀)),
                    show -θ₀ + 1 = 1 - θ₀ by ring, Real.zero_rpow (by linarith [hθ₀.2]), sub_zero]
                  ring
          exact le_antisymm hle_const hnn
        by_contra hne
        have hlt : EJ t < Emax t := lt_of_le_of_ne (hEJ_le_Emax t ht.1.le) hne
        obtain ⟨y₀_m, hy₀_m, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (nonempty_Icc.mpr hlt.le) hΨ_cont.continuousOn
        have hipos : 0 < ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ := by
          calc (0 : ℝ) < (Ψ y₀_m)⁻¹ * (Emax t - EJ t) := mul_pos (inv_pos.mpr
                (hpos_δ₀ y₀_m ⟨(hEJ_pos t ht.1).trans_le hy₀_m.1,
                  hy₀_m.2.trans (hEmax_le_δ₀ t ht)⟩)) (sub_pos.mpr hlt)
            _ = ∫ _ in (EJ t)..(Emax t), (Ψ y₀_m)⁻¹ := by simp; ring
            _ ≤ ∫ y in (EJ t)..(Emax t), (Ψ y)⁻¹ :=
              intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
                ((hΨ_cont.continuousOn.inv₀ fun y (hy : y ∈ Icc (EJ t) (Emax t)) ↦
                  (hpos_δ₀ y ⟨(hEJ_pos t ht.1).trans_le hy.1,
                    hy.2.trans (hEmax_le_δ₀ t ht)⟩).ne').intervalIntegrable_of_Icc hlt.le)
                fun y hy ↦ inv_anti₀ (hpos_δ₀ y ⟨(hEJ_pos t ht.1).trans_le hy.1,
                  hy.2.trans (hEmax_le_δ₀ t ht)⟩) (hmax hy)
        linarith
      intro t ht
      rcases ht.eq_or_lt with rfl | ht_pos
      · rw [hEJ_sol.apply_zero, hEmax_sol.apply_zero]
      · rcases le_or_gt t τ₀ with ht_le | ht_gt
        · exact hτ_eq' t ⟨ht_pos, ht_le⟩
        · exact huniq_from hτ₀_pos.le (hEJ_pos τ₀ hτ₀_pos) (hτ_eq' τ₀ ⟨hτ₀_pos, le_rfl⟩) t ht_gt.le
    · exact huniq_from le_rfl
        (by rw [hEJ_sol.apply_zero]; exact Real.rpow_pos_of_pos hr₀_pos p)
        (by rw [hEJ_sol.apply_zero, hEmax_sol.apply_zero])
  intro t ht
  have heq := hEJ_eq_Emax t ht
  dsimp [EJ, I_p] at heq ⊢
  calc J t = Real.exp (-(P.a * p) * t) * (Real.exp (P.a * p * t) * J t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-(P.a * p) * t) * Emax t := by rw [heq]

/-- Global existence of a maximal fractional-moment ODE solution $I_p$ on $[0, \infty)$ for every
$r_0 \ge 0$ and $p \in (1, \alpha_g)$, satisfying $I_p(0) = r_0^p$, $I_p(t) > 0$ for all $t > 0$
(and $I_p(t) > 0$ for all $t \ge 0$ when $r_0 > 0$), and uniqueness among all global solutions that
are strictly positive on $(0, \infty)$. -/
theorem exists_pos_momentODESolution (P : AgParams) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ I_p : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p ∧
      (∀ t > 0, 0 < I_p t) ∧
      (0 < r₀ → ∀ t ≥ 0, 0 < I_p t) ∧
      ∀ J : ℝ → ℝ, ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) J →
        (∀ t > 0, 0 < J t) → EqOn J I_p (Ici 0) := by
  obtain ⟨I_p, h1, h2, h3, h4, _⟩ := P.exists_pos_and_dominated_momentODESolution hr₀ hp
  exact ⟨I_p, h1, h2, h3, h4⟩

/-- Global existence and unconditional uniqueness of the solution to `P.momentODEField p` on
$[0, \infty)$ whenever $r_0 > 0$ and $p \in (1, \alpha_g)$. -/
theorem existsUnique_momentODESolution_of_pos (P : AgParams) {r₀ p : ℝ} (hr₀ : 0 < r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ I_p : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p ∧
      (∀ t ≥ 0, r₀ ^ p ≤ I_p t) ∧
      ∀ J : ℝ → ℝ, ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) J →
        EqOn J I_p (Ici 0) := by
  obtain ⟨I_p, hIp_sol, _, _, huniq⟩ := P.exists_pos_momentODESolution hr₀.le hp
  have hmono_sol : ∀ {Y : ℝ → ℝ}, ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) Y →
      ∀ t ≥ 0, r₀ ^ p ≤ Y t := fun {Y} hY t ht ↦ by
    have hmono : MonotoneOn Y (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hY.continuousOn
        (fun s hs ↦ (hY.hasDerivWithinAt (interior_subset hs)).mono interior_subset)
        (fun s _ ↦ P.momentODEField_nonneg hp s (Y s))
    simpa [hY.apply_zero] using hmono le_rfl ht ht
  exact ⟨I_p, hIp_sol, hmono_sol hIp_sol, fun J hJ ↦
    huniq J hJ fun t ht ↦ (Real.rpow_pos_of_pos hr₀ p).trans_le (hmono_sol hJ t ht.le)⟩

/-- Fractional-moment integral comparison theorem (autonomous increment form): if $\mathcal{E}_p$
is continuous on $[0, \infty)$ with $\mathcal{E}_p(0) \le r_0^p$ and satisfies the
two-point integral inequality for `P.autonomousMomentField p`, then
$\mathcal{E}_p(t) \le e^{a p t} I_p(t)$ for every global solution $I_p$ of `P.momentODEField p`
($I_p(0) = r_0^p$) whenever $r_0 > 0$, or $\forall t > 0,\, 0 < I_p(t)$, or
($b = 0 \wedge \forall t \ge 0,\, \mathcal{E}_p(t) = 0$). -/
theorem moment_le_exp_mul_of_integral_ineq (P : AgParams) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) {I_p ℰ_p : ℝ → ℝ}
    (hIp : ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p)
    (hℰ_cont : ContinuousOn ℰ_p (Ici 0))
    (hℰ0 : ℰ_p 0 ≤ r₀ ^ p)
    (hℰ_ineq : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      ℰ_p t - ℰ_p s ≤ ∫ u in s..t, P.autonomousMomentField p (ℰ_p u))
    (hcond : 0 < r₀ ∨ (P.b = 0 ∧ ∀ t ≥ 0, ℰ_p t = 0) ∨ ∀ t > 0, 0 < I_p t) :
    ∀ t ≥ 0, ℰ_p t ≤ Real.exp (P.a * p * t) * I_p t := by
  have hIp_nn : ∀ t ≥ 0, 0 ≤ I_p t := fun t ht ↦ by
    have hmono : MonotoneOn I_p (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hIp.continuousOn
        (fun s hs ↦ (hIp.hasDerivWithinAt (interior_subset hs)).mono interior_subset)
        (fun s _ ↦ P.momentODEField_nonneg hp s (I_p s))
    exact (Real.rpow_nonneg hr₀ p).trans (by simpa [hIp.apply_zero] using hmono le_rfl ht ht)
  obtain ⟨I_max, _, _, _, hImax_uniq, hdom⟩ :=
    P.exists_pos_and_dominated_momentODESolution hr₀ hp
  rcases hcond with hr₀_pos | ⟨_, hℰ_zero⟩ | hIp_pos
  · have hIp_pos : ∀ t > 0, 0 < I_p t := fun t ht ↦ by
      obtain ⟨I_u, _, hpos_u, huniq_u⟩ := P.existsUnique_momentODESolution_of_pos hr₀_pos hp
      rw [huniq_u I_p hIp ht.le]
      exact (Real.rpow_pos_of_pos hr₀_pos p).trans_le (hpos_u t ht.le)
    intro t ht
    rw [hImax_uniq I_p hIp hIp_pos ht]
    exact hdom ℰ_p hℰ_cont hℰ0 hℰ_ineq t ht
  · intro t ht; rw [hℰ_zero t ht]; exact mul_nonneg (Real.exp_nonneg _) (hIp_nn t ht)
  · intro t ht
    rw [hImax_uniq I_p hIp hIp_pos ht]
    exact hdom ℰ_p hℰ_cont hℰ0 hℰ_ineq t ht

end AgParams

end Papers.arxiv_2402_07503
