module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20977.PrimalSharpness

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.EReal.Operations

/-!
# Section 6 (Part 2): Tube Invariance and Primal Convergence of the Primal-First Algorithm

Formalization of the distance recurrence, tube invariance (Lemma 3), rate inequality, and
primal convergence theorem (Theorem 4) in the second half of Section 6 (`sec: primal sharp only`,
`main.tex:1755-1934`) of Bednarczuk, Tran, and Syga,
*Primal-dual algorithm for weakly convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.primalFirst_primalDist_sq_estimate`: primal distance recurrence for
  `primalFirstIterates` with dual inexactness `dist(y_n, ∂g(L x_{n+1}))`.
* `Papers.arxiv_2410_20977.tubeUpper`, `Papers.arxiv_2410_20977.tubeLower`,
  `Papers.arxiv_2410_20977.tubeLimit`: upper and lower tube boundaries `Eₙ⁺`, `Eₙ⁻` and
  asymptotic limit `E⁺`.
* `Papers.arxiv_2410_20977.primalFirst_tubeUpper_invariance`,
  `Papers.arxiv_2410_20977.primalFirst_tubeLower_invariance`,
  `Papers.arxiv_2410_20977.primalFirst_infDist_antitone_of_mem_tube`: Lemma 3 tube invariance
  and monotonicity.
* `Papers.arxiv_2410_20977.primalFirst_tube_rate`,
  `Papers.arxiv_2410_20977.primalFirst_tendsto_primalSolSet_infDist_zero`: Theorem 4 tube
  estimate and convergence of `dist(x_n, S_P) → 0` under summable `ε_n²`.
* `Papers.arxiv_2410_20977.primalFirst_primalConvergence_nonvacuity`: concrete intended-domain
  witness verifying joint satisfiability of all hypotheses of Theorem 4 with `0 < ε₀`.

## Source correspondence

* Proposition (`\label{eq: f+gL sharp dist estimate}`, `main.tex:1755-1805`):
  `primalFirst_primalDist_sq_estimate`.
* Lemma 3 (`\label{lem: inside tube with eps_n}`, `main.tex:1810-1875`): `tubeUpper`, `tubeLower`,
  `primalFirst_tubeUpper_invariance`, `primalFirst_tubeLower_invariance`,
  `primalFirst_infDist_antitone_of_mem_tube`.
* Theorem 4 (`\label{thm: convergence primal sharp}`, `main.tex:1879-1930`): `tubeLimit`,
  `primalFirst_tube_rate`, `primalFirst_tendsto_primalSolSet_infDist_zero`.

## Formalization Notes

None in `main.tex:1755-1934` (formalizations quietly make explicit the routine domain/non-degeneracy
hypotheses `θ ∈ [0, 1]`, `0 < ρ ∨ L ≠ 0`, and `(∂g(L x_{n+1})).Nonempty`; Theorem 4 handles even
non-monotone `ε_n` via the primal subdifferential descent inequality showing `dist(x_n, S_P) < E⁺`
for all `n` and eventual uniform trapping strictly below `E⁺`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Primal distance recurrence -/

section PrimalEstimate

private lemma infDist_sq_sub_le_of_quad_bound {E : Type*} [MetricSpace E]
    {s : Set E} (hs : s.Nonempty) {a c : ℝ} {d : E} (hc : 0 ≤ c)
    (h : ∀ y ∈ s, a ≤ c * dist d y ^ 2) :
    a ≤ c * Metric.infDist d s ^ 2 := by
  by_cases ha : a ≤ 0
  · exact ha.trans (mul_nonneg hc (sq_nonneg _))
  have ha_pos : 0 < a := lt_of_not_ge ha
  have hc_pos : 0 < c := by
    obtain ⟨y₀, hy₀⟩ := hs
    exact lt_of_le_of_ne hc fun hc0 ↦ by have := h y₀ hy₀; rw [← hc0, zero_mul] at this; linarith
  have hsqrt : Real.sqrt (a / c) ≤ Metric.infDist d s :=
    (Metric.le_infDist hs).mpr fun y hy ↦ (Real.sqrt_le_sqrt
      ((div_le_iff₀ hc_pos).mpr ((h y hy).trans_eq (mul_comm _ _)))).trans_eq
        (Real.sqrt_sq dist_nonneg)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (div_nonneg ha_pos.le hc), div_le_iff₀ hc_pos] at hsq
  linarith

/-- Proposition (`\label{eq: f+gL sharp dist estimate}`, `main.tex:1755-1805`):
one-step primal distance recurrence for `primalFirstIterates` under `IsSharpPrimal f g L μ`. -/
theorem primalFirst_primalDist_sq_estimate
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
    (hsharp : IsSharpPrimal f g L μ) (x₀ : X) (y₀ : Y) (n : ℕ)
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let S_P := primalSolSet f g L
    (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
        Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 + μ * Metric.infDist (z (n + 1)).ofLp.1 S_P ≤
      1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 +
        1 / (2 * (τ : ℝ)) * Metric.infDist (z n).ofLp.2
          (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1)) ^ 2 := by
  intro z S_P
  have hs_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have ht_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hσρ : (σ : ℝ) * ρ < 1 := by
    linarith [mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L)]
  have hL_lt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    linarith [mul_nonneg hs_pos.le hf_wc.1]
  have hθL_nn : 0 ≤ 1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ := by
    have h1 := mul_le_mul_of_nonneg_right hθ.2
      (mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L))
    linarith
  have hA_nn : 0 ≤ (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  have hpf := primalFirst_primal_strongSubdifferential g L hf_prop hf_lsc hf_wc τ hσ hσρ θ x₀ y₀ n
  have hdg := primalFirst_dual_subdifferential f L hg_prop hg_conv hg_lsc σ hτ θ x₀ y₀ n
  have hfxn1_top := TauCeti.ne_top_of_mem_strongSubdifferential hpf
  have hgsyn1_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hdg
  have hpoint : ∀ (xstar : X) (w : Y), xstar ∈ S_P →
      w ∈ TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1) →
      (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 +
          μ * Metric.infDist (z (n + 1)).ofLp.1 S_P ≤
        1 / (2 * (σ : ℝ)) * dist (z n).ofLp.1 xstar ^ 2 +
          1 / (2 * (τ : ℝ)) * dist (z n).ofLp.2 w ^ 2 := by
    intro xstar w hxstar hw
    have hbound := primalFirst_lagrangian_bound L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hσρ hθ.1 x₀ y₀ n xstar w
    dsimp only at hbound
    have hprimal := lagrangian_sub_ge_primalObj_sub hf_prop hg_prop L
      (x := (z (n + 1)).ofLp.1) (x₀ := xstar) (y := (z (n + 1)).ofLp.2) (y₀ := w) hw
    have hsharp_x := hsharp.2.2 (z (n + 1)).ofLp.1
    rw [← eq_iInf_primalObj_of_mem hxstar] at hsharp_x
    have hgw_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ Y) hw
    obtain ⟨hx_bot, hx_top, hgx_bot, hgx_top⟩ :=
      primalObj_add_ne_bot_of_mem hf_prop.ne_bot hg_prop.ne_bot hxstar
    have hgLx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hw
    have hgLx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hw
    have h1 := EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hx_top (z (n + 1)).ofLp.2)
      (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L xstar hgsyn1_top)
    have h2 := EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hfxn1_top w)
      (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L (z (n + 1)).ofLp.1 hgw_top)
    rw [← h1, ← h2, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbound
    rw [← h2, ← h1, ← EReal.coe_sub, primalObj_apply, primalObj_apply,
      ← EReal.coe_toReal hfxn1_top (hf_prop.ne_bot _), ← EReal.coe_toReal hgLx_top hgLx_bot,
      ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hgx_top hgx_bot,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hprimal
    rw [primalObj_apply, primalObj_apply, ← EReal.coe_toReal hfxn1_top (hf_prop.ne_bot _),
      ← EReal.coe_toReal hgLx_top hgLx_bot, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_toReal hgx_top hgx_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hsharp_x
    have hdist_x : Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 ≤ ‖xstar - (z (n + 1)).ofLp.1‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg
        ((Metric.infDist_le_dist_of_mem hxstar).trans_eq (by rw [dist_eq_norm, norm_sub_rev])) 2
    have hdrop1 : 0 ≤ (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
        ‖w - (z (n + 1)).ofLp.2‖ ^ 2 := mul_nonneg (div_nonneg hθL_nn (by positivity)) (sq_nonneg _)
    have hdrop2 : 0 ≤ (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)) *
        ‖(z n).ofLp.2 - (z (n + 1)).ofLp.2‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
    have hdrop3 : 0 ≤ (1 - θ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
        ‖(z n).ofLp.1 - (z (n + 1)).ofLp.1‖ ^ 2 :=
      mul_nonneg (div_nonneg hθL_nn (by positivity)) (sq_nonneg _)
    have hA_mul := mul_le_mul_of_nonneg_left hdist_x hA_nn
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (z n).ofLp.1 xstar, norm_sub_rev (z n).ofLp.2 w]
    linarith
  have h1 : ∀ w ∈ TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1),
      (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 +
          μ * Metric.infDist (z (n + 1)).ofLp.1 S_P -
        1 / (2 * (τ : ℝ)) * dist (z n).ofLp.2 w ^ 2 ≤
      1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 := fun w hw ↦
    infDist_sq_sub_le_of_quad_bound hsharp.1 (by positivity) fun xstar hxstar ↦ by
      linarith [hpoint xstar w hxstar hw]
  have h2 := infDist_sq_sub_le_of_quad_bound
      (a := (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
          Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 +
          μ * Metric.infDist (z (n + 1)).ofLp.1 S_P -
        1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2)
      (c := 1 / (2 * (τ : ℝ))) (d := (z n).ofLp.2) hsub
      (div_nonneg zero_le_one (by positivity)) fun w hw ↦ by
    linarith [h1 w hw]
  linarith

end PrimalEstimate

/-! ### Tube boundaries, Lemma 3 invariance, and Theorem 4 rate and convergence -/

section TubeDefinitions

/-- Upper tube boundary `Eₙ⁺(ε)` (`main.tex:1827`). -/
def tubeUpper (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) : ℝ :=
  ((σ : ℝ) * μ + (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
      ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
    ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL)

/-- Definitional formula for `tubeUpper`. -/
theorem tubeUpper_def (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) :
    tubeUpper σ τ ρ μ normL ε =
      ((σ : ℝ) * μ + (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
          ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
        ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

/-- Applied formula for `tubeUpper`. -/
@[simp, grind =]
theorem tubeUpper_apply (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) :
    tubeUpper σ τ ρ μ normL ε =
      ((σ : ℝ) * μ + (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
          ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
        ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

/-- Lower tube boundary `Eₙ⁻(ε)` (`main.tex:1828`). -/
def tubeLower (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) : ℝ :=
  ((σ : ℝ) * μ - (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
      ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
    ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL)

/-- Definitional formula for `tubeLower`. -/
theorem tubeLower_def (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) :
    tubeLower σ τ ρ μ normL ε =
      ((σ : ℝ) * μ - (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
          ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
        ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

/-- Applied formula for `tubeLower`. -/
@[simp, grind =]
theorem tubeLower_apply (σ τ : ℝ≥0) (ρ μ normL ε : ℝ) :
    tubeLower σ τ ρ μ normL ε =
      ((σ : ℝ) * μ - (σ : ℝ) * Real.sqrt (μ ^ 2 - ε ^ 2 *
          ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) / ((σ : ℝ) * (τ : ℝ)))) /
        ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

/-- Asymptotic tube upper limit `E⁺ = 2 σ μ / (σ ρ + √(σ τ) ‖L‖)` (`main.tex:1915`). -/
def tubeLimit (σ τ : ℝ≥0) (ρ μ normL : ℝ) : ℝ :=
  2 * (σ : ℝ) * μ / ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL)

/-- Definitional formula for `tubeLimit`. -/
theorem tubeLimit_def (σ τ : ℝ≥0) (ρ μ normL : ℝ) :
    tubeLimit σ τ ρ μ normL =
      2 * (σ : ℝ) * μ / ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

/-- Applied formula for `tubeLimit`. -/
@[simp, grind =]
theorem tubeLimit_apply (σ τ : ℝ≥0) (ρ μ normL : ℝ) :
    tubeLimit σ τ ρ μ normL =
      2 * (σ : ℝ) * μ / ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) := rfl

end TubeDefinitions

section TubeLemmas

private lemma tubeCoeff_pos {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : X →L[ℝ] Y)
    (hnondeg : 0 < ρ ∨ L ≠ 0) :
    0 < (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ := by
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  rcases hnondeg with hρ_pos | hL_ne
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hρ_pos)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hρ)
      (mul_pos (Real.sqrt_pos.mpr (mul_pos hs ht)) (norm_pos_iff.mpr hL_ne))

private lemma tube_quad_root_id {σ τ a μ ε r s : ℝ}
    (hs : σ ≠ 0) (ht : τ ≠ 0) (ha : a ≠ 0) (hr : r ^ 2 = μ ^ 2 - ε ^ 2 * a / (σ * τ))
    (hpm : s = 1 ∨ s = -1) :
    let e := (σ * μ + s * σ * r) / a
    (1 - a) / (2 * σ) * e ^ 2 + μ * e = 1 / (2 * σ) * e ^ 2 + ε ^ 2 / (2 * τ) := by
  intro e
  have hdiff : ((1 - a) / (2 * σ) * e ^ 2 + μ * e) - (1 / (2 * σ) * e ^ 2 + ε ^ 2 / (2 * τ)) =
      -(a / (2 * σ) * e ^ 2 - μ * e + ε ^ 2 / (2 * τ)) := by ring
  rw [← sub_eq_zero, hdiff, neg_eq_zero]
  dsimp only [e]
  have hr' : σ * τ * r ^ 2 = σ * τ * μ ^ 2 - a * ε ^ 2 := by
    rw [hr, mul_sub]; field_simp [hs, ht]
  field_simp [hs, ht, ha]
  rcases hpm with rfl | rfl <;> nlinarith [hr']

private lemma tube_root_properties {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ)
    {ρ μ normL ε : ℝ} (hμ : 0 < μ)
    (ha_pos : 0 < (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL) * ε ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ)) :
    let a := (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * normL
    let ep := tubeUpper σ τ ρ μ normL ε
    let em := tubeLower σ τ ρ μ normL ε
    0 ≤ em ∧ em < ep ∧ ep ≤ tubeLimit σ τ ρ μ normL ∧
      (ε ≠ 0 → ep < tubeLimit σ τ ρ μ normL) ∧
      em + ep = tubeLimit σ τ ρ μ normL ∧
      (1 - a) / (2 * (σ : ℝ)) * ep ^ 2 + μ * ep =
        1 / (2 * (σ : ℝ)) * ep ^ 2 + ε ^ 2 / (2 * (τ : ℝ)) ∧
      (1 - a) / (2 * (σ : ℝ)) * em ^ 2 + μ * em =
        1 / (2 * (σ : ℝ)) * em ^ 2 + ε ^ 2 / (2 * (τ : ℝ)) ∧
      ∀ z : ℝ, em ≤ z → z ≤ ep →
        (1 / (2 * (σ : ℝ)) * z ^ 2 + ε ^ 2 / (2 * (τ : ℝ)) ≤
          (1 - a) / (2 * (σ : ℝ)) * z ^ 2 + μ * z) := by
  intro a ep em
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hdiscr_pos : 0 < μ ^ 2 - ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ)) := by
    rw [sub_pos, div_lt_iff₀ (mul_pos hs ht)]; linarith
  have hsqrt_le : Real.sqrt (μ ^ 2 - ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ))) ≤ μ := by
    conv_rhs => rw [← Real.sqrt_sq hμ.le]
    exact Real.sqrt_le_sqrt
      (sub_le_self _ (div_nonneg (mul_nonneg (sq_nonneg _) ha_pos.le) (by positivity)))
  have hsqrt_lt : ε ≠ 0 → Real.sqrt (μ ^ 2 - ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ))) < μ := fun hε ↦ by
    conv_rhs => rw [← Real.sqrt_sq hμ.le]
    exact Real.sqrt_lt_sqrt (by linarith)
      (sub_lt_self _ (div_pos (mul_pos (sq_pos_of_ne_zero hε) ha_pos) (mul_pos hs ht)))
  have hem_nn : 0 ≤ em := div_nonneg (by nlinarith) ha_pos.le
  have hem_lt_ep : em < ep := by
    refine div_lt_div_of_pos_right ?_ ha_pos
    have hsp := Real.sqrt_pos.mpr hdiscr_pos
    nlinarith
  have hep_le : ep ≤ tubeLimit σ τ ρ μ normL :=
    div_le_div_of_nonneg_right (by nlinarith) ha_pos.le
  have hep_lt : ε ≠ 0 → ep < tubeLimit σ τ ρ μ normL := fun hε ↦
    div_lt_div_of_pos_right (by nlinarith [hsqrt_lt hε]) ha_pos
  have hsum : em + ep = tubeLimit σ τ ρ μ normL := by
    dsimp only [em, ep, tubeLower, tubeUpper, tubeLimit, a]
    rw [← add_div]; congr 1; ring
  set r : ℝ := Real.sqrt (μ ^ 2 - ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ)))
  have hr : r ^ 2 = μ ^ 2 - ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ)) := Real.sq_sqrt hdiscr_pos.le
  have hroot_ep : (1 - a) / (2 * (σ : ℝ)) * ep ^ 2 + μ * ep =
      1 / (2 * (σ : ℝ)) * ep ^ 2 + ε ^ 2 / (2 * (τ : ℝ)) := by
    have h := tube_quad_root_id hs.ne' ht.ne' ha_pos.ne' hr (Or.inl rfl)
    simpa [ep, tubeUpper, a, r] using h
  have hroot_em : (1 - a) / (2 * (σ : ℝ)) * em ^ 2 + μ * em =
      1 / (2 * (σ : ℝ)) * em ^ 2 + ε ^ 2 / (2 * (τ : ℝ)) := by
    have h := tube_quad_root_id hs.ne' ht.ne' ha_pos.ne' hr (Or.inr rfl)
    simpa [em, tubeLower, a, r, sub_eq_add_neg, neg_mul] using h
  refine ⟨hem_nn, hem_lt_ep, hep_le, hep_lt, hsum, hroot_ep, hroot_em, fun z hlo hhi ↦ ?_⟩
  have hprod : a / (2 * (σ : ℝ)) * (z - em) * (z - ep) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (div_nonneg ha_pos.le (by positivity)) (sub_nonneg.mpr hlo)) (sub_nonpos.mpr hhi)
  have hprod_id : a / (2 * (σ : ℝ)) * (z - em) * (z - ep) =
      a / (2 * (σ : ℝ)) * z ^ 2 - μ * z + ε ^ 2 / (2 * (τ : ℝ)) := by
    have hvieta_sum : a / (2 * (σ : ℝ)) * (em + ep) = μ := by
      rw [hsum]; dsimp only [tubeLimit, a]; field_simp [hs.ne', ha_pos.ne']
    have hvieta_prod : a / (2 * (σ : ℝ)) * (em * ep) = ε ^ 2 / (2 * (τ : ℝ)) := by
      have hem_eq : em = ((σ : ℝ) * μ - (σ : ℝ) * r) / a := rfl
      have hep_eq : ep = ((σ : ℝ) * μ + (σ : ℝ) * r) / a := rfl
      rw [hem_eq, hep_eq]
      have hdiff : ((σ : ℝ) * μ - (σ : ℝ) * r) * ((σ : ℝ) * μ + (σ : ℝ) * r) =
          (σ : ℝ) ^ 2 * (ε ^ 2 * a / ((σ : ℝ) * (τ : ℝ))) := by nlinarith [hr]
      rw [div_mul_div_comm, hdiff]
      have ha0 : a ≠ 0 := ha_pos.ne'
      field_simp [hs.ne', ht.ne', ha0]
    linear_combination z * hvieta_sum.symm + hvieta_prod
  have hdiff_id : (1 / (2 * (σ : ℝ)) * z ^ 2 + ε ^ 2 / (2 * (τ : ℝ))) -
      ((1 - a) / (2 * (σ : ℝ)) * z ^ 2 + μ * z) =
      a / (2 * (σ : ℝ)) * z ^ 2 - μ * z + ε ^ 2 / (2 * (τ : ℝ)) := by
    field_simp [hs.ne']; ring
  linarith

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
  (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
  (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
  {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
  (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
  (hnondeg : 0 < ρ ∨ L ≠ 0) (hsharp : IsSharpPrimal f g L μ) (x₀ : X) (y₀ : Y) (n : ℕ)

include hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc hσ hτ hθ hstep hnondeg hsharp

omit hnondeg in
private lemma primalFirst_primalDist_sq_estimate_sub
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let S_P := primalSolSet f g L
    let a := (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖
    (1 - a) / (2 * (σ : ℝ)) * Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 +
        μ * Metric.infDist (z (n + 1)).ofLp.1 S_P ≤
      1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 +
        1 / (2 * (τ : ℝ)) * Metric.infDist (z n).ofLp.2
          (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1)) ^ 2 := by
  have hest := primalFirst_primalDist_sq_estimate L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hsharp x₀ y₀ n hsub
  dsimp only at hest ⊢
  rwa [show 1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ =
      1 - ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) by ring] at hest

/-- Lemma 3 (`\label{eq: En tube}`, `main.tex:1819-1820`): upper tube invariance
`dist(xₙ, S_P) ≤ Eₙ⁺ → dist(xₙ₁, S_P) ≤ Eₙ⁺`. -/
theorem primalFirst_tubeUpper_invariance
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) ≤
      tubeUpper σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1)))) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 (primalSolSet f g L) ≤
      tubeUpper σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  set εₙ := Metric.infDist (z n).ofLp.2
    (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1))
  set E_hi := tubeUpper σ τ ρ μ ‖L‖ εₙ
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  obtain ⟨hem_nn, hem_lt, _, _, _, hroot_ep, _, _⟩ :=
    tube_root_properties hσ hτ hsharp.2.1 ha_pos hdisc
  have hE_pos : 0 < E_hi := lt_of_le_of_lt hem_nn hem_lt
  have hest := primalFirst_primalDist_sq_estimate_sub L hf_prop hf_lsc hf_wc hg_prop hg_conv
    hg_lsc hσ hτ hθ hstep hsharp x₀ y₀ n hsub
  dsimp only at hest
  have hs := NNReal.coe_pos.mpr hσ
  have hc_pos : 0 < (1 - ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖)) / (2 * (σ : ℝ)) :=
    div_pos (sub_pos.mpr hstep) (by positivity)
  by_contra hlt; rw [not_le] at hlt
  have hdn : 1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 ≤
      1 / (2 * (σ : ℝ)) * E_hi ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hn 2) (by positivity)
  have hsq : E_hi ^ 2 < Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 :=
    pow_lt_pow_left₀ hlt hE_pos.le two_ne_zero
  dsimp only [z, S_P, εₙ, E_hi] at hroot_ep hest hdn hsq hlt
  rw [div_mul_eq_mul_div (1 : ℝ) (2 * (τ : ℝ)), one_mul] at hest
  linarith [hroot_ep, hest, hdn, mul_lt_mul_of_pos_left hsq hc_pos,
    mul_lt_mul_of_pos_left hlt hsharp.2.1]

/-- Lemma 3 (`\label{eq: En minus tube}`, `main.tex:1821-1823`): lower tube invariance
`dist(xₙ, S_P) ≤ Eₙ⁻ → dist(xₙ₁, S_P) ≤ Eₙ⁻`. -/
theorem primalFirst_tubeLower_invariance
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) ≤
      tubeLower σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1)))) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 (primalSolSet f g L) ≤
      tubeLower σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  set εₙ := Metric.infDist (z n).ofLp.2
    (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1))
  set E_lo := tubeLower σ τ ρ μ ‖L‖ εₙ
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  obtain ⟨hem_nn, _, _, _, _, _, hroot_em, _⟩ :=
    tube_root_properties hσ hτ hsharp.2.1 ha_pos hdisc
  have hest := primalFirst_primalDist_sq_estimate_sub L hf_prop hf_lsc hf_wc hg_prop hg_conv
    hg_lsc hσ hτ hθ hstep hsharp x₀ y₀ n hsub
  dsimp only at hest
  have hs := NNReal.coe_pos.mpr hσ
  have hc_pos : 0 < (1 - ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖)) / (2 * (σ : ℝ)) :=
    div_pos (sub_pos.mpr hstep) (by positivity)
  by_contra hlt; rw [not_le] at hlt
  have hdn : 1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 ≤
      1 / (2 * (σ : ℝ)) * E_lo ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hn 2) (by positivity)
  have hsq : E_lo ^ 2 < Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 :=
    pow_lt_pow_left₀ hlt hem_nn two_ne_zero
  dsimp only [z, S_P, εₙ, E_lo] at hroot_em hest hdn hsq hlt
  rw [div_mul_eq_mul_div (1 : ℝ) (2 * (τ : ℝ)), one_mul] at hest
  linarith [hroot_em, hest, hdn, mul_lt_mul_of_pos_left hsq hc_pos,
    mul_lt_mul_of_pos_left hlt hsharp.2.1]

/-- Lemma 3 (`\label{eq: En < dist <En}`, `main.tex:1831-1835`): monotonicity inside the tube
`Eₙ⁻ ≤ dist(xₙ₁, S_P) ≤ Eₙ⁺ → dist(xₙ₁, S_P) ≤ dist(xₙ, S_P)`. -/
theorem primalFirst_infDist_antitone_of_mem_tube
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    (hlo : tubeLower σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ≤
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 (primalSolSet f g L))
    (hhi : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1
        (primalSolSet f g L) ≤
      tubeUpper σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1)))) :
    Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1 (primalSolSet f g L) ≤
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  obtain ⟨_, _, _, _, _, _, _, hquad⟩ := tube_root_properties hσ hτ hsharp.2.1 ha_pos hdisc
  have hle_quad := hquad (Metric.infDist (z (n + 1)).ofLp.1 S_P) hlo hhi
  have hest := primalFirst_primalDist_sq_estimate_sub L hf_prop hf_lsc hf_wc hg_prop hg_conv
    hg_lsc hσ hτ hθ hstep hsharp x₀ y₀ n hsub
  dsimp only at hest
  have hs := NNReal.coe_pos.mpr hσ
  have hsq : Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 ≤ Metric.infDist (z n).ofLp.1 S_P ^ 2 := by
    have hmul : 1 / (2 * (σ : ℝ)) * Metric.infDist (z (n + 1)).ofLp.1 S_P ^ 2 ≤
        1 / (2 * (σ : ℝ)) * Metric.infDist (z n).ofLp.1 S_P ^ 2 := by
      dsimp only [z, S_P] at hle_quad hest ⊢
      rw [div_mul_eq_mul_div (1 : ℝ) (2 * (τ : ℝ)), one_mul] at hest
      linarith
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 1 / (2 * (σ : ℝ)))).mp hmul
  exact le_of_pow_le_pow_left₀ two_ne_zero Metric.infDist_nonneg hsq

/-- Theorem 4, Part 1 (`\label{eq: estimation dist - En}`, `main.tex:1890-1894`):
under `dist(xₙ, S_P) ≤ Eₙ⁺`, there exists `ξ ≥ 1` such that
`ξ * (dist²(xₙ₁, S_P) - (Eₙ⁻)²) ≤ dist²(xₙ, S_P) - (Eₙ⁻)²`. -/
theorem primalFirst_tube_rate
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    (hn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) ≤
      tubeUpper σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1)))) :
    ∃ ξ : ℝ, 1 ≤ ξ ∧
      ξ * (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1
          (primalSolSet f g L) ^ 2 -
        tubeLower σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
          (TauCeti.subdifferential (innerₗ Y) g
            (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2) ≤
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) ^ 2 -
        tubeLower σ τ ρ μ ‖L‖ (Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
          (TauCeti.subdifferential (innerₗ Y) g
            (L (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  set εₙ := Metric.infDist (z n).ofLp.2
    (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1))
  set a := (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖
  set E_lo := tubeLower σ τ ρ μ ‖L‖ εₙ
  set dₙ := Metric.infDist (z n).ofLp.1 S_P
  set dₙ₁ := Metric.infDist (z (n + 1)).ofLp.1 S_P
  have hs := NNReal.coe_pos.mpr hσ
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  obtain ⟨hem_nn, _, _, _, hsum, _, hroot_em, _⟩ :=
    tube_root_properties hσ hτ hsharp.2.1 ha_pos hdisc
  have hd_hi := primalFirst_tubeUpper_invariance L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hnondeg hsharp x₀ y₀ n hsub hdisc hn
  have hest := primalFirst_primalDist_sq_estimate L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
    hσ hτ hθ hstep hsharp x₀ y₀ n hsub
  dsimp only at hest
  rw [show 1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ = 1 - a by dsimp only [a]; ring]
    at hest
  have hscaled : (1 - a) * (dₙ₁ ^ 2 - E_lo ^ 2) + 2 * (σ : ℝ) * μ * (dₙ₁ - E_lo) ≤
      dₙ ^ 2 - E_lo ^ 2 := by
    have hdiff : (1 - a) / (2 * (σ : ℝ)) * (dₙ₁ ^ 2 - E_lo ^ 2) + μ * (dₙ₁ - E_lo) ≤
        1 / (2 * (σ : ℝ)) * (dₙ ^ 2 - E_lo ^ 2) := by
      rw [mul_sub, mul_sub, mul_sub]
      dsimp only [dₙ, dₙ₁, E_lo, z, S_P, εₙ, a] at hest hroot_em ⊢
      rw [div_mul_eq_mul_div (1 : ℝ) (2 * (τ : ℝ)), one_mul] at hest
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * (σ : ℝ))
    have hsne : (σ : ℝ) ≠ 0 := hs.ne'
    have hl : 2 * (σ : ℝ) * ((1 - a) / (2 * (σ : ℝ)) * (dₙ₁ ^ 2 - E_lo ^ 2) + μ * (dₙ₁ - E_lo)) =
        (1 - a) * (dₙ₁ ^ 2 - E_lo ^ 2) + 2 * (σ : ℝ) * μ * (dₙ₁ - E_lo) := by
      field_simp [hsne]
    have hr : 2 * (σ : ℝ) * (1 / (2 * (σ : ℝ)) * (dₙ ^ 2 - E_lo ^ 2)) = dₙ ^ 2 - E_lo ^ 2 := by
      field_simp [hsne]
    linarith
  rcases eq_or_lt_of_le (add_nonneg Metric.infDist_nonneg hem_nn : 0 ≤ dₙ₁ + E_lo) with h0 | hpos
  · have hd0 : dₙ₁ = 0 := le_antisymm (by linarith) Metric.infDist_nonneg
    have hE0 : E_lo = 0 := le_antisymm (by linarith) hem_nn
    refine ⟨1, le_rfl, ?_⟩
    rw [hd0, hE0]; simp [sq_nonneg dₙ]
  · refine ⟨(1 - a) + 2 * (σ : ℝ) * μ / (dₙ₁ + E_lo), ?_, ?_⟩
    · have hsum_le : dₙ₁ + E_lo ≤ 2 * (σ : ℝ) * μ / a := by
        dsimp only [tubeLimit, a] at hsum; linarith [hd_hi]
      have hdiv_ge : a ≤ 2 * (σ : ℝ) * μ / (dₙ₁ + E_lo) := by
        rw [le_div_iff₀ hpos]
        have := mul_le_mul_of_nonneg_left hsum_le ha_pos.le
        rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
      linarith
    · have hid : ((1 - a) + 2 * (σ : ℝ) * μ / (dₙ₁ + E_lo)) * (dₙ₁ ^ 2 - E_lo ^ 2) =
          (1 - a) * (dₙ₁ ^ 2 - E_lo ^ 2) + 2 * (σ : ℝ) * μ * (dₙ₁ - E_lo) := by
        field_simp [hpos.ne']; ring
      linarith

end TubeLemmas

private lemma primalFirst_primal_step_pointwise
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hσρ : (σ : ℝ) * ρ < 1) (θ : ℝ)
    (hsharp : IsSharpPrimal f g L μ) (x₀ : X) (y₀ : Y) (n : ℕ)
    {xstar : X} (hxstar : xstar ∈ primalSolSet f g L)
    {w : Y} (hw : w ∈ TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) :
    let z := primalFirstIterates f g L σ τ θ x₀ y₀
    let xₙ := (z n).ofLp.1; let yₙ := (z n).ofLp.2; let xₙ₁ := (z (n + 1)).ofLp.1
    (1 / (2 * (σ : ℝ)) - ρ / 2) * ‖xₙ₁ - xstar‖ ^ 2 -
        ‖L‖ * ‖w - yₙ‖ * ‖xₙ₁ - xstar‖ + μ * Metric.infDist xₙ₁ (primalSolSet f g L) ≤
      1 / (2 * (σ : ℝ)) * ‖xₙ - xstar‖ ^ 2 := by
  intro z xₙ yₙ xₙ₁
  have hs := NNReal.coe_pos.mpr hσ
  have hpf := primalFirst_primal_strongSubdifferential g L hf_prop hf_lsc hf_wc τ hσ hσρ θ x₀ y₀ n
  obtain ⟨hx_bot, hx_top, hgx_bot, hgx_top⟩ :=
    primalObj_add_ne_bot_of_mem hf_prop.ne_bot hg_prop.ne_bot hxstar
  have hfxn1_top := TauCeti.ne_top_of_mem_strongSubdifferential hpf
  have hfxn1_bot := TauCeti.ne_bot_of_mem_strongSubdifferential hpf
  have hgLx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hw
  have hgLx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hw
  have hf_ineq := inner_sub_le_toReal_sub_of_mem_strongSubdifferential hpf hx_top
  have hg_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hw hgx_top
  rw [innerₗ_apply_apply] at hg_ineq
  have hsharp_x := hsharp.2.2 xₙ₁
  rw [← eq_iInf_primalObj_of_mem hxstar, primalObj_apply, primalObj_apply,
    ← EReal.coe_toReal hfxn1_top hfxn1_bot, ← EReal.coe_toReal hgLx_top hgLx_bot,
    ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hgx_top hgx_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsharp_x
  have hcomb : μ * Metric.infDist xₙ₁ (primalSolSet f g L) ≤
      (σ : ℝ)⁻¹ * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ + ⟪L.adjoint (w - yₙ), xₙ₁ - xstar⟫_ℝ +
        ρ / 2 * ‖xₙ₁ - xstar‖ ^ 2 := by
    have hv_eq : ⟪(σ : ℝ)⁻¹ • (xₙ - xₙ₁) - L.adjoint yₙ, xstar - xₙ₁⟫_ℝ =
        -((σ : ℝ)⁻¹ * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ) + ⟪yₙ, L (xₙ₁ - xstar)⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
        show xstar - xₙ₁ = -(xₙ₁ - xstar) by abel, inner_neg_right]
      ring
    have hw_eq : ⟪L xstar - L xₙ₁, w⟫_ℝ = -⟪w, L (xₙ₁ - xstar)⟫_ℝ := by
      rw [← map_sub, show xstar - xₙ₁ = -(xₙ₁ - xstar) by abel, map_neg, inner_neg_left,
        real_inner_comm]
    have hL_adj : ⟪L.adjoint (w - yₙ), xₙ₁ - xstar⟫_ℝ =
        ⟪w, L (xₙ₁ - xstar)⟫_ℝ - ⟪yₙ, L (xₙ₁ - xstar)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left]
    rw [norm_sub_rev xstar xₙ₁] at hf_ineq
    dsimp only [z, xₙ, yₙ, xₙ₁] at hf_ineq hg_ineq hsharp_x ⊢
    linarith
  have hsq_id : 2 * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ =
      ‖xₙ - xstar‖ ^ 2 - ‖xₙ₁ - xstar‖ ^ 2 - ‖xₙ - xₙ₁‖ ^ 2 := by
    rw [show xₙ - xstar = (xₙ - xₙ₁) + (xₙ₁ - xstar) by abel, norm_add_sq_real]; ring
  have hinner_x : (σ : ℝ)⁻¹ * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ ≤
      1 / (2 * (σ : ℝ)) * (‖xₙ - xstar‖ ^ 2 - ‖xₙ₁ - xstar‖ ^ 2) := by
    rw [show (σ : ℝ)⁻¹ * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ =
        (2 * (σ : ℝ))⁻¹ * (2 * ⟪xₙ - xₙ₁, xₙ₁ - xstar⟫_ℝ) by ring, hsq_id, one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖xₙ - xₙ₁‖]) (by positivity)
  have hinner_L : ⟪L.adjoint (w - yₙ), xₙ₁ - xstar⟫_ℝ ≤ ‖L‖ * ‖w - yₙ‖ * ‖xₙ₁ - xstar‖ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (real_inner_le_norm (w - yₙ) (L (xₙ₁ - xstar))).trans
      ((mul_le_mul_of_nonneg_left (L.le_opNorm (xₙ₁ - xstar)) (norm_nonneg _)).trans_eq (by ring))
  linarith

private lemma exists_mem_subdiff_close {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : s.Nonempty) {y : E} {b : ℝ} (hb : Metric.infDist y s < b) :
    ∃ w ∈ s, dist y w < b := by
  by_contra h
  push Not at h
  exact absurd ((Metric.le_infDist hs).mpr h) (not_le_of_gt hb)

private lemma primalFirst_tube_step_absurd
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (θ : ℝ)
    (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
    (hnondeg : 0 < ρ ∨ L ≠ 0) (hsharp : IsSharpPrimal f g L μ) (x₀ : X) (y₀ : Y) (n : ℕ)
    (hsub : (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    {R : ℝ} (hR_lo : tubeLimit σ τ ρ μ ‖L‖ / 2 ≤ R) (hR_le : R ≤ tubeLimit σ τ ρ μ ‖L‖)
    (hdn : Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) ≤ R)
    (hbound : R < tubeLimit σ τ ρ μ ‖L‖ ∨ L ≠ 0 →
      ‖L‖ * Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2
        (TauCeti.subdifferential (innerₗ Y) g
          (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) <
      μ - ρ / 2 * R)
    (hstrict : L = 0 → R = tubeLimit σ τ ρ μ ‖L‖ →
      Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1 (primalSolSet f g L) < R)
    (hle_R : R ≤ Metric.infDist (primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1
      (primalSolSet f g L)) :
    False := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  set dₙ := Metric.infDist (z n).ofLp.1 S_P
  set εₙ := Metric.infDist (z n).ofLp.2
    (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1))
  set a := (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖
  set E_lim := tubeLimit σ τ ρ μ ‖L‖
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hμ := hsharp.2.1
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  have hσρ : (σ : ℝ) * ρ < 1 := by
    linarith [mul_nonneg (Real.sqrt_nonneg ((σ : ℝ) * (τ : ℝ))) (norm_nonneg L)]
  have hE_pos : 0 < E_lim := div_pos (by positivity) ha_pos
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR_lo
  have hA_pos : 0 < 1 / (2 * (σ : ℝ)) - ρ / 2 := by
    rw [sub_pos, div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith
  let b₁ : ℝ := Real.sqrt (μ ^ 2 * (σ : ℝ) * (τ : ℝ) / a)
  have hb₁ : εₙ < b₁ := Real.lt_sqrt_of_sq_lt ((lt_div_iff₀' ha_pos).mpr hdisc)
  obtain ⟨w, hw, hwb⟩ : ∃ w ∈ TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1),
      a * ‖w - (z n).ofLp.2‖ ^ 2 < μ ^ 2 * (σ : ℝ) * (τ : ℝ) ∧
      (R < E_lim ∨ L ≠ 0 → ‖L‖ * ‖w - (z n).ofLp.2‖ < μ - ρ / 2 * R) := by
    by_cases hcond : R < E_lim ∨ L ≠ 0
    · by_cases hL0 : L = 0
      · obtain ⟨w, hw, hdw⟩ := exists_mem_subdiff_close hsub hb₁
        rw [dist_eq_norm, norm_sub_rev] at hdw
        have hsq : a * ‖w - (z n).ofLp.2‖ ^ 2 < μ ^ 2 * (σ : ℝ) * (τ : ℝ) := by
          rw [← lt_div_iff₀' ha_pos]
          exact (pow_lt_pow_left₀ hdw (norm_nonneg _) two_ne_zero).trans_eq
            (Real.sq_sqrt (div_nonneg (by positivity) ha_pos.le))
        have hbd := hbound hcond
        simp only [hL0, norm_zero, zero_mul] at hbd
        exact ⟨w, hw, hsq, fun _ ↦ by simpa [hL0] using hbd⟩
      · have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
        have hbd := hbound hcond
        have hb₂ : εₙ < (μ - ρ / 2 * R) / ‖L‖ := (lt_div_iff₀' hL_pos).mpr hbd
        obtain ⟨w, hw, hdw⟩ := exists_mem_subdiff_close hsub (lt_min hb₁ hb₂)
        rw [dist_eq_norm, norm_sub_rev] at hdw
        have hdw₁ : ‖w - (z n).ofLp.2‖ < b₁ := lt_of_lt_of_le hdw (min_le_left _ _)
        have hdw₂ : ‖w - (z n).ofLp.2‖ < (μ - ρ / 2 * R) / ‖L‖ :=
          lt_of_lt_of_le hdw (min_le_right _ _)
        have hsq : a * ‖w - (z n).ofLp.2‖ ^ 2 < μ ^ 2 * (σ : ℝ) * (τ : ℝ) := by
          rw [← lt_div_iff₀' ha_pos]
          exact (pow_lt_pow_left₀ hdw₁ (norm_nonneg _) two_ne_zero).trans_eq
            (Real.sq_sqrt (div_nonneg (by positivity) ha_pos.le))
        exact ⟨w, hw, hsq, fun _ ↦ (lt_div_iff₀' hL_pos).mp hdw₂⟩
    · obtain ⟨w, hw, hdw⟩ := exists_mem_subdiff_close hsub hb₁
      rw [dist_eq_norm, norm_sub_rev] at hdw
      have hsq : a * ‖w - (z n).ofLp.2‖ ^ 2 < μ ^ 2 * (σ : ℝ) * (τ : ℝ) := by
        rw [← lt_div_iff₀' ha_pos]
        exact (pow_lt_pow_left₀ hdw (norm_nonneg _) two_ne_zero).trans_eq
          (Real.sq_sqrt (div_nonneg (by positivity) ha_pos.le))
      exact ⟨w, hw, hsq, fun hc ↦ absurd hc hcond⟩
  have hL_rmin : ‖L‖ * ‖w - (z n).ofLp.2‖ < E_lim * (1 / (2 * (σ : ℝ)) - ρ / 2) := by
    by_cases hL0 : L = 0
    · rw [hL0, norm_zero, zero_mul]; exact mul_pos hE_pos hA_pos
    · have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
      have hmul_sq : (‖L‖ * ‖w - (z n).ofLp.2‖) ^ 2 <
          (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 := by
        have h1 : ‖L‖ ^ 2 * ‖w - (z n).ofLp.2‖ ^ 2 <
            ‖L‖ ^ 2 * (μ ^ 2 * (σ : ℝ) * (τ : ℝ) / a) :=
          mul_lt_mul_of_pos_left ((lt_div_iff₀' ha_pos).mpr hwb.1) (sq_pos_of_pos hL_pos)
        have ha_lt_one : a < 1 := hstep
        have hid1 : ‖L‖ ^ 2 * (μ ^ 2 * (σ : ℝ) * (τ : ℝ) / a) =
            a * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hs ht).le]
          field_simp [ha_pos.ne']
        have hid2 : a * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 <
            1 * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 :=
          mul_lt_mul_of_pos_right ha_lt_one (sq_pos_of_pos (div_pos (mul_pos hμ
            (mul_pos (Real.sqrt_pos.mpr (mul_pos hs ht)) hL_pos)) ha_pos))
        linarith [show (‖L‖ * ‖w - (z n).ofLp.2‖) ^ 2 = ‖L‖ ^ 2 * ‖w - (z n).ofLp.2‖ ^ 2 by ring]
      have hlt_a : ‖L‖ * ‖w - (z n).ofLp.2‖ < μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a :=
        lt_of_pow_lt_pow_left₀ 2 (div_nonneg (mul_nonneg hμ.le
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L))) ha_pos.le) hmul_sq
      have hcmp : μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a <
          E_lim * (1 / (2 * (σ : ℝ)) - ρ / 2) := by
        dsimp only [E_lim, tubeLimit]
        have hid_r : 2 * (σ : ℝ) * μ / a * (1 / (2 * (σ : ℝ)) - ρ / 2) =
            μ * (1 - (σ : ℝ) * ρ) / a := by
          dsimp only [a]; field_simp [hs.ne', ha_pos.ne']
        rw [hid_r]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by dsimp only [a] at hstep; linarith)
          hμ) ha_pos
      exact hlt_a.trans hcmp
  have hpoint_R : ∀ xstar ∈ S_P,
      (1 / (2 * (σ : ℝ)) - ρ / 2) * R ^ 2 - ‖L‖ * ‖w - (z n).ofLp.2‖ * R + μ * R ≤
        1 / (2 * (σ : ℝ)) * dist (z n).ofLp.1 xstar ^ 2 := by
    intro xstar hxstar
    have hpt := primalFirst_primal_step_pointwise L hf_prop hf_lsc hf_wc hg_prop hσ hσρ θ
      hsharp x₀ y₀ n hxstar hw
    have hr_ge : R ≤ ‖(z (n + 1)).ofLp.1 - xstar‖ :=
      hle_R.trans ((Metric.infDist_le_dist_of_mem hxstar).trans_eq (dist_eq_norm _ _))
    have hq_mono : (1 / (2 * (σ : ℝ)) - ρ / 2) * R ^ 2 - ‖L‖ * ‖w - (z n).ofLp.2‖ * R ≤
        (1 / (2 * (σ : ℝ)) - ρ / 2) * ‖(z (n + 1)).ofLp.1 - xstar‖ ^ 2 -
          ‖L‖ * ‖w - (z n).ofLp.2‖ * ‖(z (n + 1)).ofLp.1 - xstar‖ := by
      have hfactor :
          ((1 / (2 * (σ : ℝ)) - ρ / 2) * ‖(z (n + 1)).ofLp.1 - xstar‖ ^ 2 -
            ‖L‖ * ‖w - (z n).ofLp.2‖ * ‖(z (n + 1)).ofLp.1 - xstar‖) -
          ((1 / (2 * (σ : ℝ)) - ρ / 2) * R ^ 2 - ‖L‖ * ‖w - (z n).ofLp.2‖ * R) =
          (‖(z (n + 1)).ofLp.1 - xstar‖ - R) *
            ((1 / (2 * (σ : ℝ)) - ρ / 2) * (‖(z (n + 1)).ofLp.1 - xstar‖ + R) -
              ‖L‖ * ‖w - (z n).ofLp.2‖) := by ring
      have hlin : 0 ≤ (1 / (2 * (σ : ℝ)) - ρ / 2) * (‖(z (n + 1)).ofLp.1 - xstar‖ + R) -
          ‖L‖ * ‖w - (z n).ofLp.2‖ := by
        have h2R : E_lim ≤ ‖(z (n + 1)).ofLp.1 - xstar‖ + R := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2R hA_pos.le]
      linarith [mul_nonneg (sub_nonneg.mpr hr_ge) hlin]
    have hμ_le := mul_le_mul_of_nonneg_left hle_R hμ.le
    rw [dist_eq_norm]
    dsimp only [S_P] at hpt hμ_le ⊢
    linarith
  have hinf := infDist_sq_sub_le_of_quad_bound hsharp.1 (by positivity) hpoint_R
  have hid_eq : (1 / (2 * (σ : ℝ)) - ρ / 2) * R ^ 2 - ‖L‖ * ‖w - (z n).ofLp.2‖ * R + μ * R =
      1 / (2 * (σ : ℝ)) * R ^ 2 + R * (μ - ρ / 2 * R - ‖L‖ * ‖w - (z n).ofLp.2‖) := by ring
  rw [hid_eq] at hinf
  by_cases hcond : R < E_lim ∨ L ≠ 0
  · have hpos_diff := sub_pos.mpr (hwb.2 hcond)
    have hdn_sq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.infDist_nonneg hdn 2) (by positivity : 0 ≤ 1 / (2 * (σ : ℝ)))
    nlinarith [mul_pos hR_pos hpos_diff]
  · have hnotR : R = E_lim := le_antisymm hR_le (not_lt.mp fun h ↦ hcond (Or.inl h))
    have hL0 : L = 0 := not_ne_iff.mp fun h ↦ hcond (Or.inr h)
    have hstr := hstrict hL0 hnotR
    have hdn_sq := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hstr Metric.infDist_nonneg two_ne_zero)
      (by positivity : 0 < 1 / (2 * (σ : ℝ)))
    have hzero : μ - ρ / 2 * R - ‖L‖ * ‖w - (z n).ofLp.2‖ = 0 := by
      rw [hnotR]; dsimp only [E_lim, tubeLimit]; rw [hL0, norm_zero]
      have hρ_pos : 0 < ρ := hnondeg.resolve_right (not_not.mpr hL0)
      have ha0 : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * 0 = (σ : ℝ) * ρ := by ring
      rw [ha0]; field_simp [hs.ne', hρ_pos.ne']; ring
    rw [hzero, mul_zero, add_zero] at hinf
    linarith

/-- Theorem 4, Part 2 (`\label{thm: convergence primal sharp}`, `main.tex:1895-1930`):
if `0 < ρ ∨ L ≠ 0`, `E₀⁻ ≤ dist(x₀, S_P) ≤ E₀⁺`, `0 < ε₀`, `∑ εₙ² < +∞`, and
`μ² σ τ > (σ ρ + √(σ τ) ‖L‖) εₙ²` for all `n`, then `dist(xₙ, S_P) → 0`. -/
theorem primalFirst_tendsto_primalSolSet_infDist_zero
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ρ μ : ℝ} {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hstep : (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1)
    (hnondeg : 0 < ρ ∨ L ≠ 0) (hsharp : IsSharpPrimal f g L μ) (x₀ : X) (y₀ : Y)
    (hsub : ∀ n : ℕ, (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))).Nonempty)
    (hdisc : ∀ n : ℕ, ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
        Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
          (TauCeti.subdifferential (innerₗ Y) g
            (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      μ ^ 2 * (σ : ℝ) * (τ : ℝ))
    (hinit_lo : tubeLower σ τ ρ μ ‖L‖ (Metric.infDist y₀ (TauCeti.subdifferential (innerₗ Y) g
        (L ((primalFirstIterates f g L σ τ θ x₀ y₀ 1).ofLp.1)))) ≤
      Metric.infDist x₀ (primalSolSet f g L))
    (hinit_hi : Metric.infDist x₀ (primalSolSet f g L) ≤
      tubeUpper σ τ ρ μ ‖L‖ (Metric.infDist y₀ (TauCeti.subdifferential (innerₗ Y) g
        (L ((primalFirstIterates f g L σ τ θ x₀ y₀ 1).ofLp.1)))))
    (hε₀ : 0 < Metric.infDist y₀ (TauCeti.subdifferential (innerₗ Y) g
      (L ((primalFirstIterates f g L σ τ θ x₀ y₀ 1).ofLp.1))))
    (hsumm : Summable (fun n : ℕ ↦ Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.2)
      (TauCeti.subdifferential (innerₗ Y) g
        (L ((primalFirstIterates f g L σ τ θ x₀ y₀ (n + 1)).ofLp.1))) ^ 2)) :
    Tendsto (fun n : ℕ ↦ Metric.infDist ((primalFirstIterates f g L σ τ θ x₀ y₀ n).ofLp.1)
      (primalSolSet f g L)) atTop (𝓝 0) := by
  set z := primalFirstIterates f g L σ τ θ x₀ y₀
  set S_P := primalSolSet f g L
  set d : ℕ → ℝ := fun n ↦ Metric.infDist (z n).ofLp.1 S_P
  set ε : ℕ → ℝ := fun n ↦
    Metric.infDist (z n).ofLp.2 (TauCeti.subdifferential (innerₗ Y) g (L (z (n + 1)).ofLp.1))
  set a := (σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖
  set E_lim := tubeLimit σ τ ρ μ ‖L‖
  have hs := NNReal.coe_pos.mpr hσ; have ht := NNReal.coe_pos.mpr hτ
  have hμ := hsharp.2.1
  have ha_pos := tubeCoeff_pos hσ hτ hf_wc.1 L hnondeg
  have hE_pos : 0 < E_lim := div_pos (by positivity) ha_pos
  have h0_lt : d 0 < E_lim := by
    obtain ⟨_, _, _, hep_lt, _, _, _, _⟩ :=
      tube_root_properties hσ hτ hμ ha_pos (hdisc 0)
    exact lt_of_le_of_lt hinit_hi (hep_lt hε₀.ne')
  have h1_le_d0 : d 1 ≤ d 0 := by
    have h1_hi := primalFirst_tubeUpper_invariance L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
      hσ hτ hθ hstep hnondeg hsharp x₀ y₀ 0 (hsub 0) (hdisc 0) hinit_hi
    rcases le_or_gt (d 1) (tubeLower σ τ ρ μ ‖L‖ (ε 0)) with hle | hlt
    · exact hle.trans hinit_lo
    · exact primalFirst_infDist_antitone_of_mem_tube L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
        hσ hτ hθ hstep hnondeg hsharp x₀ y₀ 0 (hsub 0) (hdisc 0) hlt.le h1_hi
  have hε_bound : ∀ k : ℕ, L ≠ 0 → ‖L‖ * ε k < μ - ρ / 2 * E_lim := fun k hL ↦ by
    have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
    have hdiff_eq : μ - ρ / 2 * E_lim = μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a := by
      have ha0 : a ≠ 0 := ha_pos.ne'
      rw [show E_lim = 2 * (σ : ℝ) * μ / a from rfl]
      field_simp [ha0]
      dsimp only [a]; ring
    have hmul_sq : (‖L‖ * ε k) ^ 2 < (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 := by
      have h1 : ‖L‖ ^ 2 * ε k ^ 2 < ‖L‖ ^ 2 * (μ ^ 2 * (σ : ℝ) * (τ : ℝ) / a) :=
        mul_lt_mul_of_pos_left ((lt_div_iff₀' ha_pos).mpr (hdisc k)) (sq_pos_of_pos hL_pos)
      have hid1 : ‖L‖ ^ 2 * (μ ^ 2 * (σ : ℝ) * (τ : ℝ) / a) =
          a * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hs ht).le]
        field_simp [ha_pos.ne']
      have hid2 : a * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 <
          1 * (μ * (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / a) ^ 2 :=
        mul_lt_mul_of_pos_right hstep (sq_pos_of_pos (div_pos (mul_pos hμ
          (mul_pos (Real.sqrt_pos.mpr (mul_pos hs ht)) hL_pos)) ha_pos))
      linarith [show (‖L‖ * ε k) ^ 2 = ‖L‖ ^ 2 * ε k ^ 2 by ring]
    rw [hdiff_eq]
    exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg (mul_nonneg hμ.le
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L))) ha_pos.le) hmul_sq
  have hd_lt : ∀ n : ℕ, d n < E_lim := fun n ↦ by
    induction n with
    | zero => exact h0_lt
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | _
      · exact h1_le_d0.trans_lt h0_lt
      · by_contra hge; rw [not_lt] at hge
        exact primalFirst_tube_step_absurd L hf_prop hf_lsc hf_wc hg_prop hσ hτ θ
          hstep hnondeg hsharp x₀ y₀ k (hsub k) (hdisc k) (by linarith) le_rfl ih.le
          (fun hc ↦ hε_bound k (hc.resolve_left (lt_irrefl E_lim))) (fun _ _ ↦ ih) hge
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun k ↦ ε k ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (ε k ^ 2)) atTop (𝓝 0) := by
      simpa using hsq_zero.sqrt
    have hε_eq : (fun k ↦ Real.sqrt (ε k ^ 2)) = ε := funext fun k ↦
      Real.sqrt_sq (Metric.infDist_nonneg (x := (z k).ofLp.2)
        (s := TauCeti.subdifferential (innerₗ Y) g (L (z (k + 1)).ofLp.1)))
    rwa [hε_eq] at hsqrt_zero
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N,
      L ≠ 0 → ‖L‖ * ε k < μ - ρ / 2 * E_lim := by
    by_cases hL0 : L = 0
    · exact ⟨0, fun _ _ h ↦ absurd hL0 h⟩
    · have hdelta : 0 < μ - ρ / 2 * E_lim := by
        have := hε_bound 0 hL0
        have hnn : 0 ≤ ‖L‖ * ε 0 := mul_nonneg (norm_nonneg _) Metric.infDist_nonneg
        linarith
      have hmul_lim : Tendsto (fun k ↦ ‖L‖ * ε k) atTop (𝓝 0) := by
        simpa using
          (tendsto_const_nhds.mul hε_tendsto : Tendsto (fun k ↦ ‖L‖ * ε k) atTop (𝓝 (‖L‖ * 0)))
      obtain ⟨N, hN'⟩ := Metric.tendsto_atTop.mp hmul_lim (μ - ρ / 2 * E_lim) hdelta
      refine ⟨N, fun k hk _ ↦ ?_⟩
      have := hN' k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) Metric.infDist_nonneg)]
        at this
      exact this
  set R : ℝ := max (d N) (E_lim / 2)
  have hR_lo : E_lim / 2 ≤ R := le_max_right _ _
  have hR_lt : R < E_lim := max_lt (hd_lt N) (by linarith)
  have hR_invar : ∀ m : ℕ, d (N + m) ≤ R := fun m ↦ by
    induction m with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by ring]
      by_contra hlt_R; rw [not_le] at hlt_R
      refine primalFirst_tube_step_absurd L hf_prop hf_lsc hf_wc hg_prop hσ hτ θ
        hstep hnondeg hsharp x₀ y₀ (N + k) (hsub (N + k)) (hdisc (N + k)) hR_lo hR_lt.le ih
        (fun _ ↦ ?_) (fun _ hEq ↦ absurd hEq hR_lt.ne) hlt_R.le
      by_cases hL0 : L = 0
      · rw [hL0, norm_zero, zero_mul]
        have hρ_pos : 0 < ρ := hnondeg.resolve_right (not_not.mpr hL0)
        have he_eq : E_lim = 2 * μ / ρ := by
          dsimp only [E_lim, tubeLimit]; rw [hL0]; simp only [norm_zero, mul_zero, add_zero]
          field_simp [hs.ne', hρ_pos.ne']
        have hlt_rho : ρ / 2 * R < μ := by
          have := mul_lt_mul_of_pos_left hR_lt (by linarith : 0 < ρ / 2)
          rw [he_eq] at this; field_simp [hρ_pos.ne'] at this; linarith
        linarith
      · have h1 := hN (N + k) (Nat.le_add_right N k) hL0
        have h2 : μ - ρ / 2 * E_lim ≤ μ - ρ / 2 * R := by nlinarith [hf_wc.1, hR_lt]
        linarith
  let term : ℕ → ℝ := fun k ↦ d (k + 1) * (μ - a / (2 * (σ : ℝ)) * d (k + 1))
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    have hdk := hd_lt (k + 1)
    have hpos : 0 ≤ μ - a / (2 * (σ : ℝ)) * d (k + 1) := by
      have hid : a / (2 * (σ : ℝ)) * E_lim = μ := by
        dsimp only [E_lim, tubeLimit, a]; field_simp [hs.ne', ha_pos.ne']
      nlinarith [div_nonneg ha_pos.le (by positivity : 0 ≤ 2 * (σ : ℝ))]
    exact mul_nonneg Metric.infDist_nonneg hpos
  have hterm_le : ∀ k : ℕ,
      term k ≤ 1 / (2 * (σ : ℝ)) * (d k ^ 2 - d (k + 1) ^ 2) + ε k ^ 2 / (2 * (τ : ℝ)) :=
    fun k ↦ by
      have hest := primalFirst_primalDist_sq_estimate L hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc
        hσ hτ hθ hstep hsharp x₀ y₀ k (hsub k)
      dsimp only at hest
      dsimp only [term, d, ε, a]
      have hid :
          (1 - (σ : ℝ) * ρ - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (σ : ℝ)) *
              Metric.infDist (z (k + 1)).ofLp.1 S_P ^ 2 +
              μ * Metric.infDist (z (k + 1)).ofLp.1 S_P -
            1 / (2 * (σ : ℝ)) * Metric.infDist (z (k + 1)).ofLp.1 S_P ^ 2 =
            Metric.infDist (z (k + 1)).ofLp.1 S_P *
              (μ - ((σ : ℝ) * ρ + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) /
                (2 * (σ : ℝ)) * Metric.infDist (z (k + 1)).ofLp.1 S_P) := by
        field_simp [hs.ne']; ring
      dsimp only [z, S_P] at hest hid ⊢
      rw [div_mul_eq_mul_div (1 : ℝ) (2 * (τ : ℝ)), one_mul] at hest
      linarith [hest, hid]
  have hsum_bound : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, term k ≤
        1 / (2 * (σ : ℝ)) * d 0 ^ 2 + ∑' k : ℕ, ε k ^ 2 / (2 * (τ : ℝ)) := fun K ↦ by
    have hsum_eps : Summable (fun k : ℕ ↦ ε k ^ 2 / (2 * (τ : ℝ))) :=
      hsumm.div_const (2 * (τ : ℝ))
    have hfin : ∑ k ∈ Finset.range K, term k ≤
        1 / (2 * (σ : ℝ)) * (d 0 ^ 2 - d K ^ 2) +
          ∑ k ∈ Finset.range K, ε k ^ 2 / (2 * (τ : ℝ)) := by
      calc ∑ k ∈ Finset.range K, term k
          ≤ ∑ k ∈ Finset.range K,
              (1 / (2 * (σ : ℝ)) * (d k ^ 2 - d (k + 1) ^ 2) + ε k ^ 2 / (2 * (τ : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = 1 / (2 * (σ : ℝ)) * ∑ k ∈ Finset.range K, (d k ^ 2 - d (k + 1) ^ 2) +
              ∑ k ∈ Finset.range K, ε k ^ 2 / (2 * (τ : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 1 / (2 * (σ : ℝ)) * (d 0 ^ 2 - d K ^ 2) +
              ∑ k ∈ Finset.range K, ε k ^ 2 / (2 * (τ : ℝ)) := by
            rw [Finset.sum_range_sub' (fun k ↦ d k ^ 2) K]
    have htail : ∑ k ∈ Finset.range K, ε k ^ 2 / (2 * (τ : ℝ)) ≤
        ∑' k : ℕ, ε k ^ 2 / (2 * (τ : ℝ)) :=
      hsum_eps.sum_le_tsum (Finset.range K) fun k _ ↦ by positivity
    have hdK : 0 ≤ 1 / (2 * (σ : ℝ)) * d K ^ 2 := by positivity
    linarith
  have hterm_zero : Tendsto term atTop (𝓝 0) :=
    (summable_of_sum_range_le hterm_nn hsum_bound).tendsto_atTop_zero
  have hc_pos : 0 < μ - a / (2 * (σ : ℝ)) * R := by
    have hid : a / (2 * (σ : ℝ)) * E_lim = μ := by
      dsimp only [E_lim, tubeLimit, a]; field_simp [hs.ne', ha_pos.ne']
    have hmul := mul_lt_mul_of_pos_left hR_lt (div_pos ha_pos (by positivity : 0 < 2 * (σ : ℝ)))
    linarith
  have hshift_zero : Tendsto (fun m : ℕ ↦ term (N + m)) atTop (𝓝 0) :=
    by simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat N).mpr hterm_zero
  have hd_shift_zero : Tendsto (fun m : ℕ ↦ d (N + (m + 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hshift_zero.div_const (μ - a / (2 * (σ : ℝ)) * R))
      (fun _ ↦ Metric.infDist_nonneg) fun m ↦ ?_
    have hm := hR_invar (m + 1)
    have hcoeff : μ - a / (2 * (σ : ℝ)) * R ≤ μ - a / (2 * (σ : ℝ)) * d (N + (m + 1)) := by
      nlinarith [div_nonneg ha_pos.le (by positivity : 0 ≤ 2 * (σ : ℝ))]
    rw [le_div_iff₀ hc_pos]
    calc d (N + (m + 1)) * (μ - a / (2 * (σ : ℝ)) * R)
        ≤ d (N + (m + 1)) * (μ - a / (2 * (σ : ℝ)) * d (N + (m + 1))) :=
          mul_le_mul_of_nonneg_left hcoeff Metric.infDist_nonneg
      _ = term (N + m) := by dsimp only [term]; ring_nf
  exact (tendsto_add_atTop_iff_nat (N + 1)).mp (by
    convert hd_shift_zero using 2 with m; rw [Nat.add_left_comm])

/-- Intended-domain non-vacuity check for Theorem 4: with `f x = |x|`, `g y = 0`, `L = id` on `ℝ`,
`σ = τ = 1 / 4`, `θ = 1`, `ρ = 0`, `μ = 1`, `x₀ = 1 / 2`, and `y₀ = 1 / 8`, every hypothesis of
`primalFirst_tendsto_primalSolSet_infDist_zero` holds jointly (`0 < ε₀` and `∑ εₙ² < ∞`) and the
concluding convergence `dist(xₙ, S_P) → 0` follows. -/
theorem primalFirst_primalConvergence_nonvacuity :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let σ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let τ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let x₀ : ℝ := 1 / 2
    let y₀ : ℝ := 1 / 8
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex 0 f ∧
      TauCeti.IsProper g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ LowerSemicontinuous g ∧
      0 < σ ∧ 0 < τ ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((σ : ℝ) * 0 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) ∧
      ((0 : ℝ) < 0 ∨ L ≠ 0) ∧ IsSharpPrimal f g L 1 ∧
      (0 < Metric.infDist y₀ (TauCeti.subdifferential (innerₗ ℝ) g
        (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ 1).ofLp.1)))) ∧
      Summable (fun n : ℕ ↦ Metric.infDist ((primalFirstIterates f g L σ τ 1 x₀ y₀ n).ofLp.2)
        (TauCeti.subdifferential (innerₗ ℝ) g
          (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ (n + 1)).ofLp.1))) ^ 2) ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist ((primalFirstIterates f g L σ τ 1 x₀ y₀ n).ofLp.1)
        (primalSolSet f g L)) atTop (𝓝 0) := by
  intro f g L σ τ x₀ y₀
  have hσ_coe : (σ : ℝ) = 1 / 4 := rfl
  have hτ_coe : (τ : ℝ) = 1 / 4 := rfl
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hf_wc : IsRhoWeaklyConvex 0 f := by
    rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl, NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hg_conv : Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} := by
    have heq : {q : ℝ × ℝ | g q.1 ≤ q.2} = {q : ℝ × ℝ | 0 ≤ q.2} := by
      ext ⟨y, r⟩; simp [g, ← EReal.coe_zero]
    rw [heq]
    intro ⟨_, r₁⟩ h₁ ⟨_, r₂⟩ h₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
    nlinarith
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_const
  have hσ_pos : 0 < σ := NNReal.coe_pos.mp (by rw [hσ_coe]; norm_num)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (by rw [hτ_coe]; norm_num)
  have hθ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hL_norm : ‖L‖ = 1 := ContinuousLinearMap.norm_id
  have hsqrt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) = 1 / 4 := by
    rw [hσ_coe, show (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hstep : (σ : ℝ) * 0 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    rw [mul_zero, zero_add, hsqrt, hL_norm]; norm_num
  have hnondeg : (0 : ℝ) < 0 ∨ L ≠ 0 := Or.inr (ContinuousLinearMap.ext_iff.not.mpr fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [L] using h 1))
  have hS_P : primalSolSet f g L = {0} := by
    ext x
    rw [mem_primalSolSet_iff, Set.mem_singleton_iff]
    constructor
    · intro ⟨_, _, h⟩
      have h0 := h 0
      rw [primalObj_apply, primalObj_apply] at h0
      dsimp only [f, g] at h0
      rw [add_zero, add_zero, abs_zero, EReal.coe_zero, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h0
      exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg x))
    · rintro rfl
      refine ⟨by simp [f, g], by simp [f, g], fun z ↦ ?_⟩
      rw [primalObj_apply, primalObj_apply]
      dsimp only [f, g]
      rw [add_zero, add_zero, abs_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact abs_nonneg z
  have hsharp : IsSharpPrimal f g L 1 := by
    refine ⟨⟨0, by simp [hS_P]⟩, one_pos, fun x ↦ ?_⟩
    have hiinf : (⨅ z : ℝ, primalObj f g L z) = 0 := by
      have h0 : primalObj f g L 0 = 0 := by simp [f, g]
      exact le_antisymm ((iInf_le (primalObj f g L) 0).trans_eq h0)
        (le_iInf fun z ↦ by simp [f, g, abs_nonneg])
    rw [hS_P, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, hiinf, sub_zero,
      primalObj_apply, one_mul]
    simp [f, g]
  have hsub_eq : ∀ w : ℝ, TauCeti.subdifferential (innerₗ ℝ) g w = {0} := fun w ↦ by
    ext v; rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
    constructor
    · intro ⟨_, _, h⟩
      have h1 := h (w + 1)
      have h2 := h (w - 1)
      dsimp only [g] at h1 h2
      rw [innerₗ_apply_apply, Real.inner_apply, zero_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h1 h2
      linarith
    · rintro rfl
      refine ⟨by simp [g], by simp [g], fun x' ↦ ?_⟩
      simp [g, innerₗ_apply_apply]
  have hsub : ∀ n : ℕ, (TauCeti.subdifferential (innerₗ ℝ) g
      (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ (n + 1)).ofLp.1))).Nonempty := fun n ↦ by
    rw [hsub_eq]; exact Set.singleton_nonempty 0
  have hgs_eq : ∀ w : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) g w =
      if w = 0 then (0 : EReal) else ⊤ := fun w ↦ by
    by_cases hw : w = 0
    · simp only [hw, ↓reduceIte, fenchelConjugate_innerₗ_eq_iSup]
      refine le_antisymm (iSup_le fun x ↦ ?_) (le_iSup_of_le 0 ?_) <;> simp [g]
    · simp only [hw, ↓reduceIte]
      by_contra htop
      obtain ⟨u₀, hu₀⟩ := hg_prop.exists_ne_top
      have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hu₀ w
      set c : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) g w).toReal
      have hle : ((c + 1 : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) g w := by
        rw [fenchelConjugate_innerₗ_eq_iSup]
        refine le_iSup_of_le ((c + 1) / w) ?_
        rw [Real.inner_apply]
        dsimp only [g]
        rw [sub_zero, EReal.coe_le_coe_iff, mul_div_cancel₀ _ hw]
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
      linarith
  have hy_succ : ∀ n : ℕ, (primalFirstIterates f g L σ τ 1 x₀ y₀ (n + 1)).ofLp.2 = 0 := by
    intro n
    rw [primalFirstIterates_snd_succ]
    set z := (primalFirstIterates f g L σ τ 1 x₀ y₀ n).ofLp.2 +
      (τ : ℝ) • L (primalFirstRelax f g L σ τ 1 x₀ y₀ (n + 1))
    have h0_mem : (0 : ℝ) ∈
        TauCeti.moreauYosidaResolvent (TauCeti.fenchelConjugate (innerₗ ℝ) g) τ z := by
      rw [TauCeti.mem_moreauYosidaResolvent_iff]
      refine ⟨edist_ne_top z 0, fun w _ ↦ ?_⟩
      by_cases hw : w = 0
      · rw [hw]
      · rw [hgs_eq w]
        simp only [hw, ↓reduceIte, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hp_mem := TauCeti.proximalMap_mem_of_nonempty
      (φ := TauCeti.fenchelConjugate (innerₗ ℝ) g) (τ := τ) (x := z) ⟨0, h0_mem⟩
    rw [TauCeti.mem_moreauYosidaResolvent_iff] at hp_mem
    have hle := hp_mem.2 0 (edist_ne_top z 0)
    by_contra hp_ne
    rw [hgs_eq _, hgs_eq 0] at hle
    simp only [hp_ne, ↓reduceIte, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos] at hle
    exact (not_le_of_gt (EReal.coe_lt_top _)) hle
  have hε0_val : Metric.infDist y₀ (TauCeti.subdifferential (innerₗ ℝ) g
      (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ 1).ofLp.1))) = 1 / 8 := by
    rw [hsub_eq, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs]
    norm_num [y₀]
  have hε_succ_val :
      ∀ k : ℕ, Metric.infDist ((primalFirstIterates f g L σ τ 1 x₀ y₀ (k + 1)).ofLp.2)
      (TauCeti.subdifferential (innerₗ ℝ) g
        (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ (k + 1 + 1)).ofLp.1))) = 0 := fun k ↦ by
    rw [hy_succ k, hsub_eq, Metric.infDist_singleton, dist_self]
  have hε₀ : 0 < Metric.infDist y₀ (TauCeti.subdifferential (innerₗ ℝ) g
      (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ 1).ofLp.1))) := by
    rw [hε0_val]; norm_num
  have hdisc : ∀ n : ℕ, ((σ : ℝ) * 0 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) *
      Metric.infDist ((primalFirstIterates f g L σ τ 1 x₀ y₀ n).ofLp.2)
        (TauCeti.subdifferential (innerₗ ℝ) g
          (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ (n + 1)).ofLp.1))) ^ 2 <
      1 ^ 2 * (σ : ℝ) * (τ : ℝ) := fun n ↦ by
    rw [mul_zero, zero_add, hsqrt, hL_norm, mul_one, hσ_coe]
    cases n with
    | zero =>
      change (1 / 4 : ℝ) * Metric.infDist y₀ _ ^ 2 < 1 ^ 2 * (1 / 4) * (1 / 4)
      rw [hε0_val]; norm_num
    | succ k => rw [hε_succ_val k]; norm_num
  have hsumm : Summable (fun n : ℕ ↦ Metric.infDist
      ((primalFirstIterates f g L σ τ 1 x₀ y₀ n).ofLp.2)
      (TauCeti.subdifferential (innerₗ ℝ) g
        (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ (n + 1)).ofLp.1))) ^ 2) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd (Finset.mem_singleton_self 0) hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hε_succ_val k, zero_pow two_ne_zero]
  have hdx0 : Metric.infDist x₀ (primalSolSet f g L) = 1 / 2 := by
    rw [hS_P, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs]; norm_num [x₀]
  have ha_eq : (σ : ℝ) * 0 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ = 1 / 4 := by
    rw [mul_zero, zero_add, hsqrt, hL_norm, mul_one]
  have hs3 : (3 / 4 : ℝ) < Real.sqrt (1 ^ 2 - (1 / 8) ^ 2 * (1 / 4) / (1 / 4 * (1 / 4))) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hinit_lo : tubeLower σ τ 0 1 ‖L‖ (Metric.infDist y₀ (TauCeti.subdifferential (innerₗ ℝ) g
      (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ 1).ofLp.1)))) ≤
      Metric.infDist x₀ (primalSolSet f g L) := by
    rw [hε0_val, hdx0, tubeLower_apply, ha_eq, hσ_coe]
    linarith
  have hinit_hi : Metric.infDist x₀ (primalSolSet f g L) ≤
      tubeUpper σ τ 0 1 ‖L‖ (Metric.infDist y₀ (TauCeti.subdifferential (innerₗ ℝ) g
        (L ((primalFirstIterates f g L σ τ 1 x₀ y₀ 1).ofLp.1)))) := by
    rw [hε0_val, hdx0, tubeUpper_apply, ha_eq, hσ_coe]
    linarith
  have htend := primalFirst_tendsto_primalSolSet_infDist_zero L hf_prop hf_lsc hf_wc hg_prop hg_conv
    hg_lsc hσ_pos hτ_pos hθ hstep hnondeg hsharp x₀ y₀ hsub hdisc hinit_lo hinit_hi hε₀ hsumm
  exact ⟨hf_prop, hf_lsc, hf_wc, hg_prop, hg_conv, hg_lsc, hσ_pos, hτ_pos, hθ, hstep, hnondeg,
    hsharp, hε₀, hsumm, htend⟩

end

end Papers.arxiv_2410_20977

end
