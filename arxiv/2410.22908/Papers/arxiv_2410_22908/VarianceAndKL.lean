module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2410_22908.MDP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KL Divergence, Variance Transfer, and Monotonicity Technical Lemmas

This module formalizes the distributional and functional inequalities used in the optimism and
regret analysis of `Fed-UCBVI` (`arXiv:2410.22908`, Lemmas C.2, D.1, E.4, and E.5).

## Main definitions

* `pmfKL`: Kullback-Leibler divergence `KL(p ‖ q)` on finite `PMF`s, bridging directly to
  Mathlib's `InformationTheory.klDiv` via `CslibFrontier.Probability.Divergence`.
* `monotoneOp`: the variance-penalized expectation operator
  `g(P, f, α) = P f + max(√(α Var_P(f)), α H)` (Eq. (29)).

## Main results

* `pmfL1Dist_le_sqrt_two_mul_kl`: Pinsker's inequality `‖p - q‖₁ ≤ √(2 KL(p ‖ q))` derived from
  `Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two`.
* `pmfExpect_sub_le_talebi`: **Lemma E.4** (`lem:talebi`, Corollary 11 of Talebi & Maillard 2018).
* `pmfVar_le_two_mul_add_two_mul`, `pmfVar_le_add_three_mul_l1`, `pmfVar_le_add_three_mul_tv`:
  **Lemma E.5** (`lem:transportation_measure`, Lemma H.9 of Tiapkin et al. 2023) plus the
  sharp TV-distance form and 1-Lipschitz truncation contraction `pmfVar_min_add_le`.
* `monotoneOp_mono`: **Lemma D.1** (`lem:monotonicity`, Lemma 14 of Zhang et al. 2021).
* `pmfExpect_sub_le_of_kl_bound`, `pmfL1Dist_le_of_kl_bound`: **Lemma C.2**
  (`lem:bernstein_kl_corr`).
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators Cslib.Probability.PMF
open InformationTheory

/-- Real-valued Kullback-Leibler divergence `(klDiv p.toMeasure q.toMeasure).toReal`
between two `PMF`s on a finite type (equipped with discrete `MeasurableSpace ⊤`). -/
@[expose] noncomputable def pmfKL {α : Type*} (p q : PMF α) : ℝ :=
  let : MeasurableSpace α := ⊤
  (klDiv p.toMeasure q.toMeasure).toReal

/-- `pmfKL p q` is nonnegative. -/
theorem pmfKL_nonneg {α : Type*} (p q : PMF α) : 0 ≤ pmfKL p q :=
  ENNReal.toReal_nonneg

section KLAndPinsker

variable {α : Type*} [Fintype α]

/-- Closed-form finite sum formula for `pmfKL p q` when `p.support ⊆ q.support`. -/
theorem pmfKL_eq_sum {p q : PMF α} (hsupp : p.support ⊆ q.support) :
    pmfKL p q = ∑ x, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  exact Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp

/-- Relation between `pmfTVDist p q` and `dist p q` from `Cslib`. -/
theorem pmfTVDist_eq_dist (p q : PMF α) : pmfTVDist p q = dist p q :=
  (Cslib.Probability.PMF.dist_eq p q).symm

/-- Pinsker's inequality in `ℓ₁`-norm: `‖p - q‖₁ ≤ √(2 KL(p ‖ q))`. -/
theorem pmfL1Dist_le_sqrt_two_mul_kl {p q : PMF α} (hsupp : p.support ⊆ q.support) :
    pmfL1Dist p q ≤ Real.sqrt (2 * pmfKL p q) := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have htv : pmfTVDist p q ≤ Real.sqrt (pmfKL p q / 2) := by
    rw [pmfTVDist_eq_dist]
    exact Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two hsupp
  have hkl0 : 0 ≤ pmfKL p q := pmfKL_nonneg p q
  calc
    pmfL1Dist p q = 2 * pmfTVDist p q := by rw [pmfTVDist_eq_half_l1]; ring
    _ ≤ 2 * Real.sqrt (pmfKL p q / 2) := by linarith
    _ = Real.sqrt (2 * pmfKL p q) := by
      have hsq : (2 * Real.sqrt (pmfKL p q / 2)) ^ 2 = 2 * pmfKL p q := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (pmfKL p q / 2)), hsq]

/-- Finite Donsker-Varadhan variational inequality for `PMF`s. -/
theorem pmfExpect_le_kl_add_log_expect_exp {p q : PMF α} (hsupp : p.support ⊆ q.support)
    (g : α → ℝ) :
    pmfExpect p g ≤ pmfKL p q + Real.log (pmfExpect q (fun x ↦ Real.exp (g x))) := by
  rw [pmfKL_eq_sum hsupp]
  set Z : ℝ := pmfExpect q (fun x ↦ Real.exp (g x))
  have hZpos : 0 < Z := by
    have hsum1 : ∑ x, (q x).toReal = 1 := pmf_sum_toReal_eq_one q
    by_contra hle
    push Not at hle
    have hzero : ∀ x : α, (q x).toReal * Real.exp (g x) = 0 := fun x ↦ by
      have hterm0 : ∀ y ∈ (Finset.univ : Finset α), 0 ≤ (q y).toReal * Real.exp (g y) :=
        fun y _ ↦ mul_nonneg (pmf_toReal_nonneg q y) (le_of_lt (Real.exp_pos _))
      have hle0 : ∑ y ∈ (Finset.univ : Finset α), (q y).toReal * Real.exp (g y) = 0 :=
        le_antisymm hle (Finset.sum_nonneg hterm0)
      exact (Finset.sum_eq_zero_iff_of_nonneg hterm0).mp hle0 x (Finset.mem_univ x)
    have hq0 : ∀ x : α, (q x).toReal = 0 := fun x ↦
      (mul_eq_zero.mp (hzero x)).resolve_right (ne_of_gt (Real.exp_pos _))
    simp [hq0] at hsum1
  -- Show `∑ p(x) (g(x) - log(p(x)/q(x)) - log Z) ≤ 0` using `log u ≤ u - 1`.
  have hterm : ∀ x : α,
      (p x).toReal * g x - (p x).toReal * Real.log ((p x).toReal / (q x).toReal) -
        (p x).toReal * Real.log Z ≤
        (q x).toReal * Real.exp (g x) / Z - (p x).toReal := by
    intro x
    by_cases hpx : p x = 0
    · simp only [hpx, ENNReal.toReal_zero, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (pmf_toReal_nonneg q x) (le_of_lt (Real.exp_pos _)))
        (le_of_lt hZpos)
    · have hp_mem : x ∈ p.support := (PMF.mem_support_iff p x).mpr hpx
      have hqx : q x ≠ 0 := (PMF.mem_support_iff q x).mp (hsupp hp_mem)
      have hp_pos : 0 < (p x).toReal :=
        ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hq_pos : 0 < (q x).toReal :=
        ENNReal.toReal_pos hqx (q.apply_ne_top x)
      set u : ℝ := (q x).toReal * Real.exp (g x) / (Z * (p x).toReal)
      have hu_pos : 0 < u := by positivity
      have hlog_u : Real.log u = g x - Real.log ((p x).toReal / (q x).toReal) - Real.log Z := by
        dsimp [u]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
          Real.log_mul (ne_of_gt hZpos) (ne_of_gt hp_pos),
          Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
        ring
      have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hp_pos)
      rw [hlog_u] at hmul
      have hrhs : (p x).toReal * (u - 1) = (q x).toReal * Real.exp (g x) / Z - (p x).toReal := by
        dsimp [u]; field_simp [ne_of_gt hp_pos, ne_of_gt hZpos]
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  have hZdiv : (∑ x, (q x).toReal * Real.exp (g x)) / Z = 1 :=
    div_self (ne_of_gt hZpos)
  rw [pmf_sum_toReal_eq_one, one_mul, hZdiv, sub_self] at hsum
  linarith [show pmfExpect p g = ∑ x, (p x).toReal * g x from rfl]

/-! ### Elementary Bennett MGF Bound and Lemma E.4 (`lem:talebi`) -/

/-- For `x ≤ 0`, `exp x ≤ 1 + x + x² / 2`. -/
private theorem exp_le_one_add_add_half_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt F (1 + t - Real.exp t) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    exact (ha.add hb).sub (Real.hasDerivAt_exp t)
  have hanti : Antitone F := antitone_of_deriv_nonpos
    (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp t]
  have h0 : F 0 ≤ F x := hanti hx
  simp only [F, Real.exp_zero] at h0
  linarith

/-- For `x ≥ 0`, `(6 - 2 x) exp x ≤ 6 + 4 x + x²`. -/
private theorem six_sub_two_mul_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (6 - 2 * x) * Real.exp x ≤ 6 + 4 * x + x ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ (6 + 4 * t + t ^ 2) - (6 - 2 * t) * Real.exp t
  let F1 : ℝ → ℝ := fun t ↦ (4 + 2 * t) - (4 - 2 * t) * Real.exp t
  let F2 : ℝ → ℝ := fun t ↦ 2 - (2 - 2 * t) * Real.exp t
  have hlin_add : ∀ (a b t : ℝ), HasDerivAt (fun s : ℝ ↦ a + b * s) b t := fun a b t ↦ by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hlin_sub : ∀ (a b t : ℝ), HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t := fun a b t ↦ by
    have h := ((hasDerivAt_id t).const_mul b).const_sub a
    simpa using h
  have hF2 : ∀ t : ℝ, HasDerivAt F2 (2 * t * Real.exp t) t := fun t ↦ by
    have hsub := ((hlin_sub 2 2 t).mul (Real.hasDerivAt_exp t)).const_sub 2
    convert hsub using 1; ring
  have hF1 : ∀ t : ℝ, HasDerivAt F1 (F2 t) t := fun t ↦ by
    have hsub := (hlin_add 4 2 t).sub ((hlin_sub 4 2 t).mul (Real.hasDerivAt_exp t))
    convert hsub using 1; dsimp [F2]; ring
  have hF : ∀ t : ℝ, HasDerivAt F (F1 t) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have hpoly : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s + s ^ 2) (4 + 2 * t) t :=
      (hlin_add 6 4 t).add hpow
    have hsub := hpoly.sub ((hlin_sub 6 2 t).mul (Real.hasDerivAt_exp t))
    convert hsub using 1; dsimp [F1]; ring
  have hmono2 : MonotoneOn F2 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hF2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF2 t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hF2 t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        positivity
  have hF2_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ F2 t := fun t ht ↦ by
    have h0 : F2 0 ≤ F2 t := hmono2 (by simp) ht ht
    simpa [F2] using h0
  have hmono1 : MonotoneOn F1 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hF1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF1 t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hF1 t).deriv]
        exact hF2_nn t (le_of_lt (by simpa [interior_Ici] using ht))
  have hF1_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ F1 t := fun t ht ↦ by
    have h0 : F1 0 ≤ F1 t := hmono1 (by simp) ht ht
    simpa [F1] using h0
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hF t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hF t).deriv]
        exact hF1_nn t (le_of_lt (by simpa [interior_Ici] using ht))
  have h0 : F 0 ≤ F x := hmono (by simp) hx hx
  simp only [F, Real.exp_zero] at h0
  linarith

/-- Bernstein-Bennett exponential inequality: for `0 ≤ u < 3` and `x ≤ u`,
`exp x ≤ 1 + x + x² / (2 (1 - u / 3))`. -/
theorem exp_le_bernstein {x u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) (hxu : x ≤ u) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - u / 3)) := by
  have hden_pos : 0 < 1 - u / 3 := by linarith
  have hden_le : 1 - u / 3 ≤ 1 := by linarith
  rcases le_or_gt x 0 with hx0 | hx0
  · calc
      Real.exp x ≤ 1 + x + x ^ 2 / 2 := exp_le_one_add_add_half_sq_of_nonpos hx0
      _ ≤ 1 + x + x ^ 2 / (2 * (1 - u / 3)) := by
        have hdiv : x ^ 2 / 2 ≤ x ^ 2 / (2 * (1 - u / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)
        linarith
  · have hx3 : 0 < 1 - x / 3 := by linarith
    have h1 := six_sub_two_mul_exp_le (le_of_lt hx0)
    have h2 : Real.exp x ≤ (6 + 4 * x + x ^ 2) / (6 - 2 * x) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 6 - 2 * x)]
      linarith
    have hrew : (6 + 4 * x + x ^ 2) / (6 - 2 * x) = 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
      have h6 : (6 : ℝ) - 2 * x ≠ 0 := by linarith
      have h3 : (2 : ℝ) * (1 - x / 3) ≠ 0 := by linarith
      rw [div_eq_iff h6]
      have : (1 + x + x ^ 2 / (2 * (1 - x / 3))) * (6 - 2 * x) =
          (1 + x) * (6 - 2 * x) + 3 * (x ^ 2 / (2 * (1 - x / 3)) * (2 * (1 - x / 3))) := by ring
      rw [this, div_mul_cancel₀ _ h3]
      ring
    rw [hrew] at h2
    have hdiv : x ^ 2 / (2 * (1 - x / 3)) ≤ x ^ 2 / (2 * (1 - u / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)
    linarith

/-- **Lemma E.4 (`lem:talebi`, Corollary 11 of Talebi & Maillard 2018)**:
For any two probability distributions `p, q` on finite `S` with `p.support ⊆ q.support` and any
function `f : S → [0, H]`,
`p f - q f ≤ √(2 Var_q(f) KL(p ‖ q)) + (2 / 3) H KL(p ‖ q)`. -/
theorem pmfExpect_sub_le_talebi {p q : PMF α} (hsupp : p.support ⊆ q.support)
    {H : ℝ} (hH : 0 ≤ H) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfH : ∀ x, f x ≤ H) :
    pmfExpect p f - pmfExpect q f ≤
      Real.sqrt (2 * pmfVar q f * pmfKL p q) + (2 / 3 : ℝ) * H * pmfKL p q := by
  set K : ℝ := pmfKL p q
  set v : ℝ := pmfVar q f
  have hK0 : 0 ≤ K := pmfKL_nonneg p q
  have hv0 : 0 ≤ v := pmfVar_nonneg q f
  -- First handle the degenerate case `v = 0` or `K = 0` or `H = 0`.
  by_cases hH0 : H = 0
  · have hfeq : ∀ x, f x = 0 := fun x ↦ le_antisymm (hH0 ▸ hfH x) (hf0 x)
    have hpf : pmfExpect p f = 0 := by simp [pmfExpect_eq_sum, hfeq]
    have hqf : pmfExpect q f = 0 := by simp [pmfExpect_eq_sum, hfeq]
    rw [hpf, hqf, sub_self]
    positivity
  have hHpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
  by_cases hKzero : K = 0
  · have hpq : p = q := by
      have h1 : pmfL1Dist p q ≤ 0 := by
        simpa [K, hKzero] using pmfL1Dist_le_sqrt_two_mul_kl hsupp
      have h0 : pmfL1Dist p q = 0 := le_antisymm h1 (pmfL1Dist_nonneg p q)
      ext x
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ abs_nonneg _)).mp h0 x
        (Finset.mem_univ x)
      have htr : (p x).toReal = (q x).toReal := sub_eq_zero.mp (abs_eq_zero.mp hterm)
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp htr
    subst hpq; simp [K, hKzero]
  have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKzero)
  -- For any `x > 0`, apply Donsker-Varadhan with `lam = x / (1 + x H / 3)`.
  have hvar_bound : ∀ x : ℝ, 0 < x →
      pmfExpect p f - pmfExpect q f ≤ K / x + (1 / 3 : ℝ) * H * K + (v / 2) * x := by
    intro x hx
    set lam : ℝ := x / (1 + x * H / 3)
    have hden : 0 < 1 + x * H / 3 := by positivity
    have hlam_pos : 0 < lam := div_pos hx hden
    have hlamH_lt3 : lam * H < 3 := by
      dsimp [lam]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      linarith
    have hlam_div : lam / (1 - lam * H / 3) = x := by
      dsimp [lam]
      have h1sub : 1 - x / (1 + x * H / 3) * H / 3 = 1 / (1 + x * H / 3) := by
        field_simp [ne_of_gt hden]; ring
      rw [h1sub]; field_simp [ne_of_gt hden]
    have hinv_lam : 1 / lam = 1 / x + H / 3 := by
      dsimp [lam]; field_simp [ne_of_gt hx, ne_of_gt hden]
    let g : α → ℝ := fun s ↦ f s - pmfExpect q f
    have hdv := pmfExpect_le_kl_add_log_expect_exp hsupp (fun s ↦ lam * g s)
    rw [pmfExpect_const_mul] at hdv
    have hmgf : pmfExpect q (fun s ↦ Real.exp (lam * g s)) ≤
        1 + (lam ^ 2 / (2 * (1 - lam * H / 3))) * v := by
      have hpt : ∀ s : α, Real.exp (lam * g s) ≤
          1 + lam * g s + (lam ^ 2 / (2 * (1 - lam * H / 3))) * (g s) ^ 2 := fun s ↦ by
        have hgs : g s ≤ H := by
          dsimp [g]; linarith [hfH s, pmfExpect_nonneg q hf0]
        have hle := exp_le_bernstein (u := lam * H) (by positivity) hlamH_lt3
          (mul_le_mul_of_nonneg_left hgs (le_of_lt hlam_pos))
        have hrw : (lam * g s) ^ 2 / (2 * (1 - lam * H / 3)) =
            lam ^ 2 / (2 * (1 - lam * H / 3)) * (g s) ^ 2 := by ring
        linarith
      calc
        pmfExpect q (fun s ↦ Real.exp (lam * g s))
            ≤ pmfExpect q (fun s ↦ 1 + lam * g s +
                (lam ^ 2 / (2 * (1 - lam * H / 3))) * (g s) ^ 2) := pmfExpect_mono q hpt
        _ = 1 + lam * pmfExpect q g +
              (lam ^ 2 / (2 * (1 - lam * H / 3))) * pmfExpect q (fun s ↦ (g s) ^ 2) := by
          rw [pmfExpect_add, pmfExpect_add, pmfExpect_const, pmfExpect_const_mul,
            pmfExpect_const_mul]
        _ = 1 + (lam ^ 2 / (2 * (1 - lam * H / 3))) * v := by
          have hqg : pmfExpect q g = 0 := by simp [g, pmfExpect_sub, pmfExpect_const]
          rw [hqg, mul_zero, add_zero]; rfl
    have hlog_le : Real.log (pmfExpect q (fun s ↦ Real.exp (lam * g s))) ≤
        (lam ^ 2 / (2 * (1 - lam * H / 3))) * v := by
      have hpos_e : 0 < pmfExpect q (fun s ↦ Real.exp (lam * g s)) := by
        have hsum1 : ∑ s, (q s).toReal = 1 := pmf_sum_toReal_eq_one q
        by_contra hle
        push Not at hle
        have h0 : ∀ s, (q s).toReal * Real.exp (lam * g s) = 0 := fun s ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
            mul_nonneg (pmf_toReal_nonneg q y) (le_of_lt (Real.exp_pos _)))).mp
            (le_antisymm hle (Finset.sum_nonneg fun y _ ↦
              mul_nonneg (pmf_toReal_nonneg q y) (le_of_lt (Real.exp_pos _)))) s (Finset.mem_univ s)
        have hq0 : ∀ s, (q s).toReal = 0 := fun s ↦
          (mul_eq_zero.mp (h0 s)).resolve_right (ne_of_gt (Real.exp_pos _))
        simp [hq0] at hsum1
      calc
        Real.log (pmfExpect q (fun s ↦ Real.exp (lam * g s)))
            ≤ pmfExpect q (fun s ↦ Real.exp (lam * g s)) - 1 :=
          Real.log_le_sub_one_of_pos hpos_e
        _ ≤ (lam ^ 2 / (2 * (1 - lam * H / 3))) * v := by linarith
    have hpg : pmfExpect p g = pmfExpect p f - pmfExpect q f := by
      simp [g, pmfExpect_sub, pmfExpect_const]
    rw [hpg] at hdv
    have hcomb : lam * (pmfExpect p f - pmfExpect q f) ≤
        K + (lam ^ 2 / (2 * (1 - lam * H / 3))) * v := le_trans hdv (by linarith)
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hlam_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hlam_pos), add_div] at hdiv
    have h1 : K / lam = K / x + (1 / 3 : ℝ) * H * K := by
      rw [div_eq_mul_inv, show lam⁻¹ = 1 / lam by ring, hinv_lam]; ring
    have h2 : (lam ^ 2 / (2 * (1 - lam * H / 3)) * v) / lam = (v / 2) * x := by
      have h1sub : 1 - lam * H / 3 ≠ 0 := by linarith
      have hrw : (lam ^ 2 / (2 * (1 - lam * H / 3)) * v) / lam =
          (v / 2) * (lam / (1 - lam * H / 3)) := by
        field_simp [ne_of_gt hlam_pos, h1sub]
      rw [hrw, hlam_div]
    linarith
  by_cases hvzero : v = 0
  · -- When `v = 0`, `f` is constant on `q.support`, hence on `p.support`, so `p f = q f`.
    have hconst : ∀ s : α, s ∈ q.support → f s = pmfExpect q f := by
      intro s hs
      have hqpos : 0 < (q s).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff q s).mp hs) (q.apply_ne_top s)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
        mul_nonneg (pmf_toReal_nonneg q y) (sq_nonneg _))).mp hvzero s (Finset.mem_univ s)
      have hsq0 : (f s - pmfExpect q f) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hqpos)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hp_eq : pmfExpect p f = pmfExpect q f := by
      calc
        pmfExpect p f = ∑ s, (p s).toReal * pmfExpect q f := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hps : p s = 0
          · simp [hps]
          · rw [hconst s (hsupp ((PMF.mem_support_iff p s).mpr hps))]
        _ = pmfExpect q f := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hp_eq, sub_self]
    positivity
  · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvzero)
    set x : ℝ := Real.sqrt (2 * K / v)
    have hxpos : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hopt := hvar_bound x hxpos
    have hpair : K / x + (v / 2) * x = Real.sqrt (2 * v * K) := by
      have hsq : (K / x + (v / 2) * x) ^ 2 = 2 * v * K := by
        have hx2 : x ^ 2 = 2 * K / v := Real.sq_sqrt (by positivity)
        have hstep : (K / x + (v / 2) * x) ^ 2 =
            K ^ 2 / x ^ 2 + K * v + v ^ 2 / 4 * x ^ 2 := by
          field_simp [ne_of_gt hxpos]; ring
        rw [hstep, hx2]
        field_simp [ne_of_gt hvpos]; ring
      have hnn : 0 ≤ K / x + (v / 2) * x := by positivity
      rw [← Real.sqrt_sq hnn, hsq]
    have hthird : (1 / 3 : ℝ) * H * K ≤ (2 / 3 : ℝ) * H * K := by nlinarith
    linarith

/-! ### Variance Transfer Lemmas (Lemma E.5, `lem:transportation_measure`) -/

/-- **Lemma E.5 (`eq:function_transfert`, Lemma H.9 of Tiapkin et al. 2023)**:
For `f, g : S → [0, b]`, `Var_p(f) ≤ 2 Var_p(g) + 2 b · p |f - g|`. -/
theorem pmfVar_le_two_mul_add_two_mul (p : PMF α) {b : ℝ} {f g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b)
    (hg0 : ∀ x, 0 ≤ g x) (hgb : ∀ x, g x ≤ b) :
    pmfVar p f ≤ 2 * pmfVar p g + 2 * b * pmfExpect p (fun x ↦ |f x - g x|) := by
  let h : α → ℝ := fun x ↦ f x - g x
  have hdecomp : ∀ x, (f x - pmfExpect p f) ^ 2 ≤
      2 * (g x - pmfExpect p g) ^ 2 + 2 * (h x - pmfExpect p h) ^ 2 := by
    intro x
    have hid : f x - pmfExpect p f = (g x - pmfExpect p g) + (h x - pmfExpect p h) := by
      dsimp [h]; rw [pmfExpect_sub]; ring
    rw [hid]
    nlinarith [sq_nonneg ((g x - pmfExpect p g) - (h x - pmfExpect p h))]
  have h1 : pmfVar p f ≤ 2 * pmfVar p g + 2 * pmfVar p h := by
    calc
      pmfVar p f ≤ pmfExpect p (fun x ↦
          2 * (g x - pmfExpect p g) ^ 2 + 2 * (h x - pmfExpect p h) ^ 2) :=
        pmfExpect_mono p hdecomp
      _ = 2 * pmfVar p g + 2 * pmfVar p h := by
        rw [pmfExpect_add, pmfExpect_const_mul, pmfExpect_const_mul]; rfl
  have hvarh : pmfVar p h ≤ b * pmfExpect p (fun x ↦ |h x|) := by
    rw [pmfVar_eq_expect_sq_sub_sq]
    have hsq : pmfExpect p (fun x ↦ (h x) ^ 2) ≤ b * pmfExpect p (fun x ↦ |h x|) := by
      rw [← pmfExpect_const_mul]
      refine pmfExpect_mono p fun x ↦ ?_
      have habs : |h x| ≤ b := abs_le.mpr ⟨by dsimp [h]; linarith [hf0 x, hgb x],
        by dsimp [h]; linarith [hfb x, hg0 x]⟩
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    linarith [sq_nonneg (pmfExpect p h)]
  linarith

/-- Sharp TV-distance version of `eq:distribution_transfert`:
`Var_q(f) ≤ Var_p(f) + 3 b² ‖p - q‖_TV` for `f : S → [0, b]`. -/
theorem pmfVar_le_add_three_mul_tv (p q : PMF α) {b : ℝ} (hb : 0 ≤ b) {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b) :
    pmfVar q f ≤ pmfVar p f + 3 * b ^ 2 * pmfTVDist p q := by
  rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq]
  have h1 : pmfExpect q (fun x ↦ f x ^ 2) - pmfExpect p (fun x ↦ f x ^ 2) ≤
      pmfTVDist p q * b ^ 2 := by
    rw [pmfTVDist_comm]
    refine (le_abs_self _).trans (abs_pmfExpect_sub_le_tv_of_mem_Icc q p (fun x ↦ f x ^ 2)
      (fun x ↦ sq_nonneg _) (fun x ↦ ?_))
    nlinarith [hf0 x, hfb x]
  have h2 : |pmfExpect p f - pmfExpect q f| ≤ pmfTVDist p q * b :=
    abs_pmfExpect_sub_le_tv_of_mem_Icc p q f hf0 hfb
  have hsum : pmfExpect p f + pmfExpect q f ≤ 2 * b := by
    linarith [pmfExpect_le_const p hfb, pmfExpect_le_const q hfb]
  have hsum_nn : 0 ≤ pmfExpect p f + pmfExpect q f :=
    add_nonneg (pmfExpect_nonneg p hf0) (pmfExpect_nonneg q hf0)
  have h3 : (pmfExpect p f) ^ 2 - (pmfExpect q f) ^ 2 ≤ 2 * b ^ 2 * pmfTVDist p q := by
    have hfac : (pmfExpect p f) ^ 2 - (pmfExpect q f) ^ 2 =
        (pmfExpect p f + pmfExpect q f) * (pmfExpect p f - pmfExpect q f) := by ring
    rw [hfac]
    calc
      (pmfExpect p f + pmfExpect q f) * (pmfExpect p f - pmfExpect q f)
          ≤ (pmfExpect p f + pmfExpect q f) * |pmfExpect p f - pmfExpect q f| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hsum_nn
      _ ≤ (2 * b) * (pmfTVDist p q * b) :=
        mul_le_mul hsum h2 (abs_nonneg _) (by positivity)
      _ = 2 * b ^ 2 * pmfTVDist p q := by ring
  linarith

/-- **Lemma E.5 (`eq:distribution_transfert`, Lemma H.9 of Tiapkin et al. 2023)**:
For `f : S → [0, b]`, `Var_q(f) ≤ Var_p(f) + 3 b² ‖p - q‖₁`. -/
theorem pmfVar_le_add_three_mul_l1 (p q : PMF α) {b : ℝ} (hb : 0 ≤ b) {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b) :
    pmfVar q f ≤ pmfVar p f + 3 * b ^ 2 * pmfL1Dist p q := by
  have h := pmfVar_le_add_three_mul_tv p q hb hf0 hfb
  rw [pmfTVDist_eq_half_l1] at h
  have hnn : 0 ≤ pmfL1Dist p q := pmfL1Dist_nonneg p q
  nlinarith [sq_nonneg b]

/-- Pairwise variance identity: `2 Var_p(f) = ∑_x ∑_y p(x) p(y) (f(x) - f(y))²`. -/
theorem two_mul_pmfVar_eq_double_sum (p : PMF α) (f : α → ℝ) :
    2 * pmfVar p f = ∑ x, ∑ y, (p x).toReal * (p y).toReal * (f x - f y) ^ 2 := by
  rw [pmfVar_eq_expect_sq_sub_sq, pmfExpect_eq_sum, pmfExpect_eq_sum]
  have h1 : ∀ x y : α,
      (p x).toReal * (p y).toReal * (f x - f y) ^ 2 =
        (p x).toReal * f x ^ 2 * (p y).toReal +
        (p x).toReal * ((p y).toReal * f y ^ 2) -
        2 * ((p x).toReal * f x) * ((p y).toReal * f y) := fun x y ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, pmf_sum_toReal_eq_one, mul_one, one_mul]
  ring

/-- 1-Lipschitz truncation contracts variance: `Var_p(fun x ↦ min (f x + c) H) ≤ Var_p(f)`. -/
theorem pmfVar_min_add_le (p : PMF α) (f : α → ℝ) (c H : ℝ) :
    pmfVar p (fun x ↦ min (f x + c) H) ≤ pmfVar p f := by
  have h2 : 2 * pmfVar p (fun x ↦ min (f x + c) H) ≤ 2 * pmfVar p f := by
    rw [two_mul_pmfVar_eq_double_sum, two_mul_pmfVar_eq_double_sum]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pmf_toReal_nonneg p x) (pmf_toReal_nonneg p y))
    have hlip : |min (f x + c) H - min (f y + c) H| ≤ |f x - f y| := by
      rw [abs_le]
      rcases le_total (f x + c) H with hx | hx <;> rcases le_total (f y + c) H with hy | hy
      · simp only [min_eq_left hx, min_eq_left hy, add_sub_add_right_eq_sub]
        exact ⟨neg_abs_le _, le_abs_self _⟩
      · simp only [min_eq_left hx, min_eq_right hy]
        exact ⟨by linarith [neg_abs_le (f x - f y)], by linarith [abs_nonneg (f x - f y)]⟩
      · simp only [min_eq_right hx, min_eq_left hy]
        exact ⟨by linarith [abs_nonneg (f x - f y)], by linarith [le_abs_self (f x - f y)]⟩
      · simp only [min_eq_right hx, min_eq_right hy, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    rw [← sq_abs (min (f x + c) H - min (f y + c) H), ← sq_abs (f x - f y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  linarith

/-! ### Monotonicity Lemma (Lemma D.1, `lem:monotonicity`, Lemma 14 of Zhang et al. 2021) -/

/-- The variance-penalized expectation operator
`g(P, f, α) = P f + max(√(α Var_P(f)), α H)` (Eq. (29)). -/
@[expose] noncomputable def monotoneOp (p : PMF α) (H αr : ℝ) (f : α → ℝ) : ℝ :=
  pmfExpect p f + max (Real.sqrt (αr * pmfVar p f)) (αr * H)

/-- Explicit formula for the variance-penalized expectation operator `monotoneOp`. -/
theorem monotoneOp_eq (p : PMF α) (H αr : ℝ) (f : α → ℝ) :
    monotoneOp p H αr f = pmfExpect p f + max (Real.sqrt (αr * pmfVar p f)) (αr * H) := rfl

/-- Single-coordinate monotonicity step for `monotoneOp`. -/
private theorem monotoneOp_update_le (p : PMF α) {H αr : ℝ} (hα : 0 < αr)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfH : ∀ x, f x ≤ H)
    [DecidableEq α] (s₀ : α) {y : ℝ} (hfy : f s₀ ≤ y) :
    monotoneOp p H αr f ≤ monotoneOp p H αr (Function.update f s₀ y) := by
  set g : α → ℝ := Function.update f s₀ y
  set Δ : ℝ := y - f s₀
  set p₀ : ℝ := (p s₀).toReal
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hfy
  have hp₀ : 0 ≤ p₀ := pmf_toReal_nonneg p s₀
  have hp₀1 : p₀ ≤ 1 := pmf_toReal_le_one p s₀
  have hH0 : 0 ≤ H := le_trans (hf0 s₀) (hfH s₀)
  have hμ : pmfExpect p g = pmfExpect p f + p₀ * Δ := by
    have hsub : pmfExpect p g - pmfExpect p f = p₀ * Δ := by
      rw [← pmfExpect_sub, pmfExpect_eq_sum, Finset.sum_eq_single s₀]
      · simp [g, Δ, p₀]
      · intro s _ hne; simp [g, Function.update_of_ne hne]
      · intro hm; exact absurd (Finset.mem_univ s₀) hm
    linarith
  have hsq_diff : pmfExpect p (fun s ↦ g s ^ 2) - pmfExpect p (fun s ↦ f s ^ 2) =
      p₀ * (y ^ 2 - f s₀ ^ 2) := by
    rw [← pmfExpect_sub, pmfExpect_eq_sum, Finset.sum_eq_single s₀]
    · simp [g, p₀]
    · intro s _ hne; simp [g, Function.update_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ s₀) hm
  have hv_diff : pmfVar p f - pmfVar p g =
      p₀ * Δ * (2 * (pmfExpect p f - f s₀) - (1 - p₀) * Δ) := by
    rw [pmfVar_eq_expect_sq_sub_sq, pmfVar_eq_expect_sq_sub_sq]
    have hysq : y ^ 2 - f s₀ ^ 2 = Δ * (2 * f s₀ + Δ) := by dsimp [Δ]; ring
    rw [hμ]
    linarith [hsq_diff, hysq]
  have hv_le : pmfVar p f - pmfVar p g ≤ 2 * p₀ * Δ * H := by
    rw [hv_diff]
    have h1 : pmfExpect p f - f s₀ ≤ H := by linarith [pmfExpect_le_const p hfH, hf0 s₀]
    have h2 : 0 ≤ (1 - p₀) * Δ := mul_nonneg (by linarith) hΔ
    have h3 : 2 * (pmfExpect p f - f s₀) - (1 - p₀) * Δ ≤ 2 * H := by linarith
    have h4 : 0 ≤ p₀ * Δ := mul_nonneg hp₀ hΔ
    nlinarith
  unfold monotoneOp
  rw [hμ]
  set a : ℝ := max (Real.sqrt (αr * pmfVar p f)) (αr * H)
  set b : ℝ := max (Real.sqrt (αr * pmfVar p g)) (αr * H)
  by_cases hcase : Real.sqrt (αr * pmfVar p f) ≤ αr * H
  · have ha : a = αr * H := max_eq_right hcase
    have hb : αr * H ≤ b := le_max_right _ _
    have hpd : 0 ≤ p₀ * Δ := mul_nonneg hp₀ hΔ
    linarith
  · push Not at hcase
    have ha_eq : a = Real.sqrt (αr * pmfVar p f) := max_eq_left (le_of_lt hcase)
    have ha_gt : αr * H < a := ha_eq ▸ hcase
    have hb_ge : αr * H ≤ b := le_max_right _ _
    have hab_pos : 0 < a + b := by linarith [mul_nonneg (le_of_lt hα) hH0]
    have ha_sq : a ^ 2 = αr * pmfVar p f := by
      rw [ha_eq, Real.sq_sqrt (mul_nonneg (le_of_lt hα) (pmfVar_nonneg p f))]
    have hb_sq : αr * pmfVar p g ≤ b ^ 2 := by
      have hbg : Real.sqrt (αr * pmfVar p g) ≤ b := le_max_left _ _
      calc
        αr * pmfVar p g = (Real.sqrt (αr * pmfVar p g)) ^ 2 :=
          (Real.sq_sqrt (mul_nonneg (le_of_lt hα) (pmfVar_nonneg p g))).symm
        _ ≤ b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbg 2
    have hdiff_sq : (a - b) * (a + b) ≤ (p₀ * Δ) * (a + b) := by
      calc
        (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
        _ ≤ αr * (pmfVar p f - pmfVar p g) := by linarith
        _ ≤ αr * (2 * p₀ * Δ * H) := mul_le_mul_of_nonneg_left hv_le (le_of_lt hα)
        _ = (p₀ * Δ) * (2 * (αr * H)) := by ring
        _ ≤ (p₀ * Δ) * (a + b) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp₀ hΔ)
    have hab : a - b ≤ p₀ * Δ := le_of_mul_le_mul_right hdiff_sq hab_pos
    linarith

/-- **Lemma D.1 (`lem:monotonicity`, Lemma 14 of Zhang et al. 2021)**:
For any probability measure `p` on finite `S`, `α > 0`, and `f, g : S → [0, H]` with `f ≤ g`
pointwise, `g(p, f, α) ≤ g(p, g, α)`. -/
theorem monotoneOp_mono (p : PMF α) {H αr : ℝ} (hα : 0 < αr)
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hgH : ∀ x, g x ≤ H) (hfg : ∀ x, f x ≤ g x) :
    monotoneOp p H αr f ≤ monotoneOp p H αr g := by
  classical
  -- Update coordinates one by one over `Finset.univ`.
  have hind : ∀ (s : Finset α),
      monotoneOp p H αr f ≤ monotoneOp p H αr (fun x ↦ if x ∈ s then g x else f x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      refine ih.trans ?_
      set cur : α → ℝ := fun x ↦ if x ∈ s then g x else f x
      have hupd : (fun x ↦ if x ∈ insert a s then g x else f x) = Function.update cur a (g a) := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [Function.update_self]
        · simp [hxa, cur]
      rw [hupd]
      refine monotoneOp_update_le p hα ?_ ?_ a ?_
      · intro x; dsimp [cur]; split_ifs
        · exact le_trans (hf0 x) (hfg x)
        · exact hf0 x
      · intro x; dsimp [cur]; split_ifs
        · exact hgH x
        · exact le_trans (hfg x) (hgH x)
      · dsimp [cur]; simp [ha, hfg a]
  simpa using hind Finset.univ

/-! ### Lemma C.2 (`lem:bernstein_kl_corr`) -/

/-- **Lemma C.2 (`lem:bernstein_kl_corr`, first inequality)**:
If `KL(p ‖ q) ≤ B` and `f : S → [0, H]` with `H ≥ 1`, then
`(p - q) f ≤ (1 / H) q f + 2 H² B`. -/
theorem pmfExpect_sub_le_of_kl_bound {p q : PMF α} (hsupp : p.support ⊆ q.support)
    {H B : ℝ} (hH : 1 ≤ H) (hkl : pmfKL p q ≤ B)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfH : ∀ x, f x ≤ H) :
    pmfExpect p f - pmfExpect q f ≤ (1 / H) * pmfExpect q f + 2 * H ^ 2 * B := by
  have hHpos : 0 < H := by linarith
  have hB0 : 0 ≤ B := le_trans (pmfKL_nonneg p q) hkl
  have htalebi := pmfExpect_sub_le_talebi hsupp (le_of_lt hHpos) hf0 hfH
  have hvar : pmfVar q f ≤ H * pmfExpect q f := pmfVar_le_mul_expect q hf0 hfH
  have hqf0 : 0 ≤ pmfExpect q f := pmfExpect_nonneg q hf0
  have hkl0 : 0 ≤ pmfKL p q := pmfKL_nonneg p q
  have hsqrt : Real.sqrt (2 * pmfVar q f * pmfKL p q) ≤
      (1 / H) * pmfExpect q f + H ^ 2 * pmfKL p q := by
    have h1 : 2 * pmfVar q f * pmfKL p q ≤
        2 * ((1 / H) * pmfExpect q f) * (H ^ 2 * pmfKL p q) := by
      have heq : 2 * ((1 / H) * pmfExpect q f) * (H ^ 2 * pmfKL p q) =
          2 * (H * pmfExpect q f) * pmfKL p q := by
        field_simp [ne_of_gt hHpos]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (by norm_num)) hkl0
    have hamgm : 2 * ((1 / H) * pmfExpect q f) * (H ^ 2 * pmfKL p q) ≤
        ((1 / H) * pmfExpect q f + H ^ 2 * pmfKL p q) ^ 2 := by
      nlinarith [sq_nonneg ((1 / H) * pmfExpect q f - H ^ 2 * pmfKL p q)]
    have hnn : 0 ≤ (1 / H) * pmfExpect q f + H ^ 2 * pmfKL p q := by positivity
    calc
      Real.sqrt (2 * pmfVar q f * pmfKL p q)
          ≤ Real.sqrt (((1 / H) * pmfExpect q f + H ^ 2 * pmfKL p q) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans hamgm)
      _ = (1 / H) * pmfExpect q f + H ^ 2 * pmfKL p q := Real.sqrt_sq hnn
  have hlin : H ^ 2 * pmfKL p q + (2 / 3 : ℝ) * H * pmfKL p q ≤ 2 * H ^ 2 * B := by
    have hHle : H ≤ H ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Lemma C.2 (`lem:bernstein_kl_corr`, second inequality)**:
If `KL(p ‖ q) ≤ B`, then `‖p - q‖₁ ≤ √(2 B)`. -/
theorem pmfL1Dist_le_of_kl_bound {p q : PMF α} (hsupp : p.support ⊆ q.support)
    {B : ℝ} (hkl : pmfKL p q ≤ B) :
    pmfL1Dist p q ≤ Real.sqrt (2 * B) :=
  (pmfL1Dist_le_sqrt_two_mul_kl hsupp).trans (Real.sqrt_le_sqrt (by linarith))

end KLAndPinsker

end Papers.arxiv_2410_22908
