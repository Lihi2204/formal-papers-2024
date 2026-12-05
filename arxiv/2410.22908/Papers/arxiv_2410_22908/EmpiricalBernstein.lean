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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_22908.KLDeviation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_22908.EntropyTensorization
import TauCeti.MeasureTheory.Integral.Entropy

/-!
# Empirical Bernstein Inequality (Maurer & Pontil, 2009)

This module proves unconditionally under standard Lean axioms **Lemma E.7**
(`lem:empiricalbernstein`, Theorem 4 of Maurer & Pontil 2009) from `arXiv:2410.22908`,
Appendix E.2, via tensorization of entropy on product probability spaces, the self-bounding
property of the empirical variance sum of squares, the Herbst method with closed-form integrating
factor `1 - exp(-s)`, and Bennett's inequality.

## Main definitions

* `empMean`: empirical mean `(1 / n) ∑ i, x i`.
* `empVar`: empirical variance `(1 / n) ∑ i, (x i - empMean x)²` (`Ŷ_n` in Lemma E.7).

## Main results

* `empirical_bernstein_one_sided_lower`, `empirical_bernstein_one_sided_upper`: exact one-sided
  Maurer & Pontil (2009) Theorem 4 with `log(2 / δ)` and exact constant `7 / 3`.
* `empirical_bernstein_two_sided`: sharp two-sided Empirical Bernstein inequality with
  `log(3 / δ)`.
* `empirical_bernstein_two_sided_scaled`: scaled `[0, b]` two-sided Empirical Bernstein bound
  for value functions in `[0, H]`.
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory

/-- Empirical mean `(1 / n) ∑ i, x i` of `n` real samples. -/
@[expose] noncomputable def empMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Formula for the empirical mean of `n` samples. -/
theorem empMean_eq_div_sum {n : ℕ} (x : Fin n → ℝ) :
    empMean x = (∑ i : Fin n, x i) / (n : ℝ) := rfl

/-- Empirical variance `(1 / n) ∑ i, (x i - empMean x)²` (`Ŷ_n` in Lemma E.7). -/
@[expose] noncomputable def empVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - empMean x) ^ 2) / (n : ℝ)

/-- Formula for the empirical variance of `n` samples. -/
theorem empVar_eq_div_sum {n : ℕ} (x : Fin n → ℝ) :
    empVar x = (∑ i : Fin n, (x i - empMean x) ^ 2) / (n : ℝ) := rfl

theorem empVar_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ empVar x := by
  dsimp [empVar]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-! ### Self-bounding empirical variance sum of squares & Maurer–Pontil Theorem 10 -/

section SelfBoundingVariance

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [clamp01]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp01_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp [clamp01]
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_const.min measurable_id)

private noncomputable def clampedSS (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (clamp01 (x i) - (∑ j : Fin n, clamp01 (x j)) / (n : ℝ)) ^ 2

private noncomputable def clampedSSErase (n : ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase k,
    (clamp01 (x j) - (∑ r ∈ Finset.univ.erase k, clamp01 (x r)) / ((n : ℝ) - 1)) ^ 2

private theorem measurable_clampedSS (n : ℕ) : Measurable (clampedSS n) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine ((measurable_clamp01.comp (measurable_pi_apply i)).sub ?_).pow_const 2
  exact (Finset.measurable_sum _ fun j _ ↦
    measurable_clamp01.comp (measurable_pi_apply j)).div_const _

private theorem measurable_clampedSSErase (n : ℕ) (k : Fin n) :
    Measurable (clampedSSErase n k) := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  refine ((measurable_clamp01.comp (measurable_pi_apply j)).sub ?_).pow_const 2
  exact (Finset.measurable_sum _ fun r _ ↦
    measurable_clamp01.comp (measurable_pi_apply r)).div_const _

private theorem measurable_update_coord {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    Measurable (fun y : ℝ ↦ Function.update x k y) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp only [Function.update_self]; exact measurable_id
  · simp only [Function.update_of_ne hjk]; exact measurable_const

private theorem measurable_update_prod {n : ℕ} (k : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simpa using measurable_snd
  · simp only [Function.update_of_ne hjk]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem measurable_int_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₂ : Measure β} [SFinite μ₂] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun x : α ↦ ∫ y : β, f (x, y) ∂μ₂) :=
  (show StronglyMeasurable (Function.uncurry fun x y ↦ f (x, y)) from
    hf.stronglyMeasurable).integral_prod_right.measurable

private theorem measurable_int_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} [SFinite μ₁] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun y : β ↦ ∫ x : α, f (x, y) ∂μ₁) :=
  (show StronglyMeasurable (Function.uncurry fun x y ↦ f (x, y)) from
    hf.stronglyMeasurable).integral_prod_left.measurable

private theorem clampedSSErase_update (n : ℕ) (k : Fin n) (x : Fin n → ℝ) (y : ℝ) :
    clampedSSErase n k (Function.update x k y) = clampedSSErase n k x := by
  dsimp [clampedSSErase]
  have hsum : ∑ r ∈ Finset.univ.erase k, clamp01 (Function.update x k y r) =
      ∑ r ∈ Finset.univ.erase k, clamp01 (x r) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [hsum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem clampedSS_sub_erase_ident {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (x : Fin n → ℝ) :
    let u : Fin n → ℝ := fun i ↦ clamp01 (x i)
    let m : ℝ := (∑ j : Fin n, u j) / (n : ℝ)
    let mk : ℝ := (∑ j ∈ Finset.univ.erase k, u j) / ((n : ℝ) - 1)
    clampedSS n x - clampedSSErase n k x = (((n : ℝ) - 1) / (n : ℝ)) * (u k - mk) ^ 2 ∧
    clampedSS n x - clampedSSErase n k x = ((n : ℝ) / ((n : ℝ) - 1)) * (u k - m) ^ 2 := by
  intro u m mk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hS : ∑ j : Fin n, u j = u k + ∑ j ∈ Finset.univ.erase k, u j :=
    (Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)).symm
  have hSk : ∑ j ∈ Finset.univ.erase k, u j = ((n : ℝ) - 1) * mk := by
    dsimp [mk]; field_simp [hn1_pos.ne']
  have hm_rel : m = (u k + ((n : ℝ) - 1) * mk) / (n : ℝ) := by
    dsimp [m]; rw [hS, hSk]
  have hdiff1 : mk - m = (mk - u k) / (n : ℝ) := by
    rw [hm_rel]; field_simp [hn_pos.ne']; ring
  have hdiff2 : u k - m = (((n : ℝ) - 1) / (n : ℝ)) * (u k - mk) := by
    rw [hm_rel]; field_simp [hn_pos.ne']; ring
  have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hparallel : ∑ j ∈ Finset.univ.erase k, (u j - m) ^ 2 =
      clampedSSErase n k x + ((n : ℝ) - 1) * (mk - m) ^ 2 := by
    have hexp : ∀ j ∈ Finset.univ.erase k,
        (u j - m) ^ 2 = (u j - mk) ^ 2 + 2 * (mk - m) * (u j - mk) + (mk - m) ^ 2 :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    have hzero : ∑ j ∈ Finset.univ.erase k, (u j - mk) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hSk, sub_self]
    rw [hzero, mul_zero, add_zero]
    rfl
  have hsplit : clampedSS n x = (u k - m) ^ 2 + ∑ j ∈ Finset.univ.erase k, (u j - m) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ (u j - m) ^ 2) (Finset.mem_univ k)).symm
  have h1 : clampedSS n x - clampedSSErase n k x = (((n : ℝ) - 1) / (n : ℝ)) * (u k - mk) ^ 2 := by
    rw [hsplit, hparallel, hdiff1, hdiff2]
    field_simp [hn_pos.ne']; ring
  refine ⟨h1, ?_⟩
  rw [h1, hdiff2]
  field_simp [hn_pos.ne', hn1_pos.ne']

private theorem clampedSS_self_bounding {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (0 ≤ clampedSS n x ∧ clampedSS n x ≤ (n : ℝ)) ∧
    (∀ k : Fin n, 0 ≤ clampedSS n x - clampedSSErase n k x ∧
      clampedSS n x - clampedSSErase n k x ≤ 1) ∧
    (∑ k : Fin n, (clampedSS n x - clampedSSErase n k x) ^ 2 ≤ clampedSS n x) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbounds : ∀ k : Fin n,
      0 ≤ clampedSS n x - clampedSSErase n k x ∧
      clampedSS n x - clampedSSErase n k x ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    intro k
    have hid := (clampedSS_sub_erase_ident hn k x).1
    rw [hid]
    refine ⟨by positivity, ?_⟩
    have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hmk0 : 0 ≤ (∑ j ∈ Finset.univ.erase k, clamp01 (x j)) / ((n : ℝ) - 1) :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ (clamp01_mem (x j)).1) hn1_pos.le
    have hmk1 : (∑ j ∈ Finset.univ.erase k, clamp01 (x j)) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hn1_pos]
      calc
        ∑ j ∈ Finset.univ.erase k, clamp01 (x j) ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (clamp01_mem (x j)).2
        _ = (n : ℝ) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsq1 :
        (clamp01 (x k) - (∑ j ∈ Finset.univ.erase k, clamp01 (x j)) / ((n : ℝ) - 1)) ^ 2 ≤ 1 := by
      have hxk := clamp01_mem (x k)
      nlinarith [hxk.1, hxk.2, hmk0, hmk1]
    nlinarith [div_nonneg hn1_pos.le hn_pos.le]
  have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
  refine ⟨⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩,
    fun k ↦ ⟨(hbounds k).1, (hbounds k).2.trans hle1⟩, ?_⟩
  · have hm0 : 0 ≤ (∑ j : Fin n, clamp01 (x j)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ (clamp01_mem (x j)).1) hn_pos.le
    have hm1 : (∑ j : Fin n, clamp01 (x j)) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      calc
        ∑ j : Fin n, clamp01 (x j) ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (clamp01_mem (x j)).2
        _ = (n : ℝ) := by simp
    calc
      clampedSS n x ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hxi := clamp01_mem (x i); nlinarith [hxi.1, hxi.2, hm0, hm1]
      _ = (n : ℝ) := by simp
  · calc
      ∑ k : Fin n, (clampedSS n x - clampedSSErase n k x) ^ 2
          ≤ ∑ k : Fin n, (((n : ℝ) - 1) / (n : ℝ)) * (clampedSS n x - clampedSSErase n k x) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hbk := hbounds k
        nlinarith [hbk.1, hbk.2]
      _ = ∑ k : Fin n, (clamp01 (x k) - (∑ j : Fin n, clamp01 (x j)) / (n : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(clampedSS_sub_erase_ident hn k x).2]
        field_simp [hn_pos.ne', hn1_pos.ne']
      _ = clampedSS n x := rfl

private theorem integral_clampedSS_eq {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let m := ∫ y, clamp01 y ∂ν
    let σsq := ∫ y, (clamp01 y - m) ^ 2 ∂ν
    ∫ x, clampedSS n x ∂P = ((n : ℝ) - 1) * σsq := by
  intro P m σsq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ → ℝ := fun y ↦ clamp01 y - m
  have hc_meas : Measurable c := measurable_clamp01.sub measurable_const
  have hc_bdd : ∀ y, |c y| ≤ 1 := by
    intro y
    have hm_b := integral_mem_Icc_of_prob
      (integrable_of_bdd (μ := ν) measurable_clamp01 (C := 1) fun t ↦ by
        rw [abs_of_nonneg (clamp01_mem t).1]; exact (clamp01_mem t).2)
      (fun t ↦ (clamp01_mem t).1) (fun t ↦ (clamp01_mem t).2)
    have hy := clamp01_mem y
    dsimp [c]; rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hm_b.1, hm_b.2]
  have hc_mean : ∫ y, c y ∂ν = 0 := by
    have hcl_int : Integrable clamp01 ν := integrable_of_bdd measurable_clamp01 (C := 1) fun t ↦ by
      rw [abs_of_nonneg (clamp01_mem t).1]; exact (clamp01_mem t).2
    dsimp [c]
    rw [integral_sub hcl_int (integrable_const m)]
    simp [m]
  have hrewrite : ∀ x : Fin n → ℝ,
      clampedSS n x =
        (1 - 1 / (n : ℝ)) * (∑ i : Fin n, (c (x i)) ^ 2) -
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j) := by
    intro x
    let cbar := (∑ j : Fin n, c (x j)) / (n : ℝ)
    have h1 : ∀ i : Fin n,
        clamp01 (x i) - (∑ j : Fin n, clamp01 (x j)) / (n : ℝ) = c (x i) - cbar := by
      intro i
      dsimp [c, cbar]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ m hn_pos.ne']
      ring
    have h2 : clampedSS n x =
        (∑ i : Fin n, (c (x i)) ^ 2) - (∑ i : Fin n, c (x i)) ^ 2 / (n : ℝ) := by
      dsimp [clampedSS]
      simp_rw [h1, sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ i : Fin n, 2 * c (x i) * cbar = 2 * cbar * ∑ i : Fin n, c (x i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmid]
      dsimp [cbar]
      field_simp [hn_pos.ne']; ring
    have hsq_split : (∑ i : Fin n, c (x i)) ^ 2 =
        (∑ i : Fin n, (c (x i)) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j) := by
      rw [sq, Finset.sum_mul]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_add_distrib)
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    rw [h2, hsq_split]
    field_simp [hn_pos.ne']; ring
  have hcoord_mp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P ν :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ ν) i
  have hcoord_int : ∀ (g : ℝ → ℝ), Measurable g → ∀ i : Fin n,
      ∫ x, g (x i) ∂P = ∫ y, g y ∂ν := fun g hg i ↦ by
    rw [← (hcoord_mp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      hg.aestronglyMeasurable]
  have hdiag : ∀ i : Fin n, ∫ x, (c (x i)) ^ 2 ∂P = σsq :=
    fun i ↦ hcoord_int (fun y ↦ (c y) ^ 2) (hc_meas.pow_const 2) i
  have hind_coord : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hoff : ∀ (i j : Fin n), i ≠ j → ∫ x, c (x i) * c (x j) ∂P = 0 := by
    intro i j hij
    have hind : IndepFun (fun x : Fin n → ℝ ↦ c (x i)) (fun x : Fin n → ℝ ↦ c (x j)) P :=
      (hind_coord.indepFun hij).comp hc_meas hc_meas
    have hci : Integrable (fun x : Fin n → ℝ ↦ c (x i)) P :=
      integrable_of_bdd (hc_meas.comp (measurable_pi_apply i)) (C := 1) fun x ↦ hc_bdd (x i)
    have hcj : Integrable (fun x : Fin n → ℝ ↦ c (x j)) P :=
      integrable_of_bdd (hc_meas.comp (measurable_pi_apply j)) (C := 1) fun x ↦ hc_bdd (x j)
    rw [hind.integral_fun_mul_eq_mul_integral hci.aestronglyMeasurable hcj.aestronglyMeasurable,
      hcoord_int c hc_meas i, hc_mean, zero_mul]
  have hint_c2 : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ (c (x i)) ^ 2) P := fun i ↦
    integrable_of_bdd ((hc_meas.comp (measurable_pi_apply i)).pow_const 2) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hc_bdd (x i))]
  have hint_cij : ∀ i j : Fin n, Integrable (fun x : Fin n → ℝ ↦ c (x i) * c (x j)) P := fun i j ↦
    integrable_of_bdd
      ((hc_meas.comp (measurable_pi_apply i)).mul (hc_meas.comp (measurable_pi_apply j)))
      (C := 1) fun x ↦ by
        rw [abs_mul]; nlinarith [hc_bdd (x i), hc_bdd (x j), abs_nonneg (c (x i)),
          abs_nonneg (c (x j))]
  have hint_diag : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (c (x i)) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ hint_c2 i
  have hint_off_i : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j)) P :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint_cij i j
  have hint_off : Integrable (fun x : Fin n → ℝ ↦
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j)) P :=
    integrable_finsetSum _ fun i _ ↦ hint_off_i i
  have hfun_eq : (fun x ↦ clampedSS n x) = fun x ↦
      (1 - 1 / (n : ℝ)) * (∑ i : Fin n, (c (x i)) ^ 2) -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j) :=
    funext hrewrite
  rw [hfun_eq, integral_sub (hint_diag.const_mul _) (hint_off.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ hint_c2 i),
    integral_finsetSum _ (fun i _ ↦ hint_off_i i)]
  have hsum_off : ∑ i : Fin n, ∫ x, ∑ j ∈ Finset.univ.erase i, c (x i) * c (x j) ∂P = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hint_cij i j)]
    exact Finset.sum_eq_zero fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
  rw [hsum_off, mul_zero, sub_zero]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Key Herbst differential inequality for the clamped empirical variance sum of squares. -/
private theorem clampedSS_herbst_ode {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let Z := clampedSS n
    let M := ∫ x, Real.exp (-s * Z x) ∂P
    let M' := -∫ x, Z x * Real.exp (-s * Z x) ∂P
    (Real.exp s - 1) * (M' / M) - Real.log M ≤ 0 := by
  intro P Z M M'
  have hZ_meas : Measurable Z := measurable_clampedSS n
  have hZ_bdd : ∀ x, 0 ≤ Z x ∧ Z x ≤ (n : ℝ) := fun x ↦ (clampedSS_self_bounding hn x).1
  let f : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-s * Z x)
  have hf_meas : Measurable f := Real.measurable_exp.comp (measurable_const.mul hZ_meas)
  have hc0 : 0 < Real.exp (-s * (n : ℝ)) := Real.exp_pos _
  have hfc : ∀ x, Real.exp (-s * (n : ℝ)) ≤ f x := fun x ↦
    Real.exp_le_exp.mpr (by nlinarith [(hZ_bdd x).2])
  have hfC : ∀ x, f x ≤ 1 := fun x ↦ by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [(hZ_bdd x).1])
  have hM_pos : 0 < M := by
    have hint : Integrable f P := integrable_of_bdd hf_meas (C := 1) fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact hfC x
    exact lt_of_lt_of_le hc0 (integral_mem_Icc_of_prob hint hfc hfC).1
  have hten := entropy_pi_le n (fun _ ↦ ν) f hf_meas hc0 hfc hfC
  have hbound_k : ∀ k : Fin n,
      ∫ x, ν.entropy (fun y ↦ f (Function.update x k y)) ∂P ≤
        (Real.exp s - 1 - s) * ∫ x, f x * (Z x - clampedSSErase n k x) ^ 2 ∂P := by
    intro k
    have hstep : ∀ x : Fin n → ℝ,
        ν.entropy (fun y ↦ f (Function.update x k y)) ≤
          ∫ y, f (Function.update x k y) *
            (Real.exp (s * (Z (Function.update x k y) - clampedSSErase n k x)) - 1 -
              s * (Z (Function.update x k y) - clampedSSErase n k x)) ∂ν := by
      intro x
      have hupd_m : Measurable (fun y ↦ f (Function.update x k y)) :=
        hf_meas.comp (measurable_update_coord k x)
      have hvar := entropy_le_integral_sub (μ := ν) hupd_m hc0
        (fun y ↦ hfc (Function.update x k y)) (fun y ↦ hfC (Function.update x k y))
        (Real.exp_pos (-s * clampedSSErase n k x))
      refine hvar.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
      dsimp [f]
      rw [← Real.exp_sub, Real.log_exp]
      have h1 : Real.exp (-s * clampedSSErase n k x) =
          Real.exp (-s * Z (Function.update x k y)) *
            Real.exp (s * (Z (Function.update x k y) - clampedSSErase n k x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    have hstep2 : ∀ x : Fin n → ℝ,
        ν.entropy (fun y ↦ f (Function.update x k y)) ≤
          (Real.exp s - 1 - s) *
            ∫ y, f (Function.update x k y) *
              (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2 ∂ν := by
      intro x
      refine (hstep x).trans ?_
      rw [← integral_const_mul]
      simp_rw [clampedSSErase_update]
      have hupd_z : Measurable (fun y ↦ Z (Function.update x k y)) :=
        hZ_meas.comp (measurable_update_coord k x)
      have hupd_f : Measurable (fun y ↦ f (Function.update x k y)) :=
        Real.measurable_exp.comp (measurable_const.mul hupd_z)
      refine integral_mono ?_ ?_ fun y ↦ ?_
      · refine integrable_of_bdd
          (hupd_f.mul (((Real.measurable_exp.comp
            (measurable_const.mul (hupd_z.sub measurable_const))).sub measurable_const).sub
            (measurable_const.mul (hupd_z.sub measurable_const))))
          (C := Real.exp s + 1 + s) fun y ↦ ?_
        have hΔ := (clampedSS_self_bounding hn (Function.update x k y)).2.1 k
        rw [clampedSSErase_update] at hΔ
        have hphi_nn : 0 ≤ Real.exp (s * (Z (Function.update x k y) - clampedSSErase n k x)) -
            1 - s * (Z (Function.update x k y) - clampedSSErase n k x) := by
          linarith [Real.add_one_le_exp (s * (Z (Function.update x k y) - clampedSSErase n k x))]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hphi_nn]
        have hf1 : f (Function.update x k y) ≤ 1 := hfC _
        have hexp_le :
            Real.exp (s * (Z (Function.update x k y) - clampedSSErase n k x)) ≤ Real.exp s :=
          Real.exp_le_exp.mpr (by nlinarith [hΔ.2])
        nlinarith [Real.exp_pos s, hΔ.1, hΔ.2]
      · refine integrable_of_bdd
          (measurable_const.mul (hupd_f.mul ((hupd_z.sub measurable_const).pow_const 2)))
          (C := Real.exp s) fun y ↦ ?_
        have hΔ := (clampedSS_self_bounding hn (Function.update x k y)).2.1 k
        rw [clampedSSErase_update] at hΔ
        have hphi_nn : 0 ≤ Real.exp s - 1 - s := by linarith [Real.add_one_le_exp s]
        rw [abs_of_nonneg (mul_nonneg hphi_nn (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))]
        have h1 : f (Function.update x k y) *
            (Z (Function.update x k y) - clampedSSErase n k x) ^ 2 ≤ 1 := by
          have := hfC (Function.update x k y)
          nlinarith [Real.exp_nonneg (-s * Z (Function.update x k y)), hΔ.1, hΔ.2]
        nlinarith [Real.exp_pos s]
      · have hΔ := (clampedSS_self_bounding hn (Function.update x k y)).2.1 k
        rw [clampedSSErase_update] at hΔ
        have habs : |Z (Function.update x k y) - clampedSSErase n k x| ≤ 1 := by
          rw [abs_of_nonneg hΔ.1]; exact hΔ.2
        have hineq := exp_sub_one_sub_le_sq_mul hs habs
        have hfp : 0 ≤ f (Function.update x k y) := Real.exp_nonneg _
        nlinarith
    have hswap_k : ∀ (φ : (Fin n → ℝ) → ℝ), Measurable φ → (∀ x, |φ x| ≤ 1) →
        ∫ x, (∫ y, φ (Function.update x k y) ∂ν) ∂P = ∫ x, φ x ∂P := by
      intro φ hφ hφb
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let e' : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) k
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) k
      have hφ_int : Integrable (φ ∘ e'.symm) (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        integrable_of_bdd (hφ.comp e'.symm.measurable) (C := 1) fun z ↦ hφb (e'.symm z)
      have hinner : ∀ x : Fin (m + 1) → ℝ,
          ∫ y, φ (Function.update x k y) ∂ν = ∫ y, (φ ∘ e'.symm) (y, (e' x).2) ∂ν := by
        intro x
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [Function.comp]
        congr 1; funext j
        by_cases hjk : j = k
        · subst hjk
          simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
          simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply,
            MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNth_apply_succAbove, Fin.removeNth]
      simp_rw [hinner]
      have hmid_int : Integrable (fun z : ℝ × (Fin m → ℝ) ↦ ∫ y, (φ ∘ e'.symm) (y, z.2) ∂ν)
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        integrable_of_bdd
          ((measurable_int_prod_left (μ₁ := ν) (hφ.comp e'.symm.measurable)).comp measurable_snd)
          (C := 1) fun z ↦ by
            dsimp only [Function.comp]
            calc
              |∫ y, (φ ∘ e'.symm) (y, z.2) ∂ν| ≤ ∫ y, |(φ ∘ e'.symm) (y, z.2)| ∂ν :=
                abs_integral_le_integral_abs
              _ ≤ ∫ _y, (1 : ℝ) ∂ν := integral_mono
                (integrable_of_bdd ((hφ.comp e'.symm.measurable).comp
                  (measurable_id.prodMk measurable_const)) (C := 1) fun y ↦ hφb _).abs
                (integrable_const 1) (fun y ↦ hφb _)
              _ = 1 := by simp
      rw [hmp.integral_comp' (g := fun z : ℝ × (Fin m → ℝ) ↦ ∫ y, (φ ∘ e'.symm) (y, z.2) ∂ν),
        integral_prod_symm _ hmid_int]
      simp only [integral_const, probReal_univ, one_smul]
      rw [← integral_prod_symm _ hφ_int, ← hmp.integral_comp' (g := φ ∘ e'.symm)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congrArg φ (e'.symm_apply_apply x))
    have hφ_meas : Measurable (fun x ↦ f x * (Z x - clampedSSErase n k x) ^ 2) :=
      hf_meas.mul ((hZ_meas.sub (measurable_clampedSSErase n k)).pow_const 2)
    have hφ_bdd : ∀ x, |f x * (Z x - clampedSSErase n k x) ^ 2| ≤ 1 := fun x ↦ by
      have hΔ := (clampedSS_self_bounding hn x).2.1 k
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      nlinarith [hfC x, Real.exp_nonneg (-s * Z x), hΔ.1, hΔ.2]
    have hent_int : Integrable (fun x ↦ ν.entropy (fun y ↦ f (Function.update x k y))) P := by
      have hrew : (fun x ↦ ν.entropy (fun y ↦ f (Function.update x k y))) =
          fun x ↦ (∫ y, f (Function.update x k y) * Real.log (f (Function.update x k y)) ∂ν) -
            (∫ y, f (Function.update x k y) ∂ν) * Real.log (∫ y, f (Function.update x k y) ∂ν) := by
        ext x; exact ν.entropy_def _
      have hupd : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ f (Function.update p.1 k p.2)) :=
        hf_meas.comp (measurable_update_prod k)
      rw [hrew]
      refine integrable_of_bdd ?_ (C := 2 * (s * (n : ℝ))) ?_
      · have h1 := measurable_int_prod_right (μ₂ := ν) (hupd.mul (Real.measurable_log.comp hupd))
        have h2 := measurable_int_prod_right (μ₂ := ν) hupd
        exact h1.sub (h2.mul (Real.measurable_log.comp h2))
      · intro x
        have hmy : Measurable (fun y ↦ f (Function.update x k y)) :=
          hf_meas.comp (measurable_update_coord k x)
        have hbd := abs_entropy_le_of_Icc (μ := ν) hmy hc0 (fun y ↦ hfc (Function.update x k y))
          (fun y ↦ hfC (Function.update x k y))
        rw [← ν.entropy_def]
        have hmax : max |Real.log (Real.exp (-s * (n : ℝ)))| |Real.log 1| = s * (n : ℝ) := by
          rw [Real.log_exp, Real.log_one, abs_zero, neg_mul, abs_neg,
            abs_of_nonneg (mul_nonneg hs (Nat.cast_nonneg n)),
            max_eq_left (mul_nonneg hs (Nat.cast_nonneg n))]
        rw [hmax, mul_one] at hbd
        exact hbd
    have hrhs_int : Integrable (fun x ↦
        (Real.exp s - 1 - s) * ∫ y, f (Function.update x k y) *
          (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2 ∂ν) P := by
      have hupd : Measurable (fun p : (Fin n → ℝ) × ℝ ↦
          f (Function.update p.1 k p.2) *
            (Z (Function.update p.1 k p.2) - clampedSSErase n k (Function.update p.1 k p.2)) ^ 2) :=
        hφ_meas.comp (measurable_update_prod k)
      refine integrable_of_bdd
        (measurable_const.mul (measurable_int_prod_right (μ₂ := ν) hupd)) (C := Real.exp s)
        fun x ↦ ?_
      have hphi_nn : 0 ≤ Real.exp s - 1 - s := by linarith [Real.add_one_le_exp s]
      rw [abs_mul, abs_of_nonneg hphi_nn]
      have h1 : |∫ y, f (Function.update x k y) *
          (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2 ∂ν| ≤ 1 := by
        calc
          _ ≤ ∫ y, |f (Function.update x k y) *
                (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2| ∂ν :=
            abs_integral_le_integral_abs
          _ ≤ ∫ _y, (1 : ℝ) ∂ν := integral_mono
            (integrable_of_bdd (hφ_meas.comp (measurable_update_coord k x)) (C := 1)
              fun y ↦ hφ_bdd _).abs
            (integrable_const 1) (fun y ↦ hφ_bdd _)
          _ = 1 := by simp
      nlinarith [Real.exp_pos s]
    calc
      ∫ x, ν.entropy (fun y ↦ f (Function.update x k y)) ∂P
          ≤ ∫ x, (Real.exp s - 1 - s) * ∫ y, f (Function.update x k y) *
              (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2 ∂ν ∂P :=
        integral_mono hent_int hrhs_int hstep2
      _ = (Real.exp s - 1 - s) * ∫ x, ∫ y, f (Function.update x k y) *
            (Z (Function.update x k y) - clampedSSErase n k (Function.update x k y)) ^ 2 ∂ν ∂P :=
        integral_const_mul _ _
      _ = (Real.exp s - 1 - s) * ∫ x, f x * (Z x - clampedSSErase n k x) ^ 2 ∂P := by
        rw [hswap_k _ hφ_meas hφ_bdd]
  have hent_lhs : P.entropy f = s * M' - M * Real.log M := by
    rw [P.entropy_def]
    have hrew : (fun x ↦ f x * Real.log (f x)) = fun x ↦ (-s) * (Z x * Real.exp (-s * Z x)) := by
      ext x; dsimp [f]; rw [Real.log_exp]; ring
    rw [hrew, integral_const_mul]
    dsimp [M, M', f]; ring
  have hphi_nn : 0 ≤ Real.exp s - 1 - s := by linarith [Real.add_one_le_exp s]
  have hterm_int : ∀ k : Fin n, Integrable (fun x ↦ f x * (Z x - clampedSSErase n k x) ^ 2) P :=
    fun k ↦ integrable_of_bdd
      (hf_meas.mul ((hZ_meas.sub (measurable_clampedSSErase n k)).pow_const 2)) (C := 1) fun x ↦ by
        have hΔ := (clampedSS_self_bounding hn x).2.1 k
        rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        nlinarith [hfC x, Real.exp_nonneg (-s * Z x), hΔ.1, hΔ.2]
  have hsum_int : ∑ k : Fin n, ∫ x, f x * (Z x - clampedSSErase n k x) ^ 2 ∂P ≤ -M' := by
    rw [← integral_finsetSum _ fun k _ ↦ hterm_int k]
    dsimp [M']; rw [neg_neg]
    refine integral_mono (integrable_finsetSum _ fun k _ ↦ hterm_int k)
      (integrable_of_bdd (hZ_meas.mul hf_meas) (C := (n : ℝ)) fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (hZ_bdd x).1 (Real.exp_nonneg _))]
        nlinarith [hfC x, (hZ_bdd x).1, (hZ_bdd x).2]) fun x ↦ ?_
    rw [← Finset.mul_sum]
    have hsb := (clampedSS_self_bounding hn x).2.2
    have hfp : 0 ≤ f x := Real.exp_nonneg _
    dsimp [f] at hfp ⊢
    nlinarith
  have hcomb : s * M' - M * Real.log M ≤ (Real.exp s - 1 - s) * (-M') := by
    calc
      s * M' - M * Real.log M = P.entropy f := hent_lhs.symm
      _ ≤ ∑ k : Fin n, ∫ x, ν.entropy (fun y ↦ f (Function.update x k y)) ∂P := hten
      _ ≤ ∑ k : Fin n, (Real.exp s - 1 - s) * ∫ x, f x * (Z x - clampedSSErase n k x) ^ 2 ∂P :=
        Finset.sum_le_sum fun k _ ↦ hbound_k k
      _ = (Real.exp s - 1 - s) * ∑ k : Fin n, ∫ x, f x * (Z x - clampedSSErase n k x) ^ 2 ∂P :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.exp s - 1 - s) * (-M') := mul_le_mul_of_nonneg_left hsum_int hphi_nn
  have h1 : (Real.exp s - 1) * M' - M * Real.log M ≤ 0 := by linarith
  have h2 := div_nonpos_of_nonpos_of_nonneg h1 hM_pos.le
  rw [sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hM_pos.ne'] at h2
  exact h2

/-- Maurer & Pontil (2009) Theorem 10 on the canonical product space `Measure.pi (fun _ ↦ ν)`. -/
private theorem sqrt_clampedSS_deviation {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let μZ := ∫ x, clampedSS n x ∂P
    P {x | Real.sqrt μZ - Real.sqrt (clampedSS n x) > Real.sqrt (2 * L)} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  intro P μZ
  let Z : (Fin n → ℝ) → ℝ := clampedSS n
  have hZ_meas : Measurable Z := measurable_clampedSS n
  have hZ_bdd : ∀ x, 0 ≤ Z x ∧ Z x ≤ (n : ℝ) := fun x ↦ (clampedSS_self_bounding hn x).1
  have hZ_int : Integrable Z P := integrable_of_bdd hZ_meas (C := (n : ℝ)) fun x ↦ by
    rw [abs_of_nonneg (hZ_bdd x).1]; exact (hZ_bdd x).2
  have hμZ_nn : 0 ≤ μZ := integral_nonneg fun x ↦ (hZ_bdd x).1
  by_cases hμ0 : μZ = 0
  · have hemp : {x | Real.sqrt μZ - Real.sqrt (Z x) > Real.sqrt (2 * L)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hμ0, Real.sqrt_zero,
        zero_sub]
      linarith [Real.sqrt_nonneg (Z x), Real.sqrt_nonneg (2 * L)]
    rw [hemp, measure_empty]; exact bot_le
  · have hμZ_pos : 0 < μZ := lt_of_le_of_ne hμZ_nn (Ne.symm hμ0)
    let M : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (-s * Z x) ∂P
    let M' : ℝ → ℝ := fun s ↦ -∫ x, Z x * Real.exp (-s * Z x) ∂P
    let F : ℝ → ℝ := fun s ↦ Real.log (M s)
    have hM_pos : ∀ s : ℝ, 0 < M s := by
      intro s
      have hlo : 0 < Real.exp (-|s| * (n : ℝ)) := Real.exp_pos _
      have hint : Integrable (fun x ↦ Real.exp (-s * Z x)) P :=
        integrable_of_bdd (Real.measurable_exp.comp (measurable_const.mul hZ_meas))
          (C := Real.exp (|s| * (n : ℝ))) fun x ↦ by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr
              (by nlinarith [neg_abs_le s, le_abs_self s, (hZ_bdd x).1, (hZ_bdd x).2])
      have hlb := integral_mem_Icc_of_prob hint (c := Real.exp (-|s| * (n : ℝ)))
        (C := Real.exp (|s| * (n : ℝ)))
        (fun x ↦ Real.exp_le_exp.mpr
          (by nlinarith [neg_abs_le s, le_abs_self s, (hZ_bdd x).1, (hZ_bdd x).2]))
        (fun x ↦ Real.exp_le_exp.mpr
          (by nlinarith [neg_abs_le s, le_abs_self s, (hZ_bdd x).1, (hZ_bdd x).2]))
      exact lt_of_lt_of_le hlo hlb.1
    have hM_deriv : ∀ s₀ : ℝ, HasDerivAt M (M' s₀) s₀ := by
      intro s₀
      let B : ℝ := (n : ℝ) * Real.exp ((|s₀| + 1) * (n : ℝ))
      have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := P) (F := fun s x ↦ Real.exp (-s * Z x))
        (F' := fun s x ↦ -(Z x * Real.exp (-s * Z x)))
        (s := Metric.ball s₀ 1) (x₀ := s₀) (bound := fun _ ↦ B)
        (Metric.ball_mem_nhds s₀ one_pos)
        (Filter.Eventually.of_forall fun s ↦
          (Real.measurable_exp.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable)
        (integrable_of_bdd (Real.measurable_exp.comp (measurable_const.mul hZ_meas))
          (C := Real.exp (|s₀| * (n : ℝ))) fun x ↦ by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr
              (by nlinarith [neg_abs_le s₀, le_abs_self s₀, (hZ_bdd x).1, (hZ_bdd x).2]))
        ((hZ_meas.mul (Real.measurable_exp.comp
          (measurable_const.mul hZ_meas))).neg.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x s hs ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_abs : |s| ≤ |s₀| + 1 := by
            have := abs_sub_abs_le_abs_sub s s₀
            linarith
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hZ_bdd x).1,
            abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (hZ_bdd x).2 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
            (Nat.cast_nonneg n)
          exact (mul_le_mul_of_nonneg_right ((neg_le_abs s).trans hs_abs) (hZ_bdd x).1).trans
            (mul_le_mul_of_nonneg_left (hZ_bdd x).2 (by positivity)))
        (integrable_const B)
        (Filter.Eventually.of_forall fun x s _ ↦ by
          have hl : HasDerivAt (fun t : ℝ ↦ -t * Z x) (-Z x) s :=
            ((hasDerivAt_neg s).mul_const (Z x)).congr_deriv (by ring)
          exact hl.exp.congr_deriv (by ring))
      have hEq : ∫ x, -(Z x * Real.exp (-s₀ * Z x)) ∂P = M' s₀ := by
        rw [integral_neg]
      rw [hEq] at hparam
      exact hparam.2
    have hF_deriv : ∀ s₀ : ℝ, HasDerivAt F (M' s₀ / M s₀) s₀ :=
      fun s₀ ↦ (hM_deriv s₀).log (hM_pos s₀).ne'
    have hODE : ∀ s : ℝ, 0 ≤ s → (Real.exp s - 1) * (M' s / M s) - F s ≤ 0 :=
      fun _ hs ↦ clampedSS_herbst_ode hn ν hs
    -- Integrating factor G(s) = F(s) / (1 - exp(-s)) is antitone on (0, ∞)
    let G : ℝ → ℝ := fun s ↦ F s / (1 - Real.exp (-s))
    have hdenom_pos : ∀ s : ℝ, 0 < s → 0 < 1 - Real.exp (-s) := fun s hs ↦ by
      have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hG_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt G (Real.exp (-s) * ((Real.exp s - 1) * (M' s / M s) - F s) /
          (1 - Real.exp (-s)) ^ 2) s := by
      intro s hs
      have hd_ne : 1 - Real.exp (-s) ≠ 0 := (hdenom_pos s hs).ne'
      have hden : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
          (hasDerivAt_neg s).exp.congr_deriv (by ring)
        exact (h1.const_sub 1).congr_deriv (by ring)
      refine ((hF_deriv s).div hden hd_ne).congr_deriv ?_
      have hprod1 : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 1
      linear_combination -(M' s / M s) * hprod1
    have hG_anti : AntitoneOn G (Set.Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · exact fun y hy ↦ (hG_deriv y hy).continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hG_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 < y := interior_subset hy
        rw [(hG_deriv y hy0).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hODE y hy0.le))
          (sq_nonneg _)
    have hF0 : F 0 = 0 := by
      dsimp [F, M]; simp
    have hM0 : M 0 = 1 := by dsimp [M]; simp
    have hM'0 : M' 0 = -μZ := by dsimp [M', μZ, Z]; simp
    have hG_lim : Filter.Tendsto G (𝓝[>] 0) (𝓝 (-μZ)) := by
      have hF_sl : Filter.Tendsto (fun s ↦ (F s - F 0) / s) (𝓝[≠] 0) (𝓝 (M' 0 / M 0)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hF_deriv 0)).congr fun s ↦ by simp [slope_def_field]
      have hD_sl : Filter.Tendsto (fun s ↦ (1 - Real.exp (-s)) / s) (𝓝[≠] 0) (𝓝 1) := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
            simpa using (hasDerivAt_neg (0 : ℝ)).exp
          exact (h1.const_sub 1).congr_deriv (by ring)
        exact (hasDerivAt_iff_tendsto_slope.mp hd0).congr fun s ↦ by simp [slope_def_field]
      have hsub_nhds : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
      have hq := (hF_sl.div hD_sl one_ne_zero).mono_left (nhdsWithin_mono 0 hsub_nhds)
      rw [hM0, hM'0, div_one, div_one] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp [G]
      rw [hF0, sub_zero, div_div_div_cancel_right₀ hs.ne']
    have hF_le : ∀ s : ℝ, 0 < s → F s ≤ -μZ * (s - s ^ 2 / 2) := by
      intro s hs
      have hGs_le : G s ≤ -μZ := by
        by_contra hgt
        push Not at hgt
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t < G s :=
          hG_lim.eventually (Iio_mem_nhds hgt)
        have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) s :=
          Ioo_mem_nhdsGT hs
        rcases (hev.and hev2).exists with ⟨t, htlt, ht0, hts⟩
        have hanti := hG_anti ht0 hs hts.le
        linarith
      have h1 : F s ≤ -μZ * (1 - Real.exp (-s)) := by
        dsimp [G] at hGs_le
        rwa [div_le_iff₀ (hdenom_pos s hs)] at hGs_le
      have h2 : s - s ^ 2 / 2 ≤ 1 - Real.exp (-s) := by
        have hneg : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
          intro t ht
          let φ : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
          have hmono : MonotoneOn φ (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
            · fun_prop
            · intro y _; exact (by fun_prop : DifferentiableAt ℝ φ y).differentiableWithinAt
            · intro y _
              have ha : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) y y :=
                ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).congr_deriv (by norm_num)
              have hb : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) - 1 + u) (-Real.exp (-y) + 1) y :=
                (((hasDerivAt_neg y).exp.congr_deriv (by ring)).sub_const 1).add (hasDerivAt_id y)
              have hd : HasDerivAt φ (y + Real.exp (-y) - 1) y := (ha.sub hb).congr_deriv (by ring)
              rw [hd.deriv]; linarith [Real.add_one_le_exp (-y)]
          have hle := hmono (by simp) ht ht
          have h0 : φ 0 = 0 := by simp [φ]
          rw [h0] at hle; dsimp [φ] at hle; linarith
        linarith [hneg s hs.le]
      nlinarith
    -- Apply Markov at s = √(2 L / μZ)
    let s : ℝ := Real.sqrt (2 * L / μZ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    let t : ℝ := Real.sqrt (2 * L * μZ)
    let c_m : ℝ≥0∞ := ENNReal.ofReal (Real.exp (s * t - s * μZ))
    let E_m : Set (Fin n → ℝ) := {x | c_m ≤ ENNReal.ofReal (Real.exp (-s * Z x))}
    have hsub : {x | Real.sqrt μZ - Real.sqrt (Z x) > Real.sqrt (2 * L)} ⊆ E_m := by
      intro x hx
      change Real.sqrt μZ - Real.sqrt (Z x) > Real.sqrt (2 * L) at hx
      change c_m ≤ ENNReal.ofReal (Real.exp (-s * Z x))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hdiff : t < μZ - Z x := by
        have hsum_ge : Real.sqrt μZ ≤ Real.sqrt μZ + Real.sqrt (Z x) :=
          le_add_of_nonneg_right (Real.sqrt_nonneg _)
        have hmul : Real.sqrt (2 * L) * Real.sqrt μZ <
            (Real.sqrt μZ - Real.sqrt (Z x)) * (Real.sqrt μZ + Real.sqrt (Z x)) := by
          calc
            Real.sqrt (2 * L) * Real.sqrt μZ
                < (Real.sqrt μZ - Real.sqrt (Z x)) * Real.sqrt μZ :=
              mul_lt_mul_of_pos_right hx (Real.sqrt_pos.mpr hμZ_pos)
            _ ≤ (Real.sqrt μZ - Real.sqrt (Z x)) * (Real.sqrt μZ + Real.sqrt (Z x)) :=
              mul_le_mul_of_nonneg_left hsum_ge (by linarith [Real.sqrt_nonneg (2 * L)])
        have hsqdiff : (Real.sqrt μZ - Real.sqrt (Z x)) * (Real.sqrt μZ + Real.sqrt (Z x)) =
            μZ - Z x := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hμZ_pos.le, Real.sq_sqrt (hZ_bdd x).1]
        rw [← Real.sqrt_mul (by positivity)] at hmul
        linarith
      nlinarith
    have hmarkov : c_m * P E_m ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-s * Z x)) ∂P :=
      mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul hZ_meas))).aemeasurable _
    have hMs_le : M s ≤ Real.exp (-μZ * (s - s ^ 2 / 2)) := by
      have := hF_le s hs_pos
      dsimp [F] at this
      rw [← Real.exp_log (hM_pos s)]
      exact Real.exp_le_exp.mpr this
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * Z x)) ∂P = ENNReal.ofReal (M s) := by
      have hint : Integrable (fun x ↦ Real.exp (-s * Z x)) P :=
        integrable_of_bdd (Real.measurable_exp.comp (measurable_const.mul hZ_meas)) (C := 1)
          fun x ↦ by
            rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
            exact Real.exp_le_exp.mpr (by nlinarith [(hZ_bdd x).1])
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
    have hexp_calc : -μZ * (s - s ^ 2 / 2) - (s * t - s * μZ) = -L := by
      have hst : s * t = 2 * L := by
        dsimp [s, t]
        rw [← Real.sqrt_mul (by positivity)]
        have : 2 * L / μZ * (2 * L * μZ) = (2 * L) ^ 2 := by field_simp [hμZ_pos.ne']
        rw [this, Real.sqrt_sq (by positivity)]
      have hs2 : μZ * s ^ 2 = 2 * L := by
        dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [hμZ_pos.ne']
      linarith
    have hpos_c : c_m ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    calc
      P {x | Real.sqrt μZ - Real.sqrt (Z x) > Real.sqrt (2 * L)} ≤ P E_m := measure_mono hsub
      _ = c_m⁻¹ * (c_m * P E_m) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_c ENNReal.ofReal_ne_top, one_mul]
      _ ≤ c_m⁻¹ * ENNReal.ofReal (M s) := by rw [← hlint_eq]; gcongr
      _ ≤ c_m⁻¹ * ENNReal.ofReal (Real.exp (-μZ * (s - s ^ 2 / 2))) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-L)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_nonneg _)),
          ← Real.exp_neg, ← Real.exp_add]
        congr 2; linarith

end SelfBoundingVariance

/-! ### Bennett's inequality for i.i.d. bounded random variables in `[0, 1]` -/

section BennettIID

private theorem bennett_iid_pi_lower {n : ℕ} (hn : 0 < n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let m := ∫ y, clamp01 y ∂ν
    let σsq := ∫ y, (clamp01 y - m) ^ 2 ∂ν
    P {x | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  intro P m σsq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcl_int : Integrable clamp01 ν := integrable_of_bdd measurable_clamp01 (C := 1) fun t ↦ by
    rw [abs_of_nonneg (clamp01_mem t).1]; exact (clamp01_mem t).2
  have hm_b : 0 ≤ m ∧ m ≤ 1 := integral_mem_Icc_of_prob hcl_int
    (fun t ↦ (clamp01_mem t).1) (fun t ↦ (clamp01_mem t).2)
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hσ0 : σsq = 0
  · have hae : ∀ᵐ y ∂ν, clamp01 y = m := by
      have hint : Integrable (fun y ↦ (clamp01 y - m) ^ 2) ν :=
        integrable_of_bdd ((measurable_clamp01.sub measurable_const).pow_const 2) (C := 1)
          fun y ↦ by
            have hy := clamp01_mem y
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hy.1, hy.2, hm_b.1, hm_b.2]
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hσ0
      filter_upwards [h0] with y hy
      linarith [sq_eq_zero_iff.mp hy]
    have hae_pi : ∀ᵐ x ∂P, ∀ i : Fin n, clamp01 (x i) = m := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hae
    have hnull : P {x | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))} = 0 := by
      refine measure_mono_null (t := {x | ¬ ∀ i : Fin n, clamp01 (x i) = m}) ?_
        (by simpa [ae_iff] using hae_pi)
      intro x hx hall
      change m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ)) at hx
      have hsum : (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) = m := by
        simp_rw [hall]; simp [hn_pos.ne']
      rw [hsum, sub_self, hσ0] at hx
      simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, zero_add] at hx
      linarith [div_pos hL (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
    rw [hnull]; exact bot_le
  · have hσ_pos : 0 < σsq := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
    let x0 : ℝ := Real.sqrt (2 * L / ((n : ℝ) * σsq))
    have hx0_pos : 0 < x0 := Real.sqrt_pos.mpr (by positivity)
    let u : ℝ := x0 + x0 ^ 2 / 6
    have hu_pos : 0 < u := by dsimp [u]; positivity
    let s : ℝ := Real.log (1 + u)
    have hs_pos : 0 < s := Real.log_pos (by linarith)
    let t : ℝ := Real.sqrt (2 * (n : ℝ) * σsq * L) + L / 3
    have ht_eq : t = (n : ℝ) * σsq * u := by
      have h1 : (n : ℝ) * σsq * x0 = Real.sqrt (2 * (n : ℝ) * σsq * L) := by
        dsimp [x0]
        calc
          (n : ℝ) * σsq * Real.sqrt (2 * L / ((n : ℝ) * σsq))
              = Real.sqrt (((n : ℝ) * σsq) ^ 2) * Real.sqrt (2 * L / ((n : ℝ) * σsq)) := by
            rw [Real.sqrt_sq (by positivity)]
          _ = Real.sqrt (((n : ℝ) * σsq) ^ 2 * (2 * L / ((n : ℝ) * σsq))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (2 * (n : ℝ) * σsq * L) := by
            congr 1; field_simp [hn_pos.ne', hσ_pos.ne']
      have h2 : (n : ℝ) * σsq * (x0 ^ 2 / 6) = L / 3 := by
        dsimp [x0]; rw [Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hσ_pos.ne']; ring
      dsimp [u, t]; rw [mul_add, h1, h2]
    have hexp_m : Measurable (fun y ↦ Real.exp (s * (m - clamp01 y))) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_clamp01))
    have hint_l : Integrable (fun y ↦ Real.exp (s * (m - clamp01 y))) ν :=
      integrable_of_bdd hexp_m (C := Real.exp s) fun y ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [(clamp01_mem y).1, hm_b.2])
    have hmgf1 :
        ∫ y, Real.exp (s * (m - clamp01 y)) ∂ν ≤ Real.exp (σsq * (Real.exp s - 1 - s)) := by
      have hpt : ∀ y, Real.exp (s * (m - clamp01 y)) ≤
          1 + s * (m - clamp01 y) + (m - clamp01 y) ^ 2 * (Real.exp s - 1 - s) := by
        intro y
        have hy := clamp01_mem y
        have habs : |m - clamp01 y| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hm_b.1, hm_b.2]
        linarith [exp_sub_one_sub_le_sq_mul hs_pos.le habs]
      have hint_m : Integrable (fun y ↦ m - clamp01 y) ν := (integrable_const m).sub hcl_int
      have hint_sq : Integrable (fun y ↦ (m - clamp01 y) ^ 2) ν :=
        integrable_of_bdd ((measurable_const.sub measurable_clamp01).pow_const 2) (C := 1)
          fun y ↦ by
            have hy := clamp01_mem y
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hy.1, hy.2, hm_b.1, hm_b.2]
      have hint_lin : Integrable (fun y ↦ 1 + s * (m - clamp01 y)) ν :=
        (integrable_const 1).add (hint_m.const_mul s)
      have hint_rhs : Integrable
          (fun y ↦ 1 + s * (m - clamp01 y) + (m - clamp01 y) ^ 2 * (Real.exp s - 1 - s)) ν :=
        hint_lin.add (hint_sq.mul_const _)
      have h1 := integral_mono hint_l hint_rhs hpt
      rw [integral_add hint_lin (hint_sq.mul_const _),
        integral_add (integrable_const 1) (hint_m.const_mul s), integral_const_mul,
        integral_mul_const] at h1
      have hzero : ∫ y, (m - clamp01 y) ∂ν = 0 := by
        rw [integral_sub (integrable_const m) hcl_int]; simp [m]
      have hsq_eq : ∫ y, (m - clamp01 y) ^ 2 ∂ν = σsq := by
        dsimp [σsq]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
      rw [hzero, mul_zero, add_zero, hsq_eq] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      exact h1.trans (by linarith [Real.add_one_le_exp (σsq * (Real.exp s - 1 - s))])
    have hmgf_prod : ∫⁻ x, ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i)))) ∂P ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) * σsq * (Real.exp s - 1 - s))) := by
      have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦
          ENNReal.ofReal (Real.exp (s * (m - clamp01 (x i))))) P :=
        (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ aemeasurable_id).comp
          (fun _ y ↦ ENNReal.ofReal (Real.exp (s * (m - clamp01 y))))
          (fun _ ↦ ENNReal.measurable_ofReal.comp hexp_m)
      have hrew : (fun x : Fin n → ℝ ↦
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))) =
          fun x ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (s * (m - clamp01 (x i)))) := by
        ext x
        rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
      rw [hrew, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
        (fun i ↦ (ENNReal.measurable_ofReal.comp hexp_m).comp (measurable_pi_apply i))]
      have hfac' : ∀ i : Fin n,
          ∫⁻ x, ENNReal.ofReal (Real.exp (s * (m - clamp01 (x i)))) ∂P ≤
            ENNReal.ofReal (Real.exp (σsq * (Real.exp s - 1 - s))) := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
        have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (m - clamp01 (x i)))) ∂P =
            ∫⁻ y, ENNReal.ofReal (Real.exp (s * (m - clamp01 y))) ∂ν :=
          hmp.lintegral_comp (ENNReal.measurable_ofReal.comp hexp_m)
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_l
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hmgf1
      calc
        ∏ i : Fin n, ∫⁻ x, ENNReal.ofReal (Real.exp (s * (m - clamp01 (x i)))) ∂P
            ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.exp (σsq * (Real.exp s - 1 - s))) :=
          Finset.prod_le_prod fun i _ ↦ hfac' i
        _ = ENNReal.ofReal (Real.exp (σsq * (Real.exp s - 1 - s))) ^ n := by simp
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * σsq * (Real.exp s - 1 - s))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
          congr 2; ring
    have hsub : {x : Fin n → ℝ | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))} ⊆
        {x : Fin n → ℝ | ENNReal.ofReal (Real.exp (s * t)) ≤
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))} := by
      intro x hx
      change m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ)) at hx
      change ENNReal.ofReal (Real.exp (s * t)) ≤
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsum_eq : ∑ i : Fin n, (m - clamp01 (x i)) =
          (n : ℝ) * (m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
      have ht_div : t / (n : ℝ) = Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ)) := by
        dsimp [t]
        rw [add_div, div_div, mul_comm 3 (n : ℝ)]
        congr 1
        calc
          Real.sqrt (2 * (n : ℝ) * σsq * L) / (n : ℝ)
              = Real.sqrt (2 * (n : ℝ) * σsq * L) / Real.sqrt ((n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hn_pos.le]
          _ = Real.sqrt (2 * (n : ℝ) * σsq * L / (n : ℝ) ^ 2) :=
            (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (2 * σsq * L / (n : ℝ)) := by congr 1; field_simp [hn_pos.ne']
      have hgt : t < ∑ i : Fin n, (m - clamp01 (x i)) := by
        rw [hsum_eq, ← div_lt_iff₀' hn_pos, ht_div]; exact hx
      nlinarith
    have hmarkov : ENNReal.ofReal (Real.exp (s * t)) *
        P {x | ENNReal.ofReal (Real.exp (s * t)) ≤
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))} ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i)))) ∂P :=
      mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            measurable_const.sub (measurable_clamp01.comp (measurable_pi_apply i)))))).aemeasurable
        _
    have hexp_le : (n : ℝ) * σsq * (Real.exp s - 1 - s) - s * t ≤ -L := by
      have hexp_s : Real.exp s = 1 + u := Real.exp_log (by linarith)
      rw [ht_eq, hexp_s]
      have hrew : (n : ℝ) * σsq * (1 + u - 1 - s) - s * ((n : ℝ) * σsq * u) =
          -((n : ℝ) * σsq * cramerTransform u) := by
        rw [cramerTransform_eq]; dsimp [s]; rw [add_comm u 1]; ring
      rw [hrew]
      have hcr := cramerTransform_add_sq_div_six_ge hx0_pos.le
      have hprod : (n : ℝ) * σsq * (x0 ^ 2 / 2) = L := by
        dsimp [x0]; rw [Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hσ_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hcr (mul_nonneg hn_pos.le hσ_pos.le)]
    have hpos_c : ENNReal.ofReal (Real.exp (s * t)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    calc
      P _ ≤ P {x | ENNReal.ofReal (Real.exp (s * t)) ≤
              ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))} := measure_mono hsub
      _ = (ENNReal.ofReal (Real.exp (s * t)))⁻¹ *
            (ENNReal.ofReal (Real.exp (s * t)) *
              P {x | ENNReal.ofReal (Real.exp (s * t)) ≤
                ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, (m - clamp01 (x i))))}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_c ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp (s * t)))⁻¹ *
            ENNReal.ofReal (Real.exp ((n : ℝ) * σsq * (Real.exp s - 1 - s))) := by
        gcongr; exact hmarkov.trans hmgf_prod
      _ = ENNReal.ofReal (Real.exp ((n : ℝ) * σsq * (Real.exp s - 1 - s) - s * t)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_nonneg _)),
          ← Real.exp_neg, ← Real.exp_add]
        congr 2; ring
      _ ≤ ENNReal.ofReal (Real.exp (-L)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

private theorem bennett_iid_pi_upper {n : ℕ} (hn : 0 < n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let m := ∫ y, clamp01 y ∂ν
    let σsq := ∫ y, (clamp01 y - m) ^ 2 ∂ν
    P {x | (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m >
        Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  intro P m σsq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hclamp_flip : ∀ y : ℝ, clamp01 (1 - clamp01 y) = 1 - clamp01 y := fun y ↦
    clamp01_eq_self ⟨by linarith [(clamp01_mem y).2], by linarith [(clamp01_mem y).1]⟩
  let νc : Measure ℝ := ν.map (fun y ↦ 1 - clamp01 y)
  have hνc_m : Measurable (fun y ↦ 1 - clamp01 y) := measurable_const.sub measurable_clamp01
  have hνc_prob : IsProbabilityMeasure νc :=
    (Measure.isProbabilityMeasure_map_iff hνc_m.aemeasurable).mpr inferInstance
  have hm_c : ∫ y, clamp01 y ∂νc = 1 - m := by
    rw [integral_map hνc_m.aemeasurable measurable_clamp01.aestronglyMeasurable]
    simp_rw [hclamp_flip]
    rw [integral_sub (integrable_const 1) (integrable_of_bdd measurable_clamp01 (C := 1) fun y ↦ by
      rw [abs_of_nonneg (clamp01_mem y).1]; exact (clamp01_mem y).2)]
    simp [m]
  have hσ_c : ∫ y, (clamp01 y - (1 - m)) ^ 2 ∂νc = σsq := by
    have hgm : Measurable (fun y ↦ (clamp01 y - (1 - m)) ^ 2) :=
      (measurable_clamp01.sub measurable_const).pow_const 2
    rw [integral_map hνc_m.aemeasurable hgm.aestronglyMeasurable]
    simp_rw [hclamp_flip]
    dsimp [σsq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ 1 - clamp01 (x i)
  have hΦ_m : Measurable Φ := Measurable.of_eval fun i ↦ hνc_m.comp (measurable_pi_apply i)
  have hP_map : P.map Φ = Measure.pi (fun _ : Fin n ↦ νc) := by
    have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ 1 - clamp01 (x i)) P :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ aemeasurable_id).comp
        (fun _ y ↦ 1 - clamp01 y) (fun _ ↦ hνc_m)
    have hmap := hind.map_fun_eq_pi_map (fun i ↦ (hνc_m.comp (measurable_pi_apply i)).aemeasurable)
    change P.map (fun ω i ↦ ((fun y ↦ 1 - clamp01 y) ∘ fun x : Fin n → ℝ ↦ x i) ω) = _
    rw [hmap]
    congr 1; funext i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
    rw [← Measure.map_map hνc_m (measurable_pi_apply i), hmp.map_eq]
  have hlow := bennett_iid_pi_lower hn νc hL
  dsimp only at hlow
  rw [hm_c, hσ_c] at hlow
  let S : Set (Fin n → ℝ) :=
    {z | (1 - m) - (∑ i : Fin n, clamp01 (z i)) / (n : ℝ) >
      Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))}
  have hS_m : MeasurableSet S :=
    measurableSet_lt measurable_const
      (measurable_const.sub ((Finset.measurable_sum _ fun i _ ↦
        measurable_clamp01.comp (measurable_pi_apply i)).div_const _))
  have hpre : {x | (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m >
      Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))} = Φ ⁻¹' S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Φ, hclamp_flip]
    have hsum : (1 - m) - (∑ i : Fin n, (1 - clamp01 (x i))) / (n : ℝ) =
        (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_div, div_self hn_pos.ne']
      ring
    rw [hsum]
  rw [hpre, ← Measure.map_apply hΦ_m hS_m, hP_map]
  exact hlow

end BennettIID

/-! ### Lemma E.7: Empirical Bernstein inequalities (Maurer & Pontil, 2009, Theorem 4) -/

section EmpiricalBernsteinMain

private theorem empirical_bernstein_pi_combine {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {L : ℝ} (hL : 0 < L) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let m := ∫ y, clamp01 y ∂ν
    P {x | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
          7 * L / (3 * ((n : ℝ) - 1))} ≤
      2 * ENNReal.ofReal (Real.exp (-L)) ∧
    P {x | (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m >
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
          7 * L / (3 * ((n : ℝ) - 1))} ≤
      2 * ENNReal.ofReal (Real.exp (-L)) ∧
    P {x | |m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ)| >
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
          7 * L / (3 * ((n : ℝ) - 1))} ≤
      3 * ENNReal.ofReal (Real.exp (-L)) := by
  intro P m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let σsq := ∫ y, (clamp01 y - m) ^ 2 ∂ν
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun _ ↦ sq_nonneg _
  have hμZ : ∫ x, clampedSS n x ∂P = ((n : ℝ) - 1) * σsq := integral_clampedSS_eq hn ν
  have hvar := sqrt_clampedSS_deviation hn ν hL
  dsimp only at hvar
  rw [hμZ] at hvar
  have hbenL := bennett_iid_pi_lower (by omega : 0 < n) ν hL
  have hbenU := bennett_iid_pi_upper (by omega : 0 < n) ν hL
  dsimp only at hbenL hbenU
  have hdet : ∀ x : Fin n → ℝ,
      ¬ (Real.sqrt (((n : ℝ) - 1) * σsq) - Real.sqrt (clampedSS n x) > Real.sqrt (2 * L)) →
      Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ)) ≤
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
          7 * L / (3 * ((n : ℝ) - 1)) := by
    intro x hgood
    push Not at hgood
    have hZ0 : 0 ≤ clampedSS n x := (clampedSS_self_bounding hn x).1.1
    have hσ_le : Real.sqrt σsq ≤
        Real.sqrt (clampedSS n x / ((n : ℝ) - 1)) + Real.sqrt (2 * L / ((n : ℝ) - 1)) := by
      have h1 : Real.sqrt (((n : ℝ) - 1) * σsq) = Real.sqrt ((n : ℝ) - 1) * Real.sqrt σsq :=
        Real.sqrt_mul hn1_pos.le σsq
      have h2 : Real.sqrt (clampedSS n x / ((n : ℝ) - 1)) =
          Real.sqrt (clampedSS n x) / Real.sqrt ((n : ℝ) - 1) :=
        Real.sqrt_div hZ0 _
      have h3 : Real.sqrt (2 * L / ((n : ℝ) - 1)) =
          Real.sqrt (2 * L) / Real.sqrt ((n : ℝ) - 1) :=
        Real.sqrt_div (by positivity) _
      rw [h2, h3, ← add_div, le_div_iff₀ (Real.sqrt_pos.mpr hn1_pos)]
      rw [h1] at hgood
      linarith
    have hterm1 : Real.sqrt (2 * σsq * L / (n : ℝ)) =
        Real.sqrt (2 * L / (n : ℝ)) * Real.sqrt σsq := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hterm2 : Real.sqrt (2 * L / (n : ℝ)) * Real.sqrt (clampedSS n x / ((n : ℝ) - 1)) =
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hterm3 : Real.sqrt (2 * L / (n : ℝ)) * Real.sqrt (2 * L / ((n : ℝ) - 1)) ≤
        2 * L / ((n : ℝ) - 1) := by
      have hle_n : 2 * L / (n : ℝ) ≤ 2 * L / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)
      calc
        Real.sqrt (2 * L / (n : ℝ)) * Real.sqrt (2 * L / ((n : ℝ) - 1))
            ≤ Real.sqrt (2 * L / ((n : ℝ) - 1)) * Real.sqrt (2 * L / ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_n) (Real.sqrt_nonneg _)
        _ = 2 * L / ((n : ℝ) - 1) := Real.mul_self_sqrt (by positivity)
    have hterm4 : L / (3 * (n : ℝ)) ≤ L / (3 * ((n : ℝ) - 1)) :=
      div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hσ_le (Real.sqrt_nonneg (2 * L / (n : ℝ)))
    rw [mul_add, hterm2] at hmul
    rw [hterm1]
    have hfrac : 2 * L / ((n : ℝ) - 1) + L / (3 * ((n : ℝ) - 1)) = 7 * L / (3 * ((n : ℝ) - 1)) := by
      field_simp [hn1_pos.ne']; ring
    linarith
  let Evar : Set (Fin n → ℝ) :=
    {x | Real.sqrt (((n : ℝ) - 1) * σsq) - Real.sqrt (clampedSS n x) > Real.sqrt (2 * L)}
  let Elow : Set (Fin n → ℝ) := {x | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
    Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))}
  let Eup : Set (Fin n → ℝ) := {x | (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m >
    Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ))}
  have hsubL : {x | m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) >
      Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
        7 * L / (3 * ((n : ℝ) - 1))} ⊆ Elow ∪ Evar := by
    intro x hx
    by_cases hv : x ∈ Evar
    · exact Or.inr hv
    · exact Or.inl (lt_of_le_of_lt (hdet x hv) hx)
  have hsubU : {x | (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m >
      Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
        7 * L / (3 * ((n : ℝ) - 1))} ⊆ Eup ∪ Evar := by
    intro x hx
    by_cases hv : x ∈ Evar
    · exact Or.inr hv
    · exact Or.inl (lt_of_le_of_lt (hdet x hv) hx)
  have hsubB : {x | |m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ)| >
      Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
        7 * L / (3 * ((n : ℝ) - 1))} ⊆ (Elow ∪ Eup) ∪ Evar := by
    intro x hx
    by_cases hv : x ∈ Evar
    · exact Or.inr hv
    · left
      have hgt : Real.sqrt (2 * σsq * L / (n : ℝ)) + L / (3 * (n : ℝ)) <
          |m - (∑ i : Fin n, clamp01 (x i)) / (n : ℝ)| := lt_of_le_of_lt (hdet x hv) hx
      rcases lt_abs.mp hgt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (show (∑ i : Fin n, clamp01 (x i)) / (n : ℝ) - m > _ by linarith)
  refine ⟨?_, ?_, ?_⟩
  · calc
      P _ ≤ P (Elow ∪ Evar) := measure_mono hsubL
      _ ≤ P Elow + P Evar := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-L)) + ENNReal.ofReal (Real.exp (-L)) := add_le_add hbenL hvar
      _ = 2 * ENNReal.ofReal (Real.exp (-L)) := by rw [two_mul]
  · calc
      P _ ≤ P (Eup ∪ Evar) := measure_mono hsubU
      _ ≤ P Eup + P Evar := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-L)) + ENNReal.ofReal (Real.exp (-L)) := add_le_add hbenU hvar
      _ = 2 * ENNReal.ofReal (Real.exp (-L)) := by rw [two_mul]
  · calc
      P _ ≤ P ((Elow ∪ Eup) ∪ Evar) := measure_mono hsubB
      _ ≤ P (Elow ∪ Eup) + P Evar := measure_union_le _ _
      _ ≤ (P Elow + P Eup) + P Evar := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal (Real.exp (-L)) + ENNReal.ofReal (Real.exp (-L))) +
            ENNReal.ofReal (Real.exp (-L)) := add_le_add (add_le_add hbenL hbenU) hvar
      _ = 3 * ENNReal.ofReal (Real.exp (-L)) := by ring

private theorem transfer_pi_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (_hn : 2 ≤ n) (ν : Measure ℝ)
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {B : Set Ω}
    (hrel : ∀ ω, (∀ i, Y i ω ∈ Set.Icc (0 : ℝ) 1) → ω ∈ B → (fun i ↦ Y i ω) ∈ A) :
    μ B ≤ (Measure.pi (fun _ : Fin n ↦ ν)) A := by
  let Φ : Ω → (Fin n → ℝ) := fun ω i ↦ Y i ω
  have hΦ_m : Measurable Φ := Measurable.of_eval hmeas
  have hmap : μ.map Φ = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [hindep.map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)]
    congr 1; funext i; exact hlaw i
  have hgood : ∀ᵐ ω ∂μ, ∀ i : Fin n, Y i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hbdd
  let Bad : Set Ω := {ω | ¬ ∀ i : Fin n, Y i ω ∈ Set.Icc (0 : ℝ) 1}
  have hBad : μ Bad = 0 := by simpa [Bad, ae_iff] using hgood
  have hsub : B ⊆ (Φ ⁻¹' A) ∪ Bad := by
    intro ω hω
    by_cases hb : ω ∈ Bad
    · exact Or.inr hb
    · left
      have hIcc : ∀ i, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by simpa [Bad] using hb
      exact hrel ω hIcc hω
  calc
    μ B ≤ μ ((Φ ⁻¹' A) ∪ Bad) := measure_mono hsub
    _ ≤ μ (Φ ⁻¹' A) + μ Bad := measure_union_le _ _
    _ = (Measure.pi (fun _ : Fin n ↦ ν)) A := by
      rw [hBad, add_zero, ← Measure.map_apply hΦ_m hA, hmap]

private theorem integral_clamp01_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i)) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, clamp01 y ∂ν = ∫ y, y ∂ν := by
  have hae : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    rw [← hlaw i0]
    exact (ae_map_iff (hmeas i0).aemeasurable measurableSet_Icc).mpr (hbdd i0)
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  exact clamp01_eq_self hy

private theorem empirical_bernstein_of_pi_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 1 < c)
    (g : ℝ → ℝ → ℝ)
    (hg_meas : Measurable (fun x : Fin n → ℝ ↦
      g (∫ y, clamp01 y ∂ν) ((∑ i : Fin n, clamp01 (x i)) / (n : ℝ))))
    (hpi : ∀ {L : ℝ}, 0 < L →
      (Measure.pi (fun _ : Fin n ↦ ν))
        {x : Fin n → ℝ | g (∫ y, clamp01 y ∂ν) ((∑ i : Fin n, clamp01 (x i)) / (n : ℝ)) >
          Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
            7 * L / (3 * ((n : ℝ) - 1))} ≤
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-L))) :
    μ {ω | g (∫ y, y ∂ν) (empMean (fun i ↦ Y i ω)) >
        Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (c / δ) / ((n : ℝ) - 1)) +
          7 * Real.log (c / δ) / (3 * ((n : ℝ) - 1))} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · calc
      μ _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · push Not at hδ1
    let L : ℝ := Real.log (c / δ)
    have hc0 : 0 < c := by linarith
    have hL : 0 < L := Real.log_pos (by rw [one_lt_div hδ]; linarith)
    have hcomb := hpi hL
    have hmean_eq := integral_clamp01_eq hn ν Y hmeas hlaw hbdd
    have hZ_meas : Measurable (clampedSS n) := measurable_clampedSS n
    have hA_m : MeasurableSet {x : Fin n → ℝ | g (∫ y, clamp01 y ∂ν)
        ((∑ i : Fin n, clamp01 (x i)) / (n : ℝ)) >
        Real.sqrt (2 * (clampedSS n x / (n : ℝ)) * L / ((n : ℝ) - 1)) +
          7 * L / (3 * ((n : ℝ) - 1))} :=
      measurableSet_lt
        ((Real.continuous_sqrt.measurable.comp
          (((measurable_const.mul (hZ_meas.div_const _)).mul_const _).div_const _)).add
          measurable_const)
        hg_meas
    have hval : ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-L)) = ENNReal.ofReal δ := by
      dsimp [L]
      rw [Real.exp_neg, Real.exp_log (div_pos hc0 hδ), inv_div, ← ENNReal.ofReal_mul hc0.le]
      congr 1; field_simp [hc0.ne']
    refine (transfer_pi_bound hn ν Y hmeas hindep hlaw hbdd hA_m fun ω hIcc hω ↦ ?_).trans
      (hcomb.trans_eq hval)
    change g (∫ y, y ∂ν) (empMean (fun i ↦ Y i ω)) > _ at hω
    change g (∫ y, clamp01 y ∂ν) ((∑ i : Fin n, clamp01 (Y i ω)) / (n : ℝ)) > _
    have hcl : ∀ i : Fin n, clamp01 (Y i ω) = Y i ω := fun i ↦ clamp01_eq_self (hIcc i)
    have hss : clampedSS n (fun i ↦ Y i ω) / (n : ℝ) = empVar (fun i ↦ Y i ω) := by
      dsimp [clampedSS, empVar, empMean]; simp_rw [hcl]
    rw [hmean_eq, hss]; simp_rw [hcl]; exact hω

/-- **Lemma E.7 (`lem:empiricalbernstein`, Maurer & Pontil 2009 Theorem 4, one-sided lower tail)**
with exact `log(2 / δ)` and exact constant `7 / 3`. -/
theorem empirical_bernstein_one_sided_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | (∫ y, y ∂ν) - empMean (fun i ↦ Y i ω) >
        Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (2 / δ) / ((n : ℝ) - 1)) +
          7 * Real.log (2 / δ) / (3 * ((n : ℝ) - 1))} ≤ ENNReal.ofReal δ :=
  empirical_bernstein_of_pi_tail hn ν Y hmeas hindep hlaw hbdd hδ (by norm_num : (1 : ℝ) < 2)
    (fun m s ↦ m - s)
    (measurable_const.sub ((Finset.measurable_sum _ fun i _ ↦
      measurable_clamp01.comp (measurable_pi_apply i)).div_const _))
    (fun {L} hL ↦ by
      rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      exact (empirical_bernstein_pi_combine hn ν hL).1)

/-- **Lemma E.7 (`lem:empiricalbernstein`, Maurer & Pontil 2009 Theorem 4, one-sided upper tail)**
with exact `log(2 / δ)` and exact constant `7 / 3`. -/
theorem empirical_bernstein_one_sided_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | empMean (fun i ↦ Y i ω) - (∫ y, y ∂ν) >
        Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (2 / δ) / ((n : ℝ) - 1)) +
          7 * Real.log (2 / δ) / (3 * ((n : ℝ) - 1))} ≤ ENNReal.ofReal δ :=
  empirical_bernstein_of_pi_tail hn ν Y hmeas hindep hlaw hbdd hδ (by norm_num : (1 : ℝ) < 2)
    (fun m s ↦ s - m)
    (((Finset.measurable_sum _ fun i _ ↦
      measurable_clamp01.comp (measurable_pi_apply i)).div_const _).sub measurable_const)
    (fun {L} hL ↦ by
      rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      exact (empirical_bernstein_pi_combine hn ν hL).2.1)

/-- **Lemma E.7 (`lem:empiricalbernstein`, sharp two-sided corollary)** — combining the upper and
lower Bennett tails with a single variance-concentration event gives `log(3 / δ)`. -/
theorem empirical_bernstein_two_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | |(∫ y, y ∂ν) - empMean (fun i ↦ Y i ω)| >
        Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (3 / δ) / ((n : ℝ) - 1)) +
          7 * Real.log (3 / δ) / (3 * ((n : ℝ) - 1))} ≤ ENNReal.ofReal δ :=
  empirical_bernstein_of_pi_tail hn ν Y hmeas hindep hlaw hbdd hδ (by norm_num : (1 : ℝ) < 3)
    (fun m s ↦ |m - s|)
    (continuous_abs.measurable.comp (measurable_const.sub ((Finset.measurable_sum _ fun i _ ↦
      measurable_clamp01.comp (measurable_pi_apply i)).div_const _)))
    (fun {L} hL ↦ by
      rw [show ENNReal.ofReal 3 = (3 : ℝ≥0∞) by norm_num]
      exact (empirical_bernstein_pi_combine hn ν hL).2.2)

/-- Scaled two-sided Empirical Bernstein inequality for i.i.d. random variables taking values in
`[0, B]` (`B > 0`), used for value functions `V^{c,⋆} ∈ [0, H]` in event `E^⋆`. -/
theorem empirical_bernstein_two_sided_scaled {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = ν)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) B)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | |(∫ y, y ∂ν) - empMean (fun i ↦ Y i ω)| >
        Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (3 / δ) / ((n : ℝ) - 1)) +
          7 * B * Real.log (3 / δ) / (3 * ((n : ℝ) - 1))} ≤ ENNReal.ofReal δ := by
  let scale : ℝ → ℝ := fun y ↦ y / B
  have hsc_m : Measurable scale := measurable_id.div_const B
  let ν' : Measure ℝ := ν.map scale
  have hν'_prob : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hsc_m.aemeasurable).mpr inferInstance
  let Y' : Fin n → Ω → ℝ := fun i ω ↦ Y i ω / B
  have hY'_m : ∀ i, Measurable (Y' i) := fun i ↦ (hmeas i).div_const B
  have hY'_ind : iIndepFun Y' μ := hindep.comp (fun _ ↦ scale) (fun _ ↦ hsc_m)
  have hY'_law : ∀ i, μ.map (Y' i) = ν' := fun i ↦ by
    change μ.map (scale ∘ Y i) = ν.map scale
    rw [← Measure.map_map hsc_m (hmeas i), hlaw i]
  have hY'_bdd : ∀ i, ∀ᵐ ω ∂μ, Y' i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [hbdd i] with ω h
    exact ⟨div_nonneg h.1 hB.le, (div_le_one hB).mpr h.2⟩
  have hmean' : ∫ y, y ∂ν' = (∫ y, y ∂ν) / B := by
    change ∫ y, id y ∂(ν.map scale) = (∫ y, y ∂ν) / B
    rw [integral_map hsc_m.aemeasurable measurable_id.aestronglyMeasurable]
    dsimp [id, scale]; rw [integral_div]
  have h2 := empirical_bernstein_two_sided hn ν' Y' hY'_m hY'_ind hY'_law hY'_bdd hδ
  refine le_trans (measure_mono fun ω hω ↦ ?_) h2
  change |(∫ y, y ∂ν) - empMean (fun i ↦ Y i ω)| > _ at hω
  change |(∫ y, y ∂ν') - empMean (fun i ↦ Y' i ω)| > _
  have hempM : empMean (fun i ↦ Y' i ω) = empMean (fun i ↦ Y i ω) / B := by
    dsimp [empMean, Y']; rw [← Finset.sum_div, div_div, mul_comm B, ← div_div]
  have hempV : empVar (fun i ↦ Y' i ω) = empVar (fun i ↦ Y i ω) / B ^ 2 := by
    dsimp [empVar]
    have hsub_i : ∀ i : Fin n, (Y' i ω - empMean (fun j ↦ Y' j ω)) ^ 2 =
        (Y i ω - empMean (fun j ↦ Y j ω)) ^ 2 / B ^ 2 := by
      intro i; rw [hempM]; dsimp [Y']; rw [← sub_div, div_pow]
    simp_rw [hsub_i]
    rw [← Finset.sum_div, div_div, mul_comm (B ^ 2), ← div_div]
  rw [hmean', hempM, hempV, ← sub_div, abs_div, abs_of_pos hB]
  have hsq : Real.sqrt (2 * (empVar (fun i ↦ Y i ω) / B ^ 2) * Real.log (3 / δ) / ((n : ℝ) - 1)) =
      Real.sqrt (2 * empVar (fun i ↦ Y i ω) * Real.log (3 / δ) / ((n : ℝ) - 1)) / B := by
    have hrew : 2 * (empVar (fun i ↦ Y i ω) / B ^ 2) * Real.log (3 / δ) / ((n : ℝ) - 1) =
        (2 * empVar (fun i ↦ Y i ω) * Real.log (3 / δ) / ((n : ℝ) - 1)) / B ^ 2 := by ring
    rw [hrew, Real.sqrt_div' _ (sq_nonneg B), Real.sqrt_sq hB.le]
  rw [hsq]
  have hlin : 7 * Real.log (3 / δ) / (3 * ((n : ℝ) - 1)) =
      (7 * B * Real.log (3 / δ) / (3 * ((n : ℝ) - 1))) / B := by
    field_simp [hB.ne']
  rw [hlin, ← add_div]
  exact div_lt_div_of_pos_right hω hB

end EmpiricalBernsteinMain

end Papers.arxiv_2410_22908
