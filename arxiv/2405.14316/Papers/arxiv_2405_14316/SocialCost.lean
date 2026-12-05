module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_14316.Concentration

/-!
# Approximating the Expected Social Cost of Random Serial Dictatorship

Formalization of Section 5 and Appendix B of Caragiannis and Homrighausen,
*"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"*
(`arXiv:2405.14316`, `main.tex:352-556, 595-656`).

## Main results

* `Papers.arxiv_2405_14316.sum_best_cost_le_optSC` and `sum_best_cost_sq_le_optSC_sq`:
  `∑ cᵢ(rᵢ) ≤ OPT(I)` and `∑ cᵢ(rᵢ)² ≤ OPT(I)²` (`cl:sum-of-best-bound`, `main.tex:430-441`).
* `Papers.arxiv_2405_14316.optSC_reduce_le`: `OPT(I_{-i}) ≤ OPT(I) + cᵢ(rᵢ)`
  (`cl:soc-cost-opt-bound`, `main.tex:462-477`).
* `Papers.arxiv_2405_14316.rsdSC_le_mul_optSC` and `exp_soc_cost_reduce_bound`:
  unconditional proof of `RSD(I) ≤ n · OPT(I)` (`cl:exp-soc-cost-bound`, `main.tex:444-447`).
* `Papers.arxiv_2405_14316.socialCost_sd_le_two_pow_sub_one_mul_optSC`: unconditional proof of
  `SC(SD(I, π)) ≤ (2ⁿ - 1) · OPT(I)` (`main.tex:604`).
* `Papers.arxiv_2405_14316.exp_sc_square_le`: second-moment bound `E[SC(SD(I, π))²] ≤ n³ OPT(I)²`
  (`lem:exp-sc-square`, `main.tex:404-500`).
* `Papers.arxiv_2405_14316.rsd_lower_bound_sc_quantitative` and `rsd_lower_bound_sc`:
  exponential sample-complexity lower bound for Algorithm 1 (`thm:rsd_lower_bound_sc`,
  `main.tex:375-399`).
* `Papers.arxiv_2405_14316.sc_rsd_single_instance`: constant-probability guarantee for
  Algorithm 1 (`lem:sc_rsd_single_instance`, `main.tex:505-520`).
* `Papers.arxiv_2405_14316.sc_rsd_upper_bound` and `sc_rsd_upper_bound_weak`:
  `O((n³ / ε²) ln(2 / δ))` sample upper bound for Algorithm 2 (`thm:sc_rsd_upper_bound`,
  `main.tex:524-555`), plus `sc_rsd_upper_bound_counterexample_zero`.
* `Papers.arxiv_2405_14316.sc_rsd_upper_bound_Bernstein` and `sc_rsd_upper_bound_Chebyshev`:
  Appendix B guarantees for Algorithm 1 (`thm:sc_rsd_upper_bound_Bernstein`,
  `thm:sc_rsd_upper_bound_Chebyshev`, `main.tex:599-655`).
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.GameTheory.RandomAssignment Cslib.Probability.PMF Finset MeasureTheory
open ProbabilityTheory

/-! ### Section 5.2: Structural Claims and Second-Moment Bound (`lem:exp-sc-square`) -/

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    have hih := ih hs0
    nlinarith

/-- **Claim (`cl:sum-of-best-bound`, Part 1, `main.tex:430-441`)**:
the sum of each agent's minimum item cost is at most `OPT(I)`. -/
theorem sum_best_cost_le_optSC {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) :
    ∑ i : Fin n, I.cost i (I.pref i 0) ≤ optSC I := by
  obtain ⟨M, hM⟩ := exists_optSC_matching I
  rw [← hM, socialCost_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ I.top_cost_le i (M i)

/-- **Claim (`cl:sum-of-best-bound`, Part 2, `main.tex:430-441`)**:
the sum of squares of each agent's minimum item cost is at most `OPT(I)²`. -/
theorem sum_best_cost_sq_le_optSC_sq {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) :
    ∑ i : Fin n, (I.cost i (I.pref i 0)) ^ 2 ≤ (optSC I) ^ 2 := by
  have h1 := sum_best_cost_le_optSC I
  have hnn : 0 ≤ ∑ i : Fin n, I.cost i (I.pref i 0) :=
    Finset.sum_nonneg fun i _ ↦ I.cost_nonneg i _
  calc ∑ i : Fin n, (I.cost i (I.pref i 0)) ^ 2
      ≤ (∑ i : Fin n, I.cost i (I.pref i 0)) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg Finset.univ _ fun i _ ↦ I.cost_nonneg i _
    _ ≤ (optSC I) ^ 2 := pow_le_pow_left₀ hnn h1 2

/-- Restrict a matching `M₁ : Equiv.Perm (Fin (n + 1))` with `M₁ i = r` to a matching on `Fin n`. -/
private def restrictPermOfFix {n : ℕ} (M₁ : Equiv.Perm (Fin (n + 1))) (i r : Fin (n + 1))
    (h : M₁ i = r) : Equiv.Perm (Fin n) where
  toFun a := finPredNe r (M₁ (i.succAbove a)) fun heq ↦
    Fin.succAbove_ne i a (M₁.injective (heq.trans h.symm))
  invFun g := finPredNe i (M₁.symm (r.succAbove g)) fun heq ↦
    Fin.succAbove_ne r g (M₁.symm.injective (heq.trans (M₁.symm_apply_eq.mpr h.symm).symm))
  left_inv a := by
    simp only [succAbove_finPredNe, Equiv.symm_apply_apply, finPredNe_succAbove]
  right_inv g := by
    simp only [succAbove_finPredNe, Equiv.apply_symm_apply, finPredNe_succAbove]

private lemma succAbove_restrictPermOfFix {n : ℕ} (M₁ : Equiv.Perm (Fin (n + 1)))
    (i r : Fin (n + 1)) (h : M₁ i = r) (a : Fin n) :
    r.succAbove (restrictPermOfFix M₁ i r h a) = M₁ (i.succAbove a) := by
  simp only [restrictPermOfFix, Equiv.coe_fn_mk, succAbove_finPredNe]

/-- **Claim (`cl:soc-cost-opt-bound`, `main.tex:462-477`)**:
removing agent `i` and their most preferred item `rᵢ` increases the optimal social cost by at most
`cᵢ(rᵢ)`. -/
theorem optSC_reduce_le {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance (n + 1) X) (i : Fin (n + 1)) :
    optSC (reduceMetricCostInstance I i) ≤ optSC I + I.cost i (I.pref i 0) := by
  obtain ⟨M, hM⟩ := exists_optSC_matching I
  set r := I.pref i 0
  set M₁ := M.trans (Equiv.swap (M i) r)
  have hM₁_i : M₁ i = r := by
    simp [M₁]
  let M' := restrictPermOfFix M₁ i r hM₁_i
  have hcost_M' : socialCost (reduceMetricCostInstance I i) M' =
      socialCost I M₁ - I.cost i r := by
    have hsum := Fin.sum_univ_succAbove (fun a : Fin (n + 1) ↦ I.cost a (M₁ a)) i
    rw [hM₁_i] at hsum
    have hsub : socialCost (reduceMetricCostInstance I i) M' =
        ∑ a : Fin n, I.cost (i.succAbove a) (M₁ (i.succAbove a)) := by
      rw [socialCost_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [reduceMetricCostInstance_cost, succAbove_restrictPermOfFix]
    rw [hsub, socialCost_eq_sum]
    linarith
  calc optSC (reduceMetricCostInstance I i)
      ≤ socialCost (reduceMetricCostInstance I i) M' := optSC_le_socialCost _ M'
    _ = socialCost I M₁ - I.cost i r := hcost_M'
    _ ≤ socialCost I M + I.cost i r := by
        by_cases heq : M i = r
        · have hM₁_eq : M₁ = M := by
            ext x
            simp [M₁, heq]
          rw [hM₁_eq]
          linarith [I.cost_nonneg i r]
        · set j := M.symm r
          have hji : j ≠ i := by
            intro h
            apply heq
            rw [← h]
            exact M.apply_symm_apply r
          have hMj : M j = r := M.apply_symm_apply r
          have hM₁_j : M₁ j = M i := by
            simp [M₁, hMj]
          have hM₁_other : ∀ x : Fin (n + 1), x ≠ i → x ≠ j → M₁ x = M x := by
            intro x hxi hxj
            have h1 : M x ≠ M i := fun h ↦ hxi (M.injective h)
            have h2 : M x ≠ r := fun h ↦ hxj (M.injective (h.trans hMj.symm))
            simp [M₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hdiff : socialCost I M₁ - socialCost I M =
              (I.cost i r + I.cost j (M i)) - (I.cost i (M i) + I.cost j r) := by
            rw [socialCost_eq_sum, socialCost_eq_sum, ← Finset.sum_sub_distrib]
            have hpair : ∑ x : Fin (n + 1), (I.cost x (M₁ x) - I.cost x (M x)) =
                ∑ x ∈ ({i, j} : Finset (Fin (n + 1))), (I.cost x (M₁ x) - I.cost x (M x)) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              rw [hM₁_other x hx.1 hx.2, sub_self]
            rw [hpair, Finset.sum_pair hji.symm, hM₁_i, hM₁_j, hMj]
            ring
          have htri := I.cost_triangle j i (M i) r
          linarith
    _ = optSC I + I.cost i r := by rw [hM]

/-- Unconditional proof of the linear bound of Caragiannis–Filos-Ratsikas–Frederiksen–Hansen–Tan
(2016): `RSD(I) ≤ n · OPT(I)` for every metric cost instance with `n` agents/items. -/
theorem rsdSC_le_mul_optSC :
    ∀ {n : ℕ} {X : Type*} [MetricSpace X] (I : MetricCostInstance n X),
      rsdSC I ≤ (n : ℝ) * optSC I
  | 0, _, _, I => by
    simp [rsdSC_eq_avg, socialCost_eq_sum]
  | n + 1, _, _, I => by
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsplit : rsdSC I = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        (I.cost i (I.pref i 0) + rsdSC (reduceMetricCostInstance I i)) := by
      rw [rsdSC_eq_avg, avg_perm_eq_avg_first]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [socialCost_sd_split I i, rsdSC_eq_avg]
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hfac.ne']
    rw [hsplit]
    have hsum_le : ∑ i : Fin (n + 1),
        (I.cost i (I.pref i 0) + rsdSC (reduceMetricCostInstance I i)) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * optSC I := by
      calc ∑ i : Fin (n + 1), (I.cost i (I.pref i 0) + rsdSC (reduceMetricCostInstance I i))
          = (∑ i : Fin (n + 1), I.cost i (I.pref i 0)) +
              ∑ i : Fin (n + 1), rsdSC (reduceMetricCostInstance I i) := Finset.sum_add_distrib
        _ ≤ optSC I + ∑ i : Fin (n + 1), (n : ℝ) * optSC (reduceMetricCostInstance I i) := by
            gcongr with i
            · exact sum_best_cost_le_optSC I
            · exact rsdSC_le_mul_optSC (reduceMetricCostInstance I i)
        _ ≤ optSC I + ∑ i : Fin (n + 1), (n : ℝ) * (optSC I + I.cost i (I.pref i 0)) := by
            gcongr with i
            exact optSC_reduce_le I i
        _ = optSC I + (n : ℝ) * (((n + 1 : ℕ) : ℝ) * optSC I +
              ∑ i : Fin (n + 1), I.cost i (I.pref i 0)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ optSC I + (n : ℝ) * (((n + 1 : ℕ) : ℝ) * optSC I + optSC I) := by
            gcongr
            exact sum_best_cost_le_optSC I
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * optSC I := by
            push_cast
            ring
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (I.cost i (I.pref i 0) + rsdSC (reduceMetricCostInstance I i))
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * optSC I) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
      _ = ((n + 1 : ℕ) : ℝ) * optSC I := by
          field_simp [hm_pos.ne']

/-- **Claim (`cl:exp-soc-cost-bound`, `main.tex:444-447`)**:
for every metric cost instance `I` with `n + 1` agents/items and every agent `i`,
`RSD(I_{-i}) ≤ n · OPT(I_{-i})`. -/
theorem exp_soc_cost_reduce_bound {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance (n + 1) X) (i : Fin (n + 1)) :
    rsdSC (reduceMetricCostInstance I i) ≤ (n : ℝ) * optSC (reduceMetricCostInstance I i) :=
  rsdSC_le_mul_optSC (reduceMetricCostInstance I i)

/-- Unconditional proof of the Kalyanasundaram–Pruhs (1993) bound: for every agent ordering `σ`,
`SC(SD(I, σ)) ≤ (2ⁿ - 1) · OPT(I)`. -/
theorem socialCost_sd_le_two_pow_sub_one_mul_optSC :
    ∀ {n : ℕ} {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (σ : Equiv.Perm (Fin n)),
      socialCost I (serialDictatorship I.pref σ) ≤ ((2 : ℝ) ^ n - 1) * optSC I
  | 0, _, _, I, σ => by
    simp [socialCost_eq_sum]
  | n + 1, _, _, I, σ => by
    set p := permSplitFirst n σ
    have hσ : σ = (permSplitFirst n).symm (p.1, p.2) := by
      simp [p]
    rw [hσ, socialCost_sd_split]
    have hih := socialCost_sd_le_two_pow_sub_one_mul_optSC (reduceMetricCostInstance I p.1) p.2
    have hred := optSC_reduce_le I p.1
    have hci : I.cost p.1 (I.pref p.1 0) ≤ optSC I :=
      (Finset.single_le_sum (fun j _ ↦ I.cost_nonneg j (I.pref j 0)) (Finset.mem_univ p.1)).trans
        (sum_best_cost_le_optSC I)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hmul := mul_le_mul_of_nonneg_left hred (sub_nonneg.mpr hpow_ge)
    have hci2 := mul_le_mul_of_nonneg_left hci (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    rw [h2]
    linarith

/-- Weakened form `(2ⁿ) · OPT(I)` used in `thm:sc_rsd_upper_bound_Bernstein` (`main.tex:604`). -/
theorem socialCost_sd_le_two_pow_mul_optSC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (σ : Equiv.Perm (Fin n)) :
    socialCost I (serialDictatorship I.pref σ) ≤ (2 : ℝ) ^ n * optSC I := by
  have h := socialCost_sd_le_two_pow_sub_one_mul_optSC I σ
  linarith [optSC_nonneg I]

/-- **Lemma (`lem:exp-sc-square`, `main.tex:404-500`)**:
for every metric cost instance `I` with `n` agents/items, the expected squared social cost of RSD
satisfies `E[SC(SD(I, π))²] ≤ n³ · OPT(I)²`. -/
theorem exp_sc_square_le :
    ∀ {n : ℕ} {X : Type*} [MetricSpace X] (I : MetricCostInstance n X),
      (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), (socialCost I (serialDictatorship I.pref σ)) ^ 2 ≤
        (n : ℝ) ^ 3 * (optSC I) ^ 2
  | 0, _, _, I => by
    simp [socialCost_eq_sum]
  | n + 1, _, _, I => by
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsplit : (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (n + 1)), (socialCost I (serialDictatorship I.pref σ)) ^ 2 =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((I.cost i (I.pref i 0)) ^ 2 +
            2 * I.cost i (I.pref i 0) * rsdSC (reduceMetricCostInstance I i) +
            (Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n),
              (socialCost (reduceMetricCostInstance I i)
                (serialDictatorship (reduceMetricCostInstance I i).pref τ)) ^ 2) := by
      rw [avg_perm_eq_avg_first]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [socialCost_sd_split I i]
      have hexp : ∀ τ : Equiv.Perm (Fin n),
          (I.cost i (I.pref i 0) +
            socialCost (reduceMetricCostInstance I i)
              (serialDictatorship (reduceMetricCostInstance I i).pref τ)) ^ 2 =
          (I.cost i (I.pref i 0)) ^ 2 +
            2 * I.cost i (I.pref i 0) *
              socialCost (reduceMetricCostInstance I i)
                (serialDictatorship (reduceMetricCostInstance I i).pref τ) +
            (socialCost (reduceMetricCostInstance I i)
              (serialDictatorship (reduceMetricCostInstance I i).pref τ)) ^ 2 := fun τ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, mul_add]
      congr 1
      · congr 1
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hfac.ne']
        · rw [← Finset.mul_sum, rsdSC_eq_avg]
          ring
    rw [hsplit]
    have hsum1 : ∑ i : Fin (n + 1), (I.cost i (I.pref i 0)) ^ 2 ≤ (optSC I) ^ 2 :=
      sum_best_cost_sq_le_optSC_sq I
    have hsum2 : ∑ i : Fin (n + 1),
        I.cost i (I.pref i 0) * optSC (reduceMetricCostInstance I i) ≤ 2 * (optSC I) ^ 2 := by
      calc ∑ i : Fin (n + 1), I.cost i (I.pref i 0) * optSC (reduceMetricCostInstance I i)
          ≤ ∑ i : Fin (n + 1), I.cost i (I.pref i 0) * (optSC I + I.cost i (I.pref i 0)) := by
            gcongr with i
            · exact I.cost_nonneg i _
            · exact optSC_reduce_le I i
        _ = optSC I * (∑ i : Fin (n + 1), I.cost i (I.pref i 0)) +
              ∑ i : Fin (n + 1), (I.cost i (I.pref i 0)) ^ 2 := by
            simp_rw [mul_add, ← sq]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (optSC I)]
        _ ≤ optSC I * optSC I + (optSC I) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left (sum_best_cost_le_optSC I) (optSC_nonneg I)
            linarith [sum_best_cost_sq_le_optSC_sq I]
        _ = 2 * (optSC I) ^ 2 := by ring
    have hsum3 : ∑ i : Fin (n + 1), (optSC (reduceMetricCostInstance I i)) ^ 2 ≤
        (((n + 1 : ℕ) : ℝ) + 3) * (optSC I) ^ 2 := by
      calc ∑ i : Fin (n + 1), (optSC (reduceMetricCostInstance I i)) ^ 2
          ≤ ∑ i : Fin (n + 1), (optSC I + I.cost i (I.pref i 0)) ^ 2 := by
            gcongr with i
            · exact optSC_nonneg _
            · exact optSC_reduce_le I i
        _ = ((n + 1 : ℕ) : ℝ) * (optSC I) ^ 2 +
              2 * optSC I * (∑ i : Fin (n + 1), I.cost i (I.pref i 0)) +
              ∑ i : Fin (n + 1), (I.cost i (I.pref i 0)) ^ 2 := by
            have hexp : ∀ i : Fin (n + 1), (optSC I + I.cost i (I.pref i 0)) ^ 2 =
                (optSC I) ^ 2 + 2 * optSC I * I.cost i (I.pref i 0) +
                  (I.cost i (I.pref i 0)) ^ 2 := fun i ↦ by ring
            simp_rw [hexp, Finset.sum_add_distrib]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
        _ ≤ ((n + 1 : ℕ) : ℝ) * (optSC I) ^ 2 + 2 * optSC I * optSC I + (optSC I) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left (sum_best_cost_le_optSC I)
              (by linarith [optSC_nonneg I] : 0 ≤ 2 * optSC I)
            linarith [sum_best_cost_sq_le_optSC_sq I]
        _ = (((n + 1 : ℕ) : ℝ) + 3) * (optSC I) ^ 2 := by ring
    have htotal : ∑ i : Fin (n + 1),
          ((I.cost i (I.pref i 0)) ^ 2 +
            2 * I.cost i (I.pref i 0) * rsdSC (reduceMetricCostInstance I i) +
            (Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n),
              (socialCost (reduceMetricCostInstance I i)
                (serialDictatorship (reduceMetricCostInstance I i).pref τ)) ^ 2) ≤
        ((n + 1 : ℕ) : ℝ) ^ 4 * (optSC I) ^ 2 := by
      have hterm : ∑ i : Fin (n + 1),
            ((I.cost i (I.pref i 0)) ^ 2 +
              2 * I.cost i (I.pref i 0) * rsdSC (reduceMetricCostInstance I i) +
              (Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n),
                (socialCost (reduceMetricCostInstance I i)
                  (serialDictatorship (reduceMetricCostInstance I i).pref τ)) ^ 2) ≤
          (∑ i : Fin (n + 1), (I.cost i (I.pref i 0)) ^ 2) +
            2 * (n : ℝ) * (∑ i : Fin (n + 1),
              I.cost i (I.pref i 0) * optSC (reduceMetricCostInstance I i)) +
            (n : ℝ) ^ 3 * ∑ i : Fin (n + 1), (optSC (reduceMetricCostInstance I i)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
          (Finset.sum_le_sum fun i _ ↦ ?_)
        · have h1 := exp_soc_cost_reduce_bound I i
          have hc := I.cost_nonneg i (I.pref i 0)
          nlinarith
        · exact exp_sc_square_le (reduceMetricCostInstance I i)
      have hcoeff : (1 : ℝ) + 2 * (n : ℝ) * 2 + (n : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) + 3) ≤
          ((n + 1 : ℕ) : ℝ) ^ 4 := by
        have hdiff : ((n + 1 : ℕ) : ℝ) ^ 4 -
            (1 + 2 * (n : ℝ) * 2 + (n : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) + 3)) =
            6 * (n : ℝ) ^ 2 := by
          push_cast
          ring
        nlinarith [sq_nonneg (n : ℝ)]
      have hopt_sq : 0 ≤ (optSC I) ^ 2 := sq_nonneg _
      calc _ ≤ (optSC I) ^ 2 + 2 * (n : ℝ) * (2 * (optSC I) ^ 2) +
              (n : ℝ) ^ 3 * ((((n + 1 : ℕ) : ℝ) + 3) * (optSC I) ^ 2) := by
            have h2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 2 * (n : ℝ))
            have h3 := mul_le_mul_of_nonneg_left hsum3 (by positivity : 0 ≤ (n : ℝ) ^ 3)
            linarith
        _ = (1 + 2 * (n : ℝ) * 2 + (n : ℝ) ^ 3 * (((n + 1 : ℕ) : ℝ) + 3)) * (optSC I) ^ 2 := by
            ring
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 4 * (optSC I) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff hopt_sq
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * _
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 4 * (optSC I) ^ 2) :=
          mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hm_pos.le)
      _ = ((n + 1 : ℕ) : ℝ) ^ 3 * (optSC I) ^ 2 := by
          field_simp [hm_pos.ne']

/-! ### Section 5.1: Exponential Lower Bound for Algorithm 1 (`thm:rsd_lower_bound_sc`) -/

/-- Worst-case metric cost instance `I_n` on `ℝ` (`main.tex:381`): agents at `1, 2, 4, …, 2^{n-1}`
and items at `-1, 2, 4, …, 2^{n-1}`, with preferences sorted by distance via `Tuple.sort`. -/
noncomputable def scLowerBoundInstance (n : ℕ) : MetricCostInstance n ℝ where
  agentPos i := (2 : ℝ) ^ i.val
  itemPos g := if g.val = 0 then (-1 : ℝ) else (2 : ℝ) ^ g.val
  pref i := Tuple.sort fun g : Fin n ↦
    dist ((2 : ℝ) ^ i.val) (if g.val = 0 then (-1 : ℝ) else (2 : ℝ) ^ g.val)
  consistent i :=
    Tuple.monotone_sort (fun g : Fin n ↦
      dist ((2 : ℝ) ^ i.val) (if g.val = 0 then (-1 : ℝ) else (2 : ℝ) ^ g.val))

private lemma scLowerBoundInstance_optSC_le (n : ℕ) (hn : 1 ≤ n) :
    optSC (scLowerBoundInstance n) ≤ 2 := by
  refine (optSC_le_socialCost (scLowerBoundInstance n) 1).trans ?_
  rw [socialCost_eq_sum]
  simp only [MetricCostInstance.cost_eq_dist, scLowerBoundInstance]
  have : NeZero n := ⟨by omega⟩
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp [Real.dist_eq]
    norm_num
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hv]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma scLowerBoundInstance_sd_id {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    serialDictatorship (scLowerBoundInstance n).pref 1 i =
      if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩ := by
  set I := scLowerBoundInstance n
  suffices h : ∀ t : ℕ, (ht : t < n) →
      serialDictatorship I.pref 1 ⟨t, ht⟩ =
        if h' : t + 1 < n then ⟨t + 1, h'⟩ else ⟨0, by omega⟩ by
    exact h i.val i.isLt
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    set i : Fin n := ⟨t, ht⟩
    by_cases hnext : t + 1 < n
    · simp only [hnext, ↓reduceDIte]
      set g : Fin n := ⟨t + 1, hnext⟩
      set o := serialDictatorship I.pref 1 i
      have ho_not_prev : ∀ s : ℕ, (hs : s < t) → o ≠ ⟨s + 1, by omega⟩ := by
        intro s hs heq
        have hprev := ih s hs (by omega)
        have hs' : s + 1 < n := by omega
        simp only [hs', ↓reduceDIte] at hprev
        have hinj := (serialDictatorship I.pref 1).injective (heq.trans hprev.symm)
        have : t = s := congrArg Fin.val hinj
        omega
      by_contra hne
      have hdist_lt : I.cost i g < I.cost i o := by
        have hgi : I.cost i g = (2 : ℝ) ^ t := by
          simp only [MetricCostInstance.cost_eq_dist, I, scLowerBoundInstance, i, g, Real.dist_eq]
          have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
          simp only [hne0, ↓reduceIte, pow_succ]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          rw [show (2 : ℝ) ^ t - (2 : ℝ) ^ t * 2 = -((2 : ℝ) ^ t) by ring, abs_neg,
            abs_of_pos h2pos]
        rw [hgi]
        by_cases ho0 : o.val = 0
        · simp only [MetricCostInstance.cost_eq_dist, I, scLowerBoundInstance, i, ho0, ↓reduceIte,
            Real.dist_eq]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          rw [show (2 : ℝ) ^ t - (-1) = (2 : ℝ) ^ t + 1 by ring, abs_of_pos (by linarith)]
          linarith
        · have ho_ge : t + 2 ≤ o.val := by
            by_contra hlt
            push Not at hlt
            have ho_ne_g : o.val ≠ t + 1 := fun hv ↦ hne (Fin.ext hv)
            have ho_le : o.val ≤ t := by omega
            have hs : o.val - 1 < t := by omega
            have heq : o = ⟨(o.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
            exact ho_not_prev (o.val - 1) hs heq
          simp only [MetricCostInstance.cost_eq_dist, I, scLowerBoundInstance, i, ho0, ↓reduceIte,
            Real.dist_eq]
          have hpow_ge : (2 : ℝ) ^ (t + 2) ≤ (2 : ℝ) ^ o.val :=
            pow_le_pow_right₀ (by norm_num) ho_ge
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          have hsub : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by rw [pow_add]; ring
          have hneg : (2 : ℝ) ^ t - (2 : ℝ) ^ o.val ≤ -(3 * (2 : ℝ) ^ t) := by linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hrank_lt : (I.pref i).symm g < (I.pref i).symm o := by
        by_contra hge
        have hle := I.consistent i (le_of_not_gt hge)
        simp only [Equiv.apply_symm_apply] at hle
        exact hdist_lt.not_ge hle
      obtain ⟨j, hj_lt, hj_eq⟩ := serialDictatorship_taken_before I.pref 1 hrank_lt
      have hj_val : j.val < t := by
        change ((1 : Equiv.Perm (Fin n)).symm j).val < ((1 : Equiv.Perm (Fin n)).symm i).val
          at hj_lt
        exact hj_lt
      have hprev := ih j.val hj_val j.isLt
      have hj' : j.val + 1 < n := by omega
      simp only [Fin.eta, hj', ↓reduceDIte] at hprev
      have : j.val + 1 = t + 1 := congrArg Fin.val (hprev.symm.trans hj_eq)
      omega
    · simp only [hnext, ↓reduceDIte]
      have ht_last : t = n - 1 := by omega
      set o := serialDictatorship I.pref 1 i
      by_contra hne
      have ho0 : o.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      have hs : o.val - 1 < t := by omega
      have hprev := ih (o.val - 1) hs (by omega)
      have ho' : o.val - 1 + 1 < n := by omega
      simp only [ho', ↓reduceDIte] at hprev
      have ho_eq : o = ⟨(o.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hinj := (serialDictatorship I.pref 1).injective (ho_eq.trans hprev.symm)
      have : t = o.val - 1 := congrArg Fin.val hinj
      omega

private lemma scLowerBoundInstance_sd_id_cost {n : ℕ} (hn : 1 ≤ n) :
    socialCost (scLowerBoundInstance n) (serialDictatorship (scLowerBoundInstance n).pref 1) =
      (2 : ℝ) ^ n := by
  rw [socialCost_eq_sum]
  have hsum : ∀ i : Fin n,
      (scLowerBoundInstance n).cost i (serialDictatorship (scLowerBoundInstance n).pref 1 i) =
        (2 : ℝ) ^ i.val + if i.val + 1 = n then 1 else 0 := by
    intro i
    rw [scLowerBoundInstance_sd_id hn i]
    split_ifs with h1 h2 h2
    · omega
    · simp only [MetricCostInstance.cost_eq_dist, scLowerBoundInstance, Real.dist_eq, add_zero]
      have hne0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne0, ↓reduceIte, pow_succ]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
      rw [show (2 : ℝ) ^ i.val - (2 : ℝ) ^ i.val * 2 = -((2 : ℝ) ^ i.val) by ring, abs_neg,
        abs_of_pos h2pos]
    · simp only [MetricCostInstance.cost_eq_dist, scLowerBoundInstance, Real.dist_eq, ↓reduceIte]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
      rw [show (2 : ℝ) ^ i.val - (-1) = (2 : ℝ) ^ i.val + 1 by ring, abs_of_pos (by linarith)]
    · omega
  simp_rw [hsum, Finset.sum_add_distrib]
  have hgeom : ∑ i : Fin n, (2 : ℝ) ^ i.val = (2 : ℝ) ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ) ^ j) n]
    have h := geom_sum_mul (2 : ℝ) n
    linarith
  have hind : ∑ i : Fin n, (if i.val + 1 = n then (1 : ℝ) else 0) = 1 := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [Finset.sum_eq_single last]
    · simp [last, show n - 1 + 1 = n by omega]
    · intro i _ hi
      have hne : i.val + 1 ≠ n := fun h ↦ hi (Fin.ext (by simp [last]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ last) h
  rw [hgeom, hind]
  ring

/-- Quantitative core of `thm:rsd_lower_bound_sc` (`main.tex:385-398`): on `scLowerBoundInstance n`
with `δ = 1 / (2 · n!)` and any `ε ∈ (0, 1)`, if Algorithm 1 outputs an `ε`-approximation with
probability at least `1 - δ`, then `k > 2ⁿ / (4 n)`. -/
theorem rsd_lower_bound_sc_quantitative {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hprob : 1 - (1 / (2 * (Nat.factorial n : ℝ))) ≤
      alg1Prob n k {ω | IsEpsApprox ε (rsdSC (scLowerBoundInstance n))
        (alg1SC (scLowerBoundInstance n) k ω)}) :
    (2 : ℝ) ^ n / (4 * (n : ℝ)) < k := by
  set I := scLowerBoundInstance n
  set δ := 1 / (2 * (Nat.factorial n : ℝ))
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hrsd_pos : 0 < rsdSC I := by
    rw [rsdSC_eq_avg]
    have hsingle : (2 : ℝ) ^ n ≤
        ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) := by
      have h := Finset.single_le_sum (f := fun σ ↦ socialCost I (serialDictatorship I.pref σ))
        (fun σ _ ↦ socialCost_nonneg I _) (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
      rwa [scLowerBoundInstance_sd_id_cost hn] at h
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact mul_pos (inv_pos.mpr hfac_pos) (h2pos.trans_le hsingle)
  have hrsd_le : rsdSC I ≤ 2 * (n : ℝ) := by
    calc rsdSC I ≤ (n : ℝ) * optSC I := rsdSC_le_mul_optSC I
      _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left (scLowerBoundInstance_optSC_le n hn)
          (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) := by ring
  by_contra hle
  push Not at hle
  have hcompl : {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} =
      {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|}ᶜ := by
    ext ω
    simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl] at hprob
  have hfail_le : alg1Prob n k {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|} ≤ δ := by linarith
  cases k with
  | zero =>
    have huniv : {ω : Fin 0 → Equiv.Perm (Fin n) | ε * rsdSC I ≤ |alg1SC I 0 ω - rsdSC I|} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, alg1SC_eq_avg, Nat.cast_zero, inv_zero,
        zero_mul, zero_sub, abs_neg, abs_of_pos hrsd_pos]
      nlinarith
    rw [huniv, alg1Prob_univ] at hfail_le
    linarith
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hkn : 4 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have := (le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mp hle
      linarith
    have hsub : {ω : Fin (k + 1) → Equiv.Perm (Fin n) | ω 0 = 1} ⊆
        {ω | ε * rsdSC I ≤ |alg1SC I (k + 1) ω - rsdSC I|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsum_ge : (2 : ℝ) ^ n ≤
          ∑ j : Fin (k + 1), socialCost I (serialDictatorship I.pref (ω j)) := by
        have h := Finset.single_le_sum
          (f := fun j : Fin (k + 1) ↦ socialCost I (serialDictatorship I.pref (ω j)))
          (fun j _ ↦ socialCost_nonneg I _) (Finset.mem_univ (0 : Fin (k + 1)))
        rw [hω, scLowerBoundInstance_sd_id_cost hn] at h
        exact h
      have halg_ge : 2 * rsdSC I ≤ alg1SC I (k + 1) ω := by
        rw [alg1SC_eq_avg, ← div_eq_inv_mul, le_div_iff₀ hk_pos]
        nlinarith
      exact (le_abs_self _).trans' (by nlinarith)
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    set μ := Measure.pi (fun _ : Fin (k + 1) ↦ μ₀)
    have hmono : alg1Prob n (k + 1) {ω | ω 0 = 1} ≤
        alg1Prob n (k + 1) {ω | ε * rsdSC I ≤ |alg1SC I (k + 1) ω - rsdSC I|} :=
      alg1Prob_mono hsub
    have hprob1 : alg1Prob n (k + 1) {ω | ω 0 = 1} = (Nat.factorial n : ℝ)⁻¹ := by
      rw [alg1Prob_eq_measurePi]
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ₀) 0
      have hpre : {ω : Fin (k + 1) → Equiv.Perm (Fin n) | ω 0 = 1} =
          (Function.eval (0 : Fin (k + 1))) ⁻¹' {1} := rfl
      rw [hpre, measureReal_def,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
        hmp.map_eq, ← measureReal_def, measureReal_uniformOfFintype]
      have hcard :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ ∈ ({1} : Set _)).card = 1 := by
        simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
          Finset.card_singleton]
      rw [hcard, Fintype.card_perm, Fintype.card_fin, Nat.cast_one, one_div]
    have hgt : δ < (Nat.factorial n : ℝ)⁻¹ := by
      dsimp only [δ]
      rw [one_div]
      exact inv_strictAnti₀ hfac_pos (by linarith)
    linarith

private lemma two_mul_factorial_le_exp_sq (n : ℕ) (hn : 2 ≤ n) :
    2 * (Nat.factorial n : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
  have hfac_le : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlog_le : Real.log (2 * (n : ℝ) ^ n) ≤ (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log (2 * (n : ℝ) ^ n) = Real.log 2 + (n : ℝ) * Real.log (n : ℝ) := by
      rw [Real.log_mul two_ne_zero (pow_pos hn_pos n).ne', Real.log_pow]
    rw [h1]
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc 2 * (Nat.factorial n : ℝ)
      ≤ 2 * (n : ℝ) ^ n := by linarith
    _ = Real.exp (Real.log (2 * (n : ℝ) ^ n)) := by
        have : (0 : ℝ) < 2 * (n : ℝ) ^ n := by positivity
        exact (Real.exp_log this).symm
    _ ≤ Real.exp ((n : ℝ) ^ 2) := Real.exp_le_exp.mpr hlog_le

private lemma exists_pow_two_gt_poly (C d : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ (C : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) ^ d * (4 * (n : ℝ)) < (2 : ℝ) ^ n := by
  have hexp_beats : ∀ (e : ℕ) (K : ℝ), ∃ N : ℕ, ∀ n ≥ N, K * (n : ℝ) ^ e < (2 : ℝ) ^ n := by
    intro e
    induction e with
    | zero =>
      intro K
      obtain ⟨N, hN⟩ := exists_nat_gt K
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [pow_zero, mul_one]
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    | succ e _ =>
      intro K
      set E := e + 2
      have hE_pos : 0 < E := Nat.succ_pos _
      set B : ℝ := max K 1 * (2 : ℝ) ^ E * (E.factorial : ℝ)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt B
      refine ⟨max (2 * E) (N₁ + 1), fun n hn ↦ ?_⟩
      have hn1 : 2 * E ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₁ + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hsum_choose : n.choose E ≤ 2 ^ n := by
        have hle := Finset.single_le_sum (f := fun j ↦ n.choose j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : E < n + 1))
        rwa [Nat.sum_range_choose] at hle
      have hdesc : (n - E) ^ E ≤ n.descFactorial E := by
        have h : ∀ m : ℕ, m ≤ E → (n - E) ^ m ≤ n.descFactorial m := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Nat.descFactorial_succ]
            have h1 : n - E ≤ n - m := by omega
            have h2 := ihm (by omega)
            calc (n - E) ^ m * (n - E) ≤ n.descFactorial m * (n - m) := Nat.mul_le_mul h2 h1
              _ = (n - m) * n.descFactorial m := mul_comm _ _
        exact h E le_rfl
      have hch_eq : n.descFactorial E = E.factorial * n.choose E := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      have h2n : n ≤ 2 * (n - E) := by omega
      have hnat_pow : n ^ E ≤ 2 ^ E * (E.factorial * 2 ^ n) := by
        calc n ^ E ≤ (2 * (n - E)) ^ E := Nat.pow_le_pow_left h2n E
          _ = 2 ^ E * (n - E) ^ E := Nat.mul_pow _ _ _
          _ ≤ 2 ^ E * n.descFactorial E := Nat.mul_le_mul_left _ hdesc
          _ = 2 ^ E * (E.factorial * n.choose E) := by rw [hch_eq]
          _ ≤ 2 ^ E * (E.factorial * 2 ^ n) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_choose)
      have hreal_pow : (n : ℝ) ^ E ≤ (2 : ℝ) ^ E * ((E.factorial : ℝ) * (2 : ℝ) ^ n) := by
        exact_mod_cast hnat_pow
      have hK_le : K ≤ max K 1 := le_max_left _ _
      have hB_lt : B < (n : ℝ) := hN₁.trans (by exact_mod_cast (show N₁ < n by omega))
      have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hfac_pos : (0 : ℝ) < (E.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos E)
      have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : (K * (n : ℝ) ^ (e + 1)) * ((2 : ℝ) ^ E * (E.factorial : ℝ)) <
          (2 : ℝ) ^ n * ((2 : ℝ) ^ E * (E.factorial : ℝ)) := by
        have hstep1 : K * (n : ℝ) ^ (e + 1) * ((2 : ℝ) ^ E * (E.factorial : ℝ)) ≤
            B * (n : ℝ) ^ (e + 1) := by
          dsimp only [B]
          have : 0 ≤ (n : ℝ) ^ (e + 1) * ((2 : ℝ) ^ E * (E.factorial : ℝ)) := by positivity
          nlinarith
        have hstep2 : B * (n : ℝ) ^ (e + 1) < (n : ℝ) ^ E := by
          have : (n : ℝ) ^ E = (n : ℝ) * (n : ℝ) ^ (e + 1) := by
            dsimp only [E]
            rw [pow_succ']
          rw [this]
          exact mul_lt_mul_of_pos_right hB_lt (by positivity)
        linarith
      exact lt_of_mul_lt_mul_right hmul (by positivity)
  obtain ⟨N, hN⟩ := hexp_beats (2 * d + 1) (4 * (C : ℝ) * (2 : ℝ) ^ d)
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  set n := max N 2
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  have h1 := hN n hnN
  have hbase : (n : ℝ) + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hpow : ((n : ℝ) + (n : ℝ) ^ 2) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ (2 * d) := by
    calc ((n : ℝ) + (n : ℝ) ^ 2) ^ d
        ≤ (2 * (n : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (2 : ℝ) ^ d * ((n : ℝ) ^ 2) ^ d := mul_pow _ _ _
      _ = (2 : ℝ) ^ d * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
  have hlhs : (C : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) ^ d * (4 * (n : ℝ)) ≤
      (4 * (C : ℝ) * (2 : ℝ) ^ d) * (n : ℝ) ^ (2 * d + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (C : ℝ) * (4 * (n : ℝ)))
    have hrhs : (C : ℝ) * (4 * (n : ℝ)) * ((2 : ℝ) ^ d * (n : ℝ) ^ (2 * d)) =
        (4 * (C : ℝ) * (2 : ℝ) ^ d) * (n : ℝ) ^ (2 * d + 1) := by
      rw [pow_succ]
      ring
    linarith
  linarith

/-- **Theorem (`thm:rsd_lower_bound_sc`, `main.tex:375-399`)**:
no sample size `k` bounded by a polynomial in `(n, ln(1 / δ))` suffices for Algorithm 1 to output
an `ε`-approximation to `RSD(I)` with probability at least `1 - δ` across all metric cost
instances with `n` agents/items and all `δ, ε ∈ (0, 1)`. -/
theorem rsd_lower_bound_sc (C d : ℕ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (δ ε : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      ∃ I : MetricCostInstance n ℝ, ∀ k : ℕ,
        1 - δ ≤ alg1Prob n k {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} →
        (C : ℝ) * ((n : ℝ) + Real.log (1 / δ)) ^ d < k := by
  obtain ⟨n, hn2, hbeat⟩ := exists_pow_two_gt_poly C d
  set δ := 1 / (2 * (Nat.factorial n : ℝ))
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    linarith
  refine ⟨n, by omega, δ, 3 / 4, hδ0, hδ1, by norm_num, by norm_num, scLowerBoundInstance n,
    fun k hprob ↦ ?_⟩
  have hk_gt := rsd_lower_bound_sc_quantitative (by omega : 1 ≤ n) (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) hprob
  have hlog_le : Real.log (1 / δ) ≤ (n : ℝ) ^ 2 := by
    have hinv : 1 / δ = 2 * (Nat.factorial n : ℝ) := by
      dsimp only [δ]
      field_simp [hfac_pos.ne']
    rw [hinv, Real.log_le_iff_le_exp (by positivity)]
    exact two_mul_factorial_le_exp_sq n hn2
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hpoly_le : (C : ℝ) * ((n : ℝ) + Real.log (1 / δ)) ^ d ≤
      (C : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) ^ d := by
    gcongr
  have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  have hlt_frac : (C : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) ^ d < (2 : ℝ) ^ n / (4 * (n : ℝ)) :=
    (lt_div_iff₀ h4n_pos).mpr hbeat
  linarith

/-! ### Section 5.3: Upper Bound for Algorithm 2 (`lem:sc_rsd_single_instance`,
`thm:sc_rsd_upper_bound`) -/

private lemma variance_socialCost_le {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (I : MetricCostInstance n X) :
    variance (fun σ ↦ socialCost I (serialDictatorship I.pref σ))
        (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure ≤
      (n : ℝ) ^ 3 * (optSC I) ^ 2 := by
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  have hmem : MemLp (fun σ ↦ socialCost I (serialDictatorship I.pref σ)) 2 μ₀ :=
    MemLp.of_discrete
  rw [variance_eq_sub hmem, integral_socialCost_uniformPerm]
  simp only [Pi.pow_apply]
  have hsq_eq : ∫ σ, (socialCost I (serialDictatorship I.pref σ)) ^ 2 ∂μ₀ =
      (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), (socialCost I (serialDictatorship I.pref σ)) ^ 2 := by
    rw [integral_uniformOfFintype, Fintype.card_perm, Fintype.card_fin]
  rw [hsq_eq]
  linarith [exp_sc_square_le I, sq_nonneg (rsdSC I)]

private lemma alg1SC_mean_and_var {n k : ℕ} (hk : 0 < k) {X : Type*} [MetricSpace X]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (I : MetricCostInstance n X) :
    let μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let μ := Measure.pi (fun _ : Fin k ↦ μ₀)
    (∫ ω, alg1SC I k ω ∂μ = rsdSC I) ∧
    (variance (alg1SC I k) μ ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (optSC I) ^ 2) := by
  intro μ₀ μ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ socialCost I (serialDictatorship I.pref σ)
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_mem : MemLp f 2 μ₀ := MemLp.of_discrete
  have hmean : ∫ ω, alg1SC I k ω ∂μ = rsdSC I := by
    have hcoord : ∀ j : Fin k, ∫ ω, f (ω j) ∂μ = rsdSC I := fun j ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
      change ∫ ω, f ((Function.eval j) ω) ∂μ = rsdSC I
      rw [← integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable,
        hmp.map_eq, integral_socialCost_uniformPerm]
    have hsum_int : ∀ s : Finset (Fin k),
        ∫ ω, (∑ j ∈ s, f (ω j)) ∂μ = ∑ j ∈ s, ∫ ω, f (ω j) ∂μ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
    simp_rw [alg1SC_eq_avg]
    rw [integral_const_mul]
    change (k : ℝ)⁻¹ * ∫ ω, (∑ j : Fin k, f (ω j)) ∂μ = rsdSC I
    rw [hsum_int Finset.univ]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hk_pos.ne']
  have hvar : variance (alg1SC I k) μ ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (optSC I) ^ 2 := by
    have hfun : alg1SC I k = (k : ℝ)⁻¹ • (∑ j : Fin k, fun ω : Fin k → Equiv.Perm (Fin n) ↦
        f (ω j)) := by
      ext ω
      simp [alg1SC_eq_avg, f]
    rw [hfun, variance_smul, variance_sum_pi (fun _ : Fin k ↦ hf_mem)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvf := variance_socialCost_le I
    have halg : ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * variance f μ₀) = (k : ℝ)⁻¹ * variance f μ₀ := by
      field_simp [hk_pos.ne']
    rw [halg, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hvf (inv_nonneg.mpr hk_pos.le)
  exact ⟨hmean, hvar⟩

/-- **Lemma (`lem:sc_rsd_single_instance`, over-approximation tail, `main.tex:505-520`)**:
for `n ≥ 1`, `ε > 0`, `k ≥ 3 n³ / ε²`, and `0 < rsdSC I`, the probability that Algorithm 1
fails to return an over-`ε`-approximation (`Q < (1 + ε) · RSD(I)`) is at most `1 / 4`. -/
theorem sc_rsd_single_instance_over {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hk : 3 * (n : ℝ) ^ 3 / ε ^ 2 ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (hpos : 0 < rsdSC I) :
    alg1Prob n k {ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg1SC I k ω)} ≤ 1 / 4 := by
  have hk_nat : 0 < k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_k : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
    exact Nat.cast_pos.mp hpos_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_nat
  refine alg1Prob_with_pi (P := (· ≤ 1 / 4)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  obtain ⟨hmean, hvar⟩ := alg1SC_mean_and_var hk_nat I
  have hmem : MemLp (alg1SC I k) 2 μ := MemLp.of_discrete
  have ha : 0 < ε * rsdSC I := mul_pos hε0 hpos
  have hset : {ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg1SC I k ω)} =
      {ω | ε * rsdSC I ≤ alg1SC I k ω - μ[alg1SC I k]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isOverEpsApprox_iff, not_lt]
    have hm : μ[alg1SC I k] = rsdSC I := hmean
    rw [hm]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hcc := chebyshev_cantelli_sq hmem ha
  have hvar_le_a : variance (alg1SC I k) μ ≤ (ε * rsdSC I) ^ 2 / 3 := by
    have hopt_le : (optSC I) ^ 2 ≤ (rsdSC I) ^ 2 :=
      pow_le_pow_left₀ (optSC_nonneg I) (optSC_le_rsdSC I) 2
    have hkn3 : 3 * (n : ℝ) ^ 3 ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hk
    calc variance (alg1SC I k) μ
        ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (optSC I) ^ 2 := hvar
      _ ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (rsdSC I) ^ 2 :=
          mul_le_mul_of_nonneg_left hopt_le (by positivity)
      _ ≤ (ε * rsdSC I) ^ 2 / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos three_pos]
          nlinarith [sq_nonneg (rsdSC I)]
  have hmono : variance (alg1SC I k) μ / (variance (alg1SC I k) μ + (ε * rsdSC I) ^ 2) ≤
      ((ε * rsdSC I) ^ 2 / 3) / ((ε * rsdSC I) ^ 2 / 3 + (ε * rsdSC I) ^ 2) := by
    have hv_nn : 0 ≤ variance (alg1SC I k) μ := variance_nonneg _ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hquarter :
      ((ε * rsdSC I) ^ 2 / 3) / ((ε * rsdSC I) ^ 2 / 3 + (ε * rsdSC I) ^ 2) = 1 / 4 := by
    have ha2 : (ε * rsdSC I) ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    field_simp [ha2]
    ring
  exact hcc.trans (hmono.trans_eq hquarter)

/-- **Lemma (`lem:sc_rsd_single_instance`, under-approximation tail, `main.tex:505-520`)**:
for `n ≥ 1`, `ε > 0`, `k ≥ 3 n³ / ε²`, and `0 < rsdSC I`, the probability that Algorithm 1
fails to return an under-`ε`-approximation (`(1 - ε) · RSD(I) < Q`) is at most `1 / 4`. -/
theorem sc_rsd_single_instance_under {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hk : 3 * (n : ℝ) ^ 3 / ε ^ 2 ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (hpos : 0 < rsdSC I) :
    alg1Prob n k {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg1SC I k ω)} ≤ 1 / 4 := by
  have hk_nat : 0 < k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_k : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
    exact Nat.cast_pos.mp hpos_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_nat
  refine alg1Prob_with_pi (P := (· ≤ 1 / 4)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  obtain ⟨hmean, hvar⟩ := alg1SC_mean_and_var hk_nat I
  have hmem_neg : MemLp (-alg1SC I k) 2 μ := MemLp.of_discrete
  have hmean_neg : μ[-alg1SC I k] = -rsdSC I := by
    change ∫ ω, -(alg1SC I k ω) ∂μ = -rsdSC I
    rw [integral_neg, hmean]
  have hvar_neg : variance (-alg1SC I k) μ = variance (alg1SC I k) μ := variance_neg
  have ha : 0 < ε * rsdSC I := mul_pos hε0 hpos
  have hset : {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg1SC I k ω)} =
      {ω | ε * rsdSC I ≤ (-alg1SC I k) ω - μ[-alg1SC I k]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isUnderEpsApprox_iff, not_lt]
    rw [hmean_neg]
    simp only [Pi.neg_apply]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hcc := chebyshev_cantelli_sq hmem_neg ha
  rw [hvar_neg] at hcc
  have hvar_le_a : variance (alg1SC I k) μ ≤ (ε * rsdSC I) ^ 2 / 3 := by
    have hopt_le : (optSC I) ^ 2 ≤ (rsdSC I) ^ 2 :=
      pow_le_pow_left₀ (optSC_nonneg I) (optSC_le_rsdSC I) 2
    have hkn3 : 3 * (n : ℝ) ^ 3 ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hk
    calc variance (alg1SC I k) μ
        ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (optSC I) ^ 2 := hvar
      _ ≤ ((n : ℝ) ^ 3 / (k : ℝ)) * (rsdSC I) ^ 2 :=
          mul_le_mul_of_nonneg_left hopt_le (by positivity)
      _ ≤ (ε * rsdSC I) ^ 2 / 3 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos three_pos]
          nlinarith [sq_nonneg (rsdSC I)]
  have hmono : variance (alg1SC I k) μ / (variance (alg1SC I k) μ + (ε * rsdSC I) ^ 2) ≤
      ((ε * rsdSC I) ^ 2 / 3) / ((ε * rsdSC I) ^ 2 / 3 + (ε * rsdSC I) ^ 2) := by
    have hv_nn : 0 ≤ variance (alg1SC I k) μ := variance_nonneg _ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hquarter :
      ((ε * rsdSC I) ^ 2 / 3) / ((ε * rsdSC I) ^ 2 / 3 + (ε * rsdSC I) ^ 2) = 1 / 4 := by
    have ha2 : (ε * rsdSC I) ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
    field_simp [ha2]
    ring
  exact hcc.trans (hmono.trans_eq hquarter)

/-- **Theorem (`thm:sc_rsd_upper_bound`, `main.tex:524-555`)**:
for `n ≥ 1`, `δ, ε ∈ (0, 1]`, `k ≥ 4 n³ / ε²`, `lam ≥ (4 / ln(4 / e)) ln(2 / δ)`, and any
metric cost instance with `0 < rsdSC I`, Algorithm 2 (median of `lam` independent executions of
Algorithm 1) outputs a strict `ε`-approximation to `RSD(I)` with probability at least `1 - δ`. -/
theorem sc_rsd_upper_bound {n k lam : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : 4 * (n : ℝ) ^ 3 / ε ^ 2 ≤ k)
    (hlam : (4 / Real.log (4 / Real.exp 1)) * Real.log (2 / δ) ≤ lam)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (hpos : 0 < rsdSC I) :
    1 - δ ≤ alg2Prob n k lam {ω | IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} := by
  have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog_4e : 0 < Real.log (4 / Real.exp 1) :=
    Real.log_pos (by rw [one_lt_div (Real.exp_pos 1)]; exact he4)
  have hlog_2δ : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlam_pos_r : (0 : ℝ) < (lam : ℝ) := lt_of_lt_of_le (by positivity) hlam
  have hlam_pos : 0 < lam := Nat.cast_pos.mp hlam_pos_r
  have : Nonempty (Fin lam) := ⟨⟨0, hlam_pos⟩⟩
  have hk3 : 3 * (n : ℝ) ^ 3 / ε ^ 2 ≤ k := by
    have hnn : 0 ≤ (n : ℝ) ^ 3 / ε ^ 2 := by positivity
    have h3 : 3 * (n : ℝ) ^ 3 / ε ^ 2 = 3 * ((n : ℝ) ^ 3 / ε ^ 2) := by ring
    have h4 : 4 * (n : ℝ) ^ 3 / ε ^ 2 = 4 * ((n : ℝ) ^ 3 / ε ^ 2) := by ring
    linarith
  have hover_single := sc_rsd_single_instance_over hn hε0 hk3 I hpos
  have hunder_single := sc_rsd_single_instance_under hn hε0 hk3 I hpos
  have hpow_le : (Real.exp 1 / (1 + 1 : ℝ) ^ (1 + 1 : ℝ)) ^ ((lam : ℝ) / 4) ≤ δ / 2 := by
    have hbase : Real.exp 1 / (1 + 1 : ℝ) ^ (1 + 1 : ℝ) = Real.exp 1 / 4 := by
      rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hbase, Real.rpow_def_of_pos (by positivity : 0 < Real.exp 1 / 4)]
    have hlog_inv : Real.log (Real.exp 1 / 4) = -Real.log (4 / Real.exp 1) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv]
    have hmul : Real.log (2 / δ) ≤ Real.log (4 / Real.exp 1) * ((lam : ℝ) / 4) := by
      have h1 : (4 * Real.log (2 / δ)) / Real.log (4 / Real.exp 1) ≤ (lam : ℝ) := by
        linarith [div_mul_eq_mul_div 4 (Real.log (4 / Real.exp 1)) (Real.log (2 / δ))]
      have h2 := (div_le_iff₀ hlog_4e).mp h1
      linarith
    calc Real.exp (-Real.log (4 / Real.exp 1) * ((lam : ℝ) / 4))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  set μ₁ := (uniformOfFintype (Fin k → Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin lam ↦ μ₁)
  have hcompl : {ω | IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} =
      {ω | ¬ IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)}ᶜ := by
    ext ω; simp
  rw [hcompl, alg2Prob_compl]
  suffices hbad : alg2Prob n k lam {ω | ¬ IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} ≤ δ by
    linarith
  rw [alg2Prob_eq_measurePi]
  -- Helper bounding each one-sided median failure probability by `δ / 2`
  have htail_bound : ∀ (P : (Fin k → Equiv.Perm (Fin n)) → Prop) [DecidablePred P]
      (E : Set (Fin lam → Fin k → Equiv.Perm (Fin n))),
      alg1Prob n k {σ | P σ} ≤ 1 / 4 →
      (∀ ω ∈ E, (lam : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin lam ↦ P (ω j)).card : ℝ)) →
      μ.real E ≤ δ / 2 := by
    intro P _ E hP_le hE_sub
    let g : (Fin k → Equiv.Perm (Fin n)) → ℝ := fun σ ↦ if P σ then 1 else 0
    let Z : Fin lam → (Fin lam → Fin k → Equiv.Perm (Fin n)) → ℝ := fun j ω ↦ g (ω j)
    have hg_meas : Measurable g := measurable_of_countable g
    have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hg_meas.comp (measurable_pi_apply j)
    have hZ_indep : iIndepFun Z μ :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin lam ↦ μ₁) (X := fun _ ↦ g)
        (fun _ ↦ hg_meas.aemeasurable)
    have hZ_bound : ∀ j, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ae_of_all μ fun ω ↦ by
      dsimp only [Z, g]; split_ifs <;> norm_num
    have hg_int : ∫ σ, g σ ∂μ₁ = alg1Prob n k {σ | P σ} := by
      rw [integral_uniformOfFintype]
      have hsum : ∑ σ : Fin k → Equiv.Perm (Fin n), g σ =
          ((Finset.univ.filter fun σ : Fin k → Equiv.Perm (Fin n) ↦ P σ).card : ℝ) := by
        simp [g]
      rw [hsum, ← div_eq_inv_mul, alg1Prob_eq_measureReal_uniform, measureReal_uniformOfFintype]
      congr 2
    have hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ = alg1Prob n k {σ | P σ} := fun j ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin lam ↦ μ₁) j
      change ∫ ω, g ((Function.eval j) ω) ∂μ = alg1Prob n k {σ | P σ}
      rw [← integral_map (measurable_pi_apply j).aemeasurable hg_meas.aestronglyMeasurable,
        hmp.map_eq, hg_int]
    have hsum_mean : ∑ j : Fin lam, ∫ ω, Z j ω ∂μ ≤ (lam : ℝ) / 4 := by
      simp_rw [hZ_mean]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    have hsub : E ⊆ {ω | (1 + 1 : ℝ) * ((lam : ℝ) / 4) ≤ ∑ j : Fin lam, Z j ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ j : Fin lam, Z j ω =
          ((Finset.univ.filter fun j : Fin lam ↦ P (ω j)).card : ℝ) := by
        simp [Z, g]
      rw [hsum_eq]
      linarith [hE_sub ω hω]
    exact (measureReal_mono hsub).trans
      ((chernoff_upper_bound_le hZ_indep hZ_meas hZ_bound hsum_mean zero_lt_one).trans hpow_le)
  have hunion : {ω | ¬ IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} ⊆
      {ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} ∪
      {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, isEpsApprox_iff_over_and_under, not_and_or] at hω ⊢
    exact hω
  classical
  have h1 := htail_bound (fun σ ↦ ¬ IsOverEpsApprox ε (rsdSC I) (alg1SC I k σ))
    {ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} hover_single fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, isOverEpsApprox_iff, not_lt] at hω ⊢
      simpa only [Fintype.card_fin] using
        median_ge_card_ge (fun j : Fin lam ↦ alg1SC I k (ω j)) hω
  have h2 := htail_bound (fun σ ↦ ¬ IsUnderEpsApprox ε (rsdSC I) (alg1SC I k σ))
    {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} hunder_single fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, isUnderEpsApprox_iff, not_lt] at hω ⊢
      simpa only [Fintype.card_fin] using
        median_le_card_ge (fun j : Fin lam ↦ alg1SC I k (ω j)) hω
  calc μ.real {ω | ¬ IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)}
      ≤ μ.real ({ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} ∪
          {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg2SC I k lam ω)}) := measureReal_mono hunion
    _ ≤ μ.real {ω | ¬ IsOverEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} +
          μ.real {ω | ¬ IsUnderEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} :=
        measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- Non-strict counterpart of `thm:sc_rsd_upper_bound` (`|Q - RSD(I)| ≤ ε · RSD(I)`), holding for
every `MetricCostInstance n X` including zero-cost instances. -/
theorem sc_rsd_upper_bound_weak {n k lam : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : 4 * (n : ℝ) ^ 3 / ε ^ 2 ≤ k)
    (hlam : (4 / Real.log (4 / Real.exp 1)) * Real.log (2 / δ) ≤ lam)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) :
    1 - δ ≤ alg2Prob n k lam {ω | IsWeakEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} := by
  rcases (rsdSC_nonneg I).eq_or_lt with hzero | hpos
  · have hsc0 : ∀ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
      have hsum0 : ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
        rw [rsdSC_eq_avg] at hzero
        have hfac : (Nat.factorial n : ℝ)⁻¹ ≠ 0 :=
          inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        exact (mul_eq_zero.mp hzero.symm).resolve_left hfac
      intro σ
      exact (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ socialCost_nonneg I _).mp hsum0 σ
        (Finset.mem_univ σ)
    have halg1_0 : ∀ ω, alg1SC I k ω = 0 := fun ω ↦ by simp [alg1SC_eq_avg, hsc0]
    have hlam_pos : 0 < lam := by
      have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hlog_4e : 0 < Real.log (4 / Real.exp 1) :=
        Real.log_pos (by rw [one_lt_div (Real.exp_pos 1)]; exact he4)
      have hlog_2δ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
      exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlam)
    have : Nonempty (Fin lam) := ⟨⟨0, hlam_pos⟩⟩
    have halg2_0 : ∀ ω, alg2SC I k lam ω = 0 := fun ω ↦ by
      rw [alg2SC_eq_median]
      simp_rw [halg1_0]
      exact le_antisymm
        (Cslib.median_le (by simp; omega))
        (Cslib.le_median (by simp; omega))
    have huniv : {ω | IsWeakEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} = Set.univ := by
      ext ω
      simp [isWeakEpsApprox_iff, halg2_0, ← hzero]
    rw [huniv, alg2Prob_univ]
    linarith
  · have hsub : {ω | IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} ⊆
        {ω | IsWeakEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} :=
      fun _ h ↦ le_of_lt (show |alg2SC I k lam _ - rsdSC I| < ε * rsdSC I from h)
    exact (sc_rsd_upper_bound hn hδ0 hδ1 hε0 hk hlam I hpos).trans (alg2Prob_mono hsub)

/-- Counterexample showing that when all agents and items coincide in the metric space
(`rsdSC I = 0`), the strict `<` in `IsEpsApprox` fails with probability `1` even under all
hypotheses of `thm:sc_rsd_upper_bound` (`main.tex:524-527`). -/
theorem sc_rsd_upper_bound_counterexample_zero :
    ∃ (I : MetricCostInstance 1 ℝ) (k lam : ℕ) (δ ε : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      4 * (1 : ℝ) ^ 3 / ε ^ 2 ≤ k ∧
      (4 / Real.log (4 / Real.exp 1)) * Real.log (2 / δ) ≤ lam ∧
      alg2Prob 1 k lam {ω | IsEpsApprox ε (rsdSC I) (alg2SC I k lam ω)} < 1 - δ := by
  let I₀ : MetricCostInstance 1 ℝ := {
    agentPos := fun _ ↦ 0
    itemPos := fun _ ↦ 0
    pref := fun _ ↦ Equiv.refl (Fin 1)
    consistent := fun _ _ _ _ ↦ le_rfl
  }
  refine ⟨I₀, 16, 20, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4e_gt : 4 / 2.7182818286 < 4 / Real.exp 1 :=
      div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_lt
    have hlog_lb : 0.35 < Real.log (4 / Real.exp 1) := by
      have h1 : Real.exp (0.35 : ℝ) < 4 / 2.7182818286 := by
        have hhx : (0.825 : ℝ) ≤ Real.exp (-0.175 : ℝ) := by
          linarith [Real.add_one_le_exp (-0.175 : ℝ)]
        have hhalf : Real.exp (0.175 : ℝ) ≤ (0.825 : ℝ)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.825)]
          calc Real.exp (0.175 : ℝ) * 0.825
              ≤ Real.exp (0.175 : ℝ) * Real.exp (-0.175 : ℝ) :=
                mul_le_mul_of_nonneg_left hhx (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have hfull : Real.exp (0.35 : ℝ) = (Real.exp (0.175 : ℝ)) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        rw [hfull]
        have hsq2 : (Real.exp (0.175 : ℝ)) ^ 2 ≤ ((0.825 : ℝ)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
        norm_num at hsq2 ⊢
        linarith
      rw [← Real.log_exp (0.35 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) (h1.trans h4e_gt)
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      rw [show (2 / (1 / 2 : ℝ)) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [hlog4, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith [Real.log_two_lt_d9]
  · have hrsd0 : rsdSC I₀ = 0 := by
      simp [rsdSC_eq_avg, socialCost_eq_sum, MetricCostInstance.cost_eq_dist, I₀]
    have hempty : {ω | IsEpsApprox (1 / 2) (rsdSC I₀) (alg2SC I₀ 16 20 ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, isEpsApprox_iff, hrsd0, mul_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact abs_nonneg _
    rw [hempty, alg2Prob_empty]
    norm_num

/-! ### Appendix B: Bernstein and Chebyshev Bounds for Algorithm 1 -/

/-- **Theorem (`thm:sc_rsd_upper_bound_Bernstein`, `main.tex:599-632`)**:
for `n ≥ 1`, `δ, ε ∈ (0, 1]`, `k ≥ 4 max{n³ / ε², 2ⁿ / (3 ε)} ln(2 / δ)`, and `0 < rsdSC I`,
Algorithm 1 outputs a strict `ε`-approximation to `RSD(I)` with probability at least `1 - δ`. -/
theorem sc_rsd_upper_bound_Bernstein {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : 4 * max ((n : ℝ) ^ 3 / ε ^ 2) ((2 : ℝ) ^ n / (3 * ε)) * Real.log (2 / δ) ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (hpos : 0 < rsdSC I) :
    1 - δ ≤ alg1Prob n k {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax_pos : 0 < max ((n : ℝ) ^ 3 / ε ^ 2) ((2 : ℝ) ^ n / (3 * ε)) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hcompl : {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} =
      {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|}ᶜ := by
    ext ω; simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl]
  suffices hbad : alg1Prob n k {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|} ≤ δ by linarith
  refine alg1Prob_with_pi (P := (· ≤ δ)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ socialCost I (serialDictatorship I.pref σ) - rsdSC I
  let Z : Fin k → (Fin k → Equiv.Perm (Fin n)) → ℝ := fun j ω ↦ f (ω j)
  have hf_meas : Measurable f := measurable_of_countable f
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have hZ_indep : iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ μ₀) (X := fun _ ↦ f)
      (fun _ ↦ hf_meas.aemeasurable)
  set α := (2 : ℝ) ^ n * optSC I
  have hα_nn : 0 ≤ α := mul_nonneg (by positivity) (optSC_nonneg I)
  have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hZ_bound : ∀ j, ∀ᵐ ω ∂μ, |Z j ω| ≤ α := fun j ↦ ae_of_all μ fun ω ↦ by
    have h0 : 0 ≤ socialCost I (serialDictatorship I.pref (ω j)) := socialCost_nonneg I _
    have h1 : socialCost I (serialDictatorship I.pref (ω j)) ≤ α :=
      socialCost_sd_le_two_pow_mul_optSC I _
    have hr0 : 0 ≤ rsdSC I := rsdSC_nonneg I
    have hr1 : rsdSC I ≤ α := (rsdSC_le_mul_optSC I).trans
      (mul_le_mul_of_nonneg_right hn_le_2n (optSC_nonneg I))
    rw [abs_le]
    constructor <;> dsimp only [Z, f] <;> linarith
  have hf_mean : ∫ σ, f σ ∂μ₀ = 0 := by
    dsimp only [f]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_socialCost_uniformPerm,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    change ∫ ω, f ((Function.eval j) ω) ∂μ = 0
    rw [← integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable,
      hmp.map_eq, hf_mean]
  have hf_var : variance f μ₀ ≤ (n : ℝ) ^ 3 * (optSC I) ^ 2 := by
    have hsub_eq : variance f μ₀ =
        variance (fun σ ↦ socialCost I (serialDictatorship I.pref σ)) μ₀ := by
      dsimp only [f]
      exact variance_sub_const (measurable_of_countable _).aestronglyMeasurable (rsdSC I)
    rw [hsub_eq]
    exact variance_socialCost_le I
  have hZ_var : ∀ j, variance (Z j) μ = variance f μ₀ := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    exact hmp.variance_fun_comp hf_meas.aemeasurable
  have hset : {ω : Fin k → Equiv.Perm (Fin n) | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|} =
      {ω | ε * (k : ℝ) * rsdSC I ≤ |∑ j : Fin k, Z j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, alg1SC_eq_avg, Z, f]
    have hsum : ∑ j : Fin k, (socialCost I (serialDictatorship I.pref (ω j)) - rsdSC I) =
        (∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))) - (k : ℝ) * rsdSC I := by
      simp [Finset.sum_sub_distrib]
    rw [hsum]
    have hmul_eq : (k : ℝ) * ((k : ℝ)⁻¹ *
          (∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))) - rsdSC I) =
        (∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))) - (k : ℝ) * rsdSC I := by
      field_simp [hk_pos.ne']
    have habs : |(∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))) -
          (k : ℝ) * rsdSC I| =
        (k : ℝ) * |(k : ℝ)⁻¹ *
          (∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))) - rsdSC I| := by
      rw [← hmul_eq, abs_mul, abs_of_pos hk_pos]
    rw [habs]
    constructor <;> intro h <;> nlinarith
  rw [hset]
  have hbern := bernstein_inequality hZ_indep hZ_meas hZ_bound hZ_mean hα_nn (by positivity)
    (t := ε * (k : ℝ) * rsdSC I)
  have hV_le : ∑ j : Fin k, variance (Z j) μ ≤ (k : ℝ) * (n : ℝ) ^ 3 * (optSC I) ^ 2 := by
    simp only [hZ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hopt_le : optSC I ≤ rsdSC I := optSC_le_rsdSC I
  have hopt_sq_le : (optSC I) ^ 2 ≤ (rsdSC I) ^ 2 :=
    pow_le_pow_left₀ (optSC_nonneg I) hopt_le 2
  have hden_le : 6 * (∑ j : Fin k, variance (Z j) μ) + 2 * α * (ε * (k : ℝ) * rsdSC I) ≤
      (k : ℝ) * (rsdSC I) ^ 2 * (6 * (n : ℝ) ^ 3 + 2 * ε * (2 : ℝ) ^ n) := by
    have h2 : 2 * α * (ε * (k : ℝ) * rsdSC I) ≤
        2 * ((2 : ℝ) ^ n * rsdSC I) * (ε * (k : ℝ) * rsdSC I) := by
      dsimp only [α]
      gcongr
    have h1 : 6 * (∑ j : Fin k, variance (Z j) μ) ≤ 6 * (k : ℝ) * (n : ℝ) ^ 3 * (rsdSC I) ^ 2 := by
      calc 6 * (∑ j : Fin k, variance (Z j) μ)
          ≤ 6 * ((k : ℝ) * (n : ℝ) ^ 3 * (optSC I) ^ 2) := by linarith
        _ ≤ 6 * ((k : ℝ) * (n : ℝ) ^ 3 * (rsdSC I) ^ 2) := by gcongr
        _ = 6 * (k : ℝ) * (n : ℝ) ^ 3 * (rsdSC I) ^ 2 := by ring
    linarith
  have hden_pos : 0 < 6 * (∑ j : Fin k, variance (Z j) μ) + 2 * α * (ε * (k : ℝ) * rsdSC I) := by
    have hV_nn : 0 ≤ ∑ j : Fin k, variance (Z j) μ :=
      Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
    rcases (optSC_nonneg I).eq_or_lt with hopt0 | hopt_pos
    · exfalso
      have hsc0 : rsdSC I ≤ 0 := by
        have h := rsdSC_le_mul_optSC I
        rw [← hopt0, mul_zero] at h
        exact h
      linarith
    · have : 0 < α := mul_pos (by positivity) hopt_pos
      positivity
  have hexp_le : Real.log (2 / δ) ≤
      3 * (ε * (k : ℝ) * rsdSC I) ^ 2 /
        (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * α * (ε * (k : ℝ) * rsdSC I)) := by
    have h1 : 4 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (2 / δ) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hlog.le).trans hk
    have h2 : 4 * ((2 : ℝ) ^ n / (3 * ε)) * Real.log (2 / δ) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hlog.le).trans hk
    have h1' : 6 * (n : ℝ) ^ 3 * Real.log (2 / δ) ≤ (3 / 2 : ℝ) * ε ^ 2 * (k : ℝ) := by
      have h1a : 4 * (n : ℝ) ^ 3 * Real.log (2 / δ) / ε ^ 2 ≤ (k : ℝ) := by
        linarith [show 4 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (2 / δ) =
          4 * (n : ℝ) ^ 3 * Real.log (2 / δ) / ε ^ 2 by ring]
      have ha : 4 * (n : ℝ) ^ 3 * Real.log (2 / δ) ≤ (k : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε0)).mp h1a
      linarith
    have h2' : 2 * ε * (2 : ℝ) ^ n * Real.log (2 / δ) ≤ (3 / 2 : ℝ) * ε ^ 2 * (k : ℝ) := by
      have h2a : 4 * (2 : ℝ) ^ n * Real.log (2 / δ) / (3 * ε) ≤ (k : ℝ) := by
        linarith [show 4 * ((2 : ℝ) ^ n / (3 * ε)) * Real.log (2 / δ) =
          4 * (2 : ℝ) ^ n * Real.log (2 / δ) / (3 * ε) by ring]
      have hb : 4 * (2 : ℝ) ^ n * Real.log (2 / δ) ≤ (k : ℝ) * (3 * ε) :=
        (div_le_iff₀ (by positivity : 0 < 3 * ε)).mp h2a
      nlinarith
    have hsum' : (6 * (n : ℝ) ^ 3 + 2 * ε * (2 : ℝ) ^ n) * Real.log (2 / δ) ≤
        3 * ε ^ 2 * (k : ℝ) := by linarith
    rw [le_div_iff₀ hden_pos]
    calc Real.log (2 / δ) *
          (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * α * (ε * (k : ℝ) * rsdSC I))
        ≤ Real.log (2 / δ) *
          ((k : ℝ) * (rsdSC I) ^ 2 * (6 * (n : ℝ) ^ 3 + 2 * ε * (2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_left hden_le hlog.le
      _ = (k : ℝ) * (rsdSC I) ^ 2 *
          ((6 * (n : ℝ) ^ 3 + 2 * ε * (2 : ℝ) ^ n) * Real.log (2 / δ)) := by ring
      _ ≤ (k : ℝ) * (rsdSC I) ^ 2 * (3 * ε ^ 2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ = 3 * (ε * (k : ℝ) * rsdSC I) ^ 2 := by ring
  calc μ.real {ω | ε * (k : ℝ) * rsdSC I ≤ |∑ j : Fin k, Z j ω|}
      ≤ 2 * Real.exp (-(3 * (ε * (k : ℝ) * rsdSC I) ^ 2 /
          (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * α * (ε * (k : ℝ) * rsdSC I)))) := hbern
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
        field_simp

/-- Non-strict counterpart of `thm:sc_rsd_upper_bound_Bernstein`, valid for all metric cost
instances including zero-cost instances. -/
theorem sc_rsd_upper_bound_Bernstein_weak {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : 4 * max ((n : ℝ) ^ 3 / ε ^ 2) ((2 : ℝ) ^ n / (3 * ε)) * Real.log (2 / δ) ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) :
    1 - δ ≤ alg1Prob n k {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} := by
  rcases (rsdSC_nonneg I).eq_or_lt with hzero | hpos
  · have hsc0 : ∀ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
      have hsum0 : ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
        rw [rsdSC_eq_avg] at hzero
        exact (mul_eq_zero.mp hzero.symm).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      intro σ
      exact (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ socialCost_nonneg I _).mp hsum0 σ
        (Finset.mem_univ σ)
    have huniv : {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} = Set.univ := by
      ext ω
      simp [isWeakEpsApprox_iff, alg1SC_eq_avg, hsc0, ← hzero]
    rw [huniv, alg1Prob_univ]
    linarith
  · have hsub : {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} ⊆
        {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} :=
      fun _ h ↦ le_of_lt (show |alg1SC I k _ - rsdSC I| < ε * rsdSC I from h)
    exact (sc_rsd_upper_bound_Bernstein hn hδ0 hδ1 hε0 hk I hpos).trans (alg1Prob_mono hsub)

/-- **Theorem (`thm:sc_rsd_upper_bound_Chebyshev`, `main.tex:644-655`)**:
for `n ≥ 1`, `δ, ε ∈ (0, 1]`, `k ≥ n³ / (ε² δ)`, and `0 < rsdSC I`, Algorithm 1 outputs a strict
`ε`-approximation to `RSD(I)` with probability at least `1 - δ` (proved via Chebyshev's
inequality). -/
theorem sc_rsd_upper_bound_Chebyshev {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk : (n : ℝ) ^ 3 / (ε ^ 2 * δ) ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) (hpos : 0 < rsdSC I) :
    1 - δ ≤ alg1Prob n k {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_nat : 0 < k := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_nat
  have hcompl : {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} =
      {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|}ᶜ := by
    ext ω; simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl]
  suffices hbad : alg1Prob n k {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|} ≤ δ by linarith
  refine alg1Prob_with_pi (P := (· ≤ δ)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  obtain ⟨hmean, hvar⟩ := alg1SC_mean_and_var hk_nat I
  have hmem : MemLp (alg1SC I k) 2 μ := MemLp.of_discrete
  have ht : 0 < ε * rsdSC I := mul_pos hε0 hpos
  have hcheb := chebyshev_inequality hmem ht
  rw [hmean] at hcheb
  have hopt_sq : (optSC I) ^ 2 ≤ (rsdSC I) ^ 2 :=
    pow_le_pow_left₀ (optSC_nonneg I) (optSC_le_rsdSC I) 2
  have hkn : (n : ℝ) ^ 3 ≤ (k : ℝ) * (ε ^ 2 * δ) := (div_le_iff₀ (by positivity)).mp hk
  calc μ.real {ω | ε * rsdSC I ≤ |alg1SC I k ω - rsdSC I|}
      ≤ variance (alg1SC I k) μ / (ε * rsdSC I) ^ 2 := hcheb
    _ ≤ (((n : ℝ) ^ 3 / (k : ℝ)) * (optSC I) ^ 2) / (ε * rsdSC I) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ ≤ (((n : ℝ) ^ 3 / (k : ℝ)) * (rsdSC I) ^ 2) / (ε * rsdSC I) ^ 2 := by
        gcongr
    _ ≤ δ := by
        rw [div_le_iff₀ (sq_pos_of_pos ht), div_mul_eq_mul_div, div_le_iff₀ hk_pos]
        nlinarith [sq_nonneg (rsdSC I)]

/-- Non-strict counterpart of `thm:sc_rsd_upper_bound_Chebyshev`, valid for all metric cost
instances. -/
theorem sc_rsd_upper_bound_Chebyshev_weak {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk : (n : ℝ) ^ 3 / (ε ^ 2 * δ) ≤ k)
    {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) :
    1 - δ ≤ alg1Prob n k {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} := by
  rcases (rsdSC_nonneg I).eq_or_lt with hzero | hpos
  · have hsc0 : ∀ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
      have hsum0 : ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) = 0 := by
        rw [rsdSC_eq_avg] at hzero
        exact (mul_eq_zero.mp hzero.symm).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      intro σ
      exact (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ socialCost_nonneg I _).mp hsum0 σ
        (Finset.mem_univ σ)
    have huniv : {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} = Set.univ := by
      ext ω
      simp [isWeakEpsApprox_iff, alg1SC_eq_avg, hsc0, ← hzero]
    rw [huniv, alg1Prob_univ]
    linarith
  · have hsub : {ω | IsEpsApprox ε (rsdSC I) (alg1SC I k ω)} ⊆
        {ω | IsWeakEpsApprox ε (rsdSC I) (alg1SC I k ω)} :=
      fun _ h ↦ le_of_lt (show |alg1SC I k _ - rsdSC I| < ε * rsdSC I from h)
    exact (sc_rsd_upper_bound_Chebyshev hn hδ0 hε0 hk I hpos).trans (alg1Prob_mono hsub)

/-- Non-vacuity witness for the metric-cost theorems on the concrete 3-agent instance
`scLowerBoundInstance 3`, verifying `0 < optSC I ≤ rsdSC I` and `socialCost (sd 1) = 8`. -/
theorem sc_rsd_nonvacuity_witness :
    ∃ I : MetricCostInstance 3 ℝ,
      0 < rsdSC I ∧ optSC I ≤ 2 ∧
      socialCost I (serialDictatorship I.pref 1) = 8 := by
  refine ⟨scLowerBoundInstance 3, ?_, scLowerBoundInstance_optSC_le 3 (by omega), ?_⟩
  · rw [rsdSC_eq_avg]
    have hfac_pos : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by norm_num
    have hsingle : (8 : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin 3),
          socialCost (scLowerBoundInstance 3)
            (serialDictatorship (scLowerBoundInstance 3).pref σ) := by
      have h := Finset.single_le_sum
        (f := fun σ ↦ socialCost (scLowerBoundInstance 3)
          (serialDictatorship (scLowerBoundInstance 3).pref σ))
        (fun σ _ ↦ socialCost_nonneg _ _) (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
      have hc := scLowerBoundInstance_sd_id_cost (n := 3) (by omega)
      norm_num at hc
      linarith
    exact mul_pos (inv_pos.mpr hfac_pos) (by linarith)
  · have hc := scLowerBoundInstance_sd_id_cost (n := 3) (by omega)
    norm_num at hc
    exact hc

end Papers.arxiv_2405_14316
