module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Huang, Zhihao Gavin Tang, David Wajc,
   "Online Matching: A Brief Survey", arXiv:2407.05381, https://arxiv.org/abs/2407.05381.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05381.Balance
public import Papers.arxiv_2407_05381.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Matching Impossibility Result for Fractional Online Bipartite Matching

Formalizes Section A.2 ("Matching Impossibility Result", `main.tex:604-625`) of Zhiyi Huang,
Zhihao Gavin Tang, and David Wajc, *Online Matching: A Brief Survey* (`arXiv:2407.05381`),
together with non-degenerate joint-hypothesis witnesses for Sections A.1 and A.2.

## Main definitions

* `Papers.arxiv_2407_05381.adversaryInstance`: adaptive upper-triangular `n × n` unweighted
  bipartite instance constructed against any causal fractional online algorithm `alg`, deleting at
  each round `t` a surviving neighbor minimizing cumulative fractional degree (`main.tex:614-617`).
* `Papers.arxiv_2407_05381.adversaryElimOrder`: the vertex elimination permutation `Fin n → Fin n`
  under which `adversaryInstance` has an upper-triangular biadjacency matrix and a perfect matching.

## Main results

* `Papers.arxiv_2407_05381.adversaryInstance_upper_triangular`,
  `adversaryInstance_hasPerfectMatching`, `adversaryInstance_optMatching`,
  `adversaryInstance_optFractional`: structural properties of the adversarial instance
  (`main.tex:614`).
* `Papers.arxiv_2407_05381.adversary_harmonic_budget_le`: exact average-load invariant
  `∑ t, a_t / (n - t) ≤ 1` for arbitrary (not necessarily greedy) causal fractional algorithms
  (`main.tex:618`).
* `Papers.arxiv_2407_05381.fractional_online_adversarial_value_le`,
  `fractional_online_adversarial_ratio_le`, `fractional_online_competitive_ratio_le_o1`,
  `fractional_online_competitive_ratio_le`: **Theorem A.4** (`\label{thm:adversarial_lb}`,
  `main.tex:610-624`).
* `Papers.arxiv_2407_05381.nonvacuity_balance_weighted`,
  `nonvacuity_impossibility_witness`: unconditional non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2407_05381

open Finset

/-! ### Elementary harmonic telescoping and fractional knapsack bound -/

/-- Elementary harmonic-tail lower bound (`main.tex:620`): for `1 ≤ m ≤ n`,
`log ((n + 1) / m) ≤ ∑ i ∈ Icc m n, 1 / i`. -/
theorem harmonic_tail_ge_log {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log ((n + 1 : ℝ) / m) ≤ ∑ i ∈ Finset.Icc m n, (1 : ℝ) / i := by
  induction n, hmn using Nat.le_induction with
  | base =>
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hratio_pos : 0 < ((m + 1 : ℝ) / m) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hsub : (m + 1 : ℝ) / m - 1 = 1 / m := by
        field_simp
        ring
      rw [Finset.Icc_self, Finset.sum_singleton]
      linarith
  | succ k hmk ih =>
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hstep_pos : 0 < ((k + 2 : ℝ) / (k + 1 : ℝ)) := by positivity
      have hstep_log : Real.log ((k + 2 : ℝ) / (k + 1 : ℝ)) ≤ 1 / (k + 1 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hstep_pos
        have hsub : (k + 2 : ℝ) / (k + 1 : ℝ) - 1 = 1 / (k + 1 : ℝ) := by
          field_simp
          ring
        linarith
      have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc m k := by
        simp
      have hprod : ((k + 1 : ℕ) + 1 : ℝ) / m =
          ((k + 1 : ℝ) / m) * ((k + 2 : ℝ) / (k + 1 : ℝ)) := by
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
        ring
      rw [hIcc, Finset.sum_insert hnotmem, hprod,
        Real.log_mul (by positivity) hstep_pos.ne']
      push_cast
      linarith

/-- Fractional-knapsack LP-duality bound: for any `n ≥ 1` and `a : Fin n → ℝ` with `0 ≤ a t ≤ 1`
and `∑ t, a t / (n - t) ≤ 1`, we have `∑ t, a t ≤ (n + 1) · (1 - 1 / e)`. -/
theorem harmonic_knapsack_le_sharp {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hsum : ∑ t : Fin n, a t / (n - t.val : ℝ) ≤ 1) :
    ∑ t : Fin n, a t ≤ ((n : ℝ) + 1) * (1 - 1 / Real.exp 1) := by
  set lam : ℝ := ((n : ℝ) + 1) / Real.exp 1
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlam_pos : 0 < lam := by positivity
  set m : ℕ := Nat.ceil lam
  have hm_ge_one : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlam_pos).ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge_one)
  have hlam_le_n : lam ≤ n := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [div_le_iff₀ he_pos]
    nlinarith
  have hm_le_n : m ≤ n := Nat.ceil_le.mpr hlam_le_n
  -- Reindex `i = n - t.val` from `Fin n` to `Icc 1 n`.
  let b : ℕ → ℝ := fun i ↦ if h : 1 ≤ i ∧ i ≤ n then a ⟨n - i, by omega⟩ else 0
  have hb_sum : ∑ t : Fin n, a t = ∑ i ∈ Finset.Icc 1 n, b i := by
    refine Finset.sum_bij (fun t _ ↦ n - t.val) ?_ ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_Icc]
      omega
    · intro t₁ _ t₂ _ heq
      ext
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨⟨n - i, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only
      omega
    · intro t _
      have hcond : 1 ≤ n - t.val ∧ n - t.val ≤ n := by omega
      simp only [b, hcond, and_self, ↓reduceDIte]
      congr 1
      ext
      simp only
      omega
  have hb_weighted : ∑ t : Fin n, a t / (n - t.val : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, b i / (i : ℝ) := by
    refine Finset.sum_bij (fun t _ ↦ n - t.val) ?_ ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_Icc]
      omega
    · intro t₁ _ t₂ _ heq
      ext
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨⟨n - i, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only
      omega
    · intro t _
      have hcond : 1 ≤ n - t.val ∧ n - t.val ≤ n := by omega
      simp only [b, hcond, and_self, ↓reduceDIte]
      have hsub : ((n - t.val : ℕ) : ℝ) = (n : ℝ) - (t.val : ℝ) :=
        Nat.cast_sub t.isLt.le
      rw [hsub]
      congr 2
      ext
      simp only
      omega
  have hb0 : ∀ i ∈ Finset.Icc 1 n, 0 ≤ b i := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [b, hi, and_self, ↓reduceDIte]
    exact ha0 _
  have hb1 : ∀ i ∈ Finset.Icc 1 n, b i ≤ 1 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [b, hi, and_self, ↓reduceDIte]
    exact ha1 _
  -- Dual multiplier `lam`: `b i ≤ lam * (b i / i) + (if m ≤ i then 1 - lam / i else 0)`.
  have hpointwise : ∀ i ∈ Finset.Icc 1 n,
      b i ≤ lam * (b i / (i : ℝ)) + if m ≤ i then 1 - lam / (i : ℝ) else 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    split_ifs with hmi
    · have hlam_le_i : lam ≤ i := (Nat.le_ceil lam).trans (Nat.cast_le.mpr hmi)
      have hcoef : 0 ≤ 1 - lam / (i : ℝ) := by
        rw [sub_nonneg, div_le_one hi_pos]
        exact hlam_le_i
      have h1 : (1 - lam / (i : ℝ)) * b i ≤ 1 - lam / (i : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb1 i (Finset.mem_Icc.mpr hi)) hcoef
      have h2 : lam * (b i / (i : ℝ)) = (lam / (i : ℝ)) * b i := by ring
      linarith
    · push Not at hmi
      have hi_lt_lam : (i : ℝ) < lam := by
        by_contra hge
        push Not at hge
        exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hmi)
      have hcoef : 1 ≤ lam / (i : ℝ) := (one_le_div hi_pos).mpr hi_lt_lam.le
      have h1 : b i ≤ (lam / (i : ℝ)) * b i := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoef (hb0 i (Finset.mem_Icc.mpr hi))
      have h2 : lam * (b i / (i : ℝ)) = (lam / (i : ℝ)) * b i := by ring
      linarith
  have hsum_step : ∑ i ∈ Finset.Icc 1 n, b i ≤
      lam + ∑ i ∈ Finset.Icc m n, (1 - lam / (i : ℝ)) := by
    have h1 := Finset.sum_le_sum hpointwise
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hfilter_eq : (Finset.Icc 1 n).filter (fun i ↦ m ≤ i) = Finset.Icc m n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hite : ∑ i ∈ Finset.Icc 1 n, (if m ≤ i then 1 - lam / (i : ℝ) else 0) =
        ∑ i ∈ Finset.Icc m n, (1 - lam / (i : ℝ)) := by
      rw [← Finset.sum_filter, hfilter_eq]
    rw [hite] at h1
    rw [hb_weighted] at hsum
    have hlam_bound : lam * ∑ i ∈ Finset.Icc 1 n, b i / (i : ℝ) ≤ lam := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hlam_pos.le
    linarith
  have htail_sum : ∑ i ∈ Finset.Icc m n, (1 - lam / (i : ℝ)) =
      ((n : ℝ) - m + 1) - lam * ∑ i ∈ Finset.Icc m n, (1 : ℝ) / i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) - m + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcard, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hharm := harmonic_tail_ge_log hm_ge_one hm_le_n
  -- Use `log ((n + 1) / m) = 1 - log (m / lam) ≥ 2 - m / lam`.
  have hlog_eq : Real.log (((n : ℝ) + 1) / m) = 1 - Real.log ((m : ℝ) / lam) := by
    have hfrac : ((n : ℝ) + 1) / m = Real.exp 1 / ((m : ℝ) / lam) := by
      simp only [lam]
      field_simp [he_pos.ne', hm_pos.ne']
    rw [hfrac, Real.log_div he_pos.ne' (by positivity), Real.log_exp]
  have hlog_upper : Real.log ((m : ℝ) / lam) ≤ (m : ℝ) / lam - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hharm_lin : 2 * lam - (m : ℝ) ≤ lam * ∑ i ∈ Finset.Icc m n, (1 : ℝ) / i := by
    have hmul := mul_le_mul_of_nonneg_left hharm hlam_pos.le
    have hcancel : lam * (2 - (m : ℝ) / lam) = 2 * lam - (m : ℝ) := by
      field_simp [hlam_pos.ne']
    have h2 : 2 - (m : ℝ) / lam ≤ Real.log (((n : ℝ) + 1) / m) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left h2 hlam_pos.le
    linarith
  have hfinal_eq : ((n : ℝ) + 1) * (1 - 1 / Real.exp 1) = (n : ℝ) + 1 - lam := by
    simp only [lam]
    ring
  rw [hb_sum, hfinal_eq]
  linarith

/-- Corollary of `harmonic_knapsack_le_sharp` matching the explicit bound `n(1 - 1 / e) + 1`
in `main.tex:615,623`. -/
theorem harmonic_knapsack_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hsum : ∑ t : Fin n, a t / (n - t.val : ℝ) ≤ 1) :
    ∑ t : Fin n, a t ≤ (n : ℝ) * (1 - 1 / Real.exp 1) + 1 := by
  have hsharp := harmonic_knapsack_le_sharp hn ha0 ha1 hsum
  have hpos : 0 < 1 / Real.exp 1 := div_pos one_pos (Real.exp_pos 1)
  linarith

/-! ### Adaptive upper-triangular adversary construction (`main.tex:614-618`) -/

private structure AdversaryState (n k : ℕ) where
  surviving : Finset (Fin n)
  history : Fin k → Finset (Fin n)
  eliminated : Fin k → Fin n
  load : Fin n → ℝ
  card_eq : surviving.card = n - k

private noncomputable def adversaryState {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    (k : ℕ) → (k ≤ n) → AdversaryState n k
  | 0, _ =>
      { surviving := Finset.univ
        history := Fin.elim0
        eliminated := Fin.elim0
        load := fun _ ↦ 0
        card_eq := by simp }
  | k + 1, hk => by
      classical
      let st := adversaryState alg k (Nat.le_of_succ_le hk)
      let nextHist : Fin (k + 1) → Finset (Fin n) :=
        fun s ↦ if h : s.val < k then st.history ⟨s.val, h⟩ else st.surviving
      let alloc : Fin n → ℝ := alg.step ⟨k, hk⟩ nextHist
      let nextLoad : Fin n → ℝ := fun i ↦ st.load i + alloc i
      have hne : st.surviving.Nonempty := by
        rw [← Finset.card_pos, st.card_eq]
        omega
      have hexMin := Finset.exists_min_image st.surviving nextLoad hne
      let v : Fin n := Classical.choose hexMin
      have hv_mem : v ∈ st.surviving := (Classical.choose_spec hexMin).1
      exact
        { surviving := st.surviving.erase v
          history := nextHist
          eliminated := fun s ↦ if h : s.val < k then st.eliminated ⟨s.val, h⟩ else v
          load := nextLoad
          card_eq := by
            rw [Finset.card_erase_of_mem hv_mem, st.card_eq]
            omega }

/-- The adaptive upper-triangular unweighted `n × n` bipartite instance built against an arbitrary
causal fractional online algorithm `alg` (`main.tex:614-617`). -/
noncomputable def adversaryInstance {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) : BipartiteInstance (Fin n) n :=
  BipartiteInstance.unweighted (adversaryState alg n le_rfl).history

/-- The offline vertex `v_t` eliminated immediately after arrival `t` in `adversaryInstance alg`
(`main.tex:617`). -/
noncomputable def adversaryElimOrder {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) : Fin n → Fin n :=
  (adversaryState alg n le_rfl).eliminated

private theorem adversaryState_history_eq {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (s : Fin k₁),
      (adversaryState alg k₂ hk₂).history ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk₁⟩ =
        (adversaryState alg k₁ (hk₁.trans hk₂)).history s := by
  intro k₁ k₂ hk₁
  induction k₂, hk₁ using Nat.le_induction with
  | base =>
      intro hk₂ s
      rfl
  | succ m hm ih =>
      intro hk₂ s
      have hs : s.val < m := Nat.lt_of_lt_of_le s.isLt hm
      have hrec : (adversaryState alg (m + 1) hk₂).history
          ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_succ_of_le hm)⟩ =
          (adversaryState alg m (Nat.le_of_succ_le hk₂)).history ⟨s.val, hs⟩ := by
        simp [adversaryState, hs]
      rw [hrec]
      exact ih (Nat.le_of_succ_le hk₂) s

private theorem adversaryState_eliminated_eq {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (s : Fin k₁),
      (adversaryState alg k₂ hk₂).eliminated ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk₁⟩ =
        (adversaryState alg k₁ (hk₁.trans hk₂)).eliminated s := by
  intro k₁ k₂ hk₁
  induction k₂, hk₁ using Nat.le_induction with
  | base =>
      intro hk₂ s
      rfl
  | succ m hm ih =>
      intro hk₂ s
      have hs : s.val < m := Nat.lt_of_lt_of_le s.isLt hm
      have hrec : (adversaryState alg (m + 1) hk₂).eliminated
          ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_succ_of_le hm)⟩ =
          (adversaryState alg m (Nat.le_of_succ_le hk₂)).eliminated ⟨s.val, hs⟩ := by
        simp [adversaryState, hs]
      rw [hrec]
      exact ih (Nat.le_of_succ_le hk₂) s

private theorem adversaryInstance_neighbors_eq {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) (t : Fin n) :
    (adversaryInstance alg).neighbors t = (adversaryState alg t.val t.isLt.le).surviving := by
  have h1 := adversaryState_history_eq alg t.isLt le_rfl ⟨t.val, Nat.lt_succ_self t.val⟩
  have h2 : (adversaryState alg (t.val + 1) t.isLt).history ⟨t.val, Nat.lt_succ_self t.val⟩ =
      (adversaryState alg t.val t.isLt.le).surviving := by
    simp [adversaryState]
  have h3 : (adversaryInstance alg).neighbors t =
      (adversaryState alg n le_rfl).history t := rfl
  rw [h3]
  exact h1.trans h2

private theorem adversaryState_surviving_subset {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n),
      (adversaryState alg k₂ hk₂).surviving ⊆
        (adversaryState alg k₁ (hk₁.trans hk₂)).surviving := by
  intro k₁ k₂ hk₁
  induction k₂, hk₁ using Nat.le_induction with
  | base =>
      intro _
      exact Finset.Subset.refl _
  | succ m hm ih =>
      intro hk₂
      refine Finset.Subset.trans ?_ (ih (Nat.le_of_succ_le hk₂))
      exact Finset.erase_subset _ _

private theorem adversaryElimOrder_mem_surviving {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) (t : Fin n) :
    adversaryElimOrder alg t ∈ (adversaryState alg t.val t.isLt.le).surviving := by
  have h1 := adversaryState_eliminated_eq alg t.isLt le_rfl ⟨t.val, Nat.lt_succ_self t.val⟩
  have h2 : adversaryElimOrder alg t =
      (adversaryState alg (t.val + 1) t.isLt).eliminated ⟨t.val, Nat.lt_succ_self t.val⟩ := h1
  rw [h2]
  simp only [adversaryState, lt_self_iff_false, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_min_image _ _
    (by rw [← Finset.card_pos, (adversaryState alg t.val t.isLt.le).card_eq]; omega))).1

private theorem adversaryElimOrder_notMem_next_surviving {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) (t : Fin n) :
    adversaryElimOrder alg t ∉ (adversaryState alg (t.val + 1) t.isLt).surviving := by
  have h1 := adversaryState_eliminated_eq alg t.isLt le_rfl ⟨t.val, Nat.lt_succ_self t.val⟩
  have h2 : adversaryElimOrder alg t =
      (adversaryState alg (t.val + 1) t.isLt).eliminated ⟨t.val, Nat.lt_succ_self t.val⟩ := h1
  rw [h2]
  simp [adversaryState]

/-- The eliminated vertex order `t ↦ v_t` is injective (hence a bijection on `Fin n`). -/
theorem adversaryElimOrder_injective {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    Function.Injective (adversaryElimOrder alg) := by
  intro s t hst
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hnot : adversaryElimOrder alg s ∉ (adversaryState alg t.val t.isLt.le).surviving := by
      intro hmem
      have hsub := adversaryState_surviving_subset alg (Nat.succ_le_of_lt hlt) t.isLt.le
      exact adversaryElimOrder_notMem_next_surviving alg s (hsub hmem)
    rw [hst] at hnot
    exact absurd (adversaryElimOrder_mem_surviving alg t) hnot
  · exact heq
  · have hnot : adversaryElimOrder alg t ∉ (adversaryState alg s.val s.isLt.le).surviving := by
      intro hmem
      have hsub := adversaryState_surviving_subset alg (Nat.succ_le_of_lt hgt) s.isLt.le
      exact adversaryElimOrder_notMem_next_surviving alg t (hsub hmem)
    rw [← hst] at hnot
    exact absurd (adversaryElimOrder_mem_surviving alg s) hnot

/-- Upper-triangular structure of `adversaryInstance alg` (`main.tex:614`): under the labeling
`j ↦ adversaryElimOrder alg j`, offline vertex `v_j` neighbors online vertex `t` iff `t ≤ j`. -/
theorem adversaryInstance_upper_triangular {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) (t j : Fin n) :
    adversaryElimOrder alg j ∈ (adversaryInstance alg).neighbors t ↔ t ≤ j := by
  rw [adversaryInstance_neighbors_eq]
  constructor
  · intro hmem
    by_contra hlt
    push Not at hlt
    have hsub := adversaryState_surviving_subset alg (Nat.succ_le_of_lt hlt) t.isLt.le
    exact adversaryElimOrder_notMem_next_surviving alg j (hsub hmem)
  · intro hle
    have hsub := adversaryState_surviving_subset alg hle j.isLt.le
    exact hsub (adversaryElimOrder_mem_surviving alg j)

/-- The canonical perfect matching `{(v_t, t) | t : Fin n}` in `adversaryInstance alg`
(`main.tex:614`). -/
noncomputable def adversaryPerfectMatching {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun t : Fin n ↦ (adversaryElimOrder alg t, t)

theorem adversaryPerfectMatching_isIntegralMatching {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    (adversaryInstance alg).IsIntegralMatching (adversaryPerfectMatching alg) := by
  rw [BipartiteInstance.isIntegralMatching_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [adversaryPerfectMatching, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, rfl⟩
    exact (adversaryInstance_upper_triangular alg t t).mpr le_rfl
  · intro i t₁ t₂ h₁ h₂
    simp only [adversaryPerfectMatching, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨s₁, h1a, h1b⟩
    rcases h₂ with ⟨s₂, h2a, h2b⟩
    subst h1b
    subst h2b
    exact adversaryElimOrder_injective alg (h1a.trans h2a.symm)
  · intro i₁ i₂ t h₁ h₂
    simp only [adversaryPerfectMatching, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨s₁, h1a, h1b⟩
    rcases h₂ with ⟨s₂, h2a, h2b⟩
    subst h1b
    subst h2b
    rw [← h1a, h2a]

theorem adversaryPerfectMatching_card {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    (adversaryPerfectMatching alg).card = n := by
  unfold adversaryPerfectMatching
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  simp

/-- `adversaryInstance alg` has a perfect matching in the canonical `CslibFrontier` sense
(`Cslib.Circuits.BipartiteMatching.HasPerfectMatching`). -/
theorem adversaryInstance_hasPerfectMatching {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching (adversaryInstance alg).adjBool := by
  rw [Cslib.Algorithms.Lean.MaxFlow.hasPerfectMatching_iff_exists_matching_card]
  refine ⟨adversaryPerfectMatching alg,
    (adversaryPerfectMatching_isIntegralMatching alg).toMaxFlow, ?_⟩
  simpa using adversaryPerfectMatching_card alg

/-- The integral matching optimum of `adversaryInstance alg` equals `n` (`main.tex:614`). -/
theorem adversaryInstance_optMatching {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    (adversaryInstance alg).optMatching = (n : ℝ) := by
  have hge : (n : ℝ) ≤ (adversaryInstance alg).optMatching := by
    have hmw := (adversaryInstance alg).matchingWeight_le_optMatching
      (adversaryPerfectMatching_isIntegralMatching alg)
    rw [adversaryInstance, BipartiteInstance.matchingWeight_unweighted,
      adversaryPerfectMatching_card] at hmw
    exact hmw
  have hdual : (adversaryInstance alg).IsDualFeasible (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp [adversaryInstance]⟩
  have hle : (adversaryInstance alg).optMatching ≤ (n : ℝ) := by
    have hd := (adversaryInstance alg).optMatching_le_dualObj hdual
    rw [BipartiteInstance.dualObj_eq] at hd
    simpa using hd
  exact le_antisymm hle hge

/-- The fractional LP optimum of `adversaryInstance alg` also equals `n`. -/
theorem adversaryInstance_optFractional {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    (adversaryInstance alg).optFractional = (n : ℝ) := by
  have hge : (n : ℝ) ≤ (adversaryInstance alg).optFractional := by
    rw [← adversaryInstance_optMatching alg]
    exact (adversaryInstance alg).optMatching_le_optFractional
  have hdual : (adversaryInstance alg).IsDualFeasible (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp [adversaryInstance]⟩
  have hle : (adversaryInstance alg).optFractional ≤ (n : ℝ) := by
    have hd := (adversaryInstance alg).optFractional_le_dualObj hdual
    rw [BipartiteInstance.dualObj_eq] at hd
    simpa using hd
  exact le_antisymm hle hge

/-! ### Average-load invariant and harmonic budget inequality (`main.tex:617-623`) -/

private theorem adversaryState_load_eq_sum {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n),
      (adversaryState alg k hk).load i =
        ∑ t : Fin n with t.val < k, alg.run (adversaryInstance alg).neighbors i t
  | 0, _, i => by
      simp [adversaryState]
  | k + 1, hk, i => by
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have ih := adversaryState_load_eq_sum alg k hk' i
      have hhist : (fun s : Fin (k + 1) ↦
          (adversaryInstance alg).neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩) =
          (adversaryState alg (k + 1) hk).history := by
        funext s
        exact adversaryState_history_eq alg hk le_rfl s
      have hrun : alg.run (adversaryInstance alg).neighbors i ⟨k, hk⟩ =
          alg.step ⟨k, hk⟩ (adversaryState alg (k + 1) hk).history i := by
        rw [OnlineAlgorithm.run_apply, hhist]
      have hrec : (adversaryState alg (k + 1) hk).load i =
          (adversaryState alg k hk').load i +
            alg.step ⟨k, hk⟩ (adversaryState alg (k + 1) hk).history i := by
        simp [adversaryState]
      have hfilter : (Finset.univ.filter fun t : Fin n ↦ t.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin n ↦ t.val < k) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n ↦ t.val < k) := by
        simp
      rw [hrec, ih, ← hrun, hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Inductive average-load lower bound on surviving vertices (`main.tex:618`), stated in general
form for arbitrary (not necessarily greedy) fractional online algorithms: after `k < n` rounds,
the average cumulative load of surviving vertices in `S_k` is at least
`∑_{t < k} a_t / (n - t)`, where `a_t = ∑_i x_{i, t}`. -/
private theorem adversaryState_avg_load_ge {n : ℕ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∀ (k : ℕ) (hk : k < n),
      ∑ t : Fin n with t.val < k,
          (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ) ≤
        (∑ i ∈ (adversaryState alg k hk.le).surviving, (adversaryState alg k hk.le).load i) /
          (n - k : ℝ)
  | 0, hk => by
      simp [adversaryState]
  | k + 1, hk => by
      have hk_lt : k < n := Nat.lt_of_succ_lt hk
      have ih := adversaryState_avg_load_ge alg k hk_lt
      set st := adversaryState alg k hk_lt.le
      set stNext := adversaryState alg (k + 1) hk.le
      set tK : Fin n := ⟨k, hk_lt⟩
      have hfeas := alg.run_isPrimalFeasible (adversaryInstance alg).neighbors
      have hnk_pos : (0 : ℝ) < (n - k : ℝ) := by
        have : (k : ℝ) < n := Nat.cast_lt.mpr hk_lt
        linarith
      have hnk1_pos : (0 : ℝ) < (n - (k + 1 : ℕ) : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hk
        linarith
      -- Express `stNext.load` on `st.surviving` via `st.load + alg.run ... tK`.
      have hload_step : ∀ i : Fin n,
          stNext.load i = st.load i + alg.run (adversaryInstance alg).neighbors i tK := by
        intro i
        rw [adversaryState_load_eq_sum alg (k + 1) hk.le i,
          adversaryState_load_eq_sum alg k hk_lt.le i]
        have hfilter : (Finset.univ.filter fun t : Fin n ↦ t.val < k + 1) =
            insert tK (Finset.univ.filter fun t : Fin n ↦ t.val < k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, tK]
          omega
        have hnotmem : tK ∉ Finset.univ.filter (fun t : Fin n ↦ t.val < k) := by
          simp [tK]
        rw [hfilter, Finset.sum_insert hnotmem, add_comm]
      have hsum_alloc : ∑ i ∈ st.surviving, alg.run (adversaryInstance alg).neighbors i tK =
          ∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tK := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : i ∉ (adversaryInstance alg).neighbors tK := by
          rwa [adversaryInstance_neighbors_eq alg tK]
        exact hfeas.support i tK hnot
      have hsum_before_erase :
          ∑ i ∈ st.surviving, stNext.load i =
            (∑ i ∈ st.surviving, st.load i) +
              ∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tK := by
        simp_rw [hload_step, Finset.sum_add_distrib, hsum_alloc]
      -- The eliminated vertex `v` minimizes `stNext.load` over `st.surviving`.
      set v : Fin n := adversaryElimOrder alg tK
      have hv_mem : v ∈ st.surviving := adversaryElimOrder_mem_surviving alg tK
      have hv_min : ∀ i ∈ st.surviving, stNext.load v ≤ stNext.load i := by
        have h1 : v = (adversaryState alg (k + 1) hk.le).eliminated ⟨k, Nat.lt_succ_self k⟩ :=
          adversaryState_eliminated_eq alg hk.le le_rfl ⟨k, Nat.lt_succ_self k⟩
        intro i hi
        have hspec := (Classical.choose_spec
          (Finset.exists_min_image st.surviving
            (fun j ↦ st.load j + alg.step tK (adversaryState alg (k + 1) hk.le).history j)
            (by rw [← Finset.card_pos, st.card_eq]; omega))).2 i hi
        have hv_eq : v = Classical.choose
            (Finset.exists_min_image st.surviving
              (fun j ↦ st.load j + alg.step tK (adversaryState alg (k + 1) hk.le).history j)
              (by rw [← Finset.card_pos, st.card_eq]; omega)) := by
          simpa [adversaryState] using h1
        have hstNext_load : ∀ j, stNext.load j =
            st.load j + alg.step tK (adversaryState alg (k + 1) hk.le).history j := by
          intro j
          simp [stNext, st, adversaryState, tK]
        rw [hstNext_load v, hstNext_load i, hv_eq]
        exact hspec
      have hv_le_avg : (n - k : ℝ) * stNext.load v ≤ ∑ i ∈ st.surviving, stNext.load i := by
        have hcard : (st.surviving.card : ℝ) = (n - k : ℝ) := by
          rw [st.card_eq, Nat.cast_sub hk_lt.le]
        calc (n - k : ℝ) * stNext.load v
            = ∑ _i ∈ st.surviving, stNext.load v := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ i ∈ st.surviving, stNext.load i := Finset.sum_le_sum hv_min
      have hsurv_eq : stNext.surviving = st.surviving.erase v := by
        have h1 : v = (adversaryState alg (k + 1) hk.le).eliminated ⟨k, Nat.lt_succ_self k⟩ :=
          adversaryState_eliminated_eq alg hk.le le_rfl ⟨k, Nat.lt_succ_self k⟩
        have hv_eq : v = Classical.choose
            (Finset.exists_min_image st.surviving
              (fun j ↦ st.load j + alg.step tK (adversaryState alg (k + 1) hk.le).history j)
              (by rw [← Finset.card_pos, st.card_eq]; omega)) := by
          simpa [adversaryState] using h1
        rw [hv_eq]
        simp [stNext, st, adversaryState, tK]
      have hsum_after_erase :
          ∑ i ∈ stNext.surviving, stNext.load i =
            (∑ i ∈ st.surviving, stNext.load i) - stNext.load v := by
        rw [hsurv_eq]
        linarith [Finset.add_sum_erase st.surviving stNext.load hv_mem]
      -- Removing a vertex with load ≤ average cannot decrease the average.
      have havg_step : (∑ i ∈ st.surviving, stNext.load i) / (n - k : ℝ) ≤
          (∑ i ∈ stNext.surviving, stNext.load i) / (n - (k + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hnk_pos hnk1_pos, hsum_after_erase]
        push_cast
        nlinarith
      have hfilter : (Finset.univ.filter fun t : Fin n ↦ t.val < k + 1) =
          insert tK (Finset.univ.filter fun t : Fin n ↦ t.val < k) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, tK]
        omega
      have hnotmem : tK ∉ Finset.univ.filter (fun t : Fin n ↦ t.val < k) := by
        simp [tK]
      calc ∑ t : Fin n with t.val < k + 1,
              (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ)
          = (∑ t : Fin n with t.val < k,
                (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ)) +
              (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tK) / (n - k : ℝ) := by
              rw [hfilter, Finset.sum_insert hnotmem, add_comm]
        _ ≤ (∑ i ∈ st.surviving, st.load i) / (n - k : ℝ) +
              (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tK) / (n - k : ℝ) := by
              linarith
        _ = (∑ i ∈ st.surviving, stNext.load i) / (n - k : ℝ) := by
              rw [hsum_before_erase, add_div]
        _ ≤ (∑ i ∈ stNext.surviving, stNext.load i) / (n - (k + 1 : ℕ) : ℝ) := havg_step

/-- For every `n ≥ 1` and every causal fractional online unweighted algorithm `alg`, the round
allocations `a_t := ∑_i x_{i, t}` on `adversaryInstance alg` satisfy the harmonic budget
inequality `∑ t, a_t / (n - t) ≤ 1`. -/
theorem adversary_harmonic_budget_le {n : ℕ} (hn : 1 ≤ n)
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    ∑ t : Fin n,
        (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ) ≤ 1 := by
  set k := n - 1
  have hk_lt : k < n := by omega
  have havg := adversaryState_avg_load_ge alg k hk_lt
  set tLast : Fin n := ⟨k, hk_lt⟩
  set st := adversaryState alg k hk_lt.le
  have hfeas := alg.run_isPrimalFeasible (adversaryInstance alg).neighbors
  have hnk : (n : ℝ) - (k : ℝ) = 1 := by
    have : (k : ℝ) = (n : ℝ) - 1 := by
      simp only [k]
      rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  have hcard1 : st.surviving.card = 1 := by
    rw [st.card_eq]
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨vLast, hvLast⟩
  have hsum_last : ∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tLast =
      alg.run (adversaryInstance alg).neighbors vLast tLast := by
    have hsub : ∑ i ∈ st.surviving, alg.run (adversaryInstance alg).neighbors i tLast =
        ∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tLast := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hnot : i ∉ (adversaryInstance alg).neighbors tLast := by
        rwa [adversaryInstance_neighbors_eq alg tLast]
      exact hfeas.support i tLast hnot
    rw [← hsub, hvLast, Finset.sum_singleton]
  have herase : Finset.univ.erase tLast = Finset.univ.filter (fun t : Fin n ↦ t.val < k) := by
    ext t
    have ht : t.val < n := t.isLt
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      Fin.ne_iff_vne]
    change t.val ≠ k ↔ t.val < k
    omega
  have hvLoad : st.load vLast + alg.run (adversaryInstance alg).neighbors vLast tLast =
      ∑ t : Fin n, alg.run (adversaryInstance alg).neighbors vLast t := by
    rw [adversaryState_load_eq_sum alg k hk_lt.le vLast, ← herase, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ tLast)]
  calc ∑ t : Fin n,
          (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ)
      = (∑ t : Fin n with t.val < k,
            (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ)) +
          (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tLast) / (n - k : ℝ) := by
          rw [← herase, add_comm]
          exact (Finset.add_sum_erase Finset.univ
            (fun t : Fin n ↦
              (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i t) / (n - t.val : ℝ))
            (Finset.mem_univ tLast)).symm
    _ ≤ (∑ i ∈ st.surviving, st.load i) / (n - k : ℝ) +
          (∑ i : Fin n, alg.run (adversaryInstance alg).neighbors i tLast) / (n - k : ℝ) := by
          linarith
    _ = st.load vLast + alg.run (adversaryInstance alg).neighbors vLast tLast := by
          rw [hnk, div_one, div_one, hvLast, Finset.sum_singleton, hsum_last]
    _ = ∑ t : Fin n, alg.run (adversaryInstance alg).neighbors vLast t := hvLoad
    _ ≤ 1 := hfeas.offline_le vLast

/-! ### Theorem A.4: Matching Impossibility (`\label{thm:adversarial_lb}`, `main.tex:610-624`) -/

/-- Sharper finite-`n` bound of **Theorem A.4** (`\label{thm:adversarial_lb}`, `main.tex:610-624`):
for every `n ≥ 1` and every causal fractional online unweighted algorithm `alg`,
`alg` achieves value at most `(n + 1) · (1 - 1 / e)` on `adversaryInstance alg`. -/
theorem fractional_online_adversarial_value_le_sharp {n : ℕ} (hn : 1 ≤ n)
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    alg.value (adversaryInstance alg).neighbors ≤ ((n : ℝ) + 1) * (1 - 1 / Real.exp 1) := by
  have hfeas := alg.run_isPrimalFeasible (adversaryInstance alg).neighbors
  rw [OnlineAlgorithm.value_eq_primalObj]
  change (BipartiteInstance.unweighted (adversaryInstance alg).neighbors).primalObj
      (alg.run (adversaryInstance alg).neighbors) ≤ _
  rw [BipartiteInstance.primalObj_unweighted]
  exact harmonic_knapsack_le_sharp hn
    (fun t ↦ Finset.sum_nonneg fun i _ ↦ hfeas.nonneg i t)
    (fun t ↦ hfeas.online_le t)
    (adversary_harmonic_budget_le hn alg)

/-- Finite-`n` value bound of **Theorem A.4** (`\label{thm:adversarial_lb}`, `main.tex:615,623`):
for every `n ≥ 1` and every causal fractional online unweighted algorithm `alg`,
`alg` achieves value at most `n · (1 - 1 / e) + 1` on `adversaryInstance alg`. -/
theorem fractional_online_adversarial_value_le {n : ℕ} (hn : 1 ≤ n)
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    alg.value (adversaryInstance alg).neighbors ≤ (n : ℝ) * (1 - 1 / Real.exp 1) + 1 := by
  have hsharp := fractional_online_adversarial_value_le_sharp hn alg
  have hpos : 0 < 1 / Real.exp 1 := div_pos one_pos (Real.exp_pos 1)
  linarith

/-- Finite-`n` competitive-ratio bound of **Theorem A.4** (`\label{thm:adversarial_lb}`,
`main.tex:623`): on `adversaryInstance alg` (which has `OPT = n`), `alg` attains ratio at most
`1 - 1 / e + 1 / n`. -/
theorem fractional_online_adversarial_ratio_le {n : ℕ} (hn : 1 ≤ n)
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) :
    alg.value (adversaryInstance alg).neighbors / (adversaryInstance alg).optMatching ≤
      1 - 1 / Real.exp 1 + 1 / (n : ℝ) := by
  rw [adversaryInstance_optMatching alg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [div_le_iff₀ hn_pos]
  have hval := fractional_online_adversarial_value_le hn alg
  have hrhs : (1 - 1 / Real.exp 1 + 1 / (n : ℝ)) * (n : ℝ) =
      (n : ℝ) * (1 - 1 / Real.exp 1) + 1 := by
    field_simp [hn_pos.ne']
  linarith

/-- If a causal fractional online unweighted algorithm on size `n ≥ 1` is `c`-competitive, then
`c ≤ 1 - 1 / e + 1 / n`. -/
theorem fractional_online_competitive_ratio_le_on_size {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)) (hc : alg.IsCompetitive c) :
    c ≤ 1 - 1 / Real.exp 1 + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [OnlineAlgorithm.isCompetitive_iff] at hc
  have hinst := hc (adversaryInstance alg).neighbors
  have hopt : ({ weight := fun _ ↦ 1, neighbors := (adversaryInstance alg).neighbors } :
      BipartiteInstance (Fin n) n).optMatching = (n : ℝ) :=
    adversaryInstance_optMatching alg
  rw [hopt] at hinst
  have hratio := fractional_online_adversarial_ratio_le hn alg
  rw [adversaryInstance_optMatching alg] at hratio
  have hdiv : c ≤ alg.value (adversaryInstance alg).neighbors / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr hinst
  exact hdiv.trans hratio

/-- **Theorem A.4** (`\label{thm:adversarial_lb}`, `main.tex:610-612`, explicit `1 - 1/e + o(1)`
form): there exists a vanishing error term `err : ℕ → ℝ` with `err n → 0` as `n → ∞` such that
every `c`-competitive fractional online bipartite (unweighted) matching algorithm on `n × n`
instances satisfies `c ≤ 1 - 1 / e + err n`. -/
theorem fractional_online_competitive_ratio_le_o1 :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℝ) (alg : OnlineAlgorithm (Fin n) n (fun _ ↦ 1)),
        alg.IsCompetitive c → c ≤ 1 - 1 / Real.exp 1 + err n := by
  refine ⟨fun n ↦ 1 / (n : ℝ), ?_, fun n hn _ alg hc ↦
    fractional_online_competitive_ratio_le_on_size hn alg hc⟩
  have h : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [one_div] using h

/-- **Theorem A.4** (`\label{thm:adversarial_lb}`, `main.tex:610-612`, asymptotic universal upper
bound): any fractional online bipartite (unweighted) matching algorithm family that is
`c`-competitive across all sizes `n ≥ 1` satisfies `c ≤ 1 - 1 / e`. -/
theorem fractional_online_competitive_ratio_le {c : ℝ}
    (alg : ∀ n : ℕ, OnlineAlgorithm (Fin n) n (fun _ ↦ 1))
    (hc : ∀ n : ℕ, 1 ≤ n → (alg n).IsCompetitive c) :
    c ≤ 1 - 1 / Real.exp 1 := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := c - (1 - 1 / Real.exp 1)
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn1 : 1 ≤ n := by
    by_contra hlt
    push Not at hlt
    have h0 : n = 0 := by omega
    rw [h0, Nat.cast_zero] at hn
    have : 0 < 1 / ε := div_pos one_pos hε
    linarith
  have hbound := fractional_online_competitive_ratio_le_on_size hn1 (alg n) (hc n hn1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hε).mp hn
    linarith
  linarith

/-! ### Unconditional non-degenerate intended-domain witnesses -/

/-- Non-degenerate `3 × 3` vertex-weighted upper-triangular instance with distinct positive weights
`w = (1, 2, 3)`. -/
def witnessWeightedInstance : BipartiteInstance (Fin 3) 3 where
  weight i := (i.val : ℝ) + 1
  neighbors t := Finset.univ.filter fun i : Fin 3 ↦ t ≤ i

/-- Joint non-vacuity witness for **Lemmas A.1–A.2** and **Theorem A.3**: on the non-degenerate
`3 × 3` vertex-weighted instance `witnessWeightedInstance` (with distinct weights `1, 2, 3` and
`OPT = 6`), `BALANCE` satisfies nonnegativity, primal feasibility, dual feasibility, strict positive
initial dual increment `ΔD_0 > 0` with `ΔP_0 / ΔD_0 ≥ 1 - 1 / e`, and
`6 · (1 - 1 / e) ≤ primalObj ≤ 6`. -/
theorem nonvacuity_balance_weighted :
    let G := witnessWeightedInstance
    (∀ i, 0 ≤ G.weight i) ∧
    G.optMatching = 6 ∧
    G.IsPrimalFeasible (balanceAlloc G.weight G.neighbors) ∧
    G.IsDualFeasible (balanceDualY G) (balanceDualZ G) ∧
    0 < deltaDual G 0 ∧
    1 - 1 / Real.exp 1 ≤ deltaPrimal G 0 / deltaDual G 0 ∧
    6 * (1 - 1 / Real.exp 1) ≤ G.primalObj (balanceAlloc G.weight G.neighbors) := by
  intro G
  have hw : ∀ i : Fin 3, 0 ≤ G.weight i := fun i ↦ by
    change 0 ≤ (i.val : ℝ) + 1
    positivity
  have hM_match : G.IsIntegralMatching (Finset.univ.image fun t : Fin 3 ↦ (t, t)) := by
    rw [BipartiteInstance.isIntegralMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨t, rfl⟩
      simp [G, witnessWeightedInstance]
    · intro i t₁ t₂ h₁ h₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl, rfl⟩
      rcases h₂ with ⟨_, h2a, rfl⟩
      exact h2a.symm
    · intro i₁ i₂ t h₁ h₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl, rfl⟩
      rcases h₂ with ⟨_, rfl, h2b⟩
      exact h2b.symm
  have hM_weight : G.matchingWeight (Finset.univ.image fun t : Fin 3 ↦ (t, t)) = 6 := by
    have hinj : Function.Injective (fun t : Fin 3 ↦ (t, t)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [BipartiteInstance.matchingWeight_eq_sum, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    simp only [Fin.sum_univ_three, G, witnessWeightedInstance]
    norm_num
  have hopt : G.optMatching = 6 := by
    have hge : 6 ≤ G.optMatching := by
      rw [← hM_weight]
      exact G.matchingWeight_le_optMatching hM_match
    have hdual : G.IsDualFeasible G.weight (fun _ ↦ 0) :=
      ⟨hw, fun _ ↦ le_rfl, fun _ _ _ ↦ by linarith⟩
    have hle : G.optMatching ≤ 6 := by
      have hd := G.optMatching_le_dualObj hdual
      rw [BipartiteInstance.dualObj_eq] at hd
      have hsum : (∑ i : Fin 3, G.weight i) + ∑ _t : Fin 3, (0 : ℝ) = 6 := by
        simp only [Fin.sum_univ_three, G, witnessWeightedInstance]
        norm_num
      linarith
    exact le_antisymm hle hge
  have hcomp := balance_competitive_matching G hw
  have hP0_pos : 0 < deltaPrimal G 0 := by
    have h0_mem : (2 : Fin 3) ∈ G.neighbors 0 := by
      simp [G, witnessWeightedInstance]
    have hwpos : ∀ i ∈ G.neighbors 0, 0 < G.weight i := fun i _ ↦ by
      change 0 < (i.val : ℝ) + 1
      positivity
    have hstop := balanceStep_stopping_of_pos_weights hw
      (fun i ↦ (loadBefore_bounds G 0 i).1)
      (fun i ↦ (loadBefore_bounds G 0 i).2) hwpos
    have hsum_pos : 0 < ∑ i : Fin 3, balanceAlloc G.weight G.neighbors i 0 := by
      simp_rw [balanceAlloc_eq_balanceStep]
      rcases hstop with hsum1 | hsat
      · linarith
      · have h2 := hsat 2 h0_mem
        rw [loadBefore_zero G 2, zero_add] at h2
        have hsingle : balanceStep G.weight (loadBefore G 0) (G.neighbors 0) 2 ≤
            ∑ i : Fin 3, balanceStep G.weight (loadBefore G 0) (G.neighbors 0) i :=
          Finset.single_le_sum (fun i _ ↦ balanceStep_nonneg _ _ _ i) (Finset.mem_univ 2)
        linarith
    have hge_sum : ∑ i : Fin 3, balanceAlloc G.weight G.neighbors i 0 ≤ deltaPrimal G 0 := by
      rw [deltaPrimal_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw1 : (1 : ℝ) ≤ G.weight i := by
        change (1 : ℝ) ≤ (i.val : ℝ) + 1
        linarith [Nat.cast_nonneg (α := ℝ) i.val]
      have hfeas := balanceAlloc_isPrimalFeasible G hw
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 (hfeas.nonneg i 0)
    linarith
  have hD0_pos : 0 < deltaDual G 0 := deltaDual_pos_of_deltaPrimal_pos G hw 0 hP0_pos
  refine ⟨hw, hopt, balanceAlloc_isPrimalFeasible G hw, balance_dual_feasible G hw, hD0_pos,
    balance_primal_dual_ratio G hw 0 hD0_pos, ?_⟩
  rw [hopt] at hcomp
  linarith

/-- Joint non-vacuity witness for **Theorem A.4**: on `n = 3`, `BALANCE` is a concrete
non-degenerate `(1 - 1 / e)`-competitive `OnlineAlgorithm`, and its `adversaryInstance` has a
perfect matching of size `3` on which `BALANCE` attains value inside
`[3 · (1 - 1 / e), 3 · (1 - 1 / e) + 1]`. -/
theorem nonvacuity_impossibility_witness :
    let alg := balanceAlgorithm (Fin 3) 3 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let G := adversaryInstance alg
    alg.IsCompetitive (1 - 1 / Real.exp 1) ∧
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching G.adjBool ∧
    G.optMatching = 3 ∧
    3 * (1 - 1 / Real.exp 1) ≤ alg.value G.neighbors ∧
    alg.value G.neighbors ≤ 3 * (1 - 1 / Real.exp 1) + 1 := by
  intro alg G
  have hcomp := balanceAlgorithm_isCompetitive (Fin 3) 3 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hpm := adversaryInstance_hasPerfectMatching alg
  have hopt : G.optMatching = 3 := by
    simpa [G] using adversaryInstance_optMatching alg
  have hlb : 3 * (1 - 1 / Real.exp 1) ≤ alg.value G.neighbors := by
    have h := (OnlineAlgorithm.isCompetitive_iff alg (1 - 1 / Real.exp 1)).mp hcomp G.neighbors
    have heq : ({ weight := fun _ ↦ 1, neighbors := G.neighbors } :
        BipartiteInstance (Fin 3) 3) = G := rfl
    rw [heq, hopt] at h
    linarith
  have hub : alg.value G.neighbors ≤ 3 * (1 - 1 / Real.exp 1) + 1 := by
    simpa [G] using fractional_online_adversarial_value_le (by omega : 1 ≤ 3) alg
  exact ⟨hcomp, hpm, hopt, hlb, hub⟩

end Papers.arxiv_2407_05381
