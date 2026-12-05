module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyros Angelopoulos, Christoph Dürr, Alex
   Elenter, Georgii Melidi, "Scenario-Based Robust Optimization of Tree Structures",
   arXiv:2408.11422, https://arxiv.org/abs/2408.11422. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2408_11422.BSTDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fairness BST Foundations: Equation (2), Scenario Regrets, and Definition 11

This module formalizes Equation (2), binary-string scenario costs and
regrets (`main.tex:577-592`), Definition 11 (`\label{def:fairness}`, `main.tex:593-605`), and
the non-antitonicity witness `exact_fair_not_antitone` for exact-equality `f(s, α)` on `s = 0001`.

## Main definitions

* `uniformOptBSTCost`: closed-form uniform optimal BST cost `(m+1)⌈log₂(m+1)⌉ + 1 - 2^⌈log₂(m+1)⌉`.
* `buildCompleteBST`: constructive complete BST achieving `uniformOptBSTCost`.
* `countZeros`, `countOnes`, `subCount`, `subCost`, `subRegret`, `zeroCost`, `oneCost`,
  `zeroRegret`, `oneRegret`: scenario counts, access costs, and regrets for `s : List Bool`.
* `IsFair`, `RegretPoint`, `Dominates`, `ParetoFront`: Definition 11 and Pareto dominance.

## Main results

* `uniformOptBSTCost_eq_optBSTCostNat`: Equation (2) equals `optBSTCostNat (fun _ : Fin m => 1)`.
* `uniformOptBSTCost_le_of_cumcap`, `sum_eq_uniformOptBSTCost_iff`: tail-sum lower bound and
  complete-level equality characterization.
* `exact_fair_not_antitone`: witness on `s = 0001` separating exact-`=` from `≤ α` regret bounds.
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.DataStructure.SearchTree
open Cslib.Algorithms.Lean.OptimalBST

/-! ## Equation (2): Closed-Form Uniform Optimal BST Cost -/

/-- Closed-form optimal cost of a BST on `m` keys with uniform weight `1`
(Equation (2), `main.tex:586-589`). Written as
`(m + 1) * ⌈log₂(m + 1)⌉ + 1 - 2 ^ ⌈log₂(m + 1)⌉` so that `m = 0` avoids `ℕ` subtraction
underflow and evaluates to `0`. -/
@[expose] def uniformOptBSTCost (m : ℕ) : ℕ :=
  (m + 1) * Nat.clog 2 (m + 1) + 1 - 2 ^ Nat.clog 2 (m + 1)

/-- The subtracted term `2 ^ ⌈log₂(m + 1)⌉` never exceeds `(m + 1) * ⌈log₂(m + 1)⌉ + 1`. -/
theorem two_pow_clog_le (m : ℕ) :
    2 ^ Nat.clog 2 (m + 1) ≤ (m + 1) * Nat.clog 2 (m + 1) + 1 := by
  generalize hc : Nat.clog 2 (m + 1) = c
  cases c with
  | zero => simp
  | succ c' =>
    cases c' with
    | zero =>
      have h1 : 1 < m + 1 := by
        by_contra hle
        have hm0 : m + 1 = 1 := by omega
        have hc0 : Nat.clog 2 (m + 1) = 0 := by rw [hm0]; exact Nat.clog_one_right 2
        omega
      omega
    | succ c'' =>
      have hlt : 2 ^ (c'' + 1) < m + 1 := by
        by_contra hle
        have hc' : Nat.clog 2 (m + 1) ≤ c'' + 1 :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
        omega
      have hpow : 2 ^ (c'' + 2) = 2 * 2 ^ (c'' + 1) := by ring
      have hmul : 2 * 2 ^ (c'' + 1) ≤ (m + 1) * (c'' + 2) := by
        calc
          2 * 2 ^ (c'' + 1) ≤ (c'' + 2) * 2 ^ (c'' + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (c'' + 2) * (m + 1) := Nat.mul_le_mul_left _ hlt.le
          _ = (m + 1) * (c'' + 2) := Nat.mul_comm _ _
      calc
        2 ^ (c'' + 1 + 1) = 2 ^ (c'' + 2) := rfl
        _ = 2 * 2 ^ (c'' + 1) := hpow
        _ ≤ (m + 1) * (c'' + 2) := hmul
        _ ≤ (m + 1) * (c'' + 1 + 1) + 1 := Nat.le_succ _

/-- Exact integer form of Equation (2) (`\label{eq:opt.bound}`, `main.tex:587`) for all `m : ℕ`. -/
theorem uniformOptBSTCost_cast_int (m : ℕ) :
    (uniformOptBSTCost m : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (Nat.clog 2 (m + 1) : ℤ) - (2 : ℤ) ^ Nat.clog 2 (m + 1) + 1 := by
  have hle := two_pow_clog_le m
  unfold uniformOptBSTCost
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Base value `OPT(0) = 0`. -/
theorem uniformOptBSTCost_zero : uniformOptBSTCost 0 = 0 := by
  decide

private theorem sum_two_pow_range (c : ℕ) : ∑ t ∈ range c, 2 ^ t = 2 ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
    have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega

/-- Tail-sum identity for `uniformOptBSTCost m`. -/
theorem uniformOptBSTCost_eq_tail_sum (m : ℕ) :
    uniformOptBSTCost m = ∑ t ∈ range (Nat.clog 2 (m + 1)), (m + 1 - 2 ^ t) := by
  set c := Nat.clog 2 (m + 1) with hc_def
  have hle_t : ∀ t ∈ range c, 2 ^ t ≤ m + 1 := by
    intro t ht
    rw [mem_range] at ht
    have hlt : 2 ^ t < m + 1 := by
      by_contra hge
      have hc : Nat.clog 2 (m + 1) ≤ t :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
      omega
    exact hlt.le
  have hadd :
      (∑ t ∈ range c, (m + 1 - 2 ^ t)) + (∑ t ∈ range c, 2 ^ t) =
        ∑ _t ∈ range c, (m + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact Nat.sub_add_cancel (hle_t t ht)
  rw [sum_two_pow_range, Finset.sum_const, card_range, smul_eq_mul] at hadd
  have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
  have hbound := two_pow_clog_le m
  unfold uniformOptBSTCost
  rw [← hc_def] at hbound ⊢
  have hcomm : c * (m + 1) = (m + 1) * c := Nat.mul_comm _ _
  omega

/-- Incremental formula: adding one uniform key increases `OPT(m)` by `⌊log₂(m + 1)⌋ + 1`. -/
theorem uniformOptBSTCost_succ (m : ℕ) :
    uniformOptBSTCost (m + 1) = uniformOptBSTCost m + (Nat.log 2 (m + 1) + 1) := by
  set c := Nat.clog 2 (m + 1) with hc_def
  have hle : m + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (m + 1)
  have hb1 := two_pow_clog_le m
  have hb2 := two_pow_clog_le (m + 1)
  rw [← hc_def] at hb1
  by_cases heq : m + 1 = 2 ^ c
  · have hlog : Nat.log 2 (m + 1) = c := by rw [heq]; exact Nat.log_pow (by decide : 1 < 2) c
    have hclog2 : Nat.clog 2 (m + 2) = c + 1 := by
      apply le_antisymm
      · refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 ?_
        have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
        have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
        omega
      · by_contra hlt
        have hle' : m + 2 ≤ 2 ^ c :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).1 (by omega)
        omega
    unfold uniformOptBSTCost
    rw [show m + 1 + 1 = m + 2 by omega, hclog2] at hb2 ⊢
    rw [← hc_def, hlog]
    have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    have hmul : (m + 2) * (c + 1) = (m + 1) * c + (m + 1) + c + 1 := by ring
    omega
  · have hlt : m + 1 < 2 ^ c := lt_of_le_of_ne hle heq
    have hcpos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero] at hlt
      omega
    have hlow : 2 ^ (c - 1) < m + 1 := by
      by_contra hge
      have hc' : Nat.clog 2 (m + 1) ≤ c - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
      omega
    have hlog : Nat.log 2 (m + 1) = c - 1 := by
      refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨hlow.le, ?_⟩
      simpa [Nat.sub_add_cancel hcpos] using hlt
    have hclog2 : Nat.clog 2 (m + 2) = c := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
      · exact Nat.clog_mono_right 2 (by omega)
    unfold uniformOptBSTCost
    rw [show m + 1 + 1 = m + 2 by omega, hclog2] at hb2 ⊢
    rw [← hc_def, hlog]
    have hmul : (m + 2) * c = (m + 1) * c + c := by ring
    omega

/-- Summation formula `OPT(m) = ∑_{i=0}^{m-1} (⌊log₂(i + 1)⌋ + 1)`. -/
theorem uniformOptBSTCost_eq_sum_log (m : ℕ) :
    uniformOptBSTCost m = ∑ i ∈ range m, (Nat.log 2 (i + 1) + 1) := by
  induction m with
  | zero => simp [uniformOptBSTCost_zero]
  | succ m ih =>
    rw [uniformOptBSTCost_succ, Finset.sum_range_succ, ih]

/-- Exact value of `OPT(2^k - 1 + r)` for `0 ≤ r ≤ 2^k`. -/
theorem uniformOptBSTCost_base_add (k r : ℕ) (hr : r ≤ 2 ^ k) :
    uniformOptBSTCost (2 ^ k - 1 + r) + 2 ^ k = k * 2 ^ k + 1 + r * (k + 1) := by
  induction r with
  | zero =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsub : 2 ^ k - 1 + 0 + 1 = 2 ^ k := by omega
    have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by decide : 1 < 2)
    have hb := two_pow_clog_le (2 ^ k - 1 + 0)
    unfold uniformOptBSTCost at *
    rw [hsub, hclog] at hb ⊢
    have hcomm : 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
    omega
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hstep : 2 ^ k - 1 + (r + 1) = (2 ^ k - 1 + r) + 1 := by omega
    rw [hstep, uniformOptBSTCost_succ]
    have hval : (2 ^ k - 1 + r) + 1 = 2 ^ k + r := by omega
    have hlog : Nat.log 2 (2 ^ k + r) = k := by
      refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, ?_⟩
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [hval, hlog]
    have hih := ih (by omega)
    have hmul : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := by ring
    omega

/-- Superadditivity of `uniformOptBSTCost`: combining `m₁` and `m₂` keys costs at least
`OPT(m₁) + OPT(m₂) + min m₁ m₂`. -/
theorem uniformOptBSTCost_add_ge (m₁ m₂ : ℕ) :
    uniformOptBSTCost m₁ + uniformOptBSTCost m₂ + min m₁ m₂ ≤ uniformOptBSTCost (m₁ + m₂) := by
  suffices h : ∀ a b : ℕ, b ≤ a →
      uniformOptBSTCost a + uniformOptBSTCost b + b ≤ uniformOptBSTCost (a + b) by
    rcases le_total m₂ m₁ with hle | hle
    · simpa [min_eq_right hle] using h m₁ m₂ hle
    · have h1 := h m₂ m₁ hle
      rw [Nat.add_comm m₂ m₁] at h1
      rw [min_eq_left hle]
      omega
  intro a b hba
  rw [uniformOptBSTCost_eq_sum_log a, uniformOptBSTCost_eq_sum_log b,
    uniformOptBSTCost_eq_sum_log (a + b), Finset.sum_range_add]
  have hsum_le :
      (∑ j ∈ range b, (Nat.log 2 (j + 1) + 1)) + b ≤
        ∑ j ∈ range b, (Nat.log 2 (a + j + 1) + 1) := by
    have hb_eq : b = ∑ _j ∈ range b, 1 := by simp
    conv_lhs => rhs; rw [hb_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have h2 : 2 * (j + 1) ≤ a + j + 1 := by omega
    have hlog1 : Nat.log 2 (2 * (j + 1)) = Nat.log 2 (j + 1) + 1 := by
      rw [Nat.mul_comm 2 (j + 1), Nat.log_mul_base (by decide : 1 < 2) (by omega)]
    have hmono : Nat.log 2 (2 * (j + 1)) ≤ Nat.log 2 (a + j + 1) :=
      Nat.log_mono_right h2
    omega
  omega

/-- Iterated superadditivity over a finite family: if `g ∈ S` maximizes `f`, then
`∑ OPT(f x) + (∑ f x - f g) ≤ OPT(∑ f x)`. -/
theorem uniformOptBSTCost_sum_ge {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (g : ι) (hg : g ∈ S) (hmax : ∀ x ∈ S, f x ≤ f g) :
    (∑ x ∈ S, uniformOptBSTCost (f x)) + ((∑ x ∈ S, f x) - f g) ≤
      uniformOptBSTCost (∑ x ∈ S, f x) := by
  classical
  have haux : ∀ T : Finset ι, g ∉ T → (∀ x ∈ T, f x ≤ f g) →
      (uniformOptBSTCost (f g) + ∑ x ∈ T, uniformOptBSTCost (f x)) + ∑ x ∈ T, f x ≤
        uniformOptBSTCost (f g + ∑ x ∈ T, f x) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _; simp
    | @insert a T haT ih =>
      intro hg_not hTmax
      have hg_not' : g ∉ T := fun h => hg_not (mem_insert_of_mem h)
      have hih := ih hg_not' (fun x hx => hTmax x (mem_insert_of_mem hx))
      have hfa : f a ≤ f g := hTmax a (mem_insert_self a T)
      have hmin : f a ≤ min (f g + ∑ x ∈ T, f x) (f a) := le_min (by omega) le_rfl
      have hstep := uniformOptBSTCost_add_ge (f g + ∑ x ∈ T, f x) (f a)
      rw [Finset.sum_insert haT, Finset.sum_insert haT]
      have heq : f g + (f a + ∑ x ∈ T, f x) = (f g + ∑ x ∈ T, f x) + f a := by ring
      rw [heq]
      omega
  have hdecomp : S = insert g (S.erase g) := (insert_erase hg).symm
  have h1 := haux (S.erase g) (notMem_erase g S) (fun x hx => hmax x (mem_of_mem_erase hx))
  rw [hdecomp, Finset.sum_insert (notMem_erase g S), Finset.sum_insert (notMem_erase g S)]
  omega

/-! ## Tail-Sum Lower Bound and Equality Characterization -/

private theorem sum_eq_tail_sum {α : Type*} (S : Finset α) (L : α → ℕ)
    (M : ℕ) (hM : ∀ x ∈ S, L x ≤ M) :
    ∑ x ∈ S, L x = ∑ t ∈ range M, (S.filter fun x => t < L x).card := by
  have hstep : ∑ x ∈ S, L x = ∑ x ∈ S, ∑ t ∈ range M, (if t < L x then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcard : (∑ t ∈ range M, if t < L x then 1 else 0) = ((range M).filter (· < L x)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard]
    have hfilt : (range M).filter (· < L x) = range (L x) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hM x hx
      omega
    rw [hfilt, card_range]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

private theorem card_filter_lt_eq_sub {α : Type*} (S : Finset α)
    (L : α → ℕ) (t : ℕ) :
    (S.filter fun x => t < L x).card + (S.filter fun x => L x ≤ t).card = S.card := by
  classical
  have hdisj : Disjoint (S.filter fun x => t < L x) (S.filter fun x => L x ≤ t) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hunion : (S.filter fun x => t < L x) ∪ (S.filter fun x => L x ≤ t) = S := by
    ext x; simp only [mem_union, mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; by_cases h : t < L x
      · left; exact ⟨hx, h⟩
      · right; exact ⟨hx, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any assignment `L : α → ℕ` on a finite set `S` satisfying the binary-tree cumulative level
capacity bound `|{x ∈ S : L x ≤ t}| ≤ 2^t - 1` has total depth at least `OPT(|S|)`. -/
theorem uniformOptBSTCost_le_of_cumcap {α : Type*} (S : Finset α) (L : α → ℕ)
    (hcap : ∀ t : ℕ, (S.filter fun x => L x ≤ t).card ≤ 2 ^ t - 1) :
    uniformOptBSTCost S.card ≤ ∑ x ∈ S, L x := by
  set c := Nat.clog 2 (S.card + 1)
  let M := max c (S.sup L)
  have hM : ∀ x ∈ S, L x ≤ M := fun x hx => le_trans (Finset.le_sup hx) (le_max_right _ _)
  rw [uniformOptBSTCost_eq_tail_sum, sum_eq_tail_sum S L M hM]
  have hsub : range c ⊆ range M := range_mono (le_max_left _ _)
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset (f := fun t => (S.filter fun x => t < L x).card) hsub)
  refine Finset.sum_le_sum fun t ht => ?_
  have hpart := card_filter_lt_eq_sub S L t
  have hc := hcap t
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  omega

/-- Equality characterization for `uniformOptBSTCost_le_of_cumcap`: `∑_{x ∈ S} L x = OPT(|S|)`
iff all levels `t < ⌈log₂(|S| + 1)⌉` are completely full (`|{x ∈ S : L x ≤ t}| = 2^t - 1`) and
every `x ∈ S` lies at depth `≤ ⌈log₂(|S| + 1)⌉`. -/
theorem sum_eq_uniformOptBSTCost_iff {α : Type*} (S : Finset α) (L : α → ℕ)
    (hcap : ∀ t : ℕ, (S.filter fun x => L x ≤ t).card ≤ 2 ^ t - 1) :
    (∑ x ∈ S, L x = uniformOptBSTCost S.card) ↔
      (∀ t < Nat.clog 2 (S.card + 1), (S.filter fun x => L x ≤ t).card = 2 ^ t - 1) ∧
      (∀ x ∈ S, L x ≤ Nat.clog 2 (S.card + 1)) := by
  classical
  set c := Nat.clog 2 (S.card + 1) with hc_def
  let M := max c (S.sup L)
  have hM : ∀ x ∈ S, L x ≤ M := fun x hx => le_trans (Finset.le_sup hx) (le_max_right _ _)
  have hterm : ∀ t ∈ range c, S.card + 1 - 2 ^ t ≤ (S.filter fun x => t < L x).card := by
    intro t _
    have hpart := card_filter_lt_eq_sub S L t
    have hc := hcap t
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    omega
  constructor
  · intro heq
    rw [uniformOptBSTCost_eq_tail_sum, ← hc_def, sum_eq_tail_sum S L M hM] at heq
    have hsplit : ∑ t ∈ range M, (S.filter fun x => t < L x).card =
        (∑ t ∈ range c, (S.filter fun x => t < L x).card) +
        ∑ t ∈ (range M \ range c), (S.filter fun x => t < L x).card := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (range_mono (le_max_left c (S.sup L)))]
    rw [hsplit] at heq
    have hlow := Finset.sum_le_sum hterm
    have hlow_eq :
        ∑ t ∈ range c, (S.filter fun x => t < L x).card =
          ∑ t ∈ range c, (S.card + 1 - 2 ^ t) := by omega
    have htail_zero : ∑ t ∈ (range M \ range c), (S.filter fun x => t < L x).card = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro t ht
      have hterm_eq : (S.filter fun x => t < L x).card = S.card + 1 - 2 ^ t := by
        by_contra hne
        have hgt : S.card + 1 - 2 ^ t < (S.filter fun x => t < L x).card :=
          lt_of_le_of_ne (hterm t (mem_range.2 ht)) (Ne.symm hne)
        have hstrict :
            ∑ u ∈ range c, (S.card + 1 - 2 ^ u) <
              ∑ u ∈ range c, (S.filter fun x => u < L x).card :=
          Finset.sum_lt_sum hterm ⟨t, mem_range.2 ht, hgt⟩
        omega
      have hpart := card_filter_lt_eq_sub S L t
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      have h2le : 2 ^ t ≤ S.card := by
        by_contra hge
        have hc' : Nat.clog 2 (S.card + 1) ≤ t :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
        omega
      omega
    · intro x hx
      by_contra hgt
      push Not at hgt
      have hc_lt_M : c < M := lt_of_lt_of_le hgt (hM x hx)
      have hmem : c ∈ range M \ range c :=
        mem_sdiff.2 ⟨mem_range.2 hc_lt_M, by simp⟩
      have hzero : (S.filter fun y => c < L y).card = 0 :=
        Finset.sum_eq_zero_iff.1 htail_zero c hmem
      have hpos : 0 < (S.filter fun y => c < L y).card :=
        Finset.card_pos.2 ⟨x, mem_filter.2 ⟨hx, hgt⟩⟩
      omega
  · rintro ⟨hfull, hmax⟩
    rw [uniformOptBSTCost_eq_tail_sum, sum_eq_tail_sum S L c hmax]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hpart := card_filter_lt_eq_sub S L t
    have hf := hfull t (mem_range.1 ht)
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    have h2le : 2 ^ t ≤ S.card := by
      have ht' := mem_range.1 ht
      by_contra hge
      have hc' : Nat.clog 2 (S.card + 1) ≤ t :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
      omega
    omega

/-! ## Constructive Optimal Complete BST and Proof of Equation (2) -/

/-- Constructive complete BST on keys `lo + 1, …, hi` achieving `uniformOptBSTCost (hi - lo)`. -/
def buildCompleteBST (lo hi : ℕ) : BinaryTree ℕ :=
  if h : lo < hi then
    let n := hi - lo
    let d := Nat.log 2 n
    let leftSize :=
      if d = 0 then 0
      else (2 ^ (d - 1) - 1) + min (n - (2 ^ d - 1)) (2 ^ (d - 1))
    let r := lo + leftSize + 1
    .node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)
  else
    .nil
termination_by hi - lo
decreasing_by
  · change (lo + leftSize + 1 - 1) - lo < hi - lo
    have hleft_lt : leftSize < n := by
      by_cases hd0 : d = 0
      · simp only [leftSize, hd0, ↓reduceDIte]; omega
      · have hpow : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hpow2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          omega
        have hpos' : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow (d - 1) 2 (by decide)
        simp only [leftSize, hd0, ↓reduceDIte]; omega
    omega
  · omega

private theorem buildCompleteBST_spec :
    ∀ k lo hi : ℕ, hi - lo = k → lo ≤ hi →
      IsBST lo hi (buildCompleteBST lo hi) ∧
      ∑ x ∈ Ioc lo hi, searchVisits x (buildCompleteBST lo hi) = uniformOptBSTCost (hi - lo) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro lo hi hk hle
    rw [buildCompleteBST]
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt]
      set n := hi - lo
      set d := Nat.log 2 n
      set leftSize :=
        if d = 0 then 0
        else (2 ^ (d - 1) - 1) + min (n - (2 ^ d - 1)) (2 ^ (d - 1))
      set r := lo + leftSize + 1
      have hleft_lt : leftSize < n := by
        by_cases hd0 : d = 0
        · simp only [leftSize, hd0, ↓reduceIte]; omega
        · have hpow : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
          have hpow2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
            have : d = (d - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
            omega
          have hpos' : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow (d - 1) 2 (by decide)
          simp only [leftSize, hd0, ↓reduceIte]; omega
      have hlo_r : lo < r := by omega
      have hr_hi : r ≤ hi := by omega
      obtain ⟨hbl, hcl⟩ := ih (r - 1 - lo) (by omega) lo (r - 1) rfl (by omega)
      obtain ⟨hbr, hcr⟩ := ih (hi - r) (by omega) r hi rfl (by omega)
      refine ⟨.node hlo_r hr_hi hbl hbr, ?_⟩
      have hpart : Ioc lo hi = Ioc lo (r - 1) ∪ ({r} ∪ Ioc r hi) := by
        ext x; simp only [mem_Ioc, mem_union, mem_singleton]; omega
      have hdisj1 : Disjoint (Ioc lo (r - 1)) ({r} ∪ Ioc r hi) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Ioc, mem_union, mem_singleton] at hx1 hx2
        omega
      have hdisj2 : Disjoint ({r} : Finset ℕ) (Ioc r hi) := by
        rw [Finset.disjoint_singleton_left, mem_Ioc]; omega
      rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hsum_l :
          ∑ x ∈ Ioc lo (r - 1),
              searchVisits x (.node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)) =
            (r - 1 - lo) + ∑ x ∈ Ioc lo (r - 1), searchVisits x (buildCompleteBST lo (r - 1)) := by
        have h1 : ∀ x ∈ Ioc lo (r - 1),
            searchVisits x (.node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)) =
              1 + searchVisits x (buildCompleteBST lo (r - 1)) := by
          intro x hx
          rw [mem_Ioc] at hx
          simp only [searchVisits, ite_eq_left (by omega : x < r)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
      have hsum_r :
          ∑ x ∈ Ioc r hi,
              searchVisits x (.node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)) =
            (hi - r) + ∑ x ∈ Ioc r hi, searchVisits x (buildCompleteBST r hi) := by
        have h1 : ∀ x ∈ Ioc r hi,
            searchVisits x (.node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)) =
              1 + searchVisits x (buildCompleteBST r hi) := by
          intro x hx
          rw [mem_Ioc] at hx
          simp only [searchVisits, ite_eq_right (by omega : ¬ x < r),
            ite_eq_left (by omega : r < x)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
      have hroot :
          searchVisits r (.node r (buildCompleteBST lo (r - 1)) (buildCompleteBST r hi)) = 1 := by
        simp [searchVisits]
      rw [hsum_l, hsum_r, hroot, hcl, hcr]
      by_cases hd0 : d = 0
      · have hn1 : n = 1 := by
          have hlt2 : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
          rw [hd0] at hlt2; omega
        have hl0 : r - 1 - lo = 0 := by simp only [r, leftSize, hd0, ↓reduceIte]; omega
        have hr0 : hi - r = 0 := by simp only [r, leftSize, hd0, ↓reduceIte]; omega
        rw [hl0, hr0, hn1]
        decide
      · have hpow : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hlt2 : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        have hpow2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          omega
        have hpow3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        have hpos' : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow (d - 1) 2 (by decide)
        set rem := n - (2 ^ d - 1)
        set r1 := min rem (2 ^ (d - 1))
        set r2 := rem - r1
        have hrem_le : rem ≤ 2 ^ d := by omega
        have hr1_le : r1 ≤ 2 ^ (d - 1) := min_le_right _ _
        have hr2_le : r2 ≤ 2 ^ (d - 1) := by omega
        have hl_eq : r - 1 - lo = 2 ^ (d - 1) - 1 + r1 := by
          simp only [r, leftSize, hd0, ↓reduceIte, rem, r1]; omega
        have hr_eq : hi - r = 2 ^ (d - 1) - 1 + r2 := by
          simp only [r, leftSize, hd0, ↓reduceIte, rem, r1, r2]; omega
        have hn_eq : n = 2 ^ d - 1 + rem := by omega
        have h1 := uniformOptBSTCost_base_add (d - 1) r1 hr1_le
        have h2 := uniformOptBSTCost_base_add (d - 1) r2 hr2_le
        have h3 := uniformOptBSTCost_base_add d rem hrem_le
        rw [hl_eq, hr_eq, hn_eq]
        have hdm1 : (d - 1) + 1 = d := by omega
        rw [hdm1] at h1 h2
        have hmul_sum : (d - 1) * 2 ^ (d - 1) + (d - 1) * 2 ^ (d - 1) + 2 ^ d = d * 2 ^ d := by
          have : (d - 1) * 2 ^ (d - 1) + (d - 1) * 2 ^ (d - 1) = (d - 1) * 2 ^ d := by
            rw [hpow2]; ring
          rw [this]
          have : d * 2 ^ d = (d - 1) * 2 ^ d + 2 ^ d := by
            calc
              d * 2 ^ d = (d - 1 + 1) * 2 ^ d := by rw [hdm1]
              _ = (d - 1) * 2 ^ d + 2 ^ d := by ring
          omega
        have hrem_mul : r1 * d + r2 * d + rem = rem * (d + 1) := by
          have : r1 + r2 = rem := by omega
          calc
            r1 * d + r2 * d + rem = (r1 + r2) * d + rem := by ring
            _ = rem * d + rem := by rw [this]
            _ = rem * (d + 1) := by ring
        omega
    · rw [dite_eq_right hlt]
      have heq : hi = lo := by omega
      subst heq
      simp [IsBST.nil, uniformOptBSTCost_zero]

/-- `buildCompleteBST lo hi` is a valid BST on `(lo, hi]` whenever `lo ≤ hi`. -/
theorem buildCompleteBST_isBST {lo hi : ℕ} (h : lo ≤ hi) :
    IsBST lo hi (buildCompleteBST lo hi) :=
  (buildCompleteBST_spec (hi - lo) lo hi rfl h).1

/-- `buildCompleteBST lo hi` achieves exact total depth `uniformOptBSTCost (hi - lo)`. -/
theorem buildCompleteBST_cost {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ x ∈ Ioc lo hi, searchVisits x (buildCompleteBST lo hi) = uniformOptBSTCost (hi - lo) :=
  (buildCompleteBST_spec (hi - lo) lo hi rfl h).2

/-- Cumulative level-capacity bound for any `IsBST lo hi t`: at most `2^k - 1` keys have
`searchVisits x t ≤ k`. -/
theorem card_searchVisits_le_two_pow_sub_one {lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (k : ℕ) :
    ((Ioc lo hi).filter fun x => searchVisits x t ≤ k).card ≤ 2 ^ k - 1 := by
  induction k with
  | zero =>
    have hempty : ((Ioc lo hi).filter fun x => searchVisits x t ≤ 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx
      rw [mem_Ioc] at hx
      have h1 := (searchVisits_bounds_of_isBST ht hx.1 hx.2).1
      omega
    rw [hempty, card_empty]; omega
  | succ k ih =>
    have hsplit : ((Ioc lo hi).filter fun x => searchVisits x t ≤ k + 1) =
        ((Ioc lo hi).filter fun x => searchVisits x t ≤ k) ∪
        ((Ioc lo hi).filter fun x => searchVisits x t = k + 1) := by
      ext x; simp only [mem_filter, mem_union]; constructor
      · rintro ⟨hx, hle⟩; by_cases h : searchVisits x t ≤ k
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by omega⟩
    rw [hsplit]
    have hu := card_union_le ((Ioc lo hi).filter fun x => searchVisits x t ≤ k)
      ((Ioc lo hi).filter fun x => searchVisits x t = k + 1)
    have hlev := card_searchVisits_eq_le ht (k + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hlev
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- **Equation (2)** (`\label{eq:opt.bound}`, `main.tex:586-589`): `uniformOptBSTCost m` equals the
exact optimal BST cost `optBSTCostNat (fun _ : Fin m => 1)` for `m` unit-weight keys. -/
theorem uniformOptBSTCost_eq_optBSTCostNat (m : ℕ) :
    uniformOptBSTCost m = optBSTCostNat (fun _ : Fin m => 1) := by
  apply le_antisymm
  · let t := optBSTTreeNat (fun _ : Fin m => 1)
    have ht : IsBST 0 m t := isBST_optBSTTreeNat _
    rw [← bstCostNat_optBSTTreeNat (fun _ : Fin m => 1)]
    have hsum : bstCostNat (bstLevelVec m t) (fun _ : Fin m => 1) =
        ∑ x ∈ Ioc 0 m, searchVisits x t := by
      rw [bstCostNat_bstLevelVec_eq_sum]
      refine Finset.sum_bij (fun i _ => i.1 + 1)
        (fun i _ => mem_Ioc.2 ⟨Nat.succ_pos _, i.2⟩)
        (fun a _ b _ h => Fin.ext (Nat.succ.inj h))
        (fun x hx => by
          rw [mem_Ioc] at hx
          exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp; omega⟩)
        (fun _ _ => by simp)
    rw [hsum]
    simpa [Nat.card_Ioc] using
      uniformOptBSTCost_le_of_cumcap (Ioc 0 m) (fun x => searchVisits x t)
        (card_searchVisits_le_two_pow_sub_one ht)
  · have ht := buildCompleteBST_isBST (Nat.zero_le m)
    have hc := buildCompleteBST_cost (Nat.zero_le m)
    have hcost : bstCostNat (bstLevelVec m (buildCompleteBST 0 m)) (fun _ : Fin m => 1) =
        ∑ x ∈ Ioc 0 m, searchVisits x (buildCompleteBST 0 m) := by
      rw [bstCostNat_bstLevelVec_eq_sum]
      refine Finset.sum_bij (fun i _ => i.1 + 1)
        (fun i _ => mem_Ioc.2 ⟨Nat.succ_pos _, i.2⟩)
        (fun a _ b _ h => Fin.ext (Nat.succ.inj h))
        (fun x hx => by
          rw [mem_Ioc] at hx
          exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp; omega⟩)
        (fun _ _ => by simp)
    have hopt := optBSTCostNat_le_bstCostNat (fun _ : Fin m => 1) ht
    rw [hcost, hc, Nat.sub_zero] at hopt
    exact hopt

/-! ## Binary-String Scenarios, Regrets, and Definition 11 -/

/-- Number `a` of `0`-keys (`false`) in binary string `s`. -/
@[expose] def countZeros (s : List Bool) : ℕ := s.count false

/-- `countZeros s` counts occurrences of `false` in `s`. -/
theorem countZeros_eq_count (s : List Bool) : countZeros s = s.count false := rfl

/-- Number `b` of `1`-keys (`true`) in binary string `s`. -/
@[expose] def countOnes (s : List Bool) : ℕ := s.count true

/-- `countOnes s` counts occurrences of `true` in `s`. -/
theorem countOnes_eq_count (s : List Bool) : countOnes s = s.count true := rfl

/-- Every key in `s` is either a `0`-key or a `1`-key: `a + b = s.length`. -/
theorem countZeros_add_countOnes (s : List Bool) :
    countZeros s + countOnes s = s.length := by
  induction s with
  | nil => simp [countZeros, countOnes]
  | cons b s ih =>
    cases b <;> simp [countZeros, countOnes] at ih ⊢ <;> omega

/-- Number of scenario-`b` keys in 1-based subinterval `(lo, hi]` of `s`. -/
@[expose] def subCount (b : Bool) (s : List Bool) (lo hi : ℕ) : ℕ :=
  ((Ioc lo hi).filter fun x => s.getD (x - 1) (!b) = b).card

/-- Filtered-cardinality representation of `subCount`. -/
theorem subCount_eq_card (b : Bool) (s : List Bool) (lo hi : ℕ) :
    subCount b s lo hi = ((Ioc lo hi).filter fun x => s.getD (x - 1) (!b) = b).card :=
  rfl

/-- Total access cost of scenario-`b` keys in subinterval `(lo, hi]` under tree `t`. -/
@[expose] def subCost (b : Bool) (s : List Bool) (lo hi : ℕ) (t : BinaryTree ℕ) : ℕ :=
  ∑ x ∈ Ioc lo hi, if s.getD (x - 1) (!b) = b then searchVisits x t else 0

/-- Sum representation of `subCost`. -/
theorem subCost_eq_sum (b : Bool) (s : List Bool) (lo hi : ℕ) (t : BinaryTree ℕ) :
    subCost b s lo hi t =
      ∑ x ∈ Ioc lo hi, if s.getD (x - 1) (!b) = b then searchVisits x t else 0 :=
  rfl

/-- Regret of scenario-`b` keys in subinterval `(lo, hi]` under tree `t`. -/
@[expose] def subRegret (b : Bool) (s : List Bool) (lo hi : ℕ) (t : BinaryTree ℕ) : ℕ :=
  subCost b s lo hi t - uniformOptBSTCost (subCount b s lo hi)

/-- Difference representation of `subRegret`. -/
theorem subRegret_eq_sub (b : Bool) (s : List Bool) (lo hi : ℕ) (t : BinaryTree ℕ) :
    subRegret b s lo hi t = subCost b s lo hi t - uniformOptBSTCost (subCount b s lo hi) :=
  rfl

/-- Every empty subinterval `(a, a]` has zero `subRegret`. -/
theorem subRegret_self (b : Bool) (s : List Bool) (a : ℕ) (t : BinaryTree ℕ) :
    subRegret b s a a t = 0 := by
  simp [subRegret, subCost, subCount, uniformOptBSTCost_zero]

/-- Unit frequency vector for `0`-keys in `s`. -/
@[expose] def zeroFreq (s : List Bool) (i : Fin s.length) : ℕ :=
  if s[i.1] then 0 else 1

/-- Unit frequency vector for `1`-keys in `s`. -/
@[expose] def oneFreq (s : List Bool) (i : Fin s.length) : ℕ :=
  if s[i.1] then 1 else 0

/-- Total `0`-cost of BST `t` on binary string `s` (`main.tex:581`). -/
@[expose] def zeroCost (s : List Bool) (t : BinaryTree ℕ) : ℕ :=
  bstCostNat (bstLevelVec s.length t) (zeroFreq s)

/-- Total `1`-cost of BST `t` on binary string `s` (`main.tex:581`). -/
@[expose] def oneCost (s : List Bool) (t : BinaryTree ℕ) : ℕ :=
  bstCostNat (bstLevelVec s.length t) (oneFreq s)

/-- `0`-regret of BST `t` on binary string `s`: `zeroCost s t - OPT(a)` (`main.tex:591`). -/
@[expose] def zeroRegret (s : List Bool) (t : BinaryTree ℕ) : ℕ :=
  zeroCost s t - uniformOptBSTCost (countZeros s)

/-- Difference representation of `zeroRegret`. -/
theorem zeroRegret_eq_sub (s : List Bool) (t : BinaryTree ℕ) :
    zeroRegret s t = zeroCost s t - uniformOptBSTCost (countZeros s) :=
  rfl

/-- `1`-regret of BST `t` on binary string `s`: `oneCost s t - OPT(b)` (`main.tex:591`). -/
@[expose] def oneRegret (s : List Bool) (t : BinaryTree ℕ) : ℕ :=
  oneCost s t - uniformOptBSTCost (countOnes s)

/-- Difference representation of `oneRegret`. -/
theorem oneRegret_eq_sub (s : List Bool) (t : BinaryTree ℕ) :
    oneRegret s t = oneCost s t - uniformOptBSTCost (countOnes s) :=
  rfl

/-- Helper lemma reducing `List.getD` at an in-bounds index to `getElem`. -/
theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem subCount_full_eq_count (b : Bool) (s : List Bool) :
    subCount b s 0 s.length = s.count b := by
  unfold subCount
  have h1 : ((Ioc 0 s.length).filter fun x => s.getD (x - 1) (!b) = b).card =
      ((univ : Finset (Fin s.length)).filter fun i => s[i.1] = b).card := by
    refine Finset.card_bij (fun x hx => ⟨x - 1, by
      have := (mem_Ioc.1 (mem_filter.1 hx).1); omega⟩)
      (fun x hx => by
        rw [mem_filter] at hx ⊢
        have hio := mem_Ioc.1 hx.1
        refine ⟨mem_univ _, ?_⟩
        have hg := list_getD_eq_getElem s (x - 1) (!b) (by omega)
        exact hg ▸ hx.2)
      (fun x1 hx1 x2 hx2 h => by
        have h1 := mem_Ioc.1 (mem_filter.1 hx1).1
        have h2 := mem_Ioc.1 (mem_filter.1 hx2).1
        have := congrArg Fin.val h; dsimp at this; omega)
      (fun i hi => by
        rw [mem_filter] at hi
        refine ⟨i.1 + 1, mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.succ_pos _, i.2⟩, ?_⟩,
          Fin.ext (Nat.add_sub_cancel i.1 1)⟩
        rw [Nat.add_sub_cancel, list_getD_eq_getElem s i.1 (!b) i.2]
        exact hi.2)
  rw [h1]
  clear h1
  induction s with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons]
    have hsplit : ((univ : Finset (Fin (a :: l).length)).filter fun i => (a :: l)[i.1] = b).card =
        (if a = b then 1 else 0) +
        ((univ : Finset (Fin l.length)).filter fun i => l[i.1] = b).card := by
      have hsum1 :
          ((univ : Finset (Fin (a :: l).length)).filter fun i => (a :: l)[i.1] = b).card =
            ∑ i : Fin (l.length + 1), if (a :: l)[i.1] = b then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        rfl
      have hsum2 :
          ((univ : Finset (Fin l.length)).filter fun i => l[i.1] = b).card =
            ∑ i : Fin l.length, if l[i.1] = b then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hsum1, hsum2, Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih]
    cases a <;> cases b <;> simp <;> omega

/-- Full-string `subCount false` equals `countZeros`. -/
theorem subCount_false_full (s : List Bool) : subCount false s 0 s.length = countZeros s :=
  subCount_full_eq_count false s

/-- Full-string `subCount true` equals `countOnes`. -/
theorem subCount_true_full (s : List Bool) : subCount true s 0 s.length = countOnes s :=
  subCount_full_eq_count true s

/-- Full-string `subCost false` equals `zeroCost`. -/
theorem subCost_false_full (s : List Bool) (t : BinaryTree ℕ) :
    subCost false s 0 s.length t = zeroCost s t := by
  unfold subCost zeroCost
  rw [bstCostNat_bstLevelVec_eq_sum]
  unfold zeroFreq
  symm
  refine Finset.sum_bij (fun i _ => i.1 + 1)
    (fun i _ => mem_Ioc.2 ⟨Nat.succ_pos _, i.2⟩)
    (fun a _ b _ h => Fin.ext (Nat.succ.inj h))
    (fun x hx => by rw [mem_Ioc] at hx; exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp; omega⟩)
    (fun i _ => by
      simp only [Nat.add_sub_cancel, Bool.not_false]
      rw [list_getD_eq_getElem s i.1 true i.2]
      cases s[i.1] <;> simp)

/-- Full-string `subCost true` equals `oneCost`. -/
theorem subCost_true_full (s : List Bool) (t : BinaryTree ℕ) :
    subCost true s 0 s.length t = oneCost s t := by
  unfold subCost oneCost
  rw [bstCostNat_bstLevelVec_eq_sum]
  unfold oneFreq
  symm
  refine Finset.sum_bij (fun i _ => i.1 + 1)
    (fun i _ => mem_Ioc.2 ⟨Nat.succ_pos _, i.2⟩)
    (fun a _ b _ h => Fin.ext (Nat.succ.inj h))
    (fun x hx => by rw [mem_Ioc] at hx; exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp; omega⟩)
    (fun i _ => by
      simp only [Nat.add_sub_cancel, Bool.not_true]
      rw [list_getD_eq_getElem s i.1 false i.2]
      cases s[i.1] <;> simp)

/-- Full-string `subRegret false` equals `zeroRegret`. -/
theorem subRegret_false_full (s : List Bool) (t : BinaryTree ℕ) :
    subRegret false s 0 s.length t = zeroRegret s t := by
  rw [subRegret, subCost_false_full, subCount_false_full, zeroRegret]

/-- Full-string `subRegret true` equals `oneRegret`. -/
theorem subRegret_true_full (s : List Bool) (t : BinaryTree ℕ) :
    subRegret true s 0 s.length t = oneRegret s t := by
  rw [subRegret, subCost_true_full, subCount_true_full, oneRegret]

/-- For every BST `t` on `(lo, hi]`, the scenario-`b` cost is at least `OPT(subCount b s lo hi)`. -/
theorem uniformOptBSTCost_le_subCost {lo hi : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (b : Bool) (s : List Bool) :
    uniformOptBSTCost (subCount b s lo hi) ≤ subCost b s lo hi t := by
  let S := (Ioc lo hi).filter fun x => s.getD (x - 1) (!b) = b
  have hcost : subCost b s lo hi t = ∑ x ∈ S, searchVisits x t := by
    unfold subCost
    rw [Finset.sum_filter]
  rw [hcost]
  refine uniformOptBSTCost_le_of_cumcap S (fun x => searchVisits x t) fun k => ?_
  have hsub : (S.filter fun x => searchVisits x t ≤ k) ⊆
      ((Ioc lo hi).filter fun x => searchVisits x t ≤ k) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨(mem_filter.1 hx.1).1, hx.2⟩
  exact (card_le_card hsub).trans (card_searchVisits_le_two_pow_sub_one ht k)

/-- Every BST on `s` has `zeroCost s t ≥ OPT(a)` (`main.tex:591`). -/
theorem uniformOptBSTCost_le_zeroCost (s : List Bool) {t : BinaryTree ℕ}
    (ht : IsBST 0 s.length t) :
    uniformOptBSTCost (countZeros s) ≤ zeroCost s t := by
  rw [← subCount_false_full, ← subCost_false_full]
  exact uniformOptBSTCost_le_subCost ht false s

/-- Every BST on `s` has `oneCost s t ≥ OPT(b)` (`main.tex:591`). -/
theorem uniformOptBSTCost_le_oneCost (s : List Bool) {t : BinaryTree ℕ}
    (ht : IsBST 0 s.length t) :
    uniformOptBSTCost (countOnes s) ≤ oneCost s t := by
  rw [← subCount_true_full, ← subCost_true_full]
  exact uniformOptBSTCost_le_subCost ht true s

/-- **Definition 11** (`\label{def:fairness}`, `main.tex:593-596`): a BST `t` for binary string `s`
is `(α, β)`-fair if it has `0`-regret `α` and `1`-regret `β`. -/
@[expose] def IsFair (s : List Bool) (α β : ℕ) (t : BinaryTree ℕ) : Prop :=
  IsBST 0 s.length t ∧ zeroRegret s t = α ∧ oneRegret s t = β

/-- `(α, β)` is a regret point of `s` if some BST for `s` is `(α, β)`-fair. -/
@[expose] def RegretPoint (s : List Bool) (p : ℕ × ℕ) : Prop :=
  ∃ t : BinaryTree ℕ, IsFair s p.1 p.2 t

/-- Pareto dominance between regret points (`main.tex:605`): `p` dominates `q` iff `p.1 ≤ q.1`,
`p.2 ≤ q.2`, and at least one inequality is strict (`p ≠ q`). -/
@[expose] def Dominates (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

/-- The Pareto frontier of `s` consists of all undominated regret points (`main.tex:605`). -/
@[expose] def ParetoFront (s : List Bool) (p : ℕ × ℕ) : Prop :=
  RegretPoint s p ∧ ∀ q : ℕ × ℕ, RegretPoint s q → ¬ Dominates q p

/-- Counterexample witness on `s = 0001` (`[false, false, false, true]`): under literal exact
equality `zeroRegret = α` (`main.tex:594-595`), the minimum achievable `1`-regret takes values
`(2, 1, 2, 0)` for `α = 0, 1, 2, 3`, so exact `f(s, α)` is not non-increasing in `α` (contrary to
`main.tex:610`), whereas the `0`-regret `≤ α` formulation used in the DP (`main.tex:702`) is
antitone and yields the exact Pareto frontier. -/
theorem exact_fair_not_antitone :
    let s : List Bool := [false, false, false, true]
    (∃ t, IsFair s 0 2 t) ∧
    (∃ t, IsFair s 1 1 t) ∧
    (∀ t, IsBST 0 4 t → zeroRegret s t = 2 → 2 ≤ oneRegret s t) ∧
    (∃ t, IsFair s 3 0 t) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(0, 2)`: root `2`, left `1`, right `3` → right `4`.
    refine ⟨.node 2 (.node 1 .nil .nil) (.node 3 .nil (.node 4 .nil .nil)), ?_, ?_, ?_⟩
    · change IsBST 0 4 _
      exact .node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1))
        (.node (by omega) (by omega) (.nil 2) (.node (by omega) (by omega) (.nil 3) (.nil 4)))
    · decide
    · decide
  · -- `(1, 1)`: root `3`, left `2` → left `1`, right `4`.
    refine ⟨.node 3 (.node 2 (.node 1 .nil .nil) .nil) (.node 4 .nil .nil), ?_, ?_, ?_⟩
    · change IsBST 0 4 _
      exact .node (by omega) (by omega)
        (.node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1)) (.nil 2))
        (.node (by omega) (by omega) (.nil 3) (.nil 4))
    · decide
    · decide
  · -- Any BST on `0001` with `zeroRegret = 2` has `oneRegret ≥ 2`.
    intro t ht hz
    have h4 : searchVisits 4 t ≠ 1 ∧ searchVisits 4 t ≠ 2 := by
      cases ht with
      | @node _ _ r l rTree hlo hhi hl hr =>
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · -- `r = 1`: `l = .nil`, `rTree` is `IsBST 1 4`.
          cases hl with
          | nil =>
            cases hr with
            | @node _ _ r2 l2 r2Tree hlo2 hhi2 hl2 hr2 =>
              have hr2_c : r2 = 2 ∨ r2 = 3 ∨ r2 = 4 := by omega
              rcases hr2_c with rfl | rfl | rfl
              · -- `r2 = 2`: `4` is at depth `≥ 3`!
                have h4_ge : 1 ≤ searchVisits 4 r2Tree :=
                  (searchVisits_bounds_of_isBST hr2 (by omega) (by omega)).1
                simp only [searchVisits, show ¬ (4 : ℕ) < 1 by omega, show (1 : ℕ) < 4 by omega,
                  show ¬ (4 : ℕ) < 2 by omega, show (2 : ℕ) < 4 by omega, ↓reduceIte]
                omega
              · -- `r2 = 3`: `4` is at depth `≥ 3`!
                have h4_ge : 1 ≤ searchVisits 4 r2Tree :=
                  (searchVisits_bounds_of_isBST hr2 (by omega) (by omega)).1
                simp only [searchVisits, show ¬ (4 : ℕ) < 1 by omega, show (1 : ℕ) < 4 by omega,
                  show ¬ (4 : ℕ) < 3 by omega, show (3 : ℕ) < 4 by omega, ↓reduceIte]
                omega
              · -- `r2 = 4`: `l2` is `IsBST 1 3` (`2` keys), so `zeroCost ≥ 1 + (3 + 4) = 8`,
                -- contradicting `zeroRegret = 2` (which requires `zeroCost = 7`).
                have hsum23 : 3 ≤ searchVisits 2 l2 + searchVisits 3 l2 := by
                  have hcap := uniformOptBSTCost_le_of_cumcap (Ioc 1 3)
                    (fun x => searchVisits x l2) (card_searchVisits_le_two_pow_sub_one hl2)
                  have hio : Ioc 1 3 = {2, 3} := by decide
                  have hu2 : uniformOptBSTCost 2 = 3 := by decide
                  rw [hio] at hcap
                  simpa [hu2] using hcap
                have hzc : zeroCost [false, false, false, true]
                    (.node 1 .nil (.node 4 l2 r2Tree)) =
                    1 + (2 + searchVisits 2 l2) + (2 + searchVisits 3 l2) := by
                  simp [zeroCost, bstCostNat_bstLevelVec_eq_sum, zeroFreq, Fin.sum_univ_four,
                    searchVisits]
                  omega
                have hzr : zeroRegret [false, false, false, true]
                    (.node 1 .nil (.node 4 l2 r2Tree)) =
                    zeroCost [false, false, false, true]
                      (.node 1 .nil (.node 4 l2 r2Tree)) - 5 := rfl
                omega
          | node h1 _ _ _ => omega
        · -- `r = 2`: `l` is `IsBST 0 1` (`1` at depth 2), `rTree` is `IsBST 2 4` (`{3, 4}`),
          -- so `3` has depth `2` or `3` → `zeroCost ∈ {5, 6}`, contradicting `zeroRegret = 2`.
          have h1v : searchVisits 1 l = 1 := by
            cases hl with
            | @node _ _ r1 l1 r1T h1 h2 _ _ =>
              have : r1 = 1 := by omega
              subst this; simp [searchVisits]
          have h3v : searchVisits 3 rTree ≤ 2 :=
            (searchVisits_bounds_of_isBST hr (by omega) (by omega)).2
          have hzc : zeroCost [false, false, false, true] (.node 2 l rTree) =
              (1 + searchVisits 1 l) + 1 + (1 + searchVisits 3 rTree) := by
            simp [zeroCost, bstCostNat_bstLevelVec_eq_sum, zeroFreq, Fin.sum_univ_four,
              searchVisits]
          have hzr : zeroRegret [false, false, false, true] (.node 2 l rTree) =
              zeroCost [false, false, false, true] (.node 2 l rTree) - 5 := rfl
          omega
        · -- `r = 3`: `l` is `IsBST 0 2` (`{1, 2}` has sum `3`), so `zeroCost = 1 + 2 + 3 = 6`,
          -- contradicting `zeroRegret = 2`.
          have h12 : searchVisits 1 l + searchVisits 2 l = 3 := by
            cases hl with
            | @node _ _ r1 l1 r1T h1 h2 hl1 hr1 =>
              have hr1_c : r1 = 1 ∨ r1 = 2 := by omega
              rcases hr1_c with rfl | rfl
              · cases hr1 with
                | @node _ _ r2 _ _ h3 h4 _ _ =>
                  have : r2 = 2 := by omega
                  subst this; simp [searchVisits]
              · cases hl1 with
                | @node _ _ r2 _ _ h3 h4 _ _ =>
                  have : r2 = 1 := by omega
                  subst this; simp [searchVisits]
          have hzc : zeroCost [false, false, false, true] (.node 3 l rTree) =
              (1 + searchVisits 1 l) + (1 + searchVisits 2 l) + 1 := by
            simp [zeroCost, bstCostNat_bstLevelVec_eq_sum, zeroFreq, Fin.sum_univ_four,
              searchVisits]
          have hzr : zeroRegret [false, false, false, true] (.node 3 l rTree) =
              zeroCost [false, false, false, true] (.node 3 l rTree) - 5 := rfl
          omega
        · -- `r = 4`: `l` is `IsBST 0 3` (`{1, 2, 3}` has sum `≥ 5`), so `zeroCost ≥ 8`,
          -- contradicting `zeroRegret = 2`.
          have h123 : 5 ≤ searchVisits 1 l + searchVisits 2 l + searchVisits 3 l := by
            have hcap := uniformOptBSTCost_le_of_cumcap (Ioc 0 3)
              (fun x => searchVisits x l) (card_searchVisits_le_two_pow_sub_one hl)
            have hio : Ioc 0 3 = {1, 2, 3} := by decide
            have hu3 : uniformOptBSTCost 3 = 5 := by decide
            rw [hio] at hcap
            simpa [hu3, add_assoc] using hcap
          have hzc : zeroCost [false, false, false, true] (.node 4 l rTree) =
              (1 + searchVisits 1 l) + (1 + searchVisits 2 l) + (1 + searchVisits 3 l) := by
            simp [zeroCost, bstCostNat_bstLevelVec_eq_sum, zeroFreq, Fin.sum_univ_four,
              searchVisits]
          have hzr : zeroRegret [false, false, false, true] (.node 4 l rTree) =
              zeroCost [false, false, false, true] (.node 4 l rTree) - 5 := rfl
          omega
    have h4_ge1 : 1 ≤ searchVisits 4 t :=
      (searchVisits_bounds_of_isBST ht (by omega) (by omega)).1
    have hoc : oneCost [false, false, false, true] t = searchVisits 4 t := by
      simp [oneCost, bstCostNat_bstLevelVec_eq_sum, oneFreq, Fin.sum_univ_four]
    have hor : oneRegret [false, false, false, true] t =
        oneCost [false, false, false, true] t - 1 := rfl
    omega
  · -- `(3, 0)`: root `4`, left optimal complete BST on `{1, 2, 3}`.
    refine ⟨.node 4 (.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)) .nil, ?_, ?_, ?_⟩
    · change IsBST 0 4 _
      exact .node (by omega) (by omega)
        (.node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1))
          (.node (by omega) (by omega) (.nil 2) (.nil 3)))
        (.nil 4)
    · decide
    · decide


end Papers.arxiv_2408_11422
