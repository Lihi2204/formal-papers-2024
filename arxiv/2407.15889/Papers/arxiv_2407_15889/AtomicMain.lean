module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15889.AtomicBasic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motor-and-Waterfall Atomic Firing Sequences (`arXiv:2407.15889`)

Formalizes Section 4 (lines 1058–1331) of Ji–Li–Wang (`arXiv:2407.15889`) under standard Lean
axioms on `Digraph`: `AtomicVertex`, `atomicGraph` (outdegrees & strong connectivity),
`atomicInit` & `prefixOnes`, explicit `0..s.length` parallel-orbit invariance (`0` preperiod,
minimal period `s.length`, firing sequence `s`), Theorem 4.6 (`\label{main_atomic}`:
`exists_atomicFiringSeq_of_contains_one`), characterization `hasAtomicFiringSeq_iff_of_ne_nil`
(suffixed so it does not collide with `AtomicBasic.hasAtomicFiringSeq_iff`), and Example 4.7
(`\label{atomicexample}`, Figure `\ref{periodic1}`: `exampleAtomic1010`). Source discrepancies:
None.
-/

public section

namespace Papers.arxiv_2407_15889

open Finset Function Relation

/-! ### 1. Motor-and-Waterfall Vertex Type and Digraph -/

/-- Vertices of the motor-and-waterfall digraph for `s`: central hub `.center`, `2 * countOnes s`
cycle chains `.cycle j i` (`v_{i+1}^j`), collector `.collector`, and `countOnes s` waterfall paths
`.waterfall j i` (`u_i^j`). -/
inductive AtomicVertex (s : List Bool) : Type
  | center : AtomicVertex s
  | cycle (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)) : AtomicVertex s
  | collector : AtomicVertex s
  | waterfall (j : Fin (countOnes s)) (i : Fin (max (trailingZeros s) 1)) : AtomicVertex s
  deriving DecidableEq

/-- Equivalence between `AtomicVertex s` and an explicit sum-product type. -/
def atomicVertexEquiv (s : List Bool) :
    AtomicVertex s ≃
      Unit ⊕ (Fin (2 * countOnes s) × Fin (s.length - 1)) ⊕ Unit ⊕
        (Fin (countOnes s) × Fin (max (trailingZeros s) 1)) where
  toFun
    | .center => .inl ()
    | .cycle j i => .inr (.inl (j, i))
    | .collector => .inr (.inr (.inl ()))
    | .waterfall j i => .inr (.inr (.inr (j, i)))
  invFun
    | .inl () => .center
    | .inr (.inl (j, i)) => .cycle j i
    | .inr (.inr (.inl ())) => .collector
    | .inr (.inr (.inr (j, i))) => .waterfall j i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨j, i⟩ | ⟨⟩ | ⟨j, i⟩ <;> rfl

/-- `Fintype` instance on `AtomicVertex s` via `atomicVertexEquiv`. -/
instance instFintypeAtomicVertex (s : List Bool) : Fintype (AtomicVertex s) :=
  Fintype.ofEquiv _ (atomicVertexEquiv s).symm

/-- Motor-and-waterfall digraph associated with `s`. -/
def atomicGraph (s : List Bool) : Digraph (AtomicVertex s) where
  Adj u v :=
    (∃ j i, u = .center ∧ v = .cycle j i ∧ i.val + 2 = s.length) ∨ (u = .center ∧ v = .collector) ∨
    (∃ j i₁ i₂, u = .cycle j i₁ ∧ v = .cycle j i₂ ∧ i₂.val + 1 = i₁.val) ∨
    (∃ j i, u = .cycle j i ∧ v = .center ∧ i.val = 0) ∨
    (u = .collector ∧ ∃ j i, v = .waterfall j i ∧ i.val = 0) ∨
    (∃ j i₁ i₂, u = .waterfall j i₁ ∧ v = .waterfall j i₂ ∧ i₁.val + 1 = i₂.val) ∨
    (∃ j i, u = .waterfall j i ∧ v = .center ∧ i.val + 1 = max (trailingZeros s) 1)

/-- Definitional unfolding of `atomicGraph`. -/
theorem atomicGraph_def (s : List Bool) : atomicGraph s = ⟨fun u v ↦
    (∃ j i, u = .center ∧ v = .cycle j i ∧ i.val + 2 = s.length) ∨ (u = .center ∧ v = .collector) ∨
    (∃ j i₁ i₂, u = .cycle j i₁ ∧ v = .cycle j i₂ ∧ i₂.val + 1 = i₁.val) ∨
    (∃ j i, u = .cycle j i ∧ v = .center ∧ i.val = 0) ∨
    (u = .collector ∧ ∃ j i, v = .waterfall j i ∧ i.val = 0) ∨
    (∃ j i₁ i₂, u = .waterfall j i₁ ∧ v = .waterfall j i₂ ∧ i₁.val + 1 = i₂.val) ∨
    (∃ j i, u = .waterfall j i ∧ v = .center ∧ i.val + 1 = max (trailingZeros s) 1)⟩ := by rfl

/-- Adjacency characterization for `atomicGraph`. -/
@[simp] theorem atomicGraph_adj (s : List Bool) (u v : AtomicVertex s) :
    (atomicGraph s).Adj u v ↔
      (∃ j i, u = .center ∧ v = .cycle j i ∧ i.val + 2 = s.length) ∨
      (u = .center ∧ v = .collector) ∨
      (∃ j i₁ i₂, u = .cycle j i₁ ∧ v = .cycle j i₂ ∧ i₂.val + 1 = i₁.val) ∨
      (∃ j i, u = .cycle j i ∧ v = .center ∧ i.val = 0) ∨
      (u = .collector ∧ ∃ j i, v = .waterfall j i ∧ i.val = 0) ∨
      (∃ j i₁ i₂, u = .waterfall j i₁ ∧ v = .waterfall j i₂ ∧ i₁.val + 1 = i₂.val) ∨
      (∃ j i, u = .waterfall j i ∧ v = .center ∧ i.val + 1 = max (trailingZeros s) 1) := by rfl

private lemma adj_cycle_cycle (s : List Bool) (j₁ j₂ : Fin (2 * countOnes s))
    (i₁ i₂ : Fin (s.length - 1)) :
    (atomicGraph s).Adj (.cycle j₁ i₁) (.cycle j₂ i₂) ↔ j₁ = j₂ ∧ i₂.val + 1 = i₁.val := by
  rcases eq_or_ne j₁ j₂ with rfl | hne; · simp
  · simp [hne, hne.symm]

private lemma adj_waterfall_waterfall (s : List Bool) (j₁ j₂ : Fin (countOnes s))
    (i₁ i₂ : Fin (max (trailingZeros s) 1)) :
    (atomicGraph s).Adj (.waterfall j₁ i₁) (.waterfall j₂ i₂) ↔
      j₁ = j₂ ∧ i₁.val + 1 = i₂.val := by
  rcases eq_or_ne j₁ j₂ with rfl | hne; · simp
  · simp [hne, hne.symm]

private lemma sum_atomicVertex (s : List Bool) (f : AtomicVertex s → ℕ) :
    (∑ u : AtomicVertex s, f u) = f .center +
      (∑ j : Fin (2 * countOnes s), ∑ i : Fin (s.length - 1), f (.cycle j i)) + f .collector +
      (∑ j : Fin (countOnes s), ∑ i : Fin (max (trailingZeros s) 1), f (.waterfall j i)) := by
  rw [← Fintype.sum_equiv (atomicVertexEquiv s).symm _ f fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, PUnit.default_eq_unit]
  change f .center + ((∑ j, ∑ i, f (.cycle j i)) + (f .collector + ∑ j, ∑ i, f (.waterfall j i))) =
    _
  ring

private lemma sum_ite_val_eq_f {n : ℕ} {i₀ : ℕ} (hi₀ : i₀ < n) (f : Fin n → ℕ) :
    (∑ i : Fin n, if i₀ = i.val then f i else 0) = f ⟨i₀, hi₀⟩ :=
  (Finset.sum_eq_single (⟨i₀, hi₀⟩ : Fin n)
    (fun i _ hi ↦ by simp [show i₀ ≠ i.val from fun h ↦ hi (Fin.ext h.symm)])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)

private lemma sum_ite_eq_pair {m n : ℕ} (j₀ : Fin m) {i₀ : ℕ} (hi₀ : i₀ < n)
    (f : Fin m → Fin n → ℕ) :
    (∑ j : Fin m, ∑ i : Fin n, if j = j₀ ∧ i.val = i₀ then f j i else 0) = f j₀ ⟨i₀, hi₀⟩ := by
  rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact (Finset.sum_eq_single (⟨i₀, hi₀⟩ : Fin n)
    (fun i _ hi ↦ by simp [show i.val ≠ i₀ from fun h ↦ hi (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)

private lemma atomicGraph_outDegree_center {s : List Bool} (hlen : 3 ≤ s.length) :
    (atomicGraph s).outDegree .center = 2 * countOnes s + 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, sum_atomicVertex]
  have hcy : ∀ (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)),
      (atomicGraph s).Adj .center (.cycle j i) ↔ s.length - 2 = i.val := fun _ _ ↦ by simp; omega
  simp_rw [hcy]; simp [sum_ite_val_eq_f (show s.length - 2 < s.length - 1 by omega) (fun _ ↦ 1)]

private lemma atomicGraph_outDegree_cycle (s : List Bool) (j : Fin (2 * countOnes s))
    (i : Fin (s.length - 1)) : (atomicGraph s).outDegree (.cycle j i) = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, sum_atomicVertex]
  simp_rw [adj_cycle_cycle]
  by_cases hi : i.val = 0
  · simp [hi]
  · have hlt : i.val - 1 < s.length - 1 := by have := i.isLt; omega
    simp_rw [show ∀ j' : Fin (2 * countOnes s), (j = j' ↔ j' = j) from fun _ ↦ eq_comm,
      show ∀ i' : Fin (s.length - 1), (i'.val + 1 = i.val ↔ i'.val = i.val - 1) from
        fun _ ↦ by omega]
    rw [sum_ite_eq_pair j hlt (fun _ _ ↦ 1)]; simp [hi]

private lemma atomicGraph_outDegree_collector (s : List Bool) :
    (atomicGraph s).outDegree .collector = countOnes s := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, sum_atomicVertex]
  have hwa : ∀ (j : Fin (countOnes s)) (i : Fin (max (trailingZeros s) 1)),
      (atomicGraph s).Adj .collector (.waterfall j i) ↔ 0 = i.val := fun _ _ ↦ by simp [eq_comm]
  have hd' : 0 < max (trailingZeros s) 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  simp_rw [hwa]; simp [sum_ite_val_eq_f hd' (fun _ ↦ 1)]

private lemma atomicGraph_outDegree_waterfall (s : List Bool) (j : Fin (countOnes s))
    (i : Fin (max (trailingZeros s) 1)) : (atomicGraph s).outDegree (.waterfall j i) = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, sum_atomicVertex]
  simp_rw [adj_waterfall_waterfall]
  by_cases hi : i.val + 1 = max (trailingZeros s) 1
  · have hwa : ∀ i' : Fin (max (trailingZeros s) 1), max (trailingZeros s) 1 ≠ i'.val :=
      fun i' ↦ ne_of_gt i'.isLt
    simp [hi, hwa]
  · have hlt : i.val + 1 < max (trailingZeros s) 1 := by have := i.isLt; omega
    simp_rw [show ∀ j' : Fin (countOnes s), (j = j' ↔ j' = j) from fun _ ↦ eq_comm,
      show ∀ i' : Fin (max (trailingZeros s) 1), (i.val + 1 = i'.val ↔ i'.val = i.val + 1) from
        fun _ ↦ eq_comm]
    rw [sum_ite_eq_pair j hlt (fun _ _ ↦ 1)]; simp [hi]

/-- Unified outdegree formula for `atomicGraph s` when `3 ≤ s.length`. -/
theorem atomicGraph_outDegree {s : List Bool} (hlen : 3 ≤ s.length) (v : AtomicVertex s) :
    (atomicGraph s).outDegree v = match v with
      | .center => 2 * countOnes s + 1
      | .cycle _ _ => 1
      | .collector => countOnes s
      | .waterfall _ _ => 1 := by
  cases v with
  | center => exact atomicGraph_outDegree_center hlen
  | cycle j i => exact atomicGraph_outDegree_cycle s j i
  | collector => exact atomicGraph_outDegree_collector s
  | waterfall j i => exact atomicGraph_outDegree_waterfall s j i

private lemma cycle_to_center (s : List Bool) (j : Fin (2 * countOnes s)) :
    ∀ (m : ℕ) (i : Fin (s.length - 1)), i.val = m →
      ReflTransGen (atomicGraph s).Adj (.cycle j i) .center := by
  intro m; induction m with
  | zero => intro i hi; exact .single (by simp [hi])
  | succ m ih =>
    intro i hi; have hlt : m < s.length - 1 := by have := i.isLt; omega
    exact .head (by simp [hi]) (ih ⟨m, hlt⟩ rfl)

private lemma waterfall_to_center (s : List Bool) (j : Fin (countOnes s)) :
    ∀ (r : ℕ) (i : Fin (max (trailingZeros s) 1)), max (trailingZeros s) 1 - 1 - i.val = r →
      ReflTransGen (atomicGraph s).Adj (.waterfall j i) .center := by
  intro r; induction r with
  | zero => intro i hi; have := i.isLt; exact .single (by simp; omega)
  | succ r ih =>
    intro i hi; have hlt : i.val + 1 < max (trailingZeros s) 1 := by have := i.isLt; omega
    exact .head (by simp) (ih ⟨i.val + 1, hlt⟩ (by dsimp; omega))

private lemma center_to_cycle {s : List Bool} (hlen : 3 ≤ s.length) (j : Fin (2 * countOnes s)) :
    ∀ (r : ℕ) (i : Fin (s.length - 1)), s.length - 2 - i.val = r →
      ReflTransGen (atomicGraph s).Adj .center (.cycle j i) := by
  intro r; induction r with
  | zero => intro i hi; have := i.isLt; exact .single (by simp; omega)
  | succ r ih =>
    intro i hi; have hlt : i.val + 1 < s.length - 1 := by have := i.isLt; omega
    exact .tail (ih ⟨i.val + 1, hlt⟩ (by dsimp; omega)) (by simp)

private lemma center_to_waterfall (s : List Bool) (j : Fin (countOnes s)) :
    ∀ (m : ℕ) (i : Fin (max (trailingZeros s) 1)), i.val = m →
      ReflTransGen (atomicGraph s).Adj .center (.waterfall j i) := by
  intro m; induction m with
  | zero => intro i hi; exact .head (b := .collector) (by simp) (.single (by simp [hi]))
  | succ m ih =>
    intro i hi; have hlt : m < max (trailingZeros s) 1 := by have := i.isLt; omega
    exact .tail (ih ⟨m, hlt⟩ rfl) (by simp [hi])

/-- `atomicGraph s` is strongly connected whenever `true ∈ s` and `3 ≤ s.length`. -/
theorem atomicGraph_isStronglyConnected {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) :
    (atomicGraph s).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have hn : 0 < countOnes s := (countOnes_pos_iff s).mpr hs
  have hd' : 0 < max (trailingZeros s) 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hto : ∀ u : AtomicVertex s, ReflTransGen (atomicGraph s).Adj u .center
    | .center => .refl | .cycle j i => cycle_to_center s j i.val i rfl
    | .collector => .head (by simp) (waterfall_to_center s ⟨0, hn⟩ _ ⟨0, hd'⟩ rfl)
    | .waterfall j i => waterfall_to_center s j _ i rfl
  have hfrom : ∀ v : AtomicVertex s, ReflTransGen (atomicGraph s).Adj .center v
    | .center => .refl | .cycle j i => center_to_cycle hlen j (s.length - 2 - i.val) i rfl
    | .collector => .single (by simp) | .waterfall j i => center_to_waterfall s j i.val i rfl
  intro u v; exact (hto u).trans (hfrom v)

/-! ### 2. Initial Configuration, Prefix-Ones, and One-Step Formula -/

/-- Initial chip configuration on `atomicGraph s` realizing `s` at `.center`. -/
def atomicInit (s : List Bool) : AtomicVertex s → ℕ
  | .center => (if s[0]? = some true then 2 * countOnes s else 0) + countOnes s
  | .cycle _ i => if s[i.val + 1]'(by have := i.isLt; omega) then 1 else 0
  | .collector => if trailingZeros s = 0 then countOnes s else 0
  | .waterfall _ i => if 1 ≤ trailingZeros s ∧ i.val = trailingZeros s - 1 then 1 else 0

/-- Definitional unfolding of `atomicInit`. -/
theorem atomicInit_def (s : List Bool) : atomicInit s = fun v ↦ match v with
    | .center => (if s[0]? = some true then 2 * countOnes s else 0) + countOnes s
    | .cycle _ i => if s[i.val + 1]'(by have := i.isLt; omega) then 1 else 0
    | .collector => if trailingZeros s = 0 then countOnes s else 0
    | .waterfall _ i => if 1 ≤ trailingZeros s ∧ i.val = trailingZeros s - 1 then 1 else 0 := by rfl

/-- Evaluation of `atomicInit s` at `.center`. -/
@[simp] theorem atomicInit_center (s : List Bool) : atomicInit s .center =
    (if s[0]? = some true then 2 * countOnes s else 0) + countOnes s := by rfl

/-- Evaluation of `atomicInit s` at `.cycle j i`. -/
@[simp] theorem atomicInit_cycle (s : List Bool) (j : Fin (2 * countOnes s))
    (i : Fin (s.length - 1)) : atomicInit s (.cycle j i) =
      if s[i.val + 1]'(by have := i.isLt; omega) then 1 else 0 := by rfl

/-- Evaluation of `atomicInit s` at `.collector`. -/
@[simp] theorem atomicInit_collector (s : List Bool) :
    atomicInit s .collector = if trailingZeros s = 0 then countOnes s else 0 := by rfl

/-- Evaluation of `atomicInit s` at `.waterfall j i`. -/
@[simp] theorem atomicInit_waterfall (s : List Bool) (j : Fin (countOnes s))
    (i : Fin (max (trailingZeros s) 1)) : atomicInit s (.waterfall j i) =
      if 1 ≤ trailingZeros s ∧ i.val = trailingZeros s - 1 then 1 else 0 := by rfl

private lemma atomicInit_cycle_getElem? (s : List Bool) (j : Fin (2 * countOnes s))
    (i : Fin (s.length - 1)) :
    atomicInit s (.cycle j i) = if s[i.val + 1]? = some true then 1 else 0 := by
  rw [atomicInit_cycle, List.getElem?_eq_getElem (by have := i.isLt; omega)]; simp

/-- Number of `true` (`1`) entries among the first `t` positions of `s`. -/
def prefixOnes (s : List Bool) (t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if s[r]? = some true then 1 else 0

/-- Definitional unfolding of `prefixOnes`. -/
theorem prefixOnes_def (s : List Bool) (t : ℕ) :
    prefixOnes s t = ∑ r ∈ Finset.range t, if s[r]? = some true then 1 else 0 := by rfl

/-- `prefixOnes s 0 = 0`. -/
@[simp] theorem prefixOnes_zero (s : List Bool) : prefixOnes s 0 = 0 := by simp [prefixOnes_def]

/-- Recurrence for `prefixOnes s (t + 1)`. -/
theorem prefixOnes_succ (s : List Bool) (t : ℕ) :
    prefixOnes s (t + 1) = prefixOnes s t + if s[t]? = some true then 1 else 0 := by
  rw [prefixOnes_def, Finset.sum_range_succ, prefixOnes_def]

/-- `prefixOnes` over the whole string equals `countOnes s`. -/
@[simp] theorem prefixOnes_length (s : List Bool) : prefixOnes s s.length = countOnes s := by
  induction s with
  | nil => simp [countOnes_def]
  | cons b l ih =>
    rw [prefixOnes_def, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [← prefixOnes_def, ih, countOnes_def, countOnes_def, List.count_cons]; cases b <;> simp

private lemma prefixOnes_mono {s : List Bool} {a b : ℕ} (hab : a ≤ b) :
    prefixOnes s a ≤ prefixOnes s b := Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma prefixOnes_le_countOnes (s : List Bool) {t : ℕ} (ht : t ≤ s.length) :
    prefixOnes s t ≤ countOnes s := by rw [← prefixOnes_length s]; exact prefixOnes_mono ht

private lemma prefixOnes_eq_countOnes_of_lastOneIndex_lt {s : List Bool} (hs : true ∈ s)
    {t : ℕ} (hk : lastOneIndex s + 1 ≤ t) (ht : t ≤ s.length) : prefixOnes s t = countOnes s := by
  have hdiff : prefixOnes s s.length = prefixOnes s t +
      ∑ r ∈ Finset.Ico t s.length, if s[r]? = some true then 1 else 0 := by
    rw [prefixOnes_def, prefixOnes_def, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le t) ht]
  have hzero : (∑ r ∈ Finset.Ico t s.length, if s[r]? = some true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_Ico] at hr; simp [hr.2, eq_false_of_lastOneIndex_lt hs (by omega) hr.2]
  rw [prefixOnes_length, hzero, add_zero] at hdiff; exact hdiff.symm

private lemma prefixOnes_lt_countOnes_of_le_lastOneIndex {s : List Bool} (hs : true ∈ s)
    {t : ℕ} (ht : t ≤ lastOneIndex s) : prefixOnes s t < countOnes s := by
  have hk_lt := lastOneIndex_lt hs
  have h1 : prefixOnes s t ≤ prefixOnes s (lastOneIndex s) := prefixOnes_mono ht
  have h2 := prefixOnes_eq_countOnes_of_lastOneIndex_lt hs le_rfl hk_lt
  rw [prefixOnes_succ, List.getElem?_eq_getElem hk_lt, lastOneIndex_getElem hs] at h2
  simp only [↓reduceIte] at h2; omega

private lemma parallelStep_atomicGraph_center {s : List Bool} (hlen : 3 ≤ s.length)
    (c : AtomicVertex s → ℕ) : (atomicGraph s).parallelStep c .center =
      (if 2 * countOnes s + 1 ≤ c .center then c .center - (2 * countOnes s + 1) else c .center) +
        ((∑ j : Fin (2 * countOnes s), if 1 ≤ c (.cycle j ⟨0, by omega⟩) then 1 else 0) +
          ∑ j : Fin (countOnes s), if 1 ≤ c (.waterfall j ⟨max (trailingZeros s) 1 - 1,
            by have := le_max_right (trailingZeros s) 1; omega⟩) then 1 else 0) := by
  classical
  have hcy : ∀ (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)),
      (atomicGraph s).Adj (.cycle j i) .center ↔ 0 = i.val := fun _ _ ↦ by simp [eq_comm]
  have hd' : 0 < max (trailingZeros s) 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hwa : ∀ (j : Fin (countOnes s)) (i : Fin (max (trailingZeros s) 1)),
      (atomicGraph s).Adj (.waterfall j i) .center ↔ max (trailingZeros s) 1 - 1 = i.val :=
    fun _ _ ↦ by simp; omega
  rw [Digraph.parallelStep_apply, atomicGraph_outDegree_center hlen, Finset.sum_filter,
    sum_atomicVertex]
  simp_rw [hcy, hwa, atomicGraph_outDegree_cycle, atomicGraph_outDegree_waterfall]
  simp [sum_ite_val_eq_f (by omega : 0 < s.length - 1)
      (fun i ↦ if 1 ≤ c (.cycle _ i) then 1 else 0),
    sum_ite_val_eq_f (by omega : max (trailingZeros s) 1 - 1 < max (trailingZeros s) 1)
      (fun i ↦ if 1 ≤ c (.waterfall _ i) then 1 else 0)]

private lemma parallelStep_atomicGraph_cycle {s : List Bool} (hlen : 3 ≤ s.length)
    (c : AtomicVertex s → ℕ) (j₀ : Fin (2 * countOnes s)) (i₀ : Fin (s.length - 1)) :
    (atomicGraph s).parallelStep c (.cycle j₀ i₀) =
      (if 1 ≤ c (.cycle j₀ i₀) then c (.cycle j₀ i₀) - 1 else c (.cycle j₀ i₀)) +
        if h : i₀.val + 2 = s.length then (if 2 * countOnes s + 1 ≤ c .center then 1 else 0)
        else if 1 ≤ c (.cycle j₀ ⟨i₀.val + 1, by have := i₀.isLt; omega⟩) then 1 else 0 := by
  classical
  rw [Digraph.parallelStep_apply, atomicGraph_outDegree_cycle, Finset.sum_filter, sum_atomicVertex]
  simp_rw [adj_cycle_cycle]
  by_cases hi : i₀.val + 2 = s.length
  · have hno : ∀ i : Fin (s.length - 1), i₀.val + 1 ≠ i.val := fun i ↦ by have := i.isLt; omega
    simp [hi, hno, atomicGraph_outDegree_center hlen]
  · have hlt : i₀.val + 1 < s.length - 1 := by have := i₀.isLt; omega
    simp_rw [atomicGraph_outDegree_cycle,
      show ∀ i : Fin (s.length - 1), (i₀.val + 1 = i.val ↔ i.val = i₀.val + 1) from fun _ ↦ eq_comm,
      sum_ite_eq_pair j₀ hlt (fun j i ↦ if 1 ≤ c (.cycle j i) then 1 else 0)]
    simp [hi]

private lemma parallelStep_atomicGraph_collector {s : List Bool} (hlen : 3 ≤ s.length)
    (c : AtomicVertex s → ℕ) : (atomicGraph s).parallelStep c .collector =
      (if countOnes s ≤ c .collector then c .collector - countOnes s else c .collector) +
        if 2 * countOnes s + 1 ≤ c .center then 1 else 0 := by
  classical
  rw [Digraph.parallelStep_apply, atomicGraph_outDegree_collector, Finset.sum_filter,
    sum_atomicVertex]
  simp [atomicGraph_outDegree_center hlen]

private lemma parallelStep_atomicGraph_waterfall {s : List Bool} (c : AtomicVertex s → ℕ)
    (j₀ : Fin (countOnes s)) (i₀ : Fin (max (trailingZeros s) 1)) :
    (atomicGraph s).parallelStep c (.waterfall j₀ i₀) =
      (if 1 ≤ c (.waterfall j₀ i₀) then c (.waterfall j₀ i₀) - 1 else c (.waterfall j₀ i₀)) +
        if h : i₀.val = 0 then (if countOnes s ≤ c .collector then 1 else 0)
        else if 1 ≤ c (.waterfall j₀ ⟨i₀.val - 1, by have := i₀.isLt; omega⟩) then 1 else 0 := by
  classical
  rw [Digraph.parallelStep_apply, atomicGraph_outDegree_waterfall, Finset.sum_filter,
    sum_atomicVertex]
  simp_rw [adj_waterfall_waterfall]
  by_cases hi : i₀.val = 0
  · simp [hi, atomicGraph_outDegree_collector]
  · have hlt : i₀.val - 1 < max (trailingZeros s) 1 := by have := i₀.isLt; omega
    simp_rw [atomicGraph_outDegree_waterfall,
      show ∀ i : Fin (max (trailingZeros s) 1), (i.val + 1 = i₀.val ↔ i.val = i₀.val - 1) from
        fun _ ↦ by omega,
      sum_ite_eq_pair j₀ hlt (fun j i ↦ if 1 ≤ c (.waterfall j i) then 1 else 0)]
    simp [hi]

/-! ### 3. Explicit Orbit Characterization, Periodicity, and Firing Sequence -/

private lemma sum_const_bool_getElem? {m : ℕ} (b : Option Bool) :
    (∑ _ : Fin m, if 1 ≤ (if b = some true then (1 : ℕ) else 0) then 1 else 0) =
      if b = some true then m else 0 := by by_cases hb : b = some true <;> simp [hb]

private lemma atomicGraph_step_cycle {s : List Bool} (hlen : 3 ≤ s.length)
    {c : AtomicVertex s → ℕ} {t : ℕ} (ht : t < s.length)
    (hcy : ∀ j i, c (.cycle j i) = if s[(i.val + 1 + t) % s.length]? = some true then 1 else 0)
    (hce : 2 * countOnes s + 1 ≤ c .center ↔ s[t]? = some true) :
    ∀ (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)),
      (atomicGraph s).parallelStep c (.cycle j i) =
        if s[(i.val + 1 + (t + 1)) % s.length]? = some true then 1 else 0 := by
  intro j i; rw [parallelStep_atomicGraph_cycle hlen, hcy]
  by_cases hi : i.val + 2 = s.length
  · have hmod : (i.val + 1 + (t + 1)) % s.length = t := by
      rw [show i.val + 1 + (t + 1) = s.length + t by omega, Nat.add_mod, Nat.mod_self,
        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]
    simp only [hi, ↓reduceDIte, hce, hmod]; split_ifs <;> omega
  · have hmod : (i.val + 1 + (t + 1)) % s.length = (i.val + 1 + 1 + t) % s.length := by
      congr 1; omega
    simp only [hi, ↓reduceDIte, hcy, hmod]; split_ifs <;> omega

private lemma atomicGraph_step_center {s : List Bool} (hlen : 3 ≤ s.length)
    {c : AtomicVertex s → ℕ} {t r : ℕ} {w : Prop} [Decidable w]
    (hcy : ∀ j, c (.cycle j ⟨0, by omega⟩) = if s[(t + 1) % s.length]? = some true then 1 else 0)
    (hwa : ∀ j, c (.waterfall j ⟨max (trailingZeros s) 1 - 1,
      by have := le_max_right (trailingZeros s) 1; omega⟩) = if w then 1 else 0)
    (hce : c .center = (if s[t]? = some true then 2 * countOnes s else 0) + r)
    (hfire : 2 * countOnes s + 1 ≤ c .center ↔ s[t]? = some true)
    (hpos : s[t]? = some true → 1 ≤ r) :
    (atomicGraph s).parallelStep c .center =
      (if s[(t + 1) % s.length]? = some true then 2 * countOnes s else 0) +
        (r - (if s[t]? = some true then 1 else 0) + if w then countOnes s else 0) := by
  rw [parallelStep_atomicGraph_center hlen]; simp_rw [hcy, sum_const_bool_getElem?]
  have h2 : (∑ j : Fin (countOnes s), if 1 ≤ c (.waterfall j ⟨max (trailingZeros s) 1 - 1,
      by have := le_max_right (trailingZeros s) 1; omega⟩) then 1 else 0) =
      if w then countOnes s else 0 := by by_cases hw : w <;> simp [hwa, hw]
  rw [h2]; by_cases hst : s[t]? = some true
  · have := hpos hst
    simp only [hfire.mpr hst, ↓reduceIte]; rw [hce]; simp only [hst, ↓reduceIte]; omega
  · simp only [mt hfire.mp hst, ↓reduceIte]; rw [hce]; simp only [hst, ↓reduceIte]; omega

private lemma atomicInit_center_fire_iff {s : List Bool} (hs : true ∈ s) :
    2 * countOnes s + 1 ≤ atomicInit s .center ↔ s[0]? = some true := by
  have hn : 1 ≤ countOnes s := (countOnes_pos_iff s).mpr hs
  rw [atomicInit_center]; by_cases h0 : s[0]? = some true <;> simp [h0] <;> omega

private lemma atomicInit_cycle_shift0 {s : List Bool} (j : Fin (2 * countOnes s))
    (i : Fin (s.length - 1)) : atomicInit s (.cycle j i) =
      if s[(i.val + 1 + 0) % s.length]? = some true then 1 else 0 := by
  rw [atomicInit_cycle_getElem?, Nat.add_zero, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private lemma prefixOnes_one (s : List Bool) :
    prefixOnes s 1 = if s[0]? = some true then 1 else 0 := by
  rw [prefixOnes_succ, prefixOnes_zero, zero_add]

private lemma atomicGraph_parallelOrbit_of_trailingZeros_eq_zero {s : List Bool} (hs : true ∈ s)
    (hlen : 3 ≤ s.length) (hd : trailingZeros s = 0) :
    ∀ t : ℕ, 1 ≤ t → t ≤ s.length →
      (∀ (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)),
        (atomicGraph s).parallelOrbit (atomicInit s) t (.cycle j i) =
          if s[(i.val + 1 + t) % s.length]? = some true then 1 else 0) ∧
      (atomicGraph s).parallelOrbit (atomicInit s) t .center =
        (if s[t % s.length]? = some true then 2 * countOnes s else 0) +
          ((if t = 1 then countOnes s else 2 * countOnes s) - prefixOnes s t) ∧
      (atomicGraph s).parallelOrbit (atomicInit s) t .collector = prefixOnes s t ∧
      (∀ (j : Fin (countOnes s)) (i : Fin (max (trailingZeros s) 1)),
        (atomicGraph s).parallelOrbit (atomicInit s) t (.waterfall j i) =
          if t = 1 then 1 else 0) := by
  have hn : 1 ≤ countOnes s := (countOnes_pos_iff s).mpr hs
  have hk_eq := lastOneIndex_add_trailingZeros hs
  intro t ht1 ht2; induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.succ_le_iff.mp ht1)) with rfl | ht_pos
    · rw [Digraph.parallelOrbit_succ, Digraph.parallelOrbit_zero]
      refine ⟨atomicGraph_step_cycle hlen (by omega) atomicInit_cycle_shift0
        (atomicInit_center_fire_iff hs), ?_, ?_, fun j i ↦ ?_⟩
      · rw [atomicGraph_step_center hlen (w := False)
          (fun _ ↦ by simp only [atomicInit_cycle_shift0, Nat.zero_add, Nat.add_zero])
          (fun _ ↦ by simp [hd]) (atomicInit_center s) (atomicInit_center_fire_iff hs)
          (fun _ ↦ hn), Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < s.length),
          prefixOnes_one]; simp
      · rw [parallelStep_atomicGraph_collector hlen, prefixOnes_one]
        simp only [atomicInit_collector, atomicInit_center, hd, ↓reduceIte, le_refl, Nat.sub_self,
          zero_add]; split_ifs <;> omega
      · rw [parallelStep_atomicGraph_waterfall]
        have hi0 : i.val = 0 := by have := i.isLt; simp [hd] at this; omega
        simp [hi0, hd]
    · obtain ⟨ih_cy, ih_ce, ih_co, ih_wa⟩ := ih ht_pos (by omega)
      have ht_lt : t < s.length := by omega
      have hp_lt := prefixOnes_lt_countOnes_of_le_lastOneIndex hs (t := t) (by omega)
      have hp_le2 := prefixOnes_le_countOnes s ht2; rw [prefixOnes_succ] at hp_le2
      have hce_fire : 2 * countOnes s + 1 ≤
          (atomicGraph s).parallelOrbit (atomicInit s) t .center ↔ s[t]? = some true := by
        rw [ih_ce, Nat.mod_eq_of_lt ht_lt]
        rcases eq_or_ne t 1 with rfl | ht1'
        · by_cases hst : s[1]? = some true <;> simp [hst] at hp_le2 ⊢ <;> omega
        · by_cases hst : s[t]? = some true <;> simp [hst, ht1']; omega
      have hr_pos : s[t]? = some true →
          1 ≤ (if t = 1 then countOnes s else 2 * countOnes s) - prefixOnes s t := by
        intro hst; simp only [hst, ↓reduceIte] at hp_le2
        rcases eq_or_ne t 1 with rfl | ht1' <;>
          [simp only [↓reduceIte]; simp only [ht1', ↓reduceIte]] <;> omega
      rw [Digraph.parallelOrbit_succ]
      refine ⟨atomicGraph_step_cycle hlen ht_lt ih_cy hce_fire, ?_, ?_, fun j i ↦ ?_⟩
      · rw [atomicGraph_step_center hlen (w := t = 1) (fun _ ↦ by simp only [ih_cy,
            show (0 + 1 + t) % s.length = (t + 1) % s.length by ring_nf])
          (fun _ ↦ by rw [ih_wa]) (by rw [ih_ce, Nat.mod_eq_of_lt ht_lt]) hce_fire hr_pos,
          prefixOnes_succ]
        simp only [show t + 1 ≠ 1 by omega, ↓reduceIte]
        rcases eq_or_ne t 1 with rfl | ht1' <;>
          [simp only [↓reduceIte]; simp only [ht1', ↓reduceIte]] <;> omega
      · rw [parallelStep_atomicGraph_collector hlen, ih_co, prefixOnes_succ]
        simp only [hce_fire, not_le.mpr hp_lt, ↓reduceIte]
      · rw [parallelStep_atomicGraph_waterfall, ih_wa, ih_co]
        have hi0 : i.val = 0 := by have := i.isLt; simp [hd] at this; omega
        simp only [hi0, ↓reduceDIte, not_le.mpr hp_lt, ↓reduceIte, add_zero]
        by_cases ht1' : t = 1 <;> simp [ht1', show t ≠ 0 by omega]

private lemma atomicGraph_parallelOrbit_of_trailingZeros_pos {s : List Bool} (hs : true ∈ s)
    (hlen : 3 ≤ s.length) (hd : 1 ≤ trailingZeros s) :
    ∀ t : ℕ, 1 ≤ t → t ≤ s.length →
      (∀ (j : Fin (2 * countOnes s)) (i : Fin (s.length - 1)),
        (atomicGraph s).parallelOrbit (atomicInit s) t (.cycle j i) =
          if s[(i.val + 1 + t) % s.length]? = some true then 1 else 0) ∧
      (atomicGraph s).parallelOrbit (atomicInit s) t .center =
        (if s[t % s.length]? = some true then 2 * countOnes s else 0) +
          (2 * countOnes s - prefixOnes s t) ∧
      (atomicGraph s).parallelOrbit (atomicInit s) t .collector =
        (if t ≤ lastOneIndex s + 1 then prefixOnes s t else 0) ∧
      (∀ (j : Fin (countOnes s)) (i : Fin (max (trailingZeros s) 1)),
        (atomicGraph s).parallelOrbit (atomicInit s) t (.waterfall j i) =
          if lastOneIndex s + 2 ≤ t ∧ i.val = t - (lastOneIndex s + 2) then 1 else 0) := by
  have hn : 1 ≤ countOnes s := (countOnes_pos_iff s).mpr hs
  have hd_ne : trailingZeros s ≠ 0 := by omega
  have hpart := lastOneIndex_add_trailingZeros hs
  have hs_f : ∀ {r : ℕ}, lastOneIndex s < r → r < s.length → s[r]? ≠ some true := fun hr1 hr2 ↦ by
    rw [List.getElem?_eq_getElem hr2, eq_false_of_lastOneIndex_lt hs hr1 hr2]; simp
  intro t ht1 ht2; induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.succ_le_iff.mp ht1)) with rfl | ht_pos
    · rw [Digraph.parallelOrbit_succ, Digraph.parallelOrbit_zero]
      refine ⟨atomicGraph_step_cycle hlen (by omega) atomicInit_cycle_shift0
        (atomicInit_center_fire_iff hs), ?_, ?_, fun j i ↦ ?_⟩
      · rw [atomicGraph_step_center hlen (w := True)
          (fun _ ↦ by simp only [atomicInit_cycle_shift0, Nat.zero_add, Nat.add_zero])
          (fun _ ↦ by simp [hd]) (atomicInit_center s) (atomicInit_center_fire_iff hs)
          (fun _ ↦ hn), Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < s.length), prefixOnes_one]
        simp only [↓reduceIte]; split_ifs <;> omega
      · rw [parallelStep_atomicGraph_collector hlen, prefixOnes_one]
        simp only [atomicInit_collector, atomicInit_center, hd_ne, ↓reduceIte,
          Nat.not_le_of_lt hn, zero_add, show 1 ≤ lastOneIndex s + 1 by omega]; split_ifs <;> omega
      · rw [parallelStep_atomicGraph_waterfall]
        simp only [atomicInit_waterfall, atomicInit_collector, hd_ne, ↓reduceIte,
          Nat.not_le_of_lt hn, show ¬ (lastOneIndex s + 2 ≤ 1) by omega, false_and, hd, true_and]
        split_ifs <;> omega
    · obtain ⟨ih_cy, ih_ce, ih_co, ih_wa⟩ := ih ht_pos (by omega)
      have ht_lt : t < s.length := by omega
      have hp_le := prefixOnes_le_countOnes s ht_lt.le
      have hp_le2 := prefixOnes_le_countOnes s ht2; rw [prefixOnes_succ] at hp_le2
      have hce_fire : 2 * countOnes s + 1 ≤
          (atomicGraph s).parallelOrbit (atomicInit s) t .center ↔ s[t]? = some true := by
        rw [ih_ce, Nat.mod_eq_of_lt ht_lt]; by_cases hst : s[t]? = some true <;> simp [hst]; omega
      rw [Digraph.parallelOrbit_succ]
      refine ⟨atomicGraph_step_cycle hlen ht_lt ih_cy hce_fire, ?_, ?_, fun j i ↦ ?_⟩
      · rw [atomicGraph_step_center hlen (w := False) (fun _ ↦ by simp only [ih_cy,
            show (0 + 1 + t) % s.length = (t + 1) % s.length by ring_nf])
          (fun _ ↦ by rw [ih_wa]; simp [show ¬ (lastOneIndex s + 2 ≤ t ∧
            max (trailingZeros s) 1 - 1 = t - (lastOneIndex s + 2)) by omega])
          (by rw [ih_ce, Nat.mod_eq_of_lt ht_lt]) hce_fire (fun _ ↦ by omega), prefixOnes_succ]
        simp only [↓reduceIte, add_zero]; split_ifs <;> omega
      · rw [parallelStep_atomicGraph_collector hlen, ih_co, prefixOnes_succ]; simp only [hce_fire]
        rcases lt_trichotomy t (lastOneIndex s + 1) with hlt | rfl | hgt
        · have hp_lt := prefixOnes_lt_countOnes_of_le_lastOneIndex hs (t := t) (by omega)
          simp [hlt.le, show t + 1 ≤ lastOneIndex s + 1 by omega, not_le.mpr hp_lt]
        · simp [prefixOnes_eq_countOnes_of_lastOneIndex_lt hs le_rfl ht_lt.le,
            hs_f (by omega : lastOneIndex s < lastOneIndex s + 1) ht_lt,
            show ¬ (lastOneIndex s + 1 + 1 ≤ lastOneIndex s + 1) by omega]
        · simp [show ¬ (t ≤ lastOneIndex s + 1) by omega,
            show ¬ (t + 1 ≤ lastOneIndex s + 1) by omega, show ¬ countOnes s ≤ 0 by omega,
            hs_f (by omega : lastOneIndex s < t) ht_lt]
      · rw [parallelStep_atomicGraph_waterfall, ih_wa, ih_co]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte]
          rcases lt_trichotomy t (lastOneIndex s + 1) with hlt | rfl | hgt
          · have hp_lt := prefixOnes_lt_countOnes_of_le_lastOneIndex hs (t := t) (by omega)
            simp [hlt.le, show ¬ (lastOneIndex s + 2 ≤ t) by omega,
              show ¬ (lastOneIndex s + 2 ≤ t + 1) by omega, not_le.mpr hp_lt]
          · simp [prefixOnes_eq_countOnes_of_lastOneIndex_lt hs le_rfl ht_lt.le,
              show ¬ (lastOneIndex s + 2 ≤ lastOneIndex s + 1) by omega]
          · split_ifs <;> omega
        · simp only [hi0, ↓reduceDIte, ih_wa]; split_ifs <;> omega

private lemma atomicGraph_center_fire_iff {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length)
    {t : ℕ} (ht : t < s.length) : (atomicGraph s).outDegree .center ≤
      (atomicGraph s).parallelOrbit (atomicInit s) t .center ↔ s[t] = true := by
  have hn : 1 ≤ countOnes s := (countOnes_pos_iff s).mpr hs
  rw [atomicGraph_outDegree_center hlen, List.getElem_eq_iff ht]
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · rw [Digraph.parallelOrbit_zero]; exact atomicInit_center_fire_iff hs
  · by_cases hd : trailingZeros s = 0
    · rw [(atomicGraph_parallelOrbit_of_trailingZeros_eq_zero hs hlen hd t ht1 ht.le).2.1,
        Nat.mod_eq_of_lt ht]
      have hp_le := prefixOnes_le_countOnes s ht; rw [prefixOnes_succ] at hp_le
      rcases eq_or_ne t 1 with rfl | ht1'
      · by_cases hst : s[1]? = some true <;> simp [hst] at hp_le ⊢ <;> omega
      · by_cases hst : s[t]? = some true <;> simp [hst, ht1'] at hp_le ⊢; omega
    · rw [(atomicGraph_parallelOrbit_of_trailingZeros_pos hs hlen (by omega) t ht1 ht.le).2.1,
        Nat.mod_eq_of_lt ht]
      have hp_le := prefixOnes_le_countOnes s ht.le
      by_cases hst : s[t]? = some true <;> simp [hst]; omega

/-- After `s.length` rounds, `atomicGraph s` starting from `atomicInit s` returns identically to
`atomicInit s`. -/
theorem atomicGraph_parallelOrbit_length {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) :
    (atomicGraph s).parallelOrbit (atomicInit s) s.length = atomicInit s := by
  funext v; have hpart := lastOneIndex_add_trailingZeros hs
  by_cases hd : trailingZeros s = 0
  · obtain ⟨hcy, hce, hco, hwa⟩ :=
      atomicGraph_parallelOrbit_of_trailingZeros_eq_zero hs hlen hd s.length (by omega) le_rfl
    cases v with
    | center =>
      rw [hce, Nat.mod_self, prefixOnes_length, atomicInit_center]
      simp [show s.length ≠ 1 by omega]; omega
    | cycle j i =>
      rw [hcy, atomicInit_cycle_getElem?, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    | collector => rw [hco, prefixOnes_length, atomicInit_collector]; simp [hd]
    | waterfall j i => rw [hwa, atomicInit_waterfall]; simp [hd, show s.length ≠ 1 by omega]
  · obtain ⟨hcy, hce, hco, hwa⟩ :=
      atomicGraph_parallelOrbit_of_trailingZeros_pos hs hlen (by omega) s.length (by omega) le_rfl
    cases v with
    | center => rw [hce, Nat.mod_self, prefixOnes_length, atomicInit_center]; omega
    | cycle j i =>
      rw [hcy, atomicInit_cycle_getElem?, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    | collector =>
      rw [hco, atomicInit_collector]; simp [hd, show ¬ (s.length ≤ lastOneIndex s + 1) by omega]
    | waterfall j i =>
      rw [hwa, atomicInit_waterfall]
      simp [show lastOneIndex s + 2 ≤ s.length by omega,
        show s.length - (lastOneIndex s + 2) = trailingZeros s - 1 by omega,
        show 1 ≤ trailingZeros s by omega]

/-- For every intermediate round `1 ≤ t < s.length`, the configuration along the parallel orbit of
`atomicGraph s` differs from `atomicInit s`. -/
theorem atomicGraph_parallelOrbit_ne_of_lt {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < s.length) :
    (atomicGraph s).parallelOrbit (atomicInit s) t ≠ atomicInit s := by
  have hpart := lastOneIndex_add_trailingZeros hs
  by_cases hd : trailingZeros s = 0
  · have hco := (atomicGraph_parallelOrbit_of_trailingZeros_eq_zero hs hlen hd t ht1 ht2.le).2.2.1
    have hp_lt := prefixOnes_lt_countOnes_of_le_lastOneIndex hs (by omega : t ≤ lastOneIndex s)
    intro heq; have hv := congrFun heq .collector
    rw [hco, atomicInit_collector] at hv; simp [hd] at hv; omega
  · have hn : 0 < countOnes s := (countOnes_pos_iff s).mpr hs
    have hd_pos : 1 ≤ trailingZeros s := by omega
    have hlt : trailingZeros s - 1 < max (trailingZeros s) 1 := by
      have := le_max_left (trailingZeros s) 1; omega
    intro heq; have hv := congrFun heq (.waterfall ⟨0, hn⟩ ⟨trailingZeros s - 1, hlt⟩)
    rw [(atomicGraph_parallelOrbit_of_trailingZeros_pos hs hlen hd_pos t ht1 ht2.le).2.2.2,
      atomicInit_waterfall] at hv
    simp [show ¬ (lastOneIndex s + 2 ≤ t ∧ trailingZeros s - 1 = t - (lastOneIndex s + 2)) by
      omega, hd_pos] at hv

private lemma atomicGraph_periodic {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) (t : ℕ) :
    (atomicGraph s).parallelOrbit (atomicInit s) (t + s.length) =
      (atomicGraph s).parallelOrbit (atomicInit s) t := by
  rw [Nat.add_comm, Digraph.parallelOrbit_add, atomicGraph_parallelOrbit_length hs hlen]

/-- The parallel chip-firing game `(atomicGraph s, atomicInit s)` has preperiod `0`. -/
theorem atomicGraph_parallelPreperiod {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) :
    (atomicGraph s).parallelPreperiod (atomicInit s) = 0 :=
  Nat.eq_zero_of_le_zero ((atomicGraph s).parallelPreperiod_le_of_periodic (by omega)
    fun t _ ↦ atomicGraph_periodic hs hlen t)

/-- The parallel chip-firing game `(atomicGraph s, atomicInit s)` has minimal period `s.length`. -/
theorem atomicGraph_parallelPeriod {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) :
    (atomicGraph s).parallelPeriod (atomicInit s) = s.length := by
  refine (atomicGraph s).parallelPeriod_eq_of_periodic (t₀ := 0) (by omega)
    (fun t _ ↦ atomicGraph_periodic hs hlen t) fun T' hT' hper' ↦ ?_
  by_contra hlt
  have h0 := hper' 0 (Nat.zero_le 0); rw [zero_add, Digraph.parallelOrbit_zero] at h0
  exact atomicGraph_parallelOrbit_ne_of_lt hs hlen hT' (not_le.mp hlt) h0

/-- In `(atomicGraph s, atomicInit s)`, vertex `.center` has atomic firing sequence `s`. -/
theorem atomicGraph_atomicFiringSeq {s : List Bool} (hs : true ∈ s) (hlen : 3 ≤ s.length) :
    atomicFiringSeq (atomicGraph s) (atomicInit s) .center = s := by
  rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ (atomicGraph_parallelPeriod hs hlen)]
  refine (firingSeqPrefix_eq_iff _ _ _ s.length s).mpr ⟨rfl, fun i hi ↦ ?_⟩
  rw [firingSeq_apply, Digraph.parallelPeriodicOrbit_def,
    atomicGraph_parallelPreperiod hs hlen, zero_add]
  have hfire := atomicGraph_center_fire_iff hs hlen hi
  cases hs_i : s[i] <;> simp [hs_i] at hfire <;> simp [hfire]

/-! ### 4. Main Theorem, Characterization Corollary, and Example 4.7 -/

/-- **Theorem 4.6**: every binary string `s` containing `true` (`1`) is
the atomic firing sequence of some vertex in a strongly connected finite directed graph. -/
theorem exists_atomicFiringSeq_of_contains_one {s : List Bool} (hs : true ∈ s) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      D.IsStronglyConnected ∧ atomicFiringSeq D c₀ v = s := by
  by_cases hlen : s.length ≤ 2
  · have hpos : 0 < s.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hs)
    exact exists_atomicFiringSeq_len_one_or_two (by omega) (fun h ↦ by subst h; simp at hs)
  · exact ⟨AtomicVertex s, instFintypeAtomicVertex s, atomicGraph s, atomicInit s, .center,
      atomicGraph_isStronglyConnected hs (by omega), atomicGraph_atomicFiringSeq hs (by omega)⟩

/-- A nonempty binary string `s` is the atomic firing sequence of some vertex in a strongly
connected finite directed graph if and only if `s` contains `true` (`1`) or `s = [false]`. -/
theorem hasAtomicFiringSeq_iff_of_ne_nil {s : List Bool} (hne : s ≠ []) :
    HasAtomicFiringSeq s ↔ true ∈ s ∨ s = [false] := by
  rw [hasAtomicFiringSeq_iff]; constructor
  · rintro ⟨V, _, D, c₀, v, hD, rfl⟩
    by_cases hmem : true ∈ atomicFiringSeq D c₀ v; · exact .inl hmem
    right; have hall : ∀ b ∈ atomicFiringSeq D c₀ v, b = false := fun b hb ↦ by
      cases b with | false => rfl | true => exact absurd hb hmem
    by_cases hlen : 2 ≤ (atomicFiringSeq D c₀ v).length
    · exact absurd rfl (not_atomicFiringSeq_allZeros_ge_two hlen hall hD c₀ v)
    · rcases hseq : atomicFiringSeq D c₀ v with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact absurd hseq hne
      · cases a with | false => rfl | true => exact absurd (by simp [hseq]) hmem
      · simp [hseq] at hlen
  · rintro (hs | rfl)
    · exact exists_atomicFiringSeq_of_contains_one hs
    · exact exists_atomicFiringSeq_len_one_or_two (s := [false]) (.inl rfl) (by decide)

/-- **Example 4.7** (`\label{atomicexample}`, Figure `\ref{periodic1}`): for `s = 1010`, the
motor-and-waterfall digraph `atomicGraph s` with initial configuration `atomicInit s` has
preperiod `0`, minimal period `4`, and atomic firing sequence `1010` at `.center`. -/
theorem exampleAtomic1010 :
    let s := [true, false, true, false]
    (atomicGraph s).parallelPreperiod (atomicInit s) = 0 ∧
      (atomicGraph s).parallelPeriod (atomicInit s) = 4 ∧
      atomicFiringSeq (atomicGraph s) (atomicInit s) .center = s := by
  intro s; have hs : true ∈ s := by simp [s]
  have hlen : 3 ≤ s.length := by simp [s]
  exact ⟨atomicGraph_parallelPreperiod hs hlen,
    by simpa [s] using atomicGraph_parallelPeriod hs hlen, atomicGraph_atomicFiringSeq hs hlen⟩

end Papers.arxiv_2407_15889
