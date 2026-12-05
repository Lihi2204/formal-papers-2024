module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nis Meinert, "Walking Your Frog Fast in 4
   LoC", arXiv:2404.05708, https://arxiv.org/abs/2404.05708. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Couplings and the Discrete Fréchet Distance

Formalization of discrete couplings (Eiter and Mannila, 1994), the dynamic programming recurrence
Eq. `eq:dynprogprob` (`main.tex:294-298`), the discrete Fréchet distance `δ_dF`, its pseudometric
properties (`main.tex:187`), prefix optimality (`main.tex:301`), and curve-repetition/padding
invariance (`main.tex:394` and Footnote 1) for Nis Meinert,
*Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708`).

## Main definitions

* `Papers.arxiv_2404_05708.ValidStep`: monotone coupling step `(i, j) → (i', j')` advancing one
  or both coordinates by `1`.
* `Papers.arxiv_2404_05708.Coupling`: valid coupling between polygonal curves of lengths `m + 1`
  and `n + 1`.
* `Papers.arxiv_2404_05708.Coupling.cost`, `Coupling.sumCost`: maximum (Fréchet) and additive
  (DTW) cost of a coupling over a distance matrix.
* `Papers.arxiv_2404_05708.distMatrix`: pairwise metric distance matrix of two curves.
* `Papers.arxiv_2404_05708.dpMatrix`: dynamic programming table solving Eq. `eq:dynprogprob`.
* `Papers.arxiv_2404_05708.discreteFrechetDist`: the discrete Fréchet distance.
* `Papers.arxiv_2404_05708.stutterCurve`, `padCurve`: repeating an interior or terminal vertex
  of a polygonal curve.

## Main results

* `isLeast_discreteFrechetDist`: `discreteFrechetDist d` is the exact minimum coupling cost over
  all valid `Coupling m n`.
* `dpMatrix_eq_discreteFrechetDist_prefix`: every entry `dpMatrix d i j` equals the discrete
  Fréchet distance of the prefix submatrix on `[0..i] × [0..j]` (`main.tex:301`).
* `discreteFrechetDist_nonneg`, `discreteFrechetDist_self`, `discreteFrechetDist_symm`,
  `discreteFrechetDist_triangle`: pseudometric laws for discrete Fréchet distance (`main.tex:187`).
* `discreteFrechetDist_stutter_left`, `discreteFrechetDist_pad_left`: repeating vertices or
  padding a curve to a uniform batch length leaves the discrete Fréchet distance invariant
  (`main.tex:394`, Footnote 1).
-/

public section

namespace Papers.arxiv_2404_05708

/-- Admissible single step in a discrete coupling (Eiter–Mannila 1994): at each step, at least
one curve advances by `1` vertex and neither advances by more than `1` or backtracks. -/
def ValidStep {m n : ℕ} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
  (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1)

instance {m n : ℕ} : DecidableRel (@ValidStep m n) :=
  fun p q ↦ inferInstanceAs (Decidable
    ((q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
     (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
     (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1)))

/-- Swapping coordinates preserves `ValidStep`. -/
theorem validStep_swap {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)} :
    ValidStep p.swap q.swap ↔ ValidStep p q := by
  simp only [ValidStep, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- Characterization of `ValidStep`. -/
theorem validStep_iff {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)} :
    ValidStep p q ↔
      (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
      (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
      (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1) :=
  Iff.rfl

/-- Advancing the first index by `1` while holding the second index fixed is a valid step. -/
theorem validStep_row {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)}
    (h1 : q.1.val = p.1.val + 1) (h2 : q.2.val = p.2.val) : ValidStep p q :=
  Or.inl ⟨h1, h2⟩

/-- Advancing the second index by `1` while holding the first index fixed is a valid step. -/
theorem validStep_col {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)}
    (h1 : q.1.val = p.1.val) (h2 : q.2.val = p.2.val + 1) : ValidStep p q :=
  Or.inr (Or.inl ⟨h1, h2⟩)

/-- Advancing both indices by `1` is a valid step. -/
theorem validStep_diag {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)}
    (h1 : q.1.val = p.1.val + 1) (h2 : q.2.val = p.2.val + 1) : ValidStep p q :=
  Or.inr (Or.inr ⟨h1, h2⟩)

/-- In a valid step, the first coordinate either stays equal or increases by `1`. -/
theorem ValidStep.fst_eq_or_succ {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)} (h : ValidStep p q) :
    q.1.val = p.1.val ∨ q.1.val = p.1.val + 1 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inr h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- In a valid step, the second coordinate either stays equal or increases by `1`. -/
theorem ValidStep.snd_eq_or_succ {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)} (h : ValidStep p q) :
    q.2.val = p.2.val ∨ q.2.val = p.2.val + 1 := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Or.inl h2
  · exact Or.inr h2
  · exact Or.inr h2

/-- A valid discrete coupling between curves of lengths `m + 1` and `n + 1`
(Eiter–Mannila 1994). -/
@[ext]
structure Coupling (m n : ℕ) where
  /-- The sequence of paired vertex indices. -/
  steps : List (Fin (m + 1) × Fin (n + 1))
  /-- The coupling starts at `(0, 0)`. -/
  head_eq : steps.head? = some (0, 0)
  /-- The coupling ends at `(Fin.last m, Fin.last n)`. -/
  last_eq : steps.getLast? = some (Fin.last m, Fin.last n)
  /-- Consecutive pairs satisfy `ValidStep`. -/
  chain : steps.IsChain ValidStep

namespace Coupling

/-- Every valid coupling has a nonempty step list. -/
theorem steps_ne_nil {m n : ℕ} (c : Coupling m n) : c.steps ≠ [] := by
  intro h
  have := c.head_eq
  rw [h] at this
  simp at this

/-- The initial pair `(0, 0)` belongs to `c.steps`. -/
theorem zero_mem {m n : ℕ} (c : Coupling m n) : (0, 0) ∈ c.steps :=
  List.mem_of_head? c.head_eq

/-- The terminal pair `(Fin.last m, Fin.last n)` belongs to `c.steps`. -/
theorem last_mem {m n : ℕ} (c : Coupling m n) : (Fin.last m, Fin.last n) ∈ c.steps :=
  List.mem_of_getLast? c.last_eq

/-- Swap the two curves in a coupling. -/
def swap {m n : ℕ} (c : Coupling m n) : Coupling n m where
  steps := c.steps.map Prod.swap
  head_eq := by
    rw [List.head?_map, c.head_eq]
    rfl
  last_eq := by
    rw [List.getLast?_map, c.last_eq]
    rfl
  chain := by
    rw [List.isChain_map]
    exact c.chain.imp (fun _ _ h ↦ validStep_swap.mpr h)

/-- The Fréchet (bottleneck) cost of a coupling `c` with respect to a matrix `d`:
the maximum of `d p.1 p.2` over all pairs `p ∈ c.steps`. -/
def cost {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  c.steps.foldl (fun acc p ↦ max acc (d p.1 p.2)) (d 0 0)

/-- The DTW (additive) cost of a coupling `c` with respect to a matrix `d`:
the sum of `d p.1 p.2` over all pairs `p ∈ c.steps`. -/
def sumCost {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  (c.steps.map fun p ↦ d p.1 p.2).sum

/-- Sum-over-steps formula for `Coupling.sumCost`. -/
theorem sumCost_eq_sum_map {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    c.sumCost d = (c.steps.map fun p ↦ d p.1 p.2).sum := by
  rfl

private theorem foldl_max_le_iff {α β : Type*} [LinearOrder α] (f : β → α)
    (l : List β) (a v : α) :
    l.foldl (fun acc p ↦ max acc (f p)) a ≤ v ↔ a ≤ v ∧ ∀ p ∈ l, f p ≤ v := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem exists_eq_foldl_max {α β : Type*} [LinearOrder α] (f : β → α)
    (l : List β) (a : α) :
    l.foldl (fun acc p ↦ max acc (f p)) a = a ∨
      ∃ p ∈ l, l.foldl (fun acc q ↦ max acc (f q)) a = f p := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a (f x)) with h | ⟨p, hp, h⟩
    · rcases max_choice a (f x) with hmax | hmax
      · exact Or.inl (h.trans hmax)
      · exact Or.inr ⟨x, List.mem_cons_self, h.trans hmax⟩
    · exact Or.inr ⟨p, List.mem_cons_of_mem x hp, h⟩

/-- Characterization of upper bounds on `c.cost d`. -/
theorem cost_le_iff {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (v : α) :
    c.cost d ≤ v ↔ ∀ p ∈ c.steps, d p.1 p.2 ≤ v := by
  unfold cost
  rw [foldl_max_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h (0, 0) c.zero_mem, h⟩⟩

/-- Every pair visited by `c` has distance at most `c.cost d`. -/
theorem entry_le_cost {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) {p : Fin (m + 1) × Fin (n + 1)}
    (hp : p ∈ c.steps) : d p.1 p.2 ≤ c.cost d :=
  (c.cost_le_iff d (c.cost d)).mp le_rfl p hp

/-- The cost of a coupling is attained at some pair in `c.steps`. -/
theorem exists_mem_cost_eq {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    ∃ p ∈ c.steps, c.cost d = d p.1 p.2 := by
  unfold cost
  rcases exists_eq_foldl_max (fun p : Fin (m + 1) × Fin (n + 1) ↦ d p.1 p.2) c.steps (d 0 0) with
    h | h
  · exact ⟨(0, 0), c.zero_mem, h⟩
  · exact h

/-- Swapping a coupling preserves its bottleneck cost on the transposed matrix. -/
theorem cost_swap {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    c.swap.cost d.transpose = c.cost d := by
  apply le_antisymm
  · rw [cost_le_iff]
    intro p hp
    simp only [swap, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact c.entry_le_cost d hq
  · rw [cost_le_iff]
    intro q hq
    have hmem : q.swap ∈ c.swap.steps := List.mem_map_of_mem hq
    exact c.swap.entry_le_cost d.transpose hmem

/-- Swapping a coupling preserves its additive cost on the transposed matrix. -/
theorem sumCost_swap {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    c.swap.sumCost d.transpose = c.sumCost d := by
  simp [sumCost, swap, List.map_map, Function.comp_def]

/-- The unique trivial coupling for `1 × 1` curves. -/
def singleton : Coupling 0 0 where
  steps := [(0, 0)]
  head_eq := rfl
  last_eq := rfl
  chain := List.isChain_singleton _

/-- Additive cost of the singleton coupling. -/
@[simp]
theorem sumCost_singleton {α : Type*} [AddCommMonoid α] (d : Matrix (Fin 1) (Fin 1) α) :
    singleton.sumCost d = d 0 0 := by
  simp [sumCost, singleton]

/-- Append `(Fin.last (m + 1), Fin.last n)` to a coupling on `(m, n)`. -/
def snocRow {m n : ℕ} (c : Coupling m n) : Coupling (m + 1) n where
  steps := c.steps.map (fun p ↦ (p.1.castSucc, p.2)) ++ [(Fin.last (m + 1), Fin.last n)]
  head_eq := by
    cases h : c.steps with
    | nil => exact (c.steps_ne_nil h).elim
    | cons x xs =>
      have hx : x = (0, 0) := by
        have := c.head_eq
        rw [h] at this
        exact Option.some.inj this
      subst hx
      rfl
  last_eq := by simp
  chain := by
    have hmap : (c.steps.map (fun p ↦ (p.1.castSucc, p.2))).IsChain ValidStep := by
      rw [List.isChain_map]
      exact c.chain.imp (fun a b hab ↦ by simpa [ValidStep] using hab)
    rw [List.isChain_append]
    refine ⟨hmap, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [List.getLast?_map, c.last_eq] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    left
    simp

/-- Append `(Fin.last m, Fin.last (n + 1))` to a coupling on `(m, n)`. -/
def snocCol {m n : ℕ} (c : Coupling m n) : Coupling m (n + 1) where
  steps := c.steps.map (fun p ↦ (p.1, p.2.castSucc)) ++ [(Fin.last m, Fin.last (n + 1))]
  head_eq := by
    cases h : c.steps with
    | nil => exact (c.steps_ne_nil h).elim
    | cons x xs =>
      have hx : x = (0, 0) := by
        have := c.head_eq
        rw [h] at this
        exact Option.some.inj this
      subst hx
      rfl
  last_eq := by simp
  chain := by
    have hmap : (c.steps.map (fun p ↦ (p.1, p.2.castSucc))).IsChain ValidStep := by
      rw [List.isChain_map]
      exact c.chain.imp (fun a b hab ↦ by simpa [ValidStep] using hab)
    rw [List.isChain_append]
    refine ⟨hmap, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [List.getLast?_map, c.last_eq] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    right; left
    simp

/-- Append `(Fin.last (m + 1), Fin.last (n + 1))` to a coupling on `(m, n)`. -/
def snocDiag {m n : ℕ} (c : Coupling m n) : Coupling (m + 1) (n + 1) where
  steps := c.steps.map (fun p ↦ (p.1.castSucc, p.2.castSucc)) ++
    [(Fin.last (m + 1), Fin.last (n + 1))]
  head_eq := by
    cases h : c.steps with
    | nil => exact (c.steps_ne_nil h).elim
    | cons x xs =>
      have hx : x = (0, 0) := by
        have := c.head_eq
        rw [h] at this
        exact Option.some.inj this
      subst hx
      rfl
  last_eq := by simp
  chain := by
    have hmap : (c.steps.map (fun p ↦ (p.1.castSucc, p.2.castSucc))).IsChain ValidStep := by
      rw [List.isChain_map]
      exact c.chain.imp (fun a b hab ↦ by simpa [ValidStep] using hab)
    rw [List.isChain_append]
    refine ⟨hmap, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [List.getLast?_map, c.last_eq] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    right; right
    simp

/-- Canonical non-empty witness coupling for any `m, n`. -/
def canonical : (m n : ℕ) → Coupling m n
  | 0, 0 => singleton
  | m + 1, 0 => (canonical m 0).snocRow
  | 0, n + 1 => (canonical 0 n).snocCol
  | m + 1, n + 1 => (canonical m n).snocDiag

instance {m n : ℕ} : Nonempty (Coupling m n) := ⟨canonical m n⟩

/-- Diagonal coupling for curves of equal length. -/
def diag : (m : ℕ) → Coupling m m
  | 0 => singleton
  | m + 1 => (diag m).snocDiag

/-- Every step of `diag m` lies on the diagonal `p.1 = p.2`. -/
theorem diag_mem_eq {m : ℕ} :
    ∀ {p : Fin (m + 1) × Fin (m + 1)}, p ∈ (diag m).steps → p.1 = p.2 := by
  induction m with
  | zero =>
    intro p hp
    simp only [diag, singleton, List.mem_singleton] at hp
    subst hp
    rfl
  | succ m ih =>
    intro p hp
    simp only [diag, snocDiag, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · simp [ih hq]
    · rfl

/-- Bottleneck cost of `snocRow`. -/
theorem cost_snocRow {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 2)) (Fin (n + 1)) α) :
    c.snocRow.cost d =
      max (c.cost (Matrix.of fun i j ↦ d i.castSucc j)) (d (Fin.last (m + 1)) (Fin.last n)) := by
  apply le_antisymm
  · rw [cost_le_iff]
    intro p hp
    simp only [snocRow, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · exact le_trans (c.entry_le_cost (Matrix.of fun i j ↦ d i.castSucc j) hq) (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [cost_le_iff]
      intro q hq
      have hmem : (q.1.castSucc, q.2) ∈ c.snocRow.steps :=
        List.mem_append_left _ (List.mem_map_of_mem hq)
      exact c.snocRow.entry_le_cost d hmem
    · exact c.snocRow.entry_le_cost d c.snocRow.last_mem

/-- Bottleneck cost of `snocCol`. -/
theorem cost_snocCol {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 2)) α) :
    c.snocCol.cost d =
      max (c.cost (Matrix.of fun i j ↦ d i j.castSucc)) (d (Fin.last m) (Fin.last (n + 1))) := by
  apply le_antisymm
  · rw [cost_le_iff]
    intro p hp
    simp only [snocCol, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · exact le_trans (c.entry_le_cost (Matrix.of fun i j ↦ d i j.castSucc) hq) (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [cost_le_iff]
      intro q hq
      have hmem : (q.1, q.2.castSucc) ∈ c.snocCol.steps :=
        List.mem_append_left _ (List.mem_map_of_mem hq)
      exact c.snocCol.entry_le_cost d hmem
    · exact c.snocCol.entry_le_cost d c.snocCol.last_mem

/-- Bottleneck cost of `snocDiag`. -/
theorem cost_snocDiag {α : Type*} [LinearOrder α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 2)) (Fin (n + 2)) α) :
    c.snocDiag.cost d =
      max (c.cost (Matrix.of fun i j ↦ d i.castSucc j.castSucc))
        (d (Fin.last (m + 1)) (Fin.last (n + 1))) := by
  apply le_antisymm
  · rw [cost_le_iff]
    intro p hp
    simp only [snocDiag, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · exact le_trans (c.entry_le_cost (Matrix.of fun i j ↦ d i.castSucc j.castSucc) hq)
        (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [cost_le_iff]
      intro q hq
      have hmem : (q.1.castSucc, q.2.castSucc) ∈ c.snocDiag.steps :=
        List.mem_append_left _ (List.mem_map_of_mem hq)
      exact c.snocDiag.entry_le_cost d hmem
    · exact c.snocDiag.entry_le_cost d c.snocDiag.last_mem

/-- Additive cost of `snocRow`. -/
theorem sumCost_snocRow {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 2)) (Fin (n + 1)) α) :
    c.snocRow.sumCost d =
      c.sumCost (Matrix.of fun i j ↦ d i.castSucc j) + d (Fin.last (m + 1)) (Fin.last n) := by
  simp [sumCost, snocRow, List.map_map, Function.comp_def]

/-- Additive cost of `snocCol`. -/
theorem sumCost_snocCol {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 1)) (Fin (n + 2)) α) :
    c.snocCol.sumCost d =
      c.sumCost (Matrix.of fun i j ↦ d i j.castSucc) + d (Fin.last m) (Fin.last (n + 1)) := by
  simp [sumCost, snocCol, List.map_map, Function.comp_def]

/-- Additive cost of `snocDiag`. -/
theorem sumCost_snocDiag {α : Type*} [AddCommMonoid α] {m n : ℕ} (c : Coupling m n)
    (d : Matrix (Fin (m + 2)) (Fin (n + 2)) α) :
    c.snocDiag.sumCost d =
      c.sumCost (Matrix.of fun i j ↦ d i.castSucc j.castSucc) +
        d (Fin.last (m + 1)) (Fin.last (n + 1)) := by
  simp [sumCost, snocDiag, List.map_map, Function.comp_def]

end Coupling

/-- Pairwise distance matrix `d_{ij} = dist (p i) (q j)` between two discrete curves in a
pseudometric space. -/
def distMatrix {S : Type*} [PseudoMetricSpace S] {m n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (n + 1) → S) : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ dist (p i) (q j)

/-- Entry evaluation of `distMatrix`. -/
@[simp]
theorem distMatrix_apply {S : Type*} [PseudoMetricSpace S] {m n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (n + 1) → S) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    distMatrix p q i j = dist (p i) (q j) := by
  rfl

/-- Transpose of `distMatrix p q` is `distMatrix q p`. -/
theorem distMatrix_transpose {S : Type*} [PseudoMetricSpace S] {m n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (n + 1) → S) :
    (distMatrix p q).transpose = distMatrix q p := by
  ext i j
  exact dist_comm (p j) (q i)

private def dpAux {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (i : ℕ) → (j : ℕ) → i ≤ m → j ≤ n → α
  | 0, 0, _, _ => d 0 0
  | i + 1, 0, hi, _ =>
      max (dpAux d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n))
        (d ⟨i + 1, Nat.lt_succ_of_le hi⟩ 0)
  | 0, j + 1, _, hj =>
      max (dpAux d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj))
        (d 0 ⟨j + 1, Nat.lt_succ_of_le hj⟩)
  | i + 1, j + 1, hi, hj =>
      let a := dpAux d i (j + 1) (Nat.le_of_succ_le hi) hj
      let b := dpAux d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
      let c := dpAux d (i + 1) j hi (Nat.le_of_succ_le hj)
      max (min a (min b c)) (d ⟨i + 1, Nat.lt_succ_of_le hi⟩ ⟨j + 1, Nat.lt_succ_of_le hj⟩)

/-- Dynamic programming matrix `M` solving Eq. `eq:dynprogprob` (`main.tex:294-298`) for any
matrix `d` over a linear order. -/
def dpMatrix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j ↦ dpAux d i.val j.val (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)

/-- Entry `(0, 0)` of `dpMatrix`. -/
@[simp]
theorem dpMatrix_zero_zero {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    dpMatrix d 0 0 = d 0 0 := by
  simp [dpMatrix, dpAux]

/-- First column recurrence of `dpMatrix`. -/
@[simp]
theorem dpMatrix_succ_zero {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) :
    dpMatrix d i.succ 0 = max (dpMatrix d i.castSucc 0) (d i.succ 0) := by
  simp [dpMatrix, dpAux]; rfl

/-- First row recurrence of `dpMatrix`. -/
@[simp]
theorem dpMatrix_zero_succ {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (j : Fin n) :
    dpMatrix d 0 j.succ = max (dpMatrix d 0 j.castSucc) (d 0 j.succ) := by
  simp [dpMatrix, dpAux]; rfl

/-- Interior recurrence Eq. `eq:dynprogprob` (`main.tex:296`) of `dpMatrix`. -/
theorem dpMatrix_succ_succ {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) (j : Fin n) :
    dpMatrix d i.succ j.succ =
      max (min (dpMatrix d i.castSucc j.succ)
        (min (dpMatrix d i.castSucc j.castSucc) (dpMatrix d i.succ j.castSucc)))
        (d i.succ j.succ) := by
  simp [dpMatrix, dpAux]; rfl

/-- Every entry `d i j` is bounded above by `dpMatrix d i j`. -/
theorem entry_le_dpMatrix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    d i j ≤ dpMatrix d i j := by
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simp
    · intro j'; simp
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j'; rw [dpMatrix_succ_succ]; exact le_max_right _ _

/-- The discrete Fréchet distance `δ_dF(d) = M_{P, Q}` of a distance matrix `d`. -/
def discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  dpMatrix d (Fin.last m) (Fin.last n)

/-- `discreteFrechetDist d` equals the bottom-right entry of `dpMatrix d`. -/
theorem discreteFrechetDist_eq_dpMatrix_last {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    discreteFrechetDist d = dpMatrix d (Fin.last m) (Fin.last n) := by
  rfl

/-- Prefix submatrix `d|_{[0..i] × [0..j]}`. -/
def prefixMatrix {α : Type*} {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : Matrix (Fin (i.val + 1)) (Fin (j.val + 1)) α :=
  Matrix.of fun a b ↦
    d ⟨a.val, Nat.lt_of_lt_of_le a.isLt i.isLt⟩ ⟨b.val, Nat.lt_of_lt_of_le b.isLt j.isLt⟩

/-- Entry evaluation of `prefixMatrix`. -/
@[simp]
theorem prefixMatrix_apply {α : Type*} {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (a : Fin (i.val + 1)) (b : Fin (j.val + 1)) :
    prefixMatrix d i j a b =
      d ⟨a.val, Nat.lt_of_lt_of_le a.isLt i.isLt⟩ ⟨b.val, Nat.lt_of_lt_of_le b.isLt j.isLt⟩ := by
  rfl

private theorem dpAux_prefix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ∀ (a b : ℕ) (ha : a ≤ i.val) (hb : b ≤ j.val),
      dpAux (prefixMatrix d i j) a b ha hb =
        dpAux d a b (Nat.le_trans ha (Nat.lt_succ_iff.mp i.isLt))
          (Nat.le_trans hb (Nat.lt_succ_iff.mp j.isLt))
  | 0, 0, _, _ => by simp [dpAux, prefixMatrix]
  | a + 1, 0, ha, _ => by
    unfold dpAux
    rw [dpAux_prefix d i j a 0 (Nat.le_of_succ_le ha) (Nat.zero_le _)]
    simp [prefixMatrix]
  | 0, b + 1, _, hb => by
    unfold dpAux
    rw [dpAux_prefix d i j 0 b (Nat.zero_le _) (Nat.le_of_succ_le hb)]
    simp [prefixMatrix]
  | a + 1, b + 1, ha, hb => by
    unfold dpAux
    rw [dpAux_prefix d i j a (b + 1) (Nat.le_of_succ_le ha) hb,
      dpAux_prefix d i j a b (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb),
      dpAux_prefix d i j (a + 1) b ha (Nat.le_of_succ_le hb)]
    simp [prefixMatrix]

/-- Prefix optimality (`main.tex:301`): every table entry `dpMatrix d i j` equals the discrete
Fréchet distance of the prefix submatrix on `[0..i] × [0..j]`. -/
theorem dpMatrix_eq_discreteFrechetDist_prefix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    dpMatrix d i j = discreteFrechetDist (prefixMatrix d i j) := by
  unfold discreteFrechetDist dpMatrix
  exact (dpAux_prefix d i j i.val j.val le_rfl le_rfl).symm

/-- Monotonicity of `dpMatrix` under a `ValidStep`: if `(a, b) → (a', b')` is a valid step, then
`dpMatrix d a' b' ≤ max (dpMatrix d a b) (d a' b')`. -/
theorem dpMatrix_le_of_validStep {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    {p q : Fin (m + 1) × Fin (n + 1)} (h : ValidStep p q) :
    dpMatrix d q.1 q.2 ≤ max (dpMatrix d p.1 p.2) (d q.1 q.2) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · dsimp only at ha hb
    have hb' : b' = b := Fin.ext hb
    subst hb'
    have ha_lt : a.val < m := by omega
    let a₀ : Fin m := ⟨a.val, ha_lt⟩
    have ha' : a' = a₀.succ := Fin.ext ha
    have ha0 : a = a₀.castSucc := Fin.ext rfl
    subst ha'
    rw [ha0]
    refine Fin.cases ?_ ?_ b'
    · rw [dpMatrix_succ_zero]
    · intro j
      rw [dpMatrix_succ_succ]
      exact max_le_max_right _ (min_le_left _ _)
  · dsimp only at ha hb
    have ha' : a' = a := Fin.ext ha
    subst ha'
    have hb_lt : b.val < n := by omega
    let b₀ : Fin n := ⟨b.val, hb_lt⟩
    have hb' : b' = b₀.succ := Fin.ext hb
    have hb0 : b = b₀.castSucc := Fin.ext rfl
    subst hb'
    rw [hb0]
    refine Fin.cases ?_ ?_ a'
    · rw [dpMatrix_zero_succ]
    · intro i
      rw [dpMatrix_succ_succ]
      exact max_le_max_right _ (le_trans (min_le_right _ _) (min_le_right _ _))
  · dsimp only at ha hb
    have ha_lt : a.val < m := by omega
    have hb_lt : b.val < n := by omega
    let a₀ : Fin m := ⟨a.val, ha_lt⟩
    let b₀ : Fin n := ⟨b.val, hb_lt⟩
    have ha' : a' = a₀.succ := Fin.ext ha
    have ha0 : a = a₀.castSucc := Fin.ext rfl
    have hb' : b' = b₀.succ := Fin.ext hb
    have hb0 : b = b₀.castSucc := Fin.ext rfl
    subst ha'; subst hb'
    rw [ha0, hb0, dpMatrix_succ_succ]
    exact max_le_max_right _ (le_trans (min_le_right _ _) (min_le_left _ _))

private theorem dpMatrix_le_of_chain {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) {v : α}
    (l : List (Fin (m + 1) × Fin (n + 1))) (hchain : l.IsChain ValidStep)
    (hstart : ∀ p, l.head? = some p → dpMatrix d p.1 p.2 ≤ v)
    (hmem : ∀ p ∈ l, d p.1 p.2 ≤ v) :
    ∀ p ∈ l, dpMatrix d p.1 p.2 ≤ v := by
  induction l with
  | nil => intro p hp; exact (List.not_mem_nil hp).elim
  | cons x xs ih =>
    intro p hp
    have hx : dpMatrix d x.1 x.2 ≤ v := hstart x rfl
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hx
    · cases xs with
      | nil => exact (List.not_mem_nil hp').elim
      | cons y ys =>
        have hxy : ValidStep x y := (List.isChain_cons_cons.mp hchain).1
        have htail : (y :: ys).IsChain ValidStep := (List.isChain_cons_cons.mp hchain).2
        have hy_d : d y.1 y.2 ≤ v := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
        have hy : dpMatrix d y.1 y.2 ≤ v :=
          le_trans (dpMatrix_le_of_validStep d hxy) (max_le hx hy_d)
        refine ih htail ?_ (fun q hq ↦ hmem q (List.mem_cons_of_mem x hq)) p hp'
        intro q hq
        have hqy : q = y := (Option.some.inj hq).symm
        subst hqy
        exact hy

/-- Lower bound: `discreteFrechetDist d` is at most the cost of every valid coupling. -/
theorem discreteFrechetDist_le_cost {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (c : Coupling m n) :
    discreteFrechetDist d ≤ c.cost d := by
  have h := dpMatrix_le_of_chain d c.steps c.chain
    (fun p hp ↦ by
      rw [c.head_eq] at hp
      have hp0 : p = (0, 0) := (Option.some.inj hp).symm
      subst hp0
      simpa only [dpMatrix_zero_zero] using c.entry_le_cost d c.zero_mem)
    (fun p hp ↦ c.entry_le_cost d hp)
  exact h (Fin.last m, Fin.last n) c.last_mem

/-- Existence of an optimal coupling achieving `discreteFrechetDist d`. -/
theorem exists_coupling_cost_eq {α : Type*} [LinearOrder α] :
    ∀ {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α),
      ∃ c : Coupling m n, c.cost d = discreteFrechetDist d
  | 0, 0, d =>
      ⟨Coupling.singleton, by simp [Coupling.cost, Coupling.singleton, discreteFrechetDist]⟩
  | m + 1, 0, d => by
    let d' : Matrix (Fin (m + 1)) (Fin 1) α := Matrix.of fun i j ↦ d i.castSucc j
    rcases exists_coupling_cost_eq d' with ⟨c, hc⟩
    refine ⟨c.snocRow, ?_⟩
    rw [Coupling.cost_snocRow, hc]
    have hmat : d' = prefixMatrix d (Fin.last m).castSucc 0 := by
      ext i j; simp only [d', prefixMatrix, Matrix.of_apply, Fin.eq_zero j]; rfl
    rw [hmat, ← dpMatrix_eq_discreteFrechetDist_prefix d (Fin.last m).castSucc 0]
    exact (dpMatrix_succ_zero d (Fin.last m)).symm
  | 0, n + 1, d => by
    let d' : Matrix (Fin 1) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i j.castSucc
    rcases exists_coupling_cost_eq d' with ⟨c, hc⟩
    refine ⟨c.snocCol, ?_⟩
    rw [Coupling.cost_snocCol, hc]
    have hmat : d' = prefixMatrix d 0 (Fin.last n).castSucc := by
      ext i j; simp only [d', prefixMatrix, Matrix.of_apply, Fin.eq_zero i]; rfl
    rw [hmat, ← dpMatrix_eq_discreteFrechetDist_prefix d 0 (Fin.last n).castSucc]
    exact (dpMatrix_zero_succ d (Fin.last n)).symm
  | m + 1, n + 1, d => by
    let dRow : Matrix (Fin (m + 1)) (Fin (n + 2)) α := Matrix.of fun i j ↦ d i.castSucc j
    let dDiag : Matrix (Fin (m + 1)) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i.castSucc j.castSucc
    let dCol : Matrix (Fin (m + 2)) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i j.castSucc
    have hRow : discreteFrechetDist dRow = dpMatrix d (Fin.last m).castSucc (Fin.last (n + 1)) := by
      have hmat : dRow = prefixMatrix d (Fin.last m).castSucc (Fin.last (n + 1)) := by
        ext i j; rfl
      rw [hmat, ← dpMatrix_eq_discreteFrechetDist_prefix]
    have hDiag : discreteFrechetDist dDiag =
        dpMatrix d (Fin.last m).castSucc (Fin.last n).castSucc := by
      have hmat : dDiag = prefixMatrix d (Fin.last m).castSucc (Fin.last n).castSucc := by
        ext i j; rfl
      rw [hmat, ← dpMatrix_eq_discreteFrechetDist_prefix]
    have hCol : discreteFrechetDist dCol = dpMatrix d (Fin.last (m + 1)) (Fin.last n).castSucc := by
      have hmat : dCol = prefixMatrix d (Fin.last (m + 1)) (Fin.last n).castSucc := by
        ext i j; rfl
      rw [hmat, ← dpMatrix_eq_discreteFrechetDist_prefix]
    have hrec : discreteFrechetDist d =
        max (min (discreteFrechetDist dRow)
          (min (discreteFrechetDist dDiag) (discreteFrechetDist dCol)))
          (d (Fin.last (m + 1)) (Fin.last (n + 1))) := by
      rw [hRow, hDiag, hCol]
      exact dpMatrix_succ_succ d (Fin.last m) (Fin.last n)
    rcases min_choice (discreteFrechetDist dRow)
      (min (discreteFrechetDist dDiag) (discreteFrechetDist dCol)) with h1 | h1
    · rcases exists_coupling_cost_eq dRow with ⟨c, hc⟩
      refine ⟨c.snocRow, ?_⟩
      rw [Coupling.cost_snocRow, hc, hrec, h1]
    · rcases min_choice (discreteFrechetDist dDiag) (discreteFrechetDist dCol) with h2 | h2
      · rcases exists_coupling_cost_eq dDiag with ⟨c, hc⟩
        refine ⟨c.snocDiag, ?_⟩
        rw [Coupling.cost_snocDiag, hc, hrec, h1, h2]
      · rcases exists_coupling_cost_eq dCol with ⟨c, hc⟩
        refine ⟨c.snocCol, ?_⟩
        rw [Coupling.cost_snocCol, hc, hrec, h1, h2]

/-- Variational characterization of the discrete Fréchet distance: `discreteFrechetDist d` is
the least cost among all valid discrete couplings. -/
theorem isLeast_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    IsLeast { v : α | ∃ c : Coupling m n, c.cost d = v } (discreteFrechetDist d) :=
  ⟨exists_coupling_cost_eq d, fun _ ⟨c, hc⟩ ↦ hc ▸ discreteFrechetDist_le_cost d c⟩

/-- Transposing the distance matrix leaves the discrete Fréchet distance unchanged. -/
theorem discreteFrechetDist_transpose {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    discreteFrechetDist d.transpose = discreteFrechetDist d := by
  apply le_antisymm
  · rcases exists_coupling_cost_eq d with ⟨c, hc⟩
    exact le_trans (discreteFrechetDist_le_cost d.transpose c.swap) (by rw [Coupling.cost_swap, hc])
  · rcases exists_coupling_cost_eq d.transpose with ⟨c, hc⟩
    have hsw : c.swap.cost d = c.cost d.transpose := by
      simpa using Coupling.cost_swap c d.transpose
    exact le_trans (discreteFrechetDist_le_cost d c.swap) (hsw.trans hc).le

/-- Nonnegativity of discrete Fréchet distance for nonnegative distance matrices. -/
theorem discreteFrechetDist_nonneg {α : Type*} [LinearOrder α] [Zero α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (hd : ∀ i j, 0 ≤ d i j) :
    0 ≤ discreteFrechetDist d := by
  rcases exists_coupling_cost_eq d with ⟨c, hc⟩
  rw [← hc]
  exact le_trans (hd 0 0) (c.entry_le_cost d c.zero_mem)

/-- Nonnegativity of discrete Fréchet distance between curves in a pseudometric space. -/
theorem discreteFrechetDist_distMatrix_nonneg {S : Type*} [PseudoMetricSpace S] {m n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (n + 1) → S) :
    0 ≤ discreteFrechetDist (distMatrix p q) :=
  discreteFrechetDist_nonneg (distMatrix p q) fun _ _ ↦ dist_nonneg

/-- Self-distance vanishes for any curve in a pseudometric space. -/
theorem discreteFrechetDist_self {S : Type*} [PseudoMetricSpace S] {m : ℕ}
    (p : Fin (m + 1) → S) :
    discreteFrechetDist (distMatrix p p) = 0 := by
  apply le_antisymm
  · refine le_trans (discreteFrechetDist_le_cost (distMatrix p p) (Coupling.diag m)) ?_
    rw [Coupling.cost_le_iff]
    intro x hx
    have h := Coupling.diag_mem_eq hx
    simp [distMatrix, h]
  · exact discreteFrechetDist_distMatrix_nonneg p p

/-- Symmetry of the discrete Fréchet distance (`main.tex:187`). -/
theorem discreteFrechetDist_symm {S : Type*} [PseudoMetricSpace S] {m n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (n + 1) → S) :
    discreteFrechetDist (distMatrix p q) = discreteFrechetDist (distMatrix q p) := by
  rw [← distMatrix_transpose, discreteFrechetDist_transpose]

/-- Lockstep suffix composition of two valid chains sharing an intermediate curve index. -/
private def mergeSteps {m k n : ℕ} :
    List (Fin (m + 1) × Fin (k + 1)) → List (Fin (k + 1) × Fin (n + 1)) →
    List (Fin (m + 1) × Fin (n + 1))
  | [], _ => []
  | _, [] => []
  | [x], [y] => [(x.1, y.2)]
  | x :: x' :: xs, y :: ys =>
      if x'.2 = x.2 then
        (x.1, y.2) :: mergeSteps (x' :: xs) (y :: ys)
      else
        match ys with
        | [] => [(x.1, y.2)]
        | y' :: ys' =>
            if y'.1 = y.1 then
              (x.1, y.2) :: mergeSteps (x :: x' :: xs) (y' :: ys')
            else if x'.1 = x.1 ∧ y'.2 = y.2 then
              mergeSteps (x' :: xs) (y' :: ys')
            else
              (x.1, y.2) :: mergeSteps (x' :: xs) (y' :: ys')
  | [x], y :: y' :: ys =>
      (x.1, y.2) :: mergeSteps [x] (y' :: ys)
termination_by l1 l2 => l1.length + l2.length

private theorem mergeSteps_spec {m k n : ℕ} :
    ∀ (l1 : List (Fin (m + 1) × Fin (k + 1))) (l2 : List (Fin (k + 1) × Fin (n + 1)))
      (x : Fin (m + 1) × Fin (k + 1)) (y : Fin (k + 1) × Fin (n + 1)),
      l1.head? = some x → l2.head? = some y →
      l1.getLast? = some (Fin.last m, Fin.last k) →
      l2.getLast? = some (Fin.last k, Fin.last n) →
      l1.IsChain ValidStep → l2.IsChain ValidStep →
      x.2 = y.1 →
      (mergeSteps l1 l2).head? = some (x.1, y.2) ∧
      (mergeSteps l1 l2).getLast? = some (Fin.last m, Fin.last n) ∧
      (mergeSteps l1 l2).IsChain ValidStep ∧
      ∀ p ∈ mergeSteps l1 l2, ∃ j : Fin (k + 1), (p.1, j) ∈ l1 ∧ (j, p.2) ∈ l2 := by
  intro l1 l2
  induction hn : l1.length + l2.length using Nat.strong_induction_on generalizing l1 l2 with
  | ind N ih =>
    intro x y hx hy hl1 hl2 hc1 hc2 hxy
    match l1, l2 with
    | [], _ => simp at hx
    | _, [] => simp at hy
    | [x₀], [y₀] =>
      have hx0 : x₀ = x := Option.some.inj hx
      have hy0 : y₀ = y := Option.some.inj hy
      subst x₀; subst y₀
      simp only [List.getLast?_singleton, Option.some.injEq] at hl1 hl2
      rw [mergeSteps]
      refine ⟨rfl, ?_, List.isChain_singleton _, ?_⟩
      · simp [hl1, hl2]
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨x.2, List.mem_singleton_self _, by simp [hxy]⟩
    | [x₀], y₀ :: y₁ :: ys =>
      have hx0 : x₀ = x := Option.some.inj hx
      have hy0 : y₀ = y := Option.some.inj hy
      subst x₀; subst y₀
      have hlast1 : x = (Fin.last m, Fin.last k) := Option.some.inj hl1
      have hstep : ValidStep y y₁ := (List.isChain_cons_cons.mp hc2).1
      have htail : (y₁ :: ys).IsChain ValidStep := (List.isChain_cons_cons.mp hc2).2
      have hy1_eq : y₁.1 = y.1 := by
        have hfk : y.1 = Fin.last k := by rw [← hxy, hlast1]
        rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exfalso; have := y₁.1.isLt; rw [h1, hfk] at this; simp at this
        · exact Fin.ext h1
        · exfalso; have := y₁.1.isLt; rw [h1, hfk] at this; simp at this
      have hy2_step : y₁.2.val = y.2.val + 1 := by
        rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exfalso; rw [hy1_eq] at h1; omega
        · exact h2
        · exfalso; rw [hy1_eq] at h1; omega
      have hrec := ih ([x].length + (y₁ :: ys).length) (by simp [← hn])
        [x] (y₁ :: ys) rfl x y₁ rfl rfl hl1 (by simpa using hl2) hc1 htail
        (hxy.trans hy1_eq.symm)
      rcases hrec with ⟨hhead, hlast, hchain, hmem⟩
      have hne : mergeSteps [x] (y₁ :: ys) ≠ [] := by
        intro h; rw [h] at hhead; simp at hhead
      rw [mergeSteps]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hne]
        exact hlast
      · cases hm : mergeSteps [x] (y₁ :: ys) with
        | nil => exact (hne hm).elim
        | cons z zs =>
          rw [hm] at hhead hchain
          have hz : z = (x.1, y₁.2) := Option.some.inj hhead
          subst hz
          exact List.isChain_cons_cons.mpr ⟨Or.inr (Or.inl ⟨rfl, hy2_step⟩), hchain⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨x.2, List.mem_singleton_self _, by simp [hxy]⟩
        · rcases hmem p hp' with ⟨j, hj1, hj2⟩
          exact ⟨j, hj1, List.mem_cons_of_mem y hj2⟩
    | x₀ :: x₁ :: xs, y₀ :: ys =>
      have hx0 : x₀ = x := Option.some.inj hx
      have hy0 : y₀ = y := Option.some.inj hy
      subst x₀; subst y₀
      have hstep1 : ValidStep x x₁ := (List.isChain_cons_cons.mp hc1).1
      have htail1 : (x₁ :: xs).IsChain ValidStep := (List.isChain_cons_cons.mp hc1).2
      by_cases hx2 : x₁.2 = x.2
      · have hx1_step : x₁.1.val = x.1.val + 1 := by
          rcases hstep1 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h1
          · exfalso; rw [hx2] at h2; omega
          · exact h1
        have hrec := ih ((x₁ :: xs).length + (y :: ys).length) (by simp [← hn])
          (x₁ :: xs) (y :: ys) rfl x₁ y rfl rfl (by simpa using hl1) hl2 htail1 hc2
          (hx2.trans hxy)
        rcases hrec with ⟨hhead, hlast, hchain, hmem⟩
        have hne : mergeSteps (x₁ :: xs) (y :: ys) ≠ [] := by
          intro h; rw [h] at hhead; simp at hhead
        have heq : mergeSteps (x :: x₁ :: xs) (y :: ys) =
            (x.1, y.2) :: mergeSteps (x₁ :: xs) (y :: ys) := by
          conv_lhs => unfold mergeSteps
          simp only [hx2, ↓reduceIte]
        rw [heq]
        refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hlast, ?_, ?_⟩
        · cases hm : mergeSteps (x₁ :: xs) (y :: ys) with
          | nil => exact (hne hm).elim
          | cons z zs =>
            rw [hm] at hhead hchain
            have hz : z = (x₁.1, y.2) := Option.some.inj hhead
            subst hz
            exact List.isChain_cons_cons.mpr ⟨Or.inl ⟨hx1_step, rfl⟩, hchain⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨x.2, List.mem_cons_self, by simp [hxy]⟩
          · rcases hmem p hp' with ⟨j, hj1, hj2⟩
            exact ⟨j, List.mem_cons_of_mem x hj1, hj2⟩
      · have hx2_step : x₁.2.val = x.2.val + 1 := by
          rcases hstep1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hx2 (Fin.ext h2)).elim
          · exact h2
          · exact h2
        cases ys with
        | nil =>
          exfalso
          have hlast2 : y = (Fin.last k, Fin.last n) := Option.some.inj hl2
          have := x₁.2.isLt
          rw [hx2_step, hxy, hlast2] at this
          simp at this
        | cons y₁ ys' =>
          have hstep2 : ValidStep y y₁ := (List.isChain_cons_cons.mp hc2).1
          have htail2 : (y₁ :: ys').IsChain ValidStep := (List.isChain_cons_cons.mp hc2).2
          by_cases hy1 : y₁.1 = y.1
          · have hy2_step : y₁.2.val = y.2.val + 1 := by
              rcases hstep2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · exfalso; rw [hy1] at h1; omega
              · exact h2
              · exfalso; rw [hy1] at h1; omega
            have hrec := ih ((x :: x₁ :: xs).length + (y₁ :: ys').length) (by simp [← hn])
              (x :: x₁ :: xs) (y₁ :: ys') rfl x y₁ rfl rfl hl1 (by simpa using hl2)
              hc1 htail2 (hxy.trans hy1.symm)
            rcases hrec with ⟨hhead, hlast, hchain, hmem⟩
            have hne : mergeSteps (x :: x₁ :: xs) (y₁ :: ys') ≠ [] := by
              intro h; rw [h] at hhead; simp at hhead
            have heq : mergeSteps (x :: x₁ :: xs) (y :: y₁ :: ys') =
                (x.1, y.2) :: mergeSteps (x :: x₁ :: xs) (y₁ :: ys') := by
              conv_lhs => unfold mergeSteps
              simp only [hx2, hy1, ↓reduceIte]
            rw [heq]
            refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hlast, ?_, ?_⟩
            · cases hm : mergeSteps (x :: x₁ :: xs) (y₁ :: ys') with
              | nil => exact (hne hm).elim
              | cons z zs =>
                rw [hm] at hhead hchain
                have hz : z = (x.1, y₁.2) := Option.some.inj hhead
                subst hz
                exact List.isChain_cons_cons.mpr ⟨Or.inr (Or.inl ⟨rfl, hy2_step⟩), hchain⟩
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨x.2, List.mem_cons_self, by simp [hxy]⟩
              · rcases hmem p hp' with ⟨j, hj1, hj2⟩
                exact ⟨j, hj1, List.mem_cons_of_mem y hj2⟩
          · have hy1_step : y₁.1.val = y.1.val + 1 := by
              rcases hstep2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact h1
              · exact (hy1 (Fin.ext h1)).elim
              · exact h1
            have hx1y1 : x₁.2 = y₁.1 := Fin.ext (by omega)
            have hrec := ih ((x₁ :: xs).length + (y₁ :: ys').length) (by simp [← hn]; omega)
              (x₁ :: xs) (y₁ :: ys') rfl x₁ y₁ rfl rfl (by simpa using hl1) (by simpa using hl2)
              htail1 htail2 hx1y1
            rcases hrec with ⟨hhead, hlast, hchain, hmem⟩
            by_cases hstut : x₁.1 = x.1 ∧ y₁.2 = y.2
            · have heq : mergeSteps (x :: x₁ :: xs) (y :: y₁ :: ys') =
                  mergeSteps (x₁ :: xs) (y₁ :: ys') := by
                conv_lhs => unfold mergeSteps
                simp only [hx2, hy1, hstut, and_self, ↓reduceIte]
              rw [heq]
              refine ⟨by simpa [hstut.1, hstut.2] using hhead, hlast, hchain, ?_⟩
              intro p hp
              rcases hmem p hp with ⟨j, hj1, hj2⟩
              exact ⟨j, List.mem_cons_of_mem x hj1, List.mem_cons_of_mem y hj2⟩
            · have hne : mergeSteps (x₁ :: xs) (y₁ :: ys') ≠ [] := by
                intro h; rw [h] at hhead; simp at hhead
              have heq : mergeSteps (x :: x₁ :: xs) (y :: y₁ :: ys') =
                  (x.1, y.2) :: mergeSteps (x₁ :: xs) (y₁ :: ys') := by
                conv_lhs => unfold mergeSteps
                simp only [hx2, hy1, hstut, ↓reduceIte]
              rw [heq]
              refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil hne]; exact hlast, ?_, ?_⟩
              · cases hm : mergeSteps (x₁ :: xs) (y₁ :: ys') with
                | nil => exact (hne hm).elim
                | cons z zs =>
                  rw [hm] at hhead hchain
                  have hz : z = (x₁.1, y₁.2) := Option.some.inj hhead
                  subst hz
                  have hvs : ValidStep (x.1, y.2) (x₁.1, y₁.2) := by
                    rcases hstep1 with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact (hx2 (Fin.ext h2)).elim
                    · rcases hstep2 with ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩
                      · exact (hstut ⟨Fin.ext h1, Fin.ext h2'⟩).elim
                      · exact (hy1 (Fin.ext h1')).elim
                      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
                    · rcases hstep2 with ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩
                      · exact Or.inl ⟨h1, h2'⟩
                      · exact (hy1 (Fin.ext h1')).elim
                      · exact Or.inr (Or.inr ⟨h1, h2'⟩)
                  exact List.isChain_cons_cons.mpr ⟨hvs, hchain⟩
              · intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact ⟨x.2, List.mem_cons_self, by simp [hxy]⟩
                · rcases hmem p hp' with ⟨j, hj1, hj2⟩
                  exact ⟨j, List.mem_cons_of_mem x hj1, List.mem_cons_of_mem y hj2⟩

/-- Triangle inequality for the discrete Fréchet distance (`main.tex:187`). -/
theorem discreteFrechetDist_triangle {S : Type*} [PseudoMetricSpace S] {m k n : ℕ}
    (p : Fin (m + 1) → S) (q : Fin (k + 1) → S) (r : Fin (n + 1) → S) :
    discreteFrechetDist (distMatrix p r) ≤
      discreteFrechetDist (distMatrix p q) + discreteFrechetDist (distMatrix q r) := by
  rcases exists_coupling_cost_eq (distMatrix p q) with ⟨c1, hc1⟩
  rcases exists_coupling_cost_eq (distMatrix q r) with ⟨c2, hc2⟩
  have hspec := mergeSteps_spec c1.steps c2.steps (0, 0) (0, 0)
    c1.head_eq c2.head_eq c1.last_eq c2.last_eq c1.chain c2.chain rfl
  rcases hspec with ⟨hhead, hlast, hchain, hmem⟩
  let c : Coupling m n := ⟨mergeSteps c1.steps c2.steps, hhead, hlast, hchain⟩
  refine le_trans (discreteFrechetDist_le_cost (distMatrix p r) c) ?_
  rw [Coupling.cost_le_iff, ← hc1, ← hc2]
  intro x hx
  rcases hmem x hx with ⟨j, hj1, hj2⟩
  have h1 : dist (p x.1) (q j) ≤ c1.cost (distMatrix p q) := c1.entry_le_cost (distMatrix p q) hj1
  have h2 : dist (q j) (r x.2) ≤ c2.cost (distMatrix q r) := c2.entry_le_cost (distMatrix q r) hj2
  exact le_trans (dist_triangle (p x.1) (q j) (r x.2)) (add_le_add h1 h2)

/-- Duplicate vertex `k` of a curve `p`, inserting a consecutive copy immediately after `k`. -/
def stutterCurve {S : Type*} {m : ℕ} (p : Fin (m + 1) → S) (k : Fin (m + 1)) : Fin (m + 2) → S :=
  fun i ↦
    if h : i.val ≤ k.val then
      p ⟨i.val, Nat.lt_of_le_of_lt h k.isLt⟩
    else
      p ⟨i.val - 1, by omega⟩

/-- Matrix whose rows repeat row `k` of `d` consecutively. -/
def stutterRows {α : Type*} {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (k : Fin (m + 1)) : Matrix (Fin (m + 2)) (Fin (n + 1)) α :=
  Matrix.of fun i j ↦
    if h : i.val ≤ k.val then
      d ⟨i.val, Nat.lt_of_le_of_lt h k.isLt⟩ j
    else
      d ⟨i.val - 1, by omega⟩ j

private theorem dpMatrix_le_max_left {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin n) :
    dpMatrix d i j.succ ≤ max (dpMatrix d i j.castSucc) (d i j.succ) := by
  refine Fin.cases ?_ ?_ i
  · rw [dpMatrix_zero_succ]
  · intro i'
    rw [dpMatrix_succ_succ]
    exact max_le_max_right _ (le_trans (min_le_right _ _) (min_le_right _ _))

private theorem dpMatrix_eq_of_dup_row {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 2)) (Fin (n + 1)) α) (k : Fin (m + 1))
    (hdup : ∀ j, d k.succ j = d k.castSucc j) :
    ∀ j : Fin (n + 1), dpMatrix d k.succ j = dpMatrix d k.castSucc j := by
  intro j
  induction j using Fin.induction with
  | zero =>
    rw [dpMatrix_succ_zero, hdup 0]
    exact max_eq_left (entry_le_dpMatrix d k.castSucc 0)
  | succ j' ih =>
    rw [dpMatrix_succ_succ, ih, hdup j'.succ]
    have hle1 : d k.castSucc j'.succ ≤ dpMatrix d k.castSucc j'.succ :=
      entry_le_dpMatrix d k.castSucc j'.succ
    have hle2 : dpMatrix d k.castSucc j'.succ ≤
        max (dpMatrix d k.castSucc j'.castSucc) (d k.castSucc j'.succ) :=
      dpMatrix_le_max_left d k.castSucc j'
    have hmin : min (dpMatrix d k.castSucc j'.succ)
        (min (dpMatrix d k.castSucc j'.castSucc) (dpMatrix d k.castSucc j'.castSucc)) =
        min (dpMatrix d k.castSucc j'.succ) (dpMatrix d k.castSucc j'.castSucc) := by
      rw [min_self]
    rw [hmin]
    rcases le_total (dpMatrix d k.castSucc j'.succ) (dpMatrix d k.castSucc j'.castSucc) with h | h
    · rw [min_eq_left h, max_eq_left hle1]
    · rw [min_eq_right h]
      rcases le_total (dpMatrix d k.castSucc j'.castSucc) (d k.castSucc j'.succ) with h' | h'
      · rw [max_eq_right h']
        exact le_antisymm hle1 (by rwa [max_eq_right h'] at hle2)
      · rw [max_eq_left h']
        exact le_antisymm h (by rwa [max_eq_left h'] at hle2)

/-- Repeating row `k` consecutively does not change `discreteFrechetDist`. -/
theorem discreteFrechetDist_stutterRows {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (k : Fin (m + 1)) :
    discreteFrechetDist (stutterRows d k) = discreteFrechetDist d := by
  have hprefix : ∀ (i : Fin (m + 1)), i.val ≤ k.val →
      ∀ j : Fin (n + 1), dpMatrix (stutterRows d k) i.castSucc j = dpMatrix d i j := by
    intro i hi
    induction i using Fin.induction with
    | zero =>
      intro j
      rw [Fin.castSucc_zero]
      induction j using Fin.induction with
      | zero => simp [stutterRows]
      | succ j' ihj =>
        rw [dpMatrix_zero_succ, dpMatrix_zero_succ, ihj]
        simp [stutterRows]
    | succ i' ihi =>
      intro j
      have hi' : i'.castSucc.val ≤ k.val := Nat.le_of_succ_le hi
      have hsr : ∀ b, stutterRows d k i'.succ.castSucc b = d i'.succ b := fun b ↦ by
        simp only [stutterRows, Matrix.of_apply, Fin.val_castSucc, hi, ↓reduceDIte]
      induction j using Fin.induction with
      | zero =>
        rw [← Fin.succ_castSucc, dpMatrix_succ_zero, dpMatrix_succ_zero, ihi hi' 0,
          Fin.succ_castSucc, hsr 0]
      | succ j' ihj =>
        rw [← Fin.succ_castSucc, dpMatrix_succ_succ, dpMatrix_succ_succ,
          ihi hi' j'.succ, ihi hi' j'.castSucc, Fin.succ_castSucc, ihj, hsr j'.succ]
  have hdup : ∀ j, stutterRows d k k.succ j = stutterRows d k k.castSucc j := by
    intro j
    have h1 : ¬ k.succ.val ≤ k.val := by simp
    have h2 : k.castSucc.val ≤ k.val := le_rfl
    simp only [stutterRows, Matrix.of_apply, h1, h2, ↓reduceDIte]
    rfl
  have hrowk : ∀ j, dpMatrix (stutterRows d k) k.succ j = dpMatrix d k j := by
    intro j
    rw [dpMatrix_eq_of_dup_row (stutterRows d k) k hdup j, hprefix k le_rfl j]
  have hshift : ∀ (i : Fin (m + 1)), k.val ≤ i.val →
      ∀ j : Fin (n + 1), dpMatrix (stutterRows d k) i.succ j = dpMatrix d i j := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro hki j
      have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hki)
      subst hk0
      exact hrowk j
    | succ i' ihi =>
      intro hki j
      rcases Nat.eq_or_lt_of_le hki with hkeq | hklt
      · have hk : k = i'.succ := Fin.ext hkeq
        subst hk
        exact hrowk j
      · have hki' : k.val ≤ i'.castSucc.val := Nat.le_of_lt_succ hklt
        have hnot : ¬ i'.succ.succ.val ≤ k.val := by
          simp only [Fin.val_succ] at hklt ⊢
          omega
        have hsr : ∀ b, stutterRows d k i'.succ.succ b = d i'.succ b := fun b ↦ by
          simp only [stutterRows, Matrix.of_apply, hnot, ↓reduceDIte]
          rfl
        induction j using Fin.induction with
        | zero =>
          rw [dpMatrix_succ_zero, dpMatrix_succ_zero, ← Fin.succ_castSucc, ihi hki' 0, hsr 0]
        | succ j' ihj =>
          rw [dpMatrix_succ_succ, dpMatrix_succ_succ, ← Fin.succ_castSucc, ihi hki' j'.succ,
            ihi hki' j'.castSucc, ihj, hsr j'.succ]
  exact hshift (Fin.last m) (Nat.lt_succ_iff.mp k.isLt) (Fin.last n)

/-- Repeating any vertex consecutively leaves the discrete Fréchet distance invariant
(Section 4, Footnote 1, `main.tex:394`). -/
theorem discreteFrechetDist_stutter_left {S₁ S₂ α : Type*} [LinearOrder α] {m n : ℕ}
    (f : S₁ → S₂ → α) (p : Fin (m + 1) → S₁) (q : Fin (n + 1) → S₂) (k : Fin (m + 1)) :
    discreteFrechetDist (Matrix.of fun i j ↦ f (stutterCurve p k i) (q j)) =
      discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (q j)) := by
  have heq : (Matrix.of fun i j ↦ f (stutterCurve p k i) (q j)) =
      stutterRows (Matrix.of fun i j ↦ f (p i) (q j)) k := by
    ext i j
    simp only [Matrix.of_apply, stutterCurve, stutterRows]
    split_ifs <;> rfl
  rw [heq, discreteFrechetDist_stutterRows]

/-- Right-hand repetition invariance (Section 4, Footnote 1, `main.tex:394`). -/
theorem discreteFrechetDist_stutter_right {S₁ S₂ α : Type*} [LinearOrder α] {m n : ℕ}
    (f : S₁ → S₂ → α) (p : Fin (m + 1) → S₁) (q : Fin (n + 1) → S₂) (k : Fin (n + 1)) :
    discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (stutterCurve q k j)) =
      discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (q j)) := by
  rw [← discreteFrechetDist_transpose]
  have h1 : (Matrix.of fun i j ↦ f (p i) (stutterCurve q k j)).transpose =
      Matrix.of fun j i ↦ f (p i) (stutterCurve q k j) := rfl
  rw [h1, discreteFrechetDist_stutter_left (fun y x ↦ f x y) q p k]
  exact discreteFrechetDist_transpose (Matrix.of fun i j ↦ f (p i) (q j))

/-- Extend a curve of length `m + 1` to length `m' + 1` (`m ≤ m'`) by repeating its terminal vertex
(`main.tex:394`). -/
def padCurve {S : Type*} {m m' : ℕ} (p : Fin (m + 1) → S) (_hm : m ≤ m') : Fin (m' + 1) → S :=
  fun i ↦ p ⟨min i.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Padding a curve to length `m' + 1 ≥ m + 1` by repeating its final vertex preserves the discrete
Fréchet distance (`main.tex:394` and Footnote 1). -/
theorem discreteFrechetDist_pad_left {S₁ S₂ α : Type*} [LinearOrder α] {m m' n : ℕ}
    (f : S₁ → S₂ → α) (p : Fin (m + 1) → S₁) (q : Fin (n + 1) → S₂) (hm : m ≤ m') :
    discreteFrechetDist (Matrix.of fun i j ↦ f (padCurve p hm i) (q j)) =
      discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (q j)) := by
  induction m', hm using Nat.le_induction with
  | base =>
    congr 1
    ext i j
    simp only [Matrix.of_apply, padCurve]
    congr 2
    exact Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt))
  | succ k hk ih =>
    have heq : padCurve p (Nat.le_succ_of_le hk) =
        stutterCurve (padCurve p hk) (Fin.last k) := by
      ext i
      simp only [padCurve, stutterCurve, Fin.val_last]
      split_ifs with h
      · rfl
      · congr 1
        apply Fin.ext
        dsimp only
        omega
    rw [heq, discreteFrechetDist_stutter_left, ih]

/-- Padding the right curve by repeating its final vertex preserves the discrete
Fréchet distance. -/
theorem discreteFrechetDist_pad_right {S₁ S₂ α : Type*} [LinearOrder α] {m n n' : ℕ}
    (f : S₁ → S₂ → α) (p : Fin (m + 1) → S₁) (q : Fin (n + 1) → S₂) (hn : n ≤ n') :
    discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (padCurve q hn j)) =
      discreteFrechetDist (Matrix.of fun i j ↦ f (p i) (q j)) := by
  rw [← discreteFrechetDist_transpose]
  have h1 : (Matrix.of fun i j ↦ f (p i) (padCurve q hn j)).transpose =
      Matrix.of fun j i ↦ f (p i) (padCurve q hn j) := rfl
  rw [h1, discreteFrechetDist_pad_left (fun y x ↦ f x y) q p hn]
  exact discreteFrechetDist_transpose (Matrix.of fun i j ↦ f (p i) (q j))

end Papers.arxiv_2404_05708
