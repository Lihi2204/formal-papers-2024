module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Algorithm 1: Preselection Reorder & Top-$k$ Accuracy Analysis

This module formalizes **Algorithm 1 (`alg:reorder`: Preselection Reorder)** from Section 4.3
(`main.tex:275-302`) and its rank and top-$k$ accuracy properties from Section 5.2
(`main.tex:486-497`, Figure 5) of Zhang–Cerna–Kaliszyk, *Learning Rules Explaining Interactive
Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

## Main definitions

- `preselectionReorderLoop`, `preselectionReorder`: the exact accumulator loop of Algorithm 1
  splitting preselected tactics into `goods` (accepted by learned rules) and `bads` (rejected),
  returning `goods ++ bads`.
- `InTopK`, `topKHits`, `topKAccuracy`, `reorderDataset`: top-$k$ prediction hit predicate and
  dataset-level top-$k$ accuracy (`main.tex:495`).

## Main results

- `preselectionReorder_eq_filter_append`, `preselectionReorder_eq_partition`: exact equivalence of
  Algorithm 1's accumulator loop with stable list partitioning.
- `preselectionReorder_perm`, `nodup_preselectionReorder`, `preselectionReorder_idem`:
  Algorithm 1 produces an idempotent permutation preserving `Nodup` and length (in particular,
  length 50 for $tac_{1..50}$).
- `filter_true_preselectionReorder`, `filter_false_preselectionReorder`,
  `preselectionReorder_accepted_before_rejected`: Algorithm 1 preserves relative $k$-NN order
  within accepted and rejected tactics while placing every accepted tactic before every rejected
  one.
- `idxOf_preselectionReorder_of_accept`, `idxOf_preselectionReorder_le_of_accept`,
  `idxOf_preselectionReorder_lt_iff_of_accept`: exact rank formula for accepted targets (true
  positives never lose rank and strictly gain rank iff an earlier $k$-NN candidate was rejected).
- `idxOf_preselectionReorder_of_reject`, `idxOf_le_preselectionReorder_of_reject`: exact rank
  formula for rejected targets (false negatives move after all accepted candidates).
- `topKHits_reorderDataset_ge_of_no_fn`, `topKHits_reorderDataset_gt_of_promoted`,
  `topKAccuracy_reorderDataset_ge_of_no_fn`: dataset-level top-$k$ accuracy guarantees.
-/

public section

universe u v

namespace Papers.arxiv_2411_01188

/-! ### Algorithm 1: Preselection Reorder (`main.tex:285-302`) -/

/-- Imperative accumulator loop of Algorithm 1 (`alg:reorder`, `main.tex:290-300`): iterates
through `xs`, appending each accepted tactic to the end of `goods` and each rejected tactic to
the end of `bads`, then returning `goods ++ bads`. -/
@[expose]
def preselectionReorderLoop {α : Type u} (accept : α → Bool)
    (xs goods bads : List α) : List α :=
  match xs with
  | [] => goods ++ bads
  | x :: rest =>
    if accept x then
      preselectionReorderLoop accept rest (goods ++ [x]) bads
    else
      preselectionReorderLoop accept rest goods (bads ++ [x])

/-- **Algorithm 1 (`alg:reorder`: Preselection Reorder, `main.tex:285-302`)**: partitions a
$k$-NN preselected tactic sequence `xs` into accepted tactics followed by rejected tactics,
starting from empty `goods` and `bads`. -/
@[expose]
def preselectionReorder {α : Type u} (accept : α → Bool) (xs : List α) : List α :=
  preselectionReorderLoop accept xs [] []

/-- Loop invariant characterizing `preselectionReorderLoop` via `List.filter`. -/
theorem preselectionReorderLoop_eq {α : Type u} (accept : α → Bool) (xs goods bads : List α) :
    preselectionReorderLoop accept xs goods bads =
      (goods ++ xs.filter accept) ++ (bads ++ xs.filter (fun x ↦ !accept x)) := by
  induction xs generalizing goods bads with
  | nil =>
    simp only [preselectionReorderLoop, List.filter_nil, List.append_nil]
  | cons x rest ih =>
    simp only [preselectionReorderLoop]
    cases hx : accept x with
    | true =>
      simp only [↓reduceIte, ih, List.filter_cons, hx, Bool.not_true, Bool.false_eq_true,
        List.append_assoc, List.singleton_append]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih, List.filter_cons, hx, Bool.not_false,
        List.append_assoc, List.singleton_append]

/-- Closed functional form of Algorithm 1: `goods ++ bads` equals
`xs.filter accept ++ xs.filter (fun x ↦ !accept x)`. -/
theorem preselectionReorder_eq_filter_append {α : Type u} (accept : α → Bool) (xs : List α) :
    preselectionReorder accept xs = xs.filter accept ++ xs.filter (fun x ↦ !accept x) := by
  unfold preselectionReorder
  simpa only [List.nil_append] using preselectionReorderLoop_eq accept xs [] []

/-- Equivalence of Algorithm 1 with `List.partition`. -/
theorem preselectionReorder_eq_partition {α : Type u} (accept : α → Bool) (xs : List α) :
    preselectionReorder accept xs = (xs.partition accept).1 ++ (xs.partition accept).2 := by
  rw [preselectionReorder_eq_filter_append, List.partition_eq_filter_filter]
  rfl

/-! ### Permutation, Length, Stability, Separation & Idempotence -/

/-- **Output specification (`main.tex:289`)**: Algorithm 1 always returns a permutation of the
input preselection sequence. -/
theorem preselectionReorder_perm {α : Type u} (accept : α → Bool) (xs : List α) :
    (preselectionReorder accept xs).Perm xs := by
  rw [preselectionReorder_eq_filter_append]
  induction xs with
  | nil => simp only [List.filter_nil, List.append_nil, List.Perm.refl]
  | cons x rest ih =>
    cases hx : accept x with
    | true =>
      simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle).trans (ih.cons x)

/-- Algorithm 1 preserves sequence length (in particular, maps length-50 preselections to
length-50 sequences, `main.tex:288`). -/
@[simp]
theorem length_preselectionReorder {α : Type u} (accept : α → Bool) (xs : List α) :
    (preselectionReorder accept xs).length = xs.length :=
  (preselectionReorder_perm accept xs).length_eq

/-- Algorithm 1 preserves membership. -/
@[simp]
theorem mem_preselectionReorder_iff {α : Type u} (accept : α → Bool) (xs : List α) (x : α) :
    x ∈ preselectionReorder accept xs ↔ x ∈ xs :=
  (preselectionReorder_perm accept xs).mem_iff

/-- Algorithm 1 preserves duplicate-freeness (`Nodup`). -/
theorem nodup_preselectionReorder {α : Type u} {accept : α → Bool} {xs : List α}
    (h : xs.Nodup) : (preselectionReorder accept xs).Nodup :=
  (preselectionReorder_perm accept xs).nodup_iff.mpr h

/-- Stability on accepted tactics: filtering the reordered output for accepted elements yields
the exact same relative $k$-NN order as filtering the input. -/
@[simp]
theorem filter_true_preselectionReorder {α : Type u} (accept : α → Bool) (xs : List α) :
    (preselectionReorder accept xs).filter accept = xs.filter accept := by
  rw [preselectionReorder_eq_filter_append, List.filter_append]
  have h1 : (xs.filter accept).filter accept = xs.filter accept := by
    rw [List.filter_eq_self]
    intro x hx
    exact (List.mem_filter.mp hx).2
  have h2 : (xs.filter (fun x ↦ !accept x)).filter accept = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hnx := (List.mem_filter.mp hx).2
    cases h : accept x with
    | true => simp only [h, Bool.not_true, Bool.false_eq_true] at hnx
    | false => simp only [Bool.false_eq_true, not_false_eq_true]
  rw [h1, h2, List.append_nil]

/-- Stability on rejected tactics: filtering the reordered output for rejected elements yields
the exact same relative $k$-NN order as filtering the input. -/
@[simp]
theorem filter_false_preselectionReorder {α : Type u} (accept : α → Bool) (xs : List α) :
    (preselectionReorder accept xs).filter (fun x ↦ !accept x) =
      xs.filter (fun x ↦ !accept x) := by
  rw [preselectionReorder_eq_filter_append, List.filter_append]
  have h1 : (xs.filter accept).filter (fun x ↦ !accept x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hax := (List.mem_filter.mp hx).2
    simp only [hax, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  have h2 : (xs.filter (fun x ↦ !accept x)).filter (fun x ↦ !accept x) =
      xs.filter (fun x ↦ !accept x) := by
    rw [List.filter_eq_self]
    intro x hx
    exact (List.mem_filter.mp hx).2
  rw [h1, h2, List.nil_append]

/-- Algorithm 1 is idempotent: reordering an already reordered sequence leaves it unchanged. -/
@[simp]
theorem preselectionReorder_idem {α : Type u} (accept : α → Bool) (xs : List α) :
    preselectionReorder accept (preselectionReorder accept xs) = preselectionReorder accept xs := by
  rw [preselectionReorder_eq_filter_append, filter_true_preselectionReorder,
    filter_false_preselectionReorder, ← preselectionReorder_eq_filter_append]

/-- **Partition separation**: in the output of Algorithm 1, every accepted tactic appears at a
strictly smaller index than every rejected tactic. -/
theorem preselectionReorder_accepted_before_rejected {α : Type u} (accept : α → Bool)
    (xs : List α) {i j : ℕ} (hi : i < (preselectionReorder accept xs).length)
    (hj : j < (preselectionReorder accept xs).length)
    (hacc : accept ((preselectionReorder accept xs)[i]'hi) = true)
    (hrej : accept ((preselectionReorder accept xs)[j]'hj) = false) : i < j := by
  set g := xs.filter accept
  set b := xs.filter (fun x ↦ !accept x)
  have heq : preselectionReorder accept xs = g ++ b :=
    preselectionReorder_eq_filter_append accept xs
  have hi_lt : i < g.length := by
    by_contra hge
    have hle : g.length ≤ i := Nat.le_of_not_lt hge
    have hmem : (preselectionReorder accept xs)[i]'hi ∈ b := by
      have hi' : i < (g ++ b).length := by simpa only [heq] using hi
      have hget : (preselectionReorder accept xs)[i]'hi = (g ++ b)[i]'hi' := by
        simp only [heq]
      rw [hget, List.getElem_append_right hle]
      exact List.getElem_mem _
    have hnb := (List.mem_filter.mp hmem).2
    simp only [hacc, Bool.not_true, Bool.false_eq_true] at hnb
  have hj_ge : g.length ≤ j := by
    by_contra hlt
    have hj_lt : j < g.length := Nat.lt_of_not_le hlt
    have hmem : (preselectionReorder accept xs)[j]'hj ∈ g := by
      have hj' : j < (g ++ b).length := by simpa only [heq] using hj
      have hget : (preselectionReorder accept xs)[j]'hj = (g ++ b)[j]'hj' := by
        simp only [heq]
      rw [hget, List.getElem_append_left hj_lt]
      exact List.getElem_mem _
    have hab := (List.mem_filter.mp hmem).2
    rw [hrej] at hab
    cases hab
  omega

/-! ### Exact Rank (`idxOf`) & Top-$k$ Accuracy Theorems (`main.tex:486-497`) -/

/-- Exact index of `a` in `xs.filter p` when `a ∈ xs` and `p a = true`: it equals the number of
elements satisfying `p` strictly preceding the first occurrence of `a` in `xs`. -/
theorem idxOf_filter_eq_countP_take {α : Type u} [DecidableEq α] (p : α → Bool)
    (xs : List α) {a : α} (hmem : a ∈ xs) (hp : p a = true) :
    (xs.filter p).idxOf a = (xs.take (xs.idxOf a)).countP p := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [List.idxOf_cons_self, List.take_zero, List.countP_nil, List.filter_cons, hp,
        ↓reduceIte]
    · have hmem' : a ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxa)
      have hne : (x == a) = false := beq_false_of_ne hxa
      have hidx : (x :: rest).idxOf a = rest.idxOf a + 1 := List.idxOf_cons_ne rest hxa
      rw [hidx, List.take_succ_cons]
      cases hpx : p x with
      | true =>
        simp only [List.filter_cons, hpx, ↓reduceIte, List.countP_cons,
          List.idxOf_cons_ne _ hxa, ih hmem']
      | false =>
        simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.countP_cons,
          Nat.add_zero, ih hmem']

/-- Index in `l₁ ++ l₂` when `a ∈ l₁`. -/
private theorem idxOf_append_of_mem_left {α : Type u} [DecidableEq α] (l₁ l₂ : List α) {a : α}
    (ha : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases ha
  | cons x rest ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [List.cons_append, List.idxOf_cons_self]
    · have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      simp only [List.cons_append, List.idxOf_cons_ne _ hxa, ih ha']

/-- Index in `l₁ ++ l₂` when `a ∉ l₁`. -/
private theorem idxOf_append_of_not_mem_left {α : Type u} [DecidableEq α] (l₁ l₂ : List α) {a : α}
    (ha : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x rest ih =>
    have hxa : x ≠ a := fun h ↦ ha (h ▸ List.mem_cons_self ..)
    have ha' : a ∉ rest := fun h ↦ ha (List.mem_cons_of_mem x h)
    simp only [List.cons_append, List.idxOf_cons_ne _ hxa, List.length_cons, ih ha']
    omega

/-- **Exact rank formula for an accepted target (true positive)**:
when `tac ∈ xs` is accepted by the learned rules, its 0-based rank after Algorithm 1 equals the
number of accepted tactics strictly preceding `tac` in the $k$-NN preselection. -/
theorem idxOf_preselectionReorder_of_accept {α : Type u} [DecidableEq α] (accept : α → Bool)
    (xs : List α) {tac : α} (hmem : tac ∈ xs) (hacc : accept tac = true) :
    (preselectionReorder accept xs).idxOf tac = (xs.take (xs.idxOf tac)).countP accept := by
  rw [preselectionReorder_eq_filter_append]
  have hmemf : tac ∈ xs.filter accept := List.mem_filter.mpr ⟨hmem, hacc⟩
  rw [idxOf_append_of_mem_left _ _ hmemf]
  exact idxOf_filter_eq_countP_take accept xs hmem hacc

/-- **True-positive rank monotonicity**: accepting the expected tactic never worsens its rank. -/
theorem idxOf_preselectionReorder_le_of_accept {α : Type u} [DecidableEq α] (accept : α → Bool)
    (xs : List α) {tac : α} (hmem : tac ∈ xs) (hacc : accept tac = true) :
    (preselectionReorder accept xs).idxOf tac ≤ xs.idxOf tac := by
  rw [idxOf_preselectionReorder_of_accept accept xs hmem hacc]
  exact (List.countP_le_length).trans (List.length_take_le _ _)

/-- Complement partition identity for `List.countP`. -/
private theorem countP_add_countP_not {α : Type u} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun y ↦ !p y) = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases ha : p a <;> simp only [List.countP_cons, ha, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- **Strict rank improvement characterization**: an accepted target `tac ∈ xs` strictly
improves in rank after Algorithm 1 if and only if at least one tactic ranked ahead of `tac` by
$k$-NN is rejected by the learned rules. -/
theorem idxOf_preselectionReorder_lt_iff_of_accept {α : Type u} [DecidableEq α]
    (accept : α → Bool) (xs : List α) {tac : α} (hmem : tac ∈ xs) (hacc : accept tac = true) :
    (preselectionReorder accept xs).idxOf tac < xs.idxOf tac ↔
      ∃ y ∈ xs.take (xs.idxOf tac), accept y = false := by
  rw [idxOf_preselectionReorder_of_accept accept xs hmem hacc]
  have hlt : xs.idxOf tac < xs.length := List.idxOf_lt_length_of_mem hmem
  have hlen : (xs.take (xs.idxOf tac)).length = xs.idxOf tac := List.length_take_of_le (by omega)
  have hsum := countP_add_countP_not accept (xs.take (xs.idxOf tac))
  rw [hlen] at hsum
  have hpos : (xs.take (xs.idxOf tac)).countP accept < xs.idxOf tac ↔
      0 < (xs.take (xs.idxOf tac)).countP (fun y ↦ !accept y) := by omega
  rw [hpos, List.countP_pos_iff]
  simp only [Bool.not_eq_true']

/-- **Exact rank formula for a rejected target (false negative)**:
when `tac ∈ xs` is rejected by the learned rules, its 0-based rank after Algorithm 1 equals the
total number of accepted tactics in `xs` plus the number of rejected tactics strictly preceding
`tac` in `xs`. -/
theorem idxOf_preselectionReorder_of_reject {α : Type u} [DecidableEq α] (accept : α → Bool)
    (xs : List α) {tac : α} (hmem : tac ∈ xs) (hrej : accept tac = false) :
    (preselectionReorder accept xs).idxOf tac =
      xs.countP accept + (xs.take (xs.idxOf tac)).countP (fun x ↦ !accept x) := by
  rw [preselectionReorder_eq_filter_append]
  have hnotmem : tac ∉ xs.filter accept := by
    intro h
    have hacc := (List.mem_filter.mp h).2
    rw [hrej] at hacc
    cases hacc
  rw [idxOf_append_of_not_mem_left _ _ hnotmem, ← List.countP_eq_length_filter]
  congr 1
  exact idxOf_filter_eq_countP_take (fun x ↦ !accept x) xs hmem
    (by simp only [hrej, Bool.not_false])

/-- **False-negative rank degradation**: rejecting the expected tactic never improves its rank. -/
theorem idxOf_le_preselectionReorder_of_reject {α : Type u} [DecidableEq α] (accept : α → Bool)
    (xs : List α) {tac : α} (hmem : tac ∈ xs) (hrej : accept tac = false) :
    xs.idxOf tac ≤ (preselectionReorder accept xs).idxOf tac := by
  rw [idxOf_preselectionReorder_of_reject accept xs hmem hrej]
  have hlt : xs.idxOf tac < xs.length := List.idxOf_lt_length_of_mem hmem
  have hlen : (xs.take (xs.idxOf tac)).length = xs.idxOf tac := List.length_take_of_le (by omega)
  have hsplit : xs.take (xs.idxOf tac) ++ xs.drop (xs.idxOf tac) = xs := List.take_append_drop _ _
  have hacc_ge : (xs.take (xs.idxOf tac)).countP accept ≤ xs.countP accept := by
    conv_rhs => rw [← hsplit]
    rw [List.countP_append]
    omega
  have hsum := countP_add_countP_not accept (xs.take (xs.idxOf tac))
  rw [hlen] at hsum
  omega

/-- Top-$k$ hit predicate (`main.tex:495`): the expected tactic `tac` appears among the first `k`
predictions of `xs`. -/
def InTopK {α : Type u} (k : ℕ) (tac : α) (xs : List α) : Prop :=
  tac ∈ xs.take k

/-- Decidable instance for `InTopK`. -/
instance instDecidableInTopK {α : Type u} [DecidableEq α] (k : ℕ) (tac : α) (xs : List α) :
    Decidable (InTopK k tac xs) :=
  inferInstanceAs (Decidable (tac ∈ xs.take k))

/-- Top-$k$ membership holds iff `tac ∈ xs` and its 0-based rank `xs.idxOf tac` is `< k`. -/
theorem inTopK_iff_mem_and_idxOf_lt {α : Type u} [DecidableEq α] (k : ℕ) (tac : α)
    (xs : List α) : InTopK k tac xs ↔ tac ∈ xs ∧ xs.idxOf tac < k := by
  unfold InTopK
  induction xs generalizing k with
  | nil =>
    simp only [List.take_nil, List.not_mem_nil, false_and]
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.not_mem_nil, Nat.not_lt_zero, and_false]
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons]
      by_cases hxa : x = tac
      · subst hxa
        simp only [true_or, List.idxOf_cons_self, Nat.zero_lt_succ, and_self]
      · have hne : tac ≠ x := Ne.symm hxa
        simp only [hne, false_or, List.idxOf_cons_ne _ hxa, Nat.succ_lt_succ_iff]
        exact ih k'

/-- If the learned rules accept `tac`, Algorithm 1 preserves every top-$k$ hit. -/
theorem inTopK_preselectionReorder_of_accept {α : Type u} (accept : α → Bool)
    (k : ℕ) {tac : α} {xs : List α} (hacc : accept tac = true) (htop : InTopK k tac xs) :
    InTopK k tac (preselectionReorder accept xs) := by
  classical
  rw [inTopK_iff_mem_and_idxOf_lt] at htop ⊢
  refine ⟨(mem_preselectionReorder_iff accept xs tac).mpr htop.1, ?_⟩
  exact lt_of_le_of_lt (idxOf_preselectionReorder_le_of_accept accept xs htop.1 hacc) htop.2

/-- Exact top-$k$ criterion after Algorithm 1 when `tac ∈ xs` is accepted: `tac` lands in the
top $k$ iff fewer than `k` accepted tactics precede `tac` in `xs`. -/
theorem inTopK_preselectionReorder_iff_of_accept {α : Type u} [DecidableEq α] (accept : α → Bool)
    (k : ℕ) {tac : α} {xs : List α} (hmem : tac ∈ xs) (hacc : accept tac = true) :
    InTopK k tac (preselectionReorder accept xs) ↔
      (xs.take (xs.idxOf tac)).countP accept < k := by
  rw [inTopK_iff_mem_and_idxOf_lt, mem_preselectionReorder_iff,
    idxOf_preselectionReorder_of_accept accept xs hmem hacc]
  exact and_iff_right hmem

/-- Number of evaluation examples in `dataset` whose expected tactic appears in the top `k`
predictions (`main.tex:495`). Each entry is `(proofState, expectedTactic, preselectedTactics)`. -/
@[expose]
def topKHits {σ : Type u} {α : Type v} [DecidableEq α] (k : ℕ)
    (dataset : List (σ × α × List α)) : ℕ :=
  dataset.countP (fun e ↦ decide (InTopK k e.2.1 e.2.2))

/-- Empty dataset has zero top-$k$ hits. -/
@[simp]
theorem topKHits_nil {σ : Type u} {α : Type v} [DecidableEq α] (k : ℕ) :
    topKHits (σ := σ) (α := α) k [] = 0 := rfl

/-- Step equation for `topKHits` on a nonempty dataset. -/
@[simp]
theorem topKHits_cons {σ : Type u} {α : Type v} [DecidableEq α] (k : ℕ)
    (e : σ × α × List α) (rest : List (σ × α × List α)) :
    topKHits k (e :: rest) =
      (if InTopK k e.2.1 e.2.2 then 1 else 0) + topKHits k rest := by
  unfold topKHits
  simp only [List.countP_cons, decide_eq_true_eq]
  omega

/-- Top-$k$ accuracy on a dataset (`main.tex:495`): fraction of examples with a top-$k$ hit. -/
@[expose]
noncomputable def topKAccuracy {σ : Type u} {α : Type v} [DecidableEq α] (k : ℕ)
    (dataset : List (σ × α × List α)) : ℝ :=
  (topKHits k dataset : ℝ) / (dataset.length : ℝ)

/-- Definitional unfolding lemma for `topKAccuracy`. -/
theorem topKAccuracy_def {σ : Type u} {α : Type v} [DecidableEq α] (k : ℕ)
    (dataset : List (σ × α × List α)) :
    topKAccuracy k dataset = (topKHits k dataset : ℝ) / (dataset.length : ℝ) := rfl

/-- Apply Algorithm 1 to every preselected tactic sequence in an evaluation dataset. -/
@[expose]
def reorderDataset {σ : Type u} {α : Type v} (accept : σ → α → Bool)
    (dataset : List (σ × α × List α)) : List (σ × α × List α) :=
  dataset.map (fun e ↦ (e.1, e.2.1, preselectionReorder (accept e.1) e.2.2))

/-- Reordering the empty dataset yields the empty dataset. -/
@[simp]
theorem reorderDataset_nil {σ : Type u} {α : Type v} (accept : σ → α → Bool) :
    reorderDataset accept ([] : List (σ × α × List α)) = [] := rfl

/-- Step equation for `reorderDataset` on a nonempty dataset. -/
@[simp]
theorem reorderDataset_cons {σ : Type u} {α : Type v} (accept : σ → α → Bool)
    (e : σ × α × List α) (rest : List (σ × α × List α)) :
    reorderDataset accept (e :: rest) =
      (e.1, e.2.1, preselectionReorder (accept e.1) e.2.2) :: reorderDataset accept rest := rfl

/-- **Dataset top-$k$ hit guarantee (zero false negatives)**: whenever the learned rules accept
every ground-truth tactic present in its $k$-NN preselection, Algorithm 1 produces at least as
many top-$k$ hits as the baseline $k$-NN preselection. -/
theorem topKHits_reorderDataset_ge_of_no_fn {σ : Type u} {α : Type v} [DecidableEq α]
    (accept : σ → α → Bool) (k : ℕ) (dataset : List (σ × α × List α))
    (hNoFN : ∀ e ∈ dataset, e.2.1 ∈ e.2.2 → accept e.1 e.2.1 = true) :
    topKHits k dataset ≤ topKHits k (reorderDataset accept dataset) := by
  induction dataset with
  | nil => simp only [topKHits, reorderDataset, List.map_nil, List.countP_nil, le_refl]
  | cons e rest ih =>
    have hNoFN' : ∀ x ∈ rest, x.2.1 ∈ x.2.2 → accept x.1 x.2.1 = true :=
      fun x hx ↦ hNoFN x (List.mem_cons_of_mem e hx)
    have hrest := ih hNoFN'
    simp only [topKHits, reorderDataset, List.map_cons, List.countP_cons] at hrest ⊢
    by_cases htop : InTopK k e.2.1 e.2.2
    · have hmem : e.2.1 ∈ e.2.2 := ((inTopK_iff_mem_and_idxOf_lt k e.2.1 e.2.2).mp htop).1
      have hacc : accept e.1 e.2.1 = true := hNoFN e (List.mem_cons_self ..) hmem
      have htop' : InTopK k e.2.1 (preselectionReorder (accept e.1) e.2.2) :=
        inTopK_preselectionReorder_of_accept (accept e.1) k hacc htop
      simp only [decide_eq_true htop, decide_eq_true htop', ↓reduceIte]
      omega
    · simp only [decide_eq_false htop, Bool.false_eq_true, ↓reduceIte]
      cases decide (InTopK k e.2.1 (preselectionReorder (accept e.1) e.2.2)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Strict dataset top-$k$ hit improvement**: under zero false negatives, Algorithm 1 strictly
increases top-$k$ hits whenever at least one example outside the baseline top $k$ is promoted
into the top $k$. -/
theorem topKHits_reorderDataset_gt_of_promoted {σ : Type u} {α : Type v} [DecidableEq α]
    (accept : σ → α → Bool) (k : ℕ) (dataset : List (σ × α × List α))
    (hNoFN : ∀ e ∈ dataset, e.2.1 ∈ e.2.2 → accept e.1 e.2.1 = true)
    (hProm : ∃ e ∈ dataset, e.2.1 ∈ e.2.2 ∧ ¬ InTopK k e.2.1 e.2.2 ∧
      (e.2.2.take (e.2.2.idxOf e.2.1)).countP (accept e.1) < k) :
    topKHits k dataset < topKHits k (reorderDataset accept dataset) := by
  induction dataset with
  | nil =>
    rcases hProm with ⟨_, hmem, _⟩
    cases hmem
  | cons e rest ih =>
    have hNoFN' : ∀ x ∈ rest, x.2.1 ∈ x.2.2 → accept x.1 x.2.1 = true :=
      fun x hx ↦ hNoFN x (List.mem_cons_of_mem e hx)
    rcases hProm with ⟨x, hxmem, hxIn, hxNotTop, hxLt⟩
    rcases List.mem_cons.mp hxmem with rfl | hxRest
    · have hrest := topKHits_reorderDataset_ge_of_no_fn accept k rest hNoFN'
      have hacc : accept x.1 x.2.1 = true := hNoFN x (List.mem_cons_self ..) hxIn
      have htop' : InTopK k x.2.1 (preselectionReorder (accept x.1) x.2.2) :=
        (inTopK_preselectionReorder_iff_of_accept (accept x.1) k hxIn hacc).mpr hxLt
      simp only [topKHits, reorderDataset, List.map_cons, List.countP_cons,
        decide_eq_false hxNotTop, decide_eq_true htop', Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      omega
    · have hrest := ih hNoFN' ⟨x, hxRest, hxIn, hxNotTop, hxLt⟩
      simp only [topKHits, reorderDataset, List.map_cons, List.countP_cons] at hrest ⊢
      by_cases htop : InTopK k e.2.1 e.2.2
      · have hmem : e.2.1 ∈ e.2.2 := ((inTopK_iff_mem_and_idxOf_lt k e.2.1 e.2.2).mp htop).1
        have hacc : accept e.1 e.2.1 = true := hNoFN e (List.mem_cons_self ..) hmem
        have htop' : InTopK k e.2.1 (preselectionReorder (accept e.1) e.2.2) :=
          inTopK_preselectionReorder_of_accept (accept e.1) k hacc htop
        simp only [decide_eq_true htop, decide_eq_true htop', ↓reduceIte]
        omega
      · simp only [decide_eq_false htop, Bool.false_eq_true, ↓reduceIte]
        cases decide (InTopK k e.2.1 (preselectionReorder (accept e.1) e.2.2)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Dataset top-$k$ accuracy monotonicity (`main.tex:489, 495`)**: on any dataset with
zero false negatives, top-$k$ accuracy after Algorithm 1 is at least baseline $k$-NN top-$k$
accuracy. -/
theorem topKAccuracy_reorderDataset_ge_of_no_fn {σ : Type u} {α : Type v} [DecidableEq α]
    (accept : σ → α → Bool) (k : ℕ) (dataset : List (σ × α × List α))
    (hNoFN : ∀ e ∈ dataset, e.2.1 ∈ e.2.2 → accept e.1 e.2.1 = true) :
    topKAccuracy k dataset ≤ topKAccuracy k (reorderDataset accept dataset) := by
  unfold topKAccuracy
  simp only [reorderDataset, List.length_map]
  have hle : (topKHits k dataset : ℝ) ≤ (topKHits k (reorderDataset accept dataset) : ℝ) := by
    exact_mod_cast topKHits_reorderDataset_ge_of_no_fn accept k dataset hNoFN
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

end Papers.arxiv_2411_01188
