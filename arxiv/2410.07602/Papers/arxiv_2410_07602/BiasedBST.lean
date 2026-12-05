module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07602.FID
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Succinct Biased Binary Search Tree

Constructive formalization of Properties 3 and 4 (`pro:bst_space` and `pro:bst_time`,
`main.tex:500-506`) from Shibata, Ishihata, and Inenaga, *Packed Acyclic Deterministic Finite
Automata* (`arXiv:2410.07602`).

Given a finite subset `C ⊆ Σ` of a linearly ordered alphabet `Σ` and a positive weight function
`w : Σ → ℕ`, we construct a static weighted-median binary search tree `BiasedBST.build C w`
whose root splits total weight evenly (`2 · w(L) ≤ w(C)` and `2 · w(R) ≤ w(C)`), and encode it
succinctly as `SuccinctBiasedBST.build C w` via Jacobson's 2-bit-per-node BFS bitstring equipped
with `FID.build` plus a BFS-ordered key array.

## Main definitions

* `Papers.arxiv_2410_07602.BiasedBST`, `BiasedBST.build`, `BiasedBST.searchSteps`:
  static weighted-median BST and its exact node-visit count.
* `Papers.arxiv_2410_07602.SuccinctBiasedBST`, `SuccinctBiasedBST.build`,
  `SuccinctBiasedBST.access`, `SuccinctBiasedBST.accessSteps`, `SuccinctBiasedBST.totalBits`:
  Jacobson level-order succinct encoding using `FID` and BFS key array.

## Main results

* `Papers.arxiv_2410_07602.SuccinctBiasedBST.access_build_some_iff`,
  `SuccinctBiasedBST.access_build_isSome_iff`: exact functional correctness of `access`, returning
  the unique BFS position index `idx < C.card` with `keys[idx] = c` iff `c ∈ C`.
* `Papers.arxiv_2410_07602.property3_bst_space_bound`,
  `property3_bst_overhead_isLittleO`, `property3_bst_space_linear`,
  `property3_info_theoretic_bound`: Property 3 (`pro:bst_space`), operational succinct space
  `(2 + ⌈log₂ σ⌉) · |C| + o(|C|)` bits, uniform `O(|C| log σ)` bound for `σ ≥ 2`, and the exact
  information-theoretic bound `⌈log₂(C_s · C(σ, s))⌉ ≤ (2 + ⌊log₂ σ⌋) · s`.
* `Papers.arxiv_2410_07602.property4_bst_time_mem`,
  `property4_bst_time_notMem`, `property4_bst_time_mem_real`,
  `property4_bst_time_notMem_real`: Property 4 (`pro:bst_time`), `O(1 + log(w(C) / w(c)))` time
  for `c ∈ C` and `O(1 + log w(C))` time for `c ∉ C`.
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## Static Weighted-Median Binary Search Tree -/

/-- Binary search tree over keys of type `α`. -/
inductive BiasedBST (α : Type*) where
  | leaf : BiasedBST α
  | node (key : α) (left right : BiasedBST α) : BiasedBST α

namespace BiasedBST

/-- Number of internal nodes in a `BiasedBST`. -/
def size {α : Type*} : BiasedBST α → ℕ
  | .leaf => 0
  | .node _ l r => 1 + l.size + r.size

/-- Whether a tree is an empty leaf. -/
def isLeaf {α : Type*} : BiasedBST α → Bool
  | .leaf => true
  | .node _ _ _ => false

/-- In-order traversal of keys stored in a `BiasedBST`. -/
def inorder {α : Type*} : BiasedBST α → List α
  | .leaf => []
  | .node k l r => l.inorder ++ k :: r.inorder

/-- Number of node visits when searching for `c` in a `BiasedBST`. -/
def searchSteps {α : Type*} [LinearOrder α] (c : α) : BiasedBST α → ℕ
  | .leaf => 0
  | .node k l r =>
    if c = k then 1
    else if c < k then 1 + l.searchSteps c
    else 1 + r.searchSteps c

/-- Sum of weights of elements in a list. -/
def listWeight {α : Type*} (w : α → ℕ) (xs : List α) : ℕ :=
  (xs.map w).sum

private theorem listWeight_nil {α : Type*} (w : α → ℕ) : listWeight w [] = 0 := by
  simp [listWeight]

private theorem listWeight_cons {α : Type*} (w : α → ℕ) (x : α) (xs : List α) :
    listWeight w (x :: xs) = w x + listWeight w xs := by
  simp [listWeight]

private theorem listWeight_append {α : Type*} (w : α → ℕ) (xs ys : List α) :
    listWeight w (xs ++ ys) = listWeight w xs + listWeight w ys := by
  simp [listWeight]

private theorem listWeight_reverse {α : Type*} (w : α → ℕ) (xs : List α) :
    listWeight w xs.reverse = listWeight w xs := by
  unfold listWeight
  rw [List.map_reverse, List.sum_reverse]

private theorem mem_le_listWeight {α : Type*} (w : α → ℕ) {x : α} {xs : List α} (hx : x ∈ xs) :
    w x ≤ listWeight w xs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rw [listWeight_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Scan `x :: xs` to find the first pivot whose cumulative weight reaches at least half of
`total`. -/
private def weightedSplitAux {α : Type*} (w : α → ℕ) (total acc : ℕ) (revLeft : List α) :
    α → List α → List α × α × List α
  | x, [] => (revLeft.reverse, x, [])
  | x, y :: rest =>
    if total ≤ 2 * (acc + w x) then
      (revLeft.reverse, x, y :: rest)
    else
      weightedSplitAux w total (acc + w x) (x :: revLeft) y rest

private theorem weightedSplitAux_spec {α : Type*} (w : α → ℕ) (total : ℕ) :
    ∀ (xs : List α) (x : α) (acc : ℕ) (revLeft : List α),
      acc = listWeight w revLeft →
      acc + listWeight w (x :: xs) = total →
      2 * acc ≤ total →
      let res := weightedSplitAux w total acc revLeft x xs
      res.1 ++ res.2.1 :: res.2.2 = revLeft.reverse ++ x :: xs ∧
      2 * listWeight w res.1 ≤ total ∧
      2 * listWeight w res.2.2 ≤ total := by
  intro xs
  induction xs with
  | nil =>
    intro x acc revLeft hacc htot hle
    simp only [weightedSplitAux, listWeight_reverse, listWeight_nil, Nat.mul_zero, Nat.zero_le,
      and_true, true_and]
    omega
  | cons y rest ih =>
    intro x acc revLeft hacc htot hle
    unfold weightedSplitAux
    split_ifs with hge
    · dsimp only
      refine ⟨rfl, ?_, ?_⟩
      · rw [listWeight_reverse]; omega
      · rw [listWeight_cons] at htot; omega
    · have hacc' : acc + w x = listWeight w (x :: revLeft) := by
        rw [listWeight_cons]; omega
      have htot' : acc + w x + listWeight w (y :: rest) = total := by
        rw [listWeight_cons] at htot; omega
      have hle' : 2 * (acc + w x) ≤ total := by omega
      obtain ⟨hcat, hl, hr⟩ := ih y (acc + w x) (x :: revLeft) hacc' htot' hle'
      refine ⟨?_, hl, hr⟩
      rw [hcat, List.reverse_cons, List.append_assoc]
      rfl

/-- Split a nonempty list `x :: xs` around its weighted median. -/
private def weightedSplit {α : Type*} (w : α → ℕ) (x : α) (xs : List α) :
    List α × α × List α :=
  weightedSplitAux w (listWeight w (x :: xs)) 0 [] x xs

private theorem weightedSplit_spec {α : Type*} (w : α → ℕ) (x : α) (xs : List α) :
    let res := weightedSplit w x xs
    res.1 ++ res.2.1 :: res.2.2 = x :: xs ∧
    2 * listWeight w res.1 ≤ listWeight w (x :: xs) ∧
    2 * listWeight w res.2.2 ≤ listWeight w (x :: xs) := by
  have h := weightedSplitAux_spec w (listWeight w (x :: xs)) xs x 0 []
    (by simp [listWeight]) (by omega) (by omega)
  simpa [weightedSplit] using h

/-- Recursively build a weighted-median `BiasedBST` from a sorted list `xs` using fuel. -/
private def buildSortedAux {α : Type*} (w : α → ℕ) : ℕ → List α → BiasedBST α
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | fuel + 1, x :: xs =>
    let (l, p, r) := weightedSplit w x xs
    .node p (buildSortedAux w fuel l) (buildSortedAux w fuel r)

private theorem buildSortedAux_inorder {α : Type*} (w : α → ℕ) :
    ∀ (fuel : ℕ) (xs : List α), xs.length ≤ fuel → (buildSortedAux w fuel xs).inorder = xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp only [buildSortedAux]
      have hsp := weightedSplit_spec w x rest
      set res := weightedSplit w x rest
      have hlen_eq : res.1.length + 1 + res.2.2.length = rest.length + 1 := by
        have := congrArg List.length hsp.1
        simp only [List.length_append, List.length_cons] at this
        omega
      simp only [List.length_cons] at hlen
      simp only [inorder]
      rw [ih res.1 (by omega), ih res.2.2 (by omega)]
      exact hsp.1

theorem size_eq_inorder_length {α : Type*} (t : BiasedBST α) : t.size = t.inorder.length := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
    simp only [size, inorder, List.length_append, List.length_cons, ihl, ihr]
    omega

/-- Build the static weighted-median `BiasedBST` for a finite set `C` with weights `w`. -/
def build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) : BiasedBST α :=
  let xs := C.sort (· ≤ ·)
  buildSortedAux w xs.length xs

private theorem sort_pairwise_lt {α : Type*} [LinearOrder α] (C : Finset α) :
    (C.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (C.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort C (· ≤ ·)
  have hnd : (C.sort (· ≤ ·)).Nodup := Finset.sort_nodup C (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have hne : (C.sort (· ≤ ·))[i]'hi ≠ (C.sort (· ≤ ·))[j]'hj := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  exact lt_of_le_of_ne h1 hne

private theorem listWeight_sort {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    listWeight w (C.sort (· ≤ ·)) = ∑ c ∈ C, w c := by
  unfold listWeight
  have hnd : (C.sort (· ≤ ·)).Nodup := Finset.sort_nodup C (· ≤ ·)
  have htf : (C.sort (· ≤ ·)).toFinset = C := by
    ext x
    simp
  conv_rhs => rw [← htf]
  exact (List.sum_toFinset w hnd).symm

theorem inorder_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).inorder = C.sort (· ≤ ·) :=
  buildSortedAux_inorder w (C.sort (· ≤ ·)).length (C.sort (· ≤ ·)) (le_refl _)

theorem size_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).size = C.card := by
  rw [size_eq_inorder_length, inorder_build, Finset.length_sort]

/-! ## Weighted Search Depth Bounds (Tree Level) -/

private theorem searchSteps_buildSortedAux_mem {α : Type*} [LinearOrder α] (w : α → ℕ) :
    ∀ (fuel : ℕ) (xs : List α),
      xs.length ≤ fuel →
      xs.Pairwise (· < ·) →
      (∀ y ∈ xs, 0 < w y) →
      ∀ c ∈ xs,
        (buildSortedAux w fuel xs).searchSteps c ≤ 1 + Nat.log 2 (listWeight w xs / w c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen _ _ c hc
    cases xs with
    | nil => simp at hc
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen hpw hpos c hc
    cases xs with
    | nil => simp at hc
    | cons x rest =>
      simp only [buildSortedAux]
      have hsp := weightedSplit_spec w x rest
      set res := weightedSplit w x rest
      set l := res.1
      set p := res.2.1
      set r := res.2.2
      have hcat : l ++ p :: r = x :: rest := hsp.1
      have hlen_eq : l.length + 1 + r.length = rest.length + 1 := by
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_cons] at this
        omega
      simp only [List.length_cons] at hlen
      have hpw_cat : (l ++ p :: r).Pairwise (· < ·) := by rwa [hcat]
      have hpw_l : l.Pairwise (· < ·) := (List.pairwise_append.mp hpw_cat).1
      have hpw_pr : (p :: r).Pairwise (· < ·) := (List.pairwise_append.mp hpw_cat).2.1
      have hpw_r : r.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_pr).2
      have hl_lt_p : ∀ a ∈ l, a < p := fun a ha ↦
        (List.pairwise_append.mp hpw_cat).2.2 a ha p List.mem_cons_self
      have hp_lt_r : ∀ b ∈ r, p < b := (List.pairwise_cons.mp hpw_pr).1
      have hpos_l : ∀ y ∈ l, 0 < w y := fun y hy ↦
        hpos y (hcat ▸ List.mem_append_left _ hy)
      have hpos_r : ∀ y ∈ r, 0 < w y := fun y hy ↦
        hpos y (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem p hy))
      have hc_cat : c ∈ l ++ p :: r := hcat.symm ▸ hc
      unfold searchSteps
      by_cases hcp : c = p
      · simp only [hcp, ↓reduceIte]; omega
      · by_cases hlt : c < p
        · simp only [hcp, ↓reduceIte, hlt]
          have hc_l : c ∈ l := by
            rcases List.mem_append.mp hc_cat with h1 | h2
            · exact h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact absurd rfl hcp
              · exact absurd (lt_trans hlt (hp_lt_r c h3)) (lt_irrefl c)
          have hih := ih l (by omega) hpw_l hpos_l c hc_l
          have hwc_pos : 0 < w c := hpos c hc
          have hwc_le : w c ≤ listWeight w l := mem_le_listWeight w hc_l
          have hq_pos : 1 ≤ listWeight w l / w c := Nat.div_pos hwc_le hwc_pos
          have h2q : 2 * (listWeight w l / w c) ≤ listWeight w (x :: rest) / w c := by
            apply (Nat.le_div_iff_mul_le hwc_pos).mpr
            calc 2 * (listWeight w l / w c) * w c
                = 2 * ((listWeight w l / w c) * w c) := by ring
              _ ≤ 2 * listWeight w l := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
              _ ≤ listWeight w (x :: rest) := hsp.2.1
          have hlog : Nat.log 2 (listWeight w l / w c) + 1 ≤
              Nat.log 2 (listWeight w (x :: rest) / w c) := by
            calc Nat.log 2 (listWeight w l / w c) + 1
                = Nat.log 2 (2 * (listWeight w l / w c)) := by
                  rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
              _ ≤ Nat.log 2 (listWeight w (x :: rest) / w c) := Nat.log_mono_right h2q
          omega
        · simp only [hcp, ↓reduceIte, hlt]
          have hc_r : c ∈ r := by
            rcases List.mem_append.mp hc_cat with h1 | h2
            · exact absurd (hl_lt_p c h1) hlt
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact absurd rfl hcp
              · exact h3
          have hih := ih r (by omega) hpw_r hpos_r c hc_r
          have hwc_pos : 0 < w c := hpos c hc
          have hwc_le : w c ≤ listWeight w r := mem_le_listWeight w hc_r
          have hq_pos : 1 ≤ listWeight w r / w c := Nat.div_pos hwc_le hwc_pos
          have h2q : 2 * (listWeight w r / w c) ≤ listWeight w (x :: rest) / w c := by
            apply (Nat.le_div_iff_mul_le hwc_pos).mpr
            calc 2 * (listWeight w r / w c) * w c
                = 2 * ((listWeight w r / w c) * w c) := by ring
              _ ≤ 2 * listWeight w r := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
              _ ≤ listWeight w (x :: rest) := hsp.2.2
          have hlog : Nat.log 2 (listWeight w r / w c) + 1 ≤
              Nat.log 2 (listWeight w (x :: rest) / w c) := by
            calc Nat.log 2 (listWeight w r / w c) + 1
                = Nat.log 2 (2 * (listWeight w r / w c)) := by
                  rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
              _ ≤ Nat.log 2 (listWeight w (x :: rest) / w c) := Nat.log_mono_right h2q
          omega

private theorem searchSteps_buildSortedAux_le {α : Type*} [LinearOrder α] (w : α → ℕ) :
    ∀ (fuel : ℕ) (xs : List α),
      xs.length ≤ fuel →
      xs ≠ [] →
      (∀ y ∈ xs, 0 < w y) →
      ∀ c : α,
        (buildSortedAux w fuel xs).searchSteps c ≤ 1 + Nat.log 2 (listWeight w xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen hne _ _
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen hne hpos c
    cases xs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      simp only [buildSortedAux]
      have hsp := weightedSplit_spec w x rest
      set res := weightedSplit w x rest
      set l := res.1
      set p := res.2.1
      set r := res.2.2
      have hcat : l ++ p :: r = x :: rest := hsp.1
      have hlen_eq : l.length + 1 + r.length = rest.length + 1 := by
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_cons] at this
        omega
      simp only [List.length_cons] at hlen
      have hpos_l : ∀ y ∈ l, 0 < w y := fun y hy ↦
        hpos y (hcat ▸ List.mem_append_left _ hy)
      have hpos_r : ∀ y ∈ r, 0 < w y := fun y hy ↦
        hpos y (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem p hy))
      unfold searchSteps
      by_cases hcp : c = p
      · simp only [hcp, ↓reduceIte]; omega
      · by_cases hlt : c < p
        · simp only [hcp, ↓reduceIte, hlt]
          cases hl : l with
          | nil =>
            have h0 : (buildSortedAux w fuel []).searchSteps c = 0 := by
              cases fuel <;> rfl
            rw [h0]; omega
          | cons a as =>
            have hne_l : l ≠ [] := by rw [hl]; exact List.cons_ne_nil a as
            have hih := ih l (by omega) hne_l hpos_l c
            have hwl_pos : 0 < listWeight w l := by
              rw [hl, listWeight_cons]
              have := hpos_l a (by rw [hl]; exact List.mem_cons_self)
              omega
            have hlog : Nat.log 2 (listWeight w l) + 1 ≤ Nat.log 2 (listWeight w (x :: rest)) := by
              calc Nat.log 2 (listWeight w l) + 1
                  = Nat.log 2 (2 * listWeight w l) := by
                    rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
                _ ≤ Nat.log 2 (listWeight w (x :: rest)) := Nat.log_mono_right hsp.2.1
            rw [← hl]
            omega
        · simp only [hcp, ↓reduceIte, hlt]
          cases hr : r with
          | nil =>
            have h0 : (buildSortedAux w fuel []).searchSteps c = 0 := by
              cases fuel <;> rfl
            rw [h0]; omega
          | cons a as =>
            have hne_r : r ≠ [] := by rw [hr]; exact List.cons_ne_nil a as
            have hih := ih r (by omega) hne_r hpos_r c
            have hwr_pos : 0 < listWeight w r := by
              rw [hr, listWeight_cons]
              have := hpos_r a (by rw [hr]; exact List.mem_cons_self)
              omega
            have hlog : Nat.log 2 (listWeight w r) + 1 ≤ Nat.log 2 (listWeight w (x :: rest)) := by
              calc Nat.log 2 (listWeight w r) + 1
                  = Nat.log 2 (2 * listWeight w r) := by
                    rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
                _ ≤ Nat.log 2 (listWeight w (x :: rest)) := Nat.log_mono_right hsp.2.2
            rw [← hr]
            omega

theorem searchSteps_build_mem {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hw : ∀ y ∈ C, 0 < w y) {c : α} (hc : c ∈ C) :
    (build C w).searchSteps c ≤ 1 + Nat.log 2 ((∑ x ∈ C, w x) / w c) := by
  unfold build
  rw [← listWeight_sort C w]
  exact searchSteps_buildSortedAux_mem w _ (C.sort (· ≤ ·)) (le_refl _) (sort_pairwise_lt C)
    (fun y hy ↦ hw y ((Finset.mem_sort (· ≤ ·)).mp hy)) c ((Finset.mem_sort (· ≤ ·)).mpr hc)

theorem searchSteps_build_le {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hC : C.Nonempty) (hw : ∀ y ∈ C, 0 < w y) (c : α) :
    (build C w).searchSteps c ≤ 1 + Nat.log 2 (∑ x ∈ C, w x) := by
  unfold build
  rw [← listWeight_sort C w]
  have hne : C.sort (· ≤ ·) ≠ [] := by
    intro hemp
    obtain ⟨a, ha⟩ := hC
    have hmem : a ∈ C.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    rw [hemp] at hmem
    simp at hmem
  exact searchSteps_buildSortedAux_le w _ (C.sort (· ≤ ·)) (le_refl _) hne
    (fun y hy ↦ hw y ((Finset.mem_sort (· ≤ ·)).mp hy)) c

/-! ## Jacobson Level-Order (BFS) Encoding -/

/-- Non-leaf tree nodes represented as `(key, left, right)`. -/
private abbrev NodeEntry (α : Type*) := α × BiasedBST α × BiasedBST α

private def childEntry {α : Type*} : BiasedBST α → List (NodeEntry α)
  | .leaf => []
  | .node k l r => [(k, l, r)]

private def queueSize {α : Type*} : List (NodeEntry α) → ℕ
  | [] => 0
  | (_, l, r) :: rest => 1 + l.size + r.size + queueSize rest

private theorem queueSize_append {α : Type*} (q₁ q₂ : List (NodeEntry α)) :
    queueSize (q₁ ++ q₂) = queueSize q₁ + queueSize q₂ := by
  induction q₁ with
  | nil => simp [queueSize]
  | cons x xs ih =>
    rcases x with ⟨k, l, r⟩
    simp only [List.cons_append, queueSize, ih]
    omega

private theorem queueSize_childEntry {α : Type*} (t : BiasedBST α) :
    queueSize (childEntry t) = t.size := by
  cases t <;> simp [childEntry, queueSize, size]

private theorem length_le_queueSize {α : Type*} (q : List (NodeEntry α)) :
    q.length ≤ queueSize q := by
  induction q with
  | nil => simp [queueSize]
  | cons x xs ih =>
    rcases x with ⟨k, l, r⟩
    simp only [List.length_cons, queueSize]
    omega

/-- Full BFS list of internal `(key, left, right)` triples starting from queue `q`. -/
private def bfsNodesAux {α : Type*} : ℕ → List (NodeEntry α) → List (NodeEntry α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, (k, l, r) :: rest =>
    (k, l, r) :: bfsNodesAux fuel (rest ++ childEntry l ++ childEntry r)

private def bfsBits {α : Type*} (nodes : List (NodeEntry α)) : List Bool :=
  nodes.flatMap fun (_, l, r) ↦ [!l.isLeaf, !r.isLeaf]

private theorem bfsBits_length {α : Type*} (nodes : List (NodeEntry α)) :
    (bfsBits nodes).length = 2 * nodes.length := by
  induction nodes with
  | nil => simp [bfsBits]
  | cons x xs ih =>
    rcases x with ⟨k, l, r⟩
    simp only [bfsBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem bfsBits_getElem_even {α : Type*} (nodes : List (NodeEntry α)) {i : ℕ}
    (hi : i < nodes.length) :
    (bfsBits nodes).getD (2 * i) false = !(nodes[i]'hi).2.1.isLeaf := by
  induction nodes generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨k, l, r⟩
    cases i with
    | zero => simp [bfsBits]
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have h2 : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
      simp only [bfsBits, List.flatMap_cons, h2, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
      simpa [bfsBits, List.getD_eq_getElem?_getD] using ih hj

private theorem bfsBits_getElem_odd {α : Type*} (nodes : List (NodeEntry α)) {i : ℕ}
    (hi : i < nodes.length) :
    (bfsBits nodes).getD (2 * i + 1) false = !(nodes[i]'hi).2.2.isLeaf := by
  induction nodes generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨k, l, r⟩
    cases i with
    | zero => simp [bfsBits]
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      simp only [bfsBits, List.flatMap_cons, h2, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
      simpa [bfsBits, List.getD_eq_getElem?_getD] using ih hj

private theorem bfsNodesAux_length {α : Type*} :
    ∀ (fuel : ℕ) (q : List (NodeEntry α)),
      queueSize q ≤ fuel → (bfsNodesAux fuel q).length = queueSize q := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hq
    cases q with
    | nil => rfl
    | cons x _ =>
      rcases x with ⟨k, l, r⟩
      simp [queueSize] at hq
  | succ fuel ih =>
    intro q hq
    cases q with
    | nil => rfl
    | cons x rest =>
      rcases x with ⟨k, l, r⟩
      simp only [bfsNodesAux, List.length_cons]
      have hqs : queueSize (rest ++ childEntry l ++ childEntry r) =
          queueSize rest + l.size + r.size := by
        rw [queueSize_append, queueSize_append, queueSize_childEntry, queueSize_childEntry]
      simp only [queueSize] at hq
      rw [ih _ (by omega), hqs]
      simp only [queueSize]
      omega

private theorem bfsNodesAux_take_prefix {α : Type*} :
    ∀ (fuel : ℕ) (q : List (NodeEntry α)),
      queueSize q ≤ fuel → (bfsNodesAux fuel q).take q.length = q := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hq
    cases q with
    | nil => rfl
    | cons x _ =>
      rcases x with ⟨k, l, r⟩
      simp [queueSize] at hq
  | succ fuel ih =>
    intro q hq
    cases q with
    | nil => rfl
    | cons x rest =>
      rcases x with ⟨k, l, r⟩
      simp only [bfsNodesAux, List.length_cons, List.take_succ_cons]
      congr 1
      set q' := rest ++ childEntry l ++ childEntry r
      have hqs : queueSize q' ≤ fuel := by
        simp only [q', queueSize_append, queueSize_childEntry]
        simp only [queueSize] at hq
        omega
      have hih := ih q' hqs
      have hle : rest.length ≤ q'.length := by simp [q']
      have htake : (bfsNodesAux fuel q').take rest.length =
          ((bfsNodesAux fuel q').take q'.length).take rest.length := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [htake, hih]
      simp only [q', List.append_assoc, List.take_left]

private theorem childEntry_length {α : Type*} (t : BiasedBST α) :
    (childEntry t).length = if !t.isLeaf then 1 else 0 := by
  cases t <;> rfl

/-- Fundamental Jacobson BFS child-index invariant for arbitrary initial queue `q`. -/
private theorem bfsNodesAux_children {α : Type*} :
    ∀ (fuel : ℕ) (q : List (NodeEntry α)),
      queueSize q ≤ fuel →
      ∀ (i : ℕ) (hi : i < (bfsNodesAux fuel q).length),
        let nodes := bfsNodesAux fuel q
        let (_, l, r) := nodes[i]'hi
        let p := q.length + bitRank (bfsBits nodes) (2 * i)
        (∀ kl ll rl, l = .node kl ll rl →
          ∃ hp : p < nodes.length, nodes[p]'hp = (kl, ll, rl)) ∧
        (∀ kr lr rr, r = .node kr lr rr →
          let p' := p + (if !l.isLeaf then 1 else 0)
          ∃ hp' : p' < nodes.length, nodes[p']'hp' = (kr, lr, rr)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hq i hi
    cases q with
    | nil => simp [bfsNodesAux] at hi
    | cons x _ => rcases x with ⟨k, l, r⟩; simp [queueSize] at hq
  | succ fuel ih =>
    intro q hq i hi
    cases q with
    | nil => simp [bfsNodesAux] at hi
    | cons x rest =>
      rcases x with ⟨k₀, l₀, r₀⟩
      set q' := rest ++ childEntry l₀ ++ childEntry r₀
      have hqs : queueSize q' ≤ fuel := by
        simp only [q', queueSize_append, queueSize_childEntry]
        simp only [queueSize] at hq
        omega
      set nodes' := bfsNodesAux fuel q'
      have hnodes_eq : bfsNodesAux (fuel + 1) ((k₀, l₀, r₀) :: rest) = (k₀, l₀, r₀) :: nodes' := rfl
      cases i with
      | zero =>
        simp only [hnodes_eq, List.getElem_cons_zero, Nat.mul_zero, bitRank_eq, List.take_zero,
          List.count_nil, Nat.add_zero, List.length_cons]
        have hpref := bfsNodesAux_take_prefix fuel q' hqs
        have hlen_q' : q'.length ≤ nodes'.length := by
          rw [bfsNodesAux_length fuel q' hqs]
          exact length_le_queueSize q'
        have hget_q' : ∀ idx (hidx : idx < q'.length),
            nodes'[idx]'(lt_of_lt_of_le hidx hlen_q') = q'[idx]'hidx := by
          intro idx hidx
          have h1 := congrArg (fun L ↦ L[idx]?) hpref
          rw [List.getElem?_take_of_lt hidx, List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem (lt_of_lt_of_le hidx hlen_q')] at h1
          exact Option.some.inj h1
        constructor
        · intro kl ll rl hl
          have hcl : childEntry l₀ = [(kl, ll, rl)] := by rw [hl]; rfl
          have hidx : rest.length < q'.length := by simp [q', hcl]
          refine ⟨by omega, ?_⟩
          simp only [List.getElem_cons_succ]
          rw [hget_q' rest.length hidx]
          simp only [q', hcl, List.append_assoc, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.cons_append, List.getElem_cons_zero]
        · intro kr lr rr hr
          have hcr : childEntry r₀ = [(kr, lr, rr)] := by rw [hr]; rfl
          have hcl_len : (childEntry l₀).length = if !l₀.isLeaf then 1 else 0 :=
            childEntry_length l₀
          have hidx : rest.length + (if !l₀.isLeaf then 1 else 0) < q'.length := by
            simp [q', hcr, hcl_len]
          refine ⟨by omega, ?_⟩
          have hstep_idx : rest.length + 1 + (if !l₀.isLeaf then 1 else 0) =
              (rest.length + (if !l₀.isLeaf then 1 else 0)) + 1 := by omega
          simp only [hstep_idx, List.getElem_cons_succ]
          rw [hget_q' _ hidx]
          simp only [q', hcr, ← hcl_len]
          have hle_eq : (rest ++ childEntry l₀).length = rest.length + (childEntry l₀).length :=
            List.length_append
          rw [List.getElem_append_right (by omega)]
          simp
      | succ j =>
        have hj : j < nodes'.length := by simpa [hnodes_eq] using hi
        have hih := ih q' hqs j hj
        have hbits : bfsBits ((k₀, l₀, r₀) :: nodes') =
            [!l₀.isLeaf, !r₀.isLeaf] ++ bfsBits nodes' := by
          simp [bfsBits]
        have hrank_step : bitRank (bfsBits ((k₀, l₀, r₀) :: nodes')) (2 * (j + 1)) =
            (if !l₀.isLeaf then 1 else 0) + (if !r₀.isLeaf then 1 else 0) +
            bitRank (bfsBits nodes') (2 * j) := by
          rw [bitRank_eq, bitRank_eq, hbits]
          have h2 : 2 * (j + 1) = 2 + 2 * j := by omega
          rw [h2, List.take_add, List.take_left' (by simp : ([!l₀.isLeaf, !r₀.isLeaf]).length = 2),
            List.drop_left' (by simp : ([!l₀.isLeaf, !r₀.isLeaf]).length = 2), List.count_append]
          cases l₀.isLeaf <;> cases r₀.isLeaf <;> simp
        have hq'_len : q'.length = rest.length + (if !l₀.isLeaf then 1 else 0) +
            (if !r₀.isLeaf then 1 else 0) := by
          simp only [q', List.length_append, childEntry_length]
        have hp_eq : ((k₀, l₀, r₀) :: rest).length +
              bitRank (bfsBits ((k₀, l₀, r₀) :: nodes')) (2 * (j + 1)) =
            (q'.length + bitRank (bfsBits nodes') (2 * j)) + 1 := by
          simp only [List.length_cons, hrank_step, hq'_len]
          omega
        simp only [hnodes_eq, List.getElem_cons_succ] at hih ⊢
        constructor
        · intro kl ll rl hl
          obtain ⟨hp', hget'⟩ := hih.1 kl ll rl hl
          refine ⟨by rw [hp_eq]; exact Nat.succ_lt_succ hp', ?_⟩
          simp only [hp_eq, List.getElem_cons_succ]
          exact hget'
        · intro kr lr rr hr
          obtain ⟨hp', hget'⟩ := hih.2 kr lr rr hr
          have hp2_eq : ((k₀, l₀, r₀) :: rest).length +
                bitRank (bfsBits ((k₀, l₀, r₀) :: nodes')) (2 * (j + 1)) +
                (if !(nodes'[j]'hj).2.1.isLeaf then 1 else 0) =
              (q'.length + bitRank (bfsBits nodes') (2 * j) +
                (if !(nodes'[j]'hj).2.1.isLeaf then 1 else 0)) + 1 := by
            omega
          refine ⟨by rw [hp2_eq]; exact Nat.succ_lt_succ hp', ?_⟩
          simp only [hp2_eq, List.getElem_cons_succ]
          exact hget'

/-- Keys extracted in BFS order are a permutation of the union of in-order keys in the queue. -/
private theorem bfsNodesAux_keys_perm {α : Type*} :
    ∀ (fuel : ℕ) (q : List (NodeEntry α)),
      queueSize q ≤ fuel →
      ((bfsNodesAux fuel q).map Prod.fst).Perm
        (q.flatMap fun (k, l, r) ↦ l.inorder ++ k :: r.inorder) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q hq
    cases q with
    | nil => simp [bfsNodesAux]
    | cons x _ => rcases x with ⟨k, l, r⟩; simp [queueSize] at hq
  | succ fuel ih =>
    intro q hq
    cases q with
    | nil => simp [bfsNodesAux]
    | cons x rest =>
      rcases x with ⟨k, l, r⟩
      set q' := rest ++ childEntry l ++ childEntry r
      have hqs : queueSize q' ≤ fuel := by
        simp only [q', queueSize_append, queueSize_childEntry]
        simp only [queueSize] at hq
        omega
      have hih := ih q' hqs
      have hflat_child : ∀ t : BiasedBST α,
          ((childEntry t).flatMap fun (k', l', r') ↦ l'.inorder ++ k' :: r'.inorder) =
            t.inorder := by
        intro t
        cases t <;> simp [childEntry, inorder]
      have hflat_q' :
          (q'.flatMap fun (k', l', r') ↦ l'.inorder ++ k' :: r'.inorder) =
          (rest.flatMap fun (k', l', r') ↦ l'.inorder ++ k' :: r'.inorder) ++
            l.inorder ++ r.inorder := by
        simp only [q', List.flatMap_append, hflat_child]
      simp only [bfsNodesAux, List.map_cons, List.flatMap_cons]
      rw [hflat_q'] at hih
      have hstep : (k :: (bfsNodesAux fuel q').map Prod.fst).Perm
          (k :: ((rest.flatMap fun (k', l', r') ↦ l'.inorder ++ k' :: r'.inorder) ++
            l.inorder ++ r.inorder)) := hih.cons k
      refine hstep.trans ?_
      set R := rest.flatMap fun (k', l', r') ↦ l'.inorder ++ k' :: r'.inorder
      have hp1 : (k :: (R ++ l.inorder ++ r.inorder)).Perm
          (R ++ l.inorder ++ r.inorder ++ [k]) :=
        (List.perm_append_singleton k _).symm
      have hp2 : (R ++ l.inorder ++ r.inorder ++ [k]).Perm
          (l.inorder ++ (k :: r.inorder) ++ R) := by
        have ha : (R ++ (l.inorder ++ (r.inorder ++ [k]))).Perm
            (l.inorder ++ (r.inorder ++ [k]) ++ R) := List.perm_append_comm
        have hb : (l.inorder ++ (r.inorder ++ [k]) ++ R).Perm
            (l.inorder ++ (k :: r.inorder) ++ R) := by
          refine List.Perm.append_right R (List.Perm.append_left l.inorder ?_)
          exact List.perm_append_singleton k r.inorder
        simpa [List.append_assoc] using ha.trans hb
      exact hp1.trans hp2

/-- BFS nodes of a `BiasedBST`. -/
private def bfsNodes {α : Type*} (t : BiasedBST α) : List (NodeEntry α) :=
  bfsNodesAux t.size (childEntry t)

private theorem bfsNodes_length {α : Type*} (t : BiasedBST α) :
    (bfsNodes t).length = t.size := by
  unfold bfsNodes
  rw [bfsNodesAux_length t.size (childEntry t) (by rw [queueSize_childEntry]),
    queueSize_childEntry]

private theorem bfsNodes_keys_perm {α : Type*} (t : BiasedBST α) :
    ((bfsNodes t).map Prod.fst).Perm t.inorder := by
  unfold bfsNodes
  have h := bfsNodesAux_keys_perm t.size (childEntry t) (by rw [queueSize_childEntry])
  cases t with
  | leaf => simpa [childEntry, inorder] using h
  | node k l r => simpa [childEntry, inorder] using h

end BiasedBST

/-! ## Succinct Biased Binary Search Tree (`SuccinctBiasedBST`) -/

/-- Succinct representation of a biased BST storing BFS-ordered keys together with a Jacobson
2-bit-per-node `FID` for constant-time child navigation. -/
structure SuccinctBiasedBST (α : Type*) where
  /-- Keys stored in BFS (level-order) index order `0, ..., |C| - 1`. -/
  keys : List α
  /-- Jacobson 2-bit-per-node BFS topology bitstring (`2 · |C|` bits) wrapped in a `FID`. -/
  fid : FID

namespace SuccinctBiasedBST

/-- Construct a `SuccinctBiasedBST` from a `BiasedBST`. -/
def ofTree {α : Type*} (t : BiasedBST α) : SuccinctBiasedBST α :=
  let nodes := BiasedBST.bfsNodes t
  { keys := nodes.map Prod.fst
    fid := FID.build (BiasedBST.bfsBits nodes) }

/-- Construct a `SuccinctBiasedBST` for subset `C ⊆ Σ` and weight function `w : Σ → ℕ`. -/
def build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) : SuccinctBiasedBST α :=
  ofTree (BiasedBST.build C w)

/-- Recursive BFS-indexed search using `FID.access` and `FID.rank`, returning `(pos?, steps)`. -/
private def accessAux {α : Type*} [LinearOrder α] (S : SuccinctBiasedBST α) (c : α) :
    ℕ → ℕ → Option ℕ × ℕ
  | 0, _ => (none, 1)
  | fuel + 1, idx =>
    match S.keys[idx]? with
    | none => (none, 1)
    | some k =>
      if c = k then
        (some idx, 1)
      else if c < k then
        if S.fid.access (2 * idx) then
          let nextIdx := S.fid.rank (2 * idx + 1)
          let res := accessAux S c fuel nextIdx
          (res.1, 2 + S.fid.rankSteps + res.2)
        else
          (none, 2)
      else
        if S.fid.access (2 * idx + 1) then
          let nextIdx := S.fid.rank (2 * idx + 2)
          let res := accessAux S c fuel nextIdx
          (res.1, 2 + S.fid.rankSteps + res.2)
        else
          (none, 2)

/-- `access(B(C, w), c)`: returns the unique BFS position index `idx < |C|` of `c` if `c ∈ C`,
and `none` otherwise. -/
def access {α : Type*} [LinearOrder α] (S : SuccinctBiasedBST α) (c : α) : Option ℕ :=
  if S.keys.isEmpty then none else (accessAux S c S.keys.length 0).1

/-- Exact Word-RAM operation count of `S.access c`. -/
def accessSteps {α : Type*} [LinearOrder α] (S : SuccinctBiasedBST α) (c : α) : ℕ :=
  if S.keys.isEmpty then 1 else (accessAux S c S.keys.length 0).2

/-- Total bit consumption of `S` over an alphabet of size `σ`: `|C| · ⌈log₂ σ⌉` bits for the
packed key array plus `S.fid.totalBits` bits for the `2|C|`-bit Jacobson topology `FID`. -/
def totalBits {α : Type*} (S : SuccinctBiasedBST α) (σ : ℕ) : ℕ :=
  S.keys.length * Nat.clog 2 σ + S.fid.totalBits

theorem keys_length_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).keys.length = C.card := by
  unfold build ofTree
  simp only [List.length_map, BiasedBST.bfsNodes_length, BiasedBST.size_build]

theorem fid_bits_length_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).fid.bits.length = 2 * C.card := by
  unfold build ofTree
  simp only [FID.bits_build, BiasedBST.bfsBits_length, BiasedBST.bfsNodes_length,
    BiasedBST.size_build]

theorem keys_perm_sort_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).keys.Perm (C.sort (· ≤ ·)) := by
  unfold build ofTree
  have h := BiasedBST.bfsNodes_keys_perm (BiasedBST.build C w)
  rwa [BiasedBST.inorder_build] at h

theorem mem_keys_build_iff {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) (c : α) :
    c ∈ (build C w).keys ↔ c ∈ C := by
  rw [(keys_perm_sort_build C w).mem_iff, Finset.mem_sort]

theorem keys_nodup_build {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) :
    (build C w).keys.Nodup :=
  (keys_perm_sort_build C w).nodup_iff.mpr (Finset.sort_nodup C (· ≤ ·))

/-- Step-by-step simulation theorem: `accessAux` on `ofTree root` starting at the BFS index of a
subtree `t` follows the exact BST search path of `t`, returning `some idx` with `keys[idx] = c`
iff `c ∈ t.inorder` in at most `18 · t.searchSteps c` Word-RAM operations. -/
private theorem accessAux_ofTree_spec {α : Type*} [LinearOrder α] (root : BiasedBST α) (c : α) :
    ∀ (t : BiasedBST α),
      t.inorder.Pairwise (· < ·) →
      ∀ (fuel idx : ℕ) (k : α) (l r : BiasedBST α),
        t = .node k l r →
        t.size ≤ fuel →
        ∀ (hi : idx < (BiasedBST.bfsNodes root).length),
          (BiasedBST.bfsNodes root)[idx]'hi = (k, l, r) →
          let res := accessAux (ofTree root) c fuel idx
          res.2 ≤ 18 * t.searchSteps c ∧
          (match res.1 with
           | some pos => ∃ hp : pos < (ofTree root).keys.length,
               (ofTree root).keys[pos]'hp = c ∧ c ∈ t.inorder
           | none => c ∉ t.inorder) := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ _ _ heq; cases heq
  | node k l r ihl ihr =>
    intro hpw fuel idx k' l' r' heq hfuel hi hnode
    cases heq
    have hfuel_pos : 1 ≤ fuel := by
      simp only [BiasedBST.size] at hfuel; omega
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    set nodes := BiasedBST.bfsNodes root
    set U := BiasedBST.bfsBits nodes
    have hU_len : U.length = 2 * nodes.length := BiasedBST.bfsBits_length nodes
    have hkeys_len : (ofTree root).keys.length = nodes.length := by simp [ofTree, nodes]
    have hkey_idx : (ofTree root).keys[idx]? = some k := by
      unfold ofTree
      dsimp only
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, hnode]
      rfl
    have hpw_cat : (l.inorder ++ k :: r.inorder).Pairwise (· < ·) := hpw
    have hpw_l : l.inorder.Pairwise (· < ·) := (List.pairwise_append.mp hpw_cat).1
    have hpw_kr : (k :: r.inorder).Pairwise (· < ·) := (List.pairwise_append.mp hpw_cat).2.1
    have hpw_r : r.inorder.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_kr).2
    have hl_lt_k : ∀ a ∈ l.inorder, a < k := fun a ha ↦
      (List.pairwise_append.mp hpw_cat).2.2 a ha k List.mem_cons_self
    have hk_lt_r : ∀ b ∈ r.inorder, k < b := (List.pairwise_cons.mp hpw_kr).1
    have hroot_ne : root ≠ .leaf := by
      intro hleaf
      have : nodes.length = 0 := by
        simp [nodes, BiasedBST.bfsNodes_length, hleaf, BiasedBST.size]
      omega
    have hchild :
        (∀ kl ll rl, (nodes[idx]'hi).2.1 = .node kl ll rl →
          ∃ hp : 1 + bitRank U (2 * idx) < nodes.length,
            nodes[1 + bitRank U (2 * idx)]'hp = (kl, ll, rl)) ∧
        (∀ kr lr rr, (nodes[idx]'hi).2.2 = .node kr lr rr →
          ∃ hp' : 1 + bitRank U (2 * idx) + (if !(nodes[idx]'hi).2.1.isLeaf then 1 else 0) <
              nodes.length,
            nodes[1 + bitRank U (2 * idx) + (if !(nodes[idx]'hi).2.1.isLeaf then 1 else 0)]'hp' =
              (kr, lr, rr)) := by
      have h0 := BiasedBST.bfsNodesAux_children root.size (BiasedBST.childEntry root)
        (by rw [BiasedBST.queueSize_childEntry]) idx hi
      have hqlen : (BiasedBST.childEntry root).length = 1 := by
        cases hroot_eq : root with
        | leaf => exact absurd hroot_eq hroot_ne
        | node _ _ _ => rfl
      simp only [hqlen] at h0
      exact h0
    have hnode' : nodes[idx]'hi = (k, l, r) := hnode
    rw [hnode'] at hchild
    unfold accessAux
    rw [hkey_idx]
    simp only [BiasedBST.searchSteps]
    by_cases hck : c = k
    · simp only [hck, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      refine ⟨by rw [hkeys_len]; exact hi, ?_, ?_⟩
      · have hget := List.getElem?_eq_getElem
          (by rw [hkeys_len]; exact hi : idx < (ofTree root).keys.length)
        rw [hkey_idx] at hget
        exact (Option.some.inj hget).symm
      · simp [BiasedBST.inorder]
    · simp only [hck, ↓reduceIte]
      by_cases hlt : c < k
      · simp only [hlt, ↓reduceIte]
        have hacc : (ofTree root).fid.access (2 * idx) = !l.isLeaf := by
          simp only [ofTree, FID.access_build, bitAccess_eq]
          have h1 := BiasedBST.bfsBits_getElem_even nodes hi
          rw [hnode'] at h1
          exact h1
        rw [hacc]
        rcases (by cases l <;> simp : l = .leaf ∨ ∃ kl ll rl, l = .node kl ll rl) with
          hl_eq | ⟨kl, ll, rl, hl_eq⟩
        · have hl_leaf : (!l.isLeaf) = false := by rw [hl_eq]; rfl
          simp only [hl_leaf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          intro hc_in
          simp only [BiasedBST.inorder, hl_eq, List.nil_append, List.mem_cons] at hc_in
          rcases hc_in with rfl | hc_r
          · exact hck rfl
          · exact absurd (lt_trans hlt (hk_lt_r c hc_r)) (lt_irrefl c)
        · have hl_nleaf : (!l.isLeaf) = true := by rw [hl_eq]; rfl
          simp only [hl_nleaf, ↓reduceIte]
          have hrank_eq : (ofTree root).fid.rank (2 * idx + 1) =
              1 + bitRank U (2 * idx) := by
            have hle_U : 2 * idx + 1 ≤ U.length := by omega
            have hr1 : (ofTree root).fid.rank (2 * idx + 1) = bitRank U (2 * idx + 1) :=
              FID.rank_build U hle_U
            rw [hr1, bitRank_add]
            have hbit_true : U.getD (2 * idx) false = true := by
              have h1 := BiasedBST.bfsBits_getElem_even nodes hi
              rw [hnode', hl_eq] at h1
              exact h1
            have hlt_U : 2 * idx < U.length := by omega
            have htake1 : (U.drop (2 * idx)).take 1 = [U[2 * idx]'hlt_U] := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
                List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt_U]
              rfl
            have hval_true : U[2 * idx]'hlt_U = true := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_U] using hbit_true
            rw [htake1, hval_true]
            simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]
            omega
          rw [hrank_eq]
          obtain ⟨hp, hget_p⟩ := hchild.1 kl ll rl hl_eq
          have hfuel_l : l.size ≤ fuel' := by
            simp only [BiasedBST.size] at hfuel; omega
          have hih := ihl hpw_l fuel' (1 + bitRank U (2 * idx)) kl ll rl hl_eq hfuel_l hp hget_p
          have hsteps_fid : (ofTree root).fid.rankSteps ≤ 16 := FID.rankSteps_le _
          refine ⟨by omega, ?_⟩
          cases hres : (accessAux (ofTree root) c fuel' (1 + bitRank U (2 * idx))).1 with
          | none =>
            simp only [hres] at hih
            intro hc_in
            simp only [BiasedBST.inorder, List.mem_append, List.mem_cons] at hc_in
            rcases hc_in with hc_l | rfl | hc_r
            · exact hih.2 hc_l
            · exact hck rfl
            · exact absurd (lt_trans hlt (hk_lt_r c hc_r)) (lt_irrefl c)
          | some pos =>
            simp only [hres] at hih
            obtain ⟨hpos, hkey, hmem_l⟩ := hih.2
            refine ⟨hpos, hkey, ?_⟩
            simp only [BiasedBST.inorder, List.mem_append]
            exact Or.inl hmem_l
      · simp only [hlt, ↓reduceIte]
        have hacc : (ofTree root).fid.access (2 * idx + 1) = !r.isLeaf := by
          simp only [ofTree, FID.access_build, bitAccess_eq]
          have h1 := BiasedBST.bfsBits_getElem_odd nodes hi
          rw [hnode'] at h1
          exact h1
        rw [hacc]
        rcases (by cases r <;> simp : r = .leaf ∨ ∃ kr' lr' rr', r = .node kr' lr' rr') with
          hr_eq | ⟨kr', lr', rr', hr_eq⟩
        · have hr_leaf : (!r.isLeaf) = false := by rw [hr_eq]; rfl
          simp only [hr_leaf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          intro hc_in
          simp only [BiasedBST.inorder, hr_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hc_in
          rcases hc_in with hc_l | rfl
          · exact hlt (hl_lt_k c hc_l)
          · exact hck rfl
        · have hr_nleaf : (!r.isLeaf) = true := by rw [hr_eq]; rfl
          simp only [hr_nleaf, ↓reduceIte]
          have hrank_eq : (ofTree root).fid.rank (2 * idx + 2) =
              1 + bitRank U (2 * idx) + (if !l.isLeaf then 1 else 0) := by
            have hle_U : 2 * idx + 2 ≤ U.length := by omega
            have hr1 : (ofTree root).fid.rank (2 * idx + 2) = bitRank U (2 * idx + 2) :=
              FID.rank_build U hle_U
            rw [hr1, bitRank_add]
            have hb0 : U.getD (2 * idx) false = !l.isLeaf := by
              have h1 := BiasedBST.bfsBits_getElem_even nodes hi
              rw [hnode'] at h1
              exact h1
            have hb1 : U.getD (2 * idx + 1) false = true := by
              have h1 := BiasedBST.bfsBits_getElem_odd nodes hi
              rw [hnode', hr_eq] at h1
              exact h1
            have hlt0 : 2 * idx < U.length := by omega
            have hlt1 : 2 * idx + 1 < U.length := by omega
            have htake2 : (U.drop (2 * idx)).take 2 = [U[2 * idx]'hlt0, U[2 * idx + 1]'hlt1] := by
              conv_lhs =>
                rw [show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one,
                  show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append]
              rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero,
                List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]
              rfl
            have hv0 : U[2 * idx]'hlt0 = !l.isLeaf := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0] using hb0
            have hv1 : U[2 * idx + 1]'hlt1 = true := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1] using hb1
            rw [htake2, hv0, hv1]
            cases l.isLeaf <;> simp <;> omega
          rw [hrank_eq]
          obtain ⟨hp, hget_p⟩ := hchild.2 kr' lr' rr' hr_eq
          have hfuel_r : r.size ≤ fuel' := by
            simp only [BiasedBST.size] at hfuel; omega
          have hih := ihr hpw_r fuel' (1 + bitRank U (2 * idx) + (if !l.isLeaf then 1 else 0))
            kr' lr' rr' hr_eq hfuel_r hp hget_p
          have hsteps_fid : (ofTree root).fid.rankSteps ≤ 16 := FID.rankSteps_le _
          refine ⟨by omega, ?_⟩
          cases hres : (accessAux (ofTree root) c fuel'
              (1 + bitRank U (2 * idx) + (if !l.isLeaf then 1 else 0))).1 with
          | none =>
            simp only [hres] at hih
            intro hc_in
            simp only [BiasedBST.inorder, List.mem_append, List.mem_cons] at hc_in
            rcases hc_in with hc_l | rfl | hc_r
            · exact hlt (hl_lt_k c hc_l)
            · exact hck rfl
            · exact hih.2 hc_r
          | some pos =>
            simp only [hres] at hih
            obtain ⟨hpos, hkey, hmem_r⟩ := hih.2
            refine ⟨hpos, hkey, ?_⟩
            simp only [BiasedBST.inorder, List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr hmem_r)

private theorem access_build_core {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ)
    (c : α) :
    (build C w).accessSteps c ≤ 18 * (BiasedBST.build C w).searchSteps c + 1 ∧
    (match (build C w).access c with
     | some pos => ∃ hp : pos < (build C w).keys.length,
         (build C w).keys[pos]'hp = c ∧ c ∈ C
     | none => c ∉ C) := by
  set root := BiasedBST.build C w
  have hord : root.inorder.Pairwise (· < ·) := by
    rw [BiasedBST.inorder_build]
    exact BiasedBST.sort_pairwise_lt C
  have hmem_iff : ∀ x, x ∈ root.inorder ↔ x ∈ C := fun x ↦ by
    rw [BiasedBST.inorder_build, Finset.mem_sort]
  cases hroot : root with
  | leaf =>
    have hemp : (build C w).keys.isEmpty = true := by
      have hlen : (build C w).keys.length = 0 := by
        change (ofTree root).keys.length = 0
        rw [hroot]; rfl
      exact List.isEmpty_iff_length_eq_zero.mpr hlen
    have hnotC : c ∉ C := by
      rw [← hmem_iff, hroot]
      simp [BiasedBST.inorder]
    unfold access accessSteps
    simp only [hemp, ↓reduceIte]
    exact ⟨by omega, hnotC⟩
  | node k l r =>
    have hlen_pos : 0 < (build C w).keys.length := by
      change 0 < (ofTree root).keys.length
      simp only [ofTree, List.length_map, BiasedBST.bfsNodes_length, hroot, BiasedBST.size]
      omega
    have hne : (build C w).keys.isEmpty = false := by
      cases hk : (build C w).keys with
      | nil => simp [hk] at hlen_pos
      | cons _ _ => rfl
    have hi0 : 0 < (BiasedBST.bfsNodes root).length := by
      rw [BiasedBST.bfsNodes_length, hroot, BiasedBST.size]; omega
    have hnode0 : (BiasedBST.bfsNodes root)[0]'hi0 = (k, l, r) := by
      have hpref := BiasedBST.bfsNodesAux_take_prefix root.size (BiasedBST.childEntry root)
        (by rw [BiasedBST.queueSize_childEntry])
      have hce : BiasedBST.childEntry root = [(k, l, r)] := by rw [hroot]; rfl
      have h1 := congrArg (fun L ↦ L[0]?) hpref
      rw [hce, List.length_singleton, List.getElem?_take_of_lt (by omega : 0 < 1),
        List.getElem?_cons_zero] at h1
      rw [← hce] at h1
      change (BiasedBST.bfsNodes root)[0]? = some (k, l, r) at h1
      rw [List.getElem?_eq_getElem hi0] at h1
      exact Option.some.inj h1
    have hfuel_eq : (ofTree root).keys.length = root.size := by
      simp [ofTree, BiasedBST.bfsNodes_length]
    have hspec := accessAux_ofTree_spec root c root hord (ofTree root).keys.length 0 k l r
      hroot (le_of_eq hfuel_eq.symm) hi0 hnode0
    have hbuild_eq : build C w = ofTree root := rfl
    unfold access accessSteps
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hbuild_eq]
    refine ⟨by have := hspec.1; rw [← hroot]; omega, ?_⟩
    cases hres : (accessAux (ofTree root) c (ofTree root).keys.length 0).1 with
    | none =>
      simp only [hres] at hspec
      rw [← hmem_iff]
      exact hspec.2
    | some pos =>
      simp only [hres] at hspec
      obtain ⟨hp, hkey, hmem⟩ := hspec.2
      exact ⟨hp, hkey, (hmem_iff c).mp hmem⟩

/-- Exact characterization of `SuccinctBiasedBST.access` returning `some pos`. -/
theorem access_build_some_iff {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ)
    (c : α) (pos : ℕ) :
    (build C w).access c = some pos ↔
      ∃ hp : pos < (build C w).keys.length, (build C w).keys[pos]'hp = c := by
  have hcore := (access_build_core C w c).2
  constructor
  · intro h
    rw [h] at hcore
    obtain ⟨hp, hk, _⟩ := hcore
    exact ⟨hp, hk⟩
  · rintro ⟨hp, hk⟩
    have hcC : c ∈ C := by
      rw [← mem_keys_build_iff C w c, ← hk]
      exact List.getElem_mem hp
    cases hacc : (build C w).access c with
    | none =>
      rw [hacc] at hcore
      exact absurd hcC hcore
    | some pos' =>
      rw [hacc] at hcore
      obtain ⟨hp', hk', _⟩ := hcore
      have heq : pos' = pos :=
        (List.Nodup.getElem_inj_iff (keys_nodup_build C w)).mp (hk'.trans hk.symm)
      rw [heq]

theorem access_build_isSome_iff {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) (c : α) :
    ((build C w).access c).isSome ↔ c ∈ C := by
  have hcore := (access_build_core C w c).2
  cases hacc : (build C w).access c with
  | none =>
    rw [hacc] at hcore
    simp [hcore]
  | some pos =>
    rw [hacc] at hcore
    simp [hcore.2.2]

theorem access_build_none_iff {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ) (c : α) :
    (build C w).access c = none ↔ c ∉ C := by
  rw [← Option.not_isSome_iff_eq_none, access_build_isSome_iff]

end SuccinctBiasedBST

/-! ## Property 3: Space Complexity of Succinct Biased BST (`pro:bst_space`) -/

/-- **Property 3 (`pro:bst_space`, `main.tex:500-502`), operational bound**:
`SuccinctBiasedBST.build C w` uses at most `(2 + ⌈log₂ σ⌉) · |C| + fidOverheadBound (2 · |C|)`
bits, where `fidOverheadBound (2 · s) = o(s)` (`property3_bst_overhead_isLittleO`). -/
theorem property3_bst_space_bound {α : Type*} [LinearOrder α] (C : Finset α) (w : α → ℕ)
    (σ : ℕ) :
    (SuccinctBiasedBST.build C w).totalBits σ ≤
      (2 + Nat.clog 2 σ) * C.card + fidOverheadBound (2 * C.card) := by
  unfold SuccinctBiasedBST.totalBits
  rw [SuccinctBiasedBST.keys_length_build]
  have hfid : (SuccinctBiasedBST.build C w).fid.totalBits ≤
      (SuccinctBiasedBST.build C w).fid.bits.length +
      fidOverheadBound (SuccinctBiasedBST.build C w).fid.bits.length := by
    unfold SuccinctBiasedBST.build SuccinctBiasedBST.ofTree
    have h1 := FID.totalBits_build_le (BiasedBST.bfsBits (BiasedBST.bfsNodes (BiasedBST.build C w)))
    simpa [FID.bits_build] using h1
  rw [SuccinctBiasedBST.fid_bits_length_build] at hfid
  calc C.card * Nat.clog 2 σ + (SuccinctBiasedBST.build C w).fid.totalBits
      ≤ C.card * Nat.clog 2 σ + (2 * C.card + fidOverheadBound (2 * C.card)) :=
        Nat.add_le_add_left hfid _
    _ = (2 + Nat.clog 2 σ) * C.card + fidOverheadBound (2 * C.card) := by ring

/-- **Property 3 (`pro:bst_space`, `main.tex:500-502`), asymptotic `o(|C|)` overhead**:
the auxiliary FID space on the `2|C|`-bit topology encoding is `o(|C|)` as `|C| → ∞`. -/
theorem property3_bst_overhead_isLittleO :
    (fun s : ℕ ↦ (fidOverheadBound (2 * s) : ℝ)) =o[Filter.atTop] (fun s : ℕ ↦ (s : ℝ)) := by
  have htend : Filter.Tendsto (fun s : ℕ ↦ 2 * s) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha ↦ by omega⟩
  have hcomp := property5_fid_space_isLittleO.comp_tendsto htend
  have hscale : (fun s : ℕ ↦ ((2 * s : ℕ) : ℝ)) =O[Filter.atTop] (fun s : ℕ ↦ (s : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, Filter.Eventually.of_forall fun s ↦ ?_⟩
    push_cast
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hcomp.trans_isBigO hscale

/-- Uniform `O(|C| log σ)` space bound for `SuccinctBiasedBST` used in Theorem 2 (`main.tex:762`):
there exists a universal constant `C_bst` such that for every alphabet size `σ ≥ 2`, finite subset
`C`, and weight function `w`, the succinct biased BST uses at most `C_bst · |C| · ⌈log₂ σ⌉` bits. -/
theorem property3_bst_space_linear :
    ∃ C_bst : ℕ, ∀ (s σ : ℕ), 2 ≤ σ →
      (2 + Nat.clog 2 σ) * s + fidOverheadBound (2 * s) ≤ C_bst * s * Nat.clog 2 σ := by
  obtain ⟨C_fid, hC_fid⟩ := fidOverheadBound_le_linear
  refine ⟨2 * C_fid + 3, fun s σ hσ ↦ ?_⟩
  have hclog : 1 ≤ Nat.clog 2 σ := by
    have : 2 ^ 0 < σ := by omega
    have hpos : 0 < Nat.clog 2 σ := Nat.clog_pos (by omega) (by omega)
    omega
  have hfid := hC_fid (2 * s)
  calc (2 + Nat.clog 2 σ) * s + fidOverheadBound (2 * s)
      ≤ (2 + Nat.clog 2 σ) * s + C_fid * (2 * s) := Nat.add_le_add_left hfid _
    _ = (2 * C_fid + 2) * s + s * Nat.clog 2 σ := by ring
    _ ≤ (2 * C_fid + 2) * s * Nat.clog 2 σ + s * Nat.clog 2 σ := by
        have h1 : (2 * C_fid + 2) * s * 1 ≤ (2 * C_fid + 2) * s * Nat.clog 2 σ :=
          Nat.mul_le_mul_left _ hclog
        omega
    _ = (2 * C_fid + 3) * s * Nat.clog 2 σ := by ring

private theorem catalan_le_factorial_mul_two_pow : ∀ s : ℕ, catalan s ≤ s.factorial * 2 ^ s
  | 0 => by simp [catalan_zero]
  | 1 => by simp [catalan_one]
  | s + 2 => by
    have ih := catalan_le_factorial_mul_two_pow (s + 1)
    have hrec := Nat.add_two_mul_catalan_succ (s + 1)
    have h4 : catalan (s + 2) ≤ 4 * catalan (s + 1) := by
      have hmul : (s + 3) * catalan (s + 2) ≤ (s + 3) * (4 * catalan (s + 1)) := by
        calc (s + 3) * catalan (s + 2)
            = 2 * (2 * (s + 1) + 1) * catalan (s + 1) := hrec
          _ ≤ (4 * s + 12) * catalan (s + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (s + 3) * (4 * catalan (s + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc catalan (s + 2)
        ≤ 4 * catalan (s + 1) := h4
      _ ≤ 4 * ((s + 1).factorial * 2 ^ (s + 1)) := Nat.mul_le_mul_left 4 ih
      _ = 2 * ((s + 1).factorial * 2 ^ (s + 2)) := by rw [Nat.pow_succ]; ring
      _ ≤ (s + 2) * ((s + 1).factorial * 2 ^ (s + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = (s + 2).factorial * 2 ^ (s + 2) := by rw [Nat.factorial_succ (s + 1)]; ring

/-- **Property 3 (`pro:bst_space`, `main.tex:500-502`), exact information-theoretic bound**:
the number of binary search trees of size `s` over an ordered universe of size `σ` is
`catalan s · C(σ, s)`, whose binary entropy `⌈log₂(C_s · C(σ, s))⌉` is at most
`(2 + ⌊log₂ σ⌋) · s`. -/
theorem property3_info_theoretic_bound (s σ : ℕ) :
    Nat.clog 2 (catalan s * Nat.choose σ s) ≤ (2 + Nat.log 2 σ) * s := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hcat := catalan_le_factorial_mul_two_pow s
  have hchoose : Nat.choose σ s * s.factorial ≤ σ ^ s := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow σ s
  have hσ_le : σ ≤ 2 ^ (Nat.log 2 σ + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) σ)
  have hfac_pos : 0 < s.factorial := Nat.factorial_pos s
  have hmul : catalan s * Nat.choose σ s * s.factorial ≤
      2 ^ ((2 + Nat.log 2 σ) * s) * s.factorial := by
    calc catalan s * Nat.choose σ s * s.factorial
        = catalan s * (Nat.choose σ s * s.factorial) := by ring
      _ ≤ (s.factorial * 2 ^ s) * σ ^ s := Nat.mul_le_mul hcat hchoose
      _ ≤ (s.factorial * 2 ^ s) * (2 ^ (Nat.log 2 σ + 1)) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσ_le s)
      _ = (2 ^ s * 2 ^ ((Nat.log 2 σ + 1) * s)) * s.factorial := by
          rw [← Nat.pow_mul]; ring
      _ = 2 ^ (s + (Nat.log 2 σ + 1) * s) * s.factorial := by rw [← Nat.pow_add]
      _ = 2 ^ ((2 + Nat.log 2 σ) * s) * s.factorial := by congr 2; ring
  exact Nat.le_of_mul_le_mul_right hmul hfac_pos

/-! ## Property 4: Access Time Complexity of Succinct Biased BST (`pro:bst_time`) -/

/-- **Property 4 (`pro:bst_time`, `main.tex:504-506`), member query (exact `ℕ` bound)**:
for `c ∈ C` with positive weights `w`, `access(B(C, w), c)` runs in at most
`18 · (1 + ⌊log₂(w(C) / w(c))⌋) + 1` Word-RAM operations (`O(1 + log(w(C) / w(c)))`). -/
theorem property4_bst_time_mem {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hw : ∀ y ∈ C, 0 < w y) {c : α} (hc : c ∈ C) :
    (SuccinctBiasedBST.build C w).accessSteps c ≤
      18 * (1 + Nat.log 2 ((∑ x ∈ C, w x) / w c)) + 1 := by
  have h1 := (SuccinctBiasedBST.access_build_core C w c).1
  have h2 := BiasedBST.searchSteps_build_mem hw hc
  omega

/-- **Property 4 (`pro:bst_time`, `main.tex:504-506`), non-member / general query (`ℕ` bound)**:
for nonempty `C` with positive weights `w`, `access(B(C, w), c)` runs in at most
`18 · (1 + ⌊log₂ w(C)⌋) + 1` Word-RAM operations (`O(1 + log w(C))`). -/
theorem property4_bst_time_notMem {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hC : C.Nonempty) (hw : ∀ y ∈ C, 0 < w y) (c : α) :
    (SuccinctBiasedBST.build C w).accessSteps c ≤
      18 * (1 + Nat.log 2 (∑ x ∈ C, w x)) + 1 := by
  have h1 := (SuccinctBiasedBST.access_build_core C w c).1
  have h2 := BiasedBST.searchSteps_build_le hC hw c
  omega

private theorem nat_log_le_real_logb {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
  simpa using hpow

/-- **Property 4 (`pro:bst_time`, `main.tex:504-506`), real `log₂` member bound**. -/
theorem property4_bst_time_mem_real {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hw : ∀ y ∈ C, 0 < w y) {c : α} (hc : c ∈ C) :
    ((SuccinctBiasedBST.build C w).accessSteps c : ℝ) ≤
      18 * (1 + Real.logb 2 ((∑ x ∈ C, w x : ℕ) / (w c : ℝ))) + 1 := by
  have hnat := property4_bst_time_mem hw hc
  have hwc : 0 < w c := hw c hc
  have hle_sum : w c ≤ ∑ x ∈ C, w x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc
  have hq_pos : 1 ≤ (∑ x ∈ C, w x) / w c := Nat.div_pos hle_sum hwc
  have hlog1 : (Nat.log 2 ((∑ x ∈ C, w x) / w c) : ℝ) ≤
      Real.logb 2 (((∑ x ∈ C, w x) / w c : ℕ) : ℝ) := nat_log_le_real_logb hq_pos
  have hdiv_le : (((∑ x ∈ C, w x) / w c : ℕ) : ℝ) ≤ (∑ x ∈ C, w x : ℕ) / (w c : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (∑ x ∈ C, w x) (w c)
  have hlog2 : Real.logb 2 (((∑ x ∈ C, w x) / w c : ℕ) : ℝ) ≤
      Real.logb 2 ((∑ x ∈ C, w x : ℕ) / (w c : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
  have hcast : ((SuccinctBiasedBST.build C w).accessSteps c : ℝ) ≤
      18 * (1 + (Nat.log 2 ((∑ x ∈ C, w x) / w c) : ℝ)) + 1 := by exact_mod_cast hnat
  linarith

/-- **Property 4 (`pro:bst_time`, `main.tex:504-506`), real `log₂` general / non-member bound**. -/
theorem property4_bst_time_notMem_real {α : Type*} [LinearOrder α] {C : Finset α} {w : α → ℕ}
    (hC : C.Nonempty) (hw : ∀ y ∈ C, 0 < w y) (c : α) :
    ((SuccinctBiasedBST.build C w).accessSteps c : ℝ) ≤
      18 * (1 + Real.logb 2 (∑ x ∈ C, w x : ℕ)) + 1 := by
  have hnat := property4_bst_time_notMem hC hw c
  obtain ⟨a, ha⟩ := hC
  have hsum_pos : 1 ≤ ∑ x ∈ C, w x :=
    (hw a ha).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
  have hlog := nat_log_le_real_logb hsum_pos
  have hcast : ((SuccinctBiasedBST.build C w).accessSteps c : ℝ) ≤
      18 * (1 + (Nat.log 2 (∑ x ∈ C, w x) : ℝ)) + 1 := by exact_mod_cast hnat
  linarith

end Papers.arxiv_2410_07602
