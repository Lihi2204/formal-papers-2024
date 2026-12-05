module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Tactic.Linarith

/-!
# Semigroup Product Queries, Straight-Line Preprocessing Schemes, and `k`-Covering Sets

This module defines the core mathematical carriers for Alon and Schieber (`arXiv:2406.06321`):

## Main definitions

* `Papers.arxiv_2406_06321.listProd`: associative product of a nonempty list in any `Semigroup`.
* `Papers.arxiv_2406_06321.rangeProd`: Linear Product `s_i ∘ s_{i+1} ∘ ⋯ ∘ s_j` for `i ≤ j`.
* `Papers.arxiv_2406_06321.treeProd`: Tree Product along the unique path from `u` to `v` in a
  tree `T` (`SimpleGraph.IsTree`).
* `Papers.arxiv_2406_06321.PrepProgram`: straight-line semigroup preprocessing program modeling
  Assumptions (1)–(2) (`main.tex`, lines 264–274, 659–663), with combinators `snocInput`,
  `snocMul`, `append`, `mapInput`, `compose`, and unit elimination `MonoidPrepProgram.elimWithOne`.
* `Papers.arxiv_2406_06321.LinearQueryScheme`, `Papers.arxiv_2406_06321.TreeQueryScheme`, and
  `Papers.arxiv_2406_06321.AncTreeQueryScheme`: semigroup-oblivious preprocessing and `k`-step
  query schemes.
* `Papers.arxiv_2406_06321.UnionSemigroup`, `Papers.arxiv_2406_06321.IsKCovering`, and
  `Papers.arxiv_2406_06321.minKCovering`: the commutative idempotent union semigroup and
  `k`-covering sets `P_k(n)` (`main.tex`, lines 671–710).

## Main results

* `Papers.arxiv_2406_06321.LinearQueryScheme.correct` and
  `Papers.arxiv_2406_06321.TreeQueryScheme.correct`: universal correctness across all semigroups
  in all universes via `FreeSemigroup.lift`.
* `Papers.arxiv_2406_06321.minKCovering_le_of_unionSemigroup` and
  `Papers.arxiv_2406_06321.minKCovering_le_linearQueryScheme_size`: reduction proving `P_k(n)`
  lower-bounds the preprocessing size of any `k`-step scheme (even for commutative idempotent
  semigroups).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Nonempty List Products in a Semigroup -/

/-- Associative product of a nonempty list in an arbitrary semigroup. -/
@[expose] def listProd {S : Type*} [Semigroup S] : (l : List S) → l ≠ [] → S
  | [a], _ => a
  | a :: b :: t, _ => a * listProd (b :: t) (List.cons_ne_nil _ _)

/-- Congruence for `listProd` across equal nonempty lists. -/
theorem listProd_congr {S : Type*} [Semigroup S] {l₁ l₂ : List S} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : listProd l₁ h₁ = listProd l₂ h₂ := by
  subst h
  rfl

@[simp]
theorem listProd_singleton {S : Type*} [Semigroup S] (a : S) :
    listProd [a] (List.cons_ne_nil _ _) = a := rfl

/-- Unfolding `listProd` on a cons with nonempty tail. -/
theorem listProd_cons_of_ne_nil {S : Type*} [Semigroup S] (a : S) {t : List S} (ht : t ≠ []) :
    listProd (a :: t) (List.cons_ne_nil _ _) = a * listProd t ht := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons b t' => rfl

/-- Associativity of `listProd` under list concatenation. -/
theorem listProd_append {S : Type*} [Semigroup S] {l₁ l₂ : List S}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      listProd l₁ h₁ * listProd l₂ h₂ := by
  induction l₁ with
  | nil => exact (h₁ rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      simpa using listProd_cons_of_ne_nil a h₂
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil _ _
      calc listProd ((a :: b :: t') ++ l₂) _
          = a * listProd ((b :: t') ++ l₂) (List.append_ne_nil_of_left_ne_nil ht l₂) :=
            listProd_cons_of_ne_nil a _
        _ = a * (listProd (b :: t') ht * listProd l₂ h₂) := by rw [ih ht]
        _ = (a * listProd (b :: t') ht) * listProd l₂ h₂ := (mul_assoc _ _ _).symm
        _ = listProd (a :: b :: t') h₁ * listProd l₂ h₂ := rfl

/-- Semigroup homomorphisms preserve `listProd`. -/
theorem listProd_map {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    {l : List S} (hl : l ≠ []) :
    listProd (l.map f) (by simpa using hl) = f (listProd l hl) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hmt : (b :: t').map f ≠ [] := by simp
      calc listProd ((a :: b :: t').map f) _
          = f a * listProd ((b :: t').map f) hmt :=
            listProd_cons_of_ne_nil (f a) hmt
        _ = f a * f (listProd (b :: t') ht) := by rw [ih ht]
        _ = f (a * listProd (b :: t') ht) := (map_mul f _ _).symm
        _ = f (listProd (a :: b :: t') hl) := rfl

/-- In a monoid, `listProd` agrees with `List.prod`. -/
theorem listProd_eq_prod {M : Type*} [Monoid M] {l : List M} (hl : l ≠ []) :
    listProd l hl = l.prod := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [listProd_cons_of_ne_nil a (List.cons_ne_nil _ _), ih (List.cons_ne_nil _ _),
        ← List.prod_cons]

/-- Reversing a list in the opposite semigroup `MulOpposite S` equals `MulOpposite.op` of the
forward product. -/
theorem listProd_reverse_op {S : Type*} [Semigroup S] {l : List S} (hl : l ≠ []) :
    listProd (l.reverse.map MulOpposite.op) (by simpa using hl) =
      MulOpposite.op (listProd l hl) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hrev : ((a :: b :: t').reverse.map MulOpposite.op) =
          (b :: t').reverse.map MulOpposite.op ++ [MulOpposite.op a] := by
        simp [List.reverse_cons]
      have h1 : (b :: t').reverse.map MulOpposite.op ≠ [] := by simp
      have h2 : [MulOpposite.op a] ≠ [] := List.cons_ne_nil _ _
      rw [listProd_congr hrev _ (List.append_ne_nil_of_left_ne_nil h1 _),
        listProd_append h1 h2, ih ht, listProd_singleton, ← MulOpposite.op_mul]
      rfl

/-! ### Linear Range Product and Tree Path Product -/

/-- The contiguous list of indices `[i, i + 1, ..., j]` in `Fin n` for `i ≤ j`. -/
@[expose] def rangeIndices (n : ℕ) (i j : Fin n) (h : i ≤ j) : List (Fin n) :=
  (List.range (j.1 - i.1 + 1)).attach.map fun ⟨d, hd⟩ ↦
    ⟨i.1 + d, by simp only [List.mem_range] at hd; omega⟩

/-- `rangeIndices` is always nonempty. -/
theorem rangeIndices_ne_nil {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    rangeIndices n i j h ≠ [] := by
  simp [rangeIndices]

/-- `rangeIndices` for a singleton interval `[i, i]`. -/
theorem rangeIndices_self {n : ℕ} (i : Fin n) :
    rangeIndices n i i le_rfl = [i] := by
  apply List.ext_getElem
  · simp [rangeIndices]
  · intro k hk₁ hk₂
    have hk0 : k = 0 := by
      simp only [List.length_singleton] at hk₂
      omega
    subst hk0
    ext
    simp [rangeIndices]

/-- Membership in `rangeIndices n i j h` coincides with `i ≤ x ∧ x ≤ j`. -/
theorem mem_rangeIndices_iff {n : ℕ} {i j x : Fin n} (h : i ≤ j) :
    x ∈ rangeIndices n i j h ↔ i ≤ x ∧ x ≤ j := by
  simp only [rangeIndices, List.mem_map, List.mem_attach, true_and, Subtype.exists,
    List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨by simp only [Fin.le_def]; omega, by simp only [Fin.le_def]; omega⟩
  · rintro ⟨hix, hxj⟩
    refine ⟨x.1 - i.1, by omega, ?_⟩
    ext
    dsimp only
    omega

/-- Splitting `rangeIndices n i j` at any intermediate index `m` with `i ≤ m < j`. -/
theorem rangeIndices_split {n : ℕ} {i m j : Fin n} (h₁ : i ≤ m) (h₂ : m.1 + 1 ≤ j.1) :
    rangeIndices n i m h₁ ++ rangeIndices n ⟨m.1 + 1, by omega⟩ j (by exact h₂) =
      rangeIndices n i j (by exact le_trans h₁ (by exact Nat.le_of_succ_le h₂)) := by
  apply List.ext_getElem
  · simp only [List.length_append, rangeIndices, List.length_map, List.length_attach,
      List.length_range]
    have h₁' : i.1 ≤ m.1 := h₁
    omega
  · intro k hk₁ hk₂
    simp only [rangeIndices, List.length_append, List.length_map, List.length_attach,
      List.length_range] at hk₁ hk₂
    have h₁' : i.1 ≤ m.1 := h₁
    by_cases hlt : k < m.1 - i.1 + 1
    · rw [List.getElem_append_left (by simp [rangeIndices]; omega)]
      ext
      simp [rangeIndices]
    · rw [List.getElem_append_right (by simp [rangeIndices]; omega)]
      ext
      simp only [rangeIndices, List.getElem_map, List.getElem_attach, List.getElem_range,
        List.length_map, List.length_attach, List.length_range]
      omega

/-- The Linear Product `s_i ∘ s_{i+1} ∘ ⋯ ∘ s_j` in an arbitrary semigroup `S`
(`main.tex`, lines 250–253, 443–445). -/
@[expose] def rangeProd {S : Type*} [Semigroup S] {n : ℕ}
    (s : Fin n → S) (i j : Fin n) (h : i ≤ j) : S :=
  listProd ((rangeIndices n i j h).map s) (by simp [rangeIndices_ne_nil])

@[simp]
theorem rangeProd_self {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (i : Fin n) :
    rangeProd s i i le_rfl = s i := by
  simp [rangeProd, rangeIndices_self]

/-- Splitting a Linear Product at an intermediate index `m` (`i ≤ m < j`):
`rangeProd s i m * rangeProd s (m + 1) j = rangeProd s i j`. -/
theorem rangeProd_split {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i m j : Fin n} (h₁ : i ≤ m) (h₂ : m.1 + 1 ≤ j.1) :
    rangeProd s i m h₁ * rangeProd s ⟨m.1 + 1, by omega⟩ j (by exact h₂) =
      rangeProd s i j (by exact le_trans h₁ (by exact Nat.le_of_succ_le h₂)) := by
  unfold rangeProd
  rw [← listProd_append]
  apply listProd_congr
  rw [← List.map_append, rangeIndices_split h₁ h₂]

/-- Extending a Linear Product by one element on the right. -/
theorem rangeProd_succ_right {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i j : Fin n} (h : i ≤ j) (hj : j.1 + 1 < n) :
    rangeProd s i j h * s ⟨j.1 + 1, hj⟩ =
      rangeProd s i ⟨j.1 + 1, hj⟩ (by exact le_trans h (Nat.le_succ j.1)) := by
  simpa using rangeProd_split s h (j := ⟨j.1 + 1, hj⟩) le_rfl

/-- Extending a Linear Product by one element on the left. -/
theorem rangeProd_succ_left {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i j : Fin n} (h : i.1 + 1 ≤ j.1) :
    s i * rangeProd s ⟨i.1 + 1, by omega⟩ j (by exact h) =
      rangeProd s i j (by exact Nat.le_of_succ_le h) := by
  simpa using rangeProd_split s (m := i) le_rfl h

/-- Semigroup homomorphisms preserve `rangeProd`. -/
theorem rangeProd_map {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    {n : ℕ} (s : Fin n → S) (i j : Fin n) (h : i ≤ j) :
    rangeProd (f ∘ s) i j h = f (rangeProd s i j h) := by
  unfold rangeProd
  rw [← listProd_map f]
  apply listProd_congr
  exact List.map_map.symm

/-- Reindexing a `rangeProd` along an order-preserving offset slice `t ↦ offset + t`. -/
theorem rangeProd_slice {S : Type*} [Semigroup S] {n len offset : ℕ}
    (hlen : offset + len ≤ n) (s : Fin n → S) (a b : Fin len) (h : a ≤ b) :
    rangeProd (fun t : Fin len ↦ s ⟨offset + t.1, by omega⟩) a b h =
      rangeProd s ⟨offset + a.1, by omega⟩ ⟨offset + b.1, by omega⟩
        (by exact Nat.add_le_add_left h offset) := by
  unfold rangeProd
  apply listProd_congr
  apply List.ext_getElem
  · simp only [List.length_map, rangeIndices, List.length_attach, List.length_range]
    omega
  · intro k hk₁ hk₂
    simp only [List.getElem_map, rangeIndices, List.getElem_attach, List.getElem_range]
    congr 1
    ext
    dsimp only
    omega

/-- The Tree Product along the unique simple path from `u` to `v` in a tree `T`
(`main.tex`, lines 255–261, 811–816). -/
noncomputable def treeProd {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) (u v : V) : S :=
  listProd ((hT.uniquePath u v).support.map val) (by simp)

@[simp]
theorem treeProd_self {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) (u : V) :
    treeProd hT val u u = val u := by
  simp [treeProd]

/-- Tree product across a single edge `(u, v)` is `val u * val v`. -/
theorem treeProd_adj {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) {u v : V} (hadj : T.Adj u v) :
    treeProd hT val u v = val u * val v := by
  have hp : SimpleGraph.Walk.IsPath (SimpleGraph.Walk.cons hadj .nil) := by
    simp [SimpleGraph.Walk.isPath_def, hadj.ne]
  have huniq := (hT.uniquePath_eq_of_isPath hp).symm
  unfold treeProd
  have hsupp : (hT.uniquePath u v).support = [u, v] := by rw [huniq]; rfl
  rw [listProd_congr (by rw [hsupp] : (hT.uniquePath u v).support.map val = [u, v].map val)
    (by simp) (by simp)]
  rfl

/-- Semigroup homomorphisms preserve `treeProd`. -/
theorem treeProd_map {V S S' : Type*} [Semigroup S] [Semigroup S'] (f : S →ₙ* S')
    {T : SimpleGraph V} (hT : T.IsTree) (val : V → S) (u v : V) :
    treeProd hT (f ∘ val) u v = f (treeProd hT val u v) := by
  unfold treeProd
  rw [← listProd_map f]
  apply listProd_congr
  exact List.map_map.symm

/-- Reversing query direction in `treeProd` corresponds to passing to `MulOpposite S`. -/
theorem treeProd_mulOpposite {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) (u v : V) :
    treeProd hT (MulOpposite.op ∘ val) u v = MulOpposite.op (treeProd hT val v u) := by
  unfold treeProd
  have hrev : (hT.uniquePath u v).support = (hT.uniquePath v u).support.reverse := by
    rw [← SimpleGraph.Walk.support_reverse, hT.uniquePath_reverse]
  have h1 : (hT.uniquePath u v).support.map (MulOpposite.op ∘ val) =
      ((hT.uniquePath v u).support.map val).reverse.map MulOpposite.op := by
    rw [hrev, ← List.map_reverse, List.map_map]
  rw [listProd_congr h1 (by simp) (by simp), listProd_reverse_op]

/-- Splitting `treeProd` across an edge `(w, w')` lying on the unique path from `u` to `v`:
if `uniquePath u v = (uniquePath u w).append (.cons hadj (uniquePath w' v))`, then
`treeProd hT val u v = treeProd hT val u w * treeProd hT val w' v`. -/
theorem treeProd_split_edge {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) {u w w' v : V} (hadj : T.Adj w w')
    (hpath : hT.uniquePath u v =
      (hT.uniquePath u w).append (.cons hadj (hT.uniquePath w' v))) :
    treeProd hT val u v = treeProd hT val u w * treeProd hT val w' v := by
  unfold treeProd
  have hsupp : (hT.uniquePath u v).support =
      (hT.uniquePath u w).support ++ (hT.uniquePath w' v).support := by
    rw [hpath, SimpleGraph.Walk.support_append]
    simp [SimpleGraph.Walk.support_cons]
  rw [listProd_congr (by rw [hsupp, List.map_append]) (by simp) (by simp), listProd_append]

private theorem pathGraph_uniquePath_support_bounds {n : ℕ}
    (hP : (SimpleGraph.pathGraph n).IsTree) (a b : Fin n) (hab : a ≤ b) :
    ∀ x ∈ (hP.uniquePath a b).support, a ≤ x ∧ x ≤ b := by
  obtain ⟨t, ht⟩ : ∃ t, b.1 = a.1 + t := ⟨b.1 - a.1, by omega⟩
  induction t generalizing b with
  | zero =>
    have hba : b = a := by ext; omega
    subst hba
    intro x hx
    simp only [hP.uniquePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨le_rfl, le_rfl⟩
  | succ t iht =>
    let p : Fin n := ⟨a.1 + t, by omega⟩
    have hp_val : p.1 = a.1 + t := rfl
    have hap : a ≤ p := by rw [Fin.le_def, hp_val]; omega
    have hadjp : (SimpleGraph.pathGraph n).Adj p b := by
      rw [SimpleGraph.pathGraph_adj]
      left
      omega
    have hcat : ((hP.uniquePath a p).concat hadjp).IsPath := by
      rw [SimpleGraph.Walk.isPath_concat]
      refine ⟨hP.uniquePath_isPath a p, fun hmem ↦ ?_⟩
      have hle : b.1 ≤ p.1 := (iht p hap hp_val b hmem).2
      omega
    have heq : hP.uniquePath a b = (hP.uniquePath a p).concat hadjp :=
      (hP.uniquePath_eq_of_isPath hcat).symm
    intro x hx
    rw [heq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hxb := iht p hap hp_val x hx
      refine ⟨hxb.1, le_trans hxb.2 ?_⟩
      rw [Fin.le_def, hp_val]
      omega
    · exact ⟨hab, le_rfl⟩

/-- On `SimpleGraph.pathGraph n`, `treeProd` coincides with `rangeProd` for `i ≤ j`. -/
theorem treeProd_pathGraph {S : Type*} [Semigroup S] {n : ℕ}
    (hP : (SimpleGraph.pathGraph n).IsTree) (s : Fin n → S) (i j : Fin n) (h : i ≤ j) :
    treeProd hP s i j = rangeProd s i j h := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
  induction d generalizing j with
  | zero =>
    have hij : j = i := by ext; omega
    subst hij
    simp
  | succ d ih =>
    let m : Fin n := ⟨i.1 + d, by omega⟩
    have hm_val : m.1 = i.1 + d := rfl
    have him : i ≤ m := by rw [Fin.le_def, hm_val]; omega
    have hadj : (SimpleGraph.pathGraph n).Adj m j := by
      rw [SimpleGraph.pathGraph_adj]
      left
      omega
    have hpath : hP.uniquePath i j =
        (hP.uniquePath i m).append (.cons hadj (hP.uniquePath j j)) := by
      rw [hP.uniquePath_self]
      have hconcat : ((hP.uniquePath i m).concat hadj).IsPath := by
        rw [SimpleGraph.Walk.isPath_concat]
        refine ⟨hP.uniquePath_isPath i m, fun hj_mem ↦ ?_⟩
        have hle : j.1 ≤ m.1 := (pathGraph_uniquePath_support_bounds hP i m him j hj_mem).2
        omega
      simpa [SimpleGraph.Walk.concat_eq_append] using (hP.uniquePath_eq_of_isPath hconcat).symm
    rw [treeProd_split_edge hP s hadj hpath, ih m him hm_val, treeProd_self]
    have hmj : m.1 + 1 ≤ j.1 := by omega
    have hsplit := rangeProd_split s him hmj
    have hj_eq : (⟨m.1 + 1, by omega⟩ : Fin n) = j := by ext; simp [hm_val]; omega
    simpa [hj_eq] using hsplit

/-! ### Straight-Line Semigroup Preprocessing Programs -/

/-- One atomic step of a semigroup preprocessing program over input index type `V`,
permitted to reference previously computed table entries `< m` (Assumptions (1)–(2),
`main.tex`, lines 264–274). -/
inductive PrepOp (V : Type*) (m : ℕ) where
  /-- Load the input semigroup element at index `v`. -/
  | input (v : V) : PrepOp V m
  /-- Multiply two previously computed table entries `a` and `b`. -/
  | mul (a b : Fin m) : PrepOp V m

/-- A straight-line semigroup preprocessing program over input vertices `V`.
The integer `size` bounds both the preprocessing space (number of stored entries) and
the number of preprocessing operations. -/
structure PrepProgram (V : Type*) where
  /-- Total number of preprocessing steps / stored entries. -/
  size : ℕ
  /-- The `t`-th preprocessing operation, referencing only earlier indices `< t`. -/
  op : ∀ t : Fin size, PrepOp V t.1

/-- Evaluate a straight-line preprocessing program in an arbitrary semigroup `S`. -/
def PrepProgram.eval {V S : Type*} [Semigroup S] (P : PrepProgram V)
    (val : V → S) (t : Fin P.size) : S :=
  match P.op t with
  | .input v => val v
  | .mul a b =>
    P.eval val ⟨a.1, lt_trans a.2 t.2⟩ * P.eval val ⟨b.1, lt_trans b.2 t.2⟩
termination_by t.1

/-- Evaluation of an `.input` step. -/
theorem PrepProgram.eval_input {V S : Type*} [Semigroup S] (P : PrepProgram V)
    (val : V → S) {t : Fin P.size} {v : V} (h : P.op t = .input v) :
    P.eval val t = val v := by
  rw [PrepProgram.eval, h]

/-- Evaluation of a `.mul` step. -/
theorem PrepProgram.eval_mul {V S : Type*} [Semigroup S] (P : PrepProgram V)
    (val : V → S) {t : Fin P.size} {a b : Fin t.1} (h : P.op t = .mul a b) :
    P.eval val t =
      P.eval val ⟨a.1, lt_trans a.2 t.2⟩ * P.eval val ⟨b.1, lt_trans b.2 t.2⟩ := by
  rw [PrepProgram.eval, h]

/-- Functoriality of `PrepProgram.eval` under semigroup homomorphisms. -/
theorem PrepProgram.eval_map {V S S' : Type*} [Semigroup S] [Semigroup S']
    (f : S →ₙ* S') (P : PrepProgram V) (val : V → S) (t : Fin P.size) :
    P.eval (f ∘ val) t = f (P.eval val t) := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases hop : P.op ⟨k, hk⟩ with
    | input v =>
      rw [P.eval_input (f ∘ val) hop, P.eval_input val hop]
      rfl
    | mul a b =>
      rw [P.eval_mul (f ∘ val) hop, P.eval_mul val hop, map_mul,
        ih a.1 a.2 (lt_trans a.2 hk), ih b.1 b.2 (lt_trans b.2 hk)]

/-- The empty preprocessing program of size `0`. -/
@[expose] def PrepProgram.empty (V : Type*) : PrepProgram V where
  size := 0
  op t := t.elim0

/-- The empty preprocessing program has size `0`. -/
@[simp]
theorem PrepProgram.size_empty (V : Type*) : (PrepProgram.empty V).size = 0 := by rfl

/-- Append one `.input v` step to a preprocessing program. -/
@[expose] def PrepProgram.snocInput {V : Type*} (P : PrepProgram V) (v : V) : PrepProgram V where
  size := P.size + 1
  op t :=
    if h : t.1 < P.size then P.op ⟨t.1, h⟩
    else .input v

/-- Append one `.mul a b` step to a preprocessing program. -/
@[expose] def PrepProgram.snocMul {V : Type*} (P : PrepProgram V) (a b : Fin P.size) :
    PrepProgram V where
  size := P.size + 1
  op t :=
    if h : t.1 < P.size then P.op ⟨t.1, h⟩
    else .mul ⟨a.1, by omega⟩ ⟨b.1, by omega⟩

/-- Existing entries evaluate identically after `snocInput`. -/
theorem PrepProgram.eval_snocInput_castSucc {V S : Type*} [Semigroup S]
    (P : PrepProgram V) (v : V) (val : V → S) (t : Fin P.size) :
    (P.snocInput v).eval val ⟨t.1, Nat.lt_succ_of_lt t.2⟩ = P.eval val t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hop : (P.snocInput v).op ⟨k, Nat.lt_succ_of_lt hk⟩ = P.op ⟨k, hk⟩ := by
      simp [PrepProgram.snocInput, hk]
    cases h : P.op ⟨k, hk⟩ with
    | input w =>
      rw [PrepProgram.eval_input (P.snocInput v) val (hop.trans h), PrepProgram.eval_input P val h]
    | mul a b =>
      rw [PrepProgram.eval_mul (P.snocInput v) val (hop.trans h), PrepProgram.eval_mul P val h]
      exact congrArg₂ (· * ·)
        (ih a.1 a.2 (lt_trans a.2 hk)) (ih b.1 b.2 (lt_trans b.2 hk))

/-- The newly appended entry of `snocInput` evaluates to `val v`. -/
theorem PrepProgram.eval_snocInput_last {V S : Type*} [Semigroup S]
    (P : PrepProgram V) (v : V) (val : V → S) :
    (P.snocInput v).eval val ⟨P.size, Nat.lt_succ_self P.size⟩ = val v := by
  apply PrepProgram.eval_input
  simp [PrepProgram.snocInput]

/-- Existing entries evaluate identically after `snocMul`. -/
theorem PrepProgram.eval_snocMul_castSucc {V S : Type*} [Semigroup S]
    (P : PrepProgram V) (a b : Fin P.size) (val : V → S) (t : Fin P.size) :
    (P.snocMul a b).eval val ⟨t.1, Nat.lt_succ_of_lt t.2⟩ = P.eval val t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hop : (P.snocMul a b).op ⟨k, Nat.lt_succ_of_lt hk⟩ = P.op ⟨k, hk⟩ := by
      simp [PrepProgram.snocMul, hk]
    cases h : P.op ⟨k, hk⟩ with
    | input w =>
      rw [PrepProgram.eval_input (P.snocMul a b) val (hop.trans h), PrepProgram.eval_input P val h]
    | mul c d =>
      rw [PrepProgram.eval_mul (P.snocMul a b) val (hop.trans h), PrepProgram.eval_mul P val h]
      exact congrArg₂ (· * ·)
        (ih c.1 c.2 (lt_trans c.2 hk)) (ih d.1 d.2 (lt_trans d.2 hk))

/-- The newly appended entry of `snocMul` evaluates to `P.eval val a * P.eval val b`. -/
theorem PrepProgram.eval_snocMul_last {V S : Type*} [Semigroup S]
    (P : PrepProgram V) (a b : Fin P.size) (val : V → S) :
    (P.snocMul a b).eval val ⟨P.size, Nat.lt_succ_self P.size⟩ = P.eval val a * P.eval val b := by
  have hop : (P.snocMul a b).op ⟨P.size, Nat.lt_succ_self P.size⟩ = .mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
    simp [PrepProgram.snocMul]
  rw [PrepProgram.eval_mul (P.snocMul a b) val hop]
  exact congrArg₂ (· * ·)
    (P.eval_snocMul_castSucc a b val a) (P.eval_snocMul_castSucc a b val b)

/-- Reindex the input vertices of a preprocessing program via `f : V → W`. -/
@[expose] def PrepProgram.mapInput {V W : Type*} (f : V → W) (P : PrepProgram V) :
    PrepProgram W where
  size := P.size
  op t :=
    match P.op t with
    | .input v => .input (f v)
    | .mul a b => .mul a b

/-- `mapInput` preserves preprocessing program size. -/
@[simp]
theorem PrepProgram.size_mapInput {V W : Type*} (f : V → W) (P : PrepProgram V) :
    (P.mapInput f).size = P.size := by rfl

/-- Evaluation of `mapInput` composes `val` with `f`. -/
theorem PrepProgram.eval_mapInput {V W S : Type*} [Semigroup S]
    (f : V → W) (P : PrepProgram V) (val : W → S) (t : Fin P.size) :
    (P.mapInput f).eval val ⟨t.1, t.2⟩ = P.eval (val ∘ f) t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases h : P.op ⟨k, hk⟩ with
    | input v =>
      have hop : (P.mapInput f).op ⟨k, hk⟩ = .input (f v) := by
        simp [PrepProgram.mapInput, h]
      rw [PrepProgram.eval_input (P.mapInput f) val hop, PrepProgram.eval_input P (val ∘ f) h]
      rfl
    | mul a b =>
      have hop : (P.mapInput f).op ⟨k, hk⟩ = .mul a b := by
        simp [PrepProgram.mapInput, h]
      rw [PrepProgram.eval_mul (P.mapInput f) val hop, PrepProgram.eval_mul P (val ∘ f) h]
      exact congrArg₂ (· * ·)
        (ih a.1 a.2 (lt_trans a.2 hk)) (ih b.1 b.2 (lt_trans b.2 hk))

/-- Shift a `PrepOp` over `Fin m` into `Fin (offset + m)`. -/
@[expose] def PrepOp.shift {V : Type*} (offset : ℕ) {m : ℕ} :
    PrepOp V m → PrepOp V (offset + m)
  | .input v => .input v
  | .mul a b => .mul ⟨offset + a.1, Nat.add_lt_add_left a.2 offset⟩
      ⟨offset + b.1, Nat.add_lt_add_left b.2 offset⟩

private theorem PrepOp.eqRec_shift {V : Type*} (offset : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (x : PrepOp V m₁) (y : PrepOp V m₂) (hxy : h ▸ x = y) (h' : offset + m₁ = offset + m₂) :
    h' ▸ x.shift offset = y.shift offset := by
  subst h
  subst hxy
  rfl

/-- Concatenate two preprocessing programs over the same input vertices `V`. -/
@[expose] def PrepProgram.append {V : Type*} (P Q : PrepProgram V) : PrepProgram V where
  size := P.size + Q.size
  op t :=
    if h : t.1 < P.size then P.op ⟨t.1, h⟩
    else
      have hsub : P.size + (t.1 - P.size) = t.1 := by omega
      hsub ▸ (Q.op ⟨t.1 - P.size, by omega⟩).shift P.size

/-- Left index inclusion into `P.append Q`. -/
@[expose] def PrepProgram.appendLeft {V : Type*} {P Q : PrepProgram V}
    (t : Fin P.size) : Fin (P.append Q).size :=
  ⟨t.1, Nat.lt_add_right Q.size t.2⟩

/-- Right index inclusion into `P.append Q`. -/
@[expose] def PrepProgram.appendRight {V : Type*} {P Q : PrepProgram V}
    (t : Fin Q.size) : Fin (P.append Q).size :=
  ⟨P.size + t.1, Nat.add_lt_add_left t.2 P.size⟩

/-- Evaluation on the left half of `P.append Q`. -/
theorem PrepProgram.eval_appendLeft {V S : Type*} [Semigroup S]
    (P Q : PrepProgram V) (val : V → S) (t : Fin P.size) :
    (P.append Q).eval val (PrepProgram.appendLeft t) = P.eval val t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hop : (P.append Q).op (PrepProgram.appendLeft ⟨k, hk⟩) = P.op ⟨k, hk⟩ := by
      simp [PrepProgram.append, PrepProgram.appendLeft, hk]
    cases h : P.op ⟨k, hk⟩ with
    | input v =>
      rw [PrepProgram.eval, hop, h, PrepProgram.eval_input _ _ h]
    | mul a b =>
      rw [PrepProgram.eval, hop, h, PrepProgram.eval_mul _ _ h]
      exact congrArg₂ (· * ·)
        (ih a.1 a.2 (lt_trans a.2 hk)) (ih b.1 b.2 (lt_trans b.2 hk))

/-- Evaluation on the right half of `P.append Q`. -/
theorem PrepProgram.eval_appendRight {V S : Type*} [Semigroup S]
    (P Q : PrepProgram V) (val : V → S) (t : Fin Q.size) :
    (P.append Q).eval val (PrepProgram.appendRight t) = Q.eval val t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hge : ¬ (P.size + k < P.size) := by omega
    have hop : (P.append Q).op (PrepProgram.appendRight ⟨k, hk⟩) =
        (Q.op ⟨k, hk⟩).shift P.size := by
      simp only [PrepProgram.append, PrepProgram.appendRight, hge, ↓reduceDIte]
      have hsub : P.size + k - P.size = k := Nat.add_sub_cancel_left P.size k
      refine PrepOp.eqRec_shift P.size hsub _ _ ?_ _
      generalize_proofs h1
      revert h1
      generalize P.size + k - P.size = k' at hsub ⊢
      subst hsub
      intro _
      rfl
    cases h : Q.op ⟨k, hk⟩ with
    | input v =>
      rw [h] at hop
      rw [PrepProgram.eval_input (P.append Q) val hop, PrepProgram.eval_input Q val h]
    | mul a b =>
      rw [h] at hop
      rw [PrepProgram.eval_mul (P.append Q) val hop, PrepProgram.eval_mul Q val h]
      exact congrArg₂ (· * ·)
        (ih a.1 a.2 (lt_trans a.2 hk)) (ih b.1 b.2 (lt_trans b.2 hk))

/-- State of composing a top-level program `top` onto wired registers of `base`. -/
structure ComposeResult {V : Type*} (base : PrepProgram V) (m : ℕ) where
  /-- The combined preprocessing program extending `base`. -/
  prog : PrepProgram V
  /-- `prog` extends `base` without changing the first `base.size` registers. -/
  size_ge : base.size ≤ prog.size
  /-- Size upper bound: at most `base.size + m`. -/
  size_le : prog.size ≤ base.size + m
  /-- Preservation of `base` registers on `FreeSemigroup V`. -/
  eval_base : ∀ (t : Fin base.size),
    prog.eval FreeSemigroup.of ⟨t.1, lt_of_lt_of_le t.2 size_ge⟩ =
      base.eval FreeSemigroup.of t
  /-- Map from the first `m` registers of `top` to registers of `prog`. -/
  mapIdx : Fin m → Fin prog.size

private def composeAux {V W : Type*} (base : PrepProgram V) (top : PrepProgram W)
    (wire : W → Fin base.size) :
    ∀ (m : ℕ) (_hm : m ≤ top.size),
      { R : ComposeResult base m //
        ∀ (r : Fin m),
          R.prog.eval FreeSemigroup.of (R.mapIdx r) =
            top.eval (fun w ↦ base.eval FreeSemigroup.of (wire w)) ⟨r.1, by omega⟩ }
  | 0, _ =>
    ⟨{ prog := base
       size_ge := le_rfl
       size_le := by omega
       eval_base := fun _ ↦ rfl
       mapIdx := Fin.elim0 }, fun r ↦ r.elim0⟩
  | m + 1, hm => by
    obtain ⟨R, hR⟩ := composeAux base top wire m (by omega)
    cases hop : top.op ⟨m, hm⟩ with
    | input w =>
      refine ⟨{ prog := R.prog
                size_ge := R.size_ge
                size_le := by have := R.size_le; omega
                eval_base := R.eval_base
                mapIdx := fun r ↦
                  if h : r.1 < m then R.mapIdx ⟨r.1, h⟩
                  else ⟨(wire w).1, lt_of_lt_of_le (wire w).2 R.size_ge⟩ }, ?_⟩
      intro r
      by_cases hlt : r.1 < m
      · simp only [hlt, ↓reduceDIte]
        exact hR ⟨r.1, hlt⟩
      · have hrm : r.1 = m := by omega
        simp only [hlt, ↓reduceDIte]
        rw [R.eval_base (wire w)]
        have hr_eq : (⟨r.1, by omega⟩ : Fin top.size) = ⟨m, hm⟩ := by ext; exact hrm
        rw [hr_eq, top.eval_input _ hop]
    | mul a b =>
      let idxA := R.mapIdx a
      let idxB := R.mapIdx b
      refine ⟨{ prog := R.prog.snocMul idxA idxB
                size_ge := le_trans R.size_ge (Nat.le_succ _)
                size_le := by
                  change R.prog.size + 1 ≤ base.size + (m + 1)
                  have := R.size_le
                  omega
                eval_base := fun t ↦ by
                  have h1 := R.prog.eval_snocMul_castSucc idxA idxB FreeSemigroup.of
                    ⟨t.1, lt_of_lt_of_le t.2 R.size_ge⟩
                  exact h1.trans (R.eval_base t)
                mapIdx := fun r ↦
                  if h : r.1 < m then
                    ⟨(R.mapIdx ⟨r.1, h⟩).1, Nat.lt_succ_of_lt (R.mapIdx ⟨r.1, h⟩).2⟩
                  else ⟨R.prog.size, Nat.lt_succ_self R.prog.size⟩ }, ?_⟩
      intro r
      by_cases hlt : r.1 < m
      · simp only [hlt, ↓reduceDIte]
        exact (R.prog.eval_snocMul_castSucc idxA idxB FreeSemigroup.of _).trans (hR ⟨r.1, hlt⟩)
      · have hrm : r.1 = m := by omega
        simp only [hlt, ↓reduceDIte]
        rw [R.prog.eval_snocMul_last idxA idxB FreeSemigroup.of]
        have hr_eq : (⟨r.1, by omega⟩ : Fin top.size) = ⟨m, hm⟩ := by ext; exact hrm
        rw [hr_eq, top.eval_mul _ hop]
        exact congrArg₂ (· * ·) (hR a) (hR b)

/-- Compose a top-level preprocessing program `top` on compressed inputs `W` onto precomputed
registers `wire : W → Fin base.size` of `base`, adding at most `top.size` new steps. -/
def PrepProgram.compose {V W : Type*} (base : PrepProgram V) (top : PrepProgram W)
    (wire : W → Fin base.size) : ComposeResult base top.size :=
  (composeAux base top wire top.size le_rfl).1

/-- Universal evaluation theorem for `PrepProgram.compose` on any semigroup `S`. -/
theorem PrepProgram.eval_compose_mapIdx {V W S : Type*} [Semigroup S]
    (base : PrepProgram V) (top : PrepProgram W) (wire : W → Fin base.size)
    (val : V → S) (r : Fin top.size) :
    (base.compose top wire).prog.eval val ((base.compose top wire).mapIdx r) =
      top.eval (fun w ↦ base.eval val (wire w)) r := by
  let f : FreeSemigroup V →ₙ* S := FreeSemigroup.lift val
  have hfree := (composeAux base top wire top.size le_rfl).2 r
  have hcomp : val = f ∘ FreeSemigroup.of := by
    funext v; simp [f]
  have h1 :
      (base.compose top wire).prog.eval val ((base.compose top wire).mapIdx r) =
      f ((base.compose top wire).prog.eval FreeSemigroup.of
        ((base.compose top wire).mapIdx r)) := by
    conv_lhs => rw [hcomp]
    exact (base.compose top wire).prog.eval_map f FreeSemigroup.of _
  have h2 : top.eval (fun w ↦ base.eval val (wire w)) r =
      f (top.eval (fun w ↦ base.eval FreeSemigroup.of (wire w)) r) := by
    have hw : (fun w ↦ base.eval val (wire w)) =
        f ∘ (fun w ↦ base.eval FreeSemigroup.of (wire w)) := by
      funext w
      change base.eval val (wire w) = f (base.eval FreeSemigroup.of (wire w))
      conv_lhs => rw [hcomp]
      exact base.eval_map f FreeSemigroup.of (wire w)
    rw [hw]
    exact top.eval_map f _ r
  rw [h1, h2]
  exact congrArg f hfree

/-- Universal preservation of `base` registers under `PrepProgram.compose`. -/
theorem PrepProgram.eval_compose_base {V W S : Type*} [Semigroup S]
    (base : PrepProgram V) (top : PrepProgram W) (wire : W → Fin base.size)
    (val : V → S) (t : Fin base.size) :
    (base.compose top wire).prog.eval val
        ⟨t.1, lt_of_lt_of_le t.2 (base.compose top wire).size_ge⟩ =
      base.eval val t := by
  let f : FreeSemigroup V →ₙ* S := FreeSemigroup.lift val
  have hv : val = f ∘ FreeSemigroup.of := by funext v; simp [f]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [PrepProgram.eval_map, PrepProgram.eval_map, (base.compose top wire).eval_base t]

/-! ### Monoid-with-Unit Elimination (`WithOne S` → pure `Semigroup S`) -/

/-- Preprocessing operations with an optional identity element `1`, used internally during
tree binarization (`main.tex`, lines 882–884) and compiled away with zero overhead. -/
inductive MonoidPrepOp (V : Type*) (m : ℕ) where
  /-- The adjoined unit element `1 : WithOne S`. -/
  | one : MonoidPrepOp V m
  /-- Load the input semigroup element `WithOne.coe (val v)`. -/
  | input (v : V) : MonoidPrepOp V m
  /-- Multiply two previously computed entries in `WithOne S`. -/
  | mul (a b : Fin m) : MonoidPrepOp V m

/-- A straight-line preprocessing program over `WithOne S`. -/
structure MonoidPrepProgram (V : Type*) where
  /-- Total number of preprocessing steps. -/
  size : ℕ
  /-- The `t`-th preprocessing operation. -/
  op : ∀ t : Fin size, MonoidPrepOp V t.1

/-- Evaluate a `MonoidPrepProgram` in `WithOne S` for any semigroup `S`. -/
def MonoidPrepProgram.eval {V S : Type*} [Semigroup S] (P : MonoidPrepProgram V)
    (val : V → S) (t : Fin P.size) : WithOne S :=
  match P.op t with
  | .one => 1
  | .input v => WithOne.coe (val v)
  | .mul a b =>
    P.eval val ⟨a.1, lt_trans a.2 t.2⟩ * P.eval val ⟨b.1, lt_trans b.2 t.2⟩
termination_by t.1

/-- Evaluating a `.one` instruction in `MonoidPrepProgram` produces `1 : WithOne S`. -/
theorem MonoidPrepProgram.eval_one {V S : Type*} [Semigroup S] (P : MonoidPrepProgram V)
    (val : V → S) {t : Fin P.size} (h : P.op t = .one) : P.eval val t = 1 := by
  rw [MonoidPrepProgram.eval, h]

/-- Evaluating an `.input v` instruction in `MonoidPrepProgram` produces `WithOne.coe (val v)`. -/
theorem MonoidPrepProgram.eval_input {V S : Type*} [Semigroup S] (P : MonoidPrepProgram V)
    (val : V → S) {t : Fin P.size} {v : V} (h : P.op t = .input v) :
    P.eval val t = WithOne.coe (val v) := by
  rw [MonoidPrepProgram.eval, h]

/-- Evaluating a `.mul a b` instruction in `MonoidPrepProgram` multiplies the two operand values. -/
theorem MonoidPrepProgram.eval_mul {V S : Type*} [Semigroup S] (P : MonoidPrepProgram V)
    (val : V → S) {t : Fin P.size} {a b : Fin t.1} (h : P.op t = .mul a b) :
    P.eval val t =
      P.eval val ⟨a.1, lt_trans a.2 t.2⟩ * P.eval val ⟨b.1, lt_trans b.2 t.2⟩ := by
  rw [MonoidPrepProgram.eval, h]

/-- Result of compiling a `MonoidPrepProgram` into a pure semigroup `PrepProgram` by statically
eliminating unit (`1`) registers. -/
structure ElimOneResult {V : Type*} (m : ℕ) where
  /-- Pure semigroup program of size `≤ m`. -/
  prog : PrepProgram V
  /-- Size does not increase. -/
  size_le : prog.size ≤ m
  /-- Each original register either statically evaluates to `1` (`none`) or maps to a register
  in `prog` (`some idx`). -/
  mapIdx : Fin m → Option (Fin prog.size)

private def evalOpt {V : Type*} (P : PrepProgram V) :
    Option (Fin P.size) → WithOne (FreeSemigroup V)
  | none => 1
  | some idx => WithOne.coe (P.eval FreeSemigroup.of idx)

private def elimOneAux {V : Type*} (P : MonoidPrepProgram V) :
    ∀ (m : ℕ) (_hm : m ≤ P.size),
      { R : ElimOneResult (V := V) m //
        ∀ (r : Fin m),
          evalOpt R.prog (R.mapIdx r) = P.eval FreeSemigroup.of ⟨r.1, by omega⟩ }
  | 0, _ =>
    ⟨{ prog := PrepProgram.empty V
       size_le := le_rfl
       mapIdx := Fin.elim0 }, fun r ↦ r.elim0⟩
  | m + 1, hm => by
    obtain ⟨R, hR⟩ := elimOneAux P m (by omega)
    cases hop : P.op ⟨m, hm⟩ with
    | one =>
      refine ⟨{ prog := R.prog
                size_le := by have := R.size_le; omega
                mapIdx := fun r ↦ if h : r.1 < m then R.mapIdx ⟨r.1, h⟩ else none }, ?_⟩
      intro r
      by_cases hlt : r.1 < m
      · simp only [hlt, ↓reduceDIte]
        exact hR ⟨r.1, hlt⟩
      · have hrm : r.1 = m := by omega
        simp only [hlt, ↓reduceDIte]
        have hr_eq : (⟨r.1, by omega⟩ : Fin P.size) = ⟨m, hm⟩ := by ext; exact hrm
        rw [hr_eq, P.eval_one _ hop]
        rfl
    | input v =>
      refine ⟨{ prog := R.prog.snocInput v
                size_le := by change R.prog.size + 1 ≤ m + 1; have := R.size_le; omega
                mapIdx := fun r ↦
                  if h : r.1 < m then
                    (R.mapIdx ⟨r.1, h⟩).map fun idx ↦ ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩
                  else some ⟨R.prog.size, Nat.lt_succ_self R.prog.size⟩ }, ?_⟩
      intro r
      by_cases hlt : r.1 < m
      · simp only [hlt, ↓reduceDIte]
        have hprev := hR ⟨r.1, hlt⟩
        cases hopt : R.mapIdx ⟨r.1, hlt⟩ with
        | none =>
          rw [hopt] at hprev
          exact hprev
        | some idx =>
          rw [hopt] at hprev
          change WithOne.coe
            ((R.prog.snocInput v).eval FreeSemigroup.of ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩) = _
          rw [R.prog.eval_snocInput_castSucc v FreeSemigroup.of idx]
          exact hprev
      · have hrm : r.1 = m := by omega
        simp only [hlt, ↓reduceDIte]
        change WithOne.coe
          ((R.prog.snocInput v).eval FreeSemigroup.of ⟨R.prog.size, Nat.lt_succ_self R.prog.size⟩) =
            _
        rw [R.prog.eval_snocInput_last v FreeSemigroup.of]
        have hr_eq : (⟨r.1, by omega⟩ : Fin P.size) = ⟨m, hm⟩ := by ext; exact hrm
        rw [hr_eq, P.eval_input _ hop]
    | mul a b =>
      cases ha : R.mapIdx a with
      | none =>
        refine ⟨{ prog := R.prog
                  size_le := by have := R.size_le; omega
                  mapIdx := fun r ↦
                    if h : r.1 < m then R.mapIdx ⟨r.1, h⟩ else R.mapIdx b }, ?_⟩
        intro r
        by_cases hlt : r.1 < m
        · simp only [hlt, ↓reduceDIte]
          exact hR ⟨r.1, hlt⟩
        · have hrm : r.1 = m := by omega
          simp only [hlt, ↓reduceDIte]
          have hr_eq : (⟨r.1, by omega⟩ : Fin P.size) = ⟨m, hm⟩ := by ext; exact hrm
          rw [hr_eq, P.eval_mul _ hop]
          have ha' := hR a
          rw [ha] at ha'
          change (1 : WithOne (FreeSemigroup V)) = P.eval FreeSemigroup.of ⟨a.1, _⟩ at ha'
          rw [← ha', one_mul, hR b]
      | some idxA =>
        cases hb : R.mapIdx b with
        | none =>
          refine ⟨{ prog := R.prog
                    size_le := by have := R.size_le; omega
                    mapIdx := fun r ↦
                      if h : r.1 < m then R.mapIdx ⟨r.1, h⟩ else some idxA }, ?_⟩
          intro r
          by_cases hlt : r.1 < m
          · simp only [hlt, ↓reduceDIte]
            exact hR ⟨r.1, hlt⟩
          · have hrm : r.1 = m := by omega
            simp only [hlt, ↓reduceDIte]
            have hr_eq : (⟨r.1, by omega⟩ : Fin P.size) = ⟨m, hm⟩ := by ext; exact hrm
            rw [hr_eq, P.eval_mul _ hop]
            have ha' := hR a
            have hb' := hR b
            rw [ha] at ha'
            rw [hb] at hb'
            change (1 : WithOne (FreeSemigroup V)) = P.eval FreeSemigroup.of ⟨b.1, _⟩ at hb'
            rw [← ha', ← hb', mul_one]
        | some idxB =>
          refine ⟨{ prog := R.prog.snocMul idxA idxB
                    size_le := by change R.prog.size + 1 ≤ m + 1; have := R.size_le; omega
                    mapIdx := fun r ↦
                      if h : r.1 < m then
                        (R.mapIdx ⟨r.1, h⟩).map fun idx ↦ ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩
                      else some ⟨R.prog.size, Nat.lt_succ_self R.prog.size⟩ }, ?_⟩
          intro r
          by_cases hlt : r.1 < m
          · simp only [hlt, ↓reduceDIte]
            have hprev := hR ⟨r.1, hlt⟩
            cases hopt : R.mapIdx ⟨r.1, hlt⟩ with
            | none =>
              rw [hopt] at hprev
              exact hprev
            | some idx =>
              rw [hopt] at hprev
              change WithOne.coe
                ((R.prog.snocMul idxA idxB).eval FreeSemigroup.of
                  ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩) = _
              rw [R.prog.eval_snocMul_castSucc idxA idxB FreeSemigroup.of idx]
              exact hprev
          · have hrm : r.1 = m := by omega
            simp only [hlt, ↓reduceDIte]
            change WithOne.coe
              ((R.prog.snocMul idxA idxB).eval FreeSemigroup.of
                ⟨R.prog.size, Nat.lt_succ_self R.prog.size⟩) = _
            rw [R.prog.eval_snocMul_last idxA idxB FreeSemigroup.of]
            have hr_eq : (⟨r.1, by omega⟩ : Fin P.size) = ⟨m, hm⟩ := by ext; exact hrm
            rw [hr_eq, P.eval_mul _ hop]
            have ha' := hR a
            have hb' := hR b
            rw [ha] at ha'
            rw [hb] at hb'
            change WithOne.coe (R.prog.eval FreeSemigroup.of idxA) = _ at ha'
            change WithOne.coe (R.prog.eval FreeSemigroup.of idxB) = _ at hb'
            rw [← ha', ← hb', WithOne.coe_mul]

/-- Compile a `MonoidPrepProgram V` (which may use an adjoined identity `1`) into a pure
semigroup `PrepProgram V` of size `≤ P.size`. -/
def MonoidPrepProgram.elimWithOne {V : Type*} (P : MonoidPrepProgram V) :
    ElimOneResult (V := V) P.size :=
  (elimOneAux P P.size le_rfl).1

/-- Soundness of unit elimination on `FreeSemigroup V`. -/
theorem MonoidPrepProgram.elimWithOne_spec {V : Type*} (P : MonoidPrepProgram V)
    (r : Fin P.size) :
    (match P.elimWithOne.mapIdx r with
      | none => (1 : WithOne (FreeSemigroup V))
      | some idx => WithOne.coe (P.elimWithOne.prog.eval FreeSemigroup.of idx)) =
      P.eval FreeSemigroup.of r := by
  have h := (elimOneAux P P.size le_rfl).2 r
  unfold evalOpt at h
  cases hopt : (elimOneAux P P.size le_rfl).1.mapIdx r with
  | none =>
    rw [hopt] at h
    simpa [MonoidPrepProgram.elimWithOne, hopt] using h
  | some idx =>
    rw [hopt] at h
    simpa [MonoidPrepProgram.elimWithOne, hopt] using h

/-- Filtering out `none` (`1`) entries from a `WithOne` query plan yields a pure semigroup query
plan of length `≤ L.length` with the exact same non-unit product. -/
theorem filterMap_elimWithOne_correct {V : Type*} (P : MonoidPrepProgram V)
    (L : List (Fin P.size)) (target : FreeSemigroup V)
    (hprod : (L.map (P.eval FreeSemigroup.of)).prod = WithOne.coe target) :
    ∃ hne : L.filterMap P.elimWithOne.mapIdx ≠ [],
      (L.filterMap P.elimWithOne.mapIdx).length ≤ L.length ∧
      listProd ((L.filterMap P.elimWithOne.mapIdx).map (P.elimWithOne.prog.eval FreeSemigroup.of))
        (by simpa using hne) = target := by
  have hwith : ∀ M : List (Fin P.size),
      ((M.filterMap P.elimWithOne.mapIdx).map
        (fun idx ↦ WithOne.coe (P.elimWithOne.prog.eval FreeSemigroup.of idx))).prod =
      (M.map (P.eval FreeSemigroup.of)).prod := by
    intro M
    induction M with
    | nil => simp
    | cons r t ih =>
      simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
      have hspec := P.elimWithOne_spec r
      cases hopt : P.elimWithOne.mapIdx r with
      | none =>
        rw [hopt] at hspec
        dsimp only at hspec
        rw [← hspec, one_mul, ih]
      | some idx =>
        rw [hopt] at hspec
        dsimp only at hspec
        simp only [List.map_cons, List.prod_cons]
        rw [hspec, ih]
  have hwithL := hwith L
  have hne : L.filterMap P.elimWithOne.mapIdx ≠ [] := by
    intro hemp
    rw [hemp] at hwithL
    simp only [List.map_nil, List.prod_nil] at hwithL
    rw [hprod] at hwithL
    exact WithOne.one_ne_coe hwithL
  refine ⟨hne, List.length_filterMap_le _ _, ?_⟩
  apply WithOne.coe_injective
  let l := (L.filterMap P.elimWithOne.mapIdx).map (P.elimWithOne.prog.eval FreeSemigroup.of)
  have hl : l ≠ [] := by simpa [l] using hne
  have hmap : l.map WithOne.coeMulHom =
      (L.filterMap P.elimWithOne.mapIdx).map
        (fun idx ↦ WithOne.coe (P.elimWithOne.prog.eval FreeSemigroup.of idx)) := by
    simp [l, List.map_map]
  calc WithOne.coe (listProd l hl)
      = WithOne.coeMulHom (listProd l hl) := rfl
    _ = listProd (l.map WithOne.coeMulHom) (by simpa using hl) :=
        (listProd_map WithOne.coeMulHom hl).symm
    _ = (l.map WithOne.coeMulHom).prod := listProd_eq_prod _
    _ = ((L.filterMap P.elimWithOne.mapIdx).map
          (fun idx ↦ WithOne.coe (P.elimWithOne.prog.eval FreeSemigroup.of idx))).prod := by
        rw [hmap]
    _ = (L.map (P.eval FreeSemigroup.of)).prod := hwithL
    _ = WithOne.coe target := hprod

/-! ### Linear and Tree Product Query Schemes -/

/-- A semigroup-oblivious preprocessing and `k`-step query scheme for Linear Product queries
on arrays of length `n` (`main.tex`, Sections 1–2). -/
structure LinearQueryScheme (n k : ℕ) where
  /-- The straight-line semigroup preprocessing program. -/
  prog : PrepProgram (Fin n)
  /-- For each query `i ≤ j`, a nonempty list of at most `k` precomputed entries. -/
  plan : ∀ (i j : Fin n), i ≤ j → List (Fin prog.size)
  /-- Every query plan uses at least one entry. -/
  plan_ne_nil : ∀ (i j : Fin n) (h : i ≤ j), plan i j h ≠ []
  /-- Every query plan uses at most `k` precomputed entries (`k` steps). -/
  plan_length_le : ∀ (i j : Fin n) (h : i ≤ j), (plan i j h).length ≤ k
  /-- Universal correctness in `FreeSemigroup (Fin n)` (hence in every semigroup). -/
  correct_free : ∀ (i j : Fin n) (h : i ≤ j),
    listProd ((plan i j h).map (prog.eval FreeSemigroup.of))
      (by simp [plan_ne_nil i j h]) = rangeProd FreeSemigroup.of i j h

/-- Universal correctness of a `LinearQueryScheme`: it answers every Linear Product query
in every semigroup `S` (in any universe) using at most `k` precomputed entries. -/
theorem LinearQueryScheme.correct {n k : ℕ} (scheme : LinearQueryScheme n k)
    {S : Type*} [Semigroup S] (s : Fin n → S) (i j : Fin n) (h : i ≤ j) :
    listProd ((scheme.plan i j h).map (scheme.prog.eval s))
      (by simp [scheme.plan_ne_nil i j h]) = rangeProd s i j h := by
  let f : FreeSemigroup (Fin n) →ₙ* S := FreeSemigroup.lift s
  have hs : s = f ∘ FreeSemigroup.of := by funext x; simp [f]
  have hprog : scheme.prog.eval s = f ∘ scheme.prog.eval FreeSemigroup.of := by
    funext t
    conv_lhs => rw [hs]
    exact scheme.prog.eval_map f FreeSemigroup.of t
  calc listProd ((scheme.plan i j h).map (scheme.prog.eval s)) _
      = listProd (((scheme.plan i j h).map (scheme.prog.eval FreeSemigroup.of)).map f)
          (by simp [scheme.plan_ne_nil i j h]) :=
        listProd_congr (by rw [hprog, List.map_map]) _ _
    _ = f (listProd ((scheme.plan i j h).map (scheme.prog.eval FreeSemigroup.of)) _) :=
        listProd_map f _
    _ = f (rangeProd FreeSemigroup.of i j h) := by rw [scheme.correct_free i j h]
    _ = rangeProd (f ∘ FreeSemigroup.of) i j h := (rangeProd_map f _ i j h).symm
    _ = rangeProd s i j h := by rw [← hs]

/-- A semigroup-oblivious preprocessing and `k`-step query scheme for Tree Product queries
on a tree `T` (`main.tex`, Sections 1 and 3). -/
structure TreeQueryScheme {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (k : ℕ) where
  /-- The straight-line semigroup preprocessing program over vertices `V`. -/
  prog : PrepProgram V
  /-- For any pair of vertices `(u, v)`, a nonempty list of at most `k` precomputed entries. -/
  plan : V → V → List (Fin prog.size)
  /-- Every query plan is nonempty. -/
  plan_ne_nil : ∀ u v : V, plan u v ≠ []
  /-- Every query plan uses at most `k` precomputed entries (`k` steps). -/
  plan_length_le : ∀ u v : V, (plan u v).length ≤ k
  /-- Universal correctness in `FreeSemigroup V`. -/
  correct_free : ∀ u v : V,
    listProd ((plan u v).map (prog.eval FreeSemigroup.of))
      (by simp [plan_ne_nil u v]) = treeProd hT FreeSemigroup.of u v

/-- Universal correctness of a `TreeQueryScheme` in every semigroup `S` (in any universe). -/
theorem TreeQueryScheme.correct {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {k : ℕ}
    (scheme : TreeQueryScheme T hT k) {S : Type*} [Semigroup S] (val : V → S) (u v : V) :
    listProd ((scheme.plan u v).map (scheme.prog.eval val))
      (by simp [scheme.plan_ne_nil u v]) = treeProd hT val u v := by
  let f : FreeSemigroup V →ₙ* S := FreeSemigroup.lift val
  have hval : val = f ∘ FreeSemigroup.of := by funext x; simp [f]
  have hprog : scheme.prog.eval val = f ∘ scheme.prog.eval FreeSemigroup.of := by
    funext t
    conv_lhs => rw [hval]
    exact scheme.prog.eval_map f FreeSemigroup.of t
  calc listProd ((scheme.plan u v).map (scheme.prog.eval val)) _
      = listProd (((scheme.plan u v).map (scheme.prog.eval FreeSemigroup.of)).map f)
          (by simp [scheme.plan_ne_nil u v]) :=
        listProd_congr (by rw [hprog, List.map_map]) _ _
    _ = f (listProd ((scheme.plan u v).map (scheme.prog.eval FreeSemigroup.of)) _) :=
        listProd_map f _
    _ = f (treeProd hT FreeSemigroup.of u v) := by rw [scheme.correct_free u v]
    _ = treeProd hT (f ∘ FreeSemigroup.of) u v := (treeProd_map f hT _ u v).symm
    _ = treeProd hT val u v := by rw [← hval]

/-- A semigroup-oblivious preprocessing and `k`-step query scheme for ancestor-to-descendant
Tree Product queries on a rooted tree `(T, r)` (`main.tex`, lines 845–859). -/
structure AncTreeQueryScheme {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) (k : ℕ) where
  /-- The straight-line semigroup preprocessing program over vertices `V`. -/
  prog : PrepProgram V
  /-- For any pair `(u, v)` with `u` an ancestor of `v`, a nonempty list of `≤ k` entries. -/
  plan : ∀ (u v : V), hT.IsAncestor r u v → List (Fin prog.size)
  /-- Every query plan is nonempty. -/
  plan_ne_nil : ∀ (u v : V) (h : hT.IsAncestor r u v), plan u v h ≠ []
  /-- Every query plan uses at most `k` precomputed entries (`k` steps). -/
  plan_length_le : ∀ (u v : V) (h : hT.IsAncestor r u v), (plan u v h).length ≤ k
  /-- Universal correctness in `FreeSemigroup V`. -/
  correct_free : ∀ (u v : V) (h : hT.IsAncestor r u v),
    listProd ((plan u v h).map (prog.eval FreeSemigroup.of))
      (by simp [plan_ne_nil u v h]) = treeProd hT FreeSemigroup.of u v

/-- Universal correctness of an `AncTreeQueryScheme` in every semigroup `S`. -/
theorem AncTreeQueryScheme.correct {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k : ℕ}
    (scheme : AncTreeQueryScheme T hT r k) {S : Type*} [Semigroup S] (val : V → S)
    (u v : V) (h : hT.IsAncestor r u v) :
    listProd ((scheme.plan u v h).map (scheme.prog.eval val))
      (by simp [scheme.plan_ne_nil u v h]) = treeProd hT val u v := by
  let f : FreeSemigroup V →ₙ* S := FreeSemigroup.lift val
  have hval : val = f ∘ FreeSemigroup.of := by funext x; simp [f]
  have hprog : scheme.prog.eval val = f ∘ scheme.prog.eval FreeSemigroup.of := by
    funext t
    conv_lhs => rw [hval]
    exact scheme.prog.eval_map f FreeSemigroup.of t
  calc listProd ((scheme.plan u v h).map (scheme.prog.eval val)) _
      = listProd (((scheme.plan u v h).map (scheme.prog.eval FreeSemigroup.of)).map f)
          (by simp [scheme.plan_ne_nil u v h]) :=
        listProd_congr (by rw [hprog, List.map_map]) _ _
    _ = f (listProd ((scheme.plan u v h).map (scheme.prog.eval FreeSemigroup.of)) _) :=
        listProd_map f _
    _ = f (treeProd hT FreeSemigroup.of u v) := by rw [scheme.correct_free u v h]
    _ = treeProd hT (f ∘ FreeSemigroup.of) u v := (treeProd_map f hT _ u v).symm
    _ = treeProd hT val u v := by rw [← hval]

/-! ### Commutative Idempotent Union Semigroup and `k`-Covering Sets (`main.tex`, Section 2.2) -/

/-- Nonempty finite subsets of `α` under set union, forming a commutative idempotent semigroup
used to connect preprocessing lower bounds to `k`-covering sets (`main.tex`, lines 684–710). -/
@[ext]
structure UnionSemigroup (α : Type*) where
  /-- The underlying finite subset. -/
  set : Finset α
  /-- Nonemptiness witness. -/
  nonempty : set.Nonempty
  deriving DecidableEq

instance instCommSemigroupUnionSemigroup (α : Type*) [DecidableEq α] :
    CommSemigroup (UnionSemigroup α) where
  mul a b := ⟨a.set ∪ b.set, a.nonempty.mono Finset.subset_union_left⟩
  mul_assoc a b c := by
    apply UnionSemigroup.ext
    exact Finset.union_assoc a.set b.set c.set
  mul_comm a b := by
    apply UnionSemigroup.ext
    exact Finset.union_comm a.set b.set

/-- Every element of `UnionSemigroup α` is idempotent: `a * a = a`. -/
theorem unionSemigroup_mul_self {α : Type*} [DecidableEq α] (a : UnionSemigroup α) :
    a * a = a := by
  apply UnionSemigroup.ext
  exact Finset.union_idempotent a.set

/-- The singleton embedding `x ↦ {x}` into `UnionSemigroup α`. -/
@[expose] def UnionSemigroup.singleton {α : Type*} (x : α) : UnionSemigroup α :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- In `UnionSemigroup α`, the `listProd` of nonempty sets has underlying set equal to their
union. -/
theorem listProd_unionSemigroup_set {α : Type*} [DecidableEq α]
    {l : List (UnionSemigroup α)} (hl : l ≠ []) :
    (listProd l hl).set = l.toFinset.biUnion UnionSemigroup.set := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil _ _
      rw [listProd_cons_of_ne_nil a ht]
      change a.set ∪ (listProd (b :: t') ht).set = _
      rw [ih ht]
      ext x
      simp

/-- In `UnionSemigroup (Fin n)` with `s i = {i}`, `rangeProd s i j h` is the integer interval
`Finset.Icc i j`. -/
theorem rangeProd_unionSemigroup_singleton {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    (rangeProd (UnionSemigroup.singleton (α := Fin n)) i j h).set = Finset.Icc i j := by
  unfold rangeProd
  rw [listProd_unionSemigroup_set]
  ext x
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
    have hy' := (mem_rangeIndices_iff h).mp hy
    have hxy : x = y := Finset.mem_singleton.mp hx
    rwa [hxy]
  · intro hx
    refine ⟨UnionSemigroup.singleton x, ⟨x, (mem_rangeIndices_iff h).mpr hx, rfl⟩,
      Finset.mem_singleton_self x⟩

/-- A family `P` of subsets of `Fin n` is a `k`-covering set (`main.tex`, lines 675–678) if every
nonempty integer interval `[i, j]` (`i ≤ j`) is the union of at most `k` subsets in `P`. -/
def IsKCovering (n k : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  ∀ (i j : Fin n), i ≤ j →
    ∃ F : Finset (Finset (Fin n)), F ⊆ P ∧ F.card ≤ k ∧ F.biUnion id = Finset.Icc i j

/-- Characterization of `IsKCovering`. -/
theorem isKCovering_iff {n k : ℕ} {P : Finset (Finset (Fin n))} :
    IsKCovering n k P ↔
      ∀ (i j : Fin n), i ≤ j →
        ∃ F : Finset (Finset (Fin n)), F ⊆ P ∧ F.card ≤ k ∧ F.biUnion id = Finset.Icc i j :=
  Iff.rfl

/-- Removing the empty set from a `k`-covering preserves `IsKCovering` without increasing size. -/
theorem IsKCovering.erase_empty {n k : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsKCovering n k P) : IsKCovering n k (P.erase ∅) := by
  intro i j hij
  obtain ⟨F, hFP, hcard, hunion⟩ := hP i j hij
  refine ⟨F.erase ∅, Finset.erase_subset_erase ∅ hFP,
    (Finset.card_erase_le).trans hcard, ?_⟩
  rw [← hunion]
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase]
  constructor
  · rintro ⟨Q, ⟨_, hQF⟩, hx⟩
    exact ⟨Q, hQF, hx⟩
  · rintro ⟨Q, hQF, hx⟩
    exact ⟨Q, ⟨Finset.ne_empty_of_mem hx, hQF⟩, hx⟩

/-- Monotonicity of `IsKCovering` in `k`. -/
theorem IsKCovering.mono_k {n k₁ k₂ : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsKCovering n k₁ P) (hk : k₁ ≤ k₂) : IsKCovering n k₂ P := by
  intro i j hij
  obtain ⟨F, hFP, hcard, hunion⟩ := hP i j hij
  exact ⟨F, hFP, hcard.trans hk, hunion⟩

/-- The full family of all subsets of `Fin n` is a `1`-covering (hence a `k`-covering for all
`k ≥ 1`). -/
theorem exists_isKCovering {n k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Finset (Finset (Fin n)), IsKCovering n k P := by
  refine ⟨Finset.univ, fun i j _ ↦ ?_⟩
  refine ⟨{Finset.Icc i j}, Finset.subset_univ _, by simpa using hk, by simp⟩

/-- Minimum cardinality `P_k(n)` of a `k`-covering set of `[1, n]` (`main.tex`, line 680).
Defined as `0` when `k = 0` and `n > 0` (no `0`-covering exists). -/
noncomputable def minKCovering (n k : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, ∃ P : Finset (Finset (Fin n)), IsKCovering n k P ∧ P.card = m then
    Nat.find h
  else 0

/-- Every `k`-covering `P` of `Fin n` has cardinality at least `P_k(n)`. -/
theorem minKCovering_le_card {n k : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsKCovering n k P) : minKCovering n k ≤ P.card := by
  classical
  have hex : ∃ m, ∃ Q : Finset (Finset (Fin n)), IsKCovering n k Q ∧ Q.card = m :=
    ⟨P.card, P, hP, rfl⟩
  have hmin : minKCovering n k = Nat.find hex := by
    unfold minKCovering
    split_ifs
    rfl
  rw [hmin]
  exact Nat.find_min' hex ⟨P, hP, rfl⟩

/-- For `k ≥ 1`, there exists an optimal `k`-covering of `Fin n` achieving cardinality `P_k(n)`
and containing only nonempty subsets. -/
theorem exists_isKCovering_card_eq_minKCovering (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Finset (Finset (Fin n)),
      IsKCovering n k P ∧ P.card = minKCovering n k ∧ ∀ Q ∈ P, Q.Nonempty := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_isKCovering (n := n) hk
  have hex : ∃ m, ∃ Q : Finset (Finset (Fin n)), IsKCovering n k Q ∧ Q.card = m :=
    ⟨P₀.card, P₀, hP₀, rfl⟩
  obtain ⟨P, hP, hcard⟩ := Nat.find_spec hex
  have hmin : minKCovering n k = Nat.find hex := by
    unfold minKCovering
    split_ifs
    rfl
  refine ⟨P.erase ∅, hP.erase_empty, ?_, fun Q hQ ↦ ?_⟩
  · apply le_antisymm
    · exact (Finset.card_erase_le).trans (by omega)
    · exact minKCovering_le_card hP.erase_empty
  · exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hQ).1

/-- Antitonicity of `P_k(n)` in `k`: for `1 ≤ k₁ ≤ k₂`, `P_{k₂}(n) ≤ P_{k₁}(n)`. -/
theorem minKCovering_anti_k (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    minKCovering n k₂ ≤ minKCovering n k₁ := by
  obtain ⟨P, hP, hcard, _⟩ := exists_isKCovering_card_eq_minKCovering n hk₁
  rw [← hcard]
  exact minKCovering_le_card (hP.mono_k hk)

/-- Reduction from semigroup preprocessing to `k`-covering (`main.tex`, lines 684–710):
any straight-line preprocessing program + `k`-step query plan that works on the commutative
idempotent semigroup `UnionSemigroup (Fin n)` induces a `k`-covering of cardinality `≤ prog.size`,
so `P_k(n) ≤ prog.size`. -/
theorem minKCovering_le_of_unionSemigroup {n k : ℕ} (prog : PrepProgram (Fin n))
    (plan : ∀ (i j : Fin n), i ≤ j → List (Fin prog.size))
    (hne : ∀ i j h, plan i j h ≠ [])
    (hlen : ∀ i j h, (plan i j h).length ≤ k)
    (hcorr : ∀ i j h,
      listProd ((plan i j h).map (prog.eval (UnionSemigroup.singleton (α := Fin n))))
        (by simp [hne i j h]) =
        rangeProd (UnionSemigroup.singleton (α := Fin n)) i j h) :
    minKCovering n k ≤ prog.size := by
  let f : Fin prog.size → Finset (Fin n) :=
    fun t ↦ (prog.eval (UnionSemigroup.singleton (α := Fin n)) t).set
  let P : Finset (Finset (Fin n)) := Finset.univ.image f
  have hcov : IsKCovering n k P := by
    intro i j hij
    let L := plan i j hij
    let F : Finset (Finset (Fin n)) := L.toFinset.image f
    refine ⟨F, Finset.image_subset_image (Finset.subset_univ _), ?_, ?_⟩
    · calc F.card ≤ L.toFinset.card := Finset.card_image_le
        _ ≤ L.length := List.toFinset_card_le L
        _ ≤ k := hlen i j hij
    · have heq := congrArg UnionSemigroup.set (hcorr i j hij)
      rw [listProd_unionSemigroup_set, rangeProd_unionSemigroup_singleton] at heq
      rw [← heq]
      ext x
      simp only [F, f, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, id_eq]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
        exact ⟨prog.eval UnionSemigroup.singleton t,
          List.mem_map.mpr ⟨t, ht, rfl⟩, hx⟩
      · rintro ⟨u, hu, hx⟩
        rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
        exact ⟨(prog.eval UnionSemigroup.singleton t).set, ⟨t, ht, rfl⟩, hx⟩
  calc minKCovering n k ≤ P.card := minKCovering_le_card hcov
    _ ≤ (Finset.univ : Finset (Fin prog.size)).card := Finset.card_image_le
    _ = prog.size := by simp

/-- Corollary: `P_k(n)` lower-bounds the preprocessing size of every `LinearQueryScheme n k`. -/
theorem minKCovering_le_linearQueryScheme_size {n k : ℕ} (scheme : LinearQueryScheme n k) :
    minKCovering n k ≤ scheme.prog.size :=
  minKCovering_le_of_unionSemigroup scheme.prog scheme.plan scheme.plan_ne_nil
    scheme.plan_length_le (fun i j h ↦ scheme.correct UnionSemigroup.singleton i j h)

end Papers.arxiv_2406_06321
