module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Tree.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Greedy BST on Permutation Initial Tree

This module defines the geometric binary search tree framework, the online `Greedy` algorithm,
initial tree configurations (empty, flat, and permutation initial trees), mirror point sets,
pattern avoidance, and preorder sequences for Akash Pareek, *"Greedy BST on Permutation Initial
Tree"* (`arXiv:2407.03666`).

## Main definitions

- `GridPoint`: a point `(key, time)` in the key-time plane (`main.tex:754`).
- `InRect`, `RectSatisfied`, `IsArborallySatisfied`: closed axis-aligned rectangles and the
  arboral satisfaction condition (`main.tex:757, 788–791`).
- `optArboralCost`: minimum cardinality of an arborally satisfied superset (`main.tex:790–793`).
- `greedyTouchKeys`, `greedyStep`, `greedyStateAux`, `greedyPoints`, `greedyTouchedAt`,
  `greedyCost`: the online `Greedy` sweep-line algorithm and its cost (`main.tex:804–839`).
- `mirrorPoint`, `mirrorSet`, `seqPoints`: reflection across the key axis (`def:mirror`,
  `main.tex:842–843`).
- `emptyInit`, `flatInit`, `permInitialTree`, `IsPermutationInitialTree`: initial tree
  configurations (`def:initialtree`, `main.tex:853–924`).
- `ContainsPattern`, `AvoidsPattern`, `pattern231`: permutation pattern avoidance
  (`main.tex:707`).
- `preorderList`, `IsPreorderSeq`, `IsPreorderInitialTree`: preorder traversal of ordered binary
  search trees (`Cslib.DataStructure.SearchTree.Ordered`) and preorder initial trees
  (`main.tex:711–712, 1068–1071`).

## Main results

- `mirrorSet_involutive`: reflecting a point set twice recovers it.
- `greedyCost_flatInit_eq_emptyInit`: the horizontal-line flat initial tree and the empty initial
  set yield identical `Greedy` executions and costs (`main.tex:855`, Figure 3(b)).
- `isArborallySatisfied_greedyPoints`: `Greedy` outputs an arborally satisfied set whenever the
  initial point set is arborally satisfied and lies below time `1`.
- `permInitialTree_ne_flatInit`: for `2 ≤ n`, every permutation initial tree differs from the flat
  initial tree (`main.tex:961`).
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

/-- A point in the key-time plane (`main.tex:754`), where `key` is the horizontal coordinate and
`time` is the vertical coordinate. -/
@[ext]
public structure GridPoint (α : Type*) where
  /-- The key ($x$-coordinate) of the point. -/
  key : α
  /-- The time ($y$-coordinate) of the point. -/
  time : ℤ
  deriving DecidableEq, Repr

section Geometry

variable {α : Type*} [LinearOrder α]

/-- `InRect p q r` holds when `r` lies in the closed axis-aligned rectangle `□_{pq}` spanned by
`p` and `q` (`main.tex:757`). -/
@[expose]
public def InRect (p q r : GridPoint α) : Prop :=
  min p.key q.key ≤ r.key ∧ r.key ≤ max p.key q.key ∧
    min p.time q.time ≤ r.time ∧ r.time ≤ max p.time q.time

public instance instDecidableInRect (p q r : GridPoint α) : Decidable (InRect p q r) := by
  unfold InRect
  infer_instance

/-- Coordinate characterization of rectangle membership `InRect`. -/
public theorem inRect_iff (p q r : GridPoint α) :
    InRect p q r ↔
      min p.key q.key ≤ r.key ∧ r.key ≤ max p.key q.key ∧
        min p.time q.time ≤ r.time ∧ r.time ≤ max p.time q.time := Iff.rfl

/-- Symmetry of rectangle membership in the two defining corners. -/
public theorem inRect_comm (p q r : GridPoint α) : InRect p q r ↔ InRect q p r := by
  simp only [InRect, min_comm, max_comm]

/-- A rectangle `□_{pq}` is arborally satisfied in `X` (`main.tex:788`) if `p` and `q` lie on the
same horizontal or vertical line, or there is a third point `r ∈ X \ {p, q}` inside `□_{pq}`. -/
@[expose]
public def RectSatisfied (X : Finset (GridPoint α)) (p q : GridPoint α) : Prop :=
  p.key = q.key ∨ p.time = q.time ∨ ∃ r ∈ X, r ≠ p ∧ r ≠ q ∧ InRect p q r

public instance instDecidableRectSatisfied (X : Finset (GridPoint α)) (p q : GridPoint α) :
    Decidable (RectSatisfied X p q) := by
  unfold RectSatisfied
  infer_instance

/-- Symmetry of `RectSatisfied` in its two endpoints. -/
public theorem rectSatisfied_comm (X : Finset (GridPoint α)) (p q : GridPoint α) :
    RectSatisfied X p q ↔ RectSatisfied X q p := by
  simp only [RectSatisfied, eq_comm, inRect_comm]
  constructor
  · rintro (h | h | ⟨r, hr, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, hr, h2, h1, h3⟩)
  · rintro (h | h | ⟨r, hr, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, hr, h2, h1, h3⟩)

/-- Monotonicity of `RectSatisfied` under adding points to `X`. -/
public theorem RectSatisfied.mono {X Y : Finset (GridPoint α)} {p q : GridPoint α}
    (hXY : X ⊆ Y) (h : RectSatisfied X p q) : RectSatisfied Y p q := by
  rcases h with hk | ht | ⟨r, hr, hne1, hne2, hin⟩
  · exact Or.inl hk
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨r, hXY hr, hne1, hne2, hin⟩)

/-- A finite point set `X` is arborally satisfied (`main.tex:788–791`) if every pair of points
`p, q ∈ X` forms an arborally satisfied rectangle in `X`. -/
public def IsArborallySatisfied (X : Finset (GridPoint α)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, RectSatisfied X p q

/-- Characterization of `IsArborallySatisfied`. -/
public theorem isArborallySatisfied_iff (X : Finset (GridPoint α)) :
    IsArborallySatisfied X ↔ ∀ p ∈ X, ∀ q ∈ X, RectSatisfied X p q := Iff.rfl

/-- Every Cartesian product grid `K ×ˢ T` is arborally satisfied. -/
public theorem isArborallySatisfied_grid (K : Finset α) (T : Finset ℤ) :
    IsArborallySatisfied ((K ×ˢ T).image fun pt => ⟨pt.1, pt.2⟩) := by
  intro p hp q hq
  rcases Finset.mem_image.mp hp with ⟨⟨px, py⟩, hpm, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨⟨qx, qy⟩, hqm, rfl⟩
  rw [Finset.mem_product] at hpm hqm
  by_cases hkx : px = qx
  · exact Or.inl hkx
  · by_cases hky : py = qy
    · exact Or.inr (Or.inl hky)
    · refine Or.inr (Or.inr ⟨⟨px, qy⟩, ?_, ?_, ?_, ?_⟩)
      · exact Finset.mem_image.mpr ⟨(px, qy), Finset.mem_product.mpr ⟨hpm.1, hqm.2⟩, rfl⟩
      · intro heq
        exact hky (congrArg GridPoint.time heq).symm
      · intro heq
        exact hkx (congrArg GridPoint.key heq)
      · exact ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩

/-- Every finite point set is contained in a finite arborally satisfied superset. -/
public theorem exists_arborallySatisfied_superset (S : Finset (GridPoint α)) :
    ∃ Y : Finset (GridPoint α), S ⊆ Y ∧ IsArborallySatisfied Y := by
  let K : Finset α := S.image GridPoint.key
  let T : Finset ℤ := S.image GridPoint.time
  refine ⟨(K ×ˢ T).image fun pt => ⟨pt.1, pt.2⟩, ?_, isArborallySatisfied_grid K T⟩
  intro p hp
  refine Finset.mem_image.mpr ⟨(p.key, p.time), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image_of_mem _ hp
  · exact Finset.mem_image_of_mem _ hp
  · cases p; rfl

/-- The minimum cardinality of an arborally satisfied superset of `S` (`main.tex:790–793`), which
by Demaine et al. equals the offline optimal BST cost `OPT(S)`. -/
public noncomputable def optArboralCost (S : Finset (GridPoint α)) : ℕ :=
  sInf { c : ℕ | ∃ Y : Finset (GridPoint α), S ⊆ Y ∧ IsArborallySatisfied Y ∧ Y.card = c }

/-- `optArboralCost S` is attained by some arborally satisfied superset `Y ⊇ S`. -/
public theorem optArboralCost_attained (S : Finset (GridPoint α)) :
    ∃ Y : Finset (GridPoint α), S ⊆ Y ∧ IsArborallySatisfied Y ∧ Y.card = optArboralCost S := by
  obtain ⟨Y₀, hsub, hsat⟩ := exists_arborallySatisfied_superset S
  exact Nat.sInf_mem (s := { c | ∃ Y, S ⊆ Y ∧ IsArborallySatisfied Y ∧ Y.card = c })
    ⟨Y₀.card, Y₀, hsub, hsat, rfl⟩

/-- `optArboralCost S` is a lower bound on the cardinality of any arborally satisfied superset. -/
public theorem optArboralCost_le {S Y : Finset (GridPoint α)} (hsub : S ⊆ Y)
    (hsat : IsArborallySatisfied Y) : optArboralCost S ≤ Y.card :=
  Nat.sInf_le ⟨Y, hsub, hsat, rfl⟩

/-- `optArboralCost S` is at least `S.card`. -/
public theorem card_le_optArboralCost (S : Finset (GridPoint α)) :
    S.card ≤ optArboralCost S := by
  obtain ⟨Y, hsub, _, hcard⟩ := optArboralCost_attained S
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Reflection of a point across the key ($x$-)axis: `(x, y) ↦ (x, -y)` (`def:mirror`,
`main.tex:842–843`). -/
@[expose]
public def mirrorPoint (p : GridPoint α) : GridPoint α :=
  ⟨p.key, -p.time⟩

omit [LinearOrder α] in
/-- Reflecting a point preserves its key coordinate. -/
@[simp]
public theorem mirrorPoint_key (p : GridPoint α) : (mirrorPoint p).key = p.key := rfl

omit [LinearOrder α] in
/-- Reflecting a point negates its time coordinate. -/
@[simp]
public theorem mirrorPoint_time (p : GridPoint α) : (mirrorPoint p).time = -p.time := rfl

omit [LinearOrder α] in
/-- Evaluation of `mirrorPoint` on an explicit `GridPoint.mk`. -/
@[simp]
public theorem mirrorPoint_mk (x : α) (t : ℤ) :
    mirrorPoint (⟨x, t⟩ : GridPoint α) = ⟨x, -t⟩ := rfl

omit [LinearOrder α] in
/-- Reflecting a point twice across the key axis returns the same point. -/
@[simp]
public theorem mirrorPoint_mirrorPoint (p : GridPoint α) : mirrorPoint (mirrorPoint p) = p := by
  cases p
  simp [mirrorPoint]

omit [LinearOrder α] in
/-- `mirrorPoint` is injective. -/
public theorem mirrorPoint_injective : Function.Injective (mirrorPoint (α := α)) :=
  Function.LeftInverse.injective mirrorPoint_mirrorPoint

/-- The mirror point set `ℳ(X)` obtained by reflecting every point of `X` across the $x$-axis
(`def:mirror`, `main.tex:842–843`). -/
public def mirrorSet (X : Finset (GridPoint α)) : Finset (GridPoint α) :=
  X.image mirrorPoint

/-- Membership in `mirrorSet X`. -/
public theorem mem_mirrorSet {X : Finset (GridPoint α)} {p : GridPoint α} :
    p ∈ mirrorSet X ↔ mirrorPoint p ∈ X := by
  simp only [mirrorSet, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro h
    exact ⟨mirrorPoint p, h, mirrorPoint_mirrorPoint p⟩

/-- `mirrorSet` is an involution on finite point sets. -/
@[simp]
public theorem mirrorSet_involutive (X : Finset (GridPoint α)) :
    mirrorSet (mirrorSet X) = X := by
  ext p
  simp [mem_mirrorSet]

/-- `mirrorSet` preserves cardinality. -/
@[simp]
public theorem card_mirrorSet (X : Finset (GridPoint α)) : (mirrorSet X).card = X.card :=
  Finset.card_image_of_injective X mirrorPoint_injective

/-- Geometric point set `{(S i, i + 1) | i : Fin m}` corresponding to a search sequence `S`
(`main.tex:754`), using 1-based positive integer times `1, ..., m`. -/
public def seqPoints {m : ℕ} (S : Fin m → α) : Finset (GridPoint α) :=
  Finset.univ.image fun i : Fin m => ⟨S i, (i.val : ℤ) + 1⟩

/-- Membership in `seqPoints S`. -/
public theorem mem_seqPoints {m : ℕ} {S : Fin m → α} {p : GridPoint α} :
    p ∈ seqPoints S ↔ ∃ i : Fin m, ⟨S i, (i.val : ℤ) + 1⟩ = p := by
  simp [seqPoints]

/-- Every point of `seqPoints S` has strictly positive time in `{1, ..., m}`. -/
public theorem pos_time_of_mem_seqPoints {m : ℕ} {S : Fin m → α} {p : GridPoint α}
    (hp : p ∈ seqPoints S) : 1 ≤ p.time ∧ p.time ≤ m := by
  rcases mem_seqPoints.mp hp with ⟨i, rfl⟩
  dsimp only
  omega

/-- Every point of `mirrorSet (seqPoints S)` has negative time in `{-m, ..., -1}`. -/
public theorem neg_time_of_mem_mirror_seqPoints {m : ℕ} {S : Fin m → α} {p : GridPoint α}
    (hp : p ∈ mirrorSet (seqPoints S)) : -(m : ℤ) ≤ p.time ∧ p.time ≤ -1 := by
  have h := pos_time_of_mem_seqPoints (mem_mirrorSet.mp hp)
  simp only [mirrorPoint] at h
  omega

/-- `seqPoints S` has cardinality `m`. -/
@[simp]
public theorem card_seqPoints {m : ℕ} (S : Fin m → α) : (seqPoints S).card = m := by
  rw [seqPoints, Finset.card_image_of_injective _ (fun i j h => by
    have ht : (i.val : ℤ) + 1 = (j.val : ℤ) + 1 := congrArg GridPoint.time h
    exact Fin.ext (by omega))]
  simp

/-- The empty initial point set (`main.tex:855`). -/
public def emptyInit : Finset (GridPoint α) := ∅

omit [LinearOrder α] in
/-- `emptyInit` is the empty `Finset`. -/
@[simp]
public theorem emptyInit_eq_empty : (emptyInit (α := α)) = ∅ := by rfl

omit [LinearOrder α] in
/-- No point belongs to `emptyInit`. -/
public theorem notMem_emptyInit (p : GridPoint α) : p ∉ (emptyInit (α := α)) :=
  Finset.notMem_empty p

/-- The flat initial tree `I_f = {(x, -1) | x ∈ keys}` lying on the horizontal line `t = -1`
(`main.tex:855`, Figure 3(b)). -/
public def flatInit (keys : Finset α) : Finset (GridPoint α) :=
  keys.image fun x => ⟨x, -1⟩

/-- Membership in `flatInit keys`. -/
public theorem mem_flatInit {keys : Finset α} {p : GridPoint α} :
    p ∈ flatInit keys ↔ p.key ∈ keys ∧ p.time = -1 := by
  simp only [flatInit, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, ht⟩
    cases p
    simp only at hx ht
    subst ht
    exact ⟨_, hx, rfl⟩

/-- `flatInit keys` is arborally satisfied since all points share `time = -1`. -/
public theorem isArborallySatisfied_flatInit (keys : Finset α) :
    IsArborallySatisfied (flatInit keys) := by
  intro p hp q hq
  exact Or.inr (Or.inl ((mem_flatInit.mp hp).2.trans (mem_flatInit.mp hq).2.symm))

/-- The empty initial set is arborally satisfied. -/
public theorem isArborallySatisfied_emptyInit : IsArborallySatisfied (emptyInit (α := α)) := by
  intro p hp
  simp [emptyInit] at hp

/-! ### The online `Greedy` algorithm -/

/-- The keys touched (added on the sweep line `y = t`) by `Greedy` when searching `s` at time `t`
given the point set `X` strictly below `t` (`main.tex:804, 834–835`). A key `x ≠ s` is touched
iff some point `z = (x, y) ∈ X` with `y < t` forms an arborally unsatisfied rectangle with
`(s, t)`. -/
public def greedyTouchKeys (X : Finset (GridPoint α)) (s : α) (t : ℤ) : Finset α :=
  (X.filter fun z => z.key ≠ s ∧ z.time < t ∧ ¬ RectSatisfied X ⟨s, t⟩ z).image GridPoint.key

/-- Membership characterization for `greedyTouchKeys`. -/
public theorem mem_greedyTouchKeys {X : Finset (GridPoint α)} {s x : α} {t : ℤ} :
    x ∈ greedyTouchKeys X s t ↔
      x ≠ s ∧ ∃ z ∈ X, z.key = x ∧ z.time < t ∧ ¬ RectSatisfied X ⟨s, t⟩ z := by
  simp only [greedyTouchKeys, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hne, hlt, hunsat⟩, rfl⟩
    exact ⟨hne, z, hz, rfl, hlt, hunsat⟩
  · rintro ⟨hne, z, hz, rfl, hlt, hunsat⟩
    exact ⟨z, ⟨hz, hne, hlt, hunsat⟩, rfl⟩

/-- The searched key `s` itself is never in `greedyTouchKeys X s t`. -/
public theorem self_notMem_greedyTouchKeys (X : Finset (GridPoint α)) (s : α) (t : ℤ) :
    s ∉ greedyTouchKeys X s t := fun h => (mem_greedyTouchKeys.mp h).1 rfl

/-- One horizontal sweep-line step of `Greedy`: adds the search point `(s, t)` and all touched
points `(x, t)` for `x ∈ greedyTouchKeys X s t` (`main.tex:804`). -/
public def greedyStep (X : Finset (GridPoint α)) (s : α) (t : ℤ) : Finset (GridPoint α) :=
  insert ⟨s, t⟩ (X ∪ (greedyTouchKeys X s t).image fun x => ⟨x, t⟩)

/-- Membership characterization for `greedyStep`. -/
public theorem mem_greedyStep {X : Finset (GridPoint α)} {s : α} {t : ℤ} {p : GridPoint α} :
    p ∈ greedyStep X s t ↔
      p = ⟨s, t⟩ ∨ p ∈ X ∨ (p.time = t ∧ p.key ∈ greedyTouchKeys X s t) := by
  simp only [greedyStep, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | h | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, hx⟩)
  · rintro (rfl | h | ⟨ht, hk⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨p.key, hk, ?_⟩)
      cases p
      simp only at ht
      subst ht
      rfl

/-- `greedyStep` preserves `X` as a subset. -/
public theorem subset_greedyStep (X : Finset (GridPoint α)) (s : α) (t : ℤ) :
    X ⊆ greedyStep X s t := fun _ hp => mem_greedyStep.mpr (Or.inr (Or.inl hp))

/-- Every rectangle with one corner on the newly added sweep line `y = t` and the other corner in
`X` (strictly below `t`) is arborally satisfied in `greedyStep X s t`. -/
public theorem rectSatisfied_greedyStep_of_row {X : Finset (GridPoint α)} {t : ℤ}
    (hX : ∀ p ∈ X, p.time < t) (s : α) {u z : GridPoint α}
    (hu : u ∈ greedyStep X s t) (hut : u.time = t) (hz : z ∈ X) :
    RectSatisfied (greedyStep X s t) u z := by
  by_cases hkz : u.key = z.key
  · exact Or.inl hkz
  have hzt : z.time < t := hX z hz
  have hu_cases : u = ⟨s, t⟩ ∨ u.key ∈ greedyTouchKeys X s t := by
    rcases mem_greedyStep.mp hu with rfl | huX | ⟨_, hkt⟩
    · exact Or.inl rfl
    · exact absurd (hX u huX) (by omega)
    · exact Or.inr hkt
  rcases hu_cases with rfl | huk
  · by_cases hsat : RectSatisfied X ⟨s, t⟩ z
    · exact hsat.mono (subset_greedyStep X s t)
    · have hzk : z.key ∈ greedyTouchKeys X s t :=
        mem_greedyTouchKeys.mpr ⟨Ne.symm hkz, z, hz, rfl, hzt, hsat⟩
      refine Or.inr (Or.inr ⟨⟨z.key, t⟩, ?_, ?_, ?_, ?_⟩)
      · exact mem_greedyStep.mpr (Or.inr (Or.inr ⟨rfl, hzk⟩))
      · intro heq
        exact hkz (congrArg GridPoint.key heq).symm
      · intro heq
        have : t = z.time := congrArg GridPoint.time heq
        omega
      · exact ⟨min_le_right _ _, le_max_right _ _, by dsimp only; omega, by dsimp only; omega⟩
  · -- `u.key ∈ greedyTouchKeys X s t`, so `u.key ≠ s` and some `w = (u.key, y_w) ∈ X`
    -- has `□_{(s,t), w}` unsatisfied in `X`.
    obtain ⟨huns, w, hwX, hwkey, hwt, hwunsat⟩ := mem_greedyTouchKeys.mp huk
    by_cases hsat : RectSatisfied X u z
    · exact hsat.mono (subset_greedyStep X s t)
    -- Split by relative order of `s`, `u.key`, and `z.key`.
    rcases lt_or_gt_of_ne huns with hus | hsu
    · -- `u.key < s`
      rcases lt_or_gt_of_ne hkz with huz | hzu
      · -- `u.key < z.key`
        by_cases hzs : z.key ≤ s
        · -- `u.key < z.key ≤ s`: if `w.time ≤ z.time`, `z` satisfies `□_{(s,t), w}`!
          by_cases htz : w.time ≤ z.time
          · exfalso
            apply hwunsat
            refine Or.inr (Or.inr ⟨z, hz, ?_, ?_, ?_⟩)
            · intro heq
              have : z.time = t := congrArg GridPoint.time heq
              omega
            · intro heq
              exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq).symm)
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hwkey, min_eq_right hus.le]; exact huz.le
              · rw [hwkey, max_eq_left hus.le]; exact hzs
              · rw [min_eq_right hwt.le]; exact htz
              · rw [max_eq_left hwt.le]; exact hzt.le
          · -- `z.time < w.time`: then `w` satisfies `□_{u, z}`!
            refine Or.inr (Or.inr ⟨w, subset_greedyStep X s t hwX, ?_, ?_, ?_⟩)
            · intro heq
              have : w.time = t := (congrArg GridPoint.time heq).trans hut
              omega
            · intro heq
              exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq))
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hwkey]; exact min_le_left _ _
              · rw [hwkey]; exact le_max_left _ _
              · rw [hut, min_eq_right hzt.le]; omega
              · rw [hut, max_eq_left hzt.le]; exact hwt.le
        · -- `u.key < s < z.key`: `(s, t)` lies in `□_{u, z}`!
          push Not at hzs
          refine Or.inr (Or.inr ⟨⟨s, t⟩, mem_greedyStep.mpr (Or.inl rfl), ?_, ?_, ?_⟩)
          · intro heq
            exact huns (congrArg GridPoint.key heq).symm
          · intro heq
            have : t = z.time := congrArg GridPoint.time heq
            omega
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rw [min_eq_left huz.le]; exact hus.le
            · rw [max_eq_right huz.le]; exact hzs.le
            · rw [hut]; exact min_le_left _ _
            · rw [hut]; exact le_max_left _ _
      · -- `z.key < u.key < s`
        by_cases htz : z.time ≤ w.time
        · -- `w` satisfies `□_{u, z}`!
          refine Or.inr (Or.inr ⟨w, subset_greedyStep X s t hwX, ?_, ?_, ?_⟩)
          · intro heq
            have : w.time = t := (congrArg GridPoint.time heq).trans hut
            omega
          · intro heq
            exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq))
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hwkey]; exact min_le_left _ _
            · rw [hwkey]; exact le_max_left _ _
            · rw [hut, min_eq_right hzt.le]; exact htz
            · rw [hut, max_eq_left hzt.le]; exact hwt.le
        · -- `w.time < z.time`: `□_{(s,t), z}` is unsatisfied in `X`, so `(z.key, t)` is added!
          push Not at htz
          have hunsat_sz : ¬ RectSatisfied X ⟨s, t⟩ z := by
            intro hsz
            rcases hsz with h1 | h2 | ⟨r, hrX, hrne1, hrne2, hrin⟩
            · exact (lt_trans hzu hus).ne' h1
            · dsimp only at h2; omega
            · rcases le_or_gt r.key u.key with hru | hur
              · apply hsat
                refine Or.inr (Or.inr ⟨r, hrX, ?_, hrne2, ?_⟩)
                · intro heq
                  have : r.time = t := (congrArg GridPoint.time heq).trans hut
                  have := hX r hrX
                  omega
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [min_eq_right hzu.le]
                    have := hrin.1
                    rw [min_eq_right (lt_trans hzu hus).le] at this
                    exact this
                  · rw [max_eq_left hzu.le]; exact hru
                  · rw [hut]; exact hrin.2.2.1
                  · rw [hut]; exact hrin.2.2.2
              · apply hwunsat
                refine Or.inr (Or.inr ⟨r, hrX, hrne1, ?_, ?_⟩)
                · intro heq
                  exact hur.ne' ((congrArg GridPoint.key heq).trans hwkey)
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [hwkey, min_eq_right hus.le]; exact hur.le
                  · rw [hwkey, max_eq_left hus.le]
                    have := hrin.2.1
                    rw [max_eq_left (lt_trans hzu hus).le] at this
                    exact this
                  · rw [min_eq_right hwt.le]
                    have := hrin.2.2.1
                    rw [min_eq_right hzt.le] at this
                    exact htz.le.trans this
                  · rw [max_eq_left hwt.le]
                    have := hrin.2.2.2
                    rw [max_eq_left hzt.le] at this
                    exact this
          have hzk : z.key ∈ greedyTouchKeys X s t :=
            mem_greedyTouchKeys.mpr ⟨(lt_trans hzu hus).ne, z, hz, rfl, hzt, hunsat_sz⟩
          refine Or.inr (Or.inr ⟨⟨z.key, t⟩, mem_greedyStep.mpr (Or.inr (Or.inr ⟨rfl, hzk⟩)),
            ?_, ?_, ?_⟩)
          · intro heq; exact hkz (congrArg GridPoint.key heq).symm
          · intro heq; have : t = z.time := congrArg GridPoint.time heq; omega
          · exact ⟨min_le_right _ _, le_max_right _ _, by dsimp only; omega, by dsimp only; omega⟩
    · -- Symmetric case: `s < u.key`
      rcases lt_or_gt_of_ne hkz with huz | hzu
      · -- `s < u.key < z.key`
        by_cases htz : z.time ≤ w.time
        · refine Or.inr (Or.inr ⟨w, subset_greedyStep X s t hwX, ?_, ?_, ?_⟩)
          · intro heq
            have : w.time = t := (congrArg GridPoint.time heq).trans hut
            omega
          · intro heq
            exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq))
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hwkey]; exact min_le_left _ _
            · rw [hwkey]; exact le_max_left _ _
            · rw [hut, min_eq_right hzt.le]; exact htz
            · rw [hut, max_eq_left hzt.le]; exact hwt.le
        · push Not at htz
          have hunsat_sz : ¬ RectSatisfied X ⟨s, t⟩ z := by
            intro hsz
            rcases hsz with h1 | h2 | ⟨r, hrX, hrne1, hrne2, hrin⟩
            · exact (lt_trans hsu huz).ne h1
            · dsimp only at h2; omega
            · rcases le_or_gt u.key r.key with hur | hru
              · apply hsat
                refine Or.inr (Or.inr ⟨r, hrX, ?_, hrne2, ?_⟩)
                · intro heq
                  have : r.time = t := (congrArg GridPoint.time heq).trans hut
                  have := hX r hrX
                  omega
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [min_eq_left huz.le]; exact hur
                  · rw [max_eq_right huz.le]
                    have := hrin.2.1
                    rw [max_eq_right (lt_trans hsu huz).le] at this
                    exact this
                  · rw [hut]; exact hrin.2.2.1
                  · rw [hut]; exact hrin.2.2.2
              · apply hwunsat
                refine Or.inr (Or.inr ⟨r, hrX, hrne1, ?_, ?_⟩)
                · intro heq
                  exact hru.ne (hwkey.symm.trans (congrArg GridPoint.key heq).symm).symm
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [hwkey, min_eq_left hsu.le]
                    have := hrin.1
                    rw [min_eq_left (lt_trans hsu huz).le] at this
                    exact this
                  · rw [hwkey, max_eq_right hsu.le]; exact hru.le
                  · rw [min_eq_right hwt.le]
                    have := hrin.2.2.1
                    rw [min_eq_right hzt.le] at this
                    exact htz.le.trans this
                  · rw [max_eq_left hwt.le]
                    have := hrin.2.2.2
                    rw [max_eq_left hzt.le] at this
                    exact this
          have hzk : z.key ∈ greedyTouchKeys X s t :=
            mem_greedyTouchKeys.mpr ⟨(lt_trans hsu huz).ne', z, hz, rfl, hzt, hunsat_sz⟩
          refine Or.inr (Or.inr ⟨⟨z.key, t⟩, mem_greedyStep.mpr (Or.inr (Or.inr ⟨rfl, hzk⟩)),
            ?_, ?_, ?_⟩)
          · intro heq; exact hkz (congrArg GridPoint.key heq).symm
          · intro heq; have : t = z.time := congrArg GridPoint.time heq; omega
          · exact ⟨min_le_right _ _, le_max_right _ _, by dsimp only; omega, by dsimp only; omega⟩
      · -- `z.key < u.key`, `s < u.key`
        by_cases hsz : s ≤ z.key
        · -- `s ≤ z.key < u.key`
          by_cases htz : w.time ≤ z.time
          · exfalso
            apply hwunsat
            refine Or.inr (Or.inr ⟨z, hz, ?_, ?_, ?_⟩)
            · intro heq
              have : z.time = t := congrArg GridPoint.time heq
              omega
            · intro heq
              exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq).symm)
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hwkey, min_eq_left hsu.le]; exact hsz
              · rw [hwkey, max_eq_right hsu.le]; exact hzu.le
              · rw [min_eq_right hwt.le]; exact htz
              · rw [max_eq_left hwt.le]; exact hzt.le
          · refine Or.inr (Or.inr ⟨w, subset_greedyStep X s t hwX, ?_, ?_, ?_⟩)
            · intro heq
              have : w.time = t := (congrArg GridPoint.time heq).trans hut
              omega
            · intro heq
              exact hkz (hwkey.symm.trans (congrArg GridPoint.key heq))
            · refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hwkey]; exact min_le_left _ _
              · rw [hwkey]; exact le_max_left _ _
              · rw [hut, min_eq_right hzt.le]; omega
              · rw [hut, max_eq_left hzt.le]; exact hwt.le
        · -- `z.key < s < u.key`: `(s, t)` lies in `□_{u, z}`!
          push Not at hsz
          refine Or.inr (Or.inr ⟨⟨s, t⟩, mem_greedyStep.mpr (Or.inl rfl), ?_, ?_, ?_⟩)
          · intro heq; exact huns (congrArg GridPoint.key heq).symm
          · intro heq; have : t = z.time := congrArg GridPoint.time heq; omega
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rw [min_eq_right hzu.le]; exact hsz.le
            · rw [max_eq_left hzu.le]; exact hsu.le
            · rw [hut]; exact min_le_left _ _
            · rw [hut]; exact le_max_left _ _

/-- `greedyStep` preserves arboral satisfaction whenever all existing points lie strictly below
the sweep line `t`. -/
public theorem isArborallySatisfied_greedyStep {X : Finset (GridPoint α)} {t : ℤ}
    (hX : ∀ p ∈ X, p.time < t) (hsat : IsArborallySatisfied X) (s : α) :
    IsArborallySatisfied (greedyStep X s t) := by
  intro p hp q hq
  by_cases hpX : p ∈ X <;> by_cases hqX : q ∈ X
  · exact (hsat p hpX q hqX).mono (subset_greedyStep X s t)
  · have hqt : q.time = t := by
      rcases mem_greedyStep.mp hq with rfl | h | ⟨ht, _⟩
      · rfl
      · exact absurd h hqX
      · exact ht
    exact (rectSatisfied_comm _ p q).mpr (rectSatisfied_greedyStep_of_row hX s hq hqt hpX)
  · have hpt : p.time = t := by
      rcases mem_greedyStep.mp hp with rfl | h | ⟨ht, _⟩
      · rfl
      · exact absurd h hpX
      · exact ht
    exact rectSatisfied_greedyStep_of_row hX s hp hpt hqX
  · have hpt : p.time = t := by
      rcases mem_greedyStep.mp hp with rfl | h | ⟨ht, _⟩
      · rfl
      · exact absurd h hpX
      · exact ht
    have hqt : q.time = t := by
      rcases mem_greedyStep.mp hq with rfl | h | ⟨ht, _⟩
      · rfl
      · exact absurd h hqX
      · exact ht
    exact Or.inr (Or.inl (hpt.trans hqt.symm))

/-- Point set maintained by `Greedy` after executing the first `k` searches of `S` (at times
`1, ..., k`) starting from initial point set `I`. -/
public def greedyStateAux (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    (k : ℕ) → k ≤ m → Finset (GridPoint α)
  | 0, _ => I
  | k + 1, hk =>
      greedyStep (greedyStateAux I S k (Nat.le_of_succ_le hk)) (S ⟨k, hk⟩) ((k : ℤ) + 1)

/-- Base-step equation for `greedyStateAux`. -/
@[simp]
public theorem greedyStateAux_zero (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α)
    (h0 : 0 ≤ m) : greedyStateAux I S 0 h0 = I := by rfl

/-- Successor-step equation for `greedyStateAux`. -/
@[simp]
public theorem greedyStateAux_succ (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α)
    {k : ℕ} (hk : k + 1 ≤ m) :
    greedyStateAux I S (k + 1) hk =
      greedyStep (greedyStateAux I S k (Nat.le_of_succ_le hk)) (S ⟨k, hk⟩) ((k : ℤ) + 1) := by rfl

/-- Final point set produced by `Greedy` on search sequence `S` starting from initial point set
`I`. -/
public def greedyPoints (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    Finset (GridPoint α) :=
  greedyStateAux I S m le_rfl

/-- Unfolding equation for `greedyPoints`. -/
public theorem greedyPoints_eq_stateAux (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    greedyPoints I S = greedyStateAux I S m le_rfl := by rfl

/-- The set of keys touched (added besides `S i`) by `Greedy` at step `i` (time `i + 1`) when
starting from initial point set `I` (`main.tex:834–835`). -/
public def greedyTouchedAt (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) (i : Fin m) :
    Finset α :=
  greedyTouchKeys (greedyStateAux I S i.val (Nat.le_of_lt i.isLt)) (S i) ((i.val : ℤ) + 1)

/-- Characterization of membership in `greedyTouchedAt`. -/
public theorem mem_greedyTouchedAt {I : Finset (GridPoint α)} {m : ℕ} {S : Fin m → α}
    {i : Fin m} {x : α} :
    x ∈ greedyTouchedAt I S i ↔
      x ≠ S i ∧ ∃ z ∈ greedyStateAux I S i.val (Nat.le_of_lt i.isLt),
        z.key = x ∧ z.time < (i.val : ℤ) + 1 ∧
        ¬ RectSatisfied (greedyStateAux I S i.val (Nat.le_of_lt i.isLt))
          ⟨S i, (i.val : ℤ) + 1⟩ z :=
  mem_greedyTouchKeys

/-- The searched key `S i` itself is never in `greedyTouchedAt I S i`. -/
public theorem self_notMem_greedyTouchedAt (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α)
    (i : Fin m) : S i ∉ greedyTouchedAt I S i :=
  self_notMem_greedyTouchKeys _ _ _

/-- Membership characterization for one step of `greedyStateAux` in terms of `greedyTouchedAt`. -/
public theorem mem_greedyStateAux_succ_iff {I : Finset (GridPoint α)} {m : ℕ} {S : Fin m → α}
    {k : ℕ} {hk : k + 1 ≤ m} {p : GridPoint α} :
    p ∈ greedyStateAux I S (k + 1) hk ↔
      p = ⟨S ⟨k, hk⟩, (k : ℤ) + 1⟩ ∨
        p ∈ greedyStateAux I S k (Nat.le_of_succ_le hk) ∨
        (p.time = (k : ℤ) + 1 ∧ p.key ∈ greedyTouchedAt I S ⟨k, hk⟩) :=
  mem_greedyStep

/-- The cost of `Greedy` on a search sequence `S` of length `m` starting from initial point set
`I`: `m` plus the total number of touched points added across all steps (`main.tex:838`). -/
public def greedyCost (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) : ℕ :=
  m + ∑ i : Fin m, (greedyTouchedAt I S i).card

/-- Formula relating `greedyCost` to the sum of per-step touched key counts. -/
public theorem greedyCost_eq_add_sum (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    greedyCost I S = m + ∑ i : Fin m, (greedyTouchedAt I S i).card := by rfl

/-- If `Greedy` touches the same keys at every step on `I₁` and `I₂`, the costs agree. -/
public theorem greedyCost_congr {I₁ I₂ : Finset (GridPoint α)} {m : ℕ} {S : Fin m → α}
    (h : ∀ i, greedyTouchedAt I₁ S i = greedyTouchedAt I₂ S i) :
    greedyCost I₁ S = greedyCost I₂ S := by
  simp only [greedyCost_eq_add_sum, h]

/-- Every point in `greedyStateAux I S k hk` has `time ≤ k`, provided every point of `I` has
`time ≤ 0`. -/
public theorem time_le_of_mem_greedyStateAux {I : Finset (GridPoint α)}
    (hI : ∀ p ∈ I, p.time ≤ 0) {m : ℕ} (S : Fin m → α) {k : ℕ} (hk : k ≤ m)
    {p : GridPoint α} (hp : p ∈ greedyStateAux I S k hk) : p.time ≤ (k : ℤ) := by
  induction k with
  | zero => exact hI p hp
  | succ k ih =>
    rcases mem_greedyStep.mp hp with rfl | hprev | ⟨ht, _⟩
    · simp
    · have := ih (Nat.le_of_succ_le hk) hprev
      omega
    · omega

/-- Every search point `(S j, j + 1)` with `j < k` belongs to `greedyStateAux I S k hk`. -/
public theorem search_mem_greedyStateAux (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α)
    {k : ℕ} (hk : k ≤ m) {j : Fin m} (hj : j.val < k) :
    ⟨S j, (j.val : ℤ) + 1⟩ ∈ greedyStateAux I S k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hj_eq
      exact mem_greedyStep.mpr (Or.inl rfl)
    · exact subset_greedyStep _ _ _ (ih (Nat.le_of_succ_le hk) (by omega))

/-- Monotonicity of `greedyStateAux` in the prefix length `k`. -/
public theorem greedyStateAux_subset {I : Finset (GridPoint α)} {m : ℕ} {S : Fin m → α}
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    greedyStateAux I S k₁ (h12.trans hk₂) ⊆ greedyStateAux I S k₂ hk₂ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    exact Finset.Subset.rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂)).trans (subset_greedyStep _ _ _)

/-- Points in `greedyStateAux I S k₂ hk₂` with `time ≤ k₁` already lie in
`greedyStateAux I S k₁`. -/
public theorem mem_greedyStateAux_of_time_le {I : Finset (GridPoint α)} {m : ℕ} {S : Fin m → α}
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) {p : GridPoint α}
    (hp : p ∈ greedyStateAux I S k₂ hk₂) (ht : p.time ≤ (k₁ : ℤ)) :
    p ∈ greedyStateAux I S k₁ (h12.trans hk₂) := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    exact hp
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact hp
    · rcases mem_greedyStep.mp hp with rfl | hprev | ⟨hpt, _⟩
      · dsimp only at ht; omega
      · exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂) hprev
      · omega

/-- Every point of `seqPoints S` lies in `greedyPoints I S`. -/
public theorem seqPoints_subset_greedyPoints (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    seqPoints S ⊆ greedyPoints I S := by
  intro p hp
  rcases mem_seqPoints.mp hp with ⟨i, rfl⟩
  exact search_mem_greedyStateAux I S le_rfl i.isLt

/-- Every initial point of `I` lies in `greedyPoints I S`. -/
public theorem init_subset_greedyPoints (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    I ⊆ greedyPoints I S :=
  greedyStateAux_subset (Nat.zero_le m) le_rfl

/-- `greedyStateAux I S k hk` is arborally satisfied whenever `I` is arborally satisfied and lies
in `time ≤ 0`. -/
public theorem isArborallySatisfied_greedyStateAux {I : Finset (GridPoint α)}
    (hI : ∀ p ∈ I, p.time ≤ 0) (hsat : IsArborallySatisfied I) {m : ℕ} (S : Fin m → α)
    {k : ℕ} (hk : k ≤ m) :
    IsArborallySatisfied (greedyStateAux I S k hk) := by
  induction k with
  | zero => exact hsat
  | succ k ih =>
    apply isArborallySatisfied_greedyStep
    · intro p hp
      have := time_le_of_mem_greedyStateAux hI S (Nat.le_of_succ_le hk) hp
      omega
    · exact ih (Nat.le_of_succ_le hk)

/-- `Greedy` outputs an arborally satisfied set whenever the initial point set `I` is arborally
satisfied and lies in `time ≤ 0`. -/
public theorem isArborallySatisfied_greedyPoints {I : Finset (GridPoint α)}
    (hI : ∀ p ∈ I, p.time ≤ 0) (hsat : IsArborallySatisfied I) {m : ℕ} (S : Fin m → α) :
    IsArborallySatisfied (greedyPoints I S) :=
  isArborallySatisfied_greedyStateAux hI hsat S le_rfl

/-- Helper: cardinality of positive-time points in `greedyStateAux I S k hk`. -/
private theorem card_filter_pos_greedyStateAux {I : Finset (GridPoint α)}
    (hI : ∀ p ∈ I, p.time ≤ 0) {m : ℕ} (S : Fin m → α) {k : ℕ} (hk : k ≤ m) :
    ((greedyStateAux I S k hk).filter fun p => 0 < p.time).card =
      k + ∑ i : Fin m, if i.val < k then (greedyTouchedAt I S i).card else 0 := by
  induction k with
  | zero =>
    have hemp : (I.filter fun p => 0 < p.time) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have := hI p hp
      omega
    simp [greedyStateAux, hemp]
  | succ k ih =>
    let X := greedyStateAux I S k (Nat.le_of_succ_le hk)
    let T := greedyTouchKeys X (S ⟨k, hk⟩) ((k : ℤ) + 1)
    let rowPts : Finset (GridPoint α) := T.image fun x => ⟨x, (k : ℤ) + 1⟩
    have hX_le : ∀ p ∈ X, p.time ≤ (k : ℤ) :=
      fun p hp => time_le_of_mem_greedyStateAux hI S (Nat.le_of_succ_le hk) hp
    have hfilt :
        ((greedyStep X (S ⟨k, hk⟩) ((k : ℤ) + 1)).filter fun p => 0 < p.time) =
          insert ⟨S ⟨k, hk⟩, (k : ℤ) + 1⟩ ((X.filter fun p => 0 < p.time) ∪ rowPts) := by
      ext p
      simp only [Finset.mem_filter, mem_greedyStep, Finset.mem_insert, Finset.mem_union,
        rowPts, Finset.mem_image]
      constructor
      · rintro ⟨rfl | hpX | ⟨ht, hkey⟩, hpos⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hpX, hpos⟩)
        · refine Or.inr (Or.inr ⟨p.key, hkey, ?_⟩)
          cases p; simp only at ht; subst ht; rfl
      · rintro (rfl | ⟨hpX, hpos⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨Or.inl rfl, by dsimp only; omega⟩
        · exact ⟨Or.inr (Or.inl hpX), hpos⟩
        · exact ⟨Or.inr (Or.inr ⟨rfl, hx⟩), by dsimp only; omega⟩
    have hdisj : Disjoint (X.filter fun p => 0 < p.time) rowPts := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle := hX_le p (Finset.mem_filter.mp hp1).1
      rcases Finset.mem_image.mp hp2 with ⟨x, _, rfl⟩
      dsimp only at hle
      omega
    have hnotmem : ⟨S ⟨k, hk⟩, (k : ℤ) + 1⟩ ∉ (X.filter fun p => 0 < p.time) ∪ rowPts := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · have hle := hX_le _ (Finset.mem_filter.mp h1).1
        dsimp only at hle
        omega
      · rcases Finset.mem_image.mp h2 with ⟨x, hx, heq⟩
        have hxk : x = S ⟨k, hk⟩ := congrArg GridPoint.key heq
        rw [hxk] at hx
        exact self_notMem_greedyTouchKeys X (S ⟨k, hk⟩) ((k : ℤ) + 1) hx
    have hrow_card : rowPts.card = T.card :=
      Finset.card_image_of_injective T (fun x y h => congrArg GridPoint.key h)
    have hsum :
        (∑ i : Fin m, if i.val < k + 1 then (greedyTouchedAt I S i).card else 0) =
          (∑ i : Fin m, if i.val < k then (greedyTouchedAt I S i).card else 0) + T.card := by
      have hsplit : ∀ i : Fin m,
          (if i.val < k + 1 then (greedyTouchedAt I S i).card else 0) =
            (if i.val < k then (greedyTouchedAt I S i).card else 0) +
              (if i = ⟨k, hk⟩ then (greedyTouchedAt I S i).card else 0) := by
        intro i
        by_cases hlt : i.val < k
        · have hne : i ≠ ⟨k, hk⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp only at this; omega
          have hlt' : i.val < k + 1 := by omega
          simp [hlt, hne, hlt']
        · by_cases heq : i = ⟨k, hk⟩
          · subst heq
            simp
          · have hval : i.val ≠ k := fun h => heq (Fin.ext h)
            have hnot : ¬ i.val < k + 1 := by omega
            simp [hlt, heq, hnot]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    change ((greedyStep X (S ⟨k, hk⟩) ((k : ℤ) + 1)).filter fun p => 0 < p.time).card = _
    rw [hfilt, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
      hrow_card, ih (Nat.le_of_succ_le hk), hsum]
    omega

/-- When all initial points of `I` have `time ≤ 0`, `greedyCost I S` equals the exact number of
positive-time points in `greedyPoints I S` (`main.tex:838`). -/
public theorem greedyCost_eq_card_pos {I : Finset (GridPoint α)} (hI : ∀ p ∈ I, p.time ≤ 0)
    {m : ℕ} (S : Fin m → α) :
    greedyCost I S = ((greedyPoints I S).filter fun p => 0 < p.time).card := by
  rw [greedyPoints, card_filter_pos_greedyStateAux hI S le_rfl, greedyCost]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- The cost of `Greedy` on any sequence of length `m` is at least `m`. -/
public theorem le_greedyCost (I : Finset (GridPoint α)) {m : ℕ} (S : Fin m → α) :
    m ≤ greedyCost I S :=
  Nat.le_add_right m _

/-! ### Equivalence of flat initial tree (`t = -1`) and empty initial set (`main.tex:855`) -/

/-- No point of `flatInit keys` forms an arborally unsatisfied rectangle with `(s, t)` when
`s ∈ keys` and `0 < t`. -/
public theorem rectSatisfied_of_mem_flatInit {X : Finset (GridPoint α)} {keys : Finset α}
    (hflat : flatInit keys ⊆ X) {s : α} (hs : s ∈ keys) {t : ℤ} (ht : 0 < t)
    {z : GridPoint α} (hz : z ∈ flatInit keys) :
    RectSatisfied X ⟨s, t⟩ z := by
  obtain ⟨_, hzt⟩ := mem_flatInit.mp hz
  by_cases hkz : s = z.key
  · exact Or.inl hkz
  · refine Or.inr (Or.inr ⟨⟨s, -1⟩, hflat (mem_flatInit.mpr ⟨hs, rfl⟩), ?_, ?_, ?_⟩)
    · intro heq
      have : (-1 : ℤ) = t := congrArg GridPoint.time heq
      omega
    · intro heq
      exact hkz (congrArg GridPoint.key heq)
    · refine ⟨min_le_left _ _, le_max_left _ _, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega

/-- Helper: every point in `greedyStateAux emptyInit S k hk` has `time ≥ 1`. -/
private theorem one_le_time_of_mem_greedyStateAux_emptyInit {m : ℕ} (S : Fin m → α) {k : ℕ}
    (hk : k ≤ m) {p : GridPoint α} (hp : p ∈ greedyStateAux emptyInit S k hk) :
    1 ≤ p.time := by
  induction k with
  | zero => simp [greedyStateAux, emptyInit] at hp
  | succ k ih =>
    rcases mem_greedyStep.mp hp with rfl | hp' | ⟨ht, _⟩
    · dsimp only; omega
    · exact ih (Nat.le_of_succ_le hk) hp'
    · omega

/-- The positive-time points of `greedyStateAux` starting from `flatInit keys` match those
starting from `emptyInit` at every step `k` (`main.tex:855`, Figure 3(b)). -/
public theorem greedyStateAux_flatInit_eq (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) (k : ℕ) (hk : k ≤ m) :
    greedyStateAux (flatInit keys) S k hk =
      flatInit keys ∪ greedyStateAux emptyInit S k hk := by
  induction k with
  | zero => simp [greedyStateAux, emptyInit]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    let X₀ := greedyStateAux emptyInit S k (Nat.le_of_succ_le hk)
    let Xf := greedyStateAux (flatInit keys) S k (Nat.le_of_succ_le hk)
    have hX₀_pos : ∀ p ∈ X₀, 1 ≤ p.time :=
      fun p hp => one_le_time_of_mem_greedyStateAux_emptyInit S (Nat.le_of_succ_le hk) hp
    have htouch :
        greedyTouchKeys Xf (S ⟨k, hk⟩) ((k : ℤ) + 1) =
          greedyTouchKeys X₀ (S ⟨k, hk⟩) ((k : ℤ) + 1) := by
      ext x
      simp only [mem_greedyTouchKeys]
      constructor
      · rintro ⟨hne, z, hzXf, rfl, hlt, hunsat⟩
        have hzX₀ : z ∈ X₀ := by
          rw [show Xf = flatInit keys ∪ X₀ from hprev] at hzXf
          rcases Finset.mem_union.mp hzXf with hzF | hz0
          · exfalso
            apply hunsat
            exact rectSatisfied_of_mem_flatInit
              (by rw [show Xf = _ from hprev]; exact Finset.subset_union_left)
              (hS ⟨k, hk⟩) (by omega) hzF
          · exact hz0
        refine ⟨hne, z, hzX₀, rfl, hlt, fun hsat => hunsat (hsat.mono ?_)⟩
        rw [show Xf = flatInit keys ∪ X₀ from hprev]
        exact Finset.subset_union_right
      · rintro ⟨hne, z, hzX₀, rfl, hlt, hunsat⟩
        have hzXf : z ∈ Xf := by
          rw [show Xf = flatInit keys ∪ X₀ from hprev]
          exact Finset.mem_union_right _ hzX₀
        refine ⟨hne, z, hzXf, rfl, hlt, fun hsat => hunsat ?_⟩
        rcases hsat with h1 | h2 | ⟨r, hrXf, hrne1, hrne2, hrin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rw [show Xf = flatInit keys ∪ X₀ from hprev] at hrXf
          rcases Finset.mem_union.mp hrXf with hrF | hr0
          · have hrt : r.time = -1 := (mem_flatInit.mp hrF).2
            have hz1 : 1 ≤ z.time := hX₀_pos z hzX₀
            have hmin := hrin.2.2.1
            dsimp only at hmin
            omega
          · exact Or.inr (Or.inr ⟨r, hr0, hrne1, hrne2, hrin⟩)
    change greedyStep Xf (S ⟨k, hk⟩) ((k : ℤ) + 1) =
      flatInit keys ∪ greedyStep X₀ (S ⟨k, hk⟩) ((k : ℤ) + 1)
    ext p
    simp only [mem_greedyStep, Finset.mem_union, htouch]
    rw [show Xf = flatInit keys ∪ X₀ from hprev]
    simp only [Finset.mem_union]
    tauto

/-- At every step `i`, `Greedy` touches the exact same keys on `flatInit keys` and `emptyInit`. -/
public theorem greedyTouchedAt_flatInit_eq_emptyInit (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) (i : Fin m) :
    greedyTouchedAt (flatInit keys) S i = greedyTouchedAt emptyInit S i := by
  have h1 := greedyStateAux_flatInit_eq keys S hS (i.val + 1) i.isLt
  ext x
  have hmem : (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
      greedyStateAux (flatInit keys) S (i.val + 1) i.isLt ↔
      (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈ flatInit keys ∪
        greedyStateAux emptyInit S (i.val + 1) i.isLt := by rw [h1]
  have hnotF : (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∉ flatInit keys := by
    intro h
    have ht := (mem_flatInit.mp h).2
    dsimp only at ht
    omega
  have hnotPrev : ∀ I : Finset (GridPoint α), (∀ p ∈ I, p.time ≤ 0) →
      (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∉ greedyStateAux I S i.val (Nat.le_of_lt i.isLt) := by
    intro I hI h
    have ht := time_le_of_mem_greedyStateAux hI S (Nat.le_of_lt i.isLt) h
    dsimp only at ht
    omega
  have hF0 : ∀ p ∈ flatInit keys, p.time ≤ 0 := fun p hp => by
    have := (mem_flatInit.mp hp).2; omega
  have hE0 : ∀ p ∈ (emptyInit (α := α)), p.time ≤ 0 := fun p hp => by simp [emptyInit] at hp
  by_cases hxs : x = S i
  · subst hxs
    simp [greedyTouchedAt, self_notMem_greedyTouchKeys]
  · simp only [Finset.mem_union, hnotF, false_or] at hmem
    change (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
      greedyStep (greedyStateAux (flatInit keys) S i.val _) (S i) ((i.val : ℤ) + 1) ↔
      (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
      greedyStep (greedyStateAux emptyInit S i.val _) (S i) ((i.val : ℤ) + 1) at hmem
    simp only [mem_greedyStep, GridPoint.mk.injEq, hxs, false_and, false_or,
      hnotPrev _ hF0, hnotPrev _ hE0, true_and] at hmem
    exact hmem

/-- `Greedy` has identical cost on the horizontal-line flat initial tree `flatInit keys` and on
the empty initial point set `emptyInit` (`main.tex:855`, Figure 3(b)). -/
public theorem greedyCost_flatInit_eq_emptyInit (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) :
    greedyCost (flatInit keys) S = greedyCost emptyInit S := by
  simp only [greedyCost, greedyTouchedAt_flatInit_eq_emptyInit keys S hS]

end Geometry

section PermutationTrees

/-- The permutation initial tree associated to a permutation `π` of `Fin n`: the point set
`{(π i, -(i + 1)) | i : Fin n}` (`def:initialtree`, `main.tex:916–924`). -/
public def permInitialTree {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (GridPoint (Fin n)) :=
  mirrorSet (seqPoints π)

/-- Relation between `permInitialTree` and `mirrorSet (seqPoints π)`. -/
public theorem permInitialTree_eq_mirror {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permInitialTree π = mirrorSet (seqPoints (fun i => π i)) := by rfl

/-- A finite point set `I` is a permutation initial tree (`def:initialtree`, `main.tex:916–924`)
if it equals `permInitialTree π` for some permutation `π` of `Fin n`. -/
public def IsPermutationInitialTree {n : ℕ} (I : Finset (GridPoint (Fin n))) : Prop :=
  ∃ π : Equiv.Perm (Fin n), I = permInitialTree π

/-- Characterization of `IsPermutationInitialTree`. -/
public theorem isPermutationInitialTree_iff {n : ℕ} (I : Finset (GridPoint (Fin n))) :
    IsPermutationInitialTree I ↔ ∃ π : Equiv.Perm (Fin n), I = permInitialTree π := Iff.rfl

/-- Every `permInitialTree π` is a permutation initial tree. -/
public theorem isPermutationInitialTree_permInitialTree {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPermutationInitialTree (permInitialTree π) :=
  ⟨π, rfl⟩

/-- No two distinct points of a permutation initial tree share the same key or the same time
(`def:initialtree`, `main.tex:916–920`). -/
public theorem permInitialTree_distinct_coords {n : ℕ} (π : Equiv.Perm (Fin n))
    {p₁ p₂ : GridPoint (Fin n)} (h₁ : p₁ ∈ permInitialTree π) (h₂ : p₂ ∈ permInitialTree π)
    (hne : p₁ ≠ p₂) : p₁.key ≠ p₂.key ∧ p₁.time ≠ p₂.time := by
  rcases mem_seqPoints.mp (mem_mirrorSet.mp h₁) with ⟨i, hi⟩
  rcases mem_seqPoints.mp (mem_mirrorSet.mp h₂) with ⟨j, hj⟩
  have hp₁ : p₁ = ⟨π i, -((i.val : ℤ) + 1)⟩ :=
    GridPoint.ext (congrArg GridPoint.key hi).symm (by
      have h := congrArg GridPoint.time hi; dsimp only [mirrorPoint] at h; dsimp only; omega)
  have hp₂ : p₂ = ⟨π j, -((j.val : ℤ) + 1)⟩ :=
    GridPoint.ext (congrArg GridPoint.key hj).symm (by
      have h := congrArg GridPoint.time hj; dsimp only [mirrorPoint] at h; dsimp only; omega)
  have hij : i ≠ j := by
    intro h
    apply hne
    rw [hp₁, hp₂, h]
  rw [hp₁, hp₂]
  refine ⟨fun hk => hij (π.injective hk), fun ht => hij (Fin.ext (by dsimp only at ht; omega))⟩

/-- Every point in a permutation initial tree has time in `{-n, ..., -1}`. -/
public theorem time_bounds_of_mem_permInitialTree {n : ℕ} (π : Equiv.Perm (Fin n))
    {p : GridPoint (Fin n)} (hp : p ∈ permInitialTree π) :
    -(n : ℤ) ≤ p.time ∧ p.time ≤ -1 :=
  neg_time_of_mem_mirror_seqPoints hp

/-- For `2 ≤ n`, no permutation initial tree equals the flat initial tree `flatInit Finset.univ`
(`main.tex:961`). -/
public theorem permInitialTree_ne_flatInit {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    permInitialTree π ≠ flatInit Finset.univ := by
  intro heq
  let i₁ : Fin n := ⟨1, by omega⟩
  have hmem : (⟨π i₁, -2⟩ : GridPoint (Fin n)) ∈ permInitialTree π := by
    rw [permInitialTree, mem_mirrorSet, mem_seqPoints]
    exact ⟨i₁, by simp [mirrorPoint, i₁]⟩
  rw [heq, mem_flatInit] at hmem
  have ht := hmem.2
  dsimp only at ht
  omega

/-- For `1 ≤ n`, no permutation initial tree is empty. -/
public theorem permInitialTree_ne_emptyInit {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    permInitialTree π ≠ emptyInit := by
  intro heq
  have hcard : (permInitialTree π).card = n := by
    simp [permInitialTree]
  rw [heq, emptyInit, Finset.card_empty] at hcard
  omega

end PermutationTrees

section PatternsAndPreorder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A sequence `s : Fin m → α` contains a pattern `p : Fin l → β` (`main.tex:707`) if there exists
a strictly increasing index map `f : Fin l ↪o Fin m` whose values under `s` are order-isomorphic
to `p`. -/
public def ContainsPattern {m l : ℕ} (s : Fin m → α) (p : Fin l → β) : Prop :=
  ∃ f : Fin l ↪o Fin m, ∀ j k : Fin l, s (f j) < s (f k) ↔ p j < p k

/-- Characterization of `ContainsPattern`. -/
public theorem containsPattern_iff {m l : ℕ} (s : Fin m → α) (p : Fin l → β) :
    ContainsPattern s p ↔ ∃ f : Fin l ↪o Fin m, ∀ j k : Fin l, s (f j) < s (f k) ↔ p j < p k :=
  Iff.rfl

/-- A sequence `s` avoids a pattern `p` (`main.tex:707`) if it does not contain `p`. -/
public def AvoidsPattern {m l : ℕ} (s : Fin m → α) (p : Fin l → β) : Prop :=
  ¬ ContainsPattern s p

/-- Characterization of `AvoidsPattern`. -/
public theorem avoidsPattern_iff {m l : ℕ} (s : Fin m → α) (p : Fin l → β) :
    AvoidsPattern s p ↔ ¬ ContainsPattern s p := Iff.rfl

/-- The permutation pattern `(2, 3, 1)` encoded on `Fin 3` as `![1, 2, 0]` (`main.tex:712`). -/
@[expose]
public def pattern231 : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Value of `pattern231` at index `0`. -/
@[simp] public theorem pattern231_zero : pattern231 0 = 1 := rfl
/-- Value of `pattern231` at index `1`. -/
@[simp] public theorem pattern231_one : pattern231 1 = 2 := rfl
/-- Value of `pattern231` at index `2`. -/
@[simp] public theorem pattern231_two : pattern231 2 = 0 := rfl

/-- The permutation pattern `(1, 2)` encoded on `Fin 2` as `![0, 1]` (`main.tex:707`). -/
@[expose]
public def pattern12 : Fin 2 → Fin 2 := ![0, 1]

/-- Value of `pattern12` at index `0`. -/
@[simp] public theorem pattern12_zero : pattern12 0 = 0 := rfl
/-- Value of `pattern12` at index `1`. -/
@[simp] public theorem pattern12_one : pattern12 1 = 1 := rfl

/-- Preorder traversal (root, then left subtree, then right subtree) of a `BinaryTree`. -/
@[expose]
public def preorderList {γ : Type*} : BinaryTree γ → List γ
  | .nil => []
  | .node a l r => a :: (preorderList l ++ preorderList r)

/-- Preorder traversal of an empty tree is empty. -/
@[simp]
public theorem preorderList_nil {γ : Type*} : preorderList (.nil : BinaryTree γ) = [] := rfl

/-- Preorder traversal of a node visits the root, then left subtree, then right subtree. -/
@[simp]
public theorem preorderList_node {γ : Type*} (a : γ) (l r : BinaryTree γ) :
    preorderList (.node a l r) = a :: (preorderList l ++ preorderList r) := rfl

/-- A permutation `S : Equiv.Perm (Fin n)` is a preorder sequence (`main.tex:711–712`) if it is
the preorder traversal of an ordered binary search tree on `Fin n`. -/
public def IsPreorderSeq {n : ℕ} (S : Equiv.Perm (Fin n)) : Prop :=
  ∃ t : BinaryTree (Fin n), Ordered t ∧ elements t = Finset.univ ∧ preorderList t = List.ofFn S

/-- Characterization of `IsPreorderSeq`. -/
public theorem isPreorderSeq_iff {n : ℕ} (S : Equiv.Perm (Fin n)) :
    IsPreorderSeq S ↔
      ∃ t : BinaryTree (Fin n), Ordered t ∧ elements t = Finset.univ ∧
        preorderList t = List.ofFn S := Iff.rfl

/-- A permutation initial tree `I` is a preorder initial tree (`main.tex:1068–1071`) if it is the
permutation initial tree of a `(2, 3, 1)`-avoiding permutation. -/
public def IsPreorderInitialTree {n : ℕ} (I : Finset (GridPoint (Fin n))) : Prop :=
  ∃ π : Equiv.Perm (Fin n), I = permInitialTree π ∧ AvoidsPattern (fun i => π i) pattern231

/-- Characterization of `IsPreorderInitialTree`. -/
public theorem isPreorderInitialTree_iff_exists {n : ℕ} (I : Finset (GridPoint (Fin n))) :
    IsPreorderInitialTree I ↔
      ∃ π : Equiv.Perm (Fin n), I = permInitialTree π ∧
        AvoidsPattern (fun i => π i) pattern231 := Iff.rfl

end PatternsAndPreorder

end Papers.arxiv_2407_03666
