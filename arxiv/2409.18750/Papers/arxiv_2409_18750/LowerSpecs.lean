module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.AuxForest
public import Papers.arxiv_2409_18750.AVLQueries
public import CslibFrontier.DataStructure.StateTransition.Refinement
import Mathlib.Order.Prod.Lex.Basic

/-!
# Lower-Level Primitive Specifications and Concrete AVL Realizations

This module defines the reusable `Cslib.DataStructure.StateTransitionSpec` lower interfaces and
concrete implementations underlying Theorems 1–3, Corollary 1, and Appendix A of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`):

## Main definitions

* `logBound`: discrete logarithmic unit `Nat.log 2 (n + 1) + 1` (always `≥ 1`).
* `WeightedRootedForest`, `dwfSpec`, `dwfCharge`, `dwfSpace`: dynamic `{0, 1}`-weighted rooted
  forest (Top Tree) specification (`main.tex:254-256, 473-474`) with `O(log η)` charge and linear
  space `η`, plus `ofAuxForest` / `ofLatAuxForest` embeddings.
* `AVLDictFamilyState`, `avlDictSpec`, `avlDictCharge`, `avlDictSpace`, `avlDictImpl`: indexed
  ordered-dictionary family with `O(1)` BST cursor, realized by `Cslib.DataStructure.AVLTree`.
* `LatencyDictFamilyState`, `latDictSpec`, `latDictCharge`, `latDictSpace`, `latDictImpl`:
  dual augmented `AVLTree` dictionary family supporting `extNextHopLabel`, `domThreshold`, and
  `O(1)` BST cursor (`main.tex:541`).

## Main results

* `ofAuxForest_weightedLA`, `ofLatAuxForest_weightedLA`: exact correspondence between
  `WeightedRootedForest.weightedLA` and `AuxForest.weightedLA` / `LatencyForest.latWeightedLA`.
* `rootOf_ne_of_subforest_parent`: general subforest-link validity lemma showing that linking any
  node `x` to its target parent `y` in an acyclic target forest never creates a cycle.
* `avlDict_nodeVisitBound`: proven `Cslib.DataStructure.Bound` certifying `O(log |D_i|)` node
  visits for `avlDictImpl`.
* `latDict_nodeVisitBound`: proven `Cslib.DataStructure.Bound` certifying `O(log |λ(e_i)|)` node
  visits for `latDictImpl`.
* `productImpl`, `productBound`: product combinators for composing concrete implementations and
  resource bounds across `Cslib.DataStructure.product`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Logarithmic Cost Unit -/

/-- Positive discrete logarithmic bound `Nat.log 2 (n + 1) + 1` (`≥ 1`). -/
@[expose] def logBound (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

theorem logBound_eq (n : ℕ) : logBound n = Nat.log 2 (n + 1) + 1 := rfl

theorem one_le_logBound (n : ℕ) : 1 ≤ logBound n := by
  unfold logBound; omega

theorem logBound_mono {a b : ℕ} (h : a ≤ b) : logBound a ≤ logBound b :=
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right h 1)) 1

theorem logBound_add_one_le (n : ℕ) : logBound (n + 1) ≤ logBound n + 1 := by
  unfold logBound
  have h2 : n + 1 + 1 ≤ 2 * (n + 1) := by omega
  have hlog : Nat.log 2 (n + 1 + 1) ≤ Nat.log 2 (n + 1) + 1 := by
    calc Nat.log 2 (n + 1 + 1) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right h2
      _ = Nat.log 2 (n + 1) + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  omega

theorem logBound_two_mul_le (n : ℕ) : logBound (2 * n) ≤ logBound n + 1 := by
  unfold logBound
  have h2 : 2 * n + 1 ≤ 2 * (n + 1) := by omega
  have hlog : Nat.log 2 (2 * n + 1) ≤ Nat.log 2 (n + 1) + 1 := by
    calc Nat.log 2 (2 * n + 1) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right h2
      _ = Nat.log 2 (n + 1) + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  omega

theorem two_mul_log_add_one_le (n : ℕ) : 2 * Nat.log 2 (n + 1) + 1 ≤ 2 * logBound n := by
  unfold logBound; omega

/-! ### Dynamic Weighted Rooted Forest (`Top Tree`) Interface (`main.tex:254-256, 473-474`) -/

/-- A finite rooted forest with nonnegative integer parent-edge weights. -/
@[ext]
structure WeightedRootedForest (K : Type) [DecidableEq K] where
  /-- Underlying acyclic rooted forest. -/
  forest : RootedForest K
  /-- Weight on edge `(x, p(x))`; `0` when `x` is a root or inactive. -/
  weight : K → ℕ
  /-- Roots and inactive vertices carry weight `0`. -/
  weight_root : ∀ x, forest.parent x = none → weight x = 0

namespace WeightedRootedForest

variable {K : Type} [DecidableEq K]

/-- Empty weighted rooted forest. -/
def empty : WeightedRootedForest K where
  forest :=
    { verts := ∅
      parent := fun _ => none
      parent_of_notMem := fun _ _ => rfl
      parent_mem := fun h => by cases h
      acyclic := WellFounded.intro fun _ => Acc.intro _ fun _ h => by cases h }
  weight := fun _ => 0
  weight_root := fun _ _ => rfl

/-- Weighted level ancestor `LA(x, k)` on a `{0, 1}`-weighted forest: walks upward until `k`
positive-weight edges have been traversed (`main.tex:255`). -/
@[expose] def weightedLA (W : WeightedRootedForest K) (x : K) (k : ℕ) : Option K :=
  W.forest.acyclic.fix (C := fun _ => ℕ → Option K)
    (fun a ih j =>
      match j with
      | 0 => some a
      | j' + 1 =>
        match h : W.forest.parent a with
        | none => none
        | some b => ih b h (if W.weight a = 0 then j' + 1 else j'))
    x k

@[simp] theorem weightedLA_zero (W : WeightedRootedForest K) (x : K) :
    W.weightedLA x 0 = some x := by
  unfold weightedLA; rw [WellFounded.fix_eq]

theorem weightedLA_succ_of_none (W : WeightedRootedForest K) {x : K}
    (h : W.forest.parent x = none) (k : ℕ) : W.weightedLA x (k + 1) = none := by
  unfold weightedLA; rw [WellFounded.fix_eq]; dsimp only
  split
  · rfl
  · rename_i b hb; rw [h] at hb; cases hb

theorem weightedLA_succ_of_some (W : WeightedRootedForest K) {x y : K}
    (h : W.forest.parent x = some y) (k : ℕ) :
    W.weightedLA x (k + 1) = W.weightedLA y (if W.weight x = 0 then k + 1 else k) := by
  unfold weightedLA; rw [WellFounded.fix_eq]; dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i b' hb'
    have heq : b' = y := Option.some.inj (hb'.symm.trans h)
    subst heq; rfl

/-- Add singleton node `x` to `W`. -/
@[expose] def addSingleton (W : WeightedRootedForest K) (x : K) : WeightedRootedForest K where
  forest := W.forest.addSingleton x
  weight := W.weight
  weight_root y hy := W.weight_root y (by simpa using hy)

/-- Delete isolated singleton `x` from `W` (no-op if `x` still has children). -/
@[expose] def delSingleton (W : WeightedRootedForest K) (x : K) : WeightedRootedForest K :=
  if hleaf : ∀ y ∈ W.forest.verts, W.forest.parent y ≠ some x then
    { forest := W.forest.delSingleton x (fun y hy =>
        hleaf y (W.forest.mem_of_parent_some hy) hy)
      weight := fun y => if y = x then 0 else W.weight y
      weight_root := fun y hy => by
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ↓reduceIte]
          rw [W.forest.parent_delSingleton] at hy
          simp only [hyx, ↓reduceIte] at hy
          exact W.weight_root y hy }
  else W

/-- Cut the parent edge of `x` in `W`. -/
@[expose] def cut (W : WeightedRootedForest K) (x : K) : WeightedRootedForest K where
  forest := W.forest.cut x
  weight := fun y => if y = x then 0 else W.weight y
  weight_root y hy := by
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      rw [W.forest.parent_cut] at hy
      simp only [hyx, ↓reduceIte] at hy
      exact W.weight_root y hy

/-- Link root `u` to `v` with edge weight `w` (no-op if preconditions fail). -/
@[expose] noncomputable def link (W : WeightedRootedForest K) (u v : K) (w : ℕ) :
    WeightedRootedForest K :=
  if h : u ∈ W.forest.verts ∧ v ∈ W.forest.verts ∧
      W.forest.parent u = none ∧ W.forest.rootOf u ≠ W.forest.rootOf v then
    { forest := W.forest.link u v h.1 h.2.1 h.2.2.1 h.2.2.2
      weight := fun y => if y = u then w else W.weight y
      weight_root := fun y hy => by
        rw [W.forest.parent_link] at hy
        by_cases hyu : y = u
        · simp [hyu] at hy
        · simp only [hyu, ↓reduceIte] at hy ⊢
          exact W.weight_root y hy }
  else W

@[simp] theorem addSingleton_verts (W : WeightedRootedForest K) (x : K) :
    (W.addSingleton x).forest.verts = insert x W.forest.verts := by
  unfold addSingleton; simp

@[simp] theorem addSingleton_parent (W : WeightedRootedForest K) (x y : K) :
    (W.addSingleton x).forest.parent y = W.forest.parent y := by
  unfold addSingleton; simp

@[simp] theorem addSingleton_weight (W : WeightedRootedForest K) (x y : K) :
    (W.addSingleton x).weight y = W.weight y := by
  unfold addSingleton; rfl

theorem delSingleton_of_leaf (W : WeightedRootedForest K) {x : K}
    (hleaf : ∀ y, W.forest.parent y ≠ some x) :
    (W.delSingleton x).forest.verts = W.forest.verts.erase x ∧
    (∀ y, (W.delSingleton x).forest.parent y = if y = x then none else W.forest.parent y) ∧
    (∀ y, (W.delSingleton x).weight y = if y = x then 0 else W.weight y) := by
  have hl : ∀ y ∈ W.forest.verts, W.forest.parent y ≠ some x := fun y _ => hleaf y
  unfold delSingleton
  split_ifs
  exact ⟨W.forest.verts_delSingleton _ _, fun y => W.forest.parent_delSingleton _ _ y,
    fun _ => rfl⟩

@[simp] theorem cut_verts (W : WeightedRootedForest K) (x : K) :
    (W.cut x).forest.verts = W.forest.verts := by
  unfold cut; simp

@[simp] theorem cut_parent (W : WeightedRootedForest K) (x y : K) :
    (W.cut x).forest.parent y = if y = x then none else W.forest.parent y := by
  unfold cut; simp

@[simp] theorem cut_weight (W : WeightedRootedForest K) (x y : K) :
    (W.cut x).weight y = if y = x then 0 else W.weight y := by
  unfold cut; rfl

theorem link_of_valid (W : WeightedRootedForest K) {u v : K} {w : ℕ}
    (hu : u ∈ W.forest.verts) (hv : v ∈ W.forest.verts)
    (hroot : W.forest.parent u = none) (hdiff : W.forest.rootOf u ≠ W.forest.rootOf v) :
    (W.link u v w).forest.verts = W.forest.verts ∧
    (∀ y, (W.link u v w).forest.parent y = if y = u then some v else W.forest.parent y) ∧
    (∀ y, (W.link u v w).weight y = if y = u then w else W.weight y) := by
  unfold link
  have h : u ∈ W.forest.verts ∧ v ∈ W.forest.verts ∧
      W.forest.parent u = none ∧ W.forest.rootOf u ≠ W.forest.rootOf v :=
    ⟨hu, hv, hroot, hdiff⟩
  simp [h]

/-- **Subforest-link validity lemma**: if `G` is a subforest of an acyclic target `RootedForest T`
(every edge of `G` is an edge of `T`), `G.parent u = none`, and `T.parent u = some v`, then
`G.rootOf u ≠ G.rootOf v`, so linking `u → v` in `G` is guaranteed cycle-free! -/
theorem rootOf_ne_of_subforest_parent {G T : RootedForest K}
    (hsub : ∀ x p, G.parent x = some p → T.parent x = some p)
    {u v : K} (hroot : G.parent u = none) (hpT : T.parent u = some v) :
    G.rootOf u ≠ G.rootOf v := by
  rw [G.rootOf_of_parent_none hroot]
  intro heq
  have hancG : G.IsAncestor u v := heq ▸ G.isAncestor_rootOf v
  have hancT : ∀ x, G.IsAncestor u x → T.IsAncestor u x := by
    intro x hx
    induction x using G.acyclic.induction with
    | h y ih =>
      by_cases hyu : y = u
      · subst y; exact T.isAncestor_refl u
      · obtain ⟨p, hpy, hup⟩ := G.parent_some_of_isProperAncestor
          (G.isProperAncestor_iff.mpr ⟨hx, Ne.symm hyu⟩)
        exact T.isAncestor_trans (ih p hpy hup) (T.isAncestor_of_parent_some (hsub y p hpy))
  have h1 := T.depth_le_of_isAncestor (hancT v hancG)
  have h2 := T.depth_lt_of_parent_some hpT
  omega

/-- View `auxForest F` (Section 3) as a `WeightedRootedForest (AuxNode V)`. -/
@[expose] def ofAuxForest {V : Type} [LinearOrder V] (F : TemporalForest V) :
    WeightedRootedForest (AuxNode V) where
  forest := auxForest F
  weight a := match auxSigma F a with
    | none => 0
    | some b => auxEdgeWeight F a b
  weight_root a ha := by
    rw [auxForest_parent] at ha
    simp [ha]

theorem ofAuxForest_forest {V : Type} [LinearOrder V] (F : TemporalForest V) :
    (ofAuxForest F).forest = auxForest F := rfl

@[simp] theorem ofAuxForest_verts {V : Type} [LinearOrder V] (F : TemporalForest V) :
    (ofAuxForest F).forest.verts = auxNodes F := auxForest_verts F

@[simp] theorem ofAuxForest_parent {V : Type} [LinearOrder V] (F : TemporalForest V)
    (a : AuxNode V) : (ofAuxForest F).forest.parent a = auxSigma F a := auxForest_parent F a

@[simp] theorem ofAuxForest_weight {V : Type} [LinearOrder V] (F : TemporalForest V)
    (a : AuxNode V) :
    (ofAuxForest F).weight a = match auxSigma F a with
      | none => 0
      | some b => auxEdgeWeight F a b := rfl

theorem ofAuxForest_weightedLA {V : Type} [LinearOrder V] (F : TemporalForest V)
    (a : AuxNode V) (k : ℕ) :
    (ofAuxForest F).weightedLA a k = Papers.arxiv_2409_18750.weightedLA F a k := by
  induction a using (auxSigma_wf F).induction generalizing k with
  | h x ih =>
    cases k with
    | zero => simp [weightedLA_zero]
    | succ m =>
      cases hs : auxSigma F x with
      | none =>
        have hp : (ofAuxForest F).forest.parent x = none := by
          unfold ofAuxForest; simp [hs]
        rw [weightedLA_succ_of_none _ hp, Papers.arxiv_2409_18750.weightedLA_succ_of_none F hs]
      | some y =>
        have hp : (ofAuxForest F).forest.parent x = some y := by
          unfold ofAuxForest; simp [hs]
        rw [weightedLA_succ_of_some _ hp, Papers.arxiv_2409_18750.weightedLA_succ_of_some F hs]
        have hw : (ofAuxForest F).weight x = auxEdgeWeight F x y := by
          unfold ofAuxForest; simp [hs]
        rw [hw]
        exact ih y hs _

/-- View `latAuxForest F` (Section 4) as a `WeightedRootedForest (LatNode V)`. -/
@[expose] def ofLatAuxForest {V : Type} [LinearOrder V] (F : LatencyTemporalForest V) :
    WeightedRootedForest (LatNode V) where
  forest := latAuxForest F
  weight a := match latSigma F a with
    | none => 0
    | some b => latEdgeWeight F a b
  weight_root a ha := by
    rw [latAuxForest_parent] at ha
    simp [ha]

theorem ofLatAuxForest_forest {V : Type} [LinearOrder V] (F : LatencyTemporalForest V) :
    (ofLatAuxForest F).forest = latAuxForest F := rfl

@[simp] theorem ofLatAuxForest_verts {V : Type} [LinearOrder V] (F : LatencyTemporalForest V) :
    (ofLatAuxForest F).forest.verts = latAuxNodes F := latAuxForest_verts F

@[simp] theorem ofLatAuxForest_parent {V : Type} [LinearOrder V] (F : LatencyTemporalForest V)
    (a : LatNode V) : (ofLatAuxForest F).forest.parent a = latSigma F a := latAuxForest_parent F a

@[simp] theorem ofLatAuxForest_weight {V : Type} [LinearOrder V] (F : LatencyTemporalForest V)
    (a : LatNode V) :
    (ofLatAuxForest F).weight a = match latSigma F a with
      | none => 0
      | some b => latEdgeWeight F a b := rfl

theorem ofLatAuxForest_weightedLA {V : Type} [LinearOrder V] (F : LatencyTemporalForest V)
    (a : LatNode V) (k : ℕ) :
    (ofLatAuxForest F).weightedLA a k = latWeightedLA F a k := by
  induction a using (latSigma_wf F).induction generalizing k with
  | h x ih =>
    cases k with
    | zero => simp [weightedLA_zero]
    | succ m =>
      cases hs : latSigma F x with
      | none =>
        have hp : (ofLatAuxForest F).forest.parent x = none := by
          unfold ofLatAuxForest; simp [hs]
        rw [weightedLA_succ_of_none _ hp, latWeightedLA_succ_of_none F hs]
      | some y =>
        have hp : (ofLatAuxForest F).forest.parent x = some y := by
          unfold ofLatAuxForest; simp [hs]
        rw [weightedLA_succ_of_some _ hp, latWeightedLA_succ_of_some F hs]
        have hw : (ofLatAuxForest F).weight x = latEdgeWeight F x y := by
          unfold ofLatAuxForest; simp [hs]
        rw [hw]
        exact ih y hs _

end WeightedRootedForest

/-- Operations of the dynamic weighted rooted forest (Top Tree) lower interface. -/
inductive DynamicWeightedForestOp (K : Type) where
  | addSingleton (x : K)
  | delSingleton (x : K)
  | link (u v : K) (w : ℕ)
  | cut (u : K)
  | parent (x : K)
  | depth (x : K)
  | rootOf (x : K)
  | lca (u v : K)
  | weightedLA (x : K) (k : ℕ)
  | hasVert (x : K)
  | isLeaf (x : K)

/-- Result type for each `DynamicWeightedForestOp K`. -/
abbrev DynamicWeightedForestOp.Result {K : Type} : DynamicWeightedForestOp K → Type
  | .addSingleton _ => Unit
  | .delSingleton _ => Unit
  | .link _ _ _ => Unit
  | .cut _ => Unit
  | .parent _ => Option K
  | .depth _ => ℕ
  | .rootOf _ => K
  | .lca _ _ => Option K
  | .weightedLA _ _ => Option K
  | .hasVert _ => Bool
  | .isLeaf _ => Bool

/-- Pure transition function for `DynamicWeightedForestSpec K`. -/
@[expose] noncomputable def dwfStep {K : Type} [DecidableEq K] (W : WeightedRootedForest K) :
    (o : DynamicWeightedForestOp K) → WeightedRootedForest K × o.Result
  | .addSingleton x => (W.addSingleton x, ())
  | .delSingleton x => (W.delSingleton x, ())
  | .link u v w => (W.link u v w, ())
  | .cut u => (W.cut u, ())
  | .parent x => (W, W.forest.parent x)
  | .depth x => (W, W.forest.depth x)
  | .rootOf x => (W, W.forest.rootOf x)
  | .lca u v => (W, W.forest.lca u v)
  | .weightedLA x k => (W, W.weightedLA x k)
  | .hasVert x => (W, decide (x ∈ W.forest.verts))
  | .isLeaf x => (W, decide (∀ y ∈ W.forest.verts, W.forest.parent y ≠ some x))

/-- Admissibility precondition for `DynamicWeightedForestSpec K`. -/
@[expose] def dwfValid {K : Type} [DecidableEq K] (W : WeightedRootedForest K) :
    DynamicWeightedForestOp K → Prop
  | .addSingleton x => x ∉ W.forest.verts
  | .delSingleton x =>
    x ∈ W.forest.verts ∧ W.forest.parent x = none ∧ ∀ y, W.forest.parent y ≠ some x
  | .link u v _ =>
    u ∈ W.forest.verts ∧ v ∈ W.forest.verts ∧
      W.forest.parent u = none ∧ W.forest.rootOf u ≠ W.forest.rootOf v
  | .cut u => u ∈ W.forest.verts
  | _ => True

/-- `StateTransitionSpec` for a dynamic weighted rooted forest (Top Tree, `main.tex:254-256`). -/
noncomputable abbrev dwfSpec (K : Type) [DecidableEq K] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := WeightedRootedForest K)
    (Op := DynamicWeightedForestOp K) (Result := DynamicWeightedForestOp.Result) dwfStep dwfValid

/-- Canonical Top Tree worst-case operation charge `logBound η = Nat.log 2 (η + 1) + 1`
(`main.tex:256`). -/
@[expose] def dwfCharge {K : Type} [DecidableEq K]
    (W : WeightedRootedForest K) (_ : DynamicWeightedForestOp K) : ℕ :=
  logBound W.forest.verts.card

/-- Linear space measure `η = |V(W)|` of a Top Tree (`main.tex:256`). -/
@[expose] def dwfSpace {K : Type} [DecidableEq K] (W : WeightedRootedForest K) : ℕ :=
  W.forest.verts.card

@[simp] theorem dwfStep_addSingleton {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.addSingleton x) = (W.addSingleton x, ()) := rfl

@[simp] theorem dwfStep_delSingleton {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.delSingleton x) = (W.delSingleton x, ()) := rfl

@[simp] theorem dwfStep_link {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (u v : K) (w : ℕ) : dwfStep W (.link u v w) = (W.link u v w, ()) := rfl

@[simp] theorem dwfStep_cut {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (u : K) : dwfStep W (.cut u) = (W.cut u, ()) := rfl

@[simp] theorem dwfStep_parent {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.parent x) = (W, W.forest.parent x) := rfl

@[simp] theorem dwfStep_depth {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.depth x) = (W, W.forest.depth x) := rfl

@[simp] theorem dwfStep_rootOf {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.rootOf x) = (W, W.forest.rootOf x) := rfl

@[simp] theorem dwfStep_lca {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (u v : K) : dwfStep W (.lca u v) = (W, W.forest.lca u v) := rfl

@[simp] theorem dwfStep_weightedLA {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) (k : ℕ) : dwfStep W (.weightedLA x k) = (W, W.weightedLA x k) := rfl

@[simp] theorem dwfStep_hasVert {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) : dwfStep W (.hasVert x) = (W, decide (x ∈ W.forest.verts)) := rfl

@[simp] theorem dwfStep_isLeaf {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) :
    dwfStep W (.isLeaf x) = (W, decide (∀ y ∈ W.forest.verts, W.forest.parent y ≠ some x)) := rfl

theorem dwfValid_addSingleton {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.addSingleton x) ↔ x ∉ W.forest.verts := Iff.rfl

theorem dwfValid_delSingleton {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.delSingleton x) ↔
      x ∈ W.forest.verts ∧ W.forest.parent x = none ∧ ∀ y, W.forest.parent y ≠ some x := Iff.rfl

theorem dwfValid_link {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (u v : K) (w : ℕ) :
    dwfValid W (.link u v w) ↔
      u ∈ W.forest.verts ∧ v ∈ W.forest.verts ∧
        W.forest.parent u = none ∧ W.forest.rootOf u ≠ W.forest.rootOf v := Iff.rfl

theorem dwfValid_cut {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (u : K) :
    dwfValid W (.cut u) ↔ u ∈ W.forest.verts := Iff.rfl

@[simp] theorem dwfValid_parent {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.parent x) := trivial

@[simp] theorem dwfValid_depth {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.depth x) := trivial

@[simp] theorem dwfValid_rootOf {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.rootOf x) := trivial

@[simp] theorem dwfValid_lca {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (u v : K) :
    dwfValid W (.lca u v) := trivial

@[simp] theorem dwfValid_weightedLA {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (x : K) (k : ℕ) : dwfValid W (.weightedLA x k) := trivial

@[simp] theorem dwfValid_hasVert {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.hasVert x) := trivial

@[simp] theorem dwfValid_isLeaf {K : Type} [DecidableEq K] (W : WeightedRootedForest K) (x : K) :
    dwfValid W (.isLeaf x) := trivial

theorem dwfCharge_eq_logBound {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (o : DynamicWeightedForestOp K) : dwfCharge W o = logBound W.forest.verts.card := rfl

theorem dwfSpace_eq_card {K : Type} [DecidableEq K] (W : WeightedRootedForest K) :
    dwfSpace W = W.forest.verts.card := rfl

/-- Concrete semantic step function for `dwfSpec K` (recording `dwfCharge` per op). -/
noncomputable def dwfExecStep {K : Type} [DecidableEq K] (W : WeightedRootedForest K)
    (o : DynamicWeightedForestOp K) :
    StepResult (WeightedRootedForest K) ℕ ((dwfSpec K).Result o) :=
  let res := dwfStep W o
  ⟨res.1, res.2, dwfCharge W o⟩

/-- Functional semantic realization of `dwfSpec K` proving consistency and executability. -/
noncomputable def dwfSemanticImpl (K : Type) [DecidableEq K] :
    StateTransitionImpl (dwfSpec K) (Execution.ofStep (dwfExecStep (K := K))) :=
  StateTransitionImpl.ofStep (D := dwfSpec K) Eq dwfExecStep fun {_ _} o hr _ => by
    subst hr; exact ⟨rfl, rfl⟩

theorem dwfSemanticImpl_rep_iff (K : Type) [DecidableEq K] (s c : WeightedRootedForest K) :
    (dwfSemanticImpl K).rep s c ↔ s = c :=
  Iff.rfl

theorem dwfSemanticImpl_bound (K : Type) [DecidableEq K] :
    Bound (dwfSemanticImpl K) id (dwfCharge (K := K)) := by
  intro s c o a c' t hr _ he
  subst hr
  cases he
  exact le_rfl

/-! ### Concrete `AVLTree`-Backed Indexed Dictionary Family (`D_v`, `ℬ_v`, `ℋ_v`) -/

/-- State of an indexed family of height-balanced `AVLTree K` dictionaries plus an `O(1)` BST
cursor for interactive binary search (`main.tex:258, 357, 460, 543`). -/
@[ext]
structure AVLDictFamilyState (I K : Type) [DecidableEq I] [LinearOrder K] where
  /-- Active dictionary indices with potentially nonempty trees. -/
  keys : Finset I
  /-- Height-balanced AVL tree stored at each index `i`. -/
  trees : I → AVLTree K
  /-- Every stored tree satisfies `AVLTree.Valid`. -/
  valid : ∀ i, (trees i).Valid
  /-- Inactive indices store the empty AVL tree. -/
  empty_of_notMem : ∀ i, i ∉ keys → trees i = .nil
  /-- Active `O(1)` BST cursor for interactive descent. -/
  cursor : AVLTree K
  /-- Cursor validity invariant. -/
  cursorValid : cursor.Valid

namespace AVLDictFamilyState

variable {I K : Type} [DecidableEq I] [LinearOrder K]

/-- Empty dictionary family. -/
def empty : AVLDictFamilyState I K where
  keys := ∅
  trees := fun _ => .nil
  valid := fun _ => valid_nil
  empty_of_notMem := fun _ _ => rfl
  cursor := .nil
  cursorValid := valid_nil

/-- Mathematical `Finset K` stored at index `i`. -/
@[expose] def setAt (s : AVLDictFamilyState I K) (i : I) : Finset K :=
  (s.trees i).elements

theorem setAt_eq_elements (s : AVLDictFamilyState I K) (i : I) :
    s.setAt i = (s.trees i).elements := rfl

/-- Total number of AVL tree nodes stored across the family (linear space measure). -/
@[expose] def totalNodes (s : AVLDictFamilyState I K) : ℕ :=
  s.keys.sum (fun i => (s.trees i).numNodes)

theorem totalNodes_eq_sum_card (s : AVLDictFamilyState I K) :
    s.totalNodes = s.keys.sum (fun i => (s.setAt i).card) := by
  unfold totalNodes setAt
  refine Finset.sum_congr rfl fun i _ => (card_elements (s.valid i).ordered).symm

/-- Insert `x` into dictionary `i`. -/
@[expose] def insertKey (s : AVLDictFamilyState I K) (i : I) (x : K) : AVLDictFamilyState I K where
  keys := Insert.insert i s.keys
  trees j := if j = i then AVLTree.insert x (s.trees i) else s.trees j
  valid j := by
    by_cases h : j = i
    · simp only [h, ↓reduceIte]; exact valid_insert (s.valid i) x
    · simp only [h, ↓reduceIte]; exact s.valid j
  empty_of_notMem j hj := by
    have hji : j ≠ i := fun h => hj (by subst h; exact Finset.mem_insert_self j _)
    simp only [hji, ↓reduceIte]
    exact s.empty_of_notMem j (fun h => hj (Finset.mem_insert_of_mem h))
  cursor := s.cursor
  cursorValid := s.cursorValid

/-- Delete `x` from dictionary `i`. -/
@[expose] def deleteKey (s : AVLDictFamilyState I K) (i : I) (x : K) : AVLDictFamilyState I K where
  keys := s.keys
  trees j := if j = i then AVLTree.erase x (s.trees i) else s.trees j
  valid j := by
    by_cases h : j = i
    · simp only [h, ↓reduceIte]; exact valid_erase (s.valid i) x
    · simp only [h, ↓reduceIte]; exact s.valid j
  empty_of_notMem j hj := by
    by_cases h : j = i
    · subst h; simp only [↓reduceIte, s.empty_of_notMem j hj]; rfl
    · simp only [h, ↓reduceIte]; exact s.empty_of_notMem j hj
  cursor := s.cursor
  cursorValid := s.cursorValid

/-- Point the `O(1)` cursor at the root of dictionary `i`. -/
@[expose] def resetCursor (s : AVLDictFamilyState I K) (i : I) : AVLDictFamilyState I K where
  keys := s.keys
  trees := s.trees
  valid := s.valid
  empty_of_notMem := s.empty_of_notMem
  cursor := s.trees i
  cursorValid := s.valid i

/-- Move the `O(1)` cursor to its left (`false`) or right (`true`) child. -/
@[expose] def stepCursor (s : AVLDictFamilyState I K) (goRight : Bool) :
    AVLDictFamilyState I K where
  keys := s.keys
  trees := s.trees
  valid := s.valid
  empty_of_notMem := s.empty_of_notMem
  cursor := avlCursorStep goRight s.cursor
  cursorValid := avlCursorStep_valid goRight s.cursorValid

@[simp] theorem insertKey_setAt (s : AVLDictFamilyState I K) (i j : I) (x : K) :
    (s.insertKey i x).setAt j = if j = i then Insert.insert x (s.setAt i) else s.setAt j := by
  unfold insertKey setAt
  by_cases h : j = i <;> simp [h, elements_insert]

@[simp] theorem deleteKey_setAt (s : AVLDictFamilyState I K) (i j : I) (x : K) :
    (s.deleteKey i x).setAt j = if j = i then (s.setAt i).erase x else s.setAt j := by
  unfold deleteKey setAt
  by_cases h : j = i <;> simp [h, elements_erase (s.valid i).ordered]

@[simp] theorem resetCursor_setAt (s : AVLDictFamilyState I K) (i j : I) :
    (s.resetCursor i).setAt j = s.setAt j := by
  unfold resetCursor setAt; rfl

@[simp] theorem stepCursor_setAt (s : AVLDictFamilyState I K) (b : Bool) (j : I) :
    (s.stepCursor b).setAt j = s.setAt j := by
  unfold stepCursor setAt; rfl

@[simp] theorem resetCursor_cursor (s : AVLDictFamilyState I K) (i : I) :
    (s.resetCursor i).cursor = s.trees i := by
  unfold resetCursor; rfl

@[simp] theorem stepCursor_cursor (s : AVLDictFamilyState I K) (b : Bool) :
    (s.stepCursor b).cursor = avlCursorStep b s.cursor := by
  unfold stepCursor; rfl

end AVLDictFamilyState

/-- Operations on an `AVLTree`-backed indexed dictionary family. -/
inductive AVLDictFamilyOp (I K : Type) where
  | insert (i : I) (x : K)
  | delete (i : I) (x : K)
  | maxPrefix (i : I) (p : K → Bool)
  | minSuffix (i : I) (q : K → Bool)
  | height (i : I)
  | cursorReset (i : I)
  | cursorKey
  | cursorStep (goRight : Bool)

/-- Result type for each `AVLDictFamilyOp I K`. -/
abbrev AVLDictFamilyOp.Result {I K : Type} : AVLDictFamilyOp I K → Type
  | .insert _ _ => Unit
  | .delete _ _ => Unit
  | .maxPrefix _ _ => Option K
  | .minSuffix _ _ => Option K
  | .height _ => ℕ
  | .cursorReset _ => Unit
  | .cursorKey => Option K
  | .cursorStep _ => Unit

/-- Concrete step function recording exact internal AVL node visits (+1 base step). -/
@[expose] def avlDictExecStep {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (o : AVLDictFamilyOp I K) :
    StepResult (AVLDictFamilyState I K) ℕ (AVLDictFamilyOp.Result o) :=
  match o with
  | .insert i x => ⟨s.insertKey i x, (), searchVisits x (s.trees i) + 1⟩
  | .delete i x => ⟨s.deleteKey i x, (), eraseVisits x (s.trees i) + 1⟩
  | .maxPrefix i p => ⟨s, avlMaxPrefix p (s.trees i), avlMaxPrefixVisits p (s.trees i) + 1⟩
  | .minSuffix i q => ⟨s, avlMinSuffix q (s.trees i), avlMinSuffixVisits q (s.trees i) + 1⟩
  | .height i => ⟨s, (s.trees i).cachedHeight, 1⟩
  | .cursorReset i => ⟨s.resetCursor i, (), 1⟩
  | .cursorKey => ⟨s, avlCursorKey s.cursor, 1⟩
  | .cursorStep b => ⟨s.stepCursor b, (), 1⟩

/-- Pure transition function for `avlDictSpec I K`. -/
@[expose] def avlDictStep {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (o : AVLDictFamilyOp I K) :
    AVLDictFamilyState I K × AVLDictFamilyOp.Result o :=
  let r := avlDictExecStep s o
  (r.state, r.answer)

/-- `StateTransitionSpec` for the `AVLTree`-backed indexed dictionary family. -/
abbrev avlDictSpec (I K : Type) [DecidableEq I] [LinearOrder K] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := AVLDictFamilyState I K)
    (Op := AVLDictFamilyOp I K) (Result := AVLDictFamilyOp.Result) avlDictStep

/-- Logarithmic operation charge `≤ 2 * logBound |D_i|` (or `1` for `O(1)` cursor ops). -/
@[expose] def avlDictCharge {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) : AVLDictFamilyOp I K → ℕ
  | .insert i _ => 2 * logBound (s.setAt i).card
  | .delete i _ => 2 * logBound (s.setAt i).card
  | .maxPrefix i _ => 2 * logBound (s.setAt i).card
  | .minSuffix i _ => 2 * logBound (s.setAt i).card
  | .height _ => 1
  | .cursorReset _ => 1
  | .cursorKey => 1
  | .cursorStep _ => 1

@[simp] theorem avlDictStep_insert {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (x : K) :
    avlDictStep s (.insert i x) = (s.insertKey i x, ()) := rfl

@[simp] theorem avlDictStep_delete {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (x : K) :
    avlDictStep s (.delete i x) = (s.deleteKey i x, ()) := rfl

@[simp] theorem avlDictStep_maxPrefix {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (p : K → Bool) :
    avlDictStep s (.maxPrefix i p) = (s, avlMaxPrefix p (s.trees i)) := rfl

@[simp] theorem avlDictStep_minSuffix {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (q : K → Bool) :
    avlDictStep s (.minSuffix i q) = (s, avlMinSuffix q (s.trees i)) := rfl

@[simp] theorem avlDictStep_height {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) :
    avlDictStep s (.height i) = (s, (s.trees i).cachedHeight) := rfl

@[simp] theorem avlDictStep_cursorReset {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) :
    avlDictStep s (.cursorReset i) = (s.resetCursor i, ()) := rfl

@[simp] theorem avlDictStep_cursorKey {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) :
    avlDictStep s .cursorKey = (s, avlCursorKey s.cursor) := rfl

@[simp] theorem avlDictStep_cursorStep {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (b : Bool) :
    avlDictStep s (.cursorStep b) = (s.stepCursor b, ()) := rfl

@[simp] theorem avlDictCharge_insert {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (x : K) :
    avlDictCharge s (.insert i x) = 2 * logBound (s.setAt i).card := rfl

@[simp] theorem avlDictCharge_delete {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (x : K) :
    avlDictCharge s (.delete i x) = 2 * logBound (s.setAt i).card := rfl

@[simp] theorem avlDictCharge_maxPrefix {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (p : K → Bool) :
    avlDictCharge s (.maxPrefix i p) = 2 * logBound (s.setAt i).card := rfl

@[simp] theorem avlDictCharge_minSuffix {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) (q : K → Bool) :
    avlDictCharge s (.minSuffix i q) = 2 * logBound (s.setAt i).card := rfl

@[simp] theorem avlDictCharge_height {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) : avlDictCharge s (.height i) = 1 := rfl

@[simp] theorem avlDictCharge_cursorReset {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (i : I) : avlDictCharge s (.cursorReset i) = 1 := rfl

@[simp] theorem avlDictCharge_cursorKey {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) : avlDictCharge s .cursorKey = 1 := rfl

@[simp] theorem avlDictCharge_cursorStep {I K : Type} [DecidableEq I] [LinearOrder K]
    (s : AVLDictFamilyState I K) (b : Bool) : avlDictCharge s (.cursorStep b) = 1 := rfl

/-- Concrete `AVLTree` realization of `avlDictSpec I K`. -/
def avlDictImpl (I K : Type) [DecidableEq I] [LinearOrder K] :
    StateTransitionImpl (avlDictSpec I K) (Execution.ofStep (avlDictExecStep (I := I) (K := K))) :=
  StateTransitionImpl.ofStep (D := avlDictSpec I K) Eq avlDictExecStep fun {_ _} o hr _ => by
    subst hr; exact ⟨rfl, rfl⟩

theorem avlDictImpl_rep_iff (I K : Type) [DecidableEq I] [LinearOrder K]
    (s c : AVLDictFamilyState I K) :
    (avlDictImpl I K).rep s c ↔ s = c :=
  Iff.rfl

/-- Proven logarithmic node-visit `Cslib.DataStructure.Bound` for `avlDictImpl`. -/
theorem avlDict_nodeVisitBound (I K : Type) [DecidableEq I] [LinearOrder K] :
    Bound (avlDictImpl I K) id (avlDictCharge (I := I) (K := K)) := by
  intro s c o a c' t hr _ he
  subst hr
  have hlog : ∀ i, (s.trees i).cachedHeight + 1 ≤ 2 * logBound (s.setAt i).card := by
    intro i
    have h1 := (s.valid i).cachedHeight_le_two_mul_log
    have h2 := two_mul_log_add_one_le (s.setAt i).card
    unfold AVLDictFamilyState.setAt at h2 ⊢
    omega
  cases o with
  | insert i x =>
    cases he
    have hv := searchVisits_le_cachedHeight (s.valid i).heightConsistent x
    have hl := hlog i
    change searchVisits x (s.trees i) + 1 ≤ 2 * logBound (s.setAt i).card
    omega
  | delete i x =>
    cases he
    have hv := eraseVisits_le_cachedHeight (s.valid i).heightConsistent x
    have hl := hlog i
    change eraseVisits x (s.trees i) + 1 ≤ 2 * logBound (s.setAt i).card
    omega
  | maxPrefix i p =>
    cases he
    have hv := avlMaxPrefixVisits_le_cachedHeight p (s.valid i).heightConsistent
    have hl := hlog i
    change avlMaxPrefixVisits p (s.trees i) + 1 ≤ 2 * logBound (s.setAt i).card
    omega
  | minSuffix i q =>
    cases he
    have hv := avlMinSuffixVisits_le_cachedHeight q (s.valid i).heightConsistent
    have hl := hlog i
    change avlMinSuffixVisits q (s.trees i) + 1 ≤ 2 * logBound (s.setAt i).card
    omega
  | height _ => cases he; exact le_rfl
  | cursorReset _ => cases he; exact le_rfl
  | cursorKey => cases he; exact le_rfl
  | cursorStep _ => cases he; exact le_rfl

/-! ### Concrete Dual Augmented `AVLTree` Dictionary Family for Latencies (`main.tex:541`) -/

/-- State of the dual augmented `AVLTree` family for latency edge labels `λ(e_i) ⊆ ℤ × ℤ`:
`depTrees i` stores `toLex (ℓ, α)` and `arrTrees i` stores `toLex (α, ℓ)` in sync. -/
@[ext]
structure LatencyDictFamilyState (I : Type) [DecidableEq I] where
  /-- Active edge indices. -/
  keys : Finset I
  /-- Departure-ordered AVL tree storing `toLex (ℓ, α)` for `(ℓ, α) ∈ λ(e_i)`. -/
  depTrees : I → AVLTree (ℤ ×ₗ ℤ)
  /-- Arrival-ordered AVL tree storing `toLex (α, ℓ)` for `(ℓ, α) ∈ λ(e_i)`. -/
  arrTrees : I → AVLTree (ℤ ×ₗ ℤ)
  /-- Validity of departure-ordered trees. -/
  depValid : ∀ i, (depTrees i).Valid
  /-- Validity of arrival-ordered trees. -/
  arrValid : ∀ i, (arrTrees i).Valid
  /-- Synchronization: both trees store the exact same set of `(ℓ, α)` pairs. -/
  synced : ∀ i, (depTrees i).elements.image ofLex =
      (arrTrees i).elements.image (fun x => ((ofLex x).2, (ofLex x).1))
  /-- Inactive indices store empty trees. -/
  empty_of_notMem : ∀ i, i ∉ keys → depTrees i = .nil ∧ arrTrees i = .nil
  /-- `O(1)` BST cursor over `depTrees` for upward `LD` binary search. -/
  cursor : AVLTree (ℤ ×ₗ ℤ)
  /-- Cursor validity invariant. -/
  cursorValid : cursor.Valid

namespace LatencyDictFamilyState

variable {I : Type} [DecidableEq I]

/-- Empty latency dictionary family. -/
def empty : LatencyDictFamilyState I where
  keys := ∅
  depTrees := fun _ => .nil
  arrTrees := fun _ => .nil
  depValid := fun _ => valid_nil
  arrValid := fun _ => valid_nil
  synced := fun _ => by simp
  empty_of_notMem := fun _ _ => ⟨rfl, rfl⟩
  cursor := .nil
  cursorValid := valid_nil

/-- Mathematical `Finset (ℤ × ℤ)` stored at edge index `i`. -/
@[expose] def setAt (s : LatencyDictFamilyState I) (i : I) : Finset (ℤ × ℤ) :=
  (s.depTrees i).elements.image ofLex

theorem setAt_eq_image (s : LatencyDictFamilyState I) (i : I) :
    s.setAt i = (s.depTrees i).elements.image ofLex := rfl

theorem dep_card_eq_setAt_card (s : LatencyDictFamilyState I) (i : I) :
    (s.depTrees i).elements.card = (s.setAt i).card := by
  unfold setAt
  exact (Finset.card_image_of_injective _ (fun _ _ h => ofLex.injective h)).symm

theorem arr_card_eq_setAt_card (s : LatencyDictFamilyState I) (i : I) :
    (s.arrTrees i).elements.card = (s.setAt i).card := by
  unfold setAt
  rw [s.synced i]
  refine (Finset.card_image_of_injective _ ?_).symm
  intro a b h
  have h1 : (ofLex a).1 = (ofLex b).1 := (Prod.mk.inj h).2
  have h2 : (ofLex a).2 = (ofLex b).2 := (Prod.mk.inj h).1
  exact ofLex.injective (Prod.ext h1 h2)

/-- Total AVL tree nodes stored across both trees per edge (`= 2 * M`, linear space). -/
@[expose] def totalNodes (s : LatencyDictFamilyState I) : ℕ :=
  s.keys.sum (fun i => (s.depTrees i).numNodes + (s.arrTrees i).numNodes)

theorem totalNodes_eq_two_mul_sum_card (s : LatencyDictFamilyState I) :
    s.totalNodes = 2 * s.keys.sum (fun i => (s.setAt i).card) := by
  unfold totalNodes
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (s.depTrees i).numNodes = (s.setAt i).card := by
    rw [← card_elements (s.depValid i).ordered, dep_card_eq_setAt_card]
  have h2 : (s.arrTrees i).numNodes = (s.setAt i).card := by
    rw [← card_elements (s.arrValid i).ordered, arr_card_eq_setAt_card]
  omega

/-- Insert `(ℓ, α)` into edge dictionary `i`. -/
@[expose] def insertPair (s : LatencyDictFamilyState I) (i : I) (ℓ α : ℤ) :
    LatencyDictFamilyState I where
  keys := Insert.insert i s.keys
  depTrees j := if j = i then AVLTree.insert (toLex (ℓ, α)) (s.depTrees i) else s.depTrees j
  arrTrees j := if j = i then AVLTree.insert (toLex (α, ℓ)) (s.arrTrees i) else s.arrTrees j
  depValid j := by
    by_cases h : j = i <;> simp only [h, ↓reduceIte]
    · exact valid_insert (s.depValid i) _
    · exact s.depValid j
  arrValid j := by
    by_cases h : j = i <;> simp only [h, ↓reduceIte]
    · exact valid_insert (s.arrValid i) _
    · exact s.arrValid j
  synced j := by
    by_cases h : j = i
    · subst h; simp only [↓reduceIte, elements_insert, Finset.image_insert, ofLex_toLex, s.synced j]
    · simp only [h, ↓reduceIte]; exact s.synced j
  empty_of_notMem j hj := by
    have hji : j ≠ i := fun h => hj (by subst h; exact Finset.mem_insert_self j _)
    simp only [hji, ↓reduceIte]
    exact s.empty_of_notMem j (fun h => hj (Finset.mem_insert_of_mem h))
  cursor := s.cursor
  cursorValid := s.cursorValid

/-- Delete `(ℓ, α)` from edge dictionary `i`. -/
@[expose] def deletePair (s : LatencyDictFamilyState I) (i : I) (ℓ α : ℤ) :
    LatencyDictFamilyState I where
  keys := s.keys
  depTrees j := if j = i then AVLTree.erase (toLex (ℓ, α)) (s.depTrees i) else s.depTrees j
  arrTrees j := if j = i then AVLTree.erase (toLex (α, ℓ)) (s.arrTrees i) else s.arrTrees j
  depValid j := by
    by_cases h : j = i <;> simp only [h, ↓reduceIte]
    · exact valid_erase (s.depValid i) _
    · exact s.depValid j
  arrValid j := by
    by_cases h : j = i <;> simp only [h, ↓reduceIte]
    · exact valid_erase (s.arrValid i) _
    · exact s.arrValid j
  synced j := by
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte, elements_erase (s.depValid j).ordered,
        elements_erase (s.arrValid j).ordered]
      have hinj1 : Function.Injective (ofLex : ℤ ×ₗ ℤ → ℤ × ℤ) := fun _ _ h => ofLex.injective h
      have hinj2 : Function.Injective (fun x : ℤ ×ₗ ℤ => ((ofLex x).2, (ofLex x).1)) := by
        intro a b hab
        exact ofLex.injective (Prod.ext (Prod.mk.inj hab).2 (Prod.mk.inj hab).1)
      rw [Finset.image_erase hinj1, Finset.image_erase hinj2, ofLex_toLex, ofLex_toLex, s.synced j]
    · simp only [h, ↓reduceIte]; exact s.synced j
  empty_of_notMem j hj := by
    by_cases h : j = i
    · subst h
      obtain ⟨h1, h2⟩ := s.empty_of_notMem j hj
      simp only [↓reduceIte, h1, h2]; exact ⟨rfl, rfl⟩
    · simp only [h, ↓reduceIte]; exact s.empty_of_notMem j hj
  cursor := s.cursor
  cursorValid := s.cursorValid

/-- Reset the `O(1)` BST cursor to `depTrees i`. -/
@[expose] def resetCursor (s : LatencyDictFamilyState I) (i : I) : LatencyDictFamilyState I where
  keys := s.keys
  depTrees := s.depTrees
  arrTrees := s.arrTrees
  depValid := s.depValid
  arrValid := s.arrValid
  synced := s.synced
  empty_of_notMem := s.empty_of_notMem
  cursor := s.depTrees i
  cursorValid := s.depValid i

/-- Step the `O(1)` BST cursor left (`false`) or right (`true`). -/
@[expose] def stepCursor (s : LatencyDictFamilyState I) (goRight : Bool) :
    LatencyDictFamilyState I where
  keys := s.keys
  depTrees := s.depTrees
  arrTrees := s.arrTrees
  depValid := s.depValid
  arrValid := s.arrValid
  synced := s.synced
  empty_of_notMem := s.empty_of_notMem
  cursor := avlCursorStep goRight s.cursor
  cursorValid := avlCursorStep_valid goRight s.cursorValid

@[simp] theorem insertPair_setAt (s : LatencyDictFamilyState I) (i j : I) (ℓ α : ℤ) :
    (s.insertPair i ℓ α).setAt j =
      if j = i then Insert.insert (ℓ, α) (s.setAt i) else s.setAt j := by
  unfold insertPair setAt
  by_cases h : j = i <;> simp [h, elements_insert]

@[simp] theorem deletePair_setAt (s : LatencyDictFamilyState I) (i j : I) (ℓ α : ℤ) :
    (s.deletePair i ℓ α).setAt j = if j = i then (s.setAt i).erase (ℓ, α) else s.setAt j := by
  unfold deletePair setAt
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, elements_erase (s.depValid j).ordered]
    have hinj : Function.Injective (ofLex : ℤ ×ₗ ℤ → ℤ × ℤ) := fun _ _ e => ofLex.injective e
    rw [Finset.image_erase hinj, ofLex_toLex]
  · simp [h]

@[simp] theorem stepCursor_depTrees (s : LatencyDictFamilyState I) (b : Bool) :
    (s.stepCursor b).depTrees = s.depTrees := rfl

@[simp] theorem stepCursor_arrTrees (s : LatencyDictFamilyState I) (b : Bool) :
    (s.stepCursor b).arrTrees = s.arrTrees := rfl

@[simp] theorem stepCursor_cursor (s : LatencyDictFamilyState I) (b : Bool) :
    (s.stepCursor b).cursor = avlCursorStep b s.cursor := rfl

@[simp] theorem stepCursor_setAt (s : LatencyDictFamilyState I) (b : Bool) (i : I) :
    (s.stepCursor b).setAt i = s.setAt i := rfl

end LatencyDictFamilyState

/-- Operations on the dual augmented `AVLTree` latency dictionary family. -/
inductive LatencyDictFamilyOp (I : Type) where
  | insert (i : I) (ℓ α : ℤ)
  | delete (i : I) (ℓ α : ℤ)
  | nextHopQuery (i : I) (t : ExtInt)
  | domThresholdQuery (i : I) (ℓ α : ℤ)
  | height (i : I)
  | cursorReset (i : I)
  | cursorKey
  | cursorStep (goRight : Bool)

/-- Result type for each `LatencyDictFamilyOp I`. -/
abbrev LatencyDictFamilyOp.Result {I : Type} : LatencyDictFamilyOp I → Type
  | .insert _ _ _ => Unit
  | .delete _ _ _ => Unit
  | .nextHopQuery _ _ => Option (ℤ × ℤ)
  | .domThresholdQuery _ _ _ => WithBot ℤ
  | .height _ => ℕ
  | .cursorReset _ => Unit
  | .cursorKey => Option (ℤ × ℤ)
  | .cursorStep _ => Unit

/-- Concrete step function for `latDictSpec I` recording exact internal AVL node visits. -/
@[expose] def latDictExecStep {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (o : LatencyDictFamilyOp I) :
    StepResult (LatencyDictFamilyState I) ℕ (LatencyDictFamilyOp.Result o) :=
  match o with
  | .insert i ℓ α =>
    ⟨s.insertPair i ℓ α, (),
      searchVisits (toLex (ℓ, α)) (s.depTrees i) + searchVisits (toLex (α, ℓ)) (s.arrTrees i) + 1⟩
  | .delete i ℓ α =>
    ⟨s.deletePair i ℓ α, (),
      eraseVisits (toLex (ℓ, α)) (s.depTrees i) + eraseVisits (toLex (α, ℓ)) (s.arrTrees i) + 1⟩
  | .nextHopQuery i t =>
    ⟨s, avlSuffixBest t (s.depTrees i), avlSuffixBestVisits t (s.depTrees i) + 1⟩
  | .domThresholdQuery i ℓ α =>
    ⟨s, avlDomThreshold ℓ α (s.arrTrees i), avlDomThresholdVisits ℓ α (s.arrTrees i) + 1⟩
  | .height i => ⟨s, (s.depTrees i).cachedHeight, 1⟩
  | .cursorReset i => ⟨s.resetCursor i, (), 1⟩
  | .cursorKey => ⟨s, (avlCursorKey s.cursor).map ofLex, 1⟩
  | .cursorStep b => ⟨s.stepCursor b, (), 1⟩

/-- Pure transition function for `latDictSpec I`. -/
@[expose] def latDictStep {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (o : LatencyDictFamilyOp I) :
    LatencyDictFamilyState I × LatencyDictFamilyOp.Result o :=
  let r := latDictExecStep s o
  (r.state, r.answer)

/-- `StateTransitionSpec` for the dual augmented `AVLTree` latency dictionary family. -/
abbrev latDictSpec (I : Type) [DecidableEq I] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := LatencyDictFamilyState I)
    (Op := LatencyDictFamilyOp I) (Result := LatencyDictFamilyOp.Result) latDictStep

/-- Logarithmic operation charge `≤ 4 * logBound |λ(e_i)|` (or `1` for cursor ops). -/
@[expose] def latDictCharge {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) : LatencyDictFamilyOp I → ℕ
  | .insert i _ _ => 4 * logBound (s.setAt i).card
  | .delete i _ _ => 4 * logBound (s.setAt i).card
  | .nextHopQuery i _ => 2 * logBound (s.setAt i).card
  | .domThresholdQuery i _ _ => 4 * logBound (s.setAt i).card
  | .height _ => 1
  | .cursorReset _ => 1
  | .cursorKey => 1
  | .cursorStep _ => 1

@[simp] theorem latDictStep_insert {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) (ℓ α : ℤ) : latDictStep s (.insert i ℓ α) = (s.insertPair i ℓ α, ()) := rfl

@[simp] theorem latDictStep_delete {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) (ℓ α : ℤ) : latDictStep s (.delete i ℓ α) = (s.deletePair i ℓ α, ()) := rfl

@[simp] theorem latDictStep_nextHopQuery {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) (t : ExtInt) :
    latDictStep s (.nextHopQuery i t) = (s, avlSuffixBest t (s.depTrees i)) := rfl

@[simp] theorem latDictStep_domThresholdQuery {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (i : I) (ℓ α : ℤ) :
    latDictStep s (.domThresholdQuery i ℓ α) = (s, avlDomThreshold ℓ α (s.arrTrees i)) := rfl

@[simp] theorem latDictStep_height {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) : latDictStep s (.height i) = (s, (s.depTrees i).cachedHeight) := rfl

@[simp] theorem latDictStep_cursorReset {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) : latDictStep s (.cursorReset i) = (s.resetCursor i, ()) := rfl

@[simp] theorem latDictStep_cursorKey {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I) :
    latDictStep s .cursorKey = (s, (avlCursorKey s.cursor).map ofLex) := rfl

@[simp] theorem latDictStep_cursorStep {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (b : Bool) : latDictStep s (.cursorStep b) = (s.stepCursor b, ()) := rfl

@[simp] theorem latDictCharge_insert {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) (ℓ α : ℤ) : latDictCharge s (.insert i ℓ α) = 4 * logBound (s.setAt i).card := rfl

@[simp] theorem latDictCharge_delete {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) (ℓ α : ℤ) : latDictCharge s (.delete i ℓ α) = 4 * logBound (s.setAt i).card := rfl

@[simp] theorem latDictCharge_nextHopQuery {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (i : I) (t : ExtInt) :
    latDictCharge s (.nextHopQuery i t) = 2 * logBound (s.setAt i).card := rfl

@[simp] theorem latDictCharge_domThresholdQuery {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (i : I) (ℓ α : ℤ) :
    latDictCharge s (.domThresholdQuery i ℓ α) = 4 * logBound (s.setAt i).card := rfl

@[simp] theorem latDictCharge_height {I : Type} [DecidableEq I] (s : LatencyDictFamilyState I)
    (i : I) : latDictCharge s (.height i) = 1 := rfl

@[simp] theorem latDictCharge_cursorReset {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (i : I) : latDictCharge s (.cursorReset i) = 1 := rfl

@[simp] theorem latDictCharge_cursorKey {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) : latDictCharge s .cursorKey = 1 := rfl

@[simp] theorem latDictCharge_cursorStep {I : Type} [DecidableEq I]
    (s : LatencyDictFamilyState I) (b : Bool) : latDictCharge s (.cursorStep b) = 1 := rfl

/-- Concrete dual-AVL realization of `latDictSpec I`. -/
def latDictImpl (I : Type) [DecidableEq I] :
    StateTransitionImpl (latDictSpec I) (Execution.ofStep (latDictExecStep (I := I))) :=
  StateTransitionImpl.ofStep (D := latDictSpec I) Eq latDictExecStep fun {_ _} o hr _ => by
    subst hr; exact ⟨rfl, rfl⟩

theorem latDictImpl_rep_iff (I : Type) [DecidableEq I] (s c : LatencyDictFamilyState I) :
    (latDictImpl I).rep s c ↔ s = c :=
  Iff.rfl

/-- Proven logarithmic node-visit `Cslib.DataStructure.Bound` for `latDictImpl`. -/
theorem latDict_nodeVisitBound (I : Type) [DecidableEq I] :
    Bound (latDictImpl I) id (latDictCharge (I := I)) := by
  intro s c o a c' t hr _ he
  subst hr
  have hdep : ∀ i, (s.depTrees i).cachedHeight ≤ 2 * Nat.log 2 ((s.setAt i).card + 1) := by
    intro i
    have h := (s.depValid i).cachedHeight_le_two_mul_log
    rwa [s.dep_card_eq_setAt_card i] at h
  have harr : ∀ i, (s.arrTrees i).cachedHeight ≤ 2 * Nat.log 2 ((s.setAt i).card + 1) := by
    intro i
    have h := (s.arrValid i).cachedHeight_le_two_mul_log
    rwa [s.arr_card_eq_setAt_card i] at h
  cases o with
  | insert i ℓ α =>
    cases he
    have h1 := searchVisits_le_cachedHeight (s.depValid i).heightConsistent (toLex (ℓ, α))
    have h2 := searchVisits_le_cachedHeight (s.arrValid i).heightConsistent (toLex (α, ℓ))
    have hd := hdep i; have ha := harr i
    change searchVisits _ _ + searchVisits _ _ + 1 ≤ 4 * logBound (s.setAt i).card
    unfold logBound; omega
  | delete i ℓ α =>
    cases he
    have h1 := eraseVisits_le_cachedHeight (s.depValid i).heightConsistent (toLex (ℓ, α))
    have h2 := eraseVisits_le_cachedHeight (s.arrValid i).heightConsistent (toLex (α, ℓ))
    have hd := hdep i; have ha := harr i
    change eraseVisits _ _ + eraseVisits _ _ + 1 ≤ 4 * logBound (s.setAt i).card
    unfold logBound; omega
  | nextHopQuery i t₀ =>
    cases he
    have h1 := avlSuffixBestVisits_le_cachedHeight t₀ (s.depValid i).heightConsistent
    have hd := hdep i
    change avlSuffixBestVisits t₀ (s.depTrees i) + 1 ≤ 2 * logBound (s.setAt i).card
    unfold logBound; omega
  | domThresholdQuery i ℓ α =>
    cases he
    have h1 := avlDomThresholdVisits_le_two_mul_cachedHeight ℓ α (s.arrValid i).heightConsistent
    have ha := harr i
    change avlDomThresholdVisits ℓ α (s.arrTrees i) + 1 ≤ 4 * logBound (s.setAt i).card
    unfold logBound; omega
  | height _ => cases he; exact le_rfl
  | cursorReset _ => cases he; exact le_rfl
  | cursorKey => cases he; exact le_rfl
  | cursorStep _ => cases he; exact le_rfl

/-! ### Product Combinators for Concrete Implementations & Bounds -/

/-- Step function for the product of two step-function backends. -/
def productExecStep {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    (step₁ : C₁ → (o : D₁.Op) → StepResult C₁ ℕ (D₁.Result o))
    (step₂ : C₂ → (o : D₂.Op) → StepResult C₂ ℕ (D₂.Result o))
    (c : C₁ × C₂) : (o : (product D₁ D₂).Op) → StepResult (C₁ × C₂) ℕ ((product D₁ D₂).Result o)
  | .inl o₁ =>
    let r := step₁ c.1 o₁
    ⟨(r.state, c.2), r.answer, r.trace⟩
  | .inr o₂ =>
    let r := step₂ c.2 o₂
    ⟨(c.1, r.state), r.answer, r.trace⟩

/-- Product of two concrete `StateTransitionImpl`s over `Cslib.DataStructure.product`. -/
def productImpl {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    {f₁ : (s : D₁.State) → (o : D₁.Op) → D₁.State × D₁.Result o}
    {f₂ : (s : D₂.State) → (o : D₂.Op) → D₂.State × D₂.Result o}
    [D₁.HasStepFn f₁] [D₂.HasStepFn f₂]
    {step₁ : C₁ → (o : D₁.Op) → StepResult C₁ ℕ (D₁.Result o)}
    {step₂ : C₂ → (o : D₂.Op) → StepResult C₂ ℕ (D₂.Result o)}
    (R₁ : StateTransitionImpl D₁ (Execution.ofStep step₁))
    (R₂ : StateTransitionImpl D₂ (Execution.ofStep step₂)) :
    StateTransitionImpl (product D₁ D₂) (Execution.ofStep (productExecStep step₁ step₂)) :=
  StateTransitionImpl.ofStep (D := product D₁ D₂)
    (fun s c => R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2)
    (productExecStep step₁ step₂) fun {s c} o hr hv => by
      cases o with
      | inl o₁ =>
        have he₁ : Execution.ofStep (S := D₁.signature) step₁ c.1 o₁ (step₁ c.1 o₁).answer
            (step₁ c.1 o₁).state (step₁ c.1 o₁).trace := rfl
        have hstep := R₁.correct hr.1 hv he₁
        obtain ⟨s₁', hst, hr₁'⟩ := hstep
        have heq := (D₁.step_iff_stepFn s.1 o₁ s₁' (step₁ c.1 o₁).answer).mp hst
        have h1 : s₁' = (f₁ s.1 o₁).1 := congrArg Prod.fst heq
        have h2 : (step₁ c.1 o₁).answer = (f₁ s.1 o₁).2 := congrArg Prod.snd heq
        exact ⟨h2, h1 ▸ hr₁', hr.2⟩
      | inr o₂ =>
        have he₂ : Execution.ofStep (S := D₂.signature) step₂ c.2 o₂ (step₂ c.2 o₂).answer
            (step₂ c.2 o₂).state (step₂ c.2 o₂).trace := rfl
        have hstep := R₂.correct hr.2 hv he₂
        obtain ⟨s₂', hst, hr₂'⟩ := hstep
        have heq := (D₂.step_iff_stepFn s.2 o₂ s₂' (step₂ c.2 o₂).answer).mp hst
        have h1 : s₂' = (f₂ s.2 o₂).1 := congrArg Prod.fst heq
        have h2 : (step₂ c.2 o₂).answer = (f₂ s.2 o₂).2 := congrArg Prod.snd heq
        refine ⟨h2, hr.1, ?_⟩
        change R₂.rep (f₂ s.2 o₂).1 (step₂ c.2 o₂).state
        exact h1 ▸ hr₂'

theorem productImpl_rep_iff {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    {f₁ : (s : D₁.State) → (o : D₁.Op) → D₁.State × D₁.Result o}
    {f₂ : (s : D₂.State) → (o : D₂.Op) → D₂.State × D₂.Result o}
    [D₁.HasStepFn f₁] [D₂.HasStepFn f₂]
    {step₁ : C₁ → (o : D₁.Op) → StepResult C₁ ℕ (D₁.Result o)}
    {step₂ : C₂ → (o : D₂.Op) → StepResult C₂ ℕ (D₂.Result o)}
    (R₁ : StateTransitionImpl D₁ (Execution.ofStep step₁))
    (R₂ : StateTransitionImpl D₂ (Execution.ofStep step₂))
    (s : (product D₁ D₂).State) (c : C₁ × C₂) :
    (productImpl R₁ R₂).rep s c ↔ R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2 :=
  Iff.rfl

/-- Product of two `Cslib.DataStructure.Bound` certificates against `productCharge`. -/
theorem productBound {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    {f₁ : (s : D₁.State) → (o : D₁.Op) → D₁.State × D₁.Result o}
    {f₂ : (s : D₂.State) → (o : D₂.Op) → D₂.State × D₂.Result o}
    [D₁.HasStepFn f₁] [D₂.HasStepFn f₂]
    {step₁ : C₁ → (o : D₁.Op) → StepResult C₁ ℕ (D₁.Result o)}
    {step₂ : C₂ → (o : D₂.Op) → StepResult C₂ ℕ (D₂.Result o)}
    {R₁ : StateTransitionImpl D₁ (Execution.ofStep step₁)}
    {R₂ : StateTransitionImpl D₂ (Execution.ofStep step₂)}
    {c₁ : D₁.State → D₁.Op → ℕ} {c₂ : D₂.State → D₂.Op → ℕ}
    (B₁ : Bound R₁ id c₁) (B₂ : Bound R₂ id c₂) :
    Bound (productImpl R₁ R₂) id (productCharge c₁ c₂) := by
  intro s c o a c' t hr hv he
  cases o with
  | inl o₁ =>
    cases he
    have he₁ : Execution.ofStep (S := D₁.signature) step₁ c.1 o₁ (step₁ c.1 o₁).answer
        (step₁ c.1 o₁).state (step₁ c.1 o₁).trace := rfl
    exact B₁ hr.1 hv he₁
  | inr o₂ =>
    cases he
    have he₂ : Execution.ofStep (S := D₂.signature) step₂ c.2 o₂ (step₂ c.2 o₂).answer
        (step₂ c.2 o₂).state (step₂ c.2 o₂).trace := rfl
    exact B₂ hr.2 hv he₂

/-- Helper to execute an optional `Client Unit` action cleanly inside `do`-notation without
introducing `__do_jp` join points. -/
@[expose] def doOpt {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    (o : Option α) (f : α → D.Client Unit) : D.Client Unit :=
  match o with
  | none => pure ()
  | some a => f a

@[simp] theorem doOpt_none {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    (f : α → D.Client Unit) : doOpt (D := D) none f = pure () := rfl

@[simp] theorem doOpt_some {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    (a : α) (f : α → D.Client Unit) : doOpt (D := D) (some a) f = f a := rfl

/-- Pointwise constructor for `CostHoare`: fix an arbitrary initial state `s₀` satisfying `pre s₀`
and prove the triple from the singleton precondition `(· = s₀)`. -/
theorem costHoare_of_pointwise {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    {charge : D.State → D.Op → ℕ} {pre : D.State → Prop} {p : D.Client α}
    {post : α → D.State → Prop} {budget : D.State → ℕ}
    (h : ∀ s₀, pre s₀ → D.CostHoare charge (· = s₀) p post (fun _ => budget s₀)) :
    D.CostHoare charge pre p post budget :=
  ⟨fun s hs => (h s hs).1 s rfl, fun s hs => (h s hs).2 s rfl⟩

/-- Bind combinator for `CostHoare` when the first step deterministically produces value `a₀`,
substituting `a₀` directly into the continuation `k`. -/
theorem costHoare_bind_val {D : StateTransitionSpec.{0, 0, 0}} {α β : Type}
    {charge : D.State → D.Op → ℕ} {pre : D.State → Prop} {mid : D.State → Prop}
    {post : β → D.State → Prop} {p : D.Client α} {k : α → D.Client β}
    {a₀ : α} {first next budget : D.State → ℕ}
    (hp : D.CostHoare charge pre p (fun a s => a = a₀ ∧ mid s) first)
    (hk : D.CostHoare charge mid (k a₀) post next)
    (hb : ∀ s, pre s → ∀ s', mid s' → first s + next s' ≤ budget s) :
    D.CostHoare charge pre (p.bind k) post budget := by
  classical
  exact hp.bind (next := fun _ => next) (fun a =>
    if h : a = a₀ then by
      subst h
      exact hk.consequence (fun _ ⟨_, hm⟩ => hm) (fun _ _ hq => hq) (fun _ _ => le_rfl)
    else ⟨fun _ ⟨ha, _⟩ => (h ha).elim, fun _ ⟨ha, _⟩ => (h ha).elim⟩)
    (fun s hs a s' ⟨ha, hm⟩ => by subst ha; exact hb s hs s' hm)

/-- Interpreting a single `D.call o` via `D.runClient` returns `(ans, nextState, [o])`. -/
theorem runClient_call_eq {D : StateTransitionSpec.{0, 0, 0}}
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (s : D.State) (o : D.Op) :
    D.runClient s (D.call o) = ((D.stepFn s o).2, (D.stepFn s o).1, [o]) := rfl

/-- Lift a `D.Client` into an `E.Client` along an operation injection with matching result types. -/
def liftClient {D E : StateTransitionSpec.{0, 0, 0}} (inj : D.Op → E.Op)
    (hres : ∀ o, E.Result (inj o) = D.Result o) {α : Type} : D.Client α → E.Client α
  | .pure a => .pure a
  | .liftBind o k => .liftBind (inj o) (fun r => liftClient inj hres (k (cast (hres o) r)))

/-- Generic lifting of a `CostHoare` triple through `liftClient`, preserving all untouched state
components via `upd` and matching `totalCost` identically. -/
theorem liftClient_costHoare {D E : StateTransitionSpec.{0, 0, 0}}
    {fD : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    {fE : (s : E.State) → (o : E.Op) → E.State × E.Result o}
    [D.HasStepFn fD] [E.HasStepFn fE]
    {proj : E.State → D.State} {upd : E.State → D.State → E.State}
    {inj : D.Op → E.Op} {hres : ∀ o, E.Result (inj o) = D.Result o}
    {cD : D.State → D.Op → ℕ} {cE : E.State → E.Op → ℕ}
    (hstep_s : ∀ e o, (E.stepFn e (inj o)).1 = upd e (D.stepFn (proj e) o).1)
    (hstep_a : ∀ e o, cast (hres o) (E.stepFn e (inj o)).2 = (D.stepFn (proj e) o).2)
    (hval : ∀ e o, E.valid e (inj o) ↔ D.valid (proj e) o)
    (hchg : ∀ e o, cE e (inj o) = cD (proj e) o)
    (hproj_upd : ∀ e d, proj (upd e d) = d)
    (hupd_upd : ∀ e d₁ d₂, upd (upd e d₁) d₂ = upd e d₂)
    (hupd_self : ∀ e, upd e (proj e) = e)
    {α : Type} {pre : D.State → Prop} {post : α → D.State → Prop} {bud : D.State → ℕ}
    {p : D.Client α} (H : D.CostHoare cD pre p post bud) :
    ∀ e, pre (proj e) →
      E.ValidHistory e (E.clientHistory e (liftClient inj hres p)) ∧
      post (E.clientResult e (liftClient inj hres p)) (D.clientState (proj e) p) ∧
      E.clientState e (liftClient inj hres p) = upd e (D.clientState (proj e) p) ∧
      E.totalCost cE e (E.clientHistory e (liftClient inj hres p)) ≤ bud (proj e) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at H
  intro e hpre
  have hsim : ∀ (q : D.Client α) (e₀ : E.State),
      (E.ValidHistory e₀ (E.clientHistory e₀ (liftClient inj hres q)) ↔
        D.ValidHistory (proj e₀) (D.clientHistory (proj e₀) q)) ∧
      E.clientResult e₀ (liftClient inj hres q) = D.clientResult (proj e₀) q ∧
      E.clientState e₀ (liftClient inj hres q) = upd e₀ (D.clientState (proj e₀) q) ∧
      E.totalCost cE e₀ (E.clientHistory e₀ (liftClient inj hres q)) =
        D.totalCost cD (proj e₀) (D.clientHistory (proj e₀) q) := by
    intro q
    induction q with
    | pure a =>
      intro e₀
      simp [liftClient, client_simps, hupd_self]
    | liftBind o k ih =>
      intro e₀
      have hsub := ih (D.stepFn (proj e₀) o).2 (upd e₀ (D.stepFn (proj e₀) o).1)
      rw [hproj_upd] at hsub
      have hE_s : (E.stepFn e₀ (inj o)).1 = upd e₀ (D.stepFn (proj e₀) o).1 := hstep_s e₀ o
      have hE_a : cast (hres o) (E.stepFn e₀ (inj o)).2 = (D.stepFn (proj e₀) o).2 := hstep_a e₀ o
      simp only [liftClient, StateTransitionSpec.clientHistory, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientState, StateTransitionSpec.runClient_liftBind, hE_s, hE_a,
        StateTransitionSpec.ValidHistory, StateTransitionSpec.totalCost_cons, hval, hchg]
      exact ⟨and_congr_right fun _ => hsub.1, hsub.2.1, hsub.2.2.1.trans (hupd_upd _ _ _),
        congrArg _ hsub.2.2.2⟩
  obtain ⟨hv_iff, hres_eq, hst, hcost⟩ := hsim p e
  exact ⟨hv_iff.mpr (H.1 _ hpre).1, hres_eq ▸ (H.1 _ hpre).2, hst, hcost ▸ H.2 _ hpre⟩

end Papers.arxiv_2409_18750
