/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Xiangyu Ren, Suijie Wang,
   "Counting Flows of $b$-compatible Graphs", arXiv:2409.09634,
   https://arxiv.org/abs/2409.09634, DOI: https://doi.org/10.1016/j.aam.2025.102901. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NowhereZeroFlow.FlowSpace
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.Graph.Connectivity.Bond

import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Small.Basic

/-!
# Definitions and Core API for Counting Flows of $b$-Compatible Graphs

Shared definitions and `@[simp]`/`_def` APIs for the formalization of Fu, Ren, and Wang,
*Counting Flows of $b$-compatible Graphs* (`arXiv:2409.09634`):

* Edge-subset deletion bridges (`toEdgeSet`, `deleteEdgeFinset`, `toEdgeFinset`) connecting
  `Finset E(G)` to `Graph.deleteEdges`.
* $b$-compatibility (`IsBCompatible`, `IsBCompatibleSub`, `IsZeroSum`) built directly on
  `Graph.IsLocallyZeroSum`.
* Counting functions $F(G, b; A)$ (`flowCountAt`) and $F^*(G, b; A)$ (`nowhereZeroFlowCountAt`),
  including orientation invariance and transfer along additive group equivalences.
* Kochol's domain $\Lambda(G)$ (`InLambda`), $\{0,1\}$-assignings (`Assigning`), induced assignings
  $\alpha_{G,b}$ (`inducedAssigning`), the assigning polynomial specification `IsAssigningPoly`,
  and canonical `assigningPoly` / `assigningCoeff`.
* Group connectivity (`IsGroupConnected`), $b$-compatible bonds (`IsBCompatibleBond`), broken bonds
  (`IsBrokenBond`), and $b$-compatible broken bonds (`IsBCompatibleBrokenBond`, `nbbCount`).
-/

public section

namespace Papers.arxiv_2409_09634

open Finset Graph Set
open scoped Graph

universe u v w w'

/-! ### Edge-Subset Deletion Bridge -/

section EdgeSubset

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- View a `Finset E(G)` of graph edges as an edge set `Set β`. -/
def toEdgeSet (G : Graph α β) (S : Finset E(G)) : Set β :=
  Subtype.val '' (S : Set E(G))

theorem toEdgeSet_def (G : Graph α β) (S : Finset E(G)) :
    toEdgeSet G S = Subtype.val '' (S : Set E(G)) := by
  unfold toEdgeSet; rfl

@[simp] theorem mem_toEdgeSet_iff {S : Finset E(G)} {e : β} :
    e ∈ toEdgeSet G S ↔ ∃ he : e ∈ E(G), (⟨e, he⟩ : E(G)) ∈ S := by
  simp [toEdgeSet]

theorem coe_mem_toEdgeSet_iff {S : Finset E(G)} (e : E(G)) :
    e.1 ∈ toEdgeSet G S ↔ e ∈ S := by
  simp [toEdgeSet]

theorem toEdgeSet_subset_edgeSet (G : Graph α β) (S : Finset E(G)) :
    toEdgeSet G S ⊆ E(G) := by
  rintro e he
  exact (mem_toEdgeSet_iff.mp he).1

theorem toEdgeSet_injective (G : Graph α β) : Function.Injective (toEdgeSet G) := by
  intro S₁ S₂ h
  ext e
  rw [← coe_mem_toEdgeSet_iff (G := G) (S := S₁), h, coe_mem_toEdgeSet_iff]

@[simp] theorem toEdgeSet_inj {S₁ S₂ : Finset E(G)} :
    toEdgeSet G S₁ = toEdgeSet G S₂ ↔ S₁ = S₂ :=
  (toEdgeSet_injective G).eq_iff

@[simp] theorem toEdgeSet_subset_iff {S₁ S₂ : Finset E(G)} :
    toEdgeSet G S₁ ⊆ toEdgeSet G S₂ ↔ S₁ ⊆ S₂ := by
  constructor
  · intro h e he
    exact (coe_mem_toEdgeSet_iff (G := G) e).mp (h ((coe_mem_toEdgeSet_iff (G := G) e).mpr he))
  · intro h x hx
    obtain ⟨hxE, hmem⟩ := mem_toEdgeSet_iff.mp hx
    exact mem_toEdgeSet_iff.mpr ⟨hxE, h hmem⟩

@[simp] theorem toEdgeSet_empty (G : Graph α β) : toEdgeSet G ∅ = ∅ := by
  simp [toEdgeSet]

@[simp] theorem toEdgeSet_insert (G : Graph α β) [DecidableEq E(G)] (e : E(G))
    (S : Finset E(G)) :
    toEdgeSet G (insert e S) = insert e.1 (toEdgeSet G S) := by
  ext x
  simp only [mem_toEdgeSet_iff, mem_insert_iff]
  constructor
  · rintro ⟨hx, hmem⟩
    rcases Finset.mem_insert.mp hmem with rfl | hS
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hS⟩
  · rintro (rfl | ⟨hx, hS⟩)
    · exact ⟨e.2, Finset.mem_insert_self e S⟩
    · exact ⟨hx, Finset.mem_insert_of_mem hS⟩

@[simp] theorem toEdgeSet_erase (G : Graph α β) [DecidableEq E(G)] (e : E(G))
    (S : Finset E(G)) :
    toEdgeSet G (S.erase e) = toEdgeSet G S \ {e.1} := by
  ext x
  simp only [mem_toEdgeSet_iff, Set.mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmem⟩
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hmem
    exact ⟨⟨hx, hS⟩, fun heq ↦ hne (Subtype.ext heq)⟩
  · rintro ⟨⟨hx, hS⟩, hne⟩
    exact ⟨hx, Finset.mem_erase.mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq), hS⟩⟩

@[simp] theorem ncard_toEdgeSet (G : Graph α β) (S : Finset E(G)) :
    (toEdgeSet G S).ncard = S.card := by
  rw [toEdgeSet, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The spanning subgraph `G - S` obtained by deleting a finite edge subset `S : Finset E(G)`. -/
def deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) : Graph α β :=
  G.deleteEdges (toEdgeSet G S)

theorem deleteEdgeFinset_def (G : Graph α β) (S : Finset E(G)) :
    deleteEdgeFinset G S = G.deleteEdges (toEdgeSet G S) := by
  unfold deleteEdgeFinset; rfl

@[simp] theorem vertexSet_deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) :
    V(deleteEdgeFinset G S) = V(G) := by
  rw [deleteEdgeFinset_def, vertexSet_deleteEdges]

@[simp] theorem edgeSet_deleteEdgeFinset (G : Graph α β) (S : Finset E(G)) :
    E(deleteEdgeFinset G S) = E(G) \ toEdgeSet G S := by
  rw [deleteEdgeFinset_def, edgeSet_deleteEdges]

theorem deleteEdgeFinset_le (G : Graph α β) (S : Finset E(G)) :
    deleteEdgeFinset G S ≤ G := by
  rw [deleteEdgeFinset_def]; exact deleteEdges_le

theorem deleteEdgeFinset_isSpanningSubgraph (G : Graph α β) (S : Finset E(G)) :
    deleteEdgeFinset G S ≤s G :=
  ⟨deleteEdgeFinset_le G S, vertexSet_deleteEdgeFinset G S⟩

theorem deleteEdgeFinset_anti_right (G : Graph α β) {S₁ S₂ : Finset E(G)} (h : S₁ ⊆ S₂) :
    deleteEdgeFinset G S₂ ≤ deleteEdgeFinset G S₁ := by
  rw [deleteEdgeFinset_def, deleteEdgeFinset_def]
  exact G.deleteEdges_anti_right (toEdgeSet_subset_iff.mpr h)

@[simp] theorem deleteEdgeFinset_empty (G : Graph α β) :
    deleteEdgeFinset G ∅ = G := by
  rw [deleteEdgeFinset_def, toEdgeSet_empty, deleteEdges_empty]

theorem deleteEdgeFinset_insert (G : Graph α β) [DecidableEq E(G)] (e : E(G))
    (S : Finset E(G)) :
    deleteEdgeFinset G (insert e S) = (deleteEdgeFinset G S).deleteEdges {e.1} := by
  rw [deleteEdgeFinset_def, toEdgeSet_insert, deleteEdgeFinset_def, deleteEdges_deleteEdges,
    Set.union_singleton]

theorem deleteEdgeFinset_erase (G : Graph α β) [DecidableEq E(G)] {e : E(G)} {S : Finset E(G)}
    (he : e ∈ S) :
    deleteEdgeFinset G S = (deleteEdgeFinset G (S.erase e)).deleteEdges {e.1} := by
  rw [← deleteEdgeFinset_insert G e (S.erase e), Finset.insert_erase he]

scoped instance instFiniteVertexSetDeleteEdgeFinset [Finite V(G)] (S : Finset E(G)) :
    Finite V(deleteEdgeFinset G S) := by
  rw [vertexSet_deleteEdgeFinset]; infer_instance

scoped instance instFiniteEdgeSetDeleteEdgeFinset [Finite E(G)] (S : Finset E(G)) :
    Finite E(deleteEdgeFinset G S) := by
  rw [edgeSet_deleteEdgeFinset]; exact (Set.toFinite E(G)).sdiff.to_subtype

/-- Bridge a finite edge subset `F : Set β` satisfying `F ⊆ E(G)` to `Finset E(G)`. -/
noncomputable def toEdgeFinset (G : Graph α β) [Finite E(G)] (F : Set β) : Finset E(G) := by
  let _ := Fintype.ofFinite E(G); classical
  exact Finset.univ.filter fun e : E(G) ↦ e.1 ∈ F

@[simp] theorem mem_toEdgeFinset_iff [Finite E(G)] {F : Set β} {e : E(G)} :
    e ∈ toEdgeFinset G F ↔ e.1 ∈ F := by
  let _ := Fintype.ofFinite E(G); classical
  simp [toEdgeFinset]

@[simp] theorem toEdgeSet_toEdgeFinset [Finite E(G)] {F : Set β} (hFE : F ⊆ E(G)) :
    toEdgeSet G (toEdgeFinset G F) = F := by
  ext x
  simp only [mem_toEdgeSet_iff, mem_toEdgeFinset_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hFE h, h⟩⟩

@[simp] theorem toEdgeFinset_toEdgeSet [Finite E(G)] (S : Finset E(G)) :
    toEdgeFinset G (toEdgeSet G S) = S := by
  ext e
  simp

end EdgeSubset

/-! ### Compatibility and Zero-Sum Functions -/

section Compatibility

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

/-- A multigraph `G` is `b`-compatible if `b` is locally zero-sum on `G`. -/
def IsBCompatible (G : Graph α β) [Finite V(G)] [AddCommMonoid A] (b : V(G) → A) : Prop :=
  G.IsLocallyZeroSum b

@[simp] theorem isBCompatible_def (G : Graph α β) [Finite V(G)] [AddCommMonoid A]
    (b : V(G) → A) : IsBCompatible G b ↔ G.IsLocallyZeroSum b := Iff.rfl

theorem isBCompatible_zero (G : Graph α β) [Finite V(G)] [AddCommMonoid A] :
    IsBCompatible G (0 : V(G) → A) :=
  G.isLocallyZeroSum_zero

/-- The spanning subgraph `G - S` is `b`-compatible for `S : Finset E(G)`. -/
def IsBCompatibleSub (G : Graph α β) [Finite V(G)] [AddCommMonoid A]
    (b : V(G) → A) (S : Finset E(G)) : Prop :=
  (deleteEdgeFinset G S).IsLocallyZeroSum
    (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩)

theorem isBCompatibleSub_def [Finite V(G)] [AddCommMonoid A] (b : V(G) → A) (S : Finset E(G)) :
    IsBCompatibleSub G b S ↔
      (deleteEdgeFinset G S).IsLocallyZeroSum
        (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) := Iff.rfl

@[simp] theorem isBCompatibleSub_empty [Finite V(G)] [AddCommMonoid A] (b : V(G) → A) :
    IsBCompatibleSub G b ∅ ↔ IsBCompatible G b := by
  rw [isBCompatibleSub_def, isBCompatible_def]
  have haux : ∀ (H : Graph α β) (hH : H = G) [Finite V(H)],
      H.IsLocallyZeroSum (fun v ↦ b ⟨v.1, hH ▸ v.2⟩) ↔ G.IsLocallyZeroSum b := by
    rintro H rfl _; rfl
  exact haux (deleteEdgeFinset G ∅) (deleteEdgeFinset_empty G)

@[simp] theorem isBCompatibleSub_zero [Finite V(G)] [AddCommMonoid A] (S : Finset E(G)) :
    IsBCompatibleSub G (0 : V(G) → A) S := by
  rw [isBCompatibleSub_def]
  exact (deleteEdgeFinset G S).isLocallyZeroSum_zero (A := A)

/-- Global zero-sum condition `∑ v ∈ V(G), b v = 0`. -/
def IsZeroSum (G : Graph α β) [Finite V(G)] [AddCommMonoid A] (b : V(G) → A) : Prop := by
  let _ := Fintype.ofFinite V(G)
  exact ∑ v : V(G), b v = 0

theorem isZeroSum_def (G : Graph α β) [Fintype V(G)] [AddCommMonoid A] (b : V(G) → A) :
    IsZeroSum G b ↔ ∑ v : V(G), b v = 0 := by
  simp only [IsZeroSum]; convert Iff.rfl

theorem isZeroSum_of_isBCompatible [Finite V(G)] [AddCommMonoid A] {b : V(G) → A}
    (hb : IsBCompatible G b) : IsZeroSum G b := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite G.ConnectedComponent; classical
  rw [isZeroSum_def]
  have hpart : (Finset.univ : Finset V(G)) =
      Finset.univ.biUnion fun C : G.ConnectedComponent ↦
        Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(C.1) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨G.connectedComponentOf v.1 v.2, G.mem_vertexSet_connectedComponentOf_self v.2⟩
  rw [hpart, Finset.sum_biUnion]
  · exact Finset.sum_eq_zero fun C _ ↦ (G.isLocallyZeroSum_def b).mp hb C
  · intro C₁ _ C₂ _ hne
    exact Finset.disjoint_filter.mpr fun v _ h₁ h₂ ↦
      hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)

theorem Connected.isBCompatible_iff_isZeroSum [Finite V(G)] [AddCommMonoid A]
    (hG : G.Connected) (b : V(G) → A) : IsBCompatible G b ↔ IsZeroSum G b := by
  let _ := Fintype.ofFinite V(G)
  rw [isBCompatible_def, hG.isLocallyZeroSum_iff b, isZeroSum_def]

end Compatibility

/-! ### Counting Functions `F(G, b; A)` and `F*(G, b; A)` -/

section CountingFunctions

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Number of `(A, b)`-flows on `G` with respect to an orientation `o`. -/
noncomputable def flowCountAtWith [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) : ℕ :=
  Nat.card {f : E(G) → A // o.boundary f = b}

/-- Number of nowhere-zero `(A, b)`-flows on `G` with respect to an orientation `o`. -/
noncomputable def nowhereZeroFlowCountAtWith [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) : ℕ :=
  Nat.card {f : E(G) → A // o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0}

theorem flowCountAtWith_def [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) :
    flowCountAtWith o A b = Nat.card {f : E(G) → A // o.boundary f = b} := by
  unfold flowCountAtWith; rfl

theorem nowhereZeroFlowCountAtWith_def [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) :
    nowhereZeroFlowCountAtWith o A b =
      Nat.card {f : E(G) → A // o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0} := by
  unfold nowhereZeroFlowCountAtWith; rfl

theorem flowCountAtWith_eq_of_orientation [Finite E(G)] (o₁ o₂ : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) :
    flowCountAtWith o₁ A b = flowCountAtWith o₂ A b := by
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨o₁.transportFlow o₂ f.1,
        funext fun v ↦ by rw [o₁.boundary_transportFlow, f.2]⟩
      invFun := fun g ↦ ⟨o₂.transportFlow o₁ g.1,
        funext fun v ↦ by rw [o₂.boundary_transportFlow, g.2]⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext (by simp) }

theorem nowhereZeroFlowCountAtWith_eq_of_orientation [Finite E(G)] (o₁ o₂ : G.Orientation)
    (A : Type w) [AddCommGroup A] (b : V(G) → A) :
    nowhereZeroFlowCountAtWith o₁ A b = nowhereZeroFlowCountAtWith o₂ A b := by
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨o₁.transportFlow o₂ f.1,
        ⟨funext fun v ↦ by rw [o₁.boundary_transportFlow, f.2.1],
         fun e ↦ (o₁.transportFlow_ne_zero_iff o₂ f.1 e).mpr (f.2.2 e)⟩⟩
      invFun := fun g ↦ ⟨o₂.transportFlow o₁ g.1,
        ⟨funext fun v ↦ by rw [o₂.boundary_transportFlow, g.2.1],
         fun e ↦ (o₂.transportFlow_ne_zero_iff o₁ g.1 e).mpr (g.2.2 e)⟩⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext (by simp) }

/-- Number `F(G, b; A)` of `(A, b)`-flows on `G` (orientation-independent). -/
noncomputable def flowCountAt (G : Graph α β) [Finite E(G)] (A : Type w) [AddCommGroup A]
    (b : V(G) → A) : ℕ :=
  flowCountAtWith (Orientation.ofEdgeEnds G) A b

/-- Number `F*(G, b; A)` of nowhere-zero `(A, b)`-flows on `G` (orientation-independent). -/
noncomputable def nowhereZeroFlowCountAt (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] (b : V(G) → A) : ℕ :=
  nowhereZeroFlowCountAtWith (Orientation.ofEdgeEnds G) A b

@[simp] theorem flowCountAtWith_eq [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) :
    flowCountAtWith o A b = flowCountAt G A b :=
  flowCountAtWith_eq_of_orientation o (Orientation.ofEdgeEnds G) A b

@[simp] theorem nowhereZeroFlowCountAtWith_eq [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] (b : V(G) → A) :
    nowhereZeroFlowCountAtWith o A b = nowhereZeroFlowCountAt G A b :=
  nowhereZeroFlowCountAtWith_eq_of_orientation o (Orientation.ofEdgeEnds G) A b

theorem nowhereZeroFlowCountAt_pos_iff [Finite E(G)] (o : G.Orientation) (A : Type w)
    [AddCommGroup A] [Finite A] (b : V(G) → A) :
    0 < nowhereZeroFlowCountAt G A b ↔
      ∃ f : E(G) → A, o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0 := by
  let _ := Fintype.ofFinite E(G); classical
  rw [← nowhereZeroFlowCountAtWith_eq o A b, nowhereZeroFlowCountAtWith, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨f, hf⟩, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩, inferInstance⟩⟩

theorem nowhereZeroFlowCountAt_zero (G : Graph α β) [Finite E(G)] (A : Type w)
    [AddCommGroup A] [Fintype A] :
    nowhereZeroFlowCountAt G A (0 : V(G) → A) = G.flowCount A := by
  let _ := Fintype.ofFinite E(G); classical
  rw [nowhereZeroFlowCountAt, nowhereZeroFlowCountAtWith, flowCount_def,
    Orientation.flowCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.1, (Orientation.isNowhereZeroFlow_def _ _).mpr
        ⟨(Orientation.isFlow_def _ _).mpr fun v ↦ congrFun f.2.1 v, f.2.2⟩⟩
      invFun := fun f ↦ ⟨f.1,
        ⟨funext fun v ↦ (Orientation.isFlow_def _ _).mp
          ((Orientation.isNowhereZeroFlow_def _ _).mp f.2).1 v,
         ((Orientation.isNowhereZeroFlow_def _ _).mp f.2).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem flowCountAt_eq_of_isBCompatible [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Fintype A] {b : V(G) → A} (hb : IsBCompatible G b) :
    flowCountAt G A b = Fintype.card A ^ G.cyclomaticNumber :=
  (Orientation.ofEdgeEnds G).card_boundary_eq hb

theorem flowCountAt_eq_zero_of_not_isBCompatible [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Finite A] {b : V(G) → A} (hb : ¬ IsBCompatible G b) :
    flowCountAt G A b = 0 := by
  let _ := Fintype.ofFinite A
  exact (Orientation.ofEdgeEnds G).card_boundary_eq_zero hb

theorem nowhereZeroFlowCountAt_eq_of_addEquiv [Finite E(G)] {A : Type w} {B : Type w'}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (b : V(G) → A) :
    nowhereZeroFlowCountAt G A b = nowhereZeroFlowCountAt G B (e ∘ b) := by
  let o := Orientation.ofEdgeEnds G
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨e ∘ f.1,
        ⟨funext fun v ↦ by
          have hmap : o.boundary (e.toAddMonoidHom ∘ f.1) v = e (o.boundary f.1 v) :=
            (o.map_boundary e.toAddMonoidHom f.1 v).symm
          change o.boundary (e.toAddMonoidHom ∘ f.1) v = e (b v)
          rw [hmap, f.2.1],
         fun x h ↦ f.2.2 x (e.injective (h.trans (map_zero e).symm))⟩⟩
      invFun := fun g ↦ ⟨e.symm ∘ g.1,
        ⟨funext fun v ↦ by
          have h := congrFun g.2.1 v
          have hmap : o.boundary (e.symm.toAddMonoidHom ∘ g.1) v = e.symm (o.boundary g.1 v) :=
            (o.map_boundary e.symm.toAddMonoidHom g.1 v).symm
          change o.boundary (e.symm.toAddMonoidHom ∘ g.1) v = b v
          rw [hmap, h]
          exact e.symm_apply_apply (b v),
         fun x h ↦ g.2.2 x (e.symm.injective (h.trans (map_zero e.symm).symm))⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ e.symm_apply_apply (f.1 x))
      right_inv := fun g ↦ Subtype.ext (funext fun x ↦ e.apply_symm_apply (g.1 x)) }

end CountingFunctions

/-! ### Kochol's Domain `\Lambda(G)`, `{0,1}`-Assignings, and Assigning Polynomials -/

section Assignings

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Kochol's domain `\Lambda(G)`: nonempty vertex subsets `X ⊆ V(G)` such that `G[X]` is
connected and `c(G - X) = c(G)`. -/
def InLambda (G : Graph α β) (X : Set α) : Prop :=
  X ⊆ V(G) ∧ X.Nonempty ∧ (G.induce X).Connected ∧
    (G.deleteVerts X).componentCount = G.componentCount

theorem inLambda_def (G : Graph α β) (X : Set α) :
    InLambda G X ↔
      X ⊆ V(G) ∧ X.Nonempty ∧ (G.induce X).Connected ∧
        (G.deleteVerts X).componentCount = G.componentCount := Iff.rfl

theorem finite_inLambda (G : Graph α β) [Finite V(G)] :
    Finite {X : Set α // InLambda G X} := by
  have hsub : Finite {X : Set α // X ⊆ V(G)} := by
    refine Finite.of_injective (fun X : {X : Set α // X ⊆ V(G)} ↦
      ({v : V(G) | v.1 ∈ X.1} : Set V(G))) fun X Y h ↦ ?_
    have hmem : ∀ v : V(G), v.1 ∈ X.1 ↔ v.1 ∈ Y.1 := fun v ↦
      Set.ext_iff.mp h v
    refine Subtype.ext (Set.ext fun x ↦ ?_)
    exact ⟨fun hx ↦ (hmem ⟨x, X.2 hx⟩).mp hx, fun hy ↦ (hmem ⟨x, Y.2 hy⟩).mpr hy⟩
  exact Finite.of_injective
    (fun X : {X : Set α // InLambda G X} ↦ (⟨X.1, X.2.1⟩ : {X : Set α // X ⊆ V(G)}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {X : Set α // X ⊆ V(G)} → Set α) h)

/-- A `{0, 1}`-assigning of `G`: a map from `\Lambda(G)` to `Fin 2`. -/
abbrev Assigning (G : Graph α β) := {X : Set α // InLambda G X} → Fin 2

theorem finite_assigning (G : Graph α β) [Finite V(G)] : Finite (Assigning G) := by
  have := finite_inLambda G
  infer_instance

/-- Sum of `b : V(G) → A` over vertices in `X : Set α`. -/
noncomputable def sumOnSub (G : Graph α β) [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (X : Set α) : A := by
  let _ := Fintype.ofFinite V(G); classical
  exact ∑ v : V(G) with v.1 ∈ X, b v

theorem sumOnSub_def (G : Graph α β) [Fintype V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (X : Set α) [DecidablePred (fun v : V(G) ↦ v.1 ∈ X)] :
    sumOnSub G b X = ∑ v : V(G) with v.1 ∈ X, b v := by
  classical
  unfold sumOnSub
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp

@[simp] theorem sumOnSub_zero (G : Graph α β) [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (X : Set α) : sumOnSub G (0 : V(G) → A) X = 0 := by
  let _ := Fintype.ofFinite V(G); classical
  simp [sumOnSub]

theorem map_sumOnSub (G : Graph α β) [Finite V(G)] {A : Type w} {B : Type w'}
    [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (b : V(G) → A) (X : Set α) :
    sumOnSub G (φ ∘ b) X = φ (sumOnSub G b X) := by
  let _ := Fintype.ofFinite V(G); classical
  simp [sumOnSub, map_sum]

/-- The `{0, 1}`-assigning `\alpha_{G, b}` induced by `b : V(G) → A`. -/
noncomputable def inducedAssigning (G : Graph α β) [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) : Assigning G := by
  classical exact fun X ↦ if sumOnSub G b X.1 = 0 then 0 else 1

@[simp] theorem inducedAssigning_apply_eq_zero_iff [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (X : {X : Set α // InLambda G X}) :
    inducedAssigning G b X = 0 ↔ sumOnSub G b X.1 = 0 := by
  classical
  dsimp only [inducedAssigning]
  split_ifs with h <;> simp [h]

@[simp] theorem inducedAssigning_apply_eq_one_iff [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (X : {X : Set α // InLambda G X}) :
    inducedAssigning G b X = 1 ↔ sumOnSub G b X.1 ≠ 0 := by
  classical
  dsimp only [inducedAssigning]
  split_ifs with h <;> simp [h]

@[simp] theorem inducedAssigning_zero (G : Graph α β) [Finite V(G)] (A : Type w)
    [AddCommMonoid A] :
    inducedAssigning G (0 : V(G) → A) = 0 := by
  funext X
  simp

theorem inducedAssigning_map_of_injective [Finite V(G)] {A : Type w} {B : Type w'}
    [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (hφ : Function.Injective φ)
    (b : V(G) → A) :
    inducedAssigning G (φ ∘ b) = inducedAssigning G b := by
  classical
  funext X
  simp only [inducedAssigning, map_sumOnSub, map_eq_zero_iff φ hφ]

/-- Kochol's assigning-polynomial specification: a polynomial `P : ℤ[X]` of degree `≤ m(G)`
evaluating to `F*(G, b'; A')` at `|A'|` for every finite abelian group `A' : Type` and every
`b' ∈ Z(G, A')` with `\alpha_{G, b'} = \alpha₀`. -/
def IsAssigningPoly (G : Graph α β) [Finite V(G)] [Finite E(G)] (α₀ : Assigning G)
    (P : Polynomial ℤ) : Prop :=
  P.natDegree ≤ G.cyclomaticNumber ∧
    ∀ (A' : Type) [AddCommGroup A'] [Fintype A'] (b' : V(G) → A'),
      IsBCompatible G b' → inducedAssigning G b' = α₀ →
      P.eval (Fintype.card A' : ℤ) = (nowhereZeroFlowCountAt G A' b' : ℤ)

theorem isAssigningPoly_def (G : Graph α β) [Finite V(G)] [Finite E(G)] (α₀ : Assigning G)
    (P : Polynomial ℤ) :
    IsAssigningPoly G α₀ P ↔
      P.natDegree ≤ G.cyclomaticNumber ∧
        ∀ (A' : Type) [AddCommGroup A'] [Fintype A'] (b' : V(G) → A'),
          IsBCompatible G b' → inducedAssigning G b' = α₀ →
          P.eval (Fintype.card A' : ℤ) = (nowhereZeroFlowCountAt G A' b' : ℤ) := Iff.rfl

theorem IsAssigningPoly.eval_eq [Finite V(G)] [Finite E(G)] {α₀ : Assigning G}
    {P : Polynomial ℤ} (hP : IsAssigningPoly G α₀ P) (A' : Type w') [AddCommGroup A']
    [Fintype A'] (b' : V(G) → A') (hb' : IsBCompatible G b')
    (hα' : inducedAssigning G b' = α₀) :
    P.eval (Fintype.card A' : ℤ) = (nowhereZeroFlowCountAt G A' b' : ℤ) := by
  have : Small.{0} A' := Small.mk' (Fintype.equivFin A')
  let e : Shrink.{0} A' ≃+ A' := Shrink.addEquiv
  let _ : Fintype (Shrink.{0} A') := Fintype.ofEquiv A' e.symm.toEquiv
  have hcard : Fintype.card (Shrink.{0} A') = Fintype.card A' := Fintype.card_congr e.toEquiv
  let b₀ : V(G) → Shrink.{0} A' := e.symm ∘ b'
  have hb₀ : IsBCompatible G b₀ := by
    rw [isBCompatible_def] at hb' ⊢
    exact hb'.map e.symm.toAddMonoidHom
  have hα₀ : inducedAssigning G b₀ = α₀ := by
    rw [← hα']
    exact inducedAssigning_map_of_injective e.symm.toAddMonoidHom e.symm.injective b'
  have hflow := nowhereZeroFlowCountAt_eq_of_addEquiv e b₀
  have hcomp : e ∘ b₀ = b' := funext fun v ↦ e.apply_symm_apply (b' v)
  rw [hcomp] at hflow
  rw [← hcard, ← hflow]
  exact hP.2 (Shrink.{0} A') b₀ hb₀ hα₀

/-- The canonical `\alpha`-assigning polynomial `F(G, \alpha; k)` when it exists, and `0`
otherwise. -/
noncomputable def assigningPoly (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (α₀ : Assigning G) : Polynomial ℤ := by
  classical exact if h : ∃ P : Polynomial ℤ, IsAssigningPoly G α₀ P then h.choose else 0

theorem isAssigningPoly_assigningPoly [Finite V(G)] [Finite E(G)] {α₀ : Assigning G}
    (h : ∃ P : Polynomial ℤ, IsAssigningPoly G α₀ P) :
    IsAssigningPoly G α₀ (assigningPoly G α₀) := by
  classical
  dsimp only [assigningPoly]
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The signless `i`-th coefficient `a_i(G, \alpha) = (-1)^i \mathrm{coeff}(F(G, \alpha), m(G) - i)`
for `0 \le i \le m(G)`. -/
noncomputable def assigningCoeff (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (α₀ : Assigning G) (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i * (assigningPoly G α₀).coeff (G.cyclomaticNumber - i)

theorem assigningCoeff_def (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (α₀ : Assigning G) (i : ℕ) :
    assigningCoeff G α₀ i =
      (-1 : ℤ) ^ i * (assigningPoly G α₀).coeff (G.cyclomaticNumber - i) := by
  unfold assigningCoeff; rfl

end Assignings

/-! ### Group Connectivity, `b`-Compatible Bonds, and `b`-Compatible Broken Bonds -/

section BondsAndGroupConnectivity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Jaeger--Linial--Payan--Tarsi group connectivity: `G` is `A`-connected if there exists an
orientation `o` of `G` such that every globally zero-sum function `b : V(G) → A` admits a
nowhere-zero `(A, b)`-flow under `o`. -/
def IsGroupConnected (G : Graph α β) [Finite V(G)] [Finite E(G)] (A : Type w)
    [AddCommGroup A] : Prop :=
  ∃ o : G.Orientation, ∀ b : V(G) → A, IsZeroSum G b →
    ∃ f : E(G) → A, o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0

theorem isGroupConnected_def (G : Graph α β) [Finite V(G)] [Finite E(G)] (A : Type w)
    [AddCommGroup A] :
    IsGroupConnected G A ↔
      ∃ o : G.Orientation, ∀ b : V(G) → A, IsZeroSum G b →
        ∃ f : E(G) → A, o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0 := Iff.rfl

theorem isGroupConnected_iff_forall_orientation (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : Type w) [AddCommGroup A] :
    IsGroupConnected G A ↔
      ∀ o : G.Orientation, ∀ b : V(G) → A, IsZeroSum G b →
        ∃ f : E(G) → A, o.boundary f = b ∧ ∀ e : E(G), f e ≠ 0 := by
  refine ⟨fun ⟨o₁, ho₁⟩ o₂ b hb ↦ ?_, fun h ↦ ⟨Orientation.ofEdgeEnds G, h _⟩⟩
  obtain ⟨f, hf₁, hf₂⟩ := ho₁ b hb
  exact ⟨o₁.transportFlow o₂ f,
    funext fun v ↦ by rw [o₁.boundary_transportFlow, hf₁],
    fun e ↦ (o₁.transportFlow_ne_zero_iff o₂ f e).mpr (hf₂ e)⟩

theorem isGroupConnected_iff_forall_nowhereZeroFlowCountAt_pos (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (A : Type w) [AddCommGroup A] [Finite A] :
    IsGroupConnected G A ↔
      ∀ b : V(G) → A, IsZeroSum G b → 0 < nowhereZeroFlowCountAt G A b := by
  rw [isGroupConnected_def]
  refine ⟨fun ⟨o, ho⟩ b hb ↦ (nowhereZeroFlowCountAt_pos_iff o A b).mpr (ho b hb),
    fun h ↦ ⟨Orientation.ofEdgeEnds G, fun b hb ↦
      (nowhereZeroFlowCountAt_pos_iff (Orientation.ofEdgeEnds G) A b).mp (h b hb)⟩⟩

/-- A `b`-compatible bond of `G`: a finite edge subset `F : Finset E(G)` whose underlying set is a
bond of `G` and such that `G - F` is `b`-compatible. -/
def IsBCompatibleBond (G : Graph α β) [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (F : Finset E(G)) : Prop :=
  G.IsBond (toEdgeSet G F) ∧ IsBCompatibleSub G b F

theorem isBCompatibleBond_def [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (b : V(G) → A) (F : Finset E(G)) :
    IsBCompatibleBond G b F ↔ G.IsBond (toEdgeSet G F) ∧ IsBCompatibleSub G b F := Iff.rfl

@[simp] theorem isBCompatibleBond_zero_iff [Finite V(G)] {A : Type w} [AddCommMonoid A]
    (F : Finset E(G)) :
    IsBCompatibleBond G (0 : V(G) → A) F ↔ G.IsBond (toEdgeSet G F) := by
  simp [IsBCompatibleBond]

/-- A broken bond of `G` with respect to a linear order on `E(G)`: obtained from a bond of `G` by
deleting its maximal edge. -/
def IsBrokenBond (G : Graph α β) [LinearOrder E(G)] (B : Finset E(G)) : Prop :=
  ∃ (F : Finset E(G)) (e : E(G)),
    G.IsBond (toEdgeSet G F) ∧ e ∈ F ∧ (∀ x ∈ F, x ≤ e) ∧ B = F.erase e

theorem isBrokenBond_def (G : Graph α β) [LinearOrder E(G)] (B : Finset E(G)) :
    IsBrokenBond G B ↔
      ∃ (F : Finset E(G)) (e : E(G)),
        G.IsBond (toEdgeSet G F) ∧ e ∈ F ∧ (∀ x ∈ F, x ≤ e) ∧ B = F.erase e := Iff.rfl

/-- A `b`-compatible broken bond of `G` with respect to a linear order on `E(G)`: obtained from a
`b`-compatible bond of `G` by deleting its maximal edge. -/
def IsBCompatibleBrokenBond (G : Graph α β) [Finite V(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommMonoid A] (b : V(G) → A) (B : Finset E(G)) : Prop :=
  ∃ (F : Finset E(G)) (e : E(G)),
    IsBCompatibleBond G b F ∧ e ∈ F ∧ (∀ x ∈ F, x ≤ e) ∧ B = F.erase e

theorem isBCompatibleBrokenBond_def [Finite V(G)] [LinearOrder E(G)] {A : Type w}
    [AddCommMonoid A] (b : V(G) → A) (B : Finset E(G)) :
    IsBCompatibleBrokenBond G b B ↔
      ∃ (F : Finset E(G)) (e : E(G)),
        IsBCompatibleBond G b F ∧ e ∈ F ∧ (∀ x ∈ F, x ≤ e) ∧ B = F.erase e := Iff.rfl

@[simp] theorem isBCompatibleBrokenBond_zero_iff [Finite V(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommMonoid A] (B : Finset E(G)) :
    IsBCompatibleBrokenBond G (0 : V(G) → A) B ↔ IsBrokenBond G B := by
  simp [IsBCompatibleBrokenBond, IsBrokenBond]

/-- Number `a_i(G, b)` of `i`-edge subsets `S ⊆ E(G)` such that `G - S` is `b`-compatible and `S`
contains no `b`-compatible broken bonds with respect to the linear order on `E(G)`. -/
noncomputable def nbbCount (G : Graph α β) [Finite V(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommMonoid A] (b : V(G) → A) (i : ℕ) : ℕ :=
  Nat.card {S : Finset E(G) //
    S.card = i ∧ IsBCompatibleSub G b S ∧ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S}

theorem nbbCount_def (G : Graph α β) [Finite V(G)] [LinearOrder E(G)]
    {A : Type w} [AddCommMonoid A] (b : V(G) → A) (i : ℕ) :
    nbbCount G b i = Nat.card {S : Finset E(G) //
      S.card = i ∧ IsBCompatibleSub G b S ∧ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S} := by
  unfold nbbCount; rfl

theorem nbbCount_eq_card_filter (G : Graph α β) [Fintype E(G)] [Finite V(G)]
    [LinearOrder E(G)] {A : Type w} [AddCommMonoid A] (b : V(G) → A) (i : ℕ)
    [DecidablePred fun S : Finset E(G) ↦
      S.card = i ∧ IsBCompatibleSub G b S ∧ ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S] :
    nbbCount G b i =
      (Finset.univ.filter fun S : Finset E(G) ↦
        S.card = i ∧ IsBCompatibleSub G b S ∧
          ∀ B, IsBCompatibleBrokenBond G b B → ¬ B ⊆ S).card := by
  classical
  rw [nbbCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of `i`-edge subsets `S ⊆ E(G)` containing no broken bonds (the `b = 0` specialization of
`nbbCount`). -/
noncomputable def brokenBondFreeCount (G : Graph α β) [LinearOrder E(G)] (i : ℕ) : ℕ :=
  Nat.card {S : Finset E(G) // S.card = i ∧ ∀ B, IsBrokenBond G B → ¬ B ⊆ S}

theorem brokenBondFreeCount_def (G : Graph α β) [LinearOrder E(G)] (i : ℕ) :
    brokenBondFreeCount G i =
      Nat.card {S : Finset E(G) // S.card = i ∧ ∀ B, IsBrokenBond G B → ¬ B ⊆ S} := by
  unfold brokenBondFreeCount; rfl

@[simp] theorem nbbCount_zero (G : Graph α β) [Finite V(G)] [LinearOrder E(G)]
    (A : Type w) [AddCommMonoid A] (i : ℕ) :
    nbbCount G (0 : V(G) → A) i = brokenBondFreeCount G i := by
  simp [nbbCount, brokenBondFreeCount]

end BondsAndGroupConnectivity

end Papers.arxiv_2409_09634
