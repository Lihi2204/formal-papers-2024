module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.Operations

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# $\ell$-Augmented Basis Number and 2-Terminal Edge Replacement

This module formalizes $\ell$-augmented basis numbers and 2-terminal edge replacement for
`arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Section 3) under standard Lean axioms:

* **$\ell$-augmented basis numbers**: `multigraphPathFamilyCharge`, `IsAugmentedMultigraphKBasis`,
  `augmentedMultigraphBasisNumber`, `augmentedMultigraphBasisNumber_le_add`,
  `simplePathFamilyCharge`, `IsAugmentedKBasis`, `augmentedBasisNumber`,
  `augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph`, and
  `augmentedBasisNumber_le_add`.
* **2-terminal edge replacement**: `replaceEmbedRight`, `replaceMultigraphEdge`,
  `exists_isMultigraphKBasis_replaceMultigraphEdge`,
  `multigraphBasisNumber_replaceMultigraphEdge_le`, `replaceSimpleEdge`, `replaceSimpleEdgeIso`,
  `exists_isKBasis_replaceSimpleEdge`, and `basisNumber_replaceSimpleEdge_le`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 3):

* $\ell$-augmented basis number (L488): `IsAugmentedMultigraphKBasis`,
  `augmentedMultigraphBasisNumber`, `augmentedMultigraphBasisNumber_le_add`, `IsAugmentedKBasis`,
  `augmentedBasisNumber`, `augmentedBasisNumber_le_add`.
* `\label{blowup}` (Proposition 3.3, L489–530): `replaceMultigraphEdge`,
  `exists_isMultigraphKBasis_replaceMultigraphEdge`,
  `multigraphBasisNumber_replaceMultigraphEdge_le`, `replaceSimpleEdge`,
  `exists_isKBasis_replaceSimpleEdge`, `basisNumber_replaceSimpleEdge_le`.

-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

/-! ### 1. $\ell$-Augmented Basis Number (Multigraphs and Simple Graphs) -/

section AugmentedBasisNumber

variable {α β : Type*}

/-- Number of paths in a `Fin ℓ`-indexed family `P` of `s`-`t` walks in `H` using edge `f`
(allowing repeated paths). -/
noncomputable def multigraphPathFamilyCharge {H : Graph α β} {s t : α} {ℓ : ℕ}
    (P : Fin ℓ → H.Walk s t) (f : E(H)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin ℓ ↦ multigraphWalkChain (P i) f ≠ 0).card

/-- Explicit cardinality characterization of `multigraphPathFamilyCharge`. -/
theorem multigraphPathFamilyCharge_def {H : Graph α β} {s t : α} {ℓ : ℕ}
    (P : Fin ℓ → H.Walk s t) (f : E(H)) [DecidablePred fun i : Fin ℓ ↦
      multigraphWalkChain (P i) f ≠ 0] :
    multigraphPathFamilyCharge P f =
      (Finset.univ.filter fun i : Fin ℓ ↦ multigraphWalkChain (P i) f ≠ 0).card := by
  classical
  unfold multigraphPathFamilyCharge
  congr 1
  ext i
  simp

/-- Every edge has path-family charge at most `ℓ`. -/
theorem multigraphPathFamilyCharge_le {H : Graph α β} {s t : α} {ℓ : ℕ}
    (P : Fin ℓ → H.Walk s t) (f : E(H)) :
    multigraphPathFamilyCharge P f ≤ ℓ := by
  classical
  rw [multigraphPathFamilyCharge_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- On a path family (`∀ i, (P i).IsPath`), `multigraphPathFamilyCharge P f` counts indices `i`
whose path edge list contains `f.1`. -/
theorem multigraphPathFamilyCharge_eq_card_mem_edges {H : Graph α β} [DecidableEq β]
    {s t : α} {ℓ : ℕ} {P : Fin ℓ → H.Walk s t} (hP : ∀ i, (P i).IsPath) (f : E(H)) :
    multigraphPathFamilyCharge P f =
      (Finset.univ.filter fun i : Fin ℓ ↦ f.1 ∈ (P i).edges).card := by
  classical
  rw [multigraphPathFamilyCharge_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    multigraphWalkChain_apply_of_isTrail (hP i).isTrail]
  by_cases hf : f.1 ∈ (P i).edges <;> simp [hf]

/-- A cycle basis `B` of `H` together with a `Fin ℓ`-indexed family `P` of `s`-`t` simple paths in
`H` forms an **$\ell$-augmented `k`-basis** of `(H, s, t)` if every edge `f : E(H)` has total
charge `multigraphCharge B f + multigraphPathFamilyCharge P f ≤ k`. -/
@[expose]
def IsAugmentedMultigraphKBasis (H : Graph α β) [Finite E(H)] (s t : α) (ℓ k : ℕ)
    (B : Finset (multigraphCycleSpace H)) (P : Fin ℓ → H.Walk s t) : Prop :=
  IsMultigraphCycleBasis H B ∧ (∀ i : Fin ℓ, (P i).IsPath) ∧
    ∀ f : E(H), multigraphCharge B f + multigraphPathFamilyCharge P f ≤ k

theorem isAugmentedMultigraphKBasis_iff {H : Graph α β} [Finite E(H)] {s t : α} {ℓ k : ℕ}
    {B : Finset (multigraphCycleSpace H)} {P : Fin ℓ → H.Walk s t} :
    IsAugmentedMultigraphKBasis H s t ℓ k B P ↔
      IsMultigraphCycleBasis H B ∧ (∀ i : Fin ℓ, (P i).IsPath) ∧
        ∀ f : E(H), multigraphCharge B f + multigraphPathFamilyCharge P f ≤ k :=
  Iff.rfl

/-- The **$\ell$-augmented basis number** of a multigraph `H` with terminals `s, t`. -/
noncomputable def augmentedMultigraphBasisNumber (H : Graph α β) [Finite E(H)] (s t : α)
    (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (B : Finset (multigraphCycleSpace H)) (P : Fin ℓ → H.Walk s t),
    IsAugmentedMultigraphKBasis H s t ℓ k B P}

/-- When `s` and `t` are reachable in a finite multigraph `H`, the set of achievable
$\ell$-augmented charges is nonempty (with upper witness `multigraphBasisNumber H + ℓ`). -/
theorem exists_isAugmentedMultigraphKBasis_add {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {s t : α} (hreach : H.Reachable s t) (ℓ : ℕ) :
    ∃ (B : Finset (multigraphCycleSpace H)) (P : Fin ℓ → H.Walk s t),
      IsAugmentedMultigraphKBasis H s t ℓ (multigraphBasisNumber H + ℓ) B P := by
  obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber H
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  exact ⟨B, fun _ ↦ p, hB.1, fun _ ↦ hp, fun f ↦
    Nat.add_le_add (hB.2 f) (multigraphPathFamilyCharge_le _ f)⟩

/-- Whenever `H.Reachable s t`, there exists an $\ell$-augmented basis achieving
`augmentedMultigraphBasisNumber H s t ℓ`. -/
theorem exists_isAugmentedMultigraphKBasis_augmentedMultigraphBasisNumber {H : Graph α β}
    [Finite V(H)] [Finite E(H)] {s t : α} (hreach : H.Reachable s t) (ℓ : ℕ) :
    ∃ (B : Finset (multigraphCycleSpace H)) (P : Fin ℓ → H.Walk s t),
      IsAugmentedMultigraphKBasis H s t ℓ (augmentedMultigraphBasisNumber H s t ℓ) B P :=
  Nat.sInf_mem (s := {k : ℕ | ∃ (B : Finset (multigraphCycleSpace H)) (P : Fin ℓ → H.Walk s t),
    IsAugmentedMultigraphKBasis H s t ℓ k B P})
    ⟨multigraphBasisNumber H + ℓ, exists_isAugmentedMultigraphKBasis_add hreach ℓ⟩

/-- Any $\ell$-augmented `k`-basis certifies `augmentedMultigraphBasisNumber H s t ℓ ≤ k`. -/
theorem augmentedMultigraphBasisNumber_le_of_isAugmented {H : Graph α β} [Finite E(H)]
    {s t : α} {ℓ k : ℕ} {B : Finset (multigraphCycleSpace H)} {P : Fin ℓ → H.Walk s t}
    (h : IsAugmentedMultigraphKBasis H s t ℓ k B P) :
    augmentedMultigraphBasisNumber H s t ℓ ≤ k :=
  Nat.sInf_le ⟨B, P, h⟩

/-- Trivial upper bound `augmentedMultigraphBasisNumber H s t ℓ ≤ multigraphBasisNumber H + ℓ`
when `H.Reachable s t`. -/
theorem augmentedMultigraphBasisNumber_le_add {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {s t : α} (hreach : H.Reachable s t) (ℓ : ℕ) :
    augmentedMultigraphBasisNumber H s t ℓ ≤ multigraphBasisNumber H + ℓ := by
  obtain ⟨B, P, h⟩ := exists_isAugmentedMultigraphKBasis_add hreach ℓ
  exact augmentedMultigraphBasisNumber_le_of_isAugmented h

/-- Path-family charge of an edge `e : H.edgeFinset` with respect to a `Fin ℓ`-indexed family of
`s`-`t` walks in a simple graph `H`. -/
def simplePathFamilyCharge {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [Fintype H.edgeSet] {s t : V} {ℓ : ℕ} (P : Fin ℓ → H.Walk s t) (e : H.edgeFinset) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ ↦ e.1 ∈ (P i).edges).card

/-- A cycle basis `B` of a simple graph `H` together with `ℓ` (not necessarily distinct) `s`-`t`
simple paths `P` forms an **$\ell$-augmented `k`-basis** of `(H, s, t)`. -/
@[expose]
def IsAugmentedKBasis {V : Type*} [DecidableEq V] (H : SimpleGraph V) [Fintype H.edgeSet]
    (s t : V) (ℓ k : ℕ) (B : Finset H.cycleSpace) (P : Fin ℓ → H.Walk s t) : Prop :=
  IsCycleBasis H B ∧ (∀ i : Fin ℓ, (P i).IsPath) ∧
    ∀ e : H.edgeFinset, edgeCharge B e + simplePathFamilyCharge P e ≤ k

theorem isAugmentedKBasis_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [Fintype H.edgeSet] {s t : V} {ℓ k : ℕ} {B : Finset H.cycleSpace} {P : Fin ℓ → H.Walk s t} :
    IsAugmentedKBasis H s t ℓ k B P ↔
      IsCycleBasis H B ∧ (∀ i : Fin ℓ, (P i).IsPath) ∧
        ∀ e : H.edgeFinset, edgeCharge B e + simplePathFamilyCharge P e ≤ k :=
  Iff.rfl

/-- The **$\ell$-augmented basis number** of a finite simple graph `H` with terminals `s, t`. -/
noncomputable def augmentedBasisNumber {V : Type*} [Finite V] (H : SimpleGraph V) (s t : V)
    (ℓ : ℕ) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact sInf {k : ℕ | ∃ (B : Finset H.cycleSpace) (P : Fin ℓ → H.Walk s t),
    IsAugmentedKBasis H s t ℓ k B P}

private lemma isAugmentedKBasis_toMultigraph {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [Fintype H.edgeSet] {s t : V} {ℓ k : ℕ}
    {B : Finset H.cycleSpace} {P : Fin ℓ → H.Walk s t}
    (h : IsAugmentedKBasis H s t ℓ k B P) :
    IsAugmentedMultigraphKBasis (Graph.ofSimpleGraph H) s t ℓ k
      (B.map (cycleSpaceOfSimpleGraphEquiv H).toEquiv.toEmbedding)
      (fun i ↦ (P i).toGraph) := by
  classical
  have hB' : IsMultigraphCycleBasis (Graph.ofSimpleGraph H)
      (B.map (cycleSpaceOfSimpleGraphEquiv H).toEquiv.toEmbedding) :=
    ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph H B.card B).mp
      ⟨h.1, fun _ ↦ Finset.card_filter_le _ _⟩).1
  have hP' : ∀ i, ((P i).toGraph).IsPath := fun i ↦
    (SimpleGraph.Walk.isPath_toGraph_iff (P i)).mpr (h.2.1 i)
  refine ⟨hB', hP', fun f ↦ ?_⟩
  let e : H.edgeFinset := ⟨f.1, H.mem_edgeFinset.mpr f.2⟩
  rw [multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv H B e,
    multigraphPathFamilyCharge_eq_card_mem_edges hP' f]
  simpa [SimpleGraph.Walk.edges_toGraph, simplePathFamilyCharge, e] using h.2.2 e

/-- Exact agreement between `augmentedBasisNumber H s t ℓ` on a finite simple graph and
`augmentedMultigraphBasisNumber (Graph.ofSimpleGraph H) s t ℓ`. -/
theorem augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph {V : Type*}
    [Finite V] (H : SimpleGraph V) (s t : V) (ℓ : ℕ) :
    augmentedBasisNumber H s t ℓ =
      augmentedMultigraphBasisNumber (Graph.ofSimpleGraph H) s t ℓ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change sInf {k : ℕ | ∃ (B : Finset (@SimpleGraph.cycleSpace V _ H _)) (P : Fin ℓ → H.Walk s t),
      @IsAugmentedKBasis V _ H _ s t ℓ k B P} =
    sInf {k : ℕ | ∃ B' P', IsAugmentedMultigraphKBasis (Graph.ofSimpleGraph H) s t ℓ k B' P'}
  congr 1; ext k; simp only [mem_ofPred_eq]
  let L := cycleSpaceOfSimpleGraphEquiv H
  constructor
  · rintro ⟨B, P, h⟩; exact ⟨_, _, isAugmentedKBasis_toMultigraph h⟩
  · rintro ⟨B', P', hB', hP', hch⟩
    let B : Finset H.cycleSpace := B'.map L.symm.toEquiv.toEmbedding
    let P : Fin ℓ → H.Walk s t := fun i ↦ (P' i).toSimpleGraph
    have hBmap : B.map L.toEquiv.toEmbedding = B' := by
      ext c
      simp only [B, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
        fun hc ↦ ⟨L.symm c, ⟨c, hc, rfl⟩, L.apply_symm_apply c⟩⟩
    have hB : IsCycleBasis H B :=
      ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph H B'.card B).mpr
        (hBmap.symm ▸ ⟨hB', fun _ ↦ Finset.card_filter_le _ _⟩)).1
    have hP : ∀ i, (P i).IsPath := fun i ↦ (Graph.Walk.isPath_toSimpleGraph_iff (P' i)).mpr (hP' i)
    refine ⟨B, P, hB, hP, fun e ↦ ?_⟩
    let f : E(Graph.ofSimpleGraph H) := ⟨e.1, H.mem_edgeFinset.mp e.2⟩
    have hchB : edgeCharge B e = multigraphCharge B' f := by
      rw [← multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv H B e, hBmap]
    have hchP : simplePathFamilyCharge P e = multigraphPathFamilyCharge P' f := by
      rw [multigraphPathFamilyCharge_eq_card_mem_edges hP' f]
      simp only [P, Graph.Walk.edges_toSimpleGraph, simplePathFamilyCharge, f]
    rw [hchB, hchP]; exact hch f

/-- Trivial upper bound `augmentedBasisNumber H s t ℓ ≤ basisNumber H + ℓ` when `H.Reachable s t`.
-/
theorem augmentedBasisNumber_le_add {V : Type*} [Finite V] {H : SimpleGraph V} {s t : V}
    (hreach : H.Reachable s t) (ℓ : ℕ) :
    augmentedBasisNumber H s t ℓ ≤ basisNumber H + ℓ := by
  rw [augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph,
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph]
  exact augmentedMultigraphBasisNumber_le_add
    ((SimpleGraph.reachable_ofSimpleGraph_iff H s t).mpr hreach) ℓ

end AugmentedBasisNumber

/-! ### 2. 2-Terminal Edge Replacement and Proposition 3.3 -/

section EdgeReplacement

variable {αG βG αH βH : Type*}

/-- Vertex embedding of `αH` into `αG ⊕ {w : αH // w ≠ s ∧ w ≠ t}` identifying `s ↦ Sum.inl u`
and `t ↦ Sum.inl v`, and sending all other vertices of `H` to `Sum.inr ⟨w, _⟩`. -/
@[expose]
noncomputable def replaceEmbedRight (u v : αG) (s t : αH) (w : αH) :
    αG ⊕ {z : αH // z ≠ s ∧ z ≠ t} := by
  classical
  exact if hws : w = s then Sum.inl u
    else if hwt : w = t then Sum.inl v
    else Sum.inr ⟨w, hws, hwt⟩

@[simp]
theorem replaceEmbedRight_left (u v : αG) (s t : αH) :
    replaceEmbedRight u v s t s = Sum.inl u := by
  classical
  unfold replaceEmbedRight
  simp

@[simp]
theorem replaceEmbedRight_right (u v : αG) {s t : αH} (hst : s ≠ t) :
    replaceEmbedRight u v s t t = Sum.inl v := by
  classical
  unfold replaceEmbedRight
  simp [Ne.symm hst]

theorem replaceEmbedRight_of_ne (u v : αG) {s t w : αH} (hws : w ≠ s) (hwt : w ≠ t) :
    replaceEmbedRight u v s t w = Sum.inr ⟨w, hws, hwt⟩ := by
  classical
  unfold replaceEmbedRight
  simp [hws, hwt]

/-- When `u ≠ v` and `s ≠ t`, `replaceEmbedRight u v s t` is injective. -/
theorem replaceEmbedRight_injective {u v : αG} {s t : αH} (huv : u ≠ v) (hst : s ≠ t) :
    Injective (replaceEmbedRight u v s t) := by
  intro w₁ w₂ hEq
  by_cases h₁s : w₁ = s
  · rw [h₁s, replaceEmbedRight_left] at hEq
    by_cases h₂s : w₂ = s
    · exact h₁s.trans h₂s.symm
    · by_cases h₂t : w₂ = t
      · rw [h₂t, replaceEmbedRight_right u v hst] at hEq
        exact (huv (Sum.inl_injective hEq)).elim
      · rw [replaceEmbedRight_of_ne u v h₂s h₂t] at hEq; exact nomatch hEq
  · by_cases h₁t : w₁ = t
    · rw [h₁t, replaceEmbedRight_right u v hst] at hEq
      by_cases h₂s : w₂ = s
      · rw [h₂s, replaceEmbedRight_left] at hEq
        exact (huv (Sum.inl_injective hEq).symm).elim
      · by_cases h₂t : w₂ = t
        · exact h₁t.trans h₂t.symm
        · rw [replaceEmbedRight_of_ne u v h₂s h₂t] at hEq; exact nomatch hEq
    · rw [replaceEmbedRight_of_ne u v h₁s h₁t] at hEq
      by_cases h₂s : w₂ = s
      · rw [h₂s, replaceEmbedRight_left] at hEq; exact nomatch hEq
      · by_cases h₂t : w₂ = t
        · rw [h₂t, replaceEmbedRight_right u v hst] at hEq; exact nomatch hEq
        · rw [replaceEmbedRight_of_ne u v h₂s h₂t] at hEq
          exact congrArg Subtype.val (Sum.inr_injective hEq)

/-- Multigraph obtained from `G` by deleting edge `e` (linking `u` and `v`) and replacing it by
`H` with terminals `s, t` identified with `u, v` respectively. -/
@[expose]
noncomputable def replaceMultigraphEdge (G : Graph αG βG) (e : βG) (u v : αG)
    (H : Graph αH βH) (s t : αH) :
    Graph (αG ⊕ {z : αH // z ≠ s ∧ z ≠ t}) (βG ⊕ βH) where
  vertexSet := (Sum.inl '' V(G)) ∪ (replaceEmbedRight u v s t '' V(H))
  edgeSet := (Sum.inl '' (E(G) \ {e})) ∪ (Sum.inr '' E(H))
  IsLink
    | .inl g, .inl a, .inl b => g ≠ e ∧ G.IsLink g a b
    | .inl _, _, _ => False
    | .inr f, x, y => ∃ a b : αH, H.IsLink f a b ∧
        replaceEmbedRight u v s t a = x ∧ replaceEmbedRight u v s t b = y
  isLink_symm
    | .inl _, _ =>
        ⟨by rintro (_ | _) (_ | _) h <;> first | exact False.elim h | exact ⟨h.1, h.2.symm⟩⟩
    | .inr _, _ => ⟨fun _ _ ⟨a, b, hab, ha, hb⟩ ↦ ⟨b, a, hab.symm, hb, ha⟩⟩
  eq_or_eq_of_isLink_of_isLink
    | .inl _, .inl _, .inl _, .inl _, .inl _, h1, h2 =>
        (h1.2.left_eq_or_eq h2.2).imp (congrArg Sum.inl) (congrArg Sum.inl)
    | .inl _, .inl _, .inl _, .inr _, _, _, h2 => False.elim h2
    | .inl _, .inl _, .inl _, .inl _, .inr _, _, h2 => False.elim h2
    | .inl _, .inl _, .inr _, _, _, h1, _ => False.elim h1
    | .inl _, .inr _, _, _, _, h1, _ => False.elim h1
    | .inr _, _, _, _, _, ⟨a1, b1, h1, ha1, hb1⟩, ⟨a2, b2, h2, ha2, hb2⟩ => by
        subst ha1 hb1 ha2 hb2
        rcases h1.left_eq_or_eq h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  edge_mem_iff_exists_isLink
    | .inl g => by
        simp only [mem_union, mem_image, mem_sdiff, mem_singleton_iff, Sum.inl.injEq,
          exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · rintro ⟨hg, hge⟩
          obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hg
          exact ⟨Sum.inl a, Sum.inl b, hge, hab⟩
        · rintro ⟨_ | a, _ | b, h⟩
          · exact ⟨h.2.edge_mem, h.1⟩
          · exact False.elim h
          · exact False.elim h
          · exact False.elim h
    | .inr f => by
        simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
          Sum.inr.injEq, exists_eq_right]
        constructor
        · intro hf
          obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet hf
          exact ⟨replaceEmbedRight u v s t a, replaceEmbedRight u v s t b, a, b, hab, rfl, rfl⟩
        · rintro ⟨_, _, _, _, hab, _, _⟩
          exact hab.edge_mem
  left_mem_of_isLink
    | .inl _, .inl _, .inl _, h => Or.inl (mem_image_of_mem _ h.2.left_mem)
    | .inl _, .inl _, .inr _, h => False.elim h
    | .inl _, .inr _, _, h => False.elim h
    | .inr _, _, _, ⟨a, _, hab, ha, _⟩ => Or.inr ⟨a, hab.left_mem, ha⟩

@[simp]
theorem vertexSet_replaceMultigraphEdge (G : Graph αG βG) (e : βG) (u v : αG)
    (H : Graph αH βH) (s t : αH) :
    V(replaceMultigraphEdge G e u v H s t) =
      (Sum.inl '' V(G)) ∪ (replaceEmbedRight u v s t '' V(H)) := rfl

@[simp]
theorem edgeSet_replaceMultigraphEdge (G : Graph αG βG) (e : βG) (u v : αG)
    (H : Graph αH βH) (s t : αH) :
    E(replaceMultigraphEdge G e u v H s t) =
      (Sum.inl '' (E(G) \ {e})) ∪ (Sum.inr '' E(H)) := rfl

/-- Finiteness of `V(replaceMultigraphEdge G e u v H s t)`. -/
instance instFiniteVertexSetReplaceMultigraphEdge (G : Graph αG βG) [Finite V(G)]
    (e : βG) (u v : αG) (H : Graph αH βH) [Finite V(H)] (s t : αH) :
    Finite V(replaceMultigraphEdge G e u v H s t) := by
  rw [vertexSet_replaceMultigraphEdge]
  exact (((Set.toFinite V(G)).image _).union ((Set.toFinite V(H)).image _)).to_subtype

/-- Finiteness of `E(replaceMultigraphEdge G e u v H s t)`. -/
instance instFiniteEdgeSetReplaceMultigraphEdge (G : Graph αG βG) [Finite E(G)]
    (e : βG) (u v : αG) (H : Graph αH βH) [Finite E(H)] (s t : αH) :
    Finite E(replaceMultigraphEdge G e u v H s t) := by
  rw [edgeSet_replaceMultigraphEdge]
  exact ((((Set.toFinite E(G)).subset sdiff_subset).image _).union
    ((Set.toFinite E(H)).image _)).to_subtype

private lemma replaceEdge_inl_spec {G : Graph αG βG} {e : βG} {u v : αG}
    {H : Graph αH βH} {s t : αH} {g : βG}
    (h : Sum.inl g ∈ E(replaceMultigraphEdge G e u v H s t)) : g ∈ E(G) ∧ g ≠ e := by
  rw [edgeSet_replaceMultigraphEdge] at h
  rcases h with ⟨_, hg, hEq⟩ | ⟨_, _, hEq⟩
  · exact Sum.inl_injective hEq ▸ hg
  · exact nomatch hEq

private lemma replaceEdge_inr_spec {G : Graph αG βG} {e : βG} {u v : αG}
    {H : Graph αH βH} {s t : αH} {f : βH}
    (h : Sum.inr f ∈ E(replaceMultigraphEdge G e u v H s t)) : f ∈ E(H) := by
  rw [edgeSet_replaceMultigraphEdge] at h
  rcases h with ⟨_, _, hEq⟩ | ⟨_, hf, hEq⟩
  · exact nomatch hEq
  · exact Sum.inr_injective hEq ▸ hf

private lemma handshake_sum_multigraphBoundary (H : Graph αH βH) [Fintype V(H)] [Finite E(H)]
    (c : E(H) → ZMod 2) :
    ∑ v : V(H), multigraphBoundary H c v = 0 := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  simp_rw [multigraphBoundary_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
  by_cases hxy_eq : x = y
  · subst hxy_eq
    have hloop : H.IsLoopAt e.1 x := Graph.isLink_self_iff.mp hxy
    exact Finset.sum_eq_zero fun v _ ↦ by simp [hloop.not_isNonloopAt v.1]
  · let xV : V(H) := ⟨x, hxy.left_mem⟩
    let yV : V(H) := ⟨y, hxy.right_mem⟩
    have hne : xV ≠ yV := fun h ↦ hxy_eq (congrArg Subtype.val h)
    have hnl : ∀ v : V(H), H.IsNonloopAt e.1 v.1 ↔ v = xV ∨ v = yV := fun v ↦
      ⟨fun h ↦ (h.inc.eq_or_eq_of_isLink hxy).imp Subtype.ext Subtype.ext, by
        rintro (rfl | rfl)
        · exact ⟨y, Ne.symm hxy_eq, hxy⟩
        · exact ⟨x, hxy_eq, hxy.symm⟩⟩
    have hfilt : (∑ v : V(H), if H.IsNonloopAt e.1 v.1 then c e else 0) =
        ∑ v ∈ ({xV, yV} : Finset V(H)), c e := by
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (fun v : V(H) ↦ H.IsNonloopAt e.1 v.1) = {xV, yV} := by
        ext v; simp [hnl v]
      rw [hset]
    rw [hfilt, Finset.sum_pair hne, CharTwo.add_self_eq_zero]

private lemma replaceMultigraphEdge_isNonloopAt_inl (G : Graph αG βG) (e : βG) (u v : αG)
    (H : Graph αH βH) (s t : αH) (g : βG) (x : αG ⊕ {z : αH // z ≠ s ∧ z ≠ t}) :
    (replaceMultigraphEdge G e u v H s t).IsNonloopAt (Sum.inl g) x ↔
      ∃ a : αG, x = Sum.inl a ∧ g ≠ e ∧ G.IsNonloopAt g a := by
  constructor
  · rintro ⟨y, hyx, hlink⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => exact ⟨a, rfl, hlink.1, b, fun hba ↦ hyx (congrArg Sum.inl hba), hlink.2⟩
      | inr _ => exact False.elim hlink
    | inr _ => exact False.elim hlink
  · rintro ⟨a, rfl, hge, b, hba, hab⟩
    exact ⟨Sum.inl b, fun h ↦ hba (Sum.inl_injective h), hge, hab⟩

private lemma replaceMultigraphEdge_isNonloopAt_inr {G : Graph αG βG} {e : βG} {u v : αG}
    {H : Graph αH βH} {s t : αH} (huv : u ≠ v) (hst : s ≠ t) (f : βH)
    (x : αG ⊕ {z : αH // z ≠ s ∧ z ≠ t}) :
    (replaceMultigraphEdge G e u v H s t).IsNonloopAt (Sum.inr f) x ↔
      ∃ a : αH, replaceEmbedRight u v s t a = x ∧ H.IsNonloopAt f a := by
  constructor
  · rintro ⟨y, hyx, a, b, hab, rfl, rfl⟩
    exact ⟨a, rfl, b, fun h ↦ hyx (congrArg (replaceEmbedRight u v s t) h), hab⟩
  · rintro ⟨a, rfl, b, hba, hab⟩
    exact ⟨replaceEmbedRight u v s t b,
      fun h ↦ hba (replaceEmbedRight_injective huv hst h), a, b, hab, rfl, rfl⟩

/-- Combine a chain `cG` (with `cG e = 0`) and a chain `cH` into an edge chain on
`replaceMultigraphEdge G e u v H s t`. -/
private noncomputable def replaceCombineChain {G : Graph αG βG} {e : βG} {u v : αG}
    {H : Graph αH βH} {s t : αH} (cG : E(G) → ZMod 2) (cH : E(H) → ZMod 2) :
    E(replaceMultigraphEdge G e u v H s t) → ZMod 2
  | ⟨.inl g, hd⟩ => cG ⟨g, (replaceEdge_inl_spec hd).1⟩
  | ⟨.inr f, hd⟩ => cH ⟨f, replaceEdge_inr_spec hd⟩

/-- Boundary decomposition on `M = replaceMultigraphEdge G e u v H s t`. -/
private lemma multigraphBoundary_replaceMultigraphEdge {G : Graph αG βG} [Finite E(G)]
    [DecidableEq αG] [DecidablePred (· ∈ V(G))] {e : βG} {u v : αG}
    {H : Graph αH βH} [Finite E(H)] [DecidablePred (· ∈ V(H))] {s t : αH}
    (hlink : G.IsLink e u v) (huv : u ≠ v) (hs : s ∈ V(H)) (ht : t ∈ V(H)) (hst : s ≠ t)
    (cG : E(G) → ZMod 2) (hcGe : cG ⟨e, hlink.edge_mem⟩ = 0) (cH : E(H) → ZMod 2)
    (x : V(replaceMultigraphEdge G e u v H s t)) :
    multigraphBoundary (replaceMultigraphEdge G e u v H s t)
      (replaceCombineChain (G := G) (e := e) (u := u) (v := v) (H := H) (s := s) (t := t) cG cH) x =
      (match x.1 with
      | .inl a =>
          (if ha : a ∈ V(G) then multigraphBoundary G cG ⟨a, ha⟩ else 0) +
          (if a = u then multigraphBoundary H cH ⟨s, hs⟩
            else if a = v then multigraphBoundary H cH ⟨t, ht⟩ else 0)
      | .inr z =>
          if hz : z.1 ∈ V(H) then multigraphBoundary H cH ⟨z.1, hz⟩ else 0) := by
  classical
  let M := replaceMultigraphEdge G e u v H s t
  let cM := replaceCombineChain (G := G) (e := e) (u := u) (v := v) (H := H) (s := s) (t := t) cG cH
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype E(M) := Fintype.ofFinite E(M)
  rw [multigraphBoundary_apply]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(M))
    (fun d : E(M) ↦ d.1.isLeft) (fun d : E(M) ↦ if M.IsNonloopAt d.1 x.1 then cM d else 0)
  rw [← hsplit]
  have hL : (∑ d ∈ Finset.univ.filter (fun d : E(M) ↦ d.1.isLeft),
      if M.IsNonloopAt d.1 x.1 then cM d else 0) =
      match x.1 with
      | .inl a => if ha : a ∈ V(G) then multigraphBoundary G cG ⟨a, ha⟩ else 0
      | .inr _ => 0 := by
    cases hx : x.1 with
    | inr z =>
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rcases d with ⟨g | _, _⟩
      · have hnot : ¬ M.IsNonloopAt (Sum.inl g) (Sum.inr z) := by
          rw [replaceMultigraphEdge_isNonloopAt_inl]; rintro ⟨_, hEq, _⟩; exact nomatch hEq
        simp [hnot]
      · simp at hd
    | inl a =>
      by_cases ha : a ∈ V(G)
      · simp only [ha, ↓reduceDIte]
        rw [multigraphBoundary_apply]
        have hdrop : (∑ g : E(G), if G.IsNonloopAt g.1 a then cG g else 0) =
            ∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ g.1 ≠ e),
              if G.IsNonloopAt g.1 a then cG g else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G))
            (fun g : E(G) ↦ g.1 ≠ e)]
          have h0 : (∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ ¬ g.1 ≠ e),
              if G.IsNonloopAt g.1 a then cG g else 0) = 0 :=
            Finset.sum_eq_zero fun g hg ↦ by
              have hge : g = ⟨e, hlink.edge_mem⟩ :=
                Subtype.ext (not_not.mp (Finset.mem_filter.mp hg).2)
              rw [hge, hcGe]; split_ifs <;> rfl
          rw [h0, add_zero]
        rw [hdrop]
        refine Finset.sum_bij (fun d hd ↦
          match d with
          | ⟨.inl g, hdm⟩ => ⟨g, (replaceEdge_inl_spec hdm).1⟩
          | ⟨.inr _, _⟩ => absurd (Finset.mem_filter.mp hd).2 (by simp))
          (fun d hd ↦ by
            rcases d with ⟨g | _, hdm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (replaceEdge_inl_spec hdm).2⟩
            · exact absurd (Finset.mem_filter.mp hd).2 (by simp))
          (fun d₁ hd₁ d₂ hd₂ hEq ↦ by
            rcases d₁ with ⟨g₁ | _, _⟩ <;> rcases d₂ with ⟨g₂ | _, _⟩
            · exact Subtype.ext (congrArg Sum.inl (congrArg (fun z : E(G) ↦ z.1) hEq))
            · exact absurd (Finset.mem_filter.mp hd₂).2 (by simp)
            · exact absurd (Finset.mem_filter.mp hd₁).2 (by simp)
            · exact absurd (Finset.mem_filter.mp hd₁).2 (by simp))
          (fun g hg ↦ ⟨⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, (Finset.mem_filter.mp hg).2⟩, rfl⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun d hd ↦ by
            rcases d with ⟨g | _, hdm⟩
            · have hiff : M.IsNonloopAt (Sum.inl g) (Sum.inl a) ↔ G.IsNonloopAt g a := by
                rw [replaceMultigraphEdge_isNonloopAt_inl]
                exact ⟨fun ⟨_, hEq, _, hnl⟩ ↦ Sum.inl_injective hEq ▸ hnl,
                  fun hnl ↦ ⟨a, rfl, (replaceEdge_inl_spec hdm).2, hnl⟩⟩
              exact if_congr hiff rfl rfl
            · exact absurd (Finset.mem_filter.mp hd).2 (by simp))
      · simp only [ha, ↓reduceDIte]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rcases d with ⟨g | _, _⟩
        · have hnot : ¬ M.IsNonloopAt (Sum.inl g) (Sum.inl a) := by
            rw [replaceMultigraphEdge_isNonloopAt_inl]
            rintro ⟨_, hEq, _, hnl⟩; exact ha (Sum.inl_injective hEq ▸ hnl.vertex_mem)
          simp [hnot]
        · exact absurd (Finset.mem_filter.mp hd).2 (by simp)
  have hR : (∑ d ∈ Finset.univ.filter (fun d : E(M) ↦ ¬ d.1.isLeft),
      if M.IsNonloopAt d.1 x.1 then cM d else 0) =
      match x.1 with
      | .inl a => if a = u then multigraphBoundary H cH ⟨s, hs⟩
          else if a = v then multigraphBoundary H cH ⟨t, ht⟩ else 0
      | .inr z => if hz : z.1 ∈ V(H) then multigraphBoundary H cH ⟨z.1, hz⟩ else 0 := by
    have hbij_f : ∀ y : αH,
        (∀ f : E(H), M.IsNonloopAt (Sum.inr f.1) x.1 ↔ H.IsNonloopAt f.1 y) →
        ∀ hy : y ∈ V(H),
        (∑ d ∈ Finset.univ.filter (fun d : E(M) ↦ ¬ d.1.isLeft),
          if M.IsNonloopAt d.1 x.1 then cM d else 0) = multigraphBoundary H cH ⟨y, hy⟩ := by
      intro y hiff hy
      rw [multigraphBoundary_apply]
      refine Finset.sum_bij (fun d hd ↦
        match d with
        | ⟨.inl _, _⟩ => absurd (Finset.mem_filter.mp hd).2 (by simp)
        | ⟨.inr f, hdm⟩ => ⟨f, replaceEdge_inr_spec hdm⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun d₁ hd₁ d₂ hd₂ hEq ↦ by
          rcases d₁ with ⟨_ | f₁, _⟩ <;> rcases d₂ with ⟨_ | f₂, _⟩
          · exact absurd (Finset.mem_filter.mp hd₁).2 (by simp)
          · exact absurd (Finset.mem_filter.mp hd₁).2 (by simp)
          · exact absurd (Finset.mem_filter.mp hd₂).2 (by simp)
          · exact Subtype.ext (congrArg Sum.inr (congrArg (fun z : E(H) ↦ z.1) hEq)))
        (fun f _ ↦ ⟨⟨Sum.inr f.1, Or.inr (mem_image_of_mem _ f.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
        (fun d hd ↦ by
          rcases d with ⟨_ | f, hdm⟩
          · exact absurd (Finset.mem_filter.mp hd).2 (by simp)
          · exact if_congr (hiff ⟨f, replaceEdge_inr_spec hdm⟩) rfl rfl)
    cases hx : x.1 with
    | inl a =>
      by_cases hau : a = u
      · have hres := hbij_f s (fun f ↦ by
          rw [hx, hau, replaceMultigraphEdge_isNonloopAt_inr huv hst]
          refine ⟨fun ⟨w, hw, hnl⟩ ↦ ?_, fun hnl ↦ ⟨s, replaceEmbedRight_left u v s t, hnl⟩⟩
          have hws : w = s := replaceEmbedRight_injective huv hst
            (hw.trans (replaceEmbedRight_left u v s t).symm)
          exact hws ▸ hnl) hs
        simpa [hx, hau] using hres
      · by_cases hav : a = v
        · have hres := hbij_f t (fun f ↦ by
            rw [hx, hav, replaceMultigraphEdge_isNonloopAt_inr huv hst]
            refine ⟨fun ⟨w, hw, hnl⟩ ↦ ?_, fun hnl ↦ ⟨t, replaceEmbedRight_right u v hst, hnl⟩⟩
            have hwt : w = t := replaceEmbedRight_injective huv hst
              (hw.trans (replaceEmbedRight_right u v hst).symm)
            exact hwt ▸ hnl) ht
          have hvu : v ≠ u := huv.symm
          simpa [hx, hav, hvu] using hres
        · simp only [hau, hav, ↓reduceIte]
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          rcases d with ⟨_ | f, _⟩
          · exact absurd (Finset.mem_filter.mp hd).2 (by simp)
          · have hnot : ¬ M.IsNonloopAt (Sum.inr f) (Sum.inl a) := by
              rw [replaceMultigraphEdge_isNonloopAt_inr huv hst]
              rintro ⟨w, hw, _⟩
              by_cases hws : w = s
              · rw [hws, replaceEmbedRight_left] at hw; exact hau (Sum.inl_injective hw).symm
              · by_cases hwt : w = t
                · rw [hwt, replaceEmbedRight_right u v hst] at hw
                  exact hav (Sum.inl_injective hw).symm
                · rw [replaceEmbedRight_of_ne u v hws hwt] at hw; exact nomatch hw
            simp [hnot]
    | inr z =>
      by_cases hz : z.1 ∈ V(H)
      · have hres := hbij_f z.1 (fun f ↦ by
          rw [hx, replaceMultigraphEdge_isNonloopAt_inr huv hst]
          refine ⟨fun ⟨w, hw, hnl⟩ ↦ ?_,
            fun hnl ↦ ⟨z.1, replaceEmbedRight_of_ne u v z.2.1 z.2.2, hnl⟩⟩
          have hwz : w = z.1 := replaceEmbedRight_injective huv hst
            (hw.trans (replaceEmbedRight_of_ne u v z.2.1 z.2.2).symm)
          exact hwz ▸ hnl) hz
        simpa [hx, hz] using hres
      · simp only [hz, ↓reduceDIte]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rcases d with ⟨_ | f, _⟩
        · exact absurd (Finset.mem_filter.mp hd).2 (by simp)
        · have hnot : ¬ M.IsNonloopAt (Sum.inr f) (Sum.inr z) := by
            rw [replaceMultigraphEdge_isNonloopAt_inr huv hst]
            rintro ⟨w, hw, hnl⟩
            have hwz : w = z.1 := replaceEmbedRight_injective huv hst
              (hw.trans (replaceEmbedRight_of_ne u v z.2.1 z.2.2).symm)
            exact hz (hwz ▸ hnl.vertex_mem)
          simp [hnot]
  rw [hL, hR]
  cases hx : x.1 with
  | inl a => rfl
  | inr z => rw [zero_add]

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- Replacing a non-loop edge `e` (of charge `ℓ` in a `k_G`-basis `B_G`) by a multigraph `H`
with an `ℓ`-augmented `k_H`-basis `(B_H, P)` at distinct terminals `s ≠ t` yields a
`max k_G k_H`-basis of `replaceMultigraphEdge G e u v H s t`. -/
theorem exists_isMultigraphKBasis_replaceMultigraphEdge {G : Graph αG βG}
    [Finite E(G)] {e : βG} {u v : αG} (hlink : G.IsLink e u v) (huv : u ≠ v)
    {H : Graph αH βH} [Finite V(H)] [Finite E(H)] {s t : αH} (hs : s ∈ V(H)) (ht : t ∈ V(H))
    (hst : s ≠ t) {kG kH ℓ : ℕ} {BG : Finset (multigraphCycleSpace G)}
    (hBG : IsMultigraphKBasis G kG BG)
    (hℓ : multigraphCharge BG ⟨e, hlink.edge_mem⟩ = ℓ)
    {BH : Finset (multigraphCycleSpace H)} {P : Fin ℓ → H.Walk s t}
    (hH : IsAugmentedMultigraphKBasis H s t ℓ kH BH P) :
    ∃ BM : Finset (multigraphCycleSpace (replaceMultigraphEdge G e u v H s t)),
      IsMultigraphKBasis (replaceMultigraphEdge G e u v H s t) (max kG kH) BM := by
  classical
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let M := replaceMultigraphEdge G e u v H s t
  let eG : E(G) := ⟨e, hlink.edge_mem⟩
  have hcomb_mem : ∀ (cG : E(G) → ZMod 2) (hcGe : cG eG = 0) (cH : E(H) → ZMod 2) (r : ZMod 2),
      (∀ w : V(G), multigraphBoundary G cG w =
        (if w.1 = u then r else 0) + (if w.1 = v then r else 0)) →
      (∀ z : V(H), multigraphBoundary H cH z =
        (if z.1 = s then r else 0) + (if z.1 = t then r else 0)) →
      replaceCombineChain (G := G) (e := e) (u := u) (v := v) (H := H) (s := s) (t := t) cG cH ∈
        multigraphCycleSpace M := by
    intro cG hcGe cH r hbG hbH
    rw [mem_multigraphCycleSpace_iff]
    ext x
    rw [Pi.zero_apply, multigraphBoundary_replaceMultigraphEdge hlink huv hs ht hst cG hcGe cH x]
    cases hx : x.1 with
    | inl a =>
      by_cases hau : a = u
      · simp only [hau, hlink.left_mem, ↓reduceDIte, ↓reduceIte, hbG ⟨u, hlink.left_mem⟩,
          hbH ⟨s, hs⟩, huv, hst, add_zero, CharTwo.add_self_eq_zero]
      · by_cases hav : a = v
        · simp only [hav, hlink.right_mem, ↓reduceDIte, Ne.symm huv, ↓reduceIte,
            hbG ⟨v, hlink.right_mem⟩, hbH ⟨t, ht⟩, Ne.symm hst, zero_add, CharTwo.add_self_eq_zero]
        · simp only [hau, hav, ↓reduceIte, add_zero]
          by_cases ha : a ∈ V(G)
          · simp [ha, hbG ⟨a, ha⟩, hau, hav]
          · simp [ha]
    | inr z =>
      by_cases hz : z.1 ∈ V(H)
      · simp [hz, hbH ⟨z.1, hz⟩, z.2.1, z.2.2]
      · simp [hz]
  let embedH : multigraphCycleSpace H →ₗ[ZMod 2] multigraphCycleSpace M :=
    { toFun := fun cH ↦ ⟨replaceCombineChain 0 cH.1,
        hcomb_mem 0 rfl cH.1 0 (fun _ ↦ by simp) (fun z ↦ by
          rw [(mem_multigraphCycleSpace_iff H cH.1).mp cH.2]; simp)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun d ↦ by
        rcases d with ⟨_ | _, _⟩ <;> simp [replaceCombineChain]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun d ↦ by
        rcases d with ⟨_ | _, _⟩ <;> simp [replaceCombineChain] }
  let embedG0 : ∀ cG : multigraphCycleSpace G, cG.1 eG = 0 → multigraphCycleSpace M :=
    fun cG h0 ↦ ⟨replaceCombineChain cG.1 0,
      hcomb_mem cG.1 h0 0 0 (fun w ↦ by rw [(mem_multigraphCycleSpace_iff G cG.1).mp cG.2]; simp)
        (fun _ ↦ by simp)⟩
  let splice : ∀ (cG : multigraphCycleSpace G), cG.1 eG ≠ 0 → H.Walk s t → multigraphCycleSpace M :=
    fun cG hne p ↦
      have hc1 : cG.1 eG = 1 := zmod2_eq_one_of_ne_zero hne
      let cG' : E(G) → ZMod 2 := cG.1 + Pi.single eG 1
      have hcG'0 : cG' eG = 0 := by simp [cG', hc1, CharTwo.add_self_eq_zero]
      ⟨replaceCombineChain cG' (multigraphWalkChain p),
        hcomb_mem cG' hcG'0 (multigraphWalkChain p) 1
          (fun w ↦ by
            simp only [cG', map_add, Pi.add_apply, (mem_multigraphCycleSpace_iff G cG.1).mp cG.2,
              Pi.zero_apply, zero_add]
            exact multigraphBoundary_single_eq G hlink w)
          (fun z ↦ multigraphBoundary_multigraphWalkChain p z)⟩
  let BG0 : Finset (multigraphCycleSpace G) := BG.filter fun c ↦ c.1 eG = 0
  let Be : Finset (multigraphCycleSpace G) := BG.filter fun c ↦ c.1 eG ≠ 0
  have hBG0_eq : ∀ c ∈ BG0, c.1 eG = 0 := fun _ hc ↦ (Finset.mem_filter.mp hc).2
  have hBe_ne : ∀ c ∈ Be, c.1 eG ≠ 0 := fun _ hc ↦ (Finset.mem_filter.mp hc).2
  have hBe_card : Be.card = ℓ := by rwa [multigraphCharge_def] at hℓ
  let enumBe : Fin ℓ ≃ ↥Be := (Fintype.equivFinOfCardEq (by simp [hBe_card])).symm
  let SM_G0 : Finset (multigraphCycleSpace M) :=
    BG0.attach.image fun c ↦ embedG0 c.1 (hBG0_eq c.1 c.2)
  let SM_H : Finset (multigraphCycleSpace M) := BH.image embedH
  let SM_splice : Finset (multigraphCycleSpace M) :=
    Finset.univ.image fun i : Fin ℓ ↦ splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)
  let SM : Finset (multigraphCycleSpace M) := SM_G0 ∪ SM_H ∪ SM_splice
  have hH_span : ∀ cH : multigraphCycleSpace H,
      embedH cH ∈ Submodule.span (ZMod 2) (SM : Set (multigraphCycleSpace M)) := by
    intro cH
    have hcH : cH ∈ Submodule.span (ZMod 2) (BH : Set (multigraphCycleSpace H)) := by
      rw [hH.1.2]; trivial
    have hmap : embedH cH ∈ Submodule.span (ZMod 2) ((SM_H : Finset _) : Set _) := by
      rw [Finset.coe_image, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hcH
    exact Submodule.span_mono (Finset.coe_subset.mpr
      (Finset.subset_union_right.trans Finset.subset_union_left)) hmap
  have hG0_span : ∀ (cG : multigraphCycleSpace G) (h0 : cG.1 eG = 0),
      embedG0 cG h0 ∈ Submodule.span (ZMod 2) (SM : Set (multigraphCycleSpace M)) := by
    intro cG h0
    have hcG : cG ∈ Submodule.span (ZMod 2) (BG : Set (multigraphCycleSpace G)) := by
      rw [hBG.1.2]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hcG
    obtain ⟨coeff, hcoeff⟩ := hcG
    let a : multigraphCycleSpace G → ZMod 2 := fun c ↦ if hc : c ∈ BG then coeff ⟨c, hc⟩ else 0
    have hdecomp : cG = (∑ c ∈ BG0, a c • c) + ∑ i : Fin ℓ, a (enumBe i).1 • (enumBe i).1 := by
      have hlin : cG = ∑ c ∈ BG, a c • c := by
        rw [← hcoeff, Finsupp.linearCombination_apply, Finsupp.sum]
        have hsub : coeff.support.image Subtype.val ⊆ BG := fun _ hx ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
        have hzero : ∀ c ∈ BG \ coeff.support.image Subtype.val, a c • c = 0 := fun c hc ↦ by
          obtain ⟨hcBG, hcnot⟩ := Finset.mem_sdiff.mp hc
          have h0c : coeff ⟨c, hcBG⟩ = 0 := by
            by_contra hne
            exact hcnot (Finset.mem_image.mpr ⟨⟨c, hcBG⟩, Finsupp.mem_support_iff.mpr hne, rfl⟩)
          simp [a, hcBG, h0c]
        calc ∑ y ∈ coeff.support, coeff y • y.1
            = ∑ c ∈ coeff.support.image Subtype.val, a c • c := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
              exact Finset.sum_congr rfl fun y _ ↦ by simp [a]
          _ = ∑ c ∈ BG, a c • c :=
              Finset.sum_subset_zero_on_sdiff hsub hzero (fun _ _ ↦ rfl)
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not BG (fun c ↦ c.1 eG = 0)]
      congr 1
      refine Finset.sum_bij (fun c hc ↦ enumBe.symm ⟨c, hc⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (enumBe.symm.injective h))
        (fun i _ ↦ ⟨(enumBe i).1, (enumBe i).2, by simp⟩)
        (fun c hc ↦ by rw [enumBe.apply_symm_apply ⟨c, hc⟩])
    have hsum_a : ∑ i : Fin ℓ, a (enumBe i).1 = 0 := by
      have hev := congrFun (congrArg Subtype.val hdecomp) eG
      rw [h0] at hev
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
      have h0_G0 : (∑ c ∈ BG0, a c * c.1 eG) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by rw [hBG0_eq c hc, mul_zero]
      have h1_Be : ∀ i : Fin ℓ, (enumBe i).1.1 eG = 1 := fun i ↦
        zmod2_eq_one_of_ne_zero (hBe_ne (enumBe i).1 (enumBe i).2)
      rw [h0_G0, zero_add] at hev
      have hsimp : (∑ i : Fin ℓ, a (enumBe i).1 * (enumBe i).1.1 eG) =
          ∑ i : Fin ℓ, a (enumBe i).1 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h1_Be i, mul_one]
      rw [hsimp] at hev; exact hev.symm
    let pSum : E(H) → ZMod 2 := ∑ i : Fin ℓ, a (enumBe i).1 • multigraphWalkChain (P i)
    have hpSum_mem : pSum ∈ multigraphCycleSpace H := by
      rw [mem_multigraphCycleSpace_iff]; ext z
      simp only [pSum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, multigraphBoundary_multigraphWalkChain, ← Finset.sum_mul, hsum_a, zero_mul]
    let dG0 : multigraphCycleSpace M :=
      ∑ c ∈ BG0.attach, a c.1 • embedG0 c.1 (hBG0_eq c.1 c.2)
    let dSp : multigraphCycleSpace M :=
      ∑ i : Fin ℓ, a (enumBe i).1 • splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)
    have heq_M : embedG0 cG h0 = dG0 + dSp + embedH ⟨pSum, hpSum_mem⟩ := by
      ext d
      rcases d with ⟨g | f, hdm⟩
      · have hg := replaceEdge_inl_spec hdm
        have hgne : (⟨g, hg.1⟩ : E(G)) ≠ eG := fun h ↦ hg.2 (congrArg Subtype.val h)
        have hev := congrFun (congrArg Subtype.val hdecomp) ⟨g, hg.1⟩
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
        change cG.1 ⟨g, hg.1⟩ = (dG0.1 ⟨Sum.inl g, hdm⟩ + dSp.1 ⟨Sum.inl g, hdm⟩) + 0
        rw [add_zero, hev]
        congr 1
        · simp only [dG0, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_attach BG0 (fun c ↦ a c * c.1 ⟨g, hg.1⟩)]; rfl
        · simp only [dSp, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsp : (splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)).1
              ⟨Sum.inl g, hdm⟩ = (enumBe i).1.1 ⟨g, hg.1⟩ := by
            simp only [splice, replaceCombineChain, Pi.add_apply,
              Pi.single_eq_of_ne hgne, add_zero]
          rw [hsp]
      · have hfE := replaceEdge_inr_spec hdm
        change (0 : ZMod 2) =
          (dG0.1 ⟨Sum.inr f, hdm⟩ + dSp.1 ⟨Sum.inr f, hdm⟩) + pSum ⟨f, hfE⟩
        have hdG0_f : dG0.1 ⟨Sum.inr f, hdm⟩ = 0 := by
          simp only [dG0, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun c _ ↦ by
            change a c.1 * (0 : ZMod 2) = 0; rw [mul_zero]
        have hdSp_f : dSp.1 ⟨Sum.inr f, hdm⟩ = pSum ⟨f, hfE⟩ := by
          simp only [dSp, pSum, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]; rfl
        rw [hdG0_f, zero_add, hdSp_f, CharTwo.add_self_eq_zero]
    rw [heq_M]
    refine add_mem (add_mem ?_ ?_) (hH_span ⟨pSum, hpSum_mem⟩)
    · refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hspan : Submodule.span (ZMod 2) (SM : Set (multigraphCycleSpace M)) = ⊤ := by
    rw [eq_top_iff]; intro d _
    let dG : E(G) → ZMod 2 := fun g ↦
      if hge : g.1 ≠ e then d.1 ⟨Sum.inl g.1, Or.inl ⟨g.1, ⟨g.2, hge⟩, rfl⟩⟩ else 0
    have hdGe : dG eG = 0 := by simp [dG, eG]
    let dH : E(H) → ZMod 2 := fun f ↦ d.1 ⟨Sum.inr f.1, Or.inr (mem_image_of_mem _ f.2)⟩
    have hd_eq : d.1 = replaceCombineChain dG dH := by
      funext x; rcases x with ⟨g | f, hxm⟩
      · change d.1 ⟨Sum.inl g, hxm⟩ = dG ⟨g, _⟩
        simp [dG, (replaceEdge_inl_spec hxm).2]
      · rfl
    have hdH_off : ∀ z : V(H), z.1 ≠ s → z.1 ≠ t → multigraphBoundary H dH z = 0 := by
      intro z hzs hzt
      let xM : V(M) := ⟨Sum.inr ⟨z.1, hzs, hzt⟩,
        Or.inr ⟨z.1, z.2, replaceEmbedRight_of_ne u v hzs hzt⟩⟩
      have h0 : multigraphBoundary M d.1 xM = 0 := by
        rw [(mem_multigraphCycleSpace_iff M d.1).mp d.2, Pi.zero_apply]
      rw [hd_eq, multigraphBoundary_replaceMultigraphEdge hlink huv hs ht hst dG hdGe dH xM] at h0
      simpa [xM, z.2] using h0
    let r : ZMod 2 := multigraphBoundary H dH ⟨s, hs⟩
    have hst_bnd : multigraphBoundary H dH ⟨t, ht⟩ = r := by
      have htot := handshake_sum_multigraphBoundary H dH
      have hne_st : (⟨s, hs⟩ : V(H)) ≠ ⟨t, ht⟩ := fun h ↦ hst (congrArg Subtype.val h)
      have hfilt : (∑ z : V(H), multigraphBoundary H dH z) =
          multigraphBoundary H dH ⟨s, hs⟩ + multigraphBoundary H dH ⟨t, ht⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({⟨s, hs⟩, ⟨t, ht⟩} : Finset V(H)))
          (fun z _ hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact hdH_off z (fun h ↦ hz.1 (Subtype.ext h)) (fun h ↦ hz.2 (Subtype.ext h))),
          Finset.sum_pair hne_st]
      rw [hfilt] at htot
      exact CharTwo.add_eq_zero.mp htot |>.symm
    have hdG_plus_mem : (dG + r • (Pi.single eG (1 : ZMod 2) : E(G) → ZMod 2)) ∈
        multigraphCycleSpace G := by
      rw [mem_multigraphCycleSpace_iff]; ext w
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [multigraphBoundary_single_eq (e := eG) G hlink w]
      let xM : V(M) := ⟨Sum.inl w.1, Or.inl (mem_image_of_mem _ w.2)⟩
      have h0 : multigraphBoundary M d.1 xM = 0 := by
        rw [(mem_multigraphCycleSpace_iff M d.1).mp d.2, Pi.zero_apply]
      rw [hd_eq, multigraphBoundary_replaceMultigraphEdge hlink huv hs ht hst dG hdGe dH xM] at h0
      simp only [xM, w.2, ↓reduceDIte] at h0
      by_cases hwu : w.1 = u
      · have hw_eq : w = ⟨u, hlink.left_mem⟩ := Subtype.ext hwu
        simp only [hwu, huv, ↓reduceIte, add_zero, mul_one] at h0 ⊢
        rw [hw_eq]; exact h0
      · by_cases hwv : w.1 = v
        · have hw_eq : w = ⟨v, hlink.right_mem⟩ := Subtype.ext hwv
          have hvu : v ≠ u := huv.symm
          simp only [hwv, hvu, ↓reduceIte, zero_add, mul_one, hst_bnd] at h0 ⊢
          rw [hw_eq]; exact h0
        · simp only [hwu, hwv, ↓reduceIte, add_zero, mul_zero] at h0 ⊢
          exact h0
    let cG_full : multigraphCycleSpace G :=
      ⟨dG + r • (Pi.single eG (1 : ZMod 2) : E(G) → ZMod 2), hdG_plus_mem⟩
    by_cases hr0 : r = 0
    · have hdH_mem : dH ∈ multigraphCycleSpace H := by
        rw [mem_multigraphCycleSpace_iff]; ext z; rw [Pi.zero_apply]
        by_cases hzs : z.1 = s
        · exact (show z = ⟨s, hs⟩ from Subtype.ext hzs) ▸ hr0
        · by_cases hzt : z.1 = t
          · rw [show z = ⟨t, ht⟩ from Subtype.ext hzt, hst_bnd]; exact hr0
          · exact hdH_off z hzs hzt
      have hcG0 : cG_full.1 eG = 0 := by simp [cG_full, hdGe, hr0]
      have hd_decomp : d = embedG0 cG_full hcG0 + embedH ⟨dH, hdH_mem⟩ := by
        ext x; rw [hd_eq]
        rcases x with ⟨g | f, hxm⟩
        · simp [embedG0, embedH, replaceCombineChain, cG_full, hr0]
        · simp [embedG0, embedH, replaceCombineChain]
      rw [hd_decomp]
      exact add_mem (hG0_span cG_full hcG0) (hH_span ⟨dH, hdH_mem⟩)
    · have hr1 : r = 1 := zmod2_eq_one_of_ne_zero hr0
      have hℓ_pos : 0 < ℓ := by
        by_contra hℓ0
        have hBe_empty : Be = ∅ := Finset.card_eq_zero.mp (by omega)
        have hcG_span : cG_full ∈ Submodule.span (ZMod 2) (BG : Set (multigraphCycleSpace G)) := by
          rw [hBG.1.2]; trivial
        have hzero : cG_full.1 eG = 0 :=
          Submodule.span_induction (p := fun c _ ↦ c.1 eG = 0)
            (fun c hc ↦ by
              by_contra hne
              have hmem : c ∈ Be := Finset.mem_filter.mpr ⟨hc, hne⟩
              rw [hBe_empty] at hmem; exact Finset.notMem_empty _ hmem)
            rfl (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1]) hcG_span
        have hone : cG_full.1 eG = 1 := by simp [cG_full, hdGe, hr1]
        rw [hzero] at hone; exact zero_ne_one hone
      let i₀ : Fin ℓ := ⟨0, hℓ_pos⟩
      let B₁ : multigraphCycleSpace G := (enumBe i₀).1
      have hB₁_ne : B₁.1 eG ≠ 0 := hBe_ne B₁ (enumBe i₀).2
      have hB₁_1 : B₁.1 eG = 1 := zmod2_eq_one_of_ne_zero hB₁_ne
      have hcG_sum0 : (cG_full + B₁).1 eG = 0 := by
        simp [cG_full, hdGe, hr1, hB₁_1, CharTwo.add_self_eq_zero]
      have hdH_sum_mem : dH + multigraphWalkChain (P i₀) ∈ multigraphCycleSpace H := by
        rw [mem_multigraphCycleSpace_iff]; ext z
        simp only [map_add, Pi.add_apply, Pi.zero_apply, multigraphBoundary_multigraphWalkChain]
        by_cases hzs : z.1 = s
        · rw [show z = ⟨s, hs⟩ from Subtype.ext hzs]; change r + _ = 0
          simp [hr1, hst, CharTwo.add_self_eq_zero]
        · by_cases hzt : z.1 = t
          · rw [show z = ⟨t, ht⟩ from Subtype.ext hzt, hst_bnd]
            simp [hr1, Ne.symm hst, CharTwo.add_self_eq_zero]
          · simp [hzs, hzt, hdH_off z hzs hzt]
      have hd_decomp : d = embedG0 (cG_full + B₁) hcG_sum0 +
          embedH ⟨dH + multigraphWalkChain (P i₀), hdH_sum_mem⟩ + splice B₁ hB₁_ne (P i₀) := by
        ext x
        rw [Submodule.coe_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hd_eq]
        rcases x with ⟨g | f, hxm⟩
        · have hg := replaceEdge_inl_spec hxm
          have hgne : (⟨g, hg.1⟩ : E(G)) ≠ eG := fun h ↦ hg.2 (congrArg Subtype.val h)
          have h1 : (embedG0 (cG_full + B₁) hcG_sum0).1 ⟨Sum.inl g, hxm⟩ =
              dG ⟨g, hg.1⟩ + B₁.1 ⟨g, hg.1⟩ := by
            simp only [embedG0, replaceCombineChain, Submodule.coe_add, Pi.add_apply, cG_full,
              Pi.smul_apply, Pi.single_eq_of_ne hgne, smul_zero, add_zero]
          have h2 : (embedH ⟨dH + multigraphWalkChain (P i₀), hdH_sum_mem⟩).1 ⟨Sum.inl g, hxm⟩ =
              0 := rfl
          have h3 : (splice B₁ hB₁_ne (P i₀)).1 ⟨Sum.inl g, hxm⟩ = B₁.1 ⟨g, hg.1⟩ := by
            simp only [splice, replaceCombineChain, Pi.add_apply, Pi.single_eq_of_ne hgne, add_zero]
          rw [h1, h2, h3, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rfl
        · have hfE := replaceEdge_inr_spec hxm
          have h1 : (embedG0 (cG_full + B₁) hcG_sum0).1 ⟨Sum.inr f, hxm⟩ = 0 := rfl
          have h2 : (embedH ⟨dH + multigraphWalkChain (P i₀), hdH_sum_mem⟩).1 ⟨Sum.inr f, hxm⟩ =
              dH ⟨f, hfE⟩ + multigraphWalkChain (P i₀) ⟨f, hfE⟩ := rfl
          have h3 : (splice B₁ hB₁_ne (P i₀)).1 ⟨Sum.inr f, hxm⟩ =
              multigraphWalkChain (P i₀) ⟨f, hfE⟩ := rfl
          rw [h1, h2, h3, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rfl
      rw [hd_decomp]
      refine add_mem (add_mem (hG0_span _ hcG_sum0) (hH_span _)) (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩))
  have hch : ∀ d : E(M), multigraphCharge SM d ≤ max kG kH := by
    intro d
    have hunion : multigraphCharge SM d ≤
        multigraphCharge SM_G0 d + multigraphCharge SM_H d + multigraphCharge SM_splice d := by
      simp only [multigraphCharge_def, SM, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    rcases d with ⟨g | f, hdm⟩
    · have hg := replaceEdge_inl_spec hdm
      have hgne : (⟨g, hg.1⟩ : E(G)) ≠ eG := fun h ↦ hg.2 (congrArg Subtype.val h)
      have hH_zero : multigraphCharge SM_H ⟨Sum.inl g, hdm⟩ = 0 := by
        rw [multigraphCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ hc; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hc; simp [embedH, replaceCombineChain]
      have hG0_le : multigraphCharge SM_G0 ⟨Sum.inl g, hdm⟩ ≤
          (BG0.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card := by
        rw [multigraphCharge_def]
        have hsub : SM_G0.filter (fun c ↦ c.1 ⟨Sum.inl g, hdm⟩ ≠ 0) ⊆
            (BG0.attach.filter fun c ↦ c.1.1 ⟨g, hg.1⟩ ≠ 0).image
              (fun c ↦ embedG0 c.1 (hBG0_eq c.1 c.2)) := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxS
          exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hne⟩, rfl⟩
        calc (SM_G0.filter fun c ↦ c.1 ⟨Sum.inl g, hdm⟩ ≠ 0).card
            ≤ (BG0.attach.filter fun c ↦ c.1.1 ⟨g, hg.1⟩ ≠ 0).card :=
              (Finset.card_le_card hsub).trans Finset.card_image_le
          _ = (BG0.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card :=
              Finset.card_bij (fun c _ ↦ c.1)
                (fun c hc ↦ Finset.mem_filter.mpr ⟨c.2, (Finset.mem_filter.mp hc).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
      have hSp_le : multigraphCharge SM_splice ⟨Sum.inl g, hdm⟩ ≤
          (Be.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card := by
        rw [multigraphCharge_def]
        have hsub : SM_splice.filter (fun c ↦ c.1 ⟨Sum.inl g, hdm⟩ ≠ 0) ⊆
            (Finset.univ.filter fun i : Fin ℓ ↦ (enumBe i).1.1 ⟨g, hg.1⟩ ≠ 0).image
              (fun i ↦ splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)) := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
          have hsp : (splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)).1
              ⟨Sum.inl g, hdm⟩ = (enumBe i).1.1 ⟨g, hg.1⟩ := by
            simp only [splice, replaceCombineChain, Pi.add_apply, Pi.single_eq_of_ne hgne, add_zero]
          have hne' : (enumBe i).1.1 ⟨g, hg.1⟩ ≠ 0 := by rwa [← hsp]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, rfl⟩
        calc (SM_splice.filter fun c ↦ c.1 ⟨Sum.inl g, hdm⟩ ≠ 0).card
            ≤ (Finset.univ.filter fun i : Fin ℓ ↦ (enumBe i).1.1 ⟨g, hg.1⟩ ≠ 0).card :=
              (Finset.card_le_card hsub).trans Finset.card_image_le
          _ = (Be.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card :=
              Finset.card_bij (fun i _ ↦ (enumBe i).1)
                (fun i hi ↦ Finset.mem_filter.mpr ⟨(enumBe i).2, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ _ _ h ↦ enumBe.injective (Subtype.ext h))
                (fun c hc ↦ ⟨enumBe.symm ⟨c, (Finset.mem_filter.mp hc).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa using (Finset.mem_filter.mp hc).2⟩, by simp⟩)
      have hpart : (BG0.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card +
          (Be.filter fun c ↦ c.1 ⟨g, hg.1⟩ ≠ 0).card = multigraphCharge BG ⟨g, hg.1⟩ := by
        rw [multigraphCharge_def, ← Finset.card_union_of_disjoint]
        · congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter, BG0, Be]; tauto
        · rw [Finset.disjoint_left]
          intro c hc1 hc2
          exact (hBe_ne c (Finset.mem_filter.mp hc2).1) (hBG0_eq c (Finset.mem_filter.mp hc1).1)
      have hBG_g := hBG.2 ⟨g, hg.1⟩
      omega
    · have hfE := replaceEdge_inr_spec hdm
      have hG0_zero : multigraphCharge SM_G0 ⟨Sum.inr f, hdm⟩ = 0 := by
        rw [multigraphCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ hx
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
        simp [embedG0, replaceCombineChain]
      have hH_le : multigraphCharge SM_H ⟨Sum.inr f, hdm⟩ ≤ multigraphCharge BH ⟨f, hfE⟩ := by
        rw [multigraphCharge_def, multigraphCharge_def]
        have hsub : SM_H.filter (fun c ↦ c.1 ⟨Sum.inr f, hdm⟩ ≠ 0) ⊆
            (BH.filter fun c ↦ c.1 ⟨f, hfE⟩ ≠ 0).image embedH := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxS
          exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hne⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hSp_le : multigraphCharge SM_splice ⟨Sum.inr f, hdm⟩ ≤
          multigraphPathFamilyCharge P ⟨f, hfE⟩ := by
        rw [multigraphCharge_def, multigraphPathFamilyCharge_def]
        have hsub : SM_splice.filter (fun c ↦ c.1 ⟨Sum.inr f, hdm⟩ ≠ 0) ⊆
            (Finset.univ.filter fun i : Fin ℓ ↦ multigraphWalkChain (P i) ⟨f, hfE⟩ ≠ 0).image
              (fun i ↦ splice (enumBe i).1 (hBe_ne (enumBe i).1 (enumBe i).2) (P i)) := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hH_f := hH.2.2 ⟨f, hfE⟩
      omega
  obtain ⟨BM, _, hBM⟩ := exists_isMultigraphKBasis_subset hspan hch
  exact ⟨BM, hBM⟩

/-- Replacing a non-loop edge `e` (of charge `ℓ` in a `b(G)`-basis `BG`) by a finite multigraph
`H` with distinct reachable terminals `s, t` gives
`b(M) ≤ max (b G) (augmentedMultigraphBasisNumber H s t ℓ)`. -/
theorem multigraphBasisNumber_replaceMultigraphEdge_le {G : Graph αG βG}
    [Finite E(G)] {e : βG} {u v : αG} (hlink : G.IsLink e u v) (huv : u ≠ v)
    {H : Graph αH βH} [Finite V(H)] [Finite E(H)] {s t : αH} (hreach : H.Reachable s t)
    (hst : s ≠ t) {BG : Finset (multigraphCycleSpace G)}
    (hBG : IsMultigraphKBasis G (multigraphBasisNumber G) BG) :
    multigraphBasisNumber (replaceMultigraphEdge G e u v H s t) ≤
      max (multigraphBasisNumber G)
        (augmentedMultigraphBasisNumber H s t (multigraphCharge BG ⟨e, hlink.edge_mem⟩)) := by
  obtain ⟨BH, P, hH⟩ := exists_isAugmentedMultigraphKBasis_augmentedMultigraphBasisNumber
    hreach (multigraphCharge BG ⟨e, hlink.edge_mem⟩)
  obtain ⟨BM, hBM⟩ := exists_isMultigraphKBasis_replaceMultigraphEdge
    hlink huv hreach.left_mem hreach.right_mem hst hBG rfl hH
  exact multigraphBasisNumber_le_of_isMultigraphKBasis hBM

/-- Simple graph obtained from `G : SimpleGraph V` by deleting the edge `s(u, v)` and replacing it
by a simple graph `H : SimpleGraph W` with distinct terminals `s ≠ t` identified with `u ≠ v`.
Because `s(u, v)` is deleted from `G`, no parallel edge arises even when `H.Adj s t`. -/
@[expose]
noncomputable def replaceSimpleEdge {V W : Type*} (G : SimpleGraph V) (u v : V)
    (H : SimpleGraph W) (s t : W) : SimpleGraph (V ⊕ {z : W // z ≠ s ∧ z ≠ t}) where
  Adj x y := x ≠ y ∧
    ((∃ a b : V, x = Sum.inl a ∧ y = Sum.inl b ∧ s(a, b) ≠ s(u, v) ∧ G.Adj a b) ∨
     (∃ a b : W, replaceEmbedRight u v s t a = x ∧ replaceEmbedRight u v s t b = y ∧ H.Adj a b))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
    (fun ⟨a, b, hx, hy, hne', hab⟩ ↦
      Or.inl ⟨b, a, hy, hx, fun h' ↦ hne' (Sym2.eq_swap.trans h'), hab.symm⟩)
    (fun ⟨a, b, ha, hb, hab⟩ ↦ Or.inr ⟨b, a, hb, ha, hab.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Canonical multigraph isomorphism identifying `replaceMultigraphEdge (Graph.ofSimpleGraph G)
s(u, v) u v (Graph.ofSimpleGraph H) s t` with `Graph.ofSimpleGraph (replaceSimpleEdge G u v H s t)`
whenever `u ≠ v` and `s ≠ t`. -/
noncomputable def replaceSimpleEdgeIso {V W : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (H : SimpleGraph W) {s t : W} (hst : s ≠ t) :
    Graph.Iso
      (replaceMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v (Graph.ofSimpleGraph H) s t)
      (Graph.ofSimpleGraph (replaceSimpleEdge G u v H s t)) := by
  classical
  let M := replaceMultigraphEdge (Graph.ofSimpleGraph G) s(u, v) u v (Graph.ofSimpleGraph H) s t
  let S := replaceSimpleEdge G u v H s t
  have hVM : V(M) = Set.univ := by
    ext x
    simp only [M, vertexSet_replaceMultigraphEdge, mem_union, mem_image, mem_univ, iff_true]
    cases x with
    | inl a => exact Or.inl ⟨a, trivial, rfl⟩
    | inr z => exact Or.inr ⟨z.1, trivial, replaceEmbedRight_of_ne u v z.2.1 z.2.2⟩
  let vEquiv : V(M) ≃ V(Graph.ofSimpleGraph S) :=
    { toFun := fun x ↦ ⟨x.1, trivial⟩, invFun := fun x ↦ ⟨x.1, hVM.symm.subset trivial⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let mapEdge : E(M) → E(Graph.ofSimpleGraph S) := fun d ↦
    match d with
    | ⟨.inl g, hdm⟩ =>
        ⟨Sym2.map Sum.inl g, by
          have hg := replaceEdge_inl_spec hdm
          induction g using Sym2.ind with | _ a b =>
          have hab : G.Adj a b := hg.1
          exact ⟨fun h ↦ hab.ne (Sum.inl_injective h), Or.inl ⟨a, b, rfl, rfl, hg.2, hab⟩⟩⟩
    | ⟨.inr f, hdm⟩ =>
        ⟨Sym2.map (replaceEmbedRight u v s t) f, by
          have hf := replaceEdge_inr_spec hdm
          induction f using Sym2.ind with | _ a b =>
          have hab : H.Adj a b := hf
          exact ⟨fun h ↦ hab.ne (replaceEmbedRight_injective huv hst h),
            Or.inr ⟨a, b, rfl, rfl, hab⟩⟩⟩
  have hdisj_lr : ∀ (a₁ b₁ : V) (a₂ b₂ : W), s(a₁, b₁) ≠ s(u, v) → H.Adj a₂ b₂ →
      s(Sum.inl a₁, Sum.inl b₁) ≠
        s(replaceEmbedRight u v s t a₂, replaceEmbedRight u v s t b₂) := by
    intro a₁ b₁ a₂ b₂ hne hab hEq
    have hcase : ∀ {x y : V} {p q : W}, s(x, y) ≠ s(u, v) → H.Adj p q →
        Sum.inl x = replaceEmbedRight u v s t p → Sum.inl y = replaceEmbedRight u v s t q →
        False := by
      intro x y p q hne' hpq hp hq
      by_cases hps : p = s
      · rw [hps, replaceEmbedRight_left] at hp
        have hxu : x = u := Sum.inl_injective hp
        by_cases hqs : q = s
        · exact hpq.ne (hps.trans hqs.symm)
        · by_cases hqt : q = t
          · rw [hqt, replaceEmbedRight_right u v hst] at hq
            exact hne' (by rw [hxu, Sum.inl_injective hq])
          · rw [replaceEmbedRight_of_ne u v hqs hqt] at hq; exact nomatch hq
      · by_cases hpt : p = t
        · rw [hpt, replaceEmbedRight_right u v hst] at hp
          have hxv : x = v := Sum.inl_injective hp
          by_cases hqs : q = s
          · rw [hqs, replaceEmbedRight_left] at hq
            exact hne' (by rw [hxv, Sum.inl_injective hq, Sym2.eq_swap])
          · by_cases hqt : q = t
            · exact hpq.ne (hpt.trans hqt.symm)
            · rw [replaceEmbedRight_of_ne u v hqs hqt] at hq; exact nomatch hq
        · rw [replaceEmbedRight_of_ne u v hps hpt] at hp; exact nomatch hp
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcase hne hab h1 h2
    · exact hcase hne hab.symm h1 h2
  have hinj : Injective mapEdge := by
    rintro ⟨g₁ | f₁, hm₁⟩ ⟨g₂ | f₂, hm₂⟩ hEq
    · exact Subtype.ext (congrArg Sum.inl (Sym2.map.injective Sum.inl_injective
        (Subtype.ext_iff.mp hEq)))
    · exfalso; have hg₁ := replaceEdge_inl_spec hm₁; have hf₂ := replaceEdge_inr_spec hm₂
      have hsym : Sym2.map Sum.inl g₁ = Sym2.map (replaceEmbedRight u v s t) f₂ :=
        Subtype.ext_iff.mp hEq
      induction g₁ using Sym2.ind with | _ a₁ b₁ =>
      induction f₂ using Sym2.ind with | _ a₂ b₂ => exact hdisj_lr a₁ b₁ a₂ b₂ hg₁.2 hf₂ hsym
    · exfalso; have hf₁ := replaceEdge_inr_spec hm₁; have hg₂ := replaceEdge_inl_spec hm₂
      have hsym : Sym2.map (replaceEmbedRight u v s t) f₁ = Sym2.map Sum.inl g₂ :=
        Subtype.ext_iff.mp hEq
      induction f₁ using Sym2.ind with | _ a₁ b₁ =>
      induction g₂ using Sym2.ind with | _ a₂ b₂ => exact hdisj_lr a₂ b₂ a₁ b₁ hg₂.2 hf₁ hsym.symm
    · exact Subtype.ext (congrArg Sum.inr
        (Sym2.map.injective (replaceEmbedRight_injective huv hst) (Subtype.ext_iff.mp hEq)))
  have hsurj : Surjective mapEdge := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with | _ x y =>
    obtain ⟨_, hcases⟩ := (show S.Adj x y from he')
    rcases hcases with ⟨a, b, rfl, rfl, hne, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
    · exact ⟨⟨Sum.inl s(a, b), Or.inl ⟨s(a, b), ⟨hab, hne⟩, rfl⟩⟩, rfl⟩
    · exact ⟨⟨Sum.inr s(a, b), Or.inr ⟨s(a, b), hab, rfl⟩⟩, rfl⟩
  refine
    { vertexEquiv := vEquiv
      edgeEquiv := Equiv.ofBijective mapEdge ⟨hinj, hsurj⟩
      map_isLink_iff := fun d x y ↦ by
        change (Graph.ofSimpleGraph S).IsLink (mapEdge d).1 x.1 y.1 ↔ M.IsLink d.1 x.1 y.1
        rw [Graph.ofSimpleGraph_isLink]
        rcases d with ⟨g | f, hdm⟩
        · have hg := replaceEdge_inl_spec hdm
          induction g using Sym2.ind with | _ a b =>
          change (s(Sum.inl a, Sum.inl b) = s(x.1, y.1) ∧ _) ↔
            M.IsLink (Sum.inl s(a, b)) x.1 y.1
          constructor
          · rintro ⟨hsym, _⟩
            rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [← hx, ← hy]; exact ⟨hg.2, rfl, hg.1⟩
            · rw [← hx, ← hy]; exact ⟨hg.2, Sym2.eq_swap, hg.1⟩
          · rcases x with ⟨_ | x₁, _⟩ <;> rcases y with ⟨_ | y₁, _⟩
            · rintro ⟨_, hsym, _⟩
              refine ⟨?_, (mapEdge ⟨Sum.inl s(a, b), hdm⟩).2⟩
              rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · intro h; exact False.elim h
            · intro h; exact False.elim h
            · intro h; exact False.elim h
        · have hf := replaceEdge_inr_spec hdm
          induction f using Sym2.ind with | _ a b =>
          change (s(replaceEmbedRight u v s t a, replaceEmbedRight u v s t b) = s(x.1, y.1) ∧ _) ↔
            M.IsLink (Sum.inr s(a, b)) x.1 y.1
          constructor
          · rintro ⟨hsym, _⟩
            rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact ⟨a, b, ⟨rfl, hf⟩, hx, hy⟩
            · exact ⟨b, a, ⟨Sym2.eq_swap, hf⟩, hy, hx⟩
          · rintro ⟨a', b', ⟨hsym, _⟩, ha', hb'⟩
            refine ⟨?_, (mapEdge ⟨Sum.inr s(a, b), hdm⟩).2⟩
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [ha', hb']
            · rw [ha', hb', Sym2.eq_swap] }

/-- Replacing an edge `s(u, v)` of charge `ℓ` in a `kG`-basis `BG` of a simple graph `G` by a
simple graph `H` with an $\ell$-augmented `kH`-basis `(BH, P)` at distinct terminals `s ≠ t` yields
a `max kG kH`-basis of `replaceSimpleEdge G u v H s t`. -/
theorem exists_isKBasis_replaceSimpleEdge {V W : Type*} [Finite V] [Finite W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V}
    (huv : G.Adj u v) {H : SimpleGraph W} [Fintype H.edgeSet] {s t : W} (hst : s ≠ t)
    {kG kH ℓ : ℕ} {BG : Finset G.cycleSpace} (hBG : IsKBasis G kG BG)
    (hℓ : edgeCharge BG ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ = ℓ)
    {BH : Finset H.cycleSpace} {P : Fin ℓ → H.Walk s t}
    (hH : IsAugmentedKBasis H s t ℓ kH BH P) :
    let M := replaceSimpleEdge G u v H s t
    ∀ [DecidableEq (V ⊕ {z : W // z ≠ s ∧ z ≠ t})] [Fintype M.edgeSet],
      ∃ BM : Finset M.cycleSpace, IsKBasis M (max kG kH) BM := by
  classical
  intro M _ _
  have hlink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v :=
    (Graph.ofSimpleGraph_isLink G s(u, v) u v).mpr ⟨rfl, huv⟩
  let BG' := BG.map (cycleSpaceOfSimpleGraphEquiv G).toEquiv.toEmbedding
  have hBG' : IsMultigraphKBasis (Graph.ofSimpleGraph G) kG BG' :=
    (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G kG BG).mp hBG
  have hℓ' : multigraphCharge BG' ⟨s(u, v), huv⟩ = ℓ := by
    simpa [BG', hℓ] using
      multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G BG ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  obtain ⟨BM₀, hBM₀⟩ := exists_isMultigraphKBasis_replaceMultigraphEdge
    hlink huv.ne (show s ∈ V(Graph.ofSimpleGraph H) from trivial)
    (show t ∈ V(Graph.ofSimpleGraph H) from trivial) hst hBG' hℓ'
    (isAugmentedKBasis_toMultigraph hH)
  let hiso := replaceSimpleEdgeIso G huv.ne H hst
  let BM₁ := BM₀.map (multigraphCycleSpaceIsoEquiv hiso).toEquiv.toEmbedding
  have hBM₁ : IsMultigraphKBasis (Graph.ofSimpleGraph M) (max kG kH) BM₁ :=
    (isMultigraphKBasis_map_isoEquiv_iff hiso (max kG kH) BM₀).mpr hBM₀
  let L := cycleSpaceOfSimpleGraphEquiv M
  let BM : Finset M.cycleSpace := BM₁.map L.symm.toEquiv.toEmbedding
  have hBM_map : BM.map L.toEquiv.toEmbedding = BM₁ := by
    ext c
    simp only [BM, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hc ↦ ⟨L.symm c, ⟨c, hc, rfl⟩, L.apply_symm_apply c⟩⟩
  refine ⟨BM, (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph M (max kG kH) BM).mpr ?_⟩
  rwa [hBM_map]

/-- Replacing an edge `s(u, v)` of charge `ℓ` in a `basisNumber G`-basis `BG` by a simple graph
`H` with distinct reachable terminals `s, t` gives
`basisNumber (replaceSimpleEdge G u v H s t) ≤ max (basisNumber G) (augmentedBasisNumber H s t ℓ)`.
-/
theorem basisNumber_replaceSimpleEdge_le {V W : Type*} [Finite V] [Finite W]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V} (huv : G.Adj u v)
    {H : SimpleGraph W} {s t : W} (hreach : H.Reachable s t) (hst : s ≠ t)
    {BG : Finset G.cycleSpace} (hBG : IsKBasis G (basisNumber G) BG) :
    basisNumber (replaceSimpleEdge G u v H s t) ≤
      max (basisNumber G)
        (augmentedBasisNumber H s t (edgeCharge BG ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩)) := by
  have hiso := replaceSimpleEdgeIso G huv.ne H hst
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph (replaceSimpleEdge G u v H s t),
    ← multigraphBasisNumber_congr hiso,
    augmentedBasisNumber_eq_augmentedMultigraphBasisNumber_ofSimpleGraph,
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G]
  have hlink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v :=
    (Graph.ofSimpleGraph_isLink G s(u, v) u v).mpr ⟨rfl, huv⟩
  let BG' := BG.map (cycleSpaceOfSimpleGraphEquiv G).toEquiv.toEmbedding
  have hBG' : IsMultigraphKBasis (Graph.ofSimpleGraph G)
      (multigraphBasisNumber (Graph.ofSimpleGraph G)) BG' := by
    rw [← basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G]
    exact (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G (basisNumber G) BG).mp hBG
  have hch_eq : multigraphCharge BG' ⟨s(u, v), huv⟩ =
      edgeCharge BG ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ := by
    simpa [BG'] using
      multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G BG ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  rw [← hch_eq]
  exact multigraphBasisNumber_replaceMultigraphEdge_le hlink huv.ne
    ((SimpleGraph.reachable_ofSimpleGraph_iff H s t).mpr hreach) hst hBG'

end EdgeReplacement

end Papers.arxiv_2412_18595


