module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2401_10847.SmallTrees

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quasi-Finite Families and Saturated Blueprints

This module defines quasi-finite families of finite simple graphs (`IsQuasiFiniteFamily`),
`ℱ`-saturated blueprints `(H, T)` (`IsFamilySaturatedBlueprint`), and their modular residue sets
`blueprintResidues ℱ r : Set (ZMod r)` under standard Lean axioms, and proves the uniform
stabilization threshold for blueprints and the edge lower bound outside small blueprints.

## Main declarations

- `Papers.arxiv_2401_10847.IsQuasiFiniteFamily`,
  `Papers.arxiv_2401_10847.isQuasiFiniteFamily_def`,
  `Papers.arxiv_2401_10847.isQuasiFiniteFamily_iff`,
  `Papers.arxiv_2401_10847.IsQuasiFiniteFamily.of_finite`,
  `Papers.arxiv_2401_10847.IsQuasiFiniteFamily.of_card_connectedComponent_le`
- `Papers.arxiv_2401_10847.IsFamilySaturatedBlueprint`,
  `Papers.arxiv_2401_10847.isFamilySaturatedBlueprint_def`,
  `Papers.arxiv_2401_10847.isFamilySaturatedBlueprint_iff`,
  `Papers.arxiv_2401_10847.IsFamilySaturatedBlueprint.isTree`,
  `Papers.arxiv_2401_10847.IsFamilySaturatedBlueprint.congr_left`,
  `Papers.arxiv_2401_10847.IsFamilySaturatedBlueprint.congr_right`
- `Papers.arxiv_2401_10847.blueprintResidues`,
  `Papers.arxiv_2401_10847.blueprintResidues_def`,
  `Papers.arxiv_2401_10847.mem_blueprintResidues_iff`,
  `Papers.arxiv_2401_10847.mem_blueprintResidues_of_fintype`
- `Papers.arxiv_2401_10847.exists_threshold_isFamilySaturatedBlueprint`,
  `Papers.arxiv_2401_10847.isFamilySaturated_of_blueprint_ge`
- `Papers.arxiv_2401_10847.le_card_edgeSet_of_not_blueprint`,
  `Papers.arxiv_2401_10847.le_familySat_of_not_mem_blueprintResidues`

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Theorem `\label{quasfinfam}`
  part 1 prerequisites:
  - Definition of quasi-finite family (lines 177–178): `IsQuasiFiniteFamily`.
  - Blueprints and residue sets (lines 1033–1034, 1086): `IsFamilySaturatedBlueprint`,
    `blueprintResidues`.
  - Claim 1 (lines 1035–1079): `exists_threshold_isFamilySaturatedBlueprint`,
    `isFamilySaturated_of_blueprint_ge`.
  - Claim 2 (lines 1082–1084): `le_card_edgeSet_of_not_blueprint`,
    `le_familySat_of_not_mem_blueprintResidues`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Core Definitions: Quasi-Finite Families, Blueprints, and Blueprint Residues -/

section CoreDefs

/-- A family `ℱ` of finite simple graphs is *quasi-finite* if for every finite tree `T` there is
a constant `C : ℕ` such that every graph `F ∈ ℱ` has at most `C` connected components isomorphic
to `T`. -/
@[expose] def IsQuasiFiniteFamily (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : Prop :=
  ∀ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree →
    ∃ C : ℕ, ∀ F ∈ ℱ,
      {K : F.2.ConnectedComponent | Nonempty (K.toSimpleGraph ≃g T)}.ncard ≤ C

/-- Definitional unfolding of `IsQuasiFiniteFamily`. -/
theorem isQuasiFiniteFamily_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    IsQuasiFiniteFamily ℱ =
      (∀ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree →
        ∃ C : ℕ, ∀ F ∈ ℱ,
          {K : F.2.ConnectedComponent | Nonempty (K.toSimpleGraph ≃g T)}.ncard ≤ C) :=
  rfl

/-- Logical characterization of `IsQuasiFiniteFamily`. -/
@[simp, grind =]
theorem isQuasiFiniteFamily_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    IsQuasiFiniteFamily ℱ ↔
      ∀ (r : ℕ) (T : SimpleGraph (Fin r)), T.IsTree →
        ∃ C : ℕ, ∀ F ∈ ℱ,
          {K : F.2.ConnectedComponent | Nonempty (K.toSimpleGraph ≃g T)}.ncard ≤ C :=
  Iff.rfl

/-- Every family whose members have at most `M` connected components is quasi-finite. -/
theorem IsQuasiFiniteFamily.of_card_connectedComponent_le
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {M : ℕ}
    (hM : ∀ F ∈ ℱ, Nat.card F.2.ConnectedComponent ≤ M) :
    IsQuasiFiniteFamily ℱ := by
  intro r T _
  refine ⟨M, fun F hF ↦ ?_⟩
  calc
    {K : F.2.ConnectedComponent | Nonempty (K.toSimpleGraph ≃g T)}.ncard
      ≤ (Set.univ : Set F.2.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card F.2.ConnectedComponent := Set.ncard_univ _
    _ ≤ M := hM F hF

/-- Every finite family of finite simple graphs is quasi-finite. -/
theorem IsQuasiFiniteFamily.of_finite {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hfin : ℱ.Finite) : IsQuasiFiniteFamily ℱ := by
  classical
  have hM : ∃ M : ℕ, ∀ F ∈ ℱ, Nat.card F.2.ConnectedComponent ≤ M := by
    refine ⟨hfin.toFinset.sup (fun F ↦ Nat.card F.2.ConnectedComponent), fun F hF ↦ ?_⟩
    exact Finset.le_sup (f := fun F : Σ m : ℕ, SimpleGraph (Fin m) ↦
      Nat.card F.2.ConnectedComponent) (hfin.mem_toFinset.mpr hF)
  obtain ⟨M, hM⟩ := hM
  exact IsQuasiFiniteFamily.of_card_connectedComponent_le hM

/-- A pair `(H, T)` of graphs is an *`ℱ`-saturated blueprint* if `T` is a tree and `H ∪ kT` is
`ℱ`-saturated for all sufficiently large `k : ℕ`. -/
@[expose] def IsFamilySaturatedBlueprint {V W : Type*}
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (H : SimpleGraph V) (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)

/-- Definitional unfolding of `IsFamilySaturatedBlueprint`. -/
theorem isFamilySaturatedBlueprint_def {V W : Type*}
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (H : SimpleGraph V) (T : SimpleGraph W) :
    IsFamilySaturatedBlueprint ℱ H T =
      (T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) :=
  rfl

/-- Logical characterization of `IsFamilySaturatedBlueprint`. -/
@[simp, grind =]
theorem isFamilySaturatedBlueprint_iff {V W : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph V} {T : SimpleGraph W} :
    IsFamilySaturatedBlueprint ℱ H T ↔
      T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K, IsFamilySaturated ℱ (H ⊕g replicateGraph k T) :=
  Iff.rfl

/-- The tree component of an `ℱ`-saturated blueprint is a tree. -/
theorem IsFamilySaturatedBlueprint.isTree {V W : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph V} {T : SimpleGraph W}
    (h : IsFamilySaturatedBlueprint ℱ H T) : T.IsTree :=
  h.1

/-- Replacing the base graph `H` by an isomorphic graph preserves `IsFamilySaturatedBlueprint`. -/
theorem IsFamilySaturatedBlueprint.congr_left {V V' W : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph V} {H' : SimpleGraph V'}
    {T : SimpleGraph W} (e : H ≃g H') :
    IsFamilySaturatedBlueprint ℱ H T ↔ IsFamilySaturatedBlueprint ℱ H' T := by
  refine and_congr_right fun _ ↦ exists_congr fun K ↦ forall₂_congr fun k _ ↦ ?_
  exact (e.sumCongr (Iso.refl)).isFamilySaturated_iff

/-- Replacing the tree `T` by an isomorphic graph preserves `IsFamilySaturatedBlueprint`. -/
theorem IsFamilySaturatedBlueprint.congr_right {V W W' : Type*}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph V} {T : SimpleGraph W}
    {T' : SimpleGraph W'} (e : T ≃g T') :
    IsFamilySaturatedBlueprint ℱ H T ↔ IsFamilySaturatedBlueprint ℱ H T' := by
  refine and_congr e.isTree_iff (exists_congr fun K ↦ forall₂_congr fun k _ ↦ ?_)
  exact ((Iso.refl).sumCongr (replicateGraphIso k e)).isFamilySaturated_iff

/-- The set `S_r ⊆ ZMod r` of residue classes modulo `r` realized by the order `|H|` of an
`ℱ`-saturated blueprint `(H, T)` with `|T| = r`. -/
@[expose] def blueprintResidues (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (r : ℕ) :
    Set (ZMod r) :=
  {C : ZMod r | ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin r)),
    IsFamilySaturatedBlueprint ℱ H T ∧ (m : ZMod r) = C}

/-- Definitional unfolding of `blueprintResidues`. -/
theorem blueprintResidues_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (r : ℕ) :
    blueprintResidues ℱ r =
      {C : ZMod r | ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin r)),
        IsFamilySaturatedBlueprint ℱ H T ∧ (m : ZMod r) = C} :=
  rfl

/-- Membership characterization for `blueprintResidues`. -/
@[simp, grind =]
theorem mem_blueprintResidues_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {r : ℕ}
    {C : ZMod r} :
    C ∈ blueprintResidues ℱ r ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin r)),
        IsFamilySaturatedBlueprint ℱ H T ∧ (m : ZMod r) = C :=
  Iff.rfl

/-- Any `ℱ`-saturated blueprint `(H, T)` on arbitrary finite vertex types with `|W| = r` witnesses
`(Fintype.card V : ZMod r) ∈ blueprintResidues ℱ r`. -/
theorem mem_blueprintResidues_of_fintype {V W : Type*} [Fintype V] [Fintype W]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph V} {T : SimpleGraph W}
    {r : ℕ} (hcard : Fintype.card W = r) (hbp : IsFamilySaturatedBlueprint ℱ H T) :
    (Fintype.card V : ZMod r) ∈ blueprintResidues ℱ r := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eW : W ≃ Fin r := Fintype.equivFinOfCardEq hcard
  refine ⟨Fintype.card V, H.map eV.toEmbedding, T.map eW.toEmbedding, ?_, rfl⟩
  exact ((IsFamilySaturatedBlueprint.congr_left (Iso.map eV H)).mp
    ((IsFamilySaturatedBlueprint.congr_right (Iso.map eW T)).mp hbp))

end CoreDefs

/-! ### Graph Decomposition, Subtree Copy, and Edge-Count Helpers -/

section Helpers

/-- Any finite graph `G` is isomorphic to the disjoint sum of its induced subgraph on a set `S`
and its induced subgraph on `Sᶜ`, provided no edge of `G` crosses between `S` and `Sᶜ`. -/
private def isoSumInduceCompl {V : Type*} (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)]
    (hsep : ∀ {u v : V}, u ∈ S → v ∉ S → ¬ G.Adj u v) :
    G ≃g (G.induce S) ⊕g (G.induce Sᶜ) where
  toEquiv := (Equiv.Set.sumCompl S).symm
  map_rel_iff' := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [Equiv.Set.sumCompl_symm_apply_of_mem ha, Equiv.Set.sumCompl_symm_apply_of_mem hb]
    · simp only [Equiv.Set.sumCompl_symm_apply_of_mem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb, sum_adj, false_iff]
      exact hsep ha hb
    · simp only [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_mem hb, sum_adj, false_iff]
      exact fun h ↦ hsep hb ha h.symm
    · simp [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb]

/-- The edge count of `G ⊕g H` equals the sum of the edge counts of `G` and `H`. -/
private lemma ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h1 : (G ⊕g H).edgeSet.ncard = Nat.card (G ⊕g H).edgeSet := (Nat.card_coe_set_eq _).symm
  have h2 : G.edgeSet.ncard = Nat.card G.edgeSet := (Nat.card_coe_set_eq _).symm
  have h3 : H.edgeSet.ncard = Nat.card H.edgeSet := (Nat.card_coe_set_eq _).symm
  rw [h1, h2, h3, Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]

/-- Isomorphic graphs have equal edge counts. -/
private lemma ncard_edgeSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard :=
  Set.ncard_congr' e.mapEdgeSet

/-- Split off copy `0` from `H ⊕g replicateGraph n T` when `1 ≤ n`. -/
private def sumReplicateSplitOneIso {V W : Type*} (H : SimpleGraph V) (T : SimpleGraph W)
    {n : ℕ} (hn : 1 ≤ n) :
    H ⊕g replicateGraph n T ≃g (H ⊕g T) ⊕g replicateGraph (n - 1) T where
  toEquiv :=
    { toFun := fun
        | Sum.inl v => Sum.inl (Sum.inl v)
        | Sum.inr (i, w) =>
          if h0 : i.1 = 0 then Sum.inl (Sum.inr w)
          else Sum.inr (⟨i.1 - 1, by have := i.2; omega⟩, w)
      invFun := fun
        | Sum.inl (Sum.inl v) => Sum.inl v
        | Sum.inl (Sum.inr w) => Sum.inr (⟨0, by omega⟩, w)
        | Sum.inr (j, w) => Sum.inr (⟨j.1 + 1, by omega⟩, w)
      left_inv := by
        rintro (v | ⟨i, w⟩)
        · rfl
        · by_cases hi : i.1 = 0
          · simp [hi, Fin.ext_iff]
          · simp only [hi, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, and_true]
            omega
      right_inv := by
        rintro ((v | w) | ⟨j, w⟩)
        · rfl
        · simp
        · simp }
  map_rel_iff' := by
    rintro (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;> simp only [Equiv.coe_fn_mk]
    · simp
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs with hi hj hj
      · simp [hi, hj, Fin.ext_iff]
      · simp only [sum_adj, replicateGraph_adj, Fin.ext_iff]
        exact ⟨False.elim, fun ⟨h, _⟩ ↦ by omega⟩
      · simp only [sum_adj, replicateGraph_adj, Fin.ext_iff]
        exact ⟨False.elim, fun ⟨h, _⟩ ↦ by omega⟩
      · simp only [sum_adj_inr, replicateGraph_adj, Fin.ext_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩

/-- Split off copies `0` and `1` from `H ⊕g replicateGraph n T` when `2 ≤ n`. -/
private def sumReplicateSplitTwoIso {V W : Type*} (H : SimpleGraph V) (T : SimpleGraph W)
    {n : ℕ} (hn : 2 ≤ n) :
    H ⊕g replicateGraph n T ≃g (H ⊕g replicateGraph 2 T) ⊕g replicateGraph (n - 2) T where
  toEquiv :=
    { toFun := fun
        | Sum.inl v => Sum.inl (Sum.inl v)
        | Sum.inr (i, w) =>
          if hi : i.1 < 2 then Sum.inl (Sum.inr (⟨i.1, hi⟩, w))
          else Sum.inr (⟨i.1 - 2, by have := i.2; omega⟩, w)
      invFun := fun
        | Sum.inl (Sum.inl v) => Sum.inl v
        | Sum.inl (Sum.inr (j, w)) => Sum.inr (⟨j.1, by omega⟩, w)
        | Sum.inr (j, w) => Sum.inr (⟨j.1 + 2, by omega⟩, w)
      left_inv := by
        rintro (v | ⟨i, w⟩)
        · rfl
        · by_cases hi : i.1 < 2
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, and_true]
            omega
      right_inv := by
        rintro ((v | ⟨j, w⟩) | ⟨j, w⟩)
        · rfl
        · simp [j.2]
        · have hnot : ¬ j.1 + 2 < 2 := by omega
          simp [hnot] }
  map_rel_iff' := by
    rintro (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;> simp only [Equiv.coe_fn_mk]
    · simp
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs with hi hj hj
      · simp [Fin.ext_iff]
      · simp only [sum_adj, replicateGraph_adj, Fin.ext_iff]
        exact ⟨False.elim, fun ⟨h, _⟩ ↦ by omega⟩
      · simp only [sum_adj, replicateGraph_adj, Fin.ext_iff]
        exact ⟨False.elim, fun ⟨h, _⟩ ↦ by omega⟩
      · simp only [sum_adj_inr, replicateGraph_adj, Fin.ext_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩

/-- Permuting the `k` copies of `T` in `H ⊕g replicateGraph k T` is an automorphism. -/
private def sumReplicatePermIso {V W : Type*} (H : SimpleGraph V) (T : SimpleGraph W) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    H ⊕g replicateGraph k T ≃g H ⊕g replicateGraph k T where
  toEquiv := (Equiv.refl V).sumCongr (σ.prodCongr (Equiv.refl W))
  map_rel_iff' := by
    rintro (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;> simp [σ.injective.eq_iff]

/-- Adding an edge inside `H` commutes with taking the disjoint sum with `G₂`. -/
private def sumSupEdgeInlIso {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (u v : V) :
    ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inl v)) ≃g
      ((G₁ ⊔ SimpleGraph.edge u v) ⊕g G₂) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (a | a) (b | b) <;> simp [SimpleGraph.edge_adj]

/-- Transporting a single-edge extension along a graph isomorphism. -/
private def isoSupEdge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (H ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, edge_adj]
    change H.Adj (e a) (e b) ∨
        (e a = e u ∧ e b = e v ∨ e a = e v ∧ e b = e u) ∧ e a ≠ e b ↔
      G.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b
    simp [e.map_rel_iff, e.injective.eq_iff]

/-- In an acyclic graph `T`, every connected graph `G` with a copy `f : G.Copy T` is isomorphic
to the induced subgraph `T.induce (Set.range f)` (i.e. `f` is automatically an induced embedding),
and `T.induce (Set.range f)` is a tree. -/
private lemma copy_to_acyclic_iso_induce {U W : Type*} [Finite U]
    {G : SimpleGraph U} {T : SimpleGraph W} (hG : G.Connected) (hT : T.IsAcyclic)
    (f : G.Copy T) :
    Nonempty (G ≃g T.induce (Set.range f)) ∧ (T.induce (Set.range f)).IsTree := by
  let S : Set W := Set.range f
  have hTS_acyc : (T.induce S).IsAcyclic := hT.induce S
  let f₀ : G →g T.induce S :=
    ⟨fun u ↦ ⟨f u, ⟨u, rfl⟩⟩, fun {a b} hab ↦ f.toHom.map_rel hab⟩
  have hf₀_bij : Function.Bijective f₀ := by
    refine ⟨fun a b h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, ⟨a, ha⟩⟩ ↦ ?_⟩
    exact ⟨a, Subtype.ext ha⟩
  have hTS_conn : (T.induce S).Connected := hG.map f₀ hf₀_bij.2
  have hTS_tree : (T.induce S).IsTree := ⟨hTS_conn, hTS_acyc⟩
  have hG_tree : G.IsTree := by
    refine ⟨hG, fun u p hp ↦ ?_⟩
    have hmap : (p.map f.toHom).IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, fun hnil ↦ hp.not_nil ((Walk.nil_map_iff _).mp (Walk.eq_nil_iff_nil.mp hnil)), ?_⟩
      · rw [Walk.isTrail_def, Walk.edges_map]
        exact hp.isTrail.edges_nodup.map (Sym2.map.injective f.injective)
      · rw [Walk.support_map]
        cases hsupp : p.support with
        | nil => exact absurd hsupp p.support_ne_nil
        | cons hd tl =>
          simp only [List.map_cons, List.tail_cons]
          have hnodup : tl.Nodup := by
            have := hp.support_nodup
            rwa [hsupp, List.tail_cons] at this
          exact hnodup.map f.injective
    exact hT (p.map f.toHom) hmap
  -- Compare edge counts of `G` and `T.induce S`: both are trees on bijective vertex sets,
  -- so every edge of `T.induce S` must already be in `G`.
  have hcardU : Nat.card U = Nat.card S := Nat.card_congr (Equiv.ofBijective f₀ hf₀_bij)
  have hcardE : G.edgeSet.ncard = (T.induce S).edgeSet.ncard := by
    have h1 := hG_tree.ncard_edgeSet_add_one
    have h2 := hTS_tree.ncard_edgeSet_add_one
    omega
  have himg_eq : Sym2.map f₀ '' G.edgeSet = (T.induce S).edgeSet := by
    refine Set.eq_of_subset_of_ncard_le (f₀.image_edgeSet_subset) ?_ (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf₀_bij.1), hcardE]
  refine ⟨⟨⟨Equiv.ofBijective f₀ hf₀_bij, fun {a b} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f₀.map_rel hadj⟩⟩⟩,
    hTS_tree⟩
  have hmem : s(f₀ a, f₀ b) ∈ Sym2.map f₀ '' G.edgeSet := by
    rw [himg_eq]; exact hadj
  rcases hmem with ⟨e, heG, heq⟩
  induction e using Sym2.ind with | _ x y =>
  have hsym : s(f₀ x, f₀ y) = s(f₀ a, f₀ b) := heq
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← hf₀_bij.1 h1, ← hf₀_bij.1 h2]; exact heG
  · rw [← hf₀_bij.1 h1, ← hf₀_bij.1 h2]; exact heG.symm

/-- Any connected component `K` of a graph `F` mapping via a copy `f : F.Copy (H ⊕g replicateGraph
k T)`
either lands wholly in `Sum.inl` (i.e., `H`) or wholly in `Sum.inr (i,
    ·)` for a unique `i : Fin k`. -/
private lemma copy_component_image_sum_replicate {U V W : Type*}
    {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W} {k : ℕ}
    (f : F.Copy (H ⊕g replicateGraph k T)) (K : F.ConnectedComponent) :
    (∀ u ∈ K.supp, ∃ v : V, f u = Sum.inl v) ∨
      ∃ i : Fin k, ∀ u ∈ K.supp, ∃ w : W, f u = Sum.inr (i, w) := by
  obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
  cases hfu₀ : f u₀ with
  | inl v₀ =>
    left
    intro u hu
    have hreach : (H ⊕g replicateGraph k T).Reachable (f u₀) (f u) :=
      (K.reachable_of_mem_supp hu₀ hu).map f.toHom
    cases hfu : f u with
    | inl v => exact ⟨v, rfl⟩
    | inr iw =>
      rw [hfu₀, hfu] at hreach
      exact (not_reachable_sum_inl_inr v₀ iw hreach).elim
  | inr iw₀ =>
    rcases iw₀ with ⟨i₀, w₀⟩
    right
    refine ⟨i₀, fun u hu ↦ ?_⟩
    have hreach : (H ⊕g replicateGraph k T).Reachable (f u₀) (f u) :=
      (K.reachable_of_mem_supp hu₀ hu).map f.toHom
    rw [hfu₀] at hreach
    cases hfu : f u with
    | inl v =>
      rw [hfu] at hreach
      exact (not_reachable_sum_inl_inr v (i₀, w₀) hreach.symm).elim
    | inr iw =>
      rcases iw with ⟨i, w⟩
      rw [hfu] at hreach
      rcases hreach with ⟨p⟩
      have hfst : ∀ {x y : V ⊕ Fin k × W} (q : (H ⊕g replicateGraph k T).Walk x y),
          ∀ (j : Fin k) (z : W), x = Sum.inr (j, z) → ∃ z' : W, y = Sum.inr (j, z') := by
        intro x y q
        induction q with
        | nil => intro j z hx; exact ⟨z, hx⟩
        | @cons a b c hab q ih =>
          intro j z ha
          subst ha
          cases b with
          | inl _ => exact absurd hab (by simp)
          | inr bw =>
            have hjb : j = bw.1 := hab.1
            subst hjb
            exact ih bw.1 bw.2 rfl
      obtain ⟨w', hw'⟩ := hfst p i₀ w₀ rfl
      have hi : i = i₀ := (Prod.mk.inj (Sum.inr.inj hw')).1
      subst hi
      exact ⟨w, rfl⟩

/-- Reindexing a copy `F ⊑ H ⊕g replicateGraph k T`: if at most `ℓ` copies of `T` receive a vertex
of `F` (i.e., `|usedIndices| ≤ ℓ`), then `F ⊑ H ⊕g replicateGraph ℓ T`. -/
private lemma isContained_sum_replicate_of_card_used_le {U V W : Type*}
    {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W} {k ℓ : ℕ}
    (f : F.Copy (H ⊕g replicateGraph k T))
    [DecidablePred fun i : Fin k ↦ ∃ u : U, ∃ w : W, f u = Sum.inr (i, w)]
    (hcard : (Finset.univ.filter fun i : Fin k ↦
      ∃ u : U, ∃ w : W, f u = Sum.inr (i, w)).card ≤ ℓ) :
    F ⊑ H ⊕g replicateGraph ℓ T := by
  let used : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ ∃ u : U, ∃ w : W, f u = Sum.inr (i, w)
  have hused_card : Fintype.card used ≤ ℓ := by
    rw [Fintype.card_coe]; exact hcard
  let eUsed : used ↪ Fin ℓ :=
    (Fintype.equivFin used).toEmbedding.trans (Fin.castLEEmb hused_card)
  let g : U → V ⊕ Fin ℓ × W := fun u ↦
    match h : f u with
    | Sum.inl v => Sum.inl v
    | Sum.inr (i, w) =>
      Sum.inr (eUsed ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, w, h⟩⟩, w)
  have hg_inl : ∀ {u : U} {v : V}, f u = Sum.inl v → g u = Sum.inl v := by
    intro u v h; simp only [g]; split <;> rename_i h'
    · exact congrArg Sum.inl (Sum.inl.inj (h'.symm.trans h))
    · exact absurd (h.symm.trans h') Sum.inl_ne_inr
  have hg_inr : ∀ {u : U} {i : Fin k} {w : W} (h : f u = Sum.inr (i, w)),
      g u = Sum.inr (eUsed ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, w, h⟩⟩, w) := by
    intro u i w h; simp only [g]; split <;> rename_i h'
    · exact absurd (h.symm.trans h') Sum.inr_ne_inl
    · obtain ⟨hi, hw⟩ := Prod.mk.inj (Sum.inr.inj (h'.symm.trans h))
      subst hi hw; rfl
  have hg_inj : Function.Injective g := by
    intro a b hab
    cases ha : f a with
    | inl va =>
      cases hb : f b with
      | inl vb =>
        rw [hg_inl ha, hg_inl hb] at hab
        exact f.injective (ha.trans ((congrArg Sum.inl (Sum.inl.inj hab)).trans hb.symm))
      | inr iwb =>
        rcases iwb with ⟨ib, wb⟩
        rw [hg_inl ha, hg_inr hb] at hab
        exact absurd hab Sum.inl_ne_inr
    | inr iwa =>
      rcases iwa with ⟨ia, wa⟩
      cases hb : f b with
      | inl vb =>
        rw [hg_inr ha, hg_inl hb] at hab
        exact absurd hab Sum.inr_ne_inl
      | inr iwb =>
        rcases iwb with ⟨ib, wb⟩
        rw [hg_inr ha, hg_inr hb] at hab
        obtain ⟨hi', hwa⟩ := Prod.mk.inj (Sum.inr.inj hab)
        have hi : ia = ib := congrArg Subtype.val (eUsed.injective hi')
        exact f.injective (ha.trans ((congrArg₂ (fun x y ↦ Sum.inr (x, y)) hi hwa).trans hb.symm))
  have hg_hom : ∀ {a b : U}, F.Adj a b → (H ⊕g replicateGraph ℓ T).Adj (g a) (g b) := by
    intro a b hab
    have hfad : (H ⊕g replicateGraph k T).Adj (f a) (f b) := f.toHom.map_rel hab
    cases ha : f a with
    | inl va =>
      cases hb : f b with
      | inl vb =>
        rw [ha, hb] at hfad
        rw [hg_inl ha, hg_inl hb]
        exact hfad
      | inr iwb =>
        rw [ha, hb] at hfad
        exact absurd hfad (by simp)
    | inr iwa =>
      rcases iwa with ⟨ia, wa⟩
      cases hb : f b with
      | inl vb =>
        rw [ha, hb] at hfad
        exact absurd hfad (by simp)
      | inr iwb =>
        rcases iwb with ⟨ib, wb⟩
        rw [ha, hb, sum_adj_inr, replicateGraph_adj] at hfad
        rcases hfad with ⟨hi, hw⟩
        rw [hg_inr ha, hg_inr hb, sum_adj_inr, replicateGraph_adj]
        exact ⟨congrArg eUsed (Subtype.ext hi), hw⟩
  exact ⟨⟨⟨g, @hg_hom⟩, hg_inj⟩⟩

/-- Decompose a finite simple graph `G` into the induced subgraph on connected components NOT
isomorphic to `T`, disjoint-summed with `k` copies of `T`, where `k` is the number of connected
components of `G` isomorphic to `T`. -/
private lemma exists_iso_sum_replicate_of_tree {V W : Type*} [Finite V]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    ∃ (m k : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (G ≃g H ⊕g replicateGraph k T) ∧
      k = {K : G.ConnectedComponent | Nonempty (K.toSimpleGraph ≃g T)}.ncard := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.ConnectedComponent
  let P : G.ConnectedComponent → Prop := fun K ↦ Nonempty (K.toSimpleGraph ≃g T)
  let A : Set V := {v : V | ¬ P (G.connectedComponentMk v)}
  let isoA : G ≃g (G.induce A) ⊕g (G.induce Aᶜ) := isoSumInduceCompl G A fun {u v} hu hv hadj ↦ by
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hPv : P (G.connectedComponentMk v) := by
      simpa [A] using hv
    exact hu (hcomp ▸ hPv)
  let TComps := Finset.univ.filter fun K : G.ConnectedComponent ↦ P K
  let k : ℕ := TComps.card
  let eTComps : TComps ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe TComps)
  have hchoice : ∀ K : TComps, K.1.toSimpleGraph ≃g T := fun K ↦
    Classical.choice (Finset.mem_filter.mp K.2).2
  -- Build isomorphism `G.induce Aᶜ ≃g replicateGraph k T`.
  have hmem_TComps : ∀ x : (Aᶜ : Set V), G.connectedComponentMk x.1 ∈ TComps := fun ⟨v, hv⟩ ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [A] using hv
  let toFun : (Aᶜ : Set V) → Fin k × W := fun x ↦
    let K : TComps := ⟨G.connectedComponentMk x.1, hmem_TComps x⟩
    (eTComps K, hchoice K ⟨x.1, ConnectedComponent.connectedComponentMk_mem⟩)
  let invFun : Fin k × W → (Aᶜ : Set V) := fun ⟨i, w⟩ ↦
    let K : TComps := eTComps.symm i
    let u := (hchoice K).symm w
    ⟨u.1, by
      change ¬ ¬ P (G.connectedComponentMk u.1)
      have huK : G.connectedComponentMk u.1 = K.1 := u.2
      rw [huK]
      exact not_not.mpr (Finset.mem_filter.mp K.2).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨v, hv⟩
    apply Subtype.ext
    dsimp only [invFun, toFun]
    let K : TComps := ⟨G.connectedComponentMk v, hmem_TComps ⟨v, hv⟩⟩
    have hK : eTComps.symm (eTComps K) = K := eTComps.symm_apply_apply K
    change ((hchoice (eTComps.symm (eTComps K))).symm
      ((hchoice K) ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)).1 = v
    rw [hK, RelIso.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro ⟨i, w⟩
    set K : TComps := eTComps.symm i
    set u : K.1.supp := (hchoice K).symm w
    have huK : G.connectedComponentMk u.1 = K.1 := u.2
    have hKeq : (⟨G.connectedComponentMk u.1, hmem_TComps (invFun (i, w))⟩ : TComps) = K :=
      Subtype.ext huK
    apply Prod.ext
    · change eTComps ⟨G.connectedComponentMk u.1, _⟩ = i
      rw [hKeq]; exact eTComps.apply_symm_apply i
    · change hchoice ⟨G.connectedComponentMk u.1, _⟩
        ⟨u.1, ConnectedComponent.connectedComponentMk_mem⟩ = w
      have hcast : ∀ (K₁ K₂ : TComps) (h : K₁ = K₂) (z : V)
          (hz₁ : z ∈ K₁.1.supp) (hz₂ : z ∈ K₂.1.supp),
          hchoice K₁ ⟨z, hz₁⟩ = hchoice K₂ ⟨z, hz₂⟩ := by
        rintro K₁ _ rfl _ _ _; rfl
      rw [hcast _ K hKeq u.1 ConnectedComponent.connectedComponentMk_mem u.2]
      exact (hchoice K).apply_symm_apply w
  let isoAc : G.induce Aᶜ ≃g replicateGraph k T :=
    { toEquiv := ⟨toFun, invFun, hleft, hright⟩
      map_rel_iff' := by
        intro x y
        change (toFun x).1 = (toFun y).1 ∧ T.Adj (toFun x).2 (toFun y).2 ↔ G.Adj x.1 y.1
        constructor
        · rintro ⟨hi, hadj⟩
          have hKeq : (⟨G.connectedComponentMk x.1, hmem_TComps x⟩ : TComps) =
              ⟨G.connectedComponentMk y.1, hmem_TComps y⟩ := eTComps.injective hi
          have hcast : ∀ (K₁ K₂ : TComps) (h : K₁ = K₂) (z : V)
              (hz₁ : z ∈ K₁.1.supp) (hz₂ : z ∈ K₂.1.supp),
              hchoice K₁ ⟨z, hz₁⟩ = hchoice K₂ ⟨z, hz₂⟩ := by
            rintro K₁ _ rfl _ _ _; rfl
          let Kx : TComps := ⟨G.connectedComponentMk x.1, hmem_TComps x⟩
          have hy_in : y.1 ∈ Kx.1.supp := (congrArg Subtype.val hKeq).symm
          have hadj' : T.Adj (hchoice Kx ⟨x.1, ConnectedComponent.connectedComponentMk_mem⟩)
              (hchoice Kx ⟨y.1, hy_in⟩) := by
            dsimp only [toFun] at hadj
            rwa [hcast _ Kx hKeq.symm y.1 ConnectedComponent.connectedComponentMk_mem hy_in] at hadj
          exact (hchoice Kx).map_rel_iff.mp hadj'
        · intro hadj
          have hcomp : G.connectedComponentMk x.1 = G.connectedComponentMk y.1 :=
            ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          have hKeq : (⟨G.connectedComponentMk x.1, hmem_TComps x⟩ : TComps) =
              ⟨G.connectedComponentMk y.1, hmem_TComps y⟩ := Subtype.ext hcomp
          refine ⟨congrArg eTComps hKeq, ?_⟩
          let Kx : TComps := ⟨G.connectedComponentMk x.1, hmem_TComps x⟩
          have hy_in : y.1 ∈ Kx.1.supp := hcomp.symm
          have hcast : ∀ (K₁ K₂ : TComps) (h : K₁ = K₂) (z : V)
              (hz₁ : z ∈ K₁.1.supp) (hz₂ : z ∈ K₂.1.supp),
              hchoice K₁ ⟨z, hz₁⟩ = hchoice K₂ ⟨z, hz₂⟩ := by
            rintro K₁ _ rfl _ _ _; rfl
          dsimp only [toFun]
          rw [hcast _ Kx hKeq.symm y.1 ConnectedComponent.connectedComponentMk_mem hy_in]
          exact (hchoice Kx).map_rel_iff.mpr hadj }
  let eA : (A : Set V) ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let H : SimpleGraph (Fin (Fintype.card A)) := (G.induce A).map eA.toEmbedding
  have hk_eq : k = {K : G.ConnectedComponent | P K}.ncard := by
    dsimp only [k]
    rw [← Set.ncard_coe_finset TComps]
    congr 1
    ext K
    simp [TComps]
  exact ⟨Fintype.card A, k, H, ⟨isoA.trans ((Iso.map eA (G.induce A)).sumCongr isoAc)⟩, hk_eq⟩

/-- For every connected component `K` of a finite graph `G`, `K.supp.ncard ≤
K.toSimpleGraph.edgeSet.ncard + 1`,
and if `¬ K.toSimpleGraph.IsTree`, then `K.supp.ncard ≤ K.toSimpleGraph.edgeSet.ncard`. -/
private lemma connectedComponent_ncard_supp_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (K : G.ConnectedComponent) [Decidable K.toSimpleGraph.IsTree] :
    K.supp.ncard ≤ K.toSimpleGraph.edgeSet.ncard + (if K.toSimpleGraph.IsTree then 1 else 0) := by
  have hconn : K.toSimpleGraph.Connected := K.connected_toSimpleGraph
  have hcard : Nat.card K.supp ≤ Nat.card K.toSimpleGraph.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  split_ifs with htree
  · exact hcard
  · by_contra hgt
    push Not at hgt
    have heq : Nat.card K.toSimpleGraph.edgeSet + 1 = Nat.card K.supp := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      omega
    exact htree ((isTree_iff_connected_and_card (G := K.toSimpleGraph)).mpr ⟨hconn, heq⟩)

end Helpers

/-! ### Uniform Stabilization Threshold for Blueprints -/

section BlueprintStabilization

/-- Uniform blueprint stabilization threshold: if `ℱ` is quasi-finite and `T` is a finite tree on
`Fin r`, then there exists `C_T ≥ 2` such that for every finite graph `H : SimpleGraph (Fin m)`:
1. (Copy-stabilization) For any `k : ℕ` and `ℓ ≥ C_T - 2`, if `F ∈ ℱ` embeds into
   `H ⊕g replicateGraph k T`, then `F` embeds into `H ⊕g replicateGraph ℓ T`.
2. (Saturation-stabilization) Either `H ⊕g replicateGraph k T` is `ℱ`-saturated for all `k ≥ C_T`,
   or `H ⊕g replicateGraph k T` is not `ℱ`-saturated for any `k ≥ C_T`. -/
theorem exists_threshold_isFamilySaturatedBlueprint
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : IsQuasiFiniteFamily ℱ)
    {r : ℕ} {T : SimpleGraph (Fin r)} (hT : T.IsTree) :
    ∃ C : ℕ, 2 ≤ C ∧
      (∀ (m k ℓ : ℕ) (H : SimpleGraph (Fin m)), C - 2 ≤ ℓ →
        ∀ F ∈ ℱ, F.2 ⊑ H ⊕g replicateGraph k T → F.2 ⊑ H ⊕g replicateGraph ℓ T) ∧
      (∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∀ k ≥ C, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) ∨
        (∀ k ≥ C, ¬ IsFamilySaturated ℱ (H ⊕g replicateGraph k T))) := by
  classical
  -- For every subset `S : Finset (Fin r)` inducing a tree in `T`, pick the quasi-finiteness bound
  -- `b S`.
  have hbound : ∀ S : Finset (Fin r), (T.induce (S : Set (Fin r))).IsTree →
      ∃ b : ℕ, ∀ F ∈ ℱ, ∀ [Fintype F.2.ConnectedComponent],
        (Finset.univ.filter fun K : F.2.ConnectedComponent ↦
          Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r)))).card ≤ b := by
    intro S hST
    let eS : (S : Set (Fin r)) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let isoS : T.induce (S : Set (Fin r)) ≃g (T.induce (S : Set (Fin r))).map eS.toEmbedding :=
      Iso.map eS (T.induce (S : Set (Fin r)))
    obtain ⟨b, hb⟩ := hℱ S.card ((T.induce (S : Set (Fin r))).map eS.toEmbedding)
      (isoS.isTree_iff.mp hST)
    refine ⟨b, fun F hF _ ↦ ?_⟩
    have hcard_eq :
        (Finset.univ.filter fun K : F.2.ConnectedComponent ↦
          Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r)))).card =
        {K : F.2.ConnectedComponent |
          Nonempty (K.toSimpleGraph ≃g (T.induce (S : Set (Fin r))).map eS.toEmbedding)}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext K
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred]
      exact ⟨fun ⟨e⟩ ↦ ⟨e.trans isoS⟩, fun ⟨e⟩ ↦ ⟨e.trans isoS.symm⟩⟩
    rw [hcard_eq]
    exact hb F hF
  let b : Finset (Fin r) → ℕ := fun S ↦
    if h : (T.induce (S : Set (Fin r))).IsTree then Classical.choose (hbound S h) else 0
  have hb_spec : ∀ S : Finset (Fin r), (h : (T.induce (S : Set (Fin r))).IsTree) →
      ∀ F ∈ ℱ, ∀ [Fintype F.2.ConnectedComponent],
        (Finset.univ.filter fun K : F.2.ConnectedComponent ↦
          Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r)))).card ≤ b S := by
    intro S h F hF _
    simp only [b, h, ↓reduceDIte]
    exact Classical.choose_spec (hbound S h) F hF
  let M : ℕ := ∑ S : Finset (Fin r), b S
  -- Step 1: copy-stabilization for arbitrary finite graph `H` (polymorphic in vertex type for
  -- reuse!).
  have hcopy_poly : ∀ {V : Type} (H : SimpleGraph V) (k ℓ : ℕ), M ≤ ℓ →
      ∀ F ∈ ℱ, F.2 ⊑ H ⊕g replicateGraph k T → F.2 ⊑ H ⊕g replicateGraph ℓ T := by
    intro V H k ℓ hℓ F hF ⟨f⟩
    cases nonempty_fintype F.2.ConnectedComponent
    let used : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ ∃ u : Fin F.1, ∃ w : Fin r, f u = Sum.inr (i, w)
    -- Every used index `i` is hit by some connected component `K` of `F` that maps wholly into
    -- copy `i`.
    let treeComps : Finset F.2.ConnectedComponent :=
      Finset.univ.filter fun K : F.2.ConnectedComponent ↦
        ∃ i : Fin k, ∀ u ∈ K.supp, ∃ w : Fin r, f u = Sum.inr (i, w)
    have hused_le : used.card ≤ treeComps.card := by
      -- Map each `i ∈ used` to a component `K ∈ treeComps` mapping into copy `i`.
      have hex : ∀ i ∈ used, ∃ K ∈ treeComps, ∀ u ∈ K.supp, ∃ w : Fin r, f u = Sum.inr (i, w) := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨u, w, hfu⟩
        let K := F.2.connectedComponentMk u
        rcases copy_component_image_sum_replicate f K with hL | ⟨j, hR⟩
        · obtain ⟨v, hv⟩ := hL u ConnectedComponent.connectedComponentMk_mem
          exact absurd (hfu.symm.trans hv) Sum.inr_ne_inl
        · obtain ⟨w', hw'⟩ := hR u ConnectedComponent.connectedComponentMk_mem
          have hij : i = j := (Prod.mk.inj (Sum.inr.inj (hfu.symm.trans hw'))).1
          subst hij
          exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hR⟩, hR⟩
      choose g hg_mem hg_prop using hex
      have hcard_le : used.card ≤ (used.attach.image fun i ↦ g i.1 i.2).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach).ge
        · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
          dsimp only at hEq
          apply Subtype.ext
          obtain ⟨u, hu⟩ := (g i₁ hi₁).nonempty_supp
          obtain ⟨w₁, hw₁⟩ := hg_prop i₁ hi₁ u hu
          have hu₂ : u ∈ (g i₂ hi₂).supp := hEq ▸ hu
          obtain ⟨w₂, hw₂⟩ := hg_prop i₂ hi₂ u hu₂
          exact (Prod.mk.inj (Sum.inr.inj (hw₁.symm.trans hw₂))).1
      refine hcard_le.trans (Finset.card_le_card ?_)
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨⟨i, hi⟩, _, rfl⟩
      exact hg_mem i hi
    -- Every `K ∈ treeComps` embeds as a copy into `T`, so `K.toSimpleGraph ≃g T.induce S` for some
    -- subtree `S`.
    have hK_subtree : ∀ K ∈ treeComps, ∃ S : Finset (Fin r),
        (T.induce (S : Set (Fin r))).IsTree ∧
        Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r))) := by
      intro K hK
      rcases (Finset.mem_filter.mp hK).2 with ⟨i, hi⟩
      choose wfun hwfun using fun u : K.supp ↦ hi u.1 u.2
      have hw_inj : Function.Injective wfun := fun a b hab ↦ by
        apply Subtype.ext
        exact f.injective ((hwfun a).trans ((congrArg (fun z ↦ Sum.inr (i,
            z)) hab).trans (hwfun b).symm))
      have hw_hom : ∀ {a b : K.supp}, K.toSimpleGraph.Adj a b → T.Adj (wfun a) (wfun b) := by
        intro a b hab
        have hfad : (H ⊕g replicateGraph k T).Adj (f a.1) (f b.1) := f.toHom.map_rel hab
        rw [hwfun a, hwfun b, sum_adj_inr, replicateGraph_adj] at hfad
        exact hfad.2
      let fK : K.toSimpleGraph.Copy T := ⟨⟨wfun, @hw_hom⟩, hw_inj⟩
      obtain ⟨hiso, htree⟩ := copy_to_acyclic_iso_induce K.connected_toSimpleGraph hT.isAcyclic fK
      let S : Finset (Fin r) := (Set.range fK).toFinset
      have hScoe : (S : Set (Fin r)) = Set.range fK := Set.coe_toFinset _
      exact ⟨S, hScoe.symm ▸ htree, hScoe.symm ▸ hiso⟩
    have htreeComps_le : treeComps.card ≤ M := by
      let subs : Finset (Finset (Fin r)) :=
        Finset.univ.filter fun S : Finset (Fin r) ↦ (T.induce (S : Set (Fin r))).IsTree
      have hsub : treeComps ⊆ subs.biUnion fun S ↦
          Finset.univ.filter fun K : F.2.ConnectedComponent ↦
            Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r))) := by
        intro K hK
        obtain ⟨S, hST, hiso⟩ := hK_subtree K hK
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hST⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩⟩
      calc
        treeComps.card ≤
            (subs.biUnion fun S ↦ Finset.univ.filter fun K : F.2.ConnectedComponent ↦
              Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r)))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ S ∈ subs, (Finset.univ.filter fun K : F.2.ConnectedComponent ↦
              Nonempty (K.toSimpleGraph ≃g T.induce (S : Set (Fin r)))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ S ∈ subs, b S :=
          Finset.sum_le_sum fun S hS ↦ hb_spec S (Finset.mem_filter.mp hS).2 F hF
        _ ≤ ∑ S : Finset (Fin r), b S :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact isContained_sum_replicate_of_card_used_le f (hused_le.trans (htreeComps_le.trans hℓ))
  -- Corollary of `hcopy_poly`: if `H ⊕g replicateGraph k T` is not `ℱ`-free and `M ≤ ℓ`,
  -- then `H ⊕g replicateGraph ℓ T` is not `ℱ`-free.
  have hnot_free_poly : ∀ {V : Type} (H : SimpleGraph V) (k ℓ : ℕ), M ≤ ℓ →
      ¬ FamilyFree ℱ (H ⊕g replicateGraph k T) → ¬ FamilyFree ℱ (H ⊕g replicateGraph ℓ T) := by
    intro V H k ℓ hℓ hnf hfree
    apply hnf
    intro F hF hFk
    exact hfree F hF (hcopy_poly H k ℓ hℓ F hF hFk)
  -- Step 2: saturation stabilization with `C = M + 2`.
  refine ⟨M + 2, by omega, fun m k ℓ H hℓ F hF hFk ↦ hcopy_poly H k ℓ (by omega) F hF hFk, ?_⟩
  intro m H
  by_cases hex : ∃ k ≥ M + 2, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)
  · left
    obtain ⟨k, hk, hsatk⟩ := hex
    intro ℓ hℓ
    -- `H ⊕g replicateGraph ℓ T` is `ℱ`-free because `k ≥ M`.
    refine ⟨?_, ?_⟩
    · by_contra hnf
      exact hnot_free_poly H ℓ k (by omega) hnf hsatk.familyFree
    · -- Adding any missing edge `u v` to `H ⊕g replicateGraph ℓ T` destroys `ℱ`-freeness.
      intro u v hne hadj
      cases u with
      | inl u₀ =>
        cases v with
        | inl v₀ =>
          -- Case 1: both `u, v ∈ H`.
          have hne₀ : u₀ ≠ v₀ := fun h ↦ hne (congrArg Sum.inl h)
          have hadj₀ : ¬ (H ⊕g replicateGraph k T).Adj (Sum.inl u₀) (Sum.inl v₀) := by
            simpa using hadj
          have hnf_k : ¬ FamilyFree ℱ ((H ⊔ SimpleGraph.edge u₀ v₀) ⊕g replicateGraph k T) := by
            rw [← (sumSupEdgeInlIso H (replicateGraph k T) u₀ v₀).familyFree_iff]
            exact hsatk.not_familyFree_sup_edge (fun h ↦ hne₀ (Sum.inl.inj h)) hadj₀
          rw [(sumSupEdgeInlIso H (replicateGraph ℓ T) u₀ v₀).familyFree_iff]
          exact hnot_free_poly (H ⊔ SimpleGraph.edge u₀ v₀) k ℓ (by omega) hnf_k
        | inr iv =>
          -- Case 2: `u ∈ H` and `v = (i, w)` in copy `i` of `T`.
          rcases iv with ⟨i, w⟩
          have hk1 : 1 ≤ k := by omega
          have hℓ1 : 1 ≤ ℓ := by omega
          let σℓ : Equiv.Perm (Fin ℓ) := Equiv.swap i ⟨0, by omega⟩
          let isoℓ₁ : ((H ⊕g replicateGraph ℓ T) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr (i,
              w))) ≃g
              ((H ⊕g replicateGraph ℓ T) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr (⟨0,
                  by omega⟩, w))) := by
            simpa [sumReplicatePermIso, σℓ] using
              isoSupEdge (sumReplicatePermIso H T σℓ) (Sum.inl u₀) (Sum.inr (i, w))
          let H₁ : SimpleGraph (Fin m ⊕ Fin r) :=
            (H ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr w)
          let iso_n : ∀ {n : ℕ} (hn : 1 ≤ n),
              ((H ⊕g replicateGraph n T) ⊔ SimpleGraph.edge (Sum.inl u₀) (Sum.inr (⟨0,
                  by omega⟩, w))) ≃g
                (H₁ ⊕g replicateGraph (n - 1) T) := fun {n} hn ↦
            (isoSupEdge (sumReplicateSplitOneIso H T hn) (Sum.inl u₀)
              (Sum.inr (⟨0, by omega⟩, w))).trans
              (sumSupEdgeInlIso (H ⊕g T) (replicateGraph (n - 1) T) (Sum.inl u₀) (Sum.inr w))
          have hnf_k : ¬ FamilyFree ℱ (H₁ ⊕g replicateGraph (k - 1) T) := by
            rw [← (iso_n hk1).familyFree_iff]
            exact hsatk.not_familyFree_sup_edge Sum.inl_ne_inr (by simp)
          rw [isoℓ₁.familyFree_iff, (iso_n hℓ1).familyFree_iff]
          exact hnot_free_poly H₁ (k - 1) (ℓ - 1) (by omega) hnf_k
      | inr iu =>
        rcases iu with ⟨i, u₀⟩
        cases v with
        | inl v₀ =>
          -- Symmetric to Case 2 using `edge_comm`.
          rw [SimpleGraph.edge_comm]
          have hk1 : 1 ≤ k := by omega
          have hℓ1 : 1 ≤ ℓ := by omega
          let σℓ : Equiv.Perm (Fin ℓ) := Equiv.swap i ⟨0, by omega⟩
          let isoℓ₁ : ((H ⊕g replicateGraph ℓ T) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr (i,
              u₀))) ≃g
              ((H ⊕g replicateGraph ℓ T) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr (⟨0,
                  by omega⟩, u₀))) := by
            simpa [sumReplicatePermIso, σℓ] using
              isoSupEdge (sumReplicatePermIso H T σℓ) (Sum.inl v₀) (Sum.inr (i, u₀))
          let H₁ : SimpleGraph (Fin m ⊕ Fin r) :=
            (H ⊕g T) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr u₀)
          let iso_n : ∀ {n : ℕ} (hn : 1 ≤ n),
              ((H ⊕g replicateGraph n T) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr (⟨0,
                  by omega⟩, u₀))) ≃g
                (H₁ ⊕g replicateGraph (n - 1) T) := fun {n} hn ↦
            (isoSupEdge (sumReplicateSplitOneIso H T hn) (Sum.inl v₀)
              (Sum.inr (⟨0, by omega⟩, u₀))).trans
              (sumSupEdgeInlIso (H ⊕g T) (replicateGraph (n - 1) T) (Sum.inl v₀) (Sum.inr u₀))
          have hnf_k : ¬ FamilyFree ℱ (H₁ ⊕g replicateGraph (k - 1) T) := by
            rw [← (iso_n hk1).familyFree_iff]
            exact hsatk.not_familyFree_sup_edge Sum.inl_ne_inr (by simp)
          rw [isoℓ₁.familyFree_iff, (iso_n hℓ1).familyFree_iff]
          exact hnot_free_poly H₁ (k - 1) (ℓ - 1) (by omega) hnf_k
        | inr jv =>
          rcases jv with ⟨j, v₀⟩
          by_cases hij : i = j
          · -- Case 3: `u, v` in the same copy `i` of `T`.
            subst hij
            have hne₀ : u₀ ≠ v₀ := fun h ↦ hne (congrArg (fun z ↦ Sum.inr (i, z)) h)
            have hadj₀ : ¬ T.Adj u₀ v₀ := by simpa using hadj
            have hk1 : 1 ≤ k := by omega
            have hℓ1 : 1 ≤ ℓ := by omega
            let σℓ : Equiv.Perm (Fin ℓ) := Equiv.swap i ⟨0, by omega⟩
            let isoℓ₁ : ((H ⊕g replicateGraph ℓ T) ⊔ SimpleGraph.edge (Sum.inr (i,
                u₀)) (Sum.inr (i, v₀))) ≃g
                ((H ⊕g replicateGraph ℓ T) ⊔
                  SimpleGraph.edge (Sum.inr (⟨0, by omega⟩, u₀)) (Sum.inr (⟨0, by omega⟩,
                      v₀))) := by
              simpa [sumReplicatePermIso, σℓ] using
                isoSupEdge (sumReplicatePermIso H T σℓ) (Sum.inr (i, u₀)) (Sum.inr (i, v₀))
            let H₁ : SimpleGraph (Fin m ⊕ Fin r) :=
              (H ⊕g T) ⊔ SimpleGraph.edge (Sum.inr u₀) (Sum.inr v₀)
            let iso_n : ∀ {n : ℕ} (hn : 1 ≤ n),
                ((H ⊕g replicateGraph n T) ⊔
                  SimpleGraph.edge (Sum.inr (⟨0, by omega⟩, u₀)) (Sum.inr (⟨0, by omega⟩, v₀))) ≃g
                  (H₁ ⊕g replicateGraph (n - 1) T) := fun {n} hn ↦
              (isoSupEdge (sumReplicateSplitOneIso H T hn)
                (Sum.inr (⟨0, by omega⟩, u₀)) (Sum.inr (⟨0, by omega⟩, v₀))).trans
                (sumSupEdgeInlIso (H ⊕g T) (replicateGraph (n - 1) T)
                  (Sum.inr u₀) (Sum.inr v₀))
            have hnf_k : ¬ FamilyFree ℱ (H₁ ⊕g replicateGraph (k - 1) T) := by
              rw [← (iso_n hk1).familyFree_iff]
              refine hsatk.not_familyFree_sup_edge ?_ (by simpa using hadj₀)
              intro hEq
              exact hne₀ (Prod.mk.inj (Sum.inr.inj hEq)).2
            rw [isoℓ₁.familyFree_iff, (iso_n hℓ1).familyFree_iff]
            exact hnot_free_poly H₁ (k - 1) (ℓ - 1) (by omega) hnf_k
          · -- Case 4: `u` in copy `i`, `v` in copy `j` with `i ≠ j`.
            have hk2 : 2 ≤ k := by omega
            have hℓ2 : 2 ≤ ℓ := by omega
            let i0 : Fin ℓ := ⟨0, by omega⟩
            let i1 : Fin ℓ := ⟨1, by omega⟩
            let σ₁ : Equiv.Perm (Fin ℓ) := Equiv.swap i i0
            let σ₂ : Equiv.Perm (Fin ℓ) := Equiv.swap (σ₁ j) i1
            let σ : Equiv.Perm (Fin ℓ) := σ₁.trans σ₂
            have hσi : σ i = i0 := by
              have hne01 : i0 ≠ i1 := by
                intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
              have hσ1j_ne : σ₁ j ≠ i0 := by
                intro h
                exact hij (σ₁.injective (by simp [σ₁, h])).symm
              change σ₂ (σ₁ i) = i0
              simp only [σ₁, Equiv.swap_apply_left, σ₂]
              exact Equiv.swap_apply_of_ne_of_ne hσ1j_ne.symm hne01
            have hσj : σ j = i1 := by
              change σ₂ (σ₁ j) = i1
              exact Equiv.swap_apply_left _ _
            let isoℓ₁ : ((H ⊕g replicateGraph ℓ T) ⊔
                  SimpleGraph.edge (Sum.inr (i, u₀)) (Sum.inr (j, v₀))) ≃g
                ((H ⊕g replicateGraph ℓ T) ⊔
                  SimpleGraph.edge (Sum.inr (i0, u₀)) (Sum.inr (i1, v₀))) := by
              have h1 := isoSupEdge (sumReplicatePermIso H T σ) (Sum.inr (i, u₀)) (Sum.inr (j, v₀))
              simpa [sumReplicatePermIso, hσi, hσj] using h1
            let H₂ : SimpleGraph (Fin m ⊕ Fin 2 × Fin r) :=
              (H ⊕g replicateGraph 2 T) ⊔
                SimpleGraph.edge (Sum.inr (⟨0, by decide⟩, u₀)) (Sum.inr (⟨1, by decide⟩, v₀))
            let iso2_n : ∀ {n : ℕ} (hn : 2 ≤ n),
                ((H ⊕g replicateGraph n T) ⊔
                  SimpleGraph.edge (Sum.inr (⟨0, by omega⟩, u₀)) (Sum.inr (⟨1, by omega⟩, v₀))) ≃g
                  (H₂ ⊕g replicateGraph (n - 2) T) := fun {n} hn ↦
              (isoSupEdge (sumReplicateSplitTwoIso H T hn)
                (Sum.inr (⟨0, by omega⟩, u₀)) (Sum.inr (⟨1, by omega⟩, v₀))).trans
                (sumSupEdgeInlIso (H ⊕g replicateGraph 2 T) (replicateGraph (n - 2) T)
                  (Sum.inr (⟨0, by decide⟩, u₀)) (Sum.inr (⟨1, by decide⟩, v₀)))
            have hnf_k : ¬ FamilyFree ℱ (H₂ ⊕g replicateGraph (k - 2) T) := by
              rw [← (iso2_n hk2).familyFree_iff]
              refine hsatk.not_familyFree_sup_edge ?_ ?_
              · intro hEq
                have h01 := (Prod.mk.inj (Sum.inr.inj hEq)).1
                exact absurd (congrArg Fin.val h01) (by simp)
              · simp
            rw [isoℓ₁.familyFree_iff, (iso2_n hℓ2).familyFree_iff]
            exact hnot_free_poly H₂ (k - 2) (ℓ - 2) (by omega) hnf_k
  · right
    push Not at hex
    exact hex

/-- If `(H, T)` is an `ℱ`-saturated blueprint and `H ⊕g replicateGraph k T` has stabilized above
`C`, then `H ⊕g replicateGraph k T` is `ℱ`-saturated for every `k ≥ C`. -/
theorem isFamilySaturated_of_blueprint_ge {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {m r C : ℕ} {H : SimpleGraph (Fin m)} {T : SimpleGraph (Fin r)}
    (hstab : (∀ k ≥ C, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) ∨
      (∀ k ≥ C, ¬ IsFamilySaturated ℱ (H ⊕g replicateGraph k T)))
    (hbp : IsFamilySaturatedBlueprint ℱ H T) :
    ∀ k ≥ C, IsFamilySaturated ℱ (H ⊕g replicateGraph k T) := by
  rcases hstab with hsat | hnsat
  · exact hsat
  · obtain ⟨_, K, hK⟩ := hbp
    exact absurd (hK (max C K) (le_max_right C K)) (hnsat (max C K) (le_max_left C K))

end BlueprintStabilization

/-! ### Edge Lower Bound Outside Small Blueprints -/

section EdgeLowerBound

/-- Edge lower bound outside small blueprints: for every quasi-finite family `ℱ` and every
integer `r ≥ 1`, there exists a constant `C_r : ℕ` such that every `ℱ`-saturated finite graph
`G : SimpleGraph (Fin n)` not isomorphic to `H ⊕g replicateGraph k T` for any `ℱ`-saturated
blueprint `(H, T)` with `|T| < r` satisfies `(r - 1) * n ≤ r * (G.edgeSet.ncard + C_r)` and
`(1 - 1 / (r : ℝ)) * n - C_r ≤ G.edgeSet.ncard`. -/
theorem le_card_edgeSet_of_not_blueprint
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : IsQuasiFiniteFamily ℱ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsFamilySaturated ℱ G →
      (∀ (q m k : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin q)),
        q < r → IsFamilySaturatedBlueprint ℱ H T → ¬ Nonempty (G ≃g H ⊕g replicateGraph k T)) →
      (r - 1) * n ≤ r * (G.edgeSet.ncard + C_r) ∧
        (1 - 1 / (r : ℝ)) * (n : ℝ) - (C_r : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
  classical
  -- Choose the stabilization threshold `C_T` for every tree `T` on `Fin q` (`q < r`).
  have hCT : ∀ (q : Fin r) (T : SimpleGraph (Fin q.1)), T.IsTree →
      ∃ C : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∀ k ≥ C, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) ∨
        (∀ k ≥ C, ¬ IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) := by
    intro q T hT
    obtain ⟨C, _, _, hstab⟩ := exists_threshold_isFamilySaturatedBlueprint hℱ hT
    exact ⟨C, hstab⟩
  let CT : ∀ q : Fin r, SimpleGraph (Fin q.1) → ℕ := fun q T ↦
    if h : T.IsTree then Classical.choose (hCT q T h) else 0
  have hCT_spec : ∀ (q : Fin r) (T : SimpleGraph (Fin q.1)) (h : T.IsTree)
      (m : ℕ) (H : SimpleGraph (Fin m)),
      (∀ k ≥ CT q T, IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) ∨
      (∀ k ≥ CT q T, ¬ IsFamilySaturated ℱ (H ⊕g replicateGraph k T)) := by
    intro q T h m H
    simp only [CT, h, ↓reduceDIte]
    exact Classical.choose_spec (hCT q T h) m H
  let C_r : ℕ := ∑ q : Fin r, ∑ T : SimpleGraph (Fin q.1), CT q T
  refine ⟨C_r, fun n G hGsat hnotbp ↦ ?_⟩
  cases nonempty_fintype G.ConnectedComponent
  -- Partition tree connected components of `G` into small (`|K| < r`) and large (`|K| ≥ r`).
  let treeComps : Finset G.ConnectedComponent :=
    Finset.univ.filter fun K : G.ConnectedComponent ↦ K.toSimpleGraph.IsTree
  let smallTrees : Finset G.ConnectedComponent :=
    treeComps.filter fun K ↦ K.supp.ncard < r
  let largeTrees : Finset G.ConnectedComponent :=
    treeComps.filter fun K ↦ r ≤ K.supp.ncard
  have htree_part : treeComps.card = smallTrees.card + largeTrees.card := by
    have hunion : smallTrees ∪ largeTrees = treeComps := by
      ext K; simp only [Finset.mem_union, smallTrees, largeTrees, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hlt : K.supp.ncard < r <;>
          [exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩]
    have hdisj : Disjoint smallTrees largeTrees := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound `smallTrees.card ≤ C_r`.
  have hsmall_le : smallTrees.card ≤ C_r := by
    -- Every `K ∈ smallTrees` is isomorphic to some tree `T` on `Fin q` with `q < r`.
    have hcover : smallTrees ⊆
        Finset.univ.biUnion fun q : Fin r ↦
          (Finset.univ.filter fun T : SimpleGraph (Fin q.1) ↦ T.IsTree).biUnion fun T ↦
            Finset.univ.filter fun K : G.ConnectedComponent ↦ Nonempty (K.toSimpleGraph ≃g T) := by
      intro K hK
      have hKt : K.toSimpleGraph.IsTree := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2
      have hKq : K.supp.ncard < r := (Finset.mem_filter.mp hK).2
      let q : Fin r := ⟨K.supp.ncard, hKq⟩
      have hcardK : Fintype.card K.supp = q.1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      let eK : K.supp ≃ Fin q.1 := Fintype.equivFinOfCardEq hcardK
      let T : SimpleGraph (Fin q.1) := K.toSimpleGraph.map eK.toEmbedding
      let isoK : K.toSimpleGraph ≃g T := Iso.map eK K.toSimpleGraph
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isoK.isTree_iff.mp hKt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨isoK⟩⟩
    -- For each tree `T` on `Fin q.1`, at most `CT q T` components of `G` are isomorphic to `T`.
    have hcomp_lt : ∀ (q : Fin r) (T : SimpleGraph (Fin q.1)), T.IsTree →
        (Finset.univ.filter fun K : G.ConnectedComponent ↦
          Nonempty (K.toSimpleGraph ≃g T)).card ≤ CT q T := by
      intro q T hT
      obtain ⟨m, k, H, ⟨hiso⟩, hk⟩ := exists_iso_sum_replicate_of_tree G T
      have hk_card :
          (Finset.univ.filter fun K : G.ConnectedComponent ↦
            Nonempty (K.toSimpleGraph ≃g T)).card = k := by
        rw [hk, ← Set.ncard_coe_finset]
        congr 1
        ext K
        simp
      rw [hk_card]
      by_contra hge
      push Not at hge
      have hsat_hk : IsFamilySaturated ℱ (H ⊕g replicateGraph k T) :=
        hiso.isFamilySaturated_iff.mp hGsat
      rcases hCT_spec q T hT m H with hsat_all | hnsat_all
      · exact hnotbp q.1 m k H T q.2 ⟨hT, CT q T, hsat_all⟩ ⟨hiso⟩
      · exact hnsat_all k (by omega) hsat_hk
    calc
      smallTrees.card
        ≤ (Finset.univ.biUnion fun q : Fin r ↦
            (Finset.univ.filter fun T : SimpleGraph (Fin q.1) ↦ T.IsTree).biUnion fun T ↦
              Finset.univ.filter fun K : G.ConnectedComponent ↦
                Nonempty (K.toSimpleGraph ≃g T)).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ q : Fin r,
            ((Finset.univ.filter fun T : SimpleGraph (Fin q.1) ↦ T.IsTree).biUnion fun T ↦
              Finset.univ.filter fun K : G.ConnectedComponent ↦
                Nonempty (K.toSimpleGraph ≃g T)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q : Fin r,
            ∑ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin q.1) ↦ T.IsTree),
              (Finset.univ.filter fun K : G.ConnectedComponent ↦
                Nonempty (K.toSimpleGraph ≃g T)).card :=
          Finset.sum_le_sum fun q _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ q : Fin r,
            ∑ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin q.1) ↦ T.IsTree), CT q T :=
          Finset.sum_le_sum fun q _ ↦
            Finset.sum_le_sum fun T hT ↦ hcomp_lt q T (Finset.mem_filter.mp hT).2
      _ ≤ ∑ q : Fin r, ∑ T : SimpleGraph (Fin q.1), CT q T :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  -- Bound `r * largeTrees.card ≤ n`.
  have hlarge_le : r * largeTrees.card ≤ n := by
    have hsum_supp : ∑ K : G.ConnectedComponent, K.supp.ncard = n := by
      have h := G.sum_connectedComponent_ncard_supp
      rwa [Nat.card_fin] at h
    calc
      r * largeTrees.card = ∑ _K ∈ largeTrees, r := by simp [mul_comm]
      _ ≤ ∑ K ∈ largeTrees, K.supp.ncard :=
        Finset.sum_le_sum fun K hK ↦ (Finset.mem_filter.mp hK).2
      _ ≤ ∑ K : G.ConnectedComponent, K.supp.ncard :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = n := hsum_supp
  -- Sum `K.supp.ncard ≤ K.toSimpleGraph.edgeSet.ncard + 1_{K is tree}` over all components `K`.
  have hn_le : n ≤ G.edgeSet.ncard + treeComps.card := by
    have hsum_supp : ∑ K : G.ConnectedComponent, K.supp.ncard = n := by
      have h := G.sum_connectedComponent_ncard_supp
      rwa [Nat.card_fin] at h
    have hsum_edge : ∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard = G.edgeSet.ncard :=
      G.sum_connectedComponent_ncard_edgeSet
    have hsum_ind :
        ∑ K : G.ConnectedComponent, (if K.toSimpleGraph.IsTree then 1 else 0) = treeComps.card := by
      simp [treeComps]
    calc
      n = ∑ K : G.ConnectedComponent, K.supp.ncard := hsum_supp.symm
      _ ≤ ∑ K : G.ConnectedComponent,
            (K.toSimpleGraph.edgeSet.ncard + if K.toSimpleGraph.IsTree then 1 else 0) :=
        Finset.sum_le_sum fun K _ ↦ connectedComponent_ncard_supp_le K
      _ = (∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard) +
            (∑ K : G.ConnectedComponent, if K.toSimpleGraph.IsTree then 1 else 0) :=
        Finset.sum_add_distrib
      _ = G.edgeSet.ncard + treeComps.card := by rw [hsum_edge, hsum_ind]
  -- Combine `n ≤ e(G) + smallTrees + largeTrees`, `smallTrees ≤ C_r`, `r * largeTrees ≤ n`.
  have hint : (r - 1) * n ≤ r * (G.edgeSet.ncard + C_r) := by
    have h1 : r * n ≤ r * G.edgeSet.ncard + r * smallTrees.card + r * largeTrees.card := by
      have h0 : r * n ≤ r * (G.edgeSet.ncard + (smallTrees.card + largeTrees.card)) :=
        Nat.mul_le_mul_left r (by omega)
      linarith
    have h2 : r * smallTrees.card ≤ r * C_r := Nat.mul_le_mul_left r hsmall_le
    have h3 : (r - 1) * n + n = r * n := by
      cases r with
      | zero => omega
      | succ r' => simp [Nat.succ_mul]
    linarith
  refine ⟨hint, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hintR : ((r : ℝ) - 1) * (n : ℝ) ≤ (r : ℝ) * ((G.edgeSet.ncard : ℝ) + (C_r : ℝ)) := by
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr]
    have hcast : ((r - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (r : ℝ) * ((G.edgeSet.ncard : ℝ) + (C_r : ℝ)) := by
      exact_mod_cast hint
    rwa [hsub] at hcast
  have hdiv : ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) + (C_r : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    linarith
  have hfrac : (1 - 1 / (r : ℝ)) = ((r : ℝ) - 1) / (r : ℝ) := by
    field_simp
  rw [hfrac]
  linarith

/-- For any `r ≥ 1`, there exists `C_r : ℕ` such that for all `n : ℕ` whose residues mod `q` lie
outside `blueprintResidues ℱ q` for every `1 ≤ q < r`,
`(r - 1) * n ≤ r * (familySat n ℱ + C_r)` and `(1 - 1 / r) * n - C_r ≤ familySat n ℱ`. -/
theorem le_familySat_of_not_mem_blueprintResidues
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥)
    (hℱ : IsQuasiFiniteFamily ℱ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℕ, ∀ n : ℕ,
      (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ blueprintResidues ℱ q) →
      (r - 1) * n ≤ r * (familySat n ℱ + C_r) ∧
        (1 - 1 / (r : ℝ)) * (n : ℝ) - (C_r : ℝ) ≤ (familySat n ℱ : ℝ) := by
  obtain ⟨C_r, hCr⟩ := le_card_edgeSet_of_not_blueprint hℱ hr
  refine ⟨C_r, fun n hnot ↦ ?_⟩
  obtain ⟨G, hGsat, hGcard⟩ := exists_isFamilySaturated_ncard_edgeSet_eq
    (familySatSet_nonempty_of_forall_ne_bot n hpos)
  rw [← hGcard]
  refine hCr n G hGsat fun q m k H T hqr hbp ⟨hiso⟩ ↦ ?_
  have hqpos : 1 ≤ q := by
    have hne_q : Nonempty (Fin q) := hbp.isTree.connected.nonempty
    exact Nat.succ_le_of_lt (by simpa using Fintype.card_pos_iff.mpr hne_q)
  have hn_eq : n = m + k * q := by
    have hcard := Fintype.card_congr hiso.toEquiv
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at hcard
    exact hcard
  have hmod : (n : ZMod q) = (m : ZMod q) := by
    rw [hn_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  exact hnot q hqpos hqr ⟨m, H, T, hbp, hmod.symm⟩

end EdgeLowerBound

end Papers.arxiv_2401_10847
