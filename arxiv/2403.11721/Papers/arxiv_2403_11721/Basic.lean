module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Foundations for Three-Copy Packings of 2-Factors

This module defines vertex-disjoint unions of cycles (`twoFactor`), packings of three copies
of a graph (`IsThreePacking`, `HasThreePacking`), distinctness and uniqueness of three-copy
packings (`HasTwoDistinctThreePackings`, `HasUniqueThreePacking`), and the Oberwolfach relation
(`HasOberwolfachSolution`), and establishes the foundational observations and small obstructions.

## Main declarations

- `Papers.arxiv_2403_11721.TwoFactorVertex`, `Papers.arxiv_2403_11721.twoFactor`:
  canonical realization of $C_{n_1} \cup \dots \cup C_{n_k}$ via `SimpleGraph.cycleGraph` and
  disjoint sums `⊕g`, with `Fin`-indexing and permutation invariance.
- `Papers.arxiv_2403_11721.IsThreePacking`, `Papers.arxiv_2403_11721.packingGraph`,
  `Papers.arxiv_2403_11721.IsInjectionPacking`: three pairwise edge-disjoint copies of a graph
  and their edge sum, with equivalence to the vertex-injection definition.
- `Papers.arxiv_2403_11721.HasThreePacking`,
  `Papers.arxiv_2403_11721.HasTwoDistinctThreePackings`,
  `Papers.arxiv_2403_11721.HasUniqueThreePacking`: existence, multiplicity, and uniqueness.
- `Papers.arxiv_2403_11721.oberwolfach_implies_hasThreePacking` (Observation `existence`),
  `Papers.arxiv_2403_11721.oberwolfach_uniqueness` (Observation `uniqueness`).
- `Papers.arxiv_2403_11721.not_hasThreePacking_of_isRegularOfDegree_two_lt_seven`,
  `Papers.arxiv_2403_11721.not_hasThreePacking_two_C3`: non-packability of $C_3, C_4, C_5, C_6$
  and $2C_3$.

## Source correspondence

- `main.tex:44`: disjoint union and edge sum `packingGraph`.
- `main.tex:85-88`: `IsInjectionPacking`, `IsThreePacking`, `HasTwoDistinctThreePackings`,
  `HasUniqueThreePacking`.
- `main.tex:113-115` (`Observation existence`): `oberwolfach_implies_hasThreePacking`.
- `main.tex:118-120` (`Observation uniqueness`): `oberwolfach_uniqueness`.
- `main.tex:159, 196`: `not_hasThreePacking_of_isRegularOfDegree_two_lt_seven` and
  `not_hasThreePacking_two_C3`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset

section TwoFactor

/-- Canonical vertex type for the vertex-disjoint union of cycles of lengths `L : List ℕ`. -/
@[expose] public def TwoFactorVertex : List ℕ → Type
  | [] => Empty
  | m :: ms => Fin m ⊕ TwoFactorVertex ms

/-- `Fintype` instance for `TwoFactorVertex L`. -/
public instance instFintypeTwoFactorVertex : (L : List ℕ) → Fintype (TwoFactorVertex L)
  | [] => inferInstanceAs (Fintype Empty)
  | m :: ms =>
    @instFintypeSum (Fin m) (TwoFactorVertex ms) _ (instFintypeTwoFactorVertex ms)

/-- `DecidableEq` instance for `TwoFactorVertex L`. -/
public instance instDecidableEqTwoFactorVertex :
    (L : List ℕ) → DecidableEq (TwoFactorVertex L)
  | [] => inferInstanceAs (DecidableEq Empty)
  | m :: ms =>
    @instDecidableEqSum (Fin m) (TwoFactorVertex ms) _ (instDecidableEqTwoFactorVertex ms)

/-- The `2`-factor graph `C_{n₁} ∪ ... ∪ C_{n_k}` defined from `SimpleGraph.cycleGraph` and
disjoint sums `⊕g`. -/
@[expose] public def twoFactor : (L : List ℕ) → SimpleGraph (TwoFactorVertex L)
  | [] => ⊥
  | m :: ms => SimpleGraph.cycleGraph m ⊕g twoFactor ms

/-- Decidable adjacency for `twoFactor L`. -/
public instance instDecidableRelTwoFactorAdj :
    (L : List ℕ) → DecidableRel (twoFactor L).Adj
  | [] => fun a _ ↦ a.elim
  | m :: ms =>
    @TauCeti.instDecidableRelSumAdj (Fin m) (TwoFactorVertex ms) (SimpleGraph.cycleGraph m)
      (twoFactor ms) _ (instDecidableRelTwoFactorAdj ms)

public section

/-- The number of vertices of `twoFactor L` is `L.sum`. -/
@[simp]
lemma card_twoFactorVertex (L : List ℕ) : Fintype.card (TwoFactorVertex L) = L.sum := by
  induction L with
  | nil => exact Fintype.card_empty
  | cons m ms ih =>
    change Fintype.card (Fin m ⊕ TwoFactorVertex ms) = m + ms.sum
    rw [Fintype.card_sum, Fintype.card_fin, ih]

/-- If `L` is nonempty with all cycle lengths positive, then `TwoFactorVertex L` is nonempty. -/
lemma nonempty_twoFactorVertex {L : List ℕ} (hL : L ≠ []) (hm : ∀ m ∈ L, 0 < m) :
    Nonempty (TwoFactorVertex L) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons m ms =>
    have : 0 < m := hm m (by simp)
    exact ⟨Sum.inl ⟨0, this⟩⟩

/-- Canonical equivalence from `TwoFactorVertex L` to `Fin L.sum`. -/
def twoFactorVertexEquivFin : (L : List ℕ) → TwoFactorVertex L ≃ Fin L.sum
  | [] => Equiv.equivOfIsEmpty Empty (Fin 0)
  | m :: ms => (Equiv.sumCongr (Equiv.refl (Fin m)) (twoFactorVertexEquivFin ms)).trans
      finSumFinEquiv

/-- A single cycle `twoFactor [m]` is isomorphic to `SimpleGraph.cycleGraph m`. -/
def twoFactorSingleIso (m : ℕ) : twoFactor [m] ≃g SimpleGraph.cycleGraph m where
  toEquiv := Equiv.sumEmpty (Fin m) Empty
  map_rel_iff' {u v} := by
    rcases u with u | u
    · rcases v with v | v
      · simp [twoFactor]
        rfl
      · exact v.elim
    · exact u.elim

/-- Two-cycle disjoint union `twoFactor [m, n]` is isomorphic to `cycleGraph m ⊕g cycleGraph n`. -/
def twoFactorPairIso (m n : ℕ) :
    twoFactor [m, n] ≃g SimpleGraph.cycleGraph m ⊕g SimpleGraph.cycleGraph n :=
  Iso.sumCongr Iso.refl (twoFactorSingleIso n)

/-- Concatenation of cycle lists corresponds to disjoint graph sum. -/
def twoFactorAppendIso (L₁ L₂ : List ℕ) :
    twoFactor (L₁ ++ L₂) ≃g twoFactor L₁ ⊕g twoFactor L₂ :=
  match L₁ with
  | [] =>
    { toEquiv := (Equiv.emptySum Empty (TwoFactorVertex L₂)).symm
      map_rel_iff' {u v} := by
        change ((⊥ : SimpleGraph Empty) ⊕g twoFactor L₂).Adj (Sum.inr u) (Sum.inr v) ↔
          (twoFactor L₂).Adj u v
        simp }
  | m :: ms =>
    let recIso := twoFactorAppendIso ms L₂
    (Iso.sumCongr Iso.refl recIso).trans Iso.sumAssoc.symm

/-- Permuting the list of cycle lengths preserves `twoFactor` up to graph isomorphism. -/
lemma twoFactor_iso_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    Nonempty (twoFactor L₁ ≃g twoFactor L₂) := by
  induction h with
  | nil => exact ⟨Iso.refl⟩
  | cons x _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨Iso.sumCongr Iso.refl e⟩
  | swap x y L =>
    exact ⟨Iso.sumAssoc.symm.trans
      ((Iso.sumCongr Iso.sumComm Iso.refl).trans Iso.sumAssoc)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- Every `twoFactor L` with all cycle lengths at least `3` is `2`-regular. -/
lemma twoFactor_isRegularOfDegree_two {L : List ℕ} (hm : ∀ m ∈ L, 3 ≤ m) :
    (twoFactor L).IsRegularOfDegree 2 := by
  classical
  induction L with
  | nil => intro v; exact v.elim
  | cons m ms ih =>
    have hm3 : 3 ≤ m := hm m (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have ih' := ih fun x hx ↦ hm x (by simp [hx])
    intro v
    apply Nat.cast_injective (R := ℕ∞)
    rw [← SimpleGraph.encard_neighborSet]
    rcases v with v | v
    · change ((SimpleGraph.cycleGraph (k + 3) ⊕g twoFactor ms).neighborSet (Sum.inl v)).encard =
        (2 : ℕ)
      let he : (SimpleGraph.cycleGraph (k + 3) ⊕g twoFactor ms).neighborSet (Sum.inl v) ≃
          (SimpleGraph.cycleGraph (k + 3)).neighborSet v :=
        { toFun := fun ⟨w, hw⟩ ↦ match w with
            | Sum.inl w' => ⟨w', by simpa [mem_neighborSet] using hw⟩
            | Sum.inr _ => by simp [mem_neighborSet] at hw
          invFun := fun ⟨w', hw'⟩ ↦ ⟨Sum.inl w', by simpa [mem_neighborSet] using hw'⟩
          left_inv := by
            rintro ⟨w | w, hw⟩
            · rfl
            · simp [mem_neighborSet] at hw
          right_inv := by rintro ⟨w', hw'⟩; rfl }
      rw [Set.encard_congr he, (SimpleGraph.cycleGraph (k + 3)).encard_neighborSet]
      exact congrArg Nat.cast (cycleGraph_degree_three_le (n := k))
    · change ((SimpleGraph.cycleGraph (k + 3) ⊕g twoFactor ms).neighborSet (Sum.inr v)).encard =
        (2 : ℕ)
      let he : (SimpleGraph.cycleGraph (k + 3) ⊕g twoFactor ms).neighborSet (Sum.inr v) ≃
          (twoFactor ms).neighborSet v :=
        { toFun := fun ⟨w, hw⟩ ↦ match w with
            | Sum.inl _ => by simp [mem_neighborSet] at hw
            | Sum.inr w' => ⟨w', by simpa [mem_neighborSet] using hw⟩
          invFun := fun ⟨w', hw'⟩ ↦ ⟨Sum.inr w', by simpa [mem_neighborSet] using hw'⟩
          left_inv := by
            rintro ⟨w | w, hw⟩
            · simp [mem_neighborSet] at hw
            · rfl
          right_inv := by rintro ⟨w', hw'⟩; rfl }
      rw [Set.encard_congr he, (twoFactor ms).encard_neighborSet]
      exact congrArg Nat.cast (ih' v)

end

end TwoFactor

section Packings

public section

variable {W W' V V' V₁ V₂ : Type*}

/-- Edge sum `H 0 ⊔ H 1 ⊔ H 2` of three spanning subgraphs on `V`. -/
@[expose] def packingGraph (H : Fin 3 → SimpleGraph V) : SimpleGraph V :=
  ⨆ i, H i

/-- Definitional expansion of `packingGraph`. -/
lemma packingGraph_def (H : Fin 3 → SimpleGraph V) : packingGraph H = ⨆ i, H i :=
  rfl

/-- Adjacency characterization of `packingGraph`. -/
@[simp, grind =]
lemma packingGraph_adj {H : Fin 3 → SimpleGraph V} {u v : V} :
    (packingGraph H).Adj u v ↔ ∃ i : Fin 3, (H i).Adj u v := by
  simp only [packingGraph, iSup_adj]

/-- Expanded supremum form of `packingGraph`. -/
lemma packingGraph_eq_sup (H : Fin 3 → SimpleGraph V) :
    packingGraph H = H 0 ⊔ H 1 ⊔ H 2 := by
  ext u v
  simp only [packingGraph_adj, sup_adj]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Decidable adjacency instance for `packingGraph`. -/
instance instDecidableRelPackingGraphAdj (H : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (H i).Adj] : DecidableRel (packingGraph H).Adj :=
  fun u v ↦ decidable_of_iff (∃ i : Fin 3, (H i).Adj u v) packingGraph_adj.symm

/-- Transporting `packingGraph` along a vertex bijection. -/
lemma packingGraph_map (H : Fin 3 → SimpleGraph V) (e : V ≃ V') :
    (packingGraph H).map e.toEmbedding = packingGraph (fun i ↦ (H i).map e.toEmbedding) := by
  ext u v
  simp only [map_adj, packingGraph_adj]
  constructor
  · rintro ⟨a, b, ⟨i, hi⟩, rfl, rfl⟩
    exact ⟨i, a, b, hi, rfl, rfl⟩
  · rintro ⟨i, a, b, hi, rfl, rfl⟩
    exact ⟨a, b, ⟨i, hi⟩, rfl, rfl⟩

/-- Graph isomorphism between `G` and `G.map e.toEmbedding` induced by a vertex bijection `e`. -/
@[expose] def isoMapEquiv (G : SimpleGraph V) (e : V ≃ V') :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' {u v} := by
    constructor
    · intro h
      obtain ⟨a, b, hab, ha, hb⟩ := (G.map_adj e.toEmbedding (e u) (e v)).mp h
      rw [← e.injective ha, ← e.injective hb]
      exact hab
    · intro huv
      exact (G.map_adj e.toEmbedding (e u) (e v)).mpr ⟨u, v, huv, rfl, rfl⟩

/-- Forward evaluation of `isoMapEquiv`. -/
@[simp]
lemma isoMapEquiv_apply (G : SimpleGraph V) (e : V ≃ V') (x : V) :
    isoMapEquiv G e x = e x := rfl

/-- Inverse evaluation of `isoMapEquiv`. -/
@[simp]
lemma isoMapEquiv_symm_apply (G : SimpleGraph V) (e : V ≃ V') (y : V') :
    (isoMapEquiv G e).symm y = e.symm y := rfl

/-- Graph isomorphism between `packingGraph H` and the mapped `packingGraph` along `e : V ≃ V'`. -/
@[expose] def packingGraphMapIso (H : Fin 3 → SimpleGraph V) (e : V ≃ V') :
    packingGraph H ≃g packingGraph (fun i ↦ (H i).map e.toEmbedding) where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [Equiv.toEmbedding_apply, packingGraph_adj, map_adj]
    constructor
    · rintro ⟨i, a, b, hi, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, u, v, hi, rfl, rfl⟩

/-- Forward evaluation of `packingGraphMapIso`. -/
@[simp]
lemma packingGraphMapIso_apply (H : Fin 3 → SimpleGraph V) (e : V ≃ V') (x : V) :
    packingGraphMapIso H e x = e x := rfl

/-- Inverse evaluation of `packingGraphMapIso`. -/
@[simp]
lemma packingGraphMapIso_symm_apply (H : Fin 3 → SimpleGraph V) (e : V ≃ V') (y : V') :
    (packingGraphMapIso H e).symm y = e.symm y := rfl

/-- A **packing of three copies** of `G : SimpleGraph W` on vertex type `V`: three pairwise
edge-disjoint spanning subgraphs `H 0, H 1, H 2 : SimpleGraph V`, each isomorphic to `G`. -/
def IsThreePacking (G : SimpleGraph W) (H : Fin 3 → SimpleGraph V) : Prop :=
  (∀ i : Fin 3, Nonempty (G ≃g H i)) ∧ Pairwise fun i j ↦ Disjoint (H i) (H j)

/-- Logical characterization of `IsThreePacking`. -/
@[simp, grind =]
lemma isThreePacking_iff {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V} :
    IsThreePacking G H ↔
      (∀ i : Fin 3, Nonempty (G ≃g H i)) ∧ Pairwise fun i j ↦ Disjoint (H i) (H j) :=
  Iff.rfl

/-- Definitional expansion of `IsThreePacking`. -/
lemma isThreePacking_def (G : SimpleGraph W) (H : Fin 3 → SimpleGraph V) :
    IsThreePacking G H =
      ((∀ i : Fin 3, Nonempty (G ≃g H i)) ∧ Pairwise fun i j ↦ Disjoint (H i) (H j)) :=
  propext isThreePacking_iff

/-- Each factor in a three-packing is isomorphic to `G`. -/
lemma IsThreePacking.iso {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    (h : IsThreePacking G H) (i : Fin 3) : Nonempty (G ≃g H i) :=
  (isThreePacking_iff.mp h).1 i

/-- Distinct factors in a three-packing are edge-disjoint. -/
lemma IsThreePacking.disjoint {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    (h : IsThreePacking G H) {i j : Fin 3} (hij : i ≠ j) : Disjoint (H i) (H j) :=
  (isThreePacking_iff.mp h).2 hij

/-- Transporting `IsThreePacking` along an isomorphism of the template graph `G`. -/
lemma IsThreePacking.congr_left {G : SimpleGraph W} {G' : SimpleGraph W'}
    {H : Fin 3 → SimpleGraph V} (h : IsThreePacking G H) (e : G' ≃g G) :
    IsThreePacking G' H :=
  ⟨fun i ↦ let ⟨ei⟩ := h.iso i; ⟨e.trans ei⟩, h.2⟩

/-- Transporting `IsThreePacking` along a bijection on the target vertex type `V`. -/
lemma IsThreePacking.congr_right {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    (h : IsThreePacking G H) (e : V ≃ V') :
    IsThreePacking G (fun i ↦ (H i).map e.toEmbedding) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨ei⟩ := h.iso i
    exact ⟨ei.trans (isoMapEquiv (H i) e)⟩
  · dsimp only
    rw [← disjoint_edgeSet, edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective)
      (disjoint_edgeSet.mpr (h.disjoint hij))

/-- A three-packing of a `d`-regular graph `G` yields a `d`-factorization of its `packingGraph`. -/
lemma IsThreePacking.isKFactorization {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    {d : ℕ} [G.LocallyFinite] (h : IsThreePacking G H) (hd : G.IsRegularOfDegree d) :
    (packingGraph H).IsKFactorization d H := by
  refine ⟨fun i ↦ ⟨le_iSup H i, fun v ↦ ?_⟩, h.2, rfl⟩
  obtain ⟨ei⟩ := h.iso i
  have hbij : G.neighborSet (ei.symm v) ≃ (H i).neighborSet v :=
    { toFun := fun u ↦ ⟨ei u.1, by simpa using ei.map_rel_iff.mpr u.2⟩
      invFun := fun u ↦ ⟨ei.symm u.1, by simpa using ei.symm.map_rel_iff.mpr u.2⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp }
  rw [← ENat.card_coe_set_eq, ← ENat.card_congr hbij, ENat.card_coe_set_eq,
    G.encard_neighborSet (ei.symm v)]
  exact congrArg Nat.cast (hd (ei.symm v))

/-- If `G` is `d`-regular, then any three-packing of `G` has `packingGraph` regular of degree
`3 * d`. -/
lemma IsThreePacking.isRegularOfDegree {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    {d : ℕ} [Finite V] [G.LocallyFinite] (h : IsThreePacking G H)
    (hd : G.IsRegularOfDegree d) :
    ∀ [LocallyFinite (packingGraph H)], (packingGraph H).IsRegularOfDegree (3 * d) := by
  intro _
  have := Fintype.ofFinite V
  simpa using (h.isKFactorization hd).isRegularOfDegree

/-- Vertex-injection formulation of a three-copy packing of `G : SimpleGraph W` into `V`:
three injections `α : Fin 3 → (W ↪ V)` whose mapped graphs `G.map (α i)` are pairwise disjoint. -/
def IsInjectionPacking (G : SimpleGraph W) (α : Fin 3 → (W ↪ V)) : Prop :=
  Pairwise fun i j ↦ Disjoint (G.map (α i)) (G.map (α j))

/-- Logical characterization of `IsInjectionPacking`. -/
@[simp, grind =]
lemma isInjectionPacking_iff {G : SimpleGraph W} {α : Fin 3 → (W ↪ V)} :
    IsInjectionPacking G α ↔ Pairwise fun i j ↦ Disjoint (G.map (α i)) (G.map (α j)) :=
  Iff.rfl

/-- Definitional expansion of `IsInjectionPacking`. -/
lemma isInjectionPacking_def (G : SimpleGraph W) (α : Fin 3 → (W ↪ V)) :
    IsInjectionPacking G α = Pairwise fun i j ↦ Disjoint (G.map (α i)) (G.map (α j)) :=
  propext isInjectionPacking_iff

/-- Between finite types of equal cardinality, an `IsInjectionPacking` induces an `IsThreePacking`
whose factors are `fun i ↦ G.map (α i)`. -/
lemma IsInjectionPacking.toIsThreePacking [Finite W] [Finite V]
    (hcard : Nat.card V = Nat.card W) {G : SimpleGraph W} {α : Fin 3 → (W ↪ V)}
    (hα : IsInjectionPacking G α) :
    IsThreePacking G (fun i ↦ G.map (α i)) := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  refine ⟨fun i ↦ ?_, hα⟩
  have hbij : Function.Bijective (α i) :=
    (Fintype.bijective_iff_injective_and_card (α i)).mpr
      ⟨(α i).injective, by simpa [Nat.card_eq_fintype_card] using hcard.symm⟩
  let e : W ≃ V := Equiv.ofBijective (α i) hbij
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  simp only [map_adj, e, Equiv.ofBijective_apply]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [← (α i).injective ha, ← (α i).injective hb]
    exact hab
  · intro huv
    exact ⟨u, v, huv, rfl, rfl⟩

/-- Equivalence between subgraph-family three-packings and vertex-injection three-packings
when `Nat.card V = Nat.card W`. -/
lemma exists_isThreePacking_iff_exists_isInjectionPacking [Finite W] [Finite V]
    (hcard : Nat.card V = Nat.card W) (G : SimpleGraph W) :
    (∃ H : Fin 3 → SimpleGraph V, IsThreePacking G H) ↔
      (∃ α : Fin 3 → (W ↪ V), IsInjectionPacking G α) := by
  constructor
  · rintro ⟨H, hH⟩
    have hex : ∀ i : Fin 3, ∃ e : G ≃g H i, True := fun i ↦
      let ⟨e⟩ := hH.iso i
      ⟨e, trivial⟩
    choose e _ using hex
    refine ⟨fun i ↦ (e i).toEquiv.toEmbedding, fun i j hij ↦ ?_⟩
    have hmap : ∀ k : Fin 3, G.map (e k).toEquiv.toEmbedding = H k := by
      intro k
      ext u v
      simp only [map_adj, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact (e k).map_rel_iff.mpr hab
      · intro huv
        exact ⟨(e k).symm u, (e k).symm v, (e k).symm.map_rel_iff.mpr huv,
          (e k).apply_symm_apply u, (e k).apply_symm_apply v⟩
    dsimp only
    rw [hmap i, hmap j]
    exact hH.disjoint hij
  · rintro ⟨α, hα⟩
    exact ⟨fun i ↦ G.map (α i), hα.toIsThreePacking hcard⟩

/-- `G` admits a packing of three copies into `K_{|W|}`. -/
def HasThreePacking (G : SimpleGraph W) : Prop :=
  ∃ H : Fin 3 → SimpleGraph W, IsThreePacking G H

/-- Logical characterization of `HasThreePacking`. -/
@[simp, grind =]
lemma hasThreePacking_iff {G : SimpleGraph W} :
    HasThreePacking G ↔ ∃ H : Fin 3 → SimpleGraph W, IsThreePacking G H :=
  Iff.rfl

/-- Definitional expansion of `HasThreePacking`. -/
lemma hasThreePacking_def (G : SimpleGraph W) :
    HasThreePacking G = ∃ H : Fin 3 → SimpleGraph W, IsThreePacking G H :=
  propext hasThreePacking_iff

/-- Existence of a three-packing on any vertex type `V` implies `HasThreePacking G`. -/
lemma HasThreePacking.of_isThreePacking {G : SimpleGraph W} {H : Fin 3 → SimpleGraph V}
    (hH : IsThreePacking G H) : HasThreePacking G := by
  obtain ⟨e⟩ := hH.iso 0
  exact ⟨fun i ↦ (H i).map e.symm.toEquiv.toEmbedding, hH.congr_right e.symm.toEquiv⟩

/-- `HasThreePacking` is invariant under graph isomorphism. -/
lemma hasThreePacking_congr {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    HasThreePacking G ↔ HasThreePacking G' :=
  ⟨fun ⟨_, hH⟩ ↦ HasThreePacking.of_isThreePacking (hH.congr_left e.symm),
   fun ⟨_, hH⟩ ↦ HasThreePacking.of_isThreePacking (hH.congr_left e)⟩

/-- `G` admits at least two non-isomorphic packings of three copies. -/
def HasTwoDistinctThreePackings (G : SimpleGraph W) : Prop :=
  ∃ H₁ H₂ : Fin 3 → SimpleGraph W,
    IsThreePacking G H₁ ∧ IsThreePacking G H₂ ∧ IsEmpty (packingGraph H₁ ≃g packingGraph H₂)

/-- Logical characterization of `HasTwoDistinctThreePackings`. -/
@[simp, grind =]
lemma hasTwoDistinctThreePackings_iff {G : SimpleGraph W} :
    HasTwoDistinctThreePackings G ↔
      ∃ H₁ H₂ : Fin 3 → SimpleGraph W,
        IsThreePacking G H₁ ∧ IsThreePacking G H₂ ∧
          IsEmpty (packingGraph H₁ ≃g packingGraph H₂) :=
  Iff.rfl

/-- Definitional expansion of `HasTwoDistinctThreePackings`. -/
lemma hasTwoDistinctThreePackings_def (G : SimpleGraph W) :
    HasTwoDistinctThreePackings G =
      (∃ H₁ H₂ : Fin 3 → SimpleGraph W,
        IsThreePacking G H₁ ∧ IsThreePacking G H₂ ∧
          IsEmpty (packingGraph H₁ ≃g packingGraph H₂)) :=
  propext hasTwoDistinctThreePackings_iff

/-- Two non-isomorphic three-packings on possibly different vertex types `V₁` and `V₂` witness
`HasTwoDistinctThreePackings G`. -/
lemma HasTwoDistinctThreePackings.of_packings {G : SimpleGraph W}
    {H₁ : Fin 3 → SimpleGraph V₁} {H₂ : Fin 3 → SimpleGraph V₂}
    (h₁ : IsThreePacking G H₁) (h₂ : IsThreePacking G H₂)
    (hne : IsEmpty (packingGraph H₁ ≃g packingGraph H₂)) :
    HasTwoDistinctThreePackings G := by
  obtain ⟨e₁⟩ := h₁.iso 0
  obtain ⟨e₂⟩ := h₂.iso 0
  let H₁' : Fin 3 → SimpleGraph W := fun i ↦ (H₁ i).map e₁.symm.toEquiv.toEmbedding
  let H₂' : Fin 3 → SimpleGraph W := fun i ↦ (H₂ i).map e₂.symm.toEquiv.toEmbedding
  refine ⟨H₁', H₂', h₁.congr_right e₁.symm.toEquiv, h₂.congr_right e₂.symm.toEquiv, ⟨fun iso ↦ ?_⟩⟩
  have i₁ : packingGraph H₁ ≃g packingGraph H₁' := by
    rw [← packingGraph_map]
    exact isoMapEquiv (packingGraph H₁) e₁.symm.toEquiv
  have i₂ : packingGraph H₂ ≃g packingGraph H₂' := by
    rw [← packingGraph_map]
    exact isoMapEquiv (packingGraph H₂) e₂.symm.toEquiv
  exact hne.false (i₁.trans (iso.trans i₂.symm))

/-- A graph with two distinct three-packings admits a three-packing. -/
lemma HasTwoDistinctThreePackings.hasThreePacking {G : SimpleGraph W}
    (h : HasTwoDistinctThreePackings G) : HasThreePacking G :=
  let ⟨H₁, _, h₁, _, _⟩ := h
  ⟨H₁, h₁⟩

/-- `HasTwoDistinctThreePackings` is invariant under graph isomorphism. -/
lemma hasTwoDistinctThreePackings_congr {G : SimpleGraph W} {G' : SimpleGraph W'}
    (e : G ≃g G') :
    HasTwoDistinctThreePackings G ↔ HasTwoDistinctThreePackings G' :=
  ⟨fun ⟨_, _, h₁, h₂, hne⟩ ↦
      HasTwoDistinctThreePackings.of_packings (h₁.congr_left e.symm) (h₂.congr_left e.symm) hne,
   fun ⟨_, _, h₁, h₂, hne⟩ ↦
      HasTwoDistinctThreePackings.of_packings (h₁.congr_left e) (h₂.congr_left e) hne⟩

/-- `G` has a **unique packing of three copies** if at least one three-packing exists and all
three-packings yield isomorphic packed graphs. -/
def HasUniqueThreePacking (G : SimpleGraph W) : Prop :=
  HasThreePacking G ∧
    ∀ H₁ H₂ : Fin 3 → SimpleGraph W,
      IsThreePacking G H₁ → IsThreePacking G H₂ → Nonempty (packingGraph H₁ ≃g packingGraph H₂)

/-- Logical characterization of `HasUniqueThreePacking`. -/
@[simp, grind =]
lemma hasUniqueThreePacking_iff {G : SimpleGraph W} :
    HasUniqueThreePacking G ↔
      HasThreePacking G ∧
        ∀ H₁ H₂ : Fin 3 → SimpleGraph W,
          IsThreePacking G H₁ → IsThreePacking G H₂ →
            Nonempty (packingGraph H₁ ≃g packingGraph H₂) :=
  Iff.rfl

/-- Definitional expansion of `HasUniqueThreePacking`. -/
lemma hasUniqueThreePacking_def (G : SimpleGraph W) :
    HasUniqueThreePacking G =
      (HasThreePacking G ∧
        ∀ H₁ H₂ : Fin 3 → SimpleGraph W,
          IsThreePacking G H₁ → IsThreePacking G H₂ →
            Nonempty (packingGraph H₁ ≃g packingGraph H₂)) :=
  propext hasUniqueThreePacking_iff

/-- If `G` has a unique three-packing, then any two three-packings on arbitrary vertex types `V₁`
and `V₂` have isomorphic `packingGraph`s. -/
lemma HasUniqueThreePacking.iso_any_type {G : SimpleGraph W} (huniq : HasUniqueThreePacking G)
    {H₁ : Fin 3 → SimpleGraph V₁} {H₂ : Fin 3 → SimpleGraph V₂}
    (h₁ : IsThreePacking G H₁) (h₂ : IsThreePacking G H₂) :
    Nonempty (packingGraph H₁ ≃g packingGraph H₂) := by
  obtain ⟨e₁⟩ := h₁.iso 0
  obtain ⟨e₂⟩ := h₂.iso 0
  let H₁' : Fin 3 → SimpleGraph W := fun i ↦ (H₁ i).map e₁.symm.toEquiv.toEmbedding
  let H₂' : Fin 3 → SimpleGraph W := fun i ↦ (H₂ i).map e₂.symm.toEquiv.toEmbedding
  obtain ⟨iso⟩ := huniq.2 H₁' H₂' (h₁.congr_right e₁.symm.toEquiv) (h₂.congr_right e₂.symm.toEquiv)
  have i₁ : packingGraph H₁ ≃g packingGraph H₁' := by
    rw [← packingGraph_map]
    exact isoMapEquiv (packingGraph H₁) e₁.symm.toEquiv
  have i₂ : packingGraph H₂ ≃g packingGraph H₂' := by
    rw [← packingGraph_map]
    exact isoMapEquiv (packingGraph H₂) e₂.symm.toEquiv
  exact ⟨i₁.trans (iso.trans i₂.symm)⟩

/-- Having two distinct three-packings precludes having a unique three-packing. -/
lemma HasTwoDistinctThreePackings.not_hasUniqueThreePacking {G : SimpleGraph W}
    (h : HasTwoDistinctThreePackings G) : ¬ HasUniqueThreePacking G := by
  rintro ⟨_, hu⟩
  obtain ⟨H₁, H₂, h₁, h₂, hne⟩ := h
  obtain ⟨iso⟩ := hu H₁ H₂ h₁ h₂
  exact hne.false iso

/-- `HasUniqueThreePacking` is invariant under graph isomorphism. -/
lemma hasUniqueThreePacking_congr {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    HasUniqueThreePacking G ↔ HasUniqueThreePacking G' := by
  constructor
  · intro hu
    refine ⟨(hasThreePacking_congr e).mp hu.1, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
    exact hu.iso_any_type (h₁.congr_left e) (h₂.congr_left e)
  · intro hu
    refine ⟨(hasThreePacking_congr e).mpr hu.1, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
    exact hu.iso_any_type (h₁.congr_left e.symm) (h₂.congr_left e.symm)

/-- Disjoint sum of two three-packings gives a three-packing of the disjoint sum `G₁ ⊕g G₂`. -/
lemma IsThreePacking.sum {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    {H₁ : Fin 3 → SimpleGraph V} {H₂ : Fin 3 → SimpleGraph V'}
    (h₁ : IsThreePacking G₁ H₁) (h₂ : IsThreePacking G₂ H₂) :
    IsThreePacking (G₁ ⊕g G₂) (fun i ↦ H₁ i ⊕g H₂ i) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨e₁⟩ := h₁.iso i
    obtain ⟨e₂⟩ := h₂.iso i
    exact ⟨Iso.sumCongr e₁ e₂⟩
  · dsimp only
    rw [disjoint_iff]
    ext (u | u) (v | v) <;> simp only [inf_adj, bot_adj, sum_adj, iff_false, not_and]
    · intro h₁' h₂'
      have hadj : (H₁ i ⊓ H₁ j).Adj u v := ⟨h₁', h₂'⟩
      rw [disjoint_iff.mp (h₁.disjoint hij)] at hadj
      exact hadj
    · simp
    · simp
    · intro h₁' h₂'
      have hadj : (H₂ i ⊓ H₂ j).Adj u v := ⟨h₁', h₂'⟩
      rw [disjoint_iff.mp (h₂.disjoint hij)] at hadj
      exact hadj

/-- The `packingGraph` of a disjoint sum of three-packings is the disjoint sum of their
`packingGraph`s. -/
lemma packingGraph_sum (H₁ : Fin 3 → SimpleGraph V) (H₂ : Fin 3 → SimpleGraph V') :
    packingGraph (fun i ↦ H₁ i ⊕g H₂ i) = packingGraph H₁ ⊕g packingGraph H₂ := by
  ext (u | u) (v | v) <;> simp [packingGraph_adj]

/-- Disjoint sum preserves existence of a three-packing. -/
lemma HasThreePacking.sum {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    (h₁ : HasThreePacking G₁) (h₂ : HasThreePacking G₂) :
    HasThreePacking (G₁ ⊕g G₂) :=
  let ⟨_, hH₁⟩ := h₁
  let ⟨_, hH₂⟩ := h₂
  ⟨_, hH₁.sum hH₂⟩

end

end Packings

section OberwolfachAndSmallObstructions

public section

variable {W : Type*}

/-- An instance of the **Oberwolfach problem** for a graph `G : SimpleGraph W`:
when `|W|` is odd, `K_{|W|}` admits a `2`-factorization into copies of `G`; when `|W|` is even,
`K_{|W|} \ I` (for some `1`-factor `I` of `K_{|W|}`) admits a `2`-factorization into copies of
`G`. -/
def HasOberwolfachSolution [Fintype W] (G : SimpleGraph W) : Prop :=
  if Odd (Fintype.card W) then
    ∃ (m : ℕ) (F : Fin m → SimpleGraph W),
      (⊤ : SimpleGraph W).IsKFactorization 2 F ∧ ∀ i, Nonempty (G ≃g F i)
  else
    ∃ (μ : W → W) (hμ : (⊤ : SimpleGraph W).IsOneFactor μ)
      (m : ℕ) (F : Fin m → SimpleGraph W),
      ((⊤ : SimpleGraph W) \ hμ.toSimpleGraph).IsKFactorization 2 F ∧
        ∀ i, Nonempty (G ≃g F i)

/-- Logical characterization of `HasOberwolfachSolution`. -/
@[simp, grind =]
lemma hasOberwolfachSolution_iff [Fintype W] {G : SimpleGraph W} :
    HasOberwolfachSolution G ↔
      if Odd (Fintype.card W) then
        ∃ (m : ℕ) (F : Fin m → SimpleGraph W),
          (⊤ : SimpleGraph W).IsKFactorization 2 F ∧ ∀ i, Nonempty (G ≃g F i)
      else
        ∃ (μ : W → W) (hμ : (⊤ : SimpleGraph W).IsOneFactor μ)
          (m : ℕ) (F : Fin m → SimpleGraph W),
          ((⊤ : SimpleGraph W) \ hμ.toSimpleGraph).IsKFactorization 2 F ∧
            ∀ i, Nonempty (G ≃g F i) :=
  Iff.rfl

/-- Definitional expansion of `HasOberwolfachSolution`. -/
lemma hasOberwolfachSolution_def [Fintype W] (G : SimpleGraph W) :
    HasOberwolfachSolution G =
      if Odd (Fintype.card W) then
        ∃ (m : ℕ) (F : Fin m → SimpleGraph W),
          (⊤ : SimpleGraph W).IsKFactorization 2 F ∧ ∀ i, Nonempty (G ≃g F i)
      else
        ∃ (μ : W → W) (hμ : (⊤ : SimpleGraph W).IsOneFactor μ)
          (m : ℕ) (F : Fin m → SimpleGraph W),
          ((⊤ : SimpleGraph W) \ hμ.toSimpleGraph).IsKFactorization 2 F ∧
            ∀ i, Nonempty (G ≃g F i) :=
  propext hasOberwolfachSolution_iff

/-- If a graph `G` on `n ≥ 7` vertices has a solution to the Oberwolfach problem instance for
`G`, then `G` admits a packing of three copies. -/
theorem oberwolfach_implies_hasThreePacking [Fintype W] {G : SimpleGraph W}
    (hn : 7 ≤ Fintype.card W) (hop : HasOberwolfachSolution G) : HasThreePacking G := by
  classical
  have h0 : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let v₀ : W := Classical.arbitrary W
  by_cases hodd : Odd (Fintype.card W)
  · simp only [HasOberwolfachSolution, hodd, ↓reduceIte] at hop
    obtain ⟨m, F, hF, hG⟩ := hop
    have hdeg : (⊤ : SimpleGraph W).degree v₀ = Fintype.card (Fin m) * 2 := hF.degree_eq v₀
    rw [complete_graph_degree, Fintype.card_fin] at hdeg
    have hm : 3 ≤ m := by omega
    refine ⟨fun i ↦ F ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun i ↦ hG _, fun i j hij ↦ ?_⟩
    exact hF.pairwise_disjoint fun h ↦ hij (Fin.ext (Fin.mk.inj h))
  · simp only [HasOberwolfachSolution, hodd, ↓reduceIte] at hop
    obtain ⟨μ, hμ, m, F, hF, hG⟩ := hop
    have hne : Even (Fintype.card W) := Nat.not_odd_iff_even.mp hodd
    have hn8 : 8 ≤ Fintype.card W := by
      rcases hne with ⟨k, hk⟩
      omega
    have hdeg_diff : ((⊤ : SimpleGraph W) \ hμ.toSimpleGraph).degree v₀ = m * 2 := by
      simpa using hF.degree_eq v₀
    have hsub : ((⊤ : SimpleGraph W) \ hμ.toSimpleGraph).neighborFinset v₀ =
        (⊤ : SimpleGraph W).neighborFinset v₀ \ {μ v₀} := by
      ext w
      simp only [mem_neighborFinset, sdiff_adj, top_adj, hμ.toSimpleGraph_adj, mem_sdiff,
        mem_singleton]
      constructor
      · rintro ⟨hne, hne'⟩
        exact ⟨hne, fun h ↦ hne' h.symm⟩
      · rintro ⟨hne, hne'⟩
        exact ⟨hne, fun h ↦ hne' h.symm⟩
    have hmem : μ v₀ ∈ (⊤ : SimpleGraph W).neighborFinset v₀ := by
      rw [mem_neighborFinset, top_adj]
      exact (hμ.ne v₀).symm
    rw [← card_neighborFinset_eq_degree, hsub, card_sdiff_of_subset (singleton_subset_iff.mpr hmem),
      card_neighborFinset_eq_degree, complete_graph_degree, card_singleton] at hdeg_diff
    have hm : 3 ≤ m := by omega
    refine ⟨fun i ↦ F ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun i ↦ hG _, fun i j hij ↦ ?_⟩
    exact hF.pairwise_disjoint fun h ↦ hij (Fin.ext (Fin.mk.inj h))

/-- A `6`-regular graph on `7` vertices is complete. -/
lemma isRegularOfDegree_six_card_seven_eq_top {V : Type*} [Fintype V]
    {P : SimpleGraph V} [DecidableRel P.Adj] (hcard : Fintype.card V = 7)
    (hreg : P.IsRegularOfDegree 6) : P = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_contra hnuv
  have hsub : P.neighborFinset u ⊆ Finset.univ \ {u, v} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
    rintro (rfl | rfl)
    · exact P.loopless.irrefl _ hw
    · exact hnuv hw
  have hcard_nb := card_le_card hsub
  rw [card_neighborFinset_eq_degree, hreg u,
    card_sdiff_of_subset (subset_univ _), card_univ, hcard, card_pair huv] at hcard_nb
  omega

/-- Any two `1`-regular graphs on finite vertex types of the same cardinality are isomorphic. -/
lemma isRegularOfDegree_one_iso :
    ∀ (n : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      {Q₁ : SimpleGraph V₁} {Q₂ : SimpleGraph V₂} [DecidableRel Q₁.Adj] [DecidableRel Q₂.Adj],
      Fintype.card V₁ = n → Fintype.card V₂ = n →
      Q₁.IsRegularOfDegree 1 → Q₂.IsRegularOfDegree 1 → Nonempty (Q₁ ≃g Q₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₁ V₂ _ _ Q₁ Q₂ _ _ hc₁ hc₂ hreg₁ hreg₂
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp hc₁
      have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp hc₂
      exact ⟨⟨Equiv.equivOfIsEmpty V₁ V₂, fun {a} ↦ isEmptyElim a⟩⟩
    · obtain ⟨v₁⟩ := Fintype.card_pos_iff.mp (hc₁.symm ▸ hn)
      obtain ⟨v₂⟩ := Fintype.card_pos_iff.mp (hc₂.symm ▸ hn)
      have hnb₁ : (Q₁.neighborFinset v₁).card = 1 := by
        rw [card_neighborFinset_eq_degree]; exact hreg₁ v₁
      have hnb₂ : (Q₂.neighborFinset v₂).card = 1 := by
        rw [card_neighborFinset_eq_degree]; exact hreg₂ v₂
      obtain ⟨w₁, hw₁_eq⟩ := card_eq_one.mp hnb₁
      obtain ⟨w₂, hw₂_eq⟩ := card_eq_one.mp hnb₂
      have hadj₁ : Q₁.Adj v₁ w₁ := (mem_neighborFinset _ _ _).mp (hw₁_eq ▸ mem_singleton_self _)
      have hadj₂ : Q₂.Adj v₂ w₂ := (mem_neighborFinset _ _ _).mp (hw₂_eq ▸ mem_singleton_self _)
      have hne₁ : v₁ ≠ w₁ := hadj₁.ne
      have hne₂ : v₂ ≠ w₂ := hadj₂.ne
      let S₁ : Set V₁ := {x : V₁ | x ≠ v₁ ∧ x ≠ w₁}
      let S₂ : Set V₂ := {x : V₂ | x ≠ v₂ ∧ x ≠ w₂}
      have hS₁_card : Fintype.card S₁ = n - 2 := by
        rw [Fintype.card_of_subtype (Finset.univ \ {v₁, w₁}) (by simp [S₁]),
          card_sdiff_of_subset (subset_univ _), card_univ, hc₁, card_pair hne₁]
      have hS₂_card : Fintype.card S₂ = n - 2 := by
        rw [Fintype.card_of_subtype (Finset.univ \ {v₂, w₂}) (by simp [S₂]),
          card_sdiff_of_subset (subset_univ _), card_univ, hc₂, card_pair hne₂]
      have hn2 : 2 ≤ n := by
        have hsub : ({v₁, w₁} : Finset V₁).card ≤ Fintype.card V₁ := card_le_univ _
        rw [card_pair hne₁, hc₁] at hsub; exact hsub
      have huniq_adj₁ : ∀ u, Q₁.Adj v₁ u ↔ u = w₁ := fun u ↦ by
        rw [← mem_neighborFinset, hw₁_eq, mem_singleton]
      have huniq_adj₂ : ∀ u, Q₂.Adj v₂ u ↔ u = w₂ := fun u ↦ by
        rw [← mem_neighborFinset, hw₂_eq, mem_singleton]
      have huniq_w₁ : ∀ u, Q₁.Adj w₁ u ↔ u = v₁ := fun u ↦ by
        constructor
        · intro hu
          by_contra huv
          have hw₁_nb : ({v₁, u} : Finset V₁) ⊆ Q₁.neighborFinset w₁ := by
            intro x hx
            rw [mem_neighborFinset]
            rcases mem_insert.mp hx with rfl | hx
            · exact hadj₁.symm
            · rw [mem_singleton.mp hx]; exact hu
          have hc := card_le_card hw₁_nb
          rw [card_pair (Ne.symm huv), card_neighborFinset_eq_degree, hreg₁ w₁] at hc
          omega
        · rintro rfl; exact hadj₁.symm
      have huniq_w₂ : ∀ u, Q₂.Adj w₂ u ↔ u = v₂ := fun u ↦ by
        constructor
        · intro hu
          by_contra huv
          have hw₂_nb : ({v₂, u} : Finset V₂) ⊆ Q₂.neighborFinset w₂ := by
            intro x hx
            rw [mem_neighborFinset]
            rcases mem_insert.mp hx with rfl | hx
            · exact hadj₂.symm
            · rw [mem_singleton.mp hx]; exact hu
          have hc := card_le_card hw₂_nb
          rw [card_pair (Ne.symm huv), card_neighborFinset_eq_degree, hreg₂ w₂] at hc
          omega
        · rintro rfl; exact hadj₂.symm
      have hreg₁' : (Q₁.induce S₁).IsRegularOfDegree 1 := by
        intro ⟨x, hx₁, hx₂⟩
        have hxdeg : (Q₁.neighborFinset x).card = 1 := by
          rw [card_neighborFinset_eq_degree]; exact hreg₁ x
        obtain ⟨y, hy⟩ := card_eq_one.mp hxdeg
        have hxy : Q₁.Adj x y := (mem_neighborFinset _ _ _).mp (hy ▸ mem_singleton_self _)
        have hyS : y ∈ S₁ := by
          refine ⟨fun h ↦ hx₂ ?_, fun h ↦ hx₁ ?_⟩
          · rw [← huniq_adj₁ x]; exact h ▸ hxy.symm
          · rw [← huniq_w₁ x]; exact h ▸ hxy.symm
        have hnb : (Q₁.induce S₁).neighborFinset ⟨x, hx₁, hx₂⟩ = {⟨y, hyS⟩} := by
          ext ⟨z, hz⟩
          simp only [mem_neighborFinset, induce_adj, mem_singleton, Subtype.mk.injEq]
          rw [← mem_neighborFinset, hy, mem_singleton]
        rw [← card_neighborFinset_eq_degree, hnb, card_singleton]
      have hreg₂' : (Q₂.induce S₂).IsRegularOfDegree 1 := by
        intro ⟨x, hx₁, hx₂⟩
        have hxdeg : (Q₂.neighborFinset x).card = 1 := by
          rw [card_neighborFinset_eq_degree]; exact hreg₂ x
        obtain ⟨y, hy⟩ := card_eq_one.mp hxdeg
        have hxy : Q₂.Adj x y := (mem_neighborFinset _ _ _).mp (hy ▸ mem_singleton_self _)
        have hyS : y ∈ S₂ := by
          refine ⟨fun h ↦ hx₂ ?_, fun h ↦ hx₁ ?_⟩
          · rw [← huniq_adj₂ x]; exact h ▸ hxy.symm
          · rw [← huniq_w₂ x]; exact h ▸ hxy.symm
        have hnb : (Q₂.induce S₂).neighborFinset ⟨x, hx₁, hx₂⟩ = {⟨y, hyS⟩} := by
          ext ⟨z, hz⟩
          simp only [mem_neighborFinset, induce_adj, mem_singleton, Subtype.mk.injEq]
          rw [← mem_neighborFinset, hy, mem_singleton]
        rw [← card_neighborFinset_eq_degree, hnb, card_singleton]
      obtain ⟨eS⟩ := ih (n - 2) (by omega) hS₁_card hS₂_card hreg₁' hreg₂'
      let f : V₁ → V₂ := fun x ↦
        if h₁ : x = v₁ then v₂ else if h₂ : x = w₁ then w₂ else (eS ⟨x, h₁, h₂⟩).1
      let g : V₂ → V₁ := fun y ↦
        if h₁ : y = v₂ then v₁ else if h₂ : y = w₂ then w₁ else (eS.symm ⟨y, h₁, h₂⟩).1
      have hf_v : f v₁ = v₂ := by simp [f]
      have hf_w : f w₁ = w₂ := by simp [f, hne₁.symm]
      have hf_S : ∀ (x : V₁) (hx : x ∈ S₁), f x = (eS ⟨x, hx⟩).1 := fun x hx ↦ by
        simp [f, hx.1, hx.2]
      have hg_v : g v₂ = v₁ := by simp [g]
      have hg_w : g w₂ = w₁ := by simp [g, hne₂.symm]
      have hg_S : ∀ (y : V₂) (hy : y ∈ S₂), g y = (eS.symm ⟨y, hy⟩).1 := fun y hy ↦ by
        simp [g, hy.1, hy.2]
      have hfg : ∀ x, g (f x) = x := by
        intro x
        by_cases hx1 : x = v₁
        · rw [hx1, hf_v, hg_v]
        · by_cases hx2 : x = w₁
          · rw [hx2, hf_w, hg_w]
          · have hxS : x ∈ S₁ := ⟨hx1, hx2⟩
            rw [hf_S x hxS, hg_S _ (eS ⟨x, hxS⟩).2]
            simp
      have hgf : ∀ y, f (g y) = y := by
        intro y
        by_cases hy1 : y = v₂
        · rw [hy1, hg_v, hf_v]
        · by_cases hy2 : y = w₂
          · rw [hy2, hg_w, hf_w]
          · have hyS : y ∈ S₂ := ⟨hy1, hy2⟩
            rw [hg_S y hyS, hf_S _ (eS.symm ⟨y, hyS⟩).2]
            simp
      let eFun : V₁ ≃ V₂ := ⟨f, g, hfg, hgf⟩
      refine ⟨⟨eFun, fun {a b} ↦ ?_⟩⟩
      change Q₂.Adj (f a) (f b) ↔ Q₁.Adj a b
      by_cases ha1 : a = v₁ <;> by_cases ha2 : a = w₁ <;>
        by_cases hb1 : b = v₁ <;> by_cases hb2 : b = w₁
      all_goals
        try (exfalso; exact hne₁ (ha1.symm.trans ha2))
        try (exfalso; exact hne₁ (hb1.symm.trans hb2))
      · rw [ha1, hb1]; simp
      · rw [ha1, hb2, hf_v, hf_w]; simp [hadj₁, hadj₂]
      · have hbS : b ∈ S₁ := ⟨hb1, hb2⟩
        rw [ha1, hf_v, hf_S b hbS]
        have h1 : ¬ Q₁.Adj v₁ b := by rw [huniq_adj₁]; exact hb2
        have h2 : ¬ Q₂.Adj v₂ (eS ⟨b, hbS⟩).1 := by
          rw [huniq_adj₂]; exact (eS ⟨b, hbS⟩).2.2
        simp [h1, h2]
      · rw [ha2, hb1, hf_w, hf_v]; simp [hadj₁.symm, hadj₂.symm]
      · rw [ha2, hb2]; simp
      · have hbS : b ∈ S₁ := ⟨hb1, hb2⟩
        rw [ha2, hf_w, hf_S b hbS]
        have h1 : ¬ Q₁.Adj w₁ b := by rw [huniq_w₁]; exact hb1
        have h2 : ¬ Q₂.Adj w₂ (eS ⟨b, hbS⟩).1 := by
          rw [huniq_w₂]; exact (eS ⟨b, hbS⟩).2.1
        simp [h1, h2]
      · have haS : a ∈ S₁ := ⟨ha1, ha2⟩
        rw [hb1, hf_S a haS, hf_v]
        have h1 : ¬ Q₁.Adj a v₁ := by rw [adj_comm, huniq_adj₁]; exact ha2
        have h2 : ¬ Q₂.Adj (eS ⟨a, haS⟩).1 v₂ := by
          rw [adj_comm, huniq_adj₂]; exact (eS ⟨a, haS⟩).2.2
        simp [h1, h2]
      · have haS : a ∈ S₁ := ⟨ha1, ha2⟩
        rw [hb2, hf_S a haS, hf_w]
        have h1 : ¬ Q₁.Adj a w₁ := by rw [adj_comm, huniq_w₁]; exact ha1
        have h2 : ¬ Q₂.Adj (eS ⟨a, haS⟩).1 w₂ := by
          rw [adj_comm, huniq_w₂]; exact (eS ⟨a, haS⟩).2.1
        simp [h1, h2]
      · have haS : a ∈ S₁ := ⟨ha1, ha2⟩
        have hbS : b ∈ S₁ := ⟨hb1, hb2⟩
        rw [hf_S a haS, hf_S b hbS]
        exact eS.map_rel_iff (a := ⟨a, haS⟩) (b := ⟨b, hbS⟩)

/-- Complement isomorphism induces isomorphism of the original graphs. -/
private def isoOfComplIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ᶜ ≃g G₂ᶜ) : G₁ ≃g G₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    by_cases huv : u = v
    · subst huv
      simp
    · have hne : e u ≠ e v := fun h ↦ huv (e.injective h)
      have hiff : G₂ᶜ.Adj (e u) (e v) ↔ G₁ᶜ.Adj u v := e.map_rel_iff (a := u) (b := v)
      simp only [compl_adj] at hiff
      constructor
      · intro h
        by_contra h1
        exact (hiff.mpr ⟨huv, h1⟩).2 h
      · intro h
        by_contra h2
        exact (hiff.mp ⟨hne, h2⟩).2 h

/-- For any `2`-regular graph `G` of order `7` or `8` admitting a three-packing, the three-packing
is unique up to isomorphism. -/
lemma hasUniqueThreePacking_of_card_seven_or_eight [Fintype W] {G : SimpleGraph W}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    (hcard : Fintype.card W = 7 ∨ Fintype.card W = 8)
    (hp : HasThreePacking G) : HasUniqueThreePacking G := by
  classical
  refine ⟨hp, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  have hr₁ : (packingGraph H₁).IsRegularOfDegree 6 := h₁.isRegularOfDegree hreg
  have hr₂ : (packingGraph H₂).IsRegularOfDegree 6 := h₂.isRegularOfDegree hreg
  rcases hcard with h7 | h8
  · rw [isRegularOfDegree_six_card_seven_eq_top h7 hr₁,
      isRegularOfDegree_six_card_seven_eq_top h7 hr₂]
    exact ⟨Iso.refl⟩
  · have hc₁ : (packingGraph H₁)ᶜ.IsRegularOfDegree 1 := by
      simpa [h8] using hr₁.compl
    have hc₂ : (packingGraph H₂)ᶜ.IsRegularOfDegree 1 := by
      simpa [h8] using hr₂.compl
    obtain ⟨e⟩ := isRegularOfDegree_one_iso 8 h8 h8 hc₁ hc₂
    exact ⟨isoOfComplIso e⟩

/-- For any `2`-regular graph `G` of order `7` or `8`, if the Oberwolfach problem instance for `G`
has a solution, then `G` has a unique packing of three copies. -/
theorem oberwolfach_uniqueness [Fintype W] {G : SimpleGraph W} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 2) (hcard : Fintype.card W = 7 ∨ Fintype.card W = 8)
    (hop : HasOberwolfachSolution G) : HasUniqueThreePacking G :=
  hasUniqueThreePacking_of_card_seven_or_eight hreg hcard
    (oberwolfach_implies_hasThreePacking (by omega) hop)

/-- Any nonempty `2`-regular graph on strictly fewer than `7` vertices has no packing of three
copies. -/
theorem not_hasThreePacking_of_isRegularOfDegree_two_lt_seven [Fintype W] [Nonempty W]
    {G : SimpleGraph W} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    (hcard : Fintype.card W < 7) : ¬ HasThreePacking G := by
  classical
  rintro ⟨H, hH⟩
  have hdeg := hH.isRegularOfDegree hreg (Classical.arbitrary W)
  have hle : (packingGraph H).degree (Classical.arbitrary W) ≤ Fintype.card W - 1 := by
    have := (packingGraph H).degree_lt_card_verts (Classical.arbitrary W)
    omega
  omega

/-- The single cycles `C_3`, `C_4`, `C_5`, `C_6` have no packing of three copies. -/
theorem not_hasThreePacking_cycle_three_to_six {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6) :
    ¬ HasThreePacking (twoFactor [n]) := by
  have hreg := twoFactor_isRegularOfDegree_two (L := [n]) fun m hm ↦ by
    simp only [List.mem_singleton] at hm
    omega
  have : Nonempty (TwoFactorVertex [n]) := nonempty_twoFactorVertex (by simp) fun m hm ↦ by
    simp only [List.mem_singleton] at hm
    omega
  exact not_hasThreePacking_of_isRegularOfDegree_two_lt_seven hreg (by simp; omega)

/-- Disjoint graphs cannot share an edge. -/
private lemma disjoint_not_both_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hd : Disjoint G₁ G₂) {u v : V} (h₁ : G₁.Adj u v) (h₂ : G₂.Adj u v) : False := by
  have hbot : G₁ ⊓ G₂ = ⊥ := disjoint_iff.mp hd
  have hadj : (G₁ ⊓ G₂).Adj u v := ⟨h₁, h₂⟩
  rw [hbot] at hadj
  exact hadj

/-- `2C_3` has no packing of three copies (in fact no two edge-disjoint copies). -/
theorem not_hasThreePacking_two_C3 : ¬ HasThreePacking (twoFactor [3, 3]) := by
  let v₀ : TwoFactorVertex [3, 3] := (Sum.inl (0 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [3])
  let v₁ : TwoFactorVertex [3, 3] := (Sum.inl (1 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [3])
  let v₂ : TwoFactorVertex [3, 3] := (Sum.inl (2 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [3])
  let w₀ : TwoFactorVertex [3, 3] :=
    Sum.inr (Sum.inl (0 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [])
  let w₁ : TwoFactorVertex [3, 3] :=
    Sum.inr (Sum.inl (1 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [])
  let w₂ : TwoFactorVertex [3, 3] :=
    Sum.inr (Sum.inl (2 : Fin 3) : Fin 3 ⊕ TwoFactorVertex [])
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hv01 : v₀ ≠ v₁ := fun h ↦ h01 (Sum.inl.inj h)
  have hv02 : v₀ ≠ v₂ := fun h ↦ h02 (Sum.inl.inj h)
  have hv12 : v₁ ≠ v₂ := fun h ↦ h12 (Sum.inl.inj h)
  have hw01 : w₀ ≠ w₁ := fun h ↦ h01 (Sum.inl.inj (Sum.inr.inj h))
  have hw02 : w₀ ≠ w₂ := fun h ↦ h02 (Sum.inl.inj (Sum.inr.inj h))
  have hw12 : w₁ ≠ w₂ := fun h ↦ h12 (Sum.inl.inj (Sum.inr.inj h))
  classical
  rintro ⟨H, hH⟩
  obtain ⟨e₀⟩ := hH.iso 0
  obtain ⟨e₁⟩ := hH.iso 1
  let p₀ := e₀ v₀
  have hdisj : Disjoint (H 0) (H 1) := hH.disjoint (by decide)
  let u₀ := e₁.symm p₀
  have hinl_adj : ∀ x y : Fin 3, x ≠ y →
      (twoFactor [3, 3]).Adj
        (Sum.inl x : Fin 3 ⊕ TwoFactorVertex [3])
        (Sum.inl y : Fin 3 ⊕ TwoFactorVertex [3]) := fun x y hxy ↦ by
    change (SimpleGraph.cycleGraph 3 ⊕g twoFactor [3]).Adj (Sum.inl x) (Sum.inl y)
    rw [sum_adj_inl, cycleGraph_three_eq_top]
    exact hxy
  have hinr_adj : ∀ x y : Fin 3, x ≠ y →
      (twoFactor [3, 3]).Adj
        (Sum.inr (Sum.inl x : Fin 3 ⊕ TwoFactorVertex []))
        (Sum.inr (Sum.inl y : Fin 3 ⊕ TwoFactorVertex [])) := fun x y hxy ↦ by
    change (SimpleGraph.cycleGraph 3 ⊕g (SimpleGraph.cycleGraph 3 ⊕g twoFactor [])).Adj
      (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl y))
    rw [sum_adj_inr, sum_adj_inl, cycleGraph_three_eq_top]
    exact hxy
  have hnot1 : ¬ (H 1).Adj p₀ (e₀ v₁) := fun h ↦
    disjoint_not_both_adj hdisj (e₀.map_rel_iff.mpr (hinl_adj 0 1 h01)) h
  have hnot2 : ¬ (H 1).Adj p₀ (e₀ v₂) := fun h ↦
    disjoint_not_both_adj hdisj (e₀.map_rel_iff.mpr (hinl_adj 0 2 h02)) h
  have hnb_pair : ∀ x : TwoFactorVertex [3, 3], ∃ y z : TwoFactorVertex [3, 3],
      y ≠ z ∧ (twoFactor [3, 3]).Adj x y ∧ (twoFactor [3, 3]).Adj x z ∧
        (twoFactor [3, 3]).Adj y z := by
    rintro (x | (x | x))
    · fin_cases x
      · exact ⟨v₁, v₂, hv12, hinl_adj 0 1 h01, hinl_adj 0 2 h02, hinl_adj 1 2 h12⟩
      · exact ⟨v₀, v₂, hv02, hinl_adj 1 0 h01.symm, hinl_adj 1 2 h12, hinl_adj 0 2 h02⟩
      · exact ⟨v₀, v₁, hv01, hinl_adj 2 0 h02.symm, hinl_adj 2 1 h12.symm, hinl_adj 0 1 h01⟩
    · fin_cases x
      · exact ⟨w₁, w₂, hw12, hinr_adj 0 1 h01, hinr_adj 0 2 h02, hinr_adj 1 2 h12⟩
      · exact ⟨w₀, w₂, hw02, hinr_adj 1 0 h01.symm, hinr_adj 1 2 h12, hinr_adj 0 2 h02⟩
      · exact ⟨w₀, w₁, hw01, hinr_adj 2 0 h02.symm, hinr_adj 2 1 h12.symm, hinr_adj 0 1 h01⟩
    · exact x.elim
  obtain ⟨y, z, hyz, huy, huz, hyz_adj⟩ := hnb_pair u₀
  have h1y : (H 1).Adj p₀ (e₁ y) := by simpa [u₀] using e₁.map_rel_iff.mpr huy
  have h1z : (H 1).Adj p₀ (e₁ z) := by simpa [u₀] using e₁.map_rel_iff.mpr huz
  have h1yz : (H 1).Adj (e₁ y) (e₁ z) := e₁.map_rel_iff.mpr hyz_adj
  have hmem : ∀ w, (H 1).Adj p₀ w → ∃ c : Fin 3,
      w = e₀ (Sum.inr (Sum.inl c : Fin 3 ⊕ TwoFactorVertex [])) := by
    intro w hw
    rcases hpre : e₀.symm w with c | (c | c)
    · exfalso
      have hw_eq : w = e₀ (Sum.inl c) := by
        simpa [hpre] using (e₀.apply_symm_apply w).symm
      fin_cases c
      · have : w = p₀ := hw_eq
        exact (H 1).loopless.irrefl p₀ (this ▸ hw)
      · exact hnot1 (hw_eq ▸ hw)
      · exact hnot2 (hw_eq ▸ hw)
    · refine ⟨c, ?_⟩
      simpa [hpre] using (e₀.apply_symm_apply w).symm
    · exact c.elim
  obtain ⟨cy, hcy⟩ := hmem (e₁ y) h1y
  obtain ⟨cz, hcz⟩ := hmem (e₁ z) h1z
  have hcyz : cy ≠ cz := fun h ↦ hyz (e₁.injective (hcy.trans (h ▸ hcz.symm)))
  have h0yz : (H 0).Adj (e₁ y) (e₁ z) := by
    rw [hcy, hcz]
    exact e₀.map_rel_iff.mpr (hinr_adj cy cz hcyz)
  exact disjoint_not_both_adj hdisj h0yz h1yz

end

end OberwolfachAndSmallObstructions

end Papers.arxiv_2403_11721
