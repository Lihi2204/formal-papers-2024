module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import Mathlib.Order.Hom.BoundedLattice
public import Papers.arxiv_2408_13853.Orientations

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Linear Operators on Simple Graphs: Core Definitions and Bijection Infrastructure

Formalizes the core definitions and structural properties of Boolean linear operators on simple
graphs from Section 4 of *Graph Cordiality -- Extremes and Preservers* (`arXiv:2408.13853`),
including preservation and strong preservation of graph properties, nonsingularity, vertex
permutations, edge graphs, $2$-stars, Lemmas 4.1, 4.2, and 4.6, and the action of bijective linear
operators on edge graphs and edge counts under standard Lean axioms.

## Main declarations

- `LinearOp`, `linearOpIter`, `Preserves`, `StronglyPreserves`, `IsNonsingular`
- `vertexPermLinearOp`, `IsVertexPermutation`, `isVertexPermutation_iff_map`
- `addCordialSet`, `prodCordialSet`, `twoThreeOrientableSet`, `threeRegularSet`
- `IsEdgeGraph`, `IsTwoStar`, `LinearOp.sup_edgeFinset`
- `linearOp_injective_iff_surjective`, `linearOp_surjective_iff_bijective`,
  `linearOp_injective_iff_bijective`
- `IsVertexPermutation.stronglyPreserves_addCordialSet`,
  `IsVertexPermutation.stronglyPreserves_prodCordialSet`,
  `IsVertexPermutation.stronglyPreserves_twoThreeOrientableSet`
- `bijective_idempotent_eq_id`, `exists_idempotent_iterate`,
  `LinearOp.isEdgeGraph_apply_of_bijective`, `LinearOp.card_edgeFinset_apply_of_bijective`
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function

variable {V : Type*}

/-! ### 1. Linear Operators, Preservers, and Vertex Permutations -/

/-- A Boolean linear operator on simple graphs over `V`: a map preserving binary union `⊔` and
the edgeless graph `⊥`. -/
abbrev LinearOp (V : Type*) := SupBotHom (SimpleGraph V) (SimpleGraph V)

/-- `n`-fold iterate of a `LinearOp V` as a `LinearOp V`. -/
def linearOpIter (T : LinearOp V) : ℕ → LinearOp V
  | 0 => SupBotHom.id (SimpleGraph V)
  | n + 1 => T.comp (linearOpIter T n)

/-- Applying `linearOpIter T n` agrees with `T^[n]`. -/
@[simp] theorem linearOpIter_apply (T : LinearOp V) (n : ℕ) (G : SimpleGraph V) :
    linearOpIter T n G = (T^[n]) G := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg T (ih G)

/-- A linear operator `T` preserves a set `X` of simple graphs if `G ∈ X → T G ∈ X`. -/
def Preserves (T : LinearOp V) (X : Set (SimpleGraph V)) : Prop :=
  ∀ G ∈ X, T G ∈ X

/-- Definitional unfolding of `Preserves`. -/
theorem preserves_def (T : LinearOp V) (X : Set (SimpleGraph V)) :
    Preserves T X = ∀ G ∈ X, T G ∈ X := by rfl

/-- Membership-form characterization of `Preserves`. -/
@[simp] theorem preserves_iff {T : LinearOp V} {X : Set (SimpleGraph V)} :
    Preserves T X ↔ ∀ G ∈ X, T G ∈ X := by rfl

/-- A linear operator `T` strongly preserves `X` if it preserves both `X` and `Xᶜ`. -/
def StronglyPreserves (T : LinearOp V) (X : Set (SimpleGraph V)) : Prop :=
  Preserves T X ∧ Preserves T Xᶜ

/-- Definitional unfolding of `StronglyPreserves`. -/
theorem stronglyPreserves_def (T : LinearOp V) (X : Set (SimpleGraph V)) :
    StronglyPreserves T X = (Preserves T X ∧ Preserves T Xᶜ) := by rfl

/-- `T` strongly preserves `X` iff `T G ∈ X ↔ G ∈ X` for every graph `G`. -/
@[simp] theorem stronglyPreserves_iff {T : LinearOp V} {X : Set (SimpleGraph V)} :
    StronglyPreserves T X ↔ ∀ G, T G ∈ X ↔ G ∈ X := by
  rw [stronglyPreserves_def, preserves_def, preserves_def]
  constructor
  · rintro ⟨h1, h2⟩ G
    exact ⟨fun hTG ↦ by_contra fun hG ↦ h2 G hG hTG, fun hG ↦ h1 G hG⟩
  · intro h
    exact ⟨fun G hG ↦ (h G).mpr hG, fun G hG hTG ↦ hG ((h G).mp hTG)⟩

/-- Strong preservation is closed under composition of linear operators. -/
theorem StronglyPreserves.comp {S T : LinearOp V} {X : Set (SimpleGraph V)}
    (hS : StronglyPreserves S X) (hT : StronglyPreserves T X) :
    StronglyPreserves (S.comp T) X := by
  rw [stronglyPreserves_iff] at hS hT ⊢
  intro G
  exact (hS (T G)).trans (hT G)

/-- Strong preservation is closed under iterates `linearOpIter T d`. -/
theorem StronglyPreserves.iter {T : LinearOp V} {X : Set (SimpleGraph V)}
    (hT : StronglyPreserves T X) (d : ℕ) :
    StronglyPreserves (linearOpIter T d) X := by
  induction d with
  | zero =>
    rw [stronglyPreserves_iff]
    intro G; rfl
  | succ d ih => exact hT.comp ih

/-- A linear operator `T` is nonsingular if `⊥` is the only graph mapped to `⊥`. -/
def IsNonsingular (T : LinearOp V) : Prop :=
  ∀ G, T G = ⊥ → G = ⊥

/-- Definitional unfolding of `IsNonsingular`. -/
theorem isNonsingular_def (T : LinearOp V) :
    IsNonsingular T = ∀ G, T G = ⊥ → G = ⊥ := by rfl

/-- Characterization of `IsNonsingular`. -/
@[simp] theorem isNonsingular_iff {T : LinearOp V} :
    IsNonsingular T ↔ ∀ G, T G = ⊥ → G = ⊥ := by rfl

/-- The linear operator induced by a permutation `σ : Equiv.Perm V` of the vertex set. -/
def vertexPermLinearOp (σ : Equiv.Perm V) : LinearOp V where
  toFun := σ.simpleGraph
  map_sup' G H := by
    ext u v
    simp [Equiv.simpleGraph_apply]
  map_bot' := by
    ext u v
    simp [Equiv.simpleGraph_apply]

/-- Evaluation of `vertexPermLinearOp`. -/
@[simp] theorem vertexPermLinearOp_apply (σ : Equiv.Perm V) (G : SimpleGraph V) :
    vertexPermLinearOp σ G = σ.simpleGraph G := by rfl

/-- A linear operator `T` is a vertex permutation if there is `σ : Equiv.Perm V` with
`T G = σ.simpleGraph G` for every `G`. -/
def IsVertexPermutation (T : LinearOp V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ G, T G = σ.simpleGraph G

/-- Definitional unfolding of `IsVertexPermutation`. -/
theorem isVertexPermutation_def (T : LinearOp V) :
    IsVertexPermutation T = ∃ σ : Equiv.Perm V, ∀ G, T G = σ.simpleGraph G := by rfl

/-- Characterization of `IsVertexPermutation` via `SimpleGraph.map`. -/
theorem isVertexPermutation_iff_map (T : LinearOp V) :
    IsVertexPermutation T ↔ ∃ σ : Equiv.Perm V, ∀ G, T G = G.map σ.toEmbedding := by
  rw [isVertexPermutation_def]
  refine exists_congr fun σ ↦ forall_congr' fun G ↦ ?_
  have heq : σ.simpleGraph G = G.map σ.toEmbedding := by
    ext u v
    rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj, SimpleGraph.map_adj]
    constructor
    · intro h
      exact ⟨σ.symm u, σ.symm v, h, σ.apply_symm_apply u, σ.apply_symm_apply v⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      simpa using hab
  rw [heq]

/-! ### 2. Property Sets, Edge Graphs, and $2$-Stars -/

/-- The set of `(ZMod 2, +)`-cordial simple graphs on `V`. -/
def addCordialSet (V : Type*) : Set (SimpleGraph V) := {G | IsAddCordial G}

/-- Membership in `addCordialSet`. -/
@[simp] theorem mem_addCordialSet {G : SimpleGraph V} :
    G ∈ addCordialSet V ↔ IsAddCordial G := by rfl

/-- The set of `(ZMod 2, ×)`-cordial simple graphs on `V`. -/
def prodCordialSet (V : Type*) : Set (SimpleGraph V) := {G | IsProdCordial G}

/-- Membership in `prodCordialSet`. -/
@[simp] theorem mem_prodCordialSet {G : SimpleGraph V} :
    G ∈ prodCordialSet V ↔ IsProdCordial G := by rfl

/-- The set of `(2,3)`-orientable simple graphs on `V`. -/
def twoThreeOrientableSet (V : Type*) : Set (SimpleGraph V) := {G | IsTwoThreeOrientable G}

/-- Membership in `twoThreeOrientableSet`. -/
@[simp] theorem mem_twoThreeOrientableSet {G : SimpleGraph V} :
    G ∈ twoThreeOrientableSet V ↔ IsTwoThreeOrientable G := by rfl

/-- The set of `3`-regular simple graphs on `V`. -/
def threeRegularSet (V : Type*) : Set (SimpleGraph V) :=
  {G | ∀ v : V, (G.neighborSet v).ncard = 3}

/-- On a locally finite graph, membership in `threeRegularSet` agrees with
`SimpleGraph.IsRegularOfDegree 3`. -/
@[simp] theorem mem_threeRegularSet_iff {G : SimpleGraph V} [G.LocallyFinite] :
    G ∈ threeRegularSet V ↔ G.IsRegularOfDegree 3 := by
  change (∀ v : V, (G.neighborSet v).ncard = 3) ↔ ∀ v : V, G.degree v = 3
  refine forall_congr' fun v ↦ ?_
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]

/-- A simple graph `G` is an edge graph if it consists of a single undirected edge. -/
def IsEdgeGraph (G : SimpleGraph V) : Prop :=
  ∃ e ∈ (⊤ : SimpleGraph V).edgeSet, G = SimpleGraph.fromEdgeSet {e}

/-- Definitional unfolding of `IsEdgeGraph`. -/
theorem isEdgeGraph_def (G : SimpleGraph V) :
    IsEdgeGraph G = ∃ e ∈ (⊤ : SimpleGraph V).edgeSet, G = SimpleGraph.fromEdgeSet {e} := by rfl

private lemma not_mem_diagSet_of_mem_top_edgeSet {e : Sym2 V}
    (he : e ∈ (⊤ : SimpleGraph V).edgeSet) : e ∉ Sym2.diagSet :=
  (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he

/-- Pair-of-vertices characterization of `IsEdgeGraph`. -/
theorem isEdgeGraph_iff_exists_pair {G : SimpleGraph V} :
    IsEdgeGraph G ↔ ∃ u v : V, u ≠ v ∧ G = SimpleGraph.fromEdgeSet {s(u, v)} := by
  rw [isEdgeGraph_def]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ u v => exact ⟨u, v, he, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), huv, rfl⟩

/-- `SimpleGraph.fromEdgeSet {e} ≤ G` iff `e ∈ G.edgeSet` for non-diagonal `e`. -/
theorem fromEdgeSet_singleton_le_iff {e : Sym2 V} (he : e ∈ (⊤ : SimpleGraph V).edgeSet)
    {G : SimpleGraph V} : SimpleGraph.fromEdgeSet {e} ≤ G ↔ e ∈ G.edgeSet := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
  have hdiag := not_mem_diagSet_of_mem_top_edgeSet he
  have hdiff : ({e} \ Sym2.diagSet : Set (Sym2 V)) = {e} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hdiag⟩⟩
  rw [hdiff, Set.singleton_subset_iff]

/-- Edge-set cardinality characterization of `IsEdgeGraph`. -/
theorem isEdgeGraph_iff_ncard_edgeSet_eq_one {G : SimpleGraph V} :
    IsEdgeGraph G ↔ G.edgeSet.ncard = 1 := by
  rw [isEdgeGraph_def, Set.ncard_eq_one]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    have hdiag := not_mem_diagSet_of_mem_top_edgeSet he
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hdiag⟩⟩
  · rintro ⟨e, heq⟩
    have heG : e ∈ G.edgeSet := heq ▸ Set.mem_singleton e
    have heTop : e ∈ (⊤ : SimpleGraph V).edgeSet := SimpleGraph.edgeSet_mono le_top heG
    have hdiag := not_mem_diagSet_of_mem_top_edgeSet heTop
    refine ⟨e, heTop, ?_⟩
    rw [← SimpleGraph.edgeSet_inj, heq, SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨h, h ▸ hdiag⟩, fun h ↦ h.1⟩

/-- `edgeFinset` cardinality characterization of `IsEdgeGraph`. -/
theorem isEdgeGraph_iff_card_edgeFinset_eq_one {G : SimpleGraph V}
    [Fintype G.edgeSet] : IsEdgeGraph G ↔ #G.edgeFinset = 1 := by
  rw [isEdgeGraph_iff_ncard_edgeSet_eq_one, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Order-theoretic atom characterization of `IsEdgeGraph`. -/
theorem isEdgeGraph_iff_atom {G : SimpleGraph V} :
    IsEdgeGraph G ↔ G ≠ ⊥ ∧ ∀ H : SimpleGraph V, H < G → H = ⊥ := by
  constructor
  · rintro ⟨e, he, rfl⟩
    have hdiag := not_mem_diagSet_of_mem_top_edgeSet he
    have he_mem : e ∈ (SimpleGraph.fromEdgeSet {e}).edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨Set.mem_singleton e, hdiag⟩
    refine ⟨fun hbot ↦ by simp [hbot] at he_mem, fun H hlt ↦ ?_⟩
    rw [← SimpleGraph.edgeSet_eq_empty]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx_le : x ∈ (SimpleGraph.fromEdgeSet {e}).edgeSet :=
      SimpleGraph.edgeSet_mono hlt.le hx
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hx_le
    have hxe : x = e := Set.mem_singleton_iff.mp hx_le.1
    subst hxe
    exact hlt.not_ge ((fromEdgeSet_singleton_le_iff he).mpr hx)
  · rintro ⟨hne, hatom⟩
    have hne_set : G.edgeSet.Nonempty := SimpleGraph.edgeSet_nonempty.mpr hne
    rcases hne_set with ⟨e, heG⟩
    have heTop : e ∈ (⊤ : SimpleGraph V).edgeSet := SimpleGraph.edgeSet_mono le_top heG
    refine ⟨e, heTop, ?_⟩
    have hle : SimpleGraph.fromEdgeSet {e} ≤ G :=
      (fromEdgeSet_singleton_le_iff heTop).mpr heG
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.symm
    · have hbot := hatom _ hlt
      have he_mem : e ∈ (SimpleGraph.fromEdgeSet {e}).edgeSet := by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨Set.mem_singleton e, not_mem_diagSet_of_mem_top_edgeSet heTop⟩
      simp [hbot] at he_mem

/-- A simple graph `G` is a `2`-star (`2`-path $P_3$) if it is formed by two distinct incident
edges $\{a, b\}$ and $\{a, c\}$ on three pairwise distinct vertices $a, b, c$. -/
def IsTwoStar (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G = SimpleGraph.fromEdgeSet {s(a, b), s(a, c)}

/-- Definitional unfolding of `IsTwoStar`. -/
theorem isTwoStar_def (G : SimpleGraph V) :
    IsTwoStar G =
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G = SimpleGraph.fromEdgeSet {s(a, b), s(a, c)} := by rfl

/-- Decomposition of any finite simple graph as the `Finset.sup` of its edge graphs, and the
resulting action of a `LinearOp V`. -/
theorem LinearOp.sup_edgeFinset [Fintype V] (T : LinearOp V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    T G = G.edgeFinset.sup fun e ↦ T (SimpleGraph.fromEdgeSet {e}) := by
  have hG : (G.edgeFinset.sup fun e ↦ SimpleGraph.fromEdgeSet {e}) = G := by
    apply le_antisymm
    · refine Finset.sup_le fun e he ↦ ?_
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      exact (fromEdgeSet_singleton_le_iff (SimpleGraph.edgeSet_mono le_top heG)).mpr heG
    · intro u v huv
      have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      have hle : SimpleGraph.fromEdgeSet {s(u, v)} ≤
          G.edgeFinset.sup fun e ↦ SimpleGraph.fromEdgeSet {e} :=
        Finset.le_sup (f := fun e ↦ SimpleGraph.fromEdgeSet {e}) he
      exact hle ⟨Set.mem_singleton _, huv.ne⟩
  conv_lhs => rw [← hG]
  exact map_finset_sup T G.edgeFinset (fun e ↦ SimpleGraph.fromEdgeSet {e})

/-! ### 3. Lemmas 4.1, 4.2, and 4.6, and Bijective Linear Operators -/

private theorem finite_simpleGraph [Finite V] : Finite (SimpleGraph V) :=
  Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext

/-- Injectivity and surjectivity coincide for linear operators on a finite vertex set. -/
theorem linearOp_injective_iff_surjective [Finite V] (T : LinearOp V) :
    Injective T ↔ Surjective T := by
  have _ : Finite (SimpleGraph V) := finite_simpleGraph
  exact Finite.injective_iff_surjective

/-- Surjectivity and bijectivity coincide for linear operators on a finite vertex set. -/
theorem linearOp_surjective_iff_bijective [Finite V] (T : LinearOp V) :
    Surjective T ↔ Bijective T := by
  have _ : Finite (SimpleGraph V) := finite_simpleGraph
  exact ⟨fun h ↦ ⟨Finite.injective_iff_surjective.mpr h, h⟩, Bijective.surjective⟩

/-- Injectivity and bijectivity coincide for linear operators on a finite vertex set. -/
theorem linearOp_injective_iff_bijective [Finite V] (T : LinearOp V) :
    Injective T ↔ Bijective T :=
  (linearOp_injective_iff_surjective T).trans (linearOp_surjective_iff_bijective T)

private def equivSimpleGraphIso (σ : Equiv.Perm V) (G : SimpleGraph V) :
    G ≃g σ.simpleGraph G where
  toEquiv := σ
  map_rel_iff' := by
    intro a b
    simp [Equiv.simpleGraph_apply]

/-- Every vertex permutation strongly preserves the set of `(ZMod 2, +)`-cordial graphs. -/
theorem IsVertexPermutation.stronglyPreserves_addCordialSet {T : LinearOp V}
    (hT : IsVertexPermutation T) : StronglyPreserves T (addCordialSet V) := by
  rcases hT with ⟨σ, hσ⟩
  rw [stronglyPreserves_iff]
  intro G
  rw [mem_addCordialSet, mem_addCordialSet, hσ G]
  exact (iso_isAddCordial_iff (equivSimpleGraphIso σ G)).symm

/-- Every vertex permutation strongly preserves the set of `(ZMod 2, ×)`-cordial graphs. -/
theorem IsVertexPermutation.stronglyPreserves_prodCordialSet {T : LinearOp V}
    (hT : IsVertexPermutation T) : StronglyPreserves T (prodCordialSet V) := by
  rcases hT with ⟨σ, hσ⟩
  rw [stronglyPreserves_iff]
  intro G
  rw [mem_prodCordialSet, mem_prodCordialSet, hσ G]
  exact (iso_isProdCordial_iff (equivSimpleGraphIso σ G)).symm

/-- Every vertex permutation strongly preserves the set of `(2,3)`-orientable graphs. -/
theorem IsVertexPermutation.stronglyPreserves_twoThreeOrientableSet {T : LinearOp V}
    (hT : IsVertexPermutation T) : StronglyPreserves T (twoThreeOrientableSet V) := by
  rcases hT with ⟨σ, hσ⟩
  rw [stronglyPreserves_iff]
  intro G
  rw [mem_twoThreeOrientableSet, mem_twoThreeOrientableSet, hσ G]
  exact (iso_isTwoThreeOrientable_iff (equivSimpleGraphIso σ G)).symm

/-- A bijective idempotent self-map is the identity map. -/
theorem bijective_idempotent_eq_id {α : Type*} {Φ : α → α}
    (hbij : Bijective Φ) (hidem : Φ ∘ Φ = Φ) : Φ = id := by
  funext a
  exact hbij.injective (congrFun hidem a)

/-- Every self-map of a finite type admits a positive iterate `d ≥ 1` that is idempotent. -/
theorem exists_idempotent_iterate {α : Type*} [Finite α] (f : α → α) :
    ∃ d ≥ 1, (f^[d]) ∘ (f^[d]) = f^[d] := by
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ (f^[i]) = (f^[j]) := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (f^[k]))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact absurd rfl hne
    · exact ⟨j, i, hgt, heq.symm⟩
  let m := j - i
  have hm : 1 ≤ m := by omega
  have hstep : (f^[i + m]) = (f^[i]) := by
    have hij_eq : i + m = j := by omega
    rw [hij_eq]
    exact heq.symm
  have hmul : ∀ t : ℕ, (f^[i + t * m]) = (f^[i]) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hadd : i + (t + 1) * m = m + (i + t * m) := by ring
      rw [hadd, Function.iterate_add, ih, ← Function.iterate_add, Nat.add_comm m i, hstep]
  let d := (i + 1) * m
  have hd_ge : 1 ≤ d := Nat.mul_pos (Nat.succ_pos i) hm
  refine ⟨d, hd_ge, ?_⟩
  rw [← Function.iterate_add]
  have hdi : i ≤ d := by
    have : i + 1 ≤ (i + 1) * m := Nat.le_mul_of_pos_right _ hm
    omega
  have h1 : (f^[d + d]) = (f^[d - i]) ∘ (f^[i + (i + 1) * m]) := by
    rw [← Function.iterate_add]
    congr 1
    omega
  have h2 : (f^[d]) = (f^[d - i]) ∘ (f^[i]) := by
    rw [← Function.iterate_add]
    congr 1
    omega
  rw [h1, hmul (i + 1), ← h2]

/-- Every bijective linear operator on a finite vertex set has a two-sided inverse that is itself
a `LinearOp V` (realized as a finite iterate of `T`). -/
theorem exists_invLinearOp_of_bijective [Finite V] {T : LinearOp V} (hbij : Bijective T) :
    ∃ S : LinearOp V, S.comp T = SupBotHom.id _ ∧ T.comp S = SupBotHom.id _ := by
  have _ : Finite (SimpleGraph V) := finite_simpleGraph
  obtain ⟨d, hd, hidem⟩ := exists_idempotent_iterate (T : SimpleGraph V → SimpleGraph V)
  have hbij_d : Bijective (T^[d]) := hbij.iterate d
  have hid : (T^[d]) = id := bijective_idempotent_eq_id hbij_d hidem
  refine ⟨linearOpIter T (d - 1), ?_, ?_⟩
  · ext G
    have h1 : linearOpIter T (d - 1) (T G) = linearOpIter T d G := by
      have hd' : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd']
      simp [linearOpIter_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [SupBotHom.comp_apply, h1, linearOpIter_apply, hid, id_eq, SupBotHom.id_apply]
  · ext G
    have h1 : T (linearOpIter T (d - 1) G) = linearOpIter T d G := by
      have hd' : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd', linearOpIter]
      rfl
    rw [SupBotHom.comp_apply, h1, linearOpIter_apply, hid, id_eq, SupBotHom.id_apply]

/-- A bijective linear operator on a finite vertex set is an order embedding (`H ≤ G ↔ T H ≤ T G`).
-/
theorem LinearOp.le_iff_le_of_bijective [Finite V] {T : LinearOp V} (hbij : Bijective T)
    {H G : SimpleGraph V} : T H ≤ T G ↔ H ≤ G := by
  obtain ⟨S, hST, _⟩ := exists_invLinearOp_of_bijective hbij
  constructor
  · intro hle
    have hmono : S (T H) ≤ S (T G) := OrderHomClass.mono S hle
    have hH : S (T H) = H := DFunLike.congr_fun hST H
    have hG : S (T G) = G := DFunLike.congr_fun hST G
    rwa [hH, hG] at hmono
  · exact fun hle ↦ OrderHomClass.mono T hle

/-- A bijective linear operator on a finite vertex set maps edge graphs to edge graphs (with
equivalence). -/
theorem LinearOp.isEdgeGraph_apply_iff_of_bijective [Finite V] {T : LinearOp V}
    (hbij : Bijective T) {G : SimpleGraph V} : IsEdgeGraph (T G) ↔ IsEdgeGraph G := by
  obtain ⟨S, hST, hTS⟩ := exists_invLinearOp_of_bijective hbij
  rw [isEdgeGraph_iff_atom, isEdgeGraph_iff_atom]
  have hbot : ∀ K : SimpleGraph V, T K = ⊥ ↔ K = ⊥ := fun K ↦ by
    constructor
    · intro h
      have := congrArg S h
      rwa [← SupBotHom.comp_apply, hST, SupBotHom.id_apply, map_bot] at this
    · rintro rfl; exact map_bot T
  refine and_congr (hbot G).not ?_
  constructor
  · intro h H hlt
    have hltT : T H < T G := lt_of_le_of_ne (OrderHomClass.mono T hlt.le)
      (fun heq ↦ hlt.ne (hbij.injective heq))
    exact (hbot H).mp (h (T H) hltT)
  · intro h K hlt
    have hTK : T (S K) = K := DFunLike.congr_fun hTS K
    have hleS : S K ≤ G := (LinearOp.le_iff_le_of_bijective hbij).mp (by simpa [hTK] using hlt.le)
    have hltS : S K < G := lt_of_le_of_ne hleS fun heq ↦ by
      rw [← hTK, heq] at hlt
      exact lt_irrefl _ hlt
    rw [← hTK, h (S K) hltS, map_bot]

/-- Forward form: a bijective linear operator maps edge graphs to edge graphs. -/
theorem LinearOp.isEdgeGraph_apply_of_bijective [Finite V] {T : LinearOp V}
    (hbij : Bijective T) {G : SimpleGraph V} (hG : IsEdgeGraph G) : IsEdgeGraph (T G) :=
  (LinearOp.isEdgeGraph_apply_iff_of_bijective hbij).mpr hG

/-- A bijective linear operator on a finite vertex set preserves `G.edgeSet.ncard`. -/
theorem LinearOp.ncard_edgeSet_apply_of_bijective [Finite V] {T : LinearOp V}
    (hbij : Bijective T) (G : SimpleGraph V) :
    (T G).edgeSet.ncard = G.edgeSet.ncard := by
  obtain ⟨S, _, hTS⟩ := exists_invLinearOp_of_bijective hbij
  have hbij_atoms :
      Set.ncard {E : SimpleGraph V | IsEdgeGraph E ∧ E ≤ G} =
        Set.ncard {E' : SimpleGraph V | IsEdgeGraph E' ∧ E' ≤ T G} := by
    have himg :
        {E' : SimpleGraph V | IsEdgeGraph E' ∧ E' ≤ T G} =
          T '' {E : SimpleGraph V | IsEdgeGraph E ∧ E ≤ G} := by
      ext E'
      simp only [Set.mem_ofPred, Set.mem_image]
      constructor
      · rintro ⟨hE', hle'⟩
        have hTSE : T (S E') = E' := DFunLike.congr_fun hTS E'
        refine ⟨S E', ⟨?_, ?_⟩, hTSE⟩
        · exact (LinearOp.isEdgeGraph_apply_iff_of_bijective hbij).mp (hTSE.symm ▸ hE')
        · exact (LinearOp.le_iff_le_of_bijective hbij).mp (hTSE.symm ▸ hle')
      · rintro ⟨E, ⟨hE, hle⟩, rfl⟩
        exact ⟨LinearOp.isEdgeGraph_apply_of_bijective hbij hE, OrderHomClass.mono T hle⟩
    rw [himg, Set.ncard_image_of_injective _ hbij.injective]
  have hatoms_eq_edges : ∀ H : SimpleGraph V,
      H.edgeSet.ncard = Set.ncard {E : SimpleGraph V | IsEdgeGraph E ∧ E ≤ H} := by
    intro H
    refine Set.BijOn.ncard_eq (f := fun e ↦ SimpleGraph.fromEdgeSet {e}) ⟨?_, ?_, ?_⟩
    · intro e heH
      have heTop : e ∈ (⊤ : SimpleGraph V).edgeSet := SimpleGraph.edgeSet_mono le_top heH
      exact ⟨⟨e, heTop, rfl⟩, (fromEdgeSet_singleton_le_iff heTop).mpr heH⟩
    · intro e₁ he₁ e₂ _ heq
      dsimp only at heq
      have hdiag := not_mem_diagSet_of_mem_top_edgeSet (SimpleGraph.edgeSet_mono le_top he₁)
      have h1 : e₁ ∈ (SimpleGraph.fromEdgeSet {e₁}).edgeSet := by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨Set.mem_singleton e₁, hdiag⟩
      rw [heq, SimpleGraph.edgeSet_fromEdgeSet] at h1
      exact Set.mem_singleton_iff.mp h1.1
    · rintro E ⟨⟨e, heTop, rfl⟩, hle⟩
      exact ⟨e, (fromEdgeSet_singleton_le_iff heTop).mp hle, rfl⟩
  rw [hatoms_eq_edges (T G), hatoms_eq_edges G, hbij_atoms.symm]

/-- A bijective linear operator on a finite vertex set preserves `#G.edgeFinset`. -/
theorem LinearOp.card_edgeFinset_apply_of_bijective [Finite V] {T : LinearOp V}
    (hbij : Bijective T) (G : SimpleGraph V) [Fintype G.edgeSet] [Fintype (T G).edgeSet] :
    #(T G).edgeFinset = #G.edgeFinset := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    SimpleGraph.coe_edgeFinset]
  exact LinearOp.ncard_edgeSet_apply_of_bijective hbij G

end Papers.arxiv_2408_13853
