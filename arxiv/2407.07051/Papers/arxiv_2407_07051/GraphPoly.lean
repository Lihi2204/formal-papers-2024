module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.BooleanPoly
public import Papers.arxiv_2407_07051.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Polynomial Representations, Subgraph Expansions, and Subgraph Isolation

This module formalizes Section 3.1 (graph polynomial representations and subgraph expansions) and
Appendix A.2 (weighted inclusion–exclusion and isolating colorful subgraphs) of Curticapean and
Neuen (`arXiv:2407.07051v3`):

* Graph-to-bitstring encoding `EdgeIdx`, `graphOfEdgeSet`, `graphOfBits`, `bitsOfGraph`,
  `graphBoolFun`, `graphPoly`, `subPoly`, and `indSubPoly`.
* Lemma 3.3 (`lem:polynomial-alternating-enumerator`), Corollary 3.4 (`cor:alt-enum-vs-degree`),
  Corollary 3.5 (`cor:polynomial-via-sub-poly`), and Corollary 3.6 (`cor:phi=sub`).
* Lemma A.2 (`lem:incl-excl`, `weighted_incl_excl`) and Lemma A.3 (`lem:sub-monotonicity`,
  `sub_monotonicity`).
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

/-! ### Graph Polynomial Representations and Subgraph Expansions (Section 3.1) -/

section GraphPolynomials

variable {R : Type*}

/-- The edge index type of `K_k`: all non-diagonal unordered pairs `{u, v} ∈ Sym2 (Fin k)`. -/
abbrev EdgeIdx (k : ℕ) : Type := {e : Sym2 (Fin k) // ¬e.IsDiag}

/-- The cardinality of `EdgeIdx k` is `k.choose 2`. -/
theorem card_edgeIdx (k : ℕ) : Fintype.card (EdgeIdx k) = k.choose 2 := by
  have heq : EdgeIdx k ≃ (⊤ : SimpleGraph (Fin k)).edgeSet :=
    { toFun := fun ⟨e, he⟩ => ⟨e, by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
          simpa using huv⟩
      invFun := fun ⟨e, he⟩ => ⟨e, by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
          simpa using huv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, ← Set.toFinset_card]
  have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  simpa [SimpleGraph.edgeFinset, Fintype.card_fin] using htop

/-- Map a subset `S : Finset (EdgeIdx k)` to the spanning subgraph `K_k[S]` on `Fin k`. -/
def graphOfEdgeSet {k : ℕ} (S : Finset (EdgeIdx k)) : SimpleGraph (Fin k) :=
  edgeSubgraph (Fin k) (S.map (Function.Embedding.subtype _))

@[simp] theorem graphOfEdgeSet_adj {k : ℕ} (S : Finset (EdgeIdx k)) {u v : Fin k} :
    (graphOfEdgeSet S).Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ S.map (Function.Embedding.subtype _) := by
  unfold graphOfEdgeSet
  exact edgeSubgraph_adj

instance instDecidableRelGraphOfEdgeSet {k : ℕ} (S : Finset (EdgeIdx k)) :
    DecidableRel (graphOfEdgeSet S).Adj :=
  fun _ _ => decidable_of_iff _ (graphOfEdgeSet_adj S).symm

theorem edgeFinset_graphOfEdgeSet {k : ℕ} (S : Finset (EdgeIdx k)) :
    (graphOfEdgeSet S).edgeFinset = S.map (Function.Embedding.subtype _) := by
  unfold graphOfEdgeSet
  refine edgeFinset_edgeSubgraph_of_subset (H := (⊤ : SimpleGraph (Fin k))) ?_
  intro e he
  rcases Finset.mem_map.mp he with ⟨⟨a, ha⟩, _, rfl⟩
  induction a using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using ha
    simp [huv]

theorem card_edgeFinset_graphOfEdgeSet {k : ℕ} (S : Finset (EdgeIdx k)) :
    (graphOfEdgeSet S).edgeFinset.card = S.card := by
  rw [edgeFinset_graphOfEdgeSet, Finset.card_map]

/-- Convert a bitstring `a : EdgeIdx k → Bool` into the graph `K_k[S_a]` on `Fin k`. -/
def graphOfBits {k : ℕ} (a : EdgeIdx k → Bool) : SimpleGraph (Fin k) :=
  graphOfEdgeSet (Finset.univ.filter fun e => a e = true)

@[simp] theorem graphOfBits_adj {k : ℕ} (a : EdgeIdx k → Bool) {u v : Fin k} :
    (graphOfBits a).Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ (Finset.univ.filter fun e : EdgeIdx k => a e = true).map
        (Function.Embedding.subtype _) := by
  unfold graphOfBits
  exact graphOfEdgeSet_adj _

instance instDecidableRelGraphOfBits {k : ℕ} (a : EdgeIdx k → Bool) :
    DecidableRel (graphOfBits a).Adj :=
  fun _ _ => decidable_of_iff _ (graphOfBits_adj a).symm

/-- Convert a simple graph `G : SimpleGraph (Fin k)` into its edge indicator bitstring. -/
def bitsOfGraph {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : EdgeIdx k → Bool :=
  fun e => decide (e.1 ∈ G.edgeSet)

@[simp] theorem bitsOfGraph_apply {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (e : EdgeIdx k) : bitsOfGraph G e = decide (e.1 ∈ G.edgeSet) := by
  rfl

theorem bitsOfGraph_eq_true_iff {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (e : EdgeIdx k) : bitsOfGraph G e = true ↔ e.1 ∈ G.edgeSet := by
  simp [bitsOfGraph]

theorem graphOfBits_boolIndicator {k : ℕ} (S : Finset (EdgeIdx k)) :
    graphOfBits (boolIndicator S) = graphOfEdgeSet S := by
  unfold graphOfBits
  congr 1
  ext e
  simp [boolIndicator_apply]

theorem graphOfBits_bitsOfGraph {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    graphOfBits (bitsOfGraph G) = G := by
  ext u v
  simp only [graphOfBits_adj, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, bitsOfGraph, decide_eq_true_eq, Function.Embedding.coe_subtype,
    Subtype.exists]
  constructor
  · rintro ⟨_, a, _, ha, hae⟩
    rw [hae] at ha
    exact ha
  · intro huv
    exact ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩

theorem bitsOfGraph_graphOfBits {k : ℕ} (a : EdgeIdx k → Bool) :
    bitsOfGraph (graphOfBits a) = a := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    change decide ((graphOfBits a).Adj u v) = a ⟨s(u, v), he⟩
    have hiff : (graphOfBits a).Adj u v ↔ a ⟨s(u, v), he⟩ = true := by
      rw [graphOfBits_adj]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨_, x, hx, hax, hxe⟩
        have : (⟨x, hx⟩ : EdgeIdx k) = ⟨s(u, v), he⟩ := Subtype.ext hxe
        exact this ▸ hax
      · intro ha
        exact ⟨huv, s(u, v), he, ha, rfl⟩
    cases ha : a ⟨s(u, v), he⟩
    · rw [decide_eq_false_iff_not, hiff, ha]
      exact Bool.false_ne_true
    · rw [decide_eq_true_iff, hiff, ha]

/-- The canonical equivalence between `SimpleGraph (Fin k)` and `{0,1}^{E(K_k)}`. -/
noncomputable def graphBitsEquiv (k : ℕ) : SimpleGraph (Fin k) ≃ (EdgeIdx k → Bool) := by
  classical
  exact
    { toFun := fun G => bitsOfGraph G
      invFun := graphOfBits
      left_inv := fun G => graphOfBits_bitsOfGraph G
      right_inv := fun a => by
        dsimp only
        convert bitsOfGraph_graphOfBits a }

theorem weight_bitsOfGraph {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    weight (bitsOfGraph G) = G.edgeFinset.card := by
  have hEq : graphOfEdgeSet (Finset.univ.filter fun e => bitsOfGraph G e = true) = G :=
    graphOfBits_bitsOfGraph G
  have h1 : (graphOfEdgeSet (Finset.univ.filter fun e => bitsOfGraph G e = true)).edgeFinset =
      G.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rw [hEq]
  rw [← h1, card_edgeFinset_graphOfEdgeSet]
  rfl

/-- The Boolean function `f_Φ : {0,1}^{E(K_k)} → R` associated to a graph invariant `Φ` on
`k`-vertex graphs (Section 3.1). -/
def graphBoolFun (Φ : GraphInvariant R) (k : ℕ) : (EdgeIdx k → Bool) → R :=
  fun a => Φ.toFun k (graphOfBits a)

@[simp] theorem graphBoolFun_apply (Φ : GraphInvariant R) {k : ℕ} (a : EdgeIdx k → Bool) :
    graphBoolFun Φ k a = Φ.toFun k (graphOfBits a) := by
  rfl

/-- The multilinear polynomial representation `q_Φ ∈ R[x_e : e ∈ E(K_k)]` of `Φ` on `k`-vertex
graphs (Eq. `eq:def-q-phi`, Section 3.1). -/
noncomputable def graphPoly [CommRing R] (Φ : GraphInvariant R) (k : ℕ) :
    MvPolynomial (EdgeIdx k) R :=
  multilinearExtension (graphBoolFun Φ k)

/-- **Lemma 3.3 (`lem:polynomial-alternating-enumerator`, coefficient form)**:
For every `S ⊆ E(K_k)`, `(f_Φ)↓(S) = Φ↓(K_k[S])`. -/
theorem mobiusCoeff_graphBoolFun_eq_altEnum [CommRing R] (Φ : GraphInvariant R) {k : ℕ}
    (S : Finset (EdgeIdx k)) :
    mobiusCoeff (graphBoolFun Φ k) S = Φ.altEnum (graphOfEdgeSet S) := by
  classical
  rw [mobiusCoeff_eq_sum, Φ.altEnum_eq_sum_sub (graphOfEdgeSet S)]
  rw [card_edgeFinset_graphOfEdgeSet]
  let emb : EdgeIdx k ↪ Sym2 (Fin k) := Function.Embedding.subtype _
  have hedge : (graphOfEdgeSet S).edgeFinset = S.map emb := edgeFinset_graphOfEdgeSet S
  refine Finset.sum_nbij'
    (fun T => T.map emb)
    (fun U => U.subtype (fun e => ¬e.IsDiag)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset, hedge]
    exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT)
  · intro U hU
    rw [Finset.mem_powerset] at hU ⊢
    intro e he
    have he' : e.1 ∈ (graphOfEdgeSet S).edgeFinset := hU (Finset.mem_subtype.mp he)
    rw [hedge, Finset.mem_map] at he'
    rcases he' with ⟨a, ha, hae⟩
    have : a = e := Subtype.ext hae
    exact this ▸ ha
  · intro T _
    ext e
    simp [emb, e.2]
  · intro U hU
    ext e
    simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · exact fun h => h.2
    · intro heU
      have heS : e ∈ S.map emb := hedge ▸ Finset.mem_powerset.mp hU heU
      rcases Finset.mem_map.mp heS with ⟨a, _, rfl⟩
      exact ⟨a.2, heU⟩
  · intro T _
    rw [Finset.card_map, GraphInvariant.eval_fin]
    congr 1
    simp [graphBoolFun, graphOfBits_boolIndicator, graphOfEdgeSet, emb]

/-- **Lemma 3.3 (`lem:polynomial-alternating-enumerator`, polynomial form)**:
`q_Φ(x) = ∑_{S ⊆ E(K_k)} Φ↓(K_k[S]) · x^S`. -/
theorem graphPoly_eq_sum_altEnum [CommRing R] (Φ : GraphInvariant R) (k : ℕ) :
    graphPoly Φ k =
      ∑ S : Finset (EdgeIdx k),
        MvPolynomial.C (Φ.altEnum (graphOfEdgeSet S)) * ∏ e ∈ S, MvPolynomial.X e := by
  unfold graphPoly
  rw [multilinearExtension_eq_sum_mobiusCoeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mobiusCoeff_graphBoolFun_eq_altEnum]

/-- **Corollary 3.4 (`cor:alt-enum-vs-degree`)**: For `ℓ ≥ 1`, `deg(q_Φ) ≥ ℓ` if and only if there
is a `k`-vertex graph `H` with `|E(H)| ≥ ℓ` and `Φ↓(H) ≠ 0`. -/
theorem totalDegree_graphBoolFun_ge_iff [CommRing R] (Φ : GraphInvariant R) {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    ℓ ≤ totalDegree (graphBoolFun Φ k) ↔
      ∃ H : SimpleGraph (Fin k),
        ℓ ≤ (by classical exact H.edgeFinset.card) ∧ Φ.altEnum H ≠ 0 := by
  classical
  constructor
  · intro hdeg
    have hne : graphBoolFun Φ k ≠ 0 := by
      intro h0
      have hd0 : totalDegree (graphBoolFun Φ k) = 0 := by
        rw [h0]
        exact Nat.eq_zero_of_le_zero (totalDegree_le_of_mem_lowDegree (Submodule.zero_mem _))
      omega
    obtain ⟨S, hScard, hSne⟩ := exists_card_eq_totalDegree_mobiusCoeff_ne_zero hne
    refine ⟨graphOfEdgeSet S, ?_, ?_⟩
    · convert (by rw [card_edgeFinset_graphOfEdgeSet, hScard]; exact hdeg :
        ℓ ≤ (graphOfEdgeSet S).edgeFinset.card)
    · rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
  · rintro ⟨H, hHcard, hHne⟩
    let S : Finset (EdgeIdx k) := H.edgeFinset.subtype (fun e => ¬e.IsDiag)
    have hHS : graphOfEdgeSet S = H := by
      ext u v
      simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_subtype,
        S, SimpleGraph.mem_edgeFinset, Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨_, e, _, he, heuv⟩
        rw [heuv] at he; exact he
      · intro huv
        exact ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩
    have hScard : S.card = H.edgeFinset.card := by
      rw [← card_edgeFinset_graphOfEdgeSet S]
      congr 1
      ext e
      simp [hHS]
    have hmob : mobiusCoeff (graphBoolFun Φ k) S ≠ 0 := by
      rw [mobiusCoeff_graphBoolFun_eq_altEnum, hHS]
      exact hHne
    have hle := card_le_totalDegree_of_mobiusCoeff_ne_zero hmob
    omega

/-- Unconditional version of Corollary 3.4 for any `ℓ : ℕ` when `Φ` is nonzero on `k`-vertex
graphs. -/
theorem totalDegree_graphBoolFun_ge_iff_of_ne_zero [CommRing R] (Φ : GraphInvariant R) {k ℓ : ℕ}
    (hne : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0) :
    ℓ ≤ totalDegree (graphBoolFun Φ k) ↔
      ∃ H : SimpleGraph (Fin k),
        ℓ ≤ (by classical exact H.edgeFinset.card) ∧ Φ.altEnum H ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · constructor
    · intro _
      have hfne : graphBoolFun Φ k ≠ 0 := by
        obtain ⟨G, hG⟩ := hne
        intro h0
        have := congrFun h0 (bitsOfGraph G)
        simp only [graphBoolFun, graphOfBits_bitsOfGraph, Pi.zero_apply] at this
        exact hG this
      obtain ⟨S, _, hSne⟩ := exists_card_eq_totalDegree_mobiusCoeff_ne_zero hfne
      refine ⟨graphOfEdgeSet S, Nat.zero_le _, ?_⟩
      rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
    · intro _; exact Nat.zero_le _
  · exact totalDegree_graphBoolFun_ge_iff Φ hpos

private theorem card_filter_eq_natCard {α : Type*} (p : α → Prop)
    (instF : Fintype α) (instP : DecidablePred p) :
    (@Finset.filter α p instP (@Finset.univ α instF)).card = Nat.card {x : α // p x} := by
  let _ : Fintype α := instF
  let _ : DecidablePred p := instP
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Express `G.copyCount H` using any `Fintype G.Subgraph` and `DecidablePred` instances to avoid
instance mismatch timeouts when `classical` is opened locally. -/
theorem copyCount_eq_card_filter {V W : Type*} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.Subgraph] [DecidablePred fun F : G.Subgraph => Nonempty (H ≃g F.coe)] :
    G.copyCount H = (Finset.univ.filter fun F : G.Subgraph => Nonempty (H ≃g F.coe)).card := by
  unfold SimpleGraph.copyCount
  exact (card_filter_eq_natCard (fun F : G.Subgraph => Nonempty (H ≃g F.coe)) _ _).trans
    (card_filter_eq_natCard (fun F : G.Subgraph => Nonempty (H ≃g F.coe)) _ _).symm

/-- Copy count is invariant under isomorphism of the pattern graph `H`. -/
theorem copyCount_congr_right {V W₁ W₂ : Type*} [Fintype V] (G : SimpleGraph V)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.copyCount H₁ = G.copyCount H₂ := by
  classical
  rw [copyCount_eq_card_filter, copyCount_eq_card_filter]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨iso⟩ => ⟨e.symm.trans iso⟩, fun ⟨iso⟩ => ⟨e.trans iso⟩⟩

/-- Copy count is invariant under isomorphism of the host graph `G`. -/
theorem copyCount_congr_left {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    G₁.copyCount H = G₂.copyCount H := by
  classical
  rw [copyCount_eq_card_filter, copyCount_eq_card_filter]
  refine Finset.card_nbij' (fun F => F.map e.toHom) (fun F => F.map e.symm.toHom) ?_ ?_ ?_ ?_
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨_, ⟨iso⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨iso.trans ?_⟩⟩
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨e v, ⟨v, hv, rfl⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
          rcases hw with ⟨v, hv, hvw⟩
          have : e.symm w = v := by rw [← hvw]; simp
          exact this ▸ hv⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
        map_rel_iff' := by
          rintro ⟨u, hu⟩ ⟨v, hv⟩
          change (F.map e.toHom).Adj (e u) (e v) ↔ F.Adj u v
          simp only [SimpleGraph.Subgraph.map_adj, Relation.map_apply]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            rw [e.injective ha, e.injective hb] at hab
            exact hab
          · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨_, ⟨iso⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨iso.trans ?_⟩⟩
    exact
      { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, ⟨w, hw, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨e v, by
          rcases hv with ⟨w, hw, hwv⟩
          have : e v = w := by rw [← hwv]; simp
          exact this ▸ hw⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
        map_rel_iff' := by
          rintro ⟨u, hu⟩ ⟨v, hv⟩
          change (F.map e.symm.toHom).Adj (e.symm u) (e.symm v) ↔ F.Adj u v
          simp only [SimpleGraph.Subgraph.map_adj, Relation.map_apply]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            rw [e.symm.injective ha, e.symm.injective hb] at hab
            exact hab
          · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  · intro F _
    apply SimpleGraph.Subgraph.ext
    · ext v; simp [SimpleGraph.Subgraph.map_verts]
    · funext u v; apply propext
      simp only [SimpleGraph.Subgraph.map_adj, Relation.map_apply]
      constructor
      · rintro ⟨a, b, ⟨c, d, hcd, rfl, rfl⟩, ha, hb⟩
        simpa [← ha, ← hb] using hcd
      · intro huv
        exact ⟨e u, e v, ⟨u, v, huv, rfl, rfl⟩, e.symm_apply_apply u, e.symm_apply_apply v⟩
  · intro F _
    apply SimpleGraph.Subgraph.ext
    · ext w; simp [SimpleGraph.Subgraph.map_verts]
    · funext u v; apply propext
      simp only [SimpleGraph.Subgraph.map_adj, Relation.map_apply]
      constructor
      · rintro ⟨a, b, ⟨c, d, hcd, rfl, rfl⟩, ha, hb⟩
        simpa [← ha, ← hb] using hcd
      · intro huv
        exact ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩,
          e.apply_symm_apply u, e.apply_symm_apply v⟩

/-- Lift `G.copyCount` to unlabeled `k`-vertex graphs `UnlabeledGraph k`. -/
noncomputable def unlabeledCopyCount {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ} :
    UnlabeledGraph k → ℕ :=
  Quotient.lift (fun H => G.copyCount H) fun _ _ h => by
    obtain ⟨e⟩ := isoSetoid_r_iff.mp h
    exact copyCount_congr_right G e

@[simp] theorem unlabeledCopyCount_mk {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (H : SimpleGraph (Fin k)) :
    unlabeledCopyCount G (Quotient.mk (isoSetoid k) H) = G.copyCount H := by
  rfl

/-- The subgraph polynomial `p_H(x) = ∑_{S ⊆ E(K_k), K_k[S] ≅ H} x^S` (Section 3.1). -/
noncomputable def subPoly (R : Type*) [CommRing R] {k : ℕ} (H : SimpleGraph (Fin k)) :
    MvPolynomial (EdgeIdx k) R := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Finset (EdgeIdx k))).filter
      (fun S => Nonempty (graphOfEdgeSet S ≃g H)), ∏ e ∈ S, MvPolynomial.X e

/-- Subgraph polynomial lifted to `UnlabeledGraph k`. -/
noncomputable def subPolyUnlabeled (R : Type*) [CommRing R] {k : ℕ} :
    UnlabeledGraph k → MvPolynomial (EdgeIdx k) R :=
  Quotient.lift (subPoly R) fun H₁ H₂ h => by
    classical
    obtain ⟨e⟩ := isoSetoid_r_iff.mp h
    unfold subPoly
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨iso⟩ => ⟨iso.trans e⟩, fun ⟨iso⟩ => ⟨iso.trans e.symm⟩⟩

@[simp] theorem subPolyUnlabeled_mk (R : Type*) [CommRing R] {k : ℕ}
    (H : SimpleGraph (Fin k)) :
    subPolyUnlabeled R (Quotient.mk (isoSetoid k) H) = subPoly R H := by
  rfl

/-- The induced subgraph polynomial `p^ind_H(x)` (Eq. `eq:qphi-indsub-poly`, Section 3.1). -/
noncomputable def indSubPoly (R : Type*) [CommRing R] {k : ℕ} (H : SimpleGraph (Fin k)) :
    MvPolynomial (EdgeIdx k) R := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Finset (EdgeIdx k))).filter
      (fun S => Nonempty (graphOfEdgeSet S ≃g H)), indicatorPoly (boolIndicator S)

/-- Induced subgraph polynomial lifted to `UnlabeledGraph k`. -/
noncomputable def indSubPolyUnlabeled (R : Type*) [CommRing R] {k : ℕ} :
    UnlabeledGraph k → MvPolynomial (EdgeIdx k) R :=
  Quotient.lift (indSubPoly R) fun H₁ H₂ h => by
    classical
    obtain ⟨e⟩ := isoSetoid_r_iff.mp h
    unfold indSubPoly
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨iso⟩ => ⟨iso.trans e⟩, fun ⟨iso⟩ => ⟨iso.trans e.symm⟩⟩

@[simp] theorem indSubPolyUnlabeled_mk (R : Type*) [CommRing R] {k : ℕ}
    (H : SimpleGraph (Fin k)) :
    indSubPolyUnlabeled R (Quotient.mk (isoSetoid k) H) = indSubPoly R H := by
  rfl

/-- **Equation (`eq:qphi-indsub-poly`)**: Collecting isomorphic graphs in the multilinear
extension expresses `q_Φ` in the induced subgraph polynomial basis. -/
theorem graphPoly_eq_sum_indSubPoly [CommRing R] (Φ : GraphInvariant R) (k : ℕ) :
    graphPoly Φ k =
      ∑ H : UnlabeledGraph k,
        MvPolynomial.C (Φ.onUnlabeled k H) * indSubPolyUnlabeled R H := by
  classical
  unfold graphPoly multilinearExtension
  have hequiv : ∑ a : EdgeIdx k → Bool,
        MvPolynomial.C (graphBoolFun Φ k a) * (indicatorPoly a : MvPolynomial (EdgeIdx k) R) =
      ∑ S : Finset (EdgeIdx k),
        MvPolynomial.C (Φ.toFun k (graphOfEdgeSet S)) * indicatorPoly (boolIndicator S) := by
    refine Fintype.sum_equiv
      { toFun := fun a => Finset.univ.filter fun e => a e = true
        invFun := boolIndicator
        left_inv := fun a => by funext e; simp [boolIndicator_apply]
        right_inv := fun S => by ext e; simp [boolIndicator_apply] } _ _ fun a => ?_
    have ha : boolIndicator (Finset.univ.filter fun e => a e = true) = a := by
      funext e; simp [boolIndicator_apply]
    dsimp only [Equiv.coe_fn_mk]
    rw [ha]
    rfl
  rw [hequiv]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (EdgeIdx k) => Quotient.mk (isoSetoid k) (graphOfEdgeSet S))
    (t := (Finset.univ : Finset (UnlabeledGraph k))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun H _ => ?_
  induction H using Quotient.inductionOn with
  | _ H₀ =>
    rw [Φ.onUnlabeled_mk, indSubPolyUnlabeled_mk]
    unfold indSubPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun S hS => ?_
    · ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact isoSetoid_r_iff
    · have hiso : Nonempty (graphOfEdgeSet S ≃g H₀) := (Finset.mem_filter.mp hS).2
      rw [Φ.map_iso hiso]

/-- **Corollary 3.5 (`cor:polynomial-via-sub-poly`)**:
`q_Φ(x) = ∑_{H unlabeled on k vertices} Φ↓(H) · p_H(x)`. -/
theorem graphPoly_eq_sum_subPoly [CommRing R] (Φ : GraphInvariant R) (k : ℕ) :
    graphPoly Φ k =
      ∑ H : UnlabeledGraph k,
        MvPolynomial.C (Φ.altEnumInvariant.onUnlabeled k H) * subPolyUnlabeled R H := by
  classical
  rw [graphPoly_eq_sum_altEnum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (EdgeIdx k) => Quotient.mk (isoSetoid k) (graphOfEdgeSet S))
    (t := (Finset.univ : Finset (UnlabeledGraph k))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun H _ => ?_
  induction H using Quotient.inductionOn with
  | _ H₀ =>
    rw [Φ.altEnumInvariant.onUnlabeled_mk, subPolyUnlabeled_mk]
    unfold subPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun S hS => ?_
    · ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact isoSetoid_r_iff
    · have hiso : Nonempty (graphOfEdgeSet S ≃g H₀) := (Finset.mem_filter.mp hS).2
      have h0 : Φ.altEnumInvariant.toFun k H₀ = Φ.altEnum H₀ := by
        rw [← GraphInvariant.eval_fin, Φ.altEnumInvariant_eval]
      rw [h0, Φ.altEnum_congr hiso.some]

private def spanSubgraphOfEdgeSet {k : ℕ} (F : SimpleGraph (Fin k))
    (S : Finset (EdgeIdx k)) : F.Subgraph where
  verts := Set.univ
  Adj u v := F.Adj u v ∧ (graphOfEdgeSet S).Adj u v
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Evaluating `subPoly R H` at the edge-indicator of a `k`-vertex graph `F` counts subgraphs of
`F` isomorphic to `H`. -/
theorem eval_subPoly_eq_copyCount [CommRing R] {k : ℕ} (F H : SimpleGraph (Fin k))
    [DecidableRel F.Adj] :
    MvPolynomial.eval (fun e => bitVal R (bitsOfGraph F e)) (subPoly R H) =
      (F.copyCount H : R) := by
  classical
  unfold subPoly
  rw [map_sum]
  have hterm (S : Finset (EdgeIdx k)) :
      MvPolynomial.eval (fun e => bitVal R (bitsOfGraph F e)) (∏ e ∈ S, MvPolynomial.X e) =
        if graphOfEdgeSet S ≤ F then (1 : R) else 0 := by
    rw [map_prod]
    have hprod : (∏ e ∈ S, MvPolynomial.eval (fun e => bitVal R (bitsOfGraph F e))
        (MvPolynomial.X e : MvPolynomial (EdgeIdx k) R)) = monomial R S (bitsOfGraph F) := by
      simp [monomial]
    rw [hprod, monomial_apply]
    by_cases hle : graphOfEdgeSet S ≤ F
    · rw [ite_eq_left hle]
      refine ite_eq_left fun e heS => ?_
      simp only [bitsOfGraph, decide_eq_true_eq]
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he'
        exact hle ((graphOfEdgeSet_adj S).mpr
          ⟨huv, Finset.mem_map.mpr ⟨⟨s(u, v), he'⟩, heS, rfl⟩⟩)
    · rw [ite_eq_right hle]
      refine ite_eq_right fun hall => hle fun u v huv => ?_
      rcases (graphOfEdgeSet_adj S).mp huv with ⟨_, hmem⟩
      rcases Finset.mem_map.mp hmem with ⟨e, heS, heuv⟩
      have hbt := hall e heS
      simp only [bitsOfGraph, decide_eq_true_eq] at hbt
      dsimp only [Function.Embedding.coe_subtype] at heuv
      rw [heuv] at hbt
      exact hbt
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [copyCount_eq_card_filter]
  refine Finset.card_nbij'
    (spanSubgraphOfEdgeSet F)
    (fun F' => (Finset.univ : Finset (EdgeIdx k)).filter fun e => e.1 ∈ F'.edgeSet)
    ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS1, hle⟩
    rcases Finset.mem_filter.mp hS1 with ⟨_, ⟨iso⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨iso.symm.trans ?_⟩⟩
    exact
      { toFun := fun v => ⟨v, Set.mem_univ v⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro u v
          change (F.Adj u v ∧ (graphOfEdgeSet S).Adj u v) ↔ (graphOfEdgeSet S).Adj u v
          exact ⟨fun h => h.2, fun h => ⟨hle h, h⟩⟩ }
  · intro F' hF'
    rcases Finset.mem_filter.mp hF' with ⟨_, ⟨iso⟩⟩
    have huniv : F'.verts = Set.univ := by
      have hcard : Fintype.card F'.verts = Fintype.card (Fin k) :=
        (Fintype.card_congr iso.toEquiv).symm
      have hfin : F'.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hcard)
      ext v
      have : v ∈ F'.verts.toFinset := by rw [hfin]; exact Finset.mem_univ v
      simpa using this
    let S : Finset (EdgeIdx k) :=
      (Finset.univ : Finset (EdgeIdx k)).filter fun e => e.1 ∈ F'.edgeSet
    have hSadj (u v : Fin k) : (graphOfEdgeSet S).Adj u v ↔ F'.Adj u v := by
      simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, S, Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨_, e, _, he, heuv⟩
        rw [heuv] at he; exact he
      · intro huv
        exact ⟨(F'.adj_sub huv).ne, s(u, v),
          by simpa [Sym2.mk_isDiag_iff] using (F'.adj_sub huv).ne, huv, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_⟩⟩, ?_⟩
    · refine RelIso.trans ?_ iso.symm
      exact
        { toFun := fun v => ⟨v, huniv ▸ Set.mem_univ v⟩
          invFun := fun v => v.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {u v} => (hSadj u v).symm }
    · intro u v huv
      exact F'.adj_sub ((hSadj u v).mp huv)
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hle⟩
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.Subgraph.mem_edgeSet]
      change (F.Adj u v ∧ (graphOfEdgeSet S).Adj u v) ↔ ⟨s(u, v), he⟩ ∈ S
      have h1 : (graphOfEdgeSet S).Adj u v ↔ ⟨s(u, v), he⟩ ∈ S := by
        simp only [graphOfEdgeSet_adj, Finset.mem_map,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨_, a, ha, haS, hauv⟩
          have : (⟨a, ha⟩ : EdgeIdx k) = ⟨s(u, v), he⟩ := Subtype.ext hauv
          exact this ▸ haS
        · intro hmem; exact ⟨huv, s(u, v), he, hmem, rfl⟩
      rw [h1]
      exact ⟨fun h => h.2, fun h => ⟨hle (h1.mpr h), h⟩⟩
  · intro F' hF'
    rcases Finset.mem_filter.mp hF' with ⟨_, ⟨iso⟩⟩
    have huniv : F'.verts = Set.univ := by
      have hcard : Fintype.card F'.verts = Fintype.card (Fin k) :=
        (Fintype.card_congr iso.toEquiv).symm
      have hfin : F'.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hcard)
      ext v
      have : v ∈ F'.verts.toFinset := by rw [hfin]; exact Finset.mem_univ v
      simpa using this
    apply SimpleGraph.Subgraph.ext
    · exact huniv.symm
    · funext u v
      apply propext
      change (F.Adj u v ∧ (graphOfEdgeSet _).Adj u v) ↔ F'.Adj u v
      simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨_, _, e, _, he, heuv⟩
        rw [heuv] at he; exact he
      · intro huv
        exact ⟨F'.adj_sub huv, (F'.adj_sub huv).ne, s(u, v),
          by simpa [Sym2.mk_isDiag_iff] using (F'.adj_sub huv).ne, huv, rfl⟩

/-- Every `k`-vertex graph invariant satisfies `Φ(F) = ∑_{H} Φ↓(H) · #Sub(H → F)` on `k`-vertex
graphs `F`. -/
theorem eval_eq_sum_altEnum_mul_copyCount [CommRing R] (Φ : GraphInvariant R) {k : ℕ}
    (F : SimpleGraph (Fin k)) :
    Φ.toFun k F =
      ∑ H : UnlabeledGraph k,
        Φ.altEnumInvariant.onUnlabeled k H * (unlabeledCopyCount F H : R) := by
  classical
  have h1 : MvPolynomial.eval (fun e => bitVal R (bitsOfGraph F e)) (graphPoly Φ k) =
      Φ.toFun k F := by
    unfold graphPoly
    rw [eval_multilinearExtension]
    simp [graphBoolFun, graphOfBits_bitsOfGraph]
  rw [← h1, graphPoly_eq_sum_subPoly, map_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  induction H using Quotient.inductionOn with
  | _ H₀ =>
    rw [map_mul, MvPolynomial.eval_C, Φ.altEnumInvariant.onUnlabeled_mk, subPolyUnlabeled_mk,
      unlabeledCopyCount_mk, eval_subPoly_eq_copyCount]

private def induceSubgraphOf {V : Type*} (G : SimpleGraph V) (X : Finset V) (F : G.Subgraph) :
    (G.induce (X : Set V)).Subgraph where
  verts := Set.univ
  Adj u v := F.Adj u.1 v.1
  adj_sub h := F.adj_sub h
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

private def liftSubgraphFrom {V : Type*} (G : SimpleGraph V) (X : Finset V)
    (F' : (G.induce (X : Set V)).Subgraph) : G.Subgraph where
  verts := (X : Set V)
  Adj u v := ∃ hu : u ∈ X, ∃ hv : v ∈ X, F'.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by rintro u v ⟨_, _, h⟩; exact F'.adj_sub h
  edge_vert := by rintro u v ⟨hu, _, _⟩; exact hu
  symm := ⟨by rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩

/-- Counting copies of a `k`-vertex graph `H` in `G` decomposes over all `k`-element vertex subsets
`X ⊆ V(G)`. -/
theorem copyCount_eq_sum_powersetCard {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (H : SimpleGraph (Fin k)) :
    G.copyCount H =
      ∑ X ∈ (Finset.univ : Finset V).powersetCard k, (G.induce (X : Set V)).copyCount H := by
  classical
  simp_rw [copyCount_eq_card_filter]
  have hcard_vert (F : G.Subgraph) (hF : Nonempty (H ≃g F.coe)) :
      F.verts.toFinset.card = k := by
    obtain ⟨iso⟩ := hF
    have := Fintype.card_congr iso.toEquiv
    simpa using this.symm
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun F : G.Subgraph => F.verts.toFinset)
      (t := (Finset.univ : Finset V).powersetCard k)
      (fun F hF => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hcard_vert F (Finset.mem_filter.mp hF).2⟩)]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [← Finset.card_eq_sum_ones]
  refine Finset.card_nbij' (induceSubgraphOf G X) (liftSubgraphFrom G X) ?_ ?_ ?_ ?_
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hF1, hverts⟩
    rcases Finset.mem_filter.mp hF1 with ⟨_, ⟨iso⟩⟩
    have hFX : F.verts = (X : Set V) := by
      ext v
      have := congrArg (v ∈ ·) hverts
      simpa using this
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨iso.trans ?_⟩⟩
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨⟨v, hFX ▸ hv⟩, Set.mem_univ _⟩
        invFun := fun ⟨⟨v, hv⟩, _⟩ => ⟨v, hFX.symm ▸ hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
  · intro F' hF'
    rcases Finset.mem_filter.mp hF' with ⟨_, ⟨iso⟩⟩
    have hXcard : X.card = k := (Finset.mem_powersetCard.mp hX).2
    have hF'univ : F'.verts = Set.univ := by
      have hcard : Fintype.card F'.verts = k := by
        simpa using (Fintype.card_congr iso.toEquiv).symm
      have hcardX : Fintype.card (X : Set V) = k := by simpa using hXcard
      have hfin : F'.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hcardX, hXcard] using hcard)
      ext v
      have : v ∈ F'.verts.toFinset := by rw [hfin]; exact Finset.mem_univ v
      simpa using this
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨iso.trans ?_⟩⟩, ?_⟩
    · exact
        { toFun := fun ⟨⟨v, hv⟩, _⟩ => ⟨v, hv⟩
          invFun := fun ⟨v, hv⟩ => ⟨⟨v, hv⟩, hF'univ ▸ Set.mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            rintro ⟨⟨u, hu⟩, _⟩ ⟨⟨v, hv⟩, _⟩
            change (∃ hu' : u ∈ X, ∃ hv' : v ∈ X, F'.Adj ⟨u, hu'⟩ ⟨v, hv'⟩) ↔
              F'.Adj ⟨u, hu⟩ ⟨v, hv⟩
            exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hv, h⟩⟩ }
    · ext v; simp [liftSubgraphFrom]
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨_, hverts⟩
    have hFX : F.verts = (X : Set V) := by
      ext v
      have := congrArg (v ∈ ·) hverts
      simpa using this
    apply SimpleGraph.Subgraph.ext
    · exact hFX.symm
    · funext u v
      apply propext
      change (∃ hu : u ∈ X, ∃ hv : v ∈ X, F.Adj u v) ↔ F.Adj u v
      exact ⟨fun ⟨_, _, h⟩ => h, fun huv =>
        ⟨Finset.mem_coe.mp (hFX ▸ F.edge_vert huv),
         Finset.mem_coe.mp (hFX ▸ F.edge_vert huv.symm), huv⟩⟩
  · intro F' hF'
    rcases Finset.mem_filter.mp hF' with ⟨_, ⟨iso⟩⟩
    have hXcard : X.card = k := (Finset.mem_powersetCard.mp hX).2
    have hF'univ : F'.verts = Set.univ := by
      have hcard : Fintype.card F'.verts = k := by
        simpa using (Fintype.card_congr iso.toEquiv).symm
      have hcardX : Fintype.card (X : Set V) = k := by simpa using hXcard
      have hfin : F'.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hcardX, hXcard] using hcard)
      ext v
      have : v ∈ F'.verts.toFinset := by rw [hfin]; exact Finset.mem_univ v
      simpa using this
    apply SimpleGraph.Subgraph.ext
    · exact hF'univ.symm
    · funext u v
      apply propext
      change (∃ hu : u.1 ∈ X, ∃ hv : v.1 ∈ X, F'.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ↔ F'.Adj u v
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩

/-- **Corollary 3.6 (`cor:phi=sub`)**: For every `k`-vertex graph invariant `Φ` and every finite
simple graph `G`,
`#IndSub(Φ → G) = ∑_{H unlabeled on k vertices} Φ↓(H) · #Sub(H → G)`. -/
theorem indSubCount_eq_sum_altEnum_mul_copyCount [CommRing R] {V : Type*} [Fintype V]
    {Φ : GraphInvariant R} {k : ℕ} (hΦ : Φ.IsKVertex k) (G : SimpleGraph V) :
    Φ.indSubCount G =
      ∑ H : UnlabeledGraph k,
        Φ.altEnumInvariant.onUnlabeled k H * (unlabeledCopyCount G H : R) := by
  classical
  rw [Φ.indSubCount_eq_sum_powersetCard hΦ G]
  have hX_eval (X : Finset V) (hX : X ∈ (Finset.univ : Finset V).powersetCard k) :
      Φ.eval (G.induce (X : Set V)) =
        ∑ H : UnlabeledGraph k,
          Φ.altEnumInvariant.onUnlabeled k H *
            (unlabeledCopyCount (G.induce (X : Set V)) H : R) := by
    have hcard : Fintype.card (X : Set V) = k := by
      simpa using (Finset.mem_powersetCard.mp hX).2
    let e : (X : Set V) ≃ Fin k := Fintype.equivFinOfCardEq hcard
    let F : SimpleGraph (Fin k) := (G.induce (X : Set V)).map e.toEmbedding
    have hiso : G.induce (X : Set V) ≃g F := SimpleGraph.Iso.map e _
    rw [Φ.eval_congr hiso, Φ.eval_fin, eval_eq_sum_altEnum_mul_copyCount Φ F]
    refine Finset.sum_congr rfl fun H _ => ?_
    induction H using Quotient.inductionOn with
    | _ H₀ =>
      congr 1
      rw [unlabeledCopyCount_mk, unlabeledCopyCount_mk]
      exact congrArg Nat.cast (copyCount_congr_left hiso H₀).symm
  rw [Finset.sum_congr rfl hX_eval, Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  induction H using Quotient.inductionOn with
  | _ H₀ =>
    simp_rw [unlabeledCopyCount_mk]
    rw [← Nat.cast_sum, copyCount_eq_sum_powersetCard G H₀]

end GraphPolynomials

/-! ### Weighted Inclusion–Exclusion and Colorful Subgraph Isolation (Appendix A.2) -/

section SubgraphIsolation

variable {α ι R : Type*}

/-- **Lemma A.2 (`lem:incl-excl`, Weighted Inclusion–Exclusion)**:
For a finite set `Ω` with weights `w : Ω → R` and bad subsets `(B_i)_{i ∈ ι}`,
`w(Ω \ ⋃_i B_i) = ∑_{X ⊆ ι} (-1)^|X| · w(⋂_{i ∈ X} B_i)`. -/
theorem weighted_incl_excl [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (Ω : Finset α) (w : α → R) (B : ι → Finset α) :
    ∑ x ∈ Ω.filter (fun x => ∀ i : ι, x ∉ B i), w x =
      ∑ X : Finset ι, (-1 : R) ^ X.card *
        ∑ x ∈ Ω.filter (fun x => ∀ i ∈ X, x ∈ B i), w x := by
  have h1 : ∑ X : Finset ι, (-1 : R) ^ X.card *
        ∑ x ∈ Ω.filter (fun x => ∀ i ∈ X, x ∈ B i), w x =
      ∑ x ∈ Ω, (∑ X ∈ (Finset.univ.filter fun i => x ∈ B i).powerset,
        (-1 : R) ^ X.card) * w x := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext X
    simp [Finset.subset_iff]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcancel : (∑ X ∈ (Finset.univ.filter fun i => x ∈ B i).powerset, (-1 : R) ^ X.card) =
      if (Finset.univ.filter fun i => x ∈ B i) = ∅ then 1 else 0 := by
    simpa only [map_sum, map_pow, map_neg, map_one, apply_ite, map_zero] using
      congrArg (Int.castRingHom R)
        (Finset.sum_powerset_neg_one_pow_card (x := Finset.univ.filter fun i => x ∈ B i))
  rw [hcancel]
  have hiff : (Finset.univ.filter fun i => x ∈ B i) = ∅ ↔ ∀ i : ι, x ∉ B i := by
    simp [Finset.eq_empty_iff_forall_notMem]
  by_cases hA : ∀ i : ι, x ∉ B i
  · rw [ite_eq_left hA, ite_eq_left (hiff.mpr hA), one_mul]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA (hiff.mp h)), zero_mul]

private def deleteSubgraphOf {C V : Type*} (G : ColoredGraph C V) (X : Set C) (Y : Set (Sym2 C))
    (F : G.graph.Subgraph) : (G.deleteColors X Y).graph.Subgraph where
  verts := {v | v.1 ∈ F.verts}
  Adj u v := F.Adj u.1 v.1 ∧ s(G.color u.1, G.color v.1) ∉ Y
  adj_sub h := (G.deleteColors_adj X Y _ _).mpr ⟨F.adj_sub h.1, h.2⟩
  edge_vert h := F.edge_vert h.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩

private def liftDeletedSubgraph {C V : Type*} (G : ColoredGraph C V) (X : Set C) (Y : Set (Sym2 C))
    (F' : (G.deleteColors X Y).graph.Subgraph) : G.graph.Subgraph where
  verts := {v | ∃ hv : G.color v ∉ X, ⟨v, hv⟩ ∈ F'.verts}
  Adj u v := ∃ hu : G.color u ∉ X, ∃ hv : G.color v ∉ X, F'.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by
    rintro u v ⟨hu, hv, h⟩
    exact ((G.deleteColors_adj X Y _ _).mp (F'.adj_sub h)).1
  edge_vert := by rintro u v ⟨hu, _, h⟩; exact ⟨hu, F'.edge_vert h⟩
  symm := ⟨by rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩

/-- **Lemma A.3 (`lem:sub-monotonicity`)**: For any linear combination
`f(⋆) = ∑_{H unlabeled on k vertices} α_H · #Sub(H → ⋆)` over a commutative ring `R`, any
`k`-vertex graph `H : SimpleGraph (Fin k)`, and any `H`-colored finite graph `G`,
`α_H · #Sub(H^{can} → G) = ∑_{X ⊆ V(H), Y ⊆ E(H)} (-1)^{|X|+|Y|} · f(G_{\setminus X, Y}°)`. -/
theorem sub_monotonicity [CommRing R] {V : Type*} [Fintype V] {k : ℕ}
    (α : UnlabeledGraph k → R) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (G : ColoredGraph (Fin k) V) (hG : G.IsHColored H) :
    α (Quotient.mk (isoSetoid k) H) * (ColoredGraph.colSubCount (ColoredGraph.canonColor H) G : R) =
      ∑ X : Finset (Fin k), ∑ Y ∈ H.edgeFinset.powerset,
        (-1 : R) ^ (X.card + Y.card) *
          ∑ F : UnlabeledGraph k,
            α F * (unlabeledCopyCount
              (G.deleteColors (X : Set (Fin k)) (Y : Set (Sym2 (Fin k)))).graph F : R) := by
  classical
  -- Domain `Ω`: all `k`-vertex subgraphs of `G°`.
  let Ω : Finset G.graph.Subgraph :=
    Finset.univ.filter fun F => F.verts.toFinset.card = k
  -- Weight `w F = α [F.coe]` for `F ∈ Ω` (else `0`).
  let w (F : G.graph.Subgraph) : R :=
    if h : F.verts.toFinset.card = k then
      let e : F.verts ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using h)
      α (Quotient.mk (isoSetoid k) (F.coe.map e.toEmbedding))
    else 0
  have hw_eq (F : G.graph.Subgraph) (H₀ : SimpleGraph (Fin k)) (iso : H₀ ≃g F.coe) :
      w F = α (Quotient.mk (isoSetoid k) H₀) := by
    have hcard : F.verts.toFinset.card = k := by
      have := Fintype.card_congr iso.toEquiv
      simpa using this.symm
    simp only [w, hcard, ↓reduceDIte]
    congr 1
    apply isoSetoid_mk_eq_iff.mpr
    let e : F.verts ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hcard)
    exact ⟨((SimpleGraph.Iso.map e F.coe).symm.trans iso.symm)⟩
  -- Index bad events by `Fin k ⊕ {e // e ∈ H.edgeFinset}`.
  let BadIdx := Fin k ⊕ {e : Sym2 (Fin k) // e ∈ H.edgeFinset}
  let B (i : BadIdx) : Finset G.graph.Subgraph :=
    match i with
    | Sum.inl c => Ω.filter fun F => ∀ v ∈ F.verts, G.color v ≠ c
    | Sum.inr e => Ω.filter fun F => ∀ u v, F.Adj u v → s(G.color u, G.color v) ≠ e.1
  -- Step 1: Identify `Ω \ ⋃ B_i` with colorful `H`-copies in `G`.
  have hgood : ∑ F ∈ Ω.filter (fun F => ∀ i : BadIdx, F ∉ B i), w F =
      α (Quotient.mk (isoSetoid k) H) *
        (ColoredGraph.colSubCount (ColoredGraph.canonColor H) G : R) := by
    have hfilt : ∀ F : G.graph.Subgraph,
        (F ∈ Ω.filter fun F => ∀ i : BadIdx, F ∉ B i) ↔
          Nonempty (ColoredGraph.ColorIso (G.subgraphColored F) (ColoredGraph.canonColor H)) := by
      intro F
      simp only [Finset.mem_filter, Ω, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcard, hnobad⟩
        have hsurj : Function.Surjective (fun v : F.verts => G.color v.1) := by
          intro c
          have hnc := hnobad (Sum.inl c)
          simp only [B, Finset.mem_filter, Ω, Finset.mem_univ, true_and, hcard, not_forall,
            not_not] at hnc
          rcases hnc with ⟨v, hv, hvc⟩
          exact ⟨⟨v, hv⟩, hvc⟩
        have hbij : Function.Bijective (fun v : F.verts => G.color v.1) := by
          have hcard' : Fintype.card F.verts = Fintype.card (Fin k) := by simpa using hcard
          exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard'⟩
        let e : F.verts ≃ Fin k := Equiv.ofBijective _ hbij
        refine ⟨{
          toIso :=
            { toEquiv := e
              map_rel_iff' := by
                intro u v
                rw [ColoredGraph.canonColor_graph, ColoredGraph.subgraphColored_graph]
                change H.Adj (G.color u.1) (G.color v.1) ↔ F.Adj u.1 v.1
                constructor
                · intro hadj
                  have he : s(G.color u.1, G.color v.1) ∈ H.edgeFinset :=
                    SimpleGraph.mem_edgeFinset.mpr hadj
                  have hne := hnobad (Sum.inr ⟨s(G.color u.1, G.color v.1), he⟩)
                  simp only [B, Finset.mem_filter, Ω, Finset.mem_univ, true_and, hcard, not_forall,
                    not_not] at hne
                  rcases hne with ⟨a, b, hab, hpair⟩
                  have ha : a ∈ F.verts := F.edge_vert hab
                  have hb : b ∈ F.verts := F.edge_vert hab.symm
                  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have hu : (⟨a, ha⟩ : F.verts) = u := e.injective h1
                    have hv : (⟨b, hb⟩ : F.verts) = v := e.injective h2
                    rw [← congrArg Subtype.val hu, ← congrArg Subtype.val hv]
                    exact hab
                  · have hu : (⟨a, ha⟩ : F.verts) = v := e.injective h1
                    have hv : (⟨b, hb⟩ : F.verts) = u := e.injective h2
                    rw [← congrArg Subtype.val hu, ← congrArg Subtype.val hv]
                    exact hab.symm
                · intro huv
                  exact hG.adj (F.adj_sub huv) }
          map_color := fun v => by
            rw [ColoredGraph.canonColor_color, ColoredGraph.subgraphColored_color]
            rfl }⟩
      · rintro ⟨iso⟩
        have hcard : F.verts.toFinset.card = k := by
          have := Fintype.card_congr iso.toIso.toEquiv
          simpa using this
        refine ⟨hcard, fun i => ?_⟩
        cases i with
        | inl c =>
          simp only [B, Finset.mem_filter, Ω, Finset.mem_univ, true_and, hcard, not_forall,
            not_not]
          refine ⟨(iso.toIso.symm c).1, (iso.toIso.symm c).2, ?_⟩
          have hm := iso.map_color (iso.toIso.symm c)
          rw [ColoredGraph.canonColor_color, ColoredGraph.subgraphColored_color,
            iso.toIso.apply_symm_apply] at hm
          exact hm.symm
        | inr e =>
          simp only [B, Finset.mem_filter, Ω, Finset.mem_univ, true_and, hcard, not_forall,
            not_not]
          rcases e with ⟨e', he'⟩
          induction e' using Sym2.ind with
          | _ c₁ c₂ =>
            have hH : (ColoredGraph.canonColor H).graph.Adj c₁ c₂ := by
              rw [ColoredGraph.canonColor_graph]
              exact SimpleGraph.mem_edgeFinset.mp he'
            have hadj : F.Adj (iso.toIso.symm c₁).1 (iso.toIso.symm c₂).1 :=
              (ColoredGraph.subgraphColored_adj G F _ _).mp (iso.toIso.symm.map_rel_iff.mpr hH)
            refine ⟨(iso.toIso.symm c₁).1, (iso.toIso.symm c₂).1, hadj, ?_⟩
            have h1 : G.color (iso.toIso.symm c₁).1 = c₁ := by
              have hm := iso.map_color (iso.toIso.symm c₁)
              rw [ColoredGraph.canonColor_color, ColoredGraph.subgraphColored_color,
                iso.toIso.apply_symm_apply] at hm
              exact hm.symm
            have h2 : G.color (iso.toIso.symm c₂).1 = c₂ := by
              have hm := iso.map_color (iso.toIso.symm c₂)
              rw [ColoredGraph.canonColor_color, ColoredGraph.subgraphColored_color,
                iso.toIso.apply_symm_apply] at hm
              exact hm.symm
            rw [h1, h2]
    have hconst : ∀ F ∈ Ω.filter (fun F => ∀ i : BadIdx, F ∉ B i),
        w F = α (Quotient.mk (isoSetoid k) H) := by
      intro F hF
      obtain ⟨iso⟩ := (hfilt F).mp hF
      have hiso : H ≃g F.coe := by
        have h1 := iso.toIso.symm
        rw [ColoredGraph.canonColor_graph, ColoredGraph.subgraphColored_graph] at h1
        exact h1
      exact hw_eq F H hiso
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [ColoredGraph.colSubCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext F
    simp [hfilt F]
  -- Step 2: Apply weighted inclusion–exclusion and split `Z : Finset BadIdx` into `(X, Y)`.
  rw [← hgood, weighted_incl_excl Ω w B]
  let splitEquiv : Finset BadIdx ≃
      Finset (Fin k) × Finset {e : Sym2 (Fin k) // e ∈ H.edgeFinset} :=
    { toFun := fun Z =>
        (Finset.univ.filter fun c => Sum.inl c ∈ Z,
         Finset.univ.filter fun e => Sum.inr e ∈ Z)
      invFun := fun ⟨X, Y⟩ =>
        X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y.map ⟨Sum.inr, Sum.inr_injective⟩
      left_inv := fun Z => by
        ext i
        cases i with
        | inl c => simp
        | inr e => simp
      right_inv := fun ⟨X, Y⟩ => by
        apply Prod.ext <;> (ext x; simp) }
  have hsum_split : ∑ Z : Finset BadIdx, (-1 : R) ^ Z.card *
        ∑ F ∈ Ω.filter (fun F => ∀ i ∈ Z, F ∈ B i), w F =
      ∑ X : Finset (Fin k), ∑ Y ∈ H.edgeFinset.powerset,
        (-1 : R) ^ (X.card + Y.card) *
          ∑ F ∈ Ω.filter (fun F =>
            (∀ c ∈ X, ∀ v ∈ F.verts, G.color v ≠ c) ∧
            (∀ e ∈ Y, ∀ u v, F.Adj u v → s(G.color u, G.color v) ≠ e)), w F := by
    rw [Fintype.sum_equiv splitEquiv _
      (fun p => (-1 : R) ^ (p.1.card + p.2.card) *
        ∑ F ∈ Ω.filter (fun F =>
          (∀ c ∈ p.1, ∀ v ∈ F.verts, G.color v ≠ c) ∧
          (∀ e ∈ p.2.map (Function.Embedding.subtype _),
            ∀ u v, F.Adj u v → s(G.color u, G.color v) ≠ e)), w F)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun X _ => ?_
      refine Finset.sum_nbij'
        (fun Y => Y.map (Function.Embedding.subtype _))
        (fun Y => Y.subtype (· ∈ H.edgeFinset)) ?_ ?_ ?_ ?_ ?_
      · intro Y _
        rw [Finset.mem_powerset]
        intro e he
        rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩
        exact a.2
      · intro _ _; exact Finset.mem_univ _
      · intro Y _; ext e; simp
      · intro Y hY
        ext e
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun h => h.2, fun he => ⟨Finset.mem_powerset.mp hY he, he⟩⟩
      · intro Y _
        rw [Finset.card_map]
    · intro Z
      have hcardZ : Z.card = (splitEquiv Z).1.card + (splitEquiv Z).2.card := by
        have hdisj : Disjoint
            ((splitEquiv Z).1.map ⟨Sum.inl, Sum.inl_injective⟩)
            ((splitEquiv Z).2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        have hZeq : Z = (splitEquiv Z).1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (splitEquiv Z).2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext i
          cases i with
          | inl c => simp [splitEquiv]
          | inr e => simp [splitEquiv]
        conv_lhs => rw [hZeq]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      rw [hcardZ]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext F
      simp only [Finset.mem_filter, Ω, Finset.mem_univ, true_and, splitEquiv]
      constructor
      · rintro ⟨hcard, hZ⟩
        refine ⟨hcard, ?_, ?_⟩
        · intro c hc
          have hB := hZ (Sum.inl c) (Finset.mem_filter.mp hc).2
          exact (Finset.mem_filter.mp hB).2
        · intro e he
          rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
          have hB := hZ (Sum.inr a) (Finset.mem_filter.mp ha).2
          exact (Finset.mem_filter.mp hB).2
      · rintro ⟨hcard, hX, hY⟩
        refine ⟨hcard, fun i hi => ?_⟩
        cases i with
        | inl c =>
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
             hX c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
        | inr e =>
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
             hY e.1 (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)⟩
  rw [hsum_split]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  congr 1
  -- Step 3: For each `(X, Y)`, match subgraphs avoiding `X, Y` with `k`-vertex subgraphs of
  -- `G' = (G.deleteColors X Y).graph`.
  let G' := (G.deleteColors (X : Set (Fin k)) (Y : Set (Sym2 (Fin k)))).graph
  let Ω' : Finset G'.Subgraph :=
    Finset.univ.filter fun F => F.verts.toFinset.card = k
  let w' (F : G'.Subgraph) : R :=
    if h : F.verts.toFinset.card = k then
      let e : F.verts ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using h)
      α (Quotient.mk (isoSetoid k) (F.coe.map e.toEmbedding))
    else 0
  have hmatch : ∑ F ∈ Ω.filter (fun F =>
        (∀ c ∈ X, ∀ v ∈ F.verts, G.color v ≠ c) ∧
        (∀ e ∈ Y, ∀ u v, F.Adj u v → s(G.color u, G.color v) ≠ e)), w F =
      ∑ F ∈ Ω', w' F := by
    refine Finset.sum_nbij'
      (deleteSubgraphOf G (X : Set (Fin k)) (Y : Set (Sym2 (Fin k))))
      (liftDeletedSubgraph G (X : Set (Fin k)) (Y : Set (Sym2 (Fin k))))
      ?_ ?_ ?_ ?_ ?_
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hΩ, hX, _⟩
      have hcard : F.verts.toFinset.card = k := (Finset.mem_filter.mp hΩ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard' :
          (deleteSubgraphOf G (X : Set (Fin k))
            (Y : Set (Sym2 (Fin k))) F).verts.toFinset.card =
          F.verts.toFinset.card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [Set.mem_toFinset] at hv ⊢
          exact hv
        · intro v₁ _ v₂ _ hEq
          exact Subtype.ext hEq
        · intro v hv
          simp only [Set.mem_toFinset] at hv
          have hvX : G.color v ∉ (X : Set (Fin k)) := fun hc => hX (G.color v) hc v hv rfl
          exact ⟨⟨v, hvX⟩, by simpa [deleteSubgraphOf] using hv, rfl⟩
      omega
    · intro F' hF'
      have hcard : F'.verts.toFinset.card = k := (Finset.mem_filter.mp hF').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
      · have hcard' : F'.verts.toFinset.card =
            (liftDeletedSubgraph G (X : Set (Fin k))
              (Y : Set (Sym2 (Fin k))) F').verts.toFinset.card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            rw [Set.mem_toFinset] at hv ⊢
            exact ⟨v.2, hv⟩
          · intro v₁ _ v₂ _ hEq
            exact Subtype.ext hEq
          · intro v hv
            rw [Set.mem_toFinset] at hv
            rcases hv with ⟨hvX, hvF'⟩
            exact ⟨⟨v, hvX⟩, by simpa using hvF', rfl⟩
        omega
      · rintro c hc v ⟨hvX, _⟩ hcv
        exact hvX (hcv.symm ▸ hc)
      · rintro e he u v ⟨hu, hv, huv⟩ hpair
        have hnotY := ((G.deleteColors_adj (X : Set (Fin k)) (Y : Set (Sym2 (Fin k))) _ _).mp
          (F'.adj_sub huv)).2
        exact hnotY (hpair.symm ▸ he)
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨_, hX, hY⟩
      apply SimpleGraph.Subgraph.ext
      · ext v
        change (∃ hv : G.color v ∉ (X : Set (Fin k)), v ∈ F.verts) ↔ v ∈ F.verts
        exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨fun hc => hX (G.color v) hc v hv rfl, hv⟩⟩
      · funext u v
        apply propext
        change (∃ _ : G.color u ∉ (X : Set (Fin k)), ∃ _ : G.color v ∉ (X : Set (Fin k)),
          F.Adj u v ∧ s(G.color u, G.color v) ∉ (Y : Set (Sym2 (Fin k)))) ↔ F.Adj u v
        constructor
        · rintro ⟨_, _, h, _⟩; exact h
        · intro huv
          have hu : G.color u ∉ (X : Set (Fin k)) :=
            fun hc => hX (G.color u) hc u (F.edge_vert huv) rfl
          have hv : G.color v ∉ (X : Set (Fin k)) :=
            fun hc => hX (G.color v) hc v (F.edge_vert huv.symm) rfl
          have hnotY : s(G.color u, G.color v) ∉ (Y : Set (Sym2 (Fin k))) :=
            fun he => hY _ he u v huv rfl
          exact ⟨hu, hv, huv, hnotY⟩
    · intro F' _
      apply SimpleGraph.Subgraph.ext
      · ext v
        change (∃ hv : G.color v.1 ∉ (X : Set (Fin k)), ⟨v.1, hv⟩ ∈ F'.verts) ↔ v ∈ F'.verts
        exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨v.2, hv⟩⟩
      · funext u v
        apply propext
        change ((∃ hu : G.color u.1 ∉ (X : Set (Fin k)),
            ∃ hv : G.color v.1 ∉ (X : Set (Fin k)), F'.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∧
          s(G.color u.1, G.color v.1) ∉ (Y : Set (Sym2 (Fin k)))) ↔ F'.Adj u v
        constructor
        · rintro ⟨⟨_, _, h⟩, _⟩; exact h
        · intro huv
          exact ⟨⟨u.2, v.2, huv⟩,
            ((G.deleteColors_adj (X : Set (Fin k)) (Y : Set (Sym2 (Fin k))) _ _).mp
              (F'.adj_sub huv)).2⟩
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hΩ, hX, hY⟩
      have hcard : F.verts.toFinset.card = k := (Finset.mem_filter.mp hΩ).2
      let F' := deleteSubgraphOf G (X : Set (Fin k)) (Y : Set (Sym2 (Fin k))) F
      have hiso : F.coe ≃g F'.coe :=
        { toFun := fun ⟨v, hv⟩ => ⟨⟨v, fun hc => hX (G.color v) hc v hv rfl⟩, hv⟩
          invFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            rintro ⟨u, hu⟩ ⟨v, hv⟩
            change (F.Adj u v ∧ s(G.color u, G.color v) ∉ (Y : Set (Sym2 (Fin k)))) ↔ F.Adj u v
            exact ⟨fun h => h.1, fun huv => ⟨huv, fun he => hY _ he u v huv rfl⟩⟩ }
      have hcard' : F'.verts.toFinset.card = k := by
        have h1 : Fintype.card F.verts = Fintype.card F'.verts := Fintype.card_congr hiso.toEquiv
        have h2 : F.verts.toFinset.card = F'.verts.toFinset.card := by simpa using h1
        omega
      change w F = w' F'
      simp only [w, w', hcard, hcard', ↓reduceDIte]
      congr 1
      apply isoSetoid_mk_eq_iff.mpr
      exact ⟨(SimpleGraph.Iso.map _ F.coe).symm.trans (hiso.trans (SimpleGraph.Iso.map _ F'.coe))⟩
  rw [hmatch]
  -- Group `Ω'` by isomorphism class in `UnlabeledGraph k`.
  have hgroup : ∑ F ∈ Ω', w' F =
      ∑ U : UnlabeledGraph k, α U * (unlabeledCopyCount G' U : R) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun F : G'.Subgraph =>
        if h : F.verts.toFinset.card = k then
          Quotient.mk (isoSetoid k)
            (F.coe.map (Fintype.equivFinOfCardEq (by simpa using h)).toEmbedding)
        else Quotient.mk (isoSetoid k) ⊥)
      (t := (Finset.univ : Finset (UnlabeledGraph k))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun U _ => ?_
    induction U using Quotient.inductionOn with
    | _ H₀ =>
      have hfilt : Ω'.filter (fun F =>
          (if h : F.verts.toFinset.card = k then
            Quotient.mk (isoSetoid k)
              (F.coe.map (Fintype.equivFinOfCardEq (by simpa using h)).toEmbedding)
          else Quotient.mk (isoSetoid k) ⊥) = Quotient.mk (isoSetoid k) H₀) =
          Finset.univ.filter (fun F : G'.Subgraph => Nonempty (H₀ ≃g F.coe)) := by
        ext F
        simp only [Finset.mem_filter, Ω', Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hcard, hq⟩
          rw [dite_eq_left hcard] at hq
          obtain ⟨iso⟩ := isoSetoid_mk_eq_iff.mp hq
          exact ⟨iso.symm.trans (SimpleGraph.Iso.map _ F.coe).symm⟩
        · rintro ⟨iso⟩
          have hcard : F.verts.toFinset.card = k := by
            have := Fintype.card_congr iso.toEquiv
            simpa using this.symm
          refine ⟨hcard, ?_⟩
          rw [dite_eq_left hcard]
          apply isoSetoid_mk_eq_iff.mpr
          exact ⟨(SimpleGraph.Iso.map _ F.coe).symm.trans iso.symm⟩
      rw [hfilt]
      have hconst : ∀ F ∈ Finset.univ.filter (fun F : G'.Subgraph => Nonempty (H₀ ≃g F.coe)),
          w' F = α (Quotient.mk (isoSetoid k) H₀) := by
        intro F hF
        obtain ⟨iso⟩ := (Finset.mem_filter.mp hF).2
        have hcard : F.verts.toFinset.card = k := by
          have := Fintype.card_congr iso.toEquiv
          simpa using this.symm
        simp only [w', hcard, ↓reduceDIte]
        congr 1
        apply isoSetoid_mk_eq_iff.mpr
        exact ⟨(SimpleGraph.Iso.map _ F.coe).symm.trans iso.symm⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
        unlabeledCopyCount_mk, copyCount_eq_card_filter]
  exact hgroup

end SubgraphIsolation

end Papers.arxiv_2407_07051
