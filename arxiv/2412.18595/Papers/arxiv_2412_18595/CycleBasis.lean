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

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2412_18595.MultigraphCycleBasis

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Simple-Graph Cycle Bases, Basis Number, Fundamental Bases, and Girth Bounds

This module formalizes the simple-graph (`SimpleGraph V`) binary cycle-basis API, canonical
isomorphism with `multigraphCycleSpace (Graph.ofSimpleGraph G)`, spanning-tree fundamental cycle
bases, and girth lower bounds for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*,
Sections 1–2 and Section 4.4) under standard Lean axioms:

* **Simple-graph charge, `k`-bases, and basis number**: `edgeCharge`, `IsCycleBasis`, `IsKBasis`,
  `exists_isKBasis_subset`, `cycleSpaceOfSimpleGraphEquiv`, `basisNumber`,
  `basisNumber_eq_multigraphBasisNumber_ofSimpleGraph`, `basisNumber_congr`, and
  `basisNumber_eq_zero_iff_isAcyclic`.
* **Fundamental cycle bases & girth bounds**: `exists_fundamental_cycleBasis_of_spanning_isTree`
  (Lemma 2.1), `card_support_ge_of_le_egirth`, `girth_mul_cyclomaticNumber_le_of_isKBasis`, and the
  cubic girth-`7` bound (`egirth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three`,
  `four_le_basisNumber_of_isRegularOfDegree_three_of_eight_le_egirth`, Section 4.3 `ml1p.tex`
  L1964–1966).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Sections 1–2, 4.3).
-/

@[expose] public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

section SimpleGraphBasisNumber

/-! #### Simple-Graph Charge, `k`-Bases, Basis Number, and Equivalence with `Graph.ofSimpleGraph` -/

/-- **Simple-graph edge charge** `edgeCharge B e`: number of members of `B` containing `e`. -/
def edgeCharge {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (B : Finset G.cycleSpace) (e : G.edgeFinset) : ℕ :=
  (B.filter fun c ↦ c.1 e ≠ 0).card

theorem edgeCharge_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (B : Finset G.cycleSpace) (e : G.edgeFinset) :
    edgeCharge B e = (B.filter fun c ↦ c.1 e ≠ 0).card := rfl

theorem edgeCharge_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {B₁ B₂ : Finset G.cycleSpace} (h : B₁ ⊆ B₂) (e : G.edgeFinset) :
    edgeCharge B₁ e ≤ edgeCharge B₂ e :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A finite collection `B : Finset G.cycleSpace` is a **cycle basis** of `G`. -/
def IsCycleBasis {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (B : Finset G.cycleSpace) : Prop :=
  LinearIndependent (ZMod 2) ((↑) : B → G.cycleSpace) ∧
    Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤

theorem isCycleBasis_iff_minimal_span {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset G.cycleSpace) :
    IsCycleBasis G B ↔
      Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤ ∧
        ∀ B' : Finset G.cycleSpace, B' ⊂ B →
          Submodule.span (ZMod 2) (B' : Set G.cycleSpace) ≠ ⊤ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold IsCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 2

theorem isCycleBasis_iff_span_and_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset G.cycleSpace) :
    IsCycleBasis G B ↔
      Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤ ∧ B.card = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← G.finrank_cycleSpace]
  unfold IsCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 3

theorem isCycleBasis_iff_linearIndependent_and_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset G.cycleSpace) :
    IsCycleBasis G B ↔
      LinearIndependent (ZMod 2) ((↑) : B → G.cycleSpace) ∧ B.card = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← G.finrank_cycleSpace]
  unfold IsCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 4

theorem IsCycleBasis.card_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {B : Finset G.cycleSpace} (hB : IsCycleBasis G B) :
    B.card = G.cyclomaticNumber :=
  ((isCycleBasis_iff_span_and_card G B).mp hB).2

theorem IsCycleBasis.notMem_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {B : Finset G.cycleSpace} (hB : IsCycleBasis G B) :
    (0 : G.cycleSpace) ∉ B :=
  fun h0 ↦ hB.1.ne_zero ⟨0, h0⟩ rfl

/-- A finite collection `B : Finset G.cycleSpace` is a **`k`-basis** of `G`. -/
def IsKBasis {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ)
    (B : Finset G.cycleSpace) : Prop :=
  IsCycleBasis G B ∧ ∀ e : G.edgeFinset, edgeCharge B e ≤ k

theorem IsKBasis.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k₁ k₂ : ℕ} {B : Finset G.cycleSpace} (h : IsKBasis G k₁ B) (hle : k₁ ≤ k₂) :
    IsKBasis G k₂ B :=
  ⟨h.1, fun e ↦ (h.2 e).trans hle⟩

/-- **Generating-set extraction for simple graphs**: any finite generating set with max charge
`≤ k` contains a `k`-basis subset. -/
theorem exists_isKBasis_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset G.cycleSpace} {k : ℕ}
    (hspan : Submodule.span (ZMod 2) (S : Set G.cycleSpace) = ⊤)
    (hch : ∀ e : G.edgeFinset, edgeCharge S e ≤ k) :
    ∃ B : Finset G.cycleSpace, B ⊆ S ∧ IsKBasis G k B := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨B, hBS, hli, hsp, _⟩ := exists_finset_basis_subset (K := ZMod 2) hspan
  exact ⟨B, hBS, ⟨hli, hsp⟩, fun e ↦ (edgeCharge_mono hBS e).trans (hch e)⟩

scoped instance instFiniteEdgeSetOfSimpleGraph {V : Type*} (G : SimpleGraph V)
    [Finite G.edgeSet] : Finite E(Graph.ofSimpleGraph G) :=
  ‹Finite G.edgeSet›

scoped instance instFiniteVertexSetOfSimpleGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite V(Graph.ofSimpleGraph G) :=
  Finite.of_equiv V (Equiv.Set.univ V).symm

/-- Canonical $\mathbb{F}_2$-linear isomorphism between `G.cycleSpace` and
`multigraphCycleSpace (Graph.ofSimpleGraph G)`. -/
noncomputable def cycleSpaceOfSimpleGraphEquiv {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.cycleSpace ≃ₗ[ZMod 2] multigraphCycleSpace (Graph.ofSimpleGraph G) := by
  let edgeEqv : G.edgeFinset ≃ E(Graph.ofSimpleGraph G) :=
    { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
      invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnl_iff : ∀ (e : G.edgeFinset) (v : V),
      (Graph.ofSimpleGraph G).IsNonloopAt e.1 v ↔ v ∈ e.1 := by
    intro ⟨e, he⟩ v
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := heG
    simp only [Graph.IsNonloopAt, Graph.ofSimpleGraph_isLink, Sym2.mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, heq, _⟩
      exact (Sym2.eq_iff.mp heq).elim (fun ⟨rfl, rfl⟩ ↦ Or.inl rfl) (fun ⟨rfl, rfl⟩ ↦ Or.inr rfl)
    · rintro (rfl | rfl)
      · exact ⟨b, hab.ne.symm, rfl, heG⟩
      · exact ⟨a, hab.ne, Sym2.eq_swap, heG⟩
  have hmem_fwd : ∀ c : G.cycleSpace,
      (fun e : E(Graph.ofSimpleGraph G) ↦ c.1 (edgeEqv.symm e)) ∈
        multigraphCycleSpace (Graph.ofSimpleGraph G) := by
    intro c
    classical
    let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
    rw [mem_multigraphCycleSpace_iff]
    ext v
    rw [multigraphBoundary_apply, Pi.zero_apply]
    have hsum : (∑ e : E(Graph.ofSimpleGraph G),
        if (Graph.ofSimpleGraph G).IsNonloopAt e.1 v.1 then c.1 (edgeEqv.symm e) else 0) =
        G.modTwoBoundary c.1 v.1 := by
      rw [SimpleGraph.modTwoBoundary_apply]
      refine Fintype.sum_equiv edgeEqv.symm _ _ fun e ↦ ?_
      have hiff : (Graph.ofSimpleGraph G).IsNonloopAt e.1 v.1 ↔ v.1 ∈ e.1 :=
        hnl_iff (edgeEqv.symm e) v.1
      exact if_congr hiff rfl rfl
    rw [hsum, (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2, Pi.zero_apply]
  have hmem_inv : ∀ d : multigraphCycleSpace (Graph.ofSimpleGraph G),
      (fun e : G.edgeFinset ↦ d.1 (edgeEqv e)) ∈ G.cycleSpace := by
    intro d
    classical
    let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
    rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
    ext v
    rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
    have hsum : (∑ e : G.edgeFinset, if v ∈ e.1 then d.1 (edgeEqv e) else 0) =
        multigraphBoundary (Graph.ofSimpleGraph G) d.1 ⟨v, trivial⟩ := by
      rw [multigraphBoundary_apply]
      refine Fintype.sum_equiv edgeEqv _ _ fun e ↦ ?_
      have hiff : v ∈ e.1 ↔ (Graph.ofSimpleGraph G).IsNonloopAt e.1 v := (hnl_iff e v).symm
      exact if_congr hiff rfl rfl
    rw [hsum, (mem_multigraphCycleSpace_iff (Graph.ofSimpleGraph G) d.1).mp d.2, Pi.zero_apply]
  exact
    { toFun := fun c ↦ ⟨fun e ↦ c.1 (edgeEqv.symm e), hmem_fwd c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun d ↦ ⟨fun e ↦ d.1 (edgeEqv e), hmem_inv d⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }

@[simp]
theorem cycleSpaceOfSimpleGraphEquiv_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (c : G.cycleSpace) (e : E(Graph.ofSimpleGraph G)) :
    (cycleSpaceOfSimpleGraphEquiv G c).1 e = c.1 ⟨e.1, G.mem_edgeFinset.mpr e.2⟩ := rfl

@[simp]
theorem cycleSpaceOfSimpleGraphEquiv_symm_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (d : multigraphCycleSpace (Graph.ofSimpleGraph G)) (e : G.edgeFinset) :
    ((cycleSpaceOfSimpleGraphEquiv G).symm d).1 e = d.1 ⟨e.1, G.mem_edgeFinset.mp e.2⟩ := rfl

theorem multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset G.cycleSpace) (e : G.edgeFinset) :
    multigraphCharge (B.map (cycleSpaceOfSimpleGraphEquiv G).toEquiv.toEmbedding)
      ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = edgeCharge B e := by
  classical
  rw [multigraphCharge_def, edgeCharge_def]
  refine Finset.card_bij (fun d _ ↦ (cycleSpaceOfSimpleGraphEquiv G).symm d)
    (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ (cycleSpaceOfSimpleGraphEquiv G).symm.injective h)
    (fun c hc ↦ ?_)
  · obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hcB
    exact Finset.mem_filter.mpr ⟨by simpa using hc, by simpa using hne⟩
  · obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hc
    exact ⟨cycleSpaceOfSimpleGraphEquiv G c,
      Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, hcB, rfl⟩, hne⟩, by simp⟩

theorem isKBasis_iff_isMultigraphKBasis_ofSimpleGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) (B : Finset G.cycleSpace) :
    IsKBasis G k B ↔
      IsMultigraphKBasis (Graph.ofSimpleGraph G) k
        (B.map (cycleSpaceOfSimpleGraphEquiv G).toEquiv.toEmbedding) := by
  let L := cycleSpaceOfSimpleGraphEquiv G
  let B' := B.map L.toEquiv.toEmbedding
  have hli : LinearIndependent (ZMod 2) ((↑) : B → G.cycleSpace) ↔
      LinearIndependent (ZMod 2) ((↑) : B' → multigraphCycleSpace (Graph.ofSimpleGraph G)) := by
    let eqvB : ↥B ≃ ↥B' :=
      { toFun := fun x ↦ ⟨L x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨L.symm y.1, by
          obtain ⟨c, hc, hEq⟩ := Finset.mem_map.mp y.2
          change L c = y.1 at hEq
          rw [← hEq, L.symm_apply_apply]; exact hc⟩
        left_inv := fun x ↦ Subtype.ext (L.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (L.apply_symm_apply y.1) }
    constructor
    · intro h
      have hL := ((LinearMap.linearIndependent_iff L.toLinearMap L.ker).mpr h).comp
        eqvB.symm eqvB.symm.injective
      have hEq : ((L.toLinearMap ∘ ((↑) : B → G.cycleSpace)) ∘ eqvB.symm) =
          ((↑) : B' → multigraphCycleSpace (Graph.ofSimpleGraph G)) :=
        funext fun y ↦ L.apply_symm_apply y.1
      rwa [hEq] at hL
    · intro h
      exact (LinearMap.linearIndependent_iff L.toLinearMap L.ker).mp
        (h.comp eqvB eqvB.injective)
  have hsp : Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤ ↔
      Submodule.span (ZMod 2) (B' : Set (multigraphCycleSpace (Graph.ofSimpleGraph G))) = ⊤ := by
    have himg : (B' : Set (multigraphCycleSpace (Graph.ofSimpleGraph G))) = L '' (B : Set _) := by
      ext y; simp [B', L]
    rw [himg, span_image_linearEquiv_eq_top]
  have hch : (∀ e : G.edgeFinset, edgeCharge B e ≤ k) ↔
      (∀ e : E(Graph.ofSimpleGraph G), multigraphCharge B' e ≤ k) :=
    ⟨fun h ⟨e, he⟩ ↦
      (multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G B
        ⟨e, G.mem_edgeFinset.mpr he⟩).trans_le (h _),
     fun h e ↦ by rw [← multigraphCharge_map_cycleSpaceOfSimpleGraphEquiv G B e]; exact h _⟩
  exact and_congr (and_congr hli hsp) hch

/-- The **basis number** `basisNumber G` of a finite simple graph `G`. -/
noncomputable def basisNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact sInf {k : ℕ | ∃ B : Finset G.cycleSpace, IsKBasis G k B}

private lemma finset_map_symm_toEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (L : M ≃ₗ[R] N) (B' : Finset N) :
    (B'.map L.symm.toEquiv.toEmbedding).map L.toEquiv.toEmbedding = B' := by
  ext d; simp only [Finset.mem_map]
  refine ⟨?_, fun hd ↦ ⟨L.symm d, ⟨d, hd, rfl⟩, L.apply_symm_apply d⟩⟩
  rintro ⟨c, ⟨d', hd', hc⟩, hd⟩
  change L.symm d' = c at hc
  change L c = d at hd
  rw [← hd, ← hc, L.apply_symm_apply]; exact hd'

/-- Consistency between `basisNumber G` and `multigraphBasisNumber (Graph.ofSimpleGraph G)`. -/
theorem basisNumber_eq_multigraphBasisNumber_ofSimpleGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    basisNumber G = multigraphBasisNumber (Graph.ofSimpleGraph G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change sInf {k : ℕ | ∃ B : Finset (@SimpleGraph.cycleSpace V _ G _), @IsKBasis V _ G _ k B} =
    sInf {k : ℕ | ∃ B', IsMultigraphKBasis (Graph.ofSimpleGraph G) k B'}
  congr 1
  ext k
  simp only [mem_ofPred_eq]
  let L := cycleSpaceOfSimpleGraphEquiv G
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B.map L.toEquiv.toEmbedding,
      (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G k B).mp hB⟩
  · rintro ⟨B', hB'⟩
    exact ⟨B'.map L.symm.toEquiv.toEmbedding,
      (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G k _).mpr
        ((finset_map_symm_toEquiv L B').symm ▸ hB')⟩

/-- Explicit characterization `basisNumber G ≤ k ↔ ∃ B, IsKBasis G k B`. -/
@[simp]
theorem basisNumber_le_iff_exists_isKBasis {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} :
    basisNumber G ≤ k ↔ ∃ B : Finset G.cycleSpace, IsKBasis G k B := by
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G,
    multigraphBasisNumber_le_iff_exists_kBasis]
  let L := cycleSpaceOfSimpleGraphEquiv G
  constructor
  · rintro ⟨B', hB'⟩
    exact ⟨B'.map L.symm.toEquiv.toEmbedding,
      (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G k _).mpr
        ((finset_map_symm_toEquiv L B').symm ▸ hB')⟩
  · rintro ⟨B, hB⟩
    exact ⟨B.map L.toEquiv.toEmbedding,
      (isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G k B).mp hB⟩

theorem exists_isKBasis_basisNumber {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ B : Finset G.cycleSpace, IsKBasis G (basisNumber G) B :=
  basisNumber_le_iff_exists_isKBasis.mp le_rfl

private theorem basisNumber_le_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : basisNumber G ≤ basisNumber H := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  obtain ⟨B₂, hB₂⟩ := exists_isKBasis_basisNumber H
  rw [basisNumber_le_iff_exists_isKBasis]
  let edgeEqv : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun d ↦ ⟨Sym2.map φ d.1, H.mem_edgeFinset.mpr (by
        rcases d with ⟨e, he⟩
        have hd : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
        induction e using Sym2.ind with | _ a b =>
        exact H.mem_edgeSet.mpr (φ.map_rel_iff.mpr (G.mem_edgeSet.mp hd)))⟩
      invFun := fun d ↦ ⟨Sym2.map φ.symm d.1, G.mem_edgeFinset.mpr (by
        rcases d with ⟨e, he⟩
        have hd : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
        induction e using Sym2.ind with | _ a b =>
        exact G.mem_edgeSet.mpr (φ.symm.map_rel_iff.mpr (H.mem_edgeSet.mp hd)))⟩
      left_inv := fun d ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun d ↦ Subtype.ext (by simp [Sym2.map_map]) }
  have hmem : ∀ c : H.cycleSpace,
      (fun d : G.edgeFinset ↦ c.1 (edgeEqv d)) ∈ G.cycleSpace := by
    intro c
    rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
    ext u
    rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
    have hsum : (∑ d : G.edgeFinset, if u ∈ d.1 then c.1 (edgeEqv d) else 0) =
        H.modTwoBoundary c.1 (φ u) := by
      rw [SimpleGraph.modTwoBoundary_apply]
      refine Fintype.sum_equiv edgeEqv _ _ fun d ↦ ?_
      have hiff : u ∈ d.1 ↔ φ u ∈ (edgeEqv d).1 := by
        change u ∈ d.1 ↔ φ u ∈ Sym2.map φ d.1
        induction d.1 using Sym2.ind with | _ a b => simp [φ.injective.eq_iff]
      simp [hiff]
    rw [hsum, (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2, Pi.zero_apply]
  let pull : H.cycleSpace ≃ₗ[ZMod 2] G.cycleSpace :=
    { toFun := fun c ↦ ⟨fun d ↦ c.1 (edgeEqv d), hmem c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun d ↦ c.1 (edgeEqv.symm d), by
        rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]; ext w
        rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
        have hsum : (∑ d : H.edgeFinset, if w ∈ d.1 then c.1 (edgeEqv.symm d) else 0) =
            G.modTwoBoundary c.1 (φ.symm w) := by
          rw [SimpleGraph.modTwoBoundary_apply]
          refine Fintype.sum_equiv edgeEqv.symm _ _ fun d ↦ ?_
          have hiff : w ∈ d.1 ↔ φ.symm w ∈ (edgeEqv.symm d).1 := by
            change w ∈ d.1 ↔ φ.symm w ∈ Sym2.map φ.symm d.1
            induction d.1 using Sym2.ind with | _ a b => simp [φ.symm.injective.eq_iff]
          simp [hiff]
        rw [hsum, (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2, Pi.zero_apply]⟩
      left_inv := fun c ↦ by ext d; simp
      right_inv := fun c ↦ by ext d; simp }
  let B₁ : Finset G.cycleSpace := B₂.map pull.toEquiv.toEmbedding
  refine ⟨B₁, ?_, fun d ↦ ?_⟩
  · rw [isCycleBasis_iff_span_and_card]
    have himg : (B₁ : Set G.cycleSpace) = pull '' (B₂ : Set H.cycleSpace) := by
      ext y; simp [B₁]
    refine ⟨?_, by rw [Finset.card_map, hB₂.1.card_eq, φ.cyclomaticNumber_eq]⟩
    rw [himg, span_image_linearEquiv_eq_top]
    exact hB₂.1.2
  · have hch_eq : edgeCharge B₁ d = edgeCharge B₂ (edgeEqv d) := by
      rw [edgeCharge_def, edgeCharge_def]
      refine Finset.card_bij (fun c _ ↦ pull.symm c)
        (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ pull.symm.injective h) (fun c hc ↦ ?_)
      · obtain ⟨hcB₁, hne⟩ := Finset.mem_filter.mp hc
        obtain ⟨c₂, hc₂, hcEq⟩ := Finset.mem_map.mp hcB₁
        change pull c₂ = c at hcEq
        subst hcEq
        refine Finset.mem_filter.mpr ⟨by simpa using hc₂, ?_⟩
        simpa [pull] using hne
      · obtain ⟨hcB₂, hne⟩ := Finset.mem_filter.mp hc
        exact ⟨pull c, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, hcB₂, rfl⟩, hne⟩, by simp⟩
    rw [hch_eq]; exact hB₂.2 (edgeEqv d)

/-- Graph isomorphisms preserve `basisNumber`. -/
theorem basisNumber_congr {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : basisNumber G = basisNumber H :=
  le_antisymm (basisNumber_le_of_iso e) (basisNumber_le_of_iso e.symm)

/-- A finite simple graph has `basisNumber G = 0` iff it is acyclic. -/
theorem basisNumber_eq_zero_iff_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V} :
    basisNumber G = 0 ↔ G.IsAcyclic := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Nat.le_zero, basisNumber_le_iff_exists_isKBasis]
  constructor
  · rintro ⟨B, hB, hch⟩
    have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hcB ↦ by
      have hc0 : c = 0 := by
        ext e
        have h0 : edgeCharge B e = 0 := Nat.eq_zero_of_le_zero (hch e)
        rw [edgeCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        by_contra hne; exact h0 hcB hne
      exact hB.notMem_zero (hc0 ▸ hcB)
    exact G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp
      (by have := hB.card_eq; rwa [hB_empty, Finset.card_empty, eq_comm] at this)
  · intro hAcyc
    exact ⟨∅, (isCycleBasis_iff_linearIndependent_and_card G ∅).mpr
      ⟨linearIndependent_empty_type, by simp [G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hAcyc]⟩,
      fun _ ↦ by simp [edgeCharge]⟩

/-- Double-counting identity for edge charges. -/
theorem sum_support_card_eq_sum_edgeCharge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (B : Finset G.cycleSpace) :
    (∑ c ∈ B, (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card) =
      ∑ e : G.edgeFinset, edgeCharge B e := by
  simp_rw [edgeCharge_def, Finset.card_filter]
  exact Finset.sum_comm

/-- Every nonzero element of `G.cycleSpace` has support size at least `g` whenever
`(g : ℕ∞) ≤ G.egirth`. -/
theorem card_support_ge_of_le_egirth {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    {c : G.cycleSpace} (hc_ne : c ≠ 0) :
    g ≤ (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card := by
  classical
  let S : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeFinset, c.1 ⟨e, he⟩ ≠ 0}
  let H : SimpleGraph V := G.deleteEdges (G.edgeSet \ S)
  have hH_le : H ≤ G := SimpleGraph.deleteEdges_le _
  have hH_edges : H.edgeSet = S := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact sdiff_sdiff_eq_self fun e ⟨he, _⟩ ↦ G.mem_edgeFinset.mp he
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : G.edgeFinset, c.1 e₀ ≠ 0 := by
    by_contra! hall; exact hc_ne (Subtype.ext (funext hall))
  have hH_not_acyc : ¬ H.IsAcyclic := by
    intro hAcyc
    let d := cycleSpaceOfSimpleGraphEquiv G c
    have hEven := (mem_multigraphCycleSpace_iff_isEven_restrict (Graph.ofSimpleGraph G) d.1).mp d.2
    have _ : Finite V((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) := by
      rw [Graph.vertexSet_restrict]; infer_instance
    have _ : Finite E((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) :=
      (Set.toFinite E(Graph.ofSimpleGraph G)).subset Graph.restrict_le.edgeSet_mono
    have he₀_mem : e₀.1 ∈ E((Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1)) := by
      rw [Graph.edgeSet_restrict]
      exact ⟨G.mem_edgeFinset.mp e₀.2, G.mem_edgeFinset.mp e₀.2, by simpa [d] using he₀⟩
    obtain ⟨u, _, p, hp⟩ := hEven.exists_isCycle_of_nonempty ⟨e₀.1, he₀_mem⟩
    have hle' : (Graph.ofSimpleGraph G).restrict (multigraphSupportSet d.1) ≤
        Graph.ofSimpleGraph H := by
      refine ⟨by simp, fun f x y hf ↦ ?_⟩
      rw [Graph.restrict_isLink] at hf
      rw [Graph.ofSimpleGraph_isLink, hH_edges]
      obtain ⟨⟨hfG, hne⟩, hlink⟩ := hf
      rw [Graph.ofSimpleGraph_isLink] at hlink
      exact ⟨hlink.1, G.mem_edgeFinset.mpr hfG, by simpa [d] using hne⟩
    exact hAcyc (p.mapLe hle').toSimpleGraph
      ((Graph.Walk.isCycle_toSimpleGraph_iff _).mpr ((Graph.Walk.isCycle_mapLe hle' p).mpr hp))
  obtain ⟨u, w, hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
  have hlen_ge : g ≤ w.length := by
    have hge := (hw.map (f := SimpleGraph.Hom.ofLE hH_le) injective_id).egirth_le_length
    rw [SimpleGraph.Walk.length_map] at hge
    exact ENat.natCast_le_natCast.mp (hg.trans hge)
  have hcard_w : w.edges.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges]
  rw [← hcard_w] at hlen_ge
  have hsub : w.edges.toFinset ⊆
      (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).image Subtype.val := fun e he ↦ by
    obtain ⟨heF, hne⟩ : e ∈ S := hH_edges ▸ w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    exact Finset.mem_image.mpr ⟨⟨e, heF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  exact hlen_ge.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- **Girth lower bound on `k`-bases**: if `(g : ℕ∞) ≤ G.egirth` and `IsKBasis G k B`, then
`g * G.cyclomaticNumber ≤ k * G.edgeFinset.card`. -/
theorem girth_mul_cyclomaticNumber_le_of_isKBasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    {B : Finset G.cycleSpace} (hB : IsKBasis G k B) :
    g * G.cyclomaticNumber ≤ k * G.edgeFinset.card := by
  have hsum_ge : ∑ _c ∈ B, g ≤
      ∑ c ∈ B, (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card :=
    Finset.sum_le_sum fun c hcB ↦
      card_support_ge_of_le_egirth hg (fun hc0 ↦ hB.1.notMem_zero (hc0 ▸ hcB))
  have hsum_le : ∑ e : G.edgeFinset, edgeCharge B e ≤ ∑ _e : G.edgeFinset, k :=
    Finset.sum_le_sum fun e _ ↦ hB.2 e
  rw [Finset.sum_const, smul_eq_mul, hB.1.card_eq, mul_comm,
    sum_support_card_eq_sum_edgeCharge] at hsum_ge
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm] at hsum_le
  exact hsum_ge.trans hsum_le

/-- Spanning-tree fundamental cycle basis for a finite connected simple graph `G`: for a spanning
tree `T ≤ G`, the fundamental cycles of co-tree edges form a cycle basis of `G.cycleSpace` of
cardinality `(G.edgeFinset \ T.edgeFinset).card`. -/
theorem exists_fundamental_cycleBasis_of_spanning_isTree {V : Type*} [Finite V] [DecidableEq V]
    {G T : SimpleGraph V} [Fintype G.edgeSet] [Fintype T.edgeSet]
    (hconn : G.Connected) (hle : T ≤ G) (hT : T.IsTree) :
    ∃ B : Finset G.cycleSpace,
      IsCycleBasis G B ∧
      B.card = (G.edgeFinset \ T.edgeFinset).card ∧
      (∀ e (he : e ∈ G.edgeFinset \ T.edgeFinset),
        ∃! c, c ∈ B ∧ c.1 ⟨e, (Finset.mem_sdiff.mp he).1⟩ = 1) := by
  classical
  cases nonempty_fintype V
  have hspanG : Graph.ofSimpleGraph T ≤s Graph.ofSimpleGraph G :=
    ⟨⟨rfl.subset, fun e x y he ↦ ⟨he.1, SimpleGraph.edgeSet_mono hle he.2⟩⟩, rfl⟩
  have hSF : (Graph.ofSimpleGraph T).IsSpanningForest (Graph.ofSimpleGraph G) := by
    rw [Graph.isSpanningForest_def]
    refine ⟨hspanG, Graph.isForest_def.mpr fun u p hp ↦
      hT.isAcyclic p.toSimpleGraph ((Graph.Walk.isCycle_toSimpleGraph_iff p).mpr hp),
      fun x y ↦ ?_⟩
    rw [SimpleGraph.reachable_ofSimpleGraph_iff, SimpleGraph.reachable_ofSimpleGraph_iff]
    exact ⟨fun hr ↦ hr.mono hle, fun _ ↦ hT.connected x y⟩
  let B_mult := multigraphFundamentalCycleFinset hSF
  have hB_mult := isMultigraphCycleBasis_fundamentalCycleFinset hSF
  let L := cycleSpaceOfSimpleGraphEquiv G
  let B : Finset G.cycleSpace := B_mult.map L.symm.toEquiv.toEmbedding
  have hmap : B.map L.toEquiv.toEmbedding = B_mult := finset_map_symm_toEquiv L B_mult
  have hB_basis : IsCycleBasis G B :=
    ((isKBasis_iff_isMultigraphKBasis_ofSimpleGraph G B_mult.card B).mpr
      ⟨hmap.symm ▸ hB_mult, fun _ ↦ by rw [hmap]; exact Finset.card_filter_le _ _⟩).1
  have hcard : B.card = (G.edgeFinset \ T.edgeFinset).card := by
    rw [hB_basis.card_eq]
    have hsdiff := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hle)
    have hT_card := hT.card_edgeFinset
    have hG_cyc := hconn.cyclomaticNumber_add_card_verts
    omega
  refine ⟨B, hB_basis, hcard, fun e he ↦ ?_⟩
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
  have heT : e ∉ T.edgeSet := mt T.mem_edgeFinset.mpr (Finset.mem_sdiff.mp he).2
  let e_ch : ↥(E(Graph.ofSimpleGraph G) \ E(Graph.ofSimpleGraph T)) := ⟨e, heG, heT⟩
  let c₀ : G.cycleSpace := L.symm (multigraphFundamentalCycle hSF e_ch)
  have hc₀_mem : c₀ ∈ B :=
    Finset.mem_map.mpr ⟨multigraphFundamentalCycle hSF e_ch,
      (mem_multigraphFundamentalCycleFinset_iff hSF _).mpr ⟨e_ch, rfl⟩, rfl⟩
  refine ⟨c₀, ⟨hc₀_mem, ?_⟩, fun c ⟨hcB, hce⟩ ↦ ?_⟩
  · rw [show c₀.1 ⟨e, (Finset.mem_sdiff.mp he).1⟩ =
      (multigraphFundamentalCycle hSF e_ch).1 ⟨e_ch.1, e_ch.2.1⟩ from rfl,
      multigraphFundamentalCycle_apply_chord hSF e_ch e_ch]
    simp
  · obtain ⟨d, hdB, hcEq⟩ := Finset.mem_map.mp hcB
    change L.symm d = c at hcEq
    subst hcEq
    obtain ⟨f_ch, rfl⟩ := (mem_multigraphFundamentalCycleFinset_iff hSF d).mp hdB
    rw [show (L.symm (multigraphFundamentalCycle hSF f_ch)).1 ⟨e, (Finset.mem_sdiff.mp he).1⟩ =
      (multigraphFundamentalCycle hSF f_ch).1 ⟨e_ch.1, e_ch.2.1⟩ from rfl,
      multigraphFundamentalCycle_apply_chord hSF f_ch e_ch] at hce
    by_cases hfe : e_ch = f_ch
    · subst hfe; rfl
    · simp [hfe] at hce

/-- **Cubic girth-7 bound for `3`-bases**: any nonempty finite `3`-regular simple graph `G` with
`basisNumber G ≤ 3` has extended girth `G.egirth ≤ 7`. -/
theorem egirth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hb : basisNumber G ≤ 3) :
    G.egirth ≤ 7 := by
  let _ : DecidableEq V := Classical.decEq V
  have hdeg_sum : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hreg_sum : (∑ v : V, G.degree v) = 3 * Fintype.card V := by
      simp [hreg.degree_eq, mul_comm]
    rw [hreg_sum] at hs
    exact hs.symm
  obtain ⟨B, hB⟩ := basisNumber_le_iff_exists_isKBasis.mp hb
  have hcomp_pos : 1 ≤ Nat.card G.ConnectedComponent := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    exact Nat.card_pos
  have hcyc_id := G.cyclomaticNumber_add_card_verts
  have htwo_cyc : Fintype.card V + 2 ≤ 2 * G.cyclomaticNumber := by omega
  have hnot_acyc : ¬ G.IsAcyclic := fun hA ↦ by
    have := G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hA
    omega
  have heg_ne_top : G.egirth ≠ ⊤ := mt G.egirth_eq_top.mp hnot_acyc
  lift G.egirth to ℕ using heg_ne_top with g hg_eq
  suffices hg7 : g ≤ 7 by exact_mod_cast hg7
  have hv_inc_card : ∀ v : V,
      (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1).card = 3 := fun v ↦ by
    rw [← hreg v, ← G.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    · obtain ⟨_, hve⟩ := Finset.mem_filter.mp he
      exact G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp e.2, hve⟩
    · obtain ⟨heG, hve⟩ := G.mem_incidenceFinset.mp he
      exact ⟨⟨e, G.mem_edgeFinset.mpr heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, rfl⟩
  have hv_charge_le : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e) ≤ 8 := by
    intro v
    have hle9 :
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e) ≤ 9 := by
      calc (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e)
          ≤ ∑ _e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), 3 :=
            Finset.sum_le_sum fun e _ ↦ hB.2 e
        _ = 9 := by rw [Finset.sum_const, hv_inc_card v, smul_eq_mul]
    have hswap :
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e) =
          ∑ c ∈ B, (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1 ∧ c.1 e = 1).card := by
      simp_rw [edgeCharge_def, Finset.card_filter, Finset.sum_filter]
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hv : v ∈ e.1
      · simp only [hv, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        generalize c.1 e = x
        fin_cases x <;> decide
      · simp [hv]
    have heven : Even
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e) := by
      rw [hswap, even_iff_two_dvd]
      exact Finset.dvd_sum fun c _ ↦
        even_iff_two_dvd.mp ((SimpleGraph.mem_cycleSpace_iff c.1).mp c.2 v)
    obtain ⟨m, hm⟩ := heven
    omega
  have hedge_two : ∀ e : G.edgeFinset,
      (Finset.univ.filter fun v : V ↦ v ∈ e.1).card = 2 := by
    rintro ⟨e, he⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj heG
    have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
      ext v; simp
    rw [hset, Finset.card_pair hab]
  have hdouble :
      2 * (∑ e : G.edgeFinset, edgeCharge B e) ≤ 8 * Fintype.card V := by
    have h1 :
        (∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e) =
          2 * ∑ e : G.edgeFinset, edgeCharge B e := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have : (∑ x : V, if x ∈ e.1 then edgeCharge B e else 0) =
          (Finset.univ.filter fun x : V ↦ x ∈ e.1).card * edgeCharge B e := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [this, hedge_two e]
    calc 2 * ∑ e : G.edgeFinset, edgeCharge B e
        = ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ v ∈ e.1), edgeCharge B e :=
          h1.symm
      _ ≤ ∑ _v : V, 8 := Finset.sum_le_sum fun v _ ↦ hv_charge_le v
      _ = 8 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsupp_ge : g * G.cyclomaticNumber ≤ ∑ e : G.edgeFinset, edgeCharge B e := by
    have hge : ∑ _c ∈ B, g ≤
        ∑ c ∈ B, (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card :=
      Finset.sum_le_sum fun c hcB ↦
        card_support_ge_of_le_egirth hg_eq.le (fun hc0 ↦ hB.1.notMem_zero (hc0 ▸ hcB))
    rwa [Finset.sum_const, smul_eq_mul, hB.1.card_eq, mul_comm,
      sum_support_card_eq_sum_edgeCharge] at hge
  have hmul : g * (Fintype.card V + 2) ≤ 8 * Fintype.card V := by
    calc g * (Fintype.card V + 2)
        ≤ g * (2 * G.cyclomaticNumber) := Nat.mul_le_mul_left g htwo_cyc
      _ = 2 * (g * G.cyclomaticNumber) := by ring
      _ ≤ 2 * (∑ e : G.edgeFinset, edgeCharge B e) := Nat.mul_le_mul_left 2 hsupp_ge
      _ ≤ 8 * Fintype.card V := hdouble
  by_contra! hg8
  have h8 : 8 * (Fintype.card V + 2) ≤ g * (Fintype.card V + 2) :=
    Nat.mul_le_mul_right _ hg8
  omega

/-- Natural-number girth version of
`egirth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three`. -/
theorem girth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hb : basisNumber G ≤ 3) :
    G.girth ≤ 7 :=
  ENat.natCast_le_natCast.mp
    (G.natCast_girth_le_egirth.trans
      (egirth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three hreg hb))

/-- Contrapositive cubic girth lower bound: any nonempty finite `3`-regular simple graph `G` with
`(8 : ℕ∞) ≤ G.egirth` satisfies `4 ≤ basisNumber G`. -/
theorem four_le_basisNumber_of_isRegularOfDegree_three_of_eight_le_egirth
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hg : (8 : ℕ∞) ≤ G.egirth) :
    4 ≤ basisNumber G := by
  by_contra! hb
  have heg := egirth_le_seven_of_isRegularOfDegree_three_of_basisNumber_le_three hreg (by omega)
  have hlt : (7 : ℕ∞) < (8 : ℕ∞) := by norm_num
  exact not_le_of_gt hlt (hg.trans heg)

end SimpleGraphBasisNumber

end Papers.arxiv_2412_18595
