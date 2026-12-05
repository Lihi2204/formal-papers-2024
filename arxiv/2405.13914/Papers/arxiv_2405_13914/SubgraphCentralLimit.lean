module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

import PaperLib.Probability.CentralLimitTheorem.JointCumulant
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Subgraph Copy Counts and Triangle Variance Asymptotics in `G(Fin n, p)`

This module establishes subgraph copy-count factorizations, expectations, variances, and triangle
variance asymptotics in `G(Fin n, q)` used in Ruciński's 1988 subgraph central limit theorem
(Section 5 of `arXiv:2405.13914v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.13914».copyCount_completeGraph_three_eq_triangleCount`: identity between
  `G.copyCount (⊤ : SimpleGraph (Fin 3))` and `G.triangleCount` (`#(G.cliqueFinset 3)`).
- `Papers.«arxiv-2405.13914».labelledCopyCount_eq_card_iso_mul_copyCount`: orbit-stabilizer
  factorization `G.labelledCopyCount H = Nat.card (H ≃g H) * G.copyCount H`.
- `Papers.«arxiv-2405.13914».copyCount_eq_choose_mul_copyCount_induce_support`: exact factorization
  of `G.copyCount H` into isolated-vertex combinatorial choice times the copy count of the
  isolate-free core `H.induce H.support`.
- `Papers.«arxiv-2405.13914».integral_copyCount_binomialRandom`: exact expected copy count in
  `G(V, p)`.
- `Papers.«arxiv-2405.13914».integral_triangleCount_binomialRandom`,
  `Papers.«arxiv-2405.13914».variance_triangleCount_binomialRandom`,
  `Papers.«arxiv-2405.13914».isTheta_variance_triangleCount`: exact mean and variance of
  `G.triangleCount` in `G(Fin n, q)` and $\Theta(n^3 q^3)$ variance asymptotics when
  $n^{-1} \ll q \ll n^{-1/2}$.

## Source correspondence

Corresponds to Section 5 of `arXiv:2405.13914v1`:
- `\label{lem:Rucinski}`, `\label{cor:xnormal}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Subgraph Copy-Count Factorizations and Isolate-Free Reduction -/

private lemma subgraph_adj_of_iso_top_three {V : Type*} {G : SimpleGraph V} {G' : G.Subgraph}
    (e : (⊤ : SimpleGraph (Fin 3)) ≃g G'.coe) {u v : V}
    (hu : u ∈ G'.verts) (hv : v ∈ G'.verts) (huv : u ≠ v) :
    G'.Adj u v := by
  have hne : (⟨u, hu⟩ : G'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  have hadj_top : (⊤ : SimpleGraph (Fin 3)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
    e.symm.injective.ne hne
  exact e.symm.map_adj_iff.mp hadj_top

private lemma card_copyCount_eq_natCard {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
  classical
  rw [SimpleGraph.copyCount, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

/-- On any finite vertex type, the number of copies of the complete graph `⊤ : SimpleGraph (Fin 3)`
in `G` equals `G.triangleCount` (`#(G.cliqueFinset 3)`). -/
theorem copyCount_completeGraph_three_eq_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph (Fin 3)) = G.triangleCount := by
  classical
  rw [card_copyCount_eq_natCard, SimpleGraph.triangleCount_def, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun G' ↦
        ⟨G'.1.verts.toFinset, by
          obtain ⟨e⟩ := G'.2
          rw [SimpleGraph.mem_cliqueFinset_iff]
          refine ⟨fun u hu v hv huv ↦
            G'.1.adj_sub (subgraph_adj_of_iso_top_three e (Set.mem_toFinset.mp hu)
              (Set.mem_toFinset.mp hv) huv), ?_⟩
          rw [Set.toFinset_card]
          exact (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_fin 3)⟩
      invFun := fun s ↦
        let hs := SimpleGraph.mem_cliqueFinset_iff.mp s.2
        let G' : G.Subgraph :=
          { verts := (s.1 : Set V)
            Adj := fun u v ↦ u ∈ s.1 ∧ v ∈ s.1 ∧ G.Adj u v
            adj_sub := fun h ↦ h.2.2
            edge_vert := fun h ↦ h.1
            symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩ }
        ⟨G', by
          let eqv : Fin 3 ≃ s.1 :=
            (Fintype.equivFinOfCardEq ((Fintype.card_coe s.1).trans hs.2)).symm
          refine ⟨{ toFun := fun a ↦ ⟨(eqv a).1, (eqv a).2⟩
                    invFun := fun x ↦ eqv.symm ⟨x.1, x.2⟩
                    left_inv := fun a ↦ eqv.symm_apply_apply a
                    right_inv := fun x ↦
                      Subtype.ext (congrArg Subtype.val (eqv.apply_symm_apply ⟨x.1, x.2⟩))
                    map_rel_iff' := fun {a b} ↦ ?_ }⟩
          change (eqv a).1 ∈ s.1 ∧ (eqv b).1 ∈ s.1 ∧ G.Adj (eqv a).1 (eqv b).1 ↔
            (⊤ : SimpleGraph (Fin 3)).Adj a b
          simp only [SimpleGraph.top_adj]
          exact ⟨fun ⟨_, _, hadj⟩ hab ↦ hadj.ne (congrArg Subtype.val (congrArg eqv hab)),
            fun hab ↦ ⟨(eqv a).2, (eqv b).2,
              hs.1 (eqv a).2 (eqv b).2 (Subtype.val_injective.ne (eqv.injective.ne hab))⟩⟩⟩
      left_inv := fun G' ↦ Subtype.ext <| by
        obtain ⟨e⟩ := G'.2
        ext u v
        · simp
        · refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_, fun h ↦
            ⟨Set.mem_toFinset.mpr (G'.1.edge_vert h),
             Set.mem_toFinset.mpr (G'.1.edge_vert h.symm), G'.1.adj_sub h⟩⟩
          exact subgraph_adj_of_iso_top_three e (Set.mem_toFinset.mp hu)
            (Set.mem_toFinset.mp hv) hadj.ne
      right_inv := fun s ↦ Subtype.ext (by ext x; simp) }

/-- Orbit-stabilizer identity for subgraph copies: on finite vertex types, the number of labelled
copies `G.labelledCopyCount H` equals `Nat.card (H ≃g H) * G.copyCount H`. -/
theorem labelledCopyCount_eq_card_iso_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H = Nat.card (H ≃g H) * G.copyCount H := by
  classical
  rw [SimpleGraph.labelledCopyCount, ← Nat.card_eq_fintype_card, card_copyCount_eq_natCard,
    mul_comm, ← Nat.card_prod]
  let fwd : ({G' : G.Subgraph // Nonempty (H ≃g G'.coe)} × (H ≃g H)) → Copy H G :=
    fun ⟨G', σ⟩ ↦
      let e₁ : H ≃g G'.1.coe := σ.trans (Classical.choice G'.2)
      ⟨G'.1.hom.comp e₁.toHom, Subgraph.hom_injective.comp e₁.injective⟩
  let bwd : Copy H G → ({G' : G.Subgraph // Nonempty (H ≃g G'.coe)} × (H ≃g H)) :=
    fun f ↦
      let G' : {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩
      (G', f.isoToSubgraph.trans (Classical.choice G'.2).symm)
  have hval : ∀ (K : {K : G.Subgraph // Nonempty (H ≃g K.coe)}) (u : H.Copy G)
      (_ : u.toSubgraph = K.1) (w : W),
      (K.1.hom ((Classical.choice K.2) ((bwd u).2 w))) = u w := by
    intro ⟨K, hK⟩ u hu w
    subst hu
    change (u.toSubgraph.hom ((Classical.choice hK)
      ((Classical.choice (⟨u.toSubgraph, ⟨u.isoToSubgraph⟩⟩ :
        {K : G.Subgraph // Nonempty (H ≃g K.coe)}).2).symm (u.isoToSubgraph w)))) = u w
    rw [Subsingleton.elim (⟨u.isoToSubgraph⟩ : Nonempty (H ≃g u.toSubgraph.coe)) hK,
      RelIso.apply_symm_apply]
    rfl
  refine Nat.card_congr
    { toFun := bwd
      invFun := fwd
      left_inv := fun f ↦ by
        ext w
        exact hval ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩ f rfl w
      right_inv := fun ⟨G', σ⟩ ↦ by
        have hf_sub : (fwd ⟨G', σ⟩).toSubgraph = G'.1 := by
          simp [fwd, Copy.toSubgraph, Subgraph.map_comp]
        refine Prod.ext (Subtype.ext hf_sub) ?_
        ext w
        apply (Classical.choice G'.2).injective
        apply Subtype.val_injective
        exact hval G' (fwd ⟨G', σ⟩) hf_sub w }

/-- Exact isolated-vertex reduction for unlabelled subgraph copy counts: if `H` has support
`H.support` of size `s = Nat.card H.support`, then every copy of `H` in `G` consists uniquely of a
copy of the isolate-free core `H.induce H.support` together with a `(Fintype.card W - s)`-subset of
the remaining `Fintype.card V - s` vertices of `G`. -/
theorem copyCount_eq_choose_mul_copyCount_induce_support {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H =
      (Fintype.card V - Nat.card H.support).choose (Fintype.card W - Nat.card H.support) *
        G.copyCount (H.induce H.support) := by
  classical
  set s := Nat.card H.support
  set k := Fintype.card W - s
  have hiso_compl : Fintype.card (H.supportᶜ : Set W) = k := by
    have htot := Fintype.card_subtype_compl (· ∈ H.support)
    have hs_ft : Fintype.card {x // x ∈ H.support} = s := by
      change Fintype.card H.support = s
      exact Nat.card_eq_fintype_card.symm
    have hc_ft : Fintype.card {x // ¬ x ∈ H.support} = Fintype.card (H.supportᶜ : Set W) := rfl
    omega
  have hcore_verts : ∀ (K : G.Subgraph), Nonempty (H.induce H.support ≃g K.coe) →
      K.support = K.verts ∧ Fintype.card K.verts = s := by
    intro K ⟨e⟩
    refine ⟨Set.Subset.antisymm K.support_subset_verts fun v hv ↦ ?_, ?_⟩
    · set x : H.support := e.symm ⟨v, hv⟩
      obtain ⟨w, hadj⟩ := x.2
      have hw_supp : w ∈ H.support := ⟨x.1, hadj.symm⟩
      have hadj_ind : (H.induce H.support).Adj x ⟨w, hw_supp⟩ := hadj
      have hadj_K : K.Adj (e x).1 (e ⟨w, hw_supp⟩).1 := (Iso.map_adj_iff e).mpr hadj_ind
      have hex : (e x).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      exact ⟨(e ⟨w, hw_supp⟩).1, hex ▸ hadj_K⟩
    · exact (Fintype.card_congr e.symm.toEquiv).trans Nat.card_eq_fintype_card.symm
  let coreOf (G' : G.Subgraph) : G.Subgraph :=
    { verts := G'.support
      Adj := G'.Adj
      adj_sub := G'.adj_sub
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := G'.symm }
  have hcore_iso : ∀ (G' : G.Subgraph), Nonempty (H ≃g G'.coe) →
      Nonempty (H.induce H.support ≃g (coreOf G').coe) ∧
        Fintype.card G'.verts = Fintype.card W := by
    intro G' ⟨e⟩
    let fwdC (x : H.support) : (coreOf G').verts :=
      ⟨(e x.1).1, by
        obtain ⟨w, hadj⟩ := x.2
        have hadj' : H.Adj x.1 w := hadj
        exact ⟨(e w).1, (Iso.map_adj_iff e).mpr hadj'⟩⟩
    let bwdC (y : (coreOf G').verts) : H.support :=
      ⟨e.symm ⟨y.1, G'.support_subset_verts y.2⟩, by
        obtain ⟨z, hadj⟩ := y.2
        have hadj' : G'.Adj y.1 z := hadj
        have hz : z ∈ G'.verts := G'.edge_vert hadj'.symm
        have hcoe : G'.coe.Adj ⟨y.1, G'.support_subset_verts y.2⟩ ⟨z, hz⟩ := hadj'
        exact ⟨e.symm ⟨z, hz⟩, (Iso.map_adj_iff e.symm).mpr hcoe⟩⟩
    refine ⟨⟨{
      toFun := fwdC
      invFun := bwdC
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext <| by
        change (e (e.symm ⟨y.1, G'.support_subset_verts y.2⟩)).1 = y.1
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, G'.support_subset_verts y.2⟩)
      map_rel_iff' := fun {a b} ↦ Iso.map_adj_iff e (v := a.1) (w := b.1) }⟩,
      Fintype.card_congr e.symm.toEquiv⟩
  let extendSubgraph (K : G.Subgraph) (I : Finset V) : G.Subgraph :=
    { verts := K.verts ∪ (I : Set V)
      Adj := K.Adj
      adj_sub := K.adj_sub
      edge_vert := fun h ↦ Or.inl (K.edge_vert h)
      symm := K.symm }
  have hext_iso : ∀ (K : G.Subgraph) (_ : Nonempty (H.induce H.support ≃g K.coe))
      (I : Finset V) (_ : Disjoint K.verts (I : Set V)) (_ : #I = k),
      Nonempty (H ≃g (extendSubgraph K I).coe) := by
    intro K ⟨eK⟩ I hdisj hcard
    have hI_card : Fintype.card (H.supportᶜ : Set W) = Fintype.card I := by
      rw [hiso_compl, Fintype.card_coe, hcard]
    let eI : (H.supportᶜ : Set W) ≃ I := Fintype.equivOfCardEq hI_card
    let fwdV (w : W) : (extendSubgraph K I).verts :=
      if hw : w ∈ H.support then ⟨(eK ⟨w, hw⟩).1, Or.inl (eK ⟨w, hw⟩).2⟩
      else ⟨(eI ⟨w, hw⟩).1, Or.inr (eI ⟨w, hw⟩).2⟩
    let bwdV (v : (extendSubgraph K I).verts) : W :=
      if hv : v.1 ∈ K.verts then (eK.symm ⟨v.1, hv⟩).1
      else (eI.symm ⟨v.1, v.2.resolve_left hv⟩).1
    refine ⟨{
      toFun := fwdV
      invFun := bwdV
      left_inv := fun w ↦ by
        dsimp only [fwdV, bwdV]
        split_ifs with hw h1 h2
        · exact congrArg Subtype.val (eK.symm_apply_apply ⟨w, hw⟩)
        · exact absurd (eK ⟨w, hw⟩).2 h1
        · exact absurd h2 (Set.disjoint_right.mp hdisj (eI ⟨w, hw⟩).2)
        · exact congrArg Subtype.val (eI.symm_apply_apply ⟨w, hw⟩)
      right_inv := fun v ↦ by
        apply Subtype.ext
        dsimp only [fwdV, bwdV]
        split_ifs with hv h1 h2
        · change (eK (eK.symm ⟨v.1, hv⟩)).1 = v.1
          exact congrArg Subtype.val (eK.apply_symm_apply ⟨v.1, hv⟩)
        · exact absurd (eK.symm ⟨v.1, hv⟩).2 h1
        · exact absurd h2 (eI.symm ⟨v.1, v.2.resolve_left hv⟩).2
        · change (eI (eI.symm ⟨v.1, v.2.resolve_left hv⟩)).1 = v.1
          exact congrArg Subtype.val (eI.apply_symm_apply ⟨v.1, v.2.resolve_left hv⟩)
      map_rel_iff' := fun {a b} ↦ by
        change K.Adj (fwdV a).1 (fwdV b).1 ↔ H.Adj a b
        dsimp only [fwdV]
        split_ifs with ha hb hb'
        · exact Iso.map_adj_iff eK (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
        · exact ⟨fun hadj ↦ False.elim (Set.disjoint_left.mp hdisj
            (K.edge_vert hadj.symm) (eI ⟨b, hb⟩).2),
            fun hadj ↦ False.elim (hb ⟨a, hadj.symm⟩)⟩
        · exact ⟨fun hadj ↦ False.elim (Set.disjoint_left.mp hdisj
            (K.edge_vert hadj) (eI ⟨a, ha⟩).2),
            fun hadj ↦ False.elim (ha ⟨b, hadj⟩)⟩
        · exact ⟨fun hadj ↦ False.elim (Set.disjoint_left.mp hdisj
            (K.edge_vert hadj) (eI ⟨a, ha⟩).2),
            fun hadj ↦ False.elim (ha ⟨b, hadj⟩)⟩ }⟩
  rw [card_copyCount_eq_natCard, card_copyCount_eq_natCard, mul_comm]
  let CoreType := {K : G.Subgraph // Nonempty (H.induce H.support ≃g K.coe)}
  let IsoSet (K : CoreType) := ((Finset.univ \ K.1.verts.toFinset).powersetCard k)
  have hcard_isoSet : ∀ K : CoreType, Nat.card (IsoSet K) = (Fintype.card V - s).choose k := by
    intro K
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Set.toFinset_card, (hcore_verts K.1 K.2).2]
  let toSub : (Σ K : CoreType, IsoSet K) → {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} :=
    fun ⟨K, I⟩ ↦
      have hdisj : Disjoint K.1.verts (I.1 : Set V) := by
        rw [Set.disjoint_left]
        intro v hvK hvI
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp I.2).1 hvI)).2
          (Set.mem_toFinset.mpr hvK)
      ⟨extendSubgraph K.1 I.1, hext_iso K.1 K.2 I.1 hdisj (Finset.mem_powersetCard.mp I.2).2⟩
  let fromSub : {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} → (Σ K : CoreType, IsoSet K) :=
    fun G' ↦
      let hG' := hcore_iso G'.1 G'.2
      let K : CoreType := ⟨coreOf G'.1, hG'.1⟩
      let I : Finset V := G'.1.verts.toFinset \ G'.1.support.toFinset
      ⟨K, ⟨I, Finset.mem_powersetCard.mpr ⟨by
        intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        exact ⟨Finset.mem_univ v, hv.2⟩, by
        have hsub : G'.1.support.toFinset ⊆ G'.1.verts.toFinset :=
          Set.toFinset_subset_toFinset.mpr G'.1.support_subset_verts
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Set.toFinset_card, hG'.2,
          Set.toFinset_card]
        exact congrArg (Fintype.card W - ·) (hcore_verts K.1 K.2).2⟩⟩⟩
  have hcast_val : ∀ {X Y : CoreType} (hXY : X = Y) (J : IsoSet X),
      (cast (congrArg (fun Z ↦ ↥(IsoSet Z)) hXY) J).1 = J.1 := by
    rintro X _ rfl J; rfl
  let bij : (Σ K : CoreType, IsoSet K) ≃ {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} :=
    { toFun := toSub
      invFun := fromSub
      left_inv := fun ⟨K, I⟩ ↦ by
        have hKsupp : K.1.support = K.1.verts := (hcore_verts K.1 K.2).1
        have hdisj : Disjoint K.1.verts (I.1 : Set V) := by
          rw [Set.disjoint_left]
          intro v hvK hvI
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp I.2).1 hvI)).2
            (Set.mem_toFinset.mpr hvK)
        have hcore_eq : (fromSub (toSub ⟨K, I⟩)).1 = K := Subtype.ext <| by
          ext u v
          · change u ∈ K.1.support ↔ u ∈ K.1.verts
            rw [hKsupp]
          · rfl
        refine Sigma.ext hcore_eq ?_
        apply heq_of_cast_eq (congrArg (fun Z ↦ ↥(IsoSet Z)) hcore_eq)
        apply Subtype.ext
        rw [hcast_val hcore_eq]
        dsimp only [fromSub, toSub]
        ext v
        have hex_supp : (extendSubgraph K.1 I.1).support = K.1.verts := hKsupp
        simp only [Finset.mem_sdiff, Set.mem_toFinset, hex_supp, extendSubgraph, Set.mem_union]
        exact ⟨fun ⟨huv, hnot⟩ ↦ huv.resolve_left hnot,
          fun hvI ↦ ⟨Or.inr hvI, Set.disjoint_right.mp hdisj hvI⟩⟩
      right_inv := fun G' ↦ Subtype.ext <| by
        ext u v
        · change u ∈ G'.1.support ∪ ↑(G'.1.verts.toFinset \ G'.1.support.toFinset) ↔ u ∈ G'.1.verts
          simp only [Finset.coe_sdiff, Set.coe_toFinset]
          exact ⟨fun h ↦ h.elim (fun hs ↦ G'.1.support_subset_verts hs) (fun hd ↦ hd.1),
            fun hv ↦ by by_cases hs : u ∈ G'.1.support; exacts [Or.inl hs, Or.inr ⟨hv, hs⟩]⟩
        · rfl }
  rw [← Nat.card_congr bij, Nat.card_sigma]
  simp_rw [hcard_isoSet, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  rfl

/-! ### 2. Subgraph Indicator Random Variables, Expectations, and Triangle Moments -/

/-- The `0`–`1` indicator observable of a subgraph `G' : (⊤ : SimpleGraph V).Subgraph` appearing
inside a random graph `G : SimpleGraph V`, i.e. `G'.spanningCoe ≤ G`. -/
noncomputable def subgraphInd {V : Type*} (G' : (⊤ : SimpleGraph V).Subgraph)
    (G : SimpleGraph V) : ℝ :=
  ({G : SimpleGraph V | G'.spanningCoe ≤ G}).indicator (1 : SimpleGraph V → ℝ) G

theorem subgraphInd_apply {V : Type*} (G' : (⊤ : SimpleGraph V).Subgraph)
    (G : SimpleGraph V) [Decidable (G'.spanningCoe ≤ G)] :
    subgraphInd G' G = if G'.spanningCoe ≤ G then 1 else 0 := by
  by_cases h : G'.spanningCoe ≤ G <;> simp [subgraphInd, h]

/-- Product of `subgraphInd` over a finite family of subgraphs equals the indicator of the
supremum of their spanning subgraphs. -/
theorem prod_subgraphInd_eq {V α : Type*} (s : Finset α)
    (G' : α → (⊤ : SimpleGraph V).Subgraph) (G : SimpleGraph V) :
    ∏ i ∈ s, subgraphInd (G' i) G =
      ({G : SimpleGraph V | (⨆ i ∈ s, (G' i).spanningCoe) ≤ G}).indicator 1 G := by
  classical
  induction s using Finset.induction with
  | empty => simp [subgraphInd]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ih, Finset.iSup_insert]
    by_cases h1 : (G' a).spanningCoe ≤ G <;> by_cases h2 : (⨆ i ∈ t, (G' i).spanningCoe) ≤ G
    · have h12 : G ∈ {G : SimpleGraph V |
          (G' a).spanningCoe ⊔ ⨆ i ∈ t, (G' i).spanningCoe ≤ G} := sup_le_iff.mpr ⟨h1, h2⟩
      rw [Set.indicator_of_mem h12, Set.indicator_of_mem h2, subgraphInd,
        Set.indicator_of_mem h1]; simp
    · have hnot12 : G ∉ {G : SimpleGraph V |
          (G' a).spanningCoe ⊔ ⨆ i ∈ t, (G' i).spanningCoe ≤ G} :=
        fun h ↦ h2 (sup_le_iff.mp h).2
      rw [Set.indicator_of_notMem hnot12, Set.indicator_of_notMem h2, mul_zero]
    · have hnot12 : G ∉ {G : SimpleGraph V |
          (G' a).spanningCoe ⊔ ⨆ i ∈ t, (G' i).spanningCoe ≤ G} :=
        fun h ↦ h1 (sup_le_iff.mp h).1
      rw [Set.indicator_of_notMem hnot12, subgraphInd, Set.indicator_of_notMem h1, zero_mul]
    · have hnot12 : G ∉ {G : SimpleGraph V |
          (G' a).spanningCoe ⊔ ⨆ i ∈ t, (G' i).spanningCoe ≤ G} :=
        fun h ↦ h1 (sup_le_iff.mp h).1
      rw [Set.indicator_of_notMem hnot12, subgraphInd, Set.indicator_of_notMem h1, zero_mul]

/-- Expectation of a product of `subgraphInd` under `G(V, p)` on a finite vertex type `V`. -/
theorem integral_prod_subgraphInd_binomialRandom {V α : Type*} [Finite V]
    (p : unitInterval) (s : Finset α) (G' : α → (⊤ : SimpleGraph V).Subgraph) :
    ∫ G, (∏ i ∈ s, subgraphInd (G' i) G) ∂G(V, p) =
      (p : ℝ) ^ (⨆ i ∈ s, (G' i).spanningCoe).edgeSet.ncard := by
  simp_rw [prod_subgraphInd_eq]
  rw [integral_indicator_one (Set.toFinite _).measurableSet,
    SimpleGraph.binomialRandom_real_le p (Set.toFinite _)]

/-- Number of edges of `G'.spanningCoe` when `H ≃g G'.coe`. -/
private lemma ncard_edgeSet_spanningCoe_of_iso {V W : Type*}
    {G : SimpleGraph V} {G' : G.Subgraph} {H : SimpleGraph W} (e : H ≃g G'.coe) :
    G'.spanningCoe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have h1 : Nat.card G'.spanningCoe.edgeSet = Nat.card G'.coe.edgeSet := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨Sym2.pmap (fun u hu ↦ (⟨u, hu⟩ : G'.verts)) x.1
            (by
              obtain ⟨e_val, he_val⟩ := x
              induction e_val using Sym2.ind with | _ a b =>
              have hab : G'.Adj a b := G'.spanningCoe.mem_edgeSet.mp he_val
              intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact G'.edge_vert hab
              · exact G'.edge_vert hab.symm),
          by
            obtain ⟨e_val, he_val⟩ := x
            induction e_val using Sym2.ind with | _ a b =>
            exact he_val⟩
        invFun := fun y ↦ ⟨Sym2.map Subtype.val y.1, by
            obtain ⟨e_val, he_val⟩ := y
            induction e_val using Sym2.ind with | _ a b =>
            exact he_val⟩
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨e_val, _⟩ := x
          induction e_val using Sym2.ind with | _ a b => rfl
        right_inv := fun y ↦ Subtype.ext <| by
          obtain ⟨e_val, _⟩ := y
          induction e_val using Sym2.ind with | _ a b => rfl }
  exact h1.trans (Nat.card_congr e.symm.mapEdgeSet)

/-- The subtype of subgraphs of `⊤ : SimpleGraph V` that are isomorphic to `H`. -/
abbrev TopCopy (V : Type*) {W : Type*} (H : SimpleGraph W) :=
  {G' : (⊤ : SimpleGraph V).Subgraph // Nonempty (H ≃g G'.coe)}

/-- Decomposition of `G.copyCount H` on a finite vertex type `V` as the sum of `subgraphInd G'.1 G`
over all copies `G' : TopCopy V H` in the complete graph `⊤`. -/
theorem copyCount_eq_sum_topCopy {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype (TopCopy V H)] :
    (G.copyCount H : ℝ) = ∑ G' : TopCopy V H, subgraphInd G'.1 G := by
  classical
  simp_rw [subgraphInd_apply, Finset.sum_boole]
  congr 1
  rw [card_copyCount_eq_natCard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun G' ↦
        let K : (⊤ : SimpleGraph V).Subgraph :=
          { verts := G'.1.verts
            Adj := G'.1.Adj
            adj_sub := fun h ↦ (G'.1.adj_sub h).ne
            edge_vert := G'.1.edge_vert
            symm := G'.1.symm }
        ⟨⟨K, G'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ G'.1.adj_sub h⟩⟩
      invFun := fun K ↦
        let hK := (Finset.mem_filter.mp K.2).2
        let G' : G.Subgraph :=
          { verts := K.1.1.verts
            Adj := K.1.1.Adj
            adj_sub := fun h ↦ hK h
            edge_vert := K.1.1.edge_vert
            symm := K.1.1.symm }
        ⟨G', K.1.2⟩
      left_inv := fun G' ↦ Subtype.ext (by ext <;> rfl)
      right_inv := fun K ↦ Subtype.ext (Subtype.ext (by ext <;> rfl)) }

/-- Cardinality of `TopCopy V H` on finite vertex types:
`Nat.card (H ≃g H) * Nat.card (TopCopy V H) = (Fintype.card V).descFactorial (Fintype.card W)`. -/
theorem card_iso_mul_card_topCopy {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph W) :
    Nat.card (H ≃g H) * Nat.card (TopCopy V H) =
      (Fintype.card V).descFactorial (Fintype.card W) := by
  rw [← card_copyCount_eq_natCard (⊤ : SimpleGraph V) H,
    ← labelledCopyCount_eq_card_iso_mul_copyCount (⊤ : SimpleGraph V) H]
  classical
  have h1 : (⊤ : SimpleGraph V).labelledCopyCount H = Nat.card (Copy H (⊤ : SimpleGraph V)) := by
    dsimp only [SimpleGraph.labelledCopyCount]
    rw [Nat.card_eq_fintype_card]
    congr 1
    exact Subsingleton.elim _ _
  have h2 : (Fintype.card V).descFactorial (Fintype.card W) = Nat.card (W ↪ V) := by
    rw [← Fintype.card_embedding_eq, Nat.card_eq_fintype_card]
  rw [h1, h2]
  exact Nat.card_congr
    { toFun := fun f ↦ f.toEmbedding
      invFun := fun emb ↦
        ⟨⟨emb, fun {a b} hab ↦ emb.injective.ne hab.ne⟩, emb.injective⟩
      left_inv := fun f ↦ by ext; rfl
      right_inv := fun emb ↦ by ext; rfl }

/-- Exact expected copy count of `H` in `G(V, p)` on any finite vertex type `V`:
`Nat.card (H ≃g H) * E[G.copyCount H] = (|V|)_{|W|} * p ^ e(H)`. -/
theorem card_iso_mul_integral_copyCount_binomialRandom {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    (Nat.card (H ≃g H) : ℝ) * (∫ G, (G.copyCount H : ℝ) ∂G(V, p)) =
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard := by
  classical
  have : Fintype (TopCopy V H) := Fintype.ofFinite _
  simp_rw [copyCount_eq_sum_topCopy _ H]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ G' : TopCopy V H,
      ∫ G, subgraphInd G'.1 G ∂G(V, p) = (p : ℝ) ^ H.edgeSet.ncard := fun G' ↦ by
    obtain ⟨e⟩ := G'.2
    have h1 := integral_prod_subgraphInd_binomialRandom (V := V) p ({G'} : Finset (TopCopy V H))
      (fun X ↦ X.1)
    simp only [Finset.prod_singleton, Finset.iSup_singleton] at h1
    rw [h1, ncard_edgeSet_spanningCoe_of_iso e]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ← Nat.card_eq_fintype_card (α := TopCopy V H), ← Nat.cast_mul, card_iso_mul_card_topCopy]

/-- Exact expected copy count of `H` in `G(V, p)`:
`E[G.copyCount H] = ((|V|)_{|W|} / |Aut(H)|) * p ^ e(H)`. -/
theorem integral_copyCount_binomialRandom {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    ∫ G, (G.copyCount H : ℝ) ∂G(V, p) =
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) / (Nat.card (H ≃g H) : ℝ) *
        (p : ℝ) ^ H.edgeSet.ncard := by
  have hfin : Finite (H ≃g H) :=
    Finite.of_injective (fun e : H ≃g H ↦ (e : W → W)) DFunLike.coe_injective
  have hpos : (0 : ℝ) < Nat.card (H ≃g H) := by
    exact_mod_cast (@Nat.card_pos (H ≃g H) ⟨Iso.refl⟩ hfin)
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm,
    card_iso_mul_integral_copyCount_binomialRandom]

/-! ### 3. Minimum Subgraph Scale $\Phi_H(n, p)$, Variance Bounds, and Triangle Moments -/

/-- Ruciński's minimum subgraph-scale parameter
$\Phi_H(n, p) = \min \{ n^{|S|} p^{e(H[S])} : S \subseteq W,\ e(H[S]) \ge 1 \}$
(taking value `0` if `H` has no edges). -/
noncomputable def minSubgraphScale {W : Type*} [Fintype W]
    (H : SimpleGraph W) (n : ℕ) (p : ℝ) : ℝ := by
  classical exact
    let edgeSets : Finset (Finset W) := Finset.filter
      (fun S : Finset W ↦ 1 ≤ (H.induce (S : Set W)).edgeSet.ncard) Finset.univ
    if h : edgeSets.Nonempty then
      edgeSets.inf' h (fun S ↦ (n : ℝ) ^ #S * p ^ (H.induce (S : Set W)).edgeSet.ncard)
    else 0

theorem minSubgraphScale_le {W : Type*} [Fintype W] (H : SimpleGraph W) (n : ℕ) (p : ℝ)
    {S : Finset W} (hS : 1 ≤ (H.induce (S : Set W)).edgeSet.ncard) :
    minSubgraphScale H n p ≤ (n : ℝ) ^ #S * p ^ (H.induce (S : Set W)).edgeSet.ncard := by
  classical
  dsimp only [minSubgraphScale]
  have hmem : S ∈ Finset.filter
      (fun T : Finset W ↦ 1 ≤ (H.induce (T : Set W)).edgeSet.ncard) Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  rw [dite_eq_left ⟨S, hmem⟩]
  exact Finset.inf'_le _ hmem

theorem exists_eq_minSubgraphScale {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) (n : ℕ) (p : ℝ) :
    ∃ S : Finset W, 1 ≤ (H.induce (S : Set W)).edgeSet.ncard ∧
      (n : ℝ) ^ #S * p ^ (H.induce (S : Set W)).edgeSet.ncard = minSubgraphScale H n p := by
  classical
  have huniv : 1 ≤ (H.induce ((Finset.univ : Finset W) : Set W)).edgeSet.ncard := by
    have hiso : H.induce ((Finset.univ : Finset W) : Set W) ≃g H := by
      rw [Finset.coe_univ]; exact H.induceUnivIso
    have h1 : 1 ≤ H.edgeSet.ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem (edgeSet_nonempty.mpr hH).some_mem)
    rwa [← Nat.card_coe_set_eq, Nat.card_congr hiso.mapEdgeSet, Nat.card_coe_set_eq]
  let edgeSets : Finset (Finset W) := Finset.filter
    (fun T : Finset W ↦ 1 ≤ (H.induce (T : Set W)).edgeSet.ncard) Finset.univ
  have hne : edgeSets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  dsimp only [minSubgraphScale]
  rw [dite_eq_left hne]
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun T ↦ (n : ℝ) ^ #T * p ^ (H.induce (T : Set W)).edgeSet.ncard)
  exact ⟨S, (Finset.mem_filter.mp hS_mem).2, hS_eq.symm⟩

/-- Equivalence between `n * p ^ H.maximalDensity → ∞` and `minSubgraphScale H n p → ∞`
for any graph `H` with at least one edge and `p : ℕ → ℝ` eventually nonnegative. -/
theorem tendsto_minSubgraphScale_atTop_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n) :
    Tendsto (fun n : ℕ ↦ minSubgraphScale H n (p n)) atTop atTop ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ H.maximalDensity) atTop atTop := by
  classical
  have hne_W : Nonempty W := by
    obtain ⟨e, _⟩ := edgeSet_nonempty.mpr hH
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hm_pos : 0 < H.maximalDensity := by
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hH
    have hiso : H.induce ((Finset.univ : Finset W) : Set W) ≃g H := by
      rw [Finset.coe_univ]; exact H.induceUnivIso
    have h1 : 1 ≤ H.edgeSet.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem he)
    have h2 : (H.induce ((Finset.univ : Finset W) : Set W)).edgeSet.ncard = H.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr hiso.mapEdgeSet
    have huniv_pos : 0 < ((H.induce ((Finset.univ : Finset W) : Set W)).edgeSet.ncard : ℝ) := by
      exact_mod_cast (h2 ▸ h1)
    have hcard_pos : (0 : ℝ) < #(Finset.univ : Finset W) :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    exact lt_of_lt_of_le (div_pos huniv_pos hcard_pos)
      (H.ncard_edgeSet_induce_div_le_maximalDensity Finset.univ_nonempty)
  constructor
  · intro hmin
    obtain ⟨S, hS_ne, hS_eq⟩ := H.exists_ncard_edgeSet_induce_div_eq_maximalDensity
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
    have he_pos : 1 ≤ (H.induce (S : Set W)).edgeSet.ncard := by
      by_contra h0; push Not at h0
      have hz : (H.induce (S : Set W)).edgeSet.ncard = 0 := by omega
      rw [hz, Nat.cast_zero, zero_div] at hS_eq
      linarith
    have he_eq : ((H.induce (S : Set W)).edgeSet.ncard : ℝ) = H.maximalDensity * (#S : ℝ) :=
      (div_eq_iff hS_pos.ne').mp hS_eq
    rw [tendsto_atTop_atTop] at hmin ⊢
    intro M
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hp
    obtain ⟨N, hN⟩ := hmin ((max M 1) ^ #S)
    refine ⟨max N N₁, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hpn : 0 ≤ p n := hN₁ n ((le_max_right _ _).trans hn)
    have hle_S := (hN n hnN).trans (minSubgraphScale_le H n (p n) he_pos)
    have hrpow : ((n : ℝ) * (p n) ^ H.maximalDensity) ^ #S =
        (n : ℝ) ^ #S * (p n) ^ (H.induce (S : Set W)).edgeSet.ncard := by
      rw [mul_pow, ← Real.rpow_natCast ((p n) ^ H.maximalDensity) #S, ← Real.rpow_mul hpn,
        ← he_eq, Real.rpow_natCast]
    rw [← hrpow] at hle_S
    have hbase : max M 1 ≤ (n : ℝ) * (p n) ^ H.maximalDensity := by
      by_contra! hlt
      have hpow_lt : ((n : ℝ) * (p n) ^ H.maximalDensity) ^ #S < (max M 1) ^ #S :=
        pow_lt_pow_left₀ hlt (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hpn _))
          hS_ne.card_pos.ne'
      linarith
    exact (le_max_left M 1).trans hbase
  · intro hmax
    let edgeSets : Finset (Finset W) := Finset.filter
      (fun T : Finset W ↦ 1 ≤ (H.induce (T : Set W)).edgeSet.ncard) Finset.univ
    have hall : ∀ S ∈ edgeSets,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ #S * (p n) ^ (H.induce (S : Set W)).edgeSet.ncard)
          atTop atTop := by
      intro S hS
      have he1 : 1 ≤ (H.induce (S : Set W)).edgeSet.ncard := (Finset.mem_filter.mp hS).2
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        subst hemp
        have : IsEmpty ((∅ : Finset W) : Set W) := by simp
        have h0 : (H.induce ((∅ : Finset W) : Set W)).edgeSet = ∅ :=
          Set.eq_empty_of_forall_notMem fun x _ ↦ by
            induction x using Sym2.ind with | _ a _ => exact IsEmpty.false a
        rw [h0, Set.ncard_empty] at he1
        omega
      have he_le : ((H.induce (S : Set W)).edgeSet.ncard : ℝ) ≤ H.maximalDensity * (#S : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr hS_ne.card_pos)).mp
          (H.ncard_edgeSet_induce_div_le_maximalDensity hS_ne)
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hp
      obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hmax (max M 1)
      refine ⟨max (max N₁ N₂) (Nat.ceil (max M 1)), fun n hn ↦ ?_⟩
      have hpn : 0 ≤ p n := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      have hnp : max M 1 ≤ (n : ℝ) * (p n) ^ H.maximalDensity :=
        hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hnM : max M 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
      rcases le_or_gt (p n) 1 with hp1 | hp1
      · have hp_pos : 0 < p n := by
          by_contra hp0
          have hpz : p n = 0 := le_antisymm (not_lt.mp hp0) hpn
          rw [hpz, Real.zero_rpow hm_pos.ne', mul_zero] at hnp
          linarith [le_max_right M 1]
        have hp_rpow : (p n) ^ (H.maximalDensity * #S) ≤
            (p n) ^ (H.induce (S : Set W)).edgeSet.ncard := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 he_le
        have hprod : ((n : ℝ) * (p n) ^ H.maximalDensity) ^ #S ≤
            (n : ℝ) ^ #S * (p n) ^ (H.induce (S : Set W)).edgeSet.ncard := by
          rw [mul_pow, ← Real.rpow_natCast ((p n) ^ H.maximalDensity) #S, ← Real.rpow_mul hpn]
          exact mul_le_mul_of_nonneg_left hp_rpow (pow_nonneg (Nat.cast_nonneg n) #S)
        have h1 : max M 1 ≤ ((n : ℝ) * (p n) ^ H.maximalDensity) ^ #S :=
          hnp.trans (le_self_pow₀ (le_trans (le_max_right M 1) hnp) hS_ne.card_pos.ne')
        exact (le_max_left M 1).trans (h1.trans hprod)
      · have hp_pow : 1 ≤ (p n) ^ (H.induce (S : Set W)).edgeSet.ncard :=
          one_le_pow₀ hp1.le
        have hn_pow : max M 1 ≤ (n : ℝ) ^ #S :=
          hnM.trans (le_self_pow₀ ((le_max_right M 1).trans hnM) hS_ne.card_pos.ne')
        calc M ≤ max M 1 := le_max_left M 1
          _ ≤ (n : ℝ) ^ #S * 1 := by linarith
          _ ≤ (n : ℝ) ^ #S * (p n) ^ (H.induce (S : Set W)).edgeSet.ncard :=
            mul_le_mul_of_nonneg_left hp_pow (pow_nonneg (Nat.cast_nonneg n) #S)
    rw [tendsto_atTop_atTop]
    intro M
    have hev : ∀ᶠ n : ℕ in atTop, ∀ S ∈ edgeSets,
        M ≤ (n : ℝ) ^ #S * (p n) ^ (H.induce (S : Set W)).edgeSet.ncard :=
      eventually_all_finset edgeSets |>.mpr fun S hS ↦
        (tendsto_atTop_atTop.mp (hall S hS) M) |> eventually_atTop.mpr
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨S, hS_pos, hS_eq⟩ := exists_eq_minSubgraphScale hH n (p n)
    rw [← hS_eq]
    exact hN n hn S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_pos⟩)

/-! ### 4. Subgraph Copy-Count Variance Bounds and Triangle Asymptotics -/

/-- Exact covariance of two subgraph indicators under `G(V, p)`:
$\mathrm{Cov}(I_{G_1}, I_{G_2}) = p^{e(G_1 \sqcup G_2)} - p^{e(G_1) + e(G_2)}$, which vanishes
whenever `G₁` and `G₂` are edge-disjoint. -/
theorem cov_subgraphInd_binomialRandom {V : Type*} [Finite V] (p : unitInterval)
    (G₁ G₂ : (⊤ : SimpleGraph V).Subgraph) :
    (∫ G, subgraphInd G₁ G * subgraphInd G₂ G ∂G(V, p)) -
        (∫ G, subgraphInd G₁ G ∂G(V, p)) * (∫ G, subgraphInd G₂ G ∂G(V, p)) =
      (p : ℝ) ^ (G₁.spanningCoe ⊔ G₂.spanningCoe).edgeSet.ncard -
        (p : ℝ) ^ (G₁.spanningCoe.edgeSet.ncard + G₂.spanningCoe.edgeSet.ncard) := by
  have h1 : ∫ G, subgraphInd G₁ G ∂G(V, p) = (p : ℝ) ^ G₁.spanningCoe.edgeSet.ncard := by
    simpa using integral_prod_subgraphInd_binomialRandom p ({0} : Finset (Fin 2))
      (fun i ↦ if i = 0 then G₁ else G₂)
  have h2 : ∫ G, subgraphInd G₂ G ∂G(V, p) = (p : ℝ) ^ G₂.spanningCoe.edgeSet.ncard := by
    simpa using integral_prod_subgraphInd_binomialRandom p ({1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then G₁ else G₂)
  have h12 : ∫ G, subgraphInd G₁ G * subgraphInd G₂ G ∂G(V, p) =
      (p : ℝ) ^ (G₁.spanningCoe ⊔ G₂.spanningCoe).edgeSet.ncard := by
    have h := integral_prod_subgraphInd_binomialRandom p ({0, 1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then G₁ else G₂)
    have hsup : (⨆ i ∈ ({0, 1} : Finset (Fin 2)),
        (if i = 0 then G₁ else G₂).spanningCoe) = G₁.spanningCoe ⊔ G₂.spanningCoe := by
      rw [Finset.iSup_insert, Finset.iSup_singleton]; simp
    have hprod : ∀ G : SimpleGraph V,
        (∏ i ∈ ({0, 1} : Finset (Fin 2)), subgraphInd (if i = 0 then G₁ else G₂) G) =
          subgraphInd G₁ G * subgraphInd G₂ G := fun G ↦ by
      rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]; simp
    simp_rw [hprod, hsup] at h
    exact h
  rw [h12, h1, h2, pow_add]

/-- Every pair of subgraphs satisfies `(G₁.spanningCoe ⊔ G₂.spanningCoe).edgeSet.ncard +
(G₁.spanningCoe ⊓ G₂.spanningCoe).edgeSet.ncard =
G₁.spanningCoe.edgeSet.ncard + G₂.spanningCoe.edgeSet.ncard`. -/
private lemma ncard_edgeSet_sup_add_inf {V : Type*} [Finite V]
    (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).edgeSet.ncard + (G₁ ⊓ G₂).edgeSet.ncard =
      G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_inf]
  exact Set.ncard_union_add_ncard_inter G₁.edgeSet G₂.edgeSet (Set.toFinite _) (Set.toFinite _)

/-- Every pair of subgraphs has nonnegative indicator covariance under `G(V, p)`. -/
theorem cov_subgraphInd_nonneg {V : Type*} [Finite V] (p : unitInterval)
    (G₁ G₂ : (⊤ : SimpleGraph V).Subgraph) :
    0 ≤ (∫ G, subgraphInd G₁ G * subgraphInd G₂ G ∂G(V, p)) -
      (∫ G, subgraphInd G₁ G ∂G(V, p)) * (∫ G, subgraphInd G₂ G ∂G(V, p)) := by
  rw [cov_subgraphInd_binomialRandom, sub_nonneg]
  have hle : (G₁.spanningCoe ⊔ G₂.spanningCoe).edgeSet.ncard ≤
      G₁.spanningCoe.edgeSet.ncard + G₂.spanningCoe.edgeSet.ncard := by
    linarith [ncard_edgeSet_sup_add_inf G₁.spanningCoe G₂.spanningCoe]
  exact pow_le_pow_of_le_one p.2.1 p.2.2 hle

/-- Exact variance expansion of `G.copyCount H` as the sum of indicator covariances over all pairs
`(G₁, G₂) : TopCopy V H × TopCopy V H`. -/
theorem variance_copyCount_eq_sum_cov {V W : Type*} [Fintype V]
    (p : unitInterval) (H : SimpleGraph W) [Fintype (TopCopy V H)] :
    Var[fun G : SimpleGraph V ↦ (G.copyCount H : ℝ); G(V, p)] =
      ∑ G₁ : TopCopy V H, ∑ G₂ : TopCopy V H,
        ((p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
          (p : ℝ) ^ (2 * H.edgeSet.ncard)) := by
  classical
  rw [variance_eq_sub (MemLp.of_discrete)]
  change (∫ G, (G.copyCount H : ℝ) ^ 2 ∂G(V, p)) -
    (∫ G, (G.copyCount H : ℝ) ∂G(V, p)) ^ 2 = _
  simp_rw [copyCount_eq_sum_topCopy _ H]
  have hsq : ∀ G : SimpleGraph V,
      (∑ G' : TopCopy V H, subgraphInd G'.1 G) ^ 2 =
        ∑ G₁ : TopCopy V H, ∑ G₂ : TopCopy V H,
          subgraphInd G₁.1 G * subgraphInd G₂.1 G := fun G ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hmean_sq : (∑ G' : TopCopy V H, ∫ G, subgraphInd G'.1 G ∂G(V, p)) ^ 2 =
      ∑ G₁ : TopCopy V H, ∑ G₂ : TopCopy V H,
        (∫ G, subgraphInd G₁.1 G ∂G(V, p)) * (∫ G, subgraphInd G₂.1 G ∂G(V, p)) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hmean_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G₂ _ ↦ ?_
  obtain ⟨e₁⟩ := G₁.2
  obtain ⟨e₂⟩ := G₂.2
  rw [cov_subgraphInd_binomialRandom, ncard_edgeSet_spanningCoe_of_iso e₁,
    ncard_edgeSet_spanningCoe_of_iso e₂, two_mul]

/-- Exact mean of `G.triangleCount` under `G(Fin n, q)`: `E[X_3] = C(n, 3) * q ^ 3`. -/
theorem integral_triangleCount_binomialRandom (n : ℕ) (q : unitInterval)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    ∫ G, (G.triangleCount : ℝ) ∂G(Fin n, q) = (n.choose 3 : ℝ) * (q : ℝ) ^ 3 := by
  have hcongr : (fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ)) =
      fun G ↦ (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) :=
    funext fun G ↦ by rw [copyCount_completeGraph_three_eq_triangleCount]
  rw [hcongr, integral_copyCount_binomialRandom]
  have faut : Nat.card ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) = 6 := by
    have heqv : ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) ≃ Equiv.Perm (Fin 3) :=
      { toFun := fun e ↦ e.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun e ↦ by ext; rfl
        right_inv := fun σ ↦ by ext; rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have fedge : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    classical
    have hcard := card_edgeFinset_top_eq_card_choose_two (V := Fin 3)
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Fintype.card_fin] at hcard
    exact hcard.trans (by decide)
  have hdesc : (n.descFactorial 3 : ℝ) / 6 = (n.choose 3 : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose n 3
    have h6 : (3 : ℕ).factorial = 6 := by decide
    rw [h6] at hnat
    have hcast : (n.descFactorial 3 : ℝ) = 6 * (n.choose 3 : ℝ) := by exact_mod_cast hnat
    linarith
  simp only [Fintype.card_fin, faut, fedge, Nat.cast_ofNat, hdesc]

/-- Exact variance of `G.triangleCount` under `G(Fin n, q)`:
$\mathrm{Var}(X_3) = \binom{n}{3}(q^3 - q^6) + 12 \binom{n}{4}(q^5 - q^6)$. -/
theorem variance_triangleCount_binomialRandom (n : ℕ) (q : unitInterval)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] :
    Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q)] =
      (n.choose 3 : ℝ) * ((q : ℝ) ^ 3 - (q : ℝ) ^ 6) +
        12 * (n.choose 4 : ℝ) * ((q : ℝ) ^ 5 - (q : ℝ) ^ 6) := by
  let T3 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
  let triEdges (s : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    s.sym2.filter (fun e ↦ ¬ e.IsDiag)
  let triGraph (s : Finset (Fin n)) : SimpleGraph (Fin n) :=
    fromEdgeSet (triEdges s : Set (Sym2 (Fin n)))
  have hcard_triEdges : ∀ u : Finset (Fin n), #(triEdges u) = (#u).choose 2 := by
    intro u
    induction u using Finset.induction with
    | empty =>
      have : triEdges ∅ = ∅ := by ext e; simp [triEdges]
      rw [this]; simp
    | insert a s has ih =>
      have hdisj : Disjoint (triEdges s) (s.image (fun x ↦ s(a, x))) := by
        rw [Finset.disjoint_left]
        intro e he himg
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp himg
        exact has ((Finset.mem_sym2_iff.mp (Finset.mem_filter.mp he).1) a (Sym2.mem_mk_left a x))
      have hunion : triEdges (insert a s) = triEdges s ∪ s.image (fun x ↦ s(a, x)) := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [triEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_sym2_iff, Sym2.mk_isDiag_iff, Finset.mem_insert]
        constructor
        · rintro ⟨hxy, hne⟩
          have hx := hxy x (Sym2.mem_mk_left x y)
          have hy := hxy y (Sym2.mem_mk_right x y)
          rcases hx with rfl | hxs <;> rcases hy with rfl | hys
          · exact absurd rfl hne
          · exact Or.inr ⟨y, hys, rfl⟩
          · exact Or.inr ⟨x, hxs, Sym2.eq_swap⟩
          · exact Or.inl ⟨fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption,
              hne⟩
        · rintro (⟨hxy, hne⟩ | ⟨z, hzs, heq⟩)
          · exact ⟨fun w hw ↦ Or.inr (hxy w hw), hne⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun w hw ↦ by
                rcases Sym2.mem_iff.mp hw with rfl | rfl; exacts [Or.inl rfl, Or.inr hzs],
                fun h ↦ has (h ▸ hzs)⟩
            · exact ⟨fun w hw ↦ by
                rcases Sym2.mem_iff.mp hw with rfl | rfl; exacts [Or.inr hzs, Or.inl rfl],
                fun h ↦ has (h.symm ▸ hzs)⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih,
        Finset.card_image_of_injective s (fun x y h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
        Finset.card_insert_of_notMem has, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have htri_edge : ∀ {s : Finset (Fin n)}, s ∈ T3 →
      (triGraph s).edgeSet = (triEdges s : Set (Sym2 (Fin n))) ∧
        (triGraph s).edgeSet.ncard = 3 := by
    intro s hs
    have hs3 : #s = 3 := (Finset.mem_powersetCard.mp hs).2
    have hdisj : Disjoint (triEdges s : Set (Sym2 (Fin n))) Sym2.diagSet := by
      rw [Set.disjoint_left]; intro e he; exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have hedge_eq : (triGraph s).edgeSet = (triEdges s : Set (Sym2 (Fin n))) := by
      dsimp only [triGraph]; rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    refine ⟨hedge_eq, ?_⟩
    rw [hedge_eq, Set.ncard_coe_finset, hcard_triEdges s, hs3]
    decide
  have hcount : ∀ G : SimpleGraph (Fin n),
      (G.triangleCount : ℝ) =
        ∑ s ∈ T3, ({G' : SimpleGraph (Fin n) | triGraph s ≤ G'}).indicator 1 G := by
    intro G
    have hind_sum : (∑ s ∈ T3, ({G' : SimpleGraph (Fin n) | triGraph s ≤ G'}).indicator
        (1 : SimpleGraph (Fin n) → ℝ) G) = #(G.cliqueFinset 3) := by
      have hite : ∀ s ∈ T3, ({G' : SimpleGraph (Fin n) | triGraph s ≤ G'}).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G = if s ∈ G.cliqueFinset 3 then (1 : ℝ) else 0 := by
        intro s hs
        have hs3 : #s = 3 := (Finset.mem_powersetCard.mp hs).2
        have heqv : triGraph s ≤ G ↔ s ∈ G.cliqueFinset 3 := by
          rw [mem_cliqueFinset_iff, isNClique_iff, and_iff_left hs3,
            ← edgeSet_subset_edgeSet, (htri_edge hs).1]
          simp only [triEdges, Set.subset_def, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_sym2_iff, Sym2.forall, Sym2.mk_isDiag_iff, mem_edgeSet, Set.Pairwise]
          exact ⟨fun h x hx y hy hxy ↦ h x y
              ⟨fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption, hxy⟩,
            fun h x y ⟨hxy, hne⟩ ↦ h (hxy x (Sym2.mem_mk_left x y))
              (hxy y (Sym2.mem_mk_right x y)) hne⟩
        by_cases h : s ∈ G.cliqueFinset 3
        · rw [Set.indicator_of_mem (heqv.mpr h), ite_eq_left h]; rfl
        · rw [Set.indicator_of_notMem (mt heqv.mp h), ite_eq_right h]
      rw [Finset.sum_congr rfl hite, Finset.sum_boole]
      have hfilt : T3.filter (· ∈ G.cliqueFinset 3) = G.cliqueFinset 3 := by
        ext s; simp only [T3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, mem_cliqueFinset_iff, isNClique_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
      rw [hfilt]
    rw [hind_sum, SimpleGraph.triangleCount_def]
  have hvar := ProbabilityTheory.variance_sum_indicator_one_eq (P := G(Fin n, q)) T3
    (A := fun s ↦ {G : SimpleGraph (Fin n) | triGraph s ≤ G})
    (fun _ _ ↦ (Set.toFinite _).measurableSet)
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ)) =
      fun G ↦ ∑ s ∈ T3, ({G' : SimpleGraph (Fin n) | triGraph s ≤ G'}).indicator 1 G :=
    funext hcount
  rw [hfun, hvar]
  have hp_single : ∀ {s}, s ∈ T3 →
      (G(Fin n, q)).real {G | triGraph s ≤ G} = (q : ℝ) ^ 3 := fun hs ↦ by
    rw [SimpleGraph.binomialRandom_real_le q (Set.toFinite _), (htri_edge hs).2]
  have hdiag_sum : (∑ s ∈ T3, (G(Fin n, q)).real {G | triGraph s ≤ G} *
        (1 - (G(Fin n, q)).real {G | triGraph s ≤ G})) =
      (n.choose 3 : ℝ) * ((q : ℝ) ^ 3 - (q : ℝ) ^ 6) := by
    have hcongr : ∀ s ∈ T3, (G(Fin n, q)).real {G | triGraph s ≤ G} *
        (1 - (G(Fin n, q)).real {G | triGraph s ≤ G}) = (q : ℝ) ^ 3 - (q : ℝ) ^ 6 :=
      fun s hs ↦ by rw [hp_single hs]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiag_sum]
  congr 1
  have hoff_pair : ∀ {s t}, s ∈ T3 → t ∈ T3 → t ≠ s →
      (G(Fin n, q)).real ({G | triGraph s ≤ G} ∩ {G | triGraph t ≤ G}) -
        (G(Fin n, q)).real {G | triGraph s ≤ G} * (G(Fin n, q)).real {G | triGraph t ≤ G} =
      if #(s ∩ t) = 2 then (q : ℝ) ^ 5 - (q : ℝ) ^ 6 else 0 := by
    intro s t hs ht hts
    have hinter : ({G : SimpleGraph (Fin n) | triGraph s ≤ G} ∩ {G | triGraph t ≤ G}) =
        {G | triGraph s ⊔ triGraph t ≤ G} := by ext G; simp [sup_le_iff]
    rw [hinter, SimpleGraph.binomialRandom_real_le q (Set.toFinite _),
      hp_single hs, hp_single ht]
    have hs3 : #s = 3 := (Finset.mem_powersetCard.mp hs).2
    have ht3 : #t = 3 := (Finset.mem_powersetCard.mp ht).2
    have hinter_lt3 : #(s ∩ t) < 3 := by
      by_contra hge; push Not at hge
      have heq1 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : s ∩ t ⊆ s) (hs3 ▸ hge)
      have heq2 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right : s ∩ t ⊆ t) (ht3 ▸ hge)
      exact hts (heq2.symm.trans heq1)
    have hedge_inter : ((triGraph s ⊓ triGraph t).edgeSet).ncard = (#(s ∩ t)).choose 2 := by
      rw [SimpleGraph.edgeSet_inf, (htri_edge hs).1, (htri_edge ht).1,
        ← Finset.coe_inter, Set.ncard_coe_finset]
      have hfilt_eq : triEdges s ∩ triEdges t = triEdges (s ∩ t) := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [triEdges, Finset.mem_inter, Finset.mem_filter, Finset.mem_sym2_iff]
        exact ⟨fun ⟨⟨h1, hnd⟩, ⟨h2, _⟩⟩ ↦ ⟨fun z hz ↦ ⟨h1 z hz, h2 z hz⟩, hnd⟩,
          fun ⟨h12, hnd⟩ ↦ ⟨⟨fun z hz ↦ (h12 z hz).1, hnd⟩, ⟨fun z hz ↦ (h12 z hz).2, hnd⟩⟩⟩
      rw [hfilt_eq, hcard_triEdges]
    have hsup_edges := ncard_edgeSet_sup_add_inf (triGraph s) (triGraph t)
    rw [(htri_edge hs).2, (htri_edge ht).2, hedge_inter] at hsup_edges
    by_cases h2 : #(s ∩ t) = 2
    · rw [ite_eq_left h2]; rw [h2, show (2 : ℕ).choose 2 = 1 by decide] at hsup_edges
      have h5 : (triGraph s ⊔ triGraph t).edgeSet.ncard = 5 := by omega
      rw [h5]; ring
    · rw [ite_eq_right h2]
      have hle1 : #(s ∩ t) ≤ 1 := by omega
      have h0 : (#(s ∩ t)).choose 2 = 0 := by interval_cases #(s ∩ t) <;> decide
      rw [h0] at hsup_edges
      have h6 : (triGraph s ⊔ triGraph t).edgeSet.ncard = 6 := by omega
      rw [h6]; ring
  have hsum_inner : ∀ s ∈ T3,
      (∑ j ∈ T3 with j ≠ s,
        ((G(Fin n, q)).real ({G | triGraph s ≤ G} ∩ {G | triGraph j ≤ G}) -
          (G(Fin n, q)).real {G | triGraph s ≤ G} * (G(Fin n, q)).real {G | triGraph j ≤ G})) =
      ((3 * (n - 3) : ℕ) : ℝ) * ((q : ℝ) ^ 5 - (q : ℝ) ^ 6) := by
    intro s hs
    have hs3 : #s = 3 := (Finset.mem_powersetCard.mp hs).2
    have hrew : ∀ t ∈ Finset.filter (fun j ↦ j ≠ s) T3,
        (G(Fin n, q)).real ({G | triGraph s ≤ G} ∩ {G | triGraph t ≤ G}) -
          (G(Fin n, q)).real {G | triGraph s ≤ G} * (G(Fin n, q)).real {G | triGraph t ≤ G} =
        if #(s ∩ t) = 2 then (q : ℝ) ^ 5 - (q : ℝ) ^ 6 else 0 :=
      fun t ht ↦ hoff_pair hs (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcount_t : #(Finset.filter (fun t : Finset (Fin n) ↦ #(s ∩ t) = 2)
        (Finset.filter (fun j ↦ j ≠ s) T3)) = 3 * (n - 3) := by
      have hcard_prod : #(s.powersetCard 2 ×ˢ (Finset.univ \ s)) = 3 * (n - 3) := by
        rw [Finset.card_product, Finset.card_powersetCard, hs3,
          show (3 : ℕ).choose 2 = 3 by decide, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs3]
      rw [← hcard_prod, eq_comm]
      refine Finset.card_bij (fun (p : Finset (Fin n) × Fin n) _ ↦ insert p.2 p.1) ?_ ?_ ?_
      · intro ⟨u, x⟩ hp
        obtain ⟨hu, hx⟩ := Finset.mem_product.mp hp
        obtain ⟨hus, hu2⟩ := Finset.mem_powersetCard.mp hu
        have hxs : x ∉ s := (Finset.mem_sdiff.mp hx).2
        have hxu : x ∉ u := fun h ↦ hxs (hus h)
        have hcard3 : #(insert x u) = 3 := by rw [Finset.card_insert_of_notMem hxu, hu2]
        have hinter_eq : s ∩ insert x u = u := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hzs, hzxu⟩ ↦ hzxu.resolve_left (fun hzx ↦ hxs (hzx ▸ hzs)),
            fun hzu ↦ ⟨hus hzu, Or.inr hzu⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hcard3⟩, fun heq ↦ hxs (heq ▸ Finset.mem_insert_self x u)⟩, ?_⟩
        rw [hinter_eq, hu2]
      · intro ⟨u₁, x₁⟩ hp₁ ⟨u₂, x₂⟩ hp₂ heq
        obtain ⟨hu₁, hx₁⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hu₂, hx₂⟩ := Finset.mem_product.mp hp₂
        have hus₁ := (Finset.mem_powersetCard.mp hu₁).1
        have hus₂ := (Finset.mem_powersetCard.mp hu₂).1
        have hx₁s : x₁ ∉ s := (Finset.mem_sdiff.mp hx₁).2
        have hx₂s : x₂ ∉ s := (Finset.mem_sdiff.mp hx₂).2
        have hu_eq : u₁ = u₂ := by
          have hi : s ∩ insert x₁ u₁ = s ∩ insert x₂ u₂ := congrArg (s ∩ ·) heq
          have h1 : s ∩ insert x₁ u₁ = u₁ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hzs, h⟩ ↦ h.resolve_left (fun hzx ↦ hx₁s (hzx ▸ hzs)),
              fun hzu ↦ ⟨hus₁ hzu, Or.inr hzu⟩⟩
          have h2 : s ∩ insert x₂ u₂ = u₂ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hzs, h⟩ ↦ h.resolve_left (fun hzx ↦ hx₂s (hzx ▸ hzs)),
              fun hzu ↦ ⟨hus₂ hzu, Or.inr hzu⟩⟩
          rwa [h1, h2] at hi
        subst hu_eq
        have hx_eq : x₁ = x₂ := by
          have hmem : x₁ ∈ insert x₂ u₁ := heq ▸ Finset.mem_insert_self x₁ u₁
          exact (Finset.mem_insert.mp hmem).resolve_right (fun h ↦ hx₁s (hus₁ h))
        exact Prod.ext rfl hx_eq
      · intro t ht
        obtain ⟨ht_filt, hinter2⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT3, _⟩ := Finset.mem_filter.mp ht_filt
        have ht3 : #t = 3 := (Finset.mem_powersetCard.mp htT3).2
        have hdiff1 : #(t \ (s ∩ t)) = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, ht3, hinter2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hx_mem : x ∈ t \ (s ∩ t) := hx_eq ▸ Finset.mem_singleton_self x
        have hxt : x ∈ t := (Finset.mem_sdiff.mp hx_mem).1
        have hxs : x ∉ s := fun h ↦ (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_inter.mpr ⟨h, hxt⟩)
        refine ⟨(s ∩ t, x), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_left, hinter2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxs⟩⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxt) (fun h ↦ h.2), fun hzt ↦ ?_⟩
        by_cases hzs : z ∈ s
        · exact Or.inr ⟨hzs, hzt⟩
        · have hz_diff : z ∈ t \ (s ∩ t) :=
            Finset.mem_sdiff.mpr ⟨hzt, fun h ↦ hzs (Finset.mem_inter.mp h).1⟩
          rw [hx_eq, Finset.mem_singleton] at hz_diff
          exact Or.inl hz_diff
    exact_mod_cast hcount_t
  trans (∑ i ∈ T3, ((3 * (n - 3) : ℕ) : ℝ) * ((q : ℝ) ^ 5 - (q : ℝ) ^ 6))
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hsum_inner i hi]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp
  · rw [Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have hident : n.choose 3 * (3 * (n - 3)) = 12 * n.choose 4 := by
      have h4 : n.choose 4 * 4 = n.choose 3 * (n - 3) := Nat.choose_succ_right_eq n 3
      linarith
    exact_mod_cast hident

/-- In the regime `n⁻¹ ≪ q n ≪ n⁻¹/²` (equivalently `n * q n → ∞` and `n * (q n)^2 → 0`),
the variance of `G.triangleCount` under `G(Fin n, q n)` satisfies
`Var(X_3) / ((n^3 * q^3) / 6) → 1`. -/
theorem tendsto_variance_triangleCount_div (q : ℕ → unitInterval)
    [∀ n, ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj]
    (hq_lo : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop atTop)
    (hq_hi : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q n)] /
        ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3 / 6)) atTop (𝓝 1) := by
  have hq_zero : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun n : ℕ ↦ (q n : ℝ) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ sq_nonneg _) ?_ hq_hi
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (q n : ℝ)]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (q n).2.1
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (q n : ℝ) ∧ 4 ≤ n := by
    filter_upwards [(tendsto_atTop_atTop.mp hq_lo 1) |> eventually_atTop.mpr,
      eventually_ge_atTop 4] with n hnq hn4
    refine ⟨?_, hn4⟩
    by_contra hp0
    have hz : (q n : ℝ) = 0 := le_antisymm (not_lt.mp hp0) (q n).2.1
    rw [hz, mul_zero] at hnq; linarith
  have hch3 : ∀ {n : ℕ}, 3 ≤ n →
      (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    intro n hn3
    have hnat := Nat.descFactorial_eq_factorial_mul_choose n 3
    have h6 : (3 : ℕ).factorial = 6 := by decide
    have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      ring
    rw [h6, hdesc] at hnat
    have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = ((6 * n.choose 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    push_cast at hcast
    linarith
  have hch4 : ∀ {n : ℕ}, 4 ≤ n →
      12 * (n.choose 4 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 := by
    intro n hn4
    have hnat := Nat.descFactorial_eq_factorial_mul_choose n 4
    have h24 : (4 : ℕ).factorial = 24 := by decide
    have hdesc : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_one]
      ring
    rw [h24, hdesc] at hnat
    have hcast : ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℝ) = ((24 * n.choose 4 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)] at hcast
    push_cast at hcast
    linarith
  have hpoly1 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.mul h2
  have hterm1 : Tendsto (fun n : ℕ ↦
      (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - (q n : ℝ) ^ 3)) atTop (𝓝 1) := by
    have hq3 : Tendsto (fun n : ℕ ↦ 1 - (q n : ℝ) ^ 3) atTop (𝓝 (1 - 0 ^ 3)) :=
      tendsto_const_nhds.sub (hq_zero.pow 3)
    simpa using hpoly1.mul hq3
  have hterm2 : Tendsto (fun n : ℕ ↦
      3 * ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))) * (1 - 3 / (n : ℝ)) *
        ((n : ℝ) * (q n : ℝ) ^ 2) * (1 - (q n : ℝ))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ 1 - (3 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h1q : Tendsto (fun n : ℕ ↦ 1 - (q n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hq_zero
    have hprod := (((tendsto_const_nhds (x := (3 : ℝ))).mul hpoly1).mul h3).mul hq_hi |>.mul h1q
    simpa using hprod
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - (q n : ℝ) ^ 3) +
      3 * ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))) * (1 - 3 / (n : ℝ)) *
        ((n : ℝ) * (q n : ℝ) ^ 2) * (1 - (q n : ℝ))) atTop (𝓝 1) := by
    simpa using hterm1.add hterm2
  refine hsum_lim.congr' ?_
  filter_upwards [hev_pos] with n ⟨hq_pos, hn4⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [variance_triangleCount_binomialRandom, hch3 (by omega), hch4 hn4]
  field_simp [hn_pos.ne', hq_pos.ne']
  ring

/-- Asymptotic order `Var(X_3) = Θ(n^3 q^3)` under `n⁻¹ ≪ q n ≪ n⁻¹/²`. -/
theorem isTheta_variance_triangleCount (q : ℕ → unitInterval)
    [∀ n, ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj]
    (hq_lo : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop atTop)
    (hq_hi : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) ^ 2) atTop (𝓝 0)) :
    (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q n)]) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
  have hlim := tendsto_variance_triangleCount_div q hq_lo hq_hi
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
    filter_upwards [(tendsto_atTop_atTop.mp hq_lo 1) |> eventually_atTop.mpr,
      eventually_ge_atTop 1] with n hnq hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hq_pos : 0 < (q n : ℝ) := by
      by_contra hp0
      have hz : (q n : ℝ) = 0 := le_antisymm (not_lt.mp hp0) (q n).2.1
      rw [hz, mul_zero] at hnq; linarith
    positivity
  have hbounds := (tendsto_order.mp hlim)
  have hlo := hbounds.1 (1 / 2) (by norm_num)
  have hhi := hbounds.2 (3 / 2) (by norm_num)
  refine ⟨IsBigO.of_bound (1 / 4) ?_, IsBigO.of_bound 12 ?_⟩
  · filter_upwards [hhi, hev_pos] with n hhi_n hpos_n
    have hv_nn : 0 ≤ Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q n)] :=
      variance_nonneg _ _
    rw [Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg hpos_n.le]
    have hdiv := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 / 6)).mp hhi_n
    linarith
  · filter_upwards [hlo, hev_pos] with n hlo_n hpos_n
    have hv_nn : 0 ≤ Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q n)] :=
      variance_nonneg _ _
    rw [Real.norm_of_nonneg hpos_n.le, Real.norm_of_nonneg hv_nn]
    have hdiv := (lt_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 / 6)).mp hlo_n
    linarith

end Papers.arxiv_2405_13914
