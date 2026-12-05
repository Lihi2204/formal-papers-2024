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

public import Papers.arxiv_2405_13914.SubgraphCentralLimit
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Disjoint-Edge Cumulant Vanishing and Necessity in Ruciński's Subgraph CLT

This module establishes disjoint-edge indicator moment factorization, joint cumulant vanishing for
edge-disconnected subgraph families, variance upper and lower bounds for `G.copyCount H`, and the
necessity direction (`rucinski_clt_necessity`) of Ruciński's 1988 subgraph central limit theorem
(Theorem 5.1 `\label{lem:Rucinski}` in Section 5 of `arXiv:2405.13914v1`).

## Main declarations

- `Papers.«arxiv-2405.13914».jointMomentSetFun_subgraphInd_union_of_disjoint`,
  `Papers.«arxiv-2405.13914».jointCumulant_subgraphInd_eq_zero_of_disjoint_edgeSet`: disjoint-edge
  indicator moment factorization and cumulant vanishing under `G(V, p)`.
- `Papers.«arxiv-2405.13914».variance_copyCount_le_div_minSubgraphScale`,
  `Papers.«arxiv-2405.13914».variance_copyCount_ge_of_induce`: subgraph-count variance upper and
  lower bounds controlled by `minSubgraphScale`.
- `Papers.«arxiv-2405.13914».rucinski_clt_necessity`: necessity direction of Ruciński's subgraph
  central limit theorem for `H ≠ ⊥`.

## Source correspondence

Corresponds to Section 5 (Theorem 5.1 `\label{lem:Rucinski}`) of `arXiv:2405.13914v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Disjoint-Edge Factorization of Subgraph Indicator Moments and Cumulant Vanishing -/

/-- When two sets of subgraph indices `M, N : Finset α` have edge-disjoint spanning unions, the
joint indicator expectation factorizes:
`E[∏ i ∈ I ∪ J, I_i] = E[∏ i ∈ I, I_i] * E[∏ j ∈ J, I_j]` for all `I ⊆ M` and `J ⊆ N`. -/
theorem jointMomentSetFun_subgraphInd_union_of_disjoint {V α : Type*} [Finite V]
    [DecidableEq α] (p : unitInterval) (G' : α → (⊤ : SimpleGraph V).Subgraph)
    {M N : Finset α}
    (hdisj : Disjoint
      (⨆ i ∈ M, (G' i).spanningCoe).edgeSet
      (⨆ j ∈ N, (G' j).spanningCoe).edgeSet)
    {I J : Finset α} (hI : I ⊆ M) (hJ : J ⊆ N) :
    jointMomentSetFun (fun i : α ↦ subgraphInd (G' i)) G(V, p) (I ∪ J) =
      jointMomentSetFun (fun i : α ↦ subgraphInd (G' i)) G(V, p) I *
        jointMomentSetFun (fun i : α ↦ subgraphInd (G' i)) G(V, p) J := by
  simp only [jointMomentSetFun_def, integral_prod_subgraphInd_binomialRandom]
  rw [← pow_add, Finset.iSup_union]
  congr 1
  have hdisj_IJ : Disjoint
      (⨆ i ∈ I, (G' i).spanningCoe).edgeSet
      (⨆ j ∈ J, (G' j).spanningCoe).edgeSet := by
    refine hdisj.mono ?_ ?_
    · exact edgeSet_subset_edgeSet.mpr (iSup_le fun i ↦ iSup_le fun hi ↦
        le_iSup₂_of_le i (hI hi) le_rfl)
    · exact edgeSet_subset_edgeSet.mpr (iSup_le fun j ↦ iSup_le fun hj ↦
        le_iSup₂_of_le j (hJ hj) le_rfl)
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_eq hdisj_IJ (Set.toFinite _) (Set.toFinite _)

/-- **Björklund–Gorodnik / Janson cumulant vanishing for edge-disconnected subgraph families**: if
a nonempty index set `S : Finset α` admits a nontrivial bipartition `S = M ∪ N` whose spanning
edge sets are disjoint, then `jointCumulant S (fun i ↦ subgraphInd (G' i)) G(V, p) = 0`. -/
theorem jointCumulant_subgraphInd_eq_zero_of_disjoint_edgeSet {V α : Type*} [Finite V]
    [DecidableEq α] (p : unitInterval) (G' : α → (⊤ : SimpleGraph V).Subgraph)
    {S M N : Finset α} (hMN : Disjoint M N) (hM : M.Nonempty) (hN : N.Nonempty)
    (hS : M ∪ N = S)
    (hdisj : Disjoint
      (⨆ i ∈ M, (G' i).spanningCoe).edgeSet
      (⨆ j ∈ N, (G' j).spanningCoe).edgeSet) :
    jointCumulant S (fun i : α ↦ subgraphInd (G' i)) G(V, p) = 0 := by
  rw [jointCumulant_def]
  exact setCumulant_eq_zero_of_mul_disjoint hMN hM hN hS fun I hI J hJ ↦
    jointMomentSetFun_subgraphInd_union_of_disjoint p G' hdisj hI hJ

/-! ### 2. Variance Bounds and Necessity Direction of Ruciński's Subgraph Central Limit Theorem -/

/-- Every `G' : TopCopy V H` has `G'.1.spanningCoe.edgeSet.ncard = H.edgeSet.ncard` and
`G'.1.verts.ncard = Nat.card W`. -/
private lemma ncard_edgeSet_and_verts_topCopy {V W : Type*} {H : SimpleGraph W}
    (G' : TopCopy V H) :
    G'.1.spanningCoe.edgeSet.ncard = H.edgeSet.ncard ∧
      G'.1.verts.ncard = Nat.card W := by
  obtain ⟨e⟩ := G'.2
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have h1 : Nat.card G'.1.spanningCoe.edgeSet = Nat.card G'.1.coe.edgeSet := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨Sym2.pmap (fun u hu ↦ (⟨u, hu⟩ : G'.1.verts)) x.1
              (by
                obtain ⟨e_val, he_val⟩ := x
                induction e_val using Sym2.ind with | _ a b =>
                have hab : G'.1.Adj a b := G'.1.spanningCoe.mem_edgeSet.mp he_val
                intro z hz
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact G'.1.edge_vert hab
                · exact G'.1.edge_vert hab.symm),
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
  · rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr e.toEquiv.symm

/-- For any two copies `G₁, G₂ : TopCopy V H` sharing at least one edge, there exists `S : Finset W`
with `1 ≤ (H.induce (S : Set W)).edgeSet.ncard`,
`(G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤ (H.induce (S : Set W)).edgeSet.ncard`,
and `#S = (G₁.1.verts ∩ G₂.1.verts).ncard`. -/
private lemma exists_induce_of_inter_edgeSet_pos {V W : Type*} [Finite W]
    {H : SimpleGraph W} {G₁ G₂ : TopCopy V H}
    (he : 1 ≤ (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard) :
    ∃ S : Finset W, 1 ≤ (H.induce (S : Set W)).edgeSet.ncard ∧
      (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤
        (H.induce (S : Set W)).edgeSet.ncard ∧
      #S = (G₁.1.verts ∩ G₂.1.verts).ncard := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨φ⟩ := G₁.2
  let S : Finset W := Finset.univ.filter (fun w : W ↦ (φ w).1 ∈ G₂.1.verts)
  have hS_card : #S = (G₁.1.verts ∩ G₂.1.verts).ncard := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨(φ w.1).1, ⟨(φ w.1).2, (Finset.mem_filter.mp w.2).2⟩⟩
        invFun := fun v ↦ ⟨φ.symm ⟨v.1, v.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [φ.apply_symm_apply]; exact v.2.2⟩⟩
        left_inv := fun w ↦ Subtype.ext (φ.symm_apply_apply w.1)
        right_inv := fun v ↦ Subtype.ext <| by
          change (φ (φ.symm ⟨v.1, v.2.1⟩)).1 = v.1
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨v.1, v.2.1⟩) }
  have hle_edge : (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤
      (H.induce (S : Set W)).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have : Finite (H.induce (S : Set W)).edgeSet := Set.toFinite _
    refine Nat.card_le_card_of_injective
      (fun e ↦ by
        rcases e with ⟨e_val, he_mem⟩
        rw [SimpleGraph.edgeSet_inf] at he_mem
        exact ⟨Sym2.pmap
          (fun (v : V) (hv : v ∈ G₁.1.verts ∧ v ∈ G₂.1.verts) ↦
            (⟨φ.symm ⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [φ.apply_symm_apply]; exact hv.2⟩)⟩ : (S : Set W)))
          e_val
          (fun v hv ↦ by
            have hv1 : v ∈ G₁.1.verts := by
              have hmem1 := he_mem.1
              induction e_val using Sym2.ind with | _ a b =>
              rw [mem_edgeSet, Subgraph.spanningCoe_adj] at hmem1
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact G₁.1.edge_vert hmem1
              · exact G₁.1.edge_vert hmem1.symm
            have hv2 : v ∈ G₂.1.verts := by
              have hmem2 := he_mem.2
              induction e_val using Sym2.ind with | _ a b =>
              rw [mem_edgeSet, Subgraph.spanningCoe_adj] at hmem2
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact G₂.1.edge_vert hmem2
              · exact G₂.1.edge_vert hmem2.symm
            exact ⟨hv1, hv2⟩),
          by
            induction e_val using Sym2.ind with | _ a b =>
            have h1 := he_mem.1; have h2 := he_mem.2
            rw [mem_edgeSet, Subgraph.spanningCoe_adj] at h1 h2
            simp only [Sym2.pmap_pair, mem_edgeSet, induce_adj]
            exact φ.symm.map_rel_iff.mpr h1⟩)
      (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ by
        have hsym := Subtype.ext_iff.mp h
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Sym2.pmap_pair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk, Subtype.ext_iff, EmbeddingLike.apply_eq_iff_eq] at hsym
        exact Subtype.ext (Sym2.eq.mpr (by simpa [Sym2.rel_iff'] using hsym)))
  exact ⟨S, he.trans hle_edge, hle_edge, hS_card⟩

/-- Weighted pair-overlap bound for topological copies of `H` in `⊤ : SimpleGraph V`. -/
private lemma sum_pow_ncard_inter_topCopy_le {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [Fintype (TopCopy V H)] :
    (∑ G₁ : TopCopy V H, ∑ G₂ : TopCopy V H,
      (Fintype.card V : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard) ≤
    ((Fintype.card W + 1 : ℝ) ^ Fintype.card W) *
      (Fintype.card V : ℝ) ^ (2 * Fintype.card W) := by
  classical
  let k := Fintype.card W
  let n := Fintype.card V
  rcases eq_or_ne n 0 with hn0 | hn_pos
  · rcases eq_or_ne k 0 with hk0 | hk_pos
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hk0
      have hsub : Subsingleton (TopCopy V H) := by
        refine ⟨fun ⟨G₁, _⟩ ⟨G₂, _⟩ ↦ Subtype.ext ?_⟩
        refine Subgraph.ext ?_ ?_
        · ext v; exact (IsEmpty.false v).elim
        · ext x; exact (IsEmpty.false x).elim
      have hcard_le : Fintype.card (TopCopy V H) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hinter0 : ∀ G₁ G₂ : TopCopy V H, (G₁.1.verts ∩ G₂.1.verts).ncard = 0 := fun G₁ G₂ ↦ by
        have hemp : G₁.1.verts ∩ G₂.1.verts = ∅ :=
          Set.eq_empty_of_forall_notMem fun x _ ↦ IsEmpty.false x
        rw [hemp, Set.ncard_empty]
      simp_rw [hinter0, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [show Fintype.card W = 0 from hk0, mul_zero, pow_zero, pow_zero, one_mul]
      have hc : (Fintype.card (TopCopy V H) : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (TopCopy V H))]
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have hne_W : Nonempty W := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hk_pos)
      have : IsEmpty (TopCopy V H) := ⟨fun ⟨_, ⟨e⟩⟩ ↦ IsEmpty.false (e hne_W.some).1⟩
      simp [Finset.univ_eq_empty]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn_pos
    let toMap (G' : TopCopy V H) : W → V := fun w ↦ (G'.2.some w).1
    have htoMap_inj : Function.Injective toMap := by
      intro G₁ G₂ hfg
      have heq_fun : ∀ w : W, (G₁.2.some w).1 = (G₂.2.some w).1 := congrFun hfg
      refine Subtype.ext ?_
      have hverts : G₁.1.verts = G₂.1.verts := by
        ext v; constructor <;> intro hv
        · have hw := G₁.2.some.apply_symm_apply ⟨v, hv⟩
          have hv_eq : v = (G₂.2.some (G₁.2.some.symm ⟨v, hv⟩)).1 := by
            rw [← heq_fun]; exact (Subtype.ext_iff.mp hw).symm
          rw [hv_eq]; exact (G₂.2.some _).2
        · have hw := G₂.2.some.apply_symm_apply ⟨v, hv⟩
          have hv_eq : v = (G₁.2.some (G₂.2.some.symm ⟨v, hv⟩)).1 := by
            rw [heq_fun]; exact (Subtype.ext_iff.mp hw).symm
          rw [hv_eq]; exact (G₁.2.some _).2
      refine Subgraph.ext hverts ?_
      ext x y
      constructor <;> intro hadj
      · have hx1 : x ∈ G₁.1.verts := G₁.1.edge_vert hadj
        have hy1 : y ∈ G₁.1.verts := G₁.1.edge_vert hadj.symm
        have hadj_H : H.Adj (G₁.2.some.symm ⟨x, hx1⟩) (G₁.2.some.symm ⟨y, hy1⟩) :=
          G₁.2.some.symm.map_rel_iff.mpr hadj
        have hadj2 := G₂.2.some.map_rel_iff.mpr hadj_H
        have hx_eq : (G₂.2.some (G₁.2.some.symm ⟨x, hx1⟩)).1 = x := by
          rw [← heq_fun]; exact Subtype.ext_iff.mp (G₁.2.some.apply_symm_apply ⟨x, hx1⟩)
        have hy_eq : (G₂.2.some (G₁.2.some.symm ⟨y, hy1⟩)).1 = y := by
          rw [← heq_fun]; exact Subtype.ext_iff.mp (G₁.2.some.apply_symm_apply ⟨y, hy1⟩)
        have hcoe2 : G₂.1.Adj (G₂.2.some (G₁.2.some.symm ⟨x, hx1⟩)).1
            (G₂.2.some (G₁.2.some.symm ⟨y, hy1⟩)).1 := hadj2
        rwa [hx_eq, hy_eq] at hcoe2
      · have hx2 : x ∈ G₂.1.verts := G₂.1.edge_vert hadj
        have hy2 : y ∈ G₂.1.verts := G₂.1.edge_vert hadj.symm
        have hadj_H : H.Adj (G₂.2.some.symm ⟨x, hx2⟩) (G₂.2.some.symm ⟨y, hy2⟩) :=
          G₂.2.some.symm.map_rel_iff.mpr hadj
        have hadj1 := G₁.2.some.map_rel_iff.mpr hadj_H
        have hx_eq : (G₁.2.some (G₂.2.some.symm ⟨x, hx2⟩)).1 = x := by
          rw [heq_fun]; exact Subtype.ext_iff.mp (G₂.2.some.apply_symm_apply ⟨x, hx2⟩)
        have hy_eq : (G₁.2.some (G₂.2.some.symm ⟨y, hy2⟩)).1 = y := by
          rw [heq_fun]; exact Subtype.ext_iff.mp (G₂.2.some.apply_symm_apply ⟨y, hy2⟩)
        have hcoe1 : G₁.1.Adj (G₁.2.some (G₂.2.some.symm ⟨x, hx2⟩)).1
            (G₁.2.some (G₂.2.some.symm ⟨y, hy2⟩)).1 := hadj1
        rwa [hx_eq, hy_eq] at hcoe1
    have hinter_le : ∀ G₁ G₂ : TopCopy V H,
        (G₁.1.verts ∩ G₂.1.verts).ncard ≤
          #(Finset.univ.filter (fun w : W ↦ toMap G₂ w ∈ G₁.1.verts)) := by
      intro G₁ G₂
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      have : Finite ↥(Finset.univ.filter (fun w : W ↦ toMap G₂ w ∈ G₁.1.verts) : Set W) :=
        Set.toFinite _
      refine Nat.card_le_card_of_injective
        (fun v ↦ ⟨G₂.2.some.symm ⟨v.1, v.2.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            dsimp only [toMap]
            rw [G₂.2.some.apply_symm_apply ⟨v.1, v.2.2⟩]
            exact v.2.1⟩)⟩)
        (fun v₁ v₂ h ↦ by
          have hinj : (⟨v₁.1, v₁.2.2⟩ : G₂.1.verts) = ⟨v₂.1, v₂.2.2⟩ :=
            G₂.2.some.symm.injective (Subtype.ext_iff.mp h)
          exact Subtype.ext (congrArg (fun x : G₂.1.verts ↦ x.1) hinj))
    have hinner_le : ∀ G₁ : TopCopy V H,
        (∑ G₂ : TopCopy V H, (n : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard) ≤
          ((k + 1 : ℝ) * n) ^ k := by
      intro G₁
      have h1 : (∑ G₂ : TopCopy V H, (n : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard) ≤
          ∑ G₂ : TopCopy V H,
            (n : ℝ) ^ #(Finset.univ.filter (fun w : W ↦ toMap G₂ w ∈ G₁.1.verts)) :=
        Finset.sum_le_sum fun G₂ _ ↦ pow_le_pow_right₀ hn1 (hinter_le G₁ G₂)
      have h2 : (∑ G₂ : TopCopy V H,
            (n : ℝ) ^ #(Finset.univ.filter (fun w : W ↦ toMap G₂ w ∈ G₁.1.verts))) ≤
          ∑ g : W → V, (n : ℝ) ^ #(Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts)) := by
        rw [← Finset.sum_image (f := fun g : W → V ↦
          (n : ℝ) ^ #(Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts)))
          (fun _ _ _ _ h ↦ htoMap_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      have h3 : (∑ g : W → V, (n : ℝ) ^ #(Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts))) =
          ∏ _w : W, (∑ v : V, if v ∈ G₁.1.verts then (n : ℝ) else 1) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hprod : (∏ w : W, if g w ∈ G₁.1.verts then (n : ℝ) else 1) =
            ∏ w ∈ Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts), (n : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : W ↦ g w ∈ G₁.1.verts)]
          have hp1 : (∏ w ∈ Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts),
              if g w ∈ G₁.1.verts then (n : ℝ) else 1) =
              ∏ w ∈ Finset.univ.filter (fun w : W ↦ g w ∈ G₁.1.verts), (n : ℝ) :=
            Finset.prod_congr rfl fun w hw ↦ ite_eq_left (Finset.mem_filter.mp hw).2
          have hp2 : (∏ w ∈ Finset.univ.filter (fun w : W ↦ ¬ g w ∈ G₁.1.verts),
              if g w ∈ G₁.1.verts then (n : ℝ) else 1) = 1 :=
            Finset.prod_eq_one fun w hw ↦ ite_eq_right (Finset.mem_filter.mp hw).2
          rw [hp1, hp2, mul_one]
        rw [hprod, Finset.prod_const]
      have hsum_v : (∑ v : V, if v ∈ G₁.1.verts then (n : ℝ) else 1) ≤ (k + 1 : ℝ) * n := by
        have hv_card : #(Finset.univ.filter (fun v : V ↦ v ∈ G₁.1.verts)) = k := by
          have hc := (ncard_edgeSet_and_verts_topCopy G₁).2
          rw [Nat.card_eq_fintype_card] at hc
          rw [← Set.ncard_coe_finset]
          have hset : ((Finset.univ.filter (fun v : V ↦ v ∈ G₁.1.verts) : Finset V) : Set V) =
              G₁.1.verts := by ext v; simp
          rw [hset]
          exact hc
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v ∈ G₁.1.verts)]
        have hs1 : (∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ G₁.1.verts),
            if v ∈ G₁.1.verts then (n : ℝ) else 1) = (k : ℝ) * n := by
          rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left (Finset.mem_filter.mp hv).2,
            Finset.sum_const, hv_card, nsmul_eq_mul]
        have hs2 : (∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ v ∈ G₁.1.verts),
            if v ∈ G₁.1.verts then (n : ℝ) else 1) ≤ n := by
          rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_filter.mp hv).2,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_le_univ _)
        linarith
      refine h1.trans (h2.trans ?_)
      rw [h3, Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) hsum_v k
    have hcard_top : (Fintype.card (TopCopy V H) : ℝ) ≤ (n : ℝ) ^ k := by
      have hle_nat : Fintype.card (TopCopy V H) ≤ Fintype.card (W → V) :=
        Fintype.card_le_of_injective toMap htoMap_inj
      rw [Fintype.card_fun] at hle_nat
      exact_mod_cast hle_nat
    calc (∑ G₁ : TopCopy V H, ∑ G₂ : TopCopy V H, (n : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard)
        ≤ ∑ _G₁ : TopCopy V H, ((k + 1 : ℝ) * n) ^ k :=
          Finset.sum_le_sum fun G₁ _ ↦ hinner_le G₁
      _ = (Fintype.card (TopCopy V H) : ℝ) * ((k + 1 : ℝ) * n) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ k * ((k + 1 : ℝ) * n) ^ k :=
          mul_le_mul_of_nonneg_right hcard_top (by positivity)
      _ = ((k + 1 : ℝ) ^ k) * (n : ℝ) ^ (2 * k) := by
          rw [mul_pow, two_mul, pow_add]; ring

/-- **Ruciński's variance upper bound**: for any graph `H : SimpleGraph W` with `H ≠ ⊥`,
there exists a constant `C_H > 0` depending only on `H` such that for all `n : ℕ` and
`p : unitInterval` with `0 < minSubgraphScale H n p`, `Var[copyCount H; G(Fin n, p)]` is bounded by
`C_H * ((n : ℝ) ^ |W| * p ^ e(H)) ^ 2 * (1 - p) / minSubgraphScale H n p`. -/
theorem variance_copyCount_le_div_minSubgraphScale {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : unitInterval), 0 < minSubgraphScale H n (p : ℝ) →
      Var[fun G : SimpleGraph (Fin n) ↦ (G.copyCount H : ℝ); G(Fin n, p)] ≤
        C * ((n : ℝ) ^ Fintype.card W * (p : ℝ) ^ H.edgeSet.ncard) ^ 2 *
          (1 - (p : ℝ)) / minSubgraphScale H n (p : ℝ) := by
  classical
  let k := Fintype.card W
  let eH := H.edgeSet.ncard
  have heH_pos : 1 ≤ eH :=
    Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem (edgeSet_nonempty.mpr hH).some_mem)
  refine ⟨(eH : ℝ) * ((k + 1 : ℝ) ^ k), by positivity, fun n p hΦ_pos ↦ ?_⟩
  let _ : Fintype (TopCopy (Fin n) H) := Fintype.ofFinite _
  rw [variance_copyCount_eq_sum_cov p H]
  have hsingle_pair : ∀ (G₁ G₂ : TopCopy (Fin n) H),
      (p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
        (p : ℝ) ^ (2 * eH) ≤
      ((eH : ℝ) * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * eH) / minSubgraphScale H n (p : ℝ)) *
        (n : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard := by
    intro G₁ G₂
    have h1_edges := (ncard_edgeSet_and_verts_topCopy G₁).1
    have h2_edges := (ncard_edgeSet_and_verts_topCopy G₂).1
    have hsup_inf : (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard +
        (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard = 2 * eH := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_inf,
        Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _),
        h1_edges, h2_edges, two_mul]
    by_cases he : 1 ≤ (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard
    · obtain ⟨S, hS_e1, hle_eS, hS_card⟩ := exists_induce_of_inter_edgeSet_pos he
      set ei := (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard
      have hei_le_eH : ei ≤ eH := by
        change (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤ H.edgeSet.ncard
        rw [← h1_edges, SimpleGraph.edgeSet_inf]
        exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      have heS_le_eH : (H.induce (S : Set W)).edgeSet.ncard ≤ eH := by
        change (H.induce (S : Set W)).edgeSet.ncard ≤ H.edgeSet.ncard
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        have : Finite H.edgeSet := Set.toFinite _
        refine Nat.card_le_card_of_injective
          (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨ev, hev⟩
            induction ev using Sym2.ind with | _ a b =>
            exact hev⟩)
          (fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ Subtype.ext <|
            Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
      have hsup_eq : (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard = 2 * eH - ei := by omega
      have hpow_diff : (p : ℝ) ^ (2 * eH - ei) - (p : ℝ) ^ (2 * eH) ≤
          (eH : ℝ) * (1 - (p : ℝ)) *
            (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) := by
        have hsplit : (p : ℝ) ^ (2 * eH) = (p : ℝ) ^ (2 * eH - ei) * (p : ℝ) ^ ei := by
          rw [← pow_add]; congr 1; omega
        have h1_sub_pow : 1 - (p : ℝ) ^ ei ≤ (ei : ℝ) * (1 - (p : ℝ)) := by
          have hp0 : 0 ≤ (p : ℝ) := p.2.1
          have hp1 : (p : ℝ) ≤ 1 := p.2.2
          clear * - hp0 hp1
          induction ei with
          | zero => simp
          | succ m ih =>
            have hstep : 1 - (p : ℝ) ^ (m + 1) =
                (1 - (p : ℝ)) + (p : ℝ) * (1 - (p : ℝ) ^ m) := by ring
            rw [hstep, Nat.cast_succ]
            have hpm : (p : ℝ) * (1 - (p : ℝ) ^ m) ≤ 1 * ((m : ℝ) * (1 - (p : ℝ))) :=
              mul_le_mul hp1 ih (sub_nonneg.mpr (pow_le_one₀ hp0 hp1)) zero_le_one
            linarith
        have hle1 : (p : ℝ) ^ (2 * eH - ei) - (p : ℝ) ^ (2 * eH) ≤
            (p : ℝ) ^ (2 * eH - ei) * ((eH : ℝ) * (1 - (p : ℝ))) := by
          rw [hsplit, ← mul_one_sub]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.2.1 _)
          exact h1_sub_pow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hei_le_eH)
            (sub_nonneg.mpr p.2.2))
        refine hle1.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.2.2))
        exact pow_le_pow_of_le_one p.2.1 p.2.2 (by omega)
      have hΦ_le := minSubgraphScale_le H n (p : ℝ) hS_e1
      rw [hsup_eq]
      refine hpow_diff.trans ?_
      rw [← hS_card, div_mul_eq_mul_div, le_div_iff₀ hΦ_pos]
      have hmul_Φ : (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
          minSubgraphScale H n (p : ℝ) ≤ (p : ℝ) ^ (2 * eH) * (n : ℝ) ^ #S := by
        calc (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
              minSubgraphScale H n (p : ℝ)
            ≤ (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
              ((n : ℝ) ^ #S * (p : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard) :=
                mul_le_mul_of_nonneg_left hΦ_le (pow_nonneg p.2.1 _)
          _ = (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard +
                (H.induce (S : Set W)).edgeSet.ncard) * (n : ℝ) ^ #S := by
                rw [pow_add]; ring
          _ = (p : ℝ) ^ (2 * eH) * (n : ℝ) ^ #S := by
                congr 2; omega
      have hc_nn : 0 ≤ (eH : ℝ) * (1 - (p : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.2.2)
      calc (eH : ℝ) * (1 - (p : ℝ)) *
            (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
            minSubgraphScale H n (p : ℝ)
          = ((eH : ℝ) * (1 - (p : ℝ))) *
            ((p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
              minSubgraphScale H n (p : ℝ)) := by ring
        _ ≤ ((eH : ℝ) * (1 - (p : ℝ))) * ((p : ℝ) ^ (2 * eH) * (n : ℝ) ^ #S) :=
            mul_le_mul_of_nonneg_left hmul_Φ hc_nn
        _ = (eH : ℝ) * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * eH) * (n : ℝ) ^ #S := by ring
    · have hei0 : (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard = 0 := by omega
      have hsup2 : (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard = 2 * eH := by omega
      rw [hsup2, sub_self]
      have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      positivity
  have hsum_le : (∑ G₁ : TopCopy (Fin n) H, ∑ G₂ : TopCopy (Fin n) H,
      ((p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
        (p : ℝ) ^ (2 * eH))) ≤
      ((eH : ℝ) * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * eH) / minSubgraphScale H n (p : ℝ)) *
        ∑ G₁ : TopCopy (Fin n) H, ∑ G₂ : TopCopy (Fin n) H,
          (n : ℝ) ^ (G₁.1.verts ∩ G₂.1.verts).ncard := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun G₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun G₂ _ ↦ hsingle_pair G₁ G₂
  refine hsum_le.trans ?_
  have hcount_le := sum_pow_ncard_inter_topCopy_le (V := Fin n) H
  rw [Fintype.card_fin] at hcount_le
  have hcoeff_nn : 0 ≤ (eH : ℝ) * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * eH) /
      minSubgraphScale H n (p : ℝ) := by
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    positivity
  refine (mul_le_mul_of_nonneg_left hcount_le hcoeff_nn).trans_eq ?_
  dsimp only [k, eH]
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  ring

/-- Elementary inequality `Real.exp (-2 * x) ≤ 1 - x` for `x ∈ [0, 1 / 2]`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < 1 + 2 * x := by linarith
  have hprod : 1 ≤ (1 + 2 * x) * (1 - x) := by
    have : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    nlinarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  calc (Real.exp (2 * x))⁻¹
      ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - x := (inv_le_iff_one_le_mul₀' hpos).mpr hprod

/-- Under weak convergence `(X n - μ n) / s n → gaussianReal 0 1` (`s n = √Var[X n]`), every point
mass `(P n).real {ω | X n ω = a n}` converges to `0` as `n → ∞`. -/
private lemma tendsto_pointMass_zero_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    {X : (n : ℕ) → Ω n → ℝ} (a : ℕ → ℝ)
    (hclt : TendstoInDistribution
      (fun n ω ↦ (X n ω - ∫ ω', X n ω' ∂P n) / √(Var[X n; P n])) atTop Z P P') :
    Tendsto (fun n ↦ (P n).real {ω | X n ω = a n}) atTop (𝓝 0) := by
  have hprob_map : ∀ n, IsProbabilityMeasure
      ((P n).map (fun ω ↦ (X n ω - ∫ ω', X n ω' ∂P n) / √(Var[X n; P n]))) := fun n ↦
    { measure_univ := by
        rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) MeasurableSet.univ,
          Set.preimage_univ, measure_univ] }
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (fun ω ↦ (X n ω - ∫ ω', X n ω' ∂P n) / √(Var[X n; P n])), hprob_map n⟩
  let μ0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlim_μ : Tendsto μs atTop (𝓝 μ0) := by
    have hmap_Z : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = μ0 :=
      ProbabilityMeasure.toMeasure_injective hZ.map_eq
    exact hmap_Z ▸ hclt.tendsto
  have : NullSingletonClass (μ0 : Measure ℝ) := by
    change NullSingletonClass (gaussianReal 0 1)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨η, hη_pos, hev_anti⟩ := ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto
    hlim_μ hε'
  filter_upwards [hev_anti] with n hanti
  set σ := √(Var[X n; P n])
  set m := ∫ ω', X n ω' ∂P n
  have hσ_pos : 0 < σ := by
    by_contra hle
    have hσ0 : σ = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    have hzero_fn : (fun ω ↦ (X n ω - m) / σ) = fun _ ↦ 0 := by ext ω; simp [hσ0]
    have hmass1 : (μs n : Measure ℝ).real (Set.Icc (0 - η) (0 + η)) = 1 := by
      dsimp only [μs, ProbabilityMeasure.coe_mk]
      rw [Measure.real_def, Measure.map_apply_of_aemeasurable
        (hclt.forall_aemeasurable n) measurableSet_Icc]
      change ((P n) ((fun ω ↦ (X n ω - m) / σ) ⁻¹' Set.Icc (0 - η) (0 + η))).toReal = 1
      rw [hzero_fn]
      have huniv : ((fun _ : Ω n ↦ (0 : ℝ)) ⁻¹' Set.Icc (0 - η) (0 + η)) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ ⟨by linarith, by linarith⟩
      rw [huniv, measure_univ, ENNReal.toReal_one]
    have hlt := hanti 0
    rw [hmass1] at hlt
    linarith [min_le_right ε (1 / 2)]
  let c := (a n - m) / σ
  have hsub : {ω | X n ω = a n} ⊆ (fun ω ↦ (X n ω - m) / σ) ⁻¹' Set.Icc (c - η) (c + η) := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_Icc]
    rw [show X n ω = a n from hω]
    exact ⟨by linarith, by linarith⟩
  have hle := @measureReal_mono _ _ (P n) _ _ hsub (measure_ne_top (P n) _)
  have hmap_eq : (μs n : Measure ℝ).real (Set.Icc (c - η) (c + η)) =
      (P n).real ((fun ω ↦ (X n ω - m) / σ) ⁻¹' Set.Icc (c - η) (c + η)) := by
    dsimp only [μs, ProbabilityMeasure.coe_mk]
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Icc]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (hle.trans_eq hmap_eq.symm).trans_lt ((hanti c).trans_le (min_le_left ε (1 / 2)))

/-- Iterated Harris–FKG inequality for finitely many decreasing events in `G(V, p)`. -/
private lemma prod_le_binomialRandom_real_biInter_of_isLowerSet {V ι : Type*} [Countable V]
    (p : unitInterval) (F : Finset ι) (A : ι → Set (SimpleGraph V))
    (hlow : ∀ i ∈ F, IsLowerSet (A i)) (hmeas : ∀ i ∈ F, MeasurableSet (A i)) :
    (∏ i ∈ F, (G(V, p)).real (A i)) ≤ (G(V, p)).real (⋂ i ∈ F, A i) := by
  classical
  induction F using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a s has ih =>
    have hlow_s : ∀ i ∈ s, IsLowerSet (A i) := fun i hi ↦ hlow i (Finset.mem_insert_of_mem hi)
    have hmeas_s : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hlow_inter : IsLowerSet (⋂ i ∈ s, A i) := by
      intro x y hxy hx
      simp only [Set.mem_iInter] at hx ⊢
      exact fun i hi ↦ hlow_s i hi hxy (hx i hi)
    have hmeas_inter : MeasurableSet (⋂ i ∈ s, A i) :=
      MeasurableSet.biInter s.countable_toSet hmeas_s
    have hinter_eq : (⋂ i ∈ insert a s, A i) = A a ∩ (⋂ i ∈ s, A i) := by
      ext x; simp
    rw [Finset.prod_insert has, hinter_eq]
    exact (mul_le_mul_of_nonneg_left (ih hlow_s hmeas_s) measureReal_nonneg).trans
      (SimpleGraph.binomialRandom_real_mul_le_inter_of_isLowerSet p
        (hlow a (Finset.mem_insert_self a s)) hlow_inter
        (hmeas a (Finset.mem_insert_self a s)) hmeas_inter)

/-- **Necessity direction of Ruciński's Subgraph Central Limit Theorem**:
if the standardized copy count `(G.copyCount H - E[X_H]) / √Var(X_H)` in `G(Fin n, p n)` converges
in distribution to `gaussianReal 0 1` for a graph `H` with `H ≠ ⊥`, then
`n * (p n) ^ H.maximalDensity → ∞` and `n ^ 2 * (1 - p n) → ∞`. -/
theorem rucinski_clt_necessity {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H ≠ ⊥)
    {p : ℕ → unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hclt : TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P') :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ H.maximalDensity) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hzero_prob := tendsto_pointMass_zero_of_tendstoInDistribution hZ (fun _ ↦ 0) hclt
  have htop_prob := tendsto_pointMass_zero_of_tendstoInDistribution hZ
    (fun n ↦ ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)) hclt
  refine ⟨?_, ?_⟩
  · rw [← tendsto_minSubgraphScale_atTop_iff hH (Eventually.of_forall fun n ↦ (p n).2.1)]
    have hall_S : ∀ S : Finset W, 1 ≤ (H.induce (S : Set W)).edgeSet.ncard →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ #S * (p n : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard)
          atTop atTop := by
      intro S hS_e1
      let HS := H.induce (S : Set W)
      set eS := HS.edgeSet.ncard
      have hs_ge2 : 2 ≤ #S := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : eS ≠ 0)
        induction e using Sym2.ind with | _ u v =>
        have huv : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr (HS.ne_of_adj he)
        have hpair : ({u.1, v.1} : Finset W) ⊆ S := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact u.2
          · rw [Finset.mem_singleton.mp hz']; exact v.2
        exact (Finset.card_pair huv).symm.le.trans (Finset.card_le_card hpair)
      have hfkg_zero : ∀ n : ℕ,
          (1 - (p n : ℝ) ^ eS) ^ (n ^ #S) ≤
            (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (G.copyCount H : ℝ) = 0} := by
        intro n
        let A (g : (S : Set W) ↪ Fin n) : Set (SimpleGraph (Fin n)) :=
          {G : SimpleGraph (Fin n) | ¬ (HS.map g ≤ G)}
        have hlow_A : ∀ g ∈ (Finset.univ : Finset ((S : Set W) ↪ Fin n)), IsLowerSet (A g) := by
          intro g _ G₁ G₂ h12 hG₂ hle1
          exact hG₂ (hle1.trans h12)
        have hmeas_A : ∀ g ∈ (Finset.univ : Finset ((S : Set W) ↪ Fin n)),
            MeasurableSet (A g) := fun _ _ ↦ (Set.toFinite _).measurableSet
        have hprob_A : ∀ g : (S : Set W) ↪ Fin n,
            (G(Fin n, p n)).real (A g) = 1 - (p n : ℝ) ^ eS := by
          intro g
          have hcompl : A g = {G : SimpleGraph (Fin n) | HS.map g ≤ G}ᶜ := rfl
          rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
            SimpleGraph.binomialRandom_real_le (p n) (Set.toFinite _)]
          congr 2
          rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ g.sym2Map.injective]
        have hfkg := prod_le_binomialRandom_real_biInter_of_isLowerSet (p n)
          (Finset.univ : Finset ((S : Set W) ↪ Fin n)) A hlow_A hmeas_A
        have hprod_eq : (∏ g ∈ (Finset.univ : Finset ((S : Set W) ↪ Fin n)),
            (G(Fin n, p n)).real (A g)) =
            (1 - (p n : ℝ) ^ eS) ^ Fintype.card ((S : Set W) ↪ Fin n) := by
          rw [Finset.prod_congr rfl fun g _ ↦ hprob_A g, Finset.prod_const, Finset.card_univ]
        rw [hprod_eq] at hfkg
        have hcard_emb : Fintype.card ((S : Set W) ↪ Fin n) ≤ n ^ #S := by
          have hinj : Fintype.card ((S : Set W) ↪ Fin n) ≤ Fintype.card (↥S → Fin n) :=
            Fintype.card_le_of_injective (fun (f : (S : Set W) ↪ Fin n) (x : ↥S) ↦ f x)
              (fun _ _ h ↦ DFunLike.ext' h)
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hinj
          exact hinj
        have hbase_le : (1 - (p n : ℝ) ^ eS) ^ (n ^ #S) ≤
            (1 - (p n : ℝ) ^ eS) ^ Fintype.card ((S : Set W) ↪ Fin n) :=
          pow_le_pow_of_le_one (sub_nonneg.mpr (pow_le_one₀ (p n).2.1 (p n).2.2))
            (by linarith [pow_nonneg (p n).2.1 eS]) hcard_emb
        have hsub_zero : (⋂ g ∈ (Finset.univ : Finset ((S : Set W) ↪ Fin n)), A g) ⊆
            {G : SimpleGraph (Fin n) | (G.copyCount H : ℝ) = 0} := by
          let _ : Fintype (TopCopy (Fin n) H) := Fintype.ofFinite _
          intro G hG
          simp only [Set.mem_iInter, Finset.mem_univ, true_implies, A, Set.mem_ofPred_eq] at hG ⊢
          rw [copyCount_eq_sum_topCopy G H]
          refine Finset.sum_eq_zero fun ⟨G', ⟨φ⟩⟩ _ ↦ ?_
          rw [subgraphInd_apply, ite_eq_right_iff]
          intro hle_G
          exfalso
          let g : (S : Set W) ↪ Fin n :=
            ⟨fun w ↦ (φ w.1).1, fun w₁ w₂ h ↦ Subtype.ext (φ.injective (Subtype.ext h))⟩
          refine hG g ?_
          rintro _ _ ⟨_, u, v, huv, rfl, rfl⟩
          exact hle_G (φ.map_rel_iff.mpr huv)
        exact hbase_le.trans (hfkg.trans (@measureReal_mono _ _ (G(Fin n, p n)) _ _
          hsub_zero (measure_ne_top _ _)))
      rw [tendsto_atTop_atTop]
      intro B
      let M : ℝ := max B 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hzero_prob.eventually (gt_mem_nhds (Real.exp_pos (-2 * M))))
      let N₂ : ℕ := Nat.ceil (√(2 * M)) + 1
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
      have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
      have hprob_lt : (G(Fin n, p n)).real {G | (G.copyCount H : ℝ) = 0} < Real.exp (-2 * M) :=
        hN₁ n hn1
      by_cases hpe : 1 / 2 < (p n : ℝ) ^ eS
      · have hn_ge1 : 1 ≤ n := by omega
        have hn_sq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ #S :=
          pow_le_pow_right₀ (by exact_mod_cast hn_ge1) hs_ge2
        have hn_gt_sqrt : √(2 * M) < (n : ℝ) := by
          have : (Nat.ceil (√(2 * M)) : ℝ) < n := by
            exact_mod_cast (by omega : Nat.ceil (√(2 * M)) < n)
          exact (Nat.le_ceil _).trans_lt this
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ge1
        have h2M_lt : 2 * M < (n : ℝ) ^ 2 := by
          have hsq := sq_lt_sq.mpr (abs_of_nonneg (Real.sqrt_nonneg _) ▸
            abs_of_pos hn_pos ▸ hn_gt_sqrt)
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have : B ≤ M := le_max_left B 1
        nlinarith
      · push Not at hpe
        have hexp_le : Real.exp (-2 * ((n : ℝ) ^ #S * (p n : ℝ) ^ eS)) ≤
            (1 - (p n : ℝ) ^ eS) ^ (n ^ #S) := by
          have hstep := exp_neg_two_mul_le_one_sub (pow_nonneg (p n).2.1 eS) hpe
          have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hstep (n ^ #S)
          rwa [← Real.exp_nat_mul, Nat.cast_pow, show (n : ℝ) ^ #S * (-2 * (p n : ℝ) ^ eS) =
            -2 * ((n : ℝ) ^ #S * (p n : ℝ) ^ eS) by ring] at hpow
        have hexp_lt : Real.exp (-2 * ((n : ℝ) ^ #S * (p n : ℝ) ^ eS)) < Real.exp (-2 * M) :=
          hexp_le.trans_lt ((hfkg_zero n).trans_lt hprob_lt)
        have hlt_exp := Real.exp_lt_exp.mp hexp_lt
        have : B ≤ M := le_max_left B 1
        linarith
    rw [tendsto_atTop_atTop]
    intro B
    have hev_all : ∀ᶠ n : ℕ in atTop, ∀ S ∈ (Finset.univ : Finset (Finset W)).filter
        (fun S : Finset W ↦ 1 ≤ (H.induce (S : Set W)).edgeSet.ncard),
        B ≤ (n : ℝ) ^ #S * (p n : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard :=
      (eventually_all_finset _).mpr fun S hS ↦
        eventually_atTop.mpr (tendsto_atTop_atTop.mp (hall_S S (Finset.mem_filter.mp hS).2) B)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨S, hS_e1, hS_eq⟩ := exists_eq_minSubgraphScale hH n (p n : ℝ)
    rw [← hS_eq]
    exact hN n hn S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_e1⟩)
  · have htop_le : ∀ n : ℕ,
        (p n : ℝ) ^ (n.choose 2) ≤
          (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              (G.copyCount H : ℝ) = ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)} := by
      intro n
      have hsub : ({⊤} : Set (SimpleGraph (Fin n))) ⊆
          {G | (G.copyCount H : ℝ) = ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)} := by
        intro G hG; simp [Set.mem_singleton_iff.mp hG]
      have hle := @measureReal_mono _ _ (G(Fin n, p n)) _ _ hsub (measure_ne_top _ _)
      have hsing : (G(Fin n, p n)).real ({⊤} : Set (SimpleGraph (Fin n))) =
          (p n : ℝ) ^ (n.choose 2) := by
        have heq_le : ({⊤} : Set (SimpleGraph (Fin n))) = {G | (⊤ : SimpleGraph (Fin n)) ≤ G} := by
          ext G; simp [top_le_iff]
        rw [heq_le, SimpleGraph.binomialRandom_real_le (p n) (Set.toFinite _)]
        congr 1
        have hcard := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
        rwa [← Set.ncard_coe_finset, coe_edgeFinset, Fintype.card_fin] at hcard
      rwa [hsing] at hle
    rw [tendsto_atTop_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (htop_prob.eventually (gt_mem_nhds (Real.exp_pos (-M))))
    let N₂ : ℕ := Nat.ceil (√(2 * M)) + 1
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hn_ge1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ge1
    have hprob_lt : (G(Fin n, p n)).real
        {G | (G.copyCount H : ℝ) = ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)} <
        Real.exp (-M) := hN₁ n hn1
    by_cases hp_half : (p n : ℝ) ≤ 1 / 2
    · have hn_gt_sqrt : √(2 * M) < (n : ℝ) := by
        have : (Nat.ceil (√(2 * M)) : ℝ) < n := by
          exact_mod_cast (by omega : Nat.ceil (√(2 * M)) < n)
        exact (Nat.le_ceil _).trans_lt this
      have h2M_lt : 2 * M < (n : ℝ) ^ 2 := by
        have hsq := sq_lt_sq.mpr (abs_of_nonneg (Real.sqrt_nonneg _) ▸
          abs_of_pos hn_pos ▸ hn_gt_sqrt)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have : B ≤ M := le_max_left B 1
      nlinarith
    · push Not at hp_half
      have h2ch : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnat : 2 * n.choose 2 ≤ n * n := by
          rw [Nat.choose_two_right]
          have hle := Nat.div_mul_le_self (n * (n - 1)) 2
          have hsub_le : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          omega
        have hcast : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith [sq (n : ℝ)]
      have hexp_le : Real.exp (-(n : ℝ) ^ 2 * (1 - (p n : ℝ))) ≤ (p n : ℝ) ^ (n.choose 2) := by
        have hstep := exp_neg_two_mul_le_one_sub (sub_nonneg.mpr (p n).2.2) (by linarith)
        rw [sub_sub_cancel] at hstep
        have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hstep (n.choose 2)
        rw [← Real.exp_nat_mul] at hpow
        refine (Real.exp_le_exp.mpr ?_).trans hpow
        nlinarith [sub_nonneg.mpr (p n).2.2]
      have hexp_lt : Real.exp (-(n : ℝ) ^ 2 * (1 - (p n : ℝ))) < Real.exp (-M) :=
        hexp_le.trans_lt ((htop_le n).trans_lt hprob_lt)
      have hlt_exp := Real.exp_lt_exp.mp hexp_lt
      have : B ≤ M := le_max_left B 1
      linarith

/-! ### 4. Sharp Overlap Variance Lower Bound for Subgraph Counts -/

/-- Canonical topological copy of `H` in `⊤ : SimpleGraph V` associated to an injective map
`f : W ↪ V`. -/
private noncomputable def topCopyOfEmb {V W : Type*} (H : SimpleGraph W) (f : W ↪ V) :
    TopCopy V H :=
  ⟨{ verts := Set.range f
     Adj := fun u v ↦ ∃ a b : W, H.Adj a b ∧ f a = u ∧ f b = v
     adj_sub := by
       rintro u v ⟨a, b, hab, rfl, rfl⟩
       exact f.injective.ne (H.ne_of_adj hab)
     edge_vert := by rintro u v ⟨a, _, _, rfl, _⟩; exact ⟨a, rfl⟩
     symm := ⟨by rintro u v ⟨a, b, hab, rfl, rfl⟩; exact ⟨b, a, hab.symm, rfl, rfl⟩⟩ },
   ⟨{ toFun := fun w ↦ ⟨f w, ⟨w, rfl⟩⟩
      invFun := fun v ↦ v.2.choose
      left_inv := fun w ↦ f.injective ((⟨w, rfl⟩ : ∃ a, f a = f w).choose_spec)
      right_inv := fun v ↦ Subtype.ext v.2.choose_spec
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [Subgraph.coe_adj]
        constructor
        · rintro ⟨a', b', hab', ha, hb⟩
          rwa [← f.injective ha, ← f.injective hb]
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }⟩⟩

/-- Lower bound on `(n.descFactorial m : ℝ)` when `2 * m ≤ n`: `(n / 2) ^ m ≤ n.descFactorial m`. -/
private lemma half_pow_le_descFactorial {n m : ℕ} (h2m : 2 * m ≤ n) :
    ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2k : 2 * k ≤ n := by omega
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, mul_comm ((n - k : ℕ) : ℝ)]
    have hn_sub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      have : 2 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h2m
      linarith
    exact mul_le_mul (ih h2k) hn_sub (by positivity) (by positivity)

/-- **Sharp overlap variance lower bound**: for any graph `H : SimpleGraph W`, there exists `c > 0`
depending only on `H` such that for every `S : Finset W` with `1 ≤ (H.induce S).edgeSet.ncard`,
every `n ≥ 4 * |W|`, and every `p : unitInterval`,
`c * n ^ (2 * |W| - #S) * p ^ (2 * e(H) - e(H[S])) * (1 - p) ≤ Var[copyCount H; G(Fin n, p)]`. -/
theorem variance_copyCount_ge_of_induce {W : Type*} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset W), 1 ≤ (H.induce (S : Set W)).edgeSet.ncard →
      ∀ (n : ℕ) (p : unitInterval), 4 * Fintype.card W ≤ n →
        c * (n : ℝ) ^ (2 * Fintype.card W - #S) *
            (p : ℝ) ^ (2 * H.edgeSet.ncard - (H.induce (S : Set W)).edgeSet.ncard) *
            (1 - (p : ℝ)) ≤
          Var[fun G : SimpleGraph (Fin n) ↦ (G.copyCount H : ℝ); G(Fin n, p)] := by
  classical
  let k := Fintype.card W
  let eH := H.edgeSet.ncard
  let kfact : ℝ := (k.factorial : ℝ)
  have hkfact_pos : 0 < kfact := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ⟨1 / ((2 : ℝ) ^ (2 * k) * kfact ^ 2), by positivity, fun S hS_e1 n p hn_4k ↦ ?_⟩
  let _ : Fintype (TopCopy (Fin n) H) := Fintype.ofFinite _
  rw [variance_copyCount_eq_sum_cov p H]
  have hterm_nn : ∀ G₁ G₂ : TopCopy (Fin n) H,
      0 ≤ (p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
        (p : ℝ) ^ (2 * eH) := by
    intro G₁ G₂
    have hcov := cov_subgraphInd_nonneg p G₁.1 G₂.1
    rwa [cov_subgraphInd_binomialRandom, (ncard_edgeSet_and_verts_topCopy G₁).1,
      (ncard_edgeSet_and_verts_topCopy G₂).1, ← two_mul] at hcov
  let Sc : Finset W := Finset.univ \ S
  have hSc_card : #S + #Sc = k := by
    dsimp only [Sc, k]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      add_tsub_cancel_of_le (Finset.card_le_univ S)]
  let U := ↥S ⊕ ↥Sc ⊕ ↥Sc
  have hU_card : Fintype.card U = 2 * k - #S := by
    dsimp only [U]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  let emb₁ (g : U ↪ Fin n) : W ↪ Fin n :=
    ⟨fun w ↦ if hw : w ∈ S then g (Sum.inl ⟨w, hw⟩)
      else g (Sum.inr (Sum.inl ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩)),
     fun w₁ w₂ heq ↦ by
       dsimp only at heq
       split_ifs at heq with h1 h2 h2
       · exact Subtype.ext_iff.mp (Sum.inl.inj (g.injective heq))
       · exact absurd (g.injective heq) (by simp)
       · exact absurd (g.injective heq) (by simp)
       · exact Subtype.ext_iff.mp (Sum.inl.inj (Sum.inr.inj (g.injective heq)))⟩
  let emb₂ (g : U ↪ Fin n) : W ↪ Fin n :=
    ⟨fun w ↦ if hw : w ∈ S then g (Sum.inl ⟨w, hw⟩)
      else g (Sum.inr (Sum.inr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩)),
     fun w₁ w₂ heq ↦ by
       dsimp only at heq
       split_ifs at heq with h1 h2 h2
       · exact Subtype.ext_iff.mp (Sum.inl.inj (g.injective heq))
       · exact absurd (g.injective heq) (by simp)
       · exact absurd (g.injective heq) (by simp)
       · exact Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (g.injective heq)))⟩
  have hemb₁_S : ∀ (g : U ↪ Fin n) (a : (S : Set W)), emb₁ g a.1 = g (Sum.inl ⟨a.1, a.2⟩) := by
    intro g a
    have ha : a.1 ∈ S := Finset.mem_coe.mp a.2
    change (if hw : a.1 ∈ S then g (Sum.inl ⟨a.1, hw⟩) else
      g (Sum.inr (Sum.inl ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a.1, hw⟩⟩))) =
      g (Sum.inl ⟨a.1, a.2⟩)
    simp only [ha, ↓reduceDIte]
  have hemb₂_S : ∀ (g : U ↪ Fin n) (a : (S : Set W)), emb₂ g a.1 = g (Sum.inl ⟨a.1, a.2⟩) := by
    intro g a
    have ha : a.1 ∈ S := Finset.mem_coe.mp a.2
    change (if hw : a.1 ∈ S then g (Sum.inl ⟨a.1, hw⟩) else
      g (Sum.inr (Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a.1, hw⟩⟩))) =
      g (Sum.inl ⟨a.1, a.2⟩)
    simp only [ha, ↓reduceDIte]
  have hemb₁_Sc : ∀ (g : U ↪ Fin n) (a : Sc), emb₁ g a.1 = g (Sum.inr (Sum.inl a)) := by
    intro g a
    have hnw : a.1 ∉ S := (Finset.mem_sdiff.mp a.2).2
    change (if hw : a.1 ∈ S then g (Sum.inl ⟨a.1, hw⟩) else
      g (Sum.inr (Sum.inl ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a.1, hw⟩⟩))) =
      g (Sum.inr (Sum.inl a))
    simp only [hnw, ↓reduceDIte]
  have hemb₂_Sc : ∀ (g : U ↪ Fin n) (a : Sc), emb₂ g a.1 = g (Sum.inr (Sum.inr a)) := by
    intro g a
    have hnw : a.1 ∉ S := (Finset.mem_sdiff.mp a.2).2
    change (if hw : a.1 ∈ S then g (Sum.inl ⟨a.1, hw⟩) else
      g (Sum.inr (Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a.1, hw⟩⟩))) =
      g (Sum.inr (Sum.inr a))
    simp only [hnw, ↓reduceDIte]
  have hemb_inj : Function.Injective (fun g : U ↪ Fin n ↦ (emb₁ g, emb₂ g)) := by
    intro g₁ g₂ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine DFunLike.ext g₁ g₂ fun x ↦ ?_
    rcases x with ⟨w, hw⟩ | (⟨w, hw⟩ | ⟨w, hw⟩)
    · have hw1 := DFunLike.congr_fun h1 w
      rwa [hemb₁_S g₁ ⟨w, hw⟩, hemb₁_S g₂ ⟨w, hw⟩] at hw1
    · have hw1 := DFunLike.congr_fun h1 w
      rwa [hemb₁_Sc g₁ ⟨w, hw⟩, hemb₁_Sc g₂ ⟨w, hw⟩] at hw1
    · have hw2 := DFunLike.congr_fun h2 w
      rwa [hemb₂_Sc g₁ ⟨w, hw⟩, hemb₂_Sc g₂ ⟨w, hw⟩] at hw2
  let pairOf (g : U ↪ Fin n) : TopCopy (Fin n) H × TopCopy (Fin n) H :=
    (topCopyOfEmb H (emb₁ g), topCopyOfEmb H (emb₂ g))
  have hcov_pair : ∀ g : U ↪ Fin n,
      (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) * (1 - (p : ℝ)) ≤
        (p : ℝ) ^ ((pairOf g).1.1.spanningCoe ⊔ (pairOf g).2.1.spanningCoe).edgeSet.ncard -
          (p : ℝ) ^ (2 * eH) := by
    intro g
    set G₁ := (pairOf g).1
    set G₂ := (pairOf g).2
    have h1_edges := (ncard_edgeSet_and_verts_topCopy G₁).1
    have h2_edges := (ncard_edgeSet_and_verts_topCopy G₂).1
    have hsup_inf : (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard +
        (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard = 2 * eH := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_inf,
        Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _),
        h1_edges, h2_edges, two_mul]
    have heS_le_ei : (H.induce (S : Set W)).edgeSet.ncard ≤
        (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      have : Finite (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet := Set.toFinite _
      let hS_emb : (S : Set W) ↪ Fin n :=
        ⟨fun w ↦ g (Sum.inl ⟨w.1, w.2⟩), fun w₁ w₂ h ↦ Subtype.ext <|
          congrArg Subtype.val (Sum.inl.inj (g.injective h))⟩
      refine Nat.card_le_card_of_injective
        (fun e ↦ ⟨hS_emb.sym2Map e.1, by
          rcases e with ⟨ev, hev⟩
          induction ev using Sym2.ind with | _ a b =>
          rw [SimpleGraph.edgeSet_inf, Set.mem_inter_iff]
          change (G₁.1.spanningCoe).Adj (hS_emb a) (hS_emb b) ∧
            (G₂.1.spanningCoe).Adj (hS_emb a) (hS_emb b)
          rw [Subgraph.spanningCoe_adj, Subgraph.spanningCoe_adj]
          have hab : H.Adj a.1 b.1 := hev
          exact ⟨⟨a.1, b.1, hab, hemb₁_S g a, hemb₁_S g b⟩,
            ⟨a.1, b.1, hab, hemb₂_S g a, hemb₂_S g b⟩⟩⟩)
        (fun e₁ e₂ h ↦ Subtype.ext (hS_emb.sym2Map.injective (Subtype.ext_iff.mp h)))
    have hei_le_eH : (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤ eH := by
      change (G₁.1.spanningCoe ⊓ G₂.1.spanningCoe).edgeSet.ncard ≤ H.edgeSet.ncard
      rw [← h1_edges, SimpleGraph.edgeSet_inf]
      exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have hsup_le : (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard ≤
        2 * eH - (H.induce (S : Set W)).edgeSet.ncard := by omega
    have hp_sup : (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) ≤
        (p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard :=
      pow_le_pow_of_le_one p.2.1 p.2.2 hsup_le
    have hsplit : (p : ℝ) ^ (2 * eH) =
        (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
          (p : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard := by
      rw [← pow_add]; congr 1; omega
    have hpeS_le_p : (p : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard ≤ (p : ℝ) := by
      simpa using pow_le_pow_of_le_one p.2.1 p.2.2 hS_e1
    calc (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) * (1 - (p : ℝ))
        ≤ (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) *
            (1 - (p : ℝ) ^ (H.induce (S : Set W)).edgeSet.ncard) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg p.2.1 _)
      _ = (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) - (p : ℝ) ^ (2 * eH) := by
          rw [hsplit]; ring
      _ ≤ (p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard - (p : ℝ) ^ (2 * eH) :=
          by linarith
  have hfiber_emb : ∀ G' : TopCopy (Fin n) H,
      #(Finset.univ.filter (fun f : W ↪ Fin n ↦ topCopyOfEmb H f = G')) ≤ k.factorial := by
    intro G'
    have hcard_verts : Fintype.card G'.1.verts = k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (ncard_edgeSet_and_verts_topCopy G').2,
        Nat.card_eq_fintype_card]
    let eqvW : G'.1.verts ≃ W := Fintype.equivOfCardEq hcard_verts
    rw [← Fintype.card_subtype]
    have hinj_perm : Fintype.card {f : W ↪ Fin n // topCopyOfEmb H f = G'} ≤
        Fintype.card (Equiv.Perm W) := by
      refine Fintype.card_le_of_injective
        (fun f ↦ Equiv.ofBijective
          (fun w ↦ eqvW ⟨f.1 w, by
            have hverts : (topCopyOfEmb H f.1).1.verts = G'.1.verts :=
              congrArg (fun x : TopCopy (Fin n) H ↦ x.1.verts) f.2
            rw [← hverts]; exact ⟨w, rfl⟩⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun w₁ w₂ h ↦ by
            have hsub := eqvW.injective h
            exact f.1.injective (congrArg Subtype.val hsub), rfl⟩))
        (fun f₁ f₂ h ↦ Subtype.ext <| DFunLike.ext f₁.1 f₂.1 fun w ↦ by
          have hw := Equiv.congr_fun h w
          dsimp only [Equiv.ofBijective_apply] at hw
          exact congrArg (fun x : G'.1.verts ↦ x.1) (eqvW.injective hw))
    rwa [Fintype.card_perm] at hinj_perm
  have hfiber_pair : ∀ P : TopCopy (Fin n) H × TopCopy (Fin n) H,
      #(Finset.univ.filter (fun g : U ↪ Fin n ↦ pairOf g = P)) ≤ k.factorial * k.factorial := by
    intro ⟨G₁, G₂⟩
    have hsub_prod : (Finset.univ.filter (fun g : U ↪ Fin n ↦ pairOf g = (G₁, G₂))).image
        (fun g : U ↪ Fin n ↦ (emb₁ g, emb₂ g)) ⊆
        (Finset.univ.filter (fun f : W ↪ Fin n ↦ topCopyOfEmb H f = G₁)) ×ˢ
          (Finset.univ.filter (fun f : W ↪ Fin n ↦ topCopyOfEmb H f = G₂)) := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      have hp := (Finset.mem_filter.mp hg).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hp⟩⟩
    have hcard_img : #((Finset.univ.filter (fun g : U ↪ Fin n ↦ pairOf g = (G₁, G₂))).image
        (fun g : U ↪ Fin n ↦ (emb₁ g, emb₂ g))) =
        #(Finset.univ.filter (fun g : U ↪ Fin n ↦ pairOf g = (G₁, G₂))) :=
      Finset.card_image_of_injective _ hemb_inj
    rw [← hcard_img]
    exact (Finset.card_le_card hsub_prod).trans
      (by rw [Finset.card_product]; exact Nat.mul_le_mul (hfiber_emb G₁) (hfiber_emb G₂))
  let L : ℝ := (p : ℝ) ^ (2 * eH - (H.induce (S : Set W)).edgeSet.ncard) * (1 - (p : ℝ))
  have hL_nn : 0 ≤ L := mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr p.2.2)
  have hsum_U : (Fintype.card (U ↪ Fin n) : ℝ) * L ≤
      (kfact ^ 2) * ∑ G₁ : TopCopy (Fin n) H, ∑ G₂ : TopCopy (Fin n) H,
        ((p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
          (p : ℝ) ^ (2 * eH)) := by
    calc (Fintype.card (U ↪ Fin n) : ℝ) * L
        = ∑ _g : U ↪ Fin n, L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ g : U ↪ Fin n,
          ((p : ℝ) ^ ((pairOf g).1.1.spanningCoe ⊔ (pairOf g).2.1.spanningCoe).edgeSet.ncard -
            (p : ℝ) ^ (2 * eH)) := Finset.sum_le_sum fun g _ ↦ hcov_pair g
      _ = ∑ P : TopCopy (Fin n) H × TopCopy (Fin n) H,
          (#(Finset.univ.filter (fun g : U ↪ Fin n ↦ pairOf g = P)) : ℝ) *
            ((p : ℝ) ^ (P.1.1.spanningCoe ⊔ P.2.1.spanningCoe).edgeSet.ncard -
              (p : ℝ) ^ (2 * eH)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := pairOf) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P : TopCopy (Fin n) H × TopCopy (Fin n) H,
          (kfact ^ 2) *
            ((p : ℝ) ^ (P.1.1.spanningCoe ⊔ P.2.1.spanningCoe).edgeSet.ncard -
              (p : ℝ) ^ (2 * eH)) := by
          refine Finset.sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_right ?_ (hterm_nn P.1 P.2)
          have hf := hfiber_pair P
          dsimp only [kfact]; rw [sq]; exact_mod_cast hf
      _ = (kfact ^ 2) * ∑ G₁ : TopCopy (Fin n) H, ∑ G₂ : TopCopy (Fin n) H,
            ((p : ℝ) ^ (G₁.1.spanningCoe ⊔ G₂.1.spanningCoe).edgeSet.ncard -
              (p : ℝ) ^ (2 * eH)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hcard_emb_eq : Fintype.card (U ↪ Fin n) = n.descFactorial (2 * k - #S) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hU_card]
  have hdesc_ge : (n : ℝ) ^ (2 * k - #S) / (2 : ℝ) ^ (2 * k) ≤ (Fintype.card (U ↪ Fin n) : ℝ) := by
    rw [hcard_emb_eq]
    have h2m : 2 * (2 * k - #S) ≤ n := by omega
    have hhalf := half_pow_le_descFactorial h2m
    rw [div_pow] at hhalf
    refine le_trans ?_ hhalf
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le (2 * k) #S)
  have h1 : ((n : ℝ) ^ (2 * k - #S) / (2 : ℝ) ^ (2 * k)) * L ≤
      (Fintype.card (U ↪ Fin n) : ℝ) * L :=
    mul_le_mul_of_nonneg_right hdesc_ge hL_nn
  have h2 := h1.trans hsum_U
  rw [mul_comm (kfact ^ 2)] at h2
  have hk2_pos : 0 < kfact ^ 2 := by positivity
  have hdiv := (div_le_iff₀ hk2_pos).mpr h2
  refine le_trans (le_of_eq ?_) hdiv
  dsimp only [L, k, eH]
  ring

end Papers.arxiv_2405_13914
