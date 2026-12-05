module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Papers.arxiv_2404_10638.LPAlgorithm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated Tree Cover with Edge Loads: LP Contraction and Contracted Graph

Formalizes the contraction of maximal tight-edge blocks from Section 5.2
(`TreeCover.tex:363-372`) of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the
Capacitated Tree Cover Problem with Edge Loads"* (`arXiv:2404.10638v1`): maximal tight-edge
blocks `tightBlocks`, contracted vertices `ContractedVert`, loads `contractedLoad` in `[0, 1]`,
the acyclic contracted support graph `contractedSupportGraph`, objective and slack preservation,
and multi-block tightness assertions.

## Source correspondence

* `TreeCover.tex:363-372`: `tightBlocks`, `ContractedVert`, `contractedLoad`,
  `uncontractedActiveEdges`, `u_eq_zero_of_uncontracted_x_eq_one`, `contractedSupportGraph`,
  `contractedSupportGraph_isAcyclic`, `card_contractedVert_sub_sum_contractedX_eq`,
  `contractedSlack_eq_slack_biUnion`, `contractedSlack_singleton_le_one`,
  `isTightSet_of_mem_algoFamily_two_blocks`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators

section TightBlocksAndLoads

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

theorem algoY_eq_zero_iff_algoX_eq_zero (e : Sym2 V) :
    algoY I G edgeSeq e = 0 ↔ algoX I G edgeSeq e = 0 := by
  rw [algoX_apply, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right (I.one_add_u_pos e).ne'⟩

theorem algoX_pos_iff_algoY_pos (e : Sym2 V) :
    0 < algoX I G edgeSeq e ↔ 0 < algoY I G edgeSeq e := by
  rw [algoX_apply, div_pos_iff_of_pos_right (I.one_add_u_pos e)]

private lemma sum_inducedEdges_eq_supportGraph
    [DecidableRel (supportGraph G (algoX I G edgeSeq)).Adj] (A : Finset V)
    (f : Sym2 V → ℝ) (hf : ∀ e, algoX I G edgeSeq e = 0 → f e = 0) :
    ∑ e ∈ inducedEdges G A, f e =
      ∑ e ∈ inducedEdges (supportGraph G (algoX I G edgeSeq)) A, f e := by
  rw [← Finset.sum_subset (inducedEdges_mono_left (supportGraph_le G (algoX I G edgeSeq)) A)]
  intro e heG heH; rw [mem_inducedEdges_supportGraph_iff] at heH
  exact hf e (le_antisymm (not_lt.mp fun h ↦ heH ⟨heG, h⟩) (algoX_nonneg I G edgeSeq e))

theorem induced_connected_of_mem_algoFamily {A : Finset V} (hA : A ∈ algoFamily I G edgeSeq) :
    ((supportGraph G (algoX I G edgeSeq)).induce (A : Set V)).Connected := by
  classical
  obtain ⟨k, hAk⟩ := (mem_algoFamily_iff I G edgeSeq).mp hA
  let Hk := supportGraph G (xOfY I (algoState I G edgeSeq k).y)
  have hHkH : Hk ≤ supportGraph G (algoX I G edgeSeq) := fun a b hab ↦ by
    rw [supportGraph_adj_iff] at hab ⊢
    have hy : 0 < (algoState I G edgeSeq k).y s(a, b) := by
      simpa [xOfY_apply, div_pos_iff_of_pos_right (I.one_add_u_pos _)] using hab.2
    obtain ⟨j, hjk, hje⟩ := algoState_y_ne_zero_imp hy.ne'
    exact ⟨hab.1, by rw [algoX_apply, div_pos_iff_of_pos_right (I.one_add_u_pos _), ← hje,
      algoY_eq_algoState_y_of_lt I G edgeSeq hjk, hje]; exact hy⟩
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
           nonempty := ⟨⟨(algoState_part_nonempty I G edgeSeq hAk).choose,
             (algoState_part_nonempty I G edgeSeq hAk).choose_spec⟩⟩ }
  obtain ⟨p⟩ := (algoState_supportGraph_reachable_iff I G edgeSeq k u v).mpr ⟨A, hAk, hu, hv⟩
  have hstay : ∀ {a b : V} (q : Hk.Walk a b), a ∈ A → ∀ z ∈ q.support, z ∈ A := by
    intro a b q ha; induction q with
    | nil =>
      intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
    | @cons a b c hab _ ih =>
      intro z hz; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      obtain ⟨B, hBp, heB⟩ := exists_part_inducedEdges_of_algoState_y_pos
        (show 0 < (algoState I G edgeSeq k).y s(a, b) by
          simpa [xOfY_apply, div_pos_iff_of_pos_right (I.one_add_u_pos _)] using
            ((supportGraph_adj_iff G _ a b).mp hab).2)
      have hBA : B = A := by_contra fun hne ↦ Finset.disjoint_left.mp
        (algoState_part_disjoint hBp hAk hne) ((mem_inducedEdges_iff.mp heB).2 a (by simp)) ha
      rcases hz with rfl | hz
      · exact ha
      · exact ih (hBA ▸ (mem_inducedEdges_iff.mp heB).2 b (by simp)) z hz
  exact ⟨(p.mapLe hHkH).induce (A : Set V) fun z hz ↦
    hstay p hu z (by simpa [SimpleGraph.Walk.support_map] using hz)⟩

/-- `A ∈ algoFamily` has every active induced edge tight (`TreeCover.tex:366`). -/
def IsAllTightSet (A : Finset V) : Prop :=
  A ∈ algoFamily I G edgeSeq ∧
    ∀ e ∈ inducedEdges G A, 0 < algoX I G edgeSeq e → IsTightEdge I (algoY I G edgeSeq) e

theorem isAllTightSet_def (A : Finset V) :
    IsAllTightSet I G edgeSeq A ↔ A ∈ algoFamily I G edgeSeq ∧
      ∀ e ∈ inducedEdges G A, 0 < algoX I G edgeSeq e → IsTightEdge I (algoY I G edgeSeq) e :=
  Iff.rfl

theorem isAllTightSet_iff_inducedEdges_supportGraph
    [DecidableRel (supportGraph G (algoX I G edgeSeq)).Adj] (A : Finset V) :
    IsAllTightSet I G edgeSeq A ↔ A ∈ algoFamily I G edgeSeq ∧
      ∀ e ∈ inducedEdges (supportGraph G (algoX I G edgeSeq)) A,
        IsTightEdge I (algoY I G edgeSeq) e :=
  and_congr_right fun _ ↦
    ⟨fun h e he ↦ by rw [mem_inducedEdges_supportGraph_iff] at he; exact h e he.1 he.2,
     fun h e heG hpos ↦
       h e ((mem_inducedEdges_supportGraph_iff G (algoX I G edgeSeq)).mpr ⟨heG, hpos⟩)⟩

/-- Inclusionwise maximal sets `B ∈ algoFamily` with all active induced edges tight
(`TreeCover.tex:366`). -/
noncomputable def tightBlocks : Finset (Finset V) := by
  classical
  exact (algoFamily I G edgeSeq).filter fun B ↦
    (∀ e ∈ inducedEdges G B, 0 < algoX I G edgeSeq e → IsTightEdge I (algoY I G edgeSeq) e) ∧
      ∀ C ∈ algoFamily I G edgeSeq,
        (∀ e ∈ inducedEdges G C, 0 < algoX I G edgeSeq e → IsTightEdge I (algoY I G edgeSeq) e) →
        B ⊆ C → C = B

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem mem_tightBlocks_iff {B : Finset V} :
    B ∈ tightBlocks I G edgeSeq ↔ IsAllTightSet I G edgeSeq B ∧
      ∀ C : Finset V, IsAllTightSet I G edgeSeq C → B ⊆ C → C = B := by
  classical
  unfold tightBlocks; rw [Finset.mem_filter, isAllTightSet_def]
  exact ⟨fun ⟨hB, htB, hm⟩ ↦ ⟨⟨hB, htB⟩, fun C ⟨hC, htC⟩ ↦ hm C hC htC⟩,
    fun ⟨⟨hB, htB⟩, hm⟩ ↦ ⟨hB, htB, fun C hC htC ↦ hm C ⟨hC, htC⟩⟩⟩

theorem mem_tightBlocks_mem_algoFamily {B : Finset V} (hB : B ∈ tightBlocks I G edgeSeq) :
    B ∈ algoFamily I G edgeSeq := (mem_tightBlocks_iff.mp hB).1.1

theorem mem_tightBlocks_nonempty {B : Finset V} (hB : B ∈ tightBlocks I G edgeSeq) : B.Nonempty :=
  mem_algoFamily_nonempty (mem_tightBlocks_mem_algoFamily hB)

theorem isTightEdge_of_mem_tightBlocks {B : Finset V} (hB : B ∈ tightBlocks I G edgeSeq)
    {e : Sym2 V} (he : e ∈ inducedEdges G B) (hpos : 0 < algoX I G edgeSeq e) :
    IsTightEdge I (algoY I G edgeSeq) e := (mem_tightBlocks_iff.mp hB).1.2 e he hpos

/-- Every `A` satisfying `IsAllTightSet` is contained in a maximal tight-edge block. -/
theorem exists_mem_tightBlocks_superset {A : Finset V} (hA : IsAllTightSet I G edgeSeq A) :
    ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B := by
  classical
  let S := (algoFamily I G edgeSeq).filter fun C ↦ A ⊆ C ∧ IsAllTightSet I G edgeSeq C
  obtain ⟨B, hBS, hmax⟩ := Finset.exists_max_image S Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨hA.1, Finset.Subset.rfl, hA⟩⟩
  obtain ⟨_, hAB, hBt⟩ := Finset.mem_filter.mp hBS
  exact ⟨B, mem_tightBlocks_iff.mpr ⟨hBt, fun C hCt hBC ↦ (Finset.eq_of_subset_of_card_le hBC
    (hmax C (Finset.mem_filter.mpr ⟨hCt.1, hAB.trans hBC, hCt⟩))).symm⟩, hAB⟩

theorem tightBlocks_disjoint {B₁ B₂ : Finset V}
    (hB₁ : B₁ ∈ tightBlocks I G edgeSeq) (hB₂ : B₂ ∈ tightBlocks I G edgeSeq)
    (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  have hm₁ := mem_tightBlocks_iff.mp hB₁; have hm₂ := mem_tightBlocks_iff.mp hB₂
  rcases Finset.nestedOrDisjoint_def.mp
      (algoFamily_laminar I G edgeSeq B₁ hm₁.1.1 B₂ hm₂.1.1) with h12 | h21 | hdisj
  · exact absurd (hm₁.2 B₂ hm₂.1 h12) hne.symm
  · exact absurd (hm₂.2 B₁ hm₁.1 h21) hne
  · exact hdisj

end

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- Distinct tight-edge blocks are pairwise disjoint. -/
theorem tightBlocks_pairwiseDisjoint :
    Set.PairwiseDisjoint (tightBlocks I G edgeSeq : Set (Finset V)) id :=
  fun _ hB₁ _ hB₂ hne ↦ tightBlocks_disjoint hB₁ hB₂ hne

/-- The tight-edge blocks cover all vertices `V`. -/
theorem tightBlocks_biUnion : (tightBlocks I G edgeSeq).biUnion id = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  obtain ⟨B, hB, hvB⟩ := exists_mem_tightBlocks_superset ⟨singleton_mem_algoFamily I G edgeSeq v,
    fun e he _ ↦ absurd he (by rw [inducedEdges_singleton]; exact Finset.notMem_empty e)⟩
  exact ⟨B, hB, hvB (Finset.mem_singleton_self v)⟩

/-- Every vertex belongs to a unique tight-edge block. -/
theorem existsUnique_mem_tightBlocks (v : V) :
    ∃! B : Finset V, B ∈ tightBlocks I G edgeSeq ∧ v ∈ B := by
  obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp
    ((tightBlocks_biUnion I G edgeSeq).symm ▸ Finset.mem_univ v)
  exact ⟨B, ⟨hB, hvB⟩, fun B' ⟨hB', hvB'⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (tightBlocks_disjoint hB' hB hne) hvB' hvB⟩

/-- Contracted vertices `V' := ↥(tightBlocks I G edgeSeq)` (`TreeCover.tex:366`). -/
abbrev ContractedVert : Type _ := ↥(tightBlocks I G edgeSeq)

/-- The unique tight-edge block containing a vertex `v : V`. -/
noncomputable def blockOf (v : V) : ContractedVert I G edgeSeq :=
  ⟨(existsUnique_mem_tightBlocks I G edgeSeq v).choose,
    (existsUnique_mem_tightBlocks I G edgeSeq v).choose_spec.1.1⟩

theorem mem_blockOf_val (v : V) : v ∈ (blockOf I G edgeSeq v).1 :=
  (existsUnique_mem_tightBlocks I G edgeSeq v).choose_spec.1.2

theorem blockOf_surjective : Function.Surjective (blockOf I G edgeSeq) := fun B ↦
  let ⟨v, hv⟩ := mem_tightBlocks_nonempty B.2
  ⟨v, Subtype.ext ((existsUnique_mem_tightBlocks I G edgeSeq v).unique
    (existsUnique_mem_tightBlocks I G edgeSeq v).choose_spec.1 ⟨B.2, hv⟩)⟩

/-- Contracted vertex load `b'(B) = b(B) + u_x(E(G[B]))` (`TreeCover.tex:366`). -/
noncomputable def contractedLoad (B : ContractedVert I G edgeSeq) : ℝ :=
  (∑ v ∈ B.1, I.b v) + ∑ e ∈ inducedEdges G B.1, edgeLoadFrac I (algoX I G edgeSeq) e

theorem contractedLoad_def (B : ContractedVert I G edgeSeq) :
    contractedLoad I G edgeSeq B = (∑ v ∈ B.1, I.b v) +
      ∑ e ∈ inducedEdges G B.1, edgeLoadFrac I (algoX I G edgeSeq) e := by
  unfold contractedLoad; rfl

theorem contractedLoad_eq_supportGraph
    [DecidableRel (supportGraph G (algoX I G edgeSeq)).Adj] (B : ContractedVert I G edgeSeq) :
    contractedLoad I G edgeSeq B = (∑ v ∈ B.1, I.b v) +
      ∑ e ∈ inducedEdges (supportGraph G (algoX I G edgeSeq)) B.1, I.u e := by
  rw [contractedLoad_def, sum_inducedEdges_eq_supportGraph I G edgeSeq B.1 _
    fun e h0 ↦ by rw [edgeLoadFrac_apply, h0, zero_mul]]
  congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [mem_inducedEdges_supportGraph_iff] at he
  rw [edgeLoadFrac_apply, algoX_def, (isTightEdge_iff_x_eq_one I _ e).mp
    (isTightEdge_of_mem_tightBlocks B.2 he.1 he.2), one_mul]

/-- For every tight-edge block `B`, `σ(B) = 1 - b'(B)` (`TreeCover.tex:366,370`). -/
theorem slack_tightBlock_eq (B : ContractedVert I G edgeSeq) :
    slack I G (algoY I G edgeSeq) B.1 = 1 - contractedLoad I G edgeSeq B := by
  classical
  have hsum_y : ∑ e ∈ inducedEdges G B.1, algoY I G edgeSeq e =
      ∑ e ∈ inducedEdges (supportGraph G (algoX I G edgeSeq)) B.1, (1 + I.u e) := by
    rw [sum_inducedEdges_eq_supportGraph I G edgeSeq B.1 _
      fun e h0 ↦ (algoY_eq_zero_iff_algoX_eq_zero I G edgeSeq e).mpr h0]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [mem_inducedEdges_supportGraph_iff] at he
    exact (isTightEdge_def I _ e).mp (isTightEdge_of_mem_tightBlocks B.2 he.1 he.2)
  rw [slack_def, hsum_y, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    inducedEdges_supportGraph_algoX_card_eq I G edgeSeq (mem_tightBlocks_mem_algoFamily B.2),
    contractedLoad_eq_supportGraph]; ring

theorem contractedLoad_nonneg (B : ContractedVert I G edgeSeq) :
    0 ≤ contractedLoad I G edgeSeq B := by
  rw [contractedLoad_def]
  exact add_nonneg (Finset.sum_nonneg fun v _ ↦ I.b_nonneg v)
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (algoX_nonneg I G edgeSeq e) (I.u_nonneg e))

theorem contractedLoad_le_one (B : ContractedVert I G edgeSeq) :
    contractedLoad I G edgeSeq B ≤ 1 := by
  linarith [slack_algoY_nonneg_of_mem_algoFamily I G edgeSeq (mem_tightBlocks_mem_algoFamily B.2),
    slack_tightBlock_eq I G edgeSeq B]

theorem isTightSet_tightBlock_iff (B : ContractedVert I G edgeSeq) :
    IsTightSet I G (algoY I G edgeSeq) B.1 ↔ contractedLoad I G edgeSeq B = 1 := by
  rw [isTightSet_def, slack_tightBlock_eq, sub_eq_zero, eq_comm]

theorem not_isTightSet_tightBlock_iff (B : ContractedVert I G edgeSeq) :
    ¬ IsTightSet I G (algoY I G edgeSeq) B.1 ↔ contractedLoad I G edgeSeq B < 1 := by
  rw [isTightSet_tightBlock_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (contractedLoad_le_one I G edgeSeq B) h, ne_of_lt⟩

/-- Active edges of `G_x` not internal to any tight-edge block (`TreeCover.tex:366`). -/
noncomputable def uncontractedActiveEdges : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦
    0 < algoX I G edgeSeq e ∧ ∀ B ∈ tightBlocks I G edgeSeq, e ∉ inducedEdges G B

end

section
variable {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}

theorem blockOf_eq_iff {v : V} {B : ContractedVert I G edgeSeq} :
    blockOf I G edgeSeq v = B ↔ v ∈ B.1 :=
  ⟨fun h ↦ h ▸ mem_blockOf_val I G edgeSeq v, fun hv ↦ Subtype.ext
    ((existsUnique_mem_tightBlocks I G edgeSeq v).unique
      (existsUnique_mem_tightBlocks I G edgeSeq v).choose_spec.1 ⟨B.2, hv⟩)⟩

theorem mem_uncontractedActiveEdges_iff {e : Sym2 V} :
    e ∈ uncontractedActiveEdges I G edgeSeq ↔ e ∈ G.edgeFinset ∧ 0 < algoX I G edgeSeq e ∧
      ∀ B ∈ tightBlocks I G edgeSeq, e ∉ inducedEdges G B := by
  classical unfold uncontractedActiveEdges; simp only [Finset.mem_filter]

theorem mem_uncontractedActiveEdges_mk_iff {u v : V} :
    s(u, v) ∈ uncontractedActiveEdges I G edgeSeq ↔
      G.Adj u v ∧ 0 < algoX I G edgeSeq s(u, v) ∧
        blockOf I G edgeSeq u ≠ blockOf I G edgeSeq v := by
  rw [mem_uncontractedActiveEdges_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun hadj ↦ and_congr_right fun _ ↦
    ⟨fun h heq ↦ h _ (blockOf I G edgeSeq u).2 (mem_inducedEdges_mk_iff.mpr
      ⟨hadj, mem_blockOf_val I G edgeSeq u, heq ▸ mem_blockOf_val I G edgeSeq v⟩),
     fun hne B hB heB ↦ by
      rw [mem_inducedEdges_mk_iff] at heB
      exact hne ((blockOf_eq_iff (B := ⟨B, hB⟩).mpr heB.2.1).trans
        (blockOf_eq_iff (B := ⟨B, hB⟩).mpr heB.2.2).symm)⟩

theorem algoStep_union_not_isAllTightSet {i : Fin m} {A₁ A₂ : Finset V}
    (hA₁p : A₁ ∈ (algoState I G edgeSeq i.castSucc).part)
    (hA₂p : A₂ ∈ (algoState I G edgeSeq i.castSucc).part) (hne : A₁ ≠ A₂)
    (hhit : algoHit (algoState I G edgeSeq i.castSucc).part (edgeSeq i).1 = {A₁, A₂})
    (ht₁ : ¬ IsTightSet I G (algoY I G edgeSeq) A₁)
    (ht₂ : ¬ IsTightSet I G (algoY I G edgeSeq) A₂)
    (ht_i : IsTightEdge I (algoY I G edgeSeq) (edgeSeq i).1)
    (hnotB : ∀ B ∈ tightBlocks I G edgeSeq, (edgeSeq i).1 ∉ inducedEdges G B) : False := by
  have hy_pos : 0 < algoY I G edgeSeq (edgeSeq i).1 := by
    rw [(isTightEdge_def I _ _).mp ht_i]; exact I.one_add_u_pos _
  obtain ⟨_, _, hpart, _⟩ := algoStep_merged_of_y_pos
    (by rwa [← algoY_eq_algoState_y_of_lt I G edgeSeq (k := i.succ) (by simp)])
  have hmemU : A₁ ∪ A₂ ∈ (algoState I G edgeSeq i.succ).part := by
    rw [hpart, hhit, show ({A₁, A₂} : Finset (Finset V)).biUnion id = A₁ ∪ A₂ by ext w; simp]
    exact Finset.mem_insert_self _ _
  have hAll : IsAllTightSet I G edgeSeq (A₁ ∪ A₂) := by
    refine ⟨(mem_algoFamily_iff I G edgeSeq).mpr ⟨_, hmemU⟩, fun f hf hfpos ↦ ?_⟩
    by_cases hf1 : f ∈ inducedEdges G A₁
    · exact isTightEdge_of_pos_of_not_isTightSet I G edgeSeq
        ((mem_algoFamily_iff I G edgeSeq).mpr ⟨_, hA₁p⟩) ht₁ f hf1 hfpos
    · by_cases hf2 : f ∈ inducedEdges G A₂
      · exact isTightEdge_of_pos_of_not_isTightSet I G edgeSeq
          ((mem_algoFamily_iff I G edgeSeq).mpr ⟨_, hA₂p⟩) ht₂ f hf2 hfpos
      · by_cases hfi : f = (edgeSeq i).1
        · rwa [hfi]
        · linarith [(algoY_eq_zero_iff_algoX_eq_zero I G edgeSeq f).mp
            (algoY_crossing_eq_zero hA₁p hA₂p hne hhit hy_pos hf hf1 hf2 hfi).1]
  obtain ⟨B, hB, hsub⟩ := exists_mem_tightBlocks_superset hAll
  obtain ⟨_, w₁, hw₁e, hw₁⟩ := mem_algoHit_iff.mp (hhit ▸ Finset.mem_insert_self _ _)
  obtain ⟨_, w₂, hw₂e, hw₂⟩ :=
    mem_algoHit_iff.mp (hhit ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne_w : w₁ ≠ w₂ := fun h ↦
    Finset.disjoint_left.mp (algoState_part_disjoint hA₁p hA₂p hne) hw₁ (h ▸ hw₂)
  refine hnotB B hB (inducedEdges_mono_right G hsub (mem_inducedEdges_iff.mpr ⟨(edgeSeq i).2, ?_⟩))
  intro w hw; induction h : (edgeSeq i).1 using Sym2.inductionOn with
  | _ u v =>
    rw [h, Sym2.mem_iff] at hw₁e hw₂e hw
    rcases hw with rfl | rfl <;> rcases hw₁e with rfl | rfl <;> rcases hw₂e with rfl | rfl <;>
      first | exact absurd rfl hne_w | exact Finset.mem_union_left _ hw₁ |
        exact Finset.mem_union_right _ hw₂

end

/-- Corollary (`TreeCover.tex:367`): every uncontracted active edge with `x(e) = 1`
has `u(e) = 0`. -/
theorem u_eq_zero_of_uncontracted_x_eq_one (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) {e : Sym2 V}
    (he : e ∈ uncontractedActiveEdges I G edgeSeq) (hx : algoX I G edgeSeq e = 1) :
    I.u e = 0 := by
  obtain ⟨heG, hpos, hnotB⟩ := mem_uncontractedActiveEdges_iff.mp he
  let i : Fin m := edgeSeq.symm ⟨e, heG⟩
  have hie : (edgeSeq i).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply ⟨e, heG⟩)
  obtain ⟨hhit, _, _, _⟩ := algoStep_merged_of_y_pos (by
    rw [← algoY_eq_algoState_y_of_lt I G edgeSeq (k := i.succ) (by simp), hie]
    exact (algoX_pos_iff_algoY_pos I G edgeSeq e).mp hpos)
  obtain ⟨A₁, hA₁p, A₂, hA₂p, hA₁₂, heq, _⟩ := algoHit_card_eq_two_spec hhit
  have htight : IsTightEdge I (algoY I G edgeSeq) (edgeSeq i).1 := by
    rw [hie]; exact (isTightEdge_iff_x_eq_one I (algoY I G edgeSeq) e).mpr (by rwa [← algoX_def])
  rcases isTightEdge_algoY_step_cases I G edgeSeq hA₁p hA₂p hA₁₂ heq htight with
    ⟨hnt₁, hnt₂⟩ | ⟨_, _, hu0, _⟩ | ⟨_, _, hu0, _⟩
  · exact absurd (algoStep_union_not_isAllTightSet hA₁p hA₂p hA₁₂ heq hnt₁ hnt₂ htight
      (hie.symm ▸ hnotB)) False.elim
  · rwa [hie] at hu0
  · rwa [hie] at hu0

end TightBlocksAndLoads

section ContractedSupportGraph

private lemma walk_map_induce_mem {W : Type*} {H : SimpleGraph W} {X : Finset W}
    {a b : ↥(X : Set W)} (p : (H.induce (X : Set W)).Walk a b) {z : W}
    (hz : z ∈ (p.map (@SimpleGraph.Embedding.induce _ H (X : Set W)).toHom).support) : z ∈ X := by
  simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
  exact hz.choose_spec.2 ▸ hz.choose.2

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma unique_active_edge_between_blocks {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {B₁ B₂ : ContractedVert I G edgeSeq} (hne : B₁ ≠ B₂) {u₁ u₂ v₁ v₂ : V}
    (hu₁ : u₁ ∈ B₁.1) (hu₂ : u₂ ∈ B₁.1) (hv₁ : v₁ ∈ B₂.1) (hv₂ : v₂ ∈ B₂.1)
    (h₁ : (supportGraph G (algoX I G edgeSeq)).Adj u₁ v₁)
    (h₂ : (supportGraph G (algoX I G edgeSeq)).Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  let H := supportGraph G (algoX I G edgeSeq)
  obtain ⟨p₁, hp₁⟩ := (induced_connected_of_mem_algoFamily I G edgeSeq
    (mem_tightBlocks_mem_algoFamily B₁.2)).exists_isPath ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  obtain ⟨p₂, hp₂⟩ := (induced_connected_of_mem_algoFamily I G edgeSeq
    (mem_tightBlocks_mem_algoFamily B₂.2)).exists_isPath ⟨v₂, hv₂⟩ ⟨v₁, hv₁⟩
  let f₁ := @SimpleGraph.Embedding.induce _ H (B₁.1 : Set V)
  let f₂ := @SimpleGraph.Embedding.induce _ H (B₂.1 : Set V)
  let q₁ : H.Walk u₁ u₂ := p₁.map f₁.toHom; let q₂ : H.Walk v₂ v₁ := p₂.map f₂.toHom
  let w : H.Walk u₁ v₁ := q₁.append (.cons h₂ q₂)
  have hw_path : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons]
    exact List.Nodup.append (hp₁.map f₁.injective).support_nodup
      (hp₂.map f₂.injective).support_nodup fun z hz₁ hz₂ ↦ Finset.disjoint_left.mp
        (tightBlocks_disjoint B₁.2 B₂.2 fun h ↦ hne (Subtype.ext h))
        (walk_map_induce_mem p₁ hz₁) (walk_map_induce_mem p₂ hz₂)
  have hlen : w.length = 1 := by
    have hp := ((supportGraph_algoX_isAcyclic I G edgeSeq).subsingleton_path u₁ v₁).elim
      ⟨w, hw_path⟩ ⟨.cons h₁ .nil, .cons .nil (by simp [h₁.ne])⟩
    simpa [SimpleGraph.Walk.length_cons] using congrArg (fun r : H.Path u₁ v₁ ↦ r.1.length) hp
  have hlen_w : w.length = q₁.length + 1 + q₂.length := by
    simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; ring
  exact ⟨SimpleGraph.Walk.eq_of_length_eq_zero (p := q₁) (by omega),
    (SimpleGraph.Walk.eq_of_length_eq_zero (p := q₂) (by omega)).symm⟩

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- The contracted support graph `G'_x` on `ContractedVert` (`TreeCover.tex:366`). -/
def contractedSupportGraph : SimpleGraph (ContractedVert I G edgeSeq) where
  Adj B₁ B₂ :=
    B₁ ≠ B₂ ∧ ∃ u ∈ B₁.1, ∃ v ∈ B₂.1, (supportGraph G (algoX I G edgeSeq)).Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem contractedSupportGraph_adj_iff (B₁ B₂ : ContractedVert I G edgeSeq) :
    (contractedSupportGraph I G edgeSeq).Adj B₁ B₂ ↔
      B₁ ≠ B₂ ∧ ∃ u ∈ B₁.1, ∃ v ∈ B₂.1, G.Adj u v ∧ 0 < algoX I G edgeSeq s(u, v) := Iff.rfl

end

private lemma lift_path_contractedSupportGraph {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {X Y : ContractedVert I G edgeSeq} (p : (contractedSupportGraph I G edgeSeq).Walk X Y)
    (hp : p.IsPath) {x y : V} (hx : x ∈ X.1) (hy : y ∈ Y.1) :
    ∃ q : (supportGraph G (algoX I G edgeSeq)).Walk x y,
      q.IsPath ∧ (∀ z ∈ q.support, ∃ B ∈ p.support, z ∈ B.1) ∧ p.length ≤ q.length := by
  let H := supportGraph G (algoX I G edgeSeq)
  induction p generalizing x with
  | @nil Z =>
    obtain ⟨q₀, hq₀⟩ := (induced_connected_of_mem_algoFamily I G edgeSeq
      (mem_tightBlocks_mem_algoFamily Z.2)).exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
    let f := @SimpleGraph.Embedding.induce _ H (Z.1 : Set V)
    exact ⟨q₀.map f.toHom, hq₀.map f.injective,
      fun z hz ↦ ⟨Z, by simp, walk_map_induce_mem q₀ hz⟩, by simp⟩
  | @cons A B Y hAB rest ih =>
    have hA_notin : A ∉ rest.support :=
      (List.nodup_cons.mp (by simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup)).1
    obtain ⟨_, u, hu, v, hv, huv⟩ := (contractedSupportGraph_adj_iff I G edgeSeq A B).mp hAB
    have huvH : H.Adj u v := huv
    obtain ⟨q₁₀, hq₁₀⟩ := (induced_connected_of_mem_algoFamily I G edgeSeq
      (mem_tightBlocks_mem_algoFamily A.2)).exists_isPath ⟨x, hx⟩ ⟨u, hu⟩
    let fA := @SimpleGraph.Embedding.induce _ H (A.1 : Set V)
    let q₁ : H.Walk x u := q₁₀.map fA.toHom
    obtain ⟨q₂, hq₂_path, hq₂_mem, hlen₂⟩ := ih hp.of_cons hv hy
    refine ⟨q₁.append (.cons huvH q₂), ?_, fun z hz ↦ ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
        SimpleGraph.Walk.support_cons, List.tail_cons]
      exact List.Nodup.append (hq₁₀.map fA.injective).support_nodup hq₂_path.support_nodup
        fun z hz₁ hz₂ ↦ let ⟨C, hC, hzC⟩ := hq₂_mem z hz₂; Finset.disjoint_left.mp
          (tightBlocks_disjoint A.2 C.2 fun h ↦ hA_notin ((Subtype.ext h) ▸ hC))
          (walk_map_induce_mem q₁₀ hz₁) hzC
    · rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.mem_append] at hz
      rcases hz with hz₁ | hz₂
      · exact ⟨A, by simp, walk_map_induce_mem q₁₀ hz₁⟩
      · obtain ⟨C, hC, hzC⟩ := hq₂_mem z hz₂; exact ⟨C, by simp [hC], hzC⟩
    · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at *; omega

section
variable (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)

/-- The contracted support graph `G'_x` is acyclic (`TreeCover.tex:366,389`). -/
theorem contractedSupportGraph_isAcyclic : (contractedSupportGraph I G edgeSeq).IsAcyclic := by
  intro B₀ c hc; cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ B₁ _ hadj p =>
    have h3 : 3 ≤ (SimpleGraph.Walk.cons hadj p).length := hc.three_le_length
    rw [SimpleGraph.Walk.length_cons] at h3
    obtain ⟨_, u₀, hu₀, v₁, hv₁, huv⟩ := (contractedSupportGraph_adj_iff I G edgeSeq _ _).mp hadj
    have huvH : (supportGraph G (algoX I G edgeSeq)).Adj u₀ v₁ := huv
    obtain ⟨q, hq_path, _, hlen⟩ :=
      lift_path_contractedSupportGraph p (by simpa using hc.isPath_tail) hv₁ hu₀
    have hqlen : q.length = 1 := by
      have hp := ((supportGraph_algoX_isAcyclic I G edgeSeq).subsingleton_path v₁ u₀).elim
        ⟨q, hq_path⟩ ⟨.cons huvH.symm .nil, .cons .nil (by simp [huvH.symm.ne])⟩
      simpa [SimpleGraph.Walk.length_cons] using congrArg (fun r : _ ↦ r.1.length) hp
    omega

/-- Bijection between `E(G'_x)` (`edgeSet`) and `uncontractedActiveEdges`. -/
noncomputable def uncontractedEdgeEquiv :
    ↥(contractedSupportGraph I G edgeSeq).edgeSet ≃ uncontractedActiveEdges I G edgeSeq :=
  Equiv.symm <| Equiv.ofBijective
    (fun e ↦ ⟨Sym2.map (blockOf I G edgeSeq) e.1, by
      have he := e.2; induction e₁ : e.1 using Sym2.inductionOn with
      | _ u v =>
        rw [e₁, mem_uncontractedActiveEdges_mk_iff] at he
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, contractedSupportGraph_adj_iff]
        exact ⟨he.2.2, u, mem_blockOf_val I G edgeSeq u, v, mem_blockOf_val I G edgeSeq v,
          he.1, he.2.1⟩⟩)
    ⟨fun e₁ e₂ heq ↦ by
      have hval := congrArg Subtype.val heq
      apply Subtype.ext; have he₁ := e₁.2; have he₂ := e₂.2
      have hb := mem_blockOf_val I G edgeSeq
      induction h₁ : e₁.1 using Sym2.inductionOn with
      | _ u₁ v₁ => induction h₂ : e₂.1 using Sym2.inductionOn with
        | _ u₂ v₂ =>
          dsimp only at hval
          rw [h₁] at he₁; rw [h₂] at he₂; rw [h₁, h₂] at hval
          rw [mem_uncontractedActiveEdges_mk_iff] at he₁ he₂
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hval
          rcases hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨rfl, rfl⟩ := unique_active_edge_between_blocks he₁.2.2 (hb u₁) (hu ▸ hb u₂)
              (hb v₁) (hv ▸ hb v₂) ⟨he₁.1, he₁.2.1⟩ ⟨he₂.1, he₂.2.1⟩; rfl
          · obtain ⟨rfl, rfl⟩ := unique_active_edge_between_blocks he₁.2.2 (hb u₁) (hu ▸ hb v₂)
              (hb v₁) (hv ▸ hb u₂) ⟨he₁.1, he₁.2.1⟩
              ⟨he₂.1.symm, by rw [Sym2.eq_swap]; exact he₂.2.1⟩
            exact Sym2.eq_swap,
     fun ⟨e', he'⟩ ↦ by
      revert he'; induction e' using Sym2.inductionOn with
      | _ B₁ B₂ =>
        intro he'; rw [SimpleGraph.mem_edgeSet, contractedSupportGraph_adj_iff] at he'
        obtain ⟨hne, u, hu, v, hv, hadj, hx⟩ := he'
        refine ⟨⟨s(u, v), mem_uncontractedActiveEdges_mk_iff.mpr ⟨hadj, hx, ?_⟩⟩, Subtype.ext ?_⟩
        · rw [blockOf_eq_iff.mpr hu, blockOf_eq_iff.mpr hv]; exact hne
        · simp [Sym2.map_mk, blockOf_eq_iff.mpr hu, blockOf_eq_iff.mpr hv]⟩

/-- Bijection between `(contractedSupportGraph I G edgeSeq).edgeFinset` and
`uncontractedActiveEdges`. -/
noncomputable def contractedEdgeEquiv
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj] :
    (contractedSupportGraph I G edgeSeq).edgeFinset ≃ uncontractedActiveEdges I G edgeSeq :=
  (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_edgeFinset).trans
    (uncontractedEdgeEquiv I G edgeSeq)

theorem map_blockOf_uncontractedEdgeEquiv {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    Sym2.map (blockOf I G edgeSeq) (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 = e' :=
  congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).symm_apply_apply ⟨e', he'⟩)

theorem uncontractedEdgeEquiv_symm_apply (e : uncontractedActiveEdges I G edgeSeq) :
    ((uncontractedEdgeEquiv I G edgeSeq).symm e).1 = Sym2.map (blockOf I G edgeSeq) e.1 := by
  unfold uncontractedEdgeEquiv; rfl

private noncomputable def evalEdge (f : Sym2 V → ℝ)
    (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ := by
  classical
  exact if h : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet then
    f (uncontractedEdgeEquiv I G edgeSeq ⟨e', h⟩).1 else 0

private lemma evalEdge_apply {f : Sym2 V → ℝ} {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    evalEdge I G edgeSeq f e' = f (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := by
  classical unfold evalEdge; simp [he']

private lemma evalEdge_eq_zero {f : Sym2 V → ℝ} {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∉ (contractedSupportGraph I G edgeSeq).edgeSet) :
    evalEdge I G edgeSeq f e' = 0 := by
  classical unfold evalEdge; simp [he']

/-- Contracted `y`-variable on `Sym2 ContractedVert` (vanishes outside `E(G'_x)`). -/
noncomputable def contractedY (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ :=
  evalEdge I G edgeSeq (algoY I G edgeSeq) e'

/-- Contracted `x`-variable on `Sym2 ContractedVert` (vanishes outside `E(G'_x)`). -/
noncomputable def contractedX (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ :=
  evalEdge I G edgeSeq (algoX I G edgeSeq) e'

/-- Contracted edge load `u'(e')` on `Sym2 ContractedVert` (vanishes outside `E(G'_x)`). -/
noncomputable def contractedU (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ :=
  evalEdge I G edgeSeq I.u e'

/-- Contracted edge cost `c'(e')` on `Sym2 ContractedVert` (vanishes outside `E(G'_x)`). -/
noncomputable def contractedC (e' : Sym2 (ContractedVert I G edgeSeq)) : ℝ :=
  evalEdge I G edgeSeq I.c e'

theorem contractedY_apply {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedY I G edgeSeq e' =
      algoY I G edgeSeq (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := by
  unfold contractedY; exact evalEdge_apply I G edgeSeq he'

theorem contractedX_apply {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedX I G edgeSeq e' =
      algoX I G edgeSeq (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := by
  unfold contractedX; exact evalEdge_apply I G edgeSeq he'

theorem contractedU_apply {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedU I G edgeSeq e' = I.u (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := by
  unfold contractedU; exact evalEdge_apply I G edgeSeq he'

theorem contractedC_apply {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    contractedC I G edgeSeq e' = I.c (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).1 := by
  unfold contractedC; exact evalEdge_apply I G edgeSeq he'

theorem contractedY_eq_mul_contractedX (e' : Sym2 (ContractedVert I G edgeSeq)) :
    contractedY I G edgeSeq e' =
      (1 + contractedU I G edgeSeq e') * contractedX I G edgeSeq e' := by
  classical
  by_cases he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet
  · rw [contractedY_apply I G edgeSeq he', contractedU_apply I G edgeSeq he',
      contractedX_apply I G edgeSeq he', algoX_apply, mul_div_cancel₀ _ (I.one_add_u_pos _).ne']
  · unfold contractedY contractedU contractedX
    simp [evalEdge_eq_zero I G edgeSeq he']

theorem contractedX_pos_of_mem_edgeSet {e' : Sym2 (ContractedVert I G edgeSeq)}
    (he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet) :
    0 < contractedX I G edgeSeq e' := by
  rw [contractedX_apply I G edgeSeq he']
  exact (mem_uncontractedActiveEdges_iff.mp (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'⟩).2).2.1

theorem contractedX_le_one (e' : Sym2 (ContractedVert I G edgeSeq)) :
    contractedX I G edgeSeq e' ≤ 1 := by
  classical
  by_cases he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet
  · rw [contractedX_apply I G edgeSeq he']; exact algoX_le_one I G edgeSeq _
  · unfold contractedX; simp [evalEdge_eq_zero I G edgeSeq he']

theorem contractedX_nonneg (e' : Sym2 (ContractedVert I G edgeSeq)) :
    0 ≤ contractedX I G edgeSeq e' := by
  classical
  by_cases he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet
  · rw [contractedX_apply I G edgeSeq he']; exact algoX_nonneg I G edgeSeq _
  · unfold contractedX; simp [evalEdge_eq_zero I G edgeSeq he']

theorem contractedU_nonneg (e' : Sym2 (ContractedVert I G edgeSeq)) :
    0 ≤ contractedU I G edgeSeq e' := by
  classical
  by_cases he' : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet
  · rw [contractedU_apply I G edgeSeq he']; exact I.u_nonneg _
  · unfold contractedU; simp [evalEdge_eq_zero I G edgeSeq he']

/-- Objective component-term preservation: `|V'| - ∑ x'(e') = |V| - ∑ x(e)`
(`TreeCover.tex:366`). -/
theorem card_contractedVert_sub_sum_contractedX_eq
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj] :
    (Fintype.card (ContractedVert I G edgeSeq) : ℝ) -
        ∑ e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset, contractedX I G edgeSeq e' =
      (Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e := by
  classical
  let H := supportGraph G (algoX I G edgeSeq)
  have hsumG : ∑ e ∈ G.edgeFinset, algoX I G edgeSeq e =
      ∑ e ∈ H.edgeFinset, algoX I G edgeSeq e := by
    rw [← inducedEdges_univ G, ← inducedEdges_univ H]
    exact sum_inducedEdges_eq_supportGraph I G edgeSeq Finset.univ _ fun _ h ↦ h
  have hpartE : H.edgeFinset = ((tightBlocks I G edgeSeq).biUnion fun B ↦ inducedEdges H B) ∪
      uncontractedActiveEdges I G edgeSeq := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, H, mem_edgeFinset_supportGraph_iff,
      mem_inducedEdges_supportGraph_iff, mem_uncontractedActiveEdges_iff]
    exact ⟨fun ⟨heG, hx⟩ ↦
      if h : ∃ B ∈ tightBlocks I G edgeSeq, e ∈ inducedEdges G B then
        let ⟨B, hB, heB⟩ := h; Or.inl ⟨B, hB, heB, hx⟩
      else Or.inr ⟨heG, hx, by push Not at h; exact h⟩,
      fun h ↦ h.elim (fun ⟨_, _, heB, hx⟩ ↦ ⟨(mem_inducedEdges_iff.mp heB).1, hx⟩)
        fun ⟨heG, hx, _⟩ ↦ ⟨heG, hx⟩⟩
  have hdisjE : Disjoint ((tightBlocks I G edgeSeq).biUnion fun B ↦ inducedEdges H B)
      (uncontractedActiveEdges I G edgeSeq) := Finset.disjoint_left.mpr fun e h1 h2 ↦
    let ⟨B, hB, heB⟩ := Finset.mem_biUnion.mp h1
    (mem_uncontractedActiveEdges_iff.mp h2).2.2 B hB
      (inducedEdges_mono_left (supportGraph_le G _) B heB)
  have hsum_in : ∑ e ∈ (tightBlocks I G edgeSeq).biUnion (fun B ↦ inducedEdges H B),
      algoX I G edgeSeq e = (Fintype.card V : ℝ) -
        (Fintype.card (ContractedVert I G edgeSeq) : ℝ) := by
    rw [Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
      disjoint_inducedEdges_of_disjoint H (tightBlocks_disjoint hB₁ hB₂ hne)]
    have hterm : ∀ B ∈ tightBlocks I G edgeSeq,
        ∑ e ∈ inducedEdges H B, algoX I G edgeSeq e = (B.card : ℝ) - 1 := fun B hB ↦ by
      have hconst : ∑ e ∈ inducedEdges H B, algoX I G edgeSeq e =
          ∑ _e ∈ inducedEdges H B, (1 : ℝ) := Finset.sum_congr rfl fun e he ↦ by
        dsimp only [H] at he; rw [mem_inducedEdges_supportGraph_iff] at he; rw [algoX_def]
        exact (isTightEdge_iff_x_eq_one I _ e).mp (isTightEdge_of_mem_tightBlocks hB he.1 he.2)
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inducedEdges_supportGraph_algoX_card_eq I G edgeSeq (mem_tightBlocks_mem_algoFamily hB)
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hV : (∑ B ∈ tightBlocks I G edgeSeq, (B.card : ℝ)) = (Fintype.card V : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_univ, ← tightBlocks_biUnion I G edgeSeq,
        Finset.card_biUnion (tightBlocks_pairwiseDisjoint I G edgeSeq)]; rfl :
        ∑ B ∈ tightBlocks I G edgeSeq, B.card = Fintype.card V)
    have hV' : ((tightBlocks I G edgeSeq).card : ℝ) =
        (Fintype.card (ContractedVert I G edgeSeq) : ℝ) := by
      exact_mod_cast (Fintype.card_coe (tightBlocks I G edgeSeq)).symm
    rw [hV, hV']
  have hsum_un : ∑ e ∈ uncontractedActiveEdges I G edgeSeq, algoX I G edgeSeq e =
      ∑ e' ∈ (contractedSupportGraph I G edgeSeq).edgeFinset, contractedX I G edgeSeq e' := by
    rw [← Finset.sum_coe_sort (uncontractedActiveEdges I G edgeSeq)]
    conv_rhs => rw [← Finset.sum_coe_sort (contractedSupportGraph I G edgeSeq).edgeFinset]
    exact (Fintype.sum_equiv (contractedEdgeEquiv I G edgeSeq)
      (fun e' ↦ contractedX I G edgeSeq e'.1) (fun e ↦ algoX I G edgeSeq e.1)
      fun e' ↦ contractedX_apply I G edgeSeq (SimpleGraph.mem_edgeFinset.mp e'.2)).symm
  rw [hsumG, hpartE, Finset.sum_union hdisjE, hsum_in, hsum_un]; linarith

/-- Contracted inequality slack `σ'(S') = |S'| - b'(S') - y'(E(G'_x[S']))` (`TreeCover.tex:370`). -/
noncomputable def contractedSlack [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (S' : Finset (ContractedVert I G edgeSeq)) : ℝ :=
  (S'.card : ℝ) - (∑ B ∈ S', contractedLoad I G edgeSeq B) -
    ∑ e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S', contractedY I G edgeSeq e'

theorem contractedSlack_def [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (S' : Finset (ContractedVert I G edgeSeq)) :
    contractedSlack I G edgeSeq S' = (S'.card : ℝ) - (∑ B ∈ S', contractedLoad I G edgeSeq B) -
      ∑ e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S', contractedY I G edgeSeq e' := by
  unfold contractedSlack; rfl

/-- Contracted slack equals uncontracted slack on `S'.biUnion Subtype.val`
(`TreeCover.tex:366-370`). -/
theorem contractedSlack_eq_slack_biUnion [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (S' : Finset (ContractedVert I G edgeSeq)) :
    contractedSlack I G edgeSeq S' = slack I G (algoY I G edgeSeq) (S'.biUnion Subtype.val) := by
  classical
  let H := supportGraph G (algoX I G edgeSeq); let S := S'.biUnion Subtype.val
  have hdisjS : Set.PairwiseDisjoint (S' : Set (ContractedVert I G edgeSeq)) Subtype.val :=
    fun B₁ _ B₂ _ hne ↦ tightBlocks_disjoint B₁.2 B₂.2 fun h ↦ hne (Subtype.ext h)
  have hScard : (S.card : ℝ) = ∑ B ∈ S', (B.1.card : ℝ) := by
    exact_mod_cast Finset.card_biUnion hdisjS
  have hpartE : inducedEdges H S = (S'.biUnion fun B ↦ inducedEdges H B.1) ∪
      ((inducedEdges H S) \ (S'.biUnion fun B ↦ inducedEdges H B.1)) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun he ↦ if hex : ∃ B ∈ S', e ∈ inducedEdges H B.1 then Or.inl hex else Or.inr ⟨he, hex⟩,
      fun h ↦ h.elim (fun ⟨_, hBS, heB⟩ ↦ inducedEdges_mono_right H
        (Finset.subset_biUnion_of_mem Subtype.val hBS) heB) And.left⟩
  have hsdiff : ∀ {u v : V},
      s(u, v) ∈ (inducedEdges H S) \ (S'.biUnion fun B ↦ inducedEdges H B.1) →
      G.Adj u v ∧ 0 < algoX I G edgeSeq s(u, v) ∧
        ∃ B₁ ∈ S', ∃ B₂ ∈ S', u ∈ B₁.1 ∧ v ∈ B₂.1 ∧ B₁ ≠ B₂ := by
    intro u v he; rw [Finset.mem_sdiff, Finset.mem_biUnion] at he
    dsimp only [H] at he; rw [mem_inducedEdges_mk_iff, supportGraph_adj_iff] at he
    obtain ⟨⟨⟨hadj, hx⟩, huS, hvS⟩, hnotB⟩ := he
    obtain ⟨B₁, hB₁S, huB₁⟩ := Finset.mem_biUnion.mp huS
    obtain ⟨B₂, hB₂S, hvB₂⟩ := Finset.mem_biUnion.mp hvS
    exact ⟨hadj, hx, B₁, hB₁S, B₂, hB₂S, huB₁, hvB₂, fun heq ↦
      hnotB ⟨B₁, hB₁S, (mem_inducedEdges_mk_iff (G := H)).mpr ⟨⟨hadj, hx⟩, huB₁, heq ▸ hvB₂⟩⟩⟩
  have hsum_un : ∑ e ∈ (inducedEdges H S) \ (S'.biUnion fun B ↦ inducedEdges H B.1),
        algoY I G edgeSeq e =
      ∑ e' ∈ inducedEdges (contractedSupportGraph I G edgeSeq) S',
        contractedY I G edgeSeq e' := by
    refine (Finset.sum_bij'
      (fun e' he' ↦ (uncontractedEdgeEquiv I G edgeSeq
        ⟨e', SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1⟩).1)
      (fun e _ ↦ Sym2.map (blockOf I G edgeSeq) e) ?_ ?_ ?_ ?_ ?_).symm
    · intro e' he'
      have he'E : e' ∈ (contractedSupportGraph I G edgeSeq).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1
      have hmap := map_blockOf_uncontractedEdgeEquiv I G edgeSeq he'E
      have hce := mem_uncontractedActiveEdges_iff.mp
        (uncontractedEdgeEquiv I G edgeSeq ⟨e', he'E⟩).2
      refine Finset.mem_sdiff.mpr ⟨mem_inducedEdges_iff.mpr
        ⟨(mem_edgeFinset_supportGraph_iff G _).mpr ⟨hce.1, hce.2.1⟩, fun v hv ↦
          Finset.mem_biUnion.mpr ⟨blockOf I G edgeSeq v, (mem_inducedEdges_iff.mp he').2 _
            (by rw [← hmap, Sym2.mem_map]; exact ⟨v, hv, rfl⟩), mem_blockOf_val I G edgeSeq v⟩⟩,
        fun hbi ↦ let ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hbi
          hce.2.2 B.1 B.2 (inducedEdges_mono_left (supportGraph_le G _) B.1 hB)⟩
    · intro e he; induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hadj, hx, B₁, hB₁S, B₂, hB₂S, huB₁, hvB₂, hne⟩ := hsdiff he
        rw [Sym2.map_mk, blockOf_eq_iff.mpr huB₁, blockOf_eq_iff.mpr hvB₂,
          mem_inducedEdges_mk_iff, contractedSupportGraph_adj_iff]
        exact ⟨⟨hne, u, huB₁, v, hvB₂, hadj, hx⟩, hB₁S, hB₂S⟩
    · intro e' he'; exact map_blockOf_uncontractedEdgeEquiv I G edgeSeq
        (SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1)
    · intro e he; have he_un : e ∈ uncontractedActiveEdges I G edgeSeq := by
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨hadj, hx, B₁, _, B₂, _, huB₁, hvB₂, hne⟩ := hsdiff he
          exact mem_uncontractedActiveEdges_mk_iff.mpr
            ⟨hadj, hx, by rw [blockOf_eq_iff.mpr huB₁, blockOf_eq_iff.mpr hvB₂]; exact hne⟩
      exact congrArg Subtype.val ((uncontractedEdgeEquiv I G edgeSeq).apply_symm_apply ⟨e, he_un⟩)
    · intro e' he'
      exact contractedY_apply I G edgeSeq
        (SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he').1)
  have hsum_G_H := sum_inducedEdges_eq_supportGraph I G edgeSeq S _ fun e h0 ↦
    (algoY_eq_zero_iff_algoX_eq_zero I G edgeSeq e).mpr h0
  have hsum_in : ∑ B ∈ S', ∑ e ∈ inducedEdges H B.1, algoY I G edgeSeq e =
      ∑ B ∈ S', ∑ e ∈ inducedEdges G B.1, algoY I G edgeSeq e :=
    Finset.sum_congr rfl fun B _ ↦ (sum_inducedEdges_eq_supportGraph I G edgeSeq B.1 _
      fun e h0 ↦ (algoY_eq_zero_iff_algoX_eq_zero I G edgeSeq e).mpr h0).symm
  rw [contractedSlack_def, slack_def, hScard, Finset.sum_biUnion hdisjS, hsum_G_H, hpartE,
    Finset.sum_union disjoint_sdiff_self_right,
    Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
      disjoint_inducedEdges_of_disjoint H (hdisjS hB₁ hB₂ hne), hsum_in, hsum_un]
  have hsum_eq : (∑ B ∈ S', (B.1.card : ℝ)) - (∑ B ∈ S', ∑ v ∈ B.1, I.b v) -
      ∑ B ∈ S', ∑ e ∈ inducedEdges G B.1, algoY I G edgeSeq e =
      ∑ B ∈ S', (1 - contractedLoad I G edgeSeq B) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [← slack_def, slack_tightBlock_eq]
  rw [sub_add_eq_sub_sub, hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

@[simp]
theorem contractedSlack_singleton [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (B : ContractedVert I G edgeSeq) :
    contractedSlack I G edgeSeq {B} = 1 - contractedLoad I G edgeSeq B := by
  rw [contractedSlack_eq_slack_biUnion, Finset.singleton_biUnion, slack_tightBlock_eq]

/-- Assertion 1 (`TreeCover.tex:370`): singleton contracted vertices have `0 ≤ 1 - b'(B) ≤ 1`. -/
theorem contractedSlack_singleton_le_one [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    (B : ContractedVert I G edgeSeq) :
    0 ≤ contractedSlack I G edgeSeq {B} ∧ contractedSlack I G edgeSeq {B} ≤ 1 := by
  rw [contractedSlack_singleton]
  exact ⟨by linarith [contractedLoad_le_one I G edgeSeq B],
    by linarith [contractedLoad_nonneg I G edgeSeq B]⟩

/-- A set `A ∈ algoFamily` not contained in any tight-edge block is tight (`TreeCover.tex:371`). -/
theorem isTightSet_of_mem_algoFamily_not_subset_tightBlock {A : Finset V}
    (hA : A ∈ algoFamily I G edgeSeq) (hnot : ¬ ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B) :
    IsTightSet I G (algoY I G edgeSeq) A := by_contra fun hnt ↦ hnot
  (exists_mem_tightBlocks_superset ⟨hA, isTightEdge_of_pos_of_not_isTightSet I G edgeSeq hA hnt⟩)

/-- Assertion 2 (`TreeCover.tex:371`): every `A ∈ algoFamily` spanning at least two tight-edge
blocks is tight and contains both blocks. -/
theorem isTightSet_of_mem_algoFamily_two_blocks {A B₁ B₂ : Finset V}
    (hA : A ∈ algoFamily I G edgeSeq) (hB₁ : B₁ ∈ tightBlocks I G edgeSeq)
    (hB₂ : B₂ ∈ tightBlocks I G edgeSeq) (hne : B₁ ≠ B₂) (h1 : (A ∩ B₁).Nonempty)
    (h2 : (A ∩ B₂).Nonempty) : IsTightSet I G (algoY I G edgeSeq) A ∧ B₁ ⊆ A ∧ B₂ ⊆ A := by
  have hnot : ¬ ∃ B ∈ tightBlocks I G edgeSeq, A ⊆ B := by
    rintro ⟨B, hB, hAB⟩; obtain ⟨_, hv₁⟩ := h1; obtain ⟨_, hv₂⟩ := h2
    have hBB : ∀ {X}, X ∈ tightBlocks I G edgeSeq → ∀ v ∈ A ∩ X, B = X := fun hX _ hv ↦ by_contra
      fun h ↦ Finset.disjoint_left.mp (tightBlocks_disjoint hB hX h)
        (hAB (Finset.mem_inter.mp hv).1) (Finset.mem_inter.mp hv).2
    exact hne ((hBB hB₁ _ hv₁).symm.trans (hBB hB₂ _ hv₂))
  have hsub : ∀ {B : Finset V}, B ∈ tightBlocks I G edgeSeq → (A ∩ B).Nonempty → B ⊆ A :=
    fun {B} hB ⟨w, hw⟩ ↦ by
      rcases Finset.nestedOrDisjoint_def.mp
          (algoFamily_laminar I G edgeSeq A hA B (mem_tightBlocks_mem_algoFamily hB)) with
        hAB | hBA | hdisj
      · exact absurd ⟨B, hB, hAB⟩ hnot
      · exact hBA
      · exact absurd (Finset.mem_inter.mp hw).2
          (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hw).1)
  exact ⟨isTightSet_of_mem_algoFamily_not_subset_tightBlock I G edgeSeq hA hnot,
    hsub hB₁ h1, hsub hB₂ h2⟩

theorem contractedSlack_eq_zero_of_biUnion_mem_algoFamily
    [DecidableRel (contractedSupportGraph I G edgeSeq).Adj]
    {S' : Finset (ContractedVert I G edgeSeq)} (hcard : 1 < S'.card)
    (hmem : S'.biUnion Subtype.val ∈ algoFamily I G edgeSeq) :
    contractedSlack I G edgeSeq S' = 0 := by
  rw [contractedSlack_eq_slack_biUnion, ← isTightSet_def]
  obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hmeet : ∀ {B}, B ∈ S' → ((S'.biUnion Subtype.val) ∩ B.1).Nonempty := fun {B} hB ↦
    let ⟨v, hv⟩ := mem_tightBlocks_nonempty B.2
    ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hB, hv⟩, hv⟩⟩
  exact (isTightSet_of_mem_algoFamily_two_blocks I G edgeSeq hmem B₁.2 B₂.2
    (fun h ↦ hne (Subtype.ext h)) (hmeet hB₁) (hmeet hB₂)).1

end

end ContractedSupportGraph

end Papers.arxiv_2404_10638

end
