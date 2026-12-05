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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Capacitated Tree Cover with Edge Loads: LP Optimality of Algorithm 1

This module completes Section 4 (`TreeCover.tex:181-184, 231-335`) of Benjamin Rockel-Wolff,
*"A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge Loads"*
(`arXiv:2404.10638v1`), proving optimality of Algorithm 1 (`algoY`, `algoX`) for LPs (5)--(8)
and (1)--(4) and existence of an acyclic optimal LP solution.

## Main declarations

* `Papers.arxiv_2404_10638.crossingEdges`,
  `Papers.arxiv_2404_10638.isTightSet_union_of_isTightSet`,
  `Papers.arxiv_2404_10638.isTightSet_inter_of_isTightSet`,
  `Papers.arxiv_2404_10638.eq_zero_of_mem_crossingEdges_of_isTightSet`: Tight-set
  union/intersection/no-crossing Observation (`TreeCover.tex:248`).
* `Papers.arxiv_2404_10638.sum_biUnion_inclusion_exclusion`,
  `Papers.arxiv_2404_10638.sum_biUnion_powersetCard_inclusion_exclusion`: Inclusion-Exclusion
  Observation (`TreeCover.tex:291-292`).
* `Papers.arxiv_2404_10638.forestSlack`, `Papers.arxiv_2404_10638.IsForestTight`,
  `Papers.arxiv_2404_10638.isForestTight_inter_of_isTightSet`: forest-tight closure and
  `M_for ⊆ M_load` cancellation lemma.
* `Papers.arxiv_2404_10638.gkGraph`, `Papers.arxiv_2404_10638.gkVerts`,
  `Papers.arxiv_2404_10638.gammaEdges`, `Papers.arxiv_2404_10638.tightFamilyGk`,
  `Papers.arxiv_2404_10638.claim3_gamma_inter_tight_nonempty`:
  Claim 3 (`TreeCover.tex:241-244`).
* `Papers.arxiv_2404_10638.algoY_optimality`, `Papers.arxiv_2404_10638.algoX_optimality`,
  `Papers.arxiv_2404_10638.exists_acyclic_optimal_lp`: Theorem 4 (`thm:lp_algo`,
  `TreeCover.tex:181-184`) and Corollary (`TreeCover.tex:332-334`).

## Source correspondence

* Section 4 (`TreeCover.tex:248-259`): `crossingEdges`, `isTightSet_union_of_isTightSet`,
  `isTightSet_inter_of_isTightSet`, `eq_zero_of_mem_crossingEdges_of_isTightSet`.
* Section 4 (`TreeCover.tex:291-292`): `sum_biUnion_powersetCard_inclusion_exclusion`.
* Section 4 (`TreeCover.tex:238-328`): `gkGraph`, `gkVerts`, `gammaEdges`, `tightFamilyGk`,
  `claim3_delta_sub_slack_eq`, `claim3_gamma_inter_tight_nonempty`.
* Section 4 (`TreeCover.tex:181-184, 233-236, 329-334`):
  `algoY_optimality`, `algoX_optimality`, `exists_acyclic_optimal_lp`.

## Formalization Notes

* In Theorem 4 (`TreeCover.tex:329`), the exchange perturbation requires `f` to lie not only in
  all load-tight sets containing `V(G_k)`, but also in all forest-tight and load-tight sets
  containing `{u_k, v_k}`. We prove `M_for ⊆ M_load` (`isForestTight_inter_of_isTightSet`) and
  exchange using the minimal forest-tight set `M_for` (or minimal load-tight set `M_load`),
  while proving Claim 3 verbatim alongside.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_10638

section TightSetAndInclusionExclusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Crossing edges between `A` and `B` inside `E(G[A ∪ B])`. -/
@[expose] def crossingEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (Sym2 V) :=
  (inducedEdges G (A ∪ B) \ inducedEdges G A) \ inducedEdges G B

theorem crossingEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossingEdges G A B = (inducedEdges G (A ∪ B) \ inducedEdges G A) \ inducedEdges G B := rfl

@[simp] theorem mem_crossingEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    {e : Sym2 V} :
    e ∈ crossingEdges G A B ↔
      e ∈ inducedEdges G (A ∪ B) ∧ e ∉ inducedEdges G A ∧ e ∉ inducedEdges G B := by
  simp only [crossingEdges_def, Finset.mem_sdiff]; tauto

theorem inducedEdges_inter (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    inducedEdges G (A ∩ B) = inducedEdges G A ∩ inducedEdges G B := by
  ext e; simp only [mem_inducedEdges_iff, Finset.mem_inter]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨⟨he, fun v hv ↦ (h v hv).1⟩, ⟨he, fun v hv ↦ (h v hv).2⟩⟩,
    fun ⟨⟨he, hA⟩, ⟨_, hB⟩⟩ ↦ ⟨he, fun v hv ↦ ⟨hA v hv, hB v hv⟩⟩⟩

theorem sum_inducedEdges_union_add_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℝ) (A B : Finset V) :
    (∑ e ∈ inducedEdges G (A ∪ B), f e) + (∑ e ∈ inducedEdges G (A ∩ B), f e) =
      (∑ e ∈ inducedEdges G A, f e) + (∑ e ∈ inducedEdges G B, f e) +
        ∑ e ∈ crossingEdges G A B, f e := by
  have hsplit : inducedEdges G (A ∪ B) =
      (inducedEdges G A ∪ inducedEdges G B) ∪ crossingEdges G A B := by
    rw [crossingEdges_def]; exact inducedEdges_union_of_disjoint G
  have hdisj : Disjoint (inducedEdges G A ∪ inducedEdges G B) (crossingEdges G A B) :=
    Finset.disjoint_left.mpr fun e he hcr ↦ by
      rw [mem_crossingEdges_iff] at hcr
      rcases Finset.mem_union.mp he with hA | hB <;> [exact hcr.2.1 hA; exact hcr.2.2 hB]
  rw [hsplit, Finset.sum_union hdisj, inducedEdges_inter]
  linarith [Finset.sum_union_inter (s₁ := inducedEdges G A) (s₂ := inducedEdges G B) (f := f)]

/-- Exact slack identity relating `A ∪ B`, `A ∩ B`, and crossing edges `Δ(A, B)`. -/
theorem slack_union_add_inter (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A B : Finset V) :
    slack I G y (A ∪ B) + slack I G y (A ∩ B) + ∑ e ∈ crossingEdges G A B, y e =
      slack I G y A + slack I G y B := by
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hb : (∑ v ∈ A ∪ B, I.b v) + (∑ v ∈ A ∩ B, I.b v) =
      (∑ v ∈ A, I.b v) + (∑ v ∈ B, I.b v) := Finset.sum_union_inter
  have he := sum_inducedEdges_union_add_inter G y A B
  rw [slack_def, slack_def, slack_def, slack_def]; linarith

private lemma tightSet_union_inter_aux {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsTightSet I G y A) (hB : IsTightSet I G y B) :
    IsTightSet I G y (A ∪ B) ∧ IsTightSet I G y (A ∩ B) ∧
      ∑ e ∈ crossingEdges G A B, y e = 0 := by
  have hid := slack_union_add_inter I G y A B
  rw [(isTightSet_def I G y A).mp hA, (isTightSet_def I G y B).mp hB] at hid
  have h1 := slack_nonneg_of_feasible I G hy (A ∪ B)
  have h2 := slack_nonneg_of_feasible I G hy (A ∩ B)
  have h3 : 0 ≤ ∑ e ∈ crossingEdges G A B, y e := Finset.sum_nonneg fun e _ ↦ hy.nonneg e
  exact ⟨(isTightSet_def I G y _).mpr (by linarith), (isTightSet_def I G y _).mpr (by linarith),
    by linarith⟩

/-- Observation (`TreeCover.tex:248`): the union of two tight sets is tight. -/
theorem isTightSet_union_of_isTightSet {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsTightSet I G y A) (hB : IsTightSet I G y B) : IsTightSet I G y (A ∪ B) :=
  (tightSet_union_inter_aux hy hA hB).1

/-- Observation (`TreeCover.tex:248`): the intersection of two tight sets is tight. -/
theorem isTightSet_inter_of_isTightSet {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsTightSet I G y A) (hB : IsTightSet I G y B) : IsTightSet I G y (A ∩ B) :=
  (tightSet_union_inter_aux hy hA hB).2.1

/-- Observation (`TreeCover.tex:248`): no active edge crosses between two tight sets. -/
theorem eq_zero_of_mem_crossingEdges_of_isTightSet {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    {A B : Finset V} (hA : IsTightSet I G y A) (hB : IsTightSet I G y B)
    {e : Sym2 V} (he : e ∈ crossingEdges G A B) : y e = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦ hy.nonneg e')).mp
    (tightSet_union_inter_aux hy hA hB).2.2 e he

theorem isTightSet_biUnion {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {𝒯 : Finset (Finset V)}
    (h𝒯 : ∀ B ∈ 𝒯, IsTightSet I G y B) : IsTightSet I G y (𝒯.biUnion id) := by
  classical
  induction 𝒯 using Finset.induction with
  | empty => simp [isTightSet_def]
  | insert B 𝒯' _ ih =>
    rw [Finset.biUnion_insert]
    exact isTightSet_union_of_isTightSet hy (h𝒯 B (Finset.mem_insert_self B 𝒯'))
      (ih fun C hC ↦ h𝒯 C (Finset.mem_insert_of_mem hC))

theorem inducedEdges_supportGraph_union_of_isTightSet {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    [DecidableRel (supportGraph G (xOfY I y)).Adj] {A B : Finset V}
    (hA : IsTightSet I G y A) (hB : IsTightSet I G y B) :
    inducedEdges (supportGraph G (xOfY I y)) (A ∪ B) =
      inducedEdges (supportGraph G (xOfY I y)) A ∪
        inducedEdges (supportGraph G (xOfY I y)) B := by
  refine Finset.Subset.antisymm (fun e he ↦ ?_)
    (Finset.union_subset (inducedEdges_mono_right _ Finset.subset_union_left)
      (inducedEdges_mono_right _ Finset.subset_union_right))
  rw [mem_inducedEdges_supportGraph_iff] at he
  have hpos : 0 < y e := by
    have h := he.2; rwa [xOfY_apply, div_pos_iff_of_pos_right (I.one_add_u_pos e)] at h
  by_cases hA_mem : e ∈ inducedEdges G A
  · exact Finset.mem_union_left _
      ((mem_inducedEdges_supportGraph_iff G (xOfY I y)).mpr ⟨hA_mem, he.2⟩)
  · by_cases hB_mem : e ∈ inducedEdges G B
    · exact Finset.mem_union_right _
        ((mem_inducedEdges_supportGraph_iff G (xOfY I y)).mpr ⟨hB_mem, he.2⟩)
    · linarith [eq_zero_of_mem_crossingEdges_of_isTightSet hy hA hB
        (mem_crossingEdges_iff.mpr ⟨he.1, hA_mem, hB_mem⟩)]

theorem inducedEdges_supportGraph_biUnion_of_isTightSet {I : TreeCoverInstance V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    [DecidableRel (supportGraph G (xOfY I y)).Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : ∀ B ∈ 𝒯, IsTightSet I G y B) :
    inducedEdges (supportGraph G (xOfY I y)) (𝒯.biUnion id) =
      𝒯.biUnion fun B ↦ inducedEdges (supportGraph G (xOfY I y)) B := by
  classical
  induction 𝒯 using Finset.induction with
  | empty => simp
  | insert B 𝒯' _ ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert, id_eq,
      inducedEdges_supportGraph_union_of_isTightSet hy (h𝒯 B (Finset.mem_insert_self B 𝒯'))
        (isTightSet_biUnion hy fun C hC ↦ h𝒯 C (Finset.mem_insert_of_mem hC)),
      ih fun C hC ↦ h𝒯 C (Finset.mem_insert_of_mem hC)]

section InclusionExclusion

theorem sum_powerset_neg_one_pow_eq_zero {ι : Type*} {P : Finset ι}
    (hP : P.Nonempty) : ∑ I ∈ P.powerset, (-1 : ℝ) ^ I.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hP; have hnot := Finset.notMem_erase a P
  have hdisj : Disjoint (P.erase a).powerset ((P.erase a).powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun I hI hIm ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hIm
      exact hnot (Finset.mem_powerset.mp hI (Finset.mem_insert_self a _))
  rw [← Finset.insert_erase ha, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image fun I₁ h₁ I₂ h₂ h ↦ by
      have h1 : a ∉ I₁ := fun hm ↦ hnot (Finset.mem_powerset.mp h₁ hm)
      have h2 : a ∉ I₂ := fun hm ↦ hnot (Finset.mem_powerset.mp h₂ hm)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) h]
  have hadd : ∑ I ∈ (P.erase a).powerset, (-1 : ℝ) ^ (insert a I).card =
      -∑ I ∈ (P.erase a).powerset, (-1 : ℝ) ^ I.card := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [Finset.card_insert_of_notMem fun hm ↦ hnot (Finset.mem_powerset.mp hI hm), pow_succ]; ring
  linarith

private lemma sum_powerset_erase_neg_one_pow_sub_one {ι : Type*} [DecidableEq ι]
    {Q : Finset ι} (hQ : Q.Nonempty) :
    ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) = 1 := by
  have h0 := sum_powerset_neg_one_pow_eq_zero hQ
  rw [← Finset.add_sum_erase Q.powerset (fun J ↦ (-1 : ℝ) ^ J.card)
    (Finset.mem_powerset.mpr (Finset.empty_subset Q))] at h0
  simp only [Finset.card_empty, pow_zero] at h0
  have hneg : ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) =
      -∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ J.card := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hpos := (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1).card_pos
    conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    ring
  linarith

/-- Inclusion-Exclusion Observation (`TreeCover.tex:291-292`) over nonempty subcollections. -/
theorem sum_biUnion_inclusion_exclusion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (P : Finset ι) (C : ι → Finset α) (f : α → ℝ) :
    ∑ x ∈ P.biUnion C, f x =
      ∑ I ∈ P.powerset.erase ∅, (-1 : ℝ) ^ (I.card - 1) *
        ∑ x ∈ (P.biUnion C).filter (fun x ↦ ∀ i ∈ I, x ∈ C i), f x := by
  have hrhs : ∀ I ∈ P.powerset.erase ∅, (-1 : ℝ) ^ (I.card - 1) *
        ∑ x ∈ (P.biUnion C).filter (fun x ↦ ∀ i ∈ I, x ∈ C i), f x =
      ∑ x ∈ P.biUnion C, if ∀ i ∈ I, x ∈ C i then (-1 : ℝ) ^ (I.card - 1) * f x else 0 :=
    fun I _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  let Sx : Finset ι := P.filter fun i ↦ x ∈ C i
  obtain ⟨i, hiP, hxi⟩ := Finset.mem_biUnion.mp hx
  have hSx : Sx.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hiP, hxi⟩⟩
  have hsub : Sx.powerset.erase ∅ ⊆ P.powerset.erase ∅ := fun I hI ↦ by
    rw [Finset.mem_erase, Finset.mem_powerset] at hI ⊢
    exact ⟨hI.1, hI.2.trans (Finset.filter_subset _ P)⟩
  rw [← Finset.sum_subset hsub, Finset.sum_congr rfl (fun I hI ↦ ite_eq_left_iff.mpr fun hn ↦
    absurd (fun j hj ↦ (Finset.mem_filter.mp
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hI).2 hj)).2) hn),
    ← Finset.sum_mul, sum_powerset_erase_neg_one_pow_sub_one hSx, one_mul]
  intro I hIP hISx; rw [ite_eq_right_iff]; intro hmem; exfalso; apply hISx
  rw [Finset.mem_erase, Finset.mem_powerset] at hIP ⊢
  exact ⟨hIP.1, fun j hj ↦ Finset.mem_filter.mpr ⟨hIP.2 hj, hmem j hj⟩⟩

/-- Inclusion-Exclusion Observation (`TreeCover.tex:291-292`) grouped by cardinality `j`. -/
theorem sum_biUnion_powersetCard_inclusion_exclusion {ι α : Type*} [DecidableEq α]
    (P : Finset ι) (C : ι → Finset α) (f : α → ℝ) :
    ∑ x ∈ P.biUnion C, f x =
      ∑ j ∈ Finset.Icc 1 P.card, (-1 : ℝ) ^ (j - 1) *
        ∑ I ∈ P.powersetCard j,
          ∑ x ∈ (P.biUnion C).filter (fun x ↦ ∀ i ∈ I, x ∈ C i), f x := by
  classical
  rw [sum_biUnion_inclusion_exclusion P C f]
  have hpart : P.powerset.erase ∅ = (Finset.Icc 1 P.card).biUnion fun j ↦ P.powersetCard j := by
    ext I; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hne, hsub⟩ ↦ ⟨I.card,
        ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), Finset.card_le_card hsub⟩,
        hsub, rfl⟩,
      fun ⟨_, ⟨hj1, _⟩, hsub, hcard⟩ ↦
        ⟨fun h0 ↦ by rw [h0, Finset.card_empty] at hcard; omega, hsub⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 P.card : Set ℕ) fun j ↦ P.powersetCard j :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]

end InclusionExclusion

end TightSetAndInclusionExclusion

section ForestTightAndCancellation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Slack `|A| - 1 - ∑_{e ∈ E(G[A])} y(e)/(1 + u(e))` of LP forest inequality (6). -/
@[expose] noncomputable def forestSlack (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  (A.card : ℝ) - 1 - ∑ e ∈ inducedEdges G A, y e / (1 + I.u e)

theorem forestSlack_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    forestSlack I G y A = (A.card : ℝ) - 1 - ∑ e ∈ inducedEdges G A, y e / (1 + I.u e) := rfl

theorem forestSlack_nonneg_of_feasible (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    {A : Finset V} (hA : A.Nonempty) : 0 ≤ forestSlack I G y A := by
  rw [forestSlack_def]; linarith [hy.forest A hA]

/-- A nonempty vertex set `A` is forest-tight for `y` if LP forest inequality (6) holds with
equality. -/
@[expose] def IsForestTight (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) : Prop :=
  A.Nonempty ∧ forestSlack I G y A = 0

theorem isForestTight_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    IsForestTight I G y A ↔ A.Nonempty ∧ forestSlack I G y A = 0 := Iff.rfl

theorem forestSlack_union_add_inter (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) (A B : Finset V) :
    forestSlack I G y (A ∪ B) + forestSlack I G y (A ∩ B) +
        ∑ e ∈ crossingEdges G A B, y e / (1 + I.u e) =
      forestSlack I G y A + forestSlack I G y B := by
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have he := sum_inducedEdges_union_add_inter G (fun e ↦ y e / (1 + I.u e)) A B
  rw [forestSlack_def, forestSlack_def, forestSlack_def, forestSlack_def]; linarith

private lemma forestTight_union_inter_aux {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsForestTight I G y A) (hB : IsForestTight I G y B) (hAB : (A ∩ B).Nonempty) :
    IsForestTight I G y (A ∪ B) ∧ IsForestTight I G y (A ∩ B) := by
  have hid := forestSlack_union_add_inter I G y A B
  rw [((isForestTight_def I G y A).mp hA).2, ((isForestTight_def I G y B).mp hB).2] at hid
  have hneU : (A ∪ B).Nonempty :=
    (hAB.mono Finset.inter_subset_left).mono Finset.subset_union_left
  have h1 := forestSlack_nonneg_of_feasible I G hy hneU
  have h2 := forestSlack_nonneg_of_feasible I G hy hAB
  have h3 : 0 ≤ ∑ e ∈ crossingEdges G A B, y e / (1 + I.u e) :=
    Finset.sum_nonneg fun e _ ↦ div_nonneg (hy.nonneg e) (I.one_add_u_pos e).le
  exact ⟨⟨hneU, by linarith⟩, ⟨hAB, by linarith⟩⟩

/-- Union of intersecting forest-tight sets is forest-tight. -/
theorem isForestTight_union_of_isForestTight {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsForestTight I G y A) (hB : IsForestTight I G y B) (hAB : (A ∩ B).Nonempty) :
    IsForestTight I G y (A ∪ B) :=
  (forestTight_union_inter_aux hy hA hB hAB).1

/-- Intersection of intersecting forest-tight sets is forest-tight. -/
theorem isForestTight_inter_of_isForestTight {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {A B : Finset V}
    (hA : IsForestTight I G y A) (hB : IsForestTight I G y B) (hAB : (A ∩ B).Nonempty) :
    IsForestTight I G y (A ∩ B) :=
  (forestTight_union_inter_aux hy hA hB hAB).2

/-- `M_for ⊆ M_load` cancellation lemma: if `M` is forest-tight, `S` is load-tight, and
`M ∩ S` is nonempty, then `M ∩ S` is forest-tight. -/
theorem isForestTight_inter_of_isTightSet {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) {M S : Finset V}
    (hM : IsForestTight I G y M) (hS : IsTightSet I G y S) (hMS : (M ∩ S).Nonempty) :
    IsForestTight I G y (M ∩ S) := by
  have hMf := hM.2; have hSl := (isTightSet_def I G y S).mp hS
  have hU_load := slack_nonneg_of_feasible I G hy (M ∪ S)
  have hMS_for := forestSlack_nonneg_of_feasible I G hy hMS
  have hcard : ((M ∪ S).card : ℝ) + ((M ∩ S).card : ℝ) = (M.card : ℝ) + (S.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter M S
  have hb_split : ∑ v ∈ M ∪ S, I.b v = (∑ v ∈ S, I.b v) + ∑ v ∈ M \ S, I.b v := by
    rw [show M ∪ S = S ∪ (M \ S) by ext v; simp; tauto,
      Finset.sum_union disjoint_sdiff_self_right]
  have hb_nonneg : 0 ≤ ∑ v ∈ M \ S, I.b v := Finset.sum_nonneg fun v _ ↦ I.b_nonneg v
  have he_y := sum_inducedEdges_union_add_inter G y M S
  have hsub : inducedEdges G (M ∩ S) ⊆ inducedEdges G M :=
    inducedEdges_mono_right G Finset.inter_subset_left
  have he_sub := Finset.sum_sdiff hsub (f := y)
  have hx_sub := Finset.sum_sdiff hsub (f := fun e ↦ y e / (1 + I.u e))
  have hle_ux : ∑ e ∈ inducedEdges G M \ inducedEdges G (M ∩ S), y e / (1 + I.u e) ≤
      ∑ e ∈ inducedEdges G M \ inducedEdges G (M ∩ S), y e :=
    Finset.sum_le_sum fun e _ ↦ div_le_self (hy.nonneg e) (by linarith [I.u_nonneg e])
  have hcr : 0 ≤ ∑ e ∈ crossingEdges G M S, y e := Finset.sum_nonneg fun e _ ↦ hy.nonneg e
  rw [forestSlack_def] at hMf hMS_for; rw [slack_def] at hSl hU_load
  exact ⟨hMS, by rw [forestSlack_def]; linarith⟩

end ForestTightAndCancellation

section ComponentGkAndClaim3

section GkDefs

variable {V : Type*} [Fintype V]

/-- Subgraph `G_k` edge filter: `e_k` together with active edges of index `< k`
(`TreeCover.tex:238`). -/
@[expose] noncomputable def gkGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧
    (s(u, v) = (edgeSeq k).1 ∨
      ∃ j : Fin m, j < k ∧ (edgeSeq j).1 = s(u, v) ∧ 0 < y s(u, v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem gkGraph_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) (u v : V) :
    (gkGraph G edgeSeq k y).Adj u v ↔
      G.Adj u v ∧ (s(u, v) = (edgeSeq k).1 ∨
        ∃ j : Fin m, j < k ∧ (edgeSeq j).1 = s(u, v) ∧ 0 < y s(u, v)) := Iff.rfl

theorem gkGraph_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    gkGraph G edgeSeq k y ≤ G := fun _ _ h ↦ h.1

/-- Connected component `V(G_k)` of `e_k` in `gkGraph G edgeSeq k y` (`TreeCover.tex:238`). -/
@[expose] noncomputable def gkVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ u ∈ (edgeSeq k).1, (gkGraph G edgeSeq k y).Reachable u v)
    (Classical.decPred _) Finset.univ

theorem gkVerts_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    gkVerts G edgeSeq k y = @Finset.filter V
      (fun v ↦ ∃ u ∈ (edgeSeq k).1, (gkGraph G edgeSeq k y).Reachable u v)
      (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_gkVerts_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ} {v : V} :
    v ∈ gkVerts G edgeSeq k y ↔
      ∃ u ∈ (edgeSeq k).1, (gkGraph G edgeSeq k y).Reachable u v := by
  rw [gkVerts_def, @Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)

theorem gkVerts_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    (gkVerts G edgeSeq k y).Nonempty := by
  induction h : (edgeSeq k).1 using Sym2.inductionOn with
  | _ u _ =>
    exact ⟨u, mem_gkVerts_iff.mpr ⟨u, h ▸ Sym2.mem_iff.mpr (Or.inl rfl),
      SimpleGraph.Reachable.refl u⟩⟩

theorem mem_gkVerts_of_mem_edge_k {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ}
    {u : V} (hu : u ∈ (edgeSeq k).1) : u ∈ gkVerts G edgeSeq k y :=
  mem_gkVerts_iff.mpr ⟨u, hu, SimpleGraph.Reachable.refl u⟩

/-- Set `Γ` of active edges (`y e > 0`) with index `> k` incident to `V(G_k)`
(`TreeCover.tex:238`). -/
@[expose] noncomputable def gammaEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ 0 < y e ∧
    (∃ j : Fin m, k < j ∧ (edgeSeq j).1 = e) ∧ ∃ v ∈ e, v ∈ gkVerts G edgeSeq k y)
    (Classical.decPred _) G.edgeFinset

theorem gammaEdges_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    gammaEdges G edgeSeq k y = @Finset.filter (Sym2 V) (fun e ↦ 0 < y e ∧
      (∃ j : Fin m, k < j ∧ (edgeSeq j).1 = e) ∧ ∃ v ∈ e, v ∈ gkVerts G edgeSeq k y)
      (Classical.decPred _) G.edgeFinset := rfl

@[simp] theorem mem_gammaEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ} {e : Sym2 V} :
    e ∈ gammaEdges G edgeSeq k y ↔ e ∈ G.edgeFinset ∧ 0 < y e ∧
      (∃ j : Fin m, k < j ∧ (edgeSeq j).1 = e) ∧ ∃ v ∈ e, v ∈ gkVerts G edgeSeq k y := by
  rw [gammaEdges_def, @Finset.mem_filter]

/-- Common intersection `⋂_{S ∈ P} S` of a family `P` of vertex sets. -/
@[expose] noncomputable def tightInter (P : Finset (Finset V)) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ S ∈ P, v ∈ S) (Classical.decPred _) Finset.univ

theorem tightInter_def (P : Finset (Finset V)) :
    tightInter P = @Finset.filter V (fun v ↦ ∀ S ∈ P, v ∈ S) (Classical.decPred _) Finset.univ :=
  rfl

@[simp] theorem mem_tightInter_iff {P : Finset (Finset V)} {v : V} :
    v ∈ tightInter P ↔ ∀ S ∈ P, v ∈ S := by
  rw [tightInter_def, @Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)

end GkDefs

section GkClaim3

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma nonempty_of_mem_inducedEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {e : Sym2 V} (he : e ∈ inducedEdges G A) : A.Nonempty := by
  induction h : e using Sym2.inductionOn with
  | _ u _ => exact ⟨u, (mem_inducedEdges_iff.mp he).2 u (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))⟩

theorem mem_inducedEdges_gkVerts_k (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    (edgeSeq k).1 ∈ inducedEdges G (gkVerts G edgeSeq k y) :=
  mem_inducedEdges_iff.mpr ⟨(edgeSeq k).2, fun _ hw ↦ mem_gkVerts_of_mem_edge_k hw⟩

theorem mem_inducedEdges_gkVerts_of_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ}
    {j : Fin m} (hj : j < k) (hpos : 0 < y (edgeSeq j).1)
    {u : V} (hu_e : u ∈ (edgeSeq j).1) (hu_gk : u ∈ gkVerts G edgeSeq k y) :
    (edgeSeq j).1 ∈ inducedEdges G (gkVerts G edgeSeq k y) := by
  obtain ⟨u₀, hu₀, hreach⟩ := mem_gkVerts_iff.mp hu_gk
  refine mem_inducedEdges_iff.mpr ⟨(edgeSeq j).2, fun w hw ↦ ?_⟩
  by_cases hwu : w = u
  · exact hwu ▸ mem_gkVerts_iff.mpr ⟨u₀, hu₀, hreach⟩
  · have hpair : (edgeSeq j).1 = s(u, w) := by
      induction h : (edgeSeq j).1 using Sym2.inductionOn with
      | _ a b =>
        rw [h, Sym2.mem_iff] at hu_e hw
        rcases hu_e with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact absurd rfl hwu | rfl | exact Sym2.eq_swap
    have hadjG : G.Adj u w := by
      have hm := SimpleGraph.mem_edgeFinset.mp (edgeSeq j).2
      rwa [hpair, SimpleGraph.mem_edgeSet] at hm
    exact mem_gkVerts_iff.mpr ⟨u₀, hu₀, hreach.trans ((gkGraph_adj_iff G edgeSeq k y u w).mpr
      ⟨hadjG, Or.inr ⟨j, hj, hpair, hpair ▸ hpos⟩⟩).reachable⟩

/-- Family `𝒯` of tight sets containing `V(G_k)` (`TreeCover.tex:242`). -/
@[expose] noncomputable def tightFamilyGk (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m)
    (y : Sym2 V → ℝ) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun B ↦ gkVerts G edgeSeq k y ⊆ B ∧ IsTightSet I G y B)
    (Classical.decPred _) Finset.univ

theorem tightFamilyGk_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ) :
    tightFamilyGk I G edgeSeq k y = @Finset.filter (Finset V)
      (fun B ↦ gkVerts G edgeSeq k y ⊆ B ∧ IsTightSet I G y B)
      (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_tightFamilyGk_iff {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ}
    {B : Finset V} :
    B ∈ tightFamilyGk I G edgeSeq k y ↔ gkVerts G edgeSeq k y ⊆ B ∧ IsTightSet I G y B := by
  rw [tightFamilyGk_def, @Finset.mem_filter]; exact and_iff_right (Finset.mem_univ B)

/-- Vertices `V_I = (⋂_{S ∈ I} S) \ V(G_k)` outside `G_k` (`TreeCover.tex:261`). -/
@[expose] noncomputable def outsideGk (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ)
    (P : Finset (Finset V)) : Finset V :=
  tightInter P \ gkVerts G edgeSeq k y

theorem outsideGk_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ)
    (P : Finset (Finset V)) :
    outsideGk G edgeSeq k y P = tightInter P \ gkVerts G edgeSeq k y := rfl

/-- Active edges `Δ_I = Γ ∩ E(G_{x*}[⋂_{S ∈ I} S])` (`TreeCover.tex:261`). -/
@[expose] noncomputable def deltaEdgesGk (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ)
    (P : Finset (Finset V)) : Finset (Sym2 V) :=
  gammaEdges G edgeSeq k y ∩ inducedEdges G (tightInter P)

theorem deltaEdgesGk_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset) (k : Fin m) (y : Sym2 V → ℝ)
    (P : Finset (Finset V)) :
    deltaEdgesGk G edgeSeq k y P = gammaEdges G edgeSeq k y ∩ inducedEdges G (tightInter P) := rfl

theorem mem_deltaEdgesGk_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ}
    {P : Finset (Finset V)} {e : Sym2 V} :
    e ∈ deltaEdgesGk G edgeSeq k y P ↔
      e ∈ gammaEdges G edgeSeq k y ∧ e ∈ inducedEdges G (tightInter P) := by
  rw [deltaEdgesGk_def, Finset.mem_inter]

theorem mem_deltaEdgesGk_supportGraph_iff (I : TreeCoverInstance V) {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} [DecidableRel (supportGraph G (xOfY I y)).Adj]
    {P : Finset (Finset V)} {e : Sym2 V} :
    e ∈ deltaEdgesGk G edgeSeq k y P ↔ e ∈ gammaEdges G edgeSeq k y ∧
      e ∈ inducedEdges (supportGraph G (xOfY I y)) (tightInter P) := by
  rw [mem_deltaEdgesGk_iff, mem_inducedEdges_supportGraph_iff]
  exact and_congr_right fun he ↦ ⟨fun hm ↦ ⟨hm, by
    rw [xOfY_apply]; exact div_pos (mem_gammaEdges_iff.mp he).2.1 (I.one_add_u_pos e)⟩, And.left⟩

private lemma slack_eq_sum_supportGraph (I : TreeCoverInstance V) {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    [DecidableRel (supportGraph G (xOfY I y)).Adj] (A : Finset V) :
    slack I G y A = (∑ v ∈ A, (1 - I.b v)) -
      ∑ e ∈ inducedEdges (supportGraph G (xOfY I y)) A, y e := by
  rw [slack_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
  rw [← Finset.sum_subset (inducedEdges_mono_left (supportGraph_le G (xOfY I y)) A)]
  intro e heG heH; rw [mem_inducedEdges_supportGraph_iff] at heH
  have hle : xOfY I y e ≤ 0 := not_lt.mp fun h ↦ heH ⟨heG, h⟩
  rw [xOfY_apply, div_nonpos_iff] at hle
  exact le_antisymm (hle.elim (fun h ↦ absurd h.2 (not_le_of_gt (I.one_add_u_pos e))) And.left)
    (hy.nonneg e)

private lemma tightInter_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m} {y : Sym2 V → ℝ}
    {P : Finset (Finset V)} (hsub : ∀ S ∈ P, gkVerts G edgeSeq k y ⊆ S) :
    tightInter P = outsideGk G edgeSeq k y P ∪ gkVerts G edgeSeq k y ∧
      Disjoint (outsideGk G edgeSeq k y P) (gkVerts G edgeSeq k y) := by
  refine ⟨?_, disjoint_sdiff_self_left⟩
  ext v; simp only [outsideGk_def, Finset.mem_union, Finset.mem_sdiff, mem_tightInter_iff]
  exact ⟨fun hv ↦ if h : v ∈ gkVerts G edgeSeq k y then Or.inr h else Or.inl ⟨hv, h⟩,
    fun h ↦ h.elim And.left fun hgk S hS ↦ hsub S hS hgk⟩

private lemma inducedEdges_supportGraph_tightInter_split (I : TreeCoverInstance V)
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset}
    {k : Fin m} {y : Sym2 V → ℝ} [DecidableRel (supportGraph G (xOfY I y)).Adj]
    {P : Finset (Finset V)} (hsub : ∀ S ∈ P, gkVerts G edgeSeq k y ⊆ S)
    (hno : ∀ e ∈ gammaEdges G edgeSeq k y, e ∉ inducedEdges G (gkVerts G edgeSeq k y)) :
    inducedEdges (supportGraph G (xOfY I y)) (tightInter P) =
      inducedEdges (supportGraph G (xOfY I y)) (outsideGk G edgeSeq k y P) ∪
        deltaEdgesGk G edgeSeq k y P ∪
        inducedEdges (supportGraph G (xOfY I y)) (gkVerts G edgeSeq k y) ∧
      Disjoint (inducedEdges (supportGraph G (xOfY I y)) (outsideGk G edgeSeq k y P))
        (deltaEdgesGk G edgeSeq k y P) ∧
      Disjoint (inducedEdges (supportGraph G (xOfY I y)) (outsideGk G edgeSeq k y P) ∪
          deltaEdgesGk G edgeSeq k y P)
        (inducedEdges (supportGraph G (xOfY I y)) (gkVerts G edgeSeq k y)) := by
  let H := supportGraph G (xOfY I y); let Gk := gkVerts G edgeSeq k y
  let Vp := outsideGk G edgeSeq k y P; let Dp := deltaEdgesGk G edgeSeq k y P
  have hdisj1 : Disjoint (inducedEdges H Vp) Dp := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨v, hve, hvGk⟩ := (mem_gammaEdges_iff.mp (mem_deltaEdgesGk_iff.mp h2).1).2.2.2
    (Finset.mem_sdiff.mp ((mem_inducedEdges_iff.mp h1).2 v hve)).2 hvGk
  have hdisj2 : Disjoint (inducedEdges H Vp ∪ Dp) (inducedEdges H Gk) :=
    Finset.disjoint_left.mpr fun e h12 hGk ↦ by
      rw [mem_inducedEdges_supportGraph_iff] at hGk
      rcases Finset.mem_union.mp h12 with hVp | hD
      · induction h : e using Sym2.inductionOn with
        | _ a _ =>
          exact (Finset.mem_sdiff.mp ((mem_inducedEdges_iff.mp hVp).2 a
            (h ▸ Sym2.mem_iff.mpr (Or.inl rfl)))).2
            ((mem_inducedEdges_iff.mp hGk.1).2 a (h ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
      · exact hno e (mem_deltaEdgesGk_iff.mp hD).1 hGk.1
  refine ⟨Finset.Subset.antisymm (fun e he ↦ ?_) (Finset.union_subset
    (Finset.union_subset (inducedEdges_mono_right H Finset.sdiff_subset)
      fun _ h ↦ ((mem_deltaEdgesGk_supportGraph_iff I).mp h).2)
    (inducedEdges_mono_right H fun _ hv ↦ mem_tightInter_iff.mpr fun S hS ↦ hsub S hS hv)),
    hdisj1, hdisj2⟩
  rw [mem_inducedEdges_supportGraph_iff] at he
  have hypos : 0 < y e := by
    have h := he.2; rwa [xOfY_apply, div_pos_iff_of_pos_right (I.one_add_u_pos e)] at h
  by_cases hall : ∀ v ∈ e, v ∈ Gk
  · exact Finset.mem_union_right _ ((mem_inducedEdges_supportGraph_iff G (xOfY I y)).mpr
      ⟨mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he.1).1, hall⟩, he.2⟩)
  · by_cases hnone : ∀ v ∈ e, v ∉ Gk
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((mem_inducedEdges_supportGraph_iff G (xOfY I y)).mpr ⟨mem_inducedEdges_iff.mpr
          ⟨(mem_inducedEdges_iff.mp he.1).1, fun v hv ↦
            Finset.mem_sdiff.mpr ⟨(mem_inducedEdges_iff.mp he.1).2 v hv, hnone v hv⟩⟩, he.2⟩))
    · push Not at hall hnone
      obtain ⟨u, hue, huGk⟩ := hnone; obtain ⟨w, hwe, hwNot⟩ := hall
      have heG := (mem_inducedEdges_iff.mp he.1).1
      let j : Fin m := edgeSeq.symm ⟨e, heG⟩
      have hj_eq : (edgeSeq j).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
      have hlt_j : k < j := by
        rcases lt_trichotomy j k with hlt | hjk | hgt
        · exact absurd ((mem_inducedEdges_iff.mp (hj_eq ▸ mem_inducedEdges_gkVerts_of_lt hlt
            (hj_eq.symm ▸ hypos) (hj_eq.symm ▸ hue) huGk)).2 w hwe) hwNot
        · exact absurd (mem_gkVerts_of_mem_edge_k (hjk ▸ hj_eq ▸ hwe)) hwNot
        · exact hgt
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_deltaEdgesGk_iff.mpr
        ⟨mem_gammaEdges_iff.mpr ⟨heG, hypos, ⟨j, hlt_j, hj_eq⟩, ⟨u, hue, huGk⟩⟩, he.1⟩))

theorem not_isTightSet_gkVerts_of_no_internal {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    (hagree : ∀ j : Fin m, j < k → y (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1)
    (hlt : y (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1)
    (hno : ∀ e ∈ gammaEdges G edgeSeq k y, e ∉ inducedEdges G (gkVerts G edgeSeq k y)) :
    ¬ IsTightSet I G y (gkVerts G edgeSeq k y) := by
  let Gk := gkVerts G edgeSeq k y
  have hle_sum : ∑ e ∈ inducedEdges G Gk, y e < ∑ e ∈ inducedEdges G Gk, algoY I G edgeSeq e := by
    refine Finset.sum_lt_sum (fun e he ↦ ?_)
      ⟨(edgeSeq k).1, mem_inducedEdges_gkVerts_k G edgeSeq k y, hlt⟩
    let j : Fin m := edgeSeq.symm ⟨e, (mem_inducedEdges_iff.mp he).1⟩
    have hj_eq : (edgeSeq j).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
    rw [← hj_eq]
    rcases lt_trichotomy j k with hj_lt | hjk | hj_gt
    · exact (hagree j hj_lt).le
    · rw [hjk]; exact hlt.le
    · have hy0 : y (edgeSeq j).1 = 0 := by
        by_contra hne0
        induction hje : (edgeSeq j).1 using Sym2.inductionOn with
        | _ a _ =>
          exact hno _ (mem_gammaEdges_iff.mpr ⟨(edgeSeq j).2,
            lt_of_le_of_ne (hy.nonneg _) (Ne.symm hne0), ⟨j, hj_gt, rfl⟩,
            ⟨a, hje ▸ Sym2.mem_iff.mpr (Or.inl rfl),
              (mem_inducedEdges_iff.mp (hj_eq ▸ he)).2 a
                (hje ▸ Sym2.mem_iff.mpr (Or.inl rfl))⟩⟩) (hj_eq ▸ he)
      rw [hy0]; exact algoY_nonneg I G edgeSeq _
  have halgo_load := (algoY_isLPFeasibleY I G edgeSeq).load Gk
  rw [isTightSet_iff_sum_eq]; linarith

private lemma slack_biUnion_tightInter_ie {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    (hno : ∀ e ∈ gammaEdges G edgeSeq k y, e ∉ inducedEdges G (gkVerts G edgeSeq k y))
    {Q : Finset (Finset V)} (hQne : Q.Nonempty) (hQT : Q ⊆ tightFamilyGk I G edgeSeq k y) :
    slack I G y (Q.biUnion id) =
      slack I G y (gkVerts G edgeSeq k y) +
        ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ J.card *
          ((∑ e ∈ deltaEdgesGk G edgeSeq k y J, y e) -
            slack I G y (outsideGk G edgeSeq k y J)) := by
  classical
  let H := supportGraph G (xOfY I y)
  have hQ_sub : ∀ S ∈ Q, gkVerts G edgeSeq k y ⊆ S :=
    fun S hS ↦ (mem_tightFamilyGk_iff.mp (hQT hS)).1
  have hV_ie : ∑ v ∈ Q.biUnion id, (1 - I.b v) =
      ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) * ∑ v ∈ tightInter J, (1 - I.b v) := by
    rw [sum_biUnion_inclusion_exclusion Q id (fun v ↦ 1 - I.b v)]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_; congr 2; ext v
    obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
    simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, mem_tightInter_iff]
    exact ⟨And.right, fun hv ↦ ⟨⟨S₀, Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2 hS₀,
      hv S₀ hS₀⟩, hv⟩⟩
  have hE_ie : ∑ e ∈ inducedEdges H (Q.biUnion id), y e =
      ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) *
        ∑ e ∈ inducedEdges H (tightInter J), y e := by
    rw [inducedEdges_supportGraph_biUnion_of_isTightSet hy
        (fun S hS ↦ (mem_tightFamilyGk_iff.mp (hQT hS)).2),
      sum_biUnion_inclusion_exclusion Q (fun S ↦ inducedEdges H S) y]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_; congr 2; ext e
    obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_inducedEdges_iff]
    exact ⟨fun ⟨_, he⟩ ↦ ⟨(he S₀ hS₀).1, fun v hv ↦ mem_tightInter_iff.mpr fun S hS ↦
        (he S hS).2 v hv⟩,
      fun ⟨heH, hv⟩ ↦ ⟨⟨S₀, Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2 hS₀,
        ⟨heH, fun v hve ↦ mem_tightInter_iff.mp (hv v hve) S₀ hS₀⟩⟩,
        fun S hS ↦ ⟨heH, fun v hve ↦ mem_tightInter_iff.mp (hv v hve) S hS⟩⟩⟩
  have hfact : ∑ J ∈ Q.powerset.erase ∅,
      ((-1 : ℝ) ^ (J.card - 1) * ∑ v ∈ tightInter J, (1 - I.b v) -
        (-1 : ℝ) ^ (J.card - 1) * ∑ e ∈ inducedEdges H (tightInter J), y e) =
      ∑ J ∈ Q.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) *
        ((∑ v ∈ tightInter J, (1 - I.b v)) - ∑ e ∈ inducedEdges H (tightInter J), y e) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgk_one : slack I G y (gkVerts G edgeSeq k y) =
      ∑ J ∈ Q.powerset.erase ∅,
        (-1 : ℝ) ^ (J.card - 1) * slack I G y (gkVerts G edgeSeq k y) := by
    rw [← Finset.sum_mul, sum_powerset_erase_neg_one_pow_sub_one hQne, one_mul]
  rw [slack_eq_sum_supportGraph I hy (Q.biUnion id), hV_ie, hE_ie, ← Finset.sum_sub_distrib,
    hfact]; conv_rhs => rw [hgk_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJ_ne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
  have hJ_gk : ∀ S ∈ J, gkVerts G edgeSeq k y ⊆ S :=
    fun S hS ↦ hQ_sub S (Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2 hS)
  obtain ⟨hsplit_v, hdisj_v⟩ := tightInter_split hJ_gk
  obtain ⟨hsplit_e, hdisj_e1, hdisj_e2⟩ := inducedEdges_supportGraph_tightInter_split I hJ_gk hno
  have hpow : (-1 : ℝ) ^ J.card = -(-1 : ℝ) ^ (J.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hJ_ne.card_pos, pow_succ]
    ring
  rw [hsplit_e, Finset.sum_union hdisj_e2, Finset.sum_union hdisj_e1, hsplit_v,
    Finset.sum_union hdisj_v, slack_eq_sum_supportGraph I hy (outsideGk G edgeSeq k y J),
    slack_eq_sum_supportGraph I hy (gkVerts G edgeSeq k y), hpow]
  ring

/-- Key inductive identity in Claim 3 (`TreeCover.tex:269-270`): for any nonempty collection
`P ⊆ tightFamilyGk`, `y*(Δ_P) - σ*(V_P) = σ*(V(G_k))`. -/
theorem claim3_delta_sub_slack_eq {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    (hno : ∀ e ∈ gammaEdges G edgeSeq k y, e ∉ inducedEdges G (gkVerts G edgeSeq k y))
    {P : Finset (Finset V)} (hP : P.Nonempty) (hPT : P ⊆ tightFamilyGk I G edgeSeq k y) :
    (∑ e ∈ deltaEdgesGk G edgeSeq k y P, y e) - slack I G y (outsideGk G edgeSeq k y P) =
      slack I G y (gkVerts G edgeSeq k y) := by
  classical
  have hrec : ∀ n : ℕ, ∀ Q : Finset (Finset V), Q.card = n → Q.Nonempty →
      Q ⊆ tightFamilyGk I G edgeSeq k y →
      (∑ e ∈ deltaEdgesGk G edgeSeq k y Q, y e) - slack I G y (outsideGk G edgeSeq k y Q) =
        slack I G y (gkVerts G edgeSeq k y) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Q hQcard hQne hQT
      have hZ_tight : slack I G y (Q.biUnion id) = 0 := (isTightSet_def I G y _).mp
        (isTightSet_biUnion hy fun S hS ↦ (mem_tightFamilyGk_iff.mp (hQT hS)).2)
      have hZ_eq := slack_biUnion_tightInter_ie hy hno hQne hQT
      have hQ_mem : Q ∈ Q.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hQne.ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
      rw [← Finset.add_sum_erase (Q.powerset.erase ∅) _ hQ_mem] at hZ_eq
      have hrest : ∑ J ∈ (Q.powerset.erase ∅).erase Q, (-1 : ℝ) ^ J.card *
            ((∑ e ∈ deltaEdgesGk G edgeSeq k y J, y e) -
              slack I G y (outsideGk G edgeSeq k y J)) =
          (∑ J ∈ (Q.powerset.erase ∅).erase Q, (-1 : ℝ) ^ J.card) *
            slack I G y (gkVerts G edgeSeq k y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hJ_em := Finset.mem_erase.mp (Finset.mem_erase.mp hJ).2
        have hJsubQ := Finset.mem_powerset.mp hJ_em.2
        rw [ih J.card (hQcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hJsubQ, (Finset.mem_erase.mp hJ).1⟩)) J rfl
          (Finset.nonempty_iff_ne_empty.mpr hJ_em.1) (hJsubQ.trans hQT)]
      have hcoef : 1 + ∑ J ∈ (Q.powerset.erase ∅).erase Q, (-1 : ℝ) ^ J.card =
          -(-1 : ℝ) ^ Q.card := by
        have h0 := sum_powerset_neg_one_pow_eq_zero hQne
        rw [← Finset.add_sum_erase Q.powerset (fun J ↦ (-1 : ℝ) ^ J.card)
          (Finset.mem_powerset.mpr (Finset.empty_subset Q)),
          ← Finset.add_sum_erase (Q.powerset.erase ∅) (fun J ↦ (-1 : ℝ) ^ J.card) hQ_mem] at h0
        simp only [Finset.card_empty, pow_zero] at h0; linarith
      rw [hrest, hZ_tight] at hZ_eq
      have hmul : (-1 : ℝ) ^ Q.card *
          ((∑ e ∈ deltaEdgesGk G edgeSeq k y Q, y e) -
            slack I G y (outsideGk G edgeSeq k y Q) - slack I G y (gkVerts G edgeSeq k y)) =
          0 := by
        have hlin : (1 + ∑ J ∈ (Q.powerset.erase ∅).erase Q, (-1 : ℝ) ^ J.card) *
            slack I G y (gkVerts G edgeSeq k y) =
            -((-1 : ℝ) ^ Q.card * slack I G y (gkVerts G edgeSeq k y)) := by rw [hcoef]; ring
        linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (by norm_num))]
  exact hrec P.card P rfl hP hPT

/-- Claim 3 (`TreeCover.tex:269-270`) specialized to `|J| ≥ 2` inside `S ⊆ tightFamilyGk`. -/
theorem claim3_delta_sub_slack_eq_of_two_le {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    (hno : ∀ e ∈ gammaEdges G edgeSeq k y, e ∉ inducedEdges G (gkVerts G edgeSeq k y))
    {S J : Finset (Finset V)} (hST : S ⊆ tightFamilyGk I G edgeSeq k y)
    (hJS : J ⊆ S) (hJ2 : 2 ≤ J.card) :
    (∑ e ∈ deltaEdgesGk G edgeSeq k y J, y e) - slack I G y (outsideGk G edgeSeq k y J) =
      slack I G y (gkVerts G edgeSeq k y) :=
  claim3_delta_sub_slack_eq hy hno (Finset.card_pos.mp (by omega)) (hJS.trans hST)

/-- Claim 3 (`TreeCover.tex:241-244`): every tight set containing `V(G_k)` shares a common edge
in `Γ` (covering `𝒯 = ∅`, `|𝒯| = 1`, and `|𝒯| ≥ 2`). -/
theorem claim3_gamma_inter_tight_nonempty {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y)
    (hagree : ∀ j : Fin m, j < k → y (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1)
    (hlt : y (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1)
    (hΓ : (gammaEdges G edgeSeq k y).Nonempty) :
    ∃ f ∈ gammaEdges G edgeSeq k y,
      ∀ B ∈ tightFamilyGk I G edgeSeq k y, f ∈ inducedEdges G B ∧ 0 < xOfY I y f := by
  by_cases hex : ∃ f ∈ gammaEdges G edgeSeq k y, f ∈ inducedEdges G (gkVerts G edgeSeq k y)
  · obtain ⟨f, hfΓ, hfGk⟩ := hex
    exact ⟨f, hfΓ, fun B hB ↦ ⟨inducedEdges_mono_right G (mem_tightFamilyGk_iff.mp hB).1 hfGk,
      by rw [xOfY_apply]; exact div_pos (mem_gammaEdges_iff.mp hfΓ).2.1 (I.one_add_u_pos f)⟩⟩
  · push Not at hex
    have hnot_tight := not_isTightSet_gkVerts_of_no_internal hy hagree hlt hex
    have hpos_gk : 0 < slack I G y (gkVerts G edgeSeq k y) := lt_of_le_of_ne
      (slack_nonneg_of_feasible I G hy _) fun h ↦ hnot_tight ((isTightSet_def I G y _).mpr h.symm)
    let T := tightFamilyGk I G edgeSeq k y
    by_cases hTne : T.Nonempty
    · have hEq := claim3_delta_sub_slack_eq hy hex hTne Finset.Subset.rfl
      have hslack_v := slack_nonneg_of_feasible I G hy (outsideGk G edgeSeq k y T)
      obtain ⟨f, hfD, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith :
        0 < ∑ e ∈ deltaEdgesGk G edgeSeq k y T, y e).ne'
      obtain ⟨hfΓ, hfI⟩ := mem_deltaEdgesGk_iff.mp hfD
      exact ⟨f, hfΓ, fun B hB ↦ ⟨inducedEdges_mono_right G
        (fun _ hv ↦ mem_tightInter_iff.mp hv B hB) hfI,
        by rw [xOfY_apply]; exact div_pos (mem_gammaEdges_iff.mp hfΓ).2.1 (I.one_add_u_pos f)⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      obtain ⟨f, hfΓ⟩ := hΓ
      exact ⟨f, hfΓ, fun B hB ↦ absurd (by change B ∈ T at hB; rwa [hTne] at hB)
        (Finset.notMem_empty _)⟩

end GkClaim3

end ComponentGkAndClaim3

section CompactnessAndLPOptimality

variable {V : Type*} [Fintype V] [DecidableEq V]

private def shiftY {α : Type*} [DecidableEq α] (y : α → ℝ) (ek f : α) (a b : ℝ) (e : α) : ℝ :=
  y e + (if e = ek then a else 0) - if e = f then b else 0

private lemma sum_shiftY_mul {α : Type*} [DecidableEq α] (E : Finset α) (c y : α → ℝ)
    (ek f : α) (a b : ℝ) :
    ∑ e ∈ E, c e * shiftY y ek f a b e =
      (∑ e ∈ E, c e * y e) + (if ek ∈ E then c ek * a else 0) -
        if f ∈ E then c f * b else 0 := by
  have h : ∀ e ∈ E, c e * shiftY y ek f a b e =
      c e * y e + (if e = ek then c e * a else 0) - if e = f then c e * b else 0 :=
    fun e _ ↦ by dsimp only [shiftY]; split_ifs <;> ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']

private lemma lpObjY_shiftY_sub {I : TreeCoverInstance V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {y : Sym2 V → ℝ} {ek f : Sym2 V} (hek : ek ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset)
    (a b : ℝ) :
    lpObjY I G (shiftY y ek f a b) - lpObjY I G y =
      ((I.c ek - I.gamma) / (1 + I.u ek)) * a - ((I.c f - I.gamma) / (1 + I.u f)) * b := by
  rw [lpObjY_eq_sum_reduced, lpObjY_eq_sum_reduced, sum_shiftY_mul]
  simp only [hek, hf, ↓reduceIte]; ring

private noncomputable def posMin {α : Type*} (S : Finset α) (g : α → ℝ) : ℝ :=
  if h : S.Nonempty then (S.image g).min' (h.image g) else 1

private lemma posMin_pos {α : Type*} {S : Finset α} {g : α → ℝ}
    (hg : ∀ a ∈ S, 0 < g a) : 0 < posMin S g := by
  rw [posMin]; split_ifs with h
  · rw [Finset.lt_min'_iff]; intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hg a ha
  · norm_num

private lemma posMin_le {α : Type*} {S : Finset α} {g : α → ℝ} {a : α} (ha : a ∈ S) :
    posMin S g ≤ g a := by
  have h : S.Nonempty := ⟨a, ha⟩
  rw [posMin]; split_ifs; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isCompact_feasibleYSet (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsCompact { y : Sym2 V → ℝ | IsLPFeasibleY I G y } := by
  have hbox : IsCompact (Set.univ.pi fun e : Sym2 V ↦ Set.Icc (0 : ℝ) (1 + I.u e)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : { y : Sym2 V → ℝ | IsLPFeasibleY I G y } =
      (⋂ (e : Sym2 V) (_ : e ∉ G.edgeFinset), { y | y e = 0 }) ∩
      (⋂ e : Sym2 V, { y | 0 ≤ y e }) ∩ (⋂ e : Sym2 V, { y | y e ≤ 1 + I.u e }) ∩
      (⋂ (A : Finset V) (_ : A.Nonempty),
        { y | ∑ e ∈ inducedEdges G A, y e / (1 + I.u e) ≤ (A.card : ℝ) - 1 }) ∩
      (⋂ A : Finset V,
        { y | ∑ e ∈ inducedEdges G A, y e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v }) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨⟨⟨h.support_subset, h.nonneg⟩, h.le_one_add_u⟩, h.forest⟩, h.load⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
  have hclosed : IsClosed { y : Sym2 V → ℝ | IsLPFeasibleY I G y } := by
    rw [heq]
    refine (((((isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply e) continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _))).inter
      (isClosed_iInter fun _ ↦ isClosed_le (continuous_apply _) continuous_const)).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le
        (continuous_sum_finset _ _ fun e _ ↦ (continuous_apply e).div_const _)
        continuous_const)).inter
      (isClosed_iInter fun _ ↦ isClosed_le
        (continuous_sum_finset _ _ fun e _ ↦ continuous_apply e) continuous_const))
  exact hbox.of_isClosed_subset hclosed fun y hy e _ ↦ ⟨hy.nonneg e, hy.le_one_add_u e⟩

omit [DecidableEq V] in
private lemma continuous_lpObjY (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Continuous (lpObjY I G) := by
  rw [show lpObjY I G = _ from funext (lpObjY_def I G)]
  exact (continuous_sum_finset _ _ fun e _ ↦ continuous_const.mul (continuous_apply e)).add
    (continuous_const.mul (continuous_const.sub
      (continuous_sum_finset _ _ fun e _ ↦ (continuous_apply e).div_const _)))

private lemma algoY_not_lt_yStar {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {yStar : Sym2 V → ℝ} (hyStar : IsLPFeasibleY I G yStar)
    (hagree : ∀ j : Fin m, j < k → yStar (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1) :
    yStar (edgeSeq k).1 ≤ algoY I G edgeSeq (edgeSeq k).1 := by
  by_contra hgt; push Not at hgt
  let ek := (edgeSeq k).1; let partk := (algoState I G edgeSeq k.castSucc).part
  let hit := algoHit partk ek
  have hy_le_from : ∀ {A : Finset V}, A ∈ partk → ∀ e ∈ inducedEdges G A,
      algoY I G edgeSeq e ≤ yStar e := fun {A} hAp e heA ↦ by
    let j : Fin m := edgeSeq.symm ⟨e, (mem_inducedEdges_iff.mp heA).1⟩
    have hj_eq : (edgeSeq j).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
    rw [← hj_eq]
    by_cases hjk : j < k
    · exact (hagree j hjk).symm.le
    · rw [(algoY_eq_zero_of_mem_inducedEdges_le hAp (hj_eq.symm ▸ heA)
        (Nat.le_of_not_lt hjk)).1]; exact hyStar.nonneg _
  by_cases hhit : hit.card = 2
  · obtain ⟨A₁, hA₁p, A₂, hA₂p, hA₁₂, heq_hit, u₀, hu₀, v₀, hv₀, hek_uv⟩ :=
      algoHit_card_eq_two_spec hhit
    have hdisj : Disjoint A₁ A₂ := algoState_part_disjoint hA₁p hA₂p hA₁₂
    have hek_uv' : ek = s(u₀, v₀) := hek_uv
    have hek_cross : ek ∈ crossingEdges G A₁ A₂ := mem_crossingEdges_iff.mpr
      ⟨mem_inducedEdges_iff.mpr ⟨(edgeSeq k).2, fun w hw ↦ by
        rw [hek_uv', Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;>
          [exact Finset.mem_union_left _ hu₀; exact Finset.mem_union_right _ hv₀]⟩,
      fun h ↦ Finset.disjoint_left.mp hdisj ((mem_inducedEdges_iff.mp h).2 v₀
        (hek_uv' ▸ Sym2.mem_iff.mpr (Or.inr rfl))) hv₀,
      fun h ↦ Finset.disjoint_left.mp hdisj hu₀ ((mem_inducedEdges_iff.mp h).2 u₀
        (hek_uv' ▸ Sym2.mem_iff.mpr (Or.inl rfl)))⟩
    have hsum_le_algo : slack I G (algoY I G edgeSeq) A₁ + slack I G (algoY I G edgeSeq) A₂ ≤
        algoY I G edgeSeq ek := by
      have hlt_u : algoY I G edgeSeq ek < 1 + I.u ek :=
        lt_of_lt_of_le hgt (hyStar.le_one_add_u ek)
      rcases eq_or_lt_of_le (algoY_nonneg I G edgeSeq ek) with h0 | hpos
      · by_contra hgt_s; push Not at hgt_s
        have hval : 0 < min (1 + I.u ek)
            (∑ A ∈ hit, slack I G (algoState I G edgeSeq k.castSucc).y A) := by
          dsimp only [hit, partk]
          rw [heq_hit, Finset.sum_pair hA₁₂, ← slack_algoY_eq_of_mem_part hA₁p,
            ← slack_algoY_eq_of_mem_part hA₂p]
          exact lt_min (I.one_add_u_pos ek) (by linarith)
        have hy_ek : algoY I G edgeSeq ek = min (1 + I.u ek)
            (∑ A ∈ hit, slack I G (algoState I G edgeSeq k.castSucc).y A) := by
          dsimp only [ek]; rw [algoY_eq_algoState_y_of_lt I G edgeSeq (k := k.succ) (by simp),
            algoState_succ, algoStep_of_pos hhit hval]
          simp [Function.update_self, ek, hit, partk]
        linarith
      · have hm := (algoY_merge_formula hA₁p hA₂p hA₁₂ heq_hit hpos).1
        by_contra hgt_s; push Not at hgt_s
        linarith [lt_min hlt_u hgt_s]
    have he_id := sum_inducedEdges_union_add_inter G yStar A₁ A₂
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, inducedEdges_empty,
      Finset.sum_empty, add_zero] at he_id
    have hsum_1 := Finset.sum_le_sum fun e he ↦ hy_le_from hA₁p e he
    have hsum_2 := Finset.sum_le_sum fun e he ↦ hy_le_from hA₂p e he
    have hsum_c : algoY I G edgeSeq ek < ∑ e ∈ crossingEdges G A₁ A₂, yStar e :=
      lt_of_lt_of_le hgt (Finset.single_le_sum (fun e _ ↦ hyStar.nonneg e) hek_cross)
    have hcard : ((A₁ ∪ A₂).card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    have hb := Finset.sum_union (f := I.b) hdisj
    have hld := hyStar.load (A₁ ∪ A₂)
    rw [slack_def, slack_def] at hsum_le_algo; linarith
  · have hy_ek : algoY I G edgeSeq ek = 0 := by
      dsimp only [ek]; rw [algoY_eq_algoState_y_of_lt I G edgeSeq (k := k.succ) (by simp),
        algoState_succ, algoStep_of_hit_ne hhit]
      exact algoState_y_eq_zero_of_not_lt (le_refl k.1)
    obtain ⟨u₀, v₀, hek_uv⟩ : ∃ u₀ v₀ : V, ek = s(u₀, v₀) := ek.ind fun a b ↦ ⟨a, b, rfl⟩
    obtain ⟨A, ⟨hAp, hu₀A⟩, _⟩ := existsUnique_mem_algoState_part I G edgeSeq k.castSucc u₀
    have hv₀A : v₀ ∈ A := by
      by_contra hv₀not
      obtain ⟨B, ⟨hBp, hv₀B⟩, _⟩ := existsUnique_mem_algoState_part I G edgeSeq k.castSucc v₀
      have hneAB : A ≠ B := fun h ↦ hv₀not (h ▸ hv₀B)
      refine hhit (Finset.card_eq_two.mpr ⟨A, B, hneAB, ?_⟩)
      ext C; simp only [hit, mem_algoHit_iff, Finset.mem_insert, Finset.mem_singleton, hek_uv,
        Sym2.mem_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hCp, w, rfl | rfl, hwC⟩
        · left; by_contra hne
          exact Finset.disjoint_left.mp (algoState_part_disjoint hCp hAp hne) hwC hu₀A
        · right; by_contra hne
          exact Finset.disjoint_left.mp (algoState_part_disjoint hCp hBp hne) hwC hv₀B
      · rintro (rfl | rfl) <;> [exact ⟨hAp, u₀, Or.inl rfl, hu₀A⟩;
          exact ⟨hBp, v₀, Or.inr rfl, hv₀B⟩]
    have hek_A : ek ∈ inducedEdges G A := mem_inducedEdges_iff.mpr ⟨(edgeSeq k).2, fun w hw ↦ by
      rw [hek_uv, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
    by_cases htA : IsTightSet I G (algoY I G edgeSeq) A
    · have hsum_lt := Finset.sum_lt_sum (fun e he ↦ hy_le_from hAp e he) ⟨ek, hek_A, hgt⟩
      have ht_sum := (isTightSet_iff_sum_eq I G _ A).mp htA
      linarith [hyStar.load A]
    · classical
      have hAfam : A ∈ algoFamily I G edgeSeq := (mem_algoFamily_iff I G edgeSeq).mpr ⟨_, hAp⟩
      let HA := inducedEdges (supportGraph G (algoX I G edgeSeq)) A
      have hHA_sub : HA ⊆ inducedEdges G A := inducedEdges_mono_left (supportGraph_le G _) A
      have hHA_card := inducedEdges_supportGraph_algoX_card_eq I G edgeSeq hAfam
      have hHA_one : ∑ e ∈ HA, yStar e / (1 + I.u e) = (HA.card : ℝ) := by
        refine (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun e he ↦ ?_).trans (by simp)
        have he' := (mem_inducedEdges_supportGraph_iff G (algoX I G edgeSeq)).mp he
        have htight_e : algoY I G edgeSeq e = 1 + I.u e := (isTightEdge_def I _ e).mp
          (isTightEdge_of_mem_inducedEdges_of_not_isTightSet I G edgeSeq hAfam htA he)
        let j : Fin m := edgeSeq.symm ⟨e, (mem_inducedEdges_iff.mp he'.1).1⟩
        have hj_eq : (edgeSeq j).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
        have hjk : j < k := by
          by_contra hnj
          have h0 := (algoY_eq_zero_of_mem_inducedEdges_le hAp (hj_eq.symm ▸ he'.1)
            (Nat.le_of_not_lt hnj)).1
          rw [hj_eq, htight_e] at h0; linarith [I.one_add_u_pos e]
        rw [← hj_eq, hagree j hjk, hj_eq, htight_e, div_self (I.one_add_u_pos e).ne']
      have hek_not_HA : ek ∉ HA := fun h ↦ by
        have hpos := ((mem_inducedEdges_supportGraph_iff G (algoX I G edgeSeq)).mp h).2
        rw [algoX_apply, hy_ek, zero_div] at hpos; exact lt_irrefl 0 hpos
      have hdiff_pos : 0 < ∑ e ∈ inducedEdges G A \ HA, yStar e / (1 + I.u e) := lt_of_lt_of_le
        (div_pos (hy_ek ▸ hgt) (I.one_add_u_pos ek))
        (Finset.single_le_sum (fun e _ ↦ div_nonneg (hyStar.nonneg e) (I.one_add_u_pos e).le)
          (Finset.mem_sdiff.mpr ⟨hek_A, hek_not_HA⟩))
      have hfor := hyStar.forest A (algoState_part_nonempty I G edgeSeq hAp)
      rw [← Finset.sum_sdiff hHA_sub, hHA_one, hHA_card] at hfor; linarith

private lemma tightInter_mem_of_closed {P : Finset (Finset V)} (hP : P.Nonempty)
    (Q : Finset V → Prop) (hQ : ∀ A ∈ P, Q A)
    (hinter : ∀ A B : Finset V, Q A → Q B → (A ∩ B).Nonempty → Q (A ∩ B))
    (hne_inter : (tightInter P).Nonempty) : Q (tightInter P) := by
  classical
  induction P using Finset.induction with
  | empty => simp at hP
  | insert A P' _ ih =>
    by_cases hP' : P'.Nonempty
    · have hsub : tightInter (insert A P') = A ∩ tightInter P' := by
        ext v; simp [Finset.mem_inter]
      rw [hsub] at hne_inter ⊢
      exact hinter A (tightInter P') (hQ A (Finset.mem_insert_self A P'))
        (ih hP' (fun B hB ↦ hQ B (Finset.mem_insert_of_mem hB))
          (hne_inter.mono Finset.inter_subset_right)) hne_inter
    · have hP'eq := Finset.not_nonempty_iff_eq_empty.mp hP'
      rw [show tightInter (insert A P') = A by rw [hP'eq]; ext v; simp]
      exact hQ A (Finset.mem_insert_self A P')

private lemma exists_f_gt_of_min_tight {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {yStar : Sym2 V → ℝ} (hyStar : IsLPFeasibleY I G yStar)
    (hagree : ∀ j : Fin m, j < k → yStar (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1)
    (hlt : yStar (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1)
    {M : Finset V} (hM_ek : (edgeSeq k).1 ∈ inducedEdges G M)
    (hM_tight : IsForestTight I G yStar M ∨ IsTightSet I G yStar M) :
    ∃ j : Fin m, k < j ∧ (edgeSeq j).1 ∈ inducedEdges G M ∧ 0 < yStar (edgeSeq j).1 := by
  by_contra hnone; push Not at hnone
  have hle_e : ∀ e ∈ inducedEdges G M, yStar e ≤ algoY I G edgeSeq e := fun e he ↦ by
    let j : Fin m := edgeSeq.symm ⟨e, (mem_inducedEdges_iff.mp he).1⟩
    have hj_eq : (edgeSeq j).1 = e := congrArg Subtype.val (edgeSeq.apply_symm_apply _)
    rw [← hj_eq]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact (hagree j hjk).le
    · exact hlt.le
    · rw [le_antisymm (hnone j hkj (hj_eq.symm ▸ he)) (hyStar.nonneg _)]
      exact algoY_nonneg I G edgeSeq _
  rcases hM_tight with hMf | hMl
  · have hsum_lt := Finset.sum_lt_sum
      (fun e he ↦ div_le_div_of_nonneg_right (hle_e e he) (I.one_add_u_pos e).le)
      ⟨(edgeSeq k).1, hM_ek, div_lt_div_of_pos_right hlt (I.one_add_u_pos _)⟩
    have halgo_for := (algoY_isLPFeasibleY I G edgeSeq).forest M hMf.1
    rw [isForestTight_def, forestSlack_def] at hMf; linarith
  · have hsum_lt := Finset.sum_lt_sum hle_e ⟨(edgeSeq k).1, hM_ek, hlt⟩
    have halgo_ld := (algoY_isLPFeasibleY I G edgeSeq).load M
    rw [isTightSet_iff_sum_eq] at hMl; linarith

private lemma tightInter_mem_inducedEdges {P : Finset (Finset V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (heG : e ∈ G.edgeFinset)
    (hP : ∀ A ∈ P, e ∈ inducedEdges G A) :
    e ∈ inducedEdges G (tightInter P) ∧ (tightInter P).Nonempty :=
  let heM : e ∈ inducedEdges G (tightInter P) := mem_inducedEdges_iff.mpr
    ⟨heG, fun w hw ↦ mem_tightInter_iff.mpr fun A hA ↦ (mem_inducedEdges_iff.mp (hP A hA)).2 w hw⟩
  ⟨heM, nonempty_of_mem_inducedEdges heM⟩

private lemma shiftY_contradiction {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k : Fin m}
    {Popt : Set (Sym2 V → ℝ)}
    (hPopt : ∀ y, y ∈ Popt ↔ IsLPFeasibleY I G y ∧
      ∀ z, IsLPFeasibleY I G z → lpObjY I G y ≤ lpObjY I G z)
    {yStar : Sym2 V → ℝ} (hyStar_opt : yStar ∈ Popt)
    (hagree : ∀ i : Fin m, i < k → yStar (edgeSeq i).1 = algoY I G edgeSeq (edgeSeq i).1)
    (hmin : ∀ y ∈ Popt,
      (∀ i : Fin m, i < k → y (edgeSeq i).1 = algoY I G edgeSeq (edgeSeq i).1) →
      |algoY I G edgeSeq (edgeSeq k).1 - yStar (edgeSeq k).1| ≤
        |algoY I G edgeSeq (edgeSeq k).1 - y (edgeSeq k).1|)
    (hlt : yStar (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1)
    {f : Sym2 V} {a b : ℝ} (ha_pos : 0 < a) (hb_nn : 0 ≤ b)
    (ha_le : a ≤ algoY I G edgeSeq (edgeSeq k).1 - yStar (edgeSeq k).1) (hb_le : b ≤ yStar f)
    (hb_supp : b = 0 ∨ f ∈ G.edgeFinset) (hb_ne : (edgeSeq k).1 ≠ f ∨ b = 0)
    (hb_agree : ∀ i : Fin m, i < k → b = 0 ∨ (edgeSeq i).1 ≠ f)
    (hfor_both : b ≠ 0 → a / (1 + I.u (edgeSeq k).1) ≤ b / (1 + I.u f))
    (hfor_only : ∀ A : Finset V, A.Nonempty → (edgeSeq k).1 ∈ inducedEdges G A →
      (b = 0 ∨ f ∉ inducedEdges G A) → a / (1 + I.u (edgeSeq k).1) ≤ forestSlack I G yStar A)
    (hload_both : b ≠ 0 → a ≤ b)
    (hload_only : ∀ A : Finset V, (edgeSeq k).1 ∈ inducedEdges G A →
      (b = 0 ∨ f ∉ inducedEdges G A) → a ≤ slack I G yStar A)
    (hobj : lpObjY I G (shiftY yStar (edgeSeq k).1 f a b) ≤ lpObjY I G yStar) : False := by
  have hyStar := ((hPopt yStar).mp hyStar_opt).1
  let ek := (edgeSeq k).1; let y' := shiftY yStar ek f a b
  have hy'_feas : IsLPFeasibleY I G y' := by
    refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun A hA ↦ ?_, fun A ↦ ?_⟩
    · have h1 : e ≠ ek := fun h ↦ he (h ▸ (edgeSeq k).2)
      dsimp only [y', shiftY]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, add_zero]
      rcases hb_supp with rfl | hf
      · simp [hyStar.support_subset e he]
      · rw [ite_eq_right_iff.mpr fun (h : e = f) ↦ absurd (h ▸ hf) he, sub_zero]
        exact hyStar.support_subset e he
    · dsimp only [y', shiftY]; split_ifs with h1 h2 h3
      · rcases hb_ne with hne | rfl
        · exact absurd (h1.symm.trans h2) hne
        · linarith [hyStar.nonneg e]
      · linarith [hyStar.nonneg e]
      · rw [h3]; linarith
      · linarith [hyStar.nonneg e]
    · dsimp only [y', shiftY]; split_ifs with h1 h2 h3
      · rcases hb_ne with hne | rfl
        · exact absurd (h1.symm.trans h2) hne
        · rw [h1]; linarith [algoY_le_one_add_u I G edgeSeq ek]
      · rw [h1]; linarith [algoY_le_one_add_u I G edgeSeq ek]
      · linarith [hyStar.le_one_add_u e]
      · linarith [hyStar.le_one_add_u e]
    · have hsum := sum_shiftY_mul (inducedEdges G A) (fun e ↦ (1 + I.u e)⁻¹) yStar ek f a b
      simp_rw [← div_eq_inv_mul] at hsum
      change ∑ e ∈ inducedEdges G A, y' e / (1 + I.u e) ≤ (A.card : ℝ) - 1; rw [hsum]
      have hbd := div_nonneg hb_nn (I.one_add_u_pos f).le
      split_ifs with hekA hfA hfA
      · by_cases hb0 : b = 0
        · have := hfor_only A hA hekA (Or.inl hb0); rw [forestSlack_def] at this
          simp only [hb0, zero_div, sub_zero]; linarith
        · have := hfor_both hb0; linarith [hyStar.forest A hA]
      · have := hfor_only A hA hekA (Or.inr hfA); rw [forestSlack_def] at this; linarith
      · linarith [hyStar.forest A hA]
      · simp only [add_zero, sub_zero]; exact hyStar.forest A hA
    · have hsum := sum_shiftY_mul (inducedEdges G A) (fun _ ↦ 1) yStar ek f a b
      simp only [one_mul] at hsum
      change ∑ e ∈ inducedEdges G A, y' e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v; rw [hsum]
      split_ifs with hekA hfA hfA
      · by_cases hb0 : b = 0
        · have := hload_only A hekA (Or.inl hb0); rw [slack_def] at this
          simp only [hb0, sub_zero]; linarith
        · have := hload_both hb0; linarith [hyStar.load A]
      · have := hload_only A hekA (Or.inr hfA); rw [slack_def] at this; linarith
      · linarith [hyStar.load A]
      · simp only [add_zero, sub_zero]; exact hyStar.load A
  have hy'_agree : ∀ i : Fin m, i < k → y' (edgeSeq i).1 = algoY I G edgeSeq (edgeSeq i).1 :=
    fun i hi ↦ by
      have h1 : (edgeSeq i).1 ≠ ek := fun h ↦ hi.ne (edgeSeq.injective (Subtype.ext h))
      dsimp only [y', shiftY]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, add_zero]
      rcases hb_agree i hi with rfl | h2
      · simp [hagree i hi]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_zero]; exact hagree i hi
  have hy'_ek : y' ek = yStar ek + a := by
    dsimp only [y', shiftY]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rcases hb_ne with hne | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_zero]
    · split_ifs <;> ring
  have hy'_opt : y' ∈ Popt :=
    (hPopt y').mpr ⟨hy'_feas, fun z hz ↦ hobj.trans (((hPopt yStar).mp hyStar_opt).2 z hz)⟩
  have hmin' := hmin y' hy'_opt hy'_agree
  have h1 : |algoY I G edgeSeq ek - yStar ek| = algoY I G edgeSeq ek - yStar ek :=
    abs_of_pos (sub_pos.mpr hlt)
  have h2 : |algoY I G edgeSeq ek - y' ek| = algoY I G edgeSeq ek - y' ek :=
    abs_of_nonneg (sub_nonneg.mpr (by linarith))
  change _ ≤ _ at hmin'; linarith

private lemma perturb_y_pair_contradiction {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {edgeSeq : Fin m ≃ G.edgeFinset} {k j : Fin m}
    (hmono : Monotone fun i : Fin m ↦ (I.c (edgeSeq i).1 - I.gamma) / (1 + I.u (edgeSeq i).1))
    {Popt : Set (Sym2 V → ℝ)}
    (hPopt : ∀ y, y ∈ Popt ↔ IsLPFeasibleY I G y ∧
      ∀ z, IsLPFeasibleY I G z → lpObjY I G y ≤ lpObjY I G z)
    {yStar : Sym2 V → ℝ} (hyStar_opt : yStar ∈ Popt)
    (hagree : ∀ i : Fin m, i < k → yStar (edgeSeq i).1 = algoY I G edgeSeq (edgeSeq i).1)
    (hmin : ∀ y ∈ Popt, (∀ i : Fin m, i < k → y (edgeSeq i).1 = algoY I G edgeSeq (edgeSeq i).1) →
      |algoY I G edgeSeq (edgeSeq k).1 - yStar (edgeSeq k).1| ≤
        |algoY I G edgeSeq (edgeSeq k).1 - y (edgeSeq k).1|)
    (hlt : yStar (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1)
    (hkj : k < j) (hf_pos : 0 < yStar (edgeSeq j).1)
    (hno_for : ∀ A : Finset V, (edgeSeq k).1 ∈ inducedEdges G A →
      (edgeSeq j).1 ∉ inducedEdges G A → ¬ IsForestTight I G yStar A)
    (hno_load : ∀ A : Finset V, (edgeSeq k).1 ∈ inducedEdges G A →
      (edgeSeq j).1 ∉ inducedEdges G A → ¬ IsTightSet I G yStar A) :
    False := by
  have hyStar := ((hPopt yStar).mp hyStar_opt).1
  let ek := (edgeSeq k).1; let f := (edgeSeq j).1
  have hne_kf : ek ≠ f := fun h ↦ hkj.ne (edgeSeq.injective (Subtype.ext h))
  have hag_f : ∀ i : Fin m, i < k → (edgeSeq i).1 ≠ f :=
    fun i hi h ↦ (hi.trans hkj).ne (edgeSeq.injective (Subtype.ext h))
  let cand : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ ek ∈ inducedEdges G A ∧ f ∉ inducedEdges G A
  have hslack_pos : ∀ A ∈ cand, 0 < slack I G yStar A := fun A hA ↦
    let h := (Finset.mem_filter.mp hA).2
    lt_of_le_of_ne (slack_nonneg_of_feasible I G hyStar A) fun h0 ↦
      hno_load A h.1 h.2 ((isTightSet_def I G yStar A).mpr h0.symm)
  have hfor_pos : ∀ A ∈ cand, 0 < forestSlack I G yStar A := fun A hA ↦
    let h := (Finset.mem_filter.mp hA).2; let hAne := nonempty_of_mem_inducedEdges h.1
    lt_of_le_of_ne (forestSlack_nonneg_of_feasible I G hyStar hAne) fun h0 ↦
      hno_for A h.1 h.2 ((isForestTight_def I G yStar A).mpr ⟨hAne, h0.symm⟩)
  let ua := 1 + I.u ek; let ub := max (1 + I.u ek) (1 + I.u f)
  have hua : 0 < ua := I.one_add_u_pos ek
  have hub : 0 < ub := lt_of_lt_of_le hua (le_max_left _ _)
  let delta := min (min ((algoY I G edgeSeq ek - yStar ek) / ua) (yStar f / ub))
    (min (posMin cand fun A ↦ slack I G yStar A / ua) (posMin cand (forestSlack I G yStar)))
  have hdelta : 0 < delta := lt_min
    (lt_min (div_pos (sub_pos.mpr hlt) hua) (div_pos hf_pos hub))
    (lt_min (posMin_pos fun A hA ↦ div_pos (hslack_pos A hA) hua) (posMin_pos hfor_pos))
  let a := ua * delta; let b := ub * delta
  have ha_pos : 0 < a := mul_pos hua hdelta
  have hb_pos : 0 < b := mul_pos hub hdelta
  have ha_div : a / (1 + I.u ek) = delta := mul_div_cancel_left₀ delta (I.one_add_u_pos ek).ne'
  have hobj : lpObjY I G (shiftY yStar ek f a b) ≤ lpObjY I G yStar := by
    have hsub := lpObjY_shiftY_sub (I := I) (G := G) (y := yStar) (edgeSeq k).2 (edgeSeq j).2 a b
    rcases le_or_gt (I.u f) (I.u ek) with hu | hu
    · have hba : b = a := by dsimp only [a, b, ub, ua]; rw [max_eq_left (by linarith)]
      have hmk := hmono hkj.le; dsimp only at hmk
      have hprod := mul_le_mul_of_nonneg_right hmk ha_pos.le
      rw [hba] at hsub ⊢; dsimp only [ek, f]; linarith
    · have hub_eq : ub = 1 + I.u f := max_eq_right (by linarith)
      have hw1 : ((I.c ek - I.gamma) / (1 + I.u ek)) * a = (I.c ek - I.gamma) * delta := by
        dsimp only [a, ua]; rw [← mul_assoc, div_mul_cancel₀ _ (I.one_add_u_pos ek).ne']
      have hw2 : ((I.c f - I.gamma) / (1 + I.u f)) * b = (I.c f - I.gamma) * delta := by
        dsimp only [b]; rw [hub_eq, ← mul_assoc, div_mul_cancel₀ _ (I.one_add_u_pos f).ne']
      have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (I.u_lt_imp_c_le ek f hu))
        hdelta.le
      linarith
  exact shiftY_contradiction hPopt hyStar_opt hagree hmin hlt ha_pos hb_pos.le
    ((le_div_iff₀' hua).mp ((min_le_left _ _).trans (min_le_left _ _)))
    ((le_div_iff₀' hub).mp ((min_le_left _ _).trans (min_le_right _ _)))
    (Or.inr (edgeSeq j).2) (Or.inl hne_kf) (fun i hi ↦ Or.inr (hag_f i hi))
    (fun _ ↦ by
      rw [ha_div]; refine (le_div_iff₀ (I.one_add_u_pos f)).mpr ?_
      have hle := mul_le_mul_of_nonneg_right (le_max_right (1 + I.u ek) (1 + I.u f)) hdelta.le
      change delta * (1 + I.u f) ≤ ub * delta; linarith)
    (fun A _ hekA hbf ↦ by
      rw [ha_div]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (posMin_le (S := cand) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ A, hekA, hbf.resolve_left hb_pos.ne'⟩))))
    (fun _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) hdelta.le)
    (fun A hekA hbf ↦ (le_div_iff₀' hua).mp ((min_le_right _ _).trans ((min_le_left _ _).trans
      (posMin_le (S := cand) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ A, hekA, hbf.resolve_left hb_pos.ne'⟩))))) hobj

/-- Theorem 4 (`thm:lp_algo`, `TreeCover.tex:181-184`): when `c(e) ≤ γ` for all `e` and
`edgeSeq` is ordered monotonically in `(c(e) - γ) / (1 + u(e))`, Algorithm 1 outputs an
optimal feasible solution `algoY` to LP (5)--(8). -/
theorem algoY_optimality (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbnd : I.HasBoundedEdgeCosts) {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    (hmono : Monotone fun i : Fin m ↦ (I.c (edgeSeq i).1 - I.gamma) / (1 + I.u (edgeSeq i).1))
    {y₀ : Sym2 V → ℝ} (hy₀ : IsLPFeasibleY I G y₀) :
    lpObjY I G (algoY I G edgeSeq) ≤ lpObjY I G y₀ := by
  classical
  by_contra hnot; push Not at hnot
  let Fset : Set (Sym2 V → ℝ) := { y | IsLPFeasibleY I G y }
  have hcomp := isCompact_feasibleYSet I G
  obtain ⟨yopt, hyopt_mem, hyopt_min⟩ := hcomp.exists_isMinOn
    ⟨algoY I G edgeSeq, algoY_isLPFeasibleY I G edgeSeq⟩ (continuous_lpObjY I G).continuousOn
  let Popt : Set (Sym2 V → ℝ) :=
    { y | IsLPFeasibleY I G y ∧ ∀ z, IsLPFeasibleY I G z → lpObjY I G y ≤ lpObjY I G z }
  have hPopt_iff : ∀ y, y ∈ Popt ↔ IsLPFeasibleY I G y ∧
      ∀ z, IsLPFeasibleY I G z → lpObjY I G y ≤ lpObjY I G z := fun _ ↦ Iff.rfl
  have hyopt_Popt : yopt ∈ Popt := ⟨hyopt_mem, fun z hz ↦ hyopt_min hz⟩
  have hPopt_closed : IsClosed Popt := by
    rw [show Popt = Fset ∩ ⋂ z ∈ Fset, { y | lpObjY I G y ≤ lpObjY I G z } by
      ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Popt, Fset]]
    exact hcomp.isClosed.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_lpObjY I G) continuous_const)
  have hex_diff : ∀ y ∈ Popt, ∃ i : Fin m, y (edgeSeq i).1 ≠ algoY I G edgeSeq (edgeSeq i).1 :=
    fun y hy ↦ by_contra fun hnone ↦ by
      push Not at hnone
      have heq : y = algoY I G edgeSeq := funext fun e ↦ by
        by_cases he : e ∈ G.edgeFinset
        · simpa using hnone (edgeSeq.symm ⟨e, he⟩)
        · rw [hy.1.support_subset e he, algoY_eq_zero_of_notMem he]
      exact absurd (heq ▸ lt_of_le_of_lt (hy.2 y₀ hy₀) hnot) (lt_irrefl _)
  obtain ⟨i₀, _⟩ := hex_diff yopt hyopt_Popt
  let Kset : Finset (Fin m) := Finset.univ.filter fun k ↦
    ∃ y ∈ Popt, ∀ j : Fin m, j < k → y (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1
  have hKne : Kset.Nonempty := ⟨⟨0, Nat.zero_lt_of_lt i₀.isLt⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, yopt, hyopt_Popt, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩⟩
  let k : Fin m := Kset.max' hKne
  obtain ⟨yk, hyk_Popt, hyk_agree⟩ := (Finset.mem_filter.mp (Kset.max'_mem hKne)).2
  let Pk : Set (Sym2 V → ℝ) :=
    Popt ∩ ⋂ (j : Fin m) (_ : j < k), { y | y (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1 }
  have hPk_closed : IsClosed Pk := hPopt_closed.inter (isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨yStar, hyStar_Pk, hyStar_min⟩ :=
    (hcomp.of_isClosed_subset hPk_closed fun _ hy ↦ hy.1.1).exists_isMinOn
      ⟨yk, hyk_Popt, by simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hyk_agree⟩
      (continuous_abs.comp (continuous_const.sub (continuous_apply (edgeSeq k).1))).continuousOn
  have hyStar_Popt : yStar ∈ Popt := hyStar_Pk.1
  have hyStar_agree :
      ∀ j : Fin m, j < k → yStar (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1 :=
    by simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hyStar_Pk.2
  have hmin_fn : ∀ y ∈ Popt,
      (∀ j : Fin m, j < k → y (edgeSeq j).1 = algoY I G edgeSeq (edgeSeq j).1) →
      |algoY I G edgeSeq (edgeSeq k).1 - yStar (edgeSeq k).1| ≤
        |algoY I G edgeSeq (edgeSeq k).1 - y (edgeSeq k).1| := fun y hy hag ↦
    hyStar_min ⟨hy, by simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hag⟩
  have hne_k : yStar (edgeSeq k).1 ≠ algoY I G edgeSeq (edgeSeq k).1 := fun heq_k ↦ by
    obtain ⟨j₀, hj₀_ne⟩ := hex_diff yStar hyStar_Popt
    have hlt_km : k.1 + 1 < m := by_contra fun hle ↦ by
      rcases lt_or_eq_of_le (show j₀.1 ≤ k.1 by omega) with hj_lt | hj_eq
      · exact hj₀_ne (hyStar_agree j₀ hj_lt)
      · exact hj₀_ne (Fin.ext hj_eq ▸ heq_k)
    have hk'_mem : (⟨k.1 + 1, hlt_km⟩ : Fin m) ∈ Kset := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, yStar, hyStar_Popt, fun j hj ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
        · exact hyStar_agree j hj_lt
        · exact Fin.ext hj_eq ▸ heq_k⟩
    exact absurd (show k.1 + 1 ≤ k.1 from Kset.le_max' ⟨k.1 + 1, hlt_km⟩ hk'_mem) (by omega)
  have hlt_k : yStar (edgeSeq k).1 < algoY I G edgeSeq (edgeSeq k).1 :=
    lt_of_le_of_ne (algoY_not_lt_yStar hyStar_Popt.1 hyStar_agree) hne_k
  let ek := (edgeSeq k).1
  let Ffor : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ ek ∈ inducedEdges G A ∧ IsForestTight I G yStar A
  let Fload : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ ek ∈ inducedEdges G A ∧ IsTightSet I G yStar A
  by_cases hFfor : Ffor.Nonempty
  · let M := tightInter Ffor
    obtain ⟨hM_ek, hM_ne⟩ := tightInter_mem_inducedEdges (P := Ffor) (edgeSeq k).2
      fun A hA ↦ (Finset.mem_filter.mp hA).2.1
    have hM_for : IsForestTight I G yStar M := tightInter_mem_of_closed hFfor
      (IsForestTight I G yStar) (fun A hA ↦ (Finset.mem_filter.mp hA).2.2)
      (fun _ _ hA hB hAB ↦ isForestTight_inter_of_isForestTight hyStar_Popt.1 hA hB hAB) hM_ne
    obtain ⟨j, hkj, hfM, hf_pos⟩ :=
      exists_f_gt_of_min_tight hyStar_Popt.1 hyStar_agree hlt_k hM_ek (Or.inl hM_for)
    have hM_sub_for : ∀ A, ek ∈ inducedEdges G A → IsForestTight I G yStar A → M ⊆ A :=
      fun A hek hAf _ hv ↦ mem_tightInter_iff.mp hv A
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek, hAf⟩)
    have hM_sub_load : ∀ S, ek ∈ inducedEdges G S → IsTightSet I G yStar S → M ⊆ S := by
      intro S hek hSl
      have hMS_ek : ek ∈ inducedEdges G (M ∩ S) := by
        rw [inducedEdges_inter]; exact Finset.mem_inter.mpr ⟨hM_ek, hek⟩
      exact (hM_sub_for (M ∩ S) hMS_ek (isForestTight_inter_of_isTightSet hyStar_Popt.1 hM_for hSl
        (nonempty_of_mem_inducedEdges hMS_ek))).trans Finset.inter_subset_right
    exact perturb_y_pair_contradiction hmono hPopt_iff hyStar_Popt hyStar_agree hmin_fn hlt_k
      hkj hf_pos (fun A hek hnf hAf ↦ hnf (inducedEdges_mono_right G (hM_sub_for A hek hAf) hfM))
      (fun S hek hnf hSl ↦ hnf (inducedEdges_mono_right G (hM_sub_load S hek hSl) hfM))
  · have hno_for : ∀ A : Finset V, ek ∈ inducedEdges G A → ¬ IsForestTight I G yStar A :=
      fun A hek hAf ↦ hFfor ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek, hAf⟩⟩
    by_cases hFload : Fload.Nonempty
    · let M := tightInter Fload
      obtain ⟨hM_ek, hM_ne⟩ := tightInter_mem_inducedEdges (P := Fload) (edgeSeq k).2
        fun S hS ↦ (Finset.mem_filter.mp hS).2.1
      have hM_load : IsTightSet I G yStar M := tightInter_mem_of_closed hFload
        (IsTightSet I G yStar) (fun S hS ↦ (Finset.mem_filter.mp hS).2.2)
        (fun _ _ hA hB _ ↦ isTightSet_inter_of_isTightSet hyStar_Popt.1 hA hB) hM_ne
      obtain ⟨j, hkj, hfM, hf_pos⟩ :=
        exists_f_gt_of_min_tight hyStar_Popt.1 hyStar_agree hlt_k hM_ek (Or.inr hM_load)
      have hM_sub_load : ∀ S, ek ∈ inducedEdges G S → IsTightSet I G yStar S → M ⊆ S :=
        fun S hek hSl _ hv ↦ mem_tightInter_iff.mp hv S
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek, hSl⟩)
      exact perturb_y_pair_contradiction hmono hPopt_iff hyStar_Popt hyStar_agree hmin_fn hlt_k
        hkj hf_pos (fun A hek _ ↦ hno_for A hek)
        (fun S hek hnf hSl ↦ hnf (inducedEdges_mono_right G (hM_sub_load S hek hSl) hfM))
    · let cand : Finset (Finset V) := Finset.univ.filter fun A ↦ ek ∈ inducedEdges G A
      have hno_load : ∀ A : Finset V, ek ∈ inducedEdges G A → ¬ IsTightSet I G yStar A :=
        fun S hek hSl ↦ hFload ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek, hSl⟩⟩
      have hslack_pos : ∀ A ∈ cand, 0 < slack I G yStar A := fun A hA ↦
        lt_of_le_of_ne (slack_nonneg_of_feasible I G hyStar_Popt.1 A) fun h ↦
          hno_load A (Finset.mem_filter.mp hA).2 ((isTightSet_def I G yStar A).mpr h.symm)
      have hfor_pos : ∀ A ∈ cand, 0 < (1 + I.u ek) * forestSlack I G yStar A := fun A hA ↦
        let heA := (Finset.mem_filter.mp hA).2; let hAne := nonempty_of_mem_inducedEdges heA
        mul_pos (I.one_add_u_pos ek)
          (lt_of_le_of_ne (forestSlack_nonneg_of_feasible I G hyStar_Popt.1 hAne)
            fun h ↦ hno_for A heA ((isForestTight_def I G yStar A).mpr ⟨hAne, h.symm⟩))
      let eps := min (algoY I G edgeSeq ek - yStar ek)
        (min (posMin cand (slack I G yStar))
          (posMin cand fun A ↦ (1 + I.u ek) * forestSlack I G yStar A))
      have heps_pos : 0 < eps :=
        lt_min (sub_pos.mpr hlt_k) (lt_min (posMin_pos hslack_pos) (posMin_pos hfor_pos))
      have hobj : lpObjY I G (shiftY yStar ek ek eps 0) ≤ lpObjY I G yStar := by
        have hsub := lpObjY_shiftY_sub (I := I) (G := G) (y := yStar)
          (edgeSeq k).2 (edgeSeq k).2 eps 0
        have hred := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbnd ek))
          (I.one_add_u_pos ek).le
        have hprod := mul_nonpos_of_nonpos_of_nonneg hred heps_pos.le; linarith
      exact shiftY_contradiction hPopt_iff hyStar_Popt hyStar_agree hmin_fn hlt_k heps_pos le_rfl
        (min_le_left _ _) (hyStar_Popt.1.nonneg ek) (Or.inl rfl) (Or.inr rfl)
        (fun _ _ ↦ Or.inl rfl) (fun h ↦ absurd rfl h)
        (fun A _ heA _ ↦ (div_le_iff₀ (I.one_add_u_pos ek)).mpr (by
          have hle : eps ≤ (1 + I.u ek) * forestSlack I G yStar A :=
            (min_le_right _ _).trans ((min_le_right _ _).trans
              (posMin_le (Finset.mem_filter.mpr ⟨Finset.mem_univ A, heA⟩)))
          linarith))
        (fun h ↦ absurd rfl h)
        (fun A heA _ ↦ (min_le_right _ _).trans ((min_le_left _ _).trans
          (posMin_le (S := cand) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, heA⟩)))) hobj

/-- Theorem 4 (`thm:lp_algo`, `TreeCover.tex:181-184`) in `x`-variables: `algoX` is optimal for
LP (1)--(4) when `c(e) ≤ γ` and `edgeSeq` is ordered monotonically by
`(c(e) - γ) / (1 + u(e))`. -/
theorem algoX_optimality (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbnd : I.HasBoundedEdgeCosts) {m : ℕ} (edgeSeq : Fin m ≃ G.edgeFinset)
    (hmono : Monotone fun i : Fin m ↦ (I.c (edgeSeq i).1 - I.gamma) / (1 + I.u (edgeSeq i).1))
    {x₀ : Sym2 V → ℝ} (hx₀ : IsLPFeasibleX I G x₀) :
    lpObjX I G (algoX I G edgeSeq) ≤ lpObjX I G x₀ := by
  rw [algoX_def, lpObjX_xOfY, ← lpObjY_yOfX I G x₀]
  exact algoY_optimality I G hbnd edgeSeq hmono (isLPFeasibleY_yOfX_iff.mpr hx₀)

/-- Corollary (`TreeCover.tex:332-334`): when `c(e) ≤ γ` for all `e`, there exists an optimal
LP solution `(x, y)` to both LPs (1)--(4) and (5)--(8) whose support graph `G_x` is a forest. -/
theorem exists_acyclic_optimal_lp (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbnd : I.HasBoundedEdgeCosts) :
    ∃ x y : Sym2 V → ℝ,
      y = yOfX I x ∧ x = xOfY I y ∧
      IsLPFeasibleX I G x ∧ IsLPFeasibleY I G y ∧
      (supportGraph G x).IsAcyclic ∧
      (∀ x' : Sym2 V → ℝ, IsLPFeasibleX I G x' → lpObjX I G x ≤ lpObjX I G x') ∧
      (∀ y' : Sym2 V → ℝ, IsLPFeasibleY I G y' → lpObjY I G y ≤ lpObjY I G y') := by
  obtain ⟨edgeSeq, hmono⟩ := exists_sorted_edgeSeq I G
  refine ⟨algoX I G edgeSeq, algoY I G edgeSeq, ?_, ?_,
    algoX_isLPFeasibleX I G edgeSeq, algoY_isLPFeasibleY I G edgeSeq,
    supportGraph_algoX_isAcyclic I G edgeSeq, ?_, ?_⟩
  · rw [algoX_def, yOfX_xOfY]
  · rw [algoX_def]
  · exact fun _ hx' ↦ algoX_optimality I G hbnd edgeSeq hmono hx'
  · exact fun _ hy' ↦ algoY_optimality I G hbnd edgeSeq hmono hy'

end CompactnessAndLPOptimality

end Papers.arxiv_2404_10638

end
