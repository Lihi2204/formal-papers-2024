module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng and Zixiang Xu,
"Bollobás-Erdős-Tuza conjecture for graphs with no induced K_{s,t}",
arXiv:2405.18264 (v1), https://arxiv.org/abs/2405.18264v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.IndepHitting

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases

/-!
# Bollobás–Erdős–Tuza Conjecture for Induced-$K_{s,t}$-Free Graphs

This module formalizes Sections 1–2 of Xinbu Cheng and Zixiang Xu,
*Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$* (`arXiv:2405.18264v2`),
proving that for every pair of positive integers $1 \le s \le t$, the class of finite simple
graphs with no induced complete bipartite subgraph $K_{s,t}$ satisfies the sublinear hitting
property (`SimpleGraph.HasSublinearHittingProperty`), and specializing this theorem to induced
$4$-cycles $C_4 \cong K_{2,2}$.

## Main declarations

- `SimpleGraph.commonNeighborFinset`, `SimpleGraph.commonNeighborFinset_def`,
  `SimpleGraph.mem_commonNeighborFinset_iff`,
  `SimpleGraph.card_inter_commonNeighborFinset_le_of_isInducedSubgraphFree`: common neighborhood of
  a vertex finset and the bound $|I' \cap K^P| \le t - 1$ for independent sets in
  induced-$K_{s,t}$-free graphs.
- `SimpleGraph.sTupleCommonUnion`, `SimpleGraph.sTupleCommonUnion_def`,
  `SimpleGraph.mem_sTupleCommonUnion_iff`, `SimpleGraph.mem_sTupleCommonUnion_iff_le_card`,
  `SimpleGraph.card_inter_sTupleCommonUnion_le_of_isInducedSubgraphFree`: union $K$ of common
  neighborhoods of $s$-subsets of $I_j$ and the intersection bound
  $|I' \cap K| \le (t - 1) \binom{|I_j|}{s}$.
- `SimpleGraph.isMaxIndepHittingSet_union_commonUnion_sdiff`: the structural hitting-set criterion
  showing $H \cup N(H) \cup S_j$ hits every maximum independent set of $G$.
- `SimpleGraph.hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph`,
  `SimpleGraph.hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph`,
  `SimpleGraph.isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph`,
  `SimpleGraph.isLittleO_hittingNum_fin_of_isInducedSubgraphFree_completeBipartiteGraph`: the
  sublinear hitting theorem for induced-$K_{s,t}$-free graphs in class-level, uniform
  universe-polymorphic, and asymptotic Landau forms.
- `SimpleGraph.cycleGraphFourIsoCompleteBipartite`,
  `SimpleGraph.isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph`,
  `SimpleGraph.hasSublinearHittingProperty_isInducedSubgraphFree_cycleGraph_four`,
  `SimpleGraph.hittingNum_lt_of_isInducedSubgraphFree_cycleGraph_four`,
  `SimpleGraph.isLittleO_hittingNum_of_isInducedSubgraphFree_cycleGraph_four`,
  `SimpleGraph.isLittleO_hittingNum_fin_of_isInducedSubgraphFree_cycleGraph_four`: specialization to
  induced-$C_4$-free graphs via $C_4 \cong K_{2,2}$.
- `SimpleGraph.triangleDisjointUnion`, `SimpleGraph.triangleDisjointUnion_adj`,
  `SimpleGraph.triangleDisjointUnion_indepNum`,
  `SimpleGraph.triangleDisjointUnion_isInducedSubgraphFree_completeBipartiteGraph`,
  `SimpleGraph.triangleDisjointUnion_isInducedSubgraphFree_cycleGraph_four`,
  `SimpleGraph.triangleDisjointUnion_witness`: non-vacuity witness family in the nontrivial
  $\alpha(G) \le n / 2$ regime.

## Source correspondence

- `main.tex` (`arXiv:2405.18264v2`), Sections 1–2:
  - Common neighborhoods of $s$-tuples (Section 2):
    `SimpleGraph.commonNeighborFinset`, `SimpleGraph.sTupleCommonUnion`,
    `SimpleGraph.card_inter_commonNeighborFinset_le_of_isInducedSubgraphFree`,
    `SimpleGraph.card_inter_sTupleCommonUnion_le_of_isInducedSubgraphFree`.
  - `\label{claim:Hitting}`: `SimpleGraph.isMaxIndepHittingSet_union_commonUnion_sdiff`.
  - `\label{thm:Kst}`:
    `SimpleGraph.hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph`,
    `SimpleGraph.hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph`,
    `SimpleGraph.isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph`,
    `SimpleGraph.isLittleO_hittingNum_fin_of_isInducedSubgraphFree_completeBipartiteGraph`.
  - Induced-$C_4$-free case (Section 1):
    `SimpleGraph.cycleGraphFourIsoCompleteBipartite`,
    `SimpleGraph.hasSublinearHittingProperty_isInducedSubgraphFree_cycleGraph_four`,
    `SimpleGraph.hittingNum_lt_of_isInducedSubgraphFree_cycleGraph_four`,
    `SimpleGraph.isLittleO_hittingNum_of_isInducedSubgraphFree_cycleGraph_four`,
    `SimpleGraph.isLittleO_hittingNum_fin_of_isInducedSubgraphFree_cycleGraph_four`.

-/

@[expose] public section

namespace Papers.arxiv_2405_18264

open SimpleGraph

/-! ### 1. Common Neighborhoods and Induced-$K_{s,t}$-Free Intersection Bounds -/

section CommonNeighborhoods

variable {V : Type*}

/-- The common neighborhood finset of a vertex finset `P` in a finite simple graph `G`: the
finset of all vertices adjacent to every vertex in `P`. -/
noncomputable def commonNeighborFinset [Fintype V] (G : SimpleGraph V) (P : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∀ u ∈ P, G.Adj u v

/-- Definitional expansion of `commonNeighborFinset`. -/
theorem commonNeighborFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) :
    commonNeighborFinset G P = Finset.univ.filter fun v ↦ ∀ u ∈ P, G.Adj u v := by
  classical ext v; simp [commonNeighborFinset]

/-- Membership characterization for `commonNeighborFinset`. -/
@[simp, grind =]
theorem mem_commonNeighborFinset_iff [Fintype V] (G : SimpleGraph V) (P : Finset V) (v : V) :
    v ∈ commonNeighborFinset G P ↔ ∀ u ∈ P, G.Adj u v := by
  classical simp [commonNeighborFinset]

/-- In a finite induced-$K_{s,t}$-free graph, any independent set `I'` intersects the common
neighborhood of an `s`-element independent set `P` in at most `t - 1` vertices. -/
theorem card_inter_commonNeighborFinset_le_of_isInducedSubgraphFree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    {P I' : Finset V} (hP_ind : G.IsIndepSet (P : Set V)) (hP_card : P.card = s)
    (hI'_ind : G.IsIndepSet (I' : Set V)) :
    (I' ∩ commonNeighborFinset G P).card ≤ t - 1 := by
  by_contra hlt
  push Not at hlt
  have ht_le : t ≤ (I' ∩ commonNeighborFinset G P).card := by omega
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq ht_le
  have hQ_ind : G.IsIndepSet (Q : Set V) :=
    hI'_ind.mono (Finset.coe_subset.mpr (hQ_sub.trans Finset.inter_subset_left))
  have hPQ_adj : ∀ u ∈ P, ∀ v ∈ Q, G.Adj u v := fun u hu v hv ↦
    (mem_commonNeighborFinset_iff G P v).mp (Finset.mem_inter.mp (hQ_sub hv)).2 u hu
  have hP_equiv : Fin s ≃ P := (Fintype.equivFinOfCardEq (by simpa using hP_card)).symm
  have hQ_equiv : Fin t ≃ Q := (Fintype.equivFinOfCardEq (by simpa using hQ_card)).symm
  let f : completeBipartiteGraph (Fin s) (Fin t) ↪g G :=
    { toFun := Sum.elim (fun i ↦ (hP_equiv i).1) (fun j ↦ (hQ_equiv j).1)
      inj' := fun a b hab ↦ by
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;> dsimp at hab
        · exact congrArg Sum.inl (hP_equiv.injective (Subtype.ext hab))
        · have hadj := hPQ_adj (hP_equiv i₁).1 (hP_equiv i₁).2 (hQ_equiv j₂).1 (hQ_equiv j₂).2
          rw [hab] at hadj
          exact (G.loopless.irrefl _ hadj).elim
        · have hadj := hPQ_adj (hP_equiv i₂).1 (hP_equiv i₂).2 (hQ_equiv j₁).1 (hQ_equiv j₁).2
          rw [← hab] at hadj
          exact (G.loopless.irrefl _ hadj).elim
        · exact congrArg Sum.inr (hQ_equiv.injective (Subtype.ext hab))
      map_rel_iff' := fun {a b} ↦ by
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
            Bool.false_eq_true, and_false, and_true, or_self, iff_false]
          exact fun hadj ↦ hP_ind (hP_equiv i₁).2 (hP_equiv i₂).2 hadj.ne hadj
        · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl,
            Sum.isRight_inr, and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr,
            or_false, iff_true]
          exact hPQ_adj (hP_equiv i₁).1 (hP_equiv i₁).2 (hQ_equiv j₂).1 (hQ_equiv j₂).2
        · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr,
            Bool.false_eq_true, Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl,
            or_true, iff_true]
          exact (hPQ_adj (hP_equiv i₂).1 (hP_equiv i₂).2 (hQ_equiv j₁).1 (hQ_equiv j₁).2).symm
        · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
            Sum.isRight_inr, and_true, and_false, or_self, iff_false]
          exact fun hadj ↦ hQ_ind (hQ_equiv j₁).2 (hQ_equiv j₂).2 hadj.ne hadj }
  exact ((isInducedSubgraphFree_iff G _).mp hfree).false f

/-- The union of the common neighborhoods of all `s`-element subsets of a finset `Ij`. -/
noncomputable def sTupleCommonUnion [Fintype V] (G : SimpleGraph V) (s : ℕ) (Ij : Finset V) :
    Finset V := by
  classical exact (Ij.powersetCard s).biUnion (commonNeighborFinset G)

/-- Definitional expansion of `sTupleCommonUnion`. -/
theorem sTupleCommonUnion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : ℕ) (Ij : Finset V) :
    sTupleCommonUnion G s Ij = (Ij.powersetCard s).biUnion (commonNeighborFinset G) := by
  classical ext v; simp [sTupleCommonUnion]

/-- Membership characterization for `sTupleCommonUnion`. -/
@[simp, grind =]
theorem mem_sTupleCommonUnion_iff [Fintype V] (G : SimpleGraph V) (s : ℕ) (Ij : Finset V)
    (v : V) :
    v ∈ sTupleCommonUnion G s Ij ↔ ∃ P ∈ Ij.powersetCard s, ∀ u ∈ P, G.Adj u v := by
  classical simp [sTupleCommonUnion]

/-- A vertex `v` belongs to `sTupleCommonUnion G s Ij` if and only if `v` has at least `s`
neighbors in `Ij`. -/
theorem mem_sTupleCommonUnion_iff_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : ℕ) (Ij : Finset V) (v : V) :
    v ∈ sTupleCommonUnion G s Ij ↔ s ≤ (Ij ∩ G.neighborFinset v).card := by
  rw [mem_sTupleCommonUnion_iff]
  constructor
  · rintro ⟨P, hP, hPadj⟩
    rw [Finset.mem_powersetCard] at hP
    have hPsub : P ⊆ Ij ∩ G.neighborFinset v := fun u hu ↦
      Finset.mem_inter.mpr ⟨hP.1 hu, (G.mem_neighborFinset v u).mpr (hPadj u hu).symm⟩
    exact hP.2 ▸ Finset.card_le_card hPsub
  · intro hs
    obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hs
    refine ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub.trans Finset.inter_subset_left, hPcard⟩,
      fun u hu ↦ ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hPsub hu)).2).symm⟩

/-- In a finite induced-$K_{s,t}$-free graph, if `Ij` and `I'` are independent sets, then
`|I' ∩ sTupleCommonUnion G s Ij| ≤ (t - 1) * |Ij|.choose s`. -/
theorem card_inter_sTupleCommonUnion_le_of_isInducedSubgraphFree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    {Ij I' : Finset V} (hIj_ind : G.IsIndepSet (Ij : Set V))
    (hI'_ind : G.IsIndepSet (I' : Set V)) :
    (I' ∩ sTupleCommonUnion G s Ij).card ≤ (t - 1) * Ij.card.choose s := by
  have hsub : I' ∩ sTupleCommonUnion G s Ij ⊆
      (Ij.powersetCard s).biUnion fun P ↦ I' ∩ commonNeighborFinset G P := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvI', hvK⟩
    obtain ⟨P, hP, hPadj⟩ := (mem_sTupleCommonUnion_iff G s Ij v).mp hvK
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_inter.mpr
      ⟨hvI', (mem_commonNeighborFinset_iff G P v).mpr hPadj⟩⟩
  calc (I' ∩ sTupleCommonUnion G s Ij).card
      ≤ ((Ij.powersetCard s).biUnion fun P ↦ I' ∩ commonNeighborFinset G P).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ P ∈ Ij.powersetCard s, (I' ∩ commonNeighborFinset G P).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ Ij.powersetCard s, (t - 1) := Finset.sum_le_sum fun P hP ↦ by
        rw [Finset.mem_powersetCard] at hP
        exact card_inter_commonNeighborFinset_le_of_isInducedSubgraphFree hfree
          (hIj_ind.mono (Finset.coe_subset.mpr hP.1)) hP.2 hI'_ind
    _ = (t - 1) * Ij.card.choose s := by
        simp [Finset.card_powersetCard, Nat.mul_comm]

end CommonNeighborhoods

/-! ### 2. Structural Hitting-Set Criterion -/

section HittingCriterion

variable {V : Type*}

/-- Structural hitting-set criterion for finite induced-$K_{s,t}$-free graphs: given a maximum
independent set `I`, subsets `Ij ⊆ I` and `Sj`, and a subset `H ⊆ I` of cardinality
`(t - 1) * Ij.card.choose s + 1`, the set `H ∪ NH ∪ Sj` hits every maximum independent set of
`G`, where `NH` consists of all neighbors of `H` outside `I ∪ sTupleCommonUnion G s Ij ∪ Sj`. -/
theorem isMaxIndepHittingSet_union_commonUnion_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    {I Ij Sj H : Finset V} (hI : G.IsMaximumIndepSet I) (hIj : Ij ⊆ I) (hH : H ⊆ I)
    (hH_card : H.card = (t - 1) * Ij.card.choose s + 1) :
    let K := sTupleCommonUnion G s Ij
    let NH := (Finset.univ \ (I ∪ K ∪ Sj)).filter (fun w ↦ ∃ u ∈ H, G.Adj u w)
    G.IsMaxIndepHittingSet (H ∪ NH ∪ Sj) := by
  intro K NH I' hI'
  by_contra hmiss
  push Not at hmiss
  have hI'_inter_K : (I' ∩ K).card ≤ (t - 1) * Ij.card.choose s :=
    card_inter_sTupleCommonUnion_le_of_isInducedSubgraphFree hfree
      (hI.isIndepSet.mono (Finset.coe_subset.mpr hIj)) hI'.isIndepSet
  have hI'_card : I'.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I' hI'
  have hsplit : (I' \ K).card + (I' ∩ K).card = I'.card := Finset.card_sdiff_add_card_inter I' K
  have hdisj : Disjoint H (I' \ K) := Finset.disjoint_left.mpr fun v hvH hvIK ↦
    hmiss v (Finset.mem_union_left _ (Finset.mem_union_left _ hvH)) (Finset.mem_sdiff.mp hvIK).1
  have hind : G.IsIndepSet ((H ∪ (I' \ K) : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe] at ha hb
    rcases ha with haH | ⟨haI', haK⟩ <;> rcases hb with hbH | ⟨hbI', hbK⟩
    · exact hI.isIndepSet (hH haH) (hH hbH) hab hadj
    · have hb_not_I : b ∉ I := fun hbI ↦ hI.isIndepSet (hH haH) hbI hab hadj
      have hb_not_Sj : b ∉ Sj := fun hbSj ↦
        hmiss b (Finset.mem_union_right _ hbSj) hbI'
      have hb_NH : b ∈ NH := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hb_not_I, hbK, hb_not_Sj]⟩,
          ⟨a, haH, hadj⟩⟩
      exact hmiss b (Finset.mem_union_left _ (Finset.mem_union_right _ hb_NH)) hbI'
    · have ha_not_I : a ∉ I := fun haI ↦ hI.isIndepSet haI (hH hbH) hab hadj
      have ha_not_Sj : a ∉ Sj := fun haSj ↦
        hmiss a (Finset.mem_union_right _ haSj) haI'
      have ha_NH : a ∈ NH := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [ha_not_I, haK, ha_not_Sj]⟩,
          ⟨b, hbH, hadj.symm⟩⟩
      exact hmiss a (Finset.mem_union_left _ (Finset.mem_union_right _ ha_NH)) haI'
    · exact hI'.isIndepSet haI' hbI' hab hadj
  have hle : (H ∪ (I' \ K)).card ≤ G.indepNum := hind.card_le_indepNum
  rw [Finset.card_union_of_disjoint hdisj, hH_card] at hle
  omega

end HittingCriterion

/-! ### 3. Sublinear Hitting Theorem for Induced-$K_{s,t}$-Free Graphs -/

section InducedBipartiteTheorem

private lemma choose_sub_le_choose_mul_one_sub_div (a b r : ℕ) (ha : a ≤ b) :
    ((b - a).choose r : ℝ) ≤ (b.choose r : ℝ) * (1 - (a : ℝ) / (b : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnonneg : 0 ≤ 1 - (a : ℝ) / (b : ℝ) := by
      rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb
      · simp
      · have hab : (a : ℝ) / (b : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hb)]
          exact_mod_cast ha
        linarith
    by_cases hbr : b < r + 1
    · rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.sub_le b a) hbr),
        Nat.choose_eq_zero_of_lt hbr]
      simp
    · push Not at hbr
      by_cases hbar : b - a < r + 1
      · rw [Nat.choose_eq_zero_of_lt hbar, Nat.cast_zero]
        positivity
      · push Not at hbar
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep_nat : (b - a).choose (r + 1) * (r + 1) =
            (b - a).choose r * (b - a - r) := Nat.choose_succ_right_eq (b - a) r
        have hstep_b : b.choose (r + 1) * (r + 1) = b.choose r * (b - r) :=
          Nat.choose_succ_right_eq b r
        have hfactor : ((b - a - r : ℕ) : ℝ) ≤ ((b - r : ℕ) : ℝ) * (1 - (a : ℝ) / (b : ℝ)) := by
          have hsub1 : ((b - a - r : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) - (r : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub ha]
          have hsub2 : ((b - r : ℕ) : ℝ) = (b : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
          rw [hsub1, hsub2]
          have hdiff : ((b : ℝ) - (r : ℝ)) * (1 - (a : ℝ) / (b : ℝ)) -
              ((b : ℝ) - (a : ℝ) - (r : ℝ)) = (a : ℝ) * (r : ℝ) / (b : ℝ) := by
            field_simp; ring
          linarith [show 0 ≤ (a : ℝ) * (r : ℝ) / (b : ℝ) by positivity]
        have hmul : ((b - a).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) ≤
            (b.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - (a : ℝ) / (b : ℝ)) ^ (r + 1) := by
          have hb_cast : ((b.choose r * (b - r) : ℕ) : ℝ) =
              (b.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hstep_b.symm
          calc ((b - a).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)
              = ((b - a).choose r : ℝ) * ((b - a - r : ℕ) : ℝ) := by exact_mod_cast hstep_nat
            _ ≤ ((b.choose r : ℝ) * (1 - (a : ℝ) / (b : ℝ)) ^ r) *
                  (((b - r : ℕ) : ℝ) * (1 - (a : ℝ) / (b : ℝ))) :=
                mul_le_mul ih hfactor (Nat.cast_nonneg _) (by positivity)
            _ = (b.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) *
                  (1 - (a : ℝ) / (b : ℝ)) ^ (r + 1) := by
                rw [← hb_cast]; push_cast; rw [pow_succ]; ring
        rw [mul_assoc, mul_comm ((r + 1 : ℕ) : ℝ) _, ← mul_assoc] at hmul
        exact le_of_mul_le_mul_right hmul hr_pos

private lemma choose_mul_choose_sub_le (d m k x s : ℕ)
    (hdm : d ≤ m) (hkm : k ≤ m) (hxs : x ≤ s) (hsd : s ≤ d) (hxk : x ≤ k) :
    ((d.choose x * (m - d).choose (k - x) : ℕ) : ℝ) ≤
      (m.choose k : ℝ) * (k : ℝ) ^ x * (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x) := by
  by_cases hmx : m - x = 0
  · have hkx_eq : k = x := by omega
    have hdx_eq : d = x := by omega
    have hmx_eq : m = x := by omega
    rw [hkx_eq, hdx_eq, hmx_eq]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
    rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx_pos
    · norm_num
    · exact one_le_pow₀ (by exact_mod_cast hx_pos)
  · have hdx : (d.choose x : ℝ) ≤ (m.choose x : ℝ) := by exact_mod_cast Nat.choose_le_choose x hdm
    have hsub_eq : m - d = (m - x) - (d - x) := by omega
    have hdx_le : d - x ≤ m - x := by omega
    have htail := choose_sub_le_choose_mul_one_sub_div (d - x) (m - x) (k - x) hdx_le
    rw [← hsub_eq] at htail
    have hmx_pos : (0 : ℝ) < ((m - x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmx)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : 1 - ((d - x : ℕ) : ℝ) / ((m - x : ℕ) : ℝ) ≤ 1 - ((d - s : ℕ) : ℝ) / (m : ℝ) := by
      have hdiv : ((d - s : ℕ) : ℝ) / (m : ℝ) ≤ ((d - x : ℕ) : ℝ) / ((m - x : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hmx_pos]
        exact_mod_cast Nat.mul_le_mul (Nat.sub_le_sub_left hxs d) (Nat.sub_le m x)
      linarith
    have hbase_nonneg : 0 ≤ 1 - ((d - x : ℕ) : ℝ) / ((m - x : ℕ) : ℝ) := by
      have hdiv : ((d - x : ℕ) : ℝ) / ((m - x : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hmx_pos).mpr (by exact_mod_cast hdx_le)
      linarith
    have hpow := pow_le_pow_left₀ hbase_nonneg hbase (k - x)
    have htail' : ((m - d).choose (k - x) : ℝ) ≤
        ((m - x).choose (k - x) : ℝ) * (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x) :=
      htail.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
    have hchoose_id : ((m.choose x * (m - x).choose (k - x) : ℕ) : ℝ) =
        (m.choose k : ℝ) * (k.choose x : ℝ) := by exact_mod_cast (Nat.choose_mul hxk).symm
    have hkx_le : (k.choose x : ℝ) ≤ (k : ℝ) ^ x := by exact_mod_cast Nat.choose_le_pow k x
    have h1 : 0 ≤ 1 - ((d - s : ℕ) : ℝ) / (m : ℝ) := hbase_nonneg.trans hbase
    calc ((d.choose x * (m - d).choose (k - x) : ℕ) : ℝ)
        = (d.choose x : ℝ) * ((m - d).choose (k - x) : ℝ) := by push_cast; rfl
      _ ≤ (m.choose x : ℝ) * (((m - x).choose (k - x) : ℝ) *
            (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x)) :=
          mul_le_mul hdx htail' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (m.choose k : ℝ) * (k.choose x : ℝ) * (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x) := by
          rw [← mul_assoc, ← Nat.cast_mul, hchoose_id]
      _ ≤ (m.choose k : ℝ) * (k : ℝ) ^ x * (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkx_le (Nat.cast_nonneg _))
            (by positivity)

private lemma card_filter_powersetCard_inter_eq {V : Type*} [DecidableEq V]
    {I N : Finset V} (hNI : N ⊆ I) (k x : ℕ) (hxk : x ≤ k) :
    ((I.powersetCard k).filter fun Ij ↦ (Ij ∩ N).card = x).card =
      N.card.choose x * (I.card - N.card).choose (k - x) := by
  rw [← Finset.card_sdiff_of_subset hNI, ← Finset.card_powersetCard,
    ← Finset.card_powersetCard, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hAN, hAx⟩, ⟨hBsub, hBkx⟩⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦
      (Finset.mem_sdiff.mp (hBsub hvB)).2 (hAN hvA)
    have hinter : (A ∪ B) ∩ N = A := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hv, hvN⟩ ↦ hv.elim id fun hvB ↦ absurd hvN (Finset.mem_sdiff.mp (hBsub hvB)).2,
        fun hvA ↦ ⟨Or.inl hvA, hAN hvA⟩⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset (hAN.trans hNI) (hBsub.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hAx, hBkx]; omega
    · rw [hinter, hAx]
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at h₁ h₂
    have hsplit : ∀ A B : Finset V, A ⊆ N → B ⊆ I \ N → (A ∪ B) ∩ N = A ∧ (A ∪ B) \ N = B := by
      intro A B hA hB; constructor <;> (ext v; simp only [Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_union])
      · exact ⟨fun ⟨hv, hvN⟩ ↦ hv.elim id fun hvB ↦ absurd hvN (Finset.mem_sdiff.mp (hB hvB)).2,
          fun hvA ↦ ⟨Or.inl hvA, hA hvA⟩⟩
      · exact ⟨fun ⟨hv, hvN⟩ ↦ hv.elim (fun hvA ↦ absurd (hA hvA) hvN) id,
          fun hvB ↦ ⟨Or.inr hvB, (Finset.mem_sdiff.mp (hB hvB)).2⟩⟩
    have h1 := hsplit A₁ B₁ h₁.1.1 h₁.2.1
    have h2 := hsplit A₂ B₂ h₂.1.1 h₂.2.1
    exact Prod.ext (by rw [← h1.1, heq, h2.1]) (by rw [← h1.2, heq, h2.2])
  · intro Ij hIj
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hIj
    rcases hIj with ⟨⟨hIjI, hIjk⟩, hcard_x⟩
    refine ⟨(Ij ∩ N, Ij \ N), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hcard_x⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvIj, hvN⟩
      exact Finset.mem_sdiff.mpr ⟨hIjI hvIj, hvN⟩
    · have hsplit := Finset.card_sdiff_add_card_inter Ij N; dsimp only; omega
    · ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma exists_subset_card_sum_le_of_sum_eq {V : Type*}
    {I : Finset V} (w : V → ℕ) (h₀ : ℕ) (hh₀_pos : 1 ≤ h₀) (hh₀_le : h₀ ≤ I.card) :
    ∃ H ∈ I.powersetCard h₀,
      I.card * (∑ u ∈ H, w u) ≤ h₀ * (∑ u ∈ I, w u) := by
  classical
  have hne : (I.powersetCard h₀).Nonempty := Finset.powersetCard_nonempty.mpr hh₀_le
  have hcount : ∀ u ∈ I,
      ((I.powersetCard h₀).filter fun H ↦ u ∈ H).card = (I.card - 1).choose (h₀ - 1) := by
    intro u hu
    have hfilt : (I.powersetCard h₀).filter (fun H ↦ u ∈ H) =
        (I.powersetCard h₀).filter ({u} ⊆ ·) := by
      ext H; simp [Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_filter_powersetCard_subset {u} I h₀ (Finset.singleton_subset_iff.mpr hu)
      (by simpa using hh₀_pos)]
    simp
  have hswap : ∑ H ∈ I.powersetCard h₀, ∑ u ∈ H, w u =
      (I.card - 1).choose (h₀ - 1) * ∑ u ∈ I, w u := by
    calc ∑ H ∈ I.powersetCard h₀, ∑ u ∈ H, w u
        = ∑ H ∈ I.powersetCard h₀, ∑ u ∈ I, (if u ∈ H then w u else 0) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp [(Finset.mem_powersetCard.mp hH).1]
      _ = ∑ u ∈ I, ∑ H ∈ I.powersetCard h₀, (if u ∈ H then w u else 0) := Finset.sum_comm
      _ = ∑ u ∈ I, ((I.powersetCard h₀).filter fun H ↦ u ∈ H).card * w u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      _ = ∑ u ∈ I, (I.card - 1).choose (h₀ - 1) * w u :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hcount u hu]
      _ = (I.card - 1).choose (h₀ - 1) * ∑ u ∈ I, w u := by rw [← Finset.mul_sum]
  have hid : I.card * (I.card - 1).choose (h₀ - 1) = I.card.choose h₀ * h₀ := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le (hh₀_pos.trans hh₀_le)
    obtain ⟨h', hh'⟩ := Nat.exists_eq_add_of_le hh₀_pos
    rw [Nat.add_comm 1 m'] at hm'
    rw [Nat.add_comm 1 h'] at hh'
    rw [hm', hh', Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact Nat.add_one_mul_choose_eq m' h'
  have htotal : ∑ H ∈ I.powersetCard h₀, I.card * (∑ u ∈ H, w u) =
      (I.powersetCard h₀).card * (h₀ * ∑ u ∈ I, w u) := by
    rw [← Finset.mul_sum, hswap, ← mul_assoc, hid, Finset.card_powersetCard]
    ring
  by_contra hnone
  push Not at hnone
  have hgt : (I.powersetCard h₀).card * (h₀ * ∑ u ∈ I, w u) <
      ∑ H ∈ I.powersetCard h₀, I.card * (∑ u ∈ H, w u) := by
    calc (I.powersetCard h₀).card * (h₀ * ∑ u ∈ I, w u)
        = ∑ _H ∈ I.powersetCard h₀, (h₀ * ∑ u ∈ I, w u) := by simp
      _ < ∑ H ∈ I.powersetCard h₀, I.card * (∑ u ∈ H, w u) :=
          Finset.sum_lt_sum_of_nonempty hne fun H hH ↦ hnone H hH
  omega

private lemma exists_nat_le_log (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ Real.log (n : ℝ) := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop C)
  exact ⟨Nat.ceil X, fun n hn ↦ hX (n : ℝ) (Nat.ceil_le.mp hn)⟩

private lemma exists_nat_mul_log_rpow_le (C : ℝ) (hC : 0 < C) (r : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (Real.log (n : ℝ)) ^ r ≤ (n : ℝ) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop r zero_lt_one).bound (inv_pos.mpr hC)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hlo.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max (Nat.ceil X) 1, fun n hn ↦ ?_⟩
  have hXn : X ≤ (n : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans hn)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1n
  obtain ⟨hbound, _⟩ := hX (n : ℝ) hXn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn r), Real.rpow_one,
    Real.norm_of_nonneg hn_pos.le] at hbound
  calc C * (Real.log (n : ℝ)) ^ r
      ≤ C * (C⁻¹ * (n : ℝ)) := mul_le_mul_of_nonneg_left hbound hC.le
    _ = (n : ℝ) := by field_simp

private noncomputable def degreeBucket {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (s j : ℕ) : Finset V :=
  let n : ℕ := Fintype.card V
  let L : ℝ := Real.log (n : ℝ)
  (Finset.univ \ I).filter fun v ↦
    (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) ≤
        ((I ∩ G.neighborFinset v).card : ℝ) ∧
      ((I ∩ G.neighborFinset v).card : ℝ) <
        (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ))

private lemma exists_degree_bucket_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) {s : ℕ} (hs : 1 ≤ s) {δ' : ℝ}
    (hδ' : 0 < δ') (hI_pos : 1 ≤ I.card) (hL : 1 < Real.log (Fintype.card V : ℝ)) :
    let M : ℕ := Nat.ceil (2 / δ') + 1
    ∃ j ∈ Finset.Icc 1 M,
      ((degreeBucket G I s j).card : ℝ) < δ' * (Fintype.card V : ℝ) / 2 := by
  intro M
  let n : ℕ := Fintype.card V
  let L : ℝ := Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    have hL0 : L = 0 := by simp [L, hn0]
    linarith
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (degreeBucket G I s) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [degreeBucket, Finset.mem_filter] at hv₁ hv₂
    have hpow : (10 * s) ^ (2 * j₁ + 1) ≤ (10 * s) ^ (2 * j₂ - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hrpow : L ^ (-(((10 * s) ^ (2 * j₂ - 1) : ℕ) : ℝ)) ≤
        L ^ (-(((10 * s) ^ (2 * j₁ + 1) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (neg_le_neg_iff.mpr (by exact_mod_cast hpow))
    linarith [mul_le_mul_of_nonneg_left hrpow hn_pos.le, hv₁.2.1, hv₂.2.2]
  have hsum_le : ∑ j ∈ Finset.Icc 1 M, (degreeBucket G I s j).card ≤ (Finset.univ \ I).card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun v hv ↦ ?_
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact (Finset.mem_filter.mp hvj).1
  have hlt_n : ∑ j ∈ Finset.Icc 1 M, (degreeBucket G I s j).card < n := by
    have hsdiff : (Finset.univ \ I).card = n - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hI_le : I.card ≤ n := by simpa [n] using Finset.card_le_univ I
    omega
  have hM_gt : 2 / δ' < (M : ℝ) := by
    have hceil : 2 / δ' ≤ (Nat.ceil (2 / δ') : ℝ) := Nat.le_ceil _
    have hM_eq : (M : ℝ) = (Nat.ceil (2 / δ') : ℝ) + 1 := by simp [M]
    linarith
  by_contra hnone
  push Not at hnone
  have hsum_ge : (M : ℝ) * (δ' * (n : ℝ) / 2) ≤
      ∑ j ∈ Finset.Icc 1 M, ((degreeBucket G I s j).card : ℝ) :=
    calc (M : ℝ) * (δ' * (n : ℝ) / 2)
        = ∑ _j ∈ Finset.Icc 1 M, (δ' * (n : ℝ) / 2) := by simp
      _ ≤ ∑ j ∈ Finset.Icc 1 M, ((degreeBucket G I s j).card : ℝ) := Finset.sum_le_sum hnone
  have hlt_n_r : (∑ j ∈ Finset.Icc 1 M, ((degreeBucket G I s j).card : ℝ)) < (n : ℝ) := by
    exact_mod_cast hlt_n
  have h1 : 1 < (M : ℝ) * (δ' / 2) := by
    have hmul := mul_lt_mul_of_pos_right hM_gt (half_pos hδ')
    have hcancel : (2 / δ') * (δ' / 2) = 1 := by field_simp
    rwa [hcancel] at hmul
  have hn_lt : (n : ℝ) < (M : ℝ) * (δ' * (n : ℝ) / 2) := by
    calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ < ((M : ℝ) * (δ' / 2)) * (n : ℝ) := mul_lt_mul_of_pos_right h1 hn_pos
      _ = (M : ℝ) * (δ' * (n : ℝ) / 2) := by ring
  linarith

private lemma lowDegree_term_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I B_S : Finset V) {s t j k : ℕ} (hs : 1 ≤ s) (ht1 : 1 ≤ t)
    (hk1 : 1 ≤ k) {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hL_big : (8 * (t : ℝ)) / (c * δ') ≤ Real.log (Fintype.card V : ℝ))
    (hk_ub : (k : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ))
    (hBS_deg : ∀ v ∈ B_S, ((I ∩ G.neighborFinset v).card : ℝ) <
      (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^
        (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ))) :
    (∑ v ∈ B_S, ((I ∩ G.neighborFinset v).card : ℝ) *
      (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)) ≤
      (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (Fintype.card V : ℝ) ^ 2 /
        (k : ℝ) ^ s) := by
  let n : ℕ := Fintype.card V
  let L : ℝ := Real.log (n : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL_pos : 0 < L := by linarith
  have hexp_le : s * (10 * s) ^ (2 * j) + 1 ≤ (10 * s) ^ (2 * j + 1) := by
    have hpow_ge : 1 ≤ (10 * s) ^ (2 * j) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ']; nlinarith
  have hk_pow : (k : ℝ) ^ s ≤ L ^ (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ)) :=
    calc (k : ℝ) ^ s
        ≤ (L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ)) ^ s :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_ub s
      _ = L ^ ((((10 * s) ^ (2 * j) : ℕ) : ℝ) * (s : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      _ = L ^ (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ)) := by congr 1; push_cast; ring
  have hrpow_prod : L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) * (k : ℝ) ^ s ≤ L⁻¹ := by
    have h1 : L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) *
        L ^ (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ)) =
        L ^ ((-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) +
          (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ))) := (Real.rpow_add hL_pos _ _).symm
    have hle_r : ((s * (10 * s) ^ (2 * j) : ℕ) : ℝ) + 1 ≤
        (((10 * s) ^ (2 * j + 1) : ℕ) : ℝ) := by exact_mod_cast hexp_le
    have h3 : L ^ ((-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) +
        (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ))) ≤ L⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith :
        (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) +
          (((s * (10 * s) ^ (2 * j) : ℕ) : ℝ)) ≤ -(1 : ℝ))).trans_eq (Real.rpow_neg_one L)
    exact (mul_le_mul_of_nonneg_left hk_pow (Real.rpow_nonneg hL_pos.le _)).trans
      (h1 ▸ h3)
  have hLinv : L⁻¹ ≤ c * δ' / (8 * (t : ℝ)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hL_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hL_big (by positivity : 0 ≤ c * δ')
    have hcancel : c * δ' * (8 * (t : ℝ) / (c * δ')) = 8 * (t : ℝ) := by field_simp
    linarith
  have hL_bound : L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ)) ≤
      (c * δ' / (8 * (t : ℝ))) / (k : ℝ) ^ s :=
    (le_div_iff₀ (pow_pos hk_pos s)).mpr (hrpow_prod.trans hLinv)
  have hterm : ∀ v ∈ B_S, ((I ∩ G.neighborFinset v).card : ℝ) *
      (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ) ≤
      (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s) := by
    intro v hv
    have hfilt : (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ) ≤
        (I.card.choose k : ℝ) := by
      have hcard_le := Finset.card_le_card
        (Finset.filter_subset (fun Ij ↦ v ∉ sTupleCommonUnion G s Ij) (I.powersetCard k))
      rw [Finset.card_powersetCard] at hcard_le
      exact_mod_cast hcard_le
    have hdeg_le : ((I ∩ G.neighborFinset v).card : ℝ) ≤
        (n : ℝ) * ((c * δ' / (8 * (t : ℝ))) / (k : ℝ) ^ s) :=
      (hBS_deg v hv).le.trans (mul_le_mul_of_nonneg_left hL_bound (Nat.cast_nonneg n))
    calc ((I ∩ G.neighborFinset v).card : ℝ) *
          (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)
        ≤ ((n : ℝ) * ((c * δ' / (8 * (t : ℝ))) / (k : ℝ) ^ s)) * (I.card.choose k : ℝ) :=
          mul_le_mul hdeg_le hfilt (Nat.cast_nonneg _) (by positivity)
      _ = (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s) := by ring
  have hBS_card : (B_S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ B_S)
  calc (∑ v ∈ B_S, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ))
      ≤ ∑ _v ∈ B_S, (I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s) := Finset.sum_le_sum hterm
    _ = (B_S.card : ℝ) * ((I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s)) := by simp
    _ ≤ (n : ℝ) * ((I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s)) :=
        mul_le_mul_of_nonneg_right hBS_card (by positivity)
    _ = (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) := by ring

private lemma card_filter_notMem_sTupleCommonUnion_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (s k : ℕ) (v : V) (hsk : s ≤ k) :
    let d := (I ∩ G.neighborFinset v).card
    (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ) =
      ∑ x ∈ Finset.range s, ((d.choose x * (I.card - d).choose (k - x) : ℕ) : ℝ) := by
  intro d
  let Nv : Finset V := I ∩ G.neighborFinset v
  have hNv_sub : Nv ⊆ I := Finset.inter_subset_left
  have hinter_eq : ∀ Ij ∈ I.powersetCard k, Ij ∩ G.neighborFinset v = Ij ∩ Nv := by
    intro Ij hIj; ext u; simp only [Finset.mem_inter, Nv]
    exact ⟨fun ⟨hu1, hu2⟩ ↦ ⟨hu1, (Finset.mem_powersetCard.mp hIj).1 hu1, hu2⟩,
      fun ⟨hu1, _, hu2⟩ ↦ ⟨hu1, hu2⟩⟩
  have hfilt_eq : (I.powersetCard k).filter (fun Ij ↦ v ∉ sTupleCommonUnion G s Ij) =
      (Finset.range s).biUnion fun x ↦ (I.powersetCard k).filter fun Ij ↦
        (Ij ∩ Nv).card = x := by
    ext Ij; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hIj, hvK⟩
      rw [mem_sTupleCommonUnion_iff_le_card, not_le, hinter_eq Ij hIj] at hvK
      exact ⟨(Ij ∩ Nv).card, hvK, hIj, rfl⟩
    · rintro ⟨x, hx, hIj, hcard_x⟩
      refine ⟨hIj, ?_⟩
      rw [mem_sTupleCommonUnion_iff_le_card, not_le, hinter_eq Ij hIj, hcard_x]
      exact hx
  have hfilt_disj : (Finset.range s : Set ℕ).PairwiseDisjoint
      (fun x ↦ (I.powersetCard k).filter fun Ij ↦ (Ij ∩ Nv).card = x) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Ij h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hfilt_eq, Finset.card_biUnion hfilt_disj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [card_filter_powersetCard_inter_eq hNv_sub k x (by have := Finset.mem_range.mp hx; omega)]

private lemma one_sub_div_pow_le_factorial_div_pow {a m k x s R : ℕ} {L : ℝ}
    (ham : a ≤ m) (hm_pos : 0 < m) (hL_pos : 0 < L) (hx : x < s) (hsk : s ≤ k)
    (hy : (1 / 4 : ℝ) * L ≤ (a : ℝ) * ((k - s : ℕ) : ℝ) / (m : ℝ)) :
    (1 - (a : ℝ) / (m : ℝ)) ^ (k - x) ≤ (Nat.factorial R : ℝ) * 4 ^ R / L ^ R := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h1sub_nonneg : 0 ≤ 1 - (a : ℝ) / (m : ℝ) := by
    have : (a : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr (by exact_mod_cast ham)
    linarith
  have h1sub_le_one : 1 - (a : ℝ) / (m : ℝ) ≤ 1 := by
    have : 0 ≤ (a : ℝ) / (m : ℝ) := by positivity
    linarith
  have hpow_mono : (1 - (a : ℝ) / (m : ℝ)) ^ (k - x) ≤ (1 - (a : ℝ) / (m : ℝ)) ^ (k - s) :=
    pow_le_pow_of_le_one h1sub_nonneg h1sub_le_one (by omega)
  have h1sub_exp : 1 - (a : ℝ) / (m : ℝ) ≤ Real.exp (-((a : ℝ) / (m : ℝ))) := by
    linarith [Real.add_one_le_exp (-((a : ℝ) / (m : ℝ)))]
  have hpow_exp : (1 - (a : ℝ) / (m : ℝ)) ^ (k - s) ≤
      Real.exp (-((a : ℝ) * ((k - s : ℕ) : ℝ) / (m : ℝ))) := by
    calc (1 - (a : ℝ) / (m : ℝ)) ^ (k - s)
        ≤ (Real.exp (-((a : ℝ) / (m : ℝ)))) ^ (k - s) :=
          pow_le_pow_left₀ h1sub_nonneg h1sub_exp (k - s)
      _ = Real.exp (((k - s : ℕ) : ℝ) * (-((a : ℝ) / (m : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((a : ℝ) * ((k - s : ℕ) : ℝ) / (m : ℝ))) := by congr 1; ring
  have hexp_mono : Real.exp (-((a : ℝ) * ((k - s : ℕ) : ℝ) / (m : ℝ))) ≤
      Real.exp (-((1 / 4 : ℝ) * L)) := Real.exp_le_exp.mpr (by linarith)
  have hfact := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * L) (by positivity) R
  have hexp_inv : Real.exp (-((1 / 4 : ℝ) * L)) ≤ (Nat.factorial R : ℝ) * 4 ^ R / L ^ R := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : 0 < ((1 / 4 : ℝ) * L) ^ R / (Nat.factorial R : ℝ)) hfact
    rw [inv_div] at hinv
    have hid : (Nat.factorial R : ℝ) / ((1 / 4 : ℝ) * L) ^ R =
        (Nat.factorial R : ℝ) * 4 ^ R / L ^ R := by
      rw [mul_pow, one_div, inv_pow]; field_simp
    rwa [hid] at hinv
  exact hpow_mono.trans (hpow_exp.trans (hexp_mono.trans hexp_inv))

private lemma highDegree_vertex_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) {s t j M k : ℕ} (hs : 1 ≤ s) (ht1 : 1 ≤ t)
    (hj1 : 1 ≤ j) {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hm_le : 2 * (I.card : ℝ) ≤ (Fintype.card V : ℝ))
    (hk_le_m : k ≤ I.card) (hks : 2 * s ≤ k) (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hk_lb : (1 / 2 : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤
      (k : ℝ))
    (hk_ub : (k : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * M) : ℕ) : ℝ))
    (hL_big : let R : ℕ := 2 * s * (10 * s) ^ (2 * M) + 1
      (8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / (c * δ') ≤
        Real.log (Fintype.card V : ℝ))
    {v : V} (hv_sd : 2 * s ≤ (I ∩ G.neighborFinset v).card)
    (hv_deg : (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^
      (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤ ((I ∩ G.neighborFinset v).card : ℝ)) :
    ((I ∩ G.neighborFinset v).card : ℝ) *
      (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ) ≤
      (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (Fintype.card V : ℝ) /
        (k : ℝ) ^ s) := by
  let n : ℕ := Fintype.card V
  let m : ℕ := I.card
  let L : ℝ := Real.log (n : ℝ)
  let A : ℕ := (10 * s) ^ (2 * M)
  let R : ℕ := 2 * s * A + 1
  let d : ℕ := (I ∩ G.neighborFinset v).card
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hL_pos : 0 < L := by linarith
  have hdm : d ≤ m := Finset.card_le_card Finset.inter_subset_left
  have hsd : s ≤ d := le_trans (by omega : s ≤ 2 * s) hv_sd
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hfact_div_nonneg : 0 ≤ (Nat.factorial R : ℝ) * 4 ^ R / L ^ R :=
    div_nonneg (by positivity) (pow_nonneg hL_pos.le R)
  have hexp_gap : 1 ≤ (10 * s) ^ (2 * j) - (10 * s) ^ (2 * j - 1) := by
    have hle : (10 * s) ^ (2 * j - 1) + 1 ≤ (10 * s) ^ (2 * j) := by
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have hpow_ge : 1 ≤ (10 * s) ^ (2 * j - 1) := Nat.one_le_pow _ _ (by omega)
      nth_rw 2 [h2j]; rw [pow_succ']; nlinarith
    omega
  have hcount_lt := card_filter_notMem_sTupleCommonUnion_eq G I s k v (by omega)
  have hds_lb : (1 / 2 : ℝ) * (d : ℝ) ≤ ((d - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsd]
    have h2sd_r : (2 : ℝ) * (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hv_sd
    linarith
  have hks_lb : (1 / 2 : ℝ) * (k : ℝ) ≤ ((k - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : s ≤ k)]
    have h2sk_r : (2 : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hks
    linarith
  have hy_lb : (1 / 4 : ℝ) * L ≤ ((d - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) / (m : ℝ) := by
    have hd_half : (1 / 2 : ℝ) * (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤
        ((d - s : ℕ) : ℝ) :=
      ((mul_le_mul_of_nonneg_left hv_deg (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans'
        (by ring_nf; rfl)).trans hds_lb
    have hk_quarter : (1 / 4 : ℝ) * L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤
        ((k - s : ℕ) : ℝ) :=
      ((mul_le_mul_of_nonneg_left hk_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans'
        (by ring_nf; rfl)).trans hks_lb
    have hrpow_sub : L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) *
        L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) =
        L ^ (((10 * s) ^ (2 * j) - (10 * s) ^ (2 * j - 1) : ℕ) : ℝ) := by
      rw [← Real.rpow_add hL_pos]; congr 1
      have hle : (10 * s) ^ (2 * j - 1) ≤ (10 * s) ^ (2 * j) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.cast_sub hle]; ring
    have hnum : ((1 / 8 : ℝ) * (n : ℝ)) *
        L ^ (((10 * s) ^ (2 * j) - (10 * s) ^ (2 * j - 1) : ℕ) : ℝ) ≤
        ((d - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) :=
      calc ((1 / 8 : ℝ) * (n : ℝ)) *
            L ^ (((10 * s) ^ (2 * j) - (10 * s) ^ (2 * j - 1) : ℕ) : ℝ)
          = ((1 / 2 : ℝ) * (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ))) *
              ((1 / 4 : ℝ) * L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ)) := by rw [← hrpow_sub]; ring
        _ ≤ ((d - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) :=
            mul_le_mul hd_half hk_quarter (by positivity) (Nat.cast_nonneg _)
    have hL_gap : L ≤ L ^ (((10 * s) ^ (2 * j) - (10 * s) ^ (2 * j - 1) : ℕ) : ℝ) :=
      (Real.rpow_one L).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hexp_gap))
    have hnum' : (1 / 8 : ℝ) * (n : ℝ) * L ≤ ((d - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hL_gap (by positivity)).trans hnum
    rw [le_div_iff₀ hm_pos]
    calc (1 / 4 : ℝ) * L * (m : ℝ) = (1 / 8 : ℝ) * (2 * (m : ℝ)) * L := by ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hL_pos.le
      _ ≤ ((d - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) := hnum'
  have h1sub_nonneg : 0 ≤ 1 - ((d - s : ℕ) : ℝ) / (m : ℝ) := by
    have : ((d - s : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (by exact_mod_cast (show d - s ≤ m by omega))
    linarith
  have hsum_terms : (∑ x ∈ Finset.range s,
      ((d.choose x * (m - d).choose (k - x) : ℕ) : ℝ)) ≤
      (m.choose k : ℝ) * (s : ℝ) * (k : ℝ) ^ s * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) := by
    calc (∑ x ∈ Finset.range s, ((d.choose x * (m - d).choose (k - x) : ℕ) : ℝ))
        ≤ ∑ x ∈ Finset.range s,
            (m.choose k : ℝ) * (k : ℝ) ^ x * (1 - ((d - s : ℕ) : ℝ) / (m : ℝ)) ^ (k - x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.mem_range] at hx
          exact choose_mul_choose_sub_le d m k x s hdm hk_le_m hx.le hsd (by omega)
      _ ≤ ∑ _x ∈ Finset.range s,
            (m.choose k : ℝ) * (k : ℝ) ^ s * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx_lt := Finset.mem_range.mp hx
          have hkx_pow : (k : ℝ) ^ x ≤ (k : ℝ) ^ s :=
            pow_le_pow_right₀ (by exact_mod_cast hk1) hx_lt.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hkx_pow (Nat.cast_nonneg _))
            (one_sub_div_pow_le_factorial_div_pow (by omega) hm_pos_nat hL_pos hx_lt
              (by omega) hy_lb)
            (pow_nonneg h1sub_nonneg _) (by positivity)
      _ = (m.choose k : ℝ) * (s : ℝ) * (k : ℝ) ^ s *
            ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) := by
          simp [Finset.sum_const, Finset.card_range]; ring
  have hk_2s : (k : ℝ) ^ (2 * s) ≤ L ^ (2 * s * A) := by
    have h1 : (k : ℝ) ≤ L ^ (A : ℝ) := hk_ub
    calc (k : ℝ) ^ (2 * s)
        ≤ (L ^ (A : ℝ)) ^ (2 * s) := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 (2 * s)
      _ = L ^ ((A : ℝ) * ((2 * s : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      _ = L ^ (2 * s * A) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hL_cancel : L ^ (2 * s * A) / L ^ R = L⁻¹ := by
    have hR_eq : R = (2 * s * A) + 1 := rfl
    rw [hR_eq, pow_succ]
    field_simp
  have hL_inv_bound : (s : ℝ) * (k : ℝ) ^ (2 * s) *
      ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) ≤ c * δ' / (8 * (t : ℝ)) := by
    have h1 : (s : ℝ) * (k : ℝ) ^ (2 * s) * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) ≤
        (s : ℝ) * L ^ (2 * s * A) * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_2s (Nat.cast_nonneg _))
        hfact_div_nonneg
    have h2 : (s : ℝ) * L ^ (2 * s * A) * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R) =
        ((s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / L := by
      calc (s : ℝ) * L ^ (2 * s * A) * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R)
          = ((s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) * (L ^ (2 * s * A) / L ^ R) := by ring
        _ = ((s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) * L⁻¹ := by rw [hL_cancel]
        _ = ((s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / L := by rw [div_eq_mul_inv]
    have h3 : ((s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / L ≤ c * δ' / (8 * (t : ℝ)) := by
      rw [div_le_div_iff₀ hL_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL_big (by positivity : 0 ≤ c * δ')
      have hcancel : c * δ' * ((8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) /
          (c * δ')) = 8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R := by
        field_simp
      linarith
    exact h1.trans (h2.le.trans h3)
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hdm.trans (Finset.card_le_univ I))
  calc ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)
      = (d : ℝ) * ∑ x ∈ Finset.range s, ((d.choose x * (m - d).choose (k - x) : ℕ) : ℝ) := by
        rw [hcount_lt]
    _ ≤ (n : ℝ) * ((m.choose k : ℝ) * (s : ℝ) * (k : ℝ) ^ s *
          ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R)) :=
        mul_le_mul hd_le_n hsum_terms (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Nat.cast_nonneg n)
    _ = (m.choose k : ℝ) * ((n : ℝ) / (k : ℝ) ^ s) *
          ((s : ℝ) * (k : ℝ) ^ (2 * s) * ((Nat.factorial R : ℝ) * 4 ^ R / L ^ R)) := by
        have hk2s_eq : (k : ℝ) ^ (2 * s) = (k : ℝ) ^ s * (k : ℝ) ^ s := by
          rw [two_mul, pow_add]
        rw [hk2s_eq]
        field_simp
    _ ≤ (m.choose k : ℝ) * ((n : ℝ) / (k : ℝ) ^ s) * (c * δ' / (8 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left hL_inv_bound (by positivity)
    _ = (m.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s) := by ring

private lemma highDegree_term_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I B_L : Finset V) {s t j M k : ℕ} (hs : 1 ≤ s) (ht1 : 1 ≤ t)
    (hj1 : 1 ≤ j) {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hm_le : 2 * (I.card : ℝ) ≤ (Fintype.card V : ℝ))
    (hk_le_m : k ≤ I.card) (hks : 2 * s ≤ k)
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hk_lb : (1 / 2 : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤
      (k : ℝ))
    (hk_ub : (k : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * M) : ℕ) : ℝ))
    (hL_big : let R : ℕ := 2 * s * (10 * s) ^ (2 * M) + 1
      (8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / (c * δ') ≤
        Real.log (Fintype.card V : ℝ))
    (hBL_deg : ∀ v ∈ B_L, 2 * s ≤ (I ∩ G.neighborFinset v).card ∧
      (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^
        (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤
        ((I ∩ G.neighborFinset v).card : ℝ)) :
    (∑ v ∈ B_L, ((I ∩ G.neighborFinset v).card : ℝ) *
      (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)) ≤
      (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (Fintype.card V : ℝ) ^ 2 /
        (k : ℝ) ^ s) := by
  let n : ℕ := Fintype.card V
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hBL_card : (B_L.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ B_L)
  calc (∑ v ∈ B_L, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ))
      ≤ ∑ _v ∈ B_L, (I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s) :=
        Finset.sum_le_sum fun v hv ↦ highDegree_vertex_bound G I hs ht1 hj1 hc hδ' hm_le
          hk_le_m hks hL1 hk_lb hk_ub hL_big (hBL_deg v hv).1 (hBL_deg v hv).2
    _ = (B_L.card : ℝ) * ((I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s)) := by simp
    _ ≤ (n : ℝ) * ((I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) / (k : ℝ) ^ s)) :=
        mul_le_mul_of_nonneg_right hBL_card (by positivity)
    _ = (I.card.choose k : ℝ) * ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) := by ring

private lemma exists_powersetCard_sdiff_commonUnion_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) {s t j M k : ℕ}
    (hs : 1 ≤ s) (ht1 : 1 ≤ t) (hj1 : 1 ≤ j) {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hm_le : 2 * (I.card : ℝ) ≤ (Fintype.card V : ℝ))
    (hk_le_m : k ≤ I.card) (hks : 2 * s ≤ k)
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hk_lb : (1 / 2 : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤
      (k : ℝ))
    (hk_ub : (k : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * M) : ℕ) : ℝ))
    (hk_ub_j : (k : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ))
    (hL_big1 : (8 * (t : ℝ)) / (c * δ') ≤ Real.log (Fintype.card V : ℝ))
    (hL_big2 : let R : ℕ := 2 * s * (10 * s) ^ (2 * M) + 1
      (8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / (c * δ') ≤
        Real.log (Fintype.card V : ℝ))
    (h_two_s : (2 * (s : ℝ)) ≤ (Fintype.card V : ℝ) *
      (Real.log (Fintype.card V : ℝ)) ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ))) :
    let Sj := degreeBucket G I s j
    ∃ Ij ∈ I.powersetCard k,
      (∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
        ((I ∩ G.neighborFinset v).card : ℝ)) ≤
        (c * δ' / (4 * (t : ℝ))) * (Fintype.card V : ℝ) ^ 2 / (k : ℝ) ^ s := by
  intro Sj
  let n : ℕ := Fintype.card V
  let L : ℝ := Real.log (n : ℝ)
  let U₀ : Finset V := Finset.univ \ (I ∪ Sj)
  let B_S : Finset V := U₀.filter fun v ↦
    ((I ∩ G.neighborFinset v).card : ℝ) < (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ))
  let B_L : Finset V := U₀.filter fun v ↦
    (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤ ((I ∩ G.neighborFinset v).card : ℝ)
  have hU₀_sub : U₀ ⊆ B_S ∪ B_L := by
    intro v hv
    by_cases hlt : ((I ∩ G.neighborFinset v).card : ℝ) <
        (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j + 1) : ℕ) : ℝ))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlt⟩)
    · push Not at hlt
      have hv_not_Sj : v ∉ Sj :=
        fun hvSj ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvSj)
      have hv_not_I : v ∈ Finset.univ \ I := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ v, fun hvI ↦
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvI)⟩
      have hge : (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤
          ((I ∩ G.neighborFinset v).card : ℝ) := by
        by_contra hlt2
        push Not at hlt2
        exact hv_not_Sj (Finset.mem_filter.mpr ⟨hv_not_I, hlt, hlt2⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hge⟩)
  have hswap : (∑ Ij ∈ I.powersetCard k,
      ∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
        ((I ∩ G.neighborFinset v).card : ℝ)) =
      ∑ v ∈ U₀, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ) := by
    have h1 : ∀ Ij ∈ I.powersetCard k,
        (∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
          ((I ∩ G.neighborFinset v).card : ℝ)) =
        ∑ v ∈ U₀, if v ∉ sTupleCommonUnion G s Ij then
          ((I ∩ G.neighborFinset v).card : ℝ) else 0 := by
      intro Ij _
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp only [U₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        true_and]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hk1 : 1 ≤ k := by omega
  have hBS_bound := lowDegree_term_bound G I B_S hs ht1 hk1 hc hδ' hL1 hL_big1 hk_ub_j
    fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hBL_deg : ∀ v ∈ B_L, 2 * s ≤ (I ∩ G.neighborFinset v).card ∧
      (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) ≤
        ((I ∩ G.neighborFinset v).card : ℝ) := by
    intro v hv
    have hge := (Finset.mem_filter.mp hv).2
    refine ⟨?_, hge⟩
    have h2s_le : (2 * (s : ℝ)) ≤ ((I ∩ G.neighborFinset v).card : ℝ) := h_two_s.trans hge
    exact_mod_cast h2s_le
  have hBL_bound := highDegree_term_bound G I B_L hs ht1 hj1 hc hδ' hm_le hk_le_m hks hL1
    hk_lb hk_ub hL_big2 hBL_deg
  have hsum_split : (∑ v ∈ U₀, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)) ≤
      (∑ v ∈ B_S, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)) +
      (∑ v ∈ B_L, ((I ∩ G.neighborFinset v).card : ℝ) *
        (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)) := by
    let f : V → ℝ := fun v ↦ ((I ∩ G.neighborFinset v).card : ℝ) *
      (((I.powersetCard k).filter fun Ij ↦ v ∉ sTupleCommonUnion G s Ij).card : ℝ)
    have hf_nn : ∀ v, 0 ≤ f v := fun _ ↦ by positivity
    have hpart := Finset.sum_union_inter (s₁ := B_S) (s₂ := B_L) (f := f)
    have hnn : 0 ≤ ∑ v ∈ B_S ∩ B_L, f v := Finset.sum_nonneg fun v _ ↦ hf_nn v
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hU₀_sub (f := f) fun v _ _ ↦ hf_nn v]
  have htotal : (∑ Ij ∈ I.powersetCard k,
      ∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
        ((I ∩ G.neighborFinset v).card : ℝ)) ≤
      (I.card.choose k : ℝ) * ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) := by
    rw [hswap]
    have hadd := add_le_add hBS_bound hBL_bound
    have hsum_eq : (I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) +
        (I.card.choose k : ℝ) *
          ((c * δ' / (8 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) =
        (I.card.choose k : ℝ) * ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) := by ring
    exact hsum_split.trans (hadd.trans_eq hsum_eq)
  have hne : (I.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk_le_m
  by_contra hnone
  push Not at hnone
  have hgt : (I.card.choose k : ℝ) * ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) <
      ∑ Ij ∈ I.powersetCard k,
        ∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
          ((I ∩ G.neighborFinset v).card : ℝ) := by
    calc (I.card.choose k : ℝ) * ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s)
        = ∑ _Ij ∈ I.powersetCard k,
            ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) := by
          simp [Finset.sum_const, Finset.card_powersetCard]
      _ < ∑ Ij ∈ I.powersetCard k,
            ∑ v ∈ Finset.univ \ (I ∪ sTupleCommonUnion G s Ij ∪ Sj),
              ((I ∩ G.neighborFinset v).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun Ij hIj ↦ hnone Ij hIj
  linarith

private lemma hittingNum_lt_of_two_mul_indepNum_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (hs : 1 ≤ s) (ht : s ≤ t) {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    (hc_ind : c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ))
    (hm_le : 2 * (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ))
    (hL_big1 : 2 ≤ Real.log (Fintype.card V : ℝ))
    (hL_big2 : 2 * (s : ℝ) + 1 ≤ Real.log (Fintype.card V : ℝ))
    (hL_big3 : (8 * (t : ℝ)) / (c * δ') ≤ Real.log (Fintype.card V : ℝ))
    (hL_big4 : let M : ℕ := Nat.ceil (2 / δ') + 1
      let R : ℕ := 2 * s * (10 * s) ^ (2 * M) + 1
      (8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / (c * δ') ≤
        Real.log (Fintype.card V : ℝ))
    (hn_big1 : (Real.log (Fintype.card V : ℝ)) ^
      (((10 * s) ^ (2 * (Nat.ceil (2 / δ') + 1)) : ℕ) : ℝ) ≤ c * (Fintype.card V : ℝ))
    (hn_big2 : (t : ℝ) *
      (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * (Nat.ceil (2 / δ') + 1)) * s : ℕ) : ℝ) ≤
      c * (Fintype.card V : ℝ))
    (hn_big3 : (t : ℝ) *
      (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * (Nat.ceil (2 / δ') + 1)) * s : ℕ) : ℝ) ≤
      (δ' / 8) * (Fintype.card V : ℝ))
    (hn_big4 : (2 * (s : ℝ)) *
      (Real.log (Fintype.card V : ℝ)) ^ (((10 * s) ^ (2 * (Nat.ceil (2 / δ') + 1) + 1) : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ))
    (hn_pos : 0 < Fintype.card V) :
    (G.hittingNum : ℝ) < δ' * (Fintype.card V : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  let L : ℝ := Real.log (n : ℝ)
  let M : ℕ := Nat.ceil (2 / δ') + 1
  let A : ℕ := (10 * s) ^ (2 * M)
  have ht1 : 1 ≤ t := hs.trans ht
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hI_pos : 1 ≤ I.card := by
    exact_mod_cast show (0 : ℝ) < (I.card : ℝ) from
      hI_card ▸ lt_of_lt_of_le (mul_pos hc hn_r_pos) hc_ind
  obtain ⟨j, hj_mem, hj_card⟩ := exists_degree_bucket_card_lt G I hs hδ' hI_pos (by linarith)
  rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjM⟩
  let Sj : Finset V := degreeBucket G I s j
  let k : ℕ := Nat.floor (L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ))
  have hL_pow_ge : L ≤ L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) :=
    (Real.rpow_one L).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL1
      (by exact_mod_cast Nat.one_le_pow _ _ (by omega : 0 < 10 * s)))
  have hL_pow_le : L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤ L ^ (A : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hjM))
  have h2s_le_k : 2 * s ≤ k := by
    have hfl : (2 * (s : ℝ)) < (k : ℝ) + 1 := by
      have h1 := hL_big2.trans hL_pow_ge
      have h2 := Nat.lt_floor_add_one (L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ))
      dsimp [k]; linarith
    have : 2 * s < k + 1 := by exact_mod_cast hfl
    omega
  have hk_lb : (1 / 2 : ℝ) * L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) ≤ (k : ℝ) := by
    have h2_le := hL_big1.trans hL_pow_ge
    have hfl := Nat.lt_floor_add_one (L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ))
    dsimp [k]; linarith
  have hk_ub_j : (k : ℝ) ≤ L ^ (((10 * s) ^ (2 * j) : ℕ) : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hk_ub : (k : ℝ) ≤ L ^ (A : ℝ) := hk_ub_j.trans hL_pow_le
  have hk_le_m : k ≤ I.card := by
    exact_mod_cast hk_ub.trans (hn_big1.trans (hI_card ▸ hc_ind))
  have h_two_s : (2 * (s : ℝ)) ≤ (n : ℝ) * L ^ (-(((10 * s) ^ (2 * j - 1) : ℕ) : ℝ)) := by
    have hL_pos : 0 < L := by linarith
    have hrpow : L ^ (((10 * s) ^ (2 * j - 1) : ℕ) : ℝ) ≤
        L ^ (((10 * s) ^ (2 * M + 1) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1
        (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 2 * j - 1 ≤ 2 * M + 1))
    have hmul := (mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ 2 * (s : ℝ))).trans hn_big4
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    exact hmul
  obtain ⟨Ij, hIj_mem, he_bound⟩ := exists_powersetCard_sdiff_commonUnion_sum_le G I hs ht1 hj1
    hc hδ' (hI_card ▸ hm_le) hk_le_m h2s_le_k hL1 hk_lb hk_ub hk_ub_j hL_big3 hL_big4 h_two_s
  rcases Finset.mem_powersetCard.mp hIj_mem with ⟨hIj_sub, hIj_card⟩
  let h₀ : ℕ := (t - 1) * Ij.card.choose s + 1
  have hk1 : 1 ≤ k := by omega
  have hh₀_le_pow : (h₀ : ℝ) ≤ (t : ℝ) * (k : ℝ) ^ s := by
    have hch : Ij.card.choose s ≤ k ^ s := hIj_card ▸ Nat.choose_le_pow k s
    have h1 : 1 ≤ k ^ s := Nat.one_le_pow s k hk1
    have hnat : h₀ ≤ t * k ^ s := by
      dsimp [h₀]
      calc (t - 1) * Ij.card.choose s + 1 ≤ (t - 1) * k ^ s + k ^ s := by gcongr
        _ = (t - 1 + 1) * k ^ s := by ring
        _ = t * k ^ s := by rw [Nat.sub_add_cancel ht1]
    exact_mod_cast hnat
  have hks_le_L : (k : ℝ) ^ s ≤ L ^ ((A * s : ℕ) : ℝ) :=
    calc (k : ℝ) ^ s ≤ (L ^ (A : ℝ)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_ub s
      _ = L ^ ((A : ℝ) * (s : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ = L ^ ((A * s : ℕ) : ℝ) := by congr 1; push_cast; rfl
  have hh₀_le_m : h₀ ≤ I.card := by
    exact_mod_cast hh₀_le_pow.trans ((mul_le_mul_of_nonneg_left hks_le_L
      (Nat.cast_nonneg t)).trans (hn_big2.trans (hI_card ▸ hc_ind)))
  have hh₀_le_n : (h₀ : ℝ) ≤ (δ' / 8) * (n : ℝ) :=
    hh₀_le_pow.trans ((mul_le_mul_of_nonneg_left hks_le_L (Nat.cast_nonneg t)).trans hn_big3)
  let K : Finset V := sTupleCommonUnion G s Ij
  let U : Finset V := Finset.univ \ (I ∪ K ∪ Sj)
  let w : V → ℕ := fun u ↦ (U ∩ G.neighborFinset u).card
  have hw_sum : (∑ u ∈ I, w u) = ∑ v ∈ U, (I ∩ G.neighborFinset v).card := by
    have h1 : ∀ u ∈ I, w u = ∑ v ∈ U, (if G.Adj u v then (1 : ℕ) else 0) := fun u _ ↦ by
      dsimp [w]
      rw [show U ∩ G.neighborFinset u = U.filter (fun v ↦ G.Adj u v) from by
        ext v; simp [G.mem_neighborFinset], Finset.card_filter]
    have h2 : ∀ v ∈ U, (I ∩ G.neighborFinset v).card =
        ∑ u ∈ I, (if G.Adj u v then (1 : ℕ) else 0) := fun v _ ↦ by
      rw [show I ∩ G.neighborFinset v = I.filter (fun u ↦ G.Adj u v) from by
        ext u; simp [G.mem_neighborFinset, G.adj_comm], Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv ↦ (h2 v hv).symm
  obtain ⟨H, hH_mem, hH_sum⟩ := exists_subset_card_sum_le_of_sum_eq w h₀ (Nat.le_add_left 1 _)
    hh₀_le_m
  rcases Finset.mem_powersetCard.mp hH_mem with ⟨hH_sub, hH_card⟩
  let NH : Finset V := U.filter (fun w ↦ ∃ u ∈ H, G.Adj u w)
  have hNH_le : NH.card ≤ ∑ u ∈ H, w u := by
    refine (Finset.card_le_card fun v hv ↦ ?_).trans Finset.card_biUnion_le
    rcases Finset.mem_filter.mp hv with ⟨hvU, u, huH, huv⟩
    exact Finset.mem_biUnion.mpr
      ⟨u, huH, Finset.mem_inter.mpr ⟨hvU, (G.mem_neighborFinset u v).mpr huv⟩⟩
  have hNH_r : (NH.card : ℝ) ≤ (δ' / 4) * (n : ℝ) := by
    have h1 : (I.card : ℝ) * (NH.card : ℝ) ≤ (h₀ : ℝ) *
        (∑ v ∈ U, ((I ∩ G.neighborFinset v).card : ℝ)) := by
      exact_mod_cast calc I.card * NH.card ≤ I.card * ∑ u ∈ H, w u := Nat.mul_le_mul_left _ hNH_le
        _ ≤ h₀ * ∑ u ∈ I, w u := hH_sum
        _ = h₀ * ∑ v ∈ U, (I ∩ G.neighborFinset v).card := by rw [hw_sum]
    have h2 : (h₀ : ℝ) * (∑ v ∈ U, ((I ∩ G.neighborFinset v).card : ℝ)) ≤
        ((t : ℝ) * (k : ℝ) ^ s) * ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) :=
      mul_le_mul hh₀_le_pow he_bound (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hcancel : ((t : ℝ) * (k : ℝ) ^ s) *
        ((c * δ' / (4 * (t : ℝ))) * (n : ℝ) ^ 2 / (k : ℝ) ^ s) =
        (c * (n : ℝ)) * ((δ' / 4) * (n : ℝ)) := by field_simp
    have hmul_le : (c * (n : ℝ)) * (NH.card : ℝ) ≤ (I.card : ℝ) * (NH.card : ℝ) :=
      mul_le_mul_of_nonneg_right (hI_card ▸ hc_ind) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (hmul_le.trans (h1.trans (h2.trans_eq hcancel)))
      (mul_pos hc hn_r_pos)
  have hhit : G.IsMaxIndepHittingSet (H ∪ NH ∪ Sj) :=
    isMaxIndepHittingSet_union_commonUnion_sdiff G hfree hI hIj_sub hH_sub hH_card
  have hcard_bound : (G.hittingNum : ℝ) ≤ ((H ∪ NH ∪ Sj).card : ℝ) := by
    exact_mod_cast hhit.hittingNum_le
  have hunion_bound : ((H ∪ NH ∪ Sj).card : ℝ) ≤ (H.card : ℝ) + (NH.card : ℝ) + (Sj.card : ℝ) := by
    exact_mod_cast (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hH_le_n : (H.card : ℝ) ≤ (δ' / 8) * (n : ℝ) := hH_card ▸ hh₀_le_n
  linarith

/-- **Sublinear hitting theorem for induced-$K_{s,t}$-free graphs (uniform bound)**: for positive
integers `1 ≤ s ≤ t` and constants `c, δ > 0`, every sufficiently large finite
induced-$K_{s,t}$-free graph `G` with `c * |V(G)| ≤ G.indepNum` satisfies
`G.hittingNum < δ * |V(G)|`. -/
theorem hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph
    {s t : ℕ} (hs : 1 ≤ s) (ht : s ≤ t) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)) →
      c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
      (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  let M : ℕ := Nat.ceil (2 / δ') + 1
  let A : ℕ := (10 * s) ^ (2 * M)
  let E : ℕ := (10 * s) ^ (2 * M + 1)
  let R : ℕ := 2 * s * A + 1
  let C₀ : ℝ := max (max 2 (2 * (s : ℝ) + 1))
    (max ((8 * (t : ℝ)) / (c * δ'))
      ((8 * (t : ℝ) * (s : ℝ) * (Nat.factorial R : ℝ) * 4 ^ R) / (c * δ')))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ')
  obtain ⟨N₂, hN₂⟩ := exists_nat_le_log C₀
  obtain ⟨N₃, hN₃⟩ := exists_nat_mul_log_rpow_le (c⁻¹) (inv_pos.mpr hc) (A : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (hs.trans ht)
  obtain ⟨N₄, hN₄⟩ := exists_nat_mul_log_rpow_le ((t : ℝ) / c)
    (div_pos ht_pos hc) ((A * s : ℕ) : ℝ)
  obtain ⟨N₅, hN₅⟩ := exists_nat_mul_log_rpow_le ((8 * (t : ℝ)) / δ')
    (div_pos (by positivity) hδ') ((A * s : ℕ) : ℝ)
  obtain ⟨N₆, hN₆⟩ := exists_nat_mul_log_rpow_le (2 * (s : ℝ)) (by positivity) (E : ℝ)
  refine ⟨max (max (max N₁ 1) N₂) (max (max N₃ N₄) (max N₅ N₆)), fun {V} _ G hN hfree hc_ind ↦ ?_⟩
  simp only [max_le_iff] at hN
  rcases hN with ⟨⟨⟨hN₁', hpos⟩, hN₂'⟩, ⟨⟨hN₃', hN₄'⟩, ⟨hN₅', hN₆'⟩⟩⟩
  have hlt_δ' : (G.hittingNum : ℝ) < δ' * (Fintype.card V : ℝ) := by
    by_cases hlt : Fintype.card V < 2 * G.indepNum
    · rw [G.hittingNum_eq_one_of_card_lt_two_mul_indepNum hlt, Nat.cast_one]
      have h1 : 1 / δ' < (Fintype.card V : ℝ) := hN₁.trans_le (by exact_mod_cast hN₁')
      have hmul := mul_lt_mul_of_pos_left h1 hδ'
      rwa [mul_one_div_cancel hδ'.ne'] at hmul
    · push Not at hlt
      have hm_le : 2 * (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlt
      have hC₀ := hN₂ (Fintype.card V) hN₂'
      simp only [C₀, max_le_iff] at hC₀
      rcases hC₀ with ⟨⟨hL_big1, hL_big2⟩, ⟨hL_big3, hL_big4⟩⟩
      have hn_big1 : (Real.log (Fintype.card V : ℝ)) ^ (A : ℝ) ≤ c * (Fintype.card V : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (hN₃ (Fintype.card V) hN₃') hc.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
      have hn_big2 : (t : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ ((A * s : ℕ) : ℝ) ≤
          c * (Fintype.card V : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (hN₄ (Fintype.card V) hN₄') hc.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h
      have hn_big3 : (t : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ ((A * s : ℕ) : ℝ) ≤
          (δ' / 8) * (Fintype.card V : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (hN₅ (Fintype.card V) hN₅')
          (div_nonneg hδ'.le (by norm_num : (0 : ℝ) ≤ 8))
        have hcancel : (δ' / 8) * (8 * (t : ℝ) / δ') = (t : ℝ) := by field_simp
        rwa [← mul_assoc, hcancel] at h
      exact hittingNum_lt_of_two_mul_indepNum_le G hs ht hc hδ' hfree hc_ind hm_le hL_big1
        hL_big2 hL_big3 hL_big4 hn_big1 hn_big2 hn_big3 (hN₆ (Fintype.card V) hN₆') hpos
  exact hlt_δ'.trans_le (mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg _))

/-- **Sublinear hitting property for induced-$K_{s,t}$-free graphs**: for positive integers
`1 ≤ s ≤ t`, the class of induced-$K_{s,t}$-free finite simple graphs satisfies
`SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph
    {s t : ℕ} (hs : 1 ≤ s) (ht : s ≤ t) :
    HasSublinearHittingProperty
      (fun G ↦ G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t))) :=
  fun _ _ hc hδ ↦ hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph hs ht hc hδ

/-- **Asymptotic Landau form of the sublinear hitting theorem for induced-$K_{s,t}$-free graphs**:
for any sequence of finite graphs `G n` on vertex types `V n` with `|V n| → ∞` that are
induced-$K_{s,t}$-free (`1 ≤ s ≤ t`) and satisfy `|V n| = O(α(G n))`, their hitting numbers
satisfy `h(G n) = o(|V n|)`. -/
theorem isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph
    {s t : ℕ} (hs : 1 ≤ s) (ht : s ≤ t)
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hfree : ∀ n, (G n).IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    (hO : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop]
      (fun n ↦ (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c, hc, hc_ev⟩ := Asymptotics.isBigO_iff''.mp hO
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hc_ev
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  obtain ⟨N₂, hN₂⟩ := hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph hs ht hc hδ
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop N₂)
  refine Filter.eventually_atTop.mpr ⟨max N₁ N₃, fun n hn ↦ ?_⟩
  have hind : c * (Fintype.card (V n) : ℝ) ≤ ((G n).indepNum : ℝ) := by
    have h1 := hN₁ n ((le_max_left N₁ N₃).trans hn)
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using h1
  have hlt := hN₂ (G n) (hN₃ n ((le_max_right N₁ N₃).trans hn)) (hfree n) hind
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hlt.le

/-- **`Fin n` specialization of the asymptotic sublinear hitting theorem for
induced-$K_{s,t}$-free graphs**: every sequence `G : ∀ n, SimpleGraph (Fin n)` of
induced-$K_{s,t}$-free graphs (`1 ≤ s ≤ t`) with `n = O(α(G n))` satisfies `h(G n) = o(n)`. -/
theorem isLittleO_hittingNum_fin_of_isInducedSubgraphFree_completeBipartiteGraph
    {s t : ℕ} (hs : 1 ≤ s) (ht : s ≤ t) (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hfree : ∀ n : ℕ, (G n).IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)))
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hO' : (fun n ↦ (Fintype.card (Fin n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ)) := by
    simpa only [Fintype.card_fin] using hO
  have htend' : Filter.Tendsto (fun n ↦ Fintype.card (Fin n)) Filter.atTop Filter.atTop := by
    simp only [Fintype.card_fin]
    exact Filter.tendsto_id
  simpa only [Fintype.card_fin] using
    isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph hs ht G htend' hfree hO'

end InducedBipartiteTheorem

/-! ### 4. Induced-$C_4$-Free Specialization and Non-Vacuity Witness -/

section CycleFourAndWitness

/-- Explicit graph isomorphism $C_4 \cong K_{2,2}$ sending $\{0, 2\}$ to the left part and
$\{1, 3\}$ to the right part. -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun := fun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  invFun := Sum.elim (fun | 0 => 0 | 1 => 2) (fun | 0 => 1 | 1 => 3)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;>
      simp only [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- Forward evaluation of `SimpleGraph.cycleGraphFourIsoCompleteBipartite` on `0, 1, 2, 3`. -/
@[simp]
theorem cycleGraphFourIsoCompleteBipartite_apply (i : Fin 4) :
    cycleGraphFourIsoCompleteBipartite i =
      match i with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1 := rfl

/-- Inverse evaluation of `SimpleGraph.cycleGraphFourIsoCompleteBipartite` on `Fin 2 ⊕ Fin 2`. -/
@[simp]
theorem cycleGraphFourIsoCompleteBipartite_symm_apply (x : Fin 2 ⊕ Fin 2) :
    cycleGraphFourIsoCompleteBipartite.symm x =
      Sum.elim (fun | 0 => 0 | 1 => 2) (fun | 0 => 1 | 1 => 3) x := rfl

/-- Induced-$C_4$-freeness is equivalent to induced-$K_{2,2}$-freeness. -/
theorem isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph {V : Type*}
    (G : SimpleGraph V) :
    G.IsInducedSubgraphFree (cycleGraph 4) ↔
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  Iso.isInducedSubgraphFree_iff_right G cycleGraphFourIsoCompleteBipartite

/-- **Sublinear hitting property for induced-$C_4$-free graphs**: the class of finite simple graphs
without induced $4$-cycles satisfies `SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_isInducedSubgraphFree_cycleGraph_four :
    HasSublinearHittingProperty (fun G ↦ G.IsInducedSubgraphFree (cycleGraph 4)) :=
  (hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)).mono fun G hG ↦
    (isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph G).mp hG

/-- **Uniform sublinear hitting bound for induced-$C_4$-free graphs**: for all `c, δ > 0`, every
sufficiently large finite induced-$C_4$-free graph `G` with `c * |V(G)| ≤ G.indepNum` satisfies
`G.hittingNum < δ * |V(G)|`. -/
theorem hittingNum_lt_of_isInducedSubgraphFree_cycleGraph_four
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      G.IsInducedSubgraphFree (cycleGraph 4) →
      c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
      (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  obtain ⟨N, hN⟩ := hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) hc hδ
  exact ⟨N, fun G hcard hfree hind ↦ hN G hcard
    ((isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph G).mp hfree) hind⟩

/-- **Asymptotic Landau form for induced-$C_4$-free graphs**: every sequence of finite
induced-$C_4$-free graphs `G n` on `V n` with `|V n| → ∞` and `|V n| = O(α(G n))` satisfies
`h(G n) = o(|V n|)`. -/
theorem isLittleO_hittingNum_of_isInducedSubgraphFree_cycleGraph_four
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hfree : ∀ n, (G n).IsInducedSubgraphFree (cycleGraph 4))
    (hO : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop]
      (fun n ↦ (Fintype.card (V n) : ℝ)) :=
  isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) G htend
    (fun n ↦ (isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph (G n)).mp (hfree n))
    hO

/-- **`Fin n` specialization for induced-$C_4$-free graphs**: every sequence
`G : ∀ n, SimpleGraph (Fin n)` of induced-$C_4$-free graphs with `n = O(α(G n))` satisfies
`h(G n) = o(n)`. -/
theorem isLittleO_hittingNum_fin_of_isInducedSubgraphFree_cycleGraph_four
    (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hfree : ∀ n : ℕ, (G n).IsInducedSubgraphFree (cycleGraph 4))
    (hO : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((G n).indepNum : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isLittleO_hittingNum_fin_of_isInducedSubgraphFree_completeBipartiteGraph
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) G
    (fun n ↦ (isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph (G n)).mp (hfree n))
    hO

/-- Disjoint union of `m` triangles on `Fin m × Fin 3`: vertices in the same fiber `{i} × Fin 3`
form a clique, and distinct fibers have no edges between them. -/
def triangleDisjointUnion (m : ℕ) : SimpleGraph (Fin m × Fin 3) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2

/-- Adjacency characterization for `SimpleGraph.triangleDisjointUnion`. -/
@[simp, grind =]
theorem triangleDisjointUnion_adj (m : ℕ) (p q : Fin m × Fin 3) :
    (triangleDisjointUnion m).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- The disjoint union of `m` triangles has independence number `m`. -/
theorem triangleDisjointUnion_indepNum (m : ℕ) : (triangleDisjointUnion m).indepNum = m := by
  classical
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (triangleDisjointUnion m).exists_isNIndepSet_indepNum
    have hinj : Set.InjOn Prod.fst (I : Set (Fin m × Fin 3)) := by
      intro p hp q hq hpq
      by_contra hne
      have hpq2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext hpq h2)
      exact hI.isIndepSet hp hq hne ((triangleDisjointUnion_adj m p q).mpr ⟨hpq, hpq2⟩)
    calc (triangleDisjointUnion m).indepNum
        = I.card := hI.card_eq.symm
      _ = (I.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Finset.card_fin m
  · let I₀ : Finset (Fin m × Fin 3) := Finset.univ.image fun i : Fin m ↦ (i, (0 : Fin 3))
    have hI₀_ind : (triangleDisjointUnion m).IsIndepSet (I₀ : Set (Fin m × Fin 3)) := by
      intro p hp q hq hpq hadj
      simp only [I₀, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
      rcases hp with ⟨i, rfl⟩
      rcases hq with ⟨j, rfl⟩
      rw [triangleDisjointUnion_adj] at hadj
      exact hadj.2 rfl
    have hI₀_card : I₀.card = m := by
      have hinj : Function.Injective (fun i : Fin m ↦ (i, (0 : Fin 3))) :=
        fun i j hij ↦ congrArg Prod.fst hij
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (le_of_eq hI₀_card.symm).trans hI₀_ind.card_le_indepNum

/-- For all `2 ≤ s` and `1 ≤ t`, the disjoint union of `m` triangles is induced-$K_{s,t}$-free. -/
theorem triangleDisjointUnion_isInducedSubgraphFree_completeBipartiteGraph
    {m s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    (triangleDisjointUnion m).IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let a₀ : Fin s ⊕ Fin t := Sum.inl ⟨0, by omega⟩
  let a₁ : Fin s ⊕ Fin t := Sum.inl ⟨1, by omega⟩
  let b₀ : Fin s ⊕ Fin t := Sum.inr ⟨0, by omega⟩
  have ha₀b₀ : (triangleDisjointUnion m).Adj (f a₀) (f b₀) :=
    f.map_rel_iff'.mpr (by simp [a₀, b₀])
  have ha₁b₀ : (triangleDisjointUnion m).Adj (f a₁) (f b₀) :=
    f.map_rel_iff'.mpr (by simp [a₁, b₀])
  have ha₀₁_ne : f a₀ ≠ f a₁ := f.injective.ne (by simp [a₀, a₁, Fin.ext_iff])
  have hf_fst : (f a₀).1 = (f a₁).1 :=
    ((triangleDisjointUnion_adj m _ _).mp ha₀b₀).1.trans
      ((triangleDisjointUnion_adj m _ _).mp ha₁b₀).1.symm
  have hf_snd : (f a₀).2 ≠ (f a₁).2 := fun h2 ↦ ha₀₁_ne (Prod.ext hf_fst h2)
  have hadj : (triangleDisjointUnion m).Adj (f a₀) (f a₁) :=
    (triangleDisjointUnion_adj m _ _).mpr ⟨hf_fst, hf_snd⟩
  have hbad : (completeBipartiteGraph (Fin s) (Fin t)).Adj a₀ a₁ := f.map_rel_iff'.mp hadj
  simp [a₀, a₁, completeBipartiteGraph_adj] at hbad

/-- Every disjoint union of `m` triangles is induced-$C_4$-free. -/
theorem triangleDisjointUnion_isInducedSubgraphFree_cycleGraph_four (m : ℕ) :
    (triangleDisjointUnion m).IsInducedSubgraphFree (cycleGraph 4) :=
  (isInducedSubgraphFree_cycleGraph_four_iff_completeBipartiteGraph _).mpr
    (triangleDisjointUnion_isInducedSubgraphFree_completeBipartiteGraph
      (by decide : 2 ≤ 2) (by decide : 1 ≤ 2))

/-- **Non-vacuity witness in the nontrivial $\alpha(G) \le n / 2$ regime**: for every `m ≥ 2`, the
`3 * m`-vertex disjoint union of `m` triangles `G = triangleDisjointUnion m` is neither edgeless nor
complete, is induced-$K_{s,t}$-free for all `2 ≤ s`, `1 ≤ t` (and hence induced-$C_4$-free), and has
independence number `G.indepNum = m = |V| / 3`, satisfying both `(1 / 3) * |V| ≤ G.indepNum` and
`2 * G.indepNum ≤ |V|`. -/
theorem triangleDisjointUnion_witness {m : ℕ} (hm : 2 ≤ m) :
    let G := triangleDisjointUnion m
    G ≠ ⊥ ∧ G ≠ ⊤ ∧
    G.IsInducedSubgraphFree (cycleGraph 4) ∧
    (∀ s t : ℕ, 2 ≤ s → 1 ≤ t →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin t))) ∧
    G.indepNum = m ∧
    (1 / 3 : ℝ) * (Fintype.card (Fin m × Fin 3) : ℝ) ≤ (G.indepNum : ℝ) ∧
    2 * G.indepNum ≤ Fintype.card (Fin m × Fin 3) := by
  intro G
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1) := by
      rw [triangleDisjointUnion_adj]; exact ⟨rfl, by simp⟩
    rw [h] at hadj
    exact hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin m × Fin 3)).Adj (⟨0, by omega⟩, 0) (⟨1, by omega⟩, 0) := by
      simp
    rw [← h, triangleDisjointUnion_adj] at hadj
    exact hadj.2 rfl
  have hind : G.indepNum = m := triangleDisjointUnion_indepNum m
  have hcard : Fintype.card (Fin m × Fin 3) = 3 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  refine ⟨hne_bot, hne_top, triangleDisjointUnion_isInducedSubgraphFree_cycleGraph_four m,
    fun s t hs ht ↦ triangleDisjointUnion_isInducedSubgraphFree_completeBipartiteGraph hs ht,
    hind, ?_, ?_⟩
  · rw [hind, hcard]; push_cast; linarith
  · rw [hind, hcard]; omega

end CycleFourAndWitness

end Papers.arxiv_2405_18264
