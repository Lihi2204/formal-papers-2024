module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.OptimalPareto
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graph-Theoretic BD-RIS Architectures, Trees, and Pareto Frontier (`arXiv:2412.16097v2`)

Formalizes the graph-theoretic BD-RIS model of Section IV of Nerini and Clerckx, *Dual-Polarized
Beyond Diagonal RIS*: connected-component partitions `connectedComponentPartition` of
`SimpleGraph (Fin N)`, circuit complexity `graphCircuitComplexity H = N + H.edgeFinset.card`,
Proposition 2 for graphs (`IsOptimalParetoGraph`,
`graphReceivedPower_eq_paretoReceivedPower_iff`,
`graphReceivedPower_eq_paretoReceivedPower_iff_le`), acyclic/bipartite structural consequences
(`isAcyclic_of_isOptimalParetoGraph`, `oppositePolarized_of_isOptimalParetoGraph_adj`), canonical
graph `canonicalParetoGraph`, boundary cases, Observations 1–2, tree vs. complete-graph complexity
comparisons, failure of uniqueness at $\chi = 1$ (`pareto_uniqueness_fails_at_chi_one`), and
Fig. 3 / $N = 6$ witnesses, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_16097

open scoped ComplexConjugate Matrix

private theorem two_mul_div_two {N : ℕ} (hN : Even N) : 2 * (N / 2) = N := by
  rcases hN with ⟨k, rfl⟩; omega

private noncomputable abbrev ch := polarizedChannel

/-! ## Section 4: Graph-Theoretic BD-RIS Architectures (`SimpleGraph (Fin N)`) -/

section Graphs
open SimpleGraph

/-- Circuit complexity $C = N + |E|$ of a graph-theoretic BD-RIS architecture `H`. -/
def graphCircuitComplexity {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] : ℕ :=
  N + H.edgeFinset.card

/-- Unfolding lemma for `graphCircuitComplexity`. -/
theorem graphCircuitComplexity_def {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    graphCircuitComplexity H = N + H.edgeFinset.card := by
  unfold graphCircuitComplexity; rfl

private noncomputable def compFinset {N : ℕ} (H : SimpleGraph (Fin N))
    (C : H.ConnectedComponent) : Finset (Fin N) :=
  @Finset.filter (Fin N) (· ∈ C.supp) (Classical.decPred _) Finset.univ

/-- The `Finpartition` of `Fin N` into the connected components of `H : SimpleGraph (Fin N)`. -/
noncomputable def connectedComponentPartition {N : ℕ} (H : SimpleGraph (Fin N)) :
    Finpartition (Finset.univ : Finset (Fin N)) where
  parts := Finset.univ.image (compFinset H)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun S₁ hS₁ S₂ hS₂ hne ↦ by
    classical
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨C₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]; intro v hv₁ hv₂; apply hne; congr 1
    exact ((ConnectedComponent.mem_supp_iff _ _).mp (Finset.mem_filter.mp hv₁).2).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp (Finset.mem_filter.mp hv₂).2)
  sup_parts := Finset.ext fun v ↦ by
    classical
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨compFinset H (H.connectedComponentMk v), ⟨_, rfl⟩,
      Finset.mem_filter.mpr ⟨by simp, rfl⟩⟩
  bot_notMem := by
    classical
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro C hC
    rcases C.nonempty_supp with ⟨v, hv⟩
    exact Finset.notMem_empty v (Finset.bot_eq_empty ▸ (hC ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hv⟩ : v ∈ (⊥ : Finset (Fin N))))

/-- `(connectedComponentPartition H).parts.card = Fintype.card H.ConnectedComponent`. -/
theorem card_parts_connectedComponentPartition {N : ℕ} (H : SimpleGraph (Fin N)) :
    (connectedComponentPartition H).parts.card = Fintype.card H.ConnectedComponent := by
  classical
  change (Finset.univ.image (compFinset H)).card = _
  rw [Finset.card_image_of_injective _ fun C₁ C₂ heq ↦ by
    rcases C₁.nonempty_supp with ⟨v, hv⟩
    have hv2 : v ∈ compFinset H C₂ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [compFinset, Finset.mem_filter, ConnectedComponent.mem_supp_iff] at hv2
    rw [ConnectedComponent.mem_supp_iff] at hv; exact hv.symm.trans hv2.2, Finset.card_univ]

/-- For any finite simple graph `H`, $|V| \le |\pi_0(H)| + |E(H)|$. -/
theorem card_le_card_connectedComponent_add_card_edgeFinset (V : Type*) [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card V ≤ Fintype.card H.ConnectedComponent + H.edgeFinset.card := by
  classical
  have heq : V ≃ Σ C : H.ConnectedComponent, C.supp :=
    ⟨fun v ↦ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
      fun ⟨C, v, hv⟩ ↦ by cases (ConnectedComponent.mem_supp_iff C v).mp hv; rfl⟩
  let edgeImg (C : H.ConnectedComponent) : Finset (Sym2 V) :=
    (H.induce C.supp).edgeFinset.image (Sym2.map Subtype.val)
  have hdisj : (↑(Finset.univ : Finset H.ConnectedComponent) : Set _).PairwiseDisjoint edgeImg :=
    fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂, _, heq⟩
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        have hu₁ : (u₁ : V) ∈ Sym2.map Subtype.val s(u₁, v₁) := by simp
        rw [← heq] at hu₁; rcases Sym2.mem_map.mp hu₁ with ⟨w, _, hw⟩
        exact hne (((ConnectedComponent.mem_supp_iff C₁ u₁.1).mp u₁.2).symm.trans
          (hw ▸ (ConnectedComponent.mem_supp_iff C₂ w.1).mp w.2))
  have hsum : ∑ C : H.ConnectedComponent, (H.induce C.supp).edgeFinset.card ≤
      H.edgeFinset.card := by
    rw [Finset.sum_congr rfl fun C _ ↦ (Finset.card_image_of_injective _
      (Sym2.map.injective Subtype.coe_injective)).symm, ← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun C _ e he ↦ by
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; rw [mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact (mem_edgeSet (G := H)).mpr ((mem_edgeSet (G := H.induce C.supp)).mp he'))
  have hS : ∑ C : H.ConnectedComponent, Fintype.card C.supp ≤
      ∑ C : H.ConnectedComponent, ((H.induce C.supp).edgeFinset.card + 1) :=
    Finset.sum_le_sum fun C _ ↦ by
      have hle :=
        (ConnectedComponent.maximal_connected_induce_supp C).prop.card_vert_le_card_edgeSet_add_one
      simp_rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at hle; exact hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hS
  rw [Fintype.card_congr heq, Fintype.card_sigma]; omega

/-- `C ≤ N + n` implies `N - n ≤ (connectedComponentPartition H).parts.card`. -/
theorem sub_le_card_parts_connectedComponentPartition {N n : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hC : graphCircuitComplexity H ≤ N + n) :
    N - n ≤ (connectedComponentPartition H).parts.card := by
  rw [graphCircuitComplexity_def] at hC
  have hle := card_le_card_connectedComponent_add_card_edgeFinset (Fin N) H
  rw [Fintype.card_fin, ← card_parts_connectedComponentPartition H] at hle; omega

/-- Received power of `H`, equal to `groupReceivedPower (connectedComponentPartition H) hR hT`. -/
noncomputable def graphReceivedPower {N : ℕ} (H : SimpleGraph (Fin N))
    (hR hT : Fin N → ℂ) : ℝ :=
  groupReceivedPower (connectedComponentPartition H) hR hT

/-- Unfolding lemma for `graphReceivedPower`. -/
theorem graphReceivedPower_def {N : ℕ} (H : SimpleGraph (Fin N)) (hR hT : Fin N → ℂ) :
    graphReceivedPower H hR hT = groupReceivedPower (connectedComponentPartition H) hR hT := by
  unfold graphReceivedPower; rfl

/-- **Proposition 2 (`\label{pro:2}`, graph)**: if `C ≤ N + n`, power ≤ Pareto bound. -/
theorem graphReceivedPower_le_paretoReceivedPower {N n : ℕ} (hn : n ≤ N / 2)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hC : graphCircuitComplexity H ≤ N + n)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower H (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) ≤
      paretoReceivedPower N n χ :=
  (graphReceivedPower_def H _ _).trans_le (groupReceivedPower_le_paretoReceivedPower hn
    (connectedComponentPartition H) (sub_le_card_parts_connectedComponentPartition H hC)
      hpol hχ hhR hhT)

/-- `H` is an optimal Pareto graph of order `n` (`C = N + n` and optimal component partition). -/
def IsOptimalParetoGraph {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (n : ℕ) : Prop :=
  graphCircuitComplexity H = N + n ∧ IsOptimalParetoPartition (connectedComponentPartition H) n

/-- Unfolding lemma for `IsOptimalParetoGraph`. -/
theorem isOptimalParetoGraph_def {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (n : ℕ) :
    IsOptimalParetoGraph H n = (graphCircuitComplexity H = N + n ∧
      IsOptimalParetoPartition (connectedComponentPartition H) n) := by
  unfold IsOptimalParetoGraph; rfl

/-- **Proposition 2 (`\label{pro:2}`, graph characterization)** for `C = N + n` and `0 ≤ χ < 1`. -/
theorem graphReceivedPower_eq_paretoReceivedPower_iff {N n : ℕ} (hn : n ≤ N / 2)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hC : graphCircuitComplexity H = N + n)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ)
    (hχ₁ : χ < 1) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower H (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ ↔ IsOptimalParetoGraph H n := by
  rw [graphReceivedPower_def, isOptimalParetoGraph_def,
    groupReceivedPower_eq_paretoReceivedPower_iff hn (connectedComponentPartition H)
      (sub_le_card_parts_connectedComponentPartition H hC.le) hpol hχ₀ hχ₁ hhR hhT]
  exact ⟨fun h ↦ ⟨hC, h⟩, fun h ↦ h.2⟩

/-- **Proposition 2 (`\label{pro:2}`, inequality graph characterization)** for `C ≤ N + n` and
`0 ≤ χ < 1`. -/
theorem graphReceivedPower_eq_paretoReceivedPower_iff_le {N n : ℕ} (hn : n ≤ N / 2)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hC : graphCircuitComplexity H ≤ N + n)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ)
    (hχ₁ : χ < 1) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower H (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ ↔ IsOptimalParetoGraph H n := by
  rw [graphReceivedPower_def, isOptimalParetoGraph_def,
    groupReceivedPower_eq_paretoReceivedPower_iff hn (connectedComponentPartition H)
      (sub_le_card_parts_connectedComponentPartition H hC) hpol hχ₀ hχ₁ hhR hhT]
  refine ⟨fun hopt ↦ ⟨?_, hopt⟩, fun h ↦ h.2⟩
  have hcomp := (card_parts_connectedComponentPartition H).symm.trans
    (card_parts_eq_of_isOptimalParetoPartition hopt)
  have hle := card_le_card_connectedComponent_add_card_edgeFinset (Fin N) H
  rw [Fintype.card_fin, hcomp] at hle
  rw [graphCircuitComplexity_def] at hC ⊢; omega

private theorem two_mul_le_of_isOpt {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n) :
    2 * n ≤ N := by
  rw [isOptimalParetoPartition_def] at hP
  set S₂ : Finset (Finset (Fin N)) := P.parts.filter (IsOppositePolarizedGroup N)
  have hsum : ∑ S ∈ S₂, S.card = 2 * n := by
    rw [Finset.sum_congr rfl fun S hS ↦ ((isOppositePolarizedGroup_def N S).mp
      (Finset.mem_filter.mp hS).2).1, Finset.sum_const, smul_eq_mul, hP.1, mul_comm]
  have hle : ∑ S ∈ S₂, S.card ≤ ∑ S ∈ P.parts, S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := Finset.card)
      (Finset.filter_subset _ P.parts) fun _ _ _ ↦ Nat.zero_le _
  have hN : ∑ S ∈ P.parts, S.card = N := by simpa using P.sum_card_parts
  omega

private theorem mem_opp_or_sing_of_isOpt {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n)
    {S : Finset (Fin N)} (hS : S ∈ P.parts) :
    IsOppositePolarizedGroup N S ∨ S.card = 1 := by
  have h2n := two_mul_le_of_isOpt hP
  have hcard := card_parts_eq_of_isOptimalParetoPartition hP
  rw [isOptimalParetoPartition_def] at hP
  have hdisj : Disjoint (P.parts.filter (IsOppositePolarizedGroup N))
      (P.parts.filter (fun T ↦ T.card = 1)) := by
    rw [Finset.disjoint_left]; intro T h2 h1
    have := ((isOppositePolarizedGroup_def N T).mp (Finset.mem_filter.mp h2).2).1
    have := (Finset.mem_filter.mp h1).2; omega
  have heq : P.parts.filter (IsOppositePolarizedGroup N) ∪
      P.parts.filter (fun T ↦ T.card = 1) = P.parts := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    rw [Finset.card_union_of_disjoint hdisj, hP.1, hP.2, hcard]; omega
  rcases Finset.mem_union.mp (heq ▸ hS) with h1 | h2
  · exact Or.inl (Finset.mem_filter.mp h1).2
  · exact Or.inr (Finset.mem_filter.mp h2).2

/-- Every optimal Pareto graph `H` is acyclic (a forest). -/
theorem isAcyclic_of_isOptimalParetoGraph {N n : ℕ} {H : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] (hH : IsOptimalParetoGraph H n) : H.IsAcyclic := by
  classical
  intro v c hc
  rw [isOptimalParetoGraph_def] at hH
  have hmem : compFinset H (H.connectedComponentMk v) ∈
      (connectedComponentPartition H).parts :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hle2 : (compFinset H (H.connectedComponentMk v)).card ≤ 2 := by
    rcases mem_opp_or_sing_of_isOpt hH.2 hmem with h1 | h2
    · exact ((isOppositePolarizedGroup_def N _).mp h1).1.le
    · omega
  have hsub : c.support.tail.toFinset ⊆ compFinset H (H.connectedComponentMk v) := by
    intro w hw
    rw [List.mem_toFinset] at hw
    have hreach : H.Reachable v w :=
      (c.takeUntil w (List.mem_of_mem_tail hw)).reachable
    dsimp only [compFinset]
    rw [Finset.mem_filter, ConnectedComponent.mem_supp_iff]
    exact ⟨Finset.mem_univ w, (ConnectedComponent.sound hreach).symm⟩
  have hcard : 3 ≤ (compFinset H (H.connectedComponentMk v)).card := by
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]; omega
    calc 3 ≤ c.length := hc.three_le_length
      _ = c.support.tail.length := hlen.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
      _ ≤ (compFinset H (H.connectedComponentMk v)).card := Finset.card_le_card hsub
  omega

/-- Every edge of an optimal Pareto graph connects opposite-polarized RIS elements. -/
theorem oppositePolarized_of_isOptimalParetoGraph_adj {N n : ℕ} {H : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] (hH : IsOptimalParetoGraph H n) {u v : Fin N} (huv : H.Adj u v) :
    risElementPolarization N u = (risElementPolarization N v).opposite := by
  classical
  rw [isOptimalParetoGraph_def] at hH
  set S := compFinset H (H.connectedComponentMk u)
  have hSmem : S ∈ (connectedComponentPartition H).parts :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have huS : u ∈ S := by
    dsimp only [S, compFinset]
    rw [Finset.mem_filter, ConnectedComponent.mem_supp_iff]
    exact ⟨Finset.mem_univ u, rfl⟩
  have hvS : v ∈ S := by
    dsimp only [S, compFinset]
    rw [Finset.mem_filter, ConnectedComponent.mem_supp_iff]
    exact ⟨Finset.mem_univ v, (ConnectedComponent.sound huv.reachable).symm⟩
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hge2 : 2 ≤ S.card := by
    calc 2 = ({u, v} : Finset (Fin N)).card := (Finset.card_pair huv_ne).symm
      _ ≤ S.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨huS,
          Finset.singleton_subset_iff.mpr hvS⟩)
  have hOpp : IsOppositePolarizedGroup N S := by
    rcases mem_opp_or_sing_of_isOpt hH.2 hSmem with h1 | h2
    · exact h1
    · omega
  rcases (isOppositePolarizedGroup_def N S).mp hOpp with ⟨hcard, i, hi, j, hj, hiV, hjH⟩
  have hSeq : S = {u, v} := by
    symm; refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩) ?_
    rw [Finset.card_pair huv_ne, hcard]
  rw [hSeq] at hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi' <;>
    rcases Finset.mem_insert.mp hj with rfl | hj'
  · rw [hiV] at hjH; cases hjH
  · rw [Finset.mem_singleton] at hj'; subst hj'; rw [hiV, hjH]; simp
  · rw [Finset.mem_singleton] at hi'; subst hi'; rw [hiV, hjH]; simp
  · rw [Finset.mem_singleton] at hi' hj'; subst hi'; subst hj'; rw [hiV] at hjH; cases hjH

/-- Canonical Pareto-optimal graph architecture on `Fin N` (even `N`, `n ≤ N / 2`). -/
def canonicalParetoGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) : SimpleGraph (Fin N) where
  Adj i j := (i.1 < n ∧ j.1 = i.1 + N / 2) ∨ (j.1 < n ∧ i.1 = j.1 + N / 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    have := two_mul_div_two hN
    rcases h with ⟨hi, _⟩ | ⟨hj, _⟩ <;>
      [have := Nat.lt_of_lt_of_le hi hn; have := Nat.lt_of_lt_of_le hj hn] <;> omega⟩

/-- Adjacency characterization for `canonicalParetoGraph`. -/
theorem canonicalParetoGraph_adj_iff (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) (i j : Fin N) :
    (canonicalParetoGraph N n hN hn).Adj i j ↔
      (i.1 < n ∧ j.1 = i.1 + N / 2) ∨ (j.1 < n ∧ i.1 = j.1 + N / 2) := Iff.rfl

/-- Decidability of adjacency for `canonicalParetoGraph`. -/
instance instDecidableRelCanonicalParetoGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    DecidableRel (canonicalParetoGraph N n hN hn).Adj :=
  fun i j ↦ decidable_of_iff _ (canonicalParetoGraph_adj_iff N n hN hn i j).symm

private theorem card_edge_canonGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2)
    [DecidableRel (canonicalParetoGraph N n hN hn).Adj] :
    (canonicalParetoGraph N n hN hn).edgeFinset.card = n := by
  have := two_mul_div_two hN
  let f : Fin n → Sym2 (Fin N) := fun k ↦
    s(⟨k.1, by have := k.2; omega⟩, ⟨k.1 + N / 2, by have := k.2; omega⟩)
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
    have heq : (⟨k₁.1, by omega⟩ : Fin N) ∈ f k₂ := h ▸ by simp [f]
    simp only [f, Sym2.mem_iff, Fin.ext_iff] at heq
    have := Nat.lt_of_lt_of_le k₁.2 hn; have := Nat.lt_of_lt_of_le k₂.2 hn
    rcases heq with h1 | h1 <;> first | exact Fin.ext h1 | (exfalso; omega)
  have himg : (canonicalParetoGraph N n hN hn).edgeFinset = Finset.univ.image f := by
    ext e; rw [mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with | _ i j =>
      rw [mem_edgeSet]; simp only [Finset.mem_univ, true_and, f]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · rcases (canonicalParetoGraph_adj_iff N n hN hn i j).mp h with ⟨hi, hj⟩ | ⟨hj, hi⟩
        · exact ⟨⟨i.1, hi⟩, by rw [show j = ⟨i.1 + N / 2, by omega⟩ from Fin.ext hj]⟩
        · exact ⟨⟨j.1, hj⟩, by
            rw [show i = ⟨j.1 + N / 2, by omega⟩ from Fin.ext hi, Sym2.eq_swap]⟩
      · have hk' : s(⟨k.1, by have := k.2; omega⟩, ⟨k.1 + N / 2, by have := k.2; omega⟩) ∈
            (canonicalParetoGraph N n hN hn).edgeSet := Or.inl ⟨k.2, rfl⟩
        rwa [hk] at hk'
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem compFinset_canonGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) (v : Fin N) :
    compFinset (canonicalParetoGraph N n hN hn)
        ((canonicalParetoGraph N n hN hn).connectedComponentMk v) =
      canonicalParetoPart N n hN hn
        ⟨canonicalParetoIdx N n v, canonicalParetoIdx_lt N n hN hn v⟩ := by
  classical
  have := two_mul_div_two hN; let H := canonicalParetoGraph N n hN hn
  have hreach {x y : Fin N} : H.Reachable x y →
      canonicalParetoIdx N n x = canonicalParetoIdx N n y := by
    rintro ⟨w⟩; induction w with | nil => rfl | cons h _ ih =>
      rcases (canonicalParetoGraph_adj_iff N n hN hn _ _).mp h with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rw [canonicalParetoIdx_def] at ih ⊢ <;> split_ifs at * <;> omega
  have hidx {x y : Fin N} (hxy : canonicalParetoIdx N n x = canonicalParetoIdx N n y) :
      H.Reachable x y := by
    by_cases hxe : x = y
    · subst hxe; rfl
    · refine SimpleGraph.Adj.reachable ?_; rw [canonicalParetoGraph_adj_iff]
      rw [canonicalParetoIdx_def, canonicalParetoIdx_def] at hxy; have := x.2; have := y.2
      split_ifs at hxy <;> first | exact (hxe (Fin.ext (by omega))).elim | omega
  ext w; rw [compFinset, Finset.mem_filter, ConnectedComponent.mem_supp_iff,
    mem_canonicalParetoPart_iff]
  simp only [Finset.mem_univ, true_and, ConnectedComponent.eq]
  exact ⟨fun h ↦ (hreach h).symm, fun h ↦ hidx h.symm⟩

private theorem parts_canonGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    (connectedComponentPartition (canonicalParetoGraph N n hN hn)).parts =
      (canonicalParetoFinpartition N n hN hn).parts := by
  classical
  rw [parts_canonicalParetoFinpartition]
  ext S; change S ∈ Finset.univ.image (compFinset _) ↔
    S ∈ Finset.univ.image (canonicalParetoPart N n hN hn)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
  · rintro ⟨C, rfl⟩; rcases C.exists_rep with ⟨v, rfl⟩
    exact ⟨_, (compFinset_canonGraph N n hN hn v).symm⟩
  · rintro ⟨g, rfl⟩
    have hne : (canonicalParetoPart N n hN hn g).Nonempty := by
      rw [canonicalParetoPart_def]; split_ifs <;> simp
    rcases hne with ⟨v, hv⟩; exact ⟨_, by rw [compFinset_canonGraph,
      show ⟨canonicalParetoIdx N n v, canonicalParetoIdx_lt N n hN hn v⟩ = g
        from Fin.ext ((mem_canonicalParetoPart_iff N n hN hn g v).mp hv).symm]⟩

private theorem isOpt_canonGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    IsOptimalParetoPartition (connectedComponentPartition (canonicalParetoGraph N n hN hn)) n := by
  have h := isOptimalParetoPartition_canonicalParetoFinpartition N n hN hn
  rw [isOptimalParetoPartition_def] at h
  rwa [isOptimalParetoPartition_def, parts_canonGraph N n hN hn]

/-- `canonicalParetoGraph N n hN hn` is an optimal Pareto graph of order `n`. -/
theorem isOptimalParetoGraph_canonicalParetoGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2)
    [DecidableRel (canonicalParetoGraph N n hN hn).Adj] :
    IsOptimalParetoGraph (canonicalParetoGraph N n hN hn) n := by
  rw [isOptimalParetoGraph_def, graphCircuitComplexity_def, card_edge_canonGraph N n hN hn]
  exact ⟨rfl, isOpt_canonGraph N n hN hn⟩

/-- `canonicalParetoGraph N n hN hn` achieves `paretoReceivedPower N n χ`. -/
theorem graphReceivedPower_canonicalParetoGraph (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower (canonicalParetoGraph N n hN hn)
        (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ :=
  (graphReceivedPower_def _ _ _).trans
    (groupReceivedPower_eq_paretoReceivedPower_of_isOptimalParetoPartition
      (isOpt_canonGraph N n hN hn) hpol hχ hhR hhT)

end Graphs

/-! ## Section 5: Boundary Cases, Observations 1–2, Trees, Complete Graphs, and Witnesses -/

/-- At $n = 0$ ($C = N$, single-connected RIS), $P_R^{(0)} = \chi N^2$. -/
@[simp] theorem paretoReceivedPower_zero (N : ℕ) {χ : ℝ} (hχ : 0 ≤ χ) :
    paretoReceivedPower N 0 χ = χ * (N : ℝ) ^ 2 := by
  rw [paretoReceivedPower_def]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add, mul_pow, Real.sq_sqrt hχ]
  ring

/-- At $n = N / 2$ ($C = 3 N / 2$) for even $N$, $P_R^{(N/2)} = \frac{(1+\chi)^2}{4} N^2$. -/
theorem paretoReceivedPower_half {N : ℕ} (hN : Even N) (χ : ℝ) :
    paretoReceivedPower N (N / 2) χ = (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [paretoReceivedPower_def, cast_div_two_of_even hN]; ring

/-- Observation 1: for $0 \le \chi < 1$, `paretoReceivedPower N n χ` increases on `Iic (N/2)`. -/
theorem strictMonoOn_paretoReceivedPower {N : ℕ} {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1) :
    StrictMonoOn (fun n : ℕ ↦ paretoReceivedPower N n χ) (Set.Iic (N / 2)) := by
  intro a _ b _ hab; dsimp only; rw [paretoReceivedPower_def, paretoReceivedPower_def]
  have hsq : 0 < (1 - Real.sqrt χ) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hχ₀ hχ₁))
  have hrw (m : ℕ) : (m : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (m : ℝ)) * Real.sqrt χ =
      (m : ℝ) * (1 - Real.sqrt χ) ^ 2 + (N : ℝ) * Real.sqrt χ := by
    rw [sub_sq, Real.sq_sqrt hχ₀]; ring
  rw [hrw a, hrw b]; exact pow_lt_pow_left₀
    (by linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hsq]) (by positivity) two_ne_zero

/-- Any tree-connected BD-RIS on `N` elements has circuit complexity `2 * N - 1`. -/
theorem graphCircuitComplexity_of_isTree {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hH : H.IsTree) : graphCircuitComplexity H = 2 * N - 1 := by
  rw [graphCircuitComplexity_def]; have := hH.card_edgeFinset; rw [Fintype.card_fin] at this; omega

/-- The fully-connected BD-RIS `⊤` on `N` elements has circuit complexity `N * (N + 1) / 2`. -/
theorem graphCircuitComplexity_top (N : ℕ) :
    graphCircuitComplexity (⊤ : SimpleGraph (Fin N)) = N * (N + 1) / 2 := by
  rw [graphCircuitComplexity_def, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right,
    show N * (N + 1) = N * (N - 1) + 2 * N by cases N with | zero => rfl | succ k => simp; ring,
    Nat.add_mul_div_left _ _ (by decide)]; omega

/-- Tree-connected complexity strictly exceeds `3 * N / 2` and lies below `⊤` for `N ≥ 4`. -/
theorem three_mul_div_two_lt_tree_circuitComplexity {N : ℕ} (hN : 4 ≤ N)
    (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (hT : T.IsTree) :
    3 * N / 2 < graphCircuitComplexity T ∧
      graphCircuitComplexity T < graphCircuitComplexity (⊤ : SimpleGraph (Fin N)) := by
  rw [graphCircuitComplexity_of_isTree T hT, graphCircuitComplexity_top N]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show 2 * (k + 4) - 1 = 2 * k + 7 by omega]
  have hlt : 2 * (2 * k + 7) + 1 < (k + 4) * (k + 4 + 1) := by nlinarith
  exact ⟨by omega, by omega⟩

/-- Observation 2: for even `N`, `0 ≤ χ < 1`, `C < 3*N/2` gives `< fullyReceivedPower`. -/
theorem graphReceivedPower_lt_fullyReceivedPower_of_circuitComplexity_lt {N : ℕ} (hN : Even N)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hC : graphCircuitComplexity H < 3 * N / 2) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower H (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) <
      fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) := by
  have := two_mul_div_two hN; rw [graphCircuitComplexity_def] at hC
  have hn_lt : H.edgeFinset.card < N / 2 := by omega
  have hlt := strictMonoOn_paretoReceivedPower (N := N) hχ₀ hχ₁
    (Set.mem_Iic.mpr (le_of_lt hn_lt)) (Set.mem_Iic.mpr le_rfl) hn_lt
  dsimp only at hlt; rw [paretoReceivedPower_half hN χ,
    ← fullyReceivedPower_polarizedChannel_of_isLoSChannel hN polR polT hχ₀ hhR hhT] at hlt
  exact (graphReceivedPower_le_paretoReceivedPower (le_of_lt hn_lt) H
    (by rw [graphCircuitComplexity_def]) hpol hχ₀ hhR hhT).trans_lt hlt

/-- For even `N`, `C ≤ 3 * N / 2`, and `0 ≤ χ < 1`, achieving `fullyReceivedPower` is equivalent
to `IsOptimalParetoGraph H (N / 2)`. -/
theorem graphReceivedPower_eq_fullyReceivedPower_iff_of_circuitComplexity_le {N : ℕ} (hN : Even N)
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (hC : graphCircuitComplexity H ≤ 3 * N / 2)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ)
    (hχ₁ : χ < 1) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    graphReceivedPower H (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) ↔
      IsOptimalParetoGraph H (N / 2) := by
  have h2 := two_mul_div_two hN
  rw [fullyReceivedPower_polarizedChannel_of_isLoSChannel hN polR polT hχ₀ hhR hhT,
    ← paretoReceivedPower_half hN χ]
  exact graphReceivedPower_eq_paretoReceivedPower_iff_le le_rfl H (by omega) hpol hχ₀ hχ₁ hhR hhT

/-- At $\chi = 1$, uniqueness of optimal Pareto partitions fails: a 4-singleton partition achieves
$P_R^{(1)}$ with complexity `4 ≤ 5` without being an order-1 optimal Pareto partition. -/
theorem pareto_uniqueness_fails_at_chi_one :
    ∃ (P : Finpartition (Finset.univ : Finset (Fin 4))) (hR hT : Fin 4 → ℂ),
      IsLoSChannel hR ∧ IsLoSChannel hT ∧ groupCircuitComplexity P ≤ 4 + 1 ∧
        groupReceivedPower P (polarizedChannel 4 .horizontal 1 hR)
            (polarizedChannel 4 .vertical 1 hT) =
          paretoReceivedPower 4 1 1 ∧ ¬ IsOptimalParetoPartition P 1 := by
  have hEven : Even (4 : ℕ) := ⟨2, rfl⟩
  let P := canonicalParetoFinpartition 4 0 hEven (by decide)
  have hopt0 : IsOptimalParetoPartition P 0 :=
    isOptimalParetoPartition_canonicalParetoFinpartition 4 0 hEven (by decide)
  have hC : groupCircuitComplexity P ≤ 4 + 1 := by
    rw [groupCircuitComplexity_canonicalParetoFinpartition 4 0 hEven (by decide)]; decide
  have hnot : ¬ IsOptimalParetoPartition P 1 := by
    intro h1
    rw [isOptimalParetoPartition_def] at hopt0 h1
    have := hopt0.1; have := h1.1; omega
  have hpow : groupReceivedPower P (polarizedChannel 4 .horizontal 1 (losChannel 0))
      (polarizedChannel 4 .vertical 1 (losChannel 0)) = paretoReceivedPower 4 1 1 := by
    rw [groupReceivedPower_eq_paretoReceivedPower_of_isOptimalParetoPartition hopt0
      Polarization.opposite_vertical.symm (by norm_num) (isLoSChannel_losChannel 0)
      (isLoSChannel_losChannel 0), paretoReceivedPower_zero 4 (by norm_num),
      paretoReceivedPower_def]
    norm_num
  exact ⟨P, losChannel 0, losChannel 0, isLoSChannel_losChannel 0, isLoSChannel_losChannel 0,
    hC, hpow, hnot⟩

/-- Fig. 3 benchmark for $N = 64$, $n \le 32$, and $0 \le \chi < 1$. -/
theorem exists_optimalPareto_fig3_benchmark {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1) (n : ℕ)
    (hn : n ≤ 32) :
    ∃ (H : SimpleGraph (Fin 64)) (hDec : DecidableRel H.Adj),
      let _ := hDec
      IsOptimalParetoGraph H n ∧ graphCircuitComplexity H = 64 + n ∧
        graphReceivedPower H (polarizedChannel 64 .horizontal χ (losChannel 0))
            (polarizedChannel 64 .vertical χ (losChannel 0)) = paretoReceivedPower 64 n χ ∧
        (n < 32 → graphReceivedPower H (polarizedChannel 64 .horizontal χ (losChannel 0))
              (polarizedChannel 64 .vertical χ (losChannel 0)) <
            fullyReceivedPower (polarizedChannel 64 .horizontal χ (losChannel 0))
              (polarizedChannel 64 .vertical χ (losChannel 0))) := by
  have hEven : Even (64 : ℕ) := ⟨32, rfl⟩; let H := canonicalParetoGraph 64 n hEven hn
  have hopt := isOptimalParetoGraph_canonicalParetoGraph 64 n hEven hn
  exact ⟨H, inferInstance, hopt, hopt.1, graphReceivedPower_canonicalParetoGraph 64 n hEven hn
    Polarization.opposite_vertical.symm hχ₀ (isLoSChannel_losChannel 0) (isLoSChannel_losChannel 0),
    fun _ ↦ graphReceivedPower_lt_fullyReceivedPower_of_circuitComplexity_lt hEven H
      (by rw [hopt.1]; omega) Polarization.opposite_vertical.symm hχ₀ hχ₁
      (isLoSChannel_losChannel 0) (isLoSChannel_losChannel 0)⟩

/-- Unconditional non-degenerate witness for $N = 6$, $n = 2$, and $\chi = 1 / 4$. -/
theorem exists_nondegenerate_optimalPareto_witness :
    ∃ (H : SimpleGraph (Fin 6)) (hDec : DecidableRel H.Adj) (hR hT : Fin 6 → ℂ)
      (polR polT : Polarization) (Θ : Matrix (Fin 6) (Fin 6) ℂ),
      let _ := hDec
      IsOptimalParetoGraph H 2 ∧ graphCircuitComplexity H = 8 ∧
        IsLoSChannel hR ∧ IsLoSChannel hT ∧
        (∃ i j : Fin 6, hR i ≠ hR j) ∧ (∃ i j : Fin 6, hT i ≠ hT j) ∧
        polR = polT.opposite ∧ IsBlockUnitaryRIS (connectedComponentPartition H) Θ ∧
        ‖cascadedChannel (polarizedChannel 6 polR (1 / 4) hR) Θ
            (polarizedChannel 6 polT (1 / 4) hT)‖ ^ 2 = 49 / 4 ∧
        singleReceivedPower (polarizedChannel 6 polR (1 / 4) hR)
            (polarizedChannel 6 polT (1 / 4) hT) < 49 / 4 ∧
        (49 / 4 : ℝ) < fullyReceivedPower (polarizedChannel 6 polR (1 / 4) hR)
            (polarizedChannel 6 polT (1 / 4) hT) := by
  have hEven : Even (6 : ℕ) := ⟨3, rfl⟩; let H := canonicalParetoGraph 6 2 hEven (by decide)
  let hR : Fin 6 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else -1
  let hT : Fin 6 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else Complex.I
  have hopt := isOptimalParetoGraph_canonicalParetoGraph 6 2 hEven (by decide)
  have hhR : IsLoSChannel hR := by rw [isLoSChannel_def]; intro n; dsimp [hR]; split_ifs <;> simp
  have hhT : IsLoSChannel hT := by rw [isLoSChannel_def]; intro n; dsimp [hT]; split_ifs <;> simp
  have hpol := Polarization.opposite_vertical.symm; have hχ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rcases exists_isBlockUnitaryRIS_norm_sq_cascadedChannel_eq (connectedComponentPartition H)
      (ch 6 .horizontal (1 / 4) hR) (ch 6 .vertical (1 / 4) hT) with ⟨Θ, hΘ, hpow⟩
  exact ⟨H, inferInstance, hR, hT, .horizontal, .vertical, Θ, hopt, hopt.1, hhR, hhT,
    ⟨0, 1, by simp [hR]; norm_num⟩, ⟨0, 1, by simp [hT, Complex.ext_iff]⟩, hpol, hΘ,
    hpow.trans (by rw [← graphReceivedPower_def, graphReceivedPower_canonicalParetoGraph 6 2 hEven
      (by decide) hpol hχ hhR hhT, paretoReceivedPower_def, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]; norm_num),
    by rw [singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel hpol hχ hhR hhT]; norm_num,
    by rw [fullyReceivedPower_polarizedChannel_of_isLoSChannel hEven .horizontal .vertical
      hχ hhR hhT]; norm_num⟩

end Papers.arxiv_2412_16097
