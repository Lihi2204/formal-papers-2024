module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.EdgeDomination
public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2407_02731.RegularMatching

/-!
# Table 1 Companion Domination and Edge-Domination Bounds

This module formalizes the self-contained graph-theoretic inequalities from Table 1 of Randy
Davila, *Artificial intelligence and machine learning generated conjectures with TxGraffiti*
(`arXiv:2407.02731v1`) alongside Theorem 5:
- Row 3: $\alpha(G) \le \frac{3}{2} \gamma_t(G)$ for every finite cubic graph $G$, with sharpness
  on $K_{3,3}$.
- Row 4: $\alpha(G) \le \gamma_2(G)$ for every finite claw-free graph $G$, with sharpness on $C_4$
  and necessity of claw-freeness on $K_{2,3}$.
- Row 5: $\gamma_e(G) \ge \frac{3}{5} \mu(G)$ for every finite cubic graph $G$ (proved via the
  general $r$-regular bound $r \mu(G) \le (2r - 1) \gamma_e(G)$), with exact sharpness on the
  Petersen graph ($\mu = 5$, $\gamma_e = 3$).

## Main declarations

- **Table 1 Row 3 ($\alpha(G) \le \frac{3}{2}\gamma_t(G)$ for cubic graphs)**:
  - `Papers.arxiv_2407_02731.card_le_mul_totalDominationNumber_of_isRegularOfDegree`
  - `Papers.arxiv_2407_02731.two_mul_indepNum_le_mul_totalDominationNumber_of_isRegularOfDegree`
  - `Papers.arxiv_2407_02731.two_mul_indepNum_le_three_mul_totalDominationNumber_of_isCubic`
  - `Papers.arxiv_2407_02731.indepNum_le_three_halves_totalDominationNumber_of_isCubic`
  - `Papers.arxiv_2407_02731.totalDominationNumber_completeBipartiteGraph_fin`
  - `Papers.arxiv_2407_02731.indepNum_eq_three_halves_totalDominationNumber_k33`
- **Table 1 Row 4 ($\alpha(G) \le \gamma_2(G)$ for claw-free graphs)**:
  - `Papers.arxiv_2407_02731.relDegree_le_two_of_isClawFree_of_isIndepSet`
  - `Papers.arxiv_2407_02731.indepNum_le_multiDominationNumber_two_of_isClawFree`
  - `Papers.arxiv_2407_02731.isClawFree_cycleGraph_four`
  - `Papers.arxiv_2407_02731.indepNum_eq_multiDominationNumber_two_cycleGraph_four`
  - `Papers.arxiv_2407_02731.not_indepNum_le_multiDominationNumber_two_k23`
- **Table 1 Row 5 ($\gamma_e(G) \ge \frac{3}{5}\mu(G)$ for cubic graphs)**:
  - `Papers.arxiv_2407_02731.card_edgeFinset_le_mul_edgeDominationNumber_of_isRegularOfDegree`
  - `Papers.arxiv_2407_02731.mul_matchingNumber_le_mul_edgeDominationNumber_of_isRegularOfDegree`
  - `Papers.arxiv_2407_02731.three_mul_matchingNumber_le_five_mul_edgeDominationNumber_of_isCubic`
  - `Papers.arxiv_2407_02731.three_fifths_matchingNumber_le_edgeDominationNumber_of_isCubic`
  - `Papers.arxiv_2407_02731.matchingNumber_petersenGraph`
  - `Papers.arxiv_2407_02731.edgeDominationNumber_petersenGraph`
  - `Papers.arxiv_2407_02731.edgeDominationNumber_eq_three_fifths_matchingNumber_petersenGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Section 4
Table 1 (`\label{tab:graph-theory-conjectures}`, lines 435–439).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.totalDominationNumber` in the `SimpleGraph`
namespace. -/
noncomputable abbrev SimpleGraph.totalDominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.totalDominationNumber G

namespace Papers.arxiv_2407_02731

open scoped Papers.arxiv_2407_02731

/-! ### 1. Table 1 Row 3: $\alpha(G) \le \frac{3}{2}\gamma_t(G)$ for Cubic Graphs -/

section TotalDominationBound

variable {V : Type*}

/-- In any finite $r$-regular graph `G` with $r > 0$, every total dominating set `S` satisfies
$|V| \le r |S|$, so `Fintype.card V ≤ r * G.totalDominationNumber`. -/
theorem card_le_mul_totalDominationNumber_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    Fintype.card V ≤ r * G.totalDominationNumber := by
  classical
  have hno_iso : G.HasNoIsolatedVertices := fun v ↦ by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hreg v]
      exact hr
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (mem_neighborFinset G v w).mp hw⟩
  obtain ⟨S, hS, hcard⟩ :=
    PaperLib.SimpleGraph.exists_isTotalDominatingSet_card_eq_totalDominationNumber hno_iso
  have huniv : Finset.univ ⊆ S.biUnion (fun u ↦ G.neighborFinset u) := by
    intro v _
    obtain ⟨u, huS, hadj⟩ := hS v
    exact Finset.mem_biUnion.mpr ⟨u, huS, (mem_neighborFinset G u v).mpr hadj.symm⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (S.biUnion fun u ↦ G.neighborFinset u).card := Finset.card_le_card huniv
    _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ S, G.degree u := Finset.sum_congr rfl fun u _ ↦ G.card_neighborFinset_eq_degree u
    _ = ∑ _u ∈ S, r := Finset.sum_congr rfl fun u _ ↦ hreg u
    _ = r * G.totalDominationNumber := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hcard]

/-- In any finite $r$-regular graph `G` with $r > 0$,
$2 \alpha(G) \le 2 \mu(G) \le n(G) \le r \gamma_t(G)$. -/
theorem two_mul_indepNum_le_mul_totalDominationNumber_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    2 * G.indepNum ≤ r * G.totalDominationNumber := by
  have h1 : 2 * G.indepNum ≤ 2 * G.matchingNumber :=
    Nat.mul_le_mul_left 2 (indepNum_le_matchingNumber_of_isRegularOfDegree hreg hr)
  have h2 : 2 * G.matchingNumber ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using matchingNumber_le_card_div_two G
  have h3 := card_le_mul_totalDominationNumber_of_isRegularOfDegree hreg hr
  exact (h1.trans h2).trans h3

/-- **Table 1 Row 3 (`\label{tab:graph-theory-conjectures}`, Caro–Davila–Henning–Pepper)**
(natural-number form): for every finite cubic ($3$-regular) graph `G`,
$2 \alpha(G) \le 3 \gamma_t(G)$. -/
theorem two_mul_indepNum_le_three_mul_totalDominationNumber_of_isCubic [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) :
    2 * G.indepNum ≤ 3 * G.totalDominationNumber :=
  two_mul_indepNum_le_mul_totalDominationNumber_of_isRegularOfDegree
    ((isCubic_iff G).mp hcub) (by decide)

/-- **Table 1 Row 3 (`\label{tab:graph-theory-conjectures}`, Caro–Davila–Henning–Pepper)**
(real-valued form): for every finite cubic ($3$-regular) graph `G`,
$\alpha(G) \le \frac{3}{2} \gamma_t(G)$. -/
theorem indepNum_le_three_halves_totalDominationNumber_of_isCubic [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) :
    (G.indepNum : ℝ) ≤ (3 / 2 : ℝ) * (G.totalDominationNumber : ℝ) := by
  have h : (2 * G.indepNum : ℝ) ≤ (3 * G.totalDominationNumber : ℝ) := by
    exact_mod_cast two_mul_indepNum_le_three_mul_totalDominationNumber_of_isCubic hcub
  linarith

/-- For every `r > 0`, the complete bipartite graph $K_{r,r}$ has total domination number `2`. -/
theorem totalDominationNumber_completeBipartiteGraph_fin {r : ℕ} (hr : 0 < r) :
    (completeBipartiteGraph (Fin r) (Fin r)).totalDominationNumber = 2 := by
  let z : Fin r := ⟨0, hr⟩
  have : Nonempty (Fin r ⊕ Fin r) := ⟨.inl z⟩
  have : Nontrivial (Fin r ⊕ Fin r) := ⟨⟨.inl z, .inr z, Sum.inl_ne_inr⟩⟩
  have hno_iso : (completeBipartiteGraph (Fin r) (Fin r)).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected (connected_completeBipartiteGraph_fin hr)
  refine le_antisymm ?_ (PaperLib.SimpleGraph.two_le_totalDominationNumber_of_nonempty hno_iso)
  let S : Finset (Fin r ⊕ Fin r) := {.inl z, .inr z}
  have hS : PaperLib.SimpleGraph.IsTotalDominatingSet
      (completeBipartiteGraph (Fin r) (Fin r)) (S : Set (Fin r ⊕ Fin r)) := by
    rintro (u | w)
    · exact ⟨.inr z, by simp [S], by simp⟩
    · exact ⟨.inl z, by simp [S], by simp⟩
  have hcard : S.card = 2 := Finset.card_pair Sum.inl_ne_inr
  exact (PaperLib.SimpleGraph.totalDominationNumber_le_of_isTotalDominatingSet hS).trans_eq hcard

/-- **Sharpness of Table 1 Row 3 on $K_{3,3}$**: the connected cubic graph $K_{3,3}$ satisfies
$\alpha(K_{3,3}) = 3$ and $\gamma_t(K_{3,3}) = 2$, attaining equality
$\alpha(K_{3,3}) = \frac{3}{2} \gamma_t(K_{3,3})$. -/
theorem indepNum_eq_three_halves_totalDominationNumber_k33 :
    IsCubic (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ((completeBipartiteGraph (Fin 3) (Fin 3)).indepNum : ℝ) =
        (3 / 2 : ℝ) * ((completeBipartiteGraph (Fin 3) (Fin 3)).totalDominationNumber : ℝ) := by
  refine ⟨(isCubic_iff _).mpr (isRegularOfDegree_completeBipartiteGraph_fin 3), ?_⟩
  rw [indepNum_completeBipartiteGraph_fin (by decide),
    totalDominationNumber_completeBipartiteGraph_fin (by decide)]
  norm_num

end TotalDominationBound

/-! ### 2. Table 1 Row 4: $\alpha(G) \le \gamma_2(G)$ for Claw-Free Graphs -/

section MultiDominationBound

variable {V : Type*}

/-- In a claw-free graph `G`, any vertex `v` is adjacent to at most `2` vertices of any
independent finset `I`: `G.relDegree v I ≤ 2`. -/
theorem relDegree_le_two_of_isClawFree_of_isIndepSet {G : SimpleGraph V}
    (hclaw : G.IsClawFree) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (v : V) :
    G.relDegree v I ≤ 2 := by
  classical
  rw [relDegree_eq_card_filter]
  by_contra hgt
  have hge3 : 3 ≤ #(I.filter (G.Adj v)) := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge3
  have ht_nbr : (t : Set V) ⊆ G.neighborSet v := fun u hu ↦
    (Finset.mem_filter.mp (ht_sub hu)).2
  have ht_indep : G.IsIndepSet (t : Set V) :=
    hI.mono fun u hu ↦ (Finset.mem_filter.mp (ht_sub hu)).1
  exact (isClawFree_iff G).mp hclaw v t ht_nbr ⟨ht_indep, ht_card⟩

/-- **Table 1 Row 4 (`\label{tab:graph-theory-conjectures}`, Caro–Davila–Henning–Pepper)**:
for every finite claw-free simple graph `G`, the independence number $\alpha(G)$ (`G.indepNum`) is
at most the $2$-domination number $\gamma_2(G)$ (`G.multiDominationNumber 2`). -/
theorem indepNum_le_multiDominationNumber_two_of_isClawFree [Fintype V] {G : SimpleGraph V}
    (hclaw : G.IsClawFree) :
    G.indepNum ≤ G.multiDominationNumber 2 := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨D, hD, hDcard⟩ := G.exists_isMultiDominatingSet_card_eq_multiDominationNumber 2
  rw [← hI.card_eq, ← hDcard]
  let I' : Finset V := I \ D
  let D' : Finset V := D \ I
  have hI'_indep : G.IsIndepSet (I' : Set V) :=
    hI.isIndepSet.mono (Finset.coe_subset.mpr sdiff_subset)
  let E : Finset (V × V) := (I' ×ˢ D').filter fun e ↦ G.Adj e.1 e.2
  have hmaps1 : Set.MapsTo Prod.fst (E : Set (V × V)) (I' : Set V) :=
    fun e he ↦ (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hmaps2 : Set.MapsTo Prod.snd (E : Set (V × V)) (D' : Set V) :=
    fun e he ↦ (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
  have hleft : 2 * I'.card ≤ E.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps1]
    have hfib : ∀ u ∈ I', 2 ≤ #(E.filter fun e ↦ e.1 = u) := fun u huI' ↦ by
      obtain ⟨huI, huD⟩ := Finset.mem_sdiff.mp huI'
      have hdom : 2 ≤ G.relDegree u D :=
        (G.isMultiDominatingSet_coe_iff_relDegree 2 D).mp hD u huD
      rw [G.relDegree_eq_card_filter u D] at hdom
      refine hdom.trans (Finset.card_le_card_of_injOn (fun w ↦ (u, w)) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2))
      obtain ⟨hwD, hadj⟩ := Finset.mem_filter.mp hw
      have hwI : w ∉ I := fun hwI ↦ hI.isIndepSet huI hwI hadj.ne hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huI', Finset.mem_sdiff.mpr ⟨hwD, hwI⟩⟩,
          hadj⟩, rfl⟩)
    calc
      2 * I'.card = ∑ _u ∈ I', 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ I', #(E.filter fun e ↦ e.1 = u) := Finset.sum_le_sum hfib
  have hright : E.card ≤ 2 * D'.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hfib : ∀ v ∈ D', #(E.filter fun e ↦ e.2 = v) ≤ 2 := fun v _ ↦ by
      have hrel := relDegree_le_two_of_isClawFree_of_isIndepSet hclaw hI'_indep v
      rw [G.relDegree_eq_card_filter v I'] at hrel
      refine (Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ ?_)
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)).trans hrel
      · obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
        obtain ⟨heP, hadj⟩ := Finset.mem_filter.mp heE
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp heP).1, hadj.symm⟩)
      · exact Prod.ext heq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    calc
      ∑ v ∈ D', #(E.filter fun e ↦ e.2 = v) ≤ ∑ _v ∈ D', 2 := Finset.sum_le_sum hfib
      _ = 2 * D'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_sdiff : I'.card ≤ D'.card :=
    Nat.le_of_mul_le_mul_left (hleft.trans hright) (by decide)
  have hI_split : I'.card + (I ∩ D).card = I.card := Finset.card_sdiff_add_card_inter I D
  have hD_split : D'.card + (D ∩ I).card = D.card := Finset.card_sdiff_add_card_inter D I
  rw [Finset.inter_comm D I] at hD_split
  omega

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) is claw-free (since every vertex has degree `2 < 3`). -/
theorem isClawFree_cycleGraph_four : (cycleGraph 4).IsClawFree := by
  rw [isClawFree_iff]
  intro v t ht ⟨_, hcard⟩
  have hsub : t ⊆ (cycleGraph 4).neighborFinset v := fun u hu ↦
    (mem_neighborFinset (cycleGraph 4) v u).mpr (ht hu)
  have hle : t.card ≤ ((cycleGraph 4).neighborFinset v).card := Finset.card_le_card hsub
  have hdeg : ((cycleGraph 4).neighborFinset v).card = 2 := by
    rw [card_neighborFinset_eq_degree]
    exact cycleGraph_degree_three_le (n := 1) (v := v)
  omega

/-- **Sharpness of Table 1 Row 4 on $C_4$**: the claw-free graph $C_4$ (`cycleGraph 4`) has
$\alpha(C_4) = 2 = \gamma_2(C_4)$. -/
theorem indepNum_eq_multiDominationNumber_two_cycleGraph_four :
    (cycleGraph 4).IsClawFree ∧
      (cycleGraph 4).indepNum = (cycleGraph 4).multiDominationNumber 2 ∧
      (cycleGraph 4).multiDominationNumber 2 = 2 := by
  refine ⟨isClawFree_cycleGraph_four, ?_, multiDominationNumber_cycleGraph_four_two⟩
  refine le_antisymm
    (indepNum_le_multiDominationNumber_two_of_isClawFree isClawFree_cycleGraph_four) ?_
  rw [multiDominationNumber_cycleGraph_four_two]
  have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu v hv huv hadj
    fin_cases u <;> fin_cases v <;> revert hu hv huv hadj <;> decide
  simpa using hind.card_le_indepNum

/-- **Necessity of the claw-free hypothesis in Table 1 Row 4**: the complete bipartite graph
$K_{2,3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`) is not claw-free and satisfies
$\alpha(K_{2,3}) \ge 3 > 2 \ge \gamma_2(K_{2,3})$. -/
theorem not_indepNum_le_multiDominationNumber_two_k23 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsClawFree ∧
      ¬ ((completeBipartiteGraph (Fin 2) (Fin 3)).indepNum ≤
        (completeBipartiteGraph (Fin 2) (Fin 3)).multiDominationNumber 2) := by
  have hnot_Bound : ¬ ((completeBipartiteGraph (Fin 2) (Fin 3)).indepNum ≤
      (completeBipartiteGraph (Fin 2) (Fin 3)).multiDominationNumber 2) := by
    let R : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inr
    have hR_indep :
        (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndepSet (R : Set (Fin 2 ⊕ Fin 3)) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, -, rfl⟩
      simp at hadj
    have hα : 3 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).indepNum := by
      have hcardR : R.card = 3 := by simp [R]
      simpa [hcardR] using hR_indep.card_le_indepNum
    let L : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inl
    have hL_dom : (completeBipartiteGraph (Fin 2) (Fin 3)).IsMultiDominatingSet 2
        (L : Set (Fin 2 ⊕ Fin 3)) := by
      rw [isMultiDominatingSet_coe_iff_relDegree]
      rintro (u | w) hnotMem
      · exact False.elim (hnotMem (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩))
      · rw [relDegree_eq_card_filter]
        have hfilt : L.filter ((completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr w)) = L := by
          ext (a | b) <;> simp [L]
        rw [hfilt]
        simp [L]
    have hγ2 : (completeBipartiteGraph (Fin 2) (Fin 3)).multiDominationNumber 2 ≤ 2 := by
      have hcardL : L.card = 2 := by simp [L]
      exact (multiDominationNumber_le_of_isMultiDominatingSet hL_dom).trans_eq hcardL
    omega
  exact ⟨fun hclaw ↦ hnot_Bound (indepNum_le_multiDominationNumber_two_of_isClawFree hclaw),
    hnot_Bound⟩

end MultiDominationBound

/-! ### 3. Table 1 Row 5: $\gamma_e(G) \ge \frac{3}{5}\mu(G)$ for Cubic Graphs -/

section EdgeDominationBound

variable {V : Type*}

private lemma card_closedEdgeNeighborhood_le_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {e' : Sym2 V} (he' : e' ∈ G.edgeFinset) :
    #(G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ e') ≤ 2 * r - 1 := by
  induction e' using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := mem_edgeFinset.mp he'
    have hsub : (G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ s(u, w)) ⊆
        G.incidenceFinset u ∪ (G.incidenceFinset w).erase s(u, w) := by
      intro e he
      obtain ⟨heG, v, hve, hvuw⟩ := Finset.mem_filter.mp he
      rw [Sym2.mem_iff] at hvuw
      rcases hvuw with hvu | hvw
      · rw [hvu] at hve
        exact Finset.mem_union_left _
          (mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heG, hve⟩)
      · rw [hvw] at hve
        by_cases heq : e = s(u, w)
        · subst heq
          exact Finset.mem_union_left _
            (mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left u w⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨heq,
              mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heG, hve⟩⟩)
    have hmem_w : s(u, w) ∈ G.incidenceFinset w :=
      mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right u w⟩
    have hcard_u : (G.incidenceFinset u).card = r := by
      rw [card_incidenceFinset_eq_degree, hreg u]
    have hcard_w : ((G.incidenceFinset w).erase s(u, w)).card = r - 1 := by
      rw [Finset.card_erase_of_mem hmem_w, card_incidenceFinset_eq_degree, hreg w]
    have hr1 : 1 ≤ r := by
      have : 0 < (G.incidenceFinset w).card := Finset.card_pos.mpr ⟨s(u, w), hmem_w⟩
      rw [card_incidenceFinset_eq_degree, hreg w] at this
      omega
    calc
      #(G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ s(u, w))
          ≤ #(G.incidenceFinset u ∪ (G.incidenceFinset w).erase s(u, w)) :=
            Finset.card_le_card hsub
      _ ≤ #(G.incidenceFinset u) + #((G.incidenceFinset w).erase s(u, w)) :=
            Finset.card_union_le _ _
      _ = r + (r - 1) := by rw [hcard_u, hcard_w]
      _ = 2 * r - 1 := by omega

/-- In any finite $r$-regular simple graph `G`, each edge dominates at most $2r - 1$ edges
(including itself), so `#G.edgeFinset ≤ (2 * r - 1) * G.edgeDominationNumber`. -/
theorem card_edgeFinset_le_mul_edgeDominationNumber_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    #G.edgeFinset ≤ (2 * r - 1) * G.edgeDominationNumber := by
  classical
  obtain ⟨Γ, hΓ, hΓcard⟩ := G.exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
  have hcov : G.edgeFinset ⊆
      Γ.biUnion fun e' ↦ G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ e' := by
    intro e he
    obtain ⟨e', he'Γ, v, hve, hve'⟩ := hΓ.2 e (mem_edgeFinset.mp he)
    exact Finset.mem_biUnion.mpr ⟨e', he'Γ, Finset.mem_filter.mpr ⟨he, v, hve, hve'⟩⟩
  calc
    #G.edgeFinset
        ≤ #(Γ.biUnion fun e' ↦ G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ e') :=
          Finset.card_le_card hcov
    _ ≤ ∑ e' ∈ Γ, #(G.edgeFinset.filter fun e ↦ ∃ v : V, v ∈ e ∧ v ∈ e') :=
          Finset.card_biUnion_le
    _ ≤ ∑ _e' ∈ Γ, (2 * r - 1) :=
          Finset.sum_le_sum fun e' he' ↦
            card_closedEdgeNeighborhood_le_of_isRegularOfDegree hreg
              (mem_edgeFinset.mpr (hΓ.1 he'))
    _ = (2 * r - 1) * G.edgeDominationNumber := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, hΓcard]

/-- In any finite $r$-regular simple graph `G`,
$r \mu(G) \le |E(G)| \le (2r - 1) \gamma_e(G)$. -/
theorem mul_matchingNumber_le_mul_edgeDominationNumber_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    r * G.matchingNumber ≤ (2 * r - 1) * G.edgeDominationNumber := by
  have hhand : 2 * #G.edgeFinset = r * Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hregSum : ∑ v : V, G.degree v = r * Fintype.card V := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm]
    omega
  have hmatch : 2 * G.matchingNumber ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using matchingNumber_le_card_div_two G
  have hedge : r * G.matchingNumber ≤ #G.edgeFinset := by
    have h2 : 2 * (r * G.matchingNumber) ≤ 2 * #G.edgeFinset := by
      calc
        2 * (r * G.matchingNumber) = r * (2 * G.matchingNumber) := by ring
        _ ≤ r * Fintype.card V := Nat.mul_le_mul_left r hmatch
        _ = 2 * #G.edgeFinset := hhand.symm
    omega
  exact hedge.trans (card_edgeFinset_le_mul_edgeDominationNumber_of_isRegularOfDegree hreg)

/-- **Table 1 Row 5 (`\label{tab:graph-theory-conjectures}`, Caro–Davila–Henning–Pepper)**
(natural-number form): for every finite cubic ($3$-regular) graph `G`,
$3 \mu(G) \le 5 \gamma_e(G)$. -/
theorem three_mul_matchingNumber_le_five_mul_edgeDominationNumber_of_isCubic [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) :
    3 * G.matchingNumber ≤ 5 * G.edgeDominationNumber :=
  mul_matchingNumber_le_mul_edgeDominationNumber_of_isRegularOfDegree ((isCubic_iff G).mp hcub)

/-- **Table 1 Row 5 (`\label{tab:graph-theory-conjectures}`, Caro–Davila–Henning–Pepper)**
(real-valued form): for every finite cubic ($3$-regular) graph `G`,
$\gamma_e(G) \ge \frac{3}{5} \mu(G)$. -/
theorem three_fifths_matchingNumber_le_edgeDominationNumber_of_isCubic [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G) :
    (3 / 5 : ℝ) * (G.matchingNumber : ℝ) ≤ (G.edgeDominationNumber : ℝ) := by
  have h : (3 * G.matchingNumber : ℝ) ≤ (5 * G.edgeDominationNumber : ℝ) := by
    exact_mod_cast three_mul_matchingNumber_le_five_mul_edgeDominationNumber_of_isCubic hcub
  linarith

/-- The Petersen graph has matching number `5` (attained by the 5 spokes `(i, false) — (i, true)`).
-/
theorem matchingNumber_petersenGraph : petersenGraph.matchingNumber = 5 := by
  refine le_antisymm ?_ ?_
  · have hle := matchingNumber_le_card_div_two petersenGraph
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
    omega
  · rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    refine ⟨fun i ↦ (i, false), fun i ↦ (i, true), fun _ _ h ↦ (Prod.mk.inj h).1,
      fun _ _ h ↦ (Prod.mk.inj h).1, fun _ _ h ↦ Bool.false_ne_true (Prod.mk.inj h).2, fun i ↦ ?_⟩
    simp [petersenGraph_adj]

/-- The Petersen graph has edge domination number `3`, attained by the 3-edge dominating set
$\{\{(1, \mathrm{false}), (2, \mathrm{false})\}, \{(4, \mathrm{false}), (4, \mathrm{true})\},
\{(0, \mathrm{true}), (3, \mathrm{true})\}\}$. -/
theorem edgeDominationNumber_petersenGraph : petersenGraph.edgeDominationNumber = 3 := by
  have hge : 3 ≤ petersenGraph.edgeDominationNumber := by
    have h := three_mul_matchingNumber_le_five_mul_edgeDominationNumber_of_isCubic
      ((isCubic_iff _).mpr isRegularOfDegree_petersenGraph)
    rw [matchingNumber_petersenGraph] at h
    omega
  refine le_antisymm ?_ hge
  let Γ : Finset (Sym2 (Fin 5 × Bool)) :=
    {s((1, false), (2, false)), s((4, false), (4, true)), s((0, true), (3, true))}
  have hΓ : petersenGraph.IsEdgeDominatingSet (Γ : Set (Sym2 (Fin 5 × Bool))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Finset.mem_coe, Γ, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact (mem_edgeSet petersenGraph).mpr (by decide)
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : petersenGraph.Adj x y := (mem_edgeSet petersenGraph).mp he
        have hdom : ∀ a b : Fin 5 × Bool, petersenGraph.Adj a b →
            (a ∈ s((1, false), (2, false)) ∨ b ∈ s((1, false), (2, false))) ∨
            (a ∈ s((4, false), (4, true)) ∨ b ∈ s((4, false), (4, true))) ∨
            (a ∈ s((0, true), (3, true)) ∨ b ∈ s((0, true), (3, true))) := by
          decide
        rcases hdom x y hadj with (hx | hy) | (hx | hy) | (hx | hy)
        · exact ⟨s((1, false), (2, false)), by simp [Γ], x, Sym2.mem_mk_left x y, hx⟩
        · exact ⟨s((1, false), (2, false)), by simp [Γ], y, Sym2.mem_mk_right x y, hy⟩
        · exact ⟨s((4, false), (4, true)), by simp [Γ], x, Sym2.mem_mk_left x y, hx⟩
        · exact ⟨s((4, false), (4, true)), by simp [Γ], y, Sym2.mem_mk_right x y, hy⟩
        · exact ⟨s((0, true), (3, true)), by simp [Γ], x, Sym2.mem_mk_left x y, hx⟩
        · exact ⟨s((0, true), (3, true)), by simp [Γ], y, Sym2.mem_mk_right x y, hy⟩
  have hcard : Γ.card ≤ 3 := by
    calc
      Γ.card ≤ ({s((4, false), (4, true)), s((0, true), (3, true))} :
          Finset (Sym2 (Fin 5 × Bool))).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
      _ = 3 := rfl
  exact (edgeDominationNumber_le_of_isEdgeDominatingSet hΓ).trans hcard

/-- **Sharpness of Table 1 Row 5 on the Petersen graph**: `petersenGraph` is cubic with
$\mu = 5$ and $\gamma_e = 3$, attaining equality $\gamma_e = \frac{3}{5}\mu$. -/
theorem edgeDominationNumber_eq_three_fifths_matchingNumber_petersenGraph :
    IsCubic petersenGraph ∧
      petersenGraph.matchingNumber = 5 ∧
      petersenGraph.edgeDominationNumber = 3 ∧
      (petersenGraph.edgeDominationNumber : ℝ) =
        (3 / 5 : ℝ) * (petersenGraph.matchingNumber : ℝ) := by
  refine ⟨(isCubic_iff _).mpr isRegularOfDegree_petersenGraph, matchingNumber_petersenGraph,
    edgeDominationNumber_petersenGraph, ?_⟩
  rw [edgeDominationNumber_petersenGraph, matchingNumber_petersenGraph]
  norm_num

end EdgeDominationBound

end Papers.arxiv_2407_02731
