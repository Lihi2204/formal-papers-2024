module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVSKernel
import Mathlib.Tactic.Linarith

/-!
# Reduction Rules and Repaired Case 2 Soundness for `UCEVS` and `UCIVS` (`arXiv:2404.10023`, §3)

This module proves:
1. **Claim (line 1389)** and **Lemmas `\ref{RR1 evs combined correct}` &
   `\ref{RR1 ivs combined correct}`**: soundness of the degree-`d` reduction rules.
2. Exact `d ≥ k` uniqueness (`P = 𝓒_L`) avoiding buggy Algorithms 1 & 2.
3. Repaired Case 2 (`1 ≤ d < k`) reductions yielding a `≤ 3k ≤ 4k` linear kernel for `UCEVS`
   and a `≤ 2k^2 + k` quadratic kernel for `UCIVS`.
-/

public section

namespace Papers.arxiv_2404_10023

open Finset

/-! ### Section 5: Claim (line 1389) & Lemmas `\ref{RR1 evs combined correct}` /
`\ref{RR1 ivs combined correct}` -/

/-- **Claim (line 1389)**: If `v` is split into `some v` and `none` in `G'` and `u` is adjacent
to both copies in `G'`, then `G'` is not a cluster graph (any split sequence from `G'` to a cluster
graph must split `u` or separate the induced `P_3` `some v - some u - none`). -/
theorem ucivs_common_split_neighbor_not_cluster {V : Type*} {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsInclusiveSplitAt G v G') {u : V}
    (h1 : G'.Adj (some v) (some u)) (h2 : G'.Adj none (some u)) :
    ¬ IsClusterGraph G' := by
  intro hcl
  have hne : (some v : Option V) ≠ none := by simp
  exact hsp.not_adj_copies
    (isClusterGraph_iff_adj_trans.mp hcl (some v) (some u) none hne h1 h2.symm)

/-- Closed neighborhood of `v` in a finite simple graph `G`. -/
@[expose] def closedNbhd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem closedNbhd_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : closedNbhd G v = insert v (G.neighborFinset v) := rfl

theorem card_closedNbhd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (closedNbhd G v).card = G.degree v + 1 := by
  unfold closedNbhd
  rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
    SimpleGraph.card_neighborFinset_eq_degree]

theorem clique_subset_closedNbhd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q : Finset V} (hcl : G.IsClique (Q : Set V)) {v : V} (hv : v ∈ Q) :
    Q ⊆ closedNbhd G v := by
  intro u hu
  unfold closedNbhd
  by_cases huv : u = v
  · subst huv; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      ((SimpleGraph.mem_neighborFinset G v u).mpr (hcl hv hu (Ne.symm huv)))

/-- Every `(d + 1)`-clique containing a vertex `v` of degree `d` equals `closedNbhd G v`. -/
theorem clique_eq_closedNbhd_of_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q : Finset V} {d : ℕ} (hcl : G.IsNClique (d + 1) Q) {v : V}
    (hv : v ∈ Q) (hdeg : G.degree v = d) :
    Q = closedNbhd G v := by
  refine Finset.eq_of_subset_of_card_le (clique_subset_closedNbhd hcl.1 hv) ?_
  rw [card_closedNbhd, hdeg, hcl.2]

/-- The forced clique family `𝓒_L := {N[v] | deg_G(v) = d}`. -/
@[expose] def forcedCliques {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Finset (Finset V) :=
  (Finset.univ.filter fun v : V => G.degree v = d).image (closedNbhd G)

/-- **Lemmas `\ref{RR1 evs combined correct}` & `\ref{RR1 ivs combined correct}`**:
If `G` has no isolated vertices, `|V| ≥ 2k + 1`, and admits a Sigma `s`-clique cover `C` of cost
`≤ k`, then `s = d + 1` where `d` is the unique minimum degree of `G`, at most `k` vertices have
degree `> d`, every degree-`d` vertex has a clique closed neighborhood,
  and `forcedCliques G d ⊆ C`. -/
theorem ucvs_reductionRule1_sound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k s : ℕ} {C : Finset (Finset V)}
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) (hV : 2 * k + 1 ≤ Fintype.card V)
    (hcov : IsSigmaUniformCliqueCover G s C) (hcost : cliqueFamilyCost C ≤ k) :
    ∃ d : ℕ, s = d + 1 ∧ 1 ≤ d ∧
      (∀ v : V, d ≤ G.degree v) ∧
      (∃ v : V, G.degree v = d) ∧
      (Finset.univ.filter fun v : V => d < G.degree v).card ≤ k ∧
      (∀ v : V, G.degree v = d → G.IsNClique (d + 1) (closedNbhd G v)) ∧
      forcedCliques G d ⊆ C := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hs2 : 2 ≤ s := cliqueSize_ge_two_of_no_isolated hno hcov
  refine ⟨s - 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q, hQC, hvQ, _⟩ := hcov.covers_edges v w hvw
    have hsub := clique_subset_closedNbhd (hcov.isNClique Q hQC).1 hvQ
    have hcard := Finset.card_le_card hsub
    rw [(hcov.isNClique Q hQC).2, card_closedNbhd] at hcard
    omega
  · -- At most `k` vertices have `freq ≥ 2`, and `|V| ≥ 2k + 1`, so some vertex has `freq = 1`
    let H := Finset.univ.filter fun v : V => 2 ≤ cliqueFreq C v
    have hH : H.card ≤ k := by
      have h1 : H.card ≤ ∑ v ∈ H, (cliqueFreq C v - 1) := by
        calc H.card = ∑ _v ∈ H, 1 := by simp
          _ ≤ ∑ v ∈ H, (cliqueFreq C v - 1) := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
      have h2 : ∑ v ∈ H, (cliqueFreq C v - 1) ≤ cliqueFamilyCost C :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hcomp : (Finset.univ \ H).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
    obtain ⟨v, hv⟩ := hcomp
    have hfv : cliqueFreq C v = 1 := by
      have hpos := cliqueFreq_pos_of_no_isolated hno hcov v
      have hnot : ¬ (2 ≤ cliqueFreq C v) := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hfv
    have hQmem : Q ∈ C.filter (fun X => v ∈ X) := by rw [hQ]; exact Finset.mem_singleton_self Q
    have hQC : Q ∈ C := (Finset.mem_filter.mp hQmem).1
    have hvQ : v ∈ Q := (Finset.mem_filter.mp hQmem).2
    have hNb : closedNbhd G v = Q := by
      refine Finset.Subset.antisymm ?_ (clique_subset_closedNbhd (hcov.isNClique Q hQC).1 hvQ)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hvQ
      · obtain ⟨Q', hQ'C, hvQ', huQ'⟩ := hcov.covers_edges v u
          ((SimpleGraph.mem_neighborFinset G v u).mp hu')
        have hmem' : Q' ∈ C.filter (fun X => v ∈ X) := Finset.mem_filter.mpr ⟨hQ'C, hvQ'⟩
        rw [hQ, Finset.mem_singleton] at hmem'
        exact hmem' ▸ huQ'
    have hcard : G.degree v + 1 = s := by
      rw [← card_closedNbhd, hNb, (hcov.isNClique Q hQC).2]
    exact ⟨v, by omega⟩
  · -- Every vertex with `deg > s - 1` must have `freq ≥ 2`
    let U := Finset.univ.filter fun v : V => s - 1 < G.degree v
    have hUfreq : ∀ v ∈ U, 2 ≤ cliqueFreq C v := by
      intro v hv
      have hdeg := (Finset.mem_filter.mp hv).2
      by_contra hlt
      have hpos := cliqueFreq_pos_of_no_isolated hno hcov v
      have hfv : cliqueFreq C v = 1 := by omega
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hfv
      have hQmem : Q ∈ C.filter (fun X => v ∈ X) := by rw [hQ]; exact Finset.mem_singleton_self Q
      have hQC : Q ∈ C := (Finset.mem_filter.mp hQmem).1
      have hvQ : v ∈ Q := (Finset.mem_filter.mp hQmem).2
      have hsub : closedNbhd G v ⊆ Q := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hvQ
        · obtain ⟨Q', hQ'C, hvQ', huQ'⟩ := hcov.covers_edges v u
            ((SimpleGraph.mem_neighborFinset G v u).mp hu')
          have hmem' : Q' ∈ C.filter (fun X => v ∈ X) := Finset.mem_filter.mpr ⟨hQ'C, hvQ'⟩
          rw [hQ, Finset.mem_singleton] at hmem'
          exact hmem' ▸ huQ'
      have hcard := Finset.card_le_card hsub
      rw [card_closedNbhd, (hcov.isNClique Q hQC).2] at hcard
      omega
    have h1 : U.card ≤ ∑ v ∈ U, (cliqueFreq C v - 1) := by
      calc U.card = ∑ _v ∈ U, 1 := by simp
        _ ≤ ∑ v ∈ U, (cliqueFreq C v - 1) := Finset.sum_le_sum fun v hv => by
          have := hUfreq v hv; omega
    have h2 : ∑ v ∈ U, (cliqueFreq C v - 1) ≤ cliqueFamilyCost C :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact le_trans (le_trans h1 h2) hcost
  · intro v hdeg
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q, hQC, hvQ, _⟩ := hcov.covers_edges v w hvw
    have hcl : G.IsNClique (s - 1 + 1) Q := by
      rw [Nat.sub_add_cancel (by omega)]; exact hcov.isNClique Q hQC
    rw [← clique_eq_closedNbhd_of_degree hcl hvQ hdeg]
    exact hcl
  · intro Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    have hdeg := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q', hQ'C, hvQ', _⟩ := hcov.covers_edges v w hvw
    have hcl : G.IsNClique (s - 1 + 1) Q' := by
      rw [Nat.sub_add_cancel (by omega)]; exact hcov.isNClique Q' hQ'C
    have heq := clique_eq_closedNbhd_of_degree hcl hvQ' hdeg
    exact heq ▸ hQ'C

/-! ### Section 6: Exact `d ≥ k` Solver & Repaired Case 2 (`UCEVS` `≤ 3k`, `UCIVS` `≤ 2k^2 + k`) -/

/-- **Exact Case 1 (`d ≥ k`) uniqueness**: When `d ≥ k`, `∀ v, d ≤ G.degree v`, and
`|{v | d < G.degree v}| ≤ k`, EVERY Sigma `(d + 1)`-clique cover `C` of `G` (and hence every
`K_{d+1}`-edge partition) equals `forcedCliques G d`! -/
theorem ucvs_case1_unique_cover {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} {C : Finset (Finset V)}
    (hdk : k ≤ d) (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (hmin : ∀ v : V, d ≤ G.degree v)
    (hU : (Finset.univ.filter fun v : V => d < G.degree v).card ≤ k)
    (hcov : IsSigmaUniformCliqueCover G (d + 1) C) :
    C = forcedCliques G d := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro Q hQC
    have hcard : Q.card = d + 1 := (hcov.isNClique Q hQC).2
    let U := Finset.univ.filter fun v : V => d < G.degree v
    have hnotSub : ¬ Q ⊆ U := fun hsub => by
      have := Finset.card_le_card hsub; dsimp only [U] at this; omega
    obtain ⟨v, hvQ, hvU⟩ := Finset.not_subset.mp hnotSub
    have hdeg : G.degree v = d := by
      have h1 := hmin v
      have h2 : ¬ (d < G.degree v) := fun h => hvU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    rw [clique_eq_closedNbhd_of_degree (hcov.isNClique Q hQC) hvQ hdeg]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩, rfl⟩
  · intro Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    have hdeg := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q', hQ'C, hvQ', _⟩ := hcov.covers_edges v w hvw
    rw [← clique_eq_closedNbhd_of_degree (hcov.isNClique Q' hQ'C) hvQ' hdeg]
    exact hQ'C

/-- For any `v` of degree `d` whose closed neighborhood is a `(d + 1)`-clique, the ONLY
`(d + 1)`-clique in `G` containing `v` is `closedNbhd G v`, so `cliqueFreq C v = 1` in any
Sigma `(d + 1)`-clique cover `C`. -/
theorem cliqueFreq_eq_one_of_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {C : Finset (Finset V)}
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) (hcov : IsSigmaUniformCliqueCover G (d + 1) C)
    {v : V} (hdeg : G.degree v = d) :
    cliqueFreq C v = 1 := by
  have hflt : C.filter (fun Q => v ∈ Q) = {closedNbhd G v} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hQC, hvQ⟩
      exact clique_eq_closedNbhd_of_degree (hcov.isNClique Q hQC) hvQ hdeg
    · rintro rfl
      obtain ⟨w, hvw⟩ := hno v
      obtain ⟨Q', hQ'C, hvQ', _⟩ := hcov.covers_edges v w hvw
      have heq := clique_eq_closedNbhd_of_degree (hcov.isNClique Q' hQ'C) hvQ' hdeg
      exact ⟨heq ▸ hQ'C, Finset.mem_insert_self _ _⟩
  rw [cliqueFreq_def, hflt, Finset.card_singleton]

/-- **Repaired Case 2 (`UCEVS`) decomposition**: Let `𝓒_L = forcedCliques G d`,
`U = {u | d < deg u}`, and `G_rem` be the residual graph on `U_active` obtained by deleting all
edges covered by `𝓒_L`. Then `G` admits a `K_{d+1}`-edge partition of cost `≤ k` iff `𝓒_L` is
pairwise edge-disjoint, `c₀ ≤ k`, and `G_rem` has a `K_{d+1}`-edge partition of cost `≤ k - c₀`. -/
theorem ucevs_residual_decomposition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hd : 1 ≤ d)
    (hmin : ∀ v : V, d ≤ G.degree v)
    (hLcl : ∀ v : V, G.degree v = d → G.IsNClique (d + 1) (closedNbhd G v)) :
    let CL := forcedCliques G d
    let remAdj : V → V → Prop := fun u w =>
      G.Adj u w ∧ ∀ Q ∈ CL, ¬ (u ∈ Q ∧ w ∈ Q)
    let Uact : Finset V := Finset.univ.filter fun u => ∃ w : V, remAdj u w
    let c₀ : ℕ :=
      (∑ u ∈ Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u), (cliqueFreq CL u - 1)) +
      (∑ u ∈ Uact, cliqueFreq CL u)
    let Grem : SimpleGraph {u : V // u ∈ Uact} :=
      { Adj := fun a b => remAdj a.1 b.1
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun Q hQ ⟨hb, ha⟩ => h2 Q hQ ⟨ha, hb⟩⟩⟩
        loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a.1 h1⟩ }
    (∃ P : Finset (Finset V), IsKdEdgePartition G (d + 1) P ∧ cliqueFamilyCost P ≤ k) ↔
      (∀ Q₁ ∈ CL, ∀ Q₂ ∈ CL, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) ∧
      (∀ u : V, d < G.degree u → u ∉ Uact → 1 ≤ cliqueFreq CL u) ∧
      c₀ ≤ k ∧
      ∃ Prem : Finset (Finset {u : V // u ∈ Uact}),
        IsKdEdgePartition Grem (d + 1) Prem ∧ cliqueFamilyCost Prem ≤ k - c₀ := by
  classical
  intro CL remAdj Uact c₀ Grem
  have hno : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mp hw⟩
  have hCL_clique : ∀ Q ∈ CL, G.IsNClique (d + 1) Q := by
    intro Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    exact hLcl v (Finset.mem_filter.mp hv).2
  have hUact_high : ∀ u ∈ Uact, d < G.degree u := by
    intro u hu
    obtain ⟨w, hG, hnotCL⟩ := (Finset.mem_filter.mp hu).2
    by_contra hle
    have hdeg : G.degree u = d := by have := hmin u; omega
    exact hnotCL (closedNbhd G u)
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩, rfl⟩)
      ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u w).mpr hG)⟩
  have hCL_sub : ∀ {P : Finset (Finset V)}, IsKdEdgePartition G (d + 1) P → CL ⊆ P := by
    intro P hP Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    have hdeg := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q', hQ'P, hvQ', _⟩ := hP.covers_edges v w hvw
    rw [← clique_eq_closedNbhd_of_degree (hP.isNClique Q' hQ'P) hvQ' hdeg]
    exact hQ'P
  constructor
  · rintro ⟨P, hP, hcost⟩
    have hsub := hCL_sub hP
    have hCL_disj : ∀ Q₁ ∈ CL, ∀ Q₂ ∈ CL, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1 :=
      fun Q₁ h₁ Q₂ h₂ hne => hP.edge_disjoint Q₁ (hsub h₁) Q₂ (hsub h₂) hne
    -- Every `Q ∈ P \ CL` must lie entirely inside `Uact`!
    have hrem_in_Uact : ∀ Q ∈ P \ CL, ∀ u ∈ Q, u ∈ Uact := by
      intro Q hQ u huQ
      obtain ⟨hQP, hQnot⟩ := Finset.mem_sdiff.mp hQ
      have hcard : Q.card = d + 1 := (hP.isNClique Q hQP).2
      have hne_er : (Q.erase u).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem huQ]; omega)
      obtain ⟨w, hw⟩ := hne_er
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwQ : w ∈ Q := (Finset.mem_erase.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        (hP.isNClique Q hQP).1 huQ hwQ hwu.symm, fun Q' hQ'CL ⟨hu', hw'⟩ => ?_⟩
      have hQne : Q ≠ Q' := fun h => hQnot (h ▸ hQ'CL)
      have h2 : ({u, w} : Finset V) ⊆ Q ∩ Q' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨huQ, hu'⟩
        · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hwQ, hw'⟩
      have := Finset.card_le_card h2
      rw [Finset.card_pair hwu.symm] at this
      have := hP.edge_disjoint Q hQP Q' (hsub hQ'CL) hQne
      omega
    have hU_nonact_freq : ∀ u : V, d < G.degree u → u ∉ Uact → 1 ≤ cliqueFreq CL u := by
      intro u _ hnot
      obtain ⟨w, hvw⟩ := hno u
      by_contra h0
      have hnotCL : ∀ Q ∈ CL, ¬ (u ∈ Q ∧ w ∈ Q) := fun Q hQ ⟨huQ, _⟩ => by
        have : 1 ≤ cliqueFreq CL u := Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, huQ⟩⟩
        omega
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hvw, hnotCL⟩)
    -- Project `P \ CL` onto `{u // u ∈ Uact}`
    let toSub : Finset V → Finset {u : V // u ∈ Uact} :=
      fun Q => Finset.univ.filter fun a => a.1 ∈ Q
    let Prem : Finset (Finset {u : V // u ∈ Uact}) := (P \ CL).image toSub
    have htoSub_card : ∀ Q ∈ P \ CL, (toSub Q).card = Q.card := fun Q hQ => by
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h => Subtype.ext h) ?_
      intro u huQ
      exact ⟨⟨u, hrem_in_Uact Q hQ u huQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huQ⟩, rfl⟩
    have htoSub_inj : Set.InjOn toSub ((P \ CL : Finset (Finset V)) : Set (Finset V)) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      ext u
      constructor <;> intro hu
      · have h1 : (⟨u, hrem_in_Uact Q₁ hQ₁ u hu⟩ : {x // x ∈ Uact}) ∈ toSub Q₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [heq] at h1; exact (Finset.mem_filter.mp h1).2
      · have h2 : (⟨u, hrem_in_Uact Q₂ hQ₂ u hu⟩ : {x // x ∈ Uact}) ∈ toSub Q₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [← heq] at h2; exact (Finset.mem_filter.mp h2).2
    have hPrem_part : IsKdEdgePartition Grem (d + 1) Prem := by
      refine ⟨?_, ?_, ?_⟩
      · intro Q' hQ'
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
        obtain ⟨hQP, hQnot⟩ := Finset.mem_sdiff.mp hQ
        refine ⟨?_, by rw [htoSub_card Q hQ, (hP.isNClique Q hQP).2]⟩
        intro a ha b hb hab
        have haQ := (Finset.mem_filter.mp ha).2
        have hbQ := (Finset.mem_filter.mp hb).2
        have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        refine ⟨(hP.isNClique Q hQP).1 haQ hbQ hab', fun Q₂ hQ₂CL ⟨ha2, hb2⟩ => ?_⟩
        have hQne : Q ≠ Q₂ := fun h => hQnot (h ▸ hQ₂CL)
        have h2 : ({a.1, b.1} : Finset V) ⊆ Q ∩ Q₂ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨haQ, ha2⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hbQ, hb2⟩
        have := Finset.card_le_card h2
        rw [Finset.card_pair hab'] at this
        have := hP.edge_disjoint Q hQP Q₂ (hsub hQ₂CL) hQne
        omega
      · intro Q₁' hQ₁' Q₂' hQ₂' hne'
        obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hQ₁'
        obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hQ₂'
        have hne : Q₁ ≠ Q₂ := fun h => hne' (congrArg toSub h)
        have hle : (toSub Q₁ ∩ toSub Q₂).card ≤ (Q₁ ∩ Q₂).card := by
          have hinj : (toSub Q₁ ∩ toSub Q₂).card =
              ((toSub Q₁ ∩ toSub Q₂).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [hinj]
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2,
            (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2⟩
        exact hle.trans (hP.edge_disjoint Q₁ (Finset.mem_sdiff.mp hQ₁).1
          Q₂ (Finset.mem_sdiff.mp hQ₂).1 hne)
      · intro a b ⟨habG, hnotCL⟩
        obtain ⟨Q, hQP, haQ, hbQ⟩ := hP.covers_edges a.1 b.1 habG
        have hQnot : Q ∉ CL := fun h => hnotCL Q h ⟨haQ, hbQ⟩
        exact ⟨toSub Q, Finset.mem_image.mpr ⟨Q, Finset.mem_sdiff.mpr ⟨hQP, hQnot⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, haQ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbQ⟩⟩
    -- Exact frequency split: `freq_P(u) = freq_CL(u) + freq_{P \ CL}(u)`
    have hfreq_split : ∀ u : V, cliqueFreq P u = cliqueFreq CL u + cliqueFreq (P \ CL) u := by
      intro u
      simp_rw [cliqueFreq_def]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext Q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hQP, huQ⟩ => by by_cases h : Q ∈ CL <;> simp [h, hQP, huQ],
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨hsub h1, h2⟩) (fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩)⟩
      · rw [Finset.disjoint_left]
        intro Q h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
          (Finset.mem_filter.mp h1).1
    have hfreq_Prem : ∀ a : {u : V // u ∈ Uact},
        cliqueFreq Prem a = cliqueFreq (P \ CL) a.1 := by
      intro a
      simp_rw [cliqueFreq_def]
      refine Finset.card_bij (fun Q' hQ' => ?_) ?_ ?_ ?_
      · -- Actually `toSub` gives the bijection in the reverse direction!
        exact (Finset.mem_image.mp (Finset.mem_filter.mp hQ').1).choose
      · intro Q' hQ'
        have hmem := (Finset.mem_filter.mp hQ').1
        have haQ' := (Finset.mem_filter.mp hQ').2
        have hspec := (Finset.mem_image.mp hmem).choose_spec
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        rw [← hspec.2] at haQ'
        exact (Finset.mem_filter.mp haQ').2
      · intro Q₁' h₁ Q₂' h₂ heq
        have hs₁ := (Finset.mem_image.mp (Finset.mem_filter.mp h₁).1).choose_spec
        have hs₂ := (Finset.mem_image.mp (Finset.mem_filter.mp h₂).1).choose_spec
        rw [← hs₁.2, ← hs₂.2, heq]
      · intro Q hQ
        obtain ⟨hQdiff, haQ⟩ := Finset.mem_filter.mp hQ
        refine ⟨toSub Q, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Q, hQdiff, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, haQ⟩⟩, ?_⟩
        have hmem_im : toSub Q ∈ Prem := Finset.mem_image.mpr ⟨Q, hQdiff, rfl⟩
        have hspec := (Finset.mem_image.mp hmem_im).choose_spec
        exact htoSub_inj hspec.1 hQdiff hspec.2
    have hfreq_Prem_pos : ∀ a : {u : V // u ∈ Uact}, 1 ≤ cliqueFreq Prem a := fun a => by
      obtain ⟨w, hG, hnotCL⟩ := (Finset.mem_filter.mp a.2).2
      have hwAct : w ∈ Uact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, hG.symm,
        fun Q hQ ⟨hw, ha⟩ => hnotCL Q hQ ⟨ha, hw⟩⟩
      obtain ⟨Q', hQ'P, haQ', _⟩ := hPrem_part.covers_edges a ⟨w, hwAct⟩ ⟨hG, hnotCL⟩
      exact Finset.card_pos.mpr ⟨Q', Finset.mem_filter.mpr ⟨hQ'P, haQ'⟩⟩
    have hcost_eq : c₀ + cliqueFamilyCost Prem = cliqueFamilyCost P := by
      have hPrem_sum : cliqueFamilyCost Prem =
          ∑ u ∈ Uact, (cliqueFreq (P \ CL) u - 1) := by
        simp_rw [cliqueFamilyCost_def]
        rw [← Finset.sum_coe_sort Uact]
        refine Finset.sum_congr rfl fun a _ => by rw [hfreq_Prem a]
      have hP_split : cliqueFamilyCost P =
          (∑ u ∈ Uact, (cliqueFreq P u - 1)) +
          (∑ u ∈ Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u), (cliqueFreq P u - 1)) +
          (∑ u ∈ Finset.univ.filter (fun u => G.degree u = d), (cliqueFreq P u - 1)) := by
        simp_rw [cliqueFamilyCost_def]
        let S1 := Uact
        let S2 := Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u)
        let S3 := Finset.univ.filter (fun u => G.degree u = d)
        have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun u h1 h2 =>
          (Finset.mem_filter.mp h2).2.1 h1
        have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun u h1 h3 => by
          have := hUact_high u h1; have := (Finset.mem_filter.mp h3).2; omega
        have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun u h2 h3 => by
          have := (Finset.mem_filter.mp h2).2.2; have := (Finset.mem_filter.mp h3).2; omega
        have hunion : S1 ∪ S2 ∪ S3 = Finset.univ := by
          ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S1, S2, S3,
            Finset.mem_filter, true_and]
          by_cases hu : u ∈ Uact
          · exact Or.inl (Or.inl hu)
          · by_cases hdeg : d < G.degree u
            · exact Or.inl (Or.inr ⟨hu, hdeg⟩)
            · right; have := hmin u; omega
        change ∑ u ∈ Finset.univ, (cliqueFreq P u - 1) =
          (∑ u ∈ S1, (cliqueFreq P u - 1)) + (∑ u ∈ S2, (cliqueFreq P u - 1)) +
          (∑ u ∈ S3, (cliqueFreq P u - 1))
        rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.sum_union hd12]
      have hS3_zero : ∑ u ∈ Finset.univ.filter (fun u => G.degree u = d), (cliqueFreq P u - 1) =
        0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [cliqueFreq_eq_one_of_degree hno hP.toSigmaUniformCliqueCover
          (Finset.mem_filter.mp hu).2]
        rfl
      have hS2_eq : ∑ u ∈ Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u),
          (cliqueFreq P u - 1) =
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u), (cliqueFreq CL u - 1) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : u ∉ Uact := (Finset.mem_filter.mp hu).2.1
        have h0 : cliqueFreq (P \ CL) u = 0 := by
          rw [cliqueFreq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro Q hQ huQ; exact hnot (hrem_in_Uact Q hQ u huQ)
        rw [hfreq_split u, h0, Nat.add_zero]
      have hS1_eq : ∑ u ∈ Uact, (cliqueFreq P u - 1) =
          (∑ u ∈ Uact, cliqueFreq CL u) + ∑ u ∈ Uact, (cliqueFreq (P \ CL) u - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hpos : 1 ≤ cliqueFreq (P \ CL) u := by
          have := hfreq_Prem_pos ⟨u, hu⟩; rwa [hfreq_Prem ⟨u, hu⟩] at this
        rw [hfreq_split u]; omega
      rw [hP_split, hS3_zero, Nat.add_zero, hS2_eq, hS1_eq, hPrem_sum]
      dsimp only [c₀]
      omega
    exact ⟨hCL_disj, hU_nonact_freq, by omega, Prem, hPrem_part, by omega⟩
  · rintro ⟨hCL_disj, hU_nonact_freq, hc0_le, Prem, hPrem_part, hPrem_cost⟩
    -- Lift `Prem` back to `Finset V` via `Subtype.val` and take `P := CL ∪ Prem_lifted`!
    let liftSub : Finset {u : V // u ∈ Uact} → Finset V := fun Q' => Q'.image Subtype.val
    let P_rem : Finset (Finset V) := Prem.image liftSub
    have hdisj_fam : Disjoint CL P_rem := by
      rw [Finset.disjoint_left]
      intro Q hQCL hQPrem
      obtain ⟨Q', hQ'P, rfl⟩ := Finset.mem_image.mp hQPrem
      have hcard : Q'.card = d + 1 := (hPrem_part.isNClique Q' hQ'P).2
      have hne2 : 2 ≤ Q'.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Q'.card)
      have hadj := (hPrem_part.isNClique Q' hQ'P).1 ha hb hab
      exact hadj.2 (liftSub Q') hQCL ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    let P := CL ∪ P_rem
    have hP_part : IsKdEdgePartition G (d + 1) P := by
      refine ⟨?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with h1 | h2
        · exact hCL_clique Q h1
        · obtain ⟨Q', hQ'P, rfl⟩ := Finset.mem_image.mp h2
          refine ⟨?_, by rw [Finset.card_image_of_injective _ Subtype.val_injective,
            (hPrem_part.isNClique Q' hQ'P).2]⟩
          intro x hx y hy hxy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          exact ((hPrem_part.isNClique Q' hQ'P).1 ha hb (fun h => hxy (congrArg Subtype.val h))).1
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        rcases Finset.mem_union.mp hQ₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp hQ₂ with h2 | h2
        · exact hCL_disj Q₁ h1 Q₂ h2 hne
        · obtain ⟨Q₂', hQ₂'P, rfl⟩ := Finset.mem_image.mp h2
          by_contra hgt; push Not at hgt
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
          exact ((hPrem_part.isNClique Q₂' hQ₂'P).1 ha hb (fun h => hxy (congrArg Subtype.val h))).2
            Q₁ h1 ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
        · obtain ⟨Q₁', hQ₁'P, rfl⟩ := Finset.mem_image.mp h1
          by_contra hgt; push Not at hgt
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
          exact ((hPrem_part.isNClique Q₁' hQ₁'P).1 ha hb (fun h => hxy (congrArg Subtype.val h))).2
            Q₂ h2 ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩
        · obtain ⟨Q₁', hQ₁'P, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨Q₂', hQ₂'P, rfl⟩ := Finset.mem_image.mp h2
          have hne' : Q₁' ≠ Q₂' := fun h => hne (congrArg liftSub h)
          have hsub : liftSub Q₁' ∩ liftSub Q₂' = liftSub (Q₁' ∩ Q₂') := by
            ext x; simp only [Finset.mem_inter, liftSub, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
              have : a = b := Subtype.ext hba.symm
              exact ⟨a, ⟨ha, this ▸ hb⟩, rfl⟩
            · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
              exact ⟨⟨a, ha1, rfl⟩, ⟨a, ha2, rfl⟩⟩
          rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective]
          exact hPrem_part.edge_disjoint Q₁' hQ₁'P Q₂' hQ₂'P hne'
      · intro u w huw
        by_cases hCL : ∃ Q ∈ CL, u ∈ Q ∧ w ∈ Q
        · obtain ⟨Q, hQ, huQ, hwQ⟩ := hCL
          exact ⟨Q, Finset.mem_union_left _ hQ, huQ, hwQ⟩
        · push Not at hCL
          have hrem : remAdj u w := ⟨huw, fun Q hQ ⟨huQ, hwQ⟩ => hCL Q hQ huQ hwQ⟩
          have huA : u ∈ Uact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hrem⟩
          have hwA : w ∈ Uact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hrem.1.symm,
            fun Q hQ ⟨hwQ, huQ⟩ => hrem.2 Q hQ ⟨huQ, hwQ⟩⟩
          obtain ⟨Q', hQ'P, huQ', hwQ'⟩ := hPrem_part.covers_edges ⟨u, huA⟩ ⟨w, hwA⟩ hrem
          exact ⟨liftSub Q', Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q', hQ'P, rfl⟩),
            Finset.mem_image.mpr ⟨⟨u, huA⟩, huQ', rfl⟩,
            Finset.mem_image.mpr ⟨⟨w, hwA⟩, hwQ', rfl⟩⟩
    have hfreq_P : ∀ u : V, cliqueFreq P u = cliqueFreq CL u + cliqueFreq P_rem u := by
      intro u
      simp_rw [cliqueFreq_def]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj_fam)]
    have hfreq_Prem_eq : ∀ a : {u : V // u ∈ Uact}, cliqueFreq P_rem a.1 = cliqueFreq Prem a := by
      intro a
      simp_rw [cliqueFreq_def]
      refine (Finset.card_bij (fun Q' _ => liftSub Q') ?_ ?_ ?_).symm
      · intro Q' hQ'
        obtain ⟨hQ'P, haQ'⟩ := Finset.mem_filter.mp hQ'
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Q', hQ'P, rfl⟩,
          Finset.mem_image.mpr ⟨a, haQ', rfl⟩⟩
      · intro Q₁' _ Q₂' _ heq
        ext x
        have hx : x.1 ∈ liftSub Q₁' ↔ x.1 ∈ liftSub Q₂' := by rw [heq]
        simpa [liftSub, Subtype.val_injective.eq_iff] using hx
      · intro Q hQ
        obtain ⟨hQP, haQ⟩ := Finset.mem_filter.mp hQ
        obtain ⟨Q', hQ'P, rfl⟩ := Finset.mem_image.mp hQP
        obtain ⟨b, hbQ', hba⟩ := Finset.mem_image.mp haQ
        have : b = a := Subtype.ext hba
        exact ⟨Q', Finset.mem_filter.mpr ⟨hQ'P, this ▸ hbQ'⟩, rfl⟩
    have hfreq_Prem_pos : ∀ a : {u : V // u ∈ Uact}, 1 ≤ cliqueFreq Prem a := fun a => by
      obtain ⟨w, hG, hnotCL⟩ := (Finset.mem_filter.mp a.2).2
      have hwAct : w ∈ Uact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, hG.symm,
        fun Q hQ ⟨hw, ha⟩ => hnotCL Q hQ ⟨ha, hw⟩⟩
      obtain ⟨Q', hQ'P, haQ', _⟩ := hPrem_part.covers_edges a ⟨w, hwAct⟩ ⟨hG, hnotCL⟩
      exact Finset.card_pos.mpr ⟨Q', Finset.mem_filter.mpr ⟨hQ'P, haQ'⟩⟩
    have hcost_le : cliqueFamilyCost P ≤ k := by
      let S1 := Uact
      let S2 := Finset.univ.filter (fun u => u ∉ Uact ∧ d < G.degree u)
      let S3 := Finset.univ.filter (fun u => G.degree u = d)
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2.1 h1
      have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun u h1 h3 => by
        have := hUact_high u h1; have := (Finset.mem_filter.mp h3).2; omega
      have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun u h2 h3 => by
        have := (Finset.mem_filter.mp h2).2.2; have := (Finset.mem_filter.mp h3).2; omega
      have hunion : S1 ∪ S2 ∪ S3 = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S1, S2, S3,
          Finset.mem_filter, true_and]
        by_cases hu : u ∈ Uact
        · exact Or.inl (Or.inl hu)
        · by_cases hdeg : d < G.degree u
          · exact Or.inl (Or.inr ⟨hu, hdeg⟩)
          · right; have := hmin u; omega
      have hP_split : cliqueFamilyCost P =
          (∑ u ∈ S1, (cliqueFreq P u - 1)) +
          (∑ u ∈ S2, (cliqueFreq P u - 1)) +
          (∑ u ∈ S3, (cliqueFreq P u - 1)) := by
        simp_rw [cliqueFamilyCost_def]
        rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.sum_union hd12]
      have hS3_zero : ∑ u ∈ S3, (cliqueFreq P u - 1) = 0 := Finset.sum_eq_zero fun u hu => by
        rw [cliqueFreq_eq_one_of_degree hno hP_part.toSigmaUniformCliqueCover
          (Finset.mem_filter.mp hu).2]
        rfl
      have hS2_eq : ∑ u ∈ S2, (cliqueFreq P u - 1) = ∑ u ∈ S2, (cliqueFreq CL u - 1) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : u ∉ Uact := (Finset.mem_filter.mp hu).2.1
        have h0 : cliqueFreq P_rem u = 0 := by
          rw [cliqueFreq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro Q hQ huQ
          obtain ⟨Q', _, rfl⟩ := Finset.mem_image.mp hQ
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huQ
          exact hnot a.2
        rw [hfreq_P u, h0, Nat.add_zero]
      have hS1_eq : ∑ u ∈ S1, (cliqueFreq P u - 1) =
          (∑ u ∈ S1, cliqueFreq CL u) + cliqueFamilyCost Prem := by
        have hPrem_sum : cliqueFamilyCost Prem = ∑ u ∈ S1, (cliqueFreq P_rem u - 1) := by
          simp_rw [cliqueFamilyCost_def]
          rw [← Finset.sum_coe_sort S1]
          refine Finset.sum_congr rfl fun a _ => by rw [hfreq_Prem_eq a]
        rw [hPrem_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hpos : 1 ≤ cliqueFreq P_rem u := by
          have := hfreq_Prem_pos ⟨u, hu⟩; rwa [← hfreq_Prem_eq ⟨u, hu⟩] at this
        rw [hfreq_P u]; omega
      rw [hP_split, hS3_zero, Nat.add_zero, hS2_eq, hS1_eq]
      dsimp only [c₀, S1, S2] at hc0_le hPrem_cost ⊢
      omega
    exact ⟨P, hP_part, hcost_le⟩

/-- **Repaired Case 2 (`UCIVS`) core size bound**: If `1 ≤ d < k`, `|U| ≤ k`, and
`cliqueFamilyCost (forcedCliques G d) ≤ k`, then the set `V_core` of vertices NOT belonging to a
pure-`L` `K_{d+1}` component has size at most `2 * k ^ 2 - k`. -/
theorem ucivs_core_card_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hmin : ∀ v : V, d ≤ G.degree v)
    (hU_card : (Finset.univ.filter fun v : V => d < G.degree v).card ≤ k)
    (hCL_cost : cliqueFamilyCost (forcedCliques G d) ≤ k) :
    let Vcore := Finset.univ.filter fun v : V =>
      d < G.degree v ∨ ∃ u ∈ closedNbhd G v, d < G.degree u
    Vcore.card ≤ 2 * k * k - k := by
  classical
  intro Vcore
  let U := Finset.univ.filter fun v : V => d < G.degree v
  let CL := forcedCliques G d
  let Ctouch := CL.filter fun Q => (Q ∩ U).Nonempty
  have hfreq_sum : ∑ u ∈ U, cliqueFreq CL u ≤ 2 * k := by
    have h1 : ∑ u ∈ U, cliqueFreq CL u ≤
        (∑ u ∈ U, (cliqueFreq CL u - 1)) + U.card := by
      have hcard : U.card = ∑ _u ∈ U, (1 : ℕ) := by simp
      rw [hcard, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => by omega
    have h2 : ∑ u ∈ U, (cliqueFreq CL u - 1) ≤ cliqueFamilyCost CL :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    dsimp only [U, CL] at h1 h2 ⊢
    omega
  have hCtouch_card : Ctouch.card ≤ 2 * k := by
    have h1 : Ctouch.card ≤ ∑ Q ∈ Ctouch, (Q ∩ U).card := by
      calc Ctouch.card = ∑ _Q ∈ Ctouch, 1 := by simp
        _ ≤ ∑ Q ∈ Ctouch, (Q ∩ U).card :=
          Finset.sum_le_sum fun Q hQ => Finset.card_pos.mpr (Finset.mem_filter.mp hQ).2
    have h2 : ∑ Q ∈ Ctouch, (Q ∩ U).card ≤ ∑ u ∈ U, cliqueFreq CL u := by
      have hswap : ∑ Q ∈ Ctouch, (Q ∩ U).card =
          ∑ u ∈ U, (Ctouch.filter fun Q => u ∈ Q).card := by
        simp_rw [Finset.card_filter]
        have : ∀ Q ∈ Ctouch, (Q ∩ U).card = ∑ u ∈ U, if u ∈ Q then 1 else 0 := by
          intro Q _
          rw [← Finset.card_filter]
          congr 1; ext u; simp [and_comm]
        rw [Finset.sum_congr rfl this, Finset.sum_comm]
      rw [hswap]
      exact Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset _ _))
    omega
  have hsub : Vcore ⊆ U ∪ Ctouch.biUnion (fun Q => Q \ U) := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with hgt | ⟨u, huNb, huGt⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    · by_cases hvU : d < G.degree v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩)
      · have hvEq : G.degree v = d := by have := hmin v; omega
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨closedNbhd G v, ?_, ?_⟩)
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvEq⟩, rfl⟩,
             ⟨u, Finset.mem_inter.mpr ⟨huNb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huGt⟩⟩⟩⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
            fun h => hvU (Finset.mem_filter.mp h).2⟩
  have hbi : (Ctouch.biUnion fun Q => Q \ U).card ≤ Ctouch.card * d := by
    calc (Ctouch.biUnion fun Q => Q \ U).card
        ≤ ∑ Q ∈ Ctouch, (Q \ U).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ Ctouch, d := Finset.sum_le_sum fun Q hQ => by
          obtain ⟨hQCL, ⟨u, hu⟩⟩ := Finset.mem_filter.mp hQ
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQCL
          have hcardQ : (closedNbhd G v).card = d + 1 := by
            rw [card_closedNbhd, (Finset.mem_filter.mp hv).2]
          have hsub' : closedNbhd G v \ U ⊆ (closedNbhd G v).erase u := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2
              (h ▸ (Finset.mem_inter.mp hu).2), (Finset.mem_sdiff.mp hx).1⟩
          have hle := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hu).1, hcardQ] at hle
          omega
      _ = Ctouch.card * d := by simp
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : Ctouch.card * d ≤ (2 * k) * (k - 1) :=
    Nat.mul_le_mul hCtouch_card (by omega)
  have h3 : k + 2 * k * (k - 1) = 2 * k * k - k := by
    have : 1 ≤ k := by omega
    zify [this, show k ≤ 2 * k * k by nlinarith]
    ring
  dsimp only [U] at h1 hbi
  omega

/-- Adding `t` disjoint copies of `K_{d+1}` (`d ≥ 1`, `t * (d + 1) ≥ k + 1`) to an
isolated-vertex-free graph `H` turns `(H, k)`'s fixed-size `(d + 1)` cover/partition problem into
an unconditional `UCEVS` / `UCIVS` instance. -/
theorem disjoint_union_cliques_ucevs_iff {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {d t k : ℕ} (hd : 1 ≤ d) (ht : k + 1 ≤ t * (d + 1))
    (hnoH : ∀ v : V, ∃ w : V, H.Adj v w) :
    let K : SimpleGraph (Fin t × Fin (d + 1)) :=
      { Adj := fun a b => a.1 = b.1 ∧ a.2 ≠ b.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩ }
    let G' : SimpleGraph (V ⊕ (Fin t × Fin (d + 1))) :=
      { Adj := fun a b =>
          match a, b with
          | Sum.inl x, Sum.inl y => H.Adj x y
          | Sum.inr x, Sum.inr y => K.Adj x y
          | _, _ => False
        symm := ⟨fun a b h => by
          rcases a with x | x <;> rcases b with y | y
          · exact h.symm
          · exact False.elim h
          · exact False.elim h
          · exact h.symm⟩
        loopless := ⟨fun a => by rcases a with x | x <;> simp⟩ }
    HasExclusiveSplitSeqTo G' k IsUniformClusterGraph ↔
      ∃ P : Finset (Finset V), IsKdEdgePartition H (d + 1) P ∧ cliqueFamilyCost P ≤ k := by
  classical
  intro K G'
  have hnoK : ∀ a : Fin t × Fin (d + 1), ∃ b : Fin t × Fin (d + 1), K.Adj a b := fun ⟨i, j⟩ => by
    by_cases hj : j.val = 0
    · exact ⟨⟨i, ⟨1, by omega⟩⟩, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨i, ⟨0, by omega⟩⟩, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hno' : ∀ a : V ⊕ (Fin t × Fin (d + 1)), ∃ b, G'.Adj a b := fun a => by
    cases a with
    | inl v => obtain ⟨w, h⟩ := hnoH v; exact ⟨Sum.inl w, h⟩
    | inr x => obtain ⟨y, h⟩ := hnoK x; exact ⟨Sum.inr y, h⟩
  rw [ucevs_iff_weightedKdEdgePartition hno']
  -- Each gadget clique `C_i = {Sum.inr (i, j) | j}` is a connected component of size `d + 1`
  let gadgetCl : Fin t → Finset (V ⊕ (Fin t × Fin (d + 1))) :=
    fun i => Finset.univ.image fun j : Fin (d + 1) => Sum.inr (i, j)
  have hdegK : ∀ i : Fin t, ∀ j : Fin (d + 1), G'.degree (Sum.inr (i, j)) = d := by
    intro i j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G'.neighborFinset (Sum.inr (i, j)) = (gadgetCl i).erase (Sum.inr (i, j)) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, gadgetCl, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases z with
      | inl _ => simp [G']
      | inr p =>
        rcases p with ⟨i', j'⟩
        simp only [G', K, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨_, hj⟩ => h2 hj.symm, j', h1, rfl⟩
        · rintro ⟨h1, j'', hi, hj⟩
          subst hi; subst hj
          exact ⟨rfl, fun h => h1 ⟨rfl, h.symm⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩),
      Finset.card_image_of_injective _ (fun a b h => by
        injection h with h; exact congrArg Prod.snd h),
      Finset.card_univ, Fintype.card_fin]
    omega
  constructor
  · rintro ⟨s, P', hP', hcost'⟩
    -- At least one gadget vertex has `freq = 1` (since `t * (d + 1) ≥ k + 1`), forcing `s = d + 1`
    let Gverts : Finset (V ⊕ (Fin t × Fin (d + 1))) := Finset.univ.image Sum.inr
    have hGcard : Gverts.card = t * (d + 1) := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hex1 : ∃ x ∈ Gverts, cliqueFreq P' x = 1 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ x ∈ Gverts, 2 ≤ cliqueFreq P' x := fun x hx => by
        have hpos := cliqueFreq_pos_of_no_isolated hno' hP'.toSigmaUniformCliqueCover x
        have hne1 := hall x hx
        omega
      have h1 : Gverts.card ≤ ∑ x ∈ Gverts, (cliqueFreq P' x - 1) := by
        calc Gverts.card = ∑ _x ∈ Gverts, 1 := by simp
          _ ≤ ∑ x ∈ Gverts, (cliqueFreq P' x - 1) := Finset.sum_le_sum fun x hx => by
            have := hge2 x hx; omega
      have h2 : ∑ x ∈ Gverts, (cliqueFreq P' x - 1) ≤ cliqueFamilyCost P' :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    obtain ⟨x₀, hx₀, hfx₀⟩ := hex1
    obtain ⟨⟨i₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp hx₀
    have hs_eq : s = d + 1 := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hfx₀
      have hQmem : Q ∈ P'.filter (fun X => Sum.inr (i₀, j₀) ∈ X) := by
        rw [hQ]; exact Finset.mem_singleton_self Q
      have hQP : Q ∈ P' := (Finset.mem_filter.mp hQmem).1
      have hxQ : Sum.inr (i₀, j₀) ∈ Q := (Finset.mem_filter.mp hQmem).2
      have hNb : closedNbhd G' (Sum.inr (i₀, j₀)) = Q := by
        refine Finset.Subset.antisymm ?_ (clique_subset_closedNbhd (hP'.isNClique Q hQP).1 hxQ)
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hxQ
        · obtain ⟨Q', hQ'P, hxQ', huQ'⟩ := hP'.covers_edges _ u
            ((SimpleGraph.mem_neighborFinset G' _ u).mp hu')
          have hmem' : Q' ∈ P'.filter (fun X => Sum.inr (i₀, j₀) ∈ X) :=
            Finset.mem_filter.mpr ⟨hQ'P, hxQ'⟩
          rw [hQ, Finset.mem_singleton] at hmem'
          exact hmem' ▸ huQ'
      rw [← (hP'.isNClique Q hQP).2, ← hNb, card_closedNbhd, hdegK i₀ j₀]
    subst hs_eq
    -- Every clique in `P'` is either entirely in `Sum.inl` or entirely in `Sum.inr`
    let inlCliques := P'.filter fun Q => ∀ z ∈ Q, ∃ v : V, z = Sum.inl v
    let proj : Finset (V ⊕ (Fin t × Fin (d + 1))) → Finset V :=
      fun Q => Finset.univ.filter fun v => Sum.inl v ∈ Q
    let P : Finset (Finset V) := inlCliques.image proj
    have hQ_pure : ∀ Q ∈ P', (∀ z ∈ Q, ∃ v : V, z = Sum.inl v) ∨
        (∀ z ∈ Q, ∃ p, z = Sum.inr p) := by
      intro Q hQP
      by_cases hex : ∃ z ∈ Q, ∃ v : V, z = Sum.inl v
      · left
        obtain ⟨z₀, hz₀, v₀, rfl⟩ := hex
        intro z hz
        by_cases heq : z = Sum.inl v₀
        · exact ⟨v₀, heq⟩
        · have hadj := (hP'.isNClique Q hQP).1 hz₀ hz (Ne.symm heq)
          cases z with
          | inl v => exact ⟨v, rfl⟩
          | inr _ => exact False.elim hadj
      · right
        push Not at hex
        intro z hz
        cases z with
        | inl v => exact False.elim (hex (Sum.inl v) hz v rfl)
        | inr p => exact ⟨p, rfl⟩
    have hproj_card : ∀ Q ∈ inlCliques, (proj Q).card = Q.card := fun Q hQ => by
      have hpure := (Finset.mem_filter.mp hQ).2
      refine Finset.card_bij (fun v _ => Sum.inl v) (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Sum.inl_injective h) ?_
      intro z hz
      obtain ⟨v, rfl⟩ := hpure z hz
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    have hproj_inj : Set.InjOn proj (inlCliques : Set _) := by
      intro Q₁ h₁ Q₂ h₂ heq
      ext z
      constructor <;> intro hz
      · obtain ⟨v, rfl⟩ := (Finset.mem_filter.mp h₁).2 z hz
        have h1 : v ∈ proj Q₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [heq] at h1; exact (Finset.mem_filter.mp h1).2
      · obtain ⟨v, rfl⟩ := (Finset.mem_filter.mp h₂).2 z hz
        have h2 : v ∈ proj Q₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [← heq] at h2; exact (Finset.mem_filter.mp h2).2
    refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Q hQ
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      have hQ'P := (Finset.mem_filter.mp hQ').1
      refine ⟨?_, by rw [hproj_card Q' hQ', (hP'.isNClique Q' hQ'P).2]⟩
      intro u hu v hv huv
      exact (hP'.isNClique Q' hQ'P).1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        (fun h => huv (Sum.inl_injective h))
    · intro Q₁ h₁ Q₂ h₂ hne
      obtain ⟨Q₁', h₁', rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨Q₂', h₂', rfl⟩ := Finset.mem_image.mp h₂
      have hne' : Q₁' ≠ Q₂' := fun h => hne (congrArg proj h)
      have hle : (proj Q₁' ∩ proj Q₂').card ≤ (Q₁' ∩ Q₂').card := by
        have hinj : (proj Q₁' ∩ proj Q₂').card =
            ((proj Q₁' ∩ proj Q₂').image (Sum.inl : V → V ⊕ (Fin t × Fin (d + 1)))).card :=
          (Finset.card_image_of_injective _ Sum.inl_injective).symm
        rw [hinj]
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
      exact hle.trans (hP'.edge_disjoint Q₁' (Finset.mem_filter.mp h₁').1
        Q₂' (Finset.mem_filter.mp h₂').1 hne')
    · intro u v huv
      obtain ⟨Q', hQ'P, huQ', hvQ'⟩ := hP'.covers_edges (Sum.inl u) (Sum.inl v) huv
      have hpure : ∀ z ∈ Q', ∃ w : V, z = Sum.inl w := by
        rcases hQ_pure Q' hQ'P with h | h
        · exact h
        · obtain ⟨p, hp⟩ := h (Sum.inl u) huQ'; cases hp
      exact ⟨proj Q', Finset.mem_image.mpr ⟨Q', Finset.mem_filter.mpr ⟨hQ'P, hpure⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huQ'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ'⟩⟩
    · have hfreq_le : ∀ v : V, cliqueFreq P v ≤ cliqueFreq P' (Sum.inl v) := by
        intro v
        simp_rw [cliqueFreq_def]
        have hsub : P.filter (fun Q => v ∈ Q) ⊆
            (P'.filter (fun Q' => Sum.inl v ∈ Q')).image proj := by
          intro Q hQ
          obtain ⟨hQP, hvQ⟩ := Finset.mem_filter.mp hQ
          obtain ⟨Q', hQ'in, rfl⟩ := Finset.mem_image.mp hQP
          exact Finset.mem_image.mpr ⟨Q', Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hQ'in).1, (Finset.mem_filter.mp hvQ).2⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      calc cliqueFamilyCost P = ∑ v : V, (cliqueFreq P v - 1) := rfl
        _ ≤ ∑ v : V, (cliqueFreq P' (Sum.inl v) - 1) :=
          Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (hfreq_le v) 1
        _ ≤ ∑ z : V ⊕ (Fin t × Fin (d + 1)), (cliqueFreq P' z - 1) := by
          rw [Fintype.sum_sum_type]; exact Nat.le_add_right _ _
        _ ≤ k := hcost'
  · rintro ⟨P, hP, hcost⟩
    let P_inl : Finset (Finset (V ⊕ (Fin t × Fin (d + 1)))) := P.image (fun Q => Q.image Sum.inl)
    let P_inr : Finset (Finset (V ⊕ (Fin t × Fin (d + 1)))) := Finset.univ.image gadgetCl
    let P' := P_inl ∪ P_inr
    refine ⟨d + 1, P', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Q' hQ'
      rcases Finset.mem_union.mp hQ' with h1 | h2
      · obtain ⟨Q, hQP, rfl⟩ := Finset.mem_image.mp h1
        refine ⟨?_, by rw [Finset.card_image_of_injective _ Sum.inl_injective,
          (hP.isNClique Q hQP).2]⟩
        intro a ha b hb hab
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        exact (hP.isNClique Q hQP).1 hu hv (fun h => hab (congrArg Sum.inl h))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
          exact ⟨rfl, fun h => hab (congrArg (fun j => Sum.inr (i, j)) h)⟩
        · rw [Finset.card_image_of_injective _ (fun a b h => by
            injection h with h; exact congrArg Prod.snd h), Finset.card_univ, Fintype.card_fin]
    · intro Q₁' h₁ Q₂' h₂ hne
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp h₂ with h2 | h2
      · obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp h2
        have hne' : Q₁ ≠ Q₂ := fun h => hne (congrArg (Finset.image Sum.inl) h)
        let inlF : V → V ⊕ (Fin t × Fin (d + 1)) := Sum.inl
        have heq : Q₁.image inlF ∩ Q₂.image inlF = (Q₁ ∩ Q₂).image inlF := by
          ext z; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
            exact ⟨u, ⟨hu, Sum.inl_injective huv ▸ hv⟩, rfl⟩
          · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨⟨u, hu1, rfl⟩, ⟨u, hu2, rfl⟩⟩
        rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
        exact hP.edge_disjoint Q₁ hQ₁ Q₂ hQ₂ hne'
      · obtain ⟨Q₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hempty : Q₁.image Sum.inl ∩ gadgetCl i₂ = ∅ := by
          ext z; cases z <;> simp [gadgetCl]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le 1
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨Q₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hempty : gadgetCl i₁ ∩ Q₂.image Sum.inl = ∅ := by
          ext z; cases z <;> simp [gadgetCl]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le 1
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hne' : i₁ ≠ i₂ := fun h => hne (congrArg gadgetCl h)
        have hempty : gadgetCl i₁ ∩ gadgetCl i₂ = ∅ := by
          ext z; simp only [Finset.mem_inter, gadgetCl, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨j₁, rfl⟩, ⟨j₂, h⟩⟩
          exact hne' (congrArg Prod.fst (Sum.inr_injective h)).symm
        rw [hempty, Finset.card_empty]; exact Nat.zero_le 1
    · intro a b hab
      rcases a with u | ⟨i₁, j₁⟩ <;> rcases b with v | ⟨i₂, j₂⟩
      · obtain ⟨Q, hQP, huQ, hvQ⟩ := hP.covers_edges u v hab
        exact ⟨Q.image Sum.inl, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q, hQP, rfl⟩),
          Finset.mem_image.mpr ⟨u, huQ, rfl⟩, Finset.mem_image.mpr ⟨v, hvQ, rfl⟩⟩
      · exact False.elim hab
      · exact False.elim hab
      · obtain ⟨rfl, _⟩ := hab
        exact ⟨gadgetCl i₁, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _,
          rfl⟩), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩
    · simp_rw [cliqueFamilyCost_def]
      rw [Fintype.sum_sum_type]
      have hright : ∑ p : Fin t × Fin (d + 1), (cliqueFreq P' (Sum.inr p) - 1) = 0 := by
        refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
        have hflt : P'.filter (fun Q => Sum.inr (i, j) ∈ Q) = {gadgetCl i} := by
          ext Q
          simp only [Finset.mem_filter, Finset.mem_singleton, P', Finset.mem_union, P_inl, P_inr,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, _, rfl⟩ | ⟨i', rfl⟩, hmem⟩
            · simp at hmem
            · obtain ⟨j', _, h⟩ := Finset.mem_image.mp hmem
              have : i' = i := congrArg Prod.fst (Sum.inr_injective h)
              rw [this]
          · rintro rfl
            exact ⟨Or.inr ⟨i, rfl⟩, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        rw [cliqueFreq_def, hflt, Finset.card_singleton]; rfl
      have hleft : ∀ v : V, cliqueFreq P' (Sum.inl v) = cliqueFreq P v := fun v => by
        simp_rw [cliqueFreq_def]
        refine (Finset.card_bij (fun Q _ => Q.image Sum.inl) ?_ ?_ ?_).symm
        · intro Q hQ
          obtain ⟨hQP, hvQ⟩ := Finset.mem_filter.mp hQ
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q, hQP, rfl⟩),
            Finset.mem_image.mpr ⟨v, hvQ, rfl⟩⟩
        · intro Q₁ _ Q₂ _ heq
          ext x
          let inlF : V → V ⊕ (Fin t × Fin (d + 1)) := Sum.inl
          have : inlF x ∈ Q₁.image inlF ↔ inlF x ∈ Q₂.image inlF := by rw [heq]
          simpa [inlF, Sum.inl_injective.eq_iff] using this
        · intro Q' hQ'
          obtain ⟨hQ'P, hvQ'⟩ := Finset.mem_filter.mp hQ'
          rcases Finset.mem_union.mp hQ'P with h1 | h2
          · obtain ⟨Q, hQP, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨u, huQ, huv⟩ := Finset.mem_image.mp hvQ'
            exact ⟨Q, Finset.mem_filter.mpr ⟨hQP, Sum.inl_injective huv ▸ huQ⟩, rfl⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
            simp [gadgetCl] at hvQ'
      rw [hright, Nat.add_zero]
      simp_rw [hleft]
      exact hcost

/-- Same gadget equivalence for `UCIVS` (Sigma `(d + 1)`-clique cover). -/
theorem disjoint_union_cliques_ucivs_iff {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {d t k : ℕ} (hd : 1 ≤ d) (ht : k + 1 ≤ t * (d + 1))
    (hnoH : ∀ v : V, ∃ w : V, H.Adj v w) :
    let K : SimpleGraph (Fin t × Fin (d + 1)) :=
      { Adj := fun a b => a.1 = b.1 ∧ a.2 ≠ b.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩ }
    let G' : SimpleGraph (V ⊕ (Fin t × Fin (d + 1))) :=
      { Adj := fun a b =>
          match a, b with
          | Sum.inl x, Sum.inl y => H.Adj x y
          | Sum.inr x, Sum.inr y => K.Adj x y
          | _, _ => False
        symm := ⟨fun a b h => by
          rcases a with x | x <;> rcases b with y | y
          · exact h.symm
          · exact False.elim h
          · exact False.elim h
          · exact h.symm⟩
        loopless := ⟨fun a => by rcases a with x | x <;> simp⟩ }
    HasInclusiveSplitSeqTo G' k IsUniformClusterGraph ↔
      ∃ C : Finset (Finset V), IsSigmaUniformCliqueCover H (d + 1) C ∧ cliqueFamilyCost C ≤ k := by
  classical
  intro K G'
  have hnoK : ∀ a : Fin t × Fin (d + 1), ∃ b : Fin t × Fin (d + 1), K.Adj a b := fun ⟨i, j⟩ => by
    by_cases hj : j.val = 0
    · exact ⟨⟨i, ⟨1, by omega⟩⟩, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨i, ⟨0, by omega⟩⟩, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hno' : ∀ a : V ⊕ (Fin t × Fin (d + 1)), ∃ b, G'.Adj a b := fun a => by
    cases a with
    | inl v => obtain ⟨w, h⟩ := hnoH v; exact ⟨Sum.inl w, h⟩
    | inr x => obtain ⟨y, h⟩ := hnoK x; exact ⟨Sum.inr y, h⟩
  rw [ucivs_iff_sigmaUniformCliqueCover_cost hno']
  let gadgetCl : Fin t → Finset (V ⊕ (Fin t × Fin (d + 1))) :=
    fun i => Finset.univ.image fun j : Fin (d + 1) => Sum.inr (i, j)
  have hdegK : ∀ i : Fin t, ∀ j : Fin (d + 1), G'.degree (Sum.inr (i, j)) = d := by
    intro i j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G'.neighborFinset (Sum.inr (i, j)) = (gadgetCl i).erase (Sum.inr (i, j)) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, gadgetCl, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases z with
      | inl _ => simp [G']
      | inr p =>
        rcases p with ⟨i', j'⟩
        simp only [G', K, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨_, hj⟩ => h2 hj.symm, j', h1, rfl⟩
        · rintro ⟨h1, j'', hi, hj⟩
          subst hi; subst hj
          exact ⟨rfl, fun h => h1 ⟨rfl, h.symm⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩),
      Finset.card_image_of_injective _ (fun a b h => by
        injection h with h; exact congrArg Prod.snd h),
      Finset.card_univ, Fintype.card_fin]
    omega
  constructor
  · rintro ⟨s, C', hC', hcost'⟩
    let Gverts : Finset (V ⊕ (Fin t × Fin (d + 1))) := Finset.univ.image Sum.inr
    have hGcard : Gverts.card = t * (d + 1) := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hex1 : ∃ x ∈ Gverts, cliqueFreq C' x = 1 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ x ∈ Gverts, 2 ≤ cliqueFreq C' x := fun x hx => by
        have hpos := cliqueFreq_pos_of_no_isolated hno' hC' x
        have hne1 := hall x hx
        omega
      have h1 : Gverts.card ≤ ∑ x ∈ Gverts, (cliqueFreq C' x - 1) := by
        calc Gverts.card = ∑ _x ∈ Gverts, 1 := by simp
          _ ≤ ∑ x ∈ Gverts, (cliqueFreq C' x - 1) := Finset.sum_le_sum fun x hx => by
            have := hge2 x hx; omega
      have h2 : ∑ x ∈ Gverts, (cliqueFreq C' x - 1) ≤ cliqueFamilyCost C' :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    obtain ⟨x₀, hx₀, hfx₀⟩ := hex1
    obtain ⟨⟨i₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp hx₀
    have hs_eq : s = d + 1 := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hfx₀
      have hQmem : Q ∈ C'.filter (fun X => Sum.inr (i₀, j₀) ∈ X) := by
        rw [hQ]; exact Finset.mem_singleton_self Q
      have hQC : Q ∈ C' := (Finset.mem_filter.mp hQmem).1
      have hxQ : Sum.inr (i₀, j₀) ∈ Q := (Finset.mem_filter.mp hQmem).2
      have hNb : closedNbhd G' (Sum.inr (i₀, j₀)) = Q := by
        refine Finset.Subset.antisymm ?_ (clique_subset_closedNbhd (hC'.isNClique Q hQC).1 hxQ)
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hxQ
        · obtain ⟨Q', hQ'C, hxQ', huQ'⟩ := hC'.covers_edges _ u
            ((SimpleGraph.mem_neighborFinset G' _ u).mp hu')
          have hmem' : Q' ∈ C'.filter (fun X => Sum.inr (i₀, j₀) ∈ X) :=
            Finset.mem_filter.mpr ⟨hQ'C, hxQ'⟩
          rw [hQ, Finset.mem_singleton] at hmem'
          exact hmem' ▸ huQ'
      rw [← (hC'.isNClique Q hQC).2, ← hNb, card_closedNbhd, hdegK i₀ j₀]
    subst hs_eq
    let inlCliques := C'.filter fun Q => ∀ z ∈ Q, ∃ v : V, z = Sum.inl v
    let proj : Finset (V ⊕ (Fin t × Fin (d + 1))) → Finset V :=
      fun Q => Finset.univ.filter fun v => Sum.inl v ∈ Q
    let C : Finset (Finset V) := inlCliques.image proj
    have hQ_pure : ∀ Q ∈ C', (∀ z ∈ Q, ∃ v : V, z = Sum.inl v) ∨
        (∀ z ∈ Q, ∃ p, z = Sum.inr p) := by
      intro Q hQC
      by_cases hex : ∃ z ∈ Q, ∃ v : V, z = Sum.inl v
      · left
        obtain ⟨z₀, hz₀, v₀, rfl⟩ := hex
        intro z hz
        by_cases heq : z = Sum.inl v₀
        · exact ⟨v₀, heq⟩
        · have hadj := (hC'.isNClique Q hQC).1 hz₀ hz (Ne.symm heq)
          cases z with
          | inl v => exact ⟨v, rfl⟩
          | inr _ => exact False.elim hadj
      · right
        push Not at hex
        intro z hz
        cases z with
        | inl v => exact False.elim (hex (Sum.inl v) hz v rfl)
        | inr p => exact ⟨p, rfl⟩
    have hproj_card : ∀ Q ∈ inlCliques, (proj Q).card = Q.card := fun Q hQ => by
      have hpure := (Finset.mem_filter.mp hQ).2
      refine Finset.card_bij (fun v _ => Sum.inl v) (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Sum.inl_injective h) ?_
      intro z hz
      obtain ⟨v, rfl⟩ := hpure z hz
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    refine ⟨C, ⟨?_, ?_⟩, ?_⟩
    · intro Q hQ
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
      have hQ'C := (Finset.mem_filter.mp hQ').1
      refine ⟨?_, by rw [hproj_card Q' hQ', (hC'.isNClique Q' hQ'C).2]⟩
      intro u hu v hv huv
      exact (hC'.isNClique Q' hQ'C).1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        (fun h => huv (Sum.inl_injective h))
    · intro u v huv
      obtain ⟨Q', hQ'C, huQ', hvQ'⟩ := hC'.covers_edges (Sum.inl u) (Sum.inl v) huv
      have hpure : ∀ z ∈ Q', ∃ w : V, z = Sum.inl w := by
        rcases hQ_pure Q' hQ'C with h | h
        · exact h
        · obtain ⟨p, hp⟩ := h (Sum.inl u) huQ'; cases hp
      exact ⟨proj Q', Finset.mem_image.mpr ⟨Q', Finset.mem_filter.mpr ⟨hQ'C, hpure⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huQ'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ'⟩⟩
    · have hfreq_le : ∀ v : V, cliqueFreq C v ≤ cliqueFreq C' (Sum.inl v) := by
        intro v
        simp_rw [cliqueFreq_def]
        have hsub : C.filter (fun Q => v ∈ Q) ⊆
            (C'.filter (fun Q' => Sum.inl v ∈ Q')).image proj := by
          intro Q hQ
          obtain ⟨hQC, hvQ⟩ := Finset.mem_filter.mp hQ
          obtain ⟨Q', hQ'in, rfl⟩ := Finset.mem_image.mp hQC
          exact Finset.mem_image.mpr ⟨Q', Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hQ'in).1, (Finset.mem_filter.mp hvQ).2⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      calc cliqueFamilyCost C = ∑ v : V, (cliqueFreq C v - 1) := rfl
        _ ≤ ∑ v : V, (cliqueFreq C' (Sum.inl v) - 1) :=
          Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (hfreq_le v) 1
        _ ≤ ∑ z : V ⊕ (Fin t × Fin (d + 1)), (cliqueFreq C' z - 1) := by
          rw [Fintype.sum_sum_type]; exact Nat.le_add_right _ _
        _ ≤ k := hcost'
  · rintro ⟨C, hC, hcost⟩
    let C_inl : Finset (Finset (V ⊕ (Fin t × Fin (d + 1)))) := C.image (fun Q => Q.image Sum.inl)
    let C_inr : Finset (Finset (V ⊕ (Fin t × Fin (d + 1)))) := Finset.univ.image gadgetCl
    let C' := C_inl ∪ C_inr
    refine ⟨d + 1, C', ⟨?_, ?_⟩, ?_⟩
    · intro Q' hQ'
      rcases Finset.mem_union.mp hQ' with h1 | h2
      · obtain ⟨Q, hQC, rfl⟩ := Finset.mem_image.mp h1
        refine ⟨?_, by rw [Finset.card_image_of_injective _ Sum.inl_injective,
          (hC.isNClique Q hQC).2]⟩
        intro a ha b hb hab
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        exact (hC.isNClique Q hQC).1 hu hv (fun h => hab (congrArg Sum.inl h))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
          exact ⟨rfl, fun h => hab (congrArg (fun j => Sum.inr (i, j)) h)⟩
        · rw [Finset.card_image_of_injective _ (fun a b h => by
            injection h with h; exact congrArg Prod.snd h), Finset.card_univ, Fintype.card_fin]
    · intro a b hab
      rcases a with u | ⟨i₁, j₁⟩ <;> rcases b with v | ⟨i₂, j₂⟩
      · obtain ⟨Q, hQC, huQ, hvQ⟩ := hC.covers_edges u v hab
        exact ⟨Q.image Sum.inl, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q, hQC, rfl⟩),
          Finset.mem_image.mpr ⟨u, huQ, rfl⟩, Finset.mem_image.mpr ⟨v, hvQ, rfl⟩⟩
      · exact False.elim hab
      · exact False.elim hab
      · obtain ⟨rfl, _⟩ := hab
        exact ⟨gadgetCl i₁, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _,
          rfl⟩), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩
    · simp_rw [cliqueFamilyCost_def]
      rw [Fintype.sum_sum_type]
      have hright : ∑ p : Fin t × Fin (d + 1), (cliqueFreq C' (Sum.inr p) - 1) = 0 := by
        refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
        have hflt : C'.filter (fun Q => Sum.inr (i, j) ∈ Q) = {gadgetCl i} := by
          ext Q
          simp only [Finset.mem_filter, Finset.mem_singleton, C', Finset.mem_union, C_inl, C_inr,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, _, rfl⟩ | ⟨i', rfl⟩, hmem⟩
            · simp at hmem
            · obtain ⟨j', _, h⟩ := Finset.mem_image.mp hmem
              have : i' = i := congrArg Prod.fst (Sum.inr_injective h)
              rw [this]
          · rintro rfl
            exact ⟨Or.inr ⟨i, rfl⟩, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        rw [cliqueFreq_def, hflt, Finset.card_singleton]; rfl
      have hleft : ∀ v : V, cliqueFreq C' (Sum.inl v) = cliqueFreq C v := fun v => by
        simp_rw [cliqueFreq_def]
        refine (Finset.card_bij (fun Q _ => Q.image Sum.inl) ?_ ?_ ?_).symm
        · intro Q hQ
          obtain ⟨hQC, hvQ⟩ := Finset.mem_filter.mp hQ
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q, hQC, rfl⟩),
            Finset.mem_image.mpr ⟨v, hvQ, rfl⟩⟩
        · intro Q₁ _ Q₂ _ heq
          ext x
          let inlF : V → V ⊕ (Fin t × Fin (d + 1)) := Sum.inl
          have : inlF x ∈ Q₁.image inlF ↔ inlF x ∈ Q₂.image inlF := by rw [heq]
          simpa [inlF, Sum.inl_injective.eq_iff] using this
        · intro Q' hQ'
          obtain ⟨hQ'C, hvQ'⟩ := Finset.mem_filter.mp hQ'
          rcases Finset.mem_union.mp hQ'C with h1 | h2
          · obtain ⟨Q, hQC, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨u, huQ, huv⟩ := Finset.mem_image.mp hvQ'
            exact ⟨Q, Finset.mem_filter.mpr ⟨hQC, Sum.inl_injective huv ▸ huQ⟩, rfl⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
            simp [gadgetCl] at hvQ'
      rw [hright, Nat.add_zero]
      simp_rw [hleft]
      exact hcost

/-- **Repaired Case 2 (`UCIVS`) core decomposition**: When `1 ≤ d`, `∀ v, d ≤ G.degree v`, and
every degree-`d` vertex has a `(d + 1)`-clique closed neighborhood, the vertices outside
`Vcore = {v | d < deg v ∨ ∃ u ∈ N[v], d < deg u}` form a disjoint union of isolated `K_{d+1}`
components separated from `Vcore`. Hence `G` has a Sigma `(d + 1)`-clique cover of cost `≤ k` iff
`G[Vcore]` does, and `G[Vcore]` has no isolated vertices. -/
theorem ucivs_core_decomposition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hd : 1 ≤ d)
    (hmin : ∀ v : V, d ≤ G.degree v)
    (hLcl : ∀ v : V, G.degree v = d → G.IsNClique (d + 1) (closedNbhd G v)) :
    let Vcore := Finset.univ.filter fun v : V =>
      d < G.degree v ∨ ∃ u ∈ closedNbhd G v, d < G.degree u
    let Gcore : SimpleGraph {v : V // v ∈ Vcore} := G.induce (Vcore : Set V)
    (∀ a : {v : V // v ∈ Vcore}, ∃ b : {v : V // v ∈ Vcore}, Gcore.Adj a b) ∧
    ((∃ C : Finset (Finset V), IsSigmaUniformCliqueCover G (d + 1) C ∧ cliqueFamilyCost C ≤ k) ↔
      ∃ Cc : Finset (Finset {v : V // v ∈ Vcore}),
        IsSigmaUniformCliqueCover Gcore (d + 1) Cc ∧ cliqueFamilyCost Cc ≤ k) := by
  classical
  intro Vcore Gcore
  have hno : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mp hw⟩
  -- Key separation: NO edge crosses between `Vcore` and `V \ Vcore`!
  have hno_cross : ∀ v w : V, G.Adj v w → v ∉ Vcore → w ∉ Vcore := by
    intro v w hvw hvOut hwIn
    have hvNot : ¬ (d < G.degree v ∨ ∃ u ∈ closedNbhd G v, d < G.degree u) := fun h =>
      hvOut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hvDeg : G.degree v = d := by have := hmin v; omega
    have hwNb : w ∈ closedNbhd G v :=
      Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v w).mpr hvw)
    have hwDeg : G.degree w = d := by
      have h1 := hmin w
      have h2 : ¬ (d < G.degree w) := fun h => hvNot (Or.inr ⟨w, hwNb, h⟩)
      omega
    have hNb_eq : closedNbhd G w = closedNbhd G v :=
      (clique_eq_closedNbhd_of_degree (hLcl v hvDeg) hwNb hwDeg).symm
    rcases (Finset.mem_filter.mp hwIn).2 with hgt | ⟨u, huNb, huGt⟩
    · omega
    · exact hvNot (Or.inr ⟨u, hNb_eq ▸ huNb, huGt⟩)
  refine ⟨?_, ?_⟩
  · intro ⟨v, hv⟩
    obtain ⟨w, hvw⟩ := hno v
    have hw : w ∈ Vcore := by
      by_contra hnot
      exact hno_cross w v hvw.symm hnot hv
    exact ⟨⟨w, hw⟩, hvw⟩
  · constructor
    · rintro ⟨C, hC, hcost⟩
      let coreCl := C.filter fun Q => ∀ x ∈ Q, x ∈ Vcore
      let toSub : Finset V → Finset {v : V // v ∈ Vcore} :=
        fun Q => Finset.univ.filter fun a => a.1 ∈ Q
      let Cc := coreCl.image toSub
      have hQ_pure : ∀ Q ∈ C, (∀ x ∈ Q, x ∈ Vcore) ∨ (∀ x ∈ Q, x ∉ Vcore) := by
        intro Q hQC
        by_cases hex : ∃ x ∈ Q, x ∉ Vcore
        · right
          obtain ⟨x₀, hx₀, hx₀Out⟩ := hex
          intro x hx
          by_cases hxx : x = x₀
          · exact hxx ▸ hx₀Out
          · exact hno_cross x₀ x ((hC.isNClique Q hQC).1 hx₀ hx (Ne.symm hxx)) hx₀Out
        · left; push Not at hex; exact hex
      have htoSub_card : ∀ Q ∈ coreCl, (toSub Q).card = Q.card := fun Q hQ => by
        refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => Subtype.ext h) ?_
        intro x hx
        exact ⟨⟨x, (Finset.mem_filter.mp hQ).2 x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          rfl⟩
      refine ⟨Cc, ⟨?_, ?_⟩, ?_⟩
      · intro Q' hQ'
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
        have hQC := (Finset.mem_filter.mp hQ).1
        refine ⟨?_, by rw [htoSub_card Q hQ, (hC.isNClique Q hQC).2]⟩
        intro a ha b hb hab
        exact (hC.isNClique Q hQC).1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (fun h => hab (Subtype.ext h))
      · intro a b hab
        obtain ⟨Q, hQC, haQ, hbQ⟩ := hC.covers_edges a.1 b.1 hab
        have hsub : ∀ x ∈ Q, x ∈ Vcore := by
          rcases hQ_pure Q hQC with h | h
          · exact h
          · exact False.elim (h a.1 haQ a.2)
        exact ⟨toSub Q, Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQC, hsub⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, haQ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbQ⟩⟩
      · have hfreq_le : ∀ a : {v : V // v ∈ Vcore}, cliqueFreq Cc a ≤ cliqueFreq C a.1 :=
        fun a => by
          simp_rw [cliqueFreq_def]
          have hsub : Cc.filter (fun Q' => a ∈ Q') ⊆ (C.filter (fun Q => a.1 ∈ Q)).image toSub := by
            intro Q' hQ'
            obtain ⟨hQ'c, haQ'⟩ := Finset.mem_filter.mp hQ'
            obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'c
            exact Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp haQ').2⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        calc cliqueFamilyCost Cc = ∑ a : {v : V // v ∈ Vcore}, (cliqueFreq Cc a - 1) := rfl
          _ ≤ ∑ a : {v : V // v ∈ Vcore}, (cliqueFreq C a.1 - 1) :=
            Finset.sum_le_sum fun a _ => Nat.sub_le_sub_right (hfreq_le a) 1
          _ = ∑ v ∈ Vcore, (cliqueFreq C v - 1) :=
            Finset.sum_coe_sort Vcore (fun v => cliqueFreq C v - 1)
          _ ≤ cliqueFamilyCost C := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ k := hcost
    · rintro ⟨Cc, hCc, hcost⟩
      let liftSub : Finset {v : V // v ∈ Vcore} → Finset V := fun Q' => Q'.image Subtype.val
      let C_in : Finset (Finset V) := Cc.image liftSub
      let C_out : Finset (Finset V) := (Finset.univ \ Vcore).image (closedNbhd G)
      let C := C_in ∪ C_out
      have hout_deg : ∀ v ∉ Vcore, G.degree v = d := fun v hv => by
        have h1 := hmin v
        have h2 : ¬ (d < G.degree v) := fun h =>
          hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        omega
      have hout_closed : ∀ v ∉ Vcore, ∀ w ∈ closedNbhd G v, w ∉ Vcore := by
        intro v hv w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hv
        · exact hno_cross v w ((SimpleGraph.mem_neighborFinset G v w).mp hw') hv
      have hC_cov : IsSigmaUniformCliqueCover G (d + 1) C := by
        refine ⟨?_, ?_⟩
        · intro Q hQ
          rcases Finset.mem_union.mp hQ with h1 | h2
          · obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp h1
            refine ⟨?_, by rw [Finset.card_image_of_injective _ Subtype.val_injective,
              (hCc.isNClique Q' hQ').2]⟩
            intro x hx y hy hxy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
            exact (hCc.isNClique Q' hQ').1 ha hb (fun h => hxy (congrArg Subtype.val h))
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
            exact hLcl v (hout_deg v (Finset.mem_sdiff.mp hv).2)
        · intro u v huv
          by_cases hu : u ∈ Vcore
          · have hv : v ∈ Vcore := by
              by_contra hnot; exact hno_cross v u huv.symm hnot hu
            obtain ⟨Q', hQ', huQ', hvQ'⟩ := hCc.covers_edges ⟨u, hu⟩ ⟨v, hv⟩ huv
            exact ⟨liftSub Q', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q', hQ', rfl⟩),
              Finset.mem_image.mpr ⟨⟨u, hu⟩, huQ', rfl⟩,
              Finset.mem_image.mpr ⟨⟨v, hv⟩, hvQ', rfl⟩⟩
          · exact ⟨closedNbhd G u,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩),
              Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv)⟩
      refine ⟨C, hC_cov, ?_⟩
      have hsplit : cliqueFamilyCost C =
          (∑ v ∈ Vcore, (cliqueFreq C v - 1)) +
          (∑ v ∈ Finset.univ \ Vcore, (cliqueFreq C v - 1)) := by
        simp_rw [cliqueFamilyCost_def]
        let S := Finset.univ \ Vcore
        have hu : Vcore ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        change ∑ v ∈ Finset.univ, (cliqueFreq C v - 1) =
          (∑ v ∈ Vcore, (cliqueFreq C v - 1)) + (∑ v ∈ S, (cliqueFreq C v - 1))
        rw [← hu, Finset.sum_union Finset.disjoint_sdiff]
      have hout_zero : ∑ v ∈ Finset.univ \ Vcore, (cliqueFreq C v - 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          rw [cliqueFreq_eq_one_of_degree hno hC_cov (hout_deg v (Finset.mem_sdiff.mp hv).2)]; rfl
      have hin_eq : ∀ a : {v : V // v ∈ Vcore}, cliqueFreq C a.1 = cliqueFreq Cc a := fun a => by
        simp_rw [cliqueFreq_def]
        refine (Finset.card_bij (fun Q' _ => liftSub Q') ?_ ?_ ?_).symm
        · intro Q' hQ'
          obtain ⟨hQ'c, haQ'⟩ := Finset.mem_filter.mp hQ'
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q', hQ'c,
            rfl⟩), Finset.mem_image.mpr ⟨a, haQ', rfl⟩⟩
        · intro Q₁ _ Q₂ _ heq
          ext x
          have h1 : x.1 ∈ liftSub Q₁ ↔ x.1 ∈ liftSub Q₂ := by rw [heq]
          simpa [liftSub, Subtype.val_injective.eq_iff] using h1
        · intro Q hQ
          obtain ⟨hQC, haQ⟩ := Finset.mem_filter.mp hQ
          rcases Finset.mem_union.mp hQC with h1 | h2
          · obtain ⟨Q', hQ'c, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hbQ', hba⟩ := Finset.mem_image.mp haQ
            have hbeq : b = a := Subtype.ext hba
            exact ⟨Q', Finset.mem_filter.mpr ⟨hQ'c, hbeq ▸ hbQ'⟩, rfl⟩
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
            exact False.elim (hout_closed v (Finset.mem_sdiff.mp hv).2 a.1 haQ a.2)
      rw [hsplit, hout_zero, Nat.add_zero, ← Finset.sum_coe_sort Vcore]
      simpa only [hin_eq, cliqueFamilyCost_def] using hcost

end Papers.arxiv_2404_10023
