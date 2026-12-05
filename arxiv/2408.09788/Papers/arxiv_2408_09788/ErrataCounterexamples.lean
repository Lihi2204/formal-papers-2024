module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09788.DegreeClosenessCentrality
public import Papers.arxiv_2408_09788.EigenvectorCentrality
public import Papers.arxiv_2408_09788.Patterns

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples

Compiling counterexamples on canonical carriers verifying all standing hypotheses for the nine
errata documented in `main.tex` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_09788.erratum_exampleComplex_dist_d1`: `d₁(x₁, x₂) = √10 / 2 ≠ √10 / 4`
  (`main.tex:442`).
- `Papers.arxiv_2408_09788.erratum_lem_properties_vertex_ii`: `deg_L^0({0}) = 1 ≠ 0` on
  `(⊤ : AbstractSimplicialComplex (Fin 2))` and `deg_L^0({1}) = 6 ≠ 0` on `exampleComplex`,
  refuting `\label{Lem: properties vertex}` (ii) (`main.tex:571`).
- `Papers.arxiv_2408_09788.erratum_lem_degree_centrality`: `c_0^{D^{(1,1)}} = 4 < 6 =
  c_0^{D^{(2,2)}}` on `(⊤ : AbstractSimplicialComplex (Fin 5))`, refuting
  `\label{Lem: degree centrality}` (`main.tex:657`).
- `Papers.arxiv_2408_09788.erratum_eq_computational_efford_degree_centrality`:
  `c_0^{D^{(1,1)}} * dim Δ = 12 < 15 = c_0^{D^*}` on `⊤.skeleton 2` over `Fin 7`, refuting
  `\label{Eq: computational efford degree centrality}` (`main.tex:669`).
- `Papers.arxiv_2408_09788.erratum_exa_degree_centrality_bound`:
  `2 * ppDegreeCentrality exaDegreeRight 1 0 = 16 ≠ 12` and
  `2 * ppDegreeCentrality exaDegreeLeft 1 0 = 6 ≠ 12` (`main.tex:704`).
- `Papers.arxiv_2408_09788.erratum_exa_closeness_centrality_formula`:
  `closenessCentrality exaDegreeRight 1 1 = 1 / 14 ≠ 5` (`main.tex:853`) and
  `closenessCentrality exaDegreeRightPlusLeaf 2 1 = 0 ≠ closenessCentrality exaDegreeRight 2 1`
  (`main.tex:859`).
- `Papers.arxiv_2408_09788.erratum_exa_eigenvector_centrality_matrices`: swapped adjacency
  matrices `exaEigMatA1`, `exaEigMatA2` (`main.tex:1026–1045`).
- `Papers.arxiv_2408_09788.erratum_si_susceptibles_formula`: `siSusceptiblePaper 20 4 1 0 = 4 ≠
  16` and `siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 = 8 ≠ 20`, refuting
  `\label{Eq: susceptibles zur Zeit t}` (`main.tex:1243`) against
  `\label{Eq: constant individuals}` (`main.tex:1177`).
- `Papers.arxiv_2408_09788.erratum_tables_1_to_3`: arithmetic and column errata in Tables 1–3
  (`main.tex:1350–1482`).
-/

public section

namespace Papers.arxiv_2408_09788

private lemma mem_top_iff {V : Type*} {σ : Finset V} :
    σ ∈ (⊤ : AbstractSimplicialComplex V) ↔ σ.Nonempty := Iff.rfl

private lemma simplicialDim_top_fin {n : ℕ} [NeZero n] :
    simplicialDim (⊤ : AbstractSimplicialComplex (Fin n)) = n - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine le_antisymm ?_ ?_
  · rw [simplicialDim_le_iff]
    intro σ _
    exact (Finset.card_le_univ σ).trans (by simp; omega)
  · have hmem : (Finset.univ : Finset (Fin n)) ∈ (⊤ : AbstractSimplicialComplex (Fin n)) :=
      Finset.univ_nonempty
    simpa using card_sub_one_le_simplicialDim hmem

private lemma ncard_card_eq_mem_zero {n k : ℕ} :
    Set.ncard {τ : Finset (Fin (n + 1)) | τ.card = k + 1 ∧ (0 : Fin (n + 1)) ∈ τ} =
      n.choose k := by
  have hcongr :
      Set.ncard
          ((((Finset.univ.erase (0 : Fin (n + 1))).powersetCard k :
            Finset (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1))))) =
        Set.ncard {τ : Finset (Fin (n + 1)) | τ.card = k + 1 ∧ (0 : Fin (n + 1)) ∈ τ} := by
    refine Set.ncard_congr (fun s _ ↦ insert (0 : Fin (n + 1)) s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
      have h0 : (0 : Fin (n + 1)) ∉ s := fun h ↦ Finset.notMem_erase 0 Finset.univ (hs.1 h)
      exact ⟨by rw [Finset.card_insert_of_notMem h0, hs.2], Finset.mem_insert_self 0 s⟩
    · intro s₁ s₂ hs₁ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
      have h01 : (0 : Fin (n + 1)) ∉ s₁ := fun h ↦ Finset.notMem_erase 0 Finset.univ (hs₁.1 h)
      have h02 : (0 : Fin (n + 1)) ∉ s₂ := fun h ↦ Finset.notMem_erase 0 Finset.univ (hs₂.1 h)
      have her := congrArg (Finset.erase · (0 : Fin (n + 1))) heq
      rwa [Finset.erase_insert h01, Finset.erase_insert h02] at her
    · intro τ ⟨hc, h0⟩
      refine ⟨τ.erase 0, ?_, Finset.insert_erase h0⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase 0 (Finset.subset_univ τ),
        by rw [Finset.card_erase_of_mem h0, hc]; simp⟩
  rw [← hcongr, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))), Finset.card_univ,
    Fintype.card_fin]
  simp

private lemma ppDegreeCentrality_top_fin {n p : ℕ} (hp : 1 ≤ p) :
    ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin (n + 1))) p 0 = n.choose p := by
  rw [ppDegreeCentrality_eq_ncard _ hp 0]
  have hset :
      {τ : Finset (Fin (n + 1)) |
          τ ∈ (⊤ : AbstractSimplicialComplex (Fin (n + 1))) ∧ τ.card = p + 1 ∧ 0 ∈ τ} =
        {τ : Finset (Fin (n + 1)) | τ.card = p + 1 ∧ 0 ∈ τ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, mem_top_iff]
    exact ⟨fun ⟨_, hc, h0⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦ ⟨⟨0, h0⟩, hc, h0⟩⟩
  rw [hset, ncard_card_eq_mem_zero]

/-- Counterexample to `main.tex:442`: for the TikZ points `exampleTikzPoints` of
`exampleComplex`, the Euclidean distance between `x₁` (`0`) and `x₂` (`1`) is `√10 / 2`, refuting
`√10 / 4`. -/
theorem erratum_exampleComplex_dist_d1 :
    distEuclid ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 0))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 1)) = Real.sqrt 10 / 2 ∧
      distEuclid ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 0))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 1)) ≠ Real.sqrt 10 / 4 := by
  refine ⟨exampleComplex_dist_d1, ?_⟩
  rw [exampleComplex_dist_d1]
  have hpos : (0 : ℝ) < Real.sqrt 10 := by positivity
  linarith

/-- Counterexample to `\label{Lem: properties vertex}` (ii) (`main.tex:571`): on
`(⊤ : AbstractSimplicialComplex (Fin 2))` (`simplicialDim = 1`, `0 ≤ 0 ≤ simplicialDim - 1`),
`lowerDeg ⊤ 0 {0} = 1 ≠ 0`, and on `exampleComplex` (`simplicialDim = 2`),
`lowerDeg exampleComplex 0 {1} = 6 ≠ 0`. -/
theorem erratum_lem_properties_vertex_ii :
    ({0} : Finset (Fin 2)) ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) ∧
      simplicialDim (⊤ : AbstractSimplicialComplex (Fin 2)) = 1 ∧
      0 ≤ simplicialDim (⊤ : AbstractSimplicialComplex (Fin 2)) - 1 ∧
      lowerDeg (⊤ : AbstractSimplicialComplex (Fin 2)) 0 {0} = 1 ∧
      lowerDeg (⊤ : AbstractSimplicialComplex (Fin 2)) 0 {0} ≠ 0 ∧
      ({1} : Finset (Fin 5)) ∈ exampleComplex ∧
      simplicialDim exampleComplex = 2 ∧
      lowerDeg exampleComplex 0 {1} = 6 ∧
      lowerDeg exampleComplex 0 {1} ≠ 0 := by
  have hdim_top : simplicialDim (⊤ : AbstractSimplicialComplex (Fin 2)) = 1 :=
    simplicialDim_top_fin (n := 2)
  have htop_deg : lowerDeg (⊤ : AbstractSimplicialComplex (Fin 2)) 0 {0} = 1 := by
    rw [lowerDeg_vertex_zero_eq]
    have hset :
        {σ : Finset (Fin 2) |
            σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) ∧ (0 : Fin 2) ∈ σ ∧ σ ≠ {0}} =
          (({{0, 1}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_top_iff, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h0, hne⟩
        have h1 : (1 : Fin 2) ∈ σ := by
          by_contra hnot
          apply hne
          ext x
          fin_cases x
          · simp [h0]
          · simp [hnot]
        ext x
        fin_cases x <;> simp [h0, h1]
      · rintro rfl
        exact ⟨by decide, by decide, by decide⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  have hex_deg : lowerDeg exampleComplex 0 {1} = 6 := by
    rw [lowerDeg_vertex_zero_eq]
    have hset :
        {σ : Finset (Fin 5) | σ ∈ exampleComplex ∧ (1 : Fin 5) ∈ σ ∧ σ ≠ {1}} =
          (({{0, 1}, {1, 2}, {0, 1, 2}, {1, 3}, {1, 4}, {1, 3, 4}} :
            Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_exampleComplex_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hsub | hsub⟩, h1, hne⟩
        · have h02 : (0 : Fin 5) ∈ σ ∨ (2 : Fin 5) ∈ σ := by
            by_contra hnot
            push Not at hnot
            apply hne
            ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, fun hx1 ↦ hx1 ▸ h1⟩
            have hx := hsub hxσ
            fin_cases x <;> simp_all
          by_cases h0 : (0 : Fin 5) ∈ σ <;> by_cases h2 : (2 : Fin 5) ∈ σ
          · refine Or.inr (Or.inr (Or.inl ?_))
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl | rfl) <;> assumption
          · refine Or.inl ?_
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl) <;> assumption
          · refine Or.inr (Or.inl ?_)
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl) <;> assumption
          · rcases h02 with h | h <;> contradiction
        · have h34 : (3 : Fin 5) ∈ σ ∨ (4 : Fin 5) ∈ σ := by
            by_contra hnot
            push Not at hnot
            apply hne
            ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, fun hx1 ↦ hx1 ▸ h1⟩
            have hx := hsub hxσ
            fin_cases x <;> simp_all
          by_cases h3 : (3 : Fin 5) ∈ σ <;> by_cases h4 : (4 : Fin 5) ∈ σ
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl | rfl) <;> assumption
          · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl) <;> assumption
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hxσ ↦ ?_, ?_⟩
            · have hx := hsub hxσ; fin_cases x <;> simp_all
            · rintro (rfl | rfl) <;> assumption
          · rcases h34 with h | h <;> contradiction
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
    rw [hset, Set.ncard_coe_finset]
    decide
  refine ⟨(⊤ : AbstractSimplicialComplex (Fin 2)).singleton_mem 0, hdim_top, ?_, htop_deg, ?_,
    exampleComplex.singleton_mem 1, simplicialDim_exampleComplex, hex_deg, ?_⟩ <;> omega

/-- Counterexample to `\label{Lem: degree centrality}` (`main.tex:657`): on
`(⊤ : AbstractSimplicialComplex (Fin 5))` (`1 ≤ 1 ≤ 2 ≤ simplicialDim = 4`),
`ppDegreeCentrality ⊤ 1 0 = 4 < 6 = ppDegreeCentrality ⊤ 2 0`. -/
theorem erratum_lem_degree_centrality :
    ({0} : Finset (Fin 5)) ∈ (⊤ : AbstractSimplicialComplex (Fin 5)) ∧
      simplicialDim (⊤ : AbstractSimplicialComplex (Fin 5)) = 4 ∧
      1 ≤ 1 ∧ 1 ≤ 2 ∧ 2 ≤ simplicialDim (⊤ : AbstractSimplicialComplex (Fin 5)) ∧
      ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 1 0 = 4 ∧
      ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 2 0 = 6 ∧
      ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 1 0 <
        ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 2 0 := by
  have hdim : simplicialDim (⊤ : AbstractSimplicialComplex (Fin 5)) = 4 :=
    simplicialDim_top_fin (n := 5)
  have h1 : ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 1 0 = 4 := by
    rw [ppDegreeCentrality_top_fin (n := 4) le_rfl]
    decide
  have h2 : ppDegreeCentrality (⊤ : AbstractSimplicialComplex (Fin 5)) 2 0 = 6 := by
    rw [ppDegreeCentrality_top_fin (n := 4) (by omega)]
    decide
  refine ⟨(⊤ : AbstractSimplicialComplex (Fin 5)).singleton_mem 0, hdim, le_rfl, by omega, ?_,
    h1, h2, ?_⟩ <;> omega

/-- Counterexample to `\label{Eq: computational efford degree centrality}` (`main.tex:669`): on
`((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2)` (`simplicialDim = 2`),
`ppDegreeCentrality ... 1 0 * simplicialDim ... = 12 < 15 = maxDegreeCentrality ... 0`. -/
theorem erratum_eq_computational_efford_degree_centrality :
    ({0} : Finset (Fin 7)) ∈ (⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2 ∧
      simplicialDim ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) = 2 ∧
      ppDegreeCentrality ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) 1 0 *
        simplicialDim ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) = 12 ∧
      maxDegreeCentrality ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) 0 = 15 ∧
      ppDegreeCentrality ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) 1 0 *
        simplicialDim ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) <
        maxDegreeCentrality ((⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2) 0 := by
  let Δ := (⊤ : AbstractSimplicialComplex (Fin 7)).skeleton 2
  have hdim : simplicialDim Δ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [simplicialDim_le_iff]
      intro σ hσ
      exact (AbstractSimplicialComplex.mem_skeleton.mp hσ).2
    · have hmem : ({0, 1, 2} : Finset (Fin 7)) ∈ Δ :=
        AbstractSimplicialComplex.mem_skeleton.mpr ⟨mem_top_iff.mpr (by decide), by decide⟩
      simpa using card_sub_one_le_simplicialDim hmem
  have hpp1 : ppDegreeCentrality Δ 1 0 = 6 := by
    rw [ppDegreeCentrality_eq_ncard Δ le_rfl 0]
    have hset :
        {τ : Finset (Fin 7) | τ ∈ Δ ∧ τ.card = 2 ∧ (0 : Fin 7) ∈ τ} =
          {τ : Finset (Fin 7) | τ.card = 2 ∧ (0 : Fin 7) ∈ τ} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Δ, AbstractSimplicialComplex.mem_skeleton, mem_top_iff]
      exact ⟨fun ⟨_, hc, h0⟩ ↦ ⟨hc, h0⟩,
        fun ⟨hc, h0⟩ ↦ ⟨⟨⟨0, h0⟩, by omega⟩, hc, h0⟩⟩
    rw [hset, ncard_card_eq_mem_zero (n := 6) (k := 1)]
    decide
  have hsp1 : strictPpDegreeCentrality Δ 1 0 = 0 := by
    rw [strictPpDegreeCentrality_eq_ncard Δ le_rfl 0]
    have hempty :
        {τ : Finset (Fin 7) |
            τ ∈ Δ ∧ τ.card = 2 ∧ (0 : Fin 7) ∈ τ ∧
              ¬ ∃ η ∈ Δ, η.card = 3 ∧ τ ⊆ η} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun τ ⟨_, hc, _, hnot⟩ ↦ hnot ?_
      have hx : ∃ x : Fin 7, x ∉ τ := by
        by_contra h
        push Not at h
        have hcard : τ.card = 7 := by rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ]; simp
        omega
      obtain ⟨x, hx⟩ := hx
      refine ⟨insert x τ, AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨Finset.insert_nonempty x τ, ?_⟩, ?_, Finset.subset_insert x τ⟩
      · rw [Finset.card_insert_of_notMem hx, hc]
      · rw [Finset.card_insert_of_notMem hx, hc]
    rw [hempty, Set.ncard_empty]
  have hsp2 : strictPpDegreeCentrality Δ 2 0 = 15 := by
    rw [strictPpDegreeCentrality_eq_ncard Δ (by omega) 0]
    have hset :
        {τ : Finset (Fin 7) |
            τ ∈ Δ ∧ τ.card = 3 ∧ (0 : Fin 7) ∈ τ ∧
              ¬ ∃ η ∈ Δ, η.card = 4 ∧ τ ⊆ η} =
          {τ : Finset (Fin 7) | τ.card = 3 ∧ (0 : Fin 7) ∈ τ} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Δ, AbstractSimplicialComplex.mem_skeleton, mem_top_iff]
      refine ⟨fun ⟨_, hc, h0, _⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦
        ⟨⟨⟨0, h0⟩, by omega⟩, hc, h0, fun ⟨η, ⟨_, hle⟩, h4, _⟩ ↦ by omega⟩⟩
    rw [hset, ncard_card_eq_mem_zero (n := 6) (k := 2)]
    decide
  have hmax : maxDegreeCentrality Δ 0 = 15 := by
    rw [maxDegreeCentrality_eq_sum, hdim, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide), hsp1, hsp2]
  refine ⟨Δ.singleton_mem 0, hdim, by rw [hpp1, hdim], hmax, ?_⟩
  rw [hpp1, hdim, hmax]
  omega

/-- Counterexample to `main.tex:704`: in `\label{Exa: degree centrality}`,
`2 * ppDegreeCentrality exaDegreeRight 1 0 = 16 ≠ 12` and
`2 * ppDegreeCentrality exaDegreeLeft 1 0 = 6 ≠ 12`. -/
theorem erratum_exa_degree_centrality_bound :
    ({0} : Finset (Fin 9)) ∈ exaDegreeRight ∧
      ({0} : Finset (Fin 4)) ∈ exaDegreeLeft ∧
      simplicialDim exaDegreeRight = 2 ∧
      simplicialDim exaDegreeLeft = 3 ∧
      2 * ppDegreeCentrality exaDegreeRight 1 0 = 16 ∧
      2 * ppDegreeCentrality exaDegreeRight 1 0 ≠ 12 ∧
      2 * ppDegreeCentrality exaDegreeLeft 1 0 = 6 ∧
      2 * ppDegreeCentrality exaDegreeLeft 1 0 ≠ 12 := by
  refine ⟨exaDegreeRight.singleton_mem 0, exaDegreeLeft.singleton_mem 0,
    simplicialDim_exaDegreeRight, simplicialDim_exaDegreeLeft, ?_, ?_, ?_, ?_⟩ <;>
    simp [ppDegreeCentrality_exaDegreeRight_one, ppDegreeCentrality_exaDegreeLeft_one]

/-- Counterexample to `main.tex:853` and `main.tex:859`: in `exaDegreeRight`,
`closenessCentrality exaDegreeRight 1 1 = 1 / 14 ≠ 5`, and after adding leaf `9` in
`exaDegreeRightPlusLeaf`, `closenessCentrality exaDegreeRightPlusLeaf 2 1 = 0 ≠
closenessCentrality exaDegreeRight 2 1`. -/
theorem erratum_exa_closeness_centrality_formula :
    ({1} : Finset (Fin 9)) ∈ exaDegreeRight ∧
      ({1} : Finset (Fin 10)) ∈ exaDegreeRightPlusLeaf ∧
      simplicialDim exaDegreeRight = 2 ∧
      simplicialDim exaDegreeRightPlusLeaf = 2 ∧
      closenessCentrality exaDegreeRight 1 1 = 1 / 14 ∧
      closenessCentrality exaDegreeRight 1 1 ≠ 5 ∧
      closenessCentrality exaDegreeRightPlusLeaf 2 1 = 0 ∧
      closenessCentrality exaDegreeRight 2 1 = 1 / 14 ∧
      closenessCentrality exaDegreeRightPlusLeaf 2 1 ≠
        closenessCentrality exaDegreeRight 2 1 := by
  refine ⟨exaDegreeRight.singleton_mem 1, exaDegreeRightPlusLeaf.singleton_mem 1,
    simplicialDim_exaDegreeRight, simplicialDim_exaDegreeRightPlusLeaf,
    closenessCentrality_exaDegreeRight_one, ?_,
    closenessCentrality_exaDegreeRightPlusLeaf_two, closenessCentrality_exaDegreeRight_two, ?_⟩
  · rw [closenessCentrality_exaDegreeRight_one]; norm_num
  · rw [closenessCentrality_exaDegreeRightPlusLeaf_two, closenessCentrality_exaDegreeRight_two]
    norm_num

/-- Counterexample to `main.tex:1026–1045`: the printed matrix `exaEigMatA2` does not satisfy
`exaEigMatA2 ≤ exaEigMatA1` entrywise (`exaEigMatA2 0 5 = 1 > 0 = exaEigMatA1 0 5`), while
`pAdjacencyMatrix exaEigComplex 1 = exaEigMatA2 ≠ exaEigMatA1` and
`pAdjacencyMatrix exaEigComplex 2 = exaEigMatA1 ≠ exaEigMatA2`. -/
theorem erratum_exa_eigenvector_centrality_matrices :
    simplicialDim exaEigComplex = 2 ∧
      IsPUpperConnected exaEigComplex 1 ∧
      IsPUpperConnected exaEigComplex 2 ∧
      pUpperAdjGraph exaEigComplex 1 ≠ ⊥ ∧
      pUpperAdjGraph exaEigComplex 2 ≠ ⊥ ∧
      pAdjacencyMatrix exaEigComplex 1 ≠ 0 ∧
      pAdjacencyMatrix exaEigComplex 2 ≠ 0 ∧
      ¬ (∀ i j : Fin 7, exaEigMatA2 i j ≤ exaEigMatA1 i j) ∧
      exaEigMatA2 0 5 = 1 ∧
      exaEigMatA1 0 5 = 0 ∧
      exaEigMatA1 0 5 < exaEigMatA2 0 5 ∧
      pAdjacencyMatrix exaEigComplex 1 = exaEigMatA2 ∧
      pAdjacencyMatrix exaEigComplex 1 ≠ exaEigMatA1 ∧
      pAdjacencyMatrix exaEigComplex 2 = exaEigMatA1 ∧
      pAdjacencyMatrix exaEigComplex 2 ≠ exaEigMatA2 := by
  have h2_05 : exaEigMatA2 0 5 = 1 := by rw [exaEigMatA2_def]; simp
  have h1_05 : exaEigMatA1 0 5 = 0 := by rw [exaEigMatA1_def]; simp
  have hne : exaEigMatA1 ≠ exaEigMatA2 := fun h ↦ by
    have h05 := congrFun (congrFun h 0) 5
    rw [h1_05, h2_05] at h05
    norm_num at h05
  refine ⟨simplicialDim_exaEigComplex, isPUpperConnected_exaEigComplex_one,
    isPUpperConnected_exaEigComplex_two, pUpperAdjGraph_exaEigComplex_one_ne_bot,
    pUpperAdjGraph_exaEigComplex_two_ne_bot,
    (pAdjacencyMatrix_ne_zero_iff exaEigComplex 1).mpr pUpperAdjGraph_exaEigComplex_one_ne_bot,
    (pAdjacencyMatrix_ne_zero_iff exaEigComplex 2).mpr pUpperAdjGraph_exaEigComplex_two_ne_bot,
    ?_, h2_05, h1_05, ?_,
    pAdjacencyMatrix_exaEigComplex_one, ?_, pAdjacencyMatrix_exaEigComplex_two, ?_⟩
  · intro hle
    have h05 := hle 0 5
    rw [h2_05, h1_05] at h05
    norm_num at h05
  · rw [h1_05, h2_05]; norm_num
  · rw [pAdjacencyMatrix_exaEigComplex_one]
    exact hne.symm
  · rw [pAdjacencyMatrix_exaEigComplex_two]
    exact hne

/-- Counterexample to `\label{Eq: susceptibles zur Zeit t}` (`main.tex:1243`) against
`\label{Eq: constant individuals}` (`main.tex:1177`): at `N = 20, g₀ = 4, r = 1, t = 0`,
`siSusceptiblePaper 20 4 1 0 = 4 ≠ 16` and
`siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 = 8 ≠ 20`. -/
theorem erratum_si_susceptibles_formula :
    (0 : ℝ) < 4 ∧ (4 : ℝ) < 20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧
      (20 : ℝ) = (congressPopulation : ℝ) ∧
      (4 : ℝ) = (congressStartSize : ℝ) ∧
      siSusceptiblePaper 20 4 1 0 = 4 ∧
      siSusceptiblePaper 20 4 1 0 ≠ 16 ∧
      siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 = 8 ∧
      siInfected 20 4 1 0 + siSusceptiblePaper 20 4 1 0 ≠ 20 ∧
      siSusceptible 20 4 1 0 = 16 ∧
      siInfected 20 4 1 0 + siSusceptible 20 4 1 0 = 20 := by
  rcases siSusceptiblePaper_counterexample with ⟨hpap, hrep, hsum⟩
  have hcons := siInfected_add_siSusceptible_eq (N := 20) (g₀ := 4)
    (by norm_num) (by norm_num) 1 0
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl,
    by simp [congressPopulation_def], by simp [congressStartSize_def],
    hpap, ?_, hsum, ?_, hrep, hcons⟩
  · rw [hpap]; norm_num
  · rw [hsum]; norm_num

/-- Counterexamples for Tables 1–3 (`main.tex:1350–1482`): Table 1 `p_3` (`-17/180 ≠ 17/180`),
Table 2 row `0` `p_5` and `p_3` (`-1/340 ≠ 19/340`), and Table 3 `attacker?` mismatch, `p_2`
quality (`1/15 ≠ 29/260`), and `p_1` row `9` mismatch. -/
theorem erratum_tables_1_to_3 :
    Fintype.card (Fin 20) = congressPopulation ∧
      congressStartSize ≤
        (Finset.univ.filter fun v : Fin 20 ↦ congressAttackerT1 v = true).card ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨2, true⟩}
        congressNonAttackerT1 = -17 / 180 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨2, true⟩}
        congressNonAttackerT1 ≠ 17 / 180 ∧
      congressTable2Eig 0 1 = 1279 / 1000 ∧
      congressTable2Features 4 0 = false ∧
      congressTable2PrintedCols 0 4 = true ∧
      congressTable2Features 4 0 ≠ congressTable2PrintedCols 0 4 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨2, true⟩}
        congressNonAttackerT1 = -1 / 340 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨2, true⟩}
        congressNonAttackerT1 ≠ 19 / 340 ∧
      congressTable3Attacker ≠ congressAttackerT1 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨1, true⟩}
        congressAttackerT1 = 1 / 15 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨1, true⟩}
        congressAttackerT1 ≠ 29 / 260 ∧
      congressTable3Features 1 9 = false ∧
      congressTable3PrintedCols 9 0 = true ∧
      congressTable3Features 1 9 ≠ congressTable3PrintedCols 9 0 := by
  have ht1 := congressTable1_gainQuality
  have ht2row := congressTable2_row0_p5_erratum
  have ht2 := congressTable2_gainQuality
  have ht3 := congressTable3_gainQuality
  have ht3err := congressTable3_table_errata
  have hpop := congressAttackerT1_card
  refine ⟨hpop.1, hpop.2.1, ht1.2.2.1, ?_, ht2row.1, ht2row.2.1, ht2row.2.2.1, ?_,
    ht2.2.2.1, ?_, ht3err.1, ht3.2.2.2.1, ?_, ht3err.2.2.2.2.2.1, ht3err.2.2.2.2.2.2.1, ?_⟩
  · rw [ht1.2.2.1]; norm_num
  · rw [ht2row.2.1, ht2row.2.2.1]; decide
  · rw [ht2.2.2.1]; norm_num
  · rw [ht3.2.2.2.1]; norm_num
  · rw [ht3err.2.2.2.2.2.1, ht3err.2.2.2.2.2.2.1]; decide

end Papers.arxiv_2408_09788
