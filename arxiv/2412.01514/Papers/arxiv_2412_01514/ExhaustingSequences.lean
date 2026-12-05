module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01514.ExampleCombDegree
public import Papers.arxiv_2412_01514.ExhaustingSequencesDelta
public import Papers.arxiv_2412_01514.ExhaustingSequencesUpper

/-!
# End-Exhausting Sequences and Combined End Degree (`\label{thm:exhausting}`, `\label{thm:main}`)

Formalization of the upper bounds and full equalities of Theorem `\label{thm:exhausting}`
(Section 5, lines 847–984) and Theorem `\label{thm:main}` (Section 1, lines 223–230) of Matthias
Hamann and Karl Heuer, *"An end degree for digraphs"* (`arXiv:2412.01514v2`), on the canonical
`combinedInDegree`, `deltaInDegree`, and `exhaustingLimitInf` definitions under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2412.01514».exhaustingLimitInf_le_deltaInDegree`:
  Upper bound `K(ω) ≤ δ⁻(ω)` for any end `ω` with `1 ≤ ω.inDegree`.
- `Papers.«arxiv-2412.01514».combinedInDegree_le_deltaInDegree`:
  Upper bound `Δ⁻(ω) ≤ δ⁻(ω)` for any end `ω` with `1 ≤ ω.inDegree`.
- `Papers.«arxiv-2412.01514».thm_exhausting`:
  Theorem `\label{thm:exhausting}`, proving `K(ω) = Δ⁻(ω)` and `δ⁻(ω) = Δ⁻(ω)` in `ℕ∞`.
- `Papers.«arxiv-2412.01514».thm_main`:
  Theorem `\label{thm:main}`, proving `Δ⁻(ω) = K(ω)` in `ℕ∞`.
- `Papers.«arxiv-2412.01514».nonvacuity_section5_hypotheses`:
  Unconditional non-degenerate joint witness on `exampleCombDegreeDigraph` /
  `exampleCombDegreeEnd` inhabiting all hypotheses of `lem_weakExh`, `lem_sequence`,
  `thm_exhausting`, and `thm_main`.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section MainTheorem
variable {V : Type*}

/-- Upper bound `K(ω) ≤ δ⁻(ω)` in Theorem `\label{thm:exhausting}`: for any end `ω` with
`1 ≤ ω.inDegree`, the infimum of `liminf_{i → ∞} |U_i|` over `ω`-exhausting sequences is at most
`deltaInDegree ω`. -/
theorem exhaustingLimitInf_le_deltaInDegree {D : Digraph V} (ω : D.End)
    (hω_pos : 1 ≤ ω.inDegree) :
    exhaustingLimitInf ω ≤ deltaInDegree ω := by
  rw [deltaInDegree_def]
  refine le_iInf fun B ↦ le_iInf fun hωB ↦ le_iInf fun hB_sub ↦
    le_iInf fun S ↦ le_iInf fun hS_ends ↦ le_iInf fun hS_dom ↦ ?_
  by_cases htop : S.encard + ∑' η : B, η.1.inDegree = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨_, U_exh, _, _, hU_exh, _, hU_card⟩ :=
      exists_sep_and_exhausting_of_partition hω_pos hωB hB_sub hS_ends hS_dom
        (lt_top_iff_ne_top.mpr htop)
    rw [exhaustingLimitInf_def]
    refine le_trans (iInf₂_le U_exh hU_exh) ?_
    exact Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hU_card)

/-- Upper bound `Δ⁻(ω) ≤ δ⁻(ω)` in Theorem `\label{thm:exhausting}`: for any end `ω` with
`1 ≤ ω.inDegree`, the combined in-degree `combinedInDegree ω` is at most `deltaInDegree ω`. -/
theorem combinedInDegree_le_deltaInDegree {D : Digraph V} (ω : D.End)
    (hω_pos : 1 ≤ ω.inDegree) :
    combinedInDegree ω ≤ deltaInDegree ω := by
  rw [deltaInDegree_def]
  refine le_iInf fun B ↦ le_iInf fun hωB ↦ le_iInf fun hB_sub ↦
    le_iInf fun S ↦ le_iInf fun hS_ends ↦ le_iInf fun hS_dom ↦ ?_
  by_cases htop : S.encard + ∑' η : B, η.1.inDegree = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨S_new, _, hS_new_ends, hS_new_dom, _, hcard, _⟩ :=
      exists_sep_and_exhausting_of_partition hω_pos hωB hB_sub hS_ends hS_dom
        (lt_top_iff_ne_top.mpr htop)
    rw [combinedInDegree_def]
    have hle :
        ω.inDegree +
          (⨅ (S' : Set V) (_ : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S' ∧
            SeparatesSetFromEnds D (dominatingVertices ω) {ω} S'), S'.encard) ≤
        ω.inDegree + (S_new : Set V).encard :=
      add_le_add le_rfl (iInf₂_le (S_new : Set V) ⟨hS_new_ends, hS_new_dom⟩)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    rw [add_comm (S_new.card : ℕ∞) ω.inDegree] at hcard
    exact le_trans hle hcard

/-- **Theorem `\label{thm:exhausting}`**: For every end `ω` of a digraph `D` with
`1 ≤ ω.inDegree`, the exhausting-sequence limit infimum `K(ω)`, the auxiliary partition infimum
`δ⁻(ω)`, and the combined in-degree `Δ⁻(ω)` all coincide in `ℕ∞` (including uncountable ends
where both sides equal `⊤`). -/
theorem thm_exhausting {D : Digraph V} (ω : D.End) (hω_pos : 1 ≤ ω.inDegree) :
    exhaustingLimitInf ω = combinedInDegree ω ∧ deltaInDegree ω = combinedInDegree ω := by
  have h1 : deltaInDegree ω ≤ combinedInDegree ω := deltaInDegree_le_combinedInDegree ω
  have h2 : combinedInDegree ω ≤ deltaInDegree ω := combinedInDegree_le_deltaInDegree ω hω_pos
  have h3 : deltaInDegree ω ≤ exhaustingLimitInf ω := deltaInDegree_le_exhaustingLimitInf ω hω_pos
  have h4 : exhaustingLimitInf ω ≤ deltaInDegree ω := exhaustingLimitInf_le_deltaInDegree ω hω_pos
  have hδ : deltaInDegree ω = combinedInDegree ω := le_antisymm h1 h2
  have hK : exhaustingLimitInf ω = deltaInDegree ω := le_antisymm h4 h3
  exact ⟨hK.trans hδ, hδ⟩

/-- **Theorem `\label{thm:main}`**: For every end `ω` of a digraph `D` with `1 ≤ ω.inDegree`, the
combined in-degree `Δ⁻(ω)` equals the infimum `K(ω)` of `liminf_{i → ∞} |U_i|` over all
`ω`-exhausting sequences `(U_i)_{i ∈ ℕ}` in `ℕ∞` (including uncountable ends where both sides equal
`⊤`). -/
theorem thm_main {D : Digraph V} (ω : D.End) (hω_pos : 1 ≤ ω.inDegree) :
    combinedInDegree ω = exhaustingLimitInf ω :=
  (thm_exhausting ω hω_pos).1.symm

/-- Non-degenerate joint-hypothesis witness on the 3-ray ladder digraph `exampleCombDegreeDigraph`
and its end `exampleCombDegreeEnd`: simultaneously inhabits the hypotheses of `lem_weakExh`,
`lem_sequence`, `thm_exhausting`, and `thm_main` (with `1 ≤ d⁻(ω) < ⊤`, a finite separator `S`
separating `ω⁻ ∪ dom(ω)` from `{ω}`, and a bounded `ω`-exhausting sequence `U`). -/
theorem nonvacuity_section5_hypotheses :
    1 ≤ exampleCombDegreeEnd.inDegree ∧
    exampleCombDegreeEnd.inDegree < ⊤ ∧
    (∃ S : Set (Fin 3 × ℕ), S.Finite ∧
      SeparatesEnds exampleCombDegreeDigraph (strictlyDominatedRayEnds exampleCombDegreeEnd)
        {exampleCombDegreeEnd} S ∧
      SeparatesSetFromEnds exampleCombDegreeDigraph (dominatingVertices exampleCombDegreeEnd)
        {exampleCombDegreeEnd} S) ∧
    (∃ U : ℕ → Finset (Fin 3 × ℕ),
      IsExhaustingSequence exampleCombDegreeEnd U ∧ ∃ k : ℕ, ∀ i : ℕ, (U i).card ≤ k) := by
  obtain ⟨hdeg1, _, hcomb2, hlim2⟩ := ex_combDegree
  refine ⟨by rw [hdeg1], by rw [hdeg1]; exact ENat.one_lt_top, ?_, ?_⟩
  · have hlt : (⨅ (S : Set (Fin 3 × ℕ))
        (_ : SeparatesEnds exampleCombDegreeDigraph
            (strictlyDominatedRayEnds exampleCombDegreeEnd) {exampleCombDegreeEnd} S ∧
          SeparatesSetFromEnds exampleCombDegreeDigraph
            (dominatingVertices exampleCombDegreeEnd) {exampleCombDegreeEnd} S),
        S.encard) < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [combinedInDegree_def, hdeg1, hge] at hcomb2
      exact absurd hcomb2 (by decide)
    obtain ⟨S, hS⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨hS_ends, hS_dom⟩, hS_lt⟩ := iInf_lt_iff.mp hS
    exact ⟨S, Set.encard_lt_top_iff.mp hS_lt, hS_ends, hS_dom⟩
  · have hlt : exhaustingLimitInf exampleCombDegreeEnd < ⊤ := by
      rw [hlim2]; exact ENat.natCast_lt_top 2
    rw [exhaustingLimitInf_def] at hlt
    obtain ⟨U₀, hU₀⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hU₀_exh, hU₀_lt⟩ := iInf_lt_iff.mp hU₀
    obtain ⟨k, φ, _, hφ_mono, hφ_card⟩ := exists_subseq_card_eq_of_liminf_lt_top hU₀_lt
    exact ⟨U₀ ∘ φ, hU₀_exh.comp_strictMono hφ_mono, k, fun i ↦ le_of_eq (hφ_card i)⟩

end MainTheorem

end Papers.arxiv_2412_01514
