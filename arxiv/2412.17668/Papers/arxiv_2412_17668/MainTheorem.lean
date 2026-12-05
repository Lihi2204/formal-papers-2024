module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Preliminaries
public import Papers.arxiv_2412_17668.Case1DeltaPrime
public import Papers.arxiv_2412_17668.Case1LambdaPrime
public import Papers.arxiv_2412_17668.Case1Safe
public import Papers.arxiv_2412_17668.Case2AlphaPrime
public import Papers.arxiv_2412_17668.Case3Dispatch

/-!
# Main Theorem: The Game Chromatic Number of $4 \times n$ Grids

Assembles Cases 1, 2, and 3 into Alice's complete $4$-coloring winning strategy on $P_4 \square P_n$
and proves Theorem 1 of `arXiv:2412.17668v1` (Section 3):
- for every $n \ge 1$ (indeed every $n \in \mathbb{N}$), $\chi_g(P_4 \square P_n) \le 4$;
- for every $n \ge 18$, $\chi_g(P_4 \square P_n) = 4$.

## Main declarations

- `Papers.arxiv_2412_17668.step_case1`: unified Case 1 transition (Cases $1\Delta$, $1\Delta'$,
  $1\Delta'_2$, $1\Lambda$, $1\Lambda'$, $1\text{-doc}$, $1\gamma\text{-doc}$, and $1\text{-safe}$).
- `Papers.arxiv_2412_17668.step_validGridState`: full one-round transition preserving
  `ValidGridState` after any legal move of Bob leaving at least one uncolored vertex.
- `Papers.arxiv_2412_17668.aliceWinsColoringGame_pathGraph_four_boxProd_pathGraph`: Alice wins
  the $4$-coloring game on $P_4 \square P_n$ for every $n \in \mathbb{N}$.
- `Papers.arxiv_2412_17668.gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_four`:
  Theorem 1 (upper bound), $\chi_g(P_4 \square P_n) \le 4$.
- `Papers.arxiv_2412_17668.gameChromaticNumber_pathGraph_four_boxProd_pathGraph_eq_four`:
  Theorem 1 (exact value), $\chi_g(P_4 \square P_n) = 4$ for $n \ge 18$.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Unified Case 1 and Full Strategy Step -/

section StrategyAssembly

/-- Unified Case 1 transition (`arXiv:2412.17668v1`, Section 3): whenever Bob's legal move `vB`
triggers an active special configuration (`1Δ`, `1Δ'`, `1Δ'_2`, `1Λ`, `1Λ'`), triggers a doctor
(`1-doc`, `1γ-doc`), or lies strictly inside a block (with at least one vertex remaining uncolored),
Alice has a legal response restoring `ValidGridState`. -/
theorem step_case1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hcase1 : (∃ sp ∈ specials, sp.HitsCase1 c vB) ∨ IsCase1DoctorTrigger c docs vB ∨
      (InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2))
    (huncol : ∃ u : Fin 4 × Fin n, Function.update c vB (some aB) u = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  by_cases hSpec : ∃ sp ∈ specials, sp.HitsCase1 c vB
  · by_cases hD : ∃ sp ∈ specials, sp.kind = .D ∧ sp.HitsCase1 c vB
    · obtain ⟨sp, hm, hk, hhit⟩ := hD
      exact case1_delta h hB hm hk hhit
    · have hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB :=
        fun sp hm hk hhit ↦ hD ⟨sp, hm, hk, hhit⟩
      by_cases hDP : ∃ sp ∈ specials, sp.kind = .DP ∧ sp.HitsCase1 c vB
      · obtain ⟨sp, hm, hk, hhit⟩ := hDP
        exact case1_deltaPrime h hB hnoD hm hk hhit
      · have hnoDP : ∀ sp ∈ specials, sp.kind = .DP → ¬ sp.HitsCase1 c vB :=
          fun sp hm hk hhit ↦ hDP ⟨sp, hm, hk, hhit⟩
        by_cases hDP2 : ∃ sp ∈ specials, sp.kind = .DP2 ∧ sp.HitsCase1 c vB
        · obtain ⟨sp, hm, hk, hhit⟩ := hDP2
          exact case1_deltaPrime2 h hB hnoD hnoDP hm hk hhit
        · have hnoDP' : ∀ sp ∈ specials, (sp.kind = .DP ∨ sp.kind = .DP2) →
              ¬ sp.HitsCase1 c vB := fun sp hm hk hhit ↦
            hk.elim (fun h1 ↦ hnoDP sp hm h1 hhit) (fun h2 ↦ hDP2 ⟨sp, hm, h2, hhit⟩)
          by_cases hL : ∃ sp ∈ specials, (sp.kind = .L ∨ sp.kind = .L2) ∧ sp.HitsCase1 c vB
          · obtain ⟨sp, hm, hk, hhit⟩ := hL
            exact case1_lambda h hB hnoD hnoDP' hm hk hhit
          · obtain ⟨sp, hm, hhit⟩ := hSpec
            have hk : sp.kind = .LP ∨ sp.kind = .LP2 := by
              cases hsk : sp.kind with
              | D => exact absurd hhit (hnoD sp hm hsk)
              | DP => exact absurd hhit (hnoDP sp hm hsk)
              | DP2 => exact absurd hhit (hnoDP' sp hm (Or.inr hsk))
              | L => exact absurd ⟨sp, hm, Or.inl hsk, hhit⟩ hL
              | L2 => exact absurd ⟨sp, hm, Or.inr hsk, hhit⟩ hL
              | LP => exact Or.inl rfl
              | LP2 => exact Or.inr rfl
            exact case1_lambdaPrime h hB hnoD hnoDP' hm hk hhit
  · have hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB := fun sp hm hhit ↦ hSpec ⟨sp, hm, hhit⟩
    by_cases hDoc : IsCase1DoctorTrigger c docs vB
    · exact case1_doctorTrigger h hB hnoSpec hDoc
    · have hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2 :=
        (hcase1.resolve_left hSpec).resolve_left hDoc
      exact case1_safe h hB hnoSpec hDoc hin huncol

/-- Full single-round invariant step (`arXiv:2412.17668v1`, Section 3): for every `ValidGridState`
and every legal move `(vB, aB)` of Bob that leaves at least one uncolored vertex, Alice has a legal
response restoring `ValidGridState`. -/
theorem step_validGridState {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (huncol : ∃ u : Fin 4 × Fin n, Function.update c vB (some aB) u = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  by_cases hSpec : ∃ sp ∈ specials, sp.HitsCase1 c vB
  · exact step_case1 h hB (Or.inl hSpec) huncol
  · have hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB := fun sp hm hhit ↦ hSpec ⟨sp, hm, hhit⟩
    by_cases hDoc : IsCase1DoctorTrigger c docs vB
    · exact step_case1 h hB (Or.inr (Or.inl hDoc)) huncol
    · by_cases hIn : InBlock c vB.2
      · by_cases hBdr : IsLeftBorder c vB.2 ∨ IsRightBorder c vB.2
        · exact step_case2 h hB hnoSpec hDoc hBdr
        · exact step_case1 h hB
            (Or.inr (Or.inr ⟨hIn, fun hl ↦ hBdr (Or.inl hl), fun hr ↦ hBdr (Or.inr hr)⟩)) huncol
      · exact step_case3 h hB hIn hnoSpec

end StrategyAssembly

/-! ### 2. Theorem 1: Winning Strategy and Game Chromatic Number of $P_4 \square P_n$ -/

section MainTheorem

/-- Alice wins the $4$-coloring game on the $4 \times n$ Cartesian grid $P_4 \square P_n$ for every
`n : ℕ` (`arXiv:2412.17668v1`, Theorem 1). -/
theorem aliceWinsColoringGame_pathGraph_four_boxProd_pathGraph (n : ℕ) :
    (pathGraph 4 □ pathGraph n).AliceWinsColoringGame 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact aliceWinsColoringGame_of_invariant (Inv := fun _ ↦ True)
      (Or.inl inferInstance) (fun _ _ ⟨v, _⟩ ↦ Fin.elim0 v.2)
  · refine aliceWinsColoringGame_of_invariant
      (Inv := fun c ↦ ∃ docs specials, ValidGridState c docs specials) ?_ ?_
    · exact Or.inr ⟨(2, ⟨0, hn⟩), 0, Or.inr ⟨fun _ ↦ none, [], validGridState_init hn⟩⟩
    · rintro c ⟨docs, specials, h⟩ ⟨v, hv⟩
      refine ⟨?_, fun vB aB hB ↦ ?_⟩
      · obtain ⟨a, hmove⟩ := h.exists_isLegalColorMove_of_none hv
        exact ⟨v, a, hmove⟩
      · by_cases huncol : ∃ u : Fin 4 × Fin n, Function.update c vB (some aB) u = none
        · obtain ⟨vA, aA, docs₂, specials₂, hA, h₂⟩ := step_validGridState h hB huncol
          exact Or.inr ⟨vA, aA, hA, docs₂, specials₂, h₂⟩
        · exact Or.inl fun w ↦ Option.isSome_iff_ne_none.mpr fun hw ↦ huncol ⟨w, hw⟩

/-- **Theorem 1 (upper bound)** (`arXiv:2412.17668v1`, Section 3): for every $n \in \mathbb{N}$
(in particular every $n \ge 1$), $\chi_g(P_4 \square P_n) \le 4$. -/
theorem gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_four (n : ℕ) :
    (pathGraph 4 □ pathGraph n).gameChromaticNumber ≤ 4 :=
  gameChromaticNumber_le_of_aliceWins (aliceWinsColoringGame_pathGraph_four_boxProd_pathGraph n)

/-- **Theorem 1 (exact value)** (`arXiv:2412.17668v1`, Section 3): for every $n \ge 18$,
$\chi_g(P_4 \square P_n) = 4$. -/
theorem gameChromaticNumber_pathGraph_four_boxProd_pathGraph_eq_four {n : ℕ} (hn : 18 ≤ n) :
    (pathGraph 4 □ pathGraph n).gameChromaticNumber = 4 :=
  le_antisymm (gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_four n)
    (four_le_gameChromaticNumber_pathGraph_four_boxProd_pathGraph hn)

end MainTheorem

end Papers.arxiv_2412_17668
