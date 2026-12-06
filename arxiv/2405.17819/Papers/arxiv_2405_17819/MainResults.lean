module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.CliqueThreeBound
public import Papers.arxiv_2405_17819.ContainsF1
public import Papers.arxiv_2405_17819.ContainsF2F3
public import Papers.arxiv_2405_17819.ExtremalGraphs

/-!
# Structural Dichotomy, Optimal $\chi$-Binding Function, and Extremal Characterization

Assembly of the main structural dichotomy for $\omega(G) \ge 4$, the chromatic upper bound
$\chi(G) \le \lceil(5\omega(G) - 1)/4\rceil$, the optimal $\chi$-binding function $\phi$
(`optChiBound`) for $(P_2 + P_3, \mathrm{gem})$-free graphs, the characterization of extremal
graphs for $\omega(G) \ge 6$ versus $\omega(G) \in \{4, 5\}$, and concrete non-vacuity witnesses
from Arnab Char and T. Karthick, *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs*
(`arXiv:2405.17819v1`, Section 1 and Section 4.4).

## Main declarations

- **Structural dichotomy for `ω(G) ≥ 4`**: `inClassC_or_chromaticNumber_le_of_four_le_cliqueNum`.
- **Chromatic bound for `ω(G) ≥ 4`**: `chromaticNumber_le_ceil_of_four_le_cliqueNum`.
- **Uniform `optChiBound` bound & smallest `\chi`-binding function**:
  `chromaticNumber_le_optChiBound`, `isChiBindingFunction_optChiBound`,
  `isSmallestChiBindingFunction_optChiBound`, `sSup_chromaticNumber_eq_optChiBound`.
- **Characterization of extremal graphs**:
  `chromaticNumber_eq_ceil_iff_inClassCAt` (`6 ≤ ω(G)`),
  `exists_extremal_cliqueNum_mem_four_five_not_inClassC` (`ω(H) ∈ {4, 5}`).
- **Intended-domain non-vacuity witnesses**:
  `nonvacuity_cliqueThree_coSchlafli`, `nonvacuity_structure_inClassC_tableOne`,
  `nonvacuity_structure_not_inClassC_gStar`, `nonvacuity_characterization_six_le`.

## Source correspondence

- **Section 1, lines 117–119 & Section 4.4, lines 767–770 (`structhm`)**:
  `inClassC_or_chromaticNumber_le_of_four_le_cliqueNum`.
- **Section 1, lines 124–129 (`thm:p2p3-bnd`)**:
  `chromaticNumber_le_ceil_of_four_le_cliqueNum`.
- **Section 1, lines 131–158 (`thm:p2p3-bndopt` / `optchrombd`)**:
  `chromaticNumber_le_optChiBound`, `isChiBindingFunction_optChiBound`,
  `isSmallestChiBindingFunction_optChiBound`, `sSup_chromaticNumber_eq_optChiBound`.
- **Section 1, lines 166–173 (`optattaingr`)**:
  `chromaticNumber_eq_ceil_iff_inClassCAt`,
  `exists_extremal_cliqueNum_mem_four_five_not_inClassC`.

## Formalization Notes

See `README.md#formalization-notes` for the parameter note (`t ∈ {4, 5}` vs `t ∈ {3, 4}`) in the
proof of part (ii) of
the extremal characterization (`cliqueNum_gStarBlowup_three_notMem`).
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph

/-! ### 1. Structural Dichotomy and Chromatic Bound for `ω(G) ≥ 4` -/

section StructureAndBound

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≥ 4` either belongs to class
`\mathcal{C}` (`InClassC G`) or satisfies `χ(G) ≤ ω(G) + 1` (via the Strong Perfect Graph
Theorem). -/
theorem inClassC_or_chromaticNumber_le_of_four_le_cliqueNum
    (hG : IsP2P3GemFree G) (hω : 4 ≤ G.cliqueNum) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  by_cases hC5 : G.IsInducedSubgraphFree (cycleGraph 5)
  · right
    rw [hG.chromaticNumber_eq_cliqueNum_of_cycleFive_free hC5]
    exact le_self_add
  · have hc_ne : Nonempty (cycleGraph 5 ↪g G) :=
      not_isEmpty_iff.mp fun he ↦ hC5 ((isInducedSubgraphFree_iff G (cycleGraph 5)).mpr he)
    obtain ⟨c⟩ := hc_ne
    by_cases hF1 : G.IsInducedSubgraphFree specialF1
    · by_cases hF2 : G.IsInducedSubgraphFree specialF2
      · by_cases hF3 : G.IsInducedSubgraphFree specialF3
        · exact absurd (cliqueNum_le_three_of_cycleFive_F123_free hG c hF1 hF2 hF3) (by omega)
        · have hF3_ne : Nonempty (specialF3 ↪g G) :=
            not_isEmpty_iff.mp fun he ↦ hF3 ((isInducedSubgraphFree_iff G specialF3).mpr he)
          exact .inr (chromaticNumber_le_of_specialF3 hG hF1 hF2 hF3_ne)
      · have hF2_ne : Nonempty (specialF2 ↪g G) :=
          not_isEmpty_iff.mp fun he ↦ hF2 ((isInducedSubgraphFree_iff G specialF2).mpr he)
        exact .inr (chromaticNumber_le_of_specialF2 hG hF1 hF2_ne)
    · have hF1_ne : Nonempty (specialF1 ↪g G) :=
        not_isEmpty_iff.mp fun he ↦ hF1 ((isInducedSubgraphFree_iff G specialF1).mpr he)
      exact inClassC_or_chromaticNumber_le_of_specialF1 hG hF1_ne

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≥ 4` satisfies
`χ(G) ≤ ⌈(5 ω(G) - 1) / 4⌉` (via the Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_ceil_of_four_le_cliqueNum
    (hG : IsP2P3GemFree G) (hω : 4 ≤ G.cliqueNum) :
    G.chromaticNumber ≤ (⌈((5 : ℚ) * G.cliqueNum - 1) / 4⌉₊ : ℕ∞) := by
  rcases inClassC_or_chromaticNumber_le_of_four_le_cliqueNum hG hω with hC | hle
  · exact hC.chromaticNumber_le
  · refine hle.trans ?_
    rw [← optChiBound_of_four_le hω]
    exact_mod_cast add_one_le_optChiBound_of_four_le hω

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` satisfies `χ(G) ≤ optChiBound ω(G)` (via the
Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_optChiBound (hG : IsP2P3GemFree G) :
    G.chromaticNumber ≤ (optChiBound G.cliqueNum : ℕ∞) := by
  classical
  rcases (by omega : G.cliqueNum = 0 ∨ G.cliqueNum = 1 ∨ G.cliqueNum = 2 ∨
      G.cliqueNum = 3 ∨ 4 ≤ G.cliqueNum) with h0 | h1 | h2 | h3 | h4
  · have hemp : IsEmpty V := ⟨fun v ↦ by
      have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp
      have hle := hcl.card_le_cliqueNum
      simp [h0] at hle⟩
    rw [h0, optChiBound_zero, chromaticNumber_eq_zero_of_isEmpty]
    rfl
  · have hcol : G.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {u v} hadj _ ↦ by
      have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rintro x (rfl | rfl) y (rfl | rfl) hne
        exacts [absurd rfl hne, hadj, hadj.symm, absurd rfl hne]
      have hle := hcl.card_le_cliqueNum
      rw [Finset.card_pair hadj.ne, h1] at hle
      omega⟩
    rw [h1, optChiBound_one]
    simpa using hcol.chromaticNumber_le
  · rw [h2, optChiBound_two]
    exact chromaticNumber_le_four_of_isP2P3GemFree_cliqueNum_le_two hG h2.le
  · rw [h3, optChiBound_three]
    exact chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three hG h3
  · rw [optChiBound_of_four_le h4]
    exact chromaticNumber_le_ceil_of_four_le_cliqueNum hG h4

end StructureAndBound

/-! ### 2. Smallest `\chi`-Binding Function for `(P₂ + P₃, gem)`-Free Graphs -/

section OptimalChiBound

/-- `optChiBound` is a `\chi`-binding function for the class of finite `(P₂ + P₃, gem)`-free graphs
(via the Strong Perfect Graph Theorem). -/
theorem isChiBindingFunction_optChiBound :
    IsChiBindingFunction (@IsP2P3GemFree) optChiBound :=
  ⟨optChiBound_one, fun x _ ↦ le_optChiBound x,
    fun _ _ _ _ hG ↦ chromaticNumber_le_optChiBound hG⟩

/-- `optChiBound` (`\phi(1) = 1`, `\phi(2) = 4`, `\phi(3) = 6`, `\phi(x) = \lceil(5x - 1)/4\rceil`
for `x ≥ 4`) is the smallest `\chi`-binding function for the class of finite `(P₂ + P₃, gem)`-free
graphs (via the Strong Perfect Graph Theorem). -/
theorem isSmallestChiBindingFunction_optChiBound :
    IsSmallestChiBindingFunction (@IsP2P3GemFree) optChiBound :=
  (IsSmallestChiBindingFunction.of_attainment
    isChiBindingFunction_optChiBound exists_p2p3GemFree_extremal).1

/-- Explicit `sSup` formula `f^*(k) = \max\{\chi(G) \mid G \in \mathcal{P}, \omega(G) = k\}` for
every `k ≥ 1`: the maximum chromatic number among finite nonempty `(P₂ + P₃, gem)`-free graphs with
clique number `k` equals `optChiBound k` (via the Strong Perfect Graph Theorem). -/
theorem sSup_chromaticNumber_eq_optChiBound (k : ℕ) (hk : 1 ≤ k) :
    sSup { n : ℕ | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      IsP2P3GemFree G ∧ G.cliqueNum = k ∧ G.chromaticNumber = (n : ℕ∞) } = optChiBound k :=
  (IsSmallestChiBindingFunction.of_attainment
    isChiBindingFunction_optChiBound exists_p2p3GemFree_extremal).2 k hk

end OptimalChiBound

/-! ### 3. Characterization of Extremal `(P₂ + P₃, gem)`-Free Graphs -/

section ExtremalCharacterization

/-- For any finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≥ 6`, `G` attains the upper bound
`χ(G) = ⌈(5 ω(G) - 1) / 4⌉` if and only if `G ∈ \mathcal{C}_{ω(G)}` (`InClassCAt G.cliqueNum G`,
via the Strong Perfect Graph Theorem). -/
theorem chromaticNumber_eq_ceil_iff_inClassCAt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) (hω : 6 ≤ G.cliqueNum) :
    G.chromaticNumber = (⌈((5 : ℚ) * G.cliqueNum - 1) / 4⌉₊ : ℕ∞) ↔
      InClassCAt G.cliqueNum G := by
  refine ⟨fun hchi ↦ ?_, fun hC ↦ hC.2.2⟩
  have hω4 : 4 ≤ G.cliqueNum := by omega
  rcases inClassC_or_chromaticNumber_le_of_four_le_cliqueNum hG hω4 with hC | hle
  · exact ⟨hC, rfl, hchi⟩
  · exfalso
    rw [hchi, ← optChiBound_of_four_le hω4] at hle
    have hle_nat : optChiBound G.cliqueNum ≤ G.cliqueNum + 1 := by exact_mod_cast hle
    have hlt := add_one_lt_optChiBound_of_six_le hω
    omega

/-- There exists a finite nonempty `(P₂ + P₃, gem)`-free graph `H` outside `\mathcal{C}` with
`ω(H) ∈ {4, 5}` and `χ(H) = ⌈(5 ω(H) - 1) / 4⌉` (proved under standard Lean axioms). -/
theorem exists_extremal_cliqueNum_mem_four_five_not_inClassC :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (H : SimpleGraph V),
      IsP2P3GemFree H ∧ H.cliqueNum ∈ ({4, 5} : Set ℕ) ∧
        H.chromaticNumber = (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ : ℕ∞) ∧
        ¬ InClassC H :=
  exists_p2p3GemFree_extremal_not_inClassC

end ExtremalCharacterization

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness at `ω = 3`: the 27-vertex Co-Schläfli graph satisfies the hypotheses of
`chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three` and achieves equality `χ = 6`. -/
theorem nonvacuity_cliqueThree_coSchlafli :
    IsP2P3GemFree coSchlafliGraph ∧
      coSchlafliGraph.cliqueNum = 3 ∧
      coSchlafliGraph.chromaticNumber = 6 :=
  ⟨isP2P3GemFree_coSchlafliGraph, cliqueNum_coSchlafliGraph, chromaticNumber_coSchlafliGraph⟩

/-- Non-vacuity witness for the `InClassC` branch of the structural dichotomy across all `k ≥ 4`:
`tableOneGraph k` is `(P₂ + P₃, gem)`-free with `ω = k`, belongs to `\mathcal{C}`, and achieves
`χ = ⌈(5k - 1)/4⌉`. -/
theorem nonvacuity_structure_inClassC_tableOne {k : ℕ} (hk : 4 ≤ k) :
    IsP2P3GemFree (tableOneGraph k) ∧
      (tableOneGraph k).cliqueNum = k ∧
      InClassC (tableOneGraph k) ∧
      (tableOneGraph k).chromaticNumber = (⌈((5 : ℚ) * k - 1) / 4⌉₊ : ℕ∞) :=
  ⟨isP2P3GemFree_tableOneGraph hk, cliqueNum_tableOneGraph k,
    inClassC_tableOneGraph hk, chromaticNumber_tableOneGraph hk⟩

/-- Non-vacuity witness for the `¬ InClassC` branch of the structural dichotomy: `gStarBlowup 4`
is `(P₂ + P₃, gem)`-free with `ω = 4`, lies outside `\mathcal{C}`, and achieves `χ = ω + 1 = 5`. -/
theorem nonvacuity_structure_not_inClassC_gStar :
    IsP2P3GemFree (gStarBlowup 4) ∧
      (gStarBlowup 4).cliqueNum = 4 ∧
      ¬ InClassC (gStarBlowup 4) ∧
      (gStarBlowup 4).chromaticNumber = 5 :=
  ⟨isP2P3GemFree_gStarBlowup (by decide), cliqueNum_gStarBlowup (by decide),
    not_inClassC_gStarBlowup 4, chromaticNumber_gStarBlowup (by decide)⟩

/-- Non-vacuity witness for the extremal characterization across all `k ≥ 6`: `tableOneGraph k`
satisfies `IsP2P3GemFree`, `6 ≤ ω`, and both sides of `chromaticNumber_eq_ceil_iff_inClassCAt`. -/
theorem nonvacuity_characterization_six_le {k : ℕ} (hk : 6 ≤ k) :
    IsP2P3GemFree (tableOneGraph k) ∧
      6 ≤ (tableOneGraph k).cliqueNum ∧
      InClassCAt (tableOneGraph k).cliqueNum (tableOneGraph k) := by
  have hk4 : 4 ≤ k := by omega
  refine ⟨isP2P3GemFree_tableOneGraph hk4, ?_, ?_⟩
  · rw [cliqueNum_tableOneGraph k]; exact hk
  · rw [cliqueNum_tableOneGraph k]; exact inClassCAt_tableOneGraph hk4

end NonVacuity

end Papers.arxiv_2405_17819
