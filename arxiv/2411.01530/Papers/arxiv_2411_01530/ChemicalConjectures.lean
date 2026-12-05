module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Knor, Riste Škrekovski, Slobodan
   Filipovski, Darko Dimitrov, "Extremizing antiregular graphs by modifying total
   $\sigma$-irregularity", arXiv:2411.01530, https://arxiv.org/abs/2411.01530. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01530.ChemicalGraphs
public import PaperLib.Combinatorics.SimpleGraph.Antiregular

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Antiregular Analogy, Chemical Conjectures, and Continuous Relaxation

Formalization under standard Lean axioms of the concluding chemical-graph material in Section 2.3
of Knor–Škrekovski–Filipovski–Dimitrov (`arXiv:2411.01530`, `irreg-revision.tex`, lines 434–460):

1. **Antiregular degree-multiplicity analogy**: in every antiregular graph (and specifically in
   `antiregularGraph n` for `n ≥ 2`), every occurring degree has multiplicity `1` or `2`, so any
   two nonzero degree multiplicities differ by at most `1`. Any chemical degree-count tuple
   satisfying `chemMaxCountsMatch` (`7 ≤ n`) likewise has all four counts in `{n / 4, n / 4 + 1}`,
   so all pairwise multiplicity differences are at most `1`.
2. **Chemical conjectures** (`\label{conj:chemical1/n}` and constant-exponent conjecture): canonical
   `Prop` predicates `ConjectureChemicalOneOverN` and `ConjectureChemicalConst`, definitional and
   logical characterisations, arbitrary finite vertex-type transport, decomposition into matching
   maximality and maximizer uniqueness, and the implication from all `c ∈ (0, 1)` to `1 / n`.
3. **Continuous relaxation and asymptotic behavior**: the real quadratic objective `chemContObj`,
   evaluation bridge `sigmaTotalPowerIrregularity_one_div_eq_chemContObj`, global maximizer
   `(chemOptX1 n, chemOptX2 n, chemOptX2 n, chemOptX1 n)` with uniqueness (`chemContObj_le_chemOpt`,
   `chemContObj_eq_chemOpt_iff`), asymptotic shifts `chemOptX1 n - n / 4 → (1 / 8) * Real.log 3`
   and `chemOptX2 n - n / 4 → -(1 / 8) * Real.log 3`, strict separation `n / 4 < chemOptX1 n`,
   and a concrete non-vacuity witness at `n = 8` showing `(2, 2, 2, 2)` is strictly suboptimal for
   `chemContObj 8`.

## Main declarations

- `degCount_pos_iff_mem_degreeFinset`, `degCount_eq_one_or_two_of_isAntiregular`,
  `abs_sub_degCount_le_one_of_isAntiregular`, `degCount_antiregularGraph`,
  `degCount_antiregularGraph_eq_one_or_two`, `abs_sub_degCount_antiregularGraph_le_one`,
  `chemMaxCountsMatch_eq_div_or_add_one`, `chemMaxCountsMatch_abs_sub_le_one`,
  `chemMaxCountsMatch_degCount_abs_sub_le_one`,
  `isChemical_maximizer_abs_sub_degCount_le_one`.
- `ConjectureChemicalOneOverN`, `conjectureChemicalOneOverN_def`,
  `conjectureChemicalOneOverN_iff`, `ConjectureChemicalConst`, `conjectureChemicalConst_def`,
  `conjectureChemicalConst_iff`, `conjectureChemicalOneOverN_iff_forall_fintype`,
  `conjectureChemicalConst_iff_forall_fintype`,
  `conjectureChemicalOneOverN_iff_maximizer_and_only_if`,
  `conjectureChemicalConst_iff_maximizer_and_only_if`,
  `forall_conjectureChemicalConst_imp_oneOverN`.
- `chemContObj`, `chemContObj_def`, `sigmaTotalPowerIrregularity_one_div_eq_chemContObj`,
  `chemOptX1`, `chemOptX1_def`, `chemOptX2`, `chemOptX2_def`, `chemOpt_pos_and_sum`,
  `chemContObj_le_chemOpt`, `chemContObj_eq_chemOpt_iff`, `quarter_lt_chemOptX1`,
  `chemOptX2_lt_quarter`, `tendsto_chemOptX1_sub`, `tendsto_chemOptX2_sub`,
  `chemContObj_fin8_witness`.

## Source correspondence

Corresponds to `irreg-revision.tex`:
- Lines 434–436 (antiregular degree-multiplicity analogy to `\label{thm:chem_max}`):
  `degCount_eq_one_or_two_of_isAntiregular`, `abs_sub_degCount_le_one_of_isAntiregular`,
  `degCount_antiregularGraph`, `degCount_antiregularGraph_eq_one_or_two`,
  `abs_sub_degCount_antiregularGraph_le_one`, `chemMaxCountsMatch_abs_sub_le_one`,
  `isChemical_maximizer_abs_sub_degCount_le_one`.
- Lines 440–447 (`\label{conj:chemical1/n}` and constant-exponent conjecture):
  `ConjectureChemicalOneOverN`, `ConjectureChemicalConst`,
  `conjectureChemicalOneOverN_iff_forall_fintype`,
  `conjectureChemicalConst_iff_forall_fintype`,
  `conjectureChemicalOneOverN_iff_maximizer_and_only_if`,
  `forall_conjectureChemicalConst_imp_oneOverN`.
- Lines 449–460 (continuous quadratic optimization and limit): `chemContObj`, `chemOptX1`,
  `chemOptX2`, `chemOpt_pos_and_sum`, `chemContObj_le_chemOpt`, `chemContObj_eq_chemOpt_iff`,
  `tendsto_chemOptX1_sub`, `tendsto_chemOptX2_sub`, `chemContObj_fin8_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_01530

open SimpleGraph
open scoped Finset

/-! ### 1. Antiregular Degree-Multiplicity Analogy -/

section AntiregularMultiplicityAnalogy

/-- The degree multiplicity `degCount G d` is strictly positive if and only if `d` occurs as a
vertex degree in `G`. -/
theorem degCount_pos_iff_mem_degreeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    0 < degCount G d ↔ d ∈ G.degreeFinset := by
  rw [degCount_def, Finset.card_pos, G.mem_degreeFinset_iff]
  constructor
  · rintro ⟨v, hv⟩
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.2⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Every occurring degree in an antiregular graph has multiplicity `1` or `2`. -/
theorem degCount_eq_one_or_two_of_isAntiregular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAntiregular)
    {d : ℕ} (hd : d ∈ G.degreeFinset) :
    degCount G d = 1 ∨ degCount G d = 2 := by
  obtain ⟨d₀, hd₀_eq, _⟩ := hG.existsUnique_degree_card_eq_two
  by_cases h : d = d₀
  · right
    rw [degCount_def, h]
    exact hd₀_eq
  · left
    rw [degCount_def]
    exact hG.card_filter_degree_eq_one_of_ne (by omega) hd h

/-- Every degree with nonzero multiplicity in an antiregular graph has multiplicity `1` or `2`. -/
theorem degCount_eq_one_or_two_of_isAntiregular_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAntiregular)
    {d : ℕ} (hd : 0 < degCount G d) :
    degCount G d = 1 ∨ degCount G d = 2 :=
  degCount_eq_one_or_two_of_isAntiregular hG ((degCount_pos_iff_mem_degreeFinset G d).mp hd)

/-- In any antiregular graph, any two occurring degrees have multiplicities differing by at most
`1`. -/
theorem abs_sub_degCount_le_one_of_isAntiregular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAntiregular)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ G.degreeFinset) (hd₂ : d₂ ∈ G.degreeFinset) :
    |(degCount G d₁ : ℤ) - (degCount G d₂ : ℤ)| ≤ 1 := by
  have h1 := degCount_eq_one_or_two_of_isAntiregular hG hd₁
  have h2 := degCount_eq_one_or_two_of_isAntiregular hG hd₂
  rw [abs_le]
  constructor <;> omega

/-- In any antiregular graph, any two degrees with nonzero multiplicities have multiplicities
differing by at most `1`. -/
theorem abs_sub_degCount_le_one_of_isAntiregular_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAntiregular)
    {d₁ d₂ : ℕ} (hd₁ : 0 < degCount G d₁) (hd₂ : 0 < degCount G d₂) :
    |(degCount G d₁ : ℤ) - (degCount G d₂ : ℤ)| ≤ 1 :=
  abs_sub_degCount_le_one_of_isAntiregular hG
    ((degCount_pos_iff_mem_degreeFinset G d₁).mp hd₁)
    ((degCount_pos_iff_mem_degreeFinset G d₂).mp hd₂)

/-- Complete `degCount` formula for the canonical connected antiregular graph
`antiregularGraph n` (`2 ≤ n`). -/
theorem degCount_antiregularGraph {n d : ℕ} (hn : 2 ≤ n) :
    degCount (antiregularGraph n) d =
      if d = n / 2 then 2 else if d ∈ Finset.Icc 1 (n - 1) then 1 else 0 := by
  rw [degCount_def]
  exact card_filter_degree_antiregularGraph hn

/-- In `antiregularGraph n` (`2 ≤ n`), every occurring degree `d ∈ Finset.Icc 1 (n - 1)` has
multiplicity `1` or `2`. -/
theorem degCount_antiregularGraph_eq_one_or_two {n d : ℕ} (hn : 2 ≤ n)
    (hd : d ∈ Finset.Icc 1 (n - 1)) :
    degCount (antiregularGraph n) d = 1 ∨ degCount (antiregularGraph n) d = 2 := by
  rw [← degreeFinset_antiregularGraph hn] at hd
  exact degCount_eq_one_or_two_of_isAntiregular (isAntiregular_antiregularGraph hn) hd

/-- In `antiregularGraph n` (`2 ≤ n`), any two occurring degrees `d₁, d₂ ∈ Finset.Icc 1 (n - 1)`
have multiplicities differing by at most `1`. -/
theorem abs_sub_degCount_antiregularGraph_le_one {n d₁ d₂ : ℕ} (hn : 2 ≤ n)
    (hd₁ : d₁ ∈ Finset.Icc 1 (n - 1)) (hd₂ : d₂ ∈ Finset.Icc 1 (n - 1)) :
    |(degCount (antiregularGraph n) d₁ : ℤ) - (degCount (antiregularGraph n) d₂ : ℤ)| ≤ 1 := by
  rw [← degreeFinset_antiregularGraph hn] at hd₁ hd₂
  exact abs_sub_degCount_le_one_of_isAntiregular (isAntiregular_antiregularGraph hn) hd₁ hd₂

/-- Every tuple `(a₁, a₂, a₃, a₄)` satisfying `chemMaxCountsMatch n a₁ a₂ a₃ a₄` (`7 ≤ n`) has
all four entries in `{n / 4, n / 4 + 1}`. -/
theorem chemMaxCountsMatch_eq_div_or_add_one {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hmatch : chemMaxCountsMatch n a₁ a₂ a₃ a₄) :
    (a₁ = n / 4 ∨ a₁ = n / 4 + 1) ∧
      (a₂ = n / 4 ∨ a₂ = n / 4 + 1) ∧
      (a₃ = n / 4 ∨ a₃ = n / 4 + 1) ∧
      (a₄ = n / 4 ∨ a₄ = n / 4 + 1) := by
  rw [chemMaxCountsMatch_iff_exists hn] at hmatch
  rcases hmatch with ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ⟨ha1, ha2, ha3, ha4⟩ | ⟨ha1, ha2, ha3, ha4⟩⟩ <;>
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every tuple `(a₁, a₂, a₃, a₄)` satisfying `chemMaxCountsMatch n a₁ a₂ a₃ a₄` (`7 ≤ n`) has
pairwise multiplicity differences at most `1`. -/
theorem chemMaxCountsMatch_abs_sub_le_one {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hmatch : chemMaxCountsMatch n a₁ a₂ a₃ a₄) :
    let a : Fin 4 → ℕ := ![a₁, a₂, a₃, a₄]
    ∀ i j : Fin 4, |(a i : ℤ) - (a j : ℤ)| ≤ 1 := by
  intro a i j
  have hbal := chemMaxCountsMatch_eq_div_or_add_one hn hmatch
  have hi : a i = n / 4 ∨ a i = n / 4 + 1 := by fin_cases i <;> tauto
  have hj : a j = n / 4 ∨ a j = n / 4 + 1 := by fin_cases j <;> tauto
  rw [abs_le]
  constructor <;> omega

/-- If a graph `G` satisfies `chemMaxCountsMatch n (degCount G 1) ... (degCount G 4)` (`7 ≤ n`),
then any two degree multiplicities among degrees `1, 2, 3, 4` differ by at most `1`. -/
theorem chemMaxCountsMatch_degCount_abs_sub_le_one {V : Type*} [Fintype V] {n : ℕ}
    (hn : 7 ≤ n) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmatch : chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3)
      (degCount G 4))
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 4) (hj : j ∈ Finset.Icc 1 4) :
    |(degCount G i : ℤ) - (degCount G j : ℤ)| ≤ 1 := by
  have hbal := chemMaxCountsMatch_eq_div_or_add_one hn hmatch
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi4⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj4⟩
  have hi' : degCount G i = n / 4 ∨ degCount G i = n / 4 + 1 := by
    interval_cases i <;> tauto
  have hj' : degCount G j = n / 4 ∨ degCount G j = n / 4 + 1 := by
    interval_cases j <;> tauto
  rw [abs_le]
  constructor <;> omega

/-- Every extremal chemical graph maximizing `sigmaTotalPowerIrregularity p` in the regime
`0 < p ≤ logb 3 (3 * n ^ 2 / (3 * n ^ 2 - 8))` (`7 ≤ n`) has degree multiplicities on
`{1, 2, 3, 4}` differing pairwise by at most `1`. -/
theorem isChemical_maximizer_abs_sub_degCount_le_one {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 7 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8)))
    {G : SimpleGraph V} [DecidableRel G.Adj] (hGc : IsChemical G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
      H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 4) (hj : j ∈ Finset.Icc 1 4) :
    |(degCount G i : ℤ) - (degCount G j : ℤ)| ≤ 1 :=
  chemMaxCountsMatch_degCount_abs_sub_le_one hn
    ((thm_chem_max_iff hcard hn p hp0 hp G hGc).mp hmax) hi hj

end AntiregularMultiplicityAnalogy

/-! ### 2. Chemical Conjectures -/

section ChemicalConjectures

/-- Conjecture for `f(n) = 1 / n`: for every `n ≥ 7`, a connected chemical graph `G` on `Fin n`
maximizes `sigmaTotalPowerIrregularity (1 / n)` among all chemical graphs on `Fin n` if and only if
its degree multiplicities satisfy `chemMaxCountsMatch`. -/
def ConjectureChemicalOneOverN : Prop :=
  ∀ {n : ℕ}, 7 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
      ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
          H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
            G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) ↔
        chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4))

/-- Definitional unfolding of `ConjectureChemicalOneOverN`. -/
theorem conjectureChemicalOneOverN_def :
    ConjectureChemicalOneOverN ↔
      ∀ {n : ℕ}, 7 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
          ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
              H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
                G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) ↔
            chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4)) :=
  Iff.rfl

/-- Logical characterization of `ConjectureChemicalOneOverN`. -/
@[simp, grind =]
theorem conjectureChemicalOneOverN_iff :
    ConjectureChemicalOneOverN ↔
      ∀ {n : ℕ}, 7 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
          ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
              H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
                G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) ↔
            chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4)) :=
  Iff.rfl

/-- Constant-exponent chemical conjecture for `c ∈ (0, 1)`: for every `n ≥ 7`, a connected
chemical graph `G` on `Fin n` maximizes `sigmaTotalPowerIrregularity c` among all chemical graphs
on `Fin n` if and only if its degree multiplicities satisfy `chemMaxCountsMatch`. -/
def ConjectureChemicalConst (c : ℝ) : Prop :=
  0 < c → c < 1 →
    ∀ {n : ℕ}, 7 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
        ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
            H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) ↔
          chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4))

/-- Definitional unfolding of `ConjectureChemicalConst`. -/
theorem conjectureChemicalConst_def (c : ℝ) :
    ConjectureChemicalConst c ↔
      (0 < c → c < 1 →
        ∀ {n : ℕ}, 7 ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
            ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
                H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) ↔
              chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4))) :=
  Iff.rfl

/-- Logical characterization of `ConjectureChemicalConst`. -/
@[simp, grind =]
theorem conjectureChemicalConst_iff (c : ℝ) :
    ConjectureChemicalConst c ↔
      (0 < c → c < 1 →
        ∀ {n : ℕ}, 7 ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
            ((∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
                H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) ↔
              chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4))) :=
  Iff.rfl

private lemma chemMax_fintype_transport {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (p : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hGc : IsChemical G)
    (hfin : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj], IsChemical G' →
      ((∀ (H' : SimpleGraph (Fin n)) [DecidableRel H'.Adj], IsChemical H' →
          H'.sigmaTotalPowerIrregularity p ≤ G'.sigmaTotalPowerIrregularity p) ↔
        chemMaxCountsMatch n (degCount G' 1) (degCount G' 2) (degCount G' 3) (degCount G' 4))) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
      H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) ↔
      chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let iso : G ≃g G' := Iso.map e G
  have hiff := hfin G' ((Iso.isChemical_iff iso).mp hGc)
  rw [Iso.degCount_eq iso 1, Iso.degCount_eq iso 2, Iso.degCount_eq iso 3,
    Iso.degCount_eq iso 4, ← hiff, Iso.sigmaTotalPowerIrregularity_eq iso p]
  constructor
  · intro hmax H' _ hH'c
    let H : SimpleGraph V := H'.comap e
    let isoH : H ≃g H' := Iso.comap e H'
    rw [← Iso.sigmaTotalPowerIrregularity_eq isoH p]
    exact hmax H ((Iso.isChemical_iff isoH).mpr hH'c)
  · intro hmax H _ hHc
    let H' : SimpleGraph (Fin n) := H.map e.toEmbedding
    let isoH : H ≃g H' := Iso.map e H
    rw [Iso.sigmaTotalPowerIrregularity_eq isoH p]
    exact hmax H' ((Iso.isChemical_iff isoH).mp hHc)

private lemma chemMax_fin_of_fintype_ulift {n : ℕ} (hn : 7 ≤ n) (p : ℕ → ℝ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hGc : IsChemical G)
    (huniv : ∀ {V : Type*} [Fintype V] {m : ℕ}, Fintype.card V = m → 7 ≤ m →
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], IsChemical G' →
        ((∀ (H' : SimpleGraph V) [DecidableRel H'.Adj], IsChemical H' →
            H'.sigmaTotalPowerIrregularity (p m) ≤ G'.sigmaTotalPowerIrregularity (p m)) ↔
          chemMaxCountsMatch m (degCount G' 1) (degCount G' 2) (degCount G' 3)
            (degCount G' 4))) :
    (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
      H.sigmaTotalPowerIrregularity (p n) ≤ G.sigmaTotalPowerIrregularity (p n)) ↔
      chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) := by
  classical
  let e : ULift (Fin n) ≃ Fin n := Equiv.ulift
  let G' : SimpleGraph (ULift (Fin n)) := G.comap e
  let iso : G' ≃g G := Iso.comap e G
  have hcard : Fintype.card (ULift (Fin n)) = n := by simp
  have hiff := huniv hcard hn G' ((Iso.isChemical_iff iso).mpr hGc)
  rw [← Iso.degCount_eq iso 1, ← Iso.degCount_eq iso 2, ← Iso.degCount_eq iso 3,
    ← Iso.degCount_eq iso 4, ← hiff, ← Iso.sigmaTotalPowerIrregularity_eq iso (p n)]
  constructor
  · intro hmax H' _ hH'c
    let H : SimpleGraph (Fin n) := H'.comap e.symm
    let isoH : H ≃g H' := Iso.comap e.symm H'
    rw [← Iso.sigmaTotalPowerIrregularity_eq isoH (p n)]
    exact hmax H ((Iso.isChemical_iff isoH).mpr hH'c)
  · intro hmax H _ hHc
    let H' : SimpleGraph (ULift (Fin n)) := H.comap e
    let isoH : H' ≃g H := Iso.comap e H
    rw [← Iso.sigmaTotalPowerIrregularity_eq isoH (p n)]
    exact hmax H' ((Iso.isChemical_iff isoH).mpr hHc)

/-- Equivalence of `ConjectureChemicalOneOverN` with universal quantification over all finite
vertex types `V` of cardinality `n ≥ 7`. -/
theorem conjectureChemicalOneOverN_iff_forall_fintype :
    ConjectureChemicalOneOverN ↔
      ∀ {V : Type*} [Fintype V] {n : ℕ}, Fintype.card V = n → 7 ≤ n →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsChemical G →
          ((∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
              H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
                G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) ↔
            chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4)) :=
  ⟨fun h _ _ _ hcard hn G _ hGc ↦ chemMax_fintype_transport hcard _ G hGc (h hn),
   fun h _ hn G _ hGc ↦ chemMax_fin_of_fintype_ulift hn (fun m ↦ 1 / (m : ℝ)) G hGc h⟩

/-- Equivalence of `ConjectureChemicalConst c` with universal quantification over all finite
vertex types `V` of cardinality `n ≥ 7`. -/
theorem conjectureChemicalConst_iff_forall_fintype (c : ℝ) :
    ConjectureChemicalConst c ↔
      (0 < c → c < 1 →
        ∀ {V : Type*} [Fintype V] {n : ℕ}, Fintype.card V = n → 7 ≤ n →
          ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsChemical G →
            ((∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
                H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) ↔
              chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3)
                (degCount G 4))) :=
  ⟨fun h hc0 hc1 _ _ _ hcard hn G _ hGc ↦
      chemMax_fintype_transport hcard _ G hGc (h hc0 hc1 hn),
   fun h hc0 hc1 _ hn G _ hGc ↦ chemMax_fin_of_fintype_ulift hn (fun _ ↦ c) G hGc (h hc0 hc1)⟩

/-- Equivalence decomposing `ConjectureChemicalOneOverN` into the conjunction of "every matching
chemical graph maximizes `sigmaTotalPowerIrregularity (1 / n)`" and "every maximizer matches
`chemMaxCountsMatch`". -/
theorem conjectureChemicalOneOverN_iff_maximizer_and_only_if :
    ConjectureChemicalOneOverN ↔
      (∀ {n : ℕ}, 7 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
          chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) →
          ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
            H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
              G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) ∧
      (∀ {n : ℕ}, 7 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
          (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
            H.sigmaTotalPowerIrregularity (1 / (n : ℝ)) ≤
              G.sigmaTotalPowerIrregularity (1 / (n : ℝ))) →
          chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4)) :=
  ⟨fun h ↦ ⟨fun hn G _ hGc hm ↦ (h hn G hGc).mpr hm, fun hn G _ hGc hm ↦ (h hn G hGc).mp hm⟩,
   fun ⟨h1, h2⟩ _ hn G _ hGc ↦ ⟨h2 hn G hGc, h1 hn G hGc⟩⟩

/-- Equivalence decomposing `ConjectureChemicalConst c` into the conjunction of "every matching
chemical graph maximizes `sigmaTotalPowerIrregularity c`" and "every maximizer matches
`chemMaxCountsMatch`" for `c ∈ (0, 1)`. -/
theorem conjectureChemicalConst_iff_maximizer_and_only_if (c : ℝ) :
    ConjectureChemicalConst c ↔
      (0 < c → c < 1 →
        (∀ {n : ℕ}, 7 ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
            chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) →
            ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
              H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) ∧
        (∀ {n : ℕ}, 7 ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsChemical G →
            (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
              H.sigmaTotalPowerIrregularity c ≤ G.sigmaTotalPowerIrregularity c) →
            chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3)
              (degCount G 4))) :=
  ⟨fun h hc0 hc1 ↦
      ⟨fun hn G _ hGc hm ↦ (h hc0 hc1 hn G hGc).mpr hm,
       fun hn G _ hGc hm ↦ (h hc0 hc1 hn G hGc).mp hm⟩,
   fun h hc0 hc1 _ hn G _ hGc ↦
      ⟨(h hc0 hc1).2 hn G hGc, (h hc0 hc1).1 hn G hGc⟩⟩

/-- The family of constant-exponent conjectures `ConjectureChemicalConst c` (`c ∈ (0, 1)`) implies
the `1 / n` conjecture `ConjectureChemicalOneOverN`. -/
theorem forall_conjectureChemicalConst_imp_oneOverN
    (h : ∀ c : ℝ, ConjectureChemicalConst c) : ConjectureChemicalOneOverN := by
  intro n hn G _ hGc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc0 : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
  have hc1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
  exact h (1 / (n : ℝ)) hc0 hc1 hn G hGc

end ChemicalConjectures

/-! ### 3. Continuous Relaxation and Asymptotic Limit -/

section ContinuousRelaxation

/-- Continuous quadratic relaxation of `sigmaTotalPowerIrregularity (1 / n)` on chemical graphs
with real vertex-count parameters `x₁, x₂, x₃, x₄`:
`(x₁ * x₂ + x₂ * x₃ + x₃ * x₄) * 1^(1/n) + (x₁ * x₃ + x₂ * x₄) * 2^(1/n) + x₁ * x₄ * 3^(1/n)`. -/
noncomputable def chemContObj (n : ℕ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  (x₁ * x₂ + x₂ * x₃ + x₃ * x₄) * (1 : ℝ) ^ (1 / (n : ℝ)) +
    (x₁ * x₃ + x₂ * x₄) * (2 : ℝ) ^ (1 / (n : ℝ)) +
    (x₁ * x₄) * (3 : ℝ) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `chemContObj`. -/
theorem chemContObj_def (n : ℕ) (x₁ x₂ x₃ x₄ : ℝ) :
    chemContObj n x₁ x₂ x₃ x₄ =
      (x₁ * x₂ + x₂ * x₃ + x₃ * x₄) * (1 : ℝ) ^ (1 / (n : ℝ)) +
        (x₁ * x₃ + x₂ * x₄) * (2 : ℝ) ^ (1 / (n : ℝ)) +
        (x₁ * x₄) * (3 : ℝ) ^ (1 / (n : ℝ)) :=
  rfl

/-- Bridge connecting `G.sigmaTotalPowerIrregularity (1 / n)` to `chemContObj n` on any chemical
graph `G` with `2 ≤ Fintype.card V`. -/
theorem sigmaTotalPowerIrregularity_one_div_eq_chemContObj {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hGc : IsChemical G) :
    G.sigmaTotalPowerIrregularity (1 / (n : ℝ)) =
      chemContObj n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) := by
  have hp : (0 : ℝ) < 1 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact div_pos one_pos hn_pos
  rw [hGc.sigmaTotalPowerIrregularity_eq (by omega) hp, chemContObj_def, Real.one_rpow, mul_one]
  push_cast
  ring

/-- Optimal continuous value for `x₁` and `x₄` in the quadratic program maximizing `chemContObj`
subject to `x₁ + x₂ + x₃ + x₄ = n`. -/
noncomputable def chemOptX1 (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) *
    ((2 : ℝ) ^ (1 / (n : ℝ)) / (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))))

/-- Definitional unfolding of `chemOptX1`. -/
theorem chemOptX1_def (n : ℕ) :
    chemOptX1 n = ((n : ℝ) / 2) *
      ((2 : ℝ) ^ (1 / (n : ℝ)) /
        (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))) :=
  rfl

/-- Optimal continuous value for `x₂` and `x₃` in the quadratic program maximizing `chemContObj`
subject to `x₁ + x₂ + x₃ + x₄ = n`. -/
noncomputable def chemOptX2 (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) *
    ((1 + (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) /
      (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))))

/-- Definitional unfolding of `chemOptX2`. -/
theorem chemOptX2_def (n : ℕ) :
    chemOptX2 n = ((n : ℝ) / 2) *
      ((1 + (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) /
        (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))) :=
  rfl

private lemma rpow_two_three_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < (2 : ℝ) ^ (1 / (n : ℝ)) ∧
    (2 : ℝ) ^ (1 / (n : ℝ)) ≤ (2 : ℝ) ∧
    (1 : ℝ) < (3 : ℝ) ^ (1 / (n : ℝ)) ∧
    (3 : ℝ) ^ (1 / (n : ℝ)) < 2 ∧
    (0 : ℝ) < 1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)) ∧
    (0 : ℝ) < 1 + (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)) ∧
    (0 : ℝ) < (3 : ℝ) ^ (1 / (n : ℝ)) - ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2 := by
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h1n_le_half : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.one_lt_rpow (by norm_num) hn_pos
  have h2_le : (2 : ℝ) ^ (1 / (n : ℝ)) ≤ (2 : ℝ) := by
    calc (2 : ℝ) ^ (1 / (n : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h3_gt : (1 : ℝ) < (3 : ℝ) ^ (1 / (n : ℝ)) := Real.one_lt_rpow (by norm_num) hn_pos
  have h3_lt_2 : (3 : ℝ) ^ (1 / (n : ℝ)) < 2 := by
    have hsqrt : (3 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show Real.sqrt 4 = 2 by norm_num] at hsq
    calc (3 : ℝ) ^ (1 / (n : ℝ)) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1n_le_half
      _ < 2 := hsqrt
  have hsq : ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2 ≤ 1 := by nlinarith
  exact ⟨h2_gt, h2_le, h3_gt, h3_lt_2, by linarith, by linarith, by linarith⟩

/-- Positivity and sum constraint for `(chemOptX1 n, chemOptX2 n)` whenever `2 ≤ n`. -/
theorem chemOpt_pos_and_sum {n : ℕ} (hn : 2 ≤ n) :
    0 < chemOptX1 n ∧ 0 < chemOptX2 n ∧ 2 * chemOptX1 n + 2 * chemOptX2 n = (n : ℝ) := by
  obtain ⟨h2_gt, _, _, _, hden, hnum2, _⟩ := rpow_two_three_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨by rw [chemOptX1_def]; positivity, by rw [chemOptX2_def]; positivity, ?_⟩
  rw [chemOptX1_def, chemOptX2_def]
  field_simp [hden.ne']
  ring

private lemma chemContObj_sub_eq_sum_squares {n : ℕ} (hn : 2 ≤ n) {x₁ x₂ x₃ x₄ : ℝ}
    (hsum : x₁ + x₂ + x₃ + x₄ = (n : ℝ)) :
    let a := (2 : ℝ) ^ (1 / (n : ℝ))
    let c := (3 : ℝ) ^ (1 / (n : ℝ))
    let Δ := 1 + 2 * a - c
    chemContObj n (chemOptX1 n) (chemOptX2 n) (chemOptX2 n) (chemOptX1 n) -
      chemContObj n x₁ x₂ x₃ x₄ =
      (Δ / 4) * ((x₁ + x₄) - 2 * chemOptX1 n) ^ 2 +
        (1 / 4) * ((x₂ - x₃) + (a - 1) * (x₁ - x₄)) ^ 2 +
        ((c - (a - 1) ^ 2) / 4) * (x₁ - x₄) ^ 2 := by
  intro a c Δ
  obtain ⟨_, _, _, _, hden, _, _⟩ := rpow_two_three_bounds hn
  have hx₂ : x₂ = (n : ℝ) - x₁ - x₃ - x₄ := by linarith
  simp only [chemContObj_def, Real.one_rpow, mul_one]
  rw [hx₂]
  simp only [chemOptX1_def, chemOptX2_def]
  field_simp [hden.ne']
  dsimp only [a, c, Δ]
  ring

/-- Global optimality of `(chemOptX1 n, chemOptX2 n, chemOptX2 n, chemOptX1 n)` for `chemContObj n`
over all real quadruples summing to `n` (`2 ≤ n`). -/
theorem chemContObj_le_chemOpt {n : ℕ} (hn : 2 ≤ n) {x₁ x₂ x₃ x₄ : ℝ}
    (hsum : x₁ + x₂ + x₃ + x₄ = (n : ℝ)) :
    chemContObj n x₁ x₂ x₃ x₄ ≤
      chemContObj n (chemOptX1 n) (chemOptX2 n) (chemOptX2 n) (chemOptX1 n) := by
  obtain ⟨_, _, _, _, hden, _, hdisc⟩ := rpow_two_three_bounds hn
  have hid := chemContObj_sub_eq_sum_squares hn hsum
  dsimp only at hid
  have h1 : 0 ≤ ((1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) / 4) *
      ((x₁ + x₄) - 2 * chemOptX1 n) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 4 : ℝ) *
      ((x₂ - x₃) + ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) * (x₁ - x₄)) ^ 2 := by positivity
  have h3 : 0 ≤ (((3 : ℝ) ^ (1 / (n : ℝ)) - ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2) / 4) *
      (x₁ - x₄) ^ 2 := by positivity
  linarith

/-- Uniqueness of the continuous maximizer of `chemContObj n` on `x₁ + x₂ + x₃ + x₄ = n`
(`2 ≤ n`). -/
theorem chemContObj_eq_chemOpt_iff {n : ℕ} (hn : 2 ≤ n) {x₁ x₂ x₃ x₄ : ℝ}
    (hsum : x₁ + x₂ + x₃ + x₄ = (n : ℝ)) :
    chemContObj n x₁ x₂ x₃ x₄ =
        chemContObj n (chemOptX1 n) (chemOptX2 n) (chemOptX2 n) (chemOptX1 n) ↔
      x₁ = chemOptX1 n ∧ x₂ = chemOptX2 n ∧ x₃ = chemOptX2 n ∧ x₄ = chemOptX1 n := by
  constructor
  · intro heq
    obtain ⟨_, _, _, _, hden, _, hdisc⟩ := rpow_two_three_bounds hn
    have hid := chemContObj_sub_eq_sum_squares hn hsum
    dsimp only at hid
    have h1 : 0 ≤ ((1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) / 4) *
        ((x₁ + x₄) - 2 * chemOptX1 n) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 4 : ℝ) *
        ((x₂ - x₃) + ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) * (x₁ - x₄)) ^ 2 := by positivity
    have h3 : 0 ≤ (((3 : ℝ) ^ (1 / (n : ℝ)) - ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2) / 4) *
        (x₁ - x₄) ^ 2 := by positivity
    have hz1 : ((1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) / 4) *
        ((x₁ + x₄) - 2 * chemOptX1 n) ^ 2 = 0 := by linarith
    have hz2 : (1 / 4 : ℝ) *
        ((x₂ - x₃) + ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) * (x₁ - x₄)) ^ 2 = 0 := by linarith
    have hz3 : (((3 : ℝ) ^ (1 / (n : ℝ)) - ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2) / 4) *
        (x₁ - x₄) ^ 2 = 0 := by linarith
    have ht : (x₁ + x₄) - 2 * chemOptX1 n = 0 := by
      have hpos : (0 : ℝ) <
          (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ))) / 4 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hpos.ne')
    have hd1 : x₁ - x₄ = 0 := by
      have hpos : (0 : ℝ) <
          ((3 : ℝ) ^ (1 / (n : ℝ)) - ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) ^ 2) / 4 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hpos.ne')
    have hd2 : (x₂ - x₃) + ((2 : ℝ) ^ (1 / (n : ℝ)) - 1) * (x₁ - x₄) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (by norm_num))
    rw [hd1, mul_zero, add_zero] at hd2
    have hsum_opt := (chemOpt_pos_and_sum hn).2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- For every `2 ≤ n`, the continuous optimum `chemOptX1 n` strictly exceeds `n / 4`. -/
theorem quarter_lt_chemOptX1 {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) / 4 < chemOptX1 n := by
  obtain ⟨_, _, h3_gt, _, hden, _, _⟩ := rpow_two_three_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiff : chemOptX1 n - (n : ℝ) / 4 =
      ((n : ℝ) / 4) *
        (((3 : ℝ) ^ (1 / (n : ℝ)) - 1) /
          (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))) := by
    rw [chemOptX1_def]
    field_simp [hden.ne']
    ring
  have hdiff_pos : 0 < chemOptX1 n - (n : ℝ) / 4 := by
    rw [hdiff]
    have hsub : 0 < (3 : ℝ) ^ (1 / (n : ℝ)) - 1 := sub_pos.mpr h3_gt
    positivity
  linarith

/-- For every `2 ≤ n`, the continuous optimum `chemOptX2 n` is strictly less than `n / 4`. -/
theorem chemOptX2_lt_quarter {n : ℕ} (hn : 2 ≤ n) : chemOptX2 n < (n : ℝ) / 4 := by
  have hsum := (chemOpt_pos_and_sum hn).2.2
  have h1 := quarter_lt_chemOptX1 hn
  linarith

private lemma tendsto_rpow_one_div (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ ↦ a ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log a / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (Real.log a / (n : ℝ)))
      Filter.atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr (fun n ↦ ?_)
  rw [Real.rpow_def_of_pos ha, mul_one_div]

/-- Asymptotic shift of the continuous optimum `chemOptX1 n`:
`chemOptX1 n - n / 4 → (1 / 8) * Real.log 3` as `n → ∞`. -/
theorem tendsto_chemOptX1_sub :
    Filter.Tendsto (fun n : ℕ ↦ chemOptX1 n - (n : ℝ) / 4) Filter.atTop
      (nhds ((1 / 8 : ℝ) * Real.log 3)) := by
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    simpa only [Real.exp_zero, zero_add, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have harg : Filter.Tendsto (fun n : ℕ ↦ Real.log 3 / (n : ℝ))
      Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact Set.mem_compl_singleton_iff.mpr (div_pos hlog3_pos hn_pos).ne'
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((3 : ℝ) ^ (1 / (n : ℝ)) - 1))
      Filter.atTop (nhds (Real.log 3)) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ Real.log 3 *
          ((Real.log 3 / (n : ℝ))⁻¹ * (Real.exp (Real.log 3 / (n : ℝ)) - 1)))
        Filter.atTop (nhds (Real.log 3 * 1)) :=
      tendsto_const_nhds.mul (hslope.comp harg)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_one_div]
    field_simp [hlog3_pos.ne', hn_pos.ne']
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 2) := by
    have h2 := tendsto_rpow_one_div 2 (by norm_num)
    have h3 := tendsto_rpow_one_div 3 (by norm_num)
    have hcomb : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds ((1 : ℝ) + 2 * 1 - 1)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h2)).sub h3
    rwa [show (1 : ℝ) + 2 * 1 - 1 = 2 by norm_num] at hcomb
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 4 : ℝ) *
        (((n : ℝ) * ((3 : ℝ) ^ (1 / (n : ℝ)) - 1)) /
          (1 + 2 * (2 : ℝ) ^ (1 / (n : ℝ)) - (3 : ℝ) ^ (1 / (n : ℝ)))))
      Filter.atTop (nhds ((1 / 4 : ℝ) * (Real.log 3 / 2))) :=
    tendsto_const_nhds.mul (hnum.div hden (by norm_num))
  rw [show (1 / 4 : ℝ) * (Real.log 3 / 2) = (1 / 8 : ℝ) * Real.log 3 by ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  obtain ⟨_, _, _, _, hden_pos, _, _⟩ := rpow_two_three_bounds hn
  rw [chemOptX1_def]
  field_simp [hden_pos.ne']
  ring

/-- Asymptotic shift of the continuous optimum `chemOptX2 n`:
`chemOptX2 n - n / 4 → -(1 / 8) * Real.log 3` as `n → ∞`. -/
theorem tendsto_chemOptX2_sub :
    Filter.Tendsto (fun n : ℕ ↦ chemOptX2 n - (n : ℝ) / 4) Filter.atTop
      (nhds (-(1 / 8 : ℝ) * Real.log 3)) := by
  have hneg := tendsto_chemOptX1_sub.neg
  rw [show -((1 / 8 : ℝ) * Real.log 3) = -(1 / 8 : ℝ) * Real.log 3 by ring] at hneg
  refine hneg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hsum := (chemOpt_pos_and_sum hn).2.2
  linarith

/-- Non-vacuity witness at `n = 8` (`Nontrivial (Fin 8)`): `(2, 2, 2, 2)` is strictly suboptimal
for `chemContObj 8` compared to `(chemOptX1 8, chemOptX2 8, chemOptX2 8, chemOptX1 8)`, and is
realized by a connected chemical graph on `Fin 8` with degree counts `(2, 2, 2, 2)`. -/
theorem chemContObj_fin8_witness :
    Nontrivial (Fin 8) ∧
      chemOptX1 8 ≠ 2 ∧
      chemContObj 8 2 2 2 2 <
        chemContObj 8 (chemOptX1 8) (chemOptX2 8) (chemOptX2 8) (chemOptX1 8) ∧
      ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
        IsChemical G ∧
          degCount G 1 = 2 ∧ degCount G 2 = 2 ∧ degCount G 3 = 2 ∧ degCount G 4 = 2 ∧
          G.sigmaTotalPowerIrregularity (1 / (8 : ℝ)) = chemContObj 8 2 2 2 2 ∧
          G.sigmaTotalPowerIrregularity (1 / (8 : ℝ)) <
            chemContObj 8 (chemOptX1 8) (chemOptX2 8) (chemOptX2 8) (chemOptX1 8) := by
  have hne : chemOptX1 8 ≠ 2 := by
    have hgt := quarter_lt_chemOptX1 (by decide : 2 ≤ 8)
    norm_num at hgt
    exact hgt.ne'
  have hsum : (2 : ℝ) + 2 + 2 + 2 = ((8 : ℕ) : ℝ) := by norm_num
  have hlt : chemContObj 8 2 2 2 2 <
      chemContObj 8 (chemOptX1 8) (chemOptX2 8) (chemOptX2 8) (chemOptX1 8) := by
    refine lt_of_le_of_ne (chemContObj_le_chemOpt (by decide) hsum) ?_
    intro heq
    have hopt := (chemContObj_eq_chemOpt_iff (by decide) hsum).mp heq
    exact hne hopt.1.symm
  obtain ⟨_, _, G, hDec, hGc, h1, h2, h3, h4, _⟩ := thm_chem_max_fin8_witness
  have hbridge : G.sigmaTotalPowerIrregularity (1 / (8 : ℝ)) = chemContObj 8 2 2 2 2 := by
    have hb := sigmaTotalPowerIrregularity_one_div_eq_chemContObj (Fintype.card_fin 8)
      (by decide) G hGc
    rwa [h1, h2, h3, h4] at hb
  refine ⟨inferInstance, hne, hlt, G, hDec, hGc, h1, h2, h3, h4, hbridge, ?_⟩
  rwa [hbridge]

end ContinuousRelaxation

end Papers.arxiv_2411_01530
