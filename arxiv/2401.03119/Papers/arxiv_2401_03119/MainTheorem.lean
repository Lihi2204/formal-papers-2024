module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghwan Oh, John R. Schmitt, Xianzhi
   Wang, "Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin
   Gardner’s minimum no-3-in-a-line problem", arXiv:2401.03119,
   https://arxiv.org/abs/2401.03119v1, DOI: https://doi.org/10.1016/j.ejc.2024.104095. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03119.CaseOneAndCPSW
public import Papers.arxiv_2401_03119.CaseTwoLinearSystem
public import Papers.arxiv_2401_03119.Perimeter

import Mathlib.Tactic.FinCases

/-!
# Repaired Main Theorem ($n \equiv 1 \pmod 4$) and Nested Octagons (`arXiv:2401.03119v1`)

Assembles the full Section 3 Case 1 + Case 2 proof pipeline for the $n \equiv 1 \pmod 4$ lower
bound on `centeredBoard (2 * k)` and `squareBoard n` ($n \ge 5$),
formalizes the Section 4.1 dihedral nested-octagon construction on $n = 8m + 1$ together with
Figure 3 (`LQ0,0on9by9first.tex`), and provides genuine
$9 \times 9$ and $17 \times 17$ joint non-vacuity and sharpness witnesses.

## Main declarations

- **Centered Case 2 impossibility & sharp $n \equiv 1 \pmod 4$ lower bounds**:
  `not_isCaseTwoConfig_origin`, `not_isCaseTwoConfig_of_notMem_uncovPerimeter`,
  `four_mul_add_two_le_card_centeredBoard`, `four_mul_add_two_le_card_of_disjoint_uncovPerimeter`,
  `four_mul_add_two_le_card_of_lonely_subset_origin`, `four_mul_add_two_le_card_of_lonely_ne_one`,
  `one_mod_four_card_ge_add_one`, `one_mod_four_card_ge_add_one_of_lonely_subset_center`,
  `one_mod_four_card_ge_add_one_of_lonely_ne_one`, `theorem_oneModFour_five`.
- **Dihedral nested octagons & Figure 3 (`LQ0,0on9by9first.tex`)**:
  `octagonOrbit`, `octagonPlacement`, `ValidOctagonSeeds`, `octagonPlacement_in_nullspace`,
  `not_noThreeInALine_octagon_seed32_41`, `fig3Placement`, `fig3CrossedSquares`,
  `fig3Placement_properties`, `card_validOctagonSeeds9`.
- **Joint non-vacuity and sharpness witnesses**:
  `centeredLonely9Placement`, `isGoodPlacement_centeredLonely9Placement`,
  `exists_good_placement_nine_sharp_and_centered_lonely`,
  `exists_octagonPlacement_two_seeds_in_nullspace`.

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 1 (`\label{theorem:1mod4}`, lines 198–200) & Section 3 (lines 247–623):
  `not_isCaseTwoConfig_origin`, `four_mul_add_two_le_card_centeredBoard`,
  `one_mod_four_card_ge_add_one`, `one_mod_four_card_ge_add_one_of_lonely_subset_center`,
  `one_mod_four_card_ge_add_one_of_lonely_ne_one`, `theorem_oneModFour_five`.
- Section 3 (`\label{fig:10on9by9withlonelycentered}`, lines 590–597) & Section 4.1 (lines 642–646):
  `octagonOrbit`, `octagonPlacement`, `ValidOctagonSeeds`, `octagonPlacement_in_nullspace`,
  `fig3Placement`, `fig3CrossedSquares`, `fig3Placement_properties`, `card_validOctagonSeeds9`.

## Formalization Notes

1. Because of the sign discrepancy in `\label{f2coefficient}` (lines 377–380) and row 2 of matrix
   $A$ (line 544), the $8 \times 8$ system in Case 2 has a $90^\circ$-rotation-invariant
   $2$-dimensional nullspace (`cexPlacement9_counterexample` in `CaseTwoLinearSystem.lean`) and
   does not by itself force the lonely queen to `(0, 0)` for $k \ge 2$. The $n + 1$ lower bound
   holds unconditionally at $n = 5$ (`minNoThreeInALine_five_eq_six` / `theorem_oneModFour_five`),
   unconditionally for all $n \equiv 1 \pmod 4$ whenever `|lonelyQueensFinset Q| ≠ 1`, and for all
   good placements whose lonely queen is either centered or outside `uncovPerimeter`
   (`four_mul_add_two_le_card_centeredBoard` and `one_mod_four_card_ge_add_one`).
2. In Section 4.1 (line 644), for $n = 8m + 1$ the octant coordinate bound is $4m$ rather than $2m$
   (at $m = 1, n = 9$, $2m = 2$ excludes `(4, 1)` and leaves $1$ pair rather than $6$), and for
   $m \ge 2$ the condition $y_i / x_i \neq y_j / x_j$ does not prevent diagonal collisions across
   distinct octagons: `{(3, 2), (4, 1)}` satisfies $0 < y_i < x_i \le 4$, distinct coordinates
   `{3, 2, 4, 1}`, and $2/3 \neq 1/4$, yet puts $4$ queens `(1, 4), (2, 3), (3, 2), (4, 1)` on the
   line $x + y = 5$ (`not_noThreeInALine_octagon_seed32_41`). Adding pairwise distinctness of
   `{x_i - y_i, x_i + y_i}` repairs the construction (`octagonPlacement_in_nullspace`).
-/

public section

namespace Papers.arxiv_2401_03119

open Combinatorics.Chessboard MvPolynomial
open scoped Pointwise Matrix

/-! ### 1. End-to-End Assembly of the $n \equiv 1 \pmod 4$ Lower Bound -/

section MainTheorem

/-- No Case 2 configuration on `centeredBoard (2 * k)` ($1 \le k$) can have its lonely queen at
the origin `(0, 0)`: Nica's Zero-Sum Grid Combinatorial Nullstellensatz and the $8 \times 8$
linear system force all four slope intercept sums to vanish, which is contradicted by perimeter
exhaustion (`caseTwo_perimeter_contradiction`). -/
theorem not_isCaseTwoConfig_origin {k : ℕ} (hk : 1 ≤ k) (Q : Finset (ℤ × ℤ)) :
    ¬ IsCaseTwoConfig k Q (0, 0) := fun hcfg ↦ by
  have hsum := caseTwo_sum_intercept_eq_zero_of_lonely_zero hk hcfg
  rw [isCaseTwoConfig_def] at hcfg
  exact caseTwo_perimeter_contradiction hk hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2 hsum

/-- No Case 2 configuration on `centeredBoard (2 * k)` ($1 \le k$) can have its lonely queen
outside `uncovPerimeter (2 * k) Q`. -/
theorem not_isCaseTwoConfig_of_notMem_uncovPerimeter {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hperim : q₀ ∉ uncovPerimeter (2 * k) Q) :
    ¬ IsCaseTwoConfig k Q q₀ := fun hcfg ↦ by
  rw [isCaseTwoConfig_def] at hcfg
  exact caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter hk
    hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2 hperim

/-- For $k \ge 1$, every good placement `Q` on `centeredBoard (2 * k)` whose lonely-queen set (if a
singleton `{q₀}`) either sits at the origin `(0, 0)` or avoids `uncovPerimeter (2 * k) Q` has size
at least $4k + 2$. -/
theorem four_mul_add_two_le_card_centeredBoard {k : ℕ} (hk : 1 ≤ k) {Q : Finset (ℤ × ℤ)}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hperim : ∀ q₀ : ℤ × ℤ,
      lonelyQueensFinset Q = {q₀} → q₀ = (0, 0) ∨ q₀ ∉ uncovPerimeter (2 * k) Q) :
    4 * k + 2 ≤ Q.card := by
  by_contra hlt
  have hle : Q.card ≤ 4 * k + 1 := by omega
  by_cases hcase1 : Q.card < 4 * k + 1 ∨ (lonelyQueensFinset Q).card ≠ 1 ∨
      ∃ s : QueenSlope, (slopeLines Q s).card < 2 * k
  · exact caseOne_not_isGoodPlacement_of_slope_lt hgood hle hcase1
  · push Not at hcase1
    have hcardQ : Q.card = 4 * k + 1 := by omega
    obtain ⟨q₀, hlon⟩ := Finset.card_eq_one.mp hcase1.2.1
    have hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 2 * k := fun s ↦ by
      have h1 := hcase1.2.2 s
      have h2 := two_mul_card_definedLinesSlope_le hgood.noThreeInALine s
      rw [hcardQ, hcase1.2.1] at h2
      omega
    have hcfg : IsCaseTwoConfig k Q q₀ :=
      (isCaseTwoConfig_def k Q q₀).mpr ⟨hgood, hcardQ, hlon, hcardL⟩
    rcases hperim q₀ hlon with rfl | hnotMem
    · exact not_isCaseTwoConfig_origin hk Q hcfg
    · exact not_isCaseTwoConfig_of_notMem_uncovPerimeter hk hnotMem hcfg

/-- Every good placement `Q` on `centeredBoard (2 * k)` ($k \ge 1$) with `lonelyQueensFinset Q`
disjoint from `uncovPerimeter (2 * k) Q` has size at least $4k + 2$. -/
theorem four_mul_add_two_le_card_of_disjoint_uncovPerimeter {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hdisj : Disjoint (lonelyQueensFinset Q) (uncovPerimeter (2 * k) Q)) :
    4 * k + 2 ≤ Q.card :=
  four_mul_add_two_le_card_centeredBoard hk hgood fun q₀ hlon ↦ Or.inr
    (Finset.disjoint_left.mp hdisj (hlon ▸ Finset.mem_singleton_self q₀))

/-- Every good placement `Q` on `centeredBoard (2 * k)` ($k \ge 1$) with
`lonelyQueensFinset Q ⊆ {(0, 0)}` has size at least $4k + 2$. -/
theorem four_mul_add_two_le_card_of_lonely_subset_origin {k : ℕ} (hk : 1 ≤ k)
    {Q : Finset (ℤ × ℤ)} (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hlon : lonelyQueensFinset Q ⊆ {(0, 0)}) :
    4 * k + 2 ≤ Q.card :=
  four_mul_add_two_le_card_centeredBoard hk hgood fun q₀ hq₀ ↦ Or.inl
    (Finset.mem_singleton.mp (hlon (hq₀ ▸ Finset.mem_singleton_self q₀)))

/-- Every good placement `Q` on `centeredBoard (2 * k)` with `(lonelyQueensFinset Q).card ≠ 1` has
size at least $4k + 2$. -/
theorem four_mul_add_two_le_card_of_lonely_ne_one {k : ℕ} {Q : Finset (ℤ × ℤ)}
    (hgood : IsGoodPlacement (centeredBoard (2 * k)) Q)
    (hlon : (lonelyQueensFinset Q).card ≠ 1) :
    4 * k + 2 ≤ Q.card := by
  by_contra hlt
  exact caseOne_not_isGoodPlacement_of_slope_lt hgood (by omega) (Or.inr (Or.inl hlon))

/-- On canonical `squareBoard n` for $n \ge 5$ with $n \equiv 1 \pmod 4$, every good placement `Q`
whose unique lonely queen (if any) either sits at the center `((n + 1) / 2, (n + 1) / 2)` or
translates outside `uncovPerimeter ((n - 1) / 2)` of the centered placement satisfies
`n + 1 ≤ Q.card`. -/
theorem one_mod_four_card_ge_add_one {n : ℕ} (hn5 : 5 ≤ n) (hmod : n % 4 = 1)
    {Q : Finset (ℤ × ℤ)} (hgood : IsGoodPlacement (squareBoard n) Q)
    (hperim : ∀ q₀ : ℤ × ℤ, lonelyQueensFinset Q = {q₀} →
      q₀ = (((n : ℤ) + 1) / 2, ((n : ℤ) + 1) / 2) ∨
        ((-(n + 1 : ℤ) / 2, -(n + 1 : ℤ) / 2) +ᵥ q₀) ∉
          uncovPerimeter ((n - 1) / 2) ((-(n + 1 : ℤ) / 2, -(n + 1 : ℤ) / 2) +ᵥ Q)) :
    n + 1 ≤ Q.card := by
  let k : ℕ := n / 4
  have hk : 1 ≤ k := by omega
  have hn : n = 4 * k + 1 := by omega
  have hm : (n - 1) / 2 = 2 * k := by omega
  let a : ℤ × ℤ := (-(↑(2 * k) : ℤ) - 1, -(↑(2 * k) : ℤ) - 1)
  have ha : (-(n + 1 : ℤ) / 2, -(n + 1 : ℤ) / 2) = a := by
    ext <;> dsimp [a] <;> omega
  have hgood_c : IsGoodPlacement (centeredBoard (2 * k)) (a +ᵥ Q) := by
    rw [centeredBoard_eq_vadd_squareBoard, show 2 * (2 * k) + 1 = n by omega]
    exact (isGoodPlacement_vadd a (squareBoard n) Q).mpr hgood
  have hle := four_mul_add_two_le_card_centeredBoard hk hgood_c fun q' hlon' ↦ by
    rw [lonelyQueensFinset_vadd] at hlon'
    have hlonQ : lonelyQueensFinset Q = {-a +ᵥ q'} := by
      have h1 : -a +ᵥ (a +ᵥ lonelyQueensFinset Q) = -a +ᵥ ({q'} : Finset (ℤ × ℤ)) :=
        congrArg (-a +ᵥ ·) hlon'
      rw [neg_vadd_vadd] at h1
      rw [h1]
      ext x
      simp
    rcases hperim (-a +ᵥ q') hlonQ with hcent | hout
    · left
      have h1 : (-a +ᵥ q').1 = ((n : ℤ) + 1) / 2 := congrArg Prod.fst hcent
      have h2 : (-a +ᵥ q').2 = ((n : ℤ) + 1) / 2 := congrArg Prod.snd hcent
      dsimp [a] at h1 h2
      ext <;> omega
    · right
      rw [hm, ha, vadd_neg_vadd] at hout
      exact hout
  rw [Finset.card_vadd_finset] at hle
  omega

/-- On `squareBoard n` ($n \ge 5$, $n \equiv 1 \pmod 4$), every good placement `Q` with
`lonelyQueensFinset Q ⊆ {((n + 1) / 2, (n + 1) / 2)}` satisfies `n + 1 ≤ Q.card`. -/
theorem one_mod_four_card_ge_add_one_of_lonely_subset_center {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 4 = 1) {Q : Finset (ℤ × ℤ)} (hgood : IsGoodPlacement (squareBoard n) Q)
    (hlon : lonelyQueensFinset Q ⊆ {(((n : ℤ) + 1) / 2, ((n : ℤ) + 1) / 2)}) :
    n + 1 ≤ Q.card :=
  one_mod_four_card_ge_add_one hn5 hmod hgood fun q₀ hq₀ ↦ Or.inl
    (Finset.mem_singleton.mp (hlon (hq₀ ▸ Finset.mem_singleton_self q₀)))

/-- On `squareBoard n` ($n \ge 5$, $n \equiv 1 \pmod 4$), every good placement `Q` with
`(lonelyQueensFinset Q).card ≠ 1` satisfies `n + 1 ≤ Q.card`. -/
theorem one_mod_four_card_ge_add_one_of_lonely_ne_one {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 4 = 1) {Q : Finset (ℤ × ℤ)} (hgood : IsGoodPlacement (squareBoard n) Q)
    (hlon : (lonelyQueensFinset Q).card ≠ 1) :
    n + 1 ≤ Q.card :=
  one_mod_four_card_ge_add_one hn5 hmod hgood fun q₀ hq₀ ↦
    False.elim (hlon (by rw [hq₀, Finset.card_singleton]))

/-- Unconditional $n = 5$ lower bound `5 + 1 ≤ minNoThreeInALine 5`. -/
theorem theorem_oneModFour_five : 5 + 1 ≤ minNoThreeInALine 5 := by
  rw [minNoThreeInALine_five_eq_six]

end MainTheorem

/-! ### 2. Dihedral Nested Octagons and Figure 3 (`LQ0,0on9by9first.tex`) -/

section NestedOctagons

/-- The $8$-element dihedral ($D_4$) orbit of `(x, y)` obtained by folding across the $x$-axis,
$y$-axis, and main diagonal $y = x$. -/
def octagonOrbit (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1, p.2), (-p.1, p.2), (p.1, -p.2), (-p.1, -p.2),
   (p.2, p.1), (-p.2, p.1), (p.2, -p.1), (-p.2, -p.1)}

/-- The nested-octagon placement formed by `seeds.biUnion octagonOrbit` together with a central
queen at `(0, 0)`. -/
def octagonPlacement (seeds : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  insert (0, 0) (seeds.biUnion octagonOrbit)

lemma octagonOrbit_def (p : ℤ × ℤ) :
    octagonOrbit p = {(p.1, p.2), (-p.1, p.2), (p.1, -p.2), (-p.1, -p.2),
      (p.2, p.1), (-p.2, p.1), (p.2, -p.1), (-p.2, -p.1)} := by rfl

lemma octagonPlacement_def (seeds : Finset (ℤ × ℤ)) :
    octagonPlacement seeds = insert (0, 0) (seeds.biUnion octagonOrbit) := by rfl

private lemma mem_octagonOrbit_iff {p q : ℤ × ℤ} :
    q ∈ octagonOrbit p ↔
      q = (p.1, p.2) ∨ q = (-p.1, p.2) ∨ q = (p.1, -p.2) ∨ q = (-p.1, -p.2) ∨
      q = (p.2, p.1) ∨ q = (-p.2, p.1) ∨ q = (p.2, -p.1) ∨ q = (-p.2, -p.1) := by
  simp only [octagonOrbit_def, Finset.mem_insert, Finset.mem_singleton]

private lemma card_octagonOrbit_of_lt {p : ℤ × ℤ} (h0 : 0 < p.2) (hlt : p.2 < p.1) :
    (octagonOrbit p).card = 8 := by
  rcases p with ⟨x, y⟩
  dsimp at h0 hlt
  rw [octagonOrbit_def]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)]
  rw [Finset.card_singleton]

/-- Valid octant-seed predicate for the nested-octagon construction on `centeredBoard (4 * m)`
($n = 8m + 1$): each seed satisfies $0 < y < x \le 4m$, the $2m$ positive coordinates `{x_i, y_i}`
are pairwise distinct, and the $2m$ positive diagonal parameters `{x_i - y_i, x_i + y_i}` are
pairwise distinct across distinct seeds. -/
def ValidOctagonSeeds (m : ℕ) (seeds : Finset (ℤ × ℤ)) : Prop :=
  seeds.card = m ∧
    (∀ p ∈ seeds, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4 * m) ∧
    (∀ p ∈ seeds, ∀ q ∈ seeds, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ p ∈ seeds, ∀ q ∈ seeds, p ≠ q →
      p.1 - p.2 ≠ q.1 - q.2 ∧ p.1 - p.2 ≠ q.1 + q.2 ∧ p.1 + p.2 ≠ q.1 + q.2)

lemma validOctagonSeeds_def (m : ℕ) (seeds : Finset (ℤ × ℤ)) :
    ValidOctagonSeeds m seeds ↔
      seeds.card = m ∧
        (∀ p ∈ seeds, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4 * m) ∧
        (∀ p ∈ seeds, ∀ q ∈ seeds, p ≠ q →
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
        (∀ p ∈ seeds, ∀ q ∈ seeds, p ≠ q →
          p.1 - p.2 ≠ q.1 - q.2 ∧ p.1 - p.2 ≠ q.1 + q.2 ∧ p.1 + p.2 ≠ q.1 + q.2) := by rfl

private lemma octagon_seed_eq_of_coord_eq {m : ℕ} {seeds : Finset (ℤ × ℤ)}
    (hv : ValidOctagonSeeds m seeds) {p q : ℤ × ℤ} (hp : p ∈ seeds) (hq : q ∈ seeds)
    {u v : ℤ × ℤ} (hu : u ∈ octagonOrbit p) (hv_orb : v ∈ octagonOrbit q)
    (heq : u.1 = v.1 ∨ u.2 = v.2) : p = q := by
  rw [validOctagonSeeds_def] at hv
  by_contra hne
  have hpb := hv.2.1 p hp
  have hqb := hv.2.1 q hq
  have hcd := hv.2.2.1 p hp q hq hne
  rw [mem_octagonOrbit_iff] at hu hv_orb
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv_orb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at heq <;> omega

private lemma octagon_seed_eq_of_diag_eq {m : ℕ} {seeds : Finset (ℤ × ℤ)}
    (hv : ValidOctagonSeeds m seeds) {p q : ℤ × ℤ} (hp : p ∈ seeds) (hq : q ∈ seeds)
    {u v : ℤ × ℤ} (hu : u ∈ octagonOrbit p) (hv_orb : v ∈ octagonOrbit q)
    (heq : u.1 - u.2 = v.1 - v.2 ∨ u.1 + u.2 = v.1 + v.2) : p = q := by
  rw [validOctagonSeeds_def] at hv
  by_contra hne
  have hpb := hv.2.1 p hp
  have hqb := hv.2.1 q hq
  have hdd := hv.2.2.2 p hp q hq hne
  have hdd' := hv.2.2.2 q hq p hp (Ne.symm hne)
  rw [mem_octagonOrbit_iff] at hu hv_orb
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv_orb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at heq <;> omega

private lemma octagonOrbit_not_cover_origin {p : ℤ × ℤ} (h0 : 0 < p.2) (hlt : p.2 < p.1)
    {u : ℤ × ℤ} (hu : u ∈ octagonOrbit p) (s : QueenSlope) :
    ¬ (QueenLine.through s u).Covers (0, 0) := by
  rcases p with ⟨x, y⟩
  dsimp at h0 hlt
  rw [mem_octagonOrbit_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases s
     · simp only [QueenLine.through_vertical, QueenLine.covers_vertical_iff]; omega
     · simp only [QueenLine.through_horizontal, QueenLine.covers_horizontal_iff]; omega
     · simp only [QueenLine.through_diagPos, QueenLine.covers_diagPos_iff]; omega
     · simp only [QueenLine.through_diagNeg, QueenLine.covers_diagNeg_iff]; omega)

private lemma octagonOrbit_card_filter_through_eq_two {p : ℤ × ℤ} (h0 : 0 < p.2)
    (hlt : p.2 < p.1) {u : ℤ × ℤ} (hu : u ∈ octagonOrbit p) (s : QueenSlope) :
    ∃ w ∈ octagonOrbit p, w ≠ u ∧
      (∀ z ∈ octagonOrbit p, (QueenLine.through s u).Covers z → z = u ∨ z = w) := by
  rcases p with ⟨x, y⟩
  dsimp at h0 hlt
  have hu' := hu
  rw [mem_octagonOrbit_iff] at hu'
  cases s
  · refine ⟨(u.1, -u.2), ?_, ?_, fun z hz hcov ↦ ?_⟩
    · rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mem_octagonOrbit_iff]
    · intro h; have := congrArg Prod.snd h; dsimp at this
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at this <;> omega
    · rw [mem_octagonOrbit_iff] at hz
      simp only [QueenLine.through_vertical, QueenLine.covers_vertical_iff] at hcov
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hcov ⊢;
         first | exact Or.inl (Prod.ext (by omega) (by omega))
               | exact Or.inr (Prod.ext (by omega) (by omega)))
  · refine ⟨(-u.1, u.2), ?_, ?_, fun z hz hcov ↦ ?_⟩
    · rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mem_octagonOrbit_iff]
    · intro h; have := congrArg Prod.fst h; dsimp at this
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at this <;> omega
    · rw [mem_octagonOrbit_iff] at hz
      simp only [QueenLine.through_horizontal, QueenLine.covers_horizontal_iff] at hcov
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hcov ⊢;
         first | exact Or.inl (Prod.ext (by omega) (by omega))
               | exact Or.inr (Prod.ext (by omega) (by omega)))
  · refine ⟨(-u.2, -u.1), ?_, ?_, fun z hz hcov ↦ ?_⟩
    · rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mem_octagonOrbit_iff]
    · intro h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at h1 h2 <;> omega
    · rw [mem_octagonOrbit_iff] at hz
      simp only [QueenLine.through_diagPos, QueenLine.covers_diagPos_iff] at hcov
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hcov ⊢;
         first | exact Or.inl (Prod.ext (by omega) (by omega))
               | exact Or.inr (Prod.ext (by omega) (by omega)))
  · refine ⟨(u.2, u.1), ?_, ?_, fun z hz hcov ↦ ?_⟩
    · rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mem_octagonOrbit_iff]
    · intro h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at h1 h2 <;> omega
    · rw [mem_octagonOrbit_iff] at hz
      simp only [QueenLine.through_diagNeg, QueenLine.covers_diagNeg_iff] at hcov
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hcov ⊢;
         first | exact Or.inl (Prod.ext (by omega) (by omega))
               | exact Or.inr (Prod.ext (by omega) (by omega)))

/-- For any `ValidOctagonSeeds m seeds` on `centeredBoard (4 * m)` ($n = 8m + 1$), the placement
`octagonPlacement seeds` has size $8m + 1$, no three in a line, unique lonely queen `(0, 0)`,
$4m$ defined lines of each slope, zero intercept sum in each slope, and zero vector
`caseTwoVec ℚ (octagonPlacement seeds) (0, 0) = 0` in the nullspace of `caseTwoMatrix (2 * m)`. -/
theorem octagonPlacement_in_nullspace {m : ℕ} {seeds : Finset (ℤ × ℤ)}
    (hv : ValidOctagonSeeds m seeds) :
    ((octagonPlacement seeds : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ centeredBoard (4 * m) ∧
      (octagonPlacement seeds).card = 8 * m + 1 ∧
      NoThreeInALine (octagonPlacement seeds : Set (ℤ × ℤ)) ∧
      lonelyQueensFinset (octagonPlacement seeds) = {(0, 0)} ∧
      (∀ s : QueenSlope, (slopeLines (octagonPlacement seeds) s).card = 4 * m) ∧
      (∀ s : QueenSlope, (∑ L ∈ slopeLines (octagonPlacement seeds) s, L.intercept) = 0) ∧
      caseTwoVec ℚ (octagonPlacement seeds) (0, 0) = 0 ∧
      caseTwoMatrix (2 * m) *ᵥ caseTwoVec ℚ (octagonPlacement seeds) (0, 0) = 0 := by
  let Q := octagonPlacement seeds
  have hQ : Q = octagonPlacement seeds := rfl
  have hv' := (validOctagonSeeds_def m seeds).mp hv
  have h0_notMem : ((0 : ℤ), (0 : ℤ)) ∉ seeds.biUnion octagonOrbit := by
    intro hm
    obtain ⟨p, hp, h0p⟩ := Finset.mem_biUnion.mp hm
    have hpb := hv'.2.1 p hp
    rw [mem_octagonOrbit_iff] at h0p
    rcases h0p with h | h | h | h | h | h | h | h <;>
      (simp only [Prod.ext_iff] at h; omega)
  have hdisj_orb : (seeds : Set (ℤ × ℤ)).PairwiseDisjoint octagonOrbit := by
    intro p hp q hq hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hup huq
    exact hne (octagon_seed_eq_of_coord_eq hv hp hq hup huq (Or.inl rfl))
  have hsub : (Q : Set (ℤ × ℤ)) ⊆ centeredBoard (4 * m) := by
    intro u hu
    rw [Finset.mem_coe, hQ, octagonPlacement_def, Finset.mem_insert] at hu
    rw [mem_centeredBoard_iff]
    rcases hu with rfl | hu
    · dsimp; omega
    · obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
      have hpb := hv'.2.1 p hp
      rw [mem_octagonOrbit_iff] at hup
      rcases hup with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
  have hcard : Q.card = 8 * m + 1 := by
    rw [hQ, octagonPlacement_def, Finset.card_insert_of_notMem h0_notMem,
      Finset.card_biUnion hdisj_orb, Finset.sum_congr rfl fun p hp ↦
        card_octagonOrbit_of_lt (hv'.2.1 p hp).1 (hv'.2.1 p hp).2.1,
      Finset.sum_const, hv'.1, smul_eq_mul]
    omega
  have hline_pair : ∀ p ∈ seeds, ∀ u ∈ octagonOrbit p, ∀ s : QueenSlope,
      ∃ w ∈ octagonOrbit p, w ≠ u ∧
        ∀ z ∈ Q, (QueenLine.through s u).Covers z → z = u ∨ z = w := by
    intro p hp u hup s
    have hpb := hv'.2.1 p hp
    obtain ⟨w, hwp, hwu, honly⟩ := octagonOrbit_card_filter_through_eq_two hpb.1 hpb.2.1 hup s
    refine ⟨w, hwp, hwu, fun z hz hcov ↦ ?_⟩
    rw [hQ, octagonPlacement_def, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact False.elim (octagonOrbit_not_cover_origin hpb.1 hpb.2.1 hup s hcov)
    · obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.mp hz
      have hpq : p = q := by
        cases s
        · simp only [QueenLine.through_vertical, QueenLine.covers_vertical_iff] at hcov
          exact octagon_seed_eq_of_coord_eq hv hp hq hup hzq (Or.inl hcov.symm)
        · simp only [QueenLine.through_horizontal, QueenLine.covers_horizontal_iff] at hcov
          exact octagon_seed_eq_of_coord_eq hv hp hq hup hzq (Or.inr hcov.symm)
        · simp only [QueenLine.through_diagPos, QueenLine.covers_diagPos_iff] at hcov
          exact octagon_seed_eq_of_diag_eq hv hp hq hup hzq (Or.inl hcov.symm)
        · simp only [QueenLine.through_diagNeg, QueenLine.covers_diagNeg_iff] at hcov
          exact octagon_seed_eq_of_diag_eq hv hp hq hup hzq (Or.inr hcov.symm)
      subst hpq
      exact honly z hzq hcov
  have hno : NoThreeInALine (Q : Set (ℤ × ℤ)) := by
    rw [noThreeInALine_finset_iff_forall_mem]
    intro u₁ hu₁ u₂ hu₂ u₃ hu₃ s h12 h13
    by_cases h12_eq : u₁ = u₂
    · exact Or.inl h12_eq
    · by_cases h13_eq : u₁ = u₃
      · exact Or.inr (Or.inl h13_eq)
      · rw [hQ, octagonPlacement_def, Finset.mem_insert] at hu₁
        rcases hu₁ with rfl | hu₁_orb
        · rw [hQ, octagonPlacement_def, Finset.mem_insert] at hu₂
          rcases hu₂ with rfl | hu₂_orb
          · exact Or.inl rfl
          · obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu₂_orb
            have hsym : (QueenLine.through s u₂).Covers (0, 0) := by
              rw [QueenLine.through_covers_iff] at h12 ⊢; exact h12.symm
            exact False.elim (octagonOrbit_not_cover_origin (hv'.2.1 p hp).1
              (hv'.2.1 p hp).2.1 hup s hsym)
        · obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu₁_orb
          obtain ⟨w, _, _, honly⟩ := hline_pair p hp u₁ hup s
          have h2w : u₂ = w := (honly u₂ hu₂ h12).resolve_left (Ne.symm h12_eq)
          have h3w : u₃ = w := (honly u₃ hu₃ h13).resolve_left (Ne.symm h13_eq)
          exact Or.inr (Or.inr (h2w.trans h3w.symm))
  have hlon : lonelyQueensFinset Q = {(0, 0)} := by
    ext z
    simp only [mem_lonelyQueensFinset_iff, isLonelyQueen_def, Finset.mem_coe,
      Finset.mem_singleton]
    refine ⟨fun ⟨hz, hnone⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hQ, octagonPlacement_def, Finset.mem_insert] at hz
      rcases hz with rfl | hz_orb
      · rfl
      · obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz_orb
        have hpb := hv'.2.1 p hp
        rcases p with ⟨x, y⟩
        dsimp at hpb
        have hmem2 : (z.1, -z.2) ∈ Q := by
          rw [hQ, octagonPlacement_def]
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(x, y), hp, ?_⟩)
          rw [mem_octagonOrbit_iff] at hzp ⊢
          rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have hne2 : (z.1, -z.2) ≠ z := by
          intro e
          have := congrArg Prod.snd e
          dsimp at this
          rw [mem_octagonOrbit_iff] at hzp
          rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp at this <;> omega
        exact False.elim (hnone (z.1, -z.2) hmem2 hne2
          ((collinear_iff_exists_queenLine hne2.symm).mpr
            ⟨QueenLine.through .vertical z, QueenLine.through_covers_self _ z, by simp⟩))
    · subst h
      refine ⟨by rw [hQ, octagonPlacement_def]; exact Finset.mem_insert_self _ _,
        fun r hr hr0 hadj ↦ ?_⟩
      obtain ⟨L, hL0, hLr⟩ := (collinear_iff_exists_queenLine hr0.symm).mp hadj
      rw [hQ, octagonPlacement_def, Finset.mem_insert] at hr
      rcases hr with rfl | hr_orb
      · exact hr0 rfl
      · obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr_orb
        have htr : L = QueenLine.through L.slope r := QueenLine.covers_iff_eq_through.mp hLr
        exact octagonOrbit_not_cover_origin (hv'.2.1 p hp).1 (hv'.2.1 p hp).2.1 hrp L.slope
          (htr ▸ hL0)
  have hall_cov : ∀ q ∈ Q \ lonelyQueensFinset Q, ∀ s : QueenSlope,
      ∃ L ∈ slopeLines Q s, L.Covers q := by
    intro q hq s
    have hq_orb : q ∈ seeds.biUnion octagonOrbit := by
      rw [hlon, Finset.mem_sdiff, Finset.mem_singleton, hQ, octagonPlacement_def,
        Finset.mem_insert] at hq
      exact hq.1.resolve_left hq.2
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq_orb
    have hpb := hv'.2.1 p hp
    rcases p with ⟨x, y⟩
    dsimp at hpb
    have hmemQ : ∀ w ∈ octagonOrbit (x, y), w ∈ Q := fun w hw ↦ by
      rw [hQ, octagonPlacement_def]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(x, y), hp, hw⟩)
    have hmem_def : QueenLine.through s q ∈ definedLinesFinset Q := by
      rw [mem_definedLinesFinset_iff, isDefinedLine_def]
      have hqQ : q ∈ Q := hmemQ q hqp
      cases s
      · refine ⟨q, hqQ, (q.1, -q.2), hmemQ _ ?_, ?_, QueenLine.through_covers_self _ q, by simp⟩
        · rw [mem_octagonOrbit_iff] at hqp ⊢
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro e; have := congrArg Prod.snd e; dsimp at this
          rw [mem_octagonOrbit_iff] at hqp
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at this <;> omega
      · refine ⟨q, hqQ, (-q.1, q.2), hmemQ _ ?_, ?_, QueenLine.through_covers_self _ q, by simp⟩
        · rw [mem_octagonOrbit_iff] at hqp ⊢
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro e; have := congrArg Prod.fst e; dsimp at this
          rw [mem_octagonOrbit_iff] at hqp
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at this <;> omega
      · refine ⟨q, hqQ, (-q.2, -q.1), hmemQ _ ?_, ?_, QueenLine.through_covers_self _ q,
          by simp only [QueenLine.through_diagPos, QueenLine.covers_diagPos_iff]; omega⟩
        · rw [mem_octagonOrbit_iff] at hqp ⊢
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro e; have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp at h1 h2
          rw [mem_octagonOrbit_iff] at hqp
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp at h1 h2 <;> omega
      · refine ⟨q, hqQ, (q.2, q.1), hmemQ _ ?_, ?_, QueenLine.through_covers_self _ q,
          by simp only [QueenLine.through_diagNeg, QueenLine.covers_diagNeg_iff]; omega⟩
        · rw [mem_octagonOrbit_iff] at hqp ⊢
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro e; have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp at h1 h2
          rw [mem_octagonOrbit_iff] at hqp
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp at h1 h2 <;> omega
    exact ⟨QueenLine.through s q, mem_slopeLines_iff.mpr ⟨hmem_def, rfl⟩,
      QueenLine.through_covers_self s q⟩
  have hcardL : ∀ s : QueenSlope, (slopeLines Q s).card = 4 * m := fun s ↦ by
    have h := card_nonLonely_eq_two_mul_card_definedLinesSlope hno s (fun q hq ↦ hall_cov q hq s)
    rw [hcard, hlon, Finset.card_singleton] at h
    omega
  have hsdiff_eq : Q \ lonelyQueensFinset Q = seeds.biUnion octagonOrbit := by
    rw [hlon, hQ, octagonPlacement_def]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, fun e ↦ h0_notMem (e ▸ h)⟩⟩
  have hsum_orb : ∀ p ∈ seeds, ∀ s : QueenSlope,
      (∑ z ∈ octagonOrbit p, (QueenLine.through s z).intercept) = 0 := by
    intro p hp s
    have hpb := hv'.2.1 p hp
    rcases p with ⟨x, y⟩
    dsimp at hpb
    rw [octagonOrbit_def]
    repeat rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega)]
    rw [Finset.sum_singleton]
    cases s
    · simp only [QueenLine.through_vertical]; omega
    · simp only [QueenLine.through_horizontal]; omega
    · simp only [QueenLine.through_diagPos]; omega
    · simp only [QueenLine.through_diagNeg]; omega
  have hsumL : ∀ s : QueenSlope, (∑ L ∈ slopeLines Q s, L.intercept) = 0 := fun s ↦ by
    have h := sum_intercept_nonLonely_eq_two_mul_sum_definedLines hno s (fun q hq ↦ hall_cov q hq s)
    rw [hsdiff_eq, Finset.sum_biUnion hdisj_orb,
      Finset.sum_congr rfl fun p hp ↦ hsum_orb p hp s, Finset.sum_const_zero] at h
    omega
  have hvec : caseTwoVec ℚ Q (0, 0) = 0 := by
    funext i
    have hv0 : ∑ L ∈ slopeLines Q .vertical, (L.intercept : ℚ) = 0 := by
      exact_mod_cast hsumL .vertical
    have hh0 : ∑ L ∈ slopeLines Q .horizontal, (L.intercept : ℚ) = 0 := by
      exact_mod_cast hsumL .horizontal
    have hp0 : ∑ L ∈ slopeLines Q .diagPos, (L.intercept : ℚ) = 0 := by
      exact_mod_cast hsumL .diagPos
    have hn0 : ∑ L ∈ slopeLines Q .diagNeg, (L.intercept : ℚ) = 0 := by
      exact_mod_cast hsumL .diagNeg
    fin_cases i <;> simp [caseTwoVec_def, hv0, hh0, hp0, hn0]
  exact ⟨hsub, hcard, hno, hlon, hcardL, hsumL, hvec, by rw [hvec, Matrix.mulVec_zero]⟩

/-- Counterexample to the unguarded seed condition for nested octagons: for $m = 2$ ($n = 17$),
the seeds `{(3, 2), (4, 1)}` satisfy $0 < y_i < x_i \le 2m = 4$, pairwise distinct coordinates
`{3, 2, 4, 1}`, and distinct slopes $2 / 3 \neq 1 / 4$, yet `octagonPlacement {(3, 2), (4, 1)}`
places $4$ collinear queens `(1, 4), (2, 3), (3, 2), (4, 1)` on the antidiagonal $x + y = 5$. -/
theorem not_noThreeInALine_octagon_seed32_41 :
    ¬ NoThreeInALine (octagonPlacement {(3, 2), (4, 1)} : Set (ℤ × ℤ)) := by
  rw [noThreeInALine_finset_iff_forall_mem]
  decide

/-- The $9$-queen nested-octagon placement `octagonPlacement {(4, 1)}` on `centeredBoard 4` with
central lonely queen `(0, 0)` and octant seed `(4, 1)`. -/
def fig3Placement : Finset (ℤ × ℤ) :=
  {(0, 0), (-1, -4), (1, -4), (-4, -1), (4, -1), (-4, 1), (4, 1), (-1, 4), (1, 4)}

/-- The $12$ unoccupied squares on `centeredBoard 4` left uncovered by `definedLinesFinset
fig3Placement`, where an added queen does not create three in a line. -/
def fig3CrossedSquares : Finset (ℤ × ℤ) :=
  {(-3, -3), (3, -3), (-2, -2), (0, -2), (2, -2), (-2, 0),
   (2, 0), (-2, 2), (0, 2), (2, 2), (-3, 3), (3, 3)}

/-- `fig3Placement` equals `octagonPlacement {(4, 1)}`, has size $9$, satisfies `NoThreeInALine`,
has unique lonely queen `(0, 0)` and `caseTwoVec = 0`, is NOT a good placement on
`centeredBoard 4`, and its uncovered unoccupied squares on `centeredBoardFinset 4` are precisely
`fig3CrossedSquares`. -/
theorem fig3Placement_properties :
    fig3Placement = octagonPlacement {(4, 1)} ∧
      fig3Placement.card = 9 ∧
      NoThreeInALine (fig3Placement : Set (ℤ × ℤ)) ∧
      lonelyQueensFinset fig3Placement = {(0, 0)} ∧
      caseTwoVec ℚ fig3Placement (0, 0) = 0 ∧
      ¬ IsGoodPlacement (centeredBoard 4) fig3Placement ∧
      ((centeredBoardFinset 4 \ fig3Placement).filter fun p ↦
        ∀ L ∈ definedLinesFinset fig3Placement, ¬ L.Covers p) = fig3CrossedSquares := by
  have heq : fig3Placement = octagonPlacement {(4, 1)} := by decide
  have hv : ValidOctagonSeeds 1 {(4, 1)} := by
    rw [validOctagonSeeds_def]
    decide
  have hnull := octagonPlacement_in_nullspace hv
  refine ⟨heq, by decide, heq ▸ hnull.2.2.1, heq ▸ hnull.2.2.2.1, heq ▸ hnull.2.2.2.2.2.2.1, ?_,
    by decide⟩
  rw [← coe_centeredBoardFinset, isGoodPlacement_finset_iff]
  decide

/-- For $n = 9$ ($m = 1$), there are exactly $6$ octant seed squares `(x, y)` with
`0 < y < x ≤ 4`. -/
theorem card_validOctagonSeeds9 :
    ((Finset.Icc (1 : ℤ) 4 ×ˢ Finset.Icc (1 : ℤ) 4).filter (fun p ↦ p.2 < p.1)).card = 6 := by
  decide

end NestedOctagons

/-! ### 3. Joint Non-Vacuity and Sharpness Witnesses on $9 \times 9$ and $17 \times 17$ -/

section NonVacuityWitnesses

private lemma isGoodPlacement_centeredBoard_iff_interval {m : ℕ} {Q : Finset (ℤ × ℤ)} :
    IsGoodPlacement (centeredBoard m) Q ↔
      Q ⊆ centeredBoardFinset m ∧
        (∀ s : QueenSlope, ∀ c ∈ Finset.Icc (-2 * (m : ℤ)) (2 * m),
          (Q.filter (fun p ↦ (⟨s, c⟩ : QueenLine).Covers p)).card ≤ 2) ∧
        ∀ p ∈ centeredBoardFinset m, p ∈ Q ∨
          ∃ s : QueenSlope, 2 ≤ (Q.filter (fun q ↦ (QueenLine.through s p).Covers q)).card := by
  rw [isGoodPlacement_iff_covered, ← coe_centeredBoardFinset, Finset.coe_subset,
    noThreeInALine_finset_iff]
  refine and_congr_right fun hsub ↦ and_congr ?_ ?_
  · refine ⟨fun h s c _ ↦ h ⟨s, c⟩, fun h ⟨s, c⟩ ↦ ?_⟩
    by_cases hne : (Q.filter (fun p ↦ (⟨s, c⟩ : QueenLine).Covers p)).Nonempty
    · obtain ⟨p, hp⟩ := hne
      rw [Finset.mem_filter] at hp
      have hpB := mem_centeredBoardFinset_iff.mp (hsub hp.1)
      refine h s c (Finset.mem_Icc.mpr ?_)
      cases s
      · simp only [QueenLine.covers_vertical_iff] at hp; omega
      · simp only [QueenLine.covers_horizontal_iff] at hp; omega
      · simp only [QueenLine.covers_diagPos_iff] at hp; omega
      · simp only [QueenLine.covers_diagNeg_iff] at hp; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  · refine ⟨fun h p hpB ↦ ?_, fun h p hpB hpQ ↦ ?_⟩
    · by_cases hpQ : p ∈ Q
      · exact Or.inl hpQ
      · obtain ⟨L, hL, hLp⟩ := h p (Finset.mem_coe.mpr hpB) hpQ
        refine Or.inr ⟨L.slope, ?_⟩
        rw [← QueenLine.covers_iff_eq_through.mp hLp]
        exact isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp hL)
    · rcases h p (Finset.mem_coe.mp hpB) with hmem | ⟨s, hs⟩
      · exact False.elim (hpQ hmem)
      · exact ⟨QueenLine.through s p,
          mem_definedLinesFinset_iff.mpr (isDefinedLine_finset_iff.mpr hs),
          QueenLine.through_covers_self s p⟩

private lemma notMem_uncovPerimeter_of_strict_witnesses {m : ℕ} {Q : Finset (ℤ × ℤ)}
    {q₀ : ℤ × ℤ} {x₁ x₂ y₁ y₂ : ℤ}
    (hx₁ : -(m : ℤ) ≤ x₁ ∧ x₁ ≤ m) (hx₂ : -(m : ℤ) ≤ x₂ ∧ x₂ ≤ m)
    (hy₁ : -(m : ℤ) ≤ y₁ ∧ y₁ ≤ m) (hy₂ : -(m : ℤ) ≤ y₂ ∧ y₂ ≤ m)
    (hc₁ : (Q.filter (fun p ↦ p.1 = x₁)).card < 2)
    (hc₂ : (Q.filter (fun p ↦ p.1 = x₂)).card < 2)
    (hr₁ : (Q.filter (fun p ↦ p.2 = y₁)).card < 2)
    (hr₂ : (Q.filter (fun p ↦ p.2 = y₂)).card < 2)
    (hlt_x₁ : x₁ < q₀.1) (hlt_x₂ : q₀.1 < x₂)
    (hlt_y₁ : y₁ < q₀.2) (hlt_y₂ : q₀.2 < y₂) :
    q₀ ∉ uncovPerimeter m Q := by
  have hm_c₁ : x₁ ∈ uncovCols m Q := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hx₁, fun h ↦ by
    have := isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp
      (mem_interceptFinset_iff.mp h))
    simp only [QueenLine.covers_vertical_iff] at this
    omega⟩
  have hm_c₂ : x₂ ∈ uncovCols m Q := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hx₂, fun h ↦ by
    have := isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp
      (mem_interceptFinset_iff.mp h))
    simp only [QueenLine.covers_vertical_iff] at this
    omega⟩
  have hm_r₁ : y₁ ∈ uncovRows m Q := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hy₁, fun h ↦ by
    have := isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp
      (mem_interceptFinset_iff.mp h))
    simp only [QueenLine.covers_horizontal_iff] at this
    omega⟩
  have hm_r₂ : y₂ ∈ uncovRows m Q := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hy₂, fun h ↦ by
    have := isDefinedLine_finset_iff.mp (mem_definedLinesFinset_iff.mp
      (mem_interceptFinset_iff.mp h))
    simp only [QueenLine.covers_horizontal_iff] at this
    omega⟩
  intro hmem
  rcases (Finset.mem_filter.mp hmem).2 with h | h | h | h
  · exact not_le.mpr hlt_x₁ (h x₁ hm_c₁)
  · exact not_le.mpr hlt_x₂ (h x₂ hm_c₂)
  · exact not_le.mpr hlt_y₁ (h y₁ hm_r₁)
  · exact not_le.mpr hlt_y₂ (h y₂ hm_r₂)

/-- Good placement of $15$ queens on `centeredBoard 4` ($9 \times 9$, $k = 2$) whose unique lonely
queen is `(0, 0)` strictly inside `uncoveredBoard 4` (`uncovCols = {-3, 0, 1}`,
`uncovRows = {-2, 0, 1}`). -/
def centeredLonely9Placement : Finset (ℤ × ℤ) :=
  {(-4, -3), (-4, -1), (-3, 1), (-2, -1), (-2, 4), (-1, 2), (-1, 3), (0, 0),
   (1, -2), (2, -4), (2, 4), (3, -4), (3, 2), (4, -3), (4, 3)}

/-- `centeredLonely9Placement` is a good placement on `centeredBoard 4` with unique lonely queen
`(0, 0)` outside `uncovPerimeter 4`. -/
theorem isGoodPlacement_centeredLonely9Placement :
    IsGoodPlacement (centeredBoard 4) centeredLonely9Placement ∧
      lonelyQueensFinset centeredLonely9Placement = {(0, 0)} ∧
      (0, 0) ∉ uncovPerimeter 4 centeredLonely9Placement := by
  refine ⟨by rw [isGoodPlacement_centeredBoard_iff_interval]; decide, by decide, ?_⟩
  exact notMem_uncovPerimeter_of_strict_witnesses (x₁ := -3) (x₂ := 1) (y₁ := -2) (y₂ := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Good placement of $15$ queens on `centeredBoard 4` ($9 \times 9$, $k = 2$) whose unique lonely
queen is `(1, 0) ≠ (0, 0)` strictly inside `uncoveredBoard 4` (`uncovCols = {-3, 1, 3}`,
`uncovRows = {-3, 0, 1}`). -/
def offCenterLonely9Placement : Finset (ℤ × ℤ) :=
  {(-4, -4), (-4, 2), (-3, 3), (-2, -4), (-2, 1), (-1, -1), (-1, 4), (0, 3),
   (0, 4), (1, 0), (2, -3), (2, -2), (3, -1), (4, -2), (4, 2)}

/-- `offCenterLonely9Placement` is a good placement on `centeredBoard 4` with unique off-center
lonely queen `(1, 0)` outside `uncovPerimeter 4`. -/
theorem isGoodPlacement_offCenterLonely9Placement :
    IsGoodPlacement (centeredBoard 4) offCenterLonely9Placement ∧
      lonelyQueensFinset offCenterLonely9Placement = {(1, 0)} ∧
      (1, 0) ∉ uncovPerimeter 4 offCenterLonely9Placement := by
  refine ⟨by rw [isGoodPlacement_centeredBoard_iff_interval]; decide, by decide, ?_⟩
  exact notMem_uncovPerimeter_of_strict_witnesses (x₁ := -3) (x₂ := 3) (y₁ := -3) (y₂ := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Joint $9 \times 9$ ($n = 9 = 4 \cdot 2 + 1 \ge 5$) non-vacuity and sharpness witness for
`four_mul_add_two_le_card_centeredBoard` and `four_mul_add_two_le_card_of_disjoint_uncovPerimeter`:
(1) `fig1Placement` has `lonelyQueensFinset = ∅` and attains the sharp bound `Q.card = 10`;
(2) `centeredLonely9Placement` has unique lonely queen `(0, 0)` outside `uncovPerimeter 4`; and
(3) `offCenterLonely9Placement` has unique off-center lonely queen `(1, 0) ≠ (0, 0)` outside
`uncovPerimeter 4`. -/
theorem exists_good_placement_nine_sharp_and_centered_lonely :
    (∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (centeredBoard 4) Q ∧
      lonelyQueensFinset Q = ∅ ∧ Q.card = 10) ∧
    (∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (centeredBoard 4) Q ∧
      lonelyQueensFinset Q = {(0, 0)} ∧ (0, 0) ∉ uncovPerimeter 4 Q ∧ 10 ≤ Q.card) ∧
    (∃ Q : Finset (ℤ × ℤ), IsGoodPlacement (centeredBoard 4) Q ∧
      lonelyQueensFinset Q = {(1, 0)} ∧ (1, 0) ∉ uncovPerimeter 4 Q ∧ 10 ≤ Q.card) :=
  ⟨⟨fig1Placement, isGoodPlacement_fig1Placement, lonelyQueensFinset_fig1Placement,
      card_fig1Placement⟩,
   ⟨centeredLonely9Placement, isGoodPlacement_centeredLonely9Placement.1,
      isGoodPlacement_centeredLonely9Placement.2.1,
      isGoodPlacement_centeredLonely9Placement.2.2,
      four_mul_add_two_le_card_of_lonely_subset_origin (by decide : 1 ≤ 2)
        isGoodPlacement_centeredLonely9Placement.1
        (by rw [isGoodPlacement_centeredLonely9Placement.2.1])⟩,
   ⟨offCenterLonely9Placement, isGoodPlacement_offCenterLonely9Placement.1,
      isGoodPlacement_offCenterLonely9Placement.2.1,
      isGoodPlacement_offCenterLonely9Placement.2.2,
      four_mul_add_two_le_card_centeredBoard (by decide : 1 ≤ 2)
        isGoodPlacement_offCenterLonely9Placement.1 fun q₀ hlon ↦ Or.inr (by
          have hq₀ : q₀ = (1, 0) := Finset.singleton_injective
            (hlon.symm.trans isGoodPlacement_offCenterLonely9Placement.2.1)
          exact hq₀ ▸ isGoodPlacement_offCenterLonely9Placement.2.2)⟩⟩

/-- Non-vacuity witness for `octagonPlacement_in_nullspace` with multiple nested octagons ($m = 2$,
$n = 17$, seeds `{(4, 1), (8, 2)}`). -/
theorem exists_octagonPlacement_two_seeds_in_nullspace :
    ∃ seeds : Finset (ℤ × ℤ), ValidOctagonSeeds 2 seeds ∧
      (octagonPlacement seeds).card = 17 ∧
      NoThreeInALine (octagonPlacement seeds : Set (ℤ × ℤ)) ∧
      lonelyQueensFinset (octagonPlacement seeds) = {(0, 0)} ∧
      caseTwoVec ℚ (octagonPlacement seeds) (0, 0) = 0 := by
  have hv : ValidOctagonSeeds 2 {(4, 1), (8, 2)} := by
    rw [validOctagonSeeds_def]
    decide
  have h := octagonPlacement_in_nullspace hv
  exact ⟨{(4, 1), (8, 2)}, hv, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2401_03119
