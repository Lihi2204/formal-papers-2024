module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.PossibleGaloisGroups
public import Papers.arxiv_2410_00870.ResolventDistinction
public import Papers.arxiv_2410_00870.IrreducibilityTests

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Galois Group Realizations for `x^{12} + a x^6 + b`

This module verifies all seventeen concrete rational polynomial examples witnessing every realizable
triple `(G_4, G_6, G_{12})` of quartic, sextic, and dodecic permutation Galois groups for
irreducible trinomials `f(x) = x^{12} + a x^6 + b \in \mathbb{Q}[x]`, proving both the realization
of every `(G_4, G_6, G_{12})` entry and the realization of all sixteen canonical degree-`12`
groups in `canonicalDegree12Groups`.

## Main declarations

- `realization_4T1_6T3_12T11`, `realization_4T1_6T9_12T39`,
  `realization_4T2_6T1_12T2`, `realization_4T2_6T2_12T3`, `realization_4T2_6T5_12T18`,
  `realization_4T2_6T3_12T3`, `realization_4T2_6T3_12T10`,
  `realization_4T2_6T9_12T16`, `realization_4T2_6T9_12T37`,
  `realization_4T3_6T1_12T14`, `realization_4T3_6T2_12T15`, `realization_4T3_6T5_12T42`,
  `realization_4T3_6T3_12T12`, `realization_4T3_6T3_12T13`, `realization_4T3_6T3_12T28`,
  `realization_4T3_6T9_12T38`, `realization_4T3_6T9_12T81`: verified concrete rational
  realizations of all seventeen `(G_4, G_6, G_{12})` triples.
- `realizableGaloisTriples`, `realizableGaloisTriples_def`: the seventeen-element list of all
  realizable `(G_4, G_6, G_{12})` triples.
- `exists_irreducible_dodecicTrinomial_for_each_pair_and_group`: every triple in
  `realizableGaloisTriples` is realized by an irreducible rational trinomial `x^{12} + a x^6 + b`.
- `forall_mem_canonicalDegree12Groups_exists_irreducible_dodecicTrinomial`: every group in
  `canonicalDegree12Groups` occurs as `Gal(x^{12} + a x^6 + b)` for some `a, b \in \mathbb{Q}`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Subsection `\label{G12a}`, Proposition `\label{dodecicgal}`, Table `\label{tabley1}`, and
Table `\label{tabley2}`, lines 231–305.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm

/-! ### 1. Arithmetic non-square, non-cube, and biquadratic witness helpers -/

private lemma not_isSquare_of_between {q : ℚ} (n k : ℤ)
    (h : q = (n : ℚ) ∧ 0 ≤ k ∧ k ^ 2 < n ∧ n < (k + 1) ^ 2) : ¬ IsSquare q :=
  h.1 ▸ not_isSquare_intCast_of_between h.2.1 h.2.2.1 h.2.2.2

private lemma not_isCube_of_between {q : ℚ} (n k : ℤ)
    (h : q = (n : ℚ) ∧ k ^ 3 < n ∧ n < (k + 1) ^ 3) : ¬ IsCube q :=
  h.1 ▸ not_isCube_intCast_of_between h.2.1 h.2.2

private lemma not_exists_sb_of_sq {a b s₀ : ℚ} (hs₀ : s₀ ^ 2 = b)
    (hp : ¬ IsSquare (3 * (a + 2 * s₀))) (hm : ¬ IsSquare (3 * (a - 2 * s₀))) :
    ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) := by
  rintro ⟨sb, hsb, hsq⟩
  have hprod : (sb - s₀) * (sb + s₀) = 0 := by linear_combination hsb - hs₀
  rcases mul_eq_zero.mp hprod with h1 | h1
  · rw [sub_eq_zero.mp h1] at hsq
    exact hsq.elim hp hm
  · rw [eq_neg_of_add_eq_zero_left h1,
      show 3 * (a + 2 * -s₀) = 3 * (a - 2 * s₀) by ring,
      show 3 * (a - 2 * -s₀) = 3 * (a + 2 * s₀) by ring] at hsq
    exact hsq.elim hm hp

/-! ### 2. Seventeen concrete rational polynomial realizations -/

/-- Realization `x^{12} + 8 x^6 + 8` over `ℚ`: the dodecic is irreducible, `x^4 + 8 x^2 + 8`
has Galois group `group4T1`, `x^6 + 8 x^3 + 8` has Galois group `group6T3`, and
`x^{12} + 8 x^6 + 8` has Galois group `group12T11`. -/
theorem realization_4T1_6T3_12T11 :
    Irreducible (dodecicTrinomial 8 8) ∧
      (quarticBiquad 8 8).HasPermGaloisGroup group4T1 ∧
      (sexticTrinomial 8 8).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 8 8).HasPermGaloisGroup group12T11 := by
  have hirr := irreducible_dodecicTrinomial_8_8
  have h4 : (quarticBiquad 8 8).HasPermGaloisGroup group4T1 :=
    (hasPermGaloisGroup_quarticBiquad_4T1_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨16, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr 8 8) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have h6 : (sexticTrinomial 8 8).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr ⟨hncav, Or.inl ⟨2, by norm_num⟩⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T3 hirr h4 h6⟩

/-- Realization `x^{12} + 4 x^6 + 2` over `ℚ`: the dodecic is irreducible, `x^4 + 4 x^2 + 2`
has Galois group `group4T1`, `x^6 + 4 x^3 + 2` has Galois group `group6T9`, and
`x^{12} + 4 x^6 + 2` has Galois group `group12T39`. -/
theorem realization_4T1_6T9_12T39 :
    Irreducible (dodecicTrinomial 4 2) ∧
      (quarticBiquad 4 2).HasPermGaloisGroup group4T1 ∧
      (sexticTrinomial 4 2).HasPermGaloisGroup group6T9 ∧
      (dodecicTrinomial 4 2).HasPermGaloisGroup group12T39 := by
  have hirr := irreducible_dodecicTrinomial_4_2
  have h4 : (quarticBiquad 4 2).HasPermGaloisGroup group4T1 :=
    (hasPermGaloisGroup_quarticBiquad_4T1_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨4, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr 4 2) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have hncube : ¬ IsCube (2 : ℚ) := not_isCube_of_between 2 1 (by norm_num)
  have h6 : (sexticTrinomial 4 2).HasPermGaloisGroup group6T9 :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, hncube, irreducible_cavalloCubic_4_2⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T9 hirr h4 h6⟩

/-- Realization `x^{12} - x^6 + 1` over `ℚ`: the dodecic is irreducible, `x^4 - x^2 + 1` has
Galois group `group4T2`, `x^6 - x^3 + 1` has Galois group `group6T1`, and `x^{12} - x^6 + 1` has
Galois group `group12T2`. -/
theorem realization_4T2_6T1_12T2 :
    Irreducible (dodecicTrinomial (-1) 1) ∧
      (quarticBiquad (-1) 1).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial (-1) 1).HasPermGaloisGroup group6T1 ∧
      (dodecicTrinomial (-1) 1).HasPermGaloisGroup group12T2 := by
  have hirr := irreducible_dodecicTrinomial_neg1_1
  have h4 : (quarticBiquad (-1) 1).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨1, by norm_num⟩
  have hcav : IsSquare (cavalloDiscr (-1) 1) := ⟨3, by rw [cavalloDiscr_def]; norm_num⟩
  have h6 : (sexticTrinomial (-1) 1).HasPermGaloisGroup group6T1 :=
    (hasPermGaloisGroup_sexticTrinomial_6T1_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, ⟨1, by norm_num⟩, irreducible_cavalloCubic_neg1_1⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T1 hirr h4 h6⟩

/-- Realization `x^{12} + 572 x^6 + 470596` over `ℚ`: the dodecic is irreducible,
`x^4 + 572 x^2 + 470596` has Galois group `group4T2`, `x^6 + 572 x^3 + 470596` has Galois group
`group6T2`, and `x^{12} + 572 x^6 + 470596` has Galois group `group12T3`. -/
theorem realization_4T2_6T2_12T3 :
    Irreducible (dodecicTrinomial 572 470596) ∧
      (quarticBiquad 572 470596).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial 572 470596).HasPermGaloisGroup group6T2 ∧
      (dodecicTrinomial 572 470596).HasPermGaloisGroup group12T3 := by
  have hirr := irreducible_dodecicTrinomial_572_470596
  have h4 : (quarticBiquad 572 470596).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨686, by norm_num⟩
  have hcav : IsSquare (cavalloDiscr 572 470596) := ⟨2160, by rw [cavalloDiscr_def]; norm_num⟩
  have h6 : (sexticTrinomial 572 470596).HasPermGaloisGroup group6T2 :=
    (hasPermGaloisGroup_sexticTrinomial_6T2_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, not_irreducible_cavalloCubic_572_470596⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T2 hirr h4 h6⟩

/-- Realization `x^{12} + 2 x^6 + 4` over `ℚ`: the dodecic is irreducible, `x^4 + 2 x^2 + 4`
has Galois group `group4T2`, `x^6 + 2 x^3 + 4` has Galois group `group6T5`, and
`x^{12} + 2 x^6 + 4` has Galois group `group12T18`. -/
theorem realization_4T2_6T5_12T18 :
    Irreducible (dodecicTrinomial 2 4) ∧
      (quarticBiquad 2 4).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial 2 4).HasPermGaloisGroup group6T5 ∧
      (dodecicTrinomial 2 4).HasPermGaloisGroup group12T18 := by
  have hirr := irreducible_dodecicTrinomial_2_4
  have h4 : (quarticBiquad 2 4).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨2, by norm_num⟩
  have hcav : IsSquare (cavalloDiscr 2 4) := ⟨6, by rw [cavalloDiscr_def]; norm_num⟩
  have hncube : ¬ IsCube (4 : ℚ) := not_isCube_of_between 4 1 (by norm_num)
  have h6 : (sexticTrinomial 2 4).HasPermGaloisGroup group6T5 :=
    (hasPermGaloisGroup_sexticTrinomial_6T5_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, hncube, irreducible_cavalloCubic_2_4⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T5 hirr h4 h6⟩

/-- Realization `x^{12} + 5 x^6 + 1` over `ℚ`: the dodecic is irreducible, `x^4 + 5 x^2 + 1`
has Galois group `group4T2`, `x^6 + 5 x^3 + 1` has Galois group `group6T3`, and
`x^{12} + 5 x^6 + 1` has Galois group `group12T3`. -/
theorem realization_4T2_6T3_12T3 :
    Irreducible (dodecicTrinomial 5 1) ∧
      (quarticBiquad 5 1).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial 5 1).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 5 1).HasPermGaloisGroup group12T3 := by
  have hirr := irreducible_dodecicTrinomial_5_1
  have h4 : (quarticBiquad 5 1).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨1, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr 5 1) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have h6 : (sexticTrinomial 5 1).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr ⟨hncav, Or.inl ⟨1, by norm_num⟩⟩
  have h12 : (dodecicTrinomial 5 1).HasPermGaloisGroup group12T3 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T3_iff_of_4T2_6T3 hirr h4 h6).mpr
      ⟨1, by norm_num, Or.inr ⟨3, by norm_num⟩⟩
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + 3 x^6 + 1` over `ℚ`: the dodecic is irreducible, `x^4 + 3 x^2 + 1`
has Galois group `group4T2`, `x^6 + 3 x^3 + 1` has Galois group `group6T3`, and
`x^{12} + 3 x^6 + 1` has Galois group `group12T10`. -/
theorem realization_4T2_6T3_12T10 :
    Irreducible (dodecicTrinomial 3 1) ∧
      (quarticBiquad 3 1).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial 3 1).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 3 1).HasPermGaloisGroup group12T10 := by
  have hirr := irreducible_dodecicTrinomial_3_1
  have h4 : (quarticBiquad 3 1).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨1, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr 3 1) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have h6 : (sexticTrinomial 3 1).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr ⟨hncav, Or.inl ⟨1, by norm_num⟩⟩
  have h12 : (dodecicTrinomial 3 1).HasPermGaloisGroup group12T10 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T10_iff_of_4T2_6T3 hirr h4 h6).mpr
      (not_exists_sb_of_sq (s₀ := 1) (by norm_num)
        (not_isSquare_of_between 15 3 (by norm_num)) (not_isSquare_of_between 3 1 (by norm_num)))
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} - x^6 + 4` over `ℚ`: the dodecic is irreducible, `x^4 - x^2 + 4` has
Galois group `group4T2`, `x^6 - x^3 + 4` has Galois group `group6T9`, and `x^{12} - x^6 + 4` has
Galois group `group12T16`. -/
theorem realization_4T2_6T9_12T16 :
    Irreducible (dodecicTrinomial (-1) 4) ∧
      (quarticBiquad (-1) 4).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial (-1) 4).HasPermGaloisGroup group6T9 ∧
      (dodecicTrinomial (-1) 4).HasPermGaloisGroup group12T16 := by
  have hirr := irreducible_dodecicTrinomial_neg1_4
  have h4 : (quarticBiquad (-1) 4).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨2, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr (-1) 4) :=
    not_isSquare_of_between 45 6 (by rw [cavalloDiscr_def]; norm_num)
  have hncube : ¬ IsCube (4 : ℚ) := not_isCube_of_between 4 1 (by norm_num)
  have h6 : (sexticTrinomial (-1) 4).HasPermGaloisGroup group6T9 :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, hncube, irreducible_cavalloCubic_neg1_4⟩
  have h12 : (dodecicTrinomial (-1) 4).HasPermGaloisGroup group12T16 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T16_iff_of_4T2_6T9 hirr h4 h6).mpr
      ⟨2, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + x^6 + 4` over `ℚ`: the dodecic is irreducible, `x^4 + x^2 + 4` has
Galois group `group4T2`, `x^6 + x^3 + 4` has Galois group `group6T9`, and `x^{12} + x^6 + 4` has
Galois group `group12T37`. -/
theorem realization_4T2_6T9_12T37 :
    Irreducible (dodecicTrinomial 1 4) ∧
      (quarticBiquad 1 4).HasPermGaloisGroup group4T2 ∧
      (sexticTrinomial 1 4).HasPermGaloisGroup group6T9 ∧
      (dodecicTrinomial 1 4).HasPermGaloisGroup group12T37 := by
  have hirr := irreducible_dodecicTrinomial_1_4
  have h4 : (quarticBiquad 1 4).HasPermGaloisGroup group4T2 :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr ⟨2, by norm_num⟩
  have hncav : ¬ IsSquare (cavalloDiscr 1 4) :=
    not_isSquare_of_between 45 6 (by rw [cavalloDiscr_def]; norm_num)
  have hncube : ¬ IsCube (4 : ℚ) := not_isCube_of_between 4 1 (by norm_num)
  have h6 : (sexticTrinomial 1 4).HasPermGaloisGroup group6T9 :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, hncube, irreducible_cavalloCubic_1_4⟩
  have h12 : (dodecicTrinomial 1 4).HasPermGaloisGroup group12T37 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T37_iff_of_4T2_6T9 hirr h4 h6).mpr
      (not_exists_sb_of_sq (s₀ := 2) (by norm_num)
        (not_isSquare_of_between 15 3 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num)))
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + 9 x^6 + 27` over `ℚ`: the dodecic is irreducible, `x^4 + 9 x^2 + 27`
has Galois group `group4T3`, `x^6 + 9 x^3 + 27` has Galois group `group6T1`, and
`x^{12} + 9 x^6 + 27` has Galois group `group12T14`. -/
theorem realization_4T3_6T1_12T14 :
    Irreducible (dodecicTrinomial 9 27) ∧
      (quarticBiquad 9 27).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 9 27).HasPermGaloisGroup group6T1 ∧
      (dodecicTrinomial 9 27).HasPermGaloisGroup group12T14 := by
  have hirr := irreducible_dodecicTrinomial_9_27
  have h4 : (quarticBiquad 9 27).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_of_between 27 5 (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hcav : IsSquare (cavalloDiscr 9 27) := ⟨9, by rw [cavalloDiscr_def]; norm_num⟩
  have h6 : (sexticTrinomial 9 27).HasPermGaloisGroup group6T1 :=
    (hasPermGaloisGroup_sexticTrinomial_6T1_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, ⟨3, by norm_num⟩, irreducible_cavalloCubic_9_27⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T1 hirr h4 h6⟩

/-- Realization `x^{12} + 3` over `ℚ`: the dodecic is irreducible, `x^4 + 3` has Galois group
`group4T3`, `x^6 + 3` has Galois group `group6T2`, and `x^{12} + 3` has Galois group
`group12T15`. -/
theorem realization_4T3_6T2_12T15 :
    Irreducible (dodecicTrinomial 0 3) ∧
      (quarticBiquad 0 3).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 0 3).HasPermGaloisGroup group6T2 ∧
      (dodecicTrinomial 0 3).HasPermGaloisGroup group12T15 := by
  have hirr := irreducible_dodecicTrinomial_0_3
  have h4 : (quarticBiquad 0 3).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_of_between 3 1 (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hcav : IsSquare (cavalloDiscr 0 3) := ⟨6, by rw [cavalloDiscr_def]; norm_num⟩
  have h6 : (sexticTrinomial 0 3).HasPermGaloisGroup group6T2 :=
    (hasPermGaloisGroup_sexticTrinomial_6T2_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, not_irreducible_cavalloCubic_0_3⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T2 hirr h4 h6⟩

/-- Realization `x^{12} + x^6 + 7` over `ℚ`: the dodecic is irreducible, `x^4 + x^2 + 7` has
Galois group `group4T3`, `x^6 + x^3 + 7` has Galois group `group6T5`, and `x^{12} + x^6 + 7` has
Galois group `group12T42`. -/
theorem realization_4T3_6T5_12T42 :
    Irreducible (dodecicTrinomial 1 7) ∧
      (quarticBiquad 1 7).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 1 7).HasPermGaloisGroup group6T5 ∧
      (dodecicTrinomial 1 7).HasPermGaloisGroup group12T42 := by
  have hirr := irreducible_dodecicTrinomial_1_7
  have h4 : (quarticBiquad 1 7).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_of_between 7 2 (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hcav : IsSquare (cavalloDiscr 1 7) := ⟨9, by rw [cavalloDiscr_def]; norm_num⟩
  have hncube : ¬ IsCube (7 : ℚ) := not_isCube_of_between 7 1 (by norm_num)
  have h6 : (sexticTrinomial 1 7).HasPermGaloisGroup group6T5 :=
    (hasPermGaloisGroup_sexticTrinomial_6T5_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hcav, hncube, irreducible_cavalloCubic_1_7⟩
  exact ⟨hirr, h4, h6, hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T5 hirr h4 h6⟩

/-- Realization `x^{12} + x^6 - 27` over `ℚ`: the dodecic is irreducible, `x^4 + x^2 - 27` has
Galois group `group4T3`, `x^6 + x^3 - 27` has Galois group `group6T3`, and `x^{12} + x^6 - 27`
has Galois group `group12T12`. -/
theorem realization_4T3_6T3_12T12 :
    Irreducible (dodecicTrinomial 1 (-27)) ∧
      (quarticBiquad 1 (-27)).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 1 (-27)).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 1 (-27)).HasPermGaloisGroup group12T12 := by
  have hirr := irreducible_dodecicTrinomial_1_neg27
  have h4 : (quarticBiquad 1 (-27)).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_rat_of_neg (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hncav : ¬ IsSquare (cavalloDiscr 1 (-27)) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have hcube : IsCube (-27 : ℚ) := ⟨-3, by norm_num⟩
  have h6 : (sexticTrinomial 1 (-27)).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr ⟨hncav, Or.inl hcube⟩
  have h12 : (dodecicTrinomial 1 (-27)).HasPermGaloisGroup group12T12 :=
    hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube hirr h4 h6 hcube ⟨9, by norm_num⟩
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} - 3` over `ℚ`: the dodecic is irreducible, `x^4 - 3` has Galois group
`group4T3`, `x^6 - 3` has Galois group `group6T3`, and `x^{12} - 3` has Galois group
`group12T13`. -/
theorem realization_4T3_6T3_12T13 :
    Irreducible (dodecicTrinomial 0 (-3)) ∧
      (quarticBiquad 0 (-3)).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 0 (-3)).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 0 (-3)).HasPermGaloisGroup group12T13 := by
  have hirr := irreducible_dodecicTrinomial_0_neg3
  have h4 : (quarticBiquad 0 (-3)).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_rat_of_neg (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hncav : ¬ IsSquare (cavalloDiscr 0 (-3)) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have hred := not_irreducible_cavalloCubic_0_neg3
  have h6 : (sexticTrinomial 0 (-3)).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr ⟨hncav, Or.inr hred⟩
  have h12 : (dodecicTrinomial 0 (-3)).HasPermGaloisGroup group12T13 :=
    hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible hirr h4 h6 hred ⟨3, by norm_num⟩
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + 2` over `ℚ`: the dodecic is irreducible, `x^4 + 2` has Galois group
`group4T3`, `x^6 + 2` has Galois group `group6T3`, and `x^{12} + 2` has Galois group
`group12T28`. -/
theorem realization_4T3_6T3_12T28 :
    Irreducible (dodecicTrinomial 0 2) ∧
      (quarticBiquad 0 2).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 0 2).HasPermGaloisGroup group6T3 ∧
      (dodecicTrinomial 0 2).HasPermGaloisGroup group12T28 := by
  have hirr := irreducible_dodecicTrinomial_0_2
  have h4 : (quarticBiquad 0 2).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_of_between 2 1 (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hncav : ¬ IsSquare (cavalloDiscr 0 2) :=
    not_isSquare_of_between 24 4 (by rw [cavalloDiscr_def]; norm_num)
  have h6 : (sexticTrinomial 0 2).HasPermGaloisGroup group6T3 :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, Or.inr not_irreducible_cavalloCubic_0_2⟩
  have h12 : (dodecicTrinomial 0 2).HasPermGaloisGroup group12T28 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T28_iff_of_4T3_6T3 hirr h4 h6).mpr
      ⟨not_isSquare_rat_of_neg (by norm_num), not_isSquare_of_between 48 6 (by norm_num)⟩
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + 4 x^6 - 2` over `ℚ`: the dodecic is irreducible, `x^4 + 4 x^2 - 2`
has Galois group `group4T3`, `x^6 + 4 x^3 - 2` has Galois group `group6T9`, and
`x^{12} + 4 x^6 - 2` has Galois group `group12T38`. -/
theorem realization_4T3_6T9_12T38 :
    Irreducible (dodecicTrinomial 4 (-2)) ∧
      (quarticBiquad 4 (-2)).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 4 (-2)).HasPermGaloisGroup group6T9 ∧
      (dodecicTrinomial 4 (-2)).HasPermGaloisGroup group12T38 := by
  have hirr := irreducible_dodecicTrinomial_4_neg2
  have h4 : (quarticBiquad 4 (-2)).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_rat_of_neg (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hncav : ¬ IsSquare (cavalloDiscr 4 (-2)) :=
    not_isSquare_rat_of_neg (by rw [cavalloDiscr_def]; norm_num)
  have hncube : ¬ IsCube (-2 : ℚ) := not_isCube_of_between (-2) (-2) (by norm_num)
  have h6 : (sexticTrinomial 4 (-2)).HasPermGaloisGroup group6T9 :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, hncube, irreducible_cavalloCubic_4_neg2⟩
  have h12 : (dodecicTrinomial 4 (-2)).HasPermGaloisGroup group12T38 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T38_iff_of_4T3_6T9 hirr h4 h6).mpr
      (Or.inr ⟨12, by norm_num⟩)
  exact ⟨hirr, h4, h6, h12⟩

/-- Realization `x^{12} + x^6 + 2` over `ℚ`: the dodecic is irreducible, `x^4 + x^2 + 2` has
Galois group `group4T3`, `x^6 + x^3 + 2` has Galois group `group6T9`, and `x^{12} + x^6 + 2` has
Galois group `group12T81`. -/
theorem realization_4T3_6T9_12T81 :
    Irreducible (dodecicTrinomial 1 2) ∧
      (quarticBiquad 1 2).HasPermGaloisGroup group4T3 ∧
      (sexticTrinomial 1 2).HasPermGaloisGroup group6T9 ∧
      (dodecicTrinomial 1 2).HasPermGaloisGroup group12T81 := by
  have hirr := irreducible_dodecicTrinomial_1_2
  have h4 : (quarticBiquad 1 2).HasPermGaloisGroup group4T3 :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff
      (irreducible_quarticBiquad_of_dodecic hirr)).mpr
      ⟨not_isSquare_of_between 2 1 (by norm_num), not_isSquare_rat_of_neg (by norm_num)⟩
  have hncav : ¬ IsSquare (cavalloDiscr 1 2) :=
    not_isSquare_of_between 21 4 (by rw [cavalloDiscr_def]; norm_num)
  have hncube : ¬ IsCube (2 : ℚ) := not_isCube_of_between 2 1 (by norm_num)
  have h6 : (sexticTrinomial 1 2).HasPermGaloisGroup group6T9 :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff
      (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
      ⟨hncav, hncube, irreducible_cavalloCubic_1_2⟩
  have h12 : (dodecicTrinomial 1 2).HasPermGaloisGroup group12T81 :=
    (hasPermGaloisGroup_dodecicTrinomial_12T81_iff_of_4T3_6T9 hirr h4 h6).mpr
      ⟨not_isSquare_rat_of_neg (by norm_num), not_isSquare_of_between 42 6 (by norm_num)⟩
  exact ⟨hirr, h4, h6, h12⟩

/-! ### 3. Exhaustive realizability over triples and canonical degree-12 groups -/

/-- The seventeen realizable `(G_4, G_6, G_{12})` Galois-group triples for irreducible rational
trinomials `x^{12} + a x^6 + b`. -/
@[expose]
def realizableGaloisTriples :
    List (Subgroup (Perm (Fin 4)) × Subgroup (Perm (Fin 6)) × Subgroup (Perm (Fin 12))) :=
  [(group4T1, group6T3, group12T11),
   (group4T1, group6T9, group12T39),
   (group4T2, group6T1, group12T2),
   (group4T2, group6T2, group12T3),
   (group4T2, group6T5, group12T18),
   (group4T2, group6T3, group12T3),
   (group4T2, group6T3, group12T10),
   (group4T2, group6T9, group12T16),
   (group4T2, group6T9, group12T37),
   (group4T3, group6T1, group12T14),
   (group4T3, group6T2, group12T15),
   (group4T3, group6T5, group12T42),
   (group4T3, group6T3, group12T12),
   (group4T3, group6T3, group12T13),
   (group4T3, group6T3, group12T28),
   (group4T3, group6T9, group12T38),
   (group4T3, group6T9, group12T81)]

/-- Unfolding formula for `realizableGaloisTriples`. -/
theorem realizableGaloisTriples_def :
    realizableGaloisTriples =
      [(group4T1, group6T3, group12T11),
       (group4T1, group6T9, group12T39),
       (group4T2, group6T1, group12T2),
       (group4T2, group6T2, group12T3),
       (group4T2, group6T5, group12T18),
       (group4T2, group6T3, group12T3),
       (group4T2, group6T3, group12T10),
       (group4T2, group6T9, group12T16),
       (group4T2, group6T9, group12T37),
       (group4T3, group6T1, group12T14),
       (group4T3, group6T2, group12T15),
       (group4T3, group6T5, group12T42),
       (group4T3, group6T3, group12T12),
       (group4T3, group6T3, group12T13),
       (group4T3, group6T3, group12T28),
       (group4T3, group6T9, group12T38),
       (group4T3, group6T9, group12T81)] := rfl

/-- Every triple `(G_4, G_6, G_{12})` in `realizableGaloisTriples` is realized by an irreducible
rational trinomial `x^{12} + a x^6 + b`. -/
theorem exists_irreducible_dodecicTrinomial_for_each_pair_and_group :
    ∀ t ∈ realizableGaloisTriples, ∃ a b : ℚ,
      Irreducible (dodecicTrinomial a b) ∧
        (quarticBiquad a b).HasPermGaloisGroup t.1 ∧
        (sexticTrinomial a b).HasPermGaloisGroup t.2.1 ∧
        (dodecicTrinomial a b).HasPermGaloisGroup t.2.2 := by
  intro t ht
  rw [realizableGaloisTriples_def] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, 8, realization_4T1_6T3_12T11⟩
  · exact ⟨4, 2, realization_4T1_6T9_12T39⟩
  · exact ⟨-1, 1, realization_4T2_6T1_12T2⟩
  · exact ⟨572, 470596, realization_4T2_6T2_12T3⟩
  · exact ⟨2, 4, realization_4T2_6T5_12T18⟩
  · exact ⟨5, 1, realization_4T2_6T3_12T3⟩
  · exact ⟨3, 1, realization_4T2_6T3_12T10⟩
  · exact ⟨-1, 4, realization_4T2_6T9_12T16⟩
  · exact ⟨1, 4, realization_4T2_6T9_12T37⟩
  · exact ⟨9, 27, realization_4T3_6T1_12T14⟩
  · exact ⟨0, 3, realization_4T3_6T2_12T15⟩
  · exact ⟨1, 7, realization_4T3_6T5_12T42⟩
  · exact ⟨1, -27, realization_4T3_6T3_12T12⟩
  · exact ⟨0, -3, realization_4T3_6T3_12T13⟩
  · exact ⟨0, 2, realization_4T3_6T3_12T28⟩
  · exact ⟨4, -2, realization_4T3_6T9_12T38⟩
  · exact ⟨1, 2, realization_4T3_6T9_12T81⟩

/-- Every canonical degree-`12` group in `canonicalDegree12Groups` occurs as the Galois group of
an irreducible rational trinomial `x^{12} + a x^6 + b`. -/
theorem forall_mem_canonicalDegree12Groups_exists_irreducible_dodecicTrinomial :
    ∀ G ∈ canonicalDegree12Groups, ∃ a b : ℚ,
      Irreducible (dodecicTrinomial a b) ∧ (dodecicTrinomial a b).HasPermGaloisGroup G := by
  intro G hG
  change G ∈ [group12T2, group12T3, group12T10, group12T11, group12T12, group12T13,
    group12T14, group12T15, group12T16, group12T18, group12T28, group12T37,
    group12T38, group12T39, group12T42, group12T81] at hG
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨-1, 1, realization_4T2_6T1_12T2.1, realization_4T2_6T1_12T2.2.2.2⟩
  · exact ⟨572, 470596, realization_4T2_6T2_12T3.1, realization_4T2_6T2_12T3.2.2.2⟩
  · exact ⟨3, 1, realization_4T2_6T3_12T10.1, realization_4T2_6T3_12T10.2.2.2⟩
  · exact ⟨8, 8, realization_4T1_6T3_12T11.1, realization_4T1_6T3_12T11.2.2.2⟩
  · exact ⟨1, -27, realization_4T3_6T3_12T12.1, realization_4T3_6T3_12T12.2.2.2⟩
  · exact ⟨0, -3, realization_4T3_6T3_12T13.1, realization_4T3_6T3_12T13.2.2.2⟩
  · exact ⟨9, 27, realization_4T3_6T1_12T14.1, realization_4T3_6T1_12T14.2.2.2⟩
  · exact ⟨0, 3, realization_4T3_6T2_12T15.1, realization_4T3_6T2_12T15.2.2.2⟩
  · exact ⟨-1, 4, realization_4T2_6T9_12T16.1, realization_4T2_6T9_12T16.2.2.2⟩
  · exact ⟨2, 4, realization_4T2_6T5_12T18.1, realization_4T2_6T5_12T18.2.2.2⟩
  · exact ⟨0, 2, realization_4T3_6T3_12T28.1, realization_4T3_6T3_12T28.2.2.2⟩
  · exact ⟨1, 4, realization_4T2_6T9_12T37.1, realization_4T2_6T9_12T37.2.2.2⟩
  · exact ⟨4, -2, realization_4T3_6T9_12T38.1, realization_4T3_6T9_12T38.2.2.2⟩
  · exact ⟨4, 2, realization_4T1_6T9_12T39.1, realization_4T1_6T9_12T39.2.2.2⟩
  · exact ⟨1, 7, realization_4T3_6T5_12T42.1, realization_4T3_6T5_12T42.2.2.2⟩
  · exact ⟨1, 2, realization_4T3_6T9_12T81.1, realization_4T3_6T9_12T81.2.2.2⟩

end Papers.arxiv_2410_00870

end
