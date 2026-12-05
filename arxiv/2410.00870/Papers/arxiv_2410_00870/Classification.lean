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

/-!
# Complete Galois Group Classification for `x^{12} + a x^6 + b`

This module defines the explicit rational-coefficient decision tree `dodecicGaloisGroup a b`
classifying the Galois group of any irreducible rational trinomial `f(x) = x^{12} + a x^6 + b`
over `\mathbb{Q}`, proves that `dodecicGaloisGroup a b` belongs to `canonicalDegree12Groups` and
is realized by `f`, establishes canonical uniqueness, and proves all sixteen explicit
iff-characterizations for `12T2` through `12T81`.

## Main declarations

- `dodecicGaloisGroup`, `dodecicGaloisGroup_def`: nested elementary decision tree returning one of
  the sixteen canonical degree-`12` subgroups in `Equiv.Perm (Fin 12)`.
- `dodecicGaloisGroup_mem_canonical`: membership of `dodecicGaloisGroup a b` in
  `canonicalDegree12Groups`.
- `hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup`: realization of
  `dodecicGaloisGroup a b` as a permutation Galois group of `dodecicTrinomial a b`.
- `hasPermGaloisGroup_dodecicTrinomial_eq_iff`,
  `exists_unique_mem_canonicalDegree12Groups_hasPermGaloisGroup`: unique realization in
  `canonicalDegree12Groups`.
- `hasPermGaloisGroup_dodecicTrinomial_12T2_iff` through
  `hasPermGaloisGroup_dodecicTrinomial_12T81_iff`: explicit coefficient characterizations of all
  sixteen possible Galois groups.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v2`),
Subsection `\label{G12d}`, lines 466–526.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm

/-! ### 1. Decision tree for the Galois group of `x^{12} + a x^6 + b` -/

/-- Elementary decision-tree classification returning the canonical degree-`12` permutation Galois
group of an irreducible rational trinomial `f(x) = x^{12} + a x^6 + b` over `\mathbb{Q}` from
rational squareness, rational cubeness, and reducibility of `cavalloCubic a b`. -/
noncomputable def dodecicGaloisGroup (a b : ℚ) : Subgroup (Perm (Fin 12)) := by
  classical
  exact
    if IsSquare (b * (a ^ 2 - 4 * b)) then
      if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T11 else group12T39
    else if IsSquare b then
      if IsSquare (3 * (4 * b - a ^ 2)) then
        if ¬ Irreducible (cavalloCubic a b) then group12T3
        else if IsCube b then group12T2 else group12T18
      else if ∃ sb : ℚ, sb ^ 2 = b ∧
          (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) then
        if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T3 else group12T16
      else
        if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T10 else group12T37
    else
      if IsSquare (3 * (4 * b - a ^ 2)) then
        if ¬ Irreducible (cavalloCubic a b) then group12T15
        else if IsCube b then group12T14 else group12T42
      else if IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)) then
        if IsCube b then
          if IsSquare (-3 * b) then group12T12 else group12T13
        else if ¬ Irreducible (cavalloCubic a b) then
          if IsSquare (3 * b * (4 * b - a ^ 2)) then group12T12 else group12T13
        else group12T38
      else
        if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T28 else group12T81

private lemma ite_pos' {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_neg' {α : Sort*} {P : Prop} [Decidable P] {a b : α} (hn : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- Unfolding characterization of `dodecicGaloisGroup` in the classical `ite` form matching the
nested decision tree. -/
theorem dodecicGaloisGroup_def (a b : ℚ)
    [Decidable (IsSquare (b * (a ^ 2 - 4 * b)))]
    [Decidable (IsCube b ∨ ¬ Irreducible (cavalloCubic a b))]
    [Decidable (IsSquare b)]
    [Decidable (IsSquare (3 * (4 * b - a ^ 2)))]
    [Decidable (¬ Irreducible (cavalloCubic a b))]
    [Decidable (IsCube b)]
    [Decidable (∃ sb : ℚ, sb ^ 2 = b ∧
      (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))))]
    [Decidable (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)))]
    [Decidable (IsSquare (-3 * b))]
    [Decidable (IsSquare (3 * b * (4 * b - a ^ 2)))] :
    dodecicGaloisGroup a b =
      if IsSquare (b * (a ^ 2 - 4 * b)) then
        if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T11 else group12T39
      else if IsSquare b then
        if IsSquare (3 * (4 * b - a ^ 2)) then
          if ¬ Irreducible (cavalloCubic a b) then group12T3
          else if IsCube b then group12T2 else group12T18
        else if ∃ sb : ℚ, sb ^ 2 = b ∧
            (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) then
          if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T3 else group12T16
        else
          if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T10 else group12T37
      else
        if IsSquare (3 * (4 * b - a ^ 2)) then
          if ¬ Irreducible (cavalloCubic a b) then group12T15
          else if IsCube b then group12T14 else group12T42
        else if IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)) then
          if IsCube b then
            if IsSquare (-3 * b) then group12T12 else group12T13
          else if ¬ Irreducible (cavalloCubic a b) then
            if IsSquare (3 * b * (4 * b - a ^ 2)) then group12T12 else group12T13
          else group12T38
        else
          if IsCube b ∨ ¬ Irreducible (cavalloCubic a b) then group12T28 else group12T81 := by
  dsimp [dodecicGaloisGroup]
  split_ifs <;> rfl

/-- Branch-1 evaluation of `dodecicGaloisGroup` when `b (a² - 4 b)` is a rational square. -/
theorem dodecicGaloisGroup_of_isSquare_b_mul {a b : ℚ}
    (hbd : IsSquare (b * (a ^ 2 - 4 * b))) :
    (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T11) ∧
      (¬ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) →
        dodecicGaloisGroup a b = group12T39) := by
  classical
  rw [dodecicGaloisGroup_def, ite_pos' hbd]
  exact ⟨fun h ↦ ite_pos' h, fun hn ↦ ite_neg' hn⟩

/-- Branch-2a evaluation of `dodecicGaloisGroup` when `b` and `3 (4 b - a²)` are rational squares
and `b (a² - 4 b)` is not. -/
theorem dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hb : IsSquare b)
    (hcav : IsSquare (3 * (4 * b - a ^ 2))) :
    (¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T3) ∧
      (Irreducible (cavalloCubic a b) ∧ IsCube b → dodecicGaloisGroup a b = group12T2) ∧
      (Irreducible (cavalloCubic a b) ∧ ¬ IsCube b → dodecicGaloisGroup a b = group12T18) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_pos' hb, ite_pos' hcav]
  refine ⟨fun h ↦ ite_pos' h, ?_, ?_⟩
  · rintro ⟨hirr, hcub⟩
    rw [ite_neg' (not_not.mpr hirr)]
    exact ite_pos' hcub
  · rintro ⟨hirr, hncub⟩
    rw [ite_neg' (not_not.mpr hirr)]
    exact ite_neg' hncub

/-- Branch-2b evaluation of `dodecicGaloisGroup` when `b` is a rational square, `3 (4 b - a²)` is
not, and `3 (a ± 2 s_b)` is a rational square for some square root `s_b` of `b`. -/
theorem dodecicGaloisGroup_of_isSquare_b_of_exists_sb {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hb : IsSquare b)
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)))
    (hsb : ∃ sb : ℚ, sb ^ 2 = b ∧
      (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T3) ∧
      (¬ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) →
        dodecicGaloisGroup a b = group12T16) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_pos' hb, ite_neg' hncav, ite_pos' hsb]
  exact ⟨fun h ↦ ite_pos' h, fun hn ↦ ite_neg' hn⟩

/-- Branch-2c evaluation of `dodecicGaloisGroup` when `b` is a rational square and neither
`3 (4 b - a²)` nor `3 (a ± 2 s_b)` is a rational square. -/
theorem dodecicGaloisGroup_of_isSquare_b_of_not_exists_sb {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hb : IsSquare b)
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)))
    (hnsb : ¬ ∃ sb : ℚ, sb ^ 2 = b ∧
      (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T10) ∧
      (¬ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) →
        dodecicGaloisGroup a b = group12T37) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_pos' hb, ite_neg' hncav, ite_neg' hnsb]
  exact ⟨fun h ↦ ite_pos' h, fun hn ↦ ite_neg' hn⟩

/-- Branch-3a evaluation of `dodecicGaloisGroup` when neither `b (a² - 4 b)` nor `b` is a rational
square and `3 (4 b - a²)` is a rational square. -/
theorem dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hnb : ¬ IsSquare b)
    (hcav : IsSquare (3 * (4 * b - a ^ 2))) :
    (¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T15) ∧
      (Irreducible (cavalloCubic a b) ∧ IsCube b → dodecicGaloisGroup a b = group12T14) ∧
      (Irreducible (cavalloCubic a b) ∧ ¬ IsCube b → dodecicGaloisGroup a b = group12T42) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_neg' hnb, ite_pos' hcav]
  refine ⟨fun h ↦ ite_pos' h, ?_, ?_⟩
  · rintro ⟨hirr, hcub⟩
    rw [ite_neg' (not_not.mpr hirr)]
    exact ite_pos' hcub
  · rintro ⟨hirr, hncub⟩
    rw [ite_neg' (not_not.mpr hirr)]
    exact ite_neg' hncub

/-- Branch-3b evaluation of `dodecicGaloisGroup` when `b (a² - 4 b)`, `b`, and `3 (4 b - a²)` are
non-squares and `-3 b` or `3 b (4 b - a²)` is a rational square. -/
theorem dodecicGaloisGroup_of_not_isSquare_of_sq_disj {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hnb : ¬ IsSquare b)
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)))
    (hp3 : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) :
    (IsCube b ∧ IsSquare (-3 * b) → dodecicGaloisGroup a b = group12T12) ∧
      (IsCube b ∧ ¬ IsSquare (-3 * b) → dodecicGaloisGroup a b = group12T13) ∧
      (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ IsSquare (3 * b * (4 * b - a ^ 2)) →
        dodecicGaloisGroup a b = group12T12) ∧
      (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) →
        dodecicGaloisGroup a b = group12T13) ∧
      (¬ IsCube b ∧ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T38) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_neg' hnb, ite_neg' hncav, ite_pos' hp3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hcub, hm3b⟩
    rw [ite_pos' hcub]
    exact ite_pos' hm3b
  · rintro ⟨hcub, hnm3b⟩
    rw [ite_pos' hcub]
    exact ite_neg' hnm3b
  · rintro ⟨hncub, hred, h3bd⟩
    rw [ite_neg' hncub, ite_pos' hred]
    exact ite_pos' h3bd
  · rintro ⟨hncub, hred, hn3bd⟩
    rw [ite_neg' hncub, ite_pos' hred]
    exact ite_neg' hn3bd
  · rintro ⟨hncub, hirr⟩
    rw [ite_neg' hncub]
    exact ite_neg' (not_not.mpr hirr)

/-- Branch-3c evaluation of `dodecicGaloisGroup` when none of `b (a² - 4 b)`, `b`, `3 (4 b - a²)`,
`-3 b`, or `3 b (4 b - a²)` is a rational square. -/
theorem dodecicGaloisGroup_of_not_isSquare_of_not_sq_disj {a b : ℚ}
    (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) (hnb : ¬ IsSquare b)
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)))
    (hnp3 : ¬ (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)))) :
    (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → dodecicGaloisGroup a b = group12T28) ∧
      (¬ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) →
        dodecicGaloisGroup a b = group12T81) := by
  classical
  rw [dodecicGaloisGroup_def, ite_neg' hnbd, ite_neg' hnb, ite_neg' hncav, ite_neg' hnp3]
  exact ⟨fun h ↦ ite_pos' h, fun hn ↦ ite_neg' hn⟩

/-! ### 2. Canonical membership, realization, and uniqueness -/

private lemma canonicalDegree12Groups_length : canonicalDegree12Groups.length = 16 := rfl

private noncomputable def canonicalGroupAt (i : Fin 16) : Subgroup (Perm (Fin 12)) :=
  match i.1 with
  | 0 => group12T2
  | 1 => group12T3
  | 2 => group12T10
  | 3 => group12T11
  | 4 => group12T12
  | 5 => group12T13
  | 6 => group12T14
  | 7 => group12T15
  | 8 => group12T16
  | 9 => group12T18
  | 10 => group12T28
  | 11 => group12T37
  | 12 => group12T38
  | 13 => group12T39
  | 14 => group12T42
  | _ => group12T81

private lemma canonicalGroupAt_eq_getElem (i : Fin 16) :
    canonicalGroupAt i =
      canonicalDegree12Groups[i.1]'(by rw [canonicalDegree12Groups_length]; exact i.isLt) := by
  fin_cases i <;> rfl

private lemma canonicalGroupAt_mem (i : Fin 16) :
    canonicalGroupAt i ∈ canonicalDegree12Groups := by
  rw [canonicalGroupAt_eq_getElem]
  exact List.getElem_mem _

private lemma canonicalGroupAt_ne {i j : Fin 16} (hij : i ≠ j) :
    canonicalGroupAt i ≠ canonicalGroupAt j := by
  rw [canonicalGroupAt_eq_getElem i, canonicalGroupAt_eq_getElem j]
  have hp := List.pairwise_iff_getElem.mp pairwise_not_conj_canonicalDegree12Groups
  have hi_lt : i.1 < canonicalDegree12Groups.length := by
    rw [canonicalDegree12Groups_length]; exact i.isLt
  have hj_lt : j.1 < canonicalDegree12Groups.length := by
    rw [canonicalDegree12Groups_length]; exact j.isLt
  intro heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hp i.1 j.1 hi_lt hj_lt hlt ⟨1, by ext x; simp [heq]⟩
  · exact hp j.1 i.1 hj_lt hi_lt hlt ⟨1, by ext x; simp [heq]⟩

/-- Every output of `dodecicGaloisGroup a b` belongs to `canonicalDegree12Groups`. -/
theorem dodecicGaloisGroup_mem_canonical (a b : ℚ) :
    dodecicGaloisGroup a b ∈ canonicalDegree12Groups := by
  classical
  dsimp [dodecicGaloisGroup]
  split_ifs
  all_goals first
    | exact canonicalGroupAt_mem 0 | exact canonicalGroupAt_mem 1
    | exact canonicalGroupAt_mem 2 | exact canonicalGroupAt_mem 3
    | exact canonicalGroupAt_mem 4 | exact canonicalGroupAt_mem 5
    | exact canonicalGroupAt_mem 6 | exact canonicalGroupAt_mem 7
    | exact canonicalGroupAt_mem 8 | exact canonicalGroupAt_mem 9
    | exact canonicalGroupAt_mem 10 | exact canonicalGroupAt_mem 11
    | exact canonicalGroupAt_mem 12 | exact canonicalGroupAt_mem 13
    | exact canonicalGroupAt_mem 14 | exact canonicalGroupAt_mem 15

private lemma hasPermGaloisGroup_4T1_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hbd : IsSquare (b * (a ^ 2 - 4 * b))) :
    (quarticBiquad a b).HasPermGaloisGroup group4T1 :=
  (hasPermGaloisGroup_quarticBiquad_4T1_iff (irreducible_quarticBiquad_of_dodecic hirr)).mpr hbd

private lemma hasPermGaloisGroup_4T2_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hb : IsSquare b) : (quarticBiquad a b).HasPermGaloisGroup group4T2 :=
  (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mpr hb

private lemma hasPermGaloisGroup_4T3_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hnb : ¬ IsSquare b) (hnbd : ¬ IsSquare (b * (a ^ 2 - 4 * b))) :
    (quarticBiquad a b).HasPermGaloisGroup group4T3 :=
  (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mpr
    ⟨hnb, hnbd⟩

private lemma hasPermGaloisGroup_6T1_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hcav : IsSquare (3 * (4 * b - a ^ 2))) (hcub : IsCube b)
    (hirr_c : Irreducible (cavalloCubic a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T1 :=
  (hasPermGaloisGroup_sexticTrinomial_6T1_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
    ⟨by rwa [cavalloDiscr_def], hcub, hirr_c⟩

private lemma hasPermGaloisGroup_6T2_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hcav : IsSquare (3 * (4 * b - a ^ 2))) (hred : ¬ Irreducible (cavalloCubic a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T2 :=
  (hasPermGaloisGroup_sexticTrinomial_6T2_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
    ⟨by rwa [cavalloDiscr_def], hred⟩

private lemma hasPermGaloisGroup_6T5_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hcav : IsSquare (3 * (4 * b - a ^ 2))) (hncub : ¬ IsCube b)
    (hirr_c : Irreducible (cavalloCubic a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T5 :=
  (hasPermGaloisGroup_sexticTrinomial_6T5_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
    ⟨by rwa [cavalloDiscr_def], hncub, hirr_c⟩

private lemma hasPermGaloisGroup_6T3_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)))
    (hor : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T3 :=
  (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
    ⟨by rwa [cavalloDiscr_def], hor⟩

private lemma hasPermGaloisGroup_6T9_of {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (hncav : ¬ IsSquare (3 * (4 * b - a ^ 2))) (hncub : ¬ IsCube b)
    (hirr_c : Irreducible (cavalloCubic a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T9 :=
  (hasPermGaloisGroup_sexticTrinomial_6T9_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mpr
    ⟨by rwa [cavalloDiscr_def], hncub, hirr_c⟩

/-- Complete classification theorem: for any irreducible rational polynomial
`f(x) = x^{12} + a x^6 + b \in \mathbb{Q}[x]`, `dodecicGaloisGroup a b` is a permutation Galois
group of `f` over `\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup (dodecicGaloisGroup a b) := by
  by_cases hbd : IsSquare (b * (a ^ 2 - 4 * b))
  · have h4 := hasPermGaloisGroup_4T1_of hirr hbd
    have hncav : ¬ IsSquare (3 * (4 * b - a ^ 2)) :=
      fun h ↦ not_isSquare_b_mul_and_three_mul hirr ⟨hbd, h⟩
    have hbr := dodecicGaloisGroup_of_isSquare_b_mul hbd
    by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
    · rw [hbr.1 h63]
      exact hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T3 hirr h4
        (hasPermGaloisGroup_6T3_of hirr hncav h63)
    · rw [hbr.2 h63]
      push Not at h63
      exact hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T9 hirr h4
        (hasPermGaloisGroup_6T9_of hirr hncav h63.1 h63.2)
  · by_cases hb : IsSquare b
    · have h4 := hasPermGaloisGroup_4T2_of hirr hb
      by_cases hcav : IsSquare (3 * (4 * b - a ^ 2))
      · have hbr := dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr hbd hb hcav
        by_cases hred : ¬ Irreducible (cavalloCubic a b)
        · rw [hbr.1 hred]
          exact hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T2 hirr h4
            (hasPermGaloisGroup_6T2_of hirr hcav hred)
        · push Not at hred
          by_cases hcub : IsCube b
          · rw [hbr.2.1 ⟨hred, hcub⟩]
            exact hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T1 hirr h4
              (hasPermGaloisGroup_6T1_of hirr hcav hcub hred)
          · rw [hbr.2.2 ⟨hred, hcub⟩]
            exact hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T5 hirr h4
              (hasPermGaloisGroup_6T5_of hirr hcav hcub hred)
      · by_cases hsb : ∃ sb : ℚ, sb ^ 2 = b ∧
            (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
        · have hbr := dodecicGaloisGroup_of_isSquare_b_of_exists_sb hbd hb hcav hsb
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · rw [hbr.1 h63]
            exact (hasPermGaloisGroup_dodecicTrinomial_12T3_iff_of_4T2_6T3 hirr h4
              (hasPermGaloisGroup_6T3_of hirr hcav h63)).mpr hsb
          · rw [hbr.2 h63]
            push Not at h63
            exact (hasPermGaloisGroup_dodecicTrinomial_12T16_iff_of_4T2_6T9 hirr h4
              (hasPermGaloisGroup_6T9_of hirr hcav h63.1 h63.2)).mpr hsb
        · have hbr := dodecicGaloisGroup_of_isSquare_b_of_not_exists_sb hbd hb hcav hsb
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · rw [hbr.1 h63]
            exact (hasPermGaloisGroup_dodecicTrinomial_12T10_iff_of_4T2_6T3 hirr h4
              (hasPermGaloisGroup_6T3_of hirr hcav h63)).mpr hsb
          · rw [hbr.2 h63]
            push Not at h63
            exact (hasPermGaloisGroup_dodecicTrinomial_12T37_iff_of_4T2_6T9 hirr h4
              (hasPermGaloisGroup_6T9_of hirr hcav h63.1 h63.2)).mpr hsb
    · have h4 := hasPermGaloisGroup_4T3_of hirr hb hbd
      by_cases hcav : IsSquare (3 * (4 * b - a ^ 2))
      · have hbr := dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr hbd hb hcav
        by_cases hred : ¬ Irreducible (cavalloCubic a b)
        · rw [hbr.1 hred]
          exact hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T2 hirr h4
            (hasPermGaloisGroup_6T2_of hirr hcav hred)
        · push Not at hred
          by_cases hcub : IsCube b
          · rw [hbr.2.1 ⟨hred, hcub⟩]
            exact hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T1 hirr h4
              (hasPermGaloisGroup_6T1_of hirr hcav hcub hred)
          · rw [hbr.2.2 ⟨hred, hcub⟩]
            exact hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T5 hirr h4
              (hasPermGaloisGroup_6T5_of hirr hcav hcub hred)
      · by_cases hp3 : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
        · have hbr := dodecicGaloisGroup_of_not_isSquare_of_sq_disj hbd hb hcav hp3
          by_cases hcub : IsCube b
          · have h6 := hasPermGaloisGroup_6T3_of hirr hcav (Or.inl hcub)
            by_cases hm3b : IsSquare (-3 * b)
            · rw [hbr.1 ⟨hcub, hm3b⟩]
              exact hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube
                hirr h4 h6 hcub hm3b
            · rw [hbr.2.1 ⟨hcub, hm3b⟩]
              exact hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube
                hirr h4 h6 hcub (hp3.resolve_left hm3b)
          · by_cases hred : ¬ Irreducible (cavalloCubic a b)
            · have h6 := hasPermGaloisGroup_6T3_of hirr hcav (Or.inr hred)
              by_cases h3bd : IsSquare (3 * b * (4 * b - a ^ 2))
              · rw [hbr.2.2.1 ⟨hcub, hred, h3bd⟩]
                exact hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible
                  hirr h4 h6 hred h3bd
              · rw [hbr.2.2.2.1 ⟨hcub, hred, h3bd⟩]
                exact hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible
                  hirr h4 h6 hred (hp3.resolve_right h3bd)
            · push Not at hred
              rw [hbr.2.2.2.2 ⟨hcub, hred⟩]
              exact (hasPermGaloisGroup_dodecicTrinomial_12T38_iff_of_4T3_6T9 hirr h4
                (hasPermGaloisGroup_6T9_of hirr hcav hcub hred)).mpr hp3
        · have hbr := dodecicGaloisGroup_of_not_isSquare_of_not_sq_disj hbd hb hcav hp3
          have hnp3 := not_or.mp hp3
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · rw [hbr.1 h63]
            exact (hasPermGaloisGroup_dodecicTrinomial_12T28_iff_of_4T3_6T3 hirr h4
              (hasPermGaloisGroup_6T3_of hirr hcav h63)).mpr hnp3
          · rw [hbr.2 h63]
            push Not at h63
            exact (hasPermGaloisGroup_dodecicTrinomial_12T81_iff_of_4T3_6T9 hirr h4
              (hasPermGaloisGroup_6T9_of hirr hcav h63.1 h63.2)).mpr hnp3

/-- For an irreducible rational trinomial `f(x) = x^{12} + a x^6 + b`, a subgroup
`G ∈ canonicalDegree12Groups` is a permutation Galois group of `f` if and only if
`G = dodecicGaloisGroup a b`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_eq_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) {G : Subgroup (Perm (Fin 12))}
    (hG : G ∈ canonicalDegree12Groups) :
    (dodecicTrinomial a b).HasPermGaloisGroup G ↔ G = dodecicGaloisGroup a b := by
  constructor
  · intro hfG
    exact eq_of_hasPermGaloisGroup_of_mem_canonicalDegree12Groups hG
      (dodecicGaloisGroup_mem_canonical a b) hfG
      (hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup hirr)
  · rintro rfl
    exact hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup hirr

/-- For every irreducible rational trinomial `f(x) = x^{12} + a x^6 + b`, there exists a unique
canonical degree-`12` group `G ∈ canonicalDegree12Groups` realized as a permutation Galois group of
`f` over `\mathbb{Q}`. -/
theorem exists_unique_mem_canonicalDegree12Groups_hasPermGaloisGroup {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    ∃! G : Subgroup (Perm (Fin 12)),
      G ∈ canonicalDegree12Groups ∧ (dodecicTrinomial a b).HasPermGaloisGroup G :=
  ⟨dodecicGaloisGroup a b,
    ⟨dodecicGaloisGroup_mem_canonical a b,
      hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup hirr⟩,
    fun _ ⟨hG, hfG⟩ ↦ (hasPermGaloisGroup_dodecicTrinomial_eq_iff hirr hG).mp hfG⟩

/-! ### 3. Explicit coefficient characterizations for all sixteen Galois groups -/

/-- Mutually exclusive rational leaf conditions corresponding to the sixteen output branches of
`dodecicGaloisGroup a b`. -/
private def branchIdx (a b : ℚ) (i : Fin 16) : Prop :=
  match i.1 with
  | 0 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
      Irreducible (cavalloCubic a b) ∧ IsCube b
  | 1 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧
      ((IsSquare (3 * (4 * b - a ^ 2)) ∧ ¬ Irreducible (cavalloCubic a b)) ∨
        (¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
          (∃ sb : ℚ, sb ^ 2 = b ∧
            (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
          (IsCube b ∨ ¬ Irreducible (cavalloCubic a b))))
  | 2 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      (¬ ∃ sb : ℚ, sb ^ 2 = b ∧
        (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
      (IsCube b ∨ ¬ Irreducible (cavalloCubic a b))
  | 3 => IsSquare (b * (a ^ 2 - 4 * b)) ∧ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b))
  | 4 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      ((IsCube b ∧ IsSquare (-3 * b)) ∨
        (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ IsSquare (3 * b * (4 * b - a ^ 2))))
  | 5 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      ((IsCube b ∧ IsSquare (3 * b * (4 * b - a ^ 2))) ∨
        (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ IsSquare (-3 * b)))
  | 6 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
      Irreducible (cavalloCubic a b) ∧ IsCube b
  | 7 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
      ¬ Irreducible (cavalloCubic a b)
  | 8 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      (∃ sb : ℚ, sb ^ 2 = b ∧
        (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
      ¬ IsCube b ∧ Irreducible (cavalloCubic a b)
  | 9 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
      Irreducible (cavalloCubic a b) ∧ ¬ IsCube b
  | 10 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) ∧
      (IsCube b ∨ ¬ Irreducible (cavalloCubic a b))
  | 11 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      (¬ ∃ sb : ℚ, sb ^ 2 = b ∧
        (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
      ¬ IsCube b ∧ Irreducible (cavalloCubic a b)
  | 12 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) ∧
      ¬ IsCube b ∧ Irreducible (cavalloCubic a b)
  | 13 => IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsCube b ∧ Irreducible (cavalloCubic a b)
  | 14 => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
      Irreducible (cavalloCubic a b) ∧ ¬ IsCube b
  | _ => ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
      ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) ∧
      ¬ IsCube b ∧ Irreducible (cavalloCubic a b)

private lemma branchIdx_holds (a b : ℚ) :
    ∃ j : Fin 16, branchIdx a b j ∧ dodecicGaloisGroup a b = canonicalGroupAt j := by
  by_cases hbd : IsSquare (b * (a ^ 2 - 4 * b))
  · have hbr := dodecicGaloisGroup_of_isSquare_b_mul hbd
    by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
    · exact ⟨3, ⟨hbd, h63⟩, hbr.1 h63⟩
    · have h63' := not_or.mp h63
      exact ⟨13, ⟨hbd, h63'.1, not_not.mp h63'.2⟩, hbr.2 h63⟩
  · by_cases hb : IsSquare b
    · by_cases hcav : IsSquare (3 * (4 * b - a ^ 2))
      · have hbr := dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr hbd hb hcav
        by_cases hred : ¬ Irreducible (cavalloCubic a b)
        · exact ⟨1, ⟨hbd, hb, Or.inl ⟨hcav, hred⟩⟩, hbr.1 hred⟩
        · push Not at hred
          by_cases hcub : IsCube b
          · exact ⟨0, ⟨hbd, hb, hcav, hred, hcub⟩, hbr.2.1 ⟨hred, hcub⟩⟩
          · exact ⟨9, ⟨hbd, hb, hcav, hred, hcub⟩, hbr.2.2 ⟨hred, hcub⟩⟩
      · by_cases hsb : ∃ sb : ℚ, sb ^ 2 = b ∧
            (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
        · have hbr := dodecicGaloisGroup_of_isSquare_b_of_exists_sb hbd hb hcav hsb
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · exact ⟨1, ⟨hbd, hb, Or.inr ⟨hcav, hsb, h63⟩⟩, hbr.1 h63⟩
          · have h63' := not_or.mp h63
            exact ⟨8, ⟨hbd, hb, hcav, hsb, h63'.1, not_not.mp h63'.2⟩, hbr.2 h63⟩
        · have hbr := dodecicGaloisGroup_of_isSquare_b_of_not_exists_sb hbd hb hcav hsb
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · exact ⟨2, ⟨hbd, hb, hcav, hsb, h63⟩, hbr.1 h63⟩
          · have h63' := not_or.mp h63
            exact ⟨11, ⟨hbd, hb, hcav, hsb, h63'.1, not_not.mp h63'.2⟩, hbr.2 h63⟩
    · by_cases hcav : IsSquare (3 * (4 * b - a ^ 2))
      · have hbr := dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr hbd hb hcav
        by_cases hred : ¬ Irreducible (cavalloCubic a b)
        · exact ⟨7, ⟨hbd, hb, hcav, hred⟩, hbr.1 hred⟩
        · push Not at hred
          by_cases hcub : IsCube b
          · exact ⟨6, ⟨hbd, hb, hcav, hred, hcub⟩, hbr.2.1 ⟨hred, hcub⟩⟩
          · exact ⟨14, ⟨hbd, hb, hcav, hred, hcub⟩, hbr.2.2 ⟨hred, hcub⟩⟩
      · by_cases hp3 : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
        · have hbr := dodecicGaloisGroup_of_not_isSquare_of_sq_disj hbd hb hcav hp3
          by_cases hcub : IsCube b
          · by_cases hm3b : IsSquare (-3 * b)
            · exact ⟨4, ⟨hbd, hb, hcav, Or.inl ⟨hcub, hm3b⟩⟩, hbr.1 ⟨hcub, hm3b⟩⟩
            · exact ⟨5, ⟨hbd, hb, hcav, Or.inl ⟨hcub, hp3.resolve_left hm3b⟩⟩,
                hbr.2.1 ⟨hcub, hm3b⟩⟩
          · by_cases hred : ¬ Irreducible (cavalloCubic a b)
            · by_cases h3bd : IsSquare (3 * b * (4 * b - a ^ 2))
              · exact ⟨4, ⟨hbd, hb, hcav, Or.inr ⟨hcub, hred, h3bd⟩⟩,
                  hbr.2.2.1 ⟨hcub, hred, h3bd⟩⟩
              · exact ⟨5, ⟨hbd, hb, hcav, Or.inr ⟨hcub, hred, hp3.resolve_right h3bd⟩⟩,
                  hbr.2.2.2.1 ⟨hcub, hred, h3bd⟩⟩
            · push Not at hred
              exact ⟨12, ⟨hbd, hb, hcav, hp3, hcub, hred⟩, hbr.2.2.2.2 ⟨hcub, hred⟩⟩
        · have hbr := dodecicGaloisGroup_of_not_isSquare_of_not_sq_disj hbd hb hcav hp3
          have hnp3 := not_or.mp hp3
          by_cases h63 : IsCube b ∨ ¬ Irreducible (cavalloCubic a b)
          · exact ⟨10, ⟨hbd, hb, hcav, hnp3.1, hnp3.2, h63⟩, hbr.1 h63⟩
          · have h63' := not_or.mp h63
            exact ⟨15, ⟨hbd, hb, hcav, hnp3.1, hnp3.2, h63'.1, not_not.mp h63'.2⟩,
              hbr.2 h63⟩

private lemma branchIdx_sound {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    {i : Fin 16} (hi : branchIdx a b i) :
    dodecicGaloisGroup a b = canonicalGroupAt i := by
  have hdisj := not_isSquare_neg_three_b_and_three_b_mul hirr
  fin_cases i <;> simp only [branchIdx] at hi
  · exact (dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr
      hi.1 hi.2.1 hi.2.2.1).2.1 hi.2.2.2
  · rcases hi with ⟨hnbd, hb, (⟨hcav, hred⟩ | ⟨hncav, hsb, h63⟩)⟩
    · exact (dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr hnbd hb hcav).1 hred
    · exact (dodecicGaloisGroup_of_isSquare_b_of_exists_sb hnbd hb hncav hsb).1 h63
  · exact (dodecicGaloisGroup_of_isSquare_b_of_not_exists_sb
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1).1 hi.2.2.2.2
  · exact (dodecicGaloisGroup_of_isSquare_b_mul hi.1).1 hi.2
  · rcases hi with ⟨hnbd, hnb, hncav, (⟨hcub, hm3b⟩ | ⟨hncub, hred, h3bd⟩)⟩
    · exact (dodecicGaloisGroup_of_not_isSquare_of_sq_disj hnbd hnb hncav
        (Or.inl hm3b)).1 ⟨hcub, hm3b⟩
    · exact (dodecicGaloisGroup_of_not_isSquare_of_sq_disj hnbd hnb hncav
        (Or.inr h3bd)).2.2.1 ⟨hncub, hred, h3bd⟩
  · rcases hi with ⟨hnbd, hnb, hncav, (⟨hcub, h3bd⟩ | ⟨hncub, hred, hm3b⟩)⟩
    · exact (dodecicGaloisGroup_of_not_isSquare_of_sq_disj hnbd hnb hncav
        (Or.inr h3bd)).2.1 ⟨hcub, fun h ↦ hdisj ⟨h, h3bd⟩⟩
    · exact (dodecicGaloisGroup_of_not_isSquare_of_sq_disj hnbd hnb hncav
        (Or.inl hm3b)).2.2.2.1 ⟨hncub, hred, fun h ↦ hdisj ⟨hm3b, h⟩⟩
  · exact (dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr
      hi.1 hi.2.1 hi.2.2.1).2.1 hi.2.2.2
  · exact (dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr
      hi.1 hi.2.1 hi.2.2.1).1 hi.2.2.2
  · exact (dodecicGaloisGroup_of_isSquare_b_of_exists_sb
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1).2 (not_or.mpr ⟨hi.2.2.2.2.1, not_not.mpr hi.2.2.2.2.2⟩)
  · exact (dodecicGaloisGroup_of_isSquare_b_of_isSquare_cavalloDiscr
      hi.1 hi.2.1 hi.2.2.1).2.2 hi.2.2.2
  · exact (dodecicGaloisGroup_of_not_isSquare_of_not_sq_disj
      hi.1 hi.2.1 hi.2.2.1 (not_or.mpr ⟨hi.2.2.2.1, hi.2.2.2.2.1⟩)).1 hi.2.2.2.2.2
  · exact (dodecicGaloisGroup_of_isSquare_b_of_not_exists_sb
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1).2 (not_or.mpr ⟨hi.2.2.2.2.1, not_not.mpr hi.2.2.2.2.2⟩)
  · exact (dodecicGaloisGroup_of_not_isSquare_of_sq_disj
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1).2.2.2.2 hi.2.2.2.2
  · exact (dodecicGaloisGroup_of_isSquare_b_mul hi.1).2
      (not_or.mpr ⟨hi.2.1, not_not.mpr hi.2.2⟩)
  · exact (dodecicGaloisGroup_of_not_isSquare_of_isSquare_cavalloDiscr
      hi.1 hi.2.1 hi.2.2.1).2.2 hi.2.2.2
  · exact (dodecicGaloisGroup_of_not_isSquare_of_not_sq_disj
      hi.1 hi.2.1 hi.2.2.1 (not_or.mpr ⟨hi.2.2.2.1, hi.2.2.2.2.1⟩)).2
      (not_or.mpr ⟨hi.2.2.2.2.2.1, not_not.mpr hi.2.2.2.2.2.2⟩)

private lemma hasPermGaloisGroup_iff_branchIdx {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) (i : Fin 16) :
    (dodecicTrinomial a b).HasPermGaloisGroup (canonicalGroupAt i) ↔ branchIdx a b i := by
  rw [hasPermGaloisGroup_dodecicTrinomial_eq_iff hirr (canonicalGroupAt_mem i)]
  refine ⟨fun heq ↦ ?_, fun hi ↦ (branchIdx_sound hirr hi).symm⟩
  obtain ⟨j, hj, hgal⟩ := branchIdx_holds a b
  by_cases hij : i = j
  · subst hij; exact hj
  · exact False.elim (canonicalGroupAt_ne hij (heq.trans hgal))

/-- Complete classification (case `12T2`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T2` (`group12T2`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, `3 (4 b - a²) ∈ ℚ²`, `cavalloCubic a b` is irreducible over `ℚ`,
and `b ∈ ℚ³`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T2_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T2 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
        Irreducible (cavalloCubic a b) ∧ IsCube b :=
  hasPermGaloisGroup_iff_branchIdx hirr 0

/-- Complete classification (case `12T3`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T3` (`group12T3`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, and either `3 (4 b - a²) ∈ ℚ²` with `cavalloCubic a b` reducible,
or `3 (4 b - a²) ∉ ℚ²`, some `s_b ∈ ℚ` with `s_b² = b` makes `3 (a + 2 s_b)` or `3 (a - 2 s_b)` a
square, and either `b ∈ ℚ³` or `cavalloCubic a b` is reducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T3_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T3 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧
        ((IsSquare (3 * (4 * b - a ^ 2)) ∧ ¬ Irreducible (cavalloCubic a b)) ∨
          (¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
            (∃ sb : ℚ, sb ^ 2 = b ∧
              (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
            (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)))) :=
  hasPermGaloisGroup_iff_branchIdx hirr 1

/-- Complete classification (case `12T10`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T10` (`group12T10`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, no `s_b ∈ ℚ` with `s_b² = b` makes
`3 (a + 2 s_b)` or `3 (a - 2 s_b)` a square, and either `b ∈ ℚ³` or `cavalloCubic a b` is
reducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T10_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T10 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        (¬ ∃ sb : ℚ, sb ^ 2 = b ∧
          (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
        (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) :=
  hasPermGaloisGroup_iff_branchIdx hirr 2

/-- Complete classification (case `12T11`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T11` (`group12T11`) if and only if
`b (a² - 4 b) ∈ ℚ²` and either `b ∈ ℚ³` or `cavalloCubic a b` is reducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T11_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T11 ↔
      IsSquare (b * (a ^ 2 - 4 * b)) ∧ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) :=
  hasPermGaloisGroup_iff_branchIdx hirr 3

/-- Complete classification (case `12T12`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T12` (`group12T12`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, and either `b ∈ ℚ³` with `-3 b ∈ ℚ²`, or
`b ∉ ℚ³`, `cavalloCubic a b` is reducible, and `3 b (4 b - a²) ∈ ℚ²`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        ((IsCube b ∧ IsSquare (-3 * b)) ∨
          (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ IsSquare (3 * b * (4 * b - a ^ 2)))) :=
  hasPermGaloisGroup_iff_branchIdx hirr 4

/-- Complete classification (case `12T13`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T13` (`group12T13`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, and either `b ∈ ℚ³` with
`3 b (4 b - a²) ∈ ℚ²`, or `b ∉ ℚ³`, `cavalloCubic a b` is reducible, and `-3 b ∈ ℚ²`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T13_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T13 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        ((IsCube b ∧ IsSquare (3 * b * (4 * b - a ^ 2))) ∨
          (¬ IsCube b ∧ ¬ Irreducible (cavalloCubic a b) ∧ IsSquare (-3 * b))) :=
  hasPermGaloisGroup_iff_branchIdx hirr 5

/-- Complete classification (case `12T14`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T14` (`group12T14`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∈ ℚ²`, `cavalloCubic a b` is irreducible over `ℚ`,
and `b ∈ ℚ³`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T14_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T14 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
        Irreducible (cavalloCubic a b) ∧ IsCube b :=
  hasPermGaloisGroup_iff_branchIdx hirr 6

/-- Complete classification (case `12T15`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T15` (`group12T15`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∈ ℚ²`, and `cavalloCubic a b` is reducible over `ℚ`.
-/
theorem hasPermGaloisGroup_dodecicTrinomial_12T15_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T15 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
        ¬ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 7

/-- Complete classification (case `12T16`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T16` (`group12T16`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, some `s_b ∈ ℚ` with `s_b² = b` makes
`3 (a + 2 s_b)` or `3 (a - 2 s_b)` a square, `b ∉ ℚ³`, and `cavalloCubic a b` is irreducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T16_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T16 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        (∃ sb : ℚ, sb ^ 2 = b ∧
          (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
        ¬ IsCube b ∧ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 8

/-- Complete classification (case `12T18`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T18` (`group12T18`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, `3 (4 b - a²) ∈ ℚ²`, `cavalloCubic a b` is irreducible over `ℚ`,
and `b ∉ ℚ³`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T18_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T18 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
        Irreducible (cavalloCubic a b) ∧ ¬ IsCube b :=
  hasPermGaloisGroup_iff_branchIdx hirr 9

/-- Complete classification (case `12T28`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T28` (`group12T28`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, `-3 b ∉ ℚ²`, `3 b (4 b - a²) ∉ ℚ²`, and either
`b ∈ ℚ³` or `cavalloCubic a b` is reducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T28_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T28 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) ∧
        (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) :=
  hasPermGaloisGroup_iff_branchIdx hirr 10

/-- Complete classification (case `12T37`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T37` (`group12T37`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∈ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, no `s_b ∈ ℚ` with `s_b² = b` makes
`3 (a + 2 s_b)` or `3 (a - 2 s_b)` a square, `b ∉ ℚ³`, and `cavalloCubic a b` is irreducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T37_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T37 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        (¬ ∃ sb : ℚ, sb ^ 2 = b ∧
          (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
        ¬ IsCube b ∧ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 11

/-- Complete classification (case `12T38`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T38` (`group12T38`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, `-3 b ∈ ℚ²` or `3 b (4 b - a²) ∈ ℚ²`,
`b ∉ ℚ³`, and `cavalloCubic a b` is irreducible. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T38_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T38 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) ∧
        ¬ IsCube b ∧ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 12

/-- Complete classification (case `12T39`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T39` (`group12T39`) if and only if
`b (a² - 4 b) ∈ ℚ²`, `b ∉ ℚ³`, and `cavalloCubic a b` is irreducible over `ℚ`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T39_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T39 ↔
      IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsCube b ∧ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 13

/-- Complete classification (case `12T42`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T42` (`group12T42`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∈ ℚ²`, `cavalloCubic a b` is irreducible over `ℚ`,
and `b ∉ ℚ³`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T42_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T42 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ IsSquare (3 * (4 * b - a ^ 2)) ∧
        Irreducible (cavalloCubic a b) ∧ ¬ IsCube b :=
  hasPermGaloisGroup_iff_branchIdx hirr 14

/-- Complete classification (case `12T81`): an irreducible rational dodecic
`f(x) = x^{12} + a x^6 + b` has Galois group `12T81` (`group12T81`) if and only if
`b (a² - 4 b) ∉ ℚ²`, `b ∉ ℚ²`, `3 (4 b - a²) ∉ ℚ²`, `-3 b ∉ ℚ²`, `3 b (4 b - a²) ∉ ℚ²`,
`b ∉ ℚ³`, and `cavalloCubic a b` is irreducible over `ℚ`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T81_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T81 ↔
      ¬ IsSquare (b * (a ^ 2 - 4 * b)) ∧ ¬ IsSquare b ∧ ¬ IsSquare (3 * (4 * b - a ^ 2)) ∧
        ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) ∧
        ¬ IsCube b ∧ Irreducible (cavalloCubic a b) :=
  hasPermGaloisGroup_iff_branchIdx hirr 15

end Papers.arxiv_2410_00870

end
