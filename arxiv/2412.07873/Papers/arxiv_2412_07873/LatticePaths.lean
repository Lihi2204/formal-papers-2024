module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Tactic.FieldSimp

/-!
# Above-Diagonal Lattice Paths, Reflection Principle, and Dyck Paths

Formalization of above-diagonal East--North lattice paths (`AboveDiagPath`), the reflection
principle across `y = x - 1` (Lemma 4.2), and the equivalence
between size-`n` lattice Dyck paths (`NorthEastDyckPath n`) and `DyckWord` of semilength `n`
from Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats,
*Lucky cars and lucky spots in parking functions* (`lucky.tex`,
`arXiv:2412.07873v1`, Section 4).

## Main declarations

- `Papers.arxiv_2412_07873.endPoint_origin`,
  `Papers.arxiv_2412_07873.vertex_origin`,
  `Papers.arxiv_2412_07873.card_latticePath_origin`,
  `Papers.arxiv_2412_07873.IsAboveDiag`,
  `Papers.arxiv_2412_07873.isAboveDiag_def`,
  `Papers.arxiv_2412_07873.isAboveDiag_iff`,
  `Papers.arxiv_2412_07873.isAboveDiag_origin_iff`,
  `Papers.arxiv_2412_07873.instDecidableIsAboveDiag`,
  `Papers.arxiv_2412_07873.AboveDiagPath`,
  `Papers.arxiv_2412_07873.reflectBelowDiagEquiv`,
  `Papers.arxiv_2412_07873.card_aboveDiagPath_eq_sub`,
  `Papers.arxiv_2412_07873.mul_card_aboveDiagPath`,
  `Papers.arxiv_2412_07873.card_aboveDiagPath_rat`.
- `Papers.arxiv_2412_07873.NorthEastDyckPath`,
  `Papers.arxiv_2412_07873.northEastDyckPathEquivDyckWord`,
  `Papers.arxiv_2412_07873.card_northEastDyckPath`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 4):
- Dyck path of size `n` (Definition 4.1): `NorthEastDyckPath`,
  `northEastDyckPathEquivDyckWord`, `card_northEastDyckPath`.
- Lemma 4.2 (above-diagonal lattice path count): `endPoint_origin`, `vertex_origin`,
  `card_latticePath_origin`, `IsAboveDiag`, `AboveDiagPath`, `reflectBelowDiagEquiv`,
  `card_aboveDiagPath_eq_sub`, `mul_card_aboveDiagPath`, `card_aboveDiagPath_rat`.
-/

public section

namespace Papers.arxiv_2412_07873

open PaperLib.CylindricPartition

/-! ### 1. Above-Diagonal Lattice Paths and the Reflection Principle -/

section ListHelpers

private theorem count_false_map_not (s : List Bool) :
    (s.map Bool.not).count false = s.count true := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem count_true_map_not (s : List Bool) :
    (s.map Bool.not).count true = s.count false := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem map_not_reverse_invol (s : List Bool) :
    (s.reverse.map Bool.not).reverse.map Bool.not = s := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map,
    show Bool.not ∘ Bool.not = id from funext Bool.not_not, List.map_id]

private theorem count_false_take_reverse_not (s : List Bool) (m : ℕ) :
    ((s.reverse.map Bool.not).take m).count false = (s.drop (s.length - m)).count true := by
  rw [← List.map_take, count_false_map_not, List.take_reverse, List.count_reverse]

private theorem count_true_take_reverse_not (s : List Bool) (m : ℕ) :
    ((s.reverse.map Bool.not).take m).count true = (s.drop (s.length - m)).count false := by
  rw [← List.map_take, count_true_map_not, List.take_reverse, List.count_reverse]

/-- Endpoint of a lattice path starting at `(0, 0)` in terms of East and North step counts. -/
theorem endPoint_origin (s : List Bool) :
    endPoint (0, 0) s = ((s.count false : ℤ), (s.count true : ℤ)) := by
  rw [endPoint_def]; ext <;> simp

/-- Vertex `m` of a lattice path starting at `(0, 0)` in terms of prefix step counts. -/
theorem vertex_origin {E : ℤ × ℤ} (P : LatticePath (0, 0) E) (m : ℕ) :
    P.vertex m = (((P.steps.take m).count false : ℤ), ((P.steps.take m).count true : ℤ)) := by
  rw [P.vertex_def, endPoint_origin]

/-- If vertex `m + 1` steps North from vertex `m`, then step `m` is `true`. -/
theorem getElem_of_vertex_succ_true {A E : ℤ × ℤ} (P : LatticePath A E) {m : ℕ}
    (h1 : (P.vertex (m + 1)).1 = (P.vertex m).1)
    (h2 : (P.vertex (m + 1)).2 = (P.vertex m).2 + 1) :
    m < P.steps.length ∧ P.steps[m]? = some true := by
  have hm : m < P.steps.length := by
    by_contra hge
    have htake : P.steps.take (m + 1) = P.steps.take m := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have hv : P.vertex (m + 1) = P.vertex m := by rw [P.vertex_def, htake, P.vertex_def]
    rw [hv] at h2; omega
  refine ⟨hm, ?_⟩
  rw [List.getElem?_eq_getElem hm]
  have hs := P.vertex_succ hm
  cases hb : P.steps[m]'hm
  · rw [hb, stepDelta_false] at hs; have := congrArg Prod.fst hs; dsimp only at this; omega
  · rfl

/-- If vertex `m + 1` steps East from vertex `m`, then step `m` is `false`. -/
theorem getElem_of_vertex_succ_false {A E : ℤ × ℤ} (P : LatticePath A E) {m : ℕ}
    (h1 : (P.vertex (m + 1)).1 = (P.vertex m).1 + 1)
    (h2 : (P.vertex (m + 1)).2 = (P.vertex m).2) :
    m < P.steps.length ∧ P.steps[m]? = some false := by
  have hm : m < P.steps.length := by
    by_contra hge
    have htake : P.steps.take (m + 1) = P.steps.take m := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have hv : P.vertex (m + 1) = P.vertex m := by rw [P.vertex_def, htake, P.vertex_def]
    rw [hv] at h1; omega
  refine ⟨hm, ?_⟩
  rw [List.getElem?_eq_getElem hm]
  have hs := P.vertex_succ hm
  cases hb : P.steps[m]'hm
  · rfl
  · rw [hb, stepDelta_true] at hs; have := congrArg Prod.snd hs; dsimp only at this; omega

end ListHelpers

/-- Total number of East--North lattice paths from `(0, 0)` to `(k, ℓ)` is `(k + ℓ).choose k`. -/
theorem card_latticePath_origin (k ℓ : ℕ) :
    Fintype.card (LatticePath (0, 0) (k, ℓ)) = (k + ℓ).choose k := by
  have hsum := LatticePath.sum_zpow_eastHeightSum_eq_qBinom (q := (1 : ℚ)) one_ne_zero
    (A := (0, 0)) (E := ((k : ℤ), (ℓ : ℤ))) (by positivity) (by positivity)
  have hlhs :
      (∑ P : LatticePath (0, 0) ((k : ℤ), (ℓ : ℤ)), (1 : ℚ) ^ eastHeightSum (0, 0) P.steps) =
        (Fintype.card (LatticePath (0, 0) (k, ℓ)) : ℚ) := by simp
  have hrhs :
      (1 : ℚ) ^ (((k : ℤ) - 0) * (0 : ℤ)) *
          QAnalogue.qBinom (1 : ℚ) (((k : ℤ) - 0) + ((ℓ : ℤ) - 0)).toNat ((k : ℤ) - 0).toNat =
        ((k + ℓ).choose k : ℚ) := by
    rw [one_zpow, one_mul, QAnalogue.qBinom_one_left,
      show (((k : ℤ) - 0) + ((ℓ : ℤ) - 0)).toNat = k + ℓ by omega,
      show ((k : ℤ) - 0).toNat = k by omega]
  rw [hlhs, hrhs] at hsum
  exact_mod_cast hsum

/-- Predicate asserting that an East--North lattice path `P` stays on or above `y = x`
at every visited vertex. -/
@[expose, nolint defsWithUnderscore] def IsAboveDiag {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ m ≤ P.steps.length, (P.vertex m).1 ≤ (P.vertex m).2

/-- Definitional unfolding of `Papers.arxiv_2412_07873.IsAboveDiag`. -/
theorem isAboveDiag_def {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsAboveDiag P = ∀ m ≤ P.steps.length, (P.vertex m).1 ≤ (P.vertex m).2 := rfl

/-- Characterization of `Papers.arxiv_2412_07873.IsAboveDiag`. -/
theorem isAboveDiag_iff {A E : ℤ × ℤ} {P : LatticePath A E} :
    IsAboveDiag P ↔ ∀ m ≤ P.steps.length, (P.vertex m).1 ≤ (P.vertex m).2 := Iff.rfl

/-- Decidability instance for `Papers.arxiv_2412_07873.IsAboveDiag`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsAboveDiag {A E : ℤ × ℤ} (P : LatticePath A E) :
    Decidable (IsAboveDiag P) :=
  decidable_of_iff
    (∀ m : Fin (P.steps.length + 1), (P.vertex m.1).1 ≤ (P.vertex m.1).2)
    ⟨fun h m hm ↦ h ⟨m, Nat.lt_succ_of_le hm⟩, fun h m ↦ h m.1 (Nat.lt_succ_iff.mp m.2)⟩

/-- Characterization of `IsAboveDiag` from the origin by prefix East/North step counts. -/
theorem isAboveDiag_origin_iff {E : ℤ × ℤ} (P : LatticePath (0, 0) E) :
    IsAboveDiag P ↔
      ∀ m ≤ P.steps.length, (P.steps.take m).count false ≤ (P.steps.take m).count true := by
  simp only [isAboveDiag_iff, vertex_origin]
  exact ⟨fun h m hm ↦ Int.ofNat_le.mp (h m hm), fun h m hm ↦ Int.ofNat_le.mpr (h m hm)⟩

/-- East--North lattice paths from `(0, 0)` to `(k, ℓ)` staying on or above `y = x`. -/
@[nolint defsWithUnderscore]
abbrev AboveDiagPath (k ℓ : ℕ) : Type :=
  {P : LatticePath (0, 0) (k, ℓ) // IsAboveDiag P}

section ReflectionPrinciple

private def reflectSteps (s : List Bool) (m : ℕ) : List Bool :=
  s.take m ++ (s.drop m).map Bool.not

private theorem reflectSteps_length (s : List Bool) (m : ℕ) :
    (reflectSteps s m).length = s.length := by
  simp only [reflectSteps, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

private theorem take_reflectSteps_of_le (s : List Bool) {j m : ℕ} (hjm : j ≤ m) :
    (reflectSteps s m).take j = s.take j := by
  rw [reflectSteps, List.take_append]
  by_cases hjs : j ≤ s.length
  · have hsub : j - (s.take m).length = 0 := by rw [List.length_take]; omega
    rw [List.take_take, Nat.min_eq_left hjm, hsub, List.take_zero, List.append_nil]
  · have hsj : s.length ≤ j := by omega
    have hsm : s.length ≤ m := by omega
    rw [List.drop_eq_nil_of_le hsm, List.map_nil, List.take_nil, List.append_nil,
      List.take_take, Nat.min_eq_left hjm]

private theorem reflectSteps_reflectSteps (s : List Bool) (m : ℕ) :
    reflectSteps (reflectSteps s m) m = s := by
  rw [reflectSteps, take_reflectSteps_of_le s le_rfl]
  rcases le_or_gt m s.length with hm | hm
  · have hlen : (s.take m).length = m := List.length_take_of_le hm
    have hdrop : (reflectSteps s m).drop m = (s.drop m).map Bool.not := by
      rw [reflectSteps, List.drop_append, List.drop_of_length_le hlen.le, hlen, Nat.sub_self,
        List.drop_zero, List.nil_append]
    rw [hdrop, List.map_map, show Bool.not ∘ Bool.not = id from funext Bool.not_not, List.map_id,
      List.take_append_drop]
  · have hm1 : s.length ≤ m := le_of_lt hm
    have hlen : (reflectSteps s m).length ≤ m := by rw [reflectSteps_length]; exact hm1
    rw [List.drop_eq_nil_of_le hlen, List.map_nil, List.append_nil, List.take_of_length_le hm1]

private noncomputable def firstBelowIndex (s : List Bool)
    (h : ∃ m ≤ s.length, (s.take m).count true < (s.take m).count false) : ℕ :=
  Nat.find h

private theorem exists_below_diag_of_not_isAboveDiag {k ℓ : ℕ}
    {P : LatticePath (0, 0) (k, ℓ)} (hP : ¬ IsAboveDiag P) :
    ∃ m ≤ P.steps.length, (P.steps.take m).count true < (P.steps.take m).count false := by
  rw [isAboveDiag_origin_iff] at hP; push Not at hP; exact hP

private theorem exists_below_diag_of_swapped {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    (Q : LatticePath (0, 0) (ℓ + 1, k - 1)) :
    ∃ m ≤ Q.steps.length, (Q.steps.take m).count true < (Q.steps.take m).count false := by
  refine ⟨Q.steps.length, le_rfl, ?_⟩
  rw [List.take_of_length_le le_rfl]
  have hcf := Q.count_false; have hct := Q.count_true; omega

private theorem first_below_diag_spec (s : List Bool)
    (h : ∃ m ≤ s.length, (s.take m).count true < (s.take m).count false) :
    firstBelowIndex s h ≤ s.length ∧
      (s.take (firstBelowIndex s h)).count false = (s.take (firstBelowIndex s h)).count true + 1 ∧
      ∀ j < firstBelowIndex s h, (s.take j).count false ≤ (s.take j).count true := by
  set m₀ := firstBelowIndex s h
  have hm₀ : m₀ ≤ s.length ∧ (s.take m₀).count true < (s.take m₀).count false := Nat.find_spec h
  have hmin : ∀ j < m₀, (s.take j).count false ≤ (s.take j).count true := fun j hj ↦ by
    have hn := Nat.find_min h hj; push Not at hn; exact hn (by omega)
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    have hlt := hm₀.2; simp [hz] at hlt
  have hprev := hmin (m₀ - 1) (by omega)
  have htake : s.take m₀ = s.take (m₀ - 1) ++ [s[m₀ - 1]'(by omega)] := by
    conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega]
    exact List.take_succ_eq_append_getElem (by omega)
  have hcf : (s.take m₀).count false =
      (s.take (m₀ - 1)).count false + [s[m₀ - 1]'(by omega)].count false := by
    rw [htake, List.count_append]
  have hct : (s.take m₀).count true =
      (s.take (m₀ - 1)).count true + [s[m₀ - 1]'(by omega)].count true := by
    rw [htake, List.count_append]
  have hdiff : (s.take m₀).count false = (s.take m₀).count true + 1 := by
    cases hb : s[m₀ - 1]'(by omega) <;> rw [hb] at hcf hct <;> simp at hcf hct <;> omega
  exact ⟨hm₀.1, hdiff, hmin⟩

private theorem reflectSteps_endPoint {s : List Bool} {a b m : ℕ}
    (hcf : s.count false = a) (hct : s.count true = b)
    (hdiff : (s.take m).count false = (s.take m).count true + 1) :
    endPoint (0, 0) (reflectSteps s m) = (((b + 1 : ℕ) : ℤ), ((a - 1 : ℕ) : ℤ)) := by
  have hsplit : s = s.take m ++ s.drop m := (List.take_append_drop m s).symm
  have hsf : s.count false = (s.take m).count false + (s.drop m).count false := by
    conv_lhs => rw [hsplit, List.count_append]
  have hst : s.count true = (s.take m).count true + (s.drop m).count true := by
    conv_lhs => rw [hsplit, List.count_append]
  have hrf : (reflectSteps s m).count false = (s.take m).count false + (s.drop m).count true := by
    rw [reflectSteps, List.count_append, count_false_map_not]
  have hrt : (reflectSteps s m).count true = (s.take m).count true + (s.drop m).count false := by
    rw [reflectSteps, List.count_append, count_true_map_not]
  rw [endPoint_origin, show (reflectSteps s m).count false = b + 1 by omega,
    show (reflectSteps s m).count true = a - 1 by omega]

private theorem find_reflectSteps_eq {s : List Bool}
    (h : ∃ m ≤ s.length, (s.take m).count true < (s.take m).count false)
    (h' : ∃ m ≤ (reflectSteps s (firstBelowIndex s h)).length,
      ((reflectSteps s (firstBelowIndex s h)).take m).count true <
        ((reflectSteps s (firstBelowIndex s h)).take m).count false) :
    firstBelowIndex (reflectSteps s (firstBelowIndex s h)) h' = firstBelowIndex s h := by
  have hspec := first_below_diag_spec s h
  rw [firstBelowIndex, Nat.find_eq_iff]
  refine ⟨⟨by rw [reflectSteps_length]; exact hspec.1, ?_⟩, fun j hj ↦ ?_⟩
  · rw [take_reflectSteps_of_le s le_rfl]; omega
  · push Not; intro _; rw [take_reflectSteps_of_le s (le_of_lt hj)]; exact hspec.2.2 j hj

/-- Reflection bijection across `y = x - 1` between East--North paths from `(0, 0)` to `(k, ℓ)`
that go strictly below `y = x` and all East--North paths from `(0, 0)` to `(ℓ + 1, k - 1)`, for
`1 ≤ k` and `k ≤ ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def reflectBelowDiagEquiv {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    {P : LatticePath (0, 0) (k, ℓ) // ¬ IsAboveDiag P} ≃ LatticePath (0, 0) (ℓ + 1, k - 1) where
  toFun P :=
    let h := exists_below_diag_of_not_isAboveDiag P.2
    ⟨reflectSteps P.1.steps (firstBelowIndex P.1.steps h), by
      have hcf : P.1.steps.count false = k := by have := P.1.count_false; omega
      have hct : P.1.steps.count true = ℓ := by have := P.1.count_true; omega
      rw [reflectSteps_endPoint hcf hct (first_below_diag_spec P.1.steps h).2.1]
      ext <;> dsimp only <;> omega⟩
  invFun Q :=
    let h := exists_below_diag_of_swapped hkℓ Q
    have hspec := first_below_diag_spec Q.steps h
    ⟨⟨reflectSteps Q.steps (firstBelowIndex Q.steps h), by
      have hcf : Q.steps.count false = ℓ + 1 := by have := Q.count_false; omega
      have hct : Q.steps.count true = k - 1 := by have := Q.count_true; omega
      rw [reflectSteps_endPoint hcf hct hspec.2.1]
      ext <;> dsimp only <;> omega⟩, by
      rw [isAboveDiag_origin_iff]; push Not
      refine ⟨firstBelowIndex Q.steps h, by rw [reflectSteps_length]; exact hspec.1, ?_⟩
      rw [take_reflectSteps_of_le Q.steps le_rfl]; omega⟩
  left_inv P := by
    apply Subtype.ext; apply LatticePath.ext; dsimp only
    rw [find_reflectSteps_eq, reflectSteps_reflectSteps]
  right_inv Q := by
    apply LatticePath.ext; dsimp only
    rw [find_reflectSteps_eq, reflectSteps_reflectSteps]

end ReflectionPrinciple

/-- Reflection-principle subtraction formula for above-diagonal paths when `1 ≤ k ≤ ℓ`. -/
theorem card_aboveDiagPath_eq_sub {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    Fintype.card (AboveDiagPath k ℓ) = (k + ℓ).choose k - (k + ℓ).choose (k - 1) := by
  classical
  have hsum :
      Fintype.card (AboveDiagPath k ℓ) +
          Fintype.card {P : LatticePath (0, 0) (k, ℓ) // ¬ IsAboveDiag P} =
        Fintype.card (LatticePath (0, 0) (k, ℓ)) := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (IsAboveDiag (A := (0, 0)) (E := (k, ℓ))))
    rwa [Fintype.card_sum] at h1
  have hcompl :
      Fintype.card {P : LatticePath (0, 0) (k, ℓ) // ¬ IsAboveDiag P} =
        (k + ℓ).choose (k - 1) := by
    rw [Fintype.card_congr (reflectBelowDiagEquiv hk hkℓ)]
    have hlp : Fintype.card (LatticePath (0, 0) (ℓ + 1, k - 1)) =
        ((ℓ + 1) + (k - 1)).choose (ℓ + 1) := by
      simpa [Nat.cast_add, Nat.cast_sub hk] using card_latticePath_origin (ℓ + 1) (k - 1)
    have hsymm : (k + ℓ).choose (ℓ + 1) = (k + ℓ).choose (k - 1) := by
      rw [← Nat.choose_symm (show ℓ + 1 ≤ k + ℓ by omega)]
      congr 1; omega
    rw [hlp, show (ℓ + 1) + (k - 1) = k + ℓ by omega, hsymm]
  rw [card_latticePath_origin, hcompl] at hsum
  omega

/-- Denominator-cleared ballot formula for `k ≤ ℓ`:
`(ℓ + 1) * |AboveDiagPath k ℓ| = (ℓ - k + 1) * (k + ℓ).choose k`. -/
theorem mul_card_aboveDiagPath {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    (ℓ + 1) * Fintype.card (AboveDiagPath k ℓ) = (ℓ - k + 1) * (k + ℓ).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Fintype.card (AboveDiagPath 0 ℓ) = Fintype.card (LatticePath (0, 0) (0, ℓ)) := by
      refine Fintype.card_congr
        ⟨fun P ↦ P.1, fun P ↦ ⟨P, fun m _ ↦ ?_⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have h1 : (P.vertex m).1 ≤ 0 := by simpa using P.vertex_fst_le_end m
      have h2 : 0 ≤ (P.vertex m).2 := by simpa using P.vertex_le_snd m
      omega
    rw [hsub]; simpa using card_latticePath_origin 0 ℓ
  · rw [card_aboveDiagPath_eq_sub hk hkℓ]
    have hbinom : (k + ℓ).choose (k - 1) * (ℓ + 1) = (k + ℓ).choose k * k := by
      have h := Nat.choose_succ_right_eq (k + ℓ) (k - 1)
      rw [show k - 1 + 1 = k by omega, show k + ℓ - (k - 1) = ℓ + 1 by omega] at h
      exact h.symm
    have hle : (k + ℓ).choose (k - 1) ≤ (k + ℓ).choose k := by nlinarith
    rw [Nat.mul_sub_left_distrib,
      show (ℓ + 1) * (k + ℓ).choose (k - 1) = k * (k + ℓ).choose k by linarith,
      ← Nat.sub_mul, show ℓ + 1 - k = ℓ - k + 1 by omega]

/-- Rational ballot formula for `k ≤ ℓ`:
`|AboveDiagPath k ℓ| = ((ℓ - k + 1) / (ℓ + 1)) * (k + ℓ).choose k`. -/
theorem card_aboveDiagPath_rat {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    (Fintype.card (AboveDiagPath k ℓ) : ℚ) =
      ((ℓ - k + 1 : ℚ) / (ℓ + 1 : ℚ)) * ((k + ℓ).choose k : ℚ) := by
  have hmul : ((ℓ : ℚ) + 1) * (Fintype.card (AboveDiagPath k ℓ) : ℚ) =
      ((ℓ : ℚ) - (k : ℚ) + 1) * ((k + ℓ).choose k : ℚ) := by
    have hq : ((ℓ + 1 : ℕ) : ℚ) * (Fintype.card (AboveDiagPath k ℓ) : ℚ) =
        ((ℓ - k + 1 : ℕ) : ℚ) * ((k + ℓ).choose k : ℚ) := by
      exact_mod_cast mul_card_aboveDiagPath hkℓ
    rwa [Nat.cast_add, Nat.cast_add, Nat.cast_sub hkℓ, Nat.cast_one] at hq
  have hpos : (ℓ : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hpos]; linarith

/-! ### 2. Size-`n` Lattice Dyck Paths and Bridge to `DyckWord` -/

/-- A Dyck path of size `n`: an East--North lattice path from `(0, 0)` to `(n, n)` staying on or
above `y = x`. -/
@[nolint defsWithUnderscore]
abbrev NorthEastDyckPath (n : ℕ) : Type := AboveDiagPath n n

private theorem count_U_map_bool (s : List Bool) :
    (s.map fun b ↦ if b then DyckStep.U else DyckStep.D).count DyckStep.U = s.count true := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem count_D_map_bool (s : List Bool) :
    (s.map fun b ↦ if b then DyckStep.U else DyckStep.D).count DyckStep.D = s.count false := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem count_true_map_dyckStep (l : List DyckStep) :
    (l.map fun s ↦ decide (s = DyckStep.U)).count true = l.count DyckStep.U := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih]

private theorem count_false_map_dyckStep (l : List DyckStep) :
    (l.map fun s ↦ decide (s = DyckStep.U)).count false = l.count DyckStep.D := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih]

/-- Equivalence between lattice Dyck paths `NorthEastDyckPath n` (`true` = North, `false` = East)
and Mathlib's `DyckWord` of semilength `n` (`U` = North, `D` = East). -/
@[nolint defsWithUnderscore]
def northEastDyckPathEquivDyckWord (n : ℕ) :
    NorthEastDyckPath n ≃ {w : DyckWord // w.semilength = n} where
  toFun P :=
    ⟨⟨P.1.steps.map fun b ↦ if b then DyckStep.U else DyckStep.D, by
      rw [count_U_map_bool, count_D_map_bool]
      have hcf := P.1.count_false; have hct := P.1.count_true; omega, by
      intro i
      rw [← List.map_take, count_D_map_bool, count_U_map_bool]
      rcases le_or_gt i P.1.steps.length with hi | hi
      · exact (isAboveDiag_origin_iff P.1).mp P.2 i hi
      · rw [List.take_of_length_le (le_of_lt hi)]
        have hcf := P.1.count_false; have hct := P.1.count_true; omega⟩, by
      change (P.1.steps.map fun b ↦ if b then DyckStep.U else DyckStep.D).count DyckStep.U = n
      rw [count_U_map_bool]; have hct := P.1.count_true; omega⟩
  invFun w :=
    ⟨⟨w.1.toList.map fun s ↦ decide (s = DyckStep.U), by
      rw [endPoint_origin, count_false_map_dyckStep, count_true_map_dyckStep]
      have hsemi : w.1.toList.count DyckStep.U = n := by simpa [DyckWord.semilength] using w.2
      have heq := w.1.count_U_eq_count_D
      ext <;> dsimp only <;> omega⟩, by
      rw [isAboveDiag_origin_iff]
      intro m _
      rw [← List.map_take, count_false_map_dyckStep, count_true_map_dyckStep]
      exact w.1.count_D_le_count_U m⟩
  left_inv P := by
    apply Subtype.ext; apply LatticePath.ext; dsimp only
    rw [List.map_map]
    have hid : ((fun s ↦ decide (s = DyckStep.U)) ∘
        fun b ↦ if b then DyckStep.U else DyckStep.D) = id := by
      funext b; cases b <;> rfl
    rw [hid, List.map_id]
  right_inv w := by
    apply Subtype.ext; apply DyckWord.ext; dsimp only
    rw [List.map_map]
    have hid : ((fun b ↦ if b then DyckStep.U else DyckStep.D) ∘
        fun s ↦ decide (s = DyckStep.U)) = id := by
      funext s; cases s <;> rfl
    rw [hid, List.map_id]

@[simp, grind =]
theorem northEastDyckPathEquivDyckWord_apply_toList {n : ℕ} (P : NorthEastDyckPath n) :
    (northEastDyckPathEquivDyckWord n P).1.toList =
      P.1.steps.map fun b ↦ if b then DyckStep.U else DyckStep.D := by rfl

@[simp, grind =]
theorem northEastDyckPathEquivDyckWord_symm_apply_steps {n : ℕ}
    (w : {w : DyckWord // w.semilength = n}) :
    ((northEastDyckPathEquivDyckWord n).symm w).1.steps =
      w.1.toList.map fun s ↦ decide (s = DyckStep.U) := by rfl

/-- The number of lattice Dyck paths of size `n` equals the `n`-th Catalan number. -/
theorem card_northEastDyckPath (n : ℕ) :
    Fintype.card (NorthEastDyckPath n) = catalan n := by
  rw [Fintype.card_congr (northEastDyckPathEquivDyckWord n)]
  exact DyckWord.card_dyckWord_semilength_eq_catalan n

end Papers.arxiv_2412_07873
