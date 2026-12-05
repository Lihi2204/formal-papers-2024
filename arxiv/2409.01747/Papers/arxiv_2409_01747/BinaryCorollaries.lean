module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01747.BinaryQuarticCriterion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries for Binary and General 4th-Order Symmetric Tensors

Formalization of Corollaries 2.1--2.5 from Section 2 of `arXiv:2409.01747`, including bounded-entry
specializations, unit-magnitude sign criteria, zero-diagonal consequences, and the strict-inequality
erratum counterexample for Corollary 2.1 (i).

## Main declarations

* `cor21_posSemidef_iff`, `cor21_posDef_iff`: bounded-entry criteria with unit diagonals.
* `cor21_strict_counterexample`: counterexample showing `-1 / 3 ≤ t₁₁₂₂` cannot be sharpened to
  `-1 / 3 < t₁₁₂₂` in Corollary 2.1 (i).
* `cor22_posSemidef_iff`, `cor22_posDef_iff`: specialization to `t₁₁₁₁ = t₂₂₂₂ = t₁₁₂₂ = 1`.
* `cor23_posSemidef_iff`, `cor23_posDef_iff`: `±1`-entry characterization.
* `cro24_part1`, `cro24_part2`, `cro24_part3`: zero-diagonal consequences for 2D symmetric PSD
  tensors.
* `cor25_zero_diag_imp`: extension of zero-diagonal consequences to arbitrary dimension `n`.

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 2:
  - Corollary 2.1 (`\label{cor:21}`, `main.tex:83-112`): `cor21_posSemidef_iff`,
    `cor21_posDef_iff`, `cor21_strict_counterexample`.
  - Corollary 2.2 (`\label{cor:22}`, `main.tex:115-123`): `cor22_posSemidef_iff`,
    `cor22_posDef_iff`.
  - Corollary 2.3 (`\label{cor:23}`, `main.tex:125-144`): `cor23_posSemidef_iff`,
    `cor23_posDef_iff`.
  - Corollary 2.4 (`\label{cro:24}`, `main.tex:146-168`): `cro24_part1`, `cro24_part2`,
    `cro24_part3`.
  - Corollary 2.5 (`\label{cor:25}`, `main.tex:169-173`): `cor25_zero_diag_imp`.

## Formalization Notes

* Corollary 2.1 (i) (`main.tex:85`) writes `-1/3 < t_{1122} ≤ 1`, whereas the proof (`main.tex:97`)
  gives `-1 ≤ 3 t_{1122} ≤ 3` and the boundary `t_{1122} = -1/3` is realized by
  `(1, 0, -1/3, 0, 1)` (`cor21_strict_counterexample`).
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor

/-! ### Bounded-Entry Criteria (`cor:21`--`cor:23`) -/

section BoundedBinaryCorollaries

private lemma abs_le_sqrt_iff {a b : ℝ} (hb : 0 ≤ b) : |a| ≤ Real.sqrt b ↔ a ^ 2 ≤ b := by
  constructor
  · intro h
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ (Real.sqrt b) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) h 2
      _ = b := Real.sq_sqrt hb
  · intro h
    rw [← Real.sqrt_sq_eq_abs a]
    exact Real.sqrt_le_sqrt h

/-- Repaired positive-semidefiniteness criterion for unit-diagonal symmetric binary quartics with
entries bounded by `1` in magnitude (`cor:21` (i)). -/
theorem cor21_posSemidef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| ≤ 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1) :
    T.IsPosSemidef ↔
      -(1 / 3 : ℝ) ≤ T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] ≤ 1 ∧
      (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * T ![0, 0, 1, 1] + 2 ∧
      27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
        T ![0, 0, 1, 1] ^ 3 - T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 ≤
        (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3 := by
  have ha_pos : 0 < T ![0, 0, 0, 0] := by linarith only [ha]
  have he_pos : 0 < T ![1, 1, 1, 1] := by linarith only [he]
  have hc_le : T ![0, 0, 1, 1] ≤ 1 := (abs_le.mp (hentries ![0, 0, 1, 1])).2
  rw [lem21_posSemidef_iff hT ha_pos he_pos, lem21PosSemidefCond_def, quarticEta_def,
    quarticChi_def, ha, he]
  simp only [mul_one, one_mul, Real.sqrt_one, one_pow]
  constructor
  · rintro ⟨hdisc, hsub, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · have hc_lb : -(1 / 3 : ℝ) ≤ T ![0, 0, 1, 1] := by linarith only [h1]
      have h6q : 0 ≤ 6 * T ![0, 0, 1, 1] + 2 := by linarith only [hc_lb]
      exact ⟨hc_lb, hc_le, (abs_le_sqrt_iff h6q).mp hsub, by linarith only [hdisc]⟩
    · linarith only [hc_le, h1]
  · rintro ⟨hc_lb, hc_le', hsub, hdisc⟩
    have h6q : 0 ≤ 6 * T ![0, 0, 1, 1] + 2 := by linarith only [hc_lb]
    exact ⟨by linarith only [hdisc], (abs_le_sqrt_iff h6q).mpr hsub,
      Or.inl ⟨by linarith only [hc_lb], by linarith only [hc_le']⟩⟩

/-- Counterexample `(1, 0, -1 / 3, 0, 1)` showing the strict bound `-1 / 3 < t₁₁₂₂` stated in
`cor:21` (i) fails for positive semidefiniteness. -/
theorem cor21_strict_counterexample :
    ∃ T : CubicTensor 4 2 ℝ,
      T.IsSymmetric ∧ (∀ idx, |T idx| ≤ 1) ∧ T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 1 ∧
        T.IsPosSemidef ∧ ¬ (-(1 / 3 : ℝ) < T ![0, 0, 1, 1]) := by
  have hT : (symmBinaryQuarticTensor (1 : ℝ) 0 (-(1 / 3)) 0 1).IsSymmetric :=
    symmBinaryQuarticTensor_isSymmetric 1 0 (-(1 / 3)) 0 1
  have hent := symmBinaryQuarticTensor_entries (1 : ℝ) 0 (-(1 / 3)) 0 1
  refine ⟨symmBinaryQuarticTensor 1 0 (-(1 / 3)) 0 1, hT, fun idx ↦ ?_, hent.1, hent.2.2.2.2,
    fun x ↦ ?_, ?_⟩
  · have hidx : idx = ![idx 0, idx 1, idx 2, idx 3] :=
      funext fun k ↦ by fin_cases k <;> rfl
    rw [hidx]
    generalize idx 0 = i₀
    generalize idx 1 = i₁
    generalize idx 2 = i₂
    generalize idx 3 = i₃
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      first
      | (rw [show symmBinaryQuarticTensor (1 : ℝ) 0 (-(1 / 3)) 0 1 _ = 1 from rfl]; norm_num)
      | (rw [show symmBinaryQuarticTensor (1 : ℝ) 0 (-(1 / 3)) 0 1 _ = 0 from rfl]; norm_num)
      | (rw [show symmBinaryQuarticTensor (1 : ℝ) 0 (-(1 / 3)) 0 1 _ = -(1 / 3) from rfl];
          norm_num)
  · rw [isSymm4_homogForm_two hT, hent.1, hent.2.1, hent.2.2.1, hent.2.2.2.1, hent.2.2.2.2]
    have hid : 1 * x 0 ^ 4 + 4 * 0 * x 0 ^ 3 * x 1 + 6 * -(1 / 3) * x 0 ^ 2 * x 1 ^ 2 +
        4 * 0 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 = (x 0 ^ 2 - x 1 ^ 2) ^ 2 := by ring
    rw [hid]
    exact sq_nonneg _
  · rw [hent.2.2.1]
    norm_num

/-- Positive-definiteness criterion for unit-diagonal symmetric binary quartics with entries
bounded by `1` in magnitude (`cor:21` (ii)). -/
theorem cor21_posDef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| ≤ 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1) :
    T.IsPosDef ↔
      ((1 / 3 : ℝ) ≤ T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] < 1 ∧
        2 * T ![0, 0, 0, 1] ^ 2 + 1 = 3 * T ![0, 0, 1, 1] ∧
        T ![0, 0, 0, 1] = T ![0, 1, 1, 1]) ∨
      (-(1 / 3 : ℝ) < T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] ≤ 1 ∧
        (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * T ![0, 0, 1, 1] + 2 ∧
        27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
          T ![0, 0, 1, 1] ^ 3 - T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 <
          (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3) := by
  have ha_pos : 0 < T ![0, 0, 0, 0] := by linarith only [ha]
  have he_pos : 0 < T ![1, 1, 1, 1] := by linarith only [he]
  have hc_le : T ![0, 0, 1, 1] ≤ 1 := (abs_le.mp (hentries ![0, 0, 1, 1])).2
  rw [lem21_posDef_iff hT ha_pos he_pos, lem21PosDefCond_def, quarticEta_def, quarticChi_def,
    ha, he]
  simp only [mul_one, one_mul, Real.sqrt_one, one_pow]
  constructor
  · rintro (⟨_, hbd, hbc, hlt⟩ | ⟨hdisc, hsub, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
    · exact Or.inl ⟨by nlinarith only [hbc, sq_nonneg (T ![0, 0, 0, 1])], by linarith only [hlt],
        hbc, hbd⟩
    · have hc_lb : -(1 / 3 : ℝ) < T ![0, 0, 1, 1] := by linarith only [h1]
      have h6q : 0 ≤ 6 * T ![0, 0, 1, 1] + 2 := by linarith only [hc_lb]
      exact Or.inr ⟨hc_lb, hc_le, (abs_le_sqrt_iff h6q).mp hsub, by linarith only [hdisc]⟩
    · linarith only [hc_le, h1]
  · rintro (⟨_, hc_lt, hbc, hbd⟩ | ⟨hc_lb, hc_le', hsub, hdisc⟩)
    · refine Or.inl ⟨?_, hbd, hbc, by linarith only [hc_lt]⟩
      have hb2 : T ![0, 0, 0, 1] ^ 2 = (3 * T ![0, 0, 1, 1] - 1) / 2 := by linarith only [hbc]
      rw [← hbd]
      calc (1 - 4 * T ![0, 0, 0, 1] * T ![0, 0, 0, 1] + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
            27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 0, 0, 1] -
              T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2
          = (1 - 4 * T ![0, 0, 0, 1] ^ 2 + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
              27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] ^ 2 * T ![0, 0, 1, 1] -
                T ![0, 0, 1, 1] ^ 3 - 2 * T ![0, 0, 0, 1] ^ 2) ^ 2 := by ring
        _ = 0 := by rw [hb2]; ring
    · have h6q : 0 ≤ 6 * T ![0, 0, 1, 1] + 2 := by linarith only [hc_lb]
      exact Or.inr ⟨by linarith only [hdisc], (abs_le_sqrt_iff h6q).mpr hsub,
        Or.inl ⟨by linarith only [hc_lb], by linarith only [hc_le']⟩⟩

/-- Positive-semidefiniteness criterion when `t₁₁₁₁ = t₂₂₂₂ = t₁₁₂₂ = 1` and all entries satisfy
`|t_{ijkl}| ≤ 1` (`cor:22` (i)). -/
theorem cor22_posSemidef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| ≤ 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1)
    (hc : T ![0, 0, 1, 1] = 1) :
    T.IsPosSemidef ↔
      27 * (T ![0, 1, 1, 1] - T ![0, 0, 0, 1]) ^ 4 ≤
        64 * (1 - T ![0, 0, 0, 1] * T ![0, 1, 1, 1]) ^ 3 := by
  have hb := abs_le.mp (hentries ![0, 0, 0, 1])
  have hd := abs_le.mp (hentries ![0, 1, 1, 1])
  have hsub_le : (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * (1 : ℝ) + 2 := by
    nlinarith only [hb.1, hb.2, hd.1, hd.2]
  have hid1 : 27 * (1 + 2 * T ![0, 0, 0, 1] * 1 * T ![0, 1, 1, 1] - 1 ^ 3 -
      T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 =
      27 * (T ![0, 1, 1, 1] - T ![0, 0, 0, 1]) ^ 4 := by ring
  have hid2 : (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * (1 : ℝ) ^ 2) ^ 3 =
      64 * (1 - T ![0, 0, 0, 1] * T ![0, 1, 1, 1]) ^ 3 := by ring
  rw [cor21_posSemidef_iff hT hentries ha he, hc, hid1, hid2]
  constructor
  · intro h
    exact h.2.2.2
  · intro h
    exact ⟨by norm_num, le_rfl, hsub_le, h⟩

/-- Positive-definiteness criterion when `t₁₁₁₁ = t₂₂₂₂ = t₁₁₂₂ = 1` and all entries satisfy
`|t_{ijkl}| ≤ 1` (`cor:22` (ii)). -/
theorem cor22_posDef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| ≤ 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1)
    (hc : T ![0, 0, 1, 1] = 1) :
    T.IsPosDef ↔
      27 * (T ![0, 1, 1, 1] - T ![0, 0, 0, 1]) ^ 4 <
        64 * (1 - T ![0, 0, 0, 1] * T ![0, 1, 1, 1]) ^ 3 := by
  have hb := abs_le.mp (hentries ![0, 0, 0, 1])
  have hd := abs_le.mp (hentries ![0, 1, 1, 1])
  have hsub_le : (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * (1 : ℝ) + 2 := by
    nlinarith only [hb.1, hb.2, hd.1, hd.2]
  have hid1 : 27 * (1 + 2 * T ![0, 0, 0, 1] * 1 * T ![0, 1, 1, 1] - 1 ^ 3 -
      T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 =
      27 * (T ![0, 1, 1, 1] - T ![0, 0, 0, 1]) ^ 4 := by ring
  have hid2 : (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * (1 : ℝ) ^ 2) ^ 3 =
      64 * (1 - T ![0, 0, 0, 1] * T ![0, 1, 1, 1]) ^ 3 := by ring
  rw [cor21_posDef_iff hT hentries ha he, hc, hid1, hid2]
  constructor
  · rintro (⟨_, hlt, _⟩ | ⟨_, _, _, h⟩)
    · exact absurd hlt (lt_irrefl 1)
    · exact h
  · intro h
    exact Or.inr ⟨by norm_num, le_rfl, hsub_le, h⟩

/-- Positive-semidefiniteness criterion for unit-diagonal symmetric binary quartics whose entries
all have absolute value `1` (`cor:23` (i)). -/
theorem cor23_posSemidef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| = 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1) :
    T.IsPosSemidef ↔ T ![0, 0, 1, 1] = 1 := by
  have hent_le : ∀ idx, |T idx| ≤ 1 := fun idx ↦ (hentries idx).le
  have hb_pm : T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 1] = -1 :=
    (abs_eq zero_le_one).mp (hentries ![0, 0, 0, 1])
  have hc_pm : T ![0, 0, 1, 1] = 1 ∨ T ![0, 0, 1, 1] = -1 :=
    (abs_eq zero_le_one).mp (hentries ![0, 0, 1, 1])
  have hd_pm : T ![0, 1, 1, 1] = 1 ∨ T ![0, 1, 1, 1] = -1 :=
    (abs_eq zero_le_one).mp (hentries ![0, 1, 1, 1])
  constructor
  · intro hpsd
    have hc_lb := ((cor21_posSemidef_iff hT hent_le ha he).mp hpsd).1
    rcases hc_pm with hc | hc
    · exact hc
    · linarith only [hc_lb, hc]
  · intro hc
    rw [cor22_posSemidef_iff hT hent_le ha he hc]
    rcases hb_pm with hb | hb <;> rcases hd_pm with hd | hd <;> rw [hb, hd] <;> norm_num

/-- Positive-definiteness criterion for unit-diagonal symmetric binary quartics whose entries all
have absolute value `1` (`cor:23` (ii)). -/
theorem cor23_posDef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hentries : ∀ idx, |T idx| = 1) (ha : T ![0, 0, 0, 0] = 1) (he : T ![1, 1, 1, 1] = 1) :
    T.IsPosDef ↔ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1 := by
  have hent_le : ∀ idx, |T idx| ≤ 1 := fun idx ↦ (hentries idx).le
  have hb_pm : T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 1] = -1 :=
    (abs_eq zero_le_one).mp (hentries ![0, 0, 0, 1])
  have hd_pm : T ![0, 1, 1, 1] = 1 ∨ T ![0, 1, 1, 1] = -1 :=
    (abs_eq zero_le_one).mp (hentries ![0, 1, 1, 1])
  constructor
  · intro hpd
    have hc : T ![0, 0, 1, 1] = 1 :=
      (cor23_posSemidef_iff hT hentries ha he).mp (hpd.isPosSemidef (by norm_num))
    have hlt := (cor22_posDef_iff hT hent_le ha he hc).mp hpd
    refine ⟨hc, ?_⟩
    rcases hb_pm with hb | hb <;> rcases hd_pm with hd | hd
    · rw [hb, hd] at hlt; norm_num at hlt
    · rw [hb, hd]; norm_num
    · rw [hb, hd]; norm_num
    · rw [hb, hd] at hlt; norm_num at hlt
  · rintro ⟨hc, hbd⟩
    rw [cor22_posDef_iff hT hent_le ha he hc]
    rcases hb_pm with hb | hb <;> rcases hd_pm with hd | hd
    · rw [hb, hd] at hbd; norm_num at hbd
    · rw [hb, hd]; norm_num
    · rw [hb, hd]; norm_num
    · rw [hb, hd] at hbd; norm_num at hbd

end BoundedBinaryCorollaries

/-! ### Zero-Diagonal Consequences (`cro:24`--`cor:25`) -/

section ZeroDiagonalCorollaries

/-- First zero-diagonal consequence (`cro:24` (1)): if `T` is symmetric PSD with `t₁₁₁₁ = 0` and
`0 < t₂₂₂₂`, then `t₁₁₁₂ = 0` and `0 ≤ t₁₁₂₂`. -/
theorem cro24_part1 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (hpsd : T.IsPosSemidef)
    (ha : T ![0, 0, 0, 0] = 0) (he : 0 < T ![1, 1, 1, 1]) :
    T ![0, 0, 0, 1] = 0 ∧ 0 ≤ T ![0, 0, 1, 1] := by
  have hcond := isPosSemidef_imp_lem21PosSemidefCond hT hpsd
  rw [lem21PosSemidefCond_def, ha] at hcond
  simp only [Real.sqrt_zero, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, neg_zero] at hcond
  rcases hcond with ⟨_, h1, h2⟩
  have hsqrt_pos : 0 < Real.sqrt (T ![1, 1, 1, 1]) := Real.sqrt_pos.mpr he
  have hmul0 : T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) = 0 := abs_nonpos_iff.mp h1
  have hb0 : T ![0, 0, 0, 1] = 0 := (mul_eq_zero.mp hmul0).resolve_right hsqrt_pos.ne'
  refine ⟨hb0, ?_⟩
  rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith only [h3]

/-- Second zero-diagonal consequence (`cro:24` (2)): if `T` is symmetric PSD with `t₂₂₂₂ = 0` and
`0 < t₁₁₁₁`, then `t₁₂₂₂ = 0` and `0 ≤ t₁₁₂₂`. -/
theorem cro24_part2 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (hpsd : T.IsPosSemidef)
    (he : T ![1, 1, 1, 1] = 0) (ha : 0 < T ![0, 0, 0, 0]) :
    T ![0, 1, 1, 1] = 0 ∧ 0 ≤ T ![0, 0, 1, 1] := by
  have hcond := isPosSemidef_imp_lem21PosSemidefCond hT hpsd
  rw [lem21PosSemidefCond_def, he] at hcond
  simp only [Real.sqrt_zero, mul_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, neg_zero, abs_neg] at hcond
  rcases hcond with ⟨_, h1, h2⟩
  have hsqrt_pos : 0 < Real.sqrt (T ![0, 0, 0, 0]) := Real.sqrt_pos.mpr ha
  have hmul0 : T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) = 0 := abs_nonpos_iff.mp h1
  have hd0 : T ![0, 1, 1, 1] = 0 := (mul_eq_zero.mp hmul0).resolve_right hsqrt_pos.ne'
  refine ⟨hd0, ?_⟩
  rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith only [h3]

/-- Third zero-diagonal consequence (`cro:24` (3)): if `T` is symmetric PSD with `t₁₁₁₁ = 0` and
`t₂₂₂₂ = 0`, then `t₁₁₁₂ = 0`, `t₁₂₂₂ = 0`, and `0 ≤ t₁₁₂₂`. -/
theorem cro24_part3 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (hpsd : T.IsPosSemidef)
    (he : T ![1, 1, 1, 1] = 0) (ha : T ![0, 0, 0, 0] = 0) :
    T ![0, 0, 0, 1] = 0 ∧ T ![0, 1, 1, 1] = 0 ∧ 0 ≤ T ![0, 0, 1, 1] := by
  have hb := (lem21_posSemidef_boundary_iff hT (Or.inl ha)).mp hpsd
  exact ⟨hb.2.2.1 ha, hb.2.2.2.1 he, hb.2.2.2.2.1⟩

/-- General-dimension zero-diagonal consequence (`cor:25`): for a 4th-order `n`-dimensional
symmetric PSD tensor, `t_{iiii} = 0` implies `t_{iiij} = 0` and `0 ≤ t_{iijj}` for all `i, j`. -/
theorem cor25_zero_diag_imp {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric)
    (hpsd : T.IsPosSemidef) (i j : Fin n) (hdiag : T ![i, i, i, i] = 0) :
    T ![i, i, i, j] = 0 ∧ 0 ≤ T ![i, i, j, j] := by
  let S : CubicTensor 4 2 ℝ := T.principalSubtensor ![i, j]
  have hS_symm : S.IsSymmetric := hT.principalSubtensor ![i, j]
  have hS_psd : S.IsPosSemidef := hpsd.principalSubtensor ![i, j]
  have hS0000 : S ![0, 0, 0, 0] = 0 := by
    change T.principalSubtensor ![i, j] ![0, 0, 0, 0] = 0
    rw [principalSubtensor_apply, show ![i, j] ∘ ![0, 0, 0, 0] = ![i, i, i, i] from
      funext fun k ↦ by fin_cases k <;> rfl]
    exact hdiag
  have hS0001 : S ![0, 0, 0, 1] = T ![i, i, i, j] := by
    change T.principalSubtensor ![i, j] ![0, 0, 0, 1] = T ![i, i, i, j]
    rw [principalSubtensor_apply, show ![i, j] ∘ ![0, 0, 0, 1] = ![i, i, i, j] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have hS0011 : S ![0, 0, 1, 1] = T ![i, i, j, j] := by
    change T.principalSubtensor ![i, j] ![0, 0, 1, 1] = T ![i, i, j, j]
    rw [principalSubtensor_apply, show ![i, j] ∘ ![0, 0, 1, 1] = ![i, i, j, j] from
      funext fun k ↦ by fin_cases k <;> rfl]
  have hS1111_nn : 0 ≤ S ![1, 1, 1, 1] := by
    rw [← const_one_fin4_two_eq]
    exact hS_psd.diag_nonneg 1
  rw [← hS0001, ← hS0011]
  rcases eq_or_lt_of_le hS1111_nn with h1111_eq | h1111_pos
  · have h3 := cro24_part3 hS_symm hS_psd h1111_eq.symm hS0000
    exact ⟨h3.1, h3.2.2⟩
  · exact cro24_part1 hS_symm hS_psd hS0000 h1111_pos

end ZeroDiagonalCorollaries

end Papers.arxiv_2409_01747
