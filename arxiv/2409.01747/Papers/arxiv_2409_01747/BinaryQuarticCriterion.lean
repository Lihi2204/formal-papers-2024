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

public import Papers.arxiv_2409_01747.BinaryQuarticNormalized

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Quartic Positive Definiteness Criterion (`lem:21`)

Repaired positive-definiteness and positive-semidefiniteness equivalences for 4th-order
2-dimensional symmetric tensors (`lem:21`, `main.tex:65-82`), unconditional forward necessity,
degenerate diagonal boundary characterization, and zero-diagonal counterexamples.

## Main declarations

* `lem21_posDef_iff`, `lem21_posSemidef_iff`: repaired `lem:21` equivalences requiring
  `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`.
* `lem21_posSemidef_boundary_iff`: unconditional boundary characterization when
  `T ![0, 0, 0, 0] = 0 ∨ T ![1, 1, 1, 1] = 0`.
* `isPosSemidef_imp_lem21PosSemidefCond`: unconditional necessity of `Lem21PosSemidefCond`.
* `lem21_posDef_zero_diag_counterexample`, `lem21_posSemidef_zero_diag_counterexample`: exact
  counterexamples `(0, 1, 1, -1, 0)` and `(0, 0, 0, 1, 1)` to the unguarded `lem:21` claims.

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 2:
  - Lemma 2.1 (`\label{lem:21}`, `main.tex:65-82`): `lem21_posDef_iff`, `lem21_posSemidef_iff`.

## Formalization Notes

* `lem:21` (`main.tex:65-82`) omits `t_{1111} > 0` and `t_{2222} > 0` for sufficiency in both
  parts (`lem21_posDef_zero_diag_counterexample` at `(0, 1, 1, -1, 0)` and
  `lem21_posSemidef_zero_diag_counterexample` at `(0, 0, 0, 1, 1)`).
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor Polynomial

/-! ### Repaired `lem:21` Equivalences via Diagonal Rescaling -/

section Lemma21

private lemma abs_le_sqrt_iff {a b : ℝ} (hb : 0 ≤ b) : |a| ≤ Real.sqrt b ↔ a ^ 2 ≤ b := by
  constructor
  · intro h
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ (Real.sqrt b) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) h 2
      _ = b := Real.sq_sqrt hb
  · intro h
    rw [← Real.sqrt_sq_eq_abs a]
    exact Real.sqrt_le_sqrt h

private lemma quartic_scale_identities (T : CubicTensor 4 2 ℝ)
    (ha : 0 < T ![0, 0, 0, 0]) (he : 0 < T ![1, 1, 1, 1]) :
    let a := T ![0, 0, 0, 0]
    let b := T ![0, 0, 0, 1]
    let c := T ![0, 0, 1, 1]
    let d := T ![0, 1, 1, 1]
    let e := T ![1, 1, 1, 1]
    let α := Real.sqrt (Real.sqrt a)
    let β := Real.sqrt (Real.sqrt e)
    let p := b / (α ^ 3 * β)
    let q := c / (α ^ 2 * β ^ 2)
    let r := d / (α * β ^ 3)
    0 < α ∧ 0 < β ∧
    a * Real.sqrt (a * e) = α ^ 6 * β ^ 2 ∧
    Real.sqrt (a * e) = α ^ 2 * β ^ 2 ∧
    b * Real.sqrt e = α ^ 3 * β ^ 3 * p ∧
    d * Real.sqrt a = α ^ 3 * β ^ 3 * r ∧
    a * c = α ^ 6 * β ^ 2 * q ∧
    c = α ^ 2 * β ^ 2 * q ∧
    b ^ 2 = α ^ 6 * β ^ 2 * p ^ 2 ∧
    quarticEta T ^ 3 - 27 * quarticChi T ^ 2 =
      (α ^ 12 * β ^ 12) * (normEta p q r ^ 3 - 27 * normChi p q r ^ 2) ∧
    b * Real.sqrt e - d * Real.sqrt a = α ^ 3 * β ^ 3 * (p - r) ∧
    b * Real.sqrt e + d * Real.sqrt a = α ^ 3 * β ^ 3 * (p + r) ∧
    6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3) = (α ^ 6 * β ^ 6) * (6 * q + 2) ∧
    6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3) = (α ^ 6 * β ^ 6) * (6 * q - 2) ∧
    (∀ y : ℝ, (quarticPoly a (4 * b) (6 * c) (4 * d) e).eval (y * β / α) =
      β ^ 4 * (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).eval y) ∧
    (∀ x : ℝ, (quarticPoly a (4 * b) (6 * c) (4 * d) e).eval x =
      β ^ 4 * (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).eval (x * α / β)) := by
  intro a b c d e α β p q r
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr he)
  have hα2 : α ^ 2 = Real.sqrt a := Real.sq_sqrt (Real.sqrt_nonneg a)
  have hβ2 : β ^ 2 = Real.sqrt e := Real.sq_sqrt (Real.sqrt_nonneg e)
  have hα4 : α ^ 4 = a := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = (Real.sqrt a) ^ 2 := by rw [hα2]
      _ = a := Real.sq_sqrt ha.le
  have hβ4 : β ^ 4 = e := by
    calc β ^ 4 = (β ^ 2) ^ 2 := by ring
      _ = (Real.sqrt e) ^ 2 := by rw [hβ2]
      _ = e := Real.sq_sqrt he.le
  have hαβ2 : Real.sqrt (a * e) = α ^ 2 * β ^ 2 := by
    rw [Real.sqrt_mul ha.le, hα2, hβ2]
  have hb_eq : b = α ^ 3 * β * p := by simp only [p]; field_simp [hα_pos.ne', hβ_pos.ne']
  have hc_eq : c = α ^ 2 * β ^ 2 * q := by simp only [q]; field_simp [hα_pos.ne', hβ_pos.ne']
  have hd_eq : d = α * β ^ 3 * r := by simp only [r]; field_simp [hα_pos.ne', hβ_pos.ne']
  have h_ae3 : Real.sqrt ((a * e) ^ 3) = α ^ 6 * β ^ 6 := by
    rw [← hα4, ← hβ4]
    calc Real.sqrt ((α ^ 4 * β ^ 4) ^ 3) = Real.sqrt ((α ^ 6 * β ^ 6) ^ 2) := by ring_nf
      _ = α ^ 6 * β ^ 6 := Real.sqrt_sq (by positivity)
  have heta : quarticEta T = α ^ 4 * β ^ 4 * normEta p q r := by
    rw [quarticEta_def]
    change a * e - 4 * b * d + 3 * c ^ 2 = α ^ 4 * β ^ 4 * (1 - 4 * p * r + 3 * q ^ 2)
    rw [← hα4, ← hβ4, hb_eq, hc_eq, hd_eq]
    ring
  have hchi : quarticChi T = α ^ 6 * β ^ 6 * normChi p q r := by
    rw [quarticChi_def]
    change a * c * e + 2 * b * c * d - c ^ 3 - a * d ^ 2 - b ^ 2 * e =
      α ^ 6 * β ^ 6 * (q + 2 * p * q * r - q ^ 3 - r ^ 2 - p ^ 2)
    rw [← hα4, ← hβ4, hb_eq, hc_eq, hd_eq]
    ring
  refine ⟨hα_pos, hβ_pos, ?_, hαβ2, ?_, ?_, ?_, hc_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hαβ2, ← hα4]; ring
  · rw [← hβ2, hb_eq]; ring
  · rw [← hα2, hd_eq]; ring
  · rw [← hα4, hc_eq]; ring
  · rw [hb_eq]; ring
  · rw [heta, hchi]; ring
  · rw [← hα2, ← hβ2, hb_eq, hd_eq]; ring
  · rw [← hα2, ← hβ2, hb_eq, hd_eq]; ring
  · rw [h_ae3, ← hα4, ← hβ4, hc_eq]; ring
  · rw [h_ae3, ← hα4, ← hβ4, hc_eq]; ring
  · intro y
    simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hα4, ← hβ4, hb_eq, hc_eq, hd_eq]
    field_simp [hα_pos.ne']
  · intro x
    simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hα4, ← hβ4, hb_eq, hc_eq, hd_eq]
    field_simp [hβ_pos.ne']

/-- Repaired positive-definiteness criterion of `lem:21` (`main.tex:65-73`) under the required
positive diagonal entries `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`. -/
theorem lem21_posDef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (ha : 0 < T ![0, 0, 0, 0]) (he : 0 < T ![1, 1, 1, 1]) :
    T.IsPosDef ↔ Lem21PosDefCond T := by
  set α := Real.sqrt (Real.sqrt (T ![0, 0, 0, 0]))
  set β := Real.sqrt (Real.sqrt (T ![1, 1, 1, 1]))
  set p := T ![0, 0, 0, 1] / (α ^ 3 * β)
  set q := T ![0, 0, 1, 1] / (α ^ 2 * β ^ 2)
  set r := T ![0, 1, 1, 1] / (α * β ^ 3)
  obtain ⟨hα_pos, hβ_pos, ha_ae, hae, hbe, hda, hac, hc_eq, hb2, hdisc, hsub, hadd, hrad1, hrad2,
    hev1, hev2⟩ := quartic_scale_identities T ha he
  have hpos_iff : T.IsPosDef ↔ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsPosRealPoly := by
    rw [isPosDef_two_iff_isPosRealPoly hT]
    refine ⟨fun ⟨_, hP⟩ ↦ isPosRealPoly_iff.mpr fun y ↦ ?_,
      fun hP ↦ ⟨ha, isPosRealPoly_iff.mpr fun x ↦ ?_⟩⟩
    · have hpos := isPosRealPoly_iff.mp hP (y * β / α)
      rw [hev1 y] at hpos
      exact (mul_pos_iff_of_pos_left (pow_pos hβ_pos 4)).mp hpos
    · rw [hev2 x]
      exact mul_pos (pow_pos hβ_pos 4) (isPosRealPoly_iff.mp hP _)
  rw [hpos_iff, ← normPd_iff_isPosRealPoly p q r, lem21PosDefCond_def]
  change NormPd p q r ↔ _
  have hpow12 : 0 < α ^ 12 * β ^ 12 := by positivity
  have hpow6 : 0 ≤ α ^ 6 * β ^ 6 := by positivity
  have hpow62 : 0 < α ^ 6 * β ^ 2 := by positivity
  have hpow22 : 0 < α ^ 2 * β ^ 2 := by positivity
  have hpow3 : 0 < α ^ 3 * β ^ 3 := by positivity
  have hdisc0 : quarticEta T ^ 3 - 27 * quarticChi T ^ 2 = 0 ↔
      normEta p q r ^ 3 - 27 * normChi p q r ^ 2 = 0 := by
    rw [hdisc, mul_eq_zero, or_iff_right hpow12.ne']
  have hdisc_pos : 0 < quarticEta T ^ 3 - 27 * quarticChi T ^ 2 ↔
      0 < normEta p q r ^ 3 - 27 * normChi p q r ^ 2 := by
    rw [hdisc, mul_pos_iff_of_pos_left hpow12]
  change (normEta p q r ^ 3 - 27 * normChi p q r ^ 2 = 0 ∧ p = r ∧ 2 * p ^ 2 + 1 = 3 * q ∧
      3 * q < 3) ∨
    (0 < normEta p q r ^ 3 - 27 * normChi p q r ^ 2 ∧ (p - r) ^ 2 ≤ 6 * q + 2 ∧
      ((-1 < 3 * q ∧ 3 * q ≤ 3) ∨ (1 < q ∧ (p + r) ^ 2 ≤ 6 * q - 2))) ↔ _
  constructor
  · rintro (⟨hd0, hpr, hpq, hlt⟩ | ⟨hd0, hpr, hbr⟩)
    · refine Or.inl ⟨hdisc0.mpr hd0, ?_, ?_, ?_⟩
      · rw [hbe, hda]
        change α ^ 3 * β ^ 3 * p = α ^ 3 * β ^ 3 * r
        rw [hpr]
      · rw [hb2, ha_ae]
        rw [show 3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] =
            3 * (T ![0, 0, 0, 0] * T ![0, 0, 1, 1]) by ring, hac]
        linear_combination α ^ 6 * β ^ 2 * hpq
      · rw [show 3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] =
            3 * (T ![0, 0, 0, 0] * T ![0, 0, 1, 1]) by ring, hac]
        rw [show 3 * T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) =
            3 * (T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) by ring,
          ha_ae]
        have : 3 * q < 3 := by linarith only [hlt]
        have hlt' := mul_lt_mul_of_pos_left this hpow62
        linarith only [hlt']
    · have h6q : 0 ≤ 6 * q + 2 := by
        rcases hbr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [h1]
      refine Or.inr ⟨hdisc_pos.mpr hd0, ?_, ?_⟩
      · rw [hsub, hrad1, abs_le_sqrt_iff (mul_nonneg hpow6 h6q)]
        have hsq : α ^ 6 * β ^ 6 * (p - r) ^ 2 ≤ α ^ 6 * β ^ 6 * (6 * q + 2) :=
          mul_le_mul_of_nonneg_left hpr hpow6
        linarith only [hsq]
      · rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hae, hc_eq]
          refine Or.inl ⟨?_, ?_⟩
          · have : α ^ 2 * β ^ 2 * (-1) < α ^ 2 * β ^ 2 * (3 * q) :=
              mul_lt_mul_of_pos_left h1 hpow22
            linarith only [this]
          · have : α ^ 2 * β ^ 2 * (3 * q) ≤ α ^ 2 * β ^ 2 * 3 :=
              mul_le_mul_of_nonneg_left h2 hpow22.le
            linarith only [this]
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hae, hc_eq]
            have : α ^ 2 * β ^ 2 * 1 < α ^ 2 * β ^ 2 * q := mul_lt_mul_of_pos_left h1 hpow22
            linarith only [this]
          · rw [hadd, hrad2, abs_le_sqrt_iff (mul_nonneg hpow6 (by linarith only [h1]))]
            have hsq : α ^ 6 * β ^ 6 * (p + r) ^ 2 ≤ α ^ 6 * β ^ 6 * (6 * q - 2) :=
              mul_le_mul_of_nonneg_left h2 hpow6
            linarith only [hsq]
  · rintro (⟨hd0, hpr, hpq, hlt⟩ | ⟨hd0, hpr, hbr⟩)
    · refine Or.inl ⟨hdisc0.mp hd0, ?_, ?_, ?_⟩
      · have h0 : α ^ 3 * β ^ 3 * (p - r) = 0 := by linarith only [hsub, hpr]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpow3.ne')
      · rw [hb2, ha_ae] at hpq
        rw [show 3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] =
            3 * (T ![0, 0, 0, 0] * T ![0, 0, 1, 1]) by ring, hac] at hpq
        have hfac : α ^ 6 * β ^ 2 * (2 * p ^ 2 + 1 - 3 * q) = 0 := by linarith only [hpq]
        have := (mul_eq_zero.mp hfac).resolve_left hpow62.ne'
        linarith only [this]
      · rw [show 3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] =
            3 * (T ![0, 0, 0, 0] * T ![0, 0, 1, 1]) by ring, hac] at hlt
        rw [show 3 * T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) =
            3 * (T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) by ring,
          ha_ae] at hlt
        have hlt' : (3 * q) * (α ^ 6 * β ^ 2) < 3 * (α ^ 6 * β ^ 2) := by linarith only [hlt]
        exact (mul_lt_mul_iff_left₀ hpow62).mp hlt'
    · have h6q : 0 ≤ 6 * q + 2 := by
        rcases hbr with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hae, hc_eq] at h1
          have hsc : (-1) * (α ^ 2 * β ^ 2) < (3 * q) * (α ^ 2 * β ^ 2) := by linarith only [h1]
          have := (mul_lt_mul_iff_left₀ hpow22).mp hsc
          linarith only [this]
        · rw [hae, hc_eq] at h1
          have hsc : 1 * (α ^ 2 * β ^ 2) < q * (α ^ 2 * β ^ 2) := by linarith only [h1]
          have := (mul_lt_mul_iff_left₀ hpow22).mp hsc
          linarith only [this]
      refine Or.inr ⟨hdisc_pos.mp hd0, ?_, ?_⟩
      · rw [hsub, hrad1, abs_le_sqrt_iff (mul_nonneg hpow6 h6q)] at hpr
        have hsc : (p - r) ^ 2 * (α ^ 6 * β ^ 6) ≤ (6 * q + 2) * (α ^ 6 * β ^ 6) := by
          linarith only [hpr]
        exact (mul_le_mul_iff_left₀ (by positivity : 0 < α ^ 6 * β ^ 6)).mp hsc
      · rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hae, hc_eq] at h1 h2
          refine Or.inl ⟨?_, ?_⟩
          · exact (mul_lt_mul_iff_left₀ hpow22).mp
              (show (-1) * (α ^ 2 * β ^ 2) < (3 * q) * (α ^ 2 * β ^ 2) by linarith only [h1])
          · exact (mul_le_mul_iff_left₀ hpow22).mp
              (show (3 * q) * (α ^ 2 * β ^ 2) ≤ 3 * (α ^ 2 * β ^ 2) by linarith only [h2])
        · have hq1 : 1 < q := by
            rw [hae, hc_eq] at h1
            exact (mul_lt_mul_iff_left₀ hpow22).mp
              (show 1 * (α ^ 2 * β ^ 2) < q * (α ^ 2 * β ^ 2) by linarith only [h1])
          refine Or.inr ⟨hq1, ?_⟩
          rw [hadd, hrad2, abs_le_sqrt_iff (mul_nonneg hpow6 (by linarith only [hq1]))] at h2
          have hsc : (p + r) ^ 2 * (α ^ 6 * β ^ 6) ≤ (6 * q - 2) * (α ^ 6 * β ^ 6) := by
            linarith only [h2]
          exact (mul_le_mul_iff_left₀ (by positivity : 0 < α ^ 6 * β ^ 6)).mp hsc

/-- Repaired positive-semidefiniteness criterion of `lem:21` (`main.tex:74-82`) under
`0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`. -/
theorem lem21_posSemidef_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (ha : 0 < T ![0, 0, 0, 0]) (he : 0 < T ![1, 1, 1, 1]) :
    T.IsPosSemidef ↔ Lem21PosSemidefCond T := by
  set α := Real.sqrt (Real.sqrt (T ![0, 0, 0, 0]))
  set β := Real.sqrt (Real.sqrt (T ![1, 1, 1, 1]))
  set p := T ![0, 0, 0, 1] / (α ^ 3 * β)
  set q := T ![0, 0, 1, 1] / (α ^ 2 * β ^ 2)
  set r := T ![0, 1, 1, 1] / (α * β ^ 3)
  obtain ⟨_, hβ_pos, _, hae, _, _, _, hc_eq, _, hdisc, hsub, hadd, hrad1, hrad2, hev1, hev2⟩ :=
    quartic_scale_identities T ha he
  have hpsd_iff : T.IsPosSemidef ↔ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly := by
    rw [isPosSemidef_two_iff_isNonnegRealPoly hT]
    refine ⟨fun ⟨_, hP⟩ ↦ isNonnegRealPoly_iff.mpr fun y ↦ ?_,
      fun hP ↦ ⟨ha.le, isNonnegRealPoly_iff.mpr fun x ↦ ?_⟩⟩
    · have hnn := isNonnegRealPoly_iff.mp hP (y * β / α)
      rw [hev1 y] at hnn
      exact (mul_nonneg_iff_of_pos_left (pow_pos hβ_pos 4)).mp hnn
    · rw [hev2 x]
      exact mul_nonneg (pow_pos hβ_pos 4).le (isNonnegRealPoly_iff.mp hP _)
  rw [hpsd_iff, ← normPsd_iff_isNonnegRealPoly p q r, lem21PosSemidefCond_def]
  change NormPsd p q r ↔ _
  have hpow12 : 0 < α ^ 12 * β ^ 12 := by positivity
  have hpow6 : 0 ≤ α ^ 6 * β ^ 6 := by positivity
  have hpow22 : 0 < α ^ 2 * β ^ 2 := by positivity
  have hdisc_nn : 0 ≤ quarticEta T ^ 3 - 27 * quarticChi T ^ 2 ↔
      0 ≤ normEta p q r ^ 3 - 27 * normChi p q r ^ 2 := by
    rw [hdisc, mul_nonneg_iff_of_pos_left hpow12]
  change (0 ≤ normEta p q r ^ 3 - 27 * normChi p q r ^ 2 ∧ (p - r) ^ 2 ≤ 6 * q + 2 ∧
      ((-1 ≤ 3 * q ∧ 3 * q ≤ 3) ∨ (1 < q ∧ (p + r) ^ 2 ≤ 6 * q - 2))) ↔ _
  constructor
  · rintro ⟨hd0, hpr, hbr⟩
    have h6q : 0 ≤ 6 * q + 2 := by
      rcases hbr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [h1]
    refine ⟨hdisc_nn.mpr hd0, ?_, ?_⟩
    · rw [hsub, hrad1, abs_le_sqrt_iff (mul_nonneg hpow6 h6q)]
      have hsq : α ^ 6 * β ^ 6 * (p - r) ^ 2 ≤ α ^ 6 * β ^ 6 * (6 * q + 2) :=
        mul_le_mul_of_nonneg_left hpr hpow6
      linarith only [hsq]
    · rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hae, hc_eq]
        refine Or.inl ⟨?_, ?_⟩
        · have : α ^ 2 * β ^ 2 * (-1) ≤ α ^ 2 * β ^ 2 * (3 * q) :=
            mul_le_mul_of_nonneg_left h1 hpow22.le
          linarith only [this]
        · have : α ^ 2 * β ^ 2 * (3 * q) ≤ α ^ 2 * β ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left h2 hpow22.le
          linarith only [this]
      · refine Or.inr ⟨?_, ?_⟩
        · rw [hae, hc_eq]
          have : α ^ 2 * β ^ 2 * 1 < α ^ 2 * β ^ 2 * q := mul_lt_mul_of_pos_left h1 hpow22
          linarith only [this]
        · rw [hadd, hrad2, abs_le_sqrt_iff (mul_nonneg hpow6 (by linarith only [h1]))]
          have hsq : α ^ 6 * β ^ 6 * (p + r) ^ 2 ≤ α ^ 6 * β ^ 6 * (6 * q - 2) :=
            mul_le_mul_of_nonneg_left h2 hpow6
          linarith only [hsq]
  · rintro ⟨hd0, hpr, hbr⟩
    have h6q : 0 ≤ 6 * q + 2 := by
      rcases hbr with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hae, hc_eq] at h1
        have hsc : (-1) * (α ^ 2 * β ^ 2) ≤ (3 * q) * (α ^ 2 * β ^ 2) := by linarith only [h1]
        have := (mul_le_mul_iff_left₀ hpow22).mp hsc
        linarith only [this]
      · rw [hae, hc_eq] at h1
        have hsc : 1 * (α ^ 2 * β ^ 2) < q * (α ^ 2 * β ^ 2) := by linarith only [h1]
        have := (mul_lt_mul_iff_left₀ hpow22).mp hsc
        linarith only [this]
    refine ⟨hdisc_nn.mp hd0, ?_, ?_⟩
    · rw [hsub, hrad1, abs_le_sqrt_iff (mul_nonneg hpow6 h6q)] at hpr
      have hsc : (p - r) ^ 2 * (α ^ 6 * β ^ 6) ≤ (6 * q + 2) * (α ^ 6 * β ^ 6) := by
        linarith only [hpr]
      exact (mul_le_mul_iff_left₀ (by positivity : 0 < α ^ 6 * β ^ 6)).mp hsc
    · rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hae, hc_eq] at h1 h2
        refine Or.inl ⟨?_, ?_⟩
        · exact (mul_le_mul_iff_left₀ hpow22).mp
            (show (-1) * (α ^ 2 * β ^ 2) ≤ (3 * q) * (α ^ 2 * β ^ 2) by linarith only [h1])
        · exact (mul_le_mul_iff_left₀ hpow22).mp
            (show (3 * q) * (α ^ 2 * β ^ 2) ≤ 3 * (α ^ 2 * β ^ 2) by linarith only [h2])
      · have hq1 : 1 < q := by
          rw [hae, hc_eq] at h1
          exact (mul_lt_mul_iff_left₀ hpow22).mp
            (show 1 * (α ^ 2 * β ^ 2) < q * (α ^ 2 * β ^ 2) by linarith only [h1])
        refine Or.inr ⟨hq1, ?_⟩
        rw [hadd, hrad2, abs_le_sqrt_iff (mul_nonneg hpow6 (by linarith only [hq1]))] at h2
        have hsc : (p + r) ^ 2 * (α ^ 6 * β ^ 6) ≤ (6 * q - 2) * (α ^ 6 * β ^ 6) := by
          linarith only [h2]
        exact (mul_le_mul_iff_left₀ (by positivity : 0 < α ^ 6 * β ^ 6)).mp hsc

end Lemma21

/-! ### Degenerate Diagonal Boundaries, Necessity & Errata Counterexamples -/

section BoundariesAndCounterexamples

private lemma cubic_nonneg_leading_zero {b c d e : ℝ}
    (hf : ∀ x : ℝ, 0 ≤ 4 * b * x ^ 3 + 6 * c * x ^ 2 + 4 * d * x + e) : b = 0 := by
  by_contra hb
  set M : ℝ := 6 * |c| + 4 * |d| + |e| + 4 * |b| + 1
  set x : ℝ := -(M / (4 * b))
  have hb4_pos : 0 < 4 * |b| := mul_pos (by norm_num) (abs_pos.mpr hb)
  have hx_ge : 1 ≤ |x| := by
    have habs : |x| = M / (4 * |b|) := by
      simp only [x, abs_neg, abs_div, abs_mul]
      rw [abs_of_pos (by linarith only [hb4_pos, abs_nonneg c, abs_nonneg d, abs_nonneg e]),
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [habs, one_le_div hb4_pos]
    linarith only [abs_nonneg c, abs_nonneg d, abs_nonneg e]
  have hx1 : 1 ≤ x ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ zero_le_one hx_ge 2
      _ = x ^ 2 := sq_abs x
  have hx_abs : |x| ≤ x ^ 2 := by
    calc |x| = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_left hx_ge (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq, sq_abs]
  have hx_sq : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : 4 * b * x ^ 3 = -M * x ^ 2 := by
    have hbx : 4 * b * x = -M := by simp only [x]; field_simp [hb]
    calc 4 * b * x ^ 3 = (4 * b * x) * x ^ 2 := by ring
      _ = -M * x ^ 2 := by rw [hbx]
  have h2 : 6 * c * x ^ 2 ≤ 6 * |c| * x ^ 2 := by nlinarith only [le_abs_self c, hx_sq]
  have h3 : 4 * d * x ≤ 4 * |d| * x ^ 2 := by
    have hd1 : d * x ≤ |d| * |x| := by
      calc d * x ≤ |d * x| := le_abs_self _
        _ = |d| * |x| := abs_mul d x
    have hd2 : |d| * |x| ≤ |d| * x ^ 2 := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg d)
    linarith only [hd1, hd2]
  have h4 : e ≤ |e| * x ^ 2 := by
    have he1 : e ≤ |e| := le_abs_self e
    have he2 : |e| * 1 ≤ |e| * x ^ 2 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg e)
    linarith only [he1, he2]
  have hbad := hf x
  have hneg : 0 < (4 * |b| + 1) * x ^ 2 :=
    mul_pos (by linarith only [hb4_pos]) (lt_of_lt_of_le zero_lt_one hx1)
  linarith only [hbad, h1, h2, h3, h4, hneg]

private lemma quad_nonneg_cond {c d e : ℝ}
    (hf : ∀ x : ℝ, 0 ≤ 6 * c * x ^ 2 + 4 * d * x + e) :
    0 ≤ c ∧ 2 * d ^ 2 ≤ 3 * c * e := by
  have hc_nn : 0 ≤ c := by
    by_contra hc_lt
    push Not at hc_lt
    set M : ℝ := 4 * |d| + |e| + (-6 * c) + 1
    set x : ℝ := M / (-6 * c)
    have h6c_pos : 0 < -6 * c := by linarith only [hc_lt]
    have hx_ge : 1 ≤ x := by
      rw [one_le_div h6c_pos]
      linarith only [abs_nonneg d, abs_nonneg e]
    have hcx : 6 * c * x = -M := by simp only [x]; field_simp [hc_lt.ne]
    have h1 : 6 * c * x ^ 2 = -M * x := by
      calc 6 * c * x ^ 2 = (6 * c * x) * x := by ring
        _ = -M * x := by rw [hcx]
    have h2 : 4 * d * x ≤ 4 * |d| * x := by nlinarith only [le_abs_self d, hx_ge]
    have h3 : e ≤ |e| * x := by
      have he1 : e ≤ |e| := le_abs_self e
      have he2 : |e| * 1 ≤ |e| * x := mul_le_mul_of_nonneg_left hx_ge (abs_nonneg e)
      linarith only [he1, he2]
    have hbad := hf x
    have hpos : 0 < (-6 * c + 1) * x := by nlinarith only [h6c_pos, hx_ge]
    linarith only [hbad, h1, h2, h3, hpos]
  refine ⟨hc_nn, ?_⟩
  rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
  · have hd0 : d = 0 := by
      by_contra hd
      have hbad := hf (-(e + 1) / (4 * d))
      have heval : 4 * d * (-(e + 1) / (4 * d)) + e = -1 := by field_simp [hd]; ring
      linarith only [hbad, heval]
    rw [hd0]; norm_num
  · have hmin := hf (-d / (3 * c))
    have heval : 6 * c * (-d / (3 * c)) ^ 2 + 4 * d * (-d / (3 * c)) + e =
        (3 * c * e - 2 * d ^ 2) / (3 * c) := by
      field_simp [hc_pos.ne']; ring
    rw [heval] at hmin
    have hmul : 0 ≤ (3 * c) * ((3 * c * e - 2 * d ^ 2) / (3 * c)) :=
      mul_nonneg (by linarith only [hc_pos]) hmin
    have hmul' : (3 * c) * ((3 * c * e - 2 * d ^ 2) / (3 * c)) = 3 * c * e - 2 * d ^ 2 := by
      field_simp [hc_pos.ne']
    linarith only [hmul, hmul']

private lemma quad_nonneg_of_cond {c d e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hle : 2 * d ^ 2 ≤ 3 * c * e) (x y : ℝ) :
    0 ≤ 6 * c * x ^ 2 * y ^ 2 + 4 * d * x * y ^ 3 + e * y ^ 4 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hd0 : d = 0 := by nlinarith only [hle, sq_nonneg d]
    rw [hd0]
    have hy4 : 0 ≤ y ^ 4 := by have := sq_nonneg (y ^ 2); nlinarith only [this]
    nlinarith only [he, hy4]
  · have heval : 6 * c * x ^ 2 * y ^ 2 + 4 * d * x * y ^ 3 + e * y ^ 4 =
        6 * c * (x * y + d / (3 * c) * y ^ 2) ^ 2 +
          (3 * c * e - 2 * d ^ 2) / (3 * c) * y ^ 4 := by
      field_simp [hc_pos.ne']; ring
    rw [heval]
    have ht1 : 0 ≤ 6 * c * (x * y + d / (3 * c) * y ^ 2) ^ 2 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by have := sq_nonneg (y ^ 2); nlinarith only [this]
    have ht2 : 0 ≤ (3 * c * e - 2 * d ^ 2) / (3 * c) * y ^ 4 :=
      mul_nonneg (div_nonneg (by linarith only [hle]) (by linarith only [hc_pos])) hy4
    linarith only [ht1, ht2]

/-- Unconditional degenerate-diagonal boundary characterization (`t_{1111} * t_{2222} = 0`) for
positive semidefiniteness of a 4th-order 2-dimensional symmetric tensor. -/
theorem lem21_posSemidef_boundary_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 0 ∨ T ![1, 1, 1, 1] = 0) :
    T.IsPosSemidef ↔
      0 ≤ T ![0, 0, 0, 0] ∧ 0 ≤ T ![1, 1, 1, 1] ∧
      (T ![0, 0, 0, 0] = 0 → T ![0, 0, 0, 1] = 0) ∧
      (T ![1, 1, 1, 1] = 0 → T ![0, 1, 1, 1] = 0) ∧
      0 ≤ T ![0, 0, 1, 1] ∧
      2 * T ![0, 1, 1, 1] ^ 2 ≤ 3 * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] ∧
      2 * T ![0, 0, 0, 1] ^ 2 ≤ 3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] := by
  constructor
  · intro hpsd
    have ha : 0 ≤ T ![0, 0, 0, 0] := by
      rw [← const_zero_fin4_two_eq]; exact hpsd.diag_nonneg 0
    have he : 0 ≤ T ![1, 1, 1, 1] := by
      rw [← const_one_fin4_two_eq]; exact hpsd.diag_nonneg 1
    have hf : ∀ x₁ x₂ : ℝ, 0 ≤ T ![0, 0, 0, 0] * x₁ ^ 4 + 4 * T ![0, 0, 0, 1] * x₁ ^ 3 * x₂ +
        6 * T ![0, 0, 1, 1] * x₁ ^ 2 * x₂ ^ 2 + 4 * T ![0, 1, 1, 1] * x₁ * x₂ ^ 3 +
        T ![1, 1, 1, 1] * x₂ ^ 4 := fun x₁ x₂ ↦ by
      have hval := hpsd ![x₁, x₂]
      rw [isSymm4_homogForm_two hT] at hval
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hval
    have ha0 : T ![0, 0, 0, 0] = 0 → T ![0, 0, 0, 1] = 0 := fun ha_eq ↦
      @cubic_nonneg_leading_zero (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1]) (T ![0, 1, 1, 1])
        (T ![1, 1, 1, 1]) fun x₁ ↦ by
          have := hf x₁ 1
          rw [ha_eq] at this
          linarith only [this]
    have he0 : T ![1, 1, 1, 1] = 0 → T ![0, 1, 1, 1] = 0 := fun he_eq ↦
      @cubic_nonneg_leading_zero (T ![0, 1, 1, 1]) (T ![0, 0, 1, 1]) (T ![0, 0, 0, 1])
        (T ![0, 0, 0, 0]) fun x₂ ↦ by
          have := hf 1 x₂
          rw [he_eq] at this
          linarith only [this]
    rcases h0 with ha_eq | he_eq
    · have hb0 := ha0 ha_eq
      have hq := @quad_nonneg_cond (T ![0, 0, 1, 1]) (T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])
        fun x₁ ↦ by
          have := hf x₁ 1
          rw [ha_eq, hb0] at this
          linarith only [this]
      refine ⟨ha, he, ha0, he0, hq.1, hq.2, ?_⟩
      rw [ha_eq, hb0]; norm_num
    · have hd0 := he0 he_eq
      have hq := @quad_nonneg_cond (T ![0, 0, 1, 1]) (T ![0, 0, 0, 1]) (T ![0, 0, 0, 0])
        fun x₂ ↦ by
          have := hf 1 x₂
          rw [he_eq, hd0] at this
          linarith only [this]
      refine ⟨ha, he, ha0, he0, hq.1, ?_, by linarith only [hq.2]⟩
      rw [he_eq, hd0]; norm_num
  · rintro ⟨ha, he, ha0, he0, hc_nn, hd_le, hb_le⟩ x
    rw [isSymm4_homogForm_two hT]
    rcases h0 with ha_eq | he_eq
    · have hb0 := ha0 ha_eq
      rw [ha_eq, hb0]
      simp only [zero_mul, mul_zero, zero_add]
      exact quad_nonneg_of_cond hc_nn he hd_le (x 0) (x 1)
    · have hd0 := he0 he_eq
      rw [he_eq, hd0]
      simp only [zero_mul, mul_zero, add_zero]
      have hq := @quad_nonneg_of_cond (T ![0, 0, 1, 1]) (T ![0, 0, 0, 1]) (T ![0, 0, 0, 0])
        hc_nn ha (by linarith only [hb_le]) (x 1) (x 0)
      linarith only [hq]

/-- Unconditional necessity of `Lem21PosSemidefCond` for every positive semidefinite
4th-order 2-dimensional symmetric tensor (used directly by `cro:24`). -/
theorem isPosSemidef_imp_lem21PosSemidefCond {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hpsd : T.IsPosSemidef) : Lem21PosSemidefCond T := by
  by_cases ha : 0 < T ![0, 0, 0, 0]
  · by_cases he : 0 < T ![1, 1, 1, 1]
    · exact (lem21_posSemidef_iff hT ha he).mp hpsd
    · have he0 : T ![1, 1, 1, 1] = 0 := by
        have hnn : 0 ≤ T ![1, 1, 1, 1] := by
          rw [← const_one_fin4_two_eq]; exact hpsd.diag_nonneg 1
        exact le_antisymm (not_lt.mp he) hnn
      have hb := (lem21_posSemidef_boundary_iff hT (Or.inr he0)).mp hpsd
      have hd0 : T ![0, 1, 1, 1] = 0 := hb.2.2.2.1 he0
      have hc_nn : 0 ≤ T ![0, 0, 1, 1] := hb.2.2.2.2.1
      rw [lem21PosSemidefCond_def, quarticEta_def, quarticChi_def, he0, hd0]
      simp only [Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero,
        zero_pow (by norm_num : 3 ≠ 0), abs_zero]
      refine ⟨le_of_eq (by ring), le_rfl, ?_⟩
      rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
      · exact Or.inl ⟨by linarith only [hc0], by linarith only [hc0]⟩
      · exact Or.inr ⟨hcpos, by norm_num⟩
  · have ha0 : T ![0, 0, 0, 0] = 0 := by
      have hnn : 0 ≤ T ![0, 0, 0, 0] := by
        rw [← const_zero_fin4_two_eq]; exact hpsd.diag_nonneg 0
      exact le_antisymm (not_lt.mp ha) hnn
    have hb := (lem21_posSemidef_boundary_iff hT (Or.inl ha0)).mp hpsd
    have hb0 : T ![0, 0, 0, 1] = 0 := hb.2.2.1 ha0
    have hc_nn : 0 ≤ T ![0, 0, 1, 1] := hb.2.2.2.2.1
    rw [lem21PosSemidefCond_def, quarticEta_def, quarticChi_def, ha0, hb0]
    simp only [Real.sqrt_zero, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by norm_num : 3 ≠ 0), abs_zero]
    refine ⟨le_of_eq (by ring), le_rfl, ?_⟩
    rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
    · exact Or.inl ⟨by linarith only [hc0], by linarith only [hc0]⟩
    · exact Or.inr ⟨hcpos, by norm_num⟩

/-- Counterexample `(0, 1, 1, -1, 0)` refuting sufficiency of `Lem21PosDefCond` without
`0 < t₁₁₁₁` and `0 < t₂₂₂₂` (`main.tex:65-73`). -/
theorem lem21_posDef_zero_diag_counterexample :
    ∃ T : CubicTensor 4 2 ℝ, T.IsSymmetric ∧ Lem21PosDefCond T ∧ ¬ T.IsPosDef := by
  refine ⟨symmBinaryQuarticTensor 0 1 1 (-1) 0, symmBinaryQuarticTensor_isSymmetric _ _ _ _ _,
    ?_, fun hpd ↦ ?_⟩
  · rw [lem21PosDefCond_def, quarticEta_def, quarticChi_def]
    simp only [symmBinaryQuarticTensor_entries, mul_zero, zero_mul, Real.sqrt_zero, sub_zero,
      add_zero, abs_zero]
    refine Or.inr ⟨by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · have hdiag := hpd.diag_pos 0
    rw [const_zero_fin4_two_eq, (symmBinaryQuarticTensor_entries 0 1 1 (-1) 0).1] at hdiag
    exact lt_irrefl 0 hdiag

/-- Counterexample `(0, 0, 0, 1, 1)` refuting sufficiency of `Lem21PosSemidefCond` without
`0 < t₁₁₁₁` and `0 < t₂₂₂₂` (`main.tex:74-82`). -/
theorem lem21_posSemidef_zero_diag_counterexample :
    ∃ T : CubicTensor 4 2 ℝ, T.IsSymmetric ∧ Lem21PosSemidefCond T ∧ ¬ T.IsPosSemidef := by
  refine ⟨symmBinaryQuarticTensor 0 0 0 1 1, symmBinaryQuarticTensor_isSymmetric _ _ _ _ _,
    ?_, fun hpsd ↦ ?_⟩
  · rw [lem21PosSemidefCond_def, quarticEta_def, quarticChi_def]
    simp only [symmBinaryQuarticTensor_entries, mul_zero, zero_mul, Real.sqrt_zero, sub_zero,
      add_zero, abs_zero]
    norm_num
  · have hval := hpsd ![-1, 1]
    rw [isSymm4_homogForm_two (symmBinaryQuarticTensor_isSymmetric 0 0 0 1 1)] at hval
    simp only [symmBinaryQuarticTensor_entries, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    norm_num at hval

end BoundariesAndCounterexamples

end Papers.arxiv_2409_01747
