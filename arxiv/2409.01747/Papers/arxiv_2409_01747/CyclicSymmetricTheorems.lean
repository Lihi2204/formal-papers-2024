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

public import Papers.arxiv_2409_01747.TernaryCyclicDefs
public import Papers.arxiv_2409_01747.TernaryQuarticSOS

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Symmetric 4th-Order 3-Dimensional Tensors (`thm:42`–`cor:45`, `rem:42`)

Necessary and sufficient conditions for positive semidefiniteness and positive definiteness of
4th-order 3-dimensional cyclic symmetric tensors in Section 4 of `arXiv:2409.01747`, together
with the sharp right-endpoint extension `-(5 / 36)` from `rem:42`.

## Main declarations

* `thm42_entry_ge_neg_seven_twelfths`: lower bound `-7 / 12 ≤ t_{1123}` (`thm:42`).
* `thm43_posSemidef_iff`: boundary equivalence at `t_{1123} = -7 / 12` (`thm:43`).
* `thm44_posDef_iff`, `thm44_posDef_sharp_iff`: positive-definiteness equivalence on
  `[-7 / 12, -1 / 6]` (`thm:44`) and its sharp extension to `[-7 / 12, -5 / 36]` (`rem:42`).
* `cor45_posSemidef_and_posDef`, `cor45_posSemidef_and_posDef_sharp`: positive-semidefinite and
  positive-definite extensions allowing `1 ≤ t_{1122}` (`cor:45`, `rem:42`).

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 4:
  - Theorem 4.2 (`\label{thm:42}`, `main.tex:291-306`): `thm42_entry_ge_neg_seven_twelfths`.
  - Theorem 4.3 (`\label{thm:43}`, `main.tex:308-334`): `thm43_posSemidef_iff`.
  - Theorem 4.4 (`\label{thm:44}`, `main.tex:337-368`): `thm44_posDef_iff`.
  - Corollary 4.5 (`\label{cor:45}`, `main.tex:371-382`): `cor45_posSemidef_and_posDef`.
  - Remark 4.2 (`\label{rem:42}`, `main.tex:478-480`): `thm44_posDef_sharp_iff`,
    `cor45_posSemidef_and_posDef_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor

/-! ### Helper Reductions to `ternaryQuartic` -/

section Helpers

private lemma abs_eq_one_cases {u v : ℝ} (hu : |u| = 1) (hv : |v| = 1) (huv : u * v = -1) :
    (u = -1 ∧ v = 1) ∨ (u = 1 ∧ v = -1) := by
  rcases abs_eq zero_le_one |>.mp hu with rfl | rfl <;>
    rcases abs_eq zero_le_one |>.mp hv with rfl | rfl
  · norm_num at huv
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · norm_num at huv

private lemma cyclic_homogForm_eq_ternaryQuartic_add {T : CubicTensor 4 3 ℝ}
    (hT : IsCyclicSymmetric3 T) (ha : T ![0, 0, 0, 0] = 1)
    (hb : T ![0, 0, 0, 1] = -1) (hd : T ![0, 1, 1, 1] = 1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      ternaryQuartic (12 * (1 - T ![0, 0, 1, 2])) (12 * (1 - T ![0, 0, 1, 2]))
        (12 * (1 - T ![0, 0, 1, 2])) (x 0) (x 1) (x 2) +
        6 * (T ![0, 0, 1, 1] - 1) *
          (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
  rw [hT.homogForm_eq, ha, hb, hd, ternaryQuartic_def]
  ring

private lemma cyclic_homogForm_eq_ternaryQuartic_refl_add {T : CubicTensor 4 3 ℝ}
    (hT : IsCyclicSymmetric3 T) (ha : T ![0, 0, 0, 0] = 1)
    (hb : T ![0, 0, 0, 1] = 1) (hd : T ![0, 1, 1, 1] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      ternaryQuartic (12 * (1 - T ![0, 0, 1, 2])) (12 * (1 - T ![0, 0, 1, 2]))
        (12 * (1 - T ![0, 0, 1, 2])) (x 0) (x 2) (x 1) +
        6 * (T ![0, 0, 1, 1] - 1) *
          (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
  rw [hT.homogForm_eq, ha, hb, hd, ternaryQuartic_def]
  ring

private lemma nonzero_fin3_iff {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2)

private lemma cor45_posSemidef_sharp_aux {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (he : T ![0, 0, 1, 2] ∈ Set.Icc (-(7 / 12 : ℝ)) (-(5 / 36 : ℝ)))
    (ha : T ![0, 0, 0, 0] = 1) (hc : 1 ≤ T ![0, 0, 1, 1])
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) : T.IsPosSemidef := by
  intro x
  have hc_term : 0 ≤ 6 * (T ![0, 0, 1, 1] - 1) *
      (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    have h1 : 0 ≤ T ![0, 0, 1, 1] - 1 := sub_nonneg.mpr hc
    positivity
  set α := 12 * (1 - T ![0, 0, 1, 2])
  have hq_nonneg : ∀ y₀ y₁ y₂ : ℝ, 0 ≤ ternaryQuartic α α α y₀ y₁ y₂ := by
    intro y₀ y₁ y₂
    by_cases hy : y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0
    · rcases hy with ⟨rfl, rfl, rfl⟩; rw [ternaryQuartic_diag]; norm_num
    · have hy_ne : y₀ ≠ 0 ∨ y₁ ≠ 0 ∨ y₂ ≠ 0 := by tauto
      rcases eq_or_lt_of_le he.1 with he0 | he_gt
      · have h19 : α = 19 := by simp only [α, ← he0]; norm_num
        rw [h19]
        exact ternaryQuartic_19_19_19_nonneg y₀ y₁ y₂
      · have hα_mem : α ∈ Set.Ico (41 / 3 : ℝ) 19 := ⟨by simp only [α]; linarith only [he.2],
          by simp only [α]; linarith only [he_gt]⟩
        exact (ternaryQuartic_diag_pos_of_mem_Ico hα_mem hy_ne).le
  rcases abs_eq_one_cases hb hd hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩
  · rw [cyclic_homogForm_eq_ternaryQuartic_add hT ha hb1 hd1]
    exact add_nonneg (hq_nonneg (x 0) (x 1) (x 2)) hc_term
  · rw [cyclic_homogForm_eq_ternaryQuartic_refl_add hT ha hb1 hd1]
    exact add_nonneg (hq_nonneg (x 0) (x 2) (x 1)) hc_term

private lemma cor45_posDef_sharp_aux {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (he : T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(5 / 36 : ℝ)))
    (ha : T ![0, 0, 0, 0] = 1) (hc : 1 ≤ T ![0, 0, 1, 1])
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) : T.IsPosDef := by
  intro x hx
  have hx_ne := nonzero_fin3_iff hx
  have hc_term : 0 ≤ 6 * (T ![0, 0, 1, 1] - 1) *
      (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
    have h1 : 0 ≤ T ![0, 0, 1, 1] - 1 := sub_nonneg.mpr hc
    positivity
  have hα_mem : 12 * (1 - T ![0, 0, 1, 2]) ∈ Set.Ico (41 / 3 : ℝ) 19 :=
    ⟨by linarith only [he.2], by linarith only [he.1]⟩
  rcases abs_eq_one_cases hb hd hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩
  · rw [cyclic_homogForm_eq_ternaryQuartic_add hT ha hb1 hd1]
    exact add_pos_of_pos_of_nonneg (ternaryQuartic_diag_pos_of_mem_Ico hα_mem hx_ne) hc_term
  · rw [cyclic_homogForm_eq_ternaryQuartic_refl_add hT ha hb1 hd1]
    have hx_sw : x 0 ≠ 0 ∨ x 2 ≠ 0 ∨ x 1 ≠ 0 := by tauto
    exact add_pos_of_pos_of_nonneg (ternaryQuartic_diag_pos_of_mem_Ico hα_mem hx_sw) hc_term

end Helpers

/-! ### Theorems `thm:42`, `thm:43`, `thm:44`, `cor:45`, and `rem:42` -/

section Theorems

/-- For a positive-semidefinite cyclic symmetric 4th-order 3-dimensional tensor with
`|t_{1112}| = |t_{1222}| = t_{1122} = t_{1111} = 1` and `t_{1112} * t_{1222} = -1`,
`-(7 / 12) ≤ t_{1123}` (`\label{thm:42}`, `main.tex:291-306`). -/
theorem thm42_entry_ge_neg_seven_twelfths {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (hpsd : T.IsPosSemidef) (ha : T ![0, 0, 0, 0] = 1) (hc : T ![0, 0, 1, 1] = 1)
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) :
    -(7 / 12 : ℝ) ≤ T ![0, 0, 1, 2] := by
  have hval := hpsd ![1, 1, 1]
  have hx0 : (![1, 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
  have hx1 : (![1, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
  have hx2 : (![1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [hT.homogForm_eq, ha, hc, hx0, hx1, hx2] at hval
  rcases abs_eq_one_cases hb hd hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩ <;>
  · rw [hb1, hd1] at hval
    linarith only [hval]

/-- A cyclic symmetric 4th-order 3-dimensional tensor with
`|t_{1112}| = |t_{1222}| = t_{1122} = t_{1111} = 1` and `t_{1123} = -7 / 12` is positive
semidefinite if and only if `t_{1112} * t_{1222} = -1` (`\label{thm:43}`, `main.tex:308-334`). -/
theorem thm43_posSemidef_iff {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (ha : T ![0, 0, 0, 0] = 1) (hc : T ![0, 0, 1, 1] = 1)
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (he : T ![0, 0, 1, 2] = -(7 / 12 : ℝ)) :
    T.IsPosSemidef ↔ T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1 := by
  constructor
  · intro hpsd
    rcases abs_eq zero_le_one |>.mp hb with hb1 | hb1 <;>
      rcases abs_eq zero_le_one |>.mp hd with hd1 | hd1
    · have hval := hpsd ![1, 1, -5]
      rw [hT.homogForm_eq, ha, hc, hb1, hd1, he] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
      norm_num at hval
    · rw [hb1, hd1]; norm_num
    · rw [hb1, hd1]; norm_num
    · have hval := hpsd ![1, 1, 1]
      rw [hT.homogForm_eq, ha, hc, hb1, hd1, he] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hval
      norm_num at hval
  · intro hbd x
    have h19 : 12 * (1 - T ![0, 0, 1, 2]) = 19 := by rw [he]; norm_num
    rcases abs_eq_one_cases hb hd hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩
    · rw [cyclic_homogForm_eq_ternaryQuartic_add hT ha hb1 hd1, hc, h19]
      simpa only [sub_self, mul_zero, zero_mul, add_zero] using
        ternaryQuartic_19_19_19_nonneg (x 0) (x 1) (x 2)
    · rw [cyclic_homogForm_eq_ternaryQuartic_refl_add hT ha hb1 hd1, hc, h19]
      simpa only [sub_self, mul_zero, zero_mul, add_zero] using
        ternaryQuartic_19_19_19_nonneg (x 0) (x 2) (x 1)

/-- Sharp positive-definiteness equivalence for cyclic symmetric 4th-order 3-dimensional
tensors with `|t_{1112}| = |t_{1222}| = t_{1122} = t_{1111} = 1`, `t_{1112} * t_{1222} = -1`,
and `t_{1123} ∈ [-7 / 12, -5 / 36]`: positive definiteness holds iff `-(7 / 12) < t_{1123}`
(`\label{thm:44}`, `main.tex:337-368, 478-480`). -/
theorem thm44_posDef_sharp_iff {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (he : T ![0, 0, 1, 2] ∈ Set.Icc (-(7 / 12 : ℝ)) (-(5 / 36 : ℝ)))
    (ha : T ![0, 0, 0, 0] = 1) (hc : T ![0, 0, 1, 1] = 1)
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) :
    T.IsPosDef ↔ -(7 / 12 : ℝ) < T ![0, 0, 1, 2] := by
  constructor
  · intro hpd
    refine lt_of_le_of_ne he.1 fun h0 ↦ ?_
    have hpos : 0 < T.homogForm ![1, 1, 1] := hpd ![1, 1, 1] fun hz ↦ by
      have := congrFun hz 0; norm_num at this
    have hval := hT.homogForm_eq ![1, 1, 1]
    have hx0 : (![1, 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hx1 : (![1, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
    have hx2 : (![1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [ha, hc, ← h0, hx0, hx1, hx2] at hval
    rcases abs_eq_one_cases hb hd hbd with ⟨hb1, hd1⟩ | ⟨hb1, hd1⟩ <;>
    · rw [hb1, hd1] at hval
      linarith only [hpos, hval]
  · intro hgt
    exact cor45_posDef_sharp_aux hT ⟨hgt, he.2⟩ ha hc.ge hb hd hbd

/-- Positive-definiteness equivalence for cyclic symmetric 4th-order 3-dimensional tensors with
`|t_{1112}| = |t_{1222}| = t_{1122} = t_{1111} = 1`, `t_{1112} * t_{1222} = -1`, and
`t_{1123} ∈ [-7 / 12, -1 / 6]` (`\label{thm:44}`, `main.tex:337-368`). -/
theorem thm44_posDef_iff {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (he : T ![0, 0, 1, 2] ∈ Set.Icc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)))
    (ha : T ![0, 0, 0, 0] = 1) (hc : T ![0, 0, 1, 1] = 1)
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) :
    T.IsPosDef ↔ -(7 / 12 : ℝ) < T ![0, 0, 1, 2] :=
  thm44_posDef_sharp_iff hT ⟨he.1, le_trans he.2 (by norm_num)⟩ ha hc hb hd hbd

/-- Sharp positive-semidefiniteness and positive-definiteness criteria allowing `1 ≤ t_{1122}`
over the extended right endpoint `-(5 / 36)` (`\label{cor:45}`,
`main.tex:371-382, 478-480`). -/
theorem cor45_posSemidef_and_posDef_sharp {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (ha : T ![0, 0, 0, 0] = 1) (hc : 1 ≤ T ![0, 0, 1, 1])
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) :
    (T ![0, 0, 1, 2] ∈ Set.Icc (-(7 / 12 : ℝ)) (-(5 / 36 : ℝ)) → T.IsPosSemidef) ∧
    (T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(5 / 36 : ℝ)) → T.IsPosDef) :=
  ⟨fun he ↦ cor45_posSemidef_sharp_aux hT he ha hc hb hd hbd,
   fun he ↦ cor45_posDef_sharp_aux hT he ha hc hb hd hbd⟩

/-- Positive-semidefiniteness and positive-definiteness criteria allowing `1 ≤ t_{1122}` over
`[-(7 / 12), -(1 / 6)]` and `(-(7 / 12), -(1 / 6)]` (`\label{cor:45}`, `main.tex:371-382`). -/
theorem cor45_posSemidef_and_posDef {T : CubicTensor 4 3 ℝ} (hT : IsCyclicSymmetric3 T)
    (ha : T ![0, 0, 0, 0] = 1) (hc : 1 ≤ T ![0, 0, 1, 1])
    (hb : |T ![0, 0, 0, 1]| = 1) (hd : |T ![0, 1, 1, 1]| = 1)
    (hbd : T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1) :
    (T ![0, 0, 1, 2] ∈ Set.Icc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)) → T.IsPosSemidef) ∧
    (T ![0, 0, 1, 2] ∈ Set.Ioc (-(7 / 12 : ℝ)) (-(1 / 6 : ℝ)) → T.IsPosDef) :=
  ⟨fun he ↦ (cor45_posSemidef_and_posDef_sharp hT ha hc hb hd hbd).1
      ⟨he.1, le_trans he.2 (by norm_num)⟩,
   fun he ↦ (cor45_posSemidef_and_posDef_sharp hT ha hc hb hd hbd).2
      ⟨he.1, le_trans he.2 (by norm_num)⟩⟩

end Theorems

end Papers.arxiv_2409_01747
