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

public import Papers.arxiv_2409_01747.TensorBasics

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ternary 4th-Order Expansions, Cyclic Symmetry (`def:14`), and Zero-Root Criterion (`thm:41`)

Section 4 foundational definitions and the general `n`-dimensional positive-definiteness
criterion (`thm:41`) for `arXiv:2409.01747`.

## Main declarations

* `isSymm4_homogForm_three`: explicit 15-term ternary quartic expansion (`main.tex:259-263`).
* `IsCyclicSymmetric3`, `IsTotallySymmetric3`: cyclic and total symmetry for 4th-order
  3-dimensional tensors (`def:14`, `main.tex:264-272`), plus `IsCyclicSymmetric3.homogForm_eq` and
  `IsCyclicSymmetric3.principalSubtensor_cyclic`.
* `thm41_posDef_iff`: for a 4th-order `n`-dimensional (`0 < n`) symmetric tensor `T`, `T` is
  positive definite iff `T.homogForm x = 0 → x = 0` and `∃ y ≠ 0, 0 < T.homogForm y`
  (`thm:41`, `main.tex:273-289`), together with `thm41_dim_zero_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 4:
  - Eq. `(259-263)`: `isSymm4_homogForm_three`.
  - Definition 4.1 (`\label{def:14}`, `main.tex:264-272`): `IsCyclicSymmetric3`,
    `IsTotallySymmetric3`.
  - Theorem 4.1 (`\label{thm:41}`, `main.tex:273-289`): `thm41_posDef_iff`.

## Formalization Notes

None (`thm41_posDef_iff` includes the standard non-zero dimension guard `0 < n` on `Fin n → ℝ`,
and `thm41_dim_zero_counterexample` records the degenerate `n = 0` case).
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor

/-! ### 4th-Order 3-Dimensional Symmetric Expansion (`main.tex:259-263`) -/

section TernaryExpansion

private lemma vecCons3_eval4 {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 0 = a ∧
    (![a, b, c, d] : Fin 4 → α) 1 = b ∧
    (![a, b, c, d] : Fin 4 → α) 2 = c ∧
    (![a, b, c, d] : Fin 4 → α) 3 = d := ⟨rfl, rfl, rfl, rfl⟩

private lemma s10xx {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![1, 0, c, d] = T ![0, 1, c, d] := (apply4_perm hT 0 1 c d).1

private lemma s20xx {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![2, 0, c, d] = T ![0, 2, c, d] := (apply4_perm hT 0 2 c d).1

private lemma s21xx {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (c d : Fin 3) :
    T ![2, 1, c, d] = T ![1, 2, c, d] := (apply4_perm hT 1 2 c d).1

private lemma sx10x {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 1, 0, d] = T ![a, 0, 1, d] := (apply4_perm hT a 0 1 d).2.1

private lemma sx20x {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 2, 0, d] = T ![a, 0, 2, d] := (apply4_perm hT a 0 2 d).2.1

private lemma sx21x {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a d : Fin 3) :
    T ![a, 2, 1, d] = T ![a, 1, 2, d] := (apply4_perm hT a 1 2 d).2.1

private lemma sxx10 {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 1, 0] = T ![a, b, 0, 1] := (apply4_perm hT a b 0 1).2.2.1

private lemma sxx20 {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 2, 0] = T ![a, b, 0, 2] := (apply4_perm hT a b 0 2).2.2.1

private lemma sxx21 {R : Type*} {T : CubicTensor 4 3 R} (hT : T.IsSymmetric) (a b : Fin 3) :
    T ![a, b, 2, 1] = T ![a, b, 1, 2] := (apply4_perm hT a b 1 2).2.2.1

/-- Explicit 15-term ternary quartic expansion (`main.tex:259-263`) for a 4th-order
3-dimensional symmetric tensor `T`. -/
theorem isSymm4_homogForm_three {R : Type*} [CommRing R] {T : CubicTensor 4 3 R}
    (hT : T.IsSymmetric) (x : Fin 3 → R) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + T ![1, 1, 1, 1] * x 1 ^ 4 + T ![2, 2, 2, 2] * x 2 ^ 4 +
      6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 6 * T ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
      6 * T ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 +
      4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + 4 * T ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
      4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 + 4 * T ![0, 2, 2, 2] * x 0 * x 2 ^ 3 +
      4 * T ![1, 1, 1, 2] * x 1 ^ 3 * x 2 + 4 * T ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
      12 * T ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
      12 * T ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
      12 * T ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_def, sum_fin4_fun_eq]
  simp only [Fin.sum_univ_three, Fin.prod_univ_four, vecCons3_eval4]
  simp only [s10xx hT, s20xx hT, s21xx hT, sx10x hT, sx20x hT, sx21x hT,
    sxx10 hT, sxx20 hT, sxx21 hT]
  ring

end TernaryExpansion

/-! ### Definition 4.1: Cyclic and Total Symmetry in 3D -/

section CyclicSymmetric

/-- Definition 4.1 (`\label{def:14}`, part 1): a 4th-order 3-dimensional tensor `T` is
**cyclic symmetric** if it is symmetric and its entries agree along cyclic index shifts. -/
@[expose] def IsCyclicSymmetric3 {R : Type*} (T : CubicTensor 4 3 R) : Prop :=
  T.IsSymmetric ∧
  T ![0, 0, 0, 0] = T ![1, 1, 1, 1] ∧ T ![1, 1, 1, 1] = T ![2, 2, 2, 2] ∧
  T ![0, 0, 0, 1] = T ![1, 1, 1, 2] ∧ T ![1, 1, 1, 2] = T ![0, 2, 2, 2] ∧
  T ![0, 0, 0, 2] = T ![0, 1, 1, 1] ∧ T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
  T ![0, 0, 1, 1] = T ![0, 0, 2, 2] ∧ T ![0, 0, 2, 2] = T ![1, 1, 2, 2] ∧
  T ![0, 0, 1, 2] = T ![0, 1, 1, 2] ∧ T ![0, 1, 1, 2] = T ![0, 1, 2, 2]

theorem isCyclicSymmetric3_def {R : Type*} (T : CubicTensor 4 3 R) :
    IsCyclicSymmetric3 T = (T.IsSymmetric ∧
      T ![0, 0, 0, 0] = T ![1, 1, 1, 1] ∧ T ![1, 1, 1, 1] = T ![2, 2, 2, 2] ∧
      T ![0, 0, 0, 1] = T ![1, 1, 1, 2] ∧ T ![1, 1, 1, 2] = T ![0, 2, 2, 2] ∧
      T ![0, 0, 0, 2] = T ![0, 1, 1, 1] ∧ T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
      T ![0, 0, 1, 1] = T ![0, 0, 2, 2] ∧ T ![0, 0, 2, 2] = T ![1, 1, 2, 2] ∧
      T ![0, 0, 1, 2] = T ![0, 1, 1, 2] ∧ T ![0, 1, 1, 2] = T ![0, 1, 2, 2]) := rfl

/-- Definition 4.1 (`\label{def:14}`, part 2): a 4th-order 3-dimensional tensor `T` is
**totally symmetric** if it is symmetric and additionally satisfies
`t₁₁₁₂ = t₂₂₂₃ = t₁₃₃₃ = t₁₁₁₃ = t₁₂₂₂ = t₂₃₃₃`. -/
@[expose] def IsTotallySymmetric3 {R : Type*} (T : CubicTensor 4 3 R) : Prop :=
  T.IsSymmetric ∧
  T ![0, 0, 0, 0] = T ![1, 1, 1, 1] ∧ T ![1, 1, 1, 1] = T ![2, 2, 2, 2] ∧
  T ![0, 0, 0, 1] = T ![1, 1, 1, 2] ∧ T ![1, 1, 1, 2] = T ![0, 2, 2, 2] ∧
  T ![0, 2, 2, 2] = T ![0, 0, 0, 2] ∧ T ![0, 0, 0, 2] = T ![0, 1, 1, 1] ∧
  T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
  T ![0, 0, 1, 1] = T ![0, 0, 2, 2] ∧ T ![0, 0, 2, 2] = T ![1, 1, 2, 2] ∧
  T ![0, 0, 1, 2] = T ![0, 1, 1, 2] ∧ T ![0, 1, 1, 2] = T ![0, 1, 2, 2]

theorem isTotallySymmetric3_def {R : Type*} (T : CubicTensor 4 3 R) :
    IsTotallySymmetric3 T = (T.IsSymmetric ∧
      T ![0, 0, 0, 0] = T ![1, 1, 1, 1] ∧ T ![1, 1, 1, 1] = T ![2, 2, 2, 2] ∧
      T ![0, 0, 0, 1] = T ![1, 1, 1, 2] ∧ T ![1, 1, 1, 2] = T ![0, 2, 2, 2] ∧
      T ![0, 2, 2, 2] = T ![0, 0, 0, 2] ∧ T ![0, 0, 0, 2] = T ![0, 1, 1, 1] ∧
      T ![0, 1, 1, 1] = T ![1, 2, 2, 2] ∧
      T ![0, 0, 1, 1] = T ![0, 0, 2, 2] ∧ T ![0, 0, 2, 2] = T ![1, 1, 2, 2] ∧
      T ![0, 0, 1, 2] = T ![0, 1, 1, 2] ∧ T ![0, 1, 1, 2] = T ![0, 1, 2, 2]) := rfl

/-- Every totally symmetric 4th-order 3-dimensional tensor is cyclic symmetric. -/
theorem IsTotallySymmetric3.isCyclicSymmetric3 {R : Type*} {T : CubicTensor 4 3 R}
    (hT : IsTotallySymmetric3 T) : IsCyclicSymmetric3 T := by
  rcases hT with ⟨hS, h0, h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩
  exact ⟨hS, h0, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩

private lemma fin4_three_eq (idx : Fin 4 → Fin 3) :
    idx = ![idx 0, idx 1, idx 2, idx 3] :=
  funext fun k ↦ by fin_cases k <;> rfl

/-- Cyclic coordinate shift `![1, 2, 0]` preserves every cyclic symmetric 4th-order
3-dimensional tensor. -/
theorem IsCyclicSymmetric3.principalSubtensor_cyclic {R : Type*} {T : CubicTensor 4 3 R}
    (hT : IsCyclicSymmetric3 T) : T.principalSubtensor ![1, 2, 0] = T := by
  rcases hT with ⟨hS, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, he1, he2⟩
  funext idx
  rw [principalSubtensor_apply]
  have hcomp : T (![1, 2, 0] ∘ idx) =
      T ![![1, 2, 0] (idx 0), ![1, 2, 0] (idx 1), ![1, 2, 0] (idx 2), ![1, 2, 0] (idx 3)] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  rw [hcomp]
  conv_rhs => rw [fin4_three_eq idx]
  generalize idx 0 = a
  generalize idx 1 = b
  generalize idx 2 = c
  generalize idx 3 = d
  have fin3_or (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  have e0 : (![1, 2, 0] : Fin 3 → Fin 3) 0 = 1 := rfl
  have e1 : (![1, 2, 0] : Fin 3 → Fin 3) 1 = 2 := rfl
  have e2 : (![1, 2, 0] : Fin 3 → Fin 3) 2 = 0 := rfl
  rcases fin3_or a with rfl | rfl | rfl <;>
    rcases fin3_or b with rfl | rfl | rfl <;>
    rcases fin3_or c with rfl | rfl | rfl <;>
    rcases fin3_or d with rfl | rfl | rfl <;>
    simp only [e0, e1, e2, s10xx hS, s20xx hS, s21xx hS, sx10x hS, sx20x hS, sx21x hS,
      sxx10 hS, sxx20 hS, sxx21 hS, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, he1, he2]

/-- Simplified 5-parameter ternary quartic form of a 4th-order 3-dimensional cyclic symmetric
tensor `T` (`main.tex:299-302`). -/
theorem IsCyclicSymmetric3.homogForm_eq {R : Type*} [CommRing R] {T : CubicTensor 4 3 R}
    (hT : IsCyclicSymmetric3 T) (x : Fin 3 → R) :
    T.homogForm x =
      T ![0, 0, 0, 0] * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) +
      6 * T ![0, 0, 1, 1] * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) +
      4 * T ![0, 0, 0, 1] * (x 0 ^ 3 * x 1 + x 1 ^ 3 * x 2 + x 0 * x 2 ^ 3) +
      4 * T ![0, 1, 1, 1] * (x 0 * x 1 ^ 3 + x 0 ^ 3 * x 2 + x 1 * x 2 ^ 3) +
      12 * T ![0, 0, 1, 2] * x 0 * x 1 * x 2 * (x 0 + x 1 + x 2) := by
  rcases hT with ⟨hS, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, he1, he2⟩
  rw [isSymm4_homogForm_three hS, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, he1, he2]
  ring

end CyclicSymmetric

/-! ### Theorem 4.1: Positive Definiteness via Trivial Zero Locus -/

section Theorem41

private lemma mixedContraction_4_smul_right {n : ℕ} {R : Type*} [CommRing R]
    (T : CubicTensor 4 n R) (k : ℕ) (hk : k ≤ 4) (c : R) (u : Fin n → R) :
    mixedContraction T k u (c • u) = c ^ (4 - k) * T.homogForm u := by
  simp only [mixedContraction_def, homogForm_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpow : (∏ i : Fin 4, if (i : ℕ) < k then u (idx i) else (c • u) (idx i)) =
      c ^ (4 - k) * ∏ i : Fin 4, u (idx i) := by
    simp only [Fin.prod_univ_four, Pi.smul_apply, smul_eq_mul]
    interval_cases k <;> simp <;> ring
  rw [hpow]; ring

/-- Theorem 4.1 (`\label{thm:41}`, `main.tex:273-289`): a 4th-order `n`-dimensional (`0 < n`)
symmetric tensor `T` is positive definite if and only if its quartic form has trivial zero locus
and takes a strictly positive value at some nonzero vector. -/
theorem thm41_posDef_iff {n : ℕ} (hn : 0 < n) {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric) :
    T.IsPosDef ↔
      (∀ x : Fin n → ℝ, T.homogForm x = 0 → x = 0) ∧
      (∃ y : Fin n → ℝ, y ≠ 0 ∧ 0 < T.homogForm y) := by
  constructor
  · intro hpd
    refine ⟨fun x hx ↦ ?_, fun _ ↦ 1, fun h0 ↦ ?_, hpd (fun _ ↦ 1) fun h0 ↦ ?_⟩
    · by_contra hx0
      exact absurd hx (hpd x hx0).ne'
    · have := congrFun h0 ⟨0, hn⟩; norm_num at this
    · have := congrFun h0 ⟨0, hn⟩; norm_num at this
  · rintro ⟨hzero, y, _, hy_pos⟩ x hx
    by_contra hle
    push Not at hle
    have hx_lt : T.homogForm x < 0 :=
      lt_of_le_of_ne hle fun heq ↦ hx (hzero x heq)
    let g : ℝ → ℝ := fun s ↦ T.homogForm ((1 - s) • x + s • y)
    have hg_cont : Continuous g :=
      (continuous_homogForm T).comp
        (((continuous_one.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
      refine ⟨?_, ?_⟩
      · simpa [g] using hx_lt.le
      · simpa [g] using hy_pos.le
    obtain ⟨lam, ⟨hlam0, hlam1⟩, hglam⟩ :=
      intermediate_value_Icc zero_le_one hg_cont.continuousOn h0_mem
    have hlam_pos : 0 < lam := by
      refine lt_of_le_of_ne hlam0 ?_
      rintro rfl
      simp [g] at hglam
      linarith
    have hlam_lt : lam < 1 := by
      refine lt_of_le_of_ne hlam1 ?_
      rintro rfl
      simp [g] at hglam
      linarith
    have hz0 : (1 - lam) • x + lam • y = 0 := hzero _ hglam
    have hy_eq : y = ((lam - 1) / lam) • x := by
      funext i
      have hi := congrFun hz0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hyl : y i = (lam - 1) / lam * x i := by
        field_simp [hlam_pos.ne']; linarith
      simpa [Pi.smul_apply, smul_eq_mul] using hyl
    have hpol := homogForm_add_smul_four hT (1 - lam) lam x y
    rw [show T.homogForm ((1 - lam) • x + lam • y) = 0 from hglam, hy_eq,
      mixedContraction_4_smul_right T 3 (by norm_num),
      mixedContraction_4_smul_right T 2 (by norm_num),
      mixedContraction_4_smul_right T 1 (by norm_num)] at hpol
    have hpol' : (0 : ℝ) = -(1 - lam) ^ 4 * T.homogForm x +
        lam ^ 4 * T.homogForm (((lam - 1) / lam) • x) := by
      calc (0 : ℝ) = (1 - lam) ^ 4 * T.homogForm x +
            4 * (1 - lam) ^ 3 * lam * (((lam - 1) / lam) ^ 1 * T.homogForm x) +
            6 * (1 - lam) ^ 2 * lam ^ 2 * (((lam - 1) / lam) ^ 2 * T.homogForm x) +
            4 * (1 - lam) * lam ^ 3 * (((lam - 1) / lam) ^ 3 * T.homogForm x) +
            lam ^ 4 * T.homogForm (((lam - 1) / lam) • x) := hpol
        _ = -(1 - lam) ^ 4 * T.homogForm x +
            lam ^ 4 * T.homogForm (((lam - 1) / lam) • x) := by
          field_simp [hlam_pos.ne']; ring
    rw [← hy_eq] at hpol'
    have hterm1 : 0 < -(1 - lam) ^ 4 * T.homogForm x := by
      have hp1 : 0 < (1 - lam) ^ 4 := pow_pos (sub_pos.mpr hlam_lt) 4
      nlinarith
    have hterm2 : 0 < lam ^ 4 * T.homogForm y :=
      mul_pos (pow_pos hlam_pos 4) hy_pos
    linarith

/-- Dimension-`0` counterexample showing `0 < n` is necessary in `thm:41`: the zero tensor in
dimension `0` is vacuously positive definite while admitting no nonzero vector `y`. -/
theorem thm41_dim_zero_counterexample :
    (0 : CubicTensor 4 0 ℝ).IsPosDef ∧
      ¬ ∃ y : Fin 0 → ℝ, y ≠ 0 ∧ 0 < (0 : CubicTensor 4 0 ℝ).homogForm y := by
  refine ⟨fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx, ?_⟩
  rintro ⟨y, hy, _⟩
  exact hy (funext fun i ↦ Fin.elim0 i)

end Theorem41

end Papers.arxiv_2409_01747
