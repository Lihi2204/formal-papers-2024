module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Li, Yisheng Song, "Strict Copositivity
   for a Class of 3rd Order Symmetric Tensors", arXiv:2410.08750,
   https://arxiv.org/abs/2410.08750. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08750.SymmetricThreeByThree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ternary Cubic Inequalities, Positive-Diagonal Criteria, and Witnesses

Lean 4 formalization of Corollaries 3.5, 3.6, 3.7, 3.8, and 3.9 of Min Li and Yisheng Song,
"Strict Copositivity for a Class of 3rd Order Symmetric Tensors" (`arXiv:2410.08750`).

## Main declarations

* `Papers.arxiv_2410_08750.cor35_ineq1`, `Papers.arxiv_2410_08750.cor35_ineq2`,
  `Papers.arxiv_2410_08750.cor35_ineq3`: strict ternary cubic inequalities (1)–(3) of Corollary
  3.5, including `x₂² x₃ ↔ x₂ x₃²` interchange and cyclic permutation variants.
* `Papers.arxiv_2410_08750.cor35_ineq4_counterexample`,
  `Papers.arxiv_2410_08750.cor35_ineq5_counterexample`: counterexamples showing why the
  source's duplicate-term inequalities (4)–(5) fail at `(2, 0, 1)`.
* `Papers.arxiv_2410_08750.cor35_ineq4_repaired_left`,
  `Papers.arxiv_2410_08750.cor35_ineq4_repaired_right`,
  `Papers.arxiv_2410_08750.cor35_ineq5_repaired`,
  `Papers.arxiv_2410_08750.cor35_triadic_exchange`,
  `Papers.arxiv_2410_08750.cor35_perm_exchange`: repaired ternary cubic inequalities for
  Corollaries 3.5(4)–(5) corresponding to Theorems 3.2 and 3.3, together with interchange,
  triadic cyclic, and arbitrary permutation variants.
* `Papers.arxiv_2410_08750.cor36`, `Papers.arxiv_2410_08750.cor37`: sufficient strict
  copositivity criteria for general positive-diagonal `S_{3,3}` tensors when
  `(a₁₁₁ a₂₂₂ a₃₃₃)^{1/3} ≤ a₁₂₃`.
* `Papers.arxiv_2410_08750.cor38_bullet2_counterexample`,
  `Papers.arxiv_2410_08750.cor38_repaired`,
  `Papers.arxiv_2410_08750.cor38_bullets_valid`: counterexample on a `{-1, 0, 1}` symmetric
  tensor to bullet 2 of Corollary 3.8, sharp repair, and proofs of all valid bullets.
* `Papers.arxiv_2410_08750.cor39`: sufficient strict copositivity criterion for general
  positive-diagonal `S_{3,3}` tensors when `0 ≤ a₁₂₃`.
* Concrete non-vacuity and sharpness witnesses for Theorems 3.1–3.3 and Corollaries 3.4, 3.6–3.9.

## Source correspondence

* `main.tex`:
  - Corollary 3.4 witness -> `cor34_non_vacuous_neg123`
  - Corollary 3.5 (`\label{cor:35}`, L310–317) -> `cor35_ineq1`, `cor35_ineq2`, `cor35_ineq3`,
    `cor35_ineq4_counterexample`, `cor35_ineq5_counterexample`, `cor35_ineq4_repaired_left`,
    `cor35_ineq4_repaired_right`, `cor35_ineq5_repaired`, and symmetry corollaries
    (`cor35_triadic_exchange`, `cor35_perm_exchange`)
  - Corollary 3.6 (`\label{cor:36}`, L320–329) -> `cor36`, `cor36_non_vacuous_inhomogeneous`
  - Corollary 3.7 (`\label{cor:37}`, L348–356) -> `cor37`,
    `cor37_cor38_cor39_non_vacuous_inhomogeneous`
  - Corollary 3.8 (`\label{cor:38}`, L358–373) -> `cor38_bullet2_counterexample`,
    `cor38_repaired`, `cor38_bullets_valid`, `cor37_cor38_cor39_non_vacuous_inhomogeneous`
  - Corollary 3.9 (`\label{cor:39}`, L375–384) -> `cor39`,
    `cor37_cor38_cor39_non_vacuous_inhomogeneous`

## Formalization Notes

* Corollary 3.5 lines (4) and (5) contain duplicated `x₁² x₃` terms instead of `x₁² x₂`
  (falsified at `(2, 0, 1)` and repaired in `cor35_ineq4_repaired_*` and `cor35_ineq5_repaired`).
* Corollary 3.8 bullet 2 writes `-((a_{sss} a_{ttt}^2)^{1/3}) ≤ a_{stt}` instead of
  `((a_{sss} a_{ttt}^2)^{1/3}) ≤ a_{stt}` (falsified at `(2, 1, 1)` on an explicit
  `{-1, 0, 1}` symmetric tensor in `cor38_bullet2_counterexample` and repaired in
  `cor38_repaired`).
-/

public section

namespace Papers.arxiv_2410_08750

section Helpers

private lemma cube_add_sub_homog (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) ^ 3 =
      x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 +
        3 * x₁ ^ 2 * x₂ + 3 * x₁ * x₂ ^ 2 +
        3 * x₁ ^ 2 * x₃ + 3 * x₁ * x₃ ^ 2 +
        3 * x₂ ^ 2 * x₃ + 3 * x₂ * x₃ ^ 2 + 6 * x₁ * x₂ * x₃ := by
  ring

/-- Canonical `{-1, 0, 1}` symmetric `S_{3,3}` tensor specified by its 10 sorted entries. -/
private def symmTensorThree (a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 : ℝ) :
    CubicTensor 3 3 ℝ :=
  fun idx ↦
    let i := idx 0; let j := idx 1; let k := idx 2
    if i = 0 ∧ j = 0 ∧ k = 0 then a000
    else if i = 1 ∧ j = 1 ∧ k = 1 then a111
    else if i = 2 ∧ j = 2 ∧ k = 2 then a222
    else if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0) then
      a001
    else if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0) then
      a011
    else if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 0) then
      a002
    else if (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 2 ∧ k = 0) then
      a022
    else if (i = 1 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 1) then
      a112
    else if (i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2) ∨ (i = 2 ∧ j = 2 ∧ k = 1) then
      a122
    else a012

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma symmTensorThree_isSymmetric
    (a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 : ℝ) :
    (symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012).IsSymmetric := by
  intro π idx
  have eval_eq (f : Fin 3 → Fin 3) :
      symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 f =
      if f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 then a000
      else if f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 1 then a111
      else if f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 2 then a222
      else if (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0) ∨
          (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 0) then a001
      else if (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 1) ∨ (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 1) ∨
          (f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 0) then a011
      else if (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 0) ∨
          (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 0) then a002
      else if (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 2) ∨ (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 2) ∨
          (f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 0) then a022
      else if (f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 1) ∨
          (f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 1) then a112
      else if (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 2) ∨ (f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 2) ∨
          (f 0 = 2 ∧ f 1 = 2 ∧ f 2 = 1) then a122
      else a012 := rfl
  change symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 (idx ∘ π) =
    symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 idx
  rw [eval_eq, eval_eq]
  rcases fin3_cases (π 0) with hπ0 | hπ0 | hπ0 <;>
    rcases fin3_cases (π 1) with hπ1 | hπ1 | hπ1 <;>
    rcases fin3_cases (π 2) with hπ2 | hπ2 | hπ2
  all_goals
    first
    | exact absurd (π.injective (hπ0.trans hπ1.symm)) (by decide)
    | exact absurd (π.injective (hπ0.trans hπ2.symm)) (by decide)
    | exact absurd (π.injective (hπ1.trans hπ2.symm)) (by decide)
    | (rcases fin3_cases (idx 0) with hi0 | hi0 | hi0 <;>
        rcases fin3_cases (idx 1) with hi1 | hi1 | hi1 <;>
        rcases fin3_cases (idx 2) with hi2 | hi2 | hi2 <;>
        simp [Function.comp_apply, hπ0, hπ1, hπ2, hi0, hi1, hi2])

private lemma symmTensorThree_mem_three {a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 : ℝ}
    (h000 : a000 ∈ ({-1, 0, 1} : Set ℝ)) (h111 : a111 ∈ ({-1, 0, 1} : Set ℝ))
    (h222 : a222 ∈ ({-1, 0, 1} : Set ℝ)) (h001 : a001 ∈ ({-1, 0, 1} : Set ℝ))
    (h011 : a011 ∈ ({-1, 0, 1} : Set ℝ)) (h002 : a002 ∈ ({-1, 0, 1} : Set ℝ))
    (h022 : a022 ∈ ({-1, 0, 1} : Set ℝ)) (h112 : a112 ∈ ({-1, 0, 1} : Set ℝ))
    (h122 : a122 ∈ ({-1, 0, 1} : Set ℝ)) (h012 : a012 ∈ ({-1, 0, 1} : Set ℝ)) :
    ∀ idx : Fin 3 → Fin 3,
      symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 idx ∈
        ({-1, 0, 1} : Set ℝ) := by
  intro idx
  rcases fin3_cases (idx 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (idx 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (idx 2) with h2 | h2 | h2 <;>
    simp [symmTensorThree, h0, h1, h2, h000, h111, h222, h001, h011, h002, h022, h112, h122, h012]

private lemma symmTensorThree_homogForm
    (a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 : ℝ) (x : Fin 3 → ℝ) :
    (symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012).homogForm x =
      a000 * x 0 ^ 3 + a111 * x 1 ^ 3 + a222 * x 2 ^ 3 +
        3 * a001 * x 0 ^ 2 * x 1 + 3 * a011 * x 0 * x 1 ^ 2 +
        3 * a002 * x 0 ^ 2 * x 2 + 3 * a022 * x 0 * x 2 ^ 2 +
        3 * a112 * x 1 ^ 2 * x 2 + 3 * a122 * x 1 * x 2 ^ 2 +
        6 * a012 * x 0 * x 1 * x 2 := by
  rw [CubicTensor.homogForm_three_three_eq (symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _) x]
  simp [symmTensorThree]

private lemma ineq_of_strictlyCopos_symmTensorThree
    {a000 a111 a222 a001 a011 a002 a022 a112 a122 a012 : ℝ}
    (hcop :
      (symmTensorThree a000 a111 a222 a001 a011 a002 a022 a112 a122 a012).IsStrictlyCopositive)
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    0 < a000 * x₁ ^ 3 + a111 * x₂ ^ 3 + a222 * x₃ ^ 3 +
      3 * a001 * x₁ ^ 2 * x₂ + 3 * a011 * x₁ * x₂ ^ 2 +
      3 * a002 * x₁ ^ 2 * x₃ + 3 * a022 * x₁ * x₃ ^ 2 +
      3 * a112 * x₂ ^ 2 * x₃ + 3 * a122 * x₂ * x₃ ^ 2 +
      6 * a012 * x₁ * x₂ * x₃ := by
  have hx0 : ∀ i : Fin 3, 0 ≤ (![x₁, x₂, x₃] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hx₁, hx₂, hx₃]
  have hx_ne : (![x₁, x₂, x₃] : Fin 3 → ℝ) ≠ 0 := fun e ↦
    hne ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
  have hpos := hcop ![x₁, x₂, x₃] hx0 hx_ne
  rwa [symmTensorThree_homogForm] at hpos

private lemma strictlyCopos_of_scaled_canonical {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (ha0 : 0 < A ![0, 0, 0]) (ha1 : 0 < A ![1, 1, 1]) (ha2 : 0 < A ![2, 2, 2])
    (b001 b011 b002 b022 b112 b122 b012 : ℝ)
    (hb001 : b001 ≤ A ![0, 0, 1] / (A ![0, 0, 0] ^ 2 * A ![1, 1, 1]) ^ ((1 : ℝ) / 3))
    (hb011 : b011 ≤ A ![0, 1, 1] / (A ![0, 0, 0] * A ![1, 1, 1] ^ 2) ^ ((1 : ℝ) / 3))
    (hb002 : b002 ≤ A ![0, 0, 2] / (A ![0, 0, 0] ^ 2 * A ![2, 2, 2]) ^ ((1 : ℝ) / 3))
    (hb022 : b022 ≤ A ![0, 2, 2] / (A ![0, 0, 0] * A ![2, 2, 2] ^ 2) ^ ((1 : ℝ) / 3))
    (hb112 : b112 ≤ A ![1, 1, 2] / (A ![1, 1, 1] ^ 2 * A ![2, 2, 2]) ^ ((1 : ℝ) / 3))
    (hb122 : b122 ≤ A ![1, 2, 2] / (A ![1, 1, 1] * A ![2, 2, 2] ^ 2) ^ ((1 : ℝ) / 3))
    (hb012 : b012 ≤ A ![0, 1, 2] / (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3))
    (hcopB : (symmTensorThree 1 1 1 b001 b011 b002 b022 b112 b122 b012).IsStrictlyCopositive) :
    A.IsStrictlyCopositive := by
  intro x hx0 hx
  set a0 := A ![0, 0, 0]
  set a1 := A ![1, 1, 1]
  set a2 := A ![2, 2, 2]
  set c0 := a0 ^ ((1 : ℝ) / 3)
  set c1 := a1 ^ ((1 : ℝ) / 3)
  set c2 := a2 ^ ((1 : ℝ) / 3)
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos ha0 _
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos ha1 _
  have hc2 : 0 < c2 := Real.rpow_pos_of_pos ha2 _
  have hc0_cube : c0 ^ 3 = a0 := by
    dsimp only [c0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have hc1_cube : c1 ^ 3 = a1 := by
    dsimp only [c1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha1.le]
    norm_num
  have hc2_cube : c2 ^ 3 = a2 := by
    dsimp only [c2]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha2.le]
    norm_num
  have rpow_sq_mul (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      (u ^ 2 * v) ^ ((1 : ℝ) / 3) = (u ^ ((1 : ℝ) / 3)) ^ 2 * v ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (sq_nonneg u) hv.le, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
      ← Real.rpow_natCast (u ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hu.le, mul_comm ((2 : ℕ) : ℝ)]
  have rpow_mul_sq (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      (u * v ^ 2) ^ ((1 : ℝ) / 3) = u ^ ((1 : ℝ) / 3) * (v ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [mul_comm u (v ^ 2), rpow_sq_mul v u hv hu, mul_comm]
  have rpow_triple (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      (u * v * w) ^ ((1 : ℝ) / 3) = u ^ ((1 : ℝ) / 3) * v ^ ((1 : ℝ) / 3) * w ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (mul_pos hu hv).le hw.le, Real.mul_rpow hu.le hv.le]
  have h001 : b001 * (c0 ^ 2 * c1) ≤ A ![0, 0, 1] := by
    rw [rpow_sq_mul a0 a1 ha0 ha1] at hb001
    exact (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hc0.ne') hc1)).mp hb001
  have h011 : b011 * (c0 * c1 ^ 2) ≤ A ![0, 1, 1] := by
    rw [rpow_mul_sq a0 a1 ha0 ha1] at hb011
    exact (le_div_iff₀ (mul_pos hc0 (sq_pos_of_ne_zero hc1.ne'))).mp hb011
  have h002 : b002 * (c0 ^ 2 * c2) ≤ A ![0, 0, 2] := by
    rw [rpow_sq_mul a0 a2 ha0 ha2] at hb002
    exact (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hc0.ne') hc2)).mp hb002
  have h022 : b022 * (c0 * c2 ^ 2) ≤ A ![0, 2, 2] := by
    rw [rpow_mul_sq a0 a2 ha0 ha2] at hb022
    exact (le_div_iff₀ (mul_pos hc0 (sq_pos_of_ne_zero hc2.ne'))).mp hb022
  have h112 : b112 * (c1 ^ 2 * c2) ≤ A ![1, 1, 2] := by
    rw [rpow_sq_mul a1 a2 ha1 ha2] at hb112
    exact (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hc1.ne') hc2)).mp hb112
  have h122 : b122 * (c1 * c2 ^ 2) ≤ A ![1, 2, 2] := by
    rw [rpow_mul_sq a1 a2 ha1 ha2] at hb122
    exact (le_div_iff₀ (mul_pos hc1 (sq_pos_of_ne_zero hc2.ne'))).mp hb122
  have h012 : b012 * (c0 * c1 * c2) ≤ A ![0, 1, 2] := by
    rw [rpow_triple a0 a1 a2 ha0 ha1 ha2] at hb012
    exact (le_div_iff₀ (mul_pos (mul_pos hc0 hc1) hc2)).mp hb012
  let y : Fin 3 → ℝ := ![c0 * x 0, c1 * x 1, c2 * x 2]
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by
    fin_cases i
    · exact mul_nonneg hc0.le (hx0 0)
    · exact mul_nonneg hc1.le (hx0 1)
    · exact mul_nonneg hc2.le (hx0 2)
  have hy_ne : y ≠ 0 := fun e ↦ hx (funext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp (congrFun e 0)).resolve_left hc0.ne'
    · exact (mul_eq_zero.mp (congrFun e 1)).resolve_left hc1.ne'
    · exact (mul_eq_zero.mp (congrFun e 2)).resolve_left hc2.ne')
  have hBpos := hcopB y hy0 hy_ne
  rw [symmTensorThree_homogForm] at hBpos
  rw [CubicTensor.homogForm_three_three_eq hA x]
  have hy0_eq : y 0 = c0 * x 0 := rfl
  have hy1_eq : y 1 = c1 * x 1 := rfl
  have hy2_eq : y 2 = c2 * x 2 := rfl
  rw [hy0_eq, hy1_eq, hy2_eq] at hBpos
  have t0 : 1 * (c0 * x 0) ^ 3 = a0 * x 0 ^ 3 := by rw [← hc0_cube]; ring
  have t1 : 1 * (c1 * x 1) ^ 3 = a1 * x 1 ^ 3 := by rw [← hc1_cube]; ring
  have t2 : 1 * (c2 * x 2) ^ 3 = a2 * x 2 ^ 3 := by rw [← hc2_cube]; ring
  have t3 : 3 * b001 * (c0 * x 0) ^ 2 * (c1 * x 1) ≤ 3 * A ![0, 0, 1] * x 0 ^ 2 * x 1 := by
    have heq : 3 * b001 * (c0 * x 0) ^ 2 * (c1 * x 1) =
        3 * (b001 * (c0 ^ 2 * c1)) * (x 0 ^ 2 * x 1) := by ring
    rw [heq, show 3 * A ![0, 0, 1] * x 0 ^ 2 * x 1 =
      3 * A ![0, 0, 1] * (x 0 ^ 2 * x 1) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h001 (by norm_num))
      (mul_nonneg (sq_nonneg (x 0)) (hx0 1))
  have t4 : 3 * b011 * (c0 * x 0) * (c1 * x 1) ^ 2 ≤ 3 * A ![0, 1, 1] * x 0 * x 1 ^ 2 := by
    have heq : 3 * b011 * (c0 * x 0) * (c1 * x 1) ^ 2 =
        3 * (b011 * (c0 * c1 ^ 2)) * (x 0 * x 1 ^ 2) := by ring
    rw [heq, show 3 * A ![0, 1, 1] * x 0 * x 1 ^ 2 =
      3 * A ![0, 1, 1] * (x 0 * x 1 ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h011 (by norm_num))
      (mul_nonneg (hx0 0) (sq_nonneg (x 1)))
  have t5 : 3 * b002 * (c0 * x 0) ^ 2 * (c2 * x 2) ≤ 3 * A ![0, 0, 2] * x 0 ^ 2 * x 2 := by
    have heq : 3 * b002 * (c0 * x 0) ^ 2 * (c2 * x 2) =
        3 * (b002 * (c0 ^ 2 * c2)) * (x 0 ^ 2 * x 2) := by ring
    rw [heq, show 3 * A ![0, 0, 2] * x 0 ^ 2 * x 2 =
      3 * A ![0, 0, 2] * (x 0 ^ 2 * x 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h002 (by norm_num))
      (mul_nonneg (sq_nonneg (x 0)) (hx0 2))
  have t6 : 3 * b022 * (c0 * x 0) * (c2 * x 2) ^ 2 ≤ 3 * A ![0, 2, 2] * x 0 * x 2 ^ 2 := by
    have heq : 3 * b022 * (c0 * x 0) * (c2 * x 2) ^ 2 =
        3 * (b022 * (c0 * c2 ^ 2)) * (x 0 * x 2 ^ 2) := by ring
    rw [heq, show 3 * A ![0, 2, 2] * x 0 * x 2 ^ 2 =
      3 * A ![0, 2, 2] * (x 0 * x 2 ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h022 (by norm_num))
      (mul_nonneg (hx0 0) (sq_nonneg (x 2)))
  have t7 : 3 * b112 * (c1 * x 1) ^ 2 * (c2 * x 2) ≤ 3 * A ![1, 1, 2] * x 1 ^ 2 * x 2 := by
    have heq : 3 * b112 * (c1 * x 1) ^ 2 * (c2 * x 2) =
        3 * (b112 * (c1 ^ 2 * c2)) * (x 1 ^ 2 * x 2) := by ring
    rw [heq, show 3 * A ![1, 1, 2] * x 1 ^ 2 * x 2 =
      3 * A ![1, 1, 2] * (x 1 ^ 2 * x 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h112 (by norm_num))
      (mul_nonneg (sq_nonneg (x 1)) (hx0 2))
  have t8 : 3 * b122 * (c1 * x 1) * (c2 * x 2) ^ 2 ≤ 3 * A ![1, 2, 2] * x 1 * x 2 ^ 2 := by
    have heq : 3 * b122 * (c1 * x 1) * (c2 * x 2) ^ 2 =
        3 * (b122 * (c1 * c2 ^ 2)) * (x 1 * x 2 ^ 2) := by ring
    rw [heq, show 3 * A ![1, 2, 2] * x 1 * x 2 ^ 2 =
      3 * A ![1, 2, 2] * (x 1 * x 2 ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h122 (by norm_num))
      (mul_nonneg (hx0 1) (sq_nonneg (x 2)))
  have t9 : 6 * b012 * (c0 * x 0) * (c1 * x 1) * (c2 * x 2) ≤
      6 * A ![0, 1, 2] * x 0 * x 1 * x 2 := by
    have heq : 6 * b012 * (c0 * x 0) * (c1 * x 1) * (c2 * x 2) =
        6 * (b012 * (c0 * c1 * c2)) * (x 0 * x 1 * x 2) := by ring
    rw [heq, show 6 * A ![0, 1, 2] * x 0 * x 1 * x 2 =
      6 * A ![0, 1, 2] * (x 0 * x 1 * x 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h012 (by norm_num))
      (mul_nonneg (mul_nonneg (hx0 0) (hx0 1)) (hx0 2))
  linarith

private lemma cor_permute_helper {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (b001 b011 b002 b022 b112 b122 b012 : ℝ)
    (ha_diag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (h001 : b001 * (A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s])
    (h011 : b011 * (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s])
    (h002 : b002 * (A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t])
    (h022 : b022 * (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t])
    (h112 : b112 * (A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t])
    (h122 : b122 * (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t])
    (h012 : b012 * (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2])
    (hcopB : (symmTensorThree 1 1 1 b001 b011 b002 b022 b112 b122 b012).IsStrictlyCopositive) :
    A.IsStrictlyCopositive := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm_fin3_eq r s t hrs hst hrt
  set B := permTensor A σ
  have hB : B.IsSymmetric := isSymmetric_permTensor hA σ
  rw [← strictlyCopositive_permTensor A σ]
  have hB0 : B ![0, 0, 0] = A ![r, r, r] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0])
  have hB1 : B ![1, 1, 1] = A ![s, s, s] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h1])
  have hB2 : B ![2, 2, 2] = A ![t, t, t] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h2])
  have hB001 : B ![0, 0, 1] = A ![r, r, s] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h1])
  have hB011 : B ![0, 1, 1] = A ![r, s, s] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h1])
  have hB002 : B ![0, 0, 2] = A ![r, r, t] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h2])
  have hB022 : B ![0, 2, 2] = A ![r, t, t] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h0, h2])
  have hB112 : B ![1, 1, 2] = A ![s, s, t] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h1, h2])
  have hB122 : B ![1, 2, 2] = A ![s, t, t] := by
    simpa [B, permTensor_apply] using congrArg A (funext fun k ↦ by fin_cases k <;> simp [h1, h2])
  have hB012 : B ![0, 1, 2] = A ![0, 1, 2] := permTensor_012_eq hA σ
  have hBprod : B ![0, 0, 0] * B ![1, 1, 1] * B ![2, 2, 2] =
      A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2] := by
    rw [hB0, hB1, hB2]
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases s with rfl | rfl | rfl <;>
      rcases fin3_cases t with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hrs
      | exact absurd rfl hst
      | exact absurd rfl hrt
      | ring
  have haB0 : 0 < B ![0, 0, 0] := hB0 ▸ ha_diag r
  have haB1 : 0 < B ![1, 1, 1] := hB1 ▸ ha_diag s
  have haB2 : 0 < B ![2, 2, 2] := hB2 ▸ ha_diag t
  refine strictlyCopos_of_scaled_canonical hB haB0 haB1 haB2 b001 b011 b002 b022 b112 b122 b012
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcopB
  · change b001 ≤ B ![0, 0, 1] / (B ![0, 0, 0] ^ 2 * B ![1, 1, 1]) ^ ((1 : ℝ) / 3)
    rw [hB0, hB1, hB001]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_ne_zero (ha_diag r).ne')
      (ha_diag s)) _)).mpr h001
  · change b011 ≤ B ![0, 1, 1] / (B ![0, 0, 0] * B ![1, 1, 1] ^ 2) ^ ((1 : ℝ) / 3)
    rw [hB0, hB1, hB011]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (ha_diag r)
      (sq_pos_of_ne_zero (ha_diag s).ne')) _)).mpr h011
  · change b002 ≤ B ![0, 0, 2] / (B ![0, 0, 0] ^ 2 * B ![2, 2, 2]) ^ ((1 : ℝ) / 3)
    rw [hB0, hB2, hB002]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_ne_zero (ha_diag r).ne')
      (ha_diag t)) _)).mpr h002
  · change b022 ≤ B ![0, 2, 2] / (B ![0, 0, 0] * B ![2, 2, 2] ^ 2) ^ ((1 : ℝ) / 3)
    rw [hB0, hB2, hB022]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (ha_diag r)
      (sq_pos_of_ne_zero (ha_diag t).ne')) _)).mpr h022
  · change b112 ≤ B ![1, 1, 2] / (B ![1, 1, 1] ^ 2 * B ![2, 2, 2]) ^ ((1 : ℝ) / 3)
    rw [hB1, hB2, hB112]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_ne_zero (ha_diag s).ne')
      (ha_diag t)) _)).mpr h112
  · change b122 ≤ B ![1, 2, 2] / (B ![1, 1, 1] * B ![2, 2, 2] ^ 2) ^ ((1 : ℝ) / 3)
    rw [hB1, hB2, hB122]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (ha_diag s)
      (sq_pos_of_ne_zero (ha_diag t).ne')) _)).mpr h122
  · change b012 ≤ B ![0, 1, 2] / (B ![0, 0, 0] * B ![1, 1, 1] * B ![2, 2, 2]) ^ ((1 : ℝ) / 3)
    rw [hBprod, hB012]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (mul_pos (ha_diag 0) (ha_diag 1))
      (ha_diag 2)) _)).mpr h012

private lemma ge_neg_one_of_mem_three {x : ℝ} (hx : x ∈ ({-1, 0, 1} : Set ℝ)) : -1 ≤ x := by
  have h : x = -1 ∨ x = 0 ∨ x = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  rcases h with rfl | rfl | rfl <;> norm_num

private lemma symmTensorThree_pm1_copos_of_thm31 (b001 b002 b112 b122 : ℝ)
    (h001 : b001 ∈ ({-1, 0, 1} : Set ℝ)) (h002 : b002 ∈ ({-1, 0, 1} : Set ℝ))
    (h112 : b112 ∈ ({-1, 0, 1} : Set ℝ)) (h122 : b122 ∈ ({-1, 0, 1} : Set ℝ))
    (hpair12 : 0 ≤ b112 + b122)
    (hrem : (0 ≤ b001 + b002) ∨
      (b122 = 1 ∧ b112 = 1 ∧ ((b001 = 0 ∧ b002 = -1) ∨ (b001 = -1 ∧ b002 = 0)))) :
    (symmTensorThree 1 1 1 b001 1 b002 1 b112 b122 (-1)).IsStrictlyCopositive := by
  have h1mem : (1 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  have hn1mem : (-1 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  have hsym := symmTensorThree_isSymmetric 1 1 1 b001 1 b002 1 b112 b122 (-1)
  have hvals := symmTensorThree_mem_three h1mem h1mem h1mem h001 h1mem h002
    h1mem h112 h122 hn1mem
  have h31 := thm31 hsym hvals (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
    (by simp [symmTensorThree]) (by simp [symmTensorThree]) (by simp [symmTensorThree])
  refine h31.mpr ⟨⟨fun i ↦ by fin_cases i <;> simp [symmTensorThree], fun i j hij ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
    · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
    · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
    · exact absurd rfl hij
    · simpa [symmTensorThree] using hpair12
    · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
    · simpa [symmTensorThree] using by linarith
    · exact absurd rfl hij
  · simpa [symmTensorThree] using hrem

private lemma symmTensorThree_pm1_copos_of_thm32 (b001 b002 b112 b122 : ℝ)
    (h001 : b001 ∈ ({-1, 0, 1} : Set ℝ)) (h002 : b002 ∈ ({-1, 0, 1} : Set ℝ))
    (h112 : b112 ∈ ({-1, 0, 1} : Set ℝ)) (h122 : b122 ∈ ({-1, 0, 1} : Set ℝ))
    (hpair12 : 0 ≤ b112 + b122) (hsum : -1 ≤ b001 + b002) :
    (symmTensorThree 1 1 1 b001 1 b002 1 b112 b122 0).IsStrictlyCopositive := by
  have h1mem : (1 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  have h0mem : (0 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  have hsym := symmTensorThree_isSymmetric 1 1 1 b001 1 b002 1 b112 b122 0
  have hvals := symmTensorThree_mem_three h1mem h1mem h1mem h001 h1mem h002
    h1mem h112 h122 h0mem
  have h32 := thm32 hsym hvals (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
    (by simp [symmTensorThree]) (by simp [symmTensorThree]) (by simp [symmTensorThree])
  refine h32.mpr ⟨⟨fun i ↦ by fin_cases i <;> simp [symmTensorThree], fun i j hij ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
    · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
    · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
    · exact absurd rfl hij
    · simpa [symmTensorThree] using hpair12
    · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
    · simpa [symmTensorThree] using by linarith
    · exact absurd rfl hij
  · simpa [symmTensorThree] using hsum

private lemma symmTensorThree_pm1_copos_of_thm33 (b001 b002 b112 b122 : ℝ)
    (h001 : b001 ∈ ({-1, 0, 1} : Set ℝ)) (h002 : b002 ∈ ({-1, 0, 1} : Set ℝ))
    (h112 : b112 ∈ ({-1, 0, 1} : Set ℝ)) (h122 : b122 ∈ ({-1, 0, 1} : Set ℝ))
    (hpair12 : 0 ≤ b112 + b122) :
    (symmTensorThree 1 1 1 b001 1 b002 1 b112 b122 1).IsStrictlyCopositive := by
  have h1mem : (1 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) := by simp
  have hsym := symmTensorThree_isSymmetric 1 1 1 b001 1 b002 1 b112 b122 1
  have hvals := symmTensorThree_mem_three h1mem h1mem h1mem h001 h1mem h002
    h1mem h112 h122 h1mem
  have h33 := thm33 hsym hvals ⟨0, 1, 2, by decide, by decide, by decide,
    by simp [symmTensorThree], by simp [symmTensorThree], by simp [symmTensorThree]⟩
  refine h33.mpr ⟨fun i ↦ by fin_cases i <;> simp [symmTensorThree], fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
  · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
  · have := ge_neg_one_of_mem_three h001; simpa [symmTensorThree] using by linarith
  · exact absurd rfl hij
  · simpa [symmTensorThree] using hpair12
  · have := ge_neg_one_of_mem_three h002; simpa [symmTensorThree] using by linarith
  · simpa [symmTensorThree] using by linarith
  · exact absurd rfl hij

end Helpers

/-! ### Corollary 3.5: Strict Ternary Cubic Polynomial Inequalities -/

section Cor35

private lemma tensor_c35_1_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 1 1 (-1) 1 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 (-1) 1 (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c35_1_swap_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 1 1 1 (-1) (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 (-1) 1 1 (-1) (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c35_2_strictlyCopos :
    (symmTensorThree 1 1 1 1 1 (-1) 1 (-1) 1 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 1 (-1) (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c35_3_strictlyCopos :
    (symmTensorThree 1 1 1 0 1 (-1) 1 1 1 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 0 (-1) 1 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)

private lemma tensor_c35_4_left_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 0 1 (-1) 1 0).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm32 (-1) 0 (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num)

private lemma tensor_c35_4_left_swap_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 0 1 1 (-1) 0).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm32 (-1) 0 1 (-1) (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num)

private lemma tensor_c35_4_right_strictlyCopos :
    (symmTensorThree 1 1 1 0 1 (-1) 1 (-1) 1 0).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm32 0 (-1) (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num)

private lemma tensor_c35_5_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 (-1) 1 (-1) 1 1).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm33 (-1) (-1) (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num)

private lemma tensor_c35_5_swap_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 (-1) 1 1 (-1) 1).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm33 (-1) (-1) 1 (-1) (by simp) (by simp) (by simp) (by simp)
    (by norm_num)

/-- Corollary 3.5(1): `12 x₁ x₂ x₃ + 6 x₁² x₂ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq1 {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₂ + 6 * x₂ ^ 2 * x₃ < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_1_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(1) with `x₂² x₃` and `x₂ x₃²` interchanged. -/
theorem cor35_ineq1_swap {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₂ + 6 * x₂ * x₃ ^ 2 < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_1_swap_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(2): `12 x₁ x₂ x₃ + 6 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq2 {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_2_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(2) with `x₂² x₃` and `x₂ x₃²` interchanged. -/
theorem cor35_ineq2_swap {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 < (x₁ + x₂ + x₃) ^ 3 := by
  have h := cor35_ineq1 hx₁ hx₃ hx₂ (fun ⟨h1, h3, h2⟩ ↦ hne ⟨h1, h2, h3⟩)
  linarith [show (x₁ + x₃ + x₂) ^ 3 = (x₁ + x₂ + x₃) ^ 3 by ring,
    show 12 * x₁ * x₃ * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₃ ^ 2 * x₂ =
      12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 by ring]

/-- Corollary 3.5(3): `12 x₁ x₂ x₃ + 6 x₁² x₃ + 3 x₁² x₂ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq3 {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    12 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₃ + 3 * x₁ ^ 2 * x₂ < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_3_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(4) source counterexample: the literal printed inequality
`6 x₁ x₂ x₃ + 3 x₁² x₃ + 6 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` fails at `(2, 0, 1)`. -/
theorem cor35_ineq4_counterexample :
    ∃ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0) ∧
      (x₁ + x₂ + x₃) ^ 3 ≤ 6 * x₁ * x₂ * x₃ + 3 * x₁ ^ 2 * x₃ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ :=
  ⟨2, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Corollary 3.5(5) source counterexample: the literal printed inequality
`6 x₁² x₃ + 6 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` fails at `(2, 0, 1)`. -/
theorem cor35_ineq5_counterexample :
    ∃ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0) ∧
      (x₁ + x₂ + x₃) ^ 3 ≤ 6 * x₁ ^ 2 * x₃ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ :=
  ⟨2, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Corollary 3.5(4) repaired (variant A):
`6 x₁ x₂ x₃ + 6 x₁² x₂ + 3 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq4_repaired_left {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₂ + 3 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ <
      (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_4_left_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(4) repaired (variant A, with `x₂² x₃` and `x₂ x₃²` interchanged). -/
theorem cor35_ineq4_repaired_left_swap {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ * x₂ * x₃ + 6 * x₁ ^ 2 * x₂ + 3 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_4_left_swap_strictlyCopos
    hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(4) repaired (variant B):
`6 x₁ x₂ x₃ + 3 x₁² x₂ + 6 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq4_repaired_right {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ * x₂ * x₃ + 3 * x₁ ^ 2 * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ <
      (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_4_right_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(4) repaired (variant B, with `x₂² x₃` and `x₂ x₃²` interchanged). -/
theorem cor35_ineq4_repaired_right_swap {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ * x₂ * x₃ + 3 * x₁ ^ 2 * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 3 := by
  have h := cor35_ineq4_repaired_left hx₁ hx₃ hx₂ (fun ⟨h1, h3, h2⟩ ↦ hne ⟨h1, h2, h3⟩)
  linarith [show (x₁ + x₃ + x₂) ^ 3 = (x₁ + x₂ + x₃) ^ 3 by ring,
    show 6 * x₁ * x₃ * x₂ + 6 * x₁ ^ 2 * x₃ + 3 * x₁ ^ 2 * x₂ + 6 * x₃ ^ 2 * x₂ =
      6 * x₁ * x₂ * x₃ + 3 * x₁ ^ 2 * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 by ring]

/-- Corollary 3.5(5) repaired:
`6 x₁² x₂ + 6 x₁² x₃ + 6 x₂² x₃ < (x₁ + x₂ + x₃)³` on `ℝ₊³ \ {0}`. -/
theorem cor35_ineq5_repaired {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ ^ 2 * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ ^ 2 * x₃ < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_5_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Corollary 3.5(5) repaired with `x₂² x₃` and `x₂ x₃²` interchanged. -/
theorem cor35_ineq5_repaired_swap {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    6 * x₁ ^ 2 * x₂ + 6 * x₁ ^ 2 * x₃ + 6 * x₂ * x₃ ^ 2 < (x₁ + x₂ + x₃) ^ 3 := by
  have h := ineq_of_strictlyCopos_symmTensorThree tensor_c35_5_swap_strictlyCopos hx₁ hx₂ hx₃ hne
  rw [cube_add_sub_homog]; linarith

/-- Triadic cyclic invariance helper for Corollary 3.5 strict ternary cubic inequalities:
if `f x₁ x₂ x₃` holds on `ℝ₊³ \ {0}`, then both cyclic shifts `(x₂, x₃, x₁)` and `(x₃, x₁, x₂)`
also hold on `ℝ₊³ \ {0}`. -/
theorem cor35_triadic_exchange {f : ℝ → ℝ → ℝ → Prop}
    (hf : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0) →
      f x₁ x₂ x₃)
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hne : ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0)) :
    f x₂ x₃ x₁ ∧ f x₃ x₁ x₂ :=
  ⟨hf x₂ x₃ x₁ hx₂ hx₃ hx₁ (fun ⟨h2, h3, h1⟩ ↦ hne ⟨h1, h2, h3⟩),
   hf x₃ x₁ x₂ hx₃ hx₁ hx₂ (fun ⟨h3, h1, h2⟩ ↦ hne ⟨h1, h2, h3⟩)⟩

/-- Arbitrary variable-permutation invariance for Corollary 3.5 strict ternary cubic
inequalities on `ℝ₊³ \ {0}`. -/
theorem cor35_perm_exchange {f : ℝ → ℝ → ℝ → Prop}
    (hf : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → ¬ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0) →
      f x₁ x₂ x₃)
    (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) :
    f (x (σ 0)) (x (σ 1)) (x (σ 2)) :=
  hf _ _ _ (hx (σ 0)) (hx (σ 1)) (hx (σ 2)) fun ⟨h0, h1, h2⟩ ↦ hne (funext fun i ↦ by
    have : ∃ k : Fin 3, σ k = i := ⟨σ.symm i, σ.apply_symm_apply i⟩
    rcases this with ⟨k, rfl⟩
    fin_cases k <;> simp [h0, h1, h2])

end Cor35

/-! ### Corollaries 3.6, 3.7, 3.8, and 3.9: Criteria for General Positive-Diagonal Tensors -/

section Cor36to39

private lemma tensor_c36_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 (-1) 1 (-1) 1 1).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm33 (-1) (-1) (-1) 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num)

private lemma tensor_c37_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 (-1) 1 0 0 1).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm33 (-1) (-1) 0 0 (by simp) (by simp) (by simp) (by simp)
    (by norm_num)

private lemma tensor_c38_b1_strictlyCopos :
    (symmTensorThree 1 1 1 1 1 (-1) 1 (-1) 1 (-1)).IsStrictlyCopositive :=
  tensor_c35_2_strictlyCopos

private lemma tensor_c38_b2_rep_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 0 1 1 1 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 (-1) 0 1 1 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)

private lemma tensor_c38_b3_strictlyCopos :
    (symmTensorThree 1 1 1 0 1 0 1 1 (-1) (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 0 0 1 (-1) (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c38_b4_strictlyCopos :
    (symmTensorThree 1 1 1 1 1 (-1) 1 0 0 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 1 (-1) 0 0 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c38_b5_strictlyCopos :
    (symmTensorThree 1 1 1 0 1 0 1 0 0 (-1)).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm31 0 0 0 0 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (Or.inl (by norm_num))

private lemma tensor_c39_b1_strictlyCopos :
    (symmTensorThree 1 1 1 0 1 (-1) 1 0 0 0).IsStrictlyCopositive :=
  symmTensorThree_pm1_copos_of_thm32 0 (-1) 0 0 (by simp) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num)

private lemma tensor_c39_b2_strictlyCopos :
    (symmTensorThree 1 1 1 (-1) 1 0 1 (-1) 1 0).IsStrictlyCopositive :=
  tensor_c35_4_left_strictlyCopos

/-- Corollary 3.6: positive-diagonal symmetric tensor criterion with
`(a₁₁₁ a₂₂₂ a₃₃₃)^{1/3} ≤ a₁₂₃`. -/
theorem cor36 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      -(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
      -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
      -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
      (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t] ∧
      (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2]) :
    A.IsStrictlyCopositive := by
  rcases hcond with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, hrrs, hrrt, hsst, hstt, h012⟩
  exact cor_permute_helper hA hrs hst hrt (-1) 1 (-1) 1 (-1) 1 1 hdiag
    (by simpa using hrrs) (by simpa using hrss) (by simpa using hrrt) (by simpa using hrtt)
    (by simpa using hsst) (by simpa using hstt) (by simpa using h012) tensor_c36_strictlyCopos

/-- Corollary 3.7: positive-diagonal symmetric tensor criterion with `(a₁₁₁ a₂₂₂ a₃₃₃)^{1/3} ≤ a₁₂₃`
and nonnegative `a_{sst}, a_{stt}`. -/
theorem cor37 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (h123 : (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2])
    (hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      -(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
      -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
      0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]) :
    A.IsStrictlyCopositive := by
  rcases hcond with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, hrrs, hrrt, hsst, hstt⟩
  exact cor_permute_helper hA hrs hst hrt (-1) 1 (-1) 1 0 0 1 hdiag
    (by simpa using hrrs) (by simpa using hrss) (by simpa using hrrt) (by simpa using hrtt)
    (by simpa using hsst) (by simpa using hstt) (by simpa using h123) tensor_c37_strictlyCopos

/-- Corollary 3.8 bullet 2 counterexample: a symmetric `S_{3,3}` tensor with positive diagonals,
`-(a₁₁₁ a₂₂₂ a₃₃₃)^{1/3} ≤ a₁₂₃`, `(a_{rrr} a_{sss}^2)^{1/3} ≤ a_{rss}`,
`(a_{rrr} a_{ttt}^2)^{1/3} ≤ a_{rtt}`, and literal bullet-2 bounds
`-(a_{rrr}^2 a_{sss})^{1/3} ≤ a_{rrs}`, `0 ≤ a_{rrt}`, `(a_{sss}^2 a_{ttt})^{1/3} ≤ a_{sst}`,
`-(a_{sss} a_{ttt}^2)^{1/3} ≤ a_{stt}` fails strict copositivity at `![2, 1, 1]` (value `-2`). -/
theorem cor38_bullet2_counterexample :
    ∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
      (∀ i : Fin 3, 0 < A ![i, i, i]) ∧
      -(A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2] ∧
      (∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
        (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
        (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
        -(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
        0 ≤ A ![r, r, t] ∧
        (A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
        -(A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∧
      ¬ A.IsStrictlyCopositive := by
  let A := symmTensorThree 1 1 1 (-1) 1 0 1 1 (-1) (-1)
  refine ⟨A, symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _,
    fun i ↦ by fin_cases i <;> simp [A, symmTensorThree],
    by norm_num [A, symmTensorThree],
    ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩, fun hcop ↦ ?_⟩
  · refine ⟨by norm_num [A, symmTensorThree], by norm_num [A, symmTensorThree],
      by norm_num [A, symmTensorThree], by norm_num [A, symmTensorThree],
      by norm_num [A, symmTensorThree], by norm_num [A, symmTensorThree]⟩
  · have hpos := hcop ![2, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0)
    rw [symmTensorThree_homogForm] at hpos
    norm_num at hpos

/-- Corollary 3.8 (repaired): bullet 2 requires `(a_{sss} a_{ttt}^2)^{1/3} ≤ a_{stt}` (without
the minus sign, matching Theorem 3.1 case (2)), while bullets 1, 3, 4, and 5 hold as stated. -/
theorem cor38_repaired {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (h123 : -(A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2])
    (hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      (((A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
          -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∨
        (-(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          0 ≤ A ![r, r, t] ∧
          (A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∨
        (0 ≤ A ![r, r, s] ∧ 0 ≤ A ![r, r, t] ∧
          (A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          -(A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∨
        ((A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
          0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]) ∨
        (0 ≤ A ![r, r, s] ∧ 0 ≤ A ![r, r, t] ∧ 0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]))) :
    A.IsStrictlyCopositive := by
  rcases hcond with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, hcases⟩
  rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact cor_permute_helper hA hrs hst hrt 1 1 (-1) 1 (-1) 1 (-1) hdiag
      (by simpa using h1) (by simpa using hrss) (by simpa using h2) (by simpa using hrtt)
      (by simpa using h3) (by simpa using h4) (by simpa using h123) tensor_c38_b1_strictlyCopos
  · exact cor_permute_helper hA hrs hst hrt (-1) 1 0 1 1 1 (-1) hdiag
      (by simpa using h1) (by simpa using hrss) (by simpa using h2) (by simpa using hrtt)
      (by simpa using h3) (by simpa using h4) (by simpa using h123)
      tensor_c38_b2_rep_strictlyCopos
  · exact cor_permute_helper hA hrs hst hrt 0 1 0 1 1 (-1) (-1) hdiag
      (by simpa using h1) (by simpa using hrss) (by simpa using h2) (by simpa using hrtt)
      (by simpa using h3) (by simpa using h4) (by simpa using h123) tensor_c38_b3_strictlyCopos
  · exact cor_permute_helper hA hrs hst hrt 1 1 (-1) 1 0 0 (-1) hdiag
      (by simpa using h1) (by simpa using hrss) (by simpa using h2) (by simpa using hrtt)
      (by simpa using h3) (by simpa using h4) (by simpa using h123) tensor_c38_b4_strictlyCopos
  · exact cor_permute_helper hA hrs hst hrt 0 1 0 1 0 0 (-1) hdiag
      (by simpa using h1) (by simpa using hrss) (by simpa using h2) (by simpa using hrtt)
      (by simpa using h3) (by simpa using h4) (by simpa using h123) tensor_c38_b5_strictlyCopos

/-- Corollary 3.8 valid bullets (1, 3, 4, 5): any positive-diagonal symmetric tensor satisfying
one of the four valid bullets of Corollary 3.8 is strictly copositive. -/
theorem cor38_bullets_valid {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (h123 : -(A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2])
    (hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      (((A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
          -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∨
        (0 ≤ A ![r, r, s] ∧ 0 ≤ A ![r, r, t] ∧
          (A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          -(A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]) ∨
        ((A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
          0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]) ∨
        (0 ≤ A ![r, r, s] ∧ 0 ≤ A ![r, r, t] ∧ 0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]))) :
    A.IsStrictlyCopositive := by
  rcases hcond with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, h | h | h | h⟩
  · exact cor38_repaired hA hdiag h123 ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, Or.inl h⟩
  · exact cor38_repaired hA hdiag h123
      ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, Or.inr (Or.inr (Or.inl h))⟩
  · exact cor38_repaired hA hdiag h123
      ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  · exact cor38_repaired hA hdiag h123
      ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

/-- Corollary 3.9: positive-diagonal symmetric tensor criterion with `0 ≤ a₁₂₃`. -/
theorem cor39 {A : CubicTensor 3 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i])
    (h123 : 0 ≤ A ![0, 1, 2])
    (hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      ((0 ≤ A ![r, r, s] ∧
          -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
          0 ≤ A ![s, s, t] ∧ 0 ≤ A ![s, t, t]) ∨
        (-(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
          0 ≤ A ![r, r, t] ∧
          -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
          (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t]))) :
    A.IsStrictlyCopositive := by
  rcases hcond with ⟨r, s, t, hrs, hst, hrt, hrss, hrtt, h | h⟩
  · exact cor_permute_helper hA hrs hst hrt 0 1 (-1) 1 0 0 0 hdiag
      (by simpa using h.1) (by simpa using hrss) (by simpa using h.2.1) (by simpa using hrtt)
      (by simpa using h.2.2.1) (by simpa using h.2.2.2) (by simpa using h123)
      tensor_c39_b1_strictlyCopos
  · exact cor_permute_helper hA hrs hst hrt (-1) 1 0 1 (-1) 1 0 hdiag
      (by simpa using h.1) (by simpa using hrss) (by simpa using h.2.1) (by simpa using hrtt)
      (by simpa using h.2.2.1) (by simpa using h.2.2.2) (by simpa using h123)
      tensor_c39_b2_strictlyCopos

end Cor36to39

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma cbrt_eq_of_cube {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 3) :
    a ^ ((1 : ℝ) / 3) = b := by
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hb]
  norm_num

/-- Non-degenerate `{±1}` witness satisfying Corollary 3.4 with `a₁₂₃ = -1` and
`a_{rrs} * a_{rrt} = -1`. -/
theorem cor34_non_vacuous_neg123 :
    ∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
      (∀ idx : Fin 3 → Fin 3, |A idx| = 1) ∧
      A ![0, 1, 2] = -1 ∧ A ![0, 0, 1] * A ![0, 0, 2] = -1 ∧
      A.IsStrictlyCopositive := by
  let A := symmTensorThree 1 1 1 (-1) 1 1 1 (-1) 1 (-1)
  have hsym := symmTensorThree_isSymmetric 1 1 1 (-1) 1 1 1 (-1) 1 (-1)
  have habs : ∀ idx : Fin 3 → Fin 3, |A idx| = 1 := fun idx ↦ by
    rcases fin3_cases (idx 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (idx 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (idx 2) with h2 | h2 | h2 <;>
      simp [A, symmTensorThree, h0, h1, h2]
  have hcop : A.IsStrictlyCopositive :=
    (cor34 hsym habs (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
      (by simp [symmTensorThree]) (by simp [symmTensorThree])).mpr
      ⟨⟨fun i ↦ by fin_cases i <;> simp [symmTensorThree], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [symmTensorThree] at hij ⊢⟩,
        Or.inr ⟨by simp [symmTensorThree], Or.inr (by norm_num [symmTensorThree])⟩⟩
  exact ⟨A, hsym, habs, by simp [A, symmTensorThree], by norm_num [A, symmTensorThree], hcop⟩

/-- Non-degenerate inhomogeneous positive-diagonal witness satisfying Corollary 3.6
(with diagonal entries `(1, 8, 27)`, distinct from all `{±1, 0}` models). -/
theorem cor36_non_vacuous_inhomogeneous :
    ∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
      (∀ i : Fin 3, 0 < A ![i, i, i]) ∧
      (∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
        (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
        (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
        -(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
        -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
        -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
        (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t] ∧
        (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2]) ∧
      A.IsStrictlyCopositive := by
  let A := symmTensorThree 1 8 27 (-2) 4 (-3) 9 (-12) 18 6
  have hsym := symmTensorThree_isSymmetric 1 8 27 (-2) 4 (-3) 9 (-12) 18 6
  have hdiag : ∀ i : Fin 3, 0 < A ![i, i, i] := fun i ↦ by
    fin_cases i <;> norm_num [A, symmTensorThree]
  have hc4 : (1 * 8 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 4 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc9 : (1 * 27 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 9 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc2 : (1 ^ 2 * 8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc3 : (1 ^ 2 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc12 : (8 ^ 2 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 12 :=
    cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc18 : (8 * 27 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 18 :=
    cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc6 : (1 * 8 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 6 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hcond : ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      (A ![r, r, r] * A ![s, s, s] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, s, s] ∧
      (A ![r, r, r] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![r, t, t] ∧
      -(A ![r, r, r] ^ 2 * A ![s, s, s]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, s] ∧
      -(A ![r, r, r] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![r, r, t] ∧
      -(A ![s, s, s] ^ 2 * A ![t, t, t]) ^ ((1 : ℝ) / 3) ≤ A ![s, s, t] ∧
      (A ![s, s, s] * A ![t, t, t] ^ 2) ^ ((1 : ℝ) / 3) ≤ A ![s, t, t] ∧
      (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2] :=
    ⟨0, 1, 2, by decide, by decide, by decide, by
      simp only [A, symmTensorThree]
      norm_num [hc4, hc9, hc2, hc3, hc12, hc18, hc6]⟩
  exact ⟨A, hsym, hdiag, hcond, cor36 hsym hdiag hcond⟩

/-- Non-degenerate inhomogeneous positive-diagonal witnesses for Corollaries 3.7, 3.8 (repaired
bullet 2), and 3.9 with diagonal entries `(1, 8, 27)`. -/
theorem cor37_cor38_cor39_non_vacuous_inhomogeneous :
    (∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
        (∀ i : Fin 3, 0 < A ![i, i, i]) ∧
        (A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2] ∧
        A.IsStrictlyCopositive) ∧
      (∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
        (∀ i : Fin 3, 0 < A ![i, i, i]) ∧
        -(A ![0, 0, 0] * A ![1, 1, 1] * A ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤ A ![0, 1, 2] ∧
        A.IsStrictlyCopositive) ∧
      (∃ A : CubicTensor 3 3 ℝ, A.IsSymmetric ∧
        (∀ i : Fin 3, 0 < A ![i, i, i]) ∧
        0 ≤ A ![0, 1, 2] ∧ A.IsStrictlyCopositive) := by
  have hc4 : (1 * 8 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 4 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc9 : (1 * 27 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 9 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc2 : (1 ^ 2 * 8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc3 : (1 ^ 2 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc12 : (8 ^ 2 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 12 :=
    cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc18 : (8 * 27 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) = 18 :=
    cbrt_eq_of_cube (by norm_num) (by norm_num)
  have hc6 : (1 * 8 * 27 : ℝ) ^ ((1 : ℝ) / 3) = 6 := cbrt_eq_of_cube (by norm_num) (by norm_num)
  let A37 := symmTensorThree 1 8 27 (-2) 4 (-3) 9 0 0 6
  let A38 := symmTensorThree 1 8 27 (-2) 4 0 9 12 18 (-6)
  let A39 := symmTensorThree 1 8 27 0 4 (-3) 9 0 0 0
  have h123_37 : (A37 ![0, 0, 0] * A37 ![1, 1, 1] * A37 ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤
      A37 ![0, 1, 2] := by
    have h0 : A37 ![0, 0, 0] = 1 := by simp [A37, symmTensorThree]
    have h1 : A37 ![1, 1, 1] = 8 := by simp [A37, symmTensorThree]
    have h2 : A37 ![2, 2, 2] = 27 := by simp [A37, symmTensorThree]
    have h012 : A37 ![0, 1, 2] = 6 := by simp [A37, symmTensorThree]
    rw [h0, h1, h2, h012, hc6]
  have hcop37 : A37.IsStrictlyCopositive :=
    cor37 (symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _)
      (fun i ↦ by fin_cases i <;> norm_num [A37, symmTensorThree]) h123_37
      ⟨0, 1, 2, by decide, by decide, by decide, by
        have h0 : A37 ![0, 0, 0] = 1 := by simp [A37, symmTensorThree]
        have h1 : A37 ![1, 1, 1] = 8 := by simp [A37, symmTensorThree]
        have h2 : A37 ![2, 2, 2] = 27 := by simp [A37, symmTensorThree]
        have h011 : A37 ![0, 1, 1] = 4 := by simp [A37, symmTensorThree]
        have h022 : A37 ![0, 2, 2] = 9 := by simp [A37, symmTensorThree]
        have h001 : A37 ![0, 0, 1] = -2 := by simp [A37, symmTensorThree]
        have h002 : A37 ![0, 0, 2] = -3 := by simp [A37, symmTensorThree]
        have h112 : A37 ![1, 1, 2] = 0 := by simp [A37, symmTensorThree]
        have h122 : A37 ![1, 2, 2] = 0 := by simp [A37, symmTensorThree]
        rw [h0, h1, h2, h011, h022, h001, h002, h112, h122, hc4, hc9, hc2, hc3]
        norm_num⟩
  have h123_38 : -(A38 ![0, 0, 0] * A38 ![1, 1, 1] * A38 ![2, 2, 2]) ^ ((1 : ℝ) / 3) ≤
      A38 ![0, 1, 2] := by
    have h0 : A38 ![0, 0, 0] = 1 := by simp [A38, symmTensorThree]
    have h1 : A38 ![1, 1, 1] = 8 := by simp [A38, symmTensorThree]
    have h2 : A38 ![2, 2, 2] = 27 := by simp [A38, symmTensorThree]
    have h012 : A38 ![0, 1, 2] = -6 := by simp [A38, symmTensorThree]
    rw [h0, h1, h2, h012, hc6]
  have hcop38 : A38.IsStrictlyCopositive :=
    cor38_repaired (symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _)
      (fun i ↦ by fin_cases i <;> norm_num [A38, symmTensorThree]) h123_38
      ⟨0, 1, 2, by decide, by decide, by decide,
        by
          have h0 : A38 ![0, 0, 0] = 1 := by simp [A38, symmTensorThree]
          have h1 : A38 ![1, 1, 1] = 8 := by simp [A38, symmTensorThree]
          have h011 : A38 ![0, 1, 1] = 4 := by simp [A38, symmTensorThree]
          rw [h0, h1, h011, hc4],
        by
          have h0 : A38 ![0, 0, 0] = 1 := by simp [A38, symmTensorThree]
          have h2 : A38 ![2, 2, 2] = 27 := by simp [A38, symmTensorThree]
          have h022 : A38 ![0, 2, 2] = 9 := by simp [A38, symmTensorThree]
          rw [h0, h2, h022, hc9],
        Or.inr (Or.inl (by
          have h0 : A38 ![0, 0, 0] = 1 := by simp [A38, symmTensorThree]
          have h1 : A38 ![1, 1, 1] = 8 := by simp [A38, symmTensorThree]
          have h2 : A38 ![2, 2, 2] = 27 := by simp [A38, symmTensorThree]
          have h001 : A38 ![0, 0, 1] = -2 := by simp [A38, symmTensorThree]
          have h002 : A38 ![0, 0, 2] = 0 := by simp [A38, symmTensorThree]
          have h112 : A38 ![1, 1, 2] = 12 := by simp [A38, symmTensorThree]
          have h122 : A38 ![1, 2, 2] = 18 := by simp [A38, symmTensorThree]
          rw [h0, h1, h2, h001, h002, h112, h122, hc2, hc12, hc18]
          norm_num))⟩
  have h123_39 : 0 ≤ A39 ![0, 1, 2] := by simp [A39, symmTensorThree]
  have hcop39 : A39.IsStrictlyCopositive :=
    cor39 (symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _)
      (fun i ↦ by fin_cases i <;> norm_num [A39, symmTensorThree]) h123_39
      ⟨0, 1, 2, by decide, by decide, by decide,
        by
          have h0 : A39 ![0, 0, 0] = 1 := by simp [A39, symmTensorThree]
          have h1 : A39 ![1, 1, 1] = 8 := by simp [A39, symmTensorThree]
          have h011 : A39 ![0, 1, 1] = 4 := by simp [A39, symmTensorThree]
          rw [h0, h1, h011, hc4],
        by
          have h0 : A39 ![0, 0, 0] = 1 := by simp [A39, symmTensorThree]
          have h2 : A39 ![2, 2, 2] = 27 := by simp [A39, symmTensorThree]
          have h022 : A39 ![0, 2, 2] = 9 := by simp [A39, symmTensorThree]
          rw [h0, h2, h022, hc9],
        Or.inl (by
          have h0 : A39 ![0, 0, 0] = 1 := by simp [A39, symmTensorThree]
          have h2 : A39 ![2, 2, 2] = 27 := by simp [A39, symmTensorThree]
          have h001 : A39 ![0, 0, 1] = 0 := by simp [A39, symmTensorThree]
          have h002 : A39 ![0, 0, 2] = -3 := by simp [A39, symmTensorThree]
          have h112 : A39 ![1, 1, 2] = 0 := by simp [A39, symmTensorThree]
          have h122 : A39 ![1, 2, 2] = 0 := by simp [A39, symmTensorThree]
          rw [h0, h2, h001, h002, h112, h122, hc3]
          norm_num)⟩
  refine ⟨⟨A37, symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _,
      fun i ↦ by fin_cases i <;> norm_num [A37, symmTensorThree], h123_37, hcop37⟩,
    ⟨A38, symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _,
      fun i ↦ by fin_cases i <;> norm_num [A38, symmTensorThree], h123_38, hcop38⟩,
    ⟨A39, symmTensorThree_isSymmetric _ _ _ _ _ _ _ _ _ _,
      fun i ↦ by fin_cases i <;> norm_num [A39, symmTensorThree], h123_39, hcop39⟩⟩

end NonVacuity

end Papers.arxiv_2410_08750
