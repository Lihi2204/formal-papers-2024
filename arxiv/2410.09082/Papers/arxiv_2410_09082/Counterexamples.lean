module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Quadratic
public import Papers.arxiv_2410_09082.GeneralLinear
public import Papers.arxiv_2410_09082.MultiQuadratic

/-!
# Formal Counterexamples for Formalization Notes in `arXiv:2410.09082v1`

Machine-checked counterexamples demonstrating why each hypothesis refinement documented in
`README.md#formalization-notes` is mathematically necessary:

1. **Definition 1 (`iff` vs forward implication)**: on `ℝ` with `ρ(x) = |x|`, the convexity
   inequality `ρ(αu + βv) ≤ αρ(u) + βρ(v)` holds at `α = β = 1/4`, `u = v = 1`, even though
   `α + β = 1/2 ≠ 1`.
2. **Remark 1 (`|α| ≤ 1` with `ρ(αu) ≤ α ρ(u)` vs `|α| ρ(u)`)**: on `ℝ` with `ρ(x) = |x|`,
   `α = -1/2` satisfies `|α| ≤ 1` yet `ρ(α · 1) = 1/2 > -1/2 = α ρ(1)`.
3. **Corollaries 1, 3, and 4 (`E \ {0}` without `E ≠ {0}`)**: on `E = {0}` (which satisfies
   `IsSymmetricLinearClosed ℝ {0}`), `E \ {0} = ∅` makes any restricted power-product bound
   vacuous, while `f(x) = 1` fails both `IsQuadraticOn {0} f` and `IsMultiQuadraticOn m {0} f`.
4. **Theorem 2 (`M_α` exterior-ball restriction) & Corollary 2(i)–(ii)**:
   - When `E = {0}` and `α > 0`, `M_α = ∅`, so any inequality on `M_α × M_α` is vacuous; on `ℝ`,
     `φ(x) = if x = 0 then 1 else 0` satisfies the general linear equation on
     `M₁ = {x : ℝ | 1 ≤ |x|}` whenever `x + y ≠ 0` with `A = B = 1, C = 0`, yet violates
     `φ(0 + 0) = φ(0) + φ(0)`.
   - With `p = q = 0` (`p + q = 0 ≤ 0`), `φ(x) = if x = 0 then 0 else 1` satisfies
     `|φ(x + y) - φ(x) - φ(y)| ≤ 2 |x|^0 |y|^0` for all `x, y ∈ ℝ` yet is not additive.
   - With `a = b = A = B = 1, C = 0, α₀ = 2, p = q = 0, r = -1` (`p + q + r = -1 < 0`,
     `p + q = 0`), `φ(x) = if x = 1 then 1 else 0` satisfies Corollary 2(i)'s bound on
     `M₂ × M₂` off `x ± y = 0` yet is not additive.
   - With `p = q = r = -1` (`p + q < 0, p + q + r < 0`) and `a = b = 1` (resp. `a = 1, b = -1`),
     `φ(x) = if x = 0 then 1 else 0` satisfies Corollary 2(i)'s bound on `M₁ × M₁` off
     `x ± y = 0` yet fails at `(0, 0)`, showing `r < 0 → a ≠ b ∧ a ≠ -b` is necessary once
     `0 ^ r` singularities are guarded.
-/

public section

open Set
open NormedSpace

namespace Papers.arxiv_2410_09082

section Counterexamples

/-- **Note 1 counterexample**: in Definition 1, the convex modular
inequality `ρ(α u + β v) ≤ α ρ(u) + β ρ(v)` can hold for `α, β ≥ 0` with `α + β ≠ 1`. -/
theorem counterexample_def_one_iff :
    ∃ (α β u v : ℝ), 0 ≤ α ∧ 0 ≤ β ∧
      |α * u + β * v| ≤ α * |u| + β * |v| ∧ α + β ≠ 1 := by
  refine ⟨1 / 4, 1 / 4, 1, 1, by norm_num, by norm_num, ?_, by norm_num⟩
  norm_num

/-- **Note 2 counterexample**: in Remark 1 (line 164), `|α| ≤ 1` implies `ρ(α u) ≤ |α| ρ(u)`,
whereas `ρ(α u) ≤ α ρ(u)` fails for `-1 ≤ α < 0` such as `α = -1/2`. -/
theorem counterexample_remark_one_neg_scalar :
    ∃ (α u : ℝ), |α| ≤ 1 ∧ ¬ (|α * u| ≤ α * |u|) := by
  refine ⟨-1 / 2, 1, by norm_num, ?_⟩
  norm_num

/-- **Note 3 counterexample**: on `E = {0}` (which is `IsSymmetricLinearClosed ℝ {0}`), the
restricted domain `E \ {0}` is empty, so the restricted power-product bound holds vacuously for
the constant function `f(x) = 1`, which is neither quadratic nor $m$-quadratic on `E`. -/
theorem counterexample_zero_set_restricted_rpow :
    IsSymmetricLinearClosed ℝ ({0} : Set ℝ) ∧
    (∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({0} : Set ℝ), x ≠ 0 → y ≠ 0 →
      |quadraticDefect (fun _ : ℝ ↦ (1 : ℝ)) x y| ≤ 1 * |x| ^ (-1 : ℝ) * |y| ^ (-1 : ℝ)) ∧
    ¬ IsQuadraticOn ({0} : Set ℝ) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    ¬ IsMultiQuadraticOn 2 ({0} : Set ℝ) (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨⟨⟨0, rfl⟩, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_,
    fun k {x} hx ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [mem_singleton_iff] at hx ⊢
    simp [hx]
  · simp only [mem_singleton_iff] at hx hy ⊢
    simp [hx, hy]
  · simp only [mem_singleton_iff] at hx hy ⊢
    simp [hx, hy]
  · simp only [mem_singleton_iff] at hx ⊢
    simp [hx]
  · intro x hx _ _ hx0 _
    simp only [mem_singleton_iff] at hx
    exact absurd hx hx0
  · intro hq
    have h0 := hq 0 rfl 0 rfl
    norm_num at h0
  · intro hmq
    have h0 := hmq (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ rfl)
    have hsp2 : strictPairs 2 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hsp2, Finset.sum_singleton] at h0
    norm_num at h0

/-- **Note 4a counterexample**: in Theorem 2, when `E = {0}` and `α > 0`, the exterior ball
`M_α = {x ∈ E : α ≤ ‖x‖}` is empty so the control inequality on `M_α × M_α` holds vacuously.
Here, on `ℝ`, the indicator `φ(x) = if x = 0 then 1 else 0` satisfies the general linear equation
for all `x, y ∈ M₁` with `x + y ≠ 0` yet fails `φ(0 + 0) = φ(0) + φ(0)`. -/
theorem counterexample_generalLinear_exterior_ball :
    ∃ (φ : ℝ → ℝ),
      (∀ x : ℝ, (1 : ℝ) ≤ |x| → ∀ y : ℝ, (1 : ℝ) ≤ |y| →
        (1 : ℝ) • x + (1 : ℝ) • y ≠ 0 →
        generalLinearDefect (𝕜' := ℝ) (1 : ℝ) (1 : ℝ) 1 1 (0 : ℝ) φ x y = 0) ∧
      φ ((1 : ℝ) • (0 : ℝ) + (1 : ℝ) • (0 : ℝ)) ≠ (1 : ℝ) • φ 0 + (1 : ℝ) • φ 0 + 0 := by
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  refine ⟨φ, fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, abs_zero] at hy
      linarith
    have hxy0 : x + y ≠ 0 := by simpa only [one_smul] using hxy
    rw [generalLinearDefect_def]
    dsimp only [φ]
    simp only [one_smul, RCLike.ofReal_one, sub_zero]
    rw [ite_eq_right hxy0, ite_eq_right hx0, ite_eq_right hy0]
    ring
  · simp [φ]

/-- **Note 4b counterexample**: in Corollary 2(ii), non-strict `p + q ≤ 0` (`p = q = 0`) allows
the non-additive step function `φ(x) = if x = 0 then 0 else 1` to satisfy
`|φ(x + y) - φ(x) - φ(y)| ≤ 2 |x|^0 |y|^0` everywhere on `ℝ`. -/
theorem counterexample_generalLinear_rpow_non_strict :
    ∃ (φ : ℝ → ℝ),
      (∀ x y : ℝ,
        |generalLinearDefect (𝕜' := ℝ) (1 : ℝ) (1 : ℝ) 1 1 (0 : ℝ) φ x y| ≤
          2 * |x| ^ (0 : ℝ) * |y| ^ (0 : ℝ)) ∧
      φ (1 + 1) ≠ φ 1 + φ 1 := by
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  refine ⟨φ, fun x y ↦ ?_, ?_⟩
  · rw [generalLinearDefect_def]
    simp only [Real.rpow_zero, mul_one, one_smul, RCLike.ofReal_one, sub_zero]
    dsimp only [φ]
    split_ifs <;> norm_num
  · norm_num [φ]

/-- **Note 4c counterexample**: in Corollary 2(i), when `r < 0` and `a = ±b` (even off the
diagonals `x ± y = 0`), `p + q + r < 0` with `p + q = 0` fails. With `a = b = A = B = 1`, `C = 0`,
`α₀ = 2`, `θ = 1`, `p = q = 0`, and `r = -1` (`p + q + r = -1 < 0`, `p + q = 0`),
`φ(x) = if x = 1 then 1 else 0` satisfies the power bound on `M₂ × M₂` off `x ± y = 0` yet is
not additive (`φ(1 + 1) ≠ φ 1 + φ 1`). -/
theorem counterexample_generalLinear_rpow_collinear_nonneg :
    ∃ (φ : ℝ → ℝ),
      (∀ x y : ℝ, (2 : ℝ) ≤ |x| → (2 : ℝ) ≤ |y| → x + y ≠ 0 → x - y ≠ 0 →
        |generalLinearDefect (𝕜' := ℝ) (1 : ℝ) (1 : ℝ) 1 1 (0 : ℝ) φ x y| ≤
          |x| ^ (0 : ℝ) * |y| ^ (0 : ℝ) *
            ((1 : ℝ) * |x + y| ^ (-1 : ℝ) + (1 : ℝ) * |x - y| ^ (-1 : ℝ))) ∧
      φ (1 + 1) ≠ φ 1 + φ 1 := by
  let φ : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
  refine ⟨φ, fun x y hx hy _ _ ↦ ?_, ?_⟩
  · rw [generalLinearDefect_def]
    simp only [Real.rpow_zero, one_mul, one_smul, RCLike.ofReal_one, sub_zero]
    have hx1 : x ≠ 1 := by
      intro h
      rw [h] at hx
      norm_num at hx
    have hy1 : y ≠ 1 := by
      intro h
      rw [h] at hy
      norm_num at hy
    dsimp only [φ]
    rw [ite_eq_right hx1, ite_eq_right hy1, sub_zero, sub_zero]
    by_cases hxy : x + y = 1
    · rw [ite_eq_left hxy, hxy]
      norm_num
      positivity
    · rw [ite_eq_right hxy, abs_zero]
      positivity
  · norm_num [φ]

/-- **Note 4d counterexample (`a = b`)**: in Corollary 2(i), when `r < 0` and `a = b`, excluding
the singular diagonals `x ± y = 0` falsifies the conclusion on `M₁` (`α₀ = 1 > 0`), even when
`p + q < 0`. With `a = b = A = B = 1`, `C = 0`, `p = q = r = -1`, `θ = 1`,
`φ(x) = if x = 0 then 1 else 0` satisfies the bound for all `x, y ∈ M₁` with `x + y ≠ 0` and
`x - y ≠ 0`, yet fails `φ(0 + 0) = φ 0 + φ 0`. -/
theorem counterexample_generalLinear_rpow_diag_needed :
    ∃ (φ : ℝ → ℝ),
      (∀ x y : ℝ, (1 : ℝ) ≤ |x| → (1 : ℝ) ≤ |y| → x + y ≠ 0 → x - y ≠ 0 →
        |generalLinearDefect (𝕜' := ℝ) (1 : ℝ) (1 : ℝ) 1 1 (0 : ℝ) φ x y| ≤
          |x| ^ (-1 : ℝ) * |y| ^ (-1 : ℝ) *
            ((1 : ℝ) * |x + y| ^ (-1 : ℝ) + (1 : ℝ) * |x - y| ^ (-1 : ℝ))) ∧
      φ ((1 : ℝ) • (0 : ℝ) + (1 : ℝ) • (0 : ℝ)) ≠ (1 : ℝ) • φ 0 + (1 : ℝ) • φ 0 + 0 := by
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  refine ⟨φ, fun x y hx hy hxy _ ↦ ?_, ?_⟩
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, abs_zero] at hy
      linarith
    rw [generalLinearDefect_def]
    simp only [one_smul, RCLike.ofReal_one, sub_zero]
    dsimp only [φ]
    rw [ite_eq_right hxy, ite_eq_right hx0, ite_eq_right hy0]
    norm_num
    positivity
  · simp [φ]

/-- **Note 4e counterexample (`a = -b`)**: in Corollary 2(i), when `r < 0` and `a = -b`, excluding
the singular diagonals `x ± y = 0` falsifies the conclusion on `M₁` (`α₀ = 1 > 0`), even when
`p + q < 0`. With `a = 1`, `b = -1`, `A = B = 1`, `C = 0`, `p = q = r = -1`, `θ = 1`,
`φ(x) = if x = 0 then 1 else 0` satisfies the bound for all `x, y ∈ M₁` with `x + y ≠ 0` and
`x - y ≠ 0`, yet fails `φ(0 - 0) = φ 0 + φ 0`. -/
theorem counterexample_generalLinear_rpow_neg_diag_needed :
    ∃ (φ : ℝ → ℝ),
      (∀ x y : ℝ, (1 : ℝ) ≤ |x| → (1 : ℝ) ≤ |y| → x + y ≠ 0 → x - y ≠ 0 →
        |generalLinearDefect (𝕜' := ℝ) (1 : ℝ) (-1 : ℝ) 1 1 (0 : ℝ) φ x y| ≤
          |x| ^ (-1 : ℝ) * |y| ^ (-1 : ℝ) *
            ((1 : ℝ) * |x + y| ^ (-1 : ℝ) + (1 : ℝ) * |x - y| ^ (-1 : ℝ))) ∧
      φ ((1 : ℝ) • (0 : ℝ) + (-1 : ℝ) • (0 : ℝ)) ≠ (1 : ℝ) • φ 0 + (1 : ℝ) • φ 0 + 0 := by
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  refine ⟨φ, fun x y hx hy _ hxsub ↦ ?_, ?_⟩
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, abs_zero] at hy
      linarith
    rw [generalLinearDefect_def]
    simp only [one_smul, neg_smul, ← sub_eq_add_neg, RCLike.ofReal_one, sub_zero]
    dsimp only [φ]
    rw [ite_eq_right hxsub, ite_eq_right hx0, ite_eq_right hy0]
    norm_num
    positivity
  · simp [φ]

end Counterexamples

end Papers.arxiv_2410_09082
