module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08239.AltBanded
public import Papers.arxiv_2411_08239.AltTridiag
public import Papers.arxiv_2411_08239.ToeplitzHankel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Compiled-Source Counterexamples (`README.md#formalization-notes` Witnesses)

This module provides compiling, `sorry`-free counterexamples on genuine matrix and vector carriers
satisfying all standing hypotheses of Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some
n-Dimensional Matrices* (`arXiv:2411.08239`), demonstrating why the literal printed formulas in
`\eqref{eq:h2}`, `\eqref{eq:set22}`, `\eqref{eq:set3}`, `\eqref{eq:set4}`, `\eqref{eq:set5}`, and
`\eqref{eq:set6}` require the repairs documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_08239

/-! ### 1. Section 2.1 Remark: Literal `\eqref{eq:h2}` and Unshifted `\eqref{eq:set22}` -/

section Section21Errata

/-- **Erratum 1a (`\eqref{eq:h2}`)**: For `n = 4, m = 3` and `α = (0, 1, 2, 3)`, literal
`\eqref{eq:h2}` (`hankelSetMixedLiteral 4 3 α`) evaluates to `α 3 = 3` at the bottom-right corner
`(3, 3)` (1-based `(4, 4)`), disagreeing with the explicit matrix display (`α 1 = 1` in
`hankelSetMixed 4 3 α`). -/
theorem erratum_eq_h2_literal_ne_display :
    let α : ℕ → ℂ := fun k ↦ (k : ℂ)
    hankelSetMixedLiteral 4 3 α 3 3 = 3 ∧
    hankelSetMixed 4 3 α 3 3 = 1 ∧
    hankelSetMixedLiteral 4 3 α ≠ hankelSetMixed 4 3 α := by
  intro α
  have hlit : hankelSetMixedLiteral 4 3 α 3 3 = 3 := by
    simp [hankelSetMixedLiteral_apply, α]
  have hdisp : hankelSetMixed 4 3 α 3 3 = 1 := by
    simp [hankelSetMixed_apply, α]
  refine ⟨hlit, hdisp, fun h ↦ ?_⟩
  have h33 := congrFun (congrFun h 3) 3
  rw [hlit, hdisp] at h33
  norm_num at h33

/-- **Erratum 1b (`\eqref{eq:set22}`)**: Even with the corrected display matrix
`hankelSetMixed 2 1 α` (`n = 2, m = 1, α = (2, 1), β = (1, 0)` so `B = I₂` is invertible), the
unshifted eigenvalue formula `λ_j^{lit} = (α₀ + 2 α₁ cos(j π / n)) / (β₀ + 2 β₁ cos(j π / n))`
printed in `\eqref{eq:set22}` gives `λ₁^{lit} = 2` at `j = 0` (1-based `j = 1`), which fails
`A *ᵥ x₁ = λ₁^{lit} • (B *ᵥ x₁)` for `x₁ = eigVecSetMixed 2 1 0`. -/
theorem erratum_eq_set22_unshifted_freq :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 2 else if k = 1 then 1 else 0
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let A := symmBandedToeplitz 2 1 α + hankelSetMixed 2 1 α
    let B := symmBandedToeplitz 2 1 β + hankelSetMixed 2 1 β
    let lamLit : ℂ :=
      (α 0 + 2 * α 1 * (Real.cos (1 * Real.pi / 2) : ℂ)) /
      (β 0 + 2 * β 1 * (Real.cos (1 * Real.pi / 2) : ℂ))
    IsUnit B ∧ lamLit = 2 ∧ eigVecSetMixed 2 1 0 ≠ 0 ∧
      Matrix.mulVec A (eigVecSetMixed 2 1 0) ≠ lamLit • Matrix.mulVec B (eigVecSetMixed 2 1 0) := by
  intro α β A B lamLit
  have hB : B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, symmBandedToeplitz_apply, hankelSetMixed_apply, β]
  have hB_unit : IsUnit B := hB ▸ isUnit_one
  have hlam : lamLit = 2 := by
    dsimp only [lamLit]; rw [one_mul, Real.cos_pi_div_two]; norm_num [α, β]
  have hne := eigVecSetMixed_ne_zero (n := 2) one_ne_zero 0
  refine ⟨hB_unit, hlam, hne, fun heq ↦ ?_⟩
  have hrow0 := congr_fun heq 0
  simp only [A, hB, Matrix.one_mulVec, hlam, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.add_apply, symmBandedToeplitz_apply, hankelSetMixed_apply,
    eigVecSetMixed_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, α] at hrow0
  norm_num at hrow0
  have ha1 : (1 / 2 * (Real.pi : ℂ) * (1 / 2) / 2) = ((Real.pi / 8 : ℝ) : ℂ) := by
    push_cast; ring
  have ha3 : (1 / 2 * (Real.pi : ℂ) * (3 / 2) / 2) = ((3 * Real.pi / 8 : ℝ) : ℂ) := by
    push_cast; ring
  rw [ha1, ha3, ← Complex.ofReal_sin, ← Complex.ofReal_sin] at hrow0
  have hsin_eq : ((Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sub]; linear_combination hrow0
  have hre : Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8) = 0 :=
    Complex.ofReal_eq_zero.mp hsin_eq
  have hdiff : Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8) =
      2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 4) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring
  have hpos1 : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  nlinarith

end Section21Errata

/-! ### 2. Section 2.2 & Section 3.1: Literal `\eqref{eq:set3}` and `\eqref{eq:set4}` -/

section Section22And31Errata

/-- **Erratum 2a (`\eqref{eq:set3}` missing `λ` in `α₁ - λ β₁` and `-c_j β₁²`)**: For `n = 2`
(`m = 1`), `α = (1, 1, 1, 1)`, and `β = (2, 1, 2, 1)`, `B = altSymmTridiag 2 β` is invertible
(`det B = 3 ≠ 0`), while literal `\eqref{eq:set3}` sets `α₁ - β₁ = 0` and produces
`λ^{lit} = 1/2`, which is not a generalized eigenvalue of `(A, B)` for any nonzero `x`. -/
theorem erratum_eq_set3_missing_lambda :
    let α : ℕ → ℂ := fun _ ↦ 1
    let β : ℕ → ℂ := fun k ↦ if k = 0 ∨ k = 2 then 2 else 1
    let A := altSymmTridiag 2 α
    let B := altSymmTridiag 2 β
    let sLit : ℂ := α 0 * α 2 - 2 * (α 1 - β 1) ^ 2 -
      2 * (α 1 - β 1) ^ 2 * (Real.cos (1 * Real.pi * (2 / 3)) : ℂ)
    let lamLit : ℂ := ((α 0 * β 2 + α 2 * β 0) +
      Complex.sqrt ((α 0 * β 2 + α 2 * β 0) ^ 2 - 4 * β 0 * β 2 * sLit)) / (2 * β 0 * β 2)
    IsUnit B ∧ lamLit = 1 / 2 ∧
      ∀ x : Fin 2 → ℂ, x ≠ 0 → Matrix.mulVec A x ≠ lamLit • Matrix.mulVec B x := by
  intro α β A B sLit lamLit
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [B, altSymmTridiag_apply, Fin.val_zero, Fin.val_one, β]; norm_num
  have hlam : lamLit = 1 / 2 := by
    have hs : sLit = 1 := by dsimp only [sLit]; norm_num [α, β]
    dsimp only [lamLit]; rw [hs]; norm_num [α, β]
  refine ⟨hB, hlam, fun x hx heq ↦ hx ?_⟩
  have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
  simp only [A, B, hlam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, altSymmTridiag_apply,
    Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, α, β] at h0 h1
  norm_num at h0 h1
  ext i; fin_cases i
  · dsimp; linear_combination 2 * h1
  · dsimp; linear_combination 2 * h0

/-- **Erratum 2b (`\eqref{eq:set3}` zero denominator `2 β₀ β₂ = 0`)**: For `n = 2`,
`α = (1, 2, 3, 2)`, and `β = (0, 1, 0, 1)`, `B = altSymmTridiag 2 β` is invertible (`det B = -1`),
yet `2 β₀ β₂ = 0` makes literal `\eqref{eq:set3}` divide by zero (`0` in Lean), which is not a
generalized eigenvalue of `(A, B)`. -/
theorem erratum_eq_set3_zero_beta0 :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 2 then 3 else 2
    let β : ℕ → ℂ := fun k ↦ if k = 0 ∨ k = 2 then 0 else 1
    let A := altSymmTridiag 2 α
    let B := altSymmTridiag 2 β
    IsUnit B ∧ 2 * β 0 * β 2 = 0 ∧
      ∀ x : Fin 2 → ℂ, x ≠ 0 → Matrix.mulVec A x ≠ (0 : ℂ) • Matrix.mulVec B x := by
  intro α β A B
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [B, altSymmTridiag_apply, Fin.val_zero, Fin.val_one, β]; norm_num
  refine ⟨hB, by norm_num [β], fun x hx heq ↦ hx ?_⟩
  rw [zero_smul] at heq
  have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
  simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, altSymmTridiag_apply,
    Pi.zero_apply, Fin.val_zero, Fin.val_one, α] at h0 h1
  norm_num at h0 h1
  ext i; fin_cases i
  · dsimp; linear_combination -3 * h0 + 2 * h1
  · dsimp; linear_combination 2 * h0 - h1

/-- **Erratum 2c (`\eqref{eq:set3}` degenerate ratio `β₂ λ - α₂ = 0`)**: For `n = 2`,
`α = (1, 0, 0, 0)`, and `β = (1, 0, 1, 0)`, `B = I₂` is invertible and `λ = 0` is an eigenvalue,
but `β₂ λ - α₂ = 0` causes literal `\eqref{eq:set3}` to output `x^{lit} = (sin(π/3), 0) ≠ 0`,
which fails `A *ᵥ x^{lit} = 0 • (B *ᵥ x^{lit})`. -/
theorem erratum_eq_set3_denom_zero :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let β : ℕ → ℂ := fun k ↦ if k = 0 ∨ k = 2 then 1 else 0
    let A := altSymmTridiag 2 α
    let B := altSymmTridiag 2 β
    let xLit : Fin 2 → ℂ := fun i ↦ if i.1 = 0 then (Real.sin (Real.pi / 3) : ℂ) else 0
    IsUnit B ∧ β 2 * 0 - α 2 = 0 ∧ xLit ≠ 0 ∧
      Matrix.mulVec A xLit ≠ (0 : ℂ) • Matrix.mulVec B xLit := by
  intro α β A B xLit
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [B, altSymmTridiag_apply, Fin.val_zero, Fin.val_one, β]; norm_num
  have hsin : (Real.sin (Real.pi / 3) : ℂ) ≠ 0 := by
    rw [Real.sin_pi_div_three]; norm_num
  have hxne : xLit ≠ 0 := fun h0 ↦ hsin (by simpa [xLit] using congr_fun h0 0)
  refine ⟨hB, by norm_num [α, β], hxne, fun heq ↦ hsin ?_⟩
  have h0 := congr_fun heq 0
  simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, altSymmTridiag_apply,
    zero_smul, Pi.zero_apply, Fin.val_zero, Fin.val_one, α, xLit] at h0
  simp at h0

/-- **Erratum 3 (`\eqref{eq:set4}` missing `λ` in `α₁ - λ β₁`, `α₃ - λ β₃` and `-c_j β₁ β₃`)**:
For `n = 2`, `α = (1, 1, 1, 1)`, and `β = (2, 1, 2, 1)`, `B = altTridiag 2 β` is invertible, while
literal `\eqref{eq:set4}` produces `λ^{lit} = 1/2`, which is not a generalized eigenvalue of
`(A, B)` for any nonzero `x`. -/
theorem erratum_eq_set4_missing_lambda :
    let α : ℕ → ℂ := fun _ ↦ 1
    let β : ℕ → ℂ := fun k ↦ if k = 0 ∨ k = 2 then 2 else 1
    let A := altTridiag 2 α
    let B := altTridiag 2 β
    let sLit : ℂ := α 0 * α 2 - 2 * (α 1 - β 1) ^ 2 -
      2 * (α 1 - β 1) * (α 3 - β 3) * (Real.cos (1 * Real.pi * (2 / 3)) : ℂ)
    let lamLit : ℂ := ((α 0 * β 2 + α 2 * β 0) +
      Complex.sqrt ((α 0 * β 2 + α 2 * β 0) ^ 2 - 4 * β 0 * β 2 * sLit)) / (2 * β 0 * β 2)
    IsUnit B ∧ lamLit = 1 / 2 ∧
      ∀ x : Fin 2 → ℂ, x ≠ 0 → Matrix.mulVec A x ≠ lamLit • Matrix.mulVec B x := by
  intro α β A B sLit lamLit
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [B, altTridiag_apply, Fin.val_zero, Fin.val_one, β]; norm_num
  have hlam : lamLit = 1 / 2 := by
    have hs : sLit = 1 := by dsimp only [sLit]; norm_num [α, β]
    dsimp only [lamLit]; rw [hs]; norm_num [α, β]
  refine ⟨hB, hlam, fun x hx heq ↦ hx ?_⟩
  have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
  simp only [A, B, hlam, Matrix.mulVec, dotProduct, Fin.sum_univ_two, altTridiag_apply,
    Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, α, β] at h0 h1
  norm_num at h0 h1
  ext i; fin_cases i
  · dsimp; linear_combination 2 * h1
  · dsimp; linear_combination 2 * h0

end Section22And31Errata

/-! ### 3. Section 3.2 & Section 3.3: Literal `\eqref{eq:set5}` and `\eqref{eq:set6}` -/

section Section32And33Errata

/-- **Erratum 4a (`\eqref{eq:set5}` modulus `|α₁ α₃|` fails for negative real entries)**: For
`n = 4` and `α = (0, -1, 0, -4)`, literal `\eqref{eq:set5}` gives `λ₀^{lit} = +4 cos(π/5)` and
`x₀^{lit} = modeSet5 4 1 2 0 ≠ 0`, whereas `A *ᵥ x₀^{lit} = -4 cos(π/5) • x₀^{lit} ≠ λ₀^{lit} •
x₀^{lit}`. -/
theorem erratum_eq_set5_neg_real_modulus :
    let α : ℕ → ℂ := fun k ↦ if k = 1 then -1 else if k = 3 then -4 else 0
    let θ : ℝ := Real.pi / 5
    let lamLit : ℂ := α 0 + 2 * (Real.sqrt 4 : ℂ) * (Real.cos θ : ℂ) +
      2 * α 2 * (Real.cos (2 * θ) : ℂ)
    let xLit : Fin 4 → ℂ := modeSet5 4 1 2 0
    xLit ≠ 0 ∧ Matrix.mulVec (altPentadiag 4 α) xLit ≠ lamLit • xLit := by
  intro α θ lamLit xLit
  have hxne : xLit ≠ 0 := modeSet5_ne_zero one_ne_zero two_ne_zero 0
  have h5 := altPentadiag_mulVec_modeSet5 (n := 4) (by decide) α 1 2 0
  refine ⟨hxne, fun heq ↦ ?_⟩
  have hrow0 := congr_fun (h5.symm.trans heq) 0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  simp only [Pi.smul_apply, smul_eq_mul, xLit, modeSet5_apply, Nat.zero_mod, ↓reduceIte,
    Fin.val_zero, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat, lamLit, θ, α, hsqrt4] at hrow0
  norm_num at hrow0
  have hmul : (1 + (Real.sqrt 5 : ℂ)) * Complex.sin ((Real.pi : ℂ) / 5) = 0 := by
    linear_combination -(1 / 2 : ℂ) * hrow0
  rcases mul_eq_zero.mp hmul with hsqrt | hsin
  · have hpos : (0 : ℝ) < 1 + Real.sqrt 5 := by positivity
    have h0 : ((1 + Real.sqrt 5 : ℝ) : ℂ) = 0 := by push_cast; exact hsqrt
    linarith [Complex.ofReal_eq_zero.mp h0]
  · have hsin_r : Real.sin (Real.pi / 5) = 0 := by
      apply Complex.ofReal_eq_zero.mp
      push_cast
      exact hsin
    have hpos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith

/-- **Erratum 4b (`\eqref{eq:set5}` division by zero at `α₁ = 0`)**: For `n = 4` and
`α = (0, 0, 0, 1)`, literal `\eqref{eq:set5}` sets `λ₀^{lit} = 0` and `x₀^{lit} = modeSet5 4 1 0 0`
(via `0 / 0 = 0`), which fails `A *ᵥ x₀^{lit} = 0` at row `1` because `α₃ = 1 ≠ 0`. -/
theorem erratum_eq_set5_alpha1_zero :
    let α : ℕ → ℂ := fun k ↦ if k = 3 then 1 else 0
    let xLit : Fin 4 → ℂ := modeSet5 4 1 0 0
    xLit ≠ 0 ∧ Matrix.mulVec (altPentadiag 4 α) xLit ≠ (0 : ℂ) • xLit := by
  intro α xLit
  have hxne : xLit ≠ 0 := by
    intro h0
    have hv := congr_fun h0 0
    simp only [xLit, modeSet5_apply, Fin.val_zero, Nat.zero_mod, ↓reduceIte, one_mul,
      Pi.zero_apply, Complex.ofReal_eq_zero, Matrix.discreteSineMode_apply,
      zero_add, Nat.cast_ofNat] at hv
    norm_num at hv
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' hv
  have h5 := altPentadiag_mulVec_modeSet5 (n := 4) (by decide) α 1 0 0
  refine ⟨hxne, fun heq ↦ ?_⟩
  have hrow1 := congr_fun (h5.symm.trans heq) 1
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, xLit, Fin.val_one,
    Nat.one_mod, one_ne_zero, ↓reduceIte, Nat.cast_ofNat, α] at hrow1
  norm_num at hrow1
  rcases hrow1 with hsqrt | hsin
  · have hpos : (0 : ℝ) < 1 + Real.sqrt 5 := by positivity
    have h0 : ((1 + Real.sqrt 5 : ℝ) : ℂ) = 0 := by push_cast; exact hsqrt
    linarith [Complex.ofReal_eq_zero.mp h0]
  · have hsin_r : Real.sin (2 * Real.pi / 5) = 0 := by
      apply Complex.ofReal_eq_zero.mp
      push_cast
      exact hsin
    have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith

/-- **Erratum 5 (`\eqref{eq:set6}` modulus `|α₁ α̂₁|` fails for negative real entries)**: For
`n = 4, m = 2`, `α = (0, -1, 0, 0)`, and `αhat = (0, -4, 0, 0)`, literal `\eqref{eq:set6}` gives
`λ₀^{lit} = +4 cos(π/5)` and `x₀^{lit} = modeSet5 4 1 2 0 ≠ 0`, which fails
`altBanded 4 2 α αhat *ᵥ x₀^{lit} = λ₀^{lit} • x₀^{lit}`. -/
theorem erratum_eq_set6_neg_real_modulus :
    let α : ℕ → ℂ := fun k ↦ if k = 1 then -1 else 0
    let αhat : ℕ → ℂ := fun k ↦ if k = 1 then -4 else 0
    let θ : ℝ := Real.pi / 5
    let lamLit : ℂ := α 0 + 2 * (Real.sqrt 4 : ℂ) * (Real.cos θ : ℂ)
    let xLit : Fin 4 → ℂ := modeSet5 4 1 2 0
    altBanded 4 2 α αhat = altPentadiag 4 (fun k ↦ if k = 1 then -1 else if k = 3 then -4 else 0) ∧
    xLit ≠ 0 ∧ Matrix.mulVec (altBanded 4 2 α αhat) xLit ≠ lamLit • xLit := by
  intro α αhat θ lamLit xLit
  have hmat : altBanded 4 2 α αhat =
      altPentadiag 4 (fun k ↦ if k = 1 then -1 else if k = 3 then -4 else 0) := by
    rw [altPentadiag_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altBanded_apply, Finset.sum_range_succ, α, αhat]
  have h5 := erratum_eq_set5_neg_real_modulus
  dsimp only at h5
  refine ⟨hmat, h5.1, ?_⟩
  rw [hmat]
  simpa [lamLit, θ, α] using h5.2

end Section32And33Errata

end Papers.arxiv_2411_08239
