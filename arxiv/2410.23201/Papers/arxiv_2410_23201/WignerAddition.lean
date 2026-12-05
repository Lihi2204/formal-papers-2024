module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v1), https://arxiv.org/abs/2410.23201v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23201.WignerD
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Euler Angles, `SU(2)` Polynomial Representations, and the SWSH Addition Theorem

Formalizes the Euler angle parametrisation of relative `SU(2)` rotations (`\label{def:euler}`,
eqs. `(3.7a)`–`(3.7c)` of `arXiv:2410.23201v1`), the homogeneous polynomial representation
`repMatrix` of `SU(2)` on binary forms of degree `2ℓ`, the spin-weighted spherical harmonic
addition theorem (`\label{thm:addition}`, eq. `(3.8)` with the repaired factor `(-1)^{s'}`),
and its coincidence limit (`\label{thm:corollary}`, eq. `(3.11)`).

## Main declarations

* `Papers.arxiv_2410_23201.rotZ`, `Papers.arxiv_2410_23201.rotY`,
  `Papers.arxiv_2410_23201.relRot`, `Papers.arxiv_2410_23201.eulerAngles`.
* `Papers.arxiv_2410_23201.eulerAngles_eq`, `Papers.arxiv_2410_23201.eulerAngles_self`,
  `Papers.arxiv_2410_23201.cos_eulerAngles_beta`,
  `Papers.arxiv_2410_23201.eulerAngles_sin_ne_zero`,
  `Papers.arxiv_2410_23201.cot_eulerAngles_alpha`,
  `Papers.arxiv_2410_23201.cot_eulerAngles_gamma`.
* `Papers.arxiv_2410_23201.repMatrix`, `Papers.arxiv_2410_23201.repMatrix_mul`,
  `Papers.arxiv_2410_23201.repMatrix_transpose`,
  `Papers.arxiv_2410_23201.repMatrix_conjTranspose`,
  `Papers.arxiv_2410_23201.repMatrix_euler`.
* `Papers.arxiv_2410_23201.wignerDConj_relRot`,
  `Papers.arxiv_2410_23201.swsh_addition_theorem_of_su2`,
  `Papers.arxiv_2410_23201.swsh_addition_theorem`,
  `Papers.arxiv_2410_23201.swsh_addition_theorem_of_even_sub`,
  `Papers.arxiv_2410_23201.swsh_coincidence_sum`.

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v1`, Section III):
  - `\label{def:euler}` (Definition 5, eqs. `(3.7a)`–`(3.7c)`): `eulerAngles`,
    `cos_eulerAngles_beta`, `cot_eulerAngles_alpha`, `cot_eulerAngles_gamma`, `eulerAngles_self`.
  - `\label{thm:addition}` (Proposition 6, eq. `(3.8)`): `swsh_addition_theorem`,
    `swsh_addition_theorem_of_even_sub`.
  - `\label{thm:corollary}` (Corollary 8, eq. `(3.11)`): `swsh_coincidence_sum`.

## Formalization Notes

* In Proposition 6 (`\label{thm:addition}`, eq. `(3.8)`), the phase
  factor on the left-hand side is `(-1)^{s'}` (`negOnePow s'`) rather than `(-1)^s`; the two agree
  when `s - s'` is even (`swsh_addition_theorem_of_even_sub`) and differ by `-1` when `s - s'` is
  odd (`erratum_eq_swshaddition_counterexample` in `Errata.lean`).
-/

noncomputable section

open scoped Real Matrix

namespace Papers.arxiv_2410_23201

public section

-- ## SU(2) Euler rotations

/-- Diagonal `z`-axis rotation `diag(e^{iφ/2}, e^{-iφ/2})` in `SU(2)`. -/
def rotZ (φ : ℝ) : TauCeti.SU2 := TauCeti.SU2.torusExp (φ / 2)

lemma rotZ_def (φ : ℝ) : rotZ φ = TauCeti.SU2.torusExp (φ / 2) := by rfl

lemma coe_rotZ (φ : ℝ) :
    (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal
        ![Complex.exp ((φ / 2 : ℝ) * Complex.I),
          Complex.exp (-((φ / 2 : ℝ) * Complex.I))] :=
  TauCeti.SU2.coe_torusExp (φ / 2)

@[simp] lemma coe_rotZ_apply_zero_zero (φ : ℝ) :
    (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((φ : ℂ) / 2 * Complex.I) := by
  simp [coe_rotZ]

@[simp] lemma coe_rotZ_apply_one_one (φ : ℝ) :
    (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      Complex.exp (-((φ : ℂ) / 2 * Complex.I)) := by
  simp [coe_rotZ]

@[simp] lemma coe_rotZ_apply_zero_one (φ : ℝ) :
    (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  simp [coe_rotZ]

@[simp] lemma coe_rotZ_apply_one_zero (φ : ℝ) :
    (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  simp [coe_rotZ]

@[simp] lemma rotZ_zero : rotZ 0 = 1 := by
  rw [rotZ_def, zero_div, TauCeti.SU2.torusExp_zero]

lemma rotZ_add (φ₁ φ₂ : ℝ) : rotZ (φ₁ + φ₂) = rotZ φ₁ * rotZ φ₂ := by
  rw [rotZ_def, rotZ_def, rotZ_def, add_div, TauCeti.SU2.torusExp_add]

@[simp] lemma rotZ_neg (φ : ℝ) : rotZ (-φ) = (rotZ φ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, TauCeti.SU2.torusExp_neg]

private def rotYMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
      ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]]

private lemma rotYMatrix_mem (θ : ℝ) :
    rotYMatrix θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotYMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        map_neg, Complex.star_def, Complex.conj_ofReal]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc
  · rw [Matrix.det_fin_two]
    simp only [rotYMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hsc

/-- Real `y`-axis rotation in `SU(2)` with entries
`[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
def rotY (θ : ℝ) : TauCeti.SU2 := ⟨rotYMatrix θ, rotYMatrix_mem θ⟩

lemma coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of
        ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
          ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]] := by
  rfl

@[simp] lemma coe_rotY_apply_zero_zero (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.cos ((θ : ℂ) / 2) := by
  simp [coe_rotY]

@[simp] lemma coe_rotY_apply_zero_one (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -Complex.sin ((θ : ℂ) / 2) := by
  simp [coe_rotY]

@[simp] lemma coe_rotY_apply_one_zero (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = Complex.sin ((θ : ℂ) / 2) := by
  simp [coe_rotY]

@[simp] lemma coe_rotY_apply_one_one (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Complex.cos ((θ : ℂ) / 2) := by
  simp [coe_rotY]

@[simp] lemma rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  ext i j
  have hsc : Complex.cos ((θ : ℂ) / 2) ^ 2 + Complex.sin ((θ : ℂ) / 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Relative `SU(2)` rotation
`g(φ', θ', 0)⁻¹ * g(φ, θ, 0) = rotY (-θ') * rotZ (φ - φ') * rotY θ`. -/
def relRot (θ φ θ' φ' : ℝ) : TauCeti.SU2 :=
  rotY (-θ') * rotZ (φ - φ') * rotY θ

lemma relRot_def (θ φ θ' φ' : ℝ) :
    relRot θ φ θ' φ' = rotY (-θ') * rotZ (φ - φ') * rotY θ := by rfl

lemma relRot_self (θ φ : ℝ) : relRot θ φ θ φ = 1 := by
  rw [relRot_def, sub_self, rotZ_zero, mul_one, rotY_neg, inv_mul_cancel]

lemma relRot_eq_inv_mul (θ φ θ' φ' : ℝ) :
    relRot θ φ θ' φ' = (rotZ φ' * rotY θ')⁻¹ * (rotZ φ * rotY θ) := by
  rw [relRot_def, mul_inv_rev, ← rotY_neg, ← rotZ_neg]
  have hz : rotZ (-φ') * rotZ φ = rotZ (φ - φ') := by
    rw [← rotZ_add, neg_add_eq_sub]
  calc rotY (-θ') * rotZ (φ - φ') * rotY θ
      = rotY (-θ') * (rotZ (-φ') * rotZ φ) * rotY θ := by rw [hz]
    _ = rotY (-θ') * rotZ (-φ') * (rotZ φ * rotY θ) := by simp only [mul_assoc]

-- ## Exact global Euler angles

private lemma su2_apply_one_one (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  have h := congrFun (congrFun (TauCeti.SU2.coe_add_star g) 0) 0
  simp only [Matrix.add_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.trace_fin_two, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  linear_combination -h

private lemma su2_apply_one_zero (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have h := congrFun (congrFun (TauCeti.SU2.coe_add_star g) 1) 0
  simp only [Matrix.add_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
    mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma su2_norm_sq_add_norm_sq (g : TauCeti.SU2) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 +
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 = 1 := by
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [Matrix.det_fin_two, su2_apply_one_one g, su2_apply_one_zero g] at hdet
  have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
      star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
    linear_combination hdet
  have hre := congrArg Complex.re hmul
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
  exact hre

/-- Exact global Euler angles `(α, β, γ)` decomposing `relRot θ φ θ' φ'` as
`rotZ γ * rotY β * rotZ α`. -/
def eulerAngles (θ φ θ' φ' : ℝ) : ℝ × ℝ × ℝ :=
  let H : Matrix (Fin 2) (Fin 2) ℂ := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
  let β : ℝ := 2 * Real.arccos ‖H 0 0‖
  let ψ₁ : ℝ := Complex.arg (H 0 0)
  let ψ₂ : ℝ := Complex.arg (-(H 0 1))
  let αγ : ℝ × ℝ :=
    if H 0 1 = 0 then (2 * ψ₁, 0)
    else if H 0 0 = 0 then (0, 2 * ψ₂)
    else (ψ₁ - ψ₂, ψ₁ + ψ₂)
  (αγ.1, β, αγ.2)

lemma eulerAngles_def (θ φ θ' φ' : ℝ) :
    eulerAngles θ φ θ' φ' =
      let H : Matrix (Fin 2) (Fin 2) ℂ := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
      let β : ℝ := 2 * Real.arccos ‖H 0 0‖
      let ψ₁ : ℝ := Complex.arg (H 0 0)
      let ψ₂ : ℝ := Complex.arg (-(H 0 1))
      let αγ : ℝ × ℝ :=
        if H 0 1 = 0 then (2 * ψ₁, 0)
        else if H 0 0 = 0 then (0, 2 * ψ₂)
        else (ψ₁ - ψ₂, ψ₁ + ψ₂)
      (αγ.1, β, αγ.2) := by
  rfl

private lemma coe_euler_apply_zero_zero (α β γ : ℝ) :
    ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((((γ + α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.cos (β / 2) : ℂ) := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotZ_apply_zero_zero,
    coe_rotZ_apply_zero_one, coe_rotZ_apply_one_zero, coe_rotY_apply_zero_zero,
    coe_rotY_apply_zero_one, zero_mul, mul_zero, add_zero, Complex.ofReal_cos]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · push_cast; rfl

private lemma coe_euler_apply_zero_one (α β γ : ℝ) :
    ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -(Complex.exp ((((γ - α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.sin (β / 2) : ℂ)) := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotZ_apply_zero_zero,
    coe_rotZ_apply_zero_one, coe_rotZ_apply_one_one, coe_rotY_apply_zero_zero,
    coe_rotY_apply_zero_one, zero_mul, mul_zero, add_zero, zero_add, Complex.ofReal_sin]
  rw [mul_neg, neg_mul, mul_right_comm, ← Complex.exp_add]
  congr 1
  congr 1
  · congr 1; push_cast; ring
  · push_cast; rfl

/-- Exact `SU(2)` Euler factorisation:
`rotZ γ * rotY β * rotZ α = relRot θ φ θ' φ'` where `(α, β, γ) = eulerAngles θ φ θ' φ'`. -/
theorem eulerAngles_eq (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    rotZ γ * rotY β * rotZ α = relRot θ φ θ' φ' := by
  rw [eulerAngles_def]
  dsimp only
  set g := relRot θ φ θ' φ'
  set H : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set β : ℝ := 2 * Real.arccos ‖H 0 0‖
  set ψ₁ : ℝ := Complex.arg (H 0 0)
  set ψ₂ : ℝ := Complex.arg (-(H 0 1))
  have hnorm : ‖H 0 0‖ ^ 2 + ‖H 0 1‖ ^ 2 = 1 := su2_norm_sq_add_norm_sq g
  have hle1 : ‖H 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖H 0 1‖, norm_nonneg (H 0 0)]
  have hm1 : (-1 : ℝ) ≤ ‖H 0 0‖ := by linarith [norm_nonneg (H 0 0)]
  have hcos : Real.cos (β / 2) = ‖H 0 0‖ := by
    rw [show β / 2 = Real.arccos ‖H 0 0‖ by ring, Real.cos_arccos hm1 hle1]
  have hsin : Real.sin (β / 2) = ‖H 0 1‖ := by
    rw [show β / 2 = Real.arccos ‖H 0 0‖ by ring, Real.sin_arccos,
      show 1 - ‖H 0 0‖ ^ 2 = ‖H 0 1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have h00_01_suff : ∀ α γ : ℝ,
      ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = H 0 0 →
      ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = H 0 1 →
      rotZ γ * rotY β * rotZ α = g := by
    intro α γ h00 h01
    have h10 :
        ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
          H 1 0 := by
      dsimp only [H]
      rw [su2_apply_one_zero (rotZ γ * rotY β * rotZ α), su2_apply_one_zero g, h01]
    have h11 :
        ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
          H 1 1 := by
      dsimp only [H]
      rw [su2_apply_one_one (rotZ γ * rotY β * rotZ α), su2_apply_one_one g, h00]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  split_ifs with h1 h2
  · refine h00_01_suff (2 * ψ₁) 0 ?_ ?_
    · rw [coe_euler_apply_zero_zero, hcos, show (0 + 2 * ψ₁) / 2 = ψ₁ by ring, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I (H 0 0)
    · rw [coe_euler_apply_zero_one, hsin, h1, norm_zero, Complex.ofReal_zero, mul_zero, neg_zero]
  · refine h00_01_suff 0 (2 * ψ₂) ?_ ?_
    · rw [coe_euler_apply_zero_zero, hcos, h2, norm_zero, Complex.ofReal_zero, mul_zero]
    · rw [coe_euler_apply_zero_one, hsin, show (2 * ψ₂ - 0) / 2 = ψ₂ by ring, mul_comm,
        ← norm_neg (H 0 1), Complex.norm_mul_exp_arg_mul_I (-(H 0 1)), neg_neg]
  · refine h00_01_suff (ψ₁ - ψ₂) (ψ₁ + ψ₂) ?_ ?_
    · rw [coe_euler_apply_zero_zero, hcos,
        show (ψ₁ + ψ₂ + (ψ₁ - ψ₂)) / 2 = ψ₁ by ring, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I (H 0 0)
    · rw [coe_euler_apply_zero_one, hsin,
        show (ψ₁ + ψ₂ - (ψ₁ - ψ₂)) / 2 = ψ₂ by ring, mul_comm, ← norm_neg (H 0 1),
        Complex.norm_mul_exp_arg_mul_I (-(H 0 1)), neg_neg]

/-- At coinciding angles `(θ', φ') = (θ, φ)`, all three Euler angles vanish. -/
theorem eulerAngles_self (θ φ : ℝ) : eulerAngles θ φ θ φ = (0, 0, 0) := by
  rw [eulerAngles_def]
  have h1 : (relRot θ φ θ φ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [relRot_self]; rfl
  simp [h1]

private lemma relRot_apply_zero_zero (θ φ θ' φ' : ℝ) :
    (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (Real.cos (θ / 2) : ℂ) * (Real.cos (θ' / 2) : ℂ) *
        Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ' / 2) : ℂ) *
        Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [relRot_def]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotY_apply_zero_zero,
    coe_rotY_apply_zero_one, coe_rotY_apply_one_zero, coe_rotZ_apply_zero_zero,
    coe_rotZ_apply_zero_one, coe_rotZ_apply_one_zero, coe_rotZ_apply_one_one, mul_zero, add_zero,
    zero_add, Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  simp only [neg_div, Complex.cos_neg, Complex.sin_neg, neg_neg]
  ring

private lemma relRot_apply_zero_one (θ φ θ' φ' : ℝ) :
    (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -(Real.sin (θ / 2) : ℂ) * (Real.cos (θ' / 2) : ℂ) *
        Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I) +
      (Real.cos (θ / 2) : ℂ) * (Real.sin (θ' / 2) : ℂ) *
        Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [relRot_def]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotY_apply_zero_zero,
    coe_rotY_apply_zero_one, coe_rotY_apply_one_one, coe_rotZ_apply_zero_zero,
    coe_rotZ_apply_zero_one, coe_rotZ_apply_one_zero, coe_rotZ_apply_one_one, mul_zero, add_zero,
    zero_add, Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  simp only [neg_div, Complex.cos_neg, Complex.sin_neg, neg_neg]
  ring

private lemma ofReal_cos_eq_half (θ : ℝ) :
    (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have hc : (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by exact_mod_cast h
  linear_combination hc + hsc

private lemma ofReal_sin_eq_half (θ : ℝ) :
    (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
  have h := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  exact_mod_cast h

private lemma exp_half_sq (δ : ℝ) :
    Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℂ) * (((δ / 2 : ℝ) : ℂ) * Complex.I) = (δ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_neg_half_sq (δ : ℝ) :
    Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 =
      (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℂ) * (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) = ((-δ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Spherical law of cosines for the Euler angle `β`, valid unconditionally for all
`(θ, φ, θ', φ')`. -/
theorem cos_eulerAngles_beta (θ φ θ' φ' : ℝ) :
    Real.cos (eulerAngles θ φ θ' φ').2.1 =
      Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  set H : Matrix (Fin 2) (Fin 2) ℂ := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
  have hnorm : ‖H 0 0‖ ^ 2 + ‖H 0 1‖ ^ 2 = 1 := su2_norm_sq_add_norm_sq (relRot θ φ θ' φ')
  have hle1 : ‖H 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖H 0 1‖, norm_nonneg (H 0 0)]
  have hm1 : (-1 : ℝ) ≤ ‖H 0 0‖ := by linarith [norm_nonneg (H 0 0)]
  have hcos_beta : Real.cos (eulerAngles θ φ θ' φ').2.1 = 2 * ‖H 0 0‖ ^ 2 - 1 := by
    rw [show (eulerAngles θ φ θ' φ').2.1 = 2 * Real.arccos ‖H 0 0‖ by rw [eulerAngles_def],
      Real.cos_two_mul, Real.cos_arccos hm1 hle1]
  rw [hcos_beta, ← Complex.ofReal_inj]
  have hsq : ((‖H 0 0‖ ^ 2 : ℝ) : ℂ) = H 0 0 * star (H 0 0) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hH00 : H 0 0 = _ := relRot_apply_zero_zero θ φ θ' φ'
  have hstar : star (H 0 0) = (Real.cos (θ / 2) : ℂ) * (Real.cos (θ' / 2) : ℂ) *
      Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ' / 2) : ℂ) *
        Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hH00, Complex.star_def, map_add, map_mul, map_mul, map_mul, map_mul]
    simp only [Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_neg]
    ring_nf
  have hexp_pm : Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_add : Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I) ^ 2 +
      Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 =
      2 * (Real.cos (φ - φ') : ℂ) := by
    rw [exp_half_sq, exp_neg_half_sq]; ring
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hsc' : (Real.cos (θ' / 2) : ℂ) ^ 2 + (Real.sin (θ' / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ' / 2)
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hsq,
    hstar, hH00, ofReal_cos_eq_half θ, ofReal_cos_eq_half θ',
    ofReal_sin_eq_half θ, ofReal_sin_eq_half θ']
  set c := (Real.cos (θ / 2) : ℂ)
  set s := (Real.sin (θ / 2) : ℂ)
  set c' := (Real.cos (θ' / 2) : ℂ)
  set s' := (Real.sin (θ' / 2) : ℂ)
  linear_combination 2 * (c ^ 2 * c' ^ 2 + s ^ 2 * s' ^ 2) * hexp_pm +
    2 * c * s * c' * s' * hexp_add + (c' ^ 2 + s' ^ 2) * hsc + hsc'

private lemma eulerAngles_z1 (θ φ θ' φ' : ℝ) :
    let (α, β, _γ) := eulerAngles θ φ θ' φ'
    let H := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
    H 0 0 * star (-(H 0 1)) =
      (((1 / 2 : ℝ) * Real.sin β : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  have heq := eulerAngles_eq θ φ θ' φ'
  rcases h : eulerAngles θ φ θ' φ' with ⟨α, β, γ⟩
  rw [h] at heq; dsimp only at heq ⊢
  have h00 : (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((((γ + α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.cos (β / 2) : ℂ) := by
    rw [← heq, coe_euler_apply_zero_zero]
  have h01 : -(relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      Complex.exp ((((γ - α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.sin (β / 2) : ℂ) := by
    rw [← heq, coe_euler_apply_zero_one, neg_neg]
  rw [h00, h01, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsin : (1 / 2 : ℝ) * Real.sin β = Real.cos (β / 2) * Real.sin (β / 2) := by
    have h2 := Real.sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h2
    linarith
  rw [hsin]; push_cast
  calc Complex.exp ((((γ : ℂ) + α) / 2) * Complex.I) * Complex.cos ((β : ℂ) / 2) *
        (Complex.exp ((((γ : ℂ) - α) / 2) * -Complex.I) * Complex.sin ((β : ℂ) / 2))
      = Complex.cos ((β : ℂ) / 2) * Complex.sin ((β : ℂ) / 2) *
          (Complex.exp ((((γ : ℂ) + α) / 2) * Complex.I) *
            Complex.exp ((((γ : ℂ) - α) / 2) * -Complex.I)) := by ring
    _ = Complex.cos ((β : ℂ) / 2) * Complex.sin ((β : ℂ) / 2) *
          Complex.exp ((α : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 2; ring

private lemma eulerAngles_z2 (θ φ θ' φ' : ℝ) :
    let (_α, β, γ) := eulerAngles θ φ θ' φ'
    let H := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
    H 0 0 * (-(H 0 1)) =
      (((1 / 2 : ℝ) * Real.sin β : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by
  have heq := eulerAngles_eq θ φ θ' φ'
  rcases h : eulerAngles θ φ θ' φ' with ⟨α, β, γ⟩
  rw [h] at heq; dsimp only at heq ⊢
  have h00 : (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((((γ + α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.cos (β / 2) : ℂ) := by
    rw [← heq, coe_euler_apply_zero_zero]
  have h01 : -(relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      Complex.exp ((((γ - α) / 2 : ℝ) : ℂ) * Complex.I) * (Real.sin (β / 2) : ℂ) := by
    rw [← heq, coe_euler_apply_zero_one, neg_neg]
  rw [h00, h01]
  have hsin : (1 / 2 : ℝ) * Real.sin β = Real.cos (β / 2) * Real.sin (β / 2) := by
    have h2 := Real.sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h2
    linarith
  rw [hsin]; push_cast
  calc Complex.exp ((((γ : ℂ) + α) / 2) * Complex.I) * Complex.cos ((β : ℂ) / 2) *
        (Complex.exp ((((γ : ℂ) - α) / 2) * Complex.I) * Complex.sin ((β : ℂ) / 2))
      = Complex.cos ((β : ℂ) / 2) * Complex.sin ((β : ℂ) / 2) *
          (Complex.exp ((((γ : ℂ) + α) / 2) * Complex.I) *
            Complex.exp ((((γ : ℂ) - α) / 2) * Complex.I)) := by ring
    _ = Complex.cos ((β : ℂ) / 2) * Complex.sin ((β : ℂ) / 2) *
          Complex.exp ((γ : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 2; ring

private lemma relRot_z1_explicit (θ φ θ' φ' : ℝ) :
    let H := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
    H 0 0 * star (-(H 0 1)) =
      (((1 / 2 : ℝ) * (Real.sin θ * Real.cos θ' -
          Real.cos θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) +
        (((-(1 / 2 : ℝ) * Real.sin θ' * Real.sin (φ - φ')) : ℝ) : ℂ) * Complex.I := by
  dsimp only
  have h00 := relRot_apply_zero_zero θ φ θ' φ'
  have h01 := relRot_apply_zero_one θ φ θ' φ'
  set c := (Real.cos (θ / 2) : ℂ); set s := (Real.sin (θ / 2) : ℂ)
  set c' := (Real.cos (θ' / 2) : ℂ); set s' := (Real.sin (θ' / 2) : ℂ)
  set ep := Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)
  set em := Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I))
  have hstar : star (-((relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) =
      s * c' * em - c * s' * ep := by
    rw [h01, neg_add, neg_mul, neg_mul, neg_neg, Complex.star_def, map_add, map_neg, map_mul,
      map_mul, map_mul, map_mul]
    dsimp only [c, s, c', s', ep, em]
    simp only [Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      map_neg, mul_neg, neg_neg]
    ring
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [hstar, h00, ofReal_cos_eq_half θ, ofReal_cos_eq_half θ',
    ofReal_sin_eq_half θ, ofReal_sin_eq_half θ']
  have hexp_pm : ep * em = 1 := by
    dsimp only [ep, em]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination (c * s * c' ^ 2 - c * s * s' ^ 2) * hexp_pm -
    c ^ 2 * c' * s' * exp_half_sq (φ - φ') + s ^ 2 * c' * s' * exp_neg_half_sq (φ - φ') -
    (Real.sin (φ - φ') : ℂ) * Complex.I * c' * s' * hsc

private lemma relRot_z2_explicit (θ φ θ' φ' : ℝ) :
    let H := (relRot θ φ θ' φ' : Matrix (Fin 2) (Fin 2) ℂ)
    H 0 0 * (-(H 0 1)) =
      (((1 / 2 : ℝ) * (Real.sin θ * Real.cos θ' * Real.cos (φ - φ') -
          Real.cos θ * Real.sin θ') : ℝ) : ℂ) +
        (((1 / 2 : ℝ) * Real.sin θ * Real.sin (φ - φ') : ℝ) : ℂ) * Complex.I := by
  dsimp only
  have h00 := relRot_apply_zero_zero θ φ θ' φ'
  have h01 := relRot_apply_zero_one θ φ θ' φ'
  set c := (Real.cos (θ / 2) : ℂ); set s := (Real.sin (θ / 2) : ℂ)
  set c' := (Real.cos (θ' / 2) : ℂ); set s' := (Real.sin (θ' / 2) : ℂ)
  set ep := Complex.exp ((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I)
  set em := Complex.exp (-((((φ - φ') / 2 : ℝ) : ℂ) * Complex.I))
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [h00, h01, ofReal_cos_eq_half θ, ofReal_cos_eq_half θ',
    ofReal_sin_eq_half θ, ofReal_sin_eq_half θ']
  have hexp_pm : ep * em = 1 := by
    dsimp only [ep, em]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsc' : c' ^ 2 + s' ^ 2 = 1 := by
    dsimp only [c', s']; exact_mod_cast Real.cos_sq_add_sin_sq (θ' / 2)
  linear_combination (-c ^ 2 * c' * s' + s ^ 2 * c' * s') * hexp_pm +
    c * s * c' ^ 2 * exp_half_sq (φ - φ') - c * s * s' ^ 2 * exp_neg_half_sq (φ - φ') +
    (Real.sin (φ - φ') : ℂ) * Complex.I * c * s * hsc'

/-- Non-vanishing of `sin α`, `sin β`, `sin γ` when `sin θ ≠ 0`, `sin θ' ≠ 0`, and
`sin (φ - φ') ≠ 0`. -/
theorem eulerAngles_sin_ne_zero {θ φ θ' φ' : ℝ}
    (hθ : Real.sin θ ≠ 0) (hθ' : Real.sin θ' ≠ 0) (hφ : Real.sin (φ - φ') ≠ 0) :
    Real.sin (eulerAngles θ φ θ' φ').1 ≠ 0 ∧
      Real.sin (eulerAngles θ φ θ' φ').2.1 ≠ 0 ∧
      Real.sin (eulerAngles θ φ θ' φ').2.2 ≠ 0 := by
  have hz1 := eulerAngles_z1 θ φ θ' φ'
  have hz1e := relRot_z1_explicit θ φ θ' φ'
  have hz2 := eulerAngles_z2 θ φ θ' φ'
  have hz2e := relRot_z2_explicit θ φ θ' φ'
  rcases h : eulerAngles θ φ θ' φ' with ⟨α, β, γ⟩
  rw [h] at hz1 hz2; dsimp only at hz1 hz2 ⊢
  have him1 := congrArg Complex.im (hz1.symm.trans hz1e)
  have him2 := congrArg Complex.im (hz2.symm.trans hz2e)
  rw [Complex.exp_mul_I] at him1 him2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
    Complex.cos_ofReal_re, Complex.I_re, mul_zero, add_zero, zero_mul,
    Complex.add_re, Complex.sin_ofReal_im, zero_add] at him1 him2
  have h1 : (1 / 2 : ℝ) * Real.sin β * Real.sin α ≠ 0 := by
    rw [him1]; exact mul_ne_zero (mul_ne_zero (by norm_num) hθ') hφ
  have h2 : (1 / 2 : ℝ) * Real.sin β * Real.sin γ ≠ 0 := by
    rw [him2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hθ) hφ
  exact ⟨right_ne_zero_of_mul h1, right_ne_zero_of_mul (left_ne_zero_of_mul h1),
    right_ne_zero_of_mul h2⟩

/-- Spherical-trigonometric formula for `cot α` in terms of `(θ, φ, θ', φ')`. -/
theorem cot_eulerAngles_alpha {θ φ θ' φ' : ℝ}
    (hθ : Real.sin θ ≠ 0) (hθ' : Real.sin θ' ≠ 0) (hφ : Real.sin (φ - φ') ≠ 0) :
    Real.cot (eulerAngles θ φ θ' φ').1 =
      Real.cos θ * Real.cot (φ - φ') - Real.cot θ' * Real.sin θ * (Real.sin (φ - φ'))⁻¹ := by
  have hne := eulerAngles_sin_ne_zero hθ hθ' hφ
  have hz1 := eulerAngles_z1 θ φ θ' φ'
  have hz1e := relRot_z1_explicit θ φ θ' φ'
  rcases h : eulerAngles θ φ θ' φ' with ⟨α, β, γ⟩
  rw [h] at hz1 hne; dsimp only at hz1 hne ⊢
  have heq := hz1.symm.trans hz1e
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [Complex.exp_mul_I] at hre him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hre him
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hdiv : Real.cos α / Real.sin α =
      ((1 / 2 : ℝ) * (Real.sin θ * Real.cos θ' - Real.cos θ * Real.sin θ' * Real.cos (φ - φ'))) /
        (-(1 / 2 : ℝ) * Real.sin θ' * Real.sin (φ - φ')) := by
    rw [← hre, ← him]; field_simp [hne.2.1, hne.1]
  rw [hdiv]; field_simp [hθ', hφ]; ring

/-- Spherical-trigonometric formula for `cot γ` in terms of `(θ, φ, θ', φ')`. -/
theorem cot_eulerAngles_gamma {θ φ θ' φ' : ℝ}
    (hθ : Real.sin θ ≠ 0) (hθ' : Real.sin θ' ≠ 0) (hφ : Real.sin (φ - φ') ≠ 0) :
    Real.cot (eulerAngles θ φ θ' φ').2.2 =
      Real.cos θ' * Real.cot (φ - φ') - Real.cot θ * Real.sin θ' * (Real.sin (φ - φ'))⁻¹ := by
  have hne := eulerAngles_sin_ne_zero hθ hθ' hφ
  have hz2 := eulerAngles_z2 θ φ θ' φ'
  have hz2e := relRot_z2_explicit θ φ θ' φ'
  rcases h : eulerAngles θ φ θ' φ' with ⟨α, β, γ⟩
  rw [h] at hz2 hne; dsimp only at hz2 hne ⊢
  have heq := hz2.symm.trans hz2e
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [Complex.exp_mul_I] at hre him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hre him
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hdiv : Real.cos γ / Real.sin γ =
      ((1 / 2 : ℝ) * (Real.sin θ * Real.cos θ' * Real.cos (φ - φ') - Real.cos θ * Real.sin θ')) /
        ((1 / 2 : ℝ) * Real.sin θ * Real.sin (φ - φ')) := by
    rw [← hre, ← him]; field_simp [hne.2.1, hne.2.2]
  rw [hdiv]; field_simp [hθ, hφ]

-- ## Homogeneous polynomial representation of SU(2)

private def repAct (g : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![g 0 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + g 1 0 • MvPolynomial.X 1,
      g 0 1 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + g 1 1 • MvPolynomial.X 1]

private def monIdx (N k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (N - k)

private def binNorm (N k : ℕ) : ℝ :=
  Real.sqrt (((k.factorial : ℝ) * ((N - k).factorial : ℝ)))

private lemma binNorm_pos (N k : ℕ) : 0 < binNorm N k := by dsimp only [binNorm]; positivity

private lemma binNorm_sq (N k : ℕ) :
    binNorm N k ^ 2 = (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by
  dsimp only [binNorm]; exact Real.sq_sqrt (by positivity)

/-- Matrix representation of `GL₂(ℂ)` on homogeneous polynomials of degree `N` in two
variables, in the orthonormal basis `(X₀^j X₁^{N-j}) / sqrt(j! (N-j)!)`. -/
def repMatrix (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    (binNorm N i / binNorm N j : ℂ) *
      (repAct g (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j))).coeff
        (monIdx N i)

private lemma repMatrix_apply (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (N + 1)) :
    repMatrix N g i j =
      (binNorm N i / binNorm N j : ℂ) *
        (repAct g (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j))).coeff
          (monIdx N i) := by
  rfl

private lemma repAct_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    repAct (g * h) = (repAct g).comp (repAct h) := by
  apply MvPolynomial.algHom_ext
  intro k
  dsimp [repAct]
  fin_cases k <;>
    simp [Algebra.smul_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma repAct_isHomogeneous (g : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) (j : Fin (N + 1)) :
    (repAct g (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j))).IsHomogeneous
      N := by
  have hj : (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (N - j)).IsHomogeneous N := by
    have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (j : ℕ)).IsHomogeneous j := by
      simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin 2)).pow j
    have h1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (N - j)).IsHomogeneous (N - j) := by
      simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) (1 : Fin 2)).pow (N - j)
    have hmul := h0.mul h1
    rwa [show (j : ℕ) + (N - j) = N by omega] at hmul
  have hgen : ∀ k : Fin 2,
      (![g 0 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + g 1 0 • MvPolynomial.X 1,
        g 0 1 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + g 1 1 • MvPolynomial.X 1]
          k).IsHomogeneous 1 := by
    intro k
    fin_cases k <;> refine MvPolynomial.IsHomogeneous.add ?_ ?_ <;>
      rw [Algebra.smul_def] <;>
      exact (MvPolynomial.isHomogeneous_X (R := ℂ) _).C_mul _
  simpa only [repAct, one_mul] using hj.aeval _ hgen

private lemma homogeneous_fin_two_eq_sum {p : MvPolynomial (Fin 2) ℂ} {N : ℕ}
    (hp : p.IsHomogeneous N) :
    p = ∑ k : Fin (N + 1), p.coeff (monIdx N k) •
      (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - k)) := by
  ext s
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext a; fin_cases a <;> simp
  rw [hs_eq]
  simp_rw [MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
  by_cases hsN : s 0 + s 1 = N
  · rw [Finset.sum_eq_single ⟨s 0, by omega⟩]
    · simp [monIdx, show N - s 0 = s 1 by omega, ← hs_eq]
    · intro k _ hkne; simp [show (k : ℕ) ≠ s 0 from fun h ↦ hkne (Fin.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hsum0 : ∑ k : Fin (N + 1),
        p.coeff (monIdx N k) * (if (k : ℕ) = s 0 ∧ N - k = s 1 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬((k : ℕ) = s 0 ∧ N - k = s 1) := by rintro ⟨h1, h2⟩; exact hsN (by omega)
      simp [hne]
    rw [hsum0]
    exact hp.coeff_eq_zero (by rw [← hs_eq, Finsupp.degree_eq_sum, Fin.sum_univ_two]; exact hsN)

/-- Multiplicativity of `repMatrix`: `repMatrix N (g * h) = repMatrix N g * repMatrix N h`. -/
theorem repMatrix_mul (N : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    repMatrix N (g * h) = repMatrix N g * repMatrix N h := by
  ext i j
  rw [Matrix.mul_apply, repMatrix_apply]
  have hcomp : repAct (g * h)
        (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j)) =
      ∑ k : Fin (N + 1),
        ((repAct h (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j))).coeff
          (monIdx N k)) •
          repAct g (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - k)) := by
    rw [repAct_mul, AlgHom.comp_apply]
    conv_lhs => arg 2; rw [homogeneous_fin_two_eq_sum (repAct_isHomogeneous h N j)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  rw [hcomp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, repMatrix_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : (binNorm N k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N k).ne'
  have hbj : (binNorm N j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N j).ne'
  field_simp [hbk, hbj]

private def idx0 : Fin 2 → Fin 4 := fun k ↦ ⟨k, by omega⟩
private def idx1 : Fin 2 → Fin 4 := fun k ↦ ⟨(k : ℕ) + 2, by omega⟩

private lemma idx0_inj : Function.Injective idx0 := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [idx0]

private lemma idx1_inj : Function.Injective idx1 := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [idx1]

private lemma idx0_ne_idx1 (a b : Fin 2) : idx0 a ≠ idx1 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma coeff_finFour_sum_aux (N : ℕ) (f f' : Fin 2 → Fin 4)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hdisj : ∀ a b : Fin 2, f a ≠ f' b)
    (p : ℕ → MvPolynomial (Fin 2) ℂ) (s₀ : Fin 2 →₀ ℕ) (k₀ : ℕ) (hk₀ : k₀ < N + 1) :
    let d : Fin 4 →₀ ℕ := Finsupp.mapDomain f s₀ + Finsupp.mapDomain f' (monIdx N k₀)
    (∑ k ∈ Finset.range (N + 1),
        MvPolynomial.rename f (p k) *
          MvPolynomial.monomial
            (Finsupp.single (f' 0) k + Finsupp.single (f' 1) (N - k)) 1).coeff d =
      (p k₀).coeff s₀ := by
  intro d
  rw [MvPolynomial.coeff_sum]
  have hdisj_val : ∀ (u : Fin 2 →₀ ℕ) (a : Fin 2), Finsupp.mapDomain f u (f' a) = 0 :=
    fun u a ↦ Finsupp.mapDomain_of_notMem_range u (f' a) fun ⟨b, hb⟩ ↦ hdisj b a hb
  have hdisj_val' : ∀ (u : Fin 2 →₀ ℕ) (a : Fin 2), Finsupp.mapDomain f' u (f a) = 0 :=
    fun u a ↦ Finsupp.mapDomain_of_notMem_range u (f a) fun ⟨b, hb⟩ ↦ (hdisj a b).symm hb
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (MvPolynomial.rename f (p k) *
          MvPolynomial.monomial
            (Finsupp.single (f' 0) k + Finsupp.single (f' 1) (N - k)) 1).coeff d =
        if k = k₀ then (p k).coeff s₀ else 0 := by
    intro k _
    set m : Fin 4 →₀ ℕ := Finsupp.single (f' 0) k + Finsupp.single (f' 1) (N - k)
    have hm_eq : m = Finsupp.mapDomain f' (monIdx N k) := by
      rw [monIdx, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    conv_lhs => rw [(p k).as_sum, map_sum, Finset.sum_mul]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hk : k = k₀
    · subst hk
      rw [ite_eq_left rfl]
      have hiff : ∀ u, Finsupp.mapDomain f u + m = d ↔ u = s₀ := by
        intro u
        refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [d, hm_eq]⟩
        ext a
        have ha := congrArg (fun x : Fin 4 →₀ ℕ ↦ x (f a)) h
        simpa only [Finsupp.add_apply, d, Finsupp.mapDomain_apply_of_injective hf, hm_eq,
          hdisj_val' _ a, add_zero] using ha
      simp_rw [hiff]
      by_cases hmem : s₀ ∈ (p k).support
      · rw [Finset.sum_eq_single s₀]
        · simp
        · intro u _ hu; simp [hu]
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        exact Finset.sum_eq_zero fun u hu ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd (h ▸ hu) hmem)
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : Finsupp.mapDomain f u + m ≠ d := by
        intro h
        have h0 := congrArg (fun x : Fin 4 →₀ ℕ ↦ x (f' 0)) h
        have hm0 : m (f' 0) = k := by
          simp [m, Ne.symm (hf'.ne (by decide : (0 : Fin 2) ≠ 1))]
        have hd0 : d (f' 0) = k₀ := by
          simp [d, hdisj_val, Finsupp.mapDomain_apply_of_injective hf', monIdx]
        rw [Finsupp.add_apply, hdisj_val, zero_add, hm0, hd0] at h0
        exact hk h0
      simp [hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk₀]

private lemma coeff_finFour_bi (N : ℕ) (f f' : Fin 2 → Fin 4)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hdisj : ∀ a b : Fin 2, f a ≠ f' b)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (i₀ j₀ : Fin (N + 1)) :
    let P₀ := MvPolynomial.rename f (repAct g (MvPolynomial.X 0))
    let P₁ := MvPolynomial.rename f (repAct g (MvPolynomial.X 1))
    let d : Fin 4 →₀ ℕ := Finsupp.mapDomain f (monIdx N i₀) + Finsupp.mapDomain f' (monIdx N j₀)
    ((MvPolynomial.X (f' 0) * P₀ + MvPolynomial.X (f' 1) * P₁) ^ N).coeff d =
      (N.choose (j₀ : ℕ) : ℂ) *
        (repAct g (MvPolynomial.X (0 : Fin 2) ^ (j₀ : ℕ) * MvPolynomial.X 1 ^ (N - j₀))).coeff
          (monIdx N i₀) := by
  intro P₀ P₁ d
  have hpow : (MvPolynomial.X (f' 0) * P₀ + MvPolynomial.X (f' 1) * P₁) ^ N =
      ∑ j ∈ Finset.range (N + 1),
        MvPolynomial.rename f
          (MvPolynomial.C (N.choose j : ℂ) *
            repAct g (MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ (N - j))) *
          MvPolynomial.monomial
            (Finsupp.single (f' 0) j + Finsupp.single (f' 1) (N - j)) 1 := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hact : MvPolynomial.rename f
          (repAct g (MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ (N - j))) =
        P₀ ^ j * P₁ ^ (N - j) := by
      simp only [map_mul, map_pow, P₀, P₁]
    have hmon : (MvPolynomial.X (f' 0) : MvPolynomial (Fin 4) ℂ) ^ j *
          MvPolynomial.X (f' 1) ^ (N - j) =
        MvPolynomial.monomial
          (Finsupp.single (f' 0) j + Finsupp.single (f' 1) (N - j)) (1 : ℂ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [mul_pow, mul_pow, map_mul, MvPolynomial.rename_C, hact, ← hmon,
      ← map_natCast MvPolynomial.C (N.choose j)]
    ring
  rw [hpow, coeff_finFour_sum_aux N f f' hf hf' hdisj _ (monIdx N i₀) j₀ j₀.isLt,
    MvPolynomial.coeff_C_mul]

/-- Transpose compatibility of `repMatrix`: `repMatrix N gᵀ = (repMatrix N g)ᵀ`. -/
theorem repMatrix_transpose (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    repMatrix N gᵀ = (repMatrix N g)ᵀ := by
  ext i₀ j₀
  rw [Matrix.transpose_apply, repMatrix_apply, repMatrix_apply]
  have hid :
      (MvPolynomial.X (idx1 0) * MvPolynomial.rename idx0 (repAct g (MvPolynomial.X 0)) +
        MvPolynomial.X (idx1 1) * MvPolynomial.rename idx0 (repAct g (MvPolynomial.X 1))) ^ N =
      (MvPolynomial.X (idx0 0) * MvPolynomial.rename idx1 (repAct gᵀ (MvPolynomial.X 0)) +
        MvPolynomial.X (idx0 1) *
          MvPolynomial.rename idx1 (repAct gᵀ (MvPolynomial.X 1))) ^ N := by
    have hx0 : idx0 0 = 0 := rfl
    have hx1 : idx0 1 = 1 := rfl
    have hy0 : idx1 0 = 2 := rfl
    have hy1 : idx1 1 = 3 := rfl
    congr 1
    simp only [repAct, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, Matrix.transpose_apply, hx0, hx1, hy0, hy1]
    ring
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦
    p.coeff (Finsupp.mapDomain idx0 (monIdx N j₀) + Finsupp.mapDomain idx1 (monIdx N i₀))) hid
  rw [coeff_finFour_bi N idx0 idx1 idx0_inj idx1_inj idx0_ne_idx1 g j₀ i₀] at hcoeff
  have hdisj' : ∀ a b : Fin 2, idx1 a ≠ idx0 b := fun a b ↦ (idx0_ne_idx1 b a).symm
  rw [add_comm (Finsupp.mapDomain idx0 (monIdx N j₀))] at hcoeff
  rw [coeff_finFour_bi N idx1 idx0 idx1_inj idx0_inj hdisj' gᵀ i₀ j₀] at hcoeff
  have hchoose : ∀ k : Fin (N + 1),
      (N.choose (k : ℕ) : ℂ) = (N.factorial : ℂ) / (binNorm N k : ℂ) ^ 2 := by
    intro k
    have hc : (N.choose (k : ℕ) : ℂ) *
        (((k : ℕ).factorial : ℝ) * ((N - k).factorial : ℝ) : ℂ) = (N.factorial : ℂ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ k.isLt)
    have hsq : (binNorm N k : ℂ) ^ 2 =
        (((k : ℕ).factorial : ℝ) * ((N - k).factorial : ℝ) : ℂ) := by
      exact_mod_cast binNorm_sq N k
    have hbk : (binNorm N k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N k).ne'
    rw [← hsq] at hc
    exact eq_div_of_mul_eq (pow_ne_zero 2 hbk) hc
  rw [hchoose i₀, hchoose j₀] at hcoeff
  have hbi : (binNorm N i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N i₀).ne'
  have hbj : (binNorm N j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N j₀).ne'
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hdiv := congrArg (fun z : ℂ ↦
    z * ((binNorm N i₀ : ℂ) * (binNorm N j₀ : ℂ) / (N.factorial : ℂ))) hcoeff
  field_simp [hbi, hbj, hN] at hdiv ⊢
  linear_combination -hdiv

private lemma repAct_map_star (g : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    repAct (g.map star) (MvPolynomial.map (starRingEnd ℂ) p) =
      MvPolynomial.map (starRingEnd ℂ) (repAct g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [repAct]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.map_X, hp]
    congr 1
    fin_cases k <;> simp [repAct, Algebra.smul_def]

/-- Conjugate-transpose compatibility of `repMatrix`: `repMatrix N gᴴ = (repMatrix N g)ᴴ`. -/
theorem repMatrix_conjTranspose (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    repMatrix N gᴴ = (repMatrix N g)ᴴ := by
  have hg : gᴴ = (g.map star)ᵀ := rfl
  ext i j
  rw [hg, repMatrix_transpose, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    repMatrix_apply, repMatrix_apply]
  have hp : MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X 1 ^ (N - i)) =
      MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X 1 ^ (N - i) := by simp
  have hact : repAct (g.map star)
      (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X 1 ^ (N - i)) =
      MvPolynomial.map (starRingEnd ℂ)
        (repAct g (MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X 1 ^ (N - i))) := by
    conv_lhs => rw [← hp]
    exact repAct_map_star g _
  rw [hact, MvPolynomial.coeff_map]
  simp only [star_mul, Complex.star_def, ← Complex.ofReal_div, Complex.conj_ofReal]
  rw [mul_comm]

-- ## Euler-angle evaluation and Wigner D-matrix identity

lemma admissible_natPart_add_lt {ℓ m : SpinHalfInt} (hm : SpinHalfInt.Admissible ℓ m) :
    (ℓ + m).natPart < ℓ.twice.toNat + 1 := by
  have h2i : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_add
  have hle := (SpinHalfInt.abs_le_iff.mp hm.abs_le).2
  have hℓ0 : 0 ≤ ℓ.twice := hm.nonneg
  simp only [SpinHalfInt.le_iff_twice] at hle
  omega

private lemma admissible_natPart_sub_eq {ℓ m : SpinHalfInt} (hm : SpinHalfInt.Admissible ℓ m) :
    ℓ.twice.toNat - (ℓ + m).natPart = (ℓ - m).natPart := by
  have h2i : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_add
  have h2sub : 2 * ((ℓ - m).natPart : ℤ) = ℓ.twice - m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.sub_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_sub
  have hℓ0 : 0 ≤ ℓ.twice := hm.nonneg
  omega

private lemma repMatrix_rotZ (N : ℕ) (φ : ℝ) (i j : Fin (N + 1)) :
    repMatrix N (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = j then
        Complex.exp ((((2 * (i : ℤ) - (N : ℤ) : ℤ) : ℝ) / 2 : ℝ) * φ * Complex.I)
      else 0 := by
  rw [repMatrix_apply]
  have hact0 : repAct (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.X 0) =
      Complex.exp ((φ : ℂ) / 2 * Complex.I) • MvPolynomial.X 0 := by simp [repAct]
  have hact1 : repAct (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.X 1) =
      Complex.exp (-((φ : ℂ) / 2 * Complex.I)) • MvPolynomial.X 1 := by simp [repAct]
  have hact : repAct (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ)
        (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j)) =
      (Complex.exp ((φ : ℂ) / 2 * Complex.I) ^ (j : ℕ) *
        Complex.exp (-((φ : ℂ) / 2 * Complex.I)) ^ (N - j)) •
        (MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) * MvPolynomial.X 1 ^ (N - j)) := by
    rw [map_mul, map_pow, map_pow, hact0, hact1, smul_pow, smul_pow, smul_mul_smul_comm]
  rw [hact, MvPolynomial.coeff_smul, smul_eq_mul, monIdx,
    MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one]
    have hbi : (binNorm N i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N i).ne'
    rw [div_self hbi, one_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]; ring
  · have hne : ¬((j : ℕ) = (i : ℕ) ∧ N - j = N - i) := fun h ↦ hij (Fin.ext h.1.symm)
    rw [ite_eq_right hij, ite_eq_right hne]
    simp

private lemma repMatrix_rotY {ℓ m m' : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hm' : SpinHalfInt.Admissible ℓ m') (θ : ℝ) :
    repMatrix ℓ.twice.toNat (rotY θ : Matrix (Fin 2) (Fin 2) ℂ)
        ⟨(ℓ + m).natPart, admissible_natPart_add_lt hm⟩
        ⟨(ℓ + m').natPart, admissible_natPart_add_lt hm'⟩ =
      (wignerSmallD ℓ m m' θ : ℂ) := by
  rw [repMatrix_apply, monIdx, wignerSmallD_def, ite_eq_left ⟨hm, hm'⟩]
  dsimp only
  set N := ℓ.twice.toNat; set n := (ℓ + m).natPart; set nm := (ℓ - m).natPart
  set a := (ℓ + m').natPart; set b := (ℓ - m').natPart
  have hni : N - n = nm := admissible_natPart_sub_eq hm
  have hnj : N - a = b := admissible_natPart_sub_eq hm'
  rw [hni, hnj]
  set c : ℂ := (Real.cos (θ / 2) : ℂ); set s : ℂ := (Real.sin (θ / 2) : ℂ)
  have hact0 : repAct (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.X 0) =
      c • MvPolynomial.X 0 + s • MvPolynomial.X 1 := by
    simp [repAct, c, s, Complex.ofReal_cos, Complex.ofReal_sin]
  have hact1 : repAct (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) (MvPolynomial.X 1) =
      (-s) • MvPolynomial.X 0 + c • MvPolynomial.X 1 := by
    simp [repAct, c, s, Complex.ofReal_cos, Complex.ofReal_sin]
  have hpow0 : (c • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) +
        s • MvPolynomial.X 1) ^ a =
      ∑ k ∈ Finset.range (a + 1), ((a.choose k : ℂ) * c ^ k * s ^ (a - k)) •
        (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ (a - k)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_pow, smul_pow, smul_mul_smul_comm,
      mul_comm _ (↑(a.choose k) : MvPolynomial (Fin 2) ℂ), ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; ring
  have hpow1 : ((-s) • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) +
        c • MvPolynomial.X 1) ^ b =
      ∑ p ∈ Finset.range (b + 1), ((b.choose p : ℂ) * (-1 : ℂ) ^ p * s ^ p * c ^ (b - p)) •
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X 1 ^ (b - p)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_pow, smul_pow, smul_mul_smul_comm,
      mul_comm _ (↑(b.choose p) : MvPolynomial (Fin 2) ℂ), ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, neg_eq_neg_one_mul, mul_pow]
    congr 1; ring
  rw [map_mul, map_pow, map_pow, hact0, hact1, hpow0, hpow1, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, smul_mul_smul_comm, MvPolynomial.coeff_smul,
    smul_eq_mul]
  have hprod_coeff : ∀ k p : ℕ,
      ((MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ (a - k)) *
          (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X 1 ^ (b - p))).coeff
            (Finsupp.single 0 n + Finsupp.single 1 nm) =
        if k + p = n ∧ (a - k) + (b - p) = nm then (1 : ℂ) else 0 := by
    intro k p
    rw [show (MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ (a - k)) *
          (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X 1 ^ (b - p)) =
        MvPolynomial.X (R := ℂ) 0 ^ (k + p) * MvPolynomial.X 1 ^ ((a - k) + (b - p)) by ring,
      MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
  simp_rw [hprod_coeff]
  have hsum_eq :
      ∑ k ∈ Finset.range (a + 1), ∑ p ∈ Finset.range (b + 1),
        ((a.choose k : ℂ) * c ^ k * s ^ (a - k) *
          ((b.choose p : ℂ) * (-1 : ℂ) ^ p * s ^ p * c ^ (b - p))) *
          (if k + p = n ∧ (a - k) + (b - p) = nm then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          (a.choose k : ℂ) * (b.choose (n - k) : ℂ) * (-1 : ℂ) ^ (n + k) *
            s ^ ((a - k) + (n - k)) * c ^ (k + (b - (n - k)))
        else 0 := by
    have hn_le : n ≤ N := Nat.le_of_lt_succ (admissible_natPart_add_lt hm)
    have ha_le : a ≤ N := Nat.le_of_lt_succ (admissible_natPart_add_lt hm')
    have htot : n + nm = a + b := by omega
    have hinner : ∀ k ∈ Finset.range (a + 1),
        (∑ p ∈ Finset.range (b + 1),
          ((a.choose k : ℂ) * c ^ k * s ^ (a - k) *
            ((b.choose p : ℂ) * (-1 : ℂ) ^ p * s ^ p * c ^ (b - p))) *
            (if k + p = n ∧ (a - k) + (b - p) = nm then (1 : ℂ) else 0)) =
        if k ≤ n ∧ n - k ≤ b then
          (a.choose k : ℂ) * (b.choose (n - k) : ℂ) * (-1 : ℂ) ^ (n + k) *
            s ^ ((a - k) + (n - k)) * c ^ (k + (b - (n - k)))
        else 0 := by
      intro k hk
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hcond : k ≤ n ∧ n - k ≤ b
      · rw [ite_eq_left hcond, Finset.sum_eq_single (n - k)]
        · have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ (n + k) := by
            rw [show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
          rw [ite_eq_left ⟨by omega, by omega⟩, mul_one, hsign, pow_add, pow_add]; ring
        · intro p _ hp; rw [ite_eq_right (fun h ↦ hp (by omega)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2)) hnot
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpb : p ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [ite_eq_right (fun h ↦ hcond (by omega)), mul_zero]
    rw [Finset.sum_congr rfl hinner,
      ← Finset.sum_filter (p := fun k ↦ k ≤ n ∧ n - k ≤ b),
      ← Finset.sum_filter (p := fun k ↦ k ≤ a ∧ n - k ≤ b)]
    refine Finset.sum_congr ?_ fun k _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsum_eq, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hcond : k ≤ a ∧ n - k ≤ b
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    dsimp only [c, s]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have hfac_ne : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hca : (a.choose k : ℂ) = (a.factorial : ℂ) /
        ((k.factorial : ℂ) * ((a - k).factorial : ℂ)) := by
      have hc : (a.choose k : ℂ) * ((k.factorial : ℂ) * ((a - k).factorial : ℂ)) =
          (a.factorial : ℂ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcond.1
      exact eq_div_of_mul_eq (mul_ne_zero (hfac_ne k) (hfac_ne (a - k))) hc
    have hcb : (b.choose (n - k) : ℂ) = (b.factorial : ℂ) /
        (((n - k).factorial : ℂ) * ((b - (n - k)).factorial : ℂ)) := by
      have hc : (b.choose (n - k) : ℂ) *
          (((n - k).factorial : ℂ) * ((b - (n - k)).factorial : ℂ)) = (b.factorial : ℂ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcond.2
      exact eq_div_of_mul_eq (mul_ne_zero (hfac_ne (n - k)) (hfac_ne (b - (n - k)))) hc
    have hsqrt : (Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
          (a.factorial : ℝ) * (b.factorial : ℝ)) : ℂ) =
        (binNorm N n : ℂ) * (binNorm N a : ℂ) := by
      dsimp only [binNorm]
      rw [hni, hnj, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2; ring
    have hbj_sq : (binNorm N a : ℂ) ^ 2 = (a.factorial : ℂ) * (b.factorial : ℂ) := by
      rw [← hnj]; exact_mod_cast binNorm_sq N a
    have hba : (binNorm N a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (binNorm_pos N a).ne'
    have hfac : (k.factorial : ℂ) * ((n - k).factorial : ℂ) *
        ((a - k).factorial : ℂ) * ((b - (n - k)).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hfac_ne k) (hfac_ne (n - k))) (hfac_ne (a - k)))
        (hfac_ne (b - (n - k)))
    rw [hca, hcb, hsqrt]; field_simp [hba, hfac]; rw [hbj_sq]; ring
  · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, Complex.ofReal_zero, mul_zero]

private lemma spinHalfInt_of_natPart {ℓ m : SpinHalfInt} (hm : SpinHalfInt.Admissible ℓ m) :
    (((2 * (((ℓ + m).natPart : ℤ) : ℤ) - (ℓ.twice.toNat : ℤ) : ℤ) : ℝ) / 2 : ℝ) = (m : ℝ) := by
  have h2i : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_add
  have hN : (ℓ.twice.toNat : ℤ) = ℓ.twice := Int.toNat_of_nonneg hm.nonneg
  have hz : 2 * ((ℓ + m).natPart : ℤ) - (ℓ.twice.toNat : ℤ) = m.twice := by omega
  have hr : (((2 * ((ℓ + m).natPart : ℤ) - (ℓ.twice.toNat : ℤ) : ℤ) : ℝ)) = (m.twice : ℝ) := by
    exact_mod_cast hz
  rw [hr, SpinHalfInt.toReal_def]

/-- Agreement of the polynomial representation matrix entry with `wignerDConj` on Euler angles. -/
theorem repMatrix_euler {ℓ m m' : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hm' : SpinHalfInt.Admissible ℓ m') (φ θ χ : ℝ) :
    repMatrix ℓ.twice.toNat
        ((rotZ φ * rotY θ * rotZ χ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        ⟨(ℓ + m).natPart, admissible_natPart_add_lt hm⟩
        ⟨(ℓ + m').natPart, admissible_natPart_add_lt hm'⟩ =
      wignerDConj ℓ m m' φ θ χ := by
  set N := ℓ.twice.toNat
  set i : Fin (N + 1) := ⟨(ℓ + m).natPart, admissible_natPart_add_lt hm⟩
  set j : Fin (N + 1) := ⟨(ℓ + m').natPart, admissible_natPart_add_lt hm'⟩
  have hcoe : ((rotZ φ * rotY θ * rotZ χ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (rotZ φ : Matrix (Fin 2) (Fin 2) ℂ) *
        ((rotY θ : Matrix (Fin 2) (Fin 2) ℂ) * (rotZ χ : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp [mul_assoc]
  rw [hcoe, repMatrix_mul, repMatrix_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [repMatrix_rotZ, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [repMatrix_rotZ, ite_eq_left rfl, repMatrix_rotY hm hm' θ, wignerDConj_def,
        show (i : ℤ) = (ℓ + m).natPart from rfl, show (j : ℤ) = (ℓ + m').natPart from rfl,
        spinHalfInt_of_natPart hm, spinHalfInt_of_natPart hm']
      have h1 : Complex.I * (m : ℝ) * φ = ((m : ℝ) : ℂ) * φ * Complex.I := by ring
      have h2 : Complex.I * (m' : ℝ) * χ = ((m' : ℝ) : ℂ) * χ * Complex.I := by ring
      rw [h1, h2]; ring
    · intro k _ hkj; rw [repMatrix_rotZ, ite_eq_right hkj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · intro k _ hki; rw [repMatrix_rotZ, ite_eq_right hki.symm, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

-- ## Wigner D-matrix contraction and SWSH addition theorem

/-- Unitary contraction identity for Wigner $D$-matrices under relative `SU(2)` rotations. -/
theorem wignerDConj_relRot {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    {θ φ θ' φ' α β γ : ℝ} (hrot : rotZ γ * rotY β * rotZ α = relRot θ φ θ' φ') :
    ∑ m ∈ azimRange ℓ,
        wignerDConj ℓ m (-s) φ θ 0 * star (wignerDConj ℓ m (-s') φ' θ' 0) =
      wignerDConj ℓ (-s') (-s) γ β α := by
  set N := ℓ.twice.toNat
  set U₁ : TauCeti.SU2 := rotZ φ * rotY θ
  set U₂ : TauCeti.SU2 := rotZ φ' * rotY θ'
  have hrel : relRot θ φ θ' φ' = U₂⁻¹ * U₁ := relRot_eq_inv_mul θ φ θ' φ'
  have hinv_coe : ((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have hunit : (U₂ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup U₂.2
    have hmul_star : (U₂ : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hunit
    have hinv_mul : ((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (U₂ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    calc ((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        = ((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * 1 := (Matrix.mul_one _).symm
      _ = ((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((U₂ : Matrix (Fin 2) (Fin 2) ℂ) *
              ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by rw [hmul_star]
      _ = (((U₂⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hinv_mul, Matrix.one_mul]
  have hmat : ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((U₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U₁ : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hrot, hrel, Submonoid.coe_mul, hinv_coe]
  have hrep : repMatrix N
        ((rotZ γ * rotY β * rotZ α : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (repMatrix N (U₂ : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        repMatrix N (U₁ : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hmat, repMatrix_mul, repMatrix_conjTranspose]
  set i : Fin (N + 1) := ⟨(ℓ + -s').natPart, admissible_natPart_add_lt hs'.neg⟩
  set j : Fin (N + 1) := ⟨(ℓ + -s).natPart, admissible_natPart_add_lt hs.neg⟩
  have hent := congrFun (congrFun hrep i) j
  rw [repMatrix_euler hs'.neg hs.neg γ β α, Matrix.mul_apply] at hent
  have hU1_eq : U₁ = rotZ φ * rotY θ * rotZ 0 := by rw [rotZ_zero, mul_one]
  have hU2_eq : U₂ = rotZ φ' * rotY θ' * rotZ 0 := by rw [rotZ_zero, mul_one]
  have hbij : ∑ m ∈ azimRange ℓ,
        wignerDConj ℓ m (-s) φ θ 0 * star (wignerDConj ℓ m (-s') φ' θ' 0) =
      ∑ k : Fin (N + 1),
        (repMatrix N (U₂ : Matrix (Fin 2) (Fin 2) ℂ))ᴴ i k *
          repMatrix N (U₁ : Matrix (Fin 2) (Fin 2) ℂ) k j := by
    refine Finset.sum_bij
      (fun m hm ↦ ⟨(ℓ + m).natPart,
        admissible_natPart_add_lt ((mem_azimRange_iff hs.nonneg).mp hm)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (mem_azimRange_iff hs.nonneg).mp hm₁
      have h2 := (mem_azimRange_iff hs.nonneg).mp hm₂
      have hv : (ℓ + m₁).natPart = (ℓ + m₂).natPart := congrArg Fin.val heq
      have h21 : 2 * ((ℓ + m₁).natPart : ℤ) = ℓ.twice + m₁.twice := by
        rw [SpinHalfInt.natPart_cast_int h1.add_nonneg]
        exact SpinHalfInt.two_mul_intPart h1.isInt_add
      have h22 : 2 * ((ℓ + m₂).natPart : ℤ) = ℓ.twice + m₂.twice := by
        rw [SpinHalfInt.natPart_cast_int h2.add_nonneg]
        exact SpinHalfInt.two_mul_intPart h2.isInt_add
      ext; omega
    · intro k _
      set m : SpinHalfInt := ⟨-ℓ.twice + 2 * (k : ℤ)⟩
      have hm_adm : SpinHalfInt.Admissible ℓ m := by
        rw [SpinHalfInt.admissible_iff]
        have hℓ0 : 0 ≤ ℓ.twice := hs.nonneg
        have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
        refine ⟨hℓ0, ⟨ℓ.twice.toNat - k, ?_⟩, ?_, ?_⟩
        · simp only [SpinHalfInt.sub_twice, m]; omega
        · simp only [SpinHalfInt.le_iff_twice, SpinHalfInt.neg_twice, m]; omega
        · simp only [SpinHalfInt.le_iff_twice, m]; omega
      refine ⟨m, (mem_azimRange_iff hs.nonneg).mpr hm_adm, ?_⟩
      ext
      have h2m : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
        rw [SpinHalfInt.natPart_cast_int hm_adm.add_nonneg]
        exact SpinHalfInt.two_mul_intPart hm_adm.isInt_add
      dsimp only [m] at h2m ⊢; omega
    · intro m hm
      have hadm := (mem_azimRange_iff hs.nonneg).mp hm
      rw [Matrix.conjTranspose_apply, hU1_eq, hU2_eq,
        repMatrix_euler hadm hs.neg φ θ 0, repMatrix_euler hadm hs'.neg φ' θ' 0, mul_comm]
  exact hbij.trans hent.symm

/-- Spin-weighted spherical harmonic addition theorem (with `(-1)^{s'}` phase factor on the
left-hand side) for any Euler angle triple satisfying
`rotZ γ * rotY β * rotZ α = relRot θ φ θ' φ'`. -/
theorem swsh_addition_theorem_of_su2 {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    {θ φ θ' φ' α β γ : ℝ} (hrot : rotZ γ * rotY β * rotZ α = relRot θ φ θ' φ') :
    negOnePow s' * ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * (s : ℝ) * α) * swsh s ℓ (-s') β γ := by
  set Cℓ : ℂ := (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)
  have hsum : ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      (negOnePow s * star (negOnePow s') * Cℓ * Cℓ) *
        ∑ m ∈ azimRange ℓ,
          wignerDConj ℓ m (-s) φ θ 0 * star (wignerDConj ℓ m (-s') φ' θ' 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [swsh_def, swsh_def, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  rw [hsum, wignerDConj_relRot hs hs' hrot, wignerDConj_def, swsh_eq_mul_wignerSmallD]
  have hneg : negOnePow s' * star (negOnePow s') = 1 := by
    rw [star_negOnePow, negOnePow_mul_neg_self]
  have hexp : Complex.exp (Complex.I * ((-s : SpinHalfInt) : ℝ) * α) =
      Complex.exp (-Complex.I * (s : ℝ) * α) := by congr 1; simp
  rw [hexp]
  calc negOnePow s' * (negOnePow s * star (negOnePow s') * Cℓ * Cℓ *
        (Complex.exp (Complex.I * ((-s' : SpinHalfInt) : ℝ) * γ) *
          (wignerSmallD ℓ (-s') (-s) β : ℂ) * Complex.exp (-Complex.I * (s : ℝ) * α)))
      = (negOnePow s' * star (negOnePow s')) * Cℓ * Complex.exp (-Complex.I * (s : ℝ) * α) *
          (negOnePow s * Cℓ * Complex.exp (Complex.I * ((-s' : SpinHalfInt) : ℝ) * γ) *
            (wignerSmallD ℓ (-s') (-s) β : ℂ)) := by ring
    _ = _ := by rw [hneg, one_mul]

/-- Spin-weighted spherical harmonic addition theorem (with `(-1)^{s'}` phase factor on the
left-hand side) expressed directly in terms of `eulerAngles θ φ θ' φ'`. -/
theorem swsh_addition_theorem {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s' * ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * (s : ℝ) * α) * swsh s ℓ (-s') β γ :=
  swsh_addition_theorem_of_su2 hs hs' (eulerAngles_eq θ φ θ' φ')

/-- Variant of the SWSH addition theorem with `(-1)^s` on the left-hand side when `s - s'` is
an even integer (`Even (s - s').intPart`). -/
theorem swsh_addition_theorem_of_even_sub {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s')
    (heven : Even (s - s').intPart) (θ φ θ' φ' : ℝ) :
    let (α, β, γ) := eulerAngles θ φ θ' φ'
    negOnePow s * ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ' φ') =
      (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * (s : ℝ) * α) * swsh s ℓ (-s') β γ := by
  have hsub : s = s' + (s - s') := by abel
  have hpow : negOnePow s = negOnePow s' := by
    conv_lhs => rw [hsub]
    rw [negOnePow_add_of_isInt (SpinHalfInt.isInt_sub_of_admissible hs hs'),
      heven.neg_one_zpow, mul_one]
  rw [hpow]
  exact swsh_addition_theorem hs hs' θ φ θ' φ'

/-- Coincidence limit of the addition theorem: at `(θ', φ') = (θ, φ)`,
`∑ m ∈ azimRange ℓ, {}_s Y_ℓ^m(θ, φ) * conj({}_{s'} Y_ℓ^m(θ, φ)) = ((2ℓ + 1)/(4π)) δ_{s, s'}`. -/
theorem swsh_coincidence_sum {s s' ℓ : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hs' : SpinHalfInt.Admissible ℓ s') (θ φ : ℝ) :
    ∑ m ∈ azimRange ℓ, swsh s ℓ m θ φ * star (swsh s' ℓ m θ φ) =
      if s = s' then (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) else 0 := by
  have hadd := swsh_addition_theorem hs hs' θ φ θ φ
  rw [eulerAngles_self] at hadd
  dsimp only at hadd
  rw [swsh_zero_zero hs hs'.neg, neg_neg] at hadd
  have hmul := congrArg (fun z : ℂ ↦ negOnePow (-s') * z) hadd
  rw [← mul_assoc, negOnePow_neg_mul_self, one_mul] at hmul
  rw [hmul]
  have hnonneg : 0 ≤ (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) := by
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by
      rw [SpinHalfInt.toReal_def]
      exact div_nonneg (Int.cast_nonneg hs.nonneg) (by norm_num)
    positivity
  by_cases hss' : s = s'
  · subst hss'
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsq : (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) =
        (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
    calc negOnePow (-s) * ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)))
        = (negOnePow (-s) * negOnePow s) *
            ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
              (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)) := by ring
      _ = _ := by rw [negOnePow_neg_mul_self, one_mul, hsq]
  · rw [ite_eq_right hss', ite_eq_right hss', mul_zero, mul_zero]

end

end Papers.arxiv_2410_23201
