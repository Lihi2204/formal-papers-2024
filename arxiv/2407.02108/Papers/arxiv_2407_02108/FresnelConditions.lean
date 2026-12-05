module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases

/-!
# Fresnel Conditions at a Refractive Interface (Section 4)

Formalization of Section 4 ("A Stratified Medium with a Discontinuous Refractive Index") of
Olivier Pironneau, *"Numerical Simulation of Polarized Light and Temperature with a Refractive
Interface"*: Snell/critical cosines, 4x4 and 2x2 Fresnel matrices, jump conditions, Remarks 1–2
(decoupling onto `[I, Q]^T`, `n = 1` matching, eigenvalues in `[0, 1]`, energy balance, and
diagonalization in `[I_l, I_r]^T`). Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02108

open Matrix Polynomial

/-! ### Snell Cosine, Critical Cosine, and Domain Guards -/

/-- Snell refraction cosine $\eta(n, \mu) = \sqrt{1 - n^2(1 - \mu^2)}$. -/
noncomputable def snellCos (n μ : ℝ) : ℝ := Real.sqrt (1 - n ^ 2 * (1 - μ ^ 2))
theorem snellCos_def :
    snellCos = fun n μ ↦ Real.sqrt (1 - n ^ 2 * (1 - μ ^ 2)) := by unfold snellCos; rfl
@[simp, grind =]
theorem snellCos_apply (n μ : ℝ) :
    snellCos n μ = Real.sqrt (1 - n ^ 2 * (1 - μ ^ 2)) := by unfold snellCos; rfl

/-- Critical cosine $\mu_c(n) = \sqrt{1 - 1 / n^2}$ for total internal reflection. -/
noncomputable def criticalCos (n : ℝ) : ℝ := Real.sqrt (1 - 1 / n ^ 2)
theorem criticalCos_def :
    criticalCos = fun n ↦ Real.sqrt (1 - 1 / n ^ 2) := by unfold criticalCos; rfl
@[simp, grind =]
theorem criticalCos_apply (n : ℝ) :
    criticalCos n = Real.sqrt (1 - 1 / n ^ 2) := by unfold criticalCos; rfl

/-- Heaviside step function $H(x) = 1$ for $x \ge 0$ and $0$ for $x < 0$. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
theorem heaviside_def :
    heaviside = fun x : ℝ ↦ if 0 ≤ x then 1 else 0 := by unfold heaviside; rfl
@[simp, grind =]
theorem heaviside_apply (x : ℝ) :
    heaviside x = if 0 ≤ x then 1 else 0 := by unfold heaviside; rfl

/-- `heaviside` evaluates to `1` on nonnegative reals. -/
theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by simp [hx]

/-- `heaviside` evaluates to `0` on negative reals. -/
theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by simp [not_le.mpr hx]

/-- `snellCos` is always nonnegative. -/
theorem snellCos_nonneg (n μ : ℝ) : 0 ≤ snellCos n μ := by simp [Real.sqrt_nonneg]

/-- For matched index `n = 1` and `0 ≤ μ`, `snellCos 1 μ = μ`. -/
theorem snellCos_one {μ : ℝ} (hμ : 0 ≤ μ) : snellCos 1 μ = μ := by simp [Real.sqrt_sq hμ]

/-- For `1 ≤ n`, `(criticalCos n)^2 = 1 - 1 / n^2`. -/
theorem criticalCos_sq {n : ℝ} (hn : 1 ≤ n) : (criticalCos n) ^ 2 = 1 - 1 / n ^ 2 := by
  have hn2 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  rw [criticalCos_apply, Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn2))]

/-- Under `0 < n`, `0 < μ < 1`, and `n ≤ 1 ∨ criticalCos n < μ`, `snellCos n μ ∈ (0, 1)`. -/
theorem snellCos_mem_Ioo {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcrit : n ≤ 1 ∨ criticalCos n < μ) : snellCos n μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : 0 < 1 - n ^ 2 * (1 - μ ^ 2) := by
    rcases le_or_gt n 1 with hn1 | hn1
    · have := mul_le_mul_of_nonneg_right (by nlinarith : n ^ 2 ≤ 1) (by nlinarith : 0 ≤ 1 - μ ^ 2)
      nlinarith [sq_pos_of_pos hn, sq_pos_of_pos hμ0]
    · have hc := hcrit.resolve_left (not_le.mpr hn1)
      have hc0 : 0 ≤ criticalCos n := Real.sqrt_nonneg _
      have hsq : (criticalCos n) ^ 2 < μ ^ 2 := by nlinarith
      rw [criticalCos_sq hn1.le] at hsq
      have := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hn)
      have : n ^ 2 * (1 - 1 / n ^ 2) = n ^ 2 - 1 := by field_simp
      linarith
  have hlt1 : 1 - n ^ 2 * (1 - μ ^ 2) < 1 := by
    linarith [mul_pos (sq_pos_of_pos hn) (by nlinarith : 0 < 1 - μ ^ 2)]
  rw [Set.mem_Ioo, snellCos_apply]
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt' one_pos).mpr (by simpa using hlt1)⟩

/-- Guard ensuring the denominator `μ + n * snellCos n μ` is strictly positive. -/
theorem fresnelDenomA_pos {n μ : ℝ} (hn : 0 < n) (hμ : 0 < μ) : 0 < μ + n * snellCos n μ := by
  linarith [mul_nonneg hn.le (snellCos_nonneg n μ)]

/-- Guard ensuring the denominator `n * μ + snellCos n μ` is strictly positive. -/
theorem fresnelDenomB_pos {n μ : ℝ} (hn : 0 < n) (hμ : 0 < μ) : 0 < n * μ + snellCos n μ := by
  linarith [mul_pos hn hμ, snellCos_nonneg n μ]

/-- Guard ensuring `1 - (1 + 1 / n^2) * μ^2 > 0` for `1 < n` and `0 ≤ μ ≤ criticalCos n`. -/
theorem fresnelGammaDenom_pos {n μ : ℝ} (hn : 1 < n) (hμ0 : 0 ≤ μ)
    (hμc : μ ≤ criticalCos n) : 0 < 1 - (1 + 1 / n ^ 2) * μ ^ 2 := by
  have hsq : μ ^ 2 ≤ (criticalCos n) ^ 2 := by nlinarith
  rw [criticalCos_sq hn.le] at hsq
  have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 + 1 / n ^ 2)
  have : (1 + 1 / n ^ 2) * (1 - 1 / n ^ 2) = 1 - 1 / n ^ 4 := by
    field_simp [show n ≠ 0 by linarith]; ring
  linarith [show (0 : ℝ) < 1 / n ^ 4 by positivity]

/-! ### Fresnel Coefficients and 4x4 Matrices -/

/-- Half-reflectance coefficient $a = \frac{1}{2}(\frac{\mu - n\eta}{\mu + n\eta})^2$. -/
noncomputable def fresnelReflA (n μ : ℝ) : ℝ :=
  1 / 2 * ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) ^ 2
theorem fresnelReflA_def : fresnelReflA = fun n μ ↦
    1 / 2 * ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) ^ 2 := by unfold fresnelReflA; rfl
@[simp, grind =]
theorem fresnelReflA_apply (n μ : ℝ) : fresnelReflA n μ =
    1 / 2 * ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) ^ 2 := by unfold fresnelReflA; rfl

/-- Half-reflectance coefficient $b = \frac{1}{2}(\frac{n\mu - \eta}{n\mu + \eta})^2$. -/
noncomputable def fresnelReflB (n μ : ℝ) : ℝ :=
  1 / 2 * ((n * μ - snellCos n μ) / (n * μ + snellCos n μ)) ^ 2
theorem fresnelReflB_def : fresnelReflB = fun n μ ↦
    1 / 2 * ((n * μ - snellCos n μ) / (n * μ + snellCos n μ)) ^ 2 := by unfold fresnelReflB; rfl
@[simp, grind =]
theorem fresnelReflB_apply (n μ : ℝ) : fresnelReflB n μ =
    1 / 2 * ((n * μ - snellCos n μ) / (n * μ + snellCos n μ)) ^ 2 := by unfold fresnelReflB; rfl

/-- Half-transmittance coefficient $a_D = \frac{2 n \mu \eta}{(\mu + n\eta)^2}$. -/
noncomputable def fresnelTransA (n μ : ℝ) : ℝ :=
  2 * n * μ * snellCos n μ / (μ + n * snellCos n μ) ^ 2
theorem fresnelTransA_def : fresnelTransA = fun n μ ↦
    2 * n * μ * snellCos n μ / (μ + n * snellCos n μ) ^ 2 := by unfold fresnelTransA; rfl
@[simp, grind =]
theorem fresnelTransA_apply (n μ : ℝ) : fresnelTransA n μ =
    2 * n * μ * snellCos n μ / (μ + n * snellCos n μ) ^ 2 := by unfold fresnelTransA; rfl

/-- Half-transmittance coefficient $b_D = \frac{2 n \mu \eta}{(n\mu + \eta)^2}$. -/
noncomputable def fresnelTransB (n μ : ℝ) : ℝ :=
  2 * n * μ * snellCos n μ / (n * μ + snellCos n μ) ^ 2
theorem fresnelTransB_def : fresnelTransB = fun n μ ↦
    2 * n * μ * snellCos n μ / (n * μ + snellCos n μ) ^ 2 := by unfold fresnelTransB; rfl
@[simp, grind =]
theorem fresnelTransB_apply (n μ : ℝ) : fresnelTransB n μ =
    2 * n * μ * snellCos n μ / (n * μ + snellCos n μ) ^ 2 := by unfold fresnelTransB; rfl

/-- The $4 \times 4$ Fresnel reflection matrix $\mathbf{G}(n, \mu)$. -/
noncomputable def fresnelG (n μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelReflA n μ + fresnelReflB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelReflA n μ - fresnelReflB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) *
        ((n * μ - snellCos n μ) / (n * μ + snellCos n μ))
    else 0
theorem fresnelG_def : fresnelG = fun n μ ↦ Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelReflA n μ + fresnelReflB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelReflA n μ - fresnelReflB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) *
        ((n * μ - snellCos n μ) / (n * μ + snellCos n μ))
    else 0 := by unfold fresnelG; rfl
@[simp, grind =]
theorem fresnelG_apply (n μ : ℝ) (i j : Fin 4) : fresnelG n μ i j =
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelReflA n μ + fresnelReflB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelReflA n μ - fresnelReflB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      ((μ - n * snellCos n μ) / (μ + n * snellCos n μ)) *
        ((n * μ - snellCos n μ) / (n * μ + snellCos n μ))
    else 0 := by unfold fresnelG; rfl

/-- The $4 \times 4$ Fresnel transmission matrix $\mathbf{D}(n, \mu)$. -/
noncomputable def fresnelD (n μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelTransA n μ + fresnelTransB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelTransA n μ - fresnelTransB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      4 * n * μ * snellCos n μ / ((n * snellCos n μ + μ) * (n * μ + snellCos n μ))
    else 0
theorem fresnelD_def : fresnelD = fun n μ ↦ Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelTransA n μ + fresnelTransB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelTransA n μ - fresnelTransB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      4 * n * μ * snellCos n μ / ((n * snellCos n μ + μ) * (n * μ + snellCos n μ))
    else 0 := by unfold fresnelD; rfl
@[simp, grind =]
theorem fresnelD_apply (n μ : ℝ) (i j : Fin 4) : fresnelD n μ i j =
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then fresnelTransA n μ + fresnelTransB n μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then fresnelTransA n μ - fresnelTransB n μ
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      4 * n * μ * snellCos n μ / ((n * snellCos n μ + μ) * (n * μ + snellCos n μ))
    else 0 := by unfold fresnelD; rfl

/-- The $4 \times 4$ total-internal-reflection matrix $\mathbf{\Gamma}(n, \mu)$. -/
noncomputable def fresnelGamma (n μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let den := 1 - (1 + 1 / n ^ 2) * μ ^ 2
  let g43 := 2 * μ * (1 - μ ^ 2) * Real.sqrt ((criticalCos n) ^ 2 - μ ^ 2) / den
  Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 - 2 * (1 - μ ^ 2) ^ 2 / den
    else if i = 3 ∧ j = 2 then g43 else if i = 2 ∧ j = 3 then -g43 else 0
theorem fresnelGamma_def : fresnelGamma = fun n μ ↦
    let den := 1 - (1 + 1 / n ^ 2) * μ ^ 2
    let g43 := 2 * μ * (1 - μ ^ 2) * Real.sqrt ((criticalCos n) ^ 2 - μ ^ 2) / den
    Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 - 2 * (1 - μ ^ 2) ^ 2 / den
      else if i = 3 ∧ j = 2 then g43
      else if i = 2 ∧ j = 3 then -g43 else 0 := by unfold fresnelGamma; rfl
@[simp, grind =]
theorem fresnelGamma_apply (n μ : ℝ) (i j : Fin 4) : fresnelGamma n μ i j =
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then
      1 - 2 * (1 - μ ^ 2) ^ 2 / (1 - (1 + 1 / n ^ 2) * μ ^ 2)
    else if i = 3 ∧ j = 2 then
      2 * μ * (1 - μ ^ 2) * Real.sqrt ((criticalCos n) ^ 2 - μ ^ 2) /
        (1 - (1 + 1 / n ^ 2) * μ ^ 2)
    else if i = 2 ∧ j = 3 then
      -(2 * μ * (1 - μ ^ 2) * Real.sqrt ((criticalCos n) ^ 2 - μ ^ 2) /
        (1 - (1 + 1 / n ^ 2) * μ ^ 2))
    else 0 := by unfold fresnelGamma; rfl

/-- The $4 \times 4$ Fresnel reflection matrix $\mathbf{X}(n, \mu)$. -/
noncomputable def fresnelX (n μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if n ≤ 1 then fresnelG n μ
  else heaviside (μ - criticalCos n) • fresnelG n μ +
    (1 - heaviside (μ - criticalCos n)) • fresnelGamma n μ
theorem fresnelX_def : fresnelX = fun n μ ↦
    if n ≤ 1 then fresnelG n μ
    else heaviside (μ - criticalCos n) • fresnelG n μ +
      (1 - heaviside (μ - criticalCos n)) • fresnelGamma n μ := by unfold fresnelX; rfl
@[simp, grind =]
theorem fresnelX_apply (n μ : ℝ) (i j : Fin 4) : fresnelX n μ i j =
    if n ≤ 1 then fresnelG n μ i j
    else heaviside (μ - criticalCos n) * fresnelG n μ i j +
      (1 - heaviside (μ - criticalCos n)) * fresnelGamma n μ i j := by
  unfold fresnelX; split_ifs <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The $4 \times 4$ Fresnel transmission matrix $\mathbf{Y}(n, \mu)$. -/
noncomputable def fresnelY (n μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if n ≤ 1 then fresnelD n μ else heaviside (μ - criticalCos n) • fresnelD n μ
theorem fresnelY_def : fresnelY = fun n μ ↦
    if n ≤ 1 then fresnelD n μ
    else heaviside (μ - criticalCos n) • fresnelD n μ := by unfold fresnelY; rfl
@[simp, grind =]
theorem fresnelY_apply (n μ : ℝ) (i j : Fin 4) : fresnelY n μ i j =
    if n ≤ 1 then fresnelD n μ i j
    else heaviside (μ - criticalCos n) * fresnelD n μ i j := by
  unfold fresnelY; split_ifs <;> simp only [Matrix.smul_apply, smul_eq_mul]

/-- `fresnelX` simplifies to `fresnelG` when `n ≤ 1`. -/
theorem fresnelX_of_le_one {n μ : ℝ} (hn : n ≤ 1) : fresnelX n μ = fresnelG n μ := by
  ext i j; rw [fresnelX_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-- `fresnelX` simplifies to `fresnelG` when `1 < n` and `criticalCos n ≤ μ`. -/
theorem fresnelX_of_one_lt_of_ge {n μ : ℝ} (hn : 1 < n) (hμ : criticalCos n ≤ μ) :
    fresnelX n μ = fresnelG n μ := by
  ext i j; rw [fresnelX_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn)),
    heaviside_of_nonneg (sub_nonneg.mpr hμ)]; ring

/-- `fresnelX` simplifies to `fresnelGamma` when `1 < n` and `μ < criticalCos n`. -/
theorem fresnelX_of_one_lt_of_lt {n μ : ℝ} (hn : 1 < n) (hμ : μ < criticalCos n) :
    fresnelX n μ = fresnelGamma n μ := by
  ext i j; rw [fresnelX_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn)),
    heaviside_of_neg (sub_neg.mpr hμ)]; ring

/-- `fresnelY` simplifies to `fresnelD` when `n ≤ 1`. -/
theorem fresnelY_of_le_one {n μ : ℝ} (hn : n ≤ 1) : fresnelY n μ = fresnelD n μ := by
  ext i j; rw [fresnelY_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-- `fresnelY` simplifies to `fresnelD` when `1 < n` and `criticalCos n ≤ μ`. -/
theorem fresnelY_of_one_lt_of_ge {n μ : ℝ} (hn : 1 < n) (hμ : criticalCos n ≤ μ) :
    fresnelY n μ = fresnelD n μ := by
  ext i j; rw [fresnelY_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn)),
    heaviside_of_nonneg (sub_nonneg.mpr hμ), one_mul]

/-- `fresnelY` vanishes when `1 < n` and `μ < criticalCos n`. -/
theorem fresnelY_of_one_lt_of_lt {n μ : ℝ} (hn : 1 < n) (hμ : μ < criticalCos n) :
    fresnelY n μ = 0 := by
  ext i j; rw [fresnelY_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn)),
    heaviside_of_neg (sub_neg.mpr hμ), zero_mul, Matrix.zero_apply]

/-! ### 2x2 Blocks, Diagonalized Matrices, Basis Change, and Jump Predicates -/

/-- Upper-left $2 \times 2$ block of `fresnelX` acting on $[I, Q]^T$. -/
noncomputable def fresnelX2 (n μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ fresnelX n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j)
theorem fresnelX2_def : fresnelX2 = fun n μ ↦
    Matrix.of fun i j : Fin 2 ↦ fresnelX n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  unfold fresnelX2; rfl
@[simp, grind =]
theorem fresnelX2_apply (n μ : ℝ) (i j : Fin 2) :
    fresnelX2 n μ i j = fresnelX n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  unfold fresnelX2; rfl

/-- Upper-left $2 \times 2$ block of `fresnelY` acting on $[I, Q]^T$. -/
noncomputable def fresnelY2 (n μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ fresnelY n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j)
theorem fresnelY2_def : fresnelY2 = fun n μ ↦
    Matrix.of fun i j : Fin 2 ↦ fresnelY n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  unfold fresnelY2; rfl
@[simp, grind =]
theorem fresnelY2_apply (n μ : ℝ) (i j : Fin 2) :
    fresnelY2 n μ i j = fresnelY n μ (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  unfold fresnelY2; rfl

/-- Diagonalized $2 \times 2$ Fresnel reflection matrix $\mathbf{X}'$ for $[I_l, I_r]^T$. -/
noncomputable def fresnelXDiag (n μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then fresnelX2 n μ 0 0 + fresnelX2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelX2 n μ 0 0 - fresnelX2 n μ 0 1 else 0
theorem fresnelXDiag_def : fresnelXDiag = fun n μ ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then fresnelX2 n μ 0 0 + fresnelX2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelX2 n μ 0 0 - fresnelX2 n μ 0 1
    else 0 := by unfold fresnelXDiag; rfl
@[simp, grind =]
theorem fresnelXDiag_apply (n μ : ℝ) (i j : Fin 2) : fresnelXDiag n μ i j =
    if i = 0 ∧ j = 0 then fresnelX2 n μ 0 0 + fresnelX2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelX2 n μ 0 0 - fresnelX2 n μ 0 1
    else 0 := by unfold fresnelXDiag; rfl

/-- Diagonalized $2 \times 2$ Fresnel transmission matrix $\mathbf{Y}'$ for $[I_l, I_r]^T$. -/
noncomputable def fresnelYDiag (n μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then fresnelY2 n μ 0 0 + fresnelY2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelY2 n μ 0 0 - fresnelY2 n μ 0 1 else 0
theorem fresnelYDiag_def : fresnelYDiag = fun n μ ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then fresnelY2 n μ 0 0 + fresnelY2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelY2 n μ 0 0 - fresnelY2 n μ 0 1
    else 0 := by unfold fresnelYDiag; rfl
@[simp, grind =]
theorem fresnelYDiag_apply (n μ : ℝ) (i j : Fin 2) : fresnelYDiag n μ i j =
    if i = 0 ∧ j = 0 then fresnelY2 n μ 0 0 + fresnelY2 n μ 0 1
    else if i = 1 ∧ j = 1 then fresnelY2 n μ 0 0 - fresnelY2 n μ 0 1
    else 0 := by unfold fresnelYDiag; rfl

/-- Transformation matrix from $[I_l, I_r]^T$ to $[I, Q]^T = [I_l + I_r, I_l - I_r]^T$. -/
def ilIrToIQMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
theorem ilIrToIQMatrix_def :
    ilIrToIQMatrix = !![(1 : ℝ), 1; 1, -1] := by unfold ilIrToIQMatrix; rfl
@[simp, grind =]
theorem ilIrToIQMatrix_apply (i j : Fin 2) :
    ilIrToIQMatrix i j = if i = 1 ∧ j = 1 then -1 else 1 := by
  unfold ilIrToIQMatrix; fin_cases i <;> fin_cases j <;> simp

/-- Transformation matrix from $[I, Q]^T$ to $[I_l, I_r]^T = [(I+Q)/2, (I-Q)/2]^T$. -/
noncomputable def iqToIlIrMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2; 1 / 2, -(1 / 2)]
theorem iqToIlIrMatrix_def :
    iqToIlIrMatrix = !![(1 / 2 : ℝ), 1 / 2; 1 / 2, -(1 / 2)] := by unfold iqToIlIrMatrix; rfl
@[simp, grind =]
theorem iqToIlIrMatrix_apply (i j : Fin 2) :
    iqToIlIrMatrix i j = if i = 1 ∧ j = 1 then -(1 / 2) else 1 / 2 := by
  unfold iqToIlIrMatrix; fin_cases i <;> fin_cases j <;> simp

/-- Full 4-component Fresnel interface jump conditions across $z = Y$. -/
def IsFresnelJump4 (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
    Iminus (-μ) = fresnelX (nMinus / nPlus) μ *ᵥ Iminus μ +
        fresnelY (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
      Iplus μ = fresnelX (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
        fresnelY (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ)
theorem isFresnelJump4_def :
    IsFresnelJump4 = fun nMinus nPlus Iminus Iplus ↦ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelX (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelY (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelX (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelY (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJump4; rfl
@[simp, grind =]
theorem isFresnelJump4_apply (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 4 → ℝ) :
    IsFresnelJump4 nMinus nPlus Iminus Iplus ↔ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelX (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelY (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelX (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelY (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJump4; exact Iff.rfl

/-- Reduced 2-component Fresnel interface jump conditions in Stokes $[I, Q]^T$ coordinates. -/
def IsFresnelJump2 (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
    Iminus (-μ) = fresnelX2 (nMinus / nPlus) μ *ᵥ Iminus μ +
        fresnelY2 (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
      Iplus μ = fresnelX2 (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
        fresnelY2 (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ)
theorem isFresnelJump2_def :
    IsFresnelJump2 = fun nMinus nPlus Iminus Iplus ↦ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelX2 (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelY2 (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelX2 (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelY2 (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJump2; rfl
@[simp, grind =]
theorem isFresnelJump2_apply (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 2 → ℝ) :
    IsFresnelJump2 nMinus nPlus Iminus Iplus ↔ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelX2 (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelY2 (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelX2 (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelY2 (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJump2; exact Iff.rfl

/-- Diagonalized 2-component Fresnel interface jump conditions in $[I_l, I_r]^T$ coordinates. -/
def IsFresnelJumpIlIr (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
    Iminus (-μ) = fresnelXDiag (nMinus / nPlus) μ *ᵥ Iminus μ +
        fresnelYDiag (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
      Iplus μ = fresnelXDiag (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
        fresnelYDiag (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ)
theorem isFresnelJumpIlIr_def :
    IsFresnelJumpIlIr = fun nMinus nPlus Iminus Iplus ↦ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelXDiag (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelYDiag (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelXDiag (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelYDiag (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJumpIlIr; rfl
@[simp, grind =]
theorem isFresnelJumpIlIr_apply (nMinus nPlus : ℝ) (Iminus Iplus : ℝ → Fin 2 → ℝ) :
    IsFresnelJumpIlIr nMinus nPlus Iminus Iplus ↔ ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      Iminus (-μ) = fresnelXDiag (nMinus / nPlus) μ *ᵥ Iminus μ +
          fresnelYDiag (nMinus / nPlus) μ *ᵥ Iplus (-snellCos (nMinus / nPlus) μ) ∧
        Iplus μ = fresnelXDiag (nPlus / nMinus) μ *ᵥ Iplus (-μ) +
          fresnelYDiag (nPlus / nMinus) μ *ᵥ Iminus (snellCos (nPlus / nMinus) μ) := by
  unfold IsFresnelJumpIlIr; exact Iff.rfl

/-! ### Remark 1, Bullet 1: Block-Diagonal Decoupling onto `[I, Q]^T` -/

/-- `fresnelX` preserves the subspace of Stokes vectors with vanishing $U, V$ components. -/
theorem fresnelX_mulVec_IQ (n μ v₀ v₁ : ℝ) : fresnelX n μ *ᵥ ![v₀, v₁, 0, 0] =
    ![(fresnelX2 n μ *ᵥ ![v₀, v₁]) 0, (fresnelX2 n μ *ᵥ ![v₀, v₁]) 1, 0, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- `fresnelY` preserves the subspace of Stokes vectors with vanishing $U, V$ components. -/
theorem fresnelY_mulVec_IQ (n μ v₀ v₁ : ℝ) : fresnelY n μ *ᵥ ![v₀, v₁, 0, 0] =
    ![(fresnelY2 n μ *ᵥ ![v₀, v₁]) 0, (fresnelY2 n μ *ᵥ ![v₀, v₁]) 1, 0, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- On `[I, Q, 0, 0]^T`, 4D Fresnel jumps reduce equivalently to 2D Stokes `[I, Q]^T` jumps. -/
theorem isFresnelJump4_stokes_IQ_iff (nMinus nPlus : ℝ) (Iminus Qminus Iplus Qplus : ℝ → ℝ) :
    IsFresnelJump4 nMinus nPlus (fun μ ↦ ![Iminus μ, Qminus μ, 0, 0])
        (fun μ ↦ ![Iplus μ, Qplus μ, 0, 0]) ↔
      IsFresnelJump2 nMinus nPlus (fun μ ↦ ![Iminus μ, Qminus μ])
        (fun μ ↦ ![Iplus μ, Qplus μ]) := by
  simp only [isFresnelJump4_apply, isFresnelJump2_apply, fresnelX_mulVec_IQ, fresnelY_mulVec_IQ]
  refine forall₂_congr fun μ _ ↦ and_congr ?_ ?_ <;>
    exact ⟨fun h ↦ by ext i; fin_cases i <;> [exact congr_fun h 0; exact congr_fun h 1],
      fun h ↦ by ext i; fin_cases i <;>
        [simpa using congr_fun h 0; simpa using congr_fun h 1; simp; simp]⟩

/-! ### Remark 1, Bullet 2: Index Matching `n = 1` -/

private theorem castAdd_zero : Fin.castAdd 2 (0 : Fin 2) = 0 := rfl
private theorem castAdd_one : Fin.castAdd 2 (1 : Fin 2) = 1 := rfl

/-- When `n = 1` and `0 < μ ≤ 1`, `fresnelX 1 μ = 0`. -/
theorem fresnelX_one {μ : ℝ} (hμ0 : 0 < μ) (_hμ1 : μ ≤ 1) : fresnelX 1 μ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sqrt_sq hμ0.le]

/-- When `n = 1` and `0 < μ ≤ 1`, `fresnelY 1 μ = 1`. -/
theorem fresnelY_one {μ : ℝ} (hμ0 : 0 < μ) (_hμ1 : μ ≤ 1) : fresnelY 1 μ = 1 := by
  have hne : μ ≠ 0 := hμ0.ne'; have hs := snellCos_one hμ0.le
  have h11 : fresnelTransA 1 μ + fresnelTransB 1 μ = 1 := by
    simp only [fresnelTransA_apply, fresnelTransB_apply, hs]; field_simp; ring
  have h12 : fresnelTransA 1 μ - fresnelTransB 1 μ = 0 := by simp
  have h33 : 4 * 1 * μ * snellCos 1 μ /
      ((1 * snellCos 1 μ + μ) * (1 * μ + snellCos 1 μ)) = 1 := by rw [hs]; field_simp; ring
  ext i j; rw [fresnelY_of_le_one le_rfl, fresnelD_apply, h11, h12, h33]
  fin_cases i <;> fin_cases j <;> simp

/-- When `n = 1` and `0 < μ ≤ 1`, `fresnelX2 1 μ = 0`. -/
theorem fresnelX2_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) : fresnelX2 1 μ = 0 := by
  have hx := fresnelX_one hμ0 hμ1
  ext i j; simp only [fresnelX2_apply, hx, Matrix.zero_apply]

/-- When `n = 1` and `0 < μ ≤ 1`, `fresnelY2 1 μ = 1`. -/
theorem fresnelY2_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) : fresnelY2 1 μ = 1 := by
  have hy := fresnelY_one hμ0 hμ1
  ext i j; rw [fresnelY2_apply, hy]
  fin_cases i <;> fin_cases j <;> simp [castAdd_zero, castAdd_one]

/-! ### Remark 1, Bullet 3: Symmetry, Eigenvalues, Energy Balance, and Spectral Bounds -/

private theorem fresnelX2_bisymm (n μ : ℝ) :
    fresnelX2 n μ 1 0 = fresnelX2 n μ 0 1 ∧ fresnelX2 n μ 1 1 = fresnelX2 n μ 0 0 := by
  constructor <;> simp
private theorem fresnelY2_bisymm (n μ : ℝ) :
    fresnelY2 n μ 1 0 = fresnelY2 n μ 0 1 ∧ fresnelY2 n μ 1 1 = fresnelY2 n μ 0 0 := by
  constructor <;> simp
private theorem fresnelXDiag_00 (n μ : ℝ) :
    fresnelXDiag n μ 0 0 = fresnelX2 n μ 0 0 + fresnelX2 n μ 0 1 := by simp
private theorem fresnelXDiag_11 (n μ : ℝ) :
    fresnelXDiag n μ 1 1 = fresnelX2 n μ 0 0 - fresnelX2 n μ 0 1 := by simp
private theorem fresnelYDiag_00 (n μ : ℝ) :
    fresnelYDiag n μ 0 0 = fresnelY2 n μ 0 0 + fresnelY2 n μ 0 1 := by simp
private theorem fresnelYDiag_11 (n μ : ℝ) :
    fresnelYDiag n μ 1 1 = fresnelY2 n μ 0 0 - fresnelY2 n μ 0 1 := by simp
private theorem mulVec_bisymm {M : Matrix (Fin 2) (Fin 2) ℝ} (h10 : M 1 0 = M 0 1)
    (h11 : M 1 1 = M 0 0) (c : ℝ) (hc : c ^ 2 = 1) :
    M *ᵥ ![1, c] = (M 0 0 + c * M 0 1) • ![1, c] := by
  ext i; fin_cases i <;> dsimp <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h10, h11]
  · ring
  · linear_combination -M 0 1 * hc
private theorem charpoly_fin_two_bisymm {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h10 : M 1 0 = M 0 1) (h11 : M 1 1 = M 0 0) : M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0 + M 0 1)) *
        (Polynomial.X - Polynomial.C (M 0 0 - M 0 1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub, map_add, map_sub]
  rw [h10, h11]; ring
private theorem hasEigenvalue_bisymm_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {d0 d1 lam : ℝ}
    (hcp : M.charpoly = (Polynomial.X - Polynomial.C d0) * (Polynomial.X - Polynomial.C d1)) :
    Module.End.HasEigenvalue (Matrix.toLin' M) lam ↔ lam = d0 ∨ lam = d1 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly, hcp]
  simp [Polynomial.IsRoot, sub_eq_zero]
private theorem spectrum_bisymm_subset_Icc {M : Matrix (Fin 2) (Fin 2) ℝ} {d0 d1 : ℝ}
    (hcp : M.charpoly = (Polynomial.X - Polynomial.C d0) * (Polynomial.X - Polynomial.C d1))
    (hb0 : d0 ∈ Set.Icc (0 : ℝ) 1) (hb1 : d1 ∈ Set.Icc (0 : ℝ) 1) :
    spectrum ℝ M ⊆ Set.Icc (0 : ℝ) 1 := by
  intro lam hlam; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hlam
  rcases (by simpa [Polynomial.IsRoot, sub_eq_zero] using hlam :
    lam = d0 ∨ lam = d1) with rfl | rfl <;> assumption
private theorem complex_spectrum_bisymm_Icc {M D : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : M 1 0 = M 0 1) (h11 : M 1 1 = M 0 0)
    (hd0 : D 0 0 = M 0 0 + M 0 1) (hd1 : D 1 1 = M 0 0 - M 0 1)
    (hb0 : D 0 0 ∈ Set.Icc (0 : ℝ) 1) (hb1 : D 1 1 ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, z = (r : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_fin_two_bisymm (M.map (algebraMap ℝ ℂ)) (by simp [h10]) (by simp [h11])] at hz
  simp only [Matrix.map_apply, Complex.coe_algebraMap, Polynomial.IsRoot, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl
  · exact ⟨D 0 0, hb0, by rw [hd0, Complex.ofReal_add]⟩
  · exact ⟨D 1 1, hb1, by rw [hd1, Complex.ofReal_sub]⟩

/-- `fresnelX2 n μ` is symmetric for all `n, μ : ℝ`. -/
theorem fresnelX2_symm (n μ : ℝ) : (fresnelX2 n μ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `fresnelY2 n μ` is symmetric for all `n, μ : ℝ`. -/
theorem fresnelY2_symm (n μ : ℝ) : (fresnelY2 n μ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `fresnelX2 n μ` is Hermitian (real symmetric) for all `n, μ : ℝ`. -/
theorem fresnelX2_isHermitian (n μ : ℝ) : (fresnelX2 n μ).IsHermitian := by
  ext i j; simpa using congr_fun (congr_fun (fresnelX2_symm n μ) i) j

/-- `fresnelY2 n μ` is Hermitian (real symmetric) for all `n, μ : ℝ`. -/
theorem fresnelY2_isHermitian (n μ : ℝ) : (fresnelY2 n μ).IsHermitian := by
  ext i j; simpa using congr_fun (congr_fun (fresnelY2_symm n μ) i) j

/-- `![1, 1]` is an eigenvector of `fresnelX2 n μ` with eigenvalue `fresnelXDiag n μ 0 0`. -/
theorem fresnelX2_mulVec_one_one (n μ : ℝ) :
    fresnelX2 n μ *ᵥ ![1, 1] = fresnelXDiag n μ 0 0 • ![1, 1] := by
  rw [fresnelXDiag_00, ← one_mul (fresnelX2 n μ 0 1)]
  exact mulVec_bisymm (fresnelX2_bisymm n μ).1 (fresnelX2_bisymm n μ).2 1 (by norm_num)

/-- `![1, -1]` is an eigenvector of `fresnelX2 n μ` with eigenvalue `fresnelXDiag n μ 1 1`. -/
theorem fresnelX2_mulVec_one_neg_one (n μ : ℝ) :
    fresnelX2 n μ *ᵥ ![1, -1] = fresnelXDiag n μ 1 1 • ![1, -1] := by
  rw [fresnelXDiag_11, sub_eq_add_neg, ← neg_one_mul (fresnelX2 n μ 0 1)]
  exact mulVec_bisymm (fresnelX2_bisymm n μ).1 (fresnelX2_bisymm n μ).2 (-1) (by norm_num)

/-- `![1, 1]` is an eigenvector of `fresnelY2 n μ` with eigenvalue `fresnelYDiag n μ 0 0`. -/
theorem fresnelY2_mulVec_one_one (n μ : ℝ) :
    fresnelY2 n μ *ᵥ ![1, 1] = fresnelYDiag n μ 0 0 • ![1, 1] := by
  rw [fresnelYDiag_00, ← one_mul (fresnelY2 n μ 0 1)]
  exact mulVec_bisymm (fresnelY2_bisymm n μ).1 (fresnelY2_bisymm n μ).2 1 (by norm_num)

/-- `![1, -1]` is an eigenvector of `fresnelY2 n μ` with eigenvalue `fresnelYDiag n μ 1 1`. -/
theorem fresnelY2_mulVec_one_neg_one (n μ : ℝ) :
    fresnelY2 n μ *ᵥ ![1, -1] = fresnelYDiag n μ 1 1 • ![1, -1] := by
  rw [fresnelYDiag_11, sub_eq_add_neg, ← neg_one_mul (fresnelY2 n μ 0 1)]
  exact mulVec_bisymm (fresnelY2_bisymm n μ).1 (fresnelY2_bisymm n μ).2 (-1) (by norm_num)

/-- Characteristic polynomial of `fresnelX2 n μ` factored over `ℝ`. -/
theorem fresnelX2_charpoly (n μ : ℝ) : (fresnelX2 n μ).charpoly =
    (Polynomial.X - Polynomial.C (fresnelXDiag n μ 0 0)) *
      (Polynomial.X - Polynomial.C (fresnelXDiag n μ 1 1)) := by
  rw [fresnelXDiag_00, fresnelXDiag_11]
  exact charpoly_fin_two_bisymm _ (fresnelX2_bisymm n μ).1 (fresnelX2_bisymm n μ).2

/-- Characteristic polynomial of `fresnelY2 n μ` factored over `ℝ`. -/
theorem fresnelY2_charpoly (n μ : ℝ) : (fresnelY2 n μ).charpoly =
    (Polynomial.X - Polynomial.C (fresnelYDiag n μ 0 0)) *
      (Polynomial.X - Polynomial.C (fresnelYDiag n μ 1 1)) := by
  rw [fresnelYDiag_00, fresnelYDiag_11]
  exact charpoly_fin_two_bisymm _ (fresnelY2_bisymm n μ).1 (fresnelY2_bisymm n μ).2

/-- In transmission (`n ≤ 1 ∨ criticalCos n ≤ μ`), `fresnelXDiag` has diagonal `2a, 2b`. -/
theorem fresnelXDiag_of_transmission {n μ : ℝ} (h : n ≤ 1 ∨ criticalCos n ≤ μ) :
    fresnelXDiag n μ 0 0 = 2 * fresnelReflA n μ ∧
      fresnelXDiag n μ 1 1 = 2 * fresnelReflB n μ := by
  have hx : fresnelX n μ = fresnelG n μ := h.elim fresnelX_of_le_one
    (fun hμ ↦ (le_or_gt n 1).elim fresnelX_of_le_one (fresnelX_of_one_lt_of_ge · hμ))
  constructor <;> (simp only [fresnelXDiag_00, fresnelXDiag_11, fresnelX2_apply, castAdd_zero,
    castAdd_one, hx, fresnelG_apply, Fin.reduceEq, and_self, and_false, false_and, or_self,
    or_false, ↓reduceIte]; ring)

/-- In transmission (`n ≤ 1 ∨ criticalCos n ≤ μ`), `fresnelYDiag` has diagonal `2a_D, 2b_D`. -/
theorem fresnelYDiag_of_transmission {n μ : ℝ} (h : n ≤ 1 ∨ criticalCos n ≤ μ) :
    fresnelYDiag n μ 0 0 = 2 * fresnelTransA n μ ∧
      fresnelYDiag n μ 1 1 = 2 * fresnelTransB n μ := by
  have hy : fresnelY n μ = fresnelD n μ := h.elim fresnelY_of_le_one
    (fun hμ ↦ (le_or_gt n 1).elim fresnelY_of_le_one (fresnelY_of_one_lt_of_ge · hμ))
  constructor <;> (simp only [fresnelYDiag_00, fresnelYDiag_11, fresnelY2_apply, castAdd_zero,
    castAdd_one, hy, fresnelD_apply, Fin.reduceEq, and_self, and_false, false_and, or_self,
    or_false, ↓reduceIte]; ring)

/-- Under total internal reflection (`1 < n`, `μ < criticalCos n`), `X' = 1` and `Y' = 0`. -/
theorem fresnelDiag_of_totalReflection {n μ : ℝ} (hn : 1 < n) (hμ : μ < criticalCos n) :
    fresnelXDiag n μ = 1 ∧ fresnelYDiag n μ = 0 := by
  have hx := fresnelX_of_one_lt_of_lt hn hμ; have hy := fresnelY_of_one_lt_of_lt hn hμ
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [fresnelXDiag_apply, fresnelYDiag_apply, fresnelX2_apply, fresnelY2_apply,
      castAdd_zero, castAdd_one, hx, hy, fresnelGamma_apply, Matrix.one_apply,
      Matrix.zero_apply] <;> simp

/-- Exact characterization of the eigenvalues of `fresnelX2 n μ`. -/
theorem fresnelX2_hasEigenvalue_iff (n μ lam : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (fresnelX2 n μ)) lam ↔
      lam = fresnelXDiag n μ 0 0 ∨ lam = fresnelXDiag n μ 1 1 :=
  hasEigenvalue_bisymm_iff (fresnelX2_charpoly n μ)

/-- Exact characterization of the eigenvalues of `fresnelY2 n μ`. -/
theorem fresnelY2_hasEigenvalue_iff (n μ lam : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (fresnelY2 n μ)) lam ↔
      lam = fresnelYDiag n μ 0 0 ∨ lam = fresnelYDiag n μ 1 1 :=
  hasEigenvalue_bisymm_iff (fresnelY2_charpoly n μ)

/-- Energy balance for the first mode: `2 * a_X + 2 * a_Y = 1`. -/
theorem fresnel_energy_balance_A {n μ : ℝ} (h : μ + n * snellCos n μ ≠ 0) :
    2 * fresnelReflA n μ + 2 * fresnelTransA n μ = 1 := by
  simp only [fresnelReflA_apply, fresnelTransA_apply]; field_simp; ring

/-- Energy balance for the second mode: `2 * b_X + 2 * b_Y = 1`. -/
theorem fresnel_energy_balance_B {n μ : ℝ} (h : n * μ + snellCos n μ ≠ 0) :
    2 * fresnelReflB n μ + 2 * fresnelTransB n μ = 1 := by
  simp only [fresnelReflB_apply, fresnelTransB_apply]; field_simp; ring

/-- Energy balance on diagonalized matrices: `X'(i,i) + Y'(i,i) = 1` for `0 < n`, `0 < μ`. -/
theorem fresnelDiag_energy_balance {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (i : Fin 2) :
    fresnelXDiag n μ i i + fresnelYDiag n μ i i = 1 := by
  by_cases htr : n ≤ 1 ∨ criticalCos n ≤ μ
  · obtain ⟨hx0, hx1⟩ := fresnelXDiag_of_transmission htr
    obtain ⟨hy0, hy1⟩ := fresnelYDiag_of_transmission htr
    fin_cases i <;> dsimp
    · rw [hx0, hy0]; exact fresnel_energy_balance_A (fresnelDenomA_pos hn hμ0).ne'
    · rw [hx1, hy1]; exact fresnel_energy_balance_B (fresnelDenomB_pos hn hμ0).ne'
  · push Not at htr
    obtain ⟨hx, hy⟩ := fresnelDiag_of_totalReflection htr.1 htr.2; rw [hx, hy]; fin_cases i <;> simp

/-- Off-diagonal entries of `fresnelXDiag` vanish. -/
theorem fresnelXDiag_off_diag {n μ : ℝ} {i j : Fin 2} (hij : i ≠ j) :
    fresnelXDiag n μ i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all

/-- Off-diagonal entries of `fresnelYDiag` vanish. -/
theorem fresnelYDiag_off_diag {n μ : ℝ} {i j : Fin 2} (hij : i ≠ j) :
    fresnelYDiag n μ i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all

private theorem fresnelDiag_mem_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (_hμ1 : μ ≤ 1)
    (i j : Fin 2) :
    fresnelXDiag n μ i j ∈ Set.Icc (0 : ℝ) 1 ∧ fresnelYDiag n μ i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hdiag (k : Fin 2) : 0 ≤ fresnelXDiag n μ k k ∧ 0 ≤ fresnelYDiag n μ k k := by
    by_cases htr : n ≤ 1 ∨ criticalCos n ≤ μ
    · obtain ⟨hx0, hx1⟩ := fresnelXDiag_of_transmission htr
      obtain ⟨hy0, hy1⟩ := fresnelYDiag_of_transmission htr
      have hsn := snellCos_nonneg n μ
      fin_cases k <;> dsimp <;> simp only [hx0, hx1, hy0, hy1, fresnelReflA_apply,
        fresnelReflB_apply, fresnelTransA_apply, fresnelTransB_apply] <;>
        exact ⟨by positivity, by positivity⟩
    · push Not at htr
      obtain ⟨hx, hy⟩ := fresnelDiag_of_totalReflection htr.1 htr.2; rw [hx, hy]; simp
  fin_cases i <;> fin_cases j <;> dsimp
  · exact ⟨⟨(hdiag 0).1, by linarith [fresnelDiag_energy_balance hn hμ0 0, (hdiag 0).2]⟩,
      ⟨(hdiag 0).2, by linarith [fresnelDiag_energy_balance hn hμ0 0, (hdiag 0).1]⟩⟩
  · rw [fresnelXDiag_off_diag (by decide), fresnelYDiag_off_diag (by decide)]; simp
  · rw [fresnelXDiag_off_diag (by decide), fresnelYDiag_off_diag (by decide)]; simp
  · exact ⟨⟨(hdiag 1).1, by linarith [fresnelDiag_energy_balance hn hμ0 1, (hdiag 1).2]⟩,
      ⟨(hdiag 1).2, by linarith [fresnelDiag_energy_balance hn hμ0 1, (hdiag 1).1]⟩⟩

/-- Every entry of `fresnelXDiag n μ` is nonnegative for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelXDiag_entry_nonneg {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (i j : Fin 2) : 0 ≤ fresnelXDiag n μ i j := (fresnelDiag_mem_Icc hn hμ0 hμ1 i j).1.1

/-- Every entry of `fresnelYDiag n μ` is nonnegative for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelYDiag_entry_nonneg {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (i j : Fin 2) : 0 ≤ fresnelYDiag n μ i j := (fresnelDiag_mem_Icc hn hμ0 hμ1 i j).2.1

/-- Every entry of `fresnelXDiag n μ` is at most `1` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelXDiag_entry_le_one {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (i j : Fin 2) : fresnelXDiag n μ i j ≤ 1 := (fresnelDiag_mem_Icc hn hμ0 hμ1 i j).1.2

/-- Every entry of `fresnelYDiag n μ` is at most `1` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelYDiag_entry_le_one {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (i j : Fin 2) : fresnelYDiag n μ i j ≤ 1 := (fresnelDiag_mem_Icc hn hμ0 hμ1 i j).2.2

/-- The real spectrum of `fresnelX2 n μ` is contained in `[0, 1]` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelX2_spectrum_subset_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    spectrum ℝ (fresnelX2 n μ) ⊆ Set.Icc (0 : ℝ) 1 :=
  spectrum_bisymm_subset_Icc (fresnelX2_charpoly n μ)
    (fresnelDiag_mem_Icc hn hμ0 hμ1 0 0).1 (fresnelDiag_mem_Icc hn hμ0 hμ1 1 1).1

/-- The real spectrum of `fresnelY2 n μ` is contained in `[0, 1]` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelY2_spectrum_subset_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    spectrum ℝ (fresnelY2 n μ) ⊆ Set.Icc (0 : ℝ) 1 :=
  spectrum_bisymm_subset_Icc (fresnelY2_charpoly n μ)
    (fresnelDiag_mem_Icc hn hμ0 hμ1 0 0).2 (fresnelDiag_mem_Icc hn hμ0 hμ1 1 1).2

/-- Every Hermitian eigenvalue of `fresnelX2 n μ` lies in `[0, 1]` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelX2_eigenvalues_mem_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hX : (fresnelX2 n μ).IsHermitian) (i : Fin 2) : hX.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  fresnelX2_spectrum_subset_Icc hn hμ0 hμ1 (hX.eigenvalues_mem_spectrum_real i)

/-- Every Hermitian eigenvalue of `fresnelY2 n μ` lies in `[0, 1]` for `0 < n` and `0 < μ ≤ 1`. -/
theorem fresnelY2_eigenvalues_mem_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hY : (fresnelY2 n μ).IsHermitian) (i : Fin 2) : hY.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  fresnelY2_spectrum_subset_Icc hn hμ0 hμ1 (hY.eigenvalues_mem_spectrum_real i)

/-- Every complex eigenvalue of `fresnelX2 n μ` is real and lies in `[0, 1]`. -/
theorem fresnelX2_complex_eigenvalues_real_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {z : ℂ} (hz : z ∈ spectrum ℂ ((fresnelX2 n μ).map (algebraMap ℝ ℂ))) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, z = (r : ℂ) :=
  complex_spectrum_bisymm_Icc (fresnelX2_bisymm n μ).1 (fresnelX2_bisymm n μ).2
    (fresnelXDiag_00 n μ) (fresnelXDiag_11 n μ)
    (fresnelDiag_mem_Icc hn hμ0 hμ1 0 0).1 (fresnelDiag_mem_Icc hn hμ0 hμ1 1 1).1 hz

/-- Every complex eigenvalue of `fresnelY2 n μ` is real and lies in `[0, 1]`. -/
theorem fresnelY2_complex_eigenvalues_real_Icc {n μ : ℝ} (hn : 0 < n) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {z : ℂ} (hz : z ∈ spectrum ℂ ((fresnelY2 n μ).map (algebraMap ℝ ℂ))) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, z = (r : ℂ) :=
  complex_spectrum_bisymm_Icc (fresnelY2_bisymm n μ).1 (fresnelY2_bisymm n μ).2
    (fresnelYDiag_00 n μ) (fresnelYDiag_11 n μ)
    (fresnelDiag_mem_Icc hn hμ0 hμ1 0 0).2 (fresnelDiag_mem_Icc hn hμ0 hμ1 1 1).2 hz

/-! ### Remark 2: Diagonalization in `[I_l, I_r]^T` Coordinates -/

/-- `iqToIlIrMatrix` is a left inverse of `ilIrToIQMatrix`. -/
theorem iqToIlIrMatrix_mul_ilIrToIQMatrix : iqToIlIrMatrix * ilIrToIQMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num

/-- `iqToIlIrMatrix` is a right inverse of `ilIrToIQMatrix`. -/
theorem ilIrToIQMatrix_mul_iqToIlIrMatrix : ilIrToIQMatrix * iqToIlIrMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num

private theorem diag_conj_bisymm {M D : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : M 1 0 = M 0 1) (h11 : M 1 1 = M 0 0) (hd0 : D 0 0 = M 0 0 + M 0 1)
    (hd1 : D 1 1 = M 0 0 - M 0 1) (hd01 : D 0 1 = 0) (hd10 : D 1 0 = 0) :
    iqToIlIrMatrix * M * ilIrToIQMatrix = D := by
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, iqToIlIrMatrix_apply, ilIrToIQMatrix_apply,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, h10, h11];
     (first | rw [hd0] | rw [hd01] | rw [hd10] | rw [hd1]); ring)

/-- Similarity transformation of `fresnelX2` into the diagonal matrix `fresnelXDiag`. -/
theorem iqToIlIrMatrix_mul_fresnelX2_mul_ilIrToIQMatrix (n μ : ℝ) :
    iqToIlIrMatrix * fresnelX2 n μ * ilIrToIQMatrix = fresnelXDiag n μ :=
  diag_conj_bisymm (fresnelX2_bisymm n μ).1 (fresnelX2_bisymm n μ).2 (fresnelXDiag_00 n μ)
    (fresnelXDiag_11 n μ) (fresnelXDiag_off_diag (by decide)) (fresnelXDiag_off_diag (by decide))

/-- Similarity transformation of `fresnelY2` into the diagonal matrix `fresnelYDiag`. -/
theorem iqToIlIrMatrix_mul_fresnelY2_mul_ilIrToIQMatrix (n μ : ℝ) :
    iqToIlIrMatrix * fresnelY2 n μ * ilIrToIQMatrix = fresnelYDiag n μ :=
  diag_conj_bisymm (fresnelY2_bisymm n μ).1 (fresnelY2_bisymm n μ).2 (fresnelYDiag_00 n μ)
    (fresnelYDiag_11 n μ) (fresnelYDiag_off_diag (by decide)) (fresnelYDiag_off_diag (by decide))

/-- Equivalence between 2D Stokes `[I, Q]^T` Fresnel jumps and diagonalized `[I_l, I_r]^T` jumps. -/
theorem isFresnelJump2_iff_isFresnelJumpIlIr (nMinus nPlus : ℝ)
    (IlIrMinus IlIrPlus : ℝ → Fin 2 → ℝ) :
    IsFresnelJump2 nMinus nPlus (fun μ ↦ ilIrToIQMatrix *ᵥ IlIrMinus μ)
        (fun μ ↦ ilIrToIQMatrix *ᵥ IlIrPlus μ) ↔
      IsFresnelJumpIlIr nMinus nPlus IlIrMinus IlIrPlus := by
  have hX := iqToIlIrMatrix_mul_fresnelX2_mul_ilIrToIQMatrix
  have hY := iqToIlIrMatrix_mul_fresnelY2_mul_ilIrToIQMatrix
  simp only [isFresnelJump2_apply, isFresnelJumpIlIr_apply]
  refine forall₂_congr fun μ _ ↦ and_congr ?_ ?_ <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    first
    | simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        iqToIlIrMatrix_mul_ilIrToIQMatrix, Matrix.one_mulVec, hX, hY] using
        congr_arg (iqToIlIrMatrix *ᵥ ·) h
    | simpa only [← hX, ← hY, ← Matrix.mul_assoc, ilIrToIQMatrix_mul_iqToIlIrMatrix, one_mul,
        Matrix.mulVec_add, Matrix.mulVec_mulVec] using congr_arg (ilIrToIQMatrix *ᵥ ·) h

end Papers.arxiv_2407_02108
