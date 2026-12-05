module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04924.Case2Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Case 2 Section 4.3 Algebraic Identities, Schedule, and Stage 2 Rotation

This module formalizes the exact algebraic matrix identities of Section 4.3 (`main.tex:626-899`)
of Chen, Li, and Sun (`arXiv:2410.04924`), proves that the projected `2 × 2` coin matrix
`C'_sub(α)` (`main.tex:887-891`) is not unitary for `μ > 0` and `e^{-iα} ≠ 1`, defines the
two-stage counterexample angle schedule, and proves the Stage 2 rotation bound for `U(π, 0)^{2k₂}`.

## Main definitions

- `case2TildeU`: exact `3 × 3` bottom-right block `Ũ(α)` of `e^{iα} U(α, β_l) U(α, β_r)`
  (`main.tex:626-631`).
- `case2ProjP`, `case2D1`, `case2D2`, `case2D12`, `case2ApproxA`, `case2CsubPrime`,
  `case2QsubPrime`: Section 4.3 projection and factor matrices (`main.tex:644, 809-899`).
- `case2CounterAlpha`, `case2CounterBeta`: two-stage robust angle schedule with Stage 1
  `U(π, π)^{2 k₁}`, transition `U(π, 0) U(π, π)`, and Stage 2 `U(π, 0)^{2 k₂}`.
- `vecNorm5`: Euclidean `ℓ²` norm on `Fin 5 → ℂ`.

## Main results

- `case2TildeU_eq_submatrix`: `Ũ(α)` equals the bottom-right `3 × 3` submatrix of
  `e^{iα} U(α, β₂) U(α, β₁)` identically (independent of `β₁, β₂`).
- `case2ProjP_mul_approxA_transpose`, `case2ProjP_mul_D12_transpose`: exact conjugation identities
  `P A(α) Pᵀ = C'_sub(α)` and `P D_{12}(β) Pᵀ = Q'_sub(β)`.
- `case2CsubPrime_not_unitary`: `C'_sub(α) ∉ Matrix.unitaryGroup (Fin 2) ℂ` whenever `μ > 0` and
  `e^{-iα} ≠ 1`.
- `case2RobustWalkMatrix_counterexample`: exact matrix factorization of the two-stage schedule.
- `case2_stage2_dist`: Stage 2 rotation bound transferring `(|ca⟩ + |ac⟩)/√2` within
  `10 / √(M - 1)` of `±(|bc⟩ + |cb⟩)/√2`.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Section43Identities

/-- The exact `3 × 3` bottom-right block `Ũ(α)` of `e^{iα} U(α, β₂) U(α, β₁)` in the basis
`{|bc⟩, |cb⟩, |cc⟩}` (`main.tex:626-631`). -/
noncomputable def case2TildeU (M N n : ℕ) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let κ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  let eα : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let emα : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  let wb : ℂ := (case2Wb M N n : ℂ)
  let wc : ℂ := (case2Wc M : ℂ)
  let m1 : ℂ := ((M - 1 : ℕ) : ℂ)
  let m2 : ℂ := ((M - 2 : ℕ) : ℂ)
  !![1 - κ * wb ^ 2, emα * (eα - 1) ^ 2 * wc ^ 2 * wb ^ 2,
      -κ * ((eα + m2) / m1) * wb * wc;
     0, 1 - κ * wb ^ 2, -κ * wb * wc;
     -κ * wb * wc, -κ * ((eα + m2) / m1) * wb * wc,
      emα * ((eα + m2) / m1) ^ 2]

/-- Exact bottom-right `3 × 3` submatrix identity (`main.tex:623-631`): for all `M ≥ 3`,
arbitrary `N, n : ℕ`, and arbitrary `α, β₁, β₂ : ℝ`, the `{2, 3, 4} × {2, 3, 4}` submatrix of
`e^{iα} U(α, β₂) U(α, β₁)` equals `case2TildeU M N n α` (independently of `β₁, β₂`). -/
theorem case2TildeU_eq_submatrix {M N n : ℕ} (hM : 3 ≤ M) (α β₁ β₂ : ℝ) (i j : Fin 3) :
    (Complex.exp (Complex.I * (α : ℂ)) • case2DoubleStep M N n α β₁ β₂)
        (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      case2TildeU M N n α i j := by
  have hm1_ne : (((M - 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwc2 : (case2Wc M : ℂ) ^ 2 = ((M - 2 : ℕ) : ℂ) / ((M - 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, case2Wc_sq, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  set eα : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set emα : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  set κ : ℂ := 1 - emα
  set wb : ℂ := (case2Wb M N n : ℂ)
  set wc : ℂ := (case2Wc M : ℂ)
  have hexp_mul : eα * emα = 1 := by
    dsimp only [eα, emα]
    rw [← Complex.exp_add, show Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hm_rel : ((M - 2 : ℕ) : ℂ) + 1 = ((M - 1 : ℕ) : ℂ) := by
    exact_mod_cast (by omega : M - 2 + 1 = M - 1)
  have hkey : eα * (1 - κ * wc ^ 2) =
      (eα + ((M - 2 : ℕ) : ℂ)) / ((M - 1 : ℕ) : ℂ) := by
    dsimp only [κ, wc]; rw [hwc2]; field_simp [hm1_ne]
    linear_combination ((M - 2 : ℕ) : ℂ) * hexp_mul - eα * hm_rel
  have hsq_exp : eα * κ ^ 2 = emα * (eα - 1) ^ 2 := by
    dsimp only [κ]
    linear_combination (emα - eα) * hexp_mul
  have hcol : ∀ (k r : Fin 5),
      case2DoubleStep M N n α β₁ β₂ r k =
        (case2DoubleStep M N n α β₁ β₂ *ᵥ Pi.single k (1 : ℂ)) r := fun k r ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hent : (eα • case2DoubleStep M N n α β₁ β₂)
      (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      eα * (case2Search M N n α β₂ *ᵥ
          (case2Search M N n α β₁ *ᵥ Pi.single (Fin.natAdd 2 j) (1 : ℂ)))
        (Fin.natAdd 2 i) := by
    rw [Matrix.smul_apply, smul_eq_mul, hcol, case2DoubleStep_eq, ← Matrix.mulVec_mulVec]
  rw [hent]
  set v : Fin 5 → ℂ := Pi.single (Fin.natAdd 2 j) (1 : ℂ)
  set u : Fin 5 → ℂ := case2Search M N n α β₁ *ᵥ v
  obtain ⟨hu0, _, hu2, hu3, hu4⟩ := case2Search_mulVec_eval M N n α β₁ v
  obtain ⟨_, _, hw2, hw3, hw4⟩ := case2Search_mulVec_eval M N n α β₂ u
  change u 0 = _ at hu0
  change u 2 = _ at hu2
  change u 3 = _ at hu3
  change u 4 = _ at hu4
  fin_cases j
  · have hv : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1 ∧ v 3 = 0 ∧ v 4 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [v]
    fin_cases i
    · change eα * (case2Search M N n α β₂ *ᵥ u) 2 = 1 - κ * wb ^ 2
      rw [hw2, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb ^ 2 - 1) * hexp_mul
    · change eα * (case2Search M N n α β₂ *ᵥ u) 3 = 0
      rw [hw3, hu2, hv.1, hv.2.2.2.1, hv.2.2.2.2]; ring
    · change eα * (case2Search M N n α β₂ *ᵥ u) 4 = -κ * wb * wc
      rw [hw4, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb * wc) * hexp_mul
  · have hv : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧ v 4 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [v]
    fin_cases i
    · change eα * (case2Search M N n α β₂ *ᵥ u) 2 = emα * (eα - 1) ^ 2 * wc ^ 2 * wb ^ 2
      rw [hw2, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination wc ^ 2 * wb ^ 2 * hsq_exp
    · change eα * (case2Search M N n α β₂ *ᵥ u) 3 = 1 - κ * wb ^ 2
      rw [hw3, hu2, hv.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb ^ 2 - 1) * hexp_mul
    · change eα * (case2Search M N n α β₂ *ᵥ u) 4 =
          -κ * ((eα + ((M - 2 : ℕ) : ℂ)) / ((M - 1 : ℕ) : ℂ)) * wb * wc
      rw [hw4, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb * wc) * hkey
  · have hv : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [v]
    fin_cases i
    · change eα * (case2Search M N n α β₂ *ᵥ u) 2 =
          -κ * ((eα + ((M - 2 : ℕ) : ℂ)) / ((M - 1 : ℕ) : ℂ)) * wb * wc
      rw [hw2, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb * wc) * hkey
    · change eα * (case2Search M N n α β₂ *ᵥ u) 3 = -κ * wb * wc
      rw [hw3, hu2, hv.1, hv.2.2.2.1, hv.2.2.2.2]
      linear_combination -(κ * wb * wc) * hexp_mul
    · change eα * (case2Search M N n α β₂ *ᵥ u) 4 =
          emα * ((eα + ((M - 2 : ℕ) : ℂ)) / ((M - 1 : ℕ) : ℂ)) ^ 2
      rw [hw4, hu0, hu3, hu4, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      have hsq2 : eα * (1 - κ * wc ^ 2) ^ 2 =
          emα * (eα * (1 - κ * wc ^ 2)) ^ 2 := by
        linear_combination -(eα * (1 - κ * wc ^ 2) ^ 2) * hexp_mul
      trans eα * (1 - κ * wc ^ 2) ^ 2
      · dsimp only [κ, wc]; ring
      · rw [hsq2, hkey]

/-- Section 4.3 projection matrix `P` (`main.tex:644-647`). -/
noncomputable def case2ProjP : Matrix (Fin 2) (Fin 3) ℂ :=
  !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0;
     0, 0, 1]

/-- Diagonal phase matrix `D₁(β)` (`main.tex:814-818`). -/
noncomputable def case2D1 (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (β : ℂ)), 1, 1]

/-- Diagonal phase matrix `D₂(β)` (`main.tex:809-813`). -/
noncomputable def case2D2 (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * (β : ℂ)), 1]

/-- Combined diagonal phase matrix `D₁₂(β) = D₁(β) D₂(β)` (`main.tex:875`). -/
noncomputable def case2D12 (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  case2D1 β * case2D2 β

/-- Approximate symmetric `3 × 3` matrix `A(α)` (`main.tex:821-827`). -/
noncomputable def case2ApproxA (μ α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d : ℂ := (μ : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1)
  !![1, 0, d;
     0, 1, d;
     d, d, Complex.exp (-Complex.I * (α : ℂ))]

/-- Projected `2 × 2` matrix `C'_sub(α) = P A(α) Pᵀ` (`main.tex:887-891`). -/
noncomputable def case2CsubPrime (μ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let d : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * (μ : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1)
  !![1, d;
     d, Complex.exp (-Complex.I * (α : ℂ))]

/-- Projected `2 × 2` query matrix `Q'_sub(β) = P D₁₂(β) Pᵀ` (`main.tex:892-899`). -/
noncomputable def case2QsubPrime (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (β : ℂ)), 1]

theorem case2ProjP_mul_approxA_transpose (μ α : ℝ) :
    case2ProjP * case2ApproxA μ α * case2ProjPᵀ = case2CsubPrime μ α := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv2_add :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
    field_simp [hne]; linear_combination h2.symm
  have hmul_left : ∀ z : ℂ,
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z =
        ((Real.sqrt 2 : ℝ) : ℂ) * z := fun z ↦ by
    field_simp [hne]; linear_combination z * h2.symm
  have hmul_right : ∀ y z : ℂ,
      y * (z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) + y * (z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (y * z) := fun y z ↦ by
    field_simp [hne]; linear_combination y * z * h2.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [case2ProjP, case2ApproxA, case2CsubPrime, Matrix.mul_apply, Fin.sum_univ_three,
      hinv2_add, hmul_left, hmul_right, mul_assoc]

theorem case2ProjP_mul_D12_transpose (β : ℝ) :
    case2ProjP * case2D12 β * case2ProjPᵀ = case2QsubPrime β := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hD12 : case2D12 β = Matrix.diagonal
      ![Complex.exp (Complex.I * (β : ℂ)), Complex.exp (Complex.I * (β : ℂ)), 1] := by
    unfold case2D12 case2D1 case2D2
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k; fin_cases k <;> simp
  have h00 :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (β : ℂ)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (β : ℂ)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      Complex.exp (Complex.I * (β : ℂ)) := by
    field_simp [hne]; linear_combination h2.symm
  rw [hD12]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [case2ProjP, case2QsubPrime, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three,
      h00]

/-- The approximate projected `2 × 2` matrix `C'_sub(α)` of `main.tex:887-891` is NOT unitary
whenever `μ > 0` and `e^{-iα} ≠ 1`: the squared norm of its first column is
`1 + 2 μ² ‖e^{-iα} - 1‖² > 1`. -/
theorem case2CsubPrime_not_unitary {μ : ℝ} (hμ : 0 < μ) {α : ℝ}
    (hα : Complex.exp (-Complex.I * (α : ℂ)) ≠ 1) :
    case2CsubPrime μ α ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro hu
  have hmul := Matrix.mem_unitaryGroup_iff'.mp hu
  have h00 := congrFun (congrFun hmul 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  simp only [Matrix.star_apply, case2CsubPrime, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_one, one_mul] at hre
  have hnorm : (star (((Real.sqrt 2 : ℝ) : ℂ) * (μ : ℂ) *
      (Complex.exp (-Complex.I * (α : ℂ)) - 1)) *
      (((Real.sqrt 2 : ℝ) : ℂ) * (μ : ℂ) *
      (Complex.exp (-Complex.I * (α : ℂ)) - 1))).re =
      ‖((Real.sqrt 2 : ℝ) : ℂ) * (μ : ℂ) *
        (Complex.exp (-Complex.I * (α : ℂ)) - 1)‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.add_re, Complex.one_re, hnorm] at hre
  have hpos : 0 < ‖((Real.sqrt 2 : ℝ) : ℂ) * (μ : ℂ) *
      (Complex.exp (-Complex.I * (α : ℂ)) - 1)‖ := by
    rw [norm_mul, norm_mul]
    have h1 : 0 < ‖((Real.sqrt 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 < ‖(μ : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]; exact hμ
    have h3 : 0 < ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hα)
    positivity
  nlinarith

end Section43Identities

section TwoStageSchedule

/-- Angle sequence `α` for the two-stage Case 2 counterexample: constant `α_i = π`. -/
noncomputable def case2CounterAlpha (k₁ k₂ : ℕ) : Fin (k₁ + 1 + k₂) → ℝ :=
  fun _ ↦ Real.pi

/-- Angle sequence `β` for the two-stage Case 2 counterexample: `β_i = π` for `i ≤ k₁`,
and `β_i = 0` for `i > k₁`. -/
noncomputable def case2CounterBeta (k₁ k₂ : ℕ) : Fin (k₁ + 1 + k₂ + 1) → ℝ :=
  fun i ↦ if i.val ≤ k₁ then Real.pi else 0

private lemma case2RobustWalkMatrix_const {M N n : ℕ} (α₀ β₀ : ℝ) (t : ℕ) :
    case2RobustWalkMatrix M N n t (fun _ ↦ α₀) (fun _ ↦ β₀) =
      case2Search M N n α₀ β₀ ^ (2 * t) := by
  induction t with
  | zero => rw [case2RobustWalkMatrix_zero, mul_zero, pow_zero]
  | succ t ih =>
    rw [case2RobustWalkMatrix_succ]
    have hα : (fun _ : Fin t ↦ α₀) = (fun i : Fin t ↦ (fun _ : Fin (t + 1) ↦ α₀) i.castSucc) := rfl
    have hβ : (fun _ : Fin (t + 1) ↦ β₀) =
        (fun i : Fin (t + 1) ↦ (fun _ : Fin (t + 2) ↦ β₀) i.castSucc) := rfl
    rw [← hα, ← hβ, ih, case2DoubleStep_eq, show 2 * (t + 1) = 2 * t + 1 + 1 by omega,
      pow_succ', pow_succ', Matrix.mul_assoc]

/-- Exact factorization of the two-stage counterexample walk matrix:
`W = U(π, 0)^{2 k₂} (U(π, 0) U(π, π)) U(π, π)^{2 k₁}`. -/
theorem case2RobustWalkMatrix_counterexample (M N n k₁ k₂ : ℕ) :
    case2RobustWalkMatrix M N n (k₁ + 1 + k₂) (case2CounterAlpha k₁ k₂) (case2CounterBeta k₁ k₂) =
      case2Search M N n Real.pi 0 ^ (2 * k₂) *
      (case2Search M N n Real.pi 0 * case2Search M N n Real.pi Real.pi) *
      case2Search M N n Real.pi Real.pi ^ (2 * k₁) := by
  induction k₂ with
  | zero =>
    rw [case2RobustWalkMatrix_succ]
    have hlast_α : case2CounterAlpha k₁ 0 (Fin.last k₁) = Real.pi := rfl
    have hlast_β1 : case2CounterBeta k₁ 0 (Fin.castSucc (Fin.last k₁)) = Real.pi := by
      simp [case2CounterBeta]
    have hlast_β2 : case2CounterBeta k₁ 0 (Fin.last (k₁ + 1)) = 0 := by
      simp [case2CounterBeta]
    have hsub_α : (fun i : Fin k₁ ↦ case2CounterAlpha k₁ 0 i.castSucc) = (fun _ ↦ Real.pi) := rfl
    have hsub_β : (fun i : Fin (k₁ + 1) ↦ case2CounterBeta k₁ 0 i.castSucc) =
        (fun _ ↦ Real.pi) := by
      ext i; simp [case2CounterBeta, Nat.le_of_lt_succ i.isLt]
    rw [hlast_α, hlast_β1, hlast_β2, hsub_α, hsub_β, case2RobustWalkMatrix_const,
      case2DoubleStep_eq]
    simp
  | succ k₂ ih =>
    have hstep :
        case2RobustWalkMatrix M N n (k₁ + 1 + (k₂ + 1))
          (case2CounterAlpha k₁ (k₂ + 1)) (case2CounterBeta k₁ (k₂ + 1)) =
        case2DoubleStep M N n Real.pi 0 0 *
          case2RobustWalkMatrix M N n (k₁ + 1 + k₂)
            (case2CounterAlpha k₁ k₂) (case2CounterBeta k₁ k₂) := by
      have hsucc := case2RobustWalkMatrix_succ M N n (k₁ + 1 + k₂)
        (case2CounterAlpha k₁ (k₂ + 1)) (case2CounterBeta k₁ (k₂ + 1))
      have hα : case2CounterAlpha k₁ (k₂ + 1) (Fin.last (k₁ + 1 + k₂)) = Real.pi := rfl
      have hβ1 : case2CounterBeta k₁ (k₂ + 1) (Fin.castSucc (Fin.last (k₁ + 1 + k₂))) = 0 := by
        simp only [case2CounterBeta, Fin.val_castSucc, Fin.val_last]
        exact ite_eq_right (by omega)
      have hβ2 : case2CounterBeta k₁ (k₂ + 1) (Fin.last (k₁ + 1 + k₂ + 1)) = 0 := by
        simp only [case2CounterBeta, Fin.val_last]
        exact ite_eq_right (by omega)
      have hsub_α : (fun i : Fin (k₁ + 1 + k₂) ↦
          case2CounterAlpha k₁ (k₂ + 1) i.castSucc) = case2CounterAlpha k₁ k₂ := rfl
      have hsub_β : (fun i : Fin (k₁ + 1 + k₂ + 1) ↦
          case2CounterBeta k₁ (k₂ + 1) i.castSucc) = case2CounterBeta k₁ k₂ := by
        ext i; simp [case2CounterBeta]
      rw [hα, hβ1, hβ2, hsub_α, hsub_β] at hsucc
      exact hsucc
    rw [hstep, ih, case2DoubleStep_eq, show 2 * (k₂ + 1) = 2 * k₂ + 1 + 1 by omega,
      pow_succ', pow_succ']
    simp only [Matrix.mul_assoc]

end TwoStageSchedule

section VecNormAndHalfWeights

theorem case2_half_weights {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) :
    case2Wa M (2 * m) m = case2Wb M (2 * m) m ∧
    case2Wa M (2 * m) m ^ 2 = 1 / (2 * ((M - 1 : ℕ) : ℝ)) ∧
    2 * case2Wa M (2 * m) m ^ 2 = 1 / ((M - 1 : ℕ) : ℝ) ∧
    case2Wc M ^ 2 = ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) ∧
    case2Wc M ^ 2 = 1 - 1 / ((M - 1 : ℕ) : ℝ) ∧
    2 * case2Wa M (2 * m) m ^ 2 + case2Wc M ^ 2 = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : 2 * m - m = m := by omega
  have hwa2 : case2Wa M (2 * m) m ^ 2 = 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
    rw [case2Wa_sq]; push_cast; field_simp [hm0, hM1]
  have hwb2 : case2Wb M (2 * m) m ^ 2 = 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
    rw [case2Wb_sq, hsub]; push_cast; field_simp [hm0, hM1]
  have heq : case2Wa M (2 * m) m = case2Wb M (2 * m) m := by
    nlinarith [case2Wa_nonneg M (2 * m) m, case2Wb_nonneg M (2 * m) m, hwa2, hwb2]
  have h2a : 2 * case2Wa M (2 * m) m ^ 2 = 1 / ((M - 1 : ℕ) : ℝ) := by rw [hwa2]; ring
  have hwc2 : case2Wc M ^ 2 = ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) := case2Wc_sq M
  have hsum : 2 * case2Wa M (2 * m) m ^ 2 + case2Wc M ^ 2 = 1 := by
    have h := case2W_sq_sum (N := 2 * m) (n := m) hM (by omega) (by omega)
    rw [← heq] at h; linarith
  have hwc2' : case2Wc M ^ 2 = 1 - 1 / ((M - 1 : ℕ) : ℝ) := by linarith [h2a, hsum]
  exact ⟨heq, hwa2, h2a, hwc2, hwc2', hsum⟩

theorem case2Search_pi_zero_mulVec_eval (M N n : ℕ) (v : Fin 5 → ℂ) :
    let wa : ℂ := (case2Wa M N n : ℂ)
    let wb : ℂ := (case2Wb M N n : ℂ)
    let wc : ℂ := (case2Wc M : ℂ)
    let s : ℂ := wa * v 0 + wb * v 3 + wc * v 4
    (case2Search M N n Real.pi 0 *ᵥ v) 0 = v 1 ∧
    (case2Search M N n Real.pi 0 *ᵥ v) 1 = 2 * wa * s - v 0 ∧
    (case2Search M N n Real.pi 0 *ᵥ v) 2 = 2 * wb * s - v 3 ∧
    (case2Search M N n Real.pi 0 *ᵥ v) 3 = v 2 ∧
    (case2Search M N n Real.pi 0 *ᵥ v) 4 = 2 * wc * s - v 4 := by
  have hneg : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_mulVec_eval M N n Real.pi 0 v
  dsimp only at h0 h1 h2 h3 h4 ⊢
  rw [hneg] at h0 h1 h2 h3 h4
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> ring

theorem norm_exp_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 =
      4 * Real.sin (x / 2) ^ 2 := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) - 1).re = Real.cos x - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.one_re, mul_zero, zero_mul, sub_self, add_zero]
    have him : (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) - 1).im = Real.sin x := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.one_im, mul_one, mul_zero, add_zero, zero_add,
        sub_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hss := Real.sin_sq_add_cos_sq x
    have hcos2 := Real.cos_two_mul (x / 2)
    have hss2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos2
    linarith
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hle : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [hsq, ← sq_abs (Real.sin (x / 2))]
    have h1 : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow] at h1
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x]

theorem norm_exp_I_sub_I_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.I‖ ≤ |x - Real.pi / 2| := by
  have hI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hfact : Complex.exp (Complex.I * (x : ℂ)) - Complex.I =
      Complex.I * (Complex.exp (Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) - 1) := by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        Complex.I * Complex.exp (Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) := by
      calc Complex.exp (Complex.I * ↑x)
          = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
              Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
        _ = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) := Complex.exp_add _ _
        _ = Complex.I * Complex.exp (Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) := by rw [hI]
    rw [h1]; ring
  rw [hfact, norm_mul, Complex.norm_I, one_mul]
  exact norm_exp_I_sub_one_le (x - Real.pi / 2)

theorem norm_exp_I_add_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) + 1‖ ≤ |x - Real.pi| := by
  have hfact : Complex.exp (Complex.I * (x : ℂ)) + 1 =
      -(Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) - 1) := by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        -Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) := by
      calc Complex.exp (Complex.I * ↑x)
          = Complex.exp ((Real.pi : ℂ) * Complex.I +
              Complex.I * ((x - Real.pi : ℝ) : ℂ)) := by congr 1; push_cast; ring
        _ = Complex.exp ((Real.pi : ℂ) * Complex.I) *
              Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) := Complex.exp_add _ _
        _ = -Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) := by
            rw [Complex.exp_pi_mul_I]; ring
    rw [h1]; ring
  rw [hfact, norm_neg]
  exact norm_exp_I_sub_one_le (x - Real.pi)

/-- Euclidean `ℓ²` norm of a 5-vector `v : Fin 5 → ℂ`. -/
noncomputable def vecNorm5 (v : Fin 5 → ℂ) : ℝ :=
  Real.sqrt (∑ k : Fin 5, ‖v k‖ ^ 2)

theorem vecNorm5_sq (v : Fin 5 → ℂ) :
    vecNorm5 v ^ 2 = ∑ k : Fin 5, ‖v k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem vecNorm5_nonneg (v : Fin 5 → ℂ) : 0 ≤ vecNorm5 v :=
  Real.sqrt_nonneg _

theorem vecNorm5_add_le (u v : Fin 5 → ℂ) :
    vecNorm5 (u + v) ≤ vecNorm5 u + vecNorm5 v := by
  have heq : ∀ w : Fin 5 → ℂ, vecNorm5 w = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 5))‖ :=
    fun w ↦ by
      have hsq : vecNorm5 w ^ 2 = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 5))‖ ^ 2 := by
        rw [vecNorm5_sq, EuclideanSpace.norm_sq_eq]
      nlinarith [vecNorm5_nonneg w, norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 5))]
  rw [heq (u + v), heq u, heq v]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 5))
    (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 5))

theorem vecNorm5_sub_le (u v w : Fin 5 → ℂ) :
    vecNorm5 (u - w) ≤ vecNorm5 (u - v) + vecNorm5 (v - w) := by
  have h : u - w = (u - v) + (v - w) := by ext k; simp
  rw [h]; exact vecNorm5_add_le _ _

theorem vecNorm5_smul (a : ℂ) (v : Fin 5 → ℂ) :
    vecNorm5 (a • v) = ‖a‖ * vecNorm5 v := by
  have hsq : vecNorm5 (a • v) ^ 2 = (‖a‖ * vecNorm5 v) ^ 2 := by
    rw [vecNorm5_sq, mul_pow, vecNorm5_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  nlinarith [vecNorm5_nonneg (a • v), mul_nonneg (norm_nonneg a) (vecNorm5_nonneg v)]

theorem vecNorm5_mulVec_search {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (v : Fin 5 → ℂ) :
    vecNorm5 (case2Search M N n α β *ᵥ v) = vecNorm5 v := by
  have hsq : vecNorm5 (case2Search M N n α β *ᵥ v) ^ 2 = vecNorm5 v ^ 2 := by
    rw [vecNorm5_sq, vecNorm5_sq, norm_sq_case2Search_mulVec hM hn hnN]
  nlinarith [vecNorm5_nonneg (case2Search M N n α β *ᵥ v), vecNorm5_nonneg v]

theorem vecNorm5_mulVec_search_pow {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (t : ℕ) (v : Fin 5 → ℂ) :
    vecNorm5 (case2Search M N n α β ^ t *ᵥ v) = vecNorm5 v := by
  have hsq : vecNorm5 (case2Search M N n α β ^ t *ᵥ v) ^ 2 = vecNorm5 v ^ 2 := by
    rw [vecNorm5_sq, vecNorm5_sq, norm_sq_case2Search_pow_mulVec hM hn hnN]
  nlinarith [vecNorm5_nonneg (case2Search M N n α β ^ t *ᵥ v), vecNorm5_nonneg v]

theorem norm_entry_le_vecNorm5 (v : Fin 5 → ℂ) (k : Fin 5) :
    ‖v k‖ ≤ vecNorm5 v := by
  have hle : ‖v k‖ ^ 2 ≤ ∑ j : Fin 5, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k)
  rw [← vecNorm5_sq] at hle
  nlinarith [norm_nonneg (v k), vecNorm5_nonneg v]

end VecNormAndHalfWeights

section Stage2Analysis

/-- Stage 2 exact action of `U(π, 0)^2` on `z₁ = (1/2, 1/2, -1/2, -1/2, 0)`. -/
private lemma case2_stage2_antisym_pow {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) (k₂ : ℕ) :
    let z₁ : Fin 5 → ℂ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2), 0]
    case2Search M (2 * m) m Real.pi 0 ^ (2 * k₂) *ᵥ z₁ = ((-1 : ℂ) ^ k₂) • z₁ := by
  dsimp only
  set z₁ : Fin 5 → ℂ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2), 0]
  set U₀ := case2Search M (2 * m) m Real.pi 0
  have hw := (case2_half_weights hM hm).1
  have hsq : U₀ ^ 2 *ᵥ z₁ = (-1 : ℂ) • z₁ := by
    rw [sq, ← Matrix.mulVec_mulVec]
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m z₁
    obtain ⟨g0, g1, g2, g3, g4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m (U₀ *ᵥ z₁)
    rw [← hw] at h1 h2 h4 g1 g2 g4
    have hu0 : (U₀ *ᵥ z₁) 0 = 1 / 2 := by rw [h0]; simp [z₁]
    have hu1 : (U₀ *ᵥ z₁) 1 = -(1 / 2) := by rw [h1]; simp [z₁]
    have hu2 : (U₀ *ᵥ z₁) 2 = 1 / 2 := by rw [h2]; simp [z₁]
    have hu3 : (U₀ *ᵥ z₁) 3 = -(1 / 2) := by rw [h3]; simp [z₁]
    have hu4 : (U₀ *ᵥ z₁) 4 = 0 := by rw [h4]; simp [z₁]
    ext i
    fin_cases i
    · change (U₀ *ᵥ (U₀ *ᵥ z₁)) 0 = -1 * z₁ 0; rw [g0, hu1]; simp [z₁]
    · change (U₀ *ᵥ (U₀ *ᵥ z₁)) 1 = -1 * z₁ 1; rw [g1, hu0, hu3, hu4]; simp [z₁]
    · change (U₀ *ᵥ (U₀ *ᵥ z₁)) 2 = -1 * z₁ 2; rw [g2, hu0, hu3, hu4]; simp [z₁]
    · change (U₀ *ᵥ (U₀ *ᵥ z₁)) 3 = -1 * z₁ 3; rw [g3, hu2]; simp [z₁]
    · change (U₀ *ᵥ (U₀ *ᵥ z₁)) 4 = -1 * z₁ 4; rw [g4, hu0, hu3, hu4]; simp [z₁]
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    rw [show 2 * (k₂ + 1) = 2 + 2 * k₂ by omega, pow_add, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, hsq, smul_smul, pow_succ]

private noncomputable def stage2Phi (M : ℕ) : ℝ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))

private noncomputable def stage2Mu (M : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 2 + stage2Phi M : ℝ) : ℂ))

private noncomputable def stage2F0 (M m : ℕ) : Fin 5 → ℂ :=
  ![(case2Wa M (2 * m) m : ℂ), (case2Wa M (2 * m) m : ℂ), (case2Wa M (2 * m) m : ℂ),
    (case2Wa M (2 * m) m : ℂ), (case2Wc M : ℂ)]

private noncomputable def stage2WP (M m : ℕ) : Fin 5 → ℂ :=
  ![1, stage2Mu M, stage2Mu M, 1,
    -4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * stage2Mu M / (1 + stage2Mu M)]

private noncomputable def stage2WM (M m : ℕ) : Fin 5 → ℂ :=
  ![1, star (stage2Mu M), star (stage2Mu M), 1,
    -4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * star (stage2Mu M) /
      (1 + star (stage2Mu M))]

private noncomputable def stage2C0 (M m : ℕ) : ℂ :=
  2 * (case2Wa M (2 * m) m : ℂ) / (1 + ((1 / ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ))

private noncomputable def stage2CP (M : ℕ) : ℂ :=
  (1 + star (stage2Mu M)) / (4 * (1 + ((1 / ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ)))

private noncomputable def stage2CM (M : ℕ) : ℂ :=
  (1 + stage2Mu M) / (4 * (1 + ((1 / ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ)))

/-- Exact symmetric eigendecomposition of `U(π, 0)` on `span{e_S, e_T, cc}` for `N = 2m, n = m`. -/
private lemma case2_stage2_sym_eig {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) :
    case2Search M (2 * m) m Real.pi 0 *ᵥ stage2F0 M m = stage2F0 M m ∧
    case2Search M (2 * m) m Real.pi 0 *ᵥ stage2WP M m = stage2Mu M • stage2WP M m ∧
    case2Search M (2 * m) m Real.pi 0 *ᵥ stage2WM M m = star (stage2Mu M) • stage2WM M m ∧
    (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] : Fin 5 → ℂ) =
      stage2C0 M m • stage2F0 M m + stage2CP M • stage2WP M m + stage2CM M • stage2WM M m ∧
    ‖1 + stage2Mu M‖ ^ 2 = 2 * case2Wc M ^ 2 := by
  dsimp only [stage2F0, stage2WP, stage2WM, stage2C0, stage2CP, stage2CM, stage2Mu, stage2Phi]
  set φ : ℝ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))
  set ψ : ℝ := Real.pi / 2 + φ
  set μ : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
  set a : ℂ := (case2Wa M (2 * m) m : ℂ)
  set c : ℂ := (case2Wc M : ℂ)
  set rr : ℂ := ((1 / ((M - 1 : ℕ) : ℝ) : ℝ) : ℂ)
  set f₀ : Fin 5 → ℂ := ![a, a, a, a, c]
  set wP : Fin 5 → ℂ := ![1, μ, μ, 1, -4 * a * c * μ / (1 + μ)]
  set wM : Fin 5 → ℂ := ![1, star μ, star μ, 1, -4 * a * c * star μ / (1 + star μ)]
  set c₀ : ℂ := 2 * a / (1 + rr)
  set cP : ℂ := (1 + star μ) / (4 * (1 + rr))
  set cM : ℂ := (1 + μ) / (4 * (1 + rr))
  set U₀ := case2Search M (2 * m) m Real.pi 0
  obtain ⟨hw_eq, _, h2a, _, hwc2', _⟩ := case2_half_weights hM hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1ge2 : (2 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
  have hr_lt1 : 1 / ((M - 1 : ℕ) : ℝ) < 1 := by rw [div_lt_one hM1pos]; linarith
  have hr_pos : 0 < 1 / ((M - 1 : ℕ) : ℝ) := by positivity
  have hφ_pos : 0 < φ := by
    dsimp only [φ]; rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) hr_pos hr_lt1.le
  have hφ_lt : φ < Real.pi / 2 := by
    dsimp only [φ]; rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) hr_lt1 le_rfl
  have hsin_φ : Real.sin φ = 1 / ((M - 1 : ℕ) : ℝ) := Real.sin_arcsin (by linarith) hr_lt1.le
  have hcos_ψ : Real.cos ψ = -(1 / ((M - 1 : ℕ) : ℝ)) := by
    dsimp only [ψ]; rw [add_comm, Real.cos_add_pi_div_two, hsin_φ]
  have hsin_ψ : Real.sin ψ = Real.cos φ := by
    dsimp only [ψ]; rw [add_comm, Real.sin_add_pi_div_two]
  have hμ_inv : star μ = Complex.exp (-Complex.I * (ψ : ℂ)) := by
    dsimp only [μ]; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hμ_mul : μ * star μ = 1 := by
    rw [hμ_inv]; dsimp only [μ]; rw [← Complex.exp_add]
    have : Complex.I * (ψ : ℂ) + -Complex.I * (ψ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hμ_add : μ + star μ = -2 * rr := by
    rw [hμ_inv]; dsimp only [μ, rr]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcos_ψ]
    push_cast; ring
  have h1μ_ne : 1 + μ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    dsimp only [μ] at him
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hsin_ψ] at him
    simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
      Complex.zero_im] at him
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
    linarith
  have h1μs_ne : 1 + star μ ≠ 0 := fun h0 ↦
    h1μ_ne (star_eq_zero.mp (by simpa [star_add, star_one] using h0))
  have ha2c : 2 * a ^ 2 = rr := by dsimp only [a, rr]; exact_mod_cast h2a
  have hc2c : c ^ 2 = 1 - rr := by dsimp only [c, rr]; exact_mod_cast hwc2'
  have h1rr_ne : 1 + rr ≠ 0 := by
    dsimp only [rr]
    have : (0 : ℝ) < 1 + 1 / ((M - 1 : ℕ) : ℝ) := by positivity
    exact_mod_cast this.ne'
  have hf₀_eig : U₀ *ᵥ f₀ = f₀ := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m f₀
    rw [← hw_eq] at h1 h2 h4
    have hs : a * f₀ 0 + a * f₀ 3 + c * f₀ 4 = 1 := by
      change a * a + a * a + c * c = 1
      linear_combination ha2c + hc2c
    ext i; fin_cases i
    · change (U₀ *ᵥ f₀) 0 = f₀ 0; rw [h0]; rfl
    · change (U₀ *ᵥ f₀) 1 = f₀ 1
      rw [h1]; change 2 * a * (a * f₀ 0 + a * f₀ 3 + c * f₀ 4) - f₀ 0 = f₀ 1
      rw [hs]; change 2 * a * 1 - a = a; ring
    · change (U₀ *ᵥ f₀) 2 = f₀ 2
      rw [h2]; change 2 * a * (a * f₀ 0 + a * f₀ 3 + c * f₀ 4) - f₀ 3 = f₀ 2
      rw [hs]; change 2 * a * 1 - a = a; ring
    · change (U₀ *ᵥ f₀) 3 = f₀ 3; rw [h3]; rfl
    · change (U₀ *ᵥ f₀) 4 = f₀ 4
      rw [h4]; change 2 * c * (a * f₀ 0 + a * f₀ 3 + c * f₀ 4) - f₀ 4 = f₀ 4
      rw [hs]; change 2 * c * 1 - c = c; ring
  have hwP_eig : U₀ *ᵥ wP = μ • wP := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m wP
    rw [← hw_eq] at h1 h2 h4
    have hμ2_rel : 1 + μ ^ 2 = -2 * rr * μ := by
      have : μ * (μ + star μ) = μ * (-2 * rr) := congrArg (μ * ·) hμ_add
      linear_combination this - hμ_mul
    have hs : a * wP 0 + a * wP 3 + c * wP 4 = -2 * a * μ := by
      change a * 1 + a * 1 + c * (-4 * a * c * μ / (1 + μ)) = -2 * a * μ
      field_simp [h1μ_ne]
      linear_combination -4 * a * μ * hc2c + 2 * a * hμ2_rel
    ext i; fin_cases i
    · change (U₀ *ᵥ wP) 0 = μ * wP 0; rw [h0]; change μ = μ * 1; ring
    · change (U₀ *ᵥ wP) 1 = μ * wP 1
      rw [h1]; change 2 * a * (a * wP 0 + a * wP 3 + c * wP 4) - wP 0 = μ * wP 1
      rw [hs]; change 2 * a * (-2 * a * μ) - 1 = μ * μ
      linear_combination -2 * μ * ha2c - hμ2_rel
    · change (U₀ *ᵥ wP) 2 = μ * wP 2
      rw [h2]; change 2 * a * (a * wP 0 + a * wP 3 + c * wP 4) - wP 3 = μ * wP 2
      rw [hs]; change 2 * a * (-2 * a * μ) - 1 = μ * μ
      linear_combination -2 * μ * ha2c - hμ2_rel
    · change (U₀ *ᵥ wP) 3 = μ * wP 3; rw [h3]; change μ = μ * 1; ring
    · change (U₀ *ᵥ wP) 4 = μ * wP 4
      rw [h4]; change 2 * c * (a * wP 0 + a * wP 3 + c * wP 4) - wP 4 = μ * wP 4
      rw [hs]
      change 2 * c * (-2 * a * μ) - (-4 * a * c * μ / (1 + μ)) = μ * (-4 * a * c * μ / (1 + μ))
      field_simp [h1μ_ne]; ring
  have hwM_eig : U₀ *ᵥ wM = star μ • wM := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m wM
    rw [← hw_eq] at h1 h2 h4
    have hμs2_rel : 1 + star μ ^ 2 = -2 * rr * star μ := by
      have : star μ * (μ + star μ) = star μ * (-2 * rr) := congrArg (star μ * ·) hμ_add
      linear_combination this - hμ_mul
    have hs : a * wM 0 + a * wM 3 + c * wM 4 = -2 * a * star μ := by
      change a * 1 + a * 1 + c * (-4 * a * c * star μ / (1 + star μ)) = -2 * a * star μ
      field_simp [h1μs_ne]
      linear_combination -4 * a * star μ * hc2c + 2 * a * hμs2_rel
    ext i; fin_cases i
    · change (U₀ *ᵥ wM) 0 = star μ * wM 0; rw [h0]; change star μ = star μ * 1; ring
    · change (U₀ *ᵥ wM) 1 = star μ * wM 1
      rw [h1]; change 2 * a * (a * wM 0 + a * wM 3 + c * wM 4) - wM 0 = star μ * wM 1
      rw [hs]; change 2 * a * (-2 * a * star μ) - 1 = star μ * star μ
      linear_combination -2 * star μ * ha2c - hμs2_rel
    · change (U₀ *ᵥ wM) 2 = star μ * wM 2
      rw [h2]; change 2 * a * (a * wM 0 + a * wM 3 + c * wM 4) - wM 3 = star μ * wM 2
      rw [hs]; change 2 * a * (-2 * a * star μ) - 1 = star μ * star μ
      linear_combination -2 * star μ * ha2c - hμs2_rel
    · change (U₀ *ᵥ wM) 3 = star μ * wM 3; rw [h3]; change star μ = star μ * 1; ring
    · change (U₀ *ᵥ wM) 4 = star μ * wM 4
      rw [h4]; change 2 * c * (a * wM 0 + a * wM 3 + c * wM 4) - wM 4 = star μ * wM 4
      rw [hs]
      change 2 * c * (-2 * a * star μ) - (-4 * a * c * star μ / (1 + star μ)) =
        star μ * (-4 * a * c * star μ / (1 + star μ))
      field_simp [h1μs_ne]; ring
  have he_sym_decomp : (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] : Fin 5 → ℂ) =
      c₀ • f₀ + cP • wP + cM • wM := by
    ext i; fin_cases i
    · change (1 / 2 : ℂ) = c₀ * a + cP * 1 + cM * 1
      dsimp only [c₀, cP, cM]; field_simp [h1rr_ne]
      linear_combination -8 * ha2c - 2 * hμ_add
    · change (1 / 2 : ℂ) = c₀ * a + cP * μ + cM * star μ
      dsimp only [c₀, cP, cM]; field_simp [h1rr_ne]
      linear_combination -8 * ha2c - 2 * hμ_add - 4 * hμ_mul
    · change (1 / 2 : ℂ) = c₀ * a + cP * μ + cM * star μ
      dsimp only [c₀, cP, cM]; field_simp [h1rr_ne]
      linear_combination -8 * ha2c - 2 * hμ_add - 4 * hμ_mul
    · change (1 / 2 : ℂ) = c₀ * a + cP * 1 + cM * 1
      dsimp only [c₀, cP, cM]; field_simp [h1rr_ne]
      linear_combination -8 * ha2c - 2 * hμ_add
    · change (0 : ℂ) = c₀ * c + cP * (-4 * a * c * μ / (1 + μ)) +
          cM * (-4 * a * c * star μ / (1 + star μ))
      have h1 : (1 + star μ) * μ = 1 + μ := by linear_combination hμ_mul
      have h2 : (1 + μ) * star μ = 1 + star μ := by linear_combination hμ_mul
      have ht1 : cP * (-4 * a * c * μ / (1 + μ)) = -(a * c) / (1 + rr) := by
        dsimp only [cP]; field_simp [h1rr_ne, h1μ_ne]; linear_combination -a * c * h1
      have ht2 : cM * (-4 * a * c * star μ / (1 + star μ)) = -(a * c) / (1 + rr) := by
        dsimp only [cM]; field_simp [h1rr_ne, h1μs_ne]; linear_combination -a * c * h2
      rw [ht1, ht2]; dsimp only [c₀]; ring
  have h1μ_norm_sq : ‖1 + μ‖ ^ 2 = 2 * case2Wc M ^ 2 := by
    dsimp only [μ]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (1 + ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I)).re = 1 + Real.cos ψ := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
    have him : (1 + ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I)).im = Real.sin ψ := by
      simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hcos_ψ]
    have hss := Real.sin_sq_add_cos_sq ψ
    rw [hcos_ψ] at hss
    linarith [hwc2']
  exact ⟨hf₀_eig, hwP_eig, hwM_eig, he_sym_decomp, h1μ_norm_sq⟩

private lemma case2_stage2_lam_bound {M : ℕ} (hM : 3 ≤ M) :
    let φ : ℝ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))
    let k₂ : ℕ := Nat.floor (Real.pi / (2 * φ))
    ‖Complex.exp (Complex.I * ((2 * φ * k₂ : ℝ) : ℂ)) + 1‖ ≤
      4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set φ : ℝ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))
  set k₂ : ℕ := Nat.floor (Real.pi / (2 * φ))
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1ge2 : (2 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
  have hr_lt1 : 1 / ((M - 1 : ℕ) : ℝ) < 1 := by rw [div_lt_one hM1pos]; linarith
  have hr_pos : 0 < 1 / ((M - 1 : ℕ) : ℝ) := by positivity
  have hφ_pos : 0 < φ := by
    dsimp only [φ]; rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) hr_pos hr_lt1.le
  have hφ_lt : φ < Real.pi / 2 := by
    dsimp only [φ]; rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) hr_lt1 le_rfl
  have hsin_φ : Real.sin φ = 1 / ((M - 1 : ℕ) : ℝ) := Real.sin_arcsin (by linarith) hr_lt1.le
  have hφ_le : φ ≤ 2 / ((M - 1 : ℕ) : ℝ) := by
    have hmul : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ_pos.le hφ_lt.le
    rw [hsin_φ] at hmul
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h1 : φ ≤ Real.pi / (2 * ((M - 1 : ℕ) : ℝ)) := by
      have h2φ : 2 * φ ≤ Real.pi / ((M - 1 : ℕ) : ℝ) := by
        have h' := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
        have hl : Real.pi * (2 / Real.pi * φ) = 2 * φ := by field_simp [Real.pi_pos.ne']
        have hr : Real.pi * (1 / ((M - 1 : ℕ) : ℝ)) = Real.pi / ((M - 1 : ℕ) : ℝ) := by ring
        linarith
      have hdiv2 : Real.pi / (2 * ((M - 1 : ℕ) : ℝ)) =
          (Real.pi / ((M - 1 : ℕ) : ℝ)) / 2 := by ring
      linarith
    calc φ ≤ Real.pi / (2 * ((M - 1 : ℕ) : ℝ)) := h1
      _ ≤ 4 / (2 * ((M - 1 : ℕ) : ℝ)) := div_le_div_of_nonneg_right hpi (by positivity)
      _ = 2 / ((M - 1 : ℕ) : ℝ) := by ring
  have hfl1 : Real.pi / (2 * φ) - 1 < (k₂ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.pi / (2 * φ)); linarith
  have hfl2 : (k₂ : ℝ) ≤ Real.pi / (2 * φ) :=
    Nat.floor_le (div_nonneg Real.pi_pos.le (by linarith))
  have hprod1 : Real.pi - 2 * φ < 2 * φ * (k₂ : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hfl1 (show 0 < 2 * φ by linarith)
    have hEq : 2 * φ * (Real.pi / (2 * φ) - 1) = Real.pi - 2 * φ := by
      field_simp [hφ_pos.ne']
    linarith
  have hprod2 : 2 * φ * (k₂ : ℝ) ≤ Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left hfl2 (show 0 ≤ 2 * φ by linarith)
    have hEq : 2 * φ * (Real.pi / (2 * φ)) = Real.pi := by field_simp [hφ_pos.ne']
    linarith
  have habs : |2 * φ * (k₂ : ℝ) - Real.pi| ≤ 2 * φ := by
    rw [abs_le]; constructor <;> linarith
  have hsqrt_le : 1 / ((M - 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hM1pos (Real.sqrt_pos.mpr hM1pos), one_mul, one_mul]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hM1pos.le]; linarith
    calc Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) *
          Real.sqrt ((M - 1 : ℕ) : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
      _ = ((M - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hM1pos.le
  calc ‖Complex.exp (Complex.I * ((2 * φ * k₂ : ℝ) : ℂ)) + 1‖
      ≤ |2 * φ * (k₂ : ℝ) - Real.pi| := norm_exp_I_add_one_le _
    _ ≤ 2 * φ := habs
    _ ≤ 2 * (2 / ((M - 1 : ℕ) : ℝ)) := by linarith
    _ = 4 * (1 / ((M - 1 : ℕ) : ℝ)) := by ring
    _ ≤ 4 * (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) := by linarith
    _ = 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring

private lemma case2_stage2_coeff_bounds {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) :
    ‖stage2C0 M m‖ * vecNorm5 (stage2F0 M m) ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
    ‖stage2CP M‖ * vecNorm5 (stage2WP M m) ≤ 1 ∧
    ‖stage2CM M‖ * vecNorm5 (stage2WM M m) ≤ 1 := by
  have h1μ_norm_sq := (case2_stage2_sym_eig hM hm).2.2.2.2
  obtain ⟨_, hwa2, h2a, hwc2, _, hsumW⟩ := case2_half_weights hM hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1ge2 : (2 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
  have hr_lt1 : 1 / ((M - 1 : ℕ) : ℝ) < 1 := by rw [div_lt_one hM1pos]; linarith
  have hnorm_f₀ : vecNorm5 (stage2F0 M m) ≤ Real.sqrt 2 := by
    rw [vecNorm5]; refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_five]
    change ‖(case2Wa M (2 * m) m : ℂ)‖ ^ 2 + ‖(case2Wa M (2 * m) m : ℂ)‖ ^ 2 +
      ‖(case2Wa M (2 * m) m : ℂ)‖ ^ 2 + ‖(case2Wa M (2 * m) m : ℂ)‖ ^ 2 +
      ‖(case2Wc M : ℂ)‖ ^ 2 ≤ 2
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [hsumW, h2a, hr_lt1]
  have hμ_norm : ‖stage2Mu M‖ = 1 := by
    dsimp only [stage2Mu]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hwP_norm : vecNorm5 (stage2WP M m) ≤ Real.sqrt 8 := by
    rw [vecNorm5]; refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_five]
    change ‖(1 : ℂ)‖ ^ 2 + ‖stage2Mu M‖ ^ 2 + ‖stage2Mu M‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 +
      ‖-4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * stage2Mu M / (1 + stage2Mu M)‖ ^ 2 ≤ 8
    rw [norm_one, one_pow, hμ_norm]
    have h4 : ‖-4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * stage2Mu M /
        (1 + stage2Mu M)‖ ^ 2 = 4 / ((M - 1 : ℕ) : ℝ) := by
      rw [norm_div, div_pow, norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, hμ_norm, mul_one,
        mul_pow, mul_pow, h1μ_norm_sq]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hwc_pos : 0 < case2Wc M ^ 2 := by
        rw [hwc2]; exact div_pos (Nat.cast_pos.mpr (by omega)) hM1pos
      have hwc_ne : case2Wc M ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by norm_num)] at hwc_pos; linarith
      rw [hwa2]; field_simp [hwc_ne, hM1pos.ne']; ring
    rw [h4]
    have h4le : 4 / ((M - 1 : ℕ) : ℝ) ≤ 4 := by rw [div_le_iff₀ hM1pos]; linarith
    linarith
  have hwM_norm : vecNorm5 (stage2WM M m) = vecNorm5 (stage2WP M m) := by
    unfold vecNorm5; congr 1
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have hst4 : stage2WM M m 4 = star (stage2WP M m 4) := by
      change -4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * star (stage2Mu M) /
          (1 + star (stage2Mu M)) =
        star (-4 * (case2Wa M (2 * m) m : ℂ) * (case2Wc M : ℂ) * stage2Mu M / (1 + stage2Mu M))
      simp [star_div₀, star_mul', star_add]
    have h4 : ‖stage2WM M m 4‖ ^ 2 = ‖stage2WP M m 4‖ ^ 2 := by rw [hst4, norm_star]
    change ‖(1 : ℂ)‖ ^ 2 + ‖star (stage2Mu M)‖ ^ 2 + ‖star (stage2Mu M)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 +
        ‖stage2WM M m 4‖ ^ 2 =
      ‖(1 : ℂ)‖ ^ 2 + ‖stage2Mu M‖ ^ 2 + ‖stage2Mu M‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 + ‖stage2WP M m 4‖ ^ 2
    rw [norm_star, h4]
  have hc₀_bound : ‖stage2C0 M m‖ * vecNorm5 (stage2F0 M m) ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hc₀_le : ‖stage2C0 M m‖ ≤ 2 * case2Wa M (2 * m) m := by
      dsimp only [stage2C0]
      rw [norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (case2Wa_nonneg _ _ _), ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_self (mul_nonneg (by norm_num) (case2Wa_nonneg _ _ _))
        (by linarith [show 0 < 1 / ((M - 1 : ℕ) : ℝ) by positivity])
    have hwa_eq : case2Wa M (2 * m) m * Real.sqrt 2 = 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hsq : (case2Wa M (2 * m) m * Real.sqrt 2) ^ 2 =
          (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, hwa2, Real.sq_sqrt (by norm_num), div_pow, one_pow, Real.sq_sqrt hM1pos.le]
        field_simp [hM1pos.ne']
      nlinarith only [hsq, mul_nonneg (case2Wa_nonneg M (2 * m) m) (Real.sqrt_nonneg 2),
        show 0 ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
    calc ‖stage2C0 M m‖ * vecNorm5 (stage2F0 M m)
        ≤ (2 * case2Wa M (2 * m) m) * Real.sqrt 2 :=
          mul_le_mul hc₀_le hnorm_f₀ (vecNorm5_nonneg _)
            (mul_nonneg (by norm_num) (case2Wa_nonneg _ _ _))
      _ = 2 * (case2Wa M (2 * m) m * Real.sqrt 2) := by ring
      _ = 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by rw [hwa_eq]; ring
  have hcP_le : ‖stage2CP M‖ * vecNorm5 (stage2WP M m) ≤ 1 := by
    have hcP_norm : ‖stage2CP M‖ ≤ Real.sqrt 2 / 4 := by
      dsimp only [stage2CP]
      rw [norm_div, norm_mul, norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hnum : ‖1 + star (stage2Mu M)‖ ≤ Real.sqrt 2 := by
        have h1 : ‖1 + star (stage2Mu M)‖ = ‖1 + stage2Mu M‖ := by
          have : 1 + star (stage2Mu M) = star (1 + stage2Mu M) := by simp
          rw [this, norm_star]
        rw [h1]
        have hwc1 : case2Wc M ^ 2 ≤ 1 := by
          rw [hwc2, div_le_one hM1pos]; exact_mod_cast (by omega : M - 2 ≤ M - 1)
        have hsq : ‖1 + stage2Mu M‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
          rw [h1μ_norm_sq, Real.sq_sqrt (by norm_num)]; linarith
        nlinarith only [hsq, norm_nonneg (1 + stage2Mu M), Real.sqrt_nonneg 2]
      calc ‖1 + star (stage2Mu M)‖ / (4 * (1 + 1 / ((M - 1 : ℕ) : ℝ)))
          ≤ Real.sqrt 2 / (4 * 1) :=
            div_le_div₀ (Real.sqrt_nonneg 2) hnum (by norm_num)
              (by linarith [show 0 < 1 / ((M - 1 : ℕ) : ℝ) by positivity])
        _ = Real.sqrt 2 / 4 := by ring
    calc ‖stage2CP M‖ * vecNorm5 (stage2WP M m)
        ≤ (Real.sqrt 2 / 4) * Real.sqrt 8 :=
          mul_le_mul hcP_norm hwP_norm (vecNorm5_nonneg _) (by positivity)
      _ = 1 := by
          rw [show (Real.sqrt 2 / 4) * Real.sqrt 8 = Real.sqrt 2 * Real.sqrt 8 / 4 by ring,
            ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
  have hcM_le : ‖stage2CM M‖ * vecNorm5 (stage2WM M m) ≤ 1 := by
    have hnorm_eq : ‖stage2CM M‖ = ‖stage2CP M‖ := by
      dsimp only [stage2CM, stage2CP]
      have : 1 + star (stage2Mu M) = star (1 + stage2Mu M) := by simp
      rw [norm_div, norm_div, this, norm_star]
    rw [hnorm_eq, hwM_norm]; exact hcP_le
  exact ⟨hc₀_bound, hcP_le, hcM_le⟩

/-- Stage 2 exact rotation bound on `v_ca_ac = (1/√2, 1/√2, 0, 0, 0)` after
`k₂ = ⌊π / (2 φ)⌋` double-steps of `U(π, 0)^2`, where `φ = arcsin(1 / (M - 1))`. -/
theorem case2_stage2_dist {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) :
    let φ : ℝ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))
    let k₂ : ℕ := Nat.floor (Real.pi / (2 * φ))
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let v_ca_ac : Fin 5 → ℂ := ![r2, r2, 0, 0, 0]
    let v_bc_cb : Fin 5 → ℂ := ![0, 0, r2, r2, 0]
    vecNorm5 (case2Search M (2 * m) m Real.pi 0 ^ (2 * k₂) *ᵥ v_ca_ac -
      (-((-1 : ℂ) ^ k₂)) • v_bc_cb) ≤ 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set k₂ : ℕ := Nat.floor (Real.pi / (2 * stage2Phi M))
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set v_ca_ac : Fin 5 → ℂ := ![r2, r2, 0, 0, 0]
  set v_bc_cb : Fin 5 → ℂ := ![0, 0, r2, r2, 0]
  set U₀ := case2Search M (2 * m) m Real.pi 0
  set e_sym : Fin 5 → ℂ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
  set z₁ : Fin 5 → ℂ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2), 0]
  obtain ⟨hf₀_eig, hwP_eig, hwM_eig, he_sym_decomp, _⟩ := case2_stage2_sym_eig hM hm
  obtain ⟨hc₀_norm, hcP_le, hcM_le⟩ := case2_stage2_coeff_bounds hM hm
  have hμ_sq : stage2Mu M ^ 2 = -Complex.exp (Complex.I * ((2 * stage2Phi M : ℝ) : ℂ)) := by
    dsimp only [stage2Mu]; rw [sq, ← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / 2 + stage2Phi M : ℝ) : ℂ) +
        Complex.I * ((Real.pi / 2 + stage2Phi M : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + Complex.I * ((2 * stage2Phi M : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hpow_eig : ∀ (v : Fin 5 → ℂ) (lam : ℂ), U₀ *ᵥ v = lam • v →
      ∀ t : ℕ, U₀ ^ t *ᵥ v = lam ^ t • v := fun v lam hv t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
        pow_succ]
  set lamP : ℂ := Complex.exp (Complex.I * ((2 * stage2Phi M * k₂ : ℝ) : ℂ))
  set lamM : ℂ := Complex.exp (-Complex.I * ((2 * stage2Phi M * k₂ : ℝ) : ℂ))
  have hlamP_star : star lamP = lamM := by
    dsimp only [lamP, lamM]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hμ_pow : stage2Mu M ^ (2 * k₂) = (-1 : ℂ) ^ k₂ * lamP := by
    rw [pow_mul, hμ_sq, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    congr 1; dsimp only [lamP]; congr 1; push_cast; ring
  have hμs_pow : (star (stage2Mu M)) ^ (2 * k₂) = (-1 : ℂ) ^ k₂ * lamM := by
    have h1 : (star (stage2Mu M)) ^ (2 * k₂) = star (stage2Mu M ^ (2 * k₂)) :=
      (star_pow (stage2Mu M) (2 * k₂)).symm
    rw [h1, hμ_pow, star_mul', star_pow, star_neg, star_one, hlamP_star, mul_comm]
  have he_sym_err :
      U₀ ^ (2 * k₂) *ᵥ e_sym - (-((-1 : ℂ) ^ k₂)) • e_sym =
        ((1 + (-1 : ℂ) ^ k₂) * stage2C0 M m) • stage2F0 M m +
        (((-1 : ℂ) ^ k₂ * (lamP + 1)) * stage2CP M) • stage2WP M m +
        (((-1 : ℂ) ^ k₂ * (lamM + 1)) * stage2CM M) • stage2WM M m := by
    conv_lhs => rw [show e_sym = stage2C0 M m • stage2F0 M m + stage2CP M • stage2WP M m +
        stage2CM M • stage2WM M m from he_sym_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hpow_eig (stage2F0 M m) 1 (by simpa using hf₀_eig), one_pow,
      hpow_eig (stage2WP M m) (stage2Mu M) hwP_eig,
      hpow_eig (stage2WM M m) (star (stage2Mu M)) hwM_eig, hμ_pow, hμs_pow]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv_ca : v_ca_ac = r2 • (z₁ + e_sym) := by
    ext i; fin_cases i <;> simp [v_ca_ac, z₁, e_sym] <;> ring
  have hv_bc : v_bc_cb = r2 • (e_sym - z₁) := by
    ext i; fin_cases i <;> simp [v_bc_cb, z₁, e_sym] <;> ring
  have hdiff_eq :
      U₀ ^ (2 * k₂) *ᵥ v_ca_ac - (-((-1 : ℂ) ^ k₂)) • v_bc_cb =
        r2 • (U₀ ^ (2 * k₂) *ᵥ e_sym - (-((-1 : ℂ) ^ k₂)) • e_sym) := by
    rw [hv_ca, hv_bc, Matrix.mulVec_smul, Matrix.mulVec_add, case2_stage2_antisym_pow hM hm k₂]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlamP_add : ‖lamP + 1‖ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
    case2_stage2_lam_bound hM
  have hlamM_add : ‖lamM + 1‖ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hst : lamM + 1 = star (lamP + 1) := by rw [star_add, star_one, hlamP_star]
    rw [hst, norm_star]; exact hlamP_add
  have hc₀_bound : ‖(1 + (-1 : ℂ) ^ k₂) * stage2C0 M m‖ * vecNorm5 (stage2F0 M m) ≤
      4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have h1 : ‖(1 : ℂ) + (-1 : ℂ) ^ k₂‖ ≤ 2 := by
      calc ‖(1 : ℂ) + (-1 : ℂ) ^ k₂‖ ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ k₂‖ := norm_add_le _ _
        _ = 2 := by simp; norm_num
    rw [norm_mul, mul_assoc]
    calc ‖(1 : ℂ) + (-1 : ℂ) ^ k₂‖ * (‖stage2C0 M m‖ * vecNorm5 (stage2F0 M m))
        ≤ 2 * (2 / Real.sqrt ((M - 1 : ℕ) : ℝ)) :=
          mul_le_mul h1 hc₀_norm (mul_nonneg (norm_nonneg _) (vecNorm5_nonneg _)) (by norm_num)
      _ = 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  have herr_bound : vecNorm5 (U₀ ^ (2 * k₂) *ᵥ e_sym - (-((-1 : ℂ) ^ k₂)) • e_sym) ≤
      12 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [he_sym_err]
    have h1 := vecNorm5_add_le
      (((1 + (-1 : ℂ) ^ k₂) * stage2C0 M m) • stage2F0 M m +
        (((-1 : ℂ) ^ k₂ * (lamP + 1)) * stage2CP M) • stage2WP M m)
      ((((-1 : ℂ) ^ k₂ * (lamM + 1)) * stage2CM M) • stage2WM M m)
    have h2 := vecNorm5_add_le
      (((1 + (-1 : ℂ) ^ k₂) * stage2C0 M m) • stage2F0 M m)
      ((((-1 : ℂ) ^ k₂ * (lamP + 1)) * stage2CP M) • stage2WP M m)
    rw [vecNorm5_smul] at h1
    rw [vecNorm5_smul, vecNorm5_smul] at h2
    have hneg1 : ‖(-1 : ℂ) ^ k₂‖ = 1 := by simp
    have htP : ‖(-1 : ℂ) ^ k₂ * (lamP + 1) * stage2CP M‖ * vecNorm5 (stage2WP M m) ≤
        4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [norm_mul, norm_mul, hneg1, one_mul, mul_assoc]
      calc ‖lamP + 1‖ * (‖stage2CP M‖ * vecNorm5 (stage2WP M m)) ≤ ‖lamP + 1‖ * 1 :=
            mul_le_mul_of_nonneg_left hcP_le (norm_nonneg _)
        _ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith
    have htM : ‖(-1 : ℂ) ^ k₂ * (lamM + 1) * stage2CM M‖ * vecNorm5 (stage2WM M m) ≤
        4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [norm_mul, norm_mul, hneg1, one_mul, mul_assoc]
      calc ‖lamM + 1‖ * (‖stage2CM M‖ * vecNorm5 (stage2WM M m)) ≤ ‖lamM + 1‖ * 1 :=
            mul_le_mul_of_nonneg_left hcM_le (norm_nonneg _)
        _ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith
    have h12 : 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) +
        4 / Real.sqrt ((M - 1 : ℕ) : ℝ) = 12 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    linarith
  change vecNorm5 (U₀ ^ (2 * k₂) *ᵥ v_ca_ac - (-((-1 : ℂ) ^ k₂)) • v_bc_cb) ≤
    10 / Real.sqrt ((M - 1 : ℕ) : ℝ)
  rw [hdiff_eq, vecNorm5_smul]
  have hr2_le' : ‖r2‖ ≤ 5 / 6 := by
    dsimp only [r2]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h65 : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  calc ‖r2‖ * vecNorm5 (U₀ ^ (2 * k₂) *ᵥ e_sym - (-((-1 : ℂ) ^ k₂)) • e_sym)
      ≤ (5 / 6) * (12 / Real.sqrt ((M - 1 : ℕ) : ℝ)) :=
        mul_le_mul hr2_le' herr_bound (vecNorm5_nonneg _) (by norm_num)
    _ = 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring

end Stage2Analysis

end Papers.arxiv_2410_04924

end
