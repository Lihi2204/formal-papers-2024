module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_12649.Majorana
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Sensitive and Phase-Insensitive Unitary Distances and Low's Lemmas

This module formalizes the unitary distance metrics `D⁺` and `D` (`main.tex:180-190`), Low's
Lemmas 18 and 17 adapted to Majorana operators (`main.tex:432-457`), and two sharp algebraic bounds
used in learning Gaussian operations and the Matchgate Hierarchy:

1. The exact Majorana–Fourier inequality `2 D(U₁, U₂)^2 ≤ ∑_μ D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†)^2`,
   yielding both `D(U₁, U₂) ≤ √n · max_μ D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†)` and the deterministic bound
   `D(M_Q, M_{Q'}) ≤ (1/2) ‖Q - Q'‖_F` for all orthogonal `Q, Q' ∈ O(2n)`.
2. The trace-squared phase recovery lemma: for Hermitian unitary `M` and unitary `M''` with
   `D(M, M'') ≤ δ ≤ 1/2`, there is an explicit phase `u(M'') ∈ U(1)` computable from `Tr((M'')^2)`
   and a sign `α ∈ {±1}` such that `D⁺(α M, u(M'') M'') ≤ √2 δ`.

## Main definitions

* `Papers.arxiv_2407_12649.hsNorm`: Hilbert–Schmidt (Frobenius) norm `‖A‖₂ = √Tr(A† A)`.
* `Papers.arxiv_2407_12649.distPlus`: phase-sensitive distance `D⁺(U₁, U₂)`.
* `Papers.arxiv_2407_12649.distPhaseInsens`: phase-insensitive distance `D(U₁, U₂)`.
* `Papers.arxiv_2407_12649.phaseFix`: explicit unit-modulus phase estimator from `Tr((M'')^2)`.

## Main results

* `distPlus_eq_sqrt_one_sub_re_trace`, `distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace`: exact
  trace formulas (`main.tex:183,186`).
* `distPhaseInsens_eq_zero_iff`, `distPhaseInsens_triangle`, `distPhaseInsens_mul_left_unitary`:
  phase-insensitive pseudometric properties (`main.tex:189`).
* `lemma_low18_majoranaMonomial_distPlus`: Lemma 2 / Low Lemma 18 (`main.tex:432-444`).
* `lemma_low17_distPhaseInsens_le`: Lemma 3 / Low Lemma 17 (`lem:D_bound`, `main.tex:445-457`).
* `two_mul_distPhaseInsens_sq_le_sum_distPlus_sq` and
  `distPhaseInsens_le_half_frobenius_of_conj_majorana`: sharp Majorana–Fourier bounds.
* `phase_recovery_of_isHermitian_unitary`: trace-squared phase recovery bound.
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset
open scoped Kronecker

private theorem unitaryGroup_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  rwa [Matrix.star_eq_conjTranspose] at h

private theorem unitaryGroup_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hU
  rwa [Matrix.star_eq_conjTranspose] at h

private theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitaryGroup_conjTranspose_mul hU

private theorem smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : ‖c‖ = 1) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    c • U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj', hc,
      Complex.ofReal_one, one_pow, one_smul]
  exact unitaryGroup_mul_conjTranspose hU

private theorem two_re_sq_eq (q : ℂ) : 2 * q.re ^ 2 = ‖q‖ ^ 2 + (q ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two q, Complex.mul_re]
  ring

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖A‖₂² = ∑_{x,y} |A_{x,y}|²`. -/
noncomputable def hsNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ x : ι, ∑ y : ι, ‖A x y‖ ^ 2

/-- Hilbert–Schmidt (Frobenius) norm `‖A‖₂ = √(∑_{x,y} |A_{x,y}|²)` (`main.tex:188`). -/
noncomputable def hsNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

theorem hsNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

@[simp] theorem hsNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNorm A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

/-- `hsNorm A` equals the `EuclideanSpace` norm of the flattened matrix `A`. -/
theorem hsNorm_eq_euclideanNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNorm A = ‖(WithLp.toLp 2 (Function.uncurry A) : EuclideanSpace ℂ (ι × ι))‖ := by
  rw [← sq_eq_sq₀ (hsNorm_nonneg A) (norm_nonneg _), hsNorm_sq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
  rfl

/-- Trace characterization of the squared Hilbert–Schmidt norm: `Tr(A† A) = ‖A‖₂²`
(`main.tex:188`). -/
theorem trace_conjTranspose_mul_self_eq_hsNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    Matrix.trace (Aᴴ * A) = (hsNormSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hsNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem hsNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  simp only [hsNorm_eq_euclideanNorm]
  exact norm_add_le (WithLp.toLp 2 (Function.uncurry A)) (WithLp.toLp 2 (Function.uncurry B))

/-- Negation invariance of `hsNorm`. -/
theorem hsNorm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : hsNorm (-A) = hsNorm A := by
  simp only [hsNorm, hsNormSq, Matrix.neg_apply, norm_neg]

/-- Subtraction symmetry of `hsNorm`. -/
theorem hsNorm_sub_comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A - B) = hsNorm (B - A) := by
  rw [← neg_sub B A, hsNorm_neg]

/-- `hsNorm A = 0` iff `A = 0`. -/
theorem hsNorm_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm_eq_euclideanNorm, norm_eq_zero]
  constructor
  · intro h
    ext x y
    have hxy := congr_fun (congr_arg WithLp.ofLp h) (x, y)
    simpa [Function.uncurry] using hxy
  · intro h
    subst h
    ext ⟨x, y⟩
    simp [Function.uncurry]

/-- Left unitary invariance of `hsNorm`. -/
theorem hsNorm_mul_left_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsNorm (U * A) = hsNorm A := by
  have hU' := unitaryGroup_conjTranspose_mul hU
  have htr : Matrix.trace ((U * A)ᴴ * (U * A)) = Matrix.trace (Aᴴ * A) := by
    rw [Matrix.conjTranspose_mul]
    calc
      Matrix.trace (Aᴴ * Uᴴ * (U * A)) = Matrix.trace (Aᴴ * (Uᴴ * U) * A) := by
        simp only [mul_assoc]
      _ = Matrix.trace (Aᴴ * A) := by rw [hU', mul_one]
  rw [trace_conjTranspose_mul_self_eq_hsNormSq, trace_conjTranspose_mul_self_eq_hsNormSq] at htr
  have hsq : hsNormSq (U * A) = hsNormSq A := Complex.ofReal_injective htr
  rw [hsNorm, hsNorm, hsq]

/-- Right unitary invariance of `hsNorm`. -/
theorem hsNorm_mul_right_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsNorm (A * U) = hsNorm A := by
  have hU' := unitaryGroup_mul_conjTranspose hU
  have htr : Matrix.trace ((A * U)ᴴ * (A * U)) = Matrix.trace (Aᴴ * A) := by
    rw [Matrix.conjTranspose_mul, Matrix.trace_mul_cycle]
    calc
      Matrix.trace (A * U * Uᴴ * Aᴴ) = Matrix.trace (A * (U * Uᴴ) * Aᴴ) := by
        simp only [mul_assoc]
      _ = Matrix.trace (A * Aᴴ) := by rw [hU', mul_one]
      _ = Matrix.trace (Aᴴ * A) := Matrix.trace_mul_comm A Aᴴ
  rw [trace_conjTranspose_mul_self_eq_hsNormSq, trace_conjTranspose_mul_self_eq_hsNormSq] at htr
  have hsq : hsNormSq (A * U) = hsNormSq A := Complex.ofReal_injective htr
  rw [hsNorm, hsNorm, hsq]

/-- Phase-sensitive distance `D⁺(U₁, U₂) = (1 / √(2 d)) ‖U₁ - U₂‖₂` (`main.tex:181-183`). -/
noncomputable def distPlus {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  hsNorm (U₁ - U₂) / Real.sqrt (2 * (2 ^ n : ℝ))

theorem distPlus_nonneg {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ distPlus U₁ U₂ :=
  div_nonneg (hsNorm_nonneg _) (Real.sqrt_nonneg _)

/-- Entrywise Frobenius sum formula for `D⁺(U₁, U₂)²`. -/
theorem distPlus_sq_eq_sum_div {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus U₁ U₂ ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ‖(U₁ - U₂) x y‖ ^ 2) / (2 * (2 ^ n : ℝ)) := by
  rw [distPlus, div_pow, hsNorm_sq, Real.sq_sqrt (by positivity), hsNormSq]

@[simp] theorem distPlus_self {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus U U = 0 := by
  simp [distPlus, hsNorm_eq_zero_iff]

theorem distPlus_symm {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus U₁ U₂ = distPlus U₂ U₁ := by
  simp [distPlus, hsNorm_sub_comm]

theorem distPlus_triangle {n : ℕ} (U₁ U₂ U₃ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus U₁ U₃ ≤ distPlus U₁ U₂ + distPlus U₂ U₃ := by
  rw [distPlus, distPlus, distPlus, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hsub : U₁ - U₃ = (U₁ - U₂) + (U₂ - U₃) := by abel
  rw [hsub]
  exact hsNorm_add_le _ _

theorem distPlus_eq_zero_iff {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus U₁ U₂ = 0 ↔ U₁ = U₂ := by
  have hpos : (0 : ℝ) < Real.sqrt (2 * (2 ^ n : ℝ)) := by positivity
  rw [distPlus, div_eq_zero_iff, hsNorm_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => h.resolve_right (ne_of_gt hpos), fun h => Or.inl h⟩

theorem distPlus_mul_left_unitary {n : ℕ} {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus (V * U₁) (V * U₂) = distPlus U₁ U₂ := by
  rw [distPlus, distPlus, ← Matrix.mul_sub, hsNorm_mul_left_unitary hV]

theorem distPlus_mul_right_unitary {n : ℕ} {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPlus (U₁ * V) (U₂ * V) = distPlus U₁ U₂ := by
  rw [distPlus, distPlus, ← Matrix.sub_mul, hsNorm_mul_right_unitary hV]

/-- Subadditivity of `D⁺` under unitary multiplication. -/
theorem distPlus_mul_le {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA₁ : A₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hB₂ : B₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPlus (A₁ * A₂) (B₁ * B₂) ≤ distPlus A₁ B₁ + distPlus A₂ B₂ := by
  calc
    distPlus (A₁ * A₂) (B₁ * B₂)
        ≤ distPlus (A₁ * A₂) (A₁ * B₂) + distPlus (A₁ * B₂) (B₁ * B₂) :=
          distPlus_triangle _ _ _
    _ = distPlus A₂ B₂ + distPlus A₁ B₁ := by
          rw [distPlus_mul_left_unitary hA₁, distPlus_mul_right_unitary hB₂]
    _ = distPlus A₁ B₁ + distPlus A₂ B₂ := add_comm _ _

/-- Squared trace identity for `D⁺`: `D⁺(U₁, U₂)² = 1 - Re(2^{-n} Tr(U₁† U₂))`
(`main.tex:183`). -/
theorem distPlus_sq_eq_one_sub_re_trace {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPlus U₁ U₂ ^ 2 = 1 - ((2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)).re := by
  have hd_pos : (0 : ℝ) < 2 ^ n := by positivity
  rw [distPlus, div_pow, hsNorm_sq, Real.sq_sqrt (by positivity)]
  have h1 := unitaryGroup_conjTranspose_mul hU₁
  have h2 := unitaryGroup_conjTranspose_mul hU₂
  have htr : Matrix.trace ((U₁ - U₂)ᴴ * (U₁ - U₂)) =
      (2 * (2 ^ n : ℂ)) - Matrix.trace (U₁ᴴ * U₂) - star (Matrix.trace (U₁ᴴ * U₂)) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2]
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hconj : Matrix.trace (U₂ᴴ * U₁) = star (Matrix.trace (U₁ᴴ * U₂)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
    rw [hconj]
    ring
  rw [trace_conjTranspose_mul_self_eq_hsNormSq] at htr
  have hre : hsNormSq (U₁ - U₂) =
      2 * (2 ^ n : ℝ) - 2 * (Matrix.trace (U₁ᴴ * U₂)).re := by
    have := congr_arg Complex.re htr
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.star_def, Complex.conj_re] at this
    have hpow_re : ((2 ^ n : ℂ)).re = (2 ^ n : ℝ) := by norm_cast
    rw [hpow_re] at this
    linarith
  rw [hre]
  have hdiv_re : ((2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)).re =
      (Matrix.trace (U₁ᴴ * U₂)).re / (2 ^ n : ℝ) := by
    have hinv : (2 ^ n : ℂ)⁻¹ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hinv, Complex.re_ofReal_mul, div_eq_inv_mul]
  rw [hdiv_re]
  field_simp [ne_of_gt hd_pos]

/-- Exact trace formula `D⁺(U₁, U₂) = √(1 - Re(2^{-n} Tr(U₁† U₂)))` (`main.tex:183`). -/
theorem distPlus_eq_sqrt_one_sub_re_trace {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPlus U₁ U₂ = Real.sqrt (1 - ((2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)).re) := by
  rw [← distPlus_sq_eq_one_sub_re_trace hU₁ hU₂, Real.sqrt_sq (distPlus_nonneg U₁ U₂)]

/-- Phase-insensitive distance
`D(U₁, U₂) = (1 / √(2 d²)) ‖U₁ ⊗ U₁* - U₂ ⊗ U₂*‖₂` (`main.tex:185-186`). -/
noncomputable def distPhaseInsens {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  hsNorm (U₁ ⊗ₖ U₁.map star - U₂ ⊗ₖ U₂.map star) / Real.sqrt (2 * (2 ^ n : ℝ) ^ 2)

theorem distPhaseInsens_nonneg {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    0 ≤ distPhaseInsens U₁ U₂ :=
  div_nonneg (hsNorm_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem distPhaseInsens_self {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPhaseInsens U U = 0 := by
  simp [distPhaseInsens, hsNorm_eq_zero_iff]

theorem distPhaseInsens_symm {n : ℕ} (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ = distPhaseInsens U₂ U₁ := by
  simp [distPhaseInsens, hsNorm_sub_comm]

/-- Triangle inequality for the phase-insensitive distance `D` (`main.tex:189`). -/
theorem distPhaseInsens_triangle {n : ℕ} (U₁ U₂ U₃ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₃ ≤ distPhaseInsens U₁ U₂ + distPhaseInsens U₂ U₃ := by
  rw [distPhaseInsens, distPhaseInsens, distPhaseInsens, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hsub :
      U₁ ⊗ₖ U₁.map star - U₃ ⊗ₖ U₃.map star =
        (U₁ ⊗ₖ U₁.map star - U₂ ⊗ₖ U₂.map star) +
        (U₂ ⊗ₖ U₂.map star - U₃ ⊗ₖ U₃.map star) := by abel
  rw [hsub]
  exact hsNorm_add_le _ _

/-- Global phase invariance of `D`: `D(c U₁, U₂) = D(U₁, U₂)` for `‖c‖ = 1`. -/
theorem distPhaseInsens_smul_left {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPhaseInsens (c • U₁) U₂ = distPhaseInsens U₁ U₂ := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  have hkron : (c • U₁) ⊗ₖ (c • U₁).map star = U₁ ⊗ₖ U₁.map star := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_mul']
    calc
      c * U₁ i₁ j₁ * (star c * star (U₁ i₂ j₂))
          = (c * star c) * (U₁ i₁ j₁ * star (U₁ i₂ j₂)) := by ring
      _ = U₁ i₁ j₁ * star (U₁ i₂ j₂) := by rw [hcc, one_mul]
  rw [distPhaseInsens, distPhaseInsens, hkron]

theorem distPhaseInsens_smul_right {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ (c • U₂) = distPhaseInsens U₁ U₂ := by
  rw [distPhaseInsens_symm, distPhaseInsens_smul_left hc, distPhaseInsens_symm]

private theorem trace_kronecker_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Entrywise complex conjugation preserves the unitary group `U(ι)`. -/
theorem map_star_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.map star ∈ Matrix.unitaryGroup ι ℂ := by
  have hU' := unitaryGroup_conjTranspose_mul hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have h := congr_arg star (congr_fun (congr_fun hU' i) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_sum,
    star_mul', star_star, Matrix.map_apply] at h ⊢
  have h1 : star (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
    split_ifs <;> simp
  rw [h1] at h
  rw [← h]

/-- Squared trace identity for `D`: `D(U₁, U₂)² = 1 - |2^{-n} Tr(U₁† U₂)|²` (`main.tex:186`). -/
theorem distPhaseInsens_sq_eq_one_sub_norm_sq_trace {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ ^ 2 = 1 - ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < 2 ^ n := by positivity
  rw [distPhaseInsens, div_pow, hsNorm_sq, Real.sq_sqrt (by positivity)]
  set A₁ := U₁ ⊗ₖ U₁.map star
  set A₂ := U₂ ⊗ₖ U₂.map star
  have hA₁ : A₁ᴴ * A₁ = 1 := by
    have h1 := unitaryGroup_conjTranspose_mul hU₁
    have h1s := unitaryGroup_conjTranspose_mul (map_star_mem_unitaryGroup hU₁)
    dsimp only [A₁]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, h1s,
        Matrix.one_kronecker_one]
  have hA₂ : A₂ᴴ * A₂ = 1 := by
    have h2 := unitaryGroup_conjTranspose_mul hU₂
    have h2s := unitaryGroup_conjTranspose_mul (map_star_mem_unitaryGroup hU₂)
    dsimp only [A₂]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h2, h2s,
        Matrix.one_kronecker_one]
  have htr12 : Matrix.trace (A₁ᴴ * A₂) = ((‖Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [A₁, A₂]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, trace_kronecker_eq]
    have hstar : Matrix.trace ((U₁.map star)ᴴ * U₂.map star) = star (Matrix.trace (U₁ᴴ * U₂)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, star_sum, star_mul', star_star]
    rw [hstar, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have htr21 : Matrix.trace (A₂ᴴ * A₁) = ((‖Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 : ℝ) : ℂ) := by
    have hc : star (Matrix.trace (A₁ᴴ * A₂)) = Matrix.trace (A₂ᴴ * A₁) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
    rw [← hc, htr12]
    simp
  have htr : Matrix.trace ((A₁ - A₂)ᴴ * (A₁ - A₂)) =
      (2 * ((2 ^ n : ℝ) ^ 2 : ℂ)) - 2 * ((‖Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA₁, hA₂]
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, htr12, htr21]
    push_cast
    ring
  rw [trace_conjTranspose_mul_self_eq_hsNormSq] at htr
  have hsq : hsNormSq (A₁ - A₂) =
      2 * (2 ^ n : ℝ) ^ 2 - 2 * ‖Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 := by
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub, Complex.ofReal_mul] using htr)
  rw [hsq]
  have hnorm : ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 =
      ‖Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 / (2 ^ n : ℝ) ^ 2 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow, div_eq_inv_mul]
  rw [hnorm]
  field_simp [ne_of_gt hd_pos]

/-- Exact trace formula `D(U₁, U₂) = √(1 - |2^{-n} Tr(U₁† U₂)|²)` (`main.tex:186`). -/
theorem distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ = Real.sqrt (1 - ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2) := by
  rw [← distPhaseInsens_sq_eq_one_sub_norm_sq_trace hU₁ hU₂,
      Real.sqrt_sq (distPhaseInsens_nonneg U₁ U₂)]

/-- `D(U₁, U₂) ≤ 1` for all unitaries `U₁, U₂`. -/
theorem distPhaseInsens_le_one {n : ℕ} {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ ≤ 1 := by
  rw [distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace hU₁ hU₂]
  have hle : 1 - ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖]
  calc
    Real.sqrt (1 - ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt hle
    _ = 1 := Real.sqrt_one

/-- Left unitary invariance of `D` (`main.tex:189`). -/
theorem distPhaseInsens_mul_left_unitary {n : ℕ}
    {V U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens (V * U₁) (V * U₂) = distPhaseInsens U₁ U₂ := by
  rw [distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace (mul_mem hV hU₁) (mul_mem hV hU₂),
      distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace hU₁ hU₂, Matrix.conjTranspose_mul]
  have hVV := unitaryGroup_conjTranspose_mul hV
  have hmul : U₁ᴴ * Vᴴ * (V * U₂) = U₁ᴴ * U₂ := by
    calc
      U₁ᴴ * Vᴴ * (V * U₂) = U₁ᴴ * (Vᴴ * V) * U₂ := by simp only [mul_assoc]
      _ = U₁ᴴ * U₂ := by rw [hVV, mul_one]
  rw [hmul]

/-- Right unitary invariance of `D` (`main.tex:189`). -/
theorem distPhaseInsens_mul_right_unitary {n : ℕ}
    {V U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens (U₁ * V) (U₂ * V) = distPhaseInsens U₁ U₂ := by
  rw [distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace (mul_mem hU₁ hV) (mul_mem hU₂ hV),
      distPhaseInsens_eq_sqrt_one_sub_norm_sq_trace hU₁ hU₂, Matrix.conjTranspose_mul]
  have hVV := unitaryGroup_mul_conjTranspose hV
  have htr : Matrix.trace (Vᴴ * U₁ᴴ * (U₂ * V)) = Matrix.trace (U₁ᴴ * U₂) := by
    rw [Matrix.trace_mul_cycle]
    calc
      Matrix.trace (U₂ * V * Vᴴ * U₁ᴴ) = Matrix.trace (U₂ * (V * Vᴴ) * U₁ᴴ) := by
        simp only [mul_assoc]
      _ = Matrix.trace (U₂ * U₁ᴴ) := by rw [hVV, mul_one]
      _ = Matrix.trace (U₁ᴴ * U₂) := Matrix.trace_mul_comm U₂ U₁ᴴ
  rw [htr]

/-- `D(U₁, U₂) = 0` iff `U₁ = c U₂` for some global phase `‖c‖ = 1` (`main.tex:189`). -/
theorem distPhaseInsens_eq_zero_iff {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ U₁ = c • U₂ := by
  constructor
  · intro h0
    have hsq := distPhaseInsens_sq_eq_one_sub_norm_sq_trace hU₁ hU₂
    rw [h0, zero_pow two_ne_zero] at hsq
    set c : ℂ := star ((2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂))
    have hc_norm : ‖c‖ = 1 := by
      have hnorm_sq : ‖c‖ ^ 2 = 1 := by
        dsimp only [c]
        rw [norm_star]
        linarith
      nlinarith [norm_nonneg c]
    refine ⟨c, hc_norm, ?_⟩
    have hcU₂ := smul_mem_unitaryGroup hc_norm hU₂
    have hdp : distPlus U₁ (c • U₂) ^ 2 = 0 := by
      rw [distPlus_sq_eq_one_sub_re_trace hU₁ hcU₂, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, mul_left_comm]
      have hprod : ((2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)) * c =
          ((‖(2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂)‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [c]
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_comm c, hprod, Complex.ofReal_re]
      linarith
    have hdp0 : distPlus U₁ (c • U₂) = 0 := by nlinarith [distPlus_nonneg U₁ (c • U₂)]
    exact (distPlus_eq_zero_iff U₁ (c • U₂)).mp hdp0
  · rintro ⟨c, hc, rfl⟩
    rw [distPhaseInsens_smul_left hc, distPhaseInsens_self]

/-- **Lemma 2** (Lemma 18 of Low 2009, `main.tex:432-444`):
if `D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†) ≤ δ` for all `μ : Fin (2 * n)`, then for every `S ⊆ [2n]`,
`D⁺(U₁ γ_S U₁†, U₂ γ_S U₂†) ≤ 2n δ`. -/
theorem lemma_low18_majoranaMonomial_distPlus {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {δ : ℝ}
    (hδ : ∀ μ : Fin (2 * n),
      distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ≤ δ)
    (S : Finset (Fin (2 * n))) :
    distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ≤
      (2 * n : ℝ) * δ := by
  have hU₁U₁ := unitaryGroup_conjTranspose_mul hU₁
  have hU₂U₂ := unitaryGroup_conjTranspose_mul hU₂
  have hU₁' := conjTranspose_mem_unitaryGroup hU₁
  have hU₂' := conjTranspose_mem_unitaryGroup hU₂
  have hlist : ∀ (L : List (Fin (2 * n))),
      distPlus (U₁ * majoranaListProd L * U₁ᴴ) (U₂ * majoranaListProd L * U₂ᴴ) ≤
        (L.length : ℝ) * δ := by
    intro L
    induction L with
    | nil =>
      simp only [majoranaListProd_nil, mul_one, unitaryGroup_mul_conjTranspose hU₁,
        unitaryGroup_mul_conjTranspose hU₂, distPlus_self, List.length_nil, Nat.cast_zero,
        zero_mul, le_refl]
    | cons μ L ih =>
      have h1 : U₁ * majoranaListProd (μ :: L) * U₁ᴴ =
          (U₁ * majorana μ * U₁ᴴ) * (U₁ * majoranaListProd L * U₁ᴴ) := by
        rw [majoranaListProd_cons]
        calc
          U₁ * (majorana μ * majoranaListProd L) * U₁ᴴ
              = U₁ * majorana μ * (U₁ᴴ * U₁) * majoranaListProd L * U₁ᴴ := by
                rw [hU₁U₁]; simp only [mul_assoc, mul_one]
          _ = (U₁ * majorana μ * U₁ᴴ) * (U₁ * majoranaListProd L * U₁ᴴ) := by simp only [mul_assoc]
      have h2 : U₂ * majoranaListProd (μ :: L) * U₂ᴴ =
          (U₂ * majorana μ * U₂ᴴ) * (U₂ * majoranaListProd L * U₂ᴴ) := by
        rw [majoranaListProd_cons]
        calc
          U₂ * (majorana μ * majoranaListProd L) * U₂ᴴ
              = U₂ * majorana μ * (U₂ᴴ * U₂) * majoranaListProd L * U₂ᴴ := by
                rw [hU₂U₂]; simp only [mul_assoc, mul_one]
          _ = (U₂ * majorana μ * U₂ᴴ) * (U₂ * majoranaListProd L * U₂ᴴ) := by simp only [mul_assoc]
      have hm1 : U₁ * majorana μ * U₁ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
        mul_mem (mul_mem hU₁ (majorana_mem_unitaryGroup μ)) hU₁'
      have hm2 : U₂ * majoranaListProd L * U₂ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
        mul_mem (mul_mem hU₂ (majoranaListProd_mem_unitaryGroup L)) hU₂'
      rw [h1, h2]
      calc
        distPlus ((U₁ * majorana μ * U₁ᴴ) * (U₁ * majoranaListProd L * U₁ᴴ))
            ((U₂ * majorana μ * U₂ᴴ) * (U₂ * majoranaListProd L * U₂ᴴ))
            ≤ distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) +
              distPlus (U₁ * majoranaListProd L * U₁ᴴ) (U₂ * majoranaListProd L * U₂ᴴ) :=
              distPlus_mul_le hm1 hm2
        _ ≤ δ + (L.length : ℝ) * δ := add_le_add (hδ μ) ih
        _ = ((μ :: L).length : ℝ) * δ := by simp [add_mul]; ring
  have hS := hlist (S.sort (· ≤ ·))
  rw [Finset.length_sort, ← majoranaMonomial_eq_listProd] at hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard0 : S.card = 0 := by
      have : S.card ≤ 2 * 0 := by simpa using Finset.card_le_univ S
      omega
    simpa [hcard0] using hS
  · have hδ_nn : 0 ≤ δ :=
      le_trans (distPlus_nonneg _ _) (hδ ⟨0, by omega⟩)
    have hcard_le : (S.card : ℝ) ≤ (2 * n : ℝ) := by
      have hnat : S.card ≤ 2 * n := by simpa using Finset.card_le_univ S
      exact_mod_cast hnat
    exact le_trans hS (mul_le_mul_of_nonneg_right hcard_le hδ_nn)

private theorem sum_norm_sq_majoranaCoeff_of_unitary {n : ℕ}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ S : Finset (Fin (2 * n)), ‖majoranaCoeff V S‖ ^ 2 = 1 := by
  have htr := trace_conjTranspose_mul_eq_sum_majoranaCoeff V V
  rw [unitaryGroup_conjTranspose_mul hV, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num))] at htr
  have hre := congr_arg Complex.re htr.symm
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem neg_one_pow_card_sub_eq_neg_one_of_anticomm {n : ℕ}
    {μ : Fin (2 * n)} {S : Finset (Fin (2 * n))}
    (hμ : majorana μ * majoranaMonomial S * majorana μ = -(majoranaMonomial S)) :
    ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) = -1 := by
  have hconj := majorana_conj_majoranaMonomial μ S
  rw [hμ] at hconj
  have htr := congr_arg (fun X => Matrix.trace ((majoranaMonomial S)ᴴ * X)) hconj
  rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul,
      trace_majoranaMonomial_conjTranspose_mul] at htr
  simp only [↓reduceIte, smul_eq_mul] at htr
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hmul : ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) + 1) * (2 ^ n : ℂ) = 0 := by
    calc
      ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) + 1) * (2 ^ n : ℂ)
          = (-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) * (2 ^ n : ℂ) + (2 ^ n : ℂ) := by ring
      _ = -(2 ^ n : ℂ) + (2 ^ n : ℂ) := by rw [← htr]
      _ = 0 := neg_add_cancel _
  have hsum := (mul_eq_zero.mp hmul).resolve_right h2
  exact eq_neg_of_add_eq_zero_left hsum

/-- Exact Majorana–Fourier expansion of `D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†)²`:
for `V = U₁† U₂`, `D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†)² = ∑_S (1 - (-1)^{|S| - 1_{μ ∈ S}}) |c_S(V)|²`. -/
theorem distPlus_sq_conj_majorana_eq_sum_majoranaCoeff {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (μ : Fin (2 * n)) :
    distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ^ 2 =
      ∑ S : Finset (Fin (2 * n)),
        (1 - (-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0)) *
          ‖majoranaCoeff (U₁ᴴ * U₂) S‖ ^ 2 := by
  have hU₁' := conjTranspose_mem_unitaryGroup hU₁
  have hU₂' := conjTranspose_mem_unitaryGroup hU₂
  have hV : U₁ᴴ * U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := mul_mem hU₁' hU₂
  have hV_norm := sum_norm_sq_majoranaCoeff_of_unitary hV
  have hm1 : U₁ * majorana μ * U₁ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    mul_mem (mul_mem hU₁ (majorana_mem_unitaryGroup μ)) hU₁'
  have hm2 : U₂ * majorana μ * U₂ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    mul_mem (mul_mem hU₂ (majorana_mem_unitaryGroup μ)) hU₂'
  rw [distPlus_sq_eq_one_sub_re_trace hm1 hm2]
  have htr_inner :
      Matrix.trace ((U₁ * majorana μ * U₁ᴴ)ᴴ * (U₂ * majorana μ * U₂ᴴ)) =
      Matrix.trace ((U₁ᴴ * U₂)ᴴ * (majorana μ * (U₁ᴴ * U₂) * majorana μ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        majorana_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : U₁ * (majorana μ * U₁ᴴ) * (U₂ * majorana μ * U₂ᴴ) =
        (U₁ * majorana μ * U₁ᴴ * U₂ * majorana μ) * U₂ᴴ := by
      simp only [Matrix.mul_assoc]
    have h2 : U₂ᴴ * (U₁ * majorana μ * U₁ᴴ * U₂ * majorana μ) =
        (U₂ᴴ * U₁) * (majorana μ * (U₁ᴴ * U₂) * majorana μ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  rw [htr_inner, trace_conjTranspose_mul_eq_sum_majoranaCoeff]
  have hcoeff_conj : ∀ S : Finset (Fin (2 * n)),
      majoranaCoeff (majorana μ * (U₁ᴴ * U₂) * majorana μ) S =
        ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) * majoranaCoeff (U₁ᴴ * U₂) S := by
    have hlin : ∑ S : Finset (Fin (2 * n)),
        (majoranaCoeff (majorana μ * (U₁ᴴ * U₂) * majorana μ) S -
          ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) * majoranaCoeff (U₁ᴴ * U₂) S) •
        hermMajorana S = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ← matrix_eq_sum_hermMajorana]
      have hexp : majorana μ * (U₁ᴴ * U₂) * majorana μ =
          ∑ S : Finset (Fin (2 * n)),
            (((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) * majoranaCoeff (U₁ᴴ * U₂) S) •
              hermMajorana S := by
        conv_lhs => rw [matrix_eq_sum_hermMajorana (U₁ᴴ * U₂)]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, majorana_conj_hermMajorana, smul_smul, mul_comm]
      rw [hexp, sub_self]
    intro S
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp (linearIndependent_hermMajorana n))
      _ hlin S)
  simp_rw [hcoeff_conj]
  have hre_sum :
      (∑ S : Finset (Fin (2 * n)),
        star (majoranaCoeff (U₁ᴴ * U₂) S) *
          ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) * majoranaCoeff (U₁ᴴ * U₂) S)).re =
      ∑ S : Finset (Fin (2 * n)),
        (-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0) * ‖majoranaCoeff (U₁ᴴ * U₂) S‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsign : (-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) =
        (((-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0) : ℝ) : ℂ) := by norm_cast
    have hrew :
        star (majoranaCoeff (U₁ᴴ * U₂) S) *
          ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0) * majoranaCoeff (U₁ᴴ * U₂) S) =
        (((-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0) *
          ‖majoranaCoeff (U₁ᴴ * U₂) S‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, hsign,
          ← Complex.ofReal_mul]
    rw [hrew, Complex.ofReal_re]
  rw [hre_sum]
  conv_lhs => arg 1; rw [← hV_norm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Exact Majorana–Fourier expansion of `D(U₁, U₂)²`:
`D(U₁, U₂)² = ∑_{S ≠ ∅} |c_S(U₁† U₂)|²`. -/
theorem distPhaseInsens_sq_eq_sum_nonempty_majoranaCoeff {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    distPhaseInsens U₁ U₂ ^ 2 =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (2 * n))),
        ‖majoranaCoeff (U₁ᴴ * U₂) S‖ ^ 2 := by
  have hU₁' := conjTranspose_mem_unitaryGroup hU₁
  set V := U₁ᴴ * U₂
  have hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := mul_mem hU₁' hU₂
  have hV_norm := sum_norm_sq_majoranaCoeff_of_unitary hV
  rw [distPhaseInsens_sq_eq_one_sub_norm_sq_trace hU₁ hU₂, ← hV_norm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin (2 * n))))]
  have hemp : majoranaCoeff V ∅ = (2 ^ n : ℂ)⁻¹ * Matrix.trace (U₁ᴴ * U₂) :=
    majoranaCoeff_empty V
  rw [hemp]
  ring

/-- **Sharp Majorana–Fourier bound**:
`2 D(U₁, U₂)² ≤ ∑_μ D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†)²` for all unitaries `U₁, U₂ ∈ U(2^n)`. -/
theorem two_mul_distPhaseInsens_sq_le_sum_distPlus_sq {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    2 * distPhaseInsens U₁ U₂ ^ 2 ≤
      ∑ μ : Fin (2 * n), distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ^ 2 := by
  simp_rw [distPlus_sq_conj_majorana_eq_sum_majoranaCoeff hU₁ hU₂]
  rw [Finset.sum_comm, distPhaseInsens_sq_eq_sum_nonempty_majoranaCoeff hU₁ hU₂, Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin (2 * n))))]
  have hzero :
      (∑ μ : Fin (2 * n),
        (1 - (-1 : ℝ) ^ ((∅ : Finset (Fin (2 * n))).card - if μ ∈ (∅ : Finset _) then 1 else 0)) *
          ‖majoranaCoeff (U₁ᴴ * U₂) ∅‖ ^ 2) = 0 := by
    simp
  rw [hzero, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  rcases exists_majorana_anticomm_monomial hSne with ⟨μ₀, hμ₀⟩
  have hsign_neg : (-1 : ℝ) ^ (S.card - if μ₀ ∈ S then 1 else 0) = -1 := by
    have hc := neg_one_pow_card_sub_eq_neg_one_of_anticomm hμ₀
    exact_mod_cast hc
  have hnonneg : ∀ μ : Fin (2 * n),
      0 ≤ (1 - (-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0)) *
            ‖majoranaCoeff (U₁ᴴ * U₂) S‖ ^ 2 := by
    intro μ
    have hpow : (-1 : ℝ) ^ (S.card - if μ ∈ S then 1 else 0) ≤ 1 := by
      rcases Nat.even_or_odd (S.card - if μ ∈ S then 1 else 0) with he | ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; norm_num
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hle := Finset.single_le_sum (fun μ _ => hnonneg μ) (Finset.mem_univ μ₀)
  rw [hsign_neg] at hle
  linarith

/-- Sharp `√n` bound from Majorana generators:
if `D⁺(U₁ γ_μ U₁†, U₂ γ_μ U₂†) ≤ δ` for all `μ`, then `D(U₁, U₂) ≤ √n · δ`. -/
theorem distPhaseInsens_le_sqrt_mul_of_majorana_distPlus {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {δ : ℝ}
    (hδ : ∀ μ : Fin (2 * n),
      distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ≤ δ) :
    distPhaseInsens U₁ U₂ ≤ Real.sqrt n * δ := by
  have h2 := two_mul_distPhaseInsens_sq_le_sum_distPlus_sq hU₁ hU₂
  have hsum : ∑ μ : Fin (2 * n), distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ^ 2 ≤
      (2 * n : ℝ) * δ ^ 2 := by
    calc
      ∑ μ : Fin (2 * n), distPlus (U₁ * majorana μ * U₁ᴴ) (U₂ * majorana μ * U₂ᴴ) ^ 2
          ≤ ∑ _μ : Fin (2 * n), δ ^ 2 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            exact pow_le_pow_left₀ (distPlus_nonneg _ _) (hδ μ) 2
      _ = (2 * n : ℝ) * δ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hsq : distPhaseInsens U₁ U₂ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : distPhaseInsens U₁ U₂ ^ 2 ≤ 0 := by simpa using hsq
    have hd0 : distPhaseInsens U₁ U₂ = 0 := by nlinarith [distPhaseInsens_nonneg U₁ U₂]
    simp [hd0]
  · have hδ_nn : 0 ≤ δ := le_trans (distPlus_nonneg _ _) (hδ ⟨0, by omega⟩)
    rw [← Real.sqrt_sq (distPhaseInsens_nonneg U₁ U₂)]
    calc
      Real.sqrt (distPhaseInsens U₁ U₂ ^ 2)
          ≤ Real.sqrt ((n : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt n * Real.sqrt (δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * δ := by rw [Real.sqrt_sq hδ_nn]

/-- **Lemma 3** (Lemma 17 of Low 2009, `lem:D_bound`, `main.tex:445-457`) for arbitrary
threshold `ε`: Pauli 1-design twirling gives `∑_S D⁺(U₁ γ_S U₁†, U₂ γ_S U₂†)² = 4^n D(U₁, U₂)²`,
hence `D(U₁, U₂) ≤ ε`. -/
theorem distPhaseInsens_le_of_forall_majoranaMonomial_distPlus {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {ε : ℝ}
    (hε : ∀ S : Finset (Fin (2 * n)),
      distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ≤ ε) :
    distPhaseInsens U₁ U₂ ≤ ε := by
  have hε_nn : 0 ≤ ε := le_trans (distPlus_nonneg _ _) (hε ∅)
  have hU₁' := conjTranspose_mem_unitaryGroup hU₁
  have hU₂' := conjTranspose_mem_unitaryGroup hU₂
  set V := U₁ᴴ * U₂
  have hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := mul_mem hU₁' hU₂
  have hterm : ∀ S : Finset (Fin (2 * n)),
      distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ^ 2 =
        1 - ((2 ^ n : ℂ)⁻¹ *
          Matrix.trace ((majoranaMonomial S)ᴴ * V * majoranaMonomial S * Vᴴ)).re := by
    intro S
    have hm1 : U₁ * majoranaMonomial S * U₁ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      mul_mem (mul_mem hU₁ (majoranaMonomial_mem_unitaryGroup S)) hU₁'
    have hm2 : U₂ * majoranaMonomial S * U₂ᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      mul_mem (mul_mem hU₂ (majoranaMonomial_mem_unitaryGroup S)) hU₂'
    rw [distPlus_sq_eq_one_sub_re_trace hm1 hm2]
    congr 3
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hV' : Vᴴ = U₂ᴴ * U₁ := by
      dsimp only [V]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hV']
    have h1 : U₁ * ((majoranaMonomial S)ᴴ * U₁ᴴ) * (U₂ * majoranaMonomial S * U₂ᴴ) =
        U₁ * ((majoranaMonomial S)ᴴ * (U₁ᴴ * U₂) * majoranaMonomial S * U₂ᴴ) := by
      simp only [Matrix.mul_assoc]
    have h2 : ((majoranaMonomial S)ᴴ * (U₁ᴴ * U₂) * majoranaMonomial S * U₂ᴴ) * U₁ =
        (majoranaMonomial S)ᴴ * (U₁ᴴ * U₂) * majoranaMonomial S * (U₂ᴴ * U₁) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  have htwirl : ∑ S : Finset (Fin (2 * n)), (majoranaMonomial S)ᴴ * V * majoranaMonomial S =
      ((2 ^ n : ℂ) * Matrix.trace V) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    conv_lhs => rw [matrix_eq_sum_hermMajorana V]
    have hcomm_sum :
        (∑ S : Finset (Fin (2 * n)),
          (majoranaMonomial S)ᴴ * (∑ T, majoranaCoeff V T • hermMajorana T) *
            majoranaMonomial S) =
        ∑ T : Finset (Fin (2 * n)), majoranaCoeff V T •
          ∑ S : Finset (Fin (2 * n)),
            (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S := by
      have hstep : ∀ S : Finset (Fin (2 * n)),
          (majoranaMonomial S)ᴴ * (∑ T, majoranaCoeff V T • hermMajorana T) *
            majoranaMonomial S =
          ∑ T : Finset (Fin (2 * n)), majoranaCoeff V T •
            ((majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) := by
        intro S
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.smul_sum]
    rw [hcomm_sum]
    have hvanish : ∀ T : Finset (Fin (2 * n)), T ≠ ∅ →
        (∑ S : Finset (Fin (2 * n)),
          (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) = 0 := by
      intro T hT
      rcases exists_majorana_anticomm_monomial (Finset.nonempty_iff_ne_empty.mpr hT) with ⟨μ, hμ⟩
      have hμ_herm : majorana μ * hermMajorana T * majorana μ = -(hermMajorana T) := by
        rw [majorana_conj_hermMajorana, neg_one_pow_card_sub_eq_neg_one_of_anticomm hμ,
            neg_one_smul]
      have hinv : ∀ S : Finset (Fin (2 * n)),
          (majoranaMonomial (symmDiff S {μ}))ᴴ * hermMajorana T *
            majoranaMonomial (symmDiff S {μ}) =
          -((majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) := by
        intro S
        rcases exists_sign_majoranaMonomial_mul S {μ} with ⟨s, hs, hmul⟩
        rw [majoranaMonomial_singleton] at hmul
        have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hstar_s : star (s : ℂ) = (s : ℂ) := by rcases hs with rfl | rfl <;> simp
        have hγ : majoranaMonomial (symmDiff S {μ}) =
            (s : ℂ) • (majoranaMonomial S * majorana μ) := by
          rw [hmul, smul_smul, hs_sq, one_smul]
        rw [hγ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, majorana_conjTranspose,
            hstar_s]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_sq, one_smul]
        have hc1 := majorana_conj_majoranaMonomial μ S
        have hsign_sq : ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) *
            ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) = 1 := by
          rw [← mul_pow]; norm_num
        have hc3 : majoranaMonomial S * majorana μ =
            ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
              (majorana μ * majoranaMonomial S) := by
          have h1 := congr_arg (fun X => X * majorana μ) hc1
          simp only [mul_assoc, majorana_mul_self, mul_one, Matrix.smul_mul] at h1
          calc
            majoranaMonomial S * majorana μ
                = ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
                    (((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
                      (majoranaMonomial S * majorana μ)) := by
                    rw [smul_smul, hsign_sq, one_smul]
            _ = ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
                    (majorana μ * majoranaMonomial S) := by rw [← h1]
        have hc2 : majorana μ * (majoranaMonomial S)ᴴ =
            ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
              ((majoranaMonomial S)ᴴ * majorana μ) := by
          have h2 := congr_arg Matrix.conjTranspose hc3
          simp only [Matrix.conjTranspose_mul, majorana_conjTranspose,
            Matrix.conjTranspose_smul, star_pow, star_neg, star_one] at h2
          exact h2
        calc
          majorana μ * (majoranaMonomial S)ᴴ * hermMajorana T * (majoranaMonomial S * majorana μ)
              = (((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
                  ((majoranaMonomial S)ᴴ * majorana μ)) * hermMajorana T *
                (((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) •
                  (majorana μ * majoranaMonomial S)) := by rw [hc2, hc3]
          _ = (majoranaMonomial S)ᴴ * (majorana μ * hermMajorana T * majorana μ) *
                majoranaMonomial S := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign_sq, one_smul,
                  mul_assoc]
          _ = -((majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) := by
                rw [hμ_herm, Matrix.mul_neg, Matrix.neg_mul]
      have hbij : ∑ S : Finset (Fin (2 * n)),
          (majoranaMonomial (symmDiff S {μ}))ᴴ * hermMajorana T *
            majoranaMonomial (symmDiff S {μ}) =
          ∑ S : Finset (Fin (2 * n)),
            (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S := by
        refine Finset.sum_equiv (Function.Involutive.toPerm (fun S => symmDiff S {μ})
          (fun S => by simp)) (fun _ => by simp) (fun _ _ => rfl)
      simp_rw [hinv, Finset.sum_neg_distrib] at hbij
      have h2 : (2 : ℂ) • (∑ S : Finset (Fin (2 * n)),
          (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) = 0 := by
        rw [two_smul]
        calc
          (∑ S, (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) +
            (∑ S, (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S)
              = -(∑ S, (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) +
                (∑ S, (majoranaMonomial S)ᴴ * hermMajorana T * majoranaMonomial S) := by
                rw [hbij]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [Finset.sum_eq_single (∅ : Finset (Fin (2 * n)))
        (fun T _ hT => by rw [hvanish T hT, smul_zero]) (by simp)]
    simp only [hermMajorana_empty, mul_one,
      unitaryGroup_conjTranspose_mul (majoranaMonomial_mem_unitaryGroup _),
      Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      majoranaCoeff_empty]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have hcard : ((2 ^ (2 * n) : ℕ) : ℂ) = (2 ^ n : ℂ) * (2 ^ n : ℂ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add]
    rw [hcard]
    have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2ne]
  have hsum_eq :
      ∑ S : Finset (Fin (2 * n)),
        distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ^ 2 =
      (4 ^ n : ℝ) * distPhaseInsens U₁ U₂ ^ 2 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.re_sum, ← Finset.mul_sum,
        ← Matrix.trace_sum, ← Finset.sum_mul, htwirl, Matrix.smul_mul, one_mul, Matrix.trace_smul,
        smul_eq_mul]
    have htr_prod :
        (2 ^ n : ℂ)⁻¹ * ((2 ^ n : ℂ) * Matrix.trace V * Matrix.trace Vᴴ) =
        ((‖Matrix.trace V‖ ^ 2 : ℝ) : ℂ) := by
      have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
      rw [Matrix.trace_conjTranspose, Complex.star_def, mul_assoc (2 ^ n : ℂ),
          inv_mul_cancel_left₀ h2ne, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [htr_prod, Complex.ofReal_re, distPhaseInsens_sq_eq_one_sub_norm_sq_trace hU₁ hU₂]
    have h4 : (2 ^ (2 * n) : ℝ) = (4 ^ n : ℝ) := by
      rw [pow_mul]; norm_num
    have hnorm : ‖(2 ^ n : ℂ)⁻¹ * Matrix.trace V‖ ^ 2 =
        ‖Matrix.trace V‖ ^ 2 / (4 ^ n : ℝ) := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow, div_eq_inv_mul,
          ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have h4ne : (4 ^ n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, h4, hnorm]
    field_simp [h4ne]
  have hsum_le :
      (4 ^ n : ℝ) * distPhaseInsens U₁ U₂ ^ 2 ≤ (4 ^ n : ℝ) * ε ^ 2 := by
    rw [← hsum_eq]
    calc
      ∑ S : Finset (Fin (2 * n)),
          distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ^ 2
          ≤ ∑ _S : Finset (Fin (2 * n)), ε ^ 2 :=
            Finset.sum_le_sum fun S _ => pow_le_pow_left₀ (distPlus_nonneg _ _) (hε S) 2
      _ = (4 ^ n : ℝ) * ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
            norm_num
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  have hsq : distPhaseInsens U₁ U₂ ^ 2 ≤ ε ^ 2 :=
    le_of_mul_le_mul_left hsum_le h4pos
  nlinarith [distPhaseInsens_nonneg U₁ U₂]

/-- **Lemma 3** (`lem:D_bound`, Lemma 17 of Low 2009, `main.tex:445-457`) in the paper's exact
parameterization `ε = 2n δ`. -/
theorem lemma_low17_distPhaseInsens_le {n : ℕ}
    {U₁ U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {δ : ℝ}
    (hδ : ∀ S : Finset (Fin (2 * n)),
      distPlus (U₁ * majoranaMonomial S * U₁ᴴ) (U₂ * majoranaMonomial S * U₂ᴴ) ≤
        (2 * n : ℝ) * δ) :
    distPhaseInsens U₁ U₂ ≤ (2 * n : ℝ) * δ :=
  distPhaseInsens_le_of_forall_majoranaMonomial_distPlus hU₁ hU₂ hδ

/-- Deterministic Frobenius bound on `D(M₁, M₂)` for any two extended Gaussian unitaries
`M₁, M₂ ∈ M₂` acting on Majoranas by matrices `Q₁, Q₂` (`main.tex:365,686`, strengthened from
`O(n³ η)` w.h.p. to exact deterministic `(1/2) ‖Q₁ - Q₂‖_F`). -/
theorem distPhaseInsens_le_half_frobenius_of_conj_majorana {n : ℕ}
    {M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {Q₁ Q₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hM₁ : M₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hM₂ : M₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hact₁ : ∀ μ : Fin (2 * n), M₁ * majorana μ * M₁ᴴ = ∑ ν, (Q₁ μ ν : ℂ) • majorana ν)
    (hact₂ : ∀ μ : Fin (2 * n), M₂ * majorana μ * M₂ᴴ = ∑ ν, (Q₂ μ ν : ℂ) • majorana ν) :
    distPhaseInsens M₁ M₂ ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Q₁ μ ν - Q₂ μ ν) ^ 2) := by
  have h2 := two_mul_distPhaseInsens_sq_le_sum_distPlus_sq hM₁ hM₂
  have hrow : ∀ μ : Fin (2 * n),
      distPlus (M₁ * majorana μ * M₁ᴴ) (M₂ * majorana μ * M₂ᴴ) ^ 2 =
        (1 / 2 : ℝ) * ∑ ν : Fin (2 * n), (Q₁ μ ν - Q₂ μ ν) ^ 2 := by
    intro μ
    rw [hact₁ μ, hact₂ μ, distPlus, div_pow, hsNorm_sq, Real.sq_sqrt (by positivity)]
    have hdiff : (∑ ν : Fin (2 * n), (Q₁ μ ν : ℂ) • majorana ν) -
        (∑ ν : Fin (2 * n), (Q₂ μ ν : ℂ) • majorana ν) =
        ∑ ν : Fin (2 * n), ((Q₁ μ ν - Q₂ μ ν : ℝ) : ℂ) • majorana ν := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by rw [← sub_smul, Complex.ofReal_sub]
    rw [hdiff]
    have htr : Matrix.trace
        ((∑ ν : Fin (2 * n), ((Q₁ μ ν - Q₂ μ ν : ℝ) : ℂ) • majorana ν)ᴴ *
         (∑ ν : Fin (2 * n), ((Q₁ μ ν - Q₂ μ ν : ℝ) : ℂ) • majorana ν)) =
        (((2 ^ n : ℝ) * ∑ ν : Fin (2 * n), (Q₁ μ ν - Q₂ μ ν) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
      have hinner : ∀ α : Fin (2 * n),
          Matrix.trace ((((Q₁ μ α - Q₂ μ α : ℝ) : ℂ) • majorana α)ᴴ *
            ∑ β, ((Q₁ μ β - Q₂ μ β : ℝ) : ℂ) • majorana β) =
          (((2 ^ n : ℝ) * (Q₁ μ α - Q₂ μ α) ^ 2 : ℝ) : ℂ) := by
        intro α
        rw [Matrix.conjTranspose_smul, majorana_conjTranspose, Finset.mul_sum, Matrix.trace_sum]
        have hpair : ∀ β : Fin (2 * n),
            Matrix.trace (star ((Q₁ μ α - Q₂ μ α : ℝ) : ℂ) • majorana α *
              (((Q₁ μ β - Q₂ μ β : ℝ) : ℂ) • majorana β)) =
            if α = β then (((2 ^ n : ℝ) * (Q₁ μ α - Q₂ μ α) ^ 2 : ℝ) : ℂ) else 0 := by
          intro β
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
              ← hermMajorana_singleton α, ← hermMajorana_singleton β, trace_hermMajorana_mul]
          simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Finset.singleton_inj]
          split_ifs with h
          · subst h; push_cast; ring
          · simp
        simp_rw [hpair]
        rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
        simp
      simp_rw [hinner]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum]
    rw [trace_conjTranspose_mul_self_eq_hsNormSq] at htr
    have hsq := Complex.ofReal_injective htr
    rw [hsq]
    have hd_pos : (0 : ℝ) < 2 ^ n := by positivity
    field_simp [ne_of_gt hd_pos]
  simp_rw [hrow, ← Finset.mul_sum] at h2
  have hsq : distPhaseInsens M₁ M₂ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (Q₁ μ ν - Q₂ μ ν) ^ 2 := by
    linarith
  rw [← Real.sqrt_sq (distPhaseInsens_nonneg M₁ M₂)]
  calc
    Real.sqrt (distPhaseInsens M₁ M₂ ^ 2)
        ≤ Real.sqrt ((1 / 4 : ℝ) * ∑ μ, ∑ ν, (Q₁ μ ν - Q₂ μ ν) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 / 4 : ℝ) * Real.sqrt (∑ μ, ∑ ν, (Q₁ μ ν - Q₂ μ ν) ^ 2) :=
          Real.sqrt_mul (by norm_num) _
    _ = (1 / 2 : ℝ) * Real.sqrt (∑ μ, ∑ ν, (Q₁ μ ν - Q₂ μ ν) ^ 2) := by
          congr 1
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Explicit unit-modulus phase fixer computed solely from `z = 2^{-n} Tr((M'')^2)`:
`phaseFix M'' = exp(-i arg(z) / 2)`. -/
noncomputable def phaseFix {n : ℕ} (M'' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℂ :=
  Complex.exp (-(Complex.I * (((2 ^ n : ℂ)⁻¹ * Matrix.trace (M'' * M'')).arg / 2 : ℝ)))

theorem norm_phaseFix {n : ℕ} (M'' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖phaseFix M''‖ = 1 := by
  rw [phaseFix]
  have h : -(Complex.I * (((2 ^ n : ℂ)⁻¹ * Matrix.trace (M'' * M'')).arg / 2 : ℝ)) =
      ((-(((2 ^ n : ℂ)⁻¹ * Matrix.trace (M'' * M'')).arg / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- **Trace-squared phase recovery** (repaired, unconditional version of `main.tex:476-496`):
for any Hermitian unitary `M` and unitary `M''` with `D(M, M'') ≤ δ ≤ 1/2`, multiplying `M''` by
the classically computable phase `phaseFix M''` yields a sign `α ∈ {±1}` such that
`D⁺(α M, phaseFix M'' • M'') ≤ √2 δ`. -/
theorem phase_recovery_of_isHermitian_unitary {n : ℕ}
    {M M'' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM_u : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hM_h : Matrix.IsHermitian M)
    (hM''_u : M'' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (hD : distPhaseInsens M M'' ≤ δ) :
    ∃ α : ℤ, (α = 1 ∨ α = -1) ∧
      distPlus ((α : ℂ) • M) (phaseFix M'' • M'') ≤ Real.sqrt 2 * δ := by
  set lam : ℂ := (2 ^ n : ℂ)⁻¹ * Matrix.trace (Mᴴ * M'')
  set z : ℂ := (2 ^ n : ℂ)⁻¹ * Matrix.trace (M'' * M'')
  have hlam_sq : 1 - δ ^ 2 ≤ ‖lam‖ ^ 2 := by
    have hsq := distPhaseInsens_sq_eq_one_sub_norm_sq_trace hM_u hM''_u
    have hD2 : distPhaseInsens M M'' ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (distPhaseInsens_nonneg _ _) hD 2
    linarith
  have hM1 : ∑ S : Finset (Fin (2 * n)), star (majoranaCoeff M S) * majoranaCoeff M S = 1 := by
    have h := (trace_conjTranspose_mul_eq_sum_majoranaCoeff M M).symm
    rw [unitaryGroup_conjTranspose_mul hM_u, Matrix.trace_one, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))] at h
    exact h
  have hM''1 : ∑ S : Finset (Fin (2 * n)),
      star (majoranaCoeff M'' S) * majoranaCoeff M'' S = 1 := by
    have h := (trace_conjTranspose_mul_eq_sum_majoranaCoeff M'' M'').symm
    rw [unitaryGroup_conjTranspose_mul hM''_u, Matrix.trace_one, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))] at h
    exact h
  let w : Finset (Fin (2 * n)) → ℂ := fun S => majoranaCoeff M'' S - lam * majoranaCoeff M S
  have hlam_eq : lam = ∑ S : Finset (Fin (2 * n)),
      majoranaCoeff M S * majoranaCoeff M'' S := by
    rw [show lam = (2 ^ n : ℂ)⁻¹ * Matrix.trace (Mᴴ * M'') from rfl,
        trace_conjTranspose_mul_eq_sum_majoranaCoeff]
    refine Finset.sum_congr rfl fun S _ => by rw [majoranaCoeff_conj_of_isHermitian hM_h S]
  have hw_ortho : ∑ S : Finset (Fin (2 * n)), majoranaCoeff M S * w S = 0 := by
    have h1 : ∀ S, majoranaCoeff M S * w S =
        majoranaCoeff M S * majoranaCoeff M'' S -
          lam * (star (majoranaCoeff M S) * majoranaCoeff M S) := fun S => by
      dsimp only [w]
      rw [majoranaCoeff_conj_of_isHermitian hM_h S]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hlam_eq, hM1, mul_one, sub_self]
  have hw_norm : ∑ S : Finset (Fin (2 * n)), ‖w S‖ ^ 2 = 1 - ‖lam‖ ^ 2 := by
    have hsum_c : ∑ S : Finset (Fin (2 * n)), star (w S) * w S =
        ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ S, star (w S) * w S =
          star (majoranaCoeff M'' S) * majoranaCoeff M'' S -
          star lam * (majoranaCoeff M S * majoranaCoeff M'' S) -
          lam * star (majoranaCoeff M S * majoranaCoeff M'' S) +
          (star lam * lam) * (star (majoranaCoeff M S) * majoranaCoeff M S) := fun S => by
        dsimp only [w]
        have hMreal := majoranaCoeff_conj_of_isHermitian hM_h S
        simp only [star_sub, star_mul', hMreal]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← star_sum]
      rw [hM1, hM''1, ← hlam_eq, mul_one, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sub, Complex.ofReal_one, ← Complex.ofReal_pow]
      have hll : lam * starRingEnd ℂ lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hll]
      ring
    have hre := congr_arg Complex.re hsum_c
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun S _ => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hz_sub : z - lam ^ 2 = ∑ S : Finset (Fin (2 * n)), w S ^ 2 := by
    have hz_eq : z = ∑ S : Finset (Fin (2 * n)), majoranaCoeff M'' S ^ 2 := by
      dsimp only [z]
      rw [trace_mul_eq_sum_majoranaCoeff]
      refine Finset.sum_congr rfl fun S _ => by rw [sq]
    have hMsq : ∑ S : Finset (Fin (2 * n)), majoranaCoeff M S ^ 2 = 1 := by
      rw [← hM1]
      refine Finset.sum_congr rfl fun S _ => by rw [majoranaCoeff_conj_of_isHermitian hM_h S, sq]
    have hexp : ∑ S : Finset (Fin (2 * n)), majoranaCoeff M'' S ^ 2 =
        lam ^ 2 * (∑ S, majoranaCoeff M S ^ 2) +
        2 * lam * (∑ S, majoranaCoeff M S * w S) +
        ∑ S, w S ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [w]
      ring
    rw [hz_eq, hexp, hMsq, hw_ortho]
    ring
  have hz_dist : ‖z - lam ^ 2‖ ≤ δ ^ 2 := by
    rw [hz_sub]
    calc
      ‖∑ S : Finset (Fin (2 * n)), w S ^ 2‖
          ≤ ∑ S : Finset (Fin (2 * n)), ‖w S ^ 2‖ := norm_sum_le _ _
      _ = ∑ S : Finset (Fin (2 * n)), ‖w S‖ ^ 2 := by simp_rw [norm_pow]
      _ = 1 - ‖lam‖ ^ 2 := hw_norm
      _ ≤ δ ^ 2 := by linarith
  have hz_norm_ge : ‖lam‖ ^ 2 - δ ^ 2 ≤ ‖z‖ := by
    have htri := norm_sub_norm_le (lam ^ 2) z
    rw [norm_pow, norm_sub_rev] at htri
    linarith
  have hz_pos : 0 < ‖z‖ := by nlinarith
  set u : ℂ := phaseFix M''
  have hu_norm : ‖u‖ = 1 := norm_phaseFix M''
  have hu_sq : u ^ 2 = star z / (‖z‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    have hconj := congr_arg star hpolar
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I] at hconj
    have hexp2 : u ^ 2 = Complex.exp ((z.arg : ℂ) * -Complex.I) := by
      dsimp only [u, phaseFix, z]
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp2]
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
    rw [eq_div_iff hzn, Complex.star_def]
    simpa [mul_comm] using hconj
  set q : ℂ := u * lam
  have hq_norm : ‖q‖ ^ 2 = ‖lam‖ ^ 2 := by
    simp [q, hu_norm]
  have hq_sq_re : ‖lam‖ ^ 2 - 2 * δ ^ 2 ≤ (q ^ 2).re := by
    have hq2 : q ^ 2 = ((‖z‖ : ℝ) : ℂ) + (star z / (‖z‖ : ℂ)) * (lam ^ 2 - z) := by
      have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
      have hzz : (star z / (‖z‖ : ℂ)) * z = ((‖z‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
            mul_div_cancel_left₀ _ hzn]
      calc
        q ^ 2 = u ^ 2 * lam ^ 2 := by dsimp only [q]; ring
        _ = (star z / (‖z‖ : ℂ)) * (z + (lam ^ 2 - z)) := by rw [hu_sq]; ring
        _ = (star z / (‖z‖ : ℂ)) * z + (star z / (‖z‖ : ℂ)) * (lam ^ 2 - z) := mul_add _ _ _
        _ = ((‖z‖ : ℝ) : ℂ) + (star z / (‖z‖ : ℂ)) * (lam ^ 2 - z) := by rw [hzz]
    have herr_norm : ‖(star z / (‖z‖ : ℂ)) * (lam ^ 2 - z)‖ ≤ δ ^ 2 := by
      rw [norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (ne_of_gt hz_pos), one_mul, norm_sub_rev]
      exact hz_dist
    have hre_err : -δ ^ 2 ≤ ((star z / (‖z‖ : ℂ)) * (lam ^ 2 - z)).re := by
      have h1 := Complex.abs_re_le_norm ((star z / (‖z‖ : ℂ)) * (lam ^ 2 - z))
      linarith [(abs_le.mp (le_trans h1 herr_norm)).1]
    rw [hq2, Complex.add_re, Complex.ofReal_re]
    linarith
  have hre_sq : 1 - 2 * δ ^ 2 ≤ q.re ^ 2 := by
    have hid := two_re_sq_eq q
    linarith
  have habs_re : 1 - 2 * δ ^ 2 ≤ |q.re| := by
    have hnn : 0 ≤ 1 - 2 * δ ^ 2 := by nlinarith
    have hle1 : 1 - 2 * δ ^ 2 ≤ 1 := by nlinarith
    have hsq2 : (1 - 2 * δ ^ 2) ^ 2 ≤ |q.re| ^ 2 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg q.re]
  let α : ℤ := if 0 ≤ q.re then 1 else -1
  have hα : α = 1 ∨ α = -1 := by
    dsimp only [α]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hα_mul : (α : ℝ) * q.re = |q.re| := by
    dsimp only [α]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]
  have hα_norm : ‖(α : ℂ)‖ = 1 := by rcases hα with h | h <;> simp [h]
  have hαM_u := smul_mem_unitaryGroup hα_norm hM_u
  have huM''_u := smul_mem_unitaryGroup hu_norm hM''_u
  refine ⟨α, hα, ?_⟩
  have hdp_sq : distPlus ((α : ℂ) • M) (u • M'') ^ 2 ≤ 2 * δ ^ 2 := by
    rw [distPlus_sq_eq_one_sub_re_trace hαM_u huM''_u, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    have hstar_α : star (α : ℂ) = (α : ℂ) := by rcases hα with h | h <;> simp [h]
    rw [hstar_α, smul_eq_mul, smul_eq_mul]
    have hprod : (2 ^ n : ℂ)⁻¹ * ((α : ℂ) * (u * Matrix.trace (Mᴴ * M''))) =
        ((α : ℝ) : ℂ) * q := by
      dsimp only [q, lam]
      push_cast; ring
    rw [hprod, Complex.re_ofReal_mul, hα_mul]
    linarith
  rw [← Real.sqrt_sq (distPlus_nonneg _ _)]
  calc
    Real.sqrt (distPlus ((α : ℂ) • M) (u • M'') ^ 2)
        ≤ Real.sqrt (2 * δ ^ 2) := Real.sqrt_le_sqrt hdp_sq
    _ = Real.sqrt 2 * Real.sqrt (δ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * δ := by rw [Real.sqrt_sq hδ_nn]

end Papers.arxiv_2407_12649
