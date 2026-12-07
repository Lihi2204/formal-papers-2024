module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07763.Geometry
public import Papers.arxiv_2404_07763.Reconstruction

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Data Noise Models and Grating Profile Benchmarks (Section 4)

Formalization of the discrete `ℓ²` noise perturbation models, the two trigonometric grating
profile examples, Fourier coefficient recovery identities, strict height bounds, and non-vacuity
witnesses from Section 4 of *Near-field reconstruction of periodic structures with superimposed
illumination* (`arXiv:2404.07763v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_07763

open scoped BigOperators Real

/-! ### 1. Discrete `ℓ²` Norms and Noisy Measurement Models -/

section NoiseModels

/-- Discrete complex `ℓ²` norm `‖v‖₂ = (∑ m, ‖v m‖^2)^{1/2}` on `Fin N → ℂ`. -/
noncomputable def discreteL2Norm {N : ℕ} (v : Fin N → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖

theorem discreteL2Norm_def (N : ℕ) : (discreteL2Norm (N := N)) = fun v : Fin N → ℂ ↦
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ := by rfl

@[simp] theorem discreteL2Norm_apply {N : ℕ} (v : Fin N → ℂ) :
    discreteL2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ := by rfl

/-- Squared discrete complex `ℓ²` norm identity. -/
theorem discreteL2Norm_sq {N : ℕ} (v : Fin N → ℂ) :
    discreteL2Norm v ^ 2 = ∑ m : Fin N, ‖v m‖ ^ 2 := by
  rw [discreteL2Norm_apply, EuclideanSpace.norm_sq_eq]

/-- Explicit square-root formula for `discreteL2Norm`. -/
theorem discreteL2Norm_eq_sqrt {N : ℕ} (v : Fin N → ℂ) :
    discreteL2Norm v = Real.sqrt (∑ m : Fin N, ‖v m‖ ^ 2) := by
  rw [← discreteL2Norm_sq]; exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ discreteL2Norm v := norm_nonneg _

/-- Zero characterization for `discreteL2Norm`. -/
theorem discreteL2Norm_eq_zero_iff {N : ℕ} (v : Fin N → ℂ) : discreteL2Norm v = 0 ↔ v = 0 := by
  rw [discreteL2Norm_apply, norm_eq_zero]
  exact ⟨fun hv ↦ funext fun m ↦ congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x m) hv,
    fun hv ↦ by subst hv; rfl⟩

/-- Positivity of `discreteL2Norm` on nonzero vectors. -/
theorem discreteL2Norm_pos_of_ne_zero {N : ℕ} {v : Fin N → ℂ} (hv : v ≠ 0) :
    0 < discreteL2Norm v :=
  lt_of_le_of_ne (discreteL2Norm_nonneg v) (Ne.symm (mt (discreteL2Norm_eq_zero_iff v).mp hv))

/-- Discrete real `ℓ²` norm `‖v‖₂ = (∑ m, v m ^ 2)^{1/2}` on `Fin N → ℝ`. -/
noncomputable def discreteL2NormReal {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖

theorem discreteL2NormReal_def (N : ℕ) : (discreteL2NormReal (N := N)) = fun v : Fin N → ℝ ↦
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ := by rfl

@[simp] theorem discreteL2NormReal_apply {N : ℕ} (v : Fin N → ℝ) :
    discreteL2NormReal v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ := by rfl

/-- Squared discrete real `ℓ²` norm identity. -/
theorem discreteL2NormReal_sq {N : ℕ} (v : Fin N → ℝ) :
    discreteL2NormReal v ^ 2 = ∑ m : Fin N, v m ^ 2 := by
  rw [discreteL2NormReal_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Explicit square-root formula for `discreteL2NormReal`. -/
theorem discreteL2NormReal_eq_sqrt {N : ℕ} (v : Fin N → ℝ) :
    discreteL2NormReal v = Real.sqrt (∑ m : Fin N, v m ^ 2) := by
  rw [← discreteL2NormReal_sq]; exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- Nonnegativity of `discreteL2NormReal`. -/
theorem discreteL2NormReal_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ discreteL2NormReal v :=
  norm_nonneg _

/-- Zero characterization for `discreteL2NormReal`. -/
theorem discreteL2NormReal_eq_zero_iff {N : ℕ} (v : Fin N → ℝ) :
    discreteL2NormReal v = 0 ↔ v = 0 := by
  rw [discreteL2NormReal_apply, norm_eq_zero]
  exact ⟨fun hv ↦ funext fun m ↦ congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x m) hv,
    fun hv ↦ by subst hv; rfl⟩

/-- Positivity of `discreteL2NormReal` on nonzero real vectors. -/
theorem discreteL2NormReal_pos_of_ne_zero {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    0 < discreteL2NormReal v :=
  lt_of_le_of_ne (discreteL2NormReal_nonneg v)
    (Ne.symm (mt (discreteL2NormReal_eq_zero_iff v).mp hv))

/-- Homogeneity of `discreteL2NormReal` under scalar multiplication. -/
theorem discreteL2NormReal_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    discreteL2NormReal (c • v) = |c| * discreteL2NormReal v := by
  rw [discreteL2NormReal_apply, discreteL2NormReal_apply]
  exact norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))

private lemma abs_coord_le_discreteL2NormReal {N : ℕ} (θ : Fin N → ℝ) (m : Fin N) :
    |θ m| ≤ discreteL2NormReal θ := by
  refine (sq_le_sq₀ (abs_nonneg _) (discreteL2NormReal_nonneg θ)).mp ?_
  rw [sq_abs, discreteL2NormReal_sq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (θ k)) (Finset.mem_univ m)

/-- Phase measurement vector with relative multiplicative noise level `δ` along direction `θ`. -/
noncomputable def noisyPhaseData {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ) (θ : Fin N → ℝ)
    (m : Fin N) : ℂ :=
  umes m * (1 + ((δ * θ m / discreteL2NormReal θ : ℝ) : ℂ))

theorem noisyPhaseData_def {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ) (θ : Fin N → ℝ) :
    noisyPhaseData umes δ θ = fun m : Fin N ↦
      umes m * (1 + ((δ * θ m / discreteL2NormReal θ : ℝ) : ℂ)) := by rfl

@[simp] theorem noisyPhaseData_apply {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ) (θ : Fin N → ℝ)
    (m : Fin N) :
    noisyPhaseData umes δ θ m = umes m * (1 + ((δ * θ m / discreteL2NormReal θ : ℝ) : ℂ)) := by
  rfl

/-- Zero noise leaves phase measurements unchanged. -/
theorem noisyPhaseData_zero_noise {N : ℕ} (umes : Fin N → ℂ) (θ : Fin N → ℝ) :
    noisyPhaseData umes 0 θ = umes := by ext m; simp

/-- Pointwise perturbation bound for noisy phase measurements when `θ ≠ 0`. -/
theorem norm_noisyPhaseData_sub_le {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ) {θ : Fin N → ℝ}
    (hθ : θ ≠ 0) (m : Fin N) : ‖noisyPhaseData umes δ θ m - umes m‖ ≤ |δ| * ‖umes m‖ := by
  have hnorm_pos : 0 < discreteL2NormReal θ := discreteL2NormReal_pos_of_ne_zero hθ
  have hdiff : noisyPhaseData umes δ θ m - umes m =
      umes m * ((δ * θ m / discreteL2NormReal θ : ℝ) : ℂ) := by rw [noisyPhaseData_apply]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hnorm_pos]
  calc ‖umes m‖ * (|δ| * |θ m| / discreteL2NormReal θ)
      = ‖umes m‖ * (|δ| * (|θ m| / discreteL2NormReal θ)) := by ring
    _ ≤ ‖umes m‖ * (|δ| * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((div_le_one hnorm_pos).mpr (abs_coord_le_discreteL2NormReal θ m)) (abs_nonneg δ))
        (norm_nonneg _)
    _ = |δ| * ‖umes m‖ := by ring

/-- Relative `ℓ²` perturbation bound `‖u_δ - u‖₂ ≤ |δ| * ‖u‖₂` for noisy phase measurements. -/
theorem discreteL2Norm_noisyPhaseData_sub_le {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    {θ : Fin N → ℝ} (hθ : θ ≠ 0) :
    discreteL2Norm (noisyPhaseData umes δ θ - umes) ≤ |δ| * discreteL2Norm umes := by
  refine (sq_le_sq₀ (discreteL2Norm_nonneg _)
    (mul_nonneg (abs_nonneg δ) (discreteL2Norm_nonneg umes))).mp ?_
  rw [discreteL2Norm_sq, mul_pow, sq_abs, discreteL2Norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hm_sq : ‖noisyPhaseData umes δ θ m - umes m‖ ^ 2 ≤ (|δ| * ‖umes m‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg δ) (norm_nonneg _))).mpr
      (norm_noisyPhaseData_sub_le umes δ hθ m)
  simpa only [Pi.sub_apply, mul_pow, sq_abs] using hm_sq

/-- Misfit bound for the discrete phase objective at `P γStar = umes` under noise level `δ`. -/
theorem phaseDiscreteObjective_noisyPhaseData_le {d N : ℕ} (P : (Fin d → ℝ) → Fin N → ℂ)
    (umes : Fin N → ℂ) (δ : ℝ) {θ : Fin N → ℝ} (hθ : θ ≠ 0) {γStar : Fin d → ℝ}
    (hmatch : P γStar = umes) :
    phaseDiscreteObjective N P (noisyPhaseData umes δ θ) γStar ≤
      (1 / (N : ℝ)) * (δ ^ 2 * discreteL2Norm umes ^ 2) := by
  rw [phaseDiscreteObjective_apply, hmatch]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcongr : ∑ m : Fin N, ‖umes m - noisyPhaseData umes δ θ m‖ ^ 2 =
      discreteL2Norm (noisyPhaseData umes δ θ - umes) ^ 2 := by
    rw [discreteL2Norm_sq]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Pi.sub_apply, norm_sub_rev]
  rw [hcongr]
  have hle := (sq_le_sq₀ (discreteL2Norm_nonneg _)
    (mul_nonneg (abs_nonneg δ) (discreteL2Norm_nonneg umes))).mpr
    (discreteL2Norm_noisyPhaseData_sub_le umes δ hθ)
  simpa only [mul_pow, sq_abs] using hle

/-- Phaseless squared intensity measurement model with noise level `δ` along direction `θ`. -/
noncomputable def noisyPhaselessSquaredData {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    (θ : Fin N → ℝ) (m : Fin N) : ℝ :=
  ‖umes m‖ ^ 2 + δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * θ m

theorem noisyPhaselessSquaredData_def {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ) (θ : Fin N → ℝ) :
    noisyPhaselessSquaredData umes δ θ = fun m : Fin N ↦
      ‖umes m‖ ^ 2 + δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * θ m := by rfl

@[simp] theorem noisyPhaselessSquaredData_apply {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    (θ : Fin N → ℝ) (m : Fin N) :
    noisyPhaselessSquaredData umes δ θ m =
      ‖umes m‖ ^ 2 + δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * θ m := by rfl

/-- Zero noise leaves squared intensity measurements unchanged. -/
theorem noisyPhaselessSquaredData_zero_noise {N : ℕ} (umes : Fin N → ℂ) (θ : Fin N → ℝ) :
    noisyPhaselessSquaredData umes 0 θ = fun m : Fin N ↦ ‖umes m‖ ^ 2 := by ext m; simp

/-- Exact discrete `ℓ²` norm of the phaseless squared-intensity perturbation when `θ ≠ 0`. -/
theorem discreteL2NormReal_noisyPhaselessSquaredData_sub {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    {θ : Fin N → ℝ} (hθ : θ ≠ 0) :
    discreteL2NormReal (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) =
      |δ| * discreteL2Norm umes ^ 2 / discreteL2NormReal θ := by
  have hnorm_pos : 0 < discreteL2NormReal θ := discreteL2NormReal_pos_of_ne_zero hθ
  let c : ℝ := δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2)
  have hfun : (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) = c • θ := by
    ext m
    simp only [Pi.sub_apply, noisyPhaselessSquaredData_apply, Pi.smul_apply, smul_eq_mul, c]
    ring
  rw [hfun, discreteL2NormReal_smul]
  have hnonneg : 0 ≤ discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc_abs : |c| = |δ| * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) := by
    dsimp only [c]; rw [abs_mul, abs_of_nonneg hnonneg]
  rw [hc_abs]; field_simp [hnorm_pos.ne']

/-- Specialization of `discreteL2NormReal_noisyPhaselessSquaredData_sub` to unit-norm noise
vectors `‖θ‖₂ = 1`. -/
theorem discreteL2NormReal_noisyPhaselessSquaredData_sub_of_norm_eq_one {N : ℕ}
    (umes : Fin N → ℂ) (δ : ℝ) {θ : Fin N → ℝ} (hθ : discreteL2NormReal θ = 1) :
    discreteL2NormReal (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) =
      |δ| * discreteL2Norm umes ^ 2 := by
  have hne : θ ≠ 0 := fun h0 ↦ by
    have hz := (discreteL2NormReal_eq_zero_iff θ).mpr h0; linarith
  rw [discreteL2NormReal_noisyPhaselessSquaredData_sub umes δ hne, hθ, div_one]

/-- Pointwise perturbation bound for noisy phaseless squared-intensity measurements. -/
theorem abs_noisyPhaselessSquaredData_sub_le {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    {θ : Fin N → ℝ} (hθ : θ ≠ 0) (m : Fin N) :
    |noisyPhaselessSquaredData umes δ θ m - ‖umes m‖ ^ 2| ≤
      |δ| * discreteL2Norm umes ^ 2 / discreteL2NormReal θ := by
  have hnorm_pos : 0 < discreteL2NormReal θ := discreteL2NormReal_pos_of_ne_zero hθ
  have hdiff : noisyPhaselessSquaredData umes δ θ m - ‖umes m‖ ^ 2 =
      δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * θ m := by
    rw [noisyPhaselessSquaredData_apply]; ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _) :
    0 ≤ discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2)]
  calc |δ| * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * |θ m|
      ≤ |δ| * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * discreteL2NormReal θ :=
        mul_le_mul_of_nonneg_left (abs_coord_le_discreteL2NormReal θ m)
          (mul_nonneg (abs_nonneg δ) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = |δ| * discreteL2Norm umes ^ 2 / discreteL2NormReal θ := by
        field_simp [hnorm_pos.ne']

/-- Exact projection of the phaseless intensity perturbation onto the noise vector `θ`. -/
theorem sum_noisyPhaselessSquaredData_sub_mul_noise {N : ℕ} (umes : Fin N → ℂ) (δ : ℝ)
    {θ : Fin N → ℝ} (hθ : θ ≠ 0) :
    ∑ m : Fin N, (noisyPhaselessSquaredData umes δ θ m - ‖umes m‖ ^ 2) * θ m =
      δ * discreteL2Norm umes ^ 2 := by
  have hnorm_pos : 0 < discreteL2NormReal θ := discreteL2NormReal_pos_of_ne_zero hθ
  have hterm : ∀ m : Fin N, (noisyPhaselessSquaredData umes δ θ m - ‖umes m‖ ^ 2) * θ m =
      δ * (discreteL2Norm umes ^ 2 / discreteL2NormReal θ ^ 2) * θ m ^ 2 := fun m ↦ by
    rw [noisyPhaselessSquaredData_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← discreteL2NormReal_sq θ]
  field_simp [hnorm_pos.ne']

end NoiseModels

/-! ### 2. First Benchmark Grating Profile (`M = 5`, `N = 256`, `h = 1`) -/

section ExampleOne

/-- Number of trigonometric Fourier harmonic pairs in the five-mode grating benchmark. -/
@[expose] def example41M : ℕ := 5
/-- Number of uniform near-field measurement nodes in the five-mode grating benchmark. -/
@[expose] def example41N : ℕ := 256
/-- Default measurement plane height `h = 1` in the five-mode grating benchmark. -/
@[expose] noncomputable def example41H : ℝ := 1
/-- Stopping tolerance `ε = 10^{-3}` in the five-mode grating benchmark. -/
@[expose] noncomputable def example41Tol : ℝ := 1 / 1000
/-- Maximum Broyden iteration budget in the five-mode grating benchmark. -/
@[expose] def example41ItMax : ℕ := 50
/-- Zero initial Fourier parameter guess in the five-mode grating benchmark. -/
noncomputable def example41Gamma0 : Fin 11 → ℝ := 0

/-- Unapplied definitional equality for `example41Gamma0`. -/
theorem example41Gamma0_def : example41Gamma0 = (0 : Fin 11 → ℝ) := by rfl

/-- Equivalence between `example41Tol` and scientific literal `1e-3`. -/
theorem example41_tol_eq : example41Tol = (1e-3 : ℝ) := by
  dsimp only [example41Tol]; norm_num

/-- Exact Fourier coefficient vector `γ^{(*)}` of the five-mode grating benchmark. -/
noncomputable def example41Gamma : Fin 11 → ℝ :=
  ![0, 1 / 5, 1 / 10, -(1 / 5), -(1 / 10), 1 / 10, -(1 / 5), -(1 / 10), -(1 / 5), 1 / 5, -(2 / 5)]

/-- Unapplied definitional equality for `example41Gamma`. -/
theorem example41Gamma_def : example41Gamma =
    ![0, 1 / 5, 1 / 10, -(1 / 5), -(1 / 10), 1 / 10, -(1 / 5), -(1 / 10), -(1 / 5), 1 / 5,
      -(2 / 5)] := by rfl

/-- Grating profile `f(x)` of the five-mode trigonometric benchmark. -/
noncomputable def example41Profile (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.cos x + (1 / 10 : ℝ) * Real.sin x -
    (1 / 5 : ℝ) * Real.cos (2 * x) - (1 / 10 : ℝ) * Real.sin (2 * x) +
    (1 / 10 : ℝ) * Real.cos (3 * x) - (1 / 5 : ℝ) * Real.sin (3 * x) -
    (1 / 10 : ℝ) * Real.cos (4 * x) - (1 / 5 : ℝ) * Real.sin (4 * x) +
    (1 / 5 : ℝ) * Real.cos (5 * x) - (2 / 5 : ℝ) * Real.sin (5 * x)

theorem example41Profile_def : example41Profile = fun x : ℝ ↦
    (1 / 5 : ℝ) * Real.cos x + (1 / 10 : ℝ) * Real.sin x -
      (1 / 5 : ℝ) * Real.cos (2 * x) - (1 / 10 : ℝ) * Real.sin (2 * x) +
      (1 / 10 : ℝ) * Real.cos (3 * x) - (1 / 5 : ℝ) * Real.sin (3 * x) -
      (1 / 10 : ℝ) * Real.cos (4 * x) - (1 / 5 : ℝ) * Real.sin (4 * x) +
      (1 / 5 : ℝ) * Real.cos (5 * x) - (2 / 5 : ℝ) * Real.sin (5 * x) := by rfl

@[simp] theorem example41Profile_apply (x : ℝ) : example41Profile x =
    (1 / 5 : ℝ) * Real.cos x + (1 / 10 : ℝ) * Real.sin x -
      (1 / 5 : ℝ) * Real.cos (2 * x) - (1 / 10 : ℝ) * Real.sin (2 * x) +
      (1 / 10 : ℝ) * Real.cos (3 * x) - (1 / 5 : ℝ) * Real.sin (3 * x) -
      (1 / 10 : ℝ) * Real.cos (4 * x) - (1 / 5 : ℝ) * Real.sin (4 * x) +
      (1 / 5 : ℝ) * Real.cos (5 * x) - (2 / 5 : ℝ) * Real.sin (5 * x) := by rfl

/-- Identification of `example41Profile` with `fourierProfile 5 example41Gamma`. -/
theorem example41_eq_fourierProfile :
    example41Profile = fourierProfile 5 example41Gamma := by
  ext x
  rw [example41Profile_apply, fourierProfile_apply, Fin.sum_univ_five]
  norm_num [example41Gamma]
  ring

/-- Regularity and `2π`-periodicity of `example41Profile`. -/
theorem isGratingProfile_example41 : IsGratingProfile (2 * Real.pi) example41Profile := by
  rw [example41_eq_fourierProfile, isGratingProfile_iff]
  exact ⟨contDiff_fourierProfile 5 example41Gamma 2, fourierProfile_periodic 5 example41Gamma⟩

/-- Exact recovery of the zeroth Fourier mode of `example41Profile`. -/
theorem fourierCoeffZero_example41 : fourierCoeffZero example41Profile = 0 := by
  rw [example41_eq_fourierProfile, fourierCoeffZero_fourierProfile]; rfl

/-- Exact recovery of the `k`-th cosine Fourier coefficient of `example41Profile`. -/
theorem fourierCoeffCos_example41 (k : Fin 5) :
    fourierCoeffCos example41Profile (k.1 + 1) = example41Gamma ⟨2 * k.1 + 1, by omega⟩ := by
  rw [example41_eq_fourierProfile]; exact fourierCoeffCos_fourierProfile 5 example41Gamma k

/-- Exact recovery of the `k`-th sine Fourier coefficient of `example41Profile`. -/
theorem fourierCoeffSin_example41 (k : Fin 5) :
    fourierCoeffSin example41Profile (k.1 + 1) = example41Gamma ⟨2 * k.1 + 2, by omega⟩ := by
  rw [example41_eq_fourierProfile]; exact fourierCoeffSin_fourierProfile 5 example41Gamma k

/-- Global `ℓ¹`-amplitude bound `|example41Profile x| ≤ 9 / 5` on `ℝ`. -/
theorem abs_example41Profile_le (x : ℝ) : |example41Profile x| ≤ (9 / 5 : ℝ) := by
  rw [example41Profile_apply, abs_le]
  constructor <;>
    linarith [Real.neg_one_le_cos x, Real.cos_le_one x, Real.neg_one_le_sin x, Real.sin_le_one x,
      Real.neg_one_le_cos (2 * x), Real.cos_le_one (2 * x), Real.neg_one_le_sin (2 * x),
      Real.sin_le_one (2 * x), Real.neg_one_le_cos (3 * x), Real.cos_le_one (3 * x),
      Real.neg_one_le_sin (3 * x), Real.sin_le_one (3 * x), Real.neg_one_le_cos (4 * x),
      Real.cos_le_one (4 * x), Real.neg_one_le_sin (4 * x), Real.sin_le_one (4 * x),
      Real.neg_one_le_cos (5 * x), Real.cos_le_one (5 * x), Real.neg_one_le_sin (5 * x),
      Real.sin_le_one (5 * x)]

private lemma re_hermitian_cexp_pair (a b : ℝ) (k : ℕ) (x : ℝ) :
    (((a : ℂ) + (b : ℂ) * Complex.I) * (Complex.exp (Complex.I * (x : ℂ))) ^ k +
      ((a : ℂ) - (b : ℂ) * Complex.I) * ((Complex.exp (Complex.I * (x : ℂ)))⁻¹) ^ k).re =
      2 * a * Real.cos ((k : ℝ) * x) - 2 * b * Real.sin ((k : ℝ) * x) := by
  have hz_pow : (Complex.exp (Complex.I * (x : ℂ))) ^ k =
      (Real.cos ((k : ℝ) * x) : ℂ) + (Real.sin ((k : ℝ) * x) : ℂ) * Complex.I := by
    rw [← Complex.exp_nat_mul, show ((k : ℕ) : ℂ) * (Complex.I * (x : ℂ)) =
      (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hw_pow : ((Complex.exp (Complex.I * (x : ℂ)))⁻¹) ^ k =
      (Real.cos ((k : ℝ) * x) : ℂ) - (Real.sin ((k : ℝ) * x) : ℂ) * Complex.I := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, show ((k : ℕ) : ℂ) * -(Complex.I * (x : ℂ)) =
      (((-((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hz_pow, hw_pow]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Global strict upper bound `example41Profile x < 1`, confirming the standing geometric height
condition `f(x) < h` at `h = 1`. -/
theorem example41Profile_lt_one (x : ℝ) : example41Profile x < 1 := by
  let z : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_star : starRingEnd ℂ z = z⁻¹ := by
    dsimp only [z]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_neg]
    ring_nf
  let P : ℂ := (-6 + 12 * Complex.I) + (3 + 9 * Complex.I) * z + (-2 + 6 * Complex.I) * z ^ 2 +
    (3 + 4 * Complex.I) * z ^ 3 + (-8 - 4 * Complex.I) * z ^ 4 + 42 * z ^ 5
  have hPstar : star P = (-6 - 12 * Complex.I) + (3 - 9 * Complex.I) * z⁻¹ +
      (-2 - 6 * Complex.I) * (z⁻¹) ^ 2 + (3 - 4 * Complex.I) * (z⁻¹) ^ 3 +
      (-8 + 4 * Complex.I) * (z⁻¹) ^ 4 + 42 * (z⁻¹) ^ 5 := by
    dsimp only [P]; rw [Complex.star_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, Complex.conj_I, hz_star]
    ring
  have hpoly : P * star P = (2179 : ℂ) +
      ((-220 + 108 * Complex.I) * z ^ 1 + (-220 - 108 * Complex.I) * (z⁻¹) ^ 1) +
      ((247 - 139 * Complex.I) * z ^ 2 + (247 + 139 * Complex.I) * (z⁻¹) ^ 2) +
      ((-114 - 252 * Complex.I) * z ^ 3 + (-114 + 252 * Complex.I) * (z⁻¹) ^ 3) +
      ((126 - 258 * Complex.I) * z ^ 4 + (126 + 258 * Complex.I) * (z⁻¹) ^ 4) +
      ((-252 - 504 * Complex.I) * z ^ 5 + (-252 + 504 * Complex.I) * (z⁻¹) ^ 5) := by
    rw [hPstar]; dsimp only [P]
    field_simp [hz_ne]; ring_nf; simp only [Complex.I_sq]; ring
  have hPnorm_sq : ‖P‖ ^ 2 = (P * star P).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hpair : ∀ (a b : ℝ) (k : ℕ),
      (((a : ℂ) + (b : ℂ) * Complex.I) * z ^ k +
        ((a : ℂ) - (b : ℂ) * Complex.I) * (z⁻¹) ^ k).re =
        2 * a * Real.cos ((k : ℝ) * x) - 2 * b * Real.sin ((k : ℝ) * x) :=
    fun a b k ↦ re_hermitian_cexp_pair a b k x
  have h1 := hpair (-220) 108 1; have h2 := hpair 247 (-139) 2
  have h3 := hpair (-114) (-252) 3; have h4 := hpair 126 (-258) 4
  have h5 := hpair (-252) (-504) 5
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at h1 h2 h3 h4 h5
  have hre : (P * star P).re = 2179 - 440 * Real.cos x - 216 * Real.sin x +
      494 * Real.cos (2 * x) + 278 * Real.sin (2 * x) - 228 * Real.cos (3 * x) +
      504 * Real.sin (3 * x) + 252 * Real.cos (4 * x) + 516 * Real.sin (4 * x) -
      504 * Real.cos (5 * x) + 1008 * Real.sin (5 * x) := by
    rw [hpoly]
    simp only [Complex.add_re, Complex.re_ofNat, ← sub_eq_add_neg, neg_mul,
      sub_neg_eq_add] at h1 h2 h3 h4 h5 ⊢
    linarith
  have hid : 2500 * (1 - example41Profile x) = ‖P‖ ^ 2 +
      (321 - 60 * Real.cos x - 34 * Real.sin x + 6 * Real.cos (2 * x) -
        28 * Real.sin (2 * x) - 22 * Real.cos (3 * x) - 4 * Real.sin (3 * x) -
        2 * Real.cos (4 * x) - 16 * Real.sin (4 * x) + 4 * Real.cos (5 * x) -
        8 * Real.sin (5 * x)) := by
    rw [hPnorm_sq, hre, example41Profile_apply]; ring
  have hPnonneg : 0 ≤ ‖P‖ ^ 2 := sq_nonneg _
  linarith [Real.neg_one_le_cos x, Real.cos_le_one x, Real.neg_one_le_sin x, Real.sin_le_one x,
    Real.neg_one_le_cos (2 * x), Real.cos_le_one (2 * x), Real.neg_one_le_sin (2 * x),
    Real.sin_le_one (2 * x), Real.neg_one_le_cos (3 * x), Real.cos_le_one (3 * x),
    Real.neg_one_le_sin (3 * x), Real.sin_le_one (3 * x), Real.neg_one_le_cos (4 * x),
    Real.cos_le_one (4 * x), Real.neg_one_le_sin (4 * x), Real.sin_le_one (4 * x),
    Real.neg_one_le_cos (5 * x), Real.cos_le_one (5 * x), Real.neg_one_le_sin (5 * x),
    Real.sin_le_one (5 * x)]

end ExampleOne

/-! ### 3. Second Benchmark Grating Profile (`M = 3`, `N = 256`, `h = 0.8`) -/

section ExampleTwo

/-- Number of trigonometric Fourier harmonic pairs in the three-mode grating benchmark. -/
@[expose] def example42M : ℕ := 3
/-- Number of uniform near-field measurement nodes in the three-mode grating benchmark. -/
@[expose] def example42N : ℕ := 256
/-- Measurement plane height `h = 0.8` in the three-mode phaseless grating benchmark. -/
@[expose] noncomputable def example42H : ℝ := 4 / 5
/-- Stopping tolerance `ε = 10^{-3}` in the three-mode grating benchmark. -/
@[expose] noncomputable def example42Tol : ℝ := 1 / 1000
/-- Maximum Broyden iteration budget in the three-mode grating benchmark. -/
@[expose] def example42ItMax : ℕ := 50
/-- Zero initial Fourier parameter guess in the three-mode grating benchmark. -/
noncomputable def example42Gamma0 : Fin 7 → ℝ := 0

/-- Unapplied definitional equality for `example42Gamma0`. -/
theorem example42Gamma0_def : example42Gamma0 = (0 : Fin 7 → ℝ) := by rfl

/-- Equivalence between `example42Tol` and scientific literal `1e-3`. -/
theorem example42_tol_eq : example42Tol = (1e-3 : ℝ) := by
  dsimp only [example42Tol]; norm_num

/-- Exact Fourier coefficient vector `γ^{(*)}` of the three-mode grating benchmark. -/
noncomputable def example42Gamma : Fin 7 → ℝ := ![0, 0, 1 / 5, 1 / 10, 0, 0, 3 / 10]

/-- Unapplied definitional equality for `example42Gamma`. -/
theorem example42Gamma_def : example42Gamma = ![0, 0, 1 / 5, 1 / 10, 0, 0, 3 / 10] := by rfl

/-- Grating profile `f(x)` of the three-mode phaseless benchmark. -/
noncomputable def example42Profile (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.sin x + (1 / 10 : ℝ) * Real.cos (2 * x) + (3 / 10 : ℝ) * Real.sin (3 * x)

theorem example42Profile_def : example42Profile = fun x : ℝ ↦
    (1 / 5 : ℝ) * Real.sin x + (1 / 10 : ℝ) * Real.cos (2 * x) +
      (3 / 10 : ℝ) * Real.sin (3 * x) := by rfl

@[simp] theorem example42Profile_apply (x : ℝ) : example42Profile x =
    (1 / 5 : ℝ) * Real.sin x + (1 / 10 : ℝ) * Real.cos (2 * x) +
      (3 / 10 : ℝ) * Real.sin (3 * x) := by rfl

/-- Identification of `example42Profile` with `fourierProfile 3 example42Gamma`. -/
theorem example42_eq_fourierProfile :
    example42Profile = fourierProfile 3 example42Gamma := by
  ext x
  rw [example42Profile_apply, fourierProfile_apply, Fin.sum_univ_three]
  norm_num [example42Gamma]

/-- Regularity and `2π`-periodicity of `example42Profile`. -/
theorem isGratingProfile_example42 : IsGratingProfile (2 * Real.pi) example42Profile := by
  rw [example42_eq_fourierProfile, isGratingProfile_iff]
  exact ⟨contDiff_fourierProfile 3 example42Gamma 2, fourierProfile_periodic 3 example42Gamma⟩

/-- Exact recovery of the zeroth Fourier mode of `example42Profile`. -/
theorem fourierCoeffZero_example42 : fourierCoeffZero example42Profile = 0 := by
  rw [example42_eq_fourierProfile, fourierCoeffZero_fourierProfile]; rfl

/-- Exact recovery of the `k`-th cosine Fourier coefficient of `example42Profile`. -/
theorem fourierCoeffCos_example42 (k : Fin 3) :
    fourierCoeffCos example42Profile (k.1 + 1) = example42Gamma ⟨2 * k.1 + 1, by omega⟩ := by
  rw [example42_eq_fourierProfile]; exact fourierCoeffCos_fourierProfile 3 example42Gamma k

/-- Exact recovery of the `k`-th sine Fourier coefficient of `example42Profile`. -/
theorem fourierCoeffSin_example42 (k : Fin 3) :
    fourierCoeffSin example42Profile (k.1 + 1) = example42Gamma ⟨2 * k.1 + 2, by omega⟩ := by
  rw [example42_eq_fourierProfile]; exact fourierCoeffSin_fourierProfile 3 example42Gamma k

/-- Global `ℓ¹`-amplitude bound `|example42Profile x| ≤ 3 / 5` on `ℝ`. -/
theorem abs_example42Profile_le (x : ℝ) : |example42Profile x| ≤ (3 / 5 : ℝ) := by
  rw [example42Profile_apply, abs_le]
  constructor <;>
    linarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos (2 * x),
      Real.cos_le_one (2 * x), Real.neg_one_le_sin (3 * x), Real.sin_le_one (3 * x)]

/-- Global strict height bound `example42Profile x < 4 / 5`. -/
theorem example42Profile_lt_h (x : ℝ) : example42Profile x < (4 / 5 : ℝ) := by
  have hx := (le_abs_self (example42Profile x)).trans (abs_example42Profile_le x)
  linarith

/-- Global strict height bound `example42Profile x < example42H`. -/
theorem example42Profile_lt_example42_h (x : ℝ) : example42Profile x < example42H :=
  example42Profile_lt_h x

end ExampleTwo

/-! ### 4. Non-Vacuity Witnesses for Geometric and Noisy Benchmark Setups -/

section NonVacuity

private lemma nonvacuity_cell_nonempty {f : ℝ → ℝ} {h : ℝ} (hf : ∀ x : ℝ, f x < h) :
    (gratingCellOmegaH f (2 * Real.pi) h).Nonempty := by
  refine ⟨Elasticity.planarRealVecMk Real.pi ((f Real.pi + h) / 2), ?_⟩
  simp only [mem_gratingCellOmegaH_iff, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos],
    by linarith [hf Real.pi], by linarith [hf Real.pi]⟩

private lemma nonvacuity_surface_nonempty (f : ℝ → ℝ) :
    (gratingSurfaceGamma f (2 * Real.pi)).Nonempty := by
  refine ⟨Elasticity.planarRealVecMk Real.pi (f Real.pi), ?_⟩
  simp only [mem_gratingSurfaceGamma_iff, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos], trivial⟩

private lemma nonvacuity_top_nonempty (h : ℝ) :
    (gratingTopGammaH (2 * Real.pi) h).Nonempty := by
  refine ⟨Elasticity.planarRealVecMk Real.pi h, ?_⟩
  simp only [mem_gratingTopGammaH_iff, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos], trivial⟩

private lemma nonvacuity_grid_and_noise_256 :
    (∀ m : Fin 256, 0 < observationPoint 256 (m.1 + 1) ∧
      observationPoint 256 (m.1 + 1) ≤ 2 * Real.pi) ∧
    ∃ (umes : Fin 256 → ℂ) (θ : Fin 256 → ℝ),
      umes ≠ 0 ∧ discreteL2NormReal θ = 1 ∧
        (∀ δ : ℝ,
          discreteL2Norm (noisyPhaseData umes δ θ - umes) ≤ |δ| * discreteL2Norm umes ∧
          discreteL2NormReal (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) =
            |δ| * discreteL2Norm umes ^ 2) := by
  let umes : Fin 256 → ℂ := fun m ↦
    Complex.exp (Complex.I * (observationPoint 256 (m.1 + 1) : ℂ))
  let θ : Fin 256 → ℝ := fun _ ↦ (1 / 16 : ℝ)
  have hθ_norm : discreteL2NormReal θ = 1 := by
    rw [discreteL2NormReal_eq_sqrt]; dsimp only [θ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; norm_num [θ] at h1
  have humes_ne : umes ≠ 0 := fun h0 ↦ Complex.exp_ne_zero _ (congrFun h0 0)
  refine ⟨fun m ↦ ?_, umes, θ, humes_ne, hθ_norm, fun δ ↦
    ⟨discreteL2Norm_noisyPhaseData_sub_le umes δ hθ_ne,
      discreteL2NormReal_noisyPhaselessSquaredData_sub_of_norm_eq_one umes δ hθ_norm⟩⟩
  rw [observationPoint_apply]
  have hm1 : (0 : ℝ) < ((m.1 + 1 : ℕ) : ℝ) := by positivity
  have hm2 : ((m.1 + 1 : ℕ) : ℝ) ≤ (256 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  have hN : (0 : ℝ) < (256 : ℝ) := by norm_num
  exact ⟨div_pos (mul_pos (by positivity [Real.pi_pos]) hm1) hN,
    (div_le_iff₀ hN).mpr (by nlinarith [Real.pi_pos])⟩

/-- Genuine non-vacuity witness for the five-mode grating benchmark (`M = 5`, `N = 256`,
`h = 1`, `ε = 10^{-3}`, `IT_Max = 50`) verifying all geometric cell conditions, uniform grid
placement, Fourier representation, and both phase and phaseless noise bounds. -/
theorem example41_numerical_witness (γSeq : ℕ → Fin 11 → ℝ) :
    IsGratingProfile (2 * Real.pi) example41Profile ∧
      example41Profile = fourierProfile example41M example41Gamma ∧
      (∀ x : ℝ, example41Profile x < example41H) ∧
      (gratingCellOmegaH example41Profile (2 * Real.pi) example41H).Nonempty ∧
      (gratingSurfaceGamma example41Profile (2 * Real.pi)).Nonempty ∧
      (gratingTopGammaH (2 * Real.pi) example41H).Nonempty ∧
      (∀ m : Fin example41N, 0 < observationPoint example41N (m.1 + 1) ∧
        observationPoint example41N (m.1 + 1) ≤ 2 * Real.pi) ∧
      broydenStopStep example41Tol example41ItMax γSeq ≤ example41ItMax ∧
      ∃ (umes : Fin example41N → ℂ) (θ : Fin example41N → ℝ),
        umes ≠ 0 ∧ discreteL2NormReal θ = 1 ∧
          (∀ δ : ℝ,
            discreteL2Norm (noisyPhaseData umes δ θ - umes) ≤ |δ| * discreteL2Norm umes ∧
            discreteL2NormReal (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) =
              |δ| * discreteL2Norm umes ^ 2) :=
  ⟨isGratingProfile_example41, example41_eq_fourierProfile, example41Profile_lt_one,
    nonvacuity_cell_nonempty example41Profile_lt_one,
    nonvacuity_surface_nonempty example41Profile, nonvacuity_top_nonempty example41H,
    nonvacuity_grid_and_noise_256.1,
    broydenStopStep_le example41Tol example41ItMax γSeq, nonvacuity_grid_and_noise_256.2⟩

/-- Genuine non-vacuity witness for the three-mode phaseless grating benchmark (`M = 3`,
`N = 256`, `h = 0.8`, `ε = 10^{-3}`, `IT_Max = 50`) verifying all geometric cell conditions,
uniform grid placement, Fourier representation, and exact noisy measurement bounds. -/
theorem example42_numerical_witness (γSeq : ℕ → Fin 7 → ℝ) :
    IsGratingProfile (2 * Real.pi) example42Profile ∧
      example42Profile = fourierProfile example42M example42Gamma ∧
      (∀ x : ℝ, example42Profile x < example42H) ∧
      (gratingCellOmegaH example42Profile (2 * Real.pi) example42H).Nonempty ∧
      (gratingSurfaceGamma example42Profile (2 * Real.pi)).Nonempty ∧
      (gratingTopGammaH (2 * Real.pi) example42H).Nonempty ∧
      (∀ m : Fin example42N, 0 < observationPoint example42N (m.1 + 1) ∧
        observationPoint example42N (m.1 + 1) ≤ 2 * Real.pi) ∧
      broydenStopStep example42Tol example42ItMax γSeq ≤ example42ItMax ∧
      ∃ (umes : Fin example42N → ℂ) (θ : Fin example42N → ℝ),
        umes ≠ 0 ∧ discreteL2NormReal θ = 1 ∧
          (∀ δ : ℝ,
            discreteL2Norm (noisyPhaseData umes δ θ - umes) ≤ |δ| * discreteL2Norm umes ∧
            discreteL2NormReal (noisyPhaselessSquaredData umes δ θ - fun m ↦ ‖umes m‖ ^ 2) =
              |δ| * discreteL2Norm umes ^ 2) :=
  ⟨isGratingProfile_example42, example42_eq_fourierProfile, example42Profile_lt_example42_h,
    nonvacuity_cell_nonempty example42Profile_lt_example42_h,
    nonvacuity_surface_nonempty example42Profile, nonvacuity_top_nonempty example42H,
    nonvacuity_grid_and_noise_256.1,
    broydenStopStep_le example42Tol example42ItMax γSeq, nonvacuity_grid_and_noise_256.2⟩

end NonVacuity

end Papers.arxiv_2404_07763

end
