module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Papapantoleon, Jasper Rou, "A
   time-stepping deep gradient flow method for option pricing in (rough) diffusion models",
   arXiv:2403.00746 (v1), https://arxiv.org/abs/2403.00746. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_00746.DivergenceOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diffusion Model Generators in Divergence Form: Black--Scholes, Heston, and Lifted Heston

This module formalizes Section 4 (`sec:examples`) of Papapantoleon and Rou
(`arXiv:2403.00746v1`), deriving the divergence-form diffusion matrices `A` and modified drift
vectors `b` and verifying symmetry and positive semi-definiteness of `A` for the Black--Scholes,
Heston, and lifted Heston option pricing PDEs.

## Main declarations

- `Papers.«arxiv-2403.00746».bsNonDivGenerator`, `Papers.«arxiv-2403.00746».bsDiffusionMatrix`,
  `Papers.«arxiv-2403.00746».bsModifiedDrift`: non-divergence generator, diffusion matrix, and
  modified drift for the one-dimensional Black--Scholes model (`n = 0`).
- `Papers.«arxiv-2403.00746».bs_modifiedDrift_eq`,
  `Papers.«arxiv-2403.00746».bs_generator_eq_div_form`,
  `Papers.«arxiv-2403.00746».bs_diffusionMatrix_isSymm`,
  `Papers.«arxiv-2403.00746».bs_diffusionMatrix_posSemidef`: divergence-form splitting and
  symmetric positive semi-definiteness for the Black--Scholes diffusion matrix.
- `Papers.«arxiv-2403.00746».hestonNonDivGenerator`,
  `Papers.«arxiv-2403.00746».hestonDiffusionMatrix`,
  `Papers.«arxiv-2403.00746».hestonModifiedDrift`: non-divergence generator, `2 × 2` diffusion
  matrix, and modified drift for the Heston model (`n = 1`).
- `Papers.«arxiv-2403.00746».heston_modifiedDrift_eq`,
  `Papers.«arxiv-2403.00746».heston_generator_eq_div_form`,
  `Papers.«arxiv-2403.00746».heston_diffusionMatrix_isSymm`,
  `Papers.«arxiv-2403.00746».heston_diffusionMatrix_posSemidef`: divergence-form splitting and
  symmetric positive semi-definiteness for `v ≥ 0` and `|ρ| ≤ 1`.
- `Papers.«arxiv-2403.00746».liftedHestonMeanVariance`,
  `Papers.«arxiv-2403.00746».liftedHestonTimeReversedVariance`,
  `Papers.«arxiv-2403.00746».liftedHestonNonDivGenerator`,
  `Papers.«arxiv-2403.00746».liftedHestonDiffusionMatrix`,
  `Papers.«arxiv-2403.00746».liftedHestonModifiedDrift`: mean variance curve `g^n(t)`,
  time-reversed aggregate variance `\tilde{V}_\tau^n`, non-divergence generator, `(n + 1) × (n + 1)`
  diffusion matrix, and modified drift for the multifactor lifted Heston model.
- `Papers.«arxiv-2403.00746».liftedHestonMeanVariance_eq_of_ne_zero`,
  `Papers.«arxiv-2403.00746».liftedHeston_modifiedDrift_eq`,
  `Papers.«arxiv-2403.00746».liftedHeston_generator_eq_div_form`,
  `Papers.«arxiv-2403.00746».liftedHeston_diffusionMatrix_isSymm`,
  `Papers.«arxiv-2403.00746».liftedHeston_diffusionMatrix_posSemidef`: closed-form mean curve,
  divergence-form splitting, and symmetric positive semi-definiteness for `\tilde{V}_\tau^n ≥ 0`
  and `|ρ| ≤ 1`.

## Source correspondence

- `sec:BS`: `bsNonDivGenerator`, `bsDiffusionMatrix`, `bsModifiedDrift`, `bs_modifiedDrift_eq`,
  `bs_generator_eq_div_form`, `bs_diffusionMatrix_isSymm`, `bs_diffusionMatrix_posSemidef`.
- `sec:heston`: `hestonNonDivGenerator`, `hestonDiffusionMatrix`, `hestonModifiedDrift`,
  `heston_modifiedDrift_eq`, `heston_generator_eq_div_form`, `heston_diffusionMatrix_isSymm`,
  `heston_diffusionMatrix_posSemidef`.
- `sec:lifted_Heston` (`eq:Vni`, `eq:Vn`): `liftedHestonMeanVariance`,
  `liftedHestonMeanVariance_eq_of_ne_zero`, `liftedHestonTimeReversedVariance`,
  `liftedHestonNonDivGenerator`, `liftedHestonDiffusionMatrix`, `liftedHestonModifiedDrift`,
  `liftedHeston_modifiedDrift_eq`, `liftedHeston_generator_eq_div_form`,
  `liftedHeston_diffusionMatrix_isSymm`, `liftedHeston_diffusionMatrix_posSemidef`.
-/

namespace Papers.arxiv_2403_00746

open scoped Matrix

public section

/-! ### Coordinate Calculus and Quadratic Form Helpers -/

private theorem differentiableAt_coord {m : ℕ} (k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    DifferentiableAt ℝ (fun y : Fin (m + 1) → ℝ ↦ y k) x :=
  differentiableAt_pi.mp differentiableAt_id k

private theorem differentiableAt_coord_sq {m : ℕ} (k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    DifferentiableAt ℝ (fun y : Fin (m + 1) → ℝ ↦ (y k) ^ 2) x := by
  have hsq : (fun y : Fin (m + 1) → ℝ ↦ (y k) ^ 2) = fun y ↦ y k * y k := by
    ext y
    ring
  rw [hsq]
  exact (differentiableAt_coord k x).mul (differentiableAt_coord k x)

private theorem contDiff_coord {m : ℕ} (k : Fin (m + 1)) :
    ContDiff ℝ 1 (fun y : Fin (m + 1) → ℝ ↦ y k) :=
  contDiff_pi.mp contDiff_id k

private theorem partialDeriv_const {m : ℕ} (j : Fin (m + 1)) (c : ℝ) (x : Fin (m + 1) → ℝ) :
    partialDeriv j (fun _ : Fin (m + 1) → ℝ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

private theorem partialDeriv_coord {m : ℕ} (j k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    partialDeriv j (fun y : Fin (m + 1) → ℝ ↦ y k) x = (Pi.single j 1 : Fin (m + 1) → ℝ) k := by
  have hproj : (fun y : Fin (m + 1) → ℝ ↦ y k) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k := rfl
  simp [partialDeriv_apply, hproj, ContinuousLinearMap.fderiv]

private theorem partialDeriv_add {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ)
    {f g : (Fin (m + 1) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv j (fun y ↦ f y + g y) x = partialDeriv j f x + partialDeriv j g x := by
  change (fderiv ℝ (f + g) x) (Pi.single j 1) = _
  simp [partialDeriv_apply, fderiv_add hf hg]

private theorem partialDeriv_mul {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ)
    {f g : (Fin (m + 1) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv j (fun y ↦ f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  change (fderiv ℝ (f * g) x) (Pi.single j 1) = _
  simp only [partialDeriv_apply, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_const_mul {m : ℕ} (j : Fin (m + 1)) (c : ℝ)
    (x : Fin (m + 1) → ℝ) {f : (Fin (m + 1) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv j (fun y ↦ c * f y) x = c * partialDeriv j f x := by
  rw [partialDeriv_mul (f := fun _ ↦ c) (g := f) j x (differentiableAt_const c) hf,
    partialDeriv_const, zero_mul, zero_add]

private theorem partialDeriv_coord_sq {m : ℕ} (j k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    partialDeriv j (fun y : Fin (m + 1) → ℝ ↦ (y k) ^ 2) x =
      2 * x k * (Pi.single j 1 : Fin (m + 1) → ℝ) k := by
  have hsq : (fun y : Fin (m + 1) → ℝ ↦ (y k) ^ 2) = fun y ↦ y k * y k := by
    ext y
    ring
  rw [hsq, partialDeriv_mul (f := fun y ↦ y k) (g := fun y ↦ y k) j x
      (differentiableAt_coord k x) (differentiableAt_coord k x),
    partialDeriv_coord]
  ring

private theorem partialDeriv_coord_mul_coord {m : ℕ} (j k l : Fin (m + 1))
    (x : Fin (m + 1) → ℝ) :
    partialDeriv j (fun y : Fin (m + 1) → ℝ ↦ y k * y l) x =
      (Pi.single j 1 : Fin (m + 1) → ℝ) k * x l + x k * (Pi.single j 1 : Fin (m + 1) → ℝ) l := by
  rw [partialDeriv_mul (f := fun y ↦ y k) (g := fun y ↦ y l) j x
      (differentiableAt_coord k x) (differentiableAt_coord l x),
    partialDeriv_coord, partialDeriv_coord]

private theorem partialDeriv_fun_mul_coord {m : ℕ} (j k : Fin (m + 1)) (x : Fin (m + 1) → ℝ)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv j (fun y : Fin (m + 1) → ℝ ↦ f y * y k) x =
      partialDeriv j f x * x k + f x * (Pi.single j 1 : Fin (m + 1) → ℝ) k := by
  rw [partialDeriv_mul (f := f) (g := fun y ↦ y k) j x hf (differentiableAt_coord k x),
    partialDeriv_coord]

private theorem partialDeriv_sum {m : ℕ} {ι : Type*} (s : Finset ι) (j : Fin (m + 1))
    (x : Fin (m + 1) → ℝ)
    {f : ι → (Fin (m + 1) → ℝ) → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv j (f i) x := by
  have hs : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    ext y
    simp
  simp only [partialDeriv_apply, hs, fderiv_sum hf, sum_apply]

private theorem secondPartialDeriv_comm {m : ℕ} {u : (Fin (m + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    secondPartialDeriv i j u x = secondPartialDeriv j i u x := by
  have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt
  have hsym := h2.isSymmSndFDerivAt (𝕜 := ℝ) (by norm_num)
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hfd_j : fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single j 1)) x =
      (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single j 1) := by
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  have hfd_i : fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single i 1)) x =
      (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single i 1) := by
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  simp only [secondPartialDeriv_apply, partialDeriv_def, partialDeriv_apply, hfd_j, hfd_i,
    ContinuousLinearMap.flip_apply]
  exact hsym.eq (Pi.single i 1) (Pi.single j 1)

private theorem quadratic_bound_of_abs_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (A B : ℝ) :
    0 ≤ A ^ 2 + 2 * ρ * A * B + B ^ 2 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by
    have hρ2 : ρ ^ 2 ≤ 1 := by
      nlinarith [sq_abs ρ, abs_nonneg ρ]
    linarith
  have hid : A ^ 2 + 2 * ρ * A * B + B ^ 2 = (A + ρ * B) ^ 2 + (1 - ρ ^ 2) * B ^ 2 := by ring
  rw [hid]
  positivity

/-! ### Subsection 4.1: Black--Scholes Model -/

/-- Non-divergence option pricing generator for the Black--Scholes model (`n = 0`):
`𝒜u = -(1/2) σ² x² ∂²u/∂x² - r x ∂u/∂x`. -/
@[expose]
noncomputable def bsNonDivGenerator (r σ : ℝ) (u : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  -(1 / 2) * σ ^ 2 * (x 0) ^ 2 * secondPartialDeriv 0 0 u x - r * (x 0) * partialDeriv 0 u x

theorem bsNonDivGenerator_def (r σ : ℝ) (u : (Fin 1 → ℝ) → ℝ) :
    bsNonDivGenerator r σ u = fun x ↦
      -(1 / 2) * σ ^ 2 * (x 0) ^ 2 * secondPartialDeriv 0 0 u x - r * (x 0) * partialDeriv 0 u x :=
  rfl

@[simp]
theorem bsNonDivGenerator_apply (r σ : ℝ) (u : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    bsNonDivGenerator r σ u x =
      -(1 / 2) * σ ^ 2 * (x 0) ^ 2 * secondPartialDeriv 0 0 u x - r * (x 0) * partialDeriv 0 u x :=
  rfl

/-- `1 × 1` divergence-form diffusion matrix `A(x) = [(1/2) σ² x₀²]` for the Black--Scholes
model. -/
@[expose]
noncomputable def bsDiffusionMatrix (σ : ℝ) (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ (1 / 2) * σ ^ 2 * (x 0) ^ 2

theorem bsDiffusionMatrix_def (σ : ℝ) :
    bsDiffusionMatrix σ = fun x _ _ ↦ (1 / 2) * σ ^ 2 * (x 0) ^ 2 :=
  rfl

@[simp]
theorem bsDiffusionMatrix_apply (σ : ℝ) (x : Fin 1 → ℝ) (i j : Fin 1) :
    bsDiffusionMatrix σ x i j = (1 / 2) * σ ^ 2 * (x 0) ^ 2 :=
  rfl

/-- Modified drift vector `b(x) = [(σ² - r) x₀]` for the Black--Scholes model. -/
@[expose]
noncomputable def bsModifiedDrift (r σ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (σ ^ 2 - r) * (x 0)

theorem bsModifiedDrift_def (r σ : ℝ) :
    bsModifiedDrift r σ = fun x _ ↦ (σ ^ 2 - r) * (x 0) :=
  rfl

@[simp]
theorem bsModifiedDrift_apply (r σ : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    bsModifiedDrift r σ x i = (σ ^ 2 - r) * (x 0) :=
  rfl

/-- The Black--Scholes modified drift `β + ∂a/∂x` equals `bsModifiedDrift r σ`. -/
theorem bs_modifiedDrift_eq (r σ : ℝ) (x : Fin 1 → ℝ) :
    modifiedDrift (bsDiffusionMatrix σ) (fun y _ ↦ -r * y 0) x = bsModifiedDrift r σ x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
  simp only [modifiedDrift_apply, bsDiffusionMatrix_apply, bsModifiedDrift_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [partialDeriv_const_mul (f := fun y : Fin 1 → ℝ ↦ (y 0) ^ 2) 0 ((1 / 2) * σ ^ 2) x
      (differentiableAt_coord_sq 0 x),
    partialDeriv_coord_sq]
  simp only [Pi.single_eq_same]
  ring

/-- Equivalence of the non-divergence and divergence-form Black--Scholes generators for `C^2`
functions `u`. -/
theorem bs_generator_eq_div_form (r σ : ℝ) {u : (Fin 1 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Fin 1 → ℝ) :
    bsNonDivGenerator r σ u x =
      divGenerator (bsDiffusionMatrix σ) (bsModifiedDrift r σ) u x := by
  have hnondiv : bsNonDivGenerator r σ u x =
      nonDivGenerator (bsDiffusionMatrix σ) (fun y _ ↦ -r * y 0) u x := by
    simp only [bsNonDivGenerator_apply, nonDivGenerator_apply, bsDiffusionMatrix_apply,
      Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    ring
  have hsymm : ∀ y, (bsDiffusionMatrix σ y).IsSymm := fun y ↦ by
    ext i j
    rfl
  have hdiff : ∀ i j, ContDiff ℝ 1 (fun y ↦ bsDiffusionMatrix σ y i j) := fun i j ↦ by
    simp only [bsDiffusionMatrix_apply]
    exact contDiff_const.mul ((contDiff_coord (0 : Fin 1)).pow 2)
  rw [hnondiv, generator_eq_div_form hsymm hdiff _ hu x, divGenerator_apply, divGenerator_apply,
    bs_modifiedDrift_eq]

/-- Symmetry of the Black--Scholes diffusion matrix. -/
theorem bs_diffusionMatrix_isSymm (σ : ℝ) (x : Fin 1 → ℝ) :
    (bsDiffusionMatrix σ x).IsSymm := by
  ext i j
  rfl

/-- Positive semi-definiteness of the Black--Scholes diffusion matrix. -/
theorem bs_diffusionMatrix_posSemidef (σ : ℝ) (x : Fin 1 → ℝ) :
    (bsDiffusionMatrix σ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨bs_diffusionMatrix_isSymm σ x, fun ξ ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, bsDiffusionMatrix_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, star_trivial]
  have hid : ξ 0 * ((1 / 2) * σ ^ 2 * (x 0) ^ 2 * ξ 0) = (1 / 2) * (σ * x 0 * ξ 0) ^ 2 := by ring
  rw [hid]
  positivity

/-! ### Subsection 4.2: Heston Model -/

/-- Non-divergence option pricing generator for the Heston model (`n = 1`, `(x 0, x 1) = (S, v)`):
`𝒜u = -r x ∂u/∂x - λ(κ - v) ∂u/∂v - (1/2) x² v ∂²u/∂x² - (1/2) η² v ∂²u/∂v²`
`- ρ η x v ∂²u/(∂x ∂v)`. -/
@[expose]
noncomputable def hestonNonDivGenerator (r lam κ η ρ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -r * x 0 * partialDeriv 0 u x - lam * (κ - x 1) * partialDeriv 1 u x -
    (1 / 2) * (x 0) ^ 2 * x 1 * secondPartialDeriv 0 0 u x -
    (1 / 2) * η ^ 2 * x 1 * secondPartialDeriv 1 1 u x -
    ρ * η * x 0 * x 1 * secondPartialDeriv 0 1 u x

theorem hestonNonDivGenerator_def (r lam κ η ρ : ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    hestonNonDivGenerator r lam κ η ρ u = fun x ↦
      -r * x 0 * partialDeriv 0 u x - lam * (κ - x 1) * partialDeriv 1 u x -
        (1 / 2) * (x 0) ^ 2 * x 1 * secondPartialDeriv 0 0 u x -
        (1 / 2) * η ^ 2 * x 1 * secondPartialDeriv 1 1 u x -
        ρ * η * x 0 * x 1 * secondPartialDeriv 0 1 u x :=
  rfl

@[simp]
theorem hestonNonDivGenerator_apply (r lam κ η ρ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    hestonNonDivGenerator r lam κ η ρ u x =
      -r * x 0 * partialDeriv 0 u x - lam * (κ - x 1) * partialDeriv 1 u x -
        (1 / 2) * (x 0) ^ 2 * x 1 * secondPartialDeriv 0 0 u x -
        (1 / 2) * η ^ 2 * x 1 * secondPartialDeriv 1 1 u x -
        ρ * η * x 0 * x 1 * secondPartialDeriv 0 1 u x :=
  rfl

/-- `2 × 2` divergence-form diffusion matrix for the Heston model:
`a^{00} = (1/2) x² v`, `a^{01} = a^{10} = (1/2) ρ η x v`, `a^{11} = (1/2) η² v`. -/
@[expose]
noncomputable def hestonDiffusionMatrix (η ρ : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2) * (x 0) ^ 2 * x 1, (1 / 2) * ρ * η * x 0 * x 1;
    (1 / 2) * ρ * η * x 0 * x 1, (1 / 2) * η ^ 2 * x 1]

theorem hestonDiffusionMatrix_def (η ρ : ℝ) :
    hestonDiffusionMatrix η ρ = fun x ↦
      !![(1 / 2) * (x 0) ^ 2 * x 1, (1 / 2) * ρ * η * x 0 * x 1;
        (1 / 2) * ρ * η * x 0 * x 1, (1 / 2) * η ^ 2 * x 1] :=
  rfl

@[simp]
theorem hestonDiffusionMatrix_zero_zero (η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonDiffusionMatrix η ρ x 0 0 = (1 / 2) * (x 0) ^ 2 * x 1 :=
  rfl

@[simp]
theorem hestonDiffusionMatrix_zero_one (η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonDiffusionMatrix η ρ x 0 1 = (1 / 2) * ρ * η * x 0 * x 1 :=
  rfl

@[simp]
theorem hestonDiffusionMatrix_one_zero (η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonDiffusionMatrix η ρ x 1 0 = (1 / 2) * ρ * η * x 0 * x 1 :=
  rfl

@[simp]
theorem hestonDiffusionMatrix_one_one (η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonDiffusionMatrix η ρ x 1 1 = (1 / 2) * η ^ 2 * x 1 :=
  rfl

/-- Modified drift vector for the Heston model:
`b^0 = (-r + v + (1/2) ρ η) x` and `b^1 = λ(v - κ) + (1/2) η² + (1/2) ρ η v`. -/
@[expose]
noncomputable def hestonModifiedDrift (r lam κ η ρ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(-r + x 1 + (1 / 2) * ρ * η) * x 0,
    lam * (x 1 - κ) + (1 / 2) * η ^ 2 + (1 / 2) * ρ * η * x 1]

theorem hestonModifiedDrift_def (r lam κ η ρ : ℝ) :
    hestonModifiedDrift r lam κ η ρ = fun x ↦
      ![(-r + x 1 + (1 / 2) * ρ * η) * x 0,
        lam * (x 1 - κ) + (1 / 2) * η ^ 2 + (1 / 2) * ρ * η * x 1] :=
  rfl

@[simp]
theorem hestonModifiedDrift_zero (r lam κ η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonModifiedDrift r lam κ η ρ x 0 = (-r + x 1 + (1 / 2) * ρ * η) * x 0 :=
  rfl

@[simp]
theorem hestonModifiedDrift_one (r lam κ η ρ : ℝ) (x : Fin 2 → ℝ) :
    hestonModifiedDrift r lam κ η ρ x 1 =
      lam * (x 1 - κ) + (1 / 2) * η ^ 2 + (1 / 2) * ρ * η * x 1 :=
  rfl

/-- The Heston modified drift `β^i + ∑_j ∂a^{ij}/∂x_j` equals `hestonModifiedDrift r lam κ η ρ`. -/
theorem heston_modifiedDrift_eq (r lam κ η ρ : ℝ) (x : Fin 2 → ℝ) :
    modifiedDrift (hestonDiffusionMatrix η ρ)
      (fun y ↦ ![-r * y 0, -lam * (κ - y 1)]) x =
      hestonModifiedDrift r lam κ η ρ x := by
  have hx0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := differentiableAt_coord 0 x
  have hx1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := differentiableAt_coord 1 x
  have h00 : partialDeriv 0 (fun y ↦ hestonDiffusionMatrix η ρ y 0 0) x = x 0 * x 1 := by
    have heq : (fun y : Fin 2 → ℝ ↦ hestonDiffusionMatrix η ρ y 0 0) =
        fun y ↦ (1 / 2) * ((y 0) ^ 2 * y 1) := by
      ext y
      simp only [hestonDiffusionMatrix_zero_zero]
      ring
    rw [heq, partialDeriv_const_mul (f := fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 * y 1) 0 (1 / 2) x
        ((differentiableAt_coord_sq 0 x).mul hx1),
      partialDeriv_fun_mul_coord 0 1 x (differentiableAt_coord_sq 0 x), partialDeriv_coord_sq]
    simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
    ring
  have h01 : partialDeriv 1 (fun y ↦ hestonDiffusionMatrix η ρ y 0 1) x =
      (1 / 2) * ρ * η * x 0 := by
    have heq : (fun y : Fin 2 → ℝ ↦ hestonDiffusionMatrix η ρ y 0 1) =
        fun y ↦ ((1 / 2) * ρ * η) * (y 0 * y 1) := by
      ext y
      simp only [hestonDiffusionMatrix_zero_one]
      ring
    rw [heq, partialDeriv_const_mul (f := fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 ((1 / 2) * ρ * η) x
        (hx0.mul hx1),
      partialDeriv_coord_mul_coord]
    simp only [Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne]
    ring
  have h10 : partialDeriv 0 (fun y ↦ hestonDiffusionMatrix η ρ y 1 0) x =
      (1 / 2) * ρ * η * x 1 := by
    have heq : (fun y : Fin 2 → ℝ ↦ hestonDiffusionMatrix η ρ y 1 0) =
        fun y ↦ ((1 / 2) * ρ * η) * (y 0 * y 1) := by
      ext y
      simp only [hestonDiffusionMatrix_one_zero]
      ring
    rw [heq, partialDeriv_const_mul (f := fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 ((1 / 2) * ρ * η) x
        (hx0.mul hx1),
      partialDeriv_coord_mul_coord]
    simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
    ring
  have h11 : partialDeriv 1 (fun y ↦ hestonDiffusionMatrix η ρ y 1 1) x =
      (1 / 2) * η ^ 2 := by
    have heq : (fun y : Fin 2 → ℝ ↦ hestonDiffusionMatrix η ρ y 1 1) =
        fun y ↦ ((1 / 2) * η ^ 2) * y 1 := by
      ext y
      simp only [hestonDiffusionMatrix_one_one]
    rw [heq, partialDeriv_const_mul (f := fun y : Fin 2 → ℝ ↦ y 1) 1 ((1 / 2) * η ^ 2) x hx1,
      partialDeriv_coord]
    simp only [Pi.single_eq_same]
    ring
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
  · simp only [modifiedDrift_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      hestonModifiedDrift_zero, h00, h01]
    ring
  · simp only [modifiedDrift_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      hestonModifiedDrift_one, h10, h11]
    ring

/-- Equivalence of the non-divergence and divergence-form Heston generators for `C^2`
functions `u`. -/
theorem heston_generator_eq_div_form (r lam κ η ρ : ℝ) {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    hestonNonDivGenerator r lam κ η ρ u x =
      divGenerator (hestonDiffusionMatrix η ρ) (hestonModifiedDrift r lam κ η ρ) u x := by
  have hnondiv : hestonNonDivGenerator r lam κ η ρ u x =
      nonDivGenerator (hestonDiffusionMatrix η ρ)
        (fun y ↦ ![-r * y 0, -lam * (κ - y 1)]) u x := by
    simp only [hestonNonDivGenerator_apply, nonDivGenerator_apply, Fin.sum_univ_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.succ_zero_eq_one,
      hestonDiffusionMatrix_zero_zero, hestonDiffusionMatrix_zero_one,
      hestonDiffusionMatrix_one_zero, hestonDiffusionMatrix_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, secondPartialDeriv_comm hu 1 0 x]
    ring
  have hsymm : ∀ y, (hestonDiffusionMatrix η ρ y).IsSymm := fun y ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdiff : ∀ i j, ContDiff ℝ 1 (fun y ↦ hestonDiffusionMatrix η ρ y i j) := by
    have hp0 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_coord 0
    have hp1 : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_coord 1
    intro i j
    fin_cases i <;> fin_cases j
    · exact (contDiff_const.mul (hp0.pow 2)).mul hp1
    · exact (contDiff_const.mul hp0).mul hp1
    · exact (contDiff_const.mul hp0).mul hp1
    · exact contDiff_const.mul hp1
  rw [hnondiv, generator_eq_div_form hsymm hdiff _ hu x, divGenerator_apply, divGenerator_apply,
    heston_modifiedDrift_eq]

/-- Symmetry of the Heston diffusion matrix. -/
theorem heston_diffusionMatrix_isSymm (η ρ : ℝ) (x : Fin 2 → ℝ) :
    (hestonDiffusionMatrix η ρ x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Positive semi-definiteness of the Heston diffusion matrix when `v = x 1 ≥ 0` and `|ρ| ≤ 1`. -/
theorem heston_diffusionMatrix_posSemidef (η ρ : ℝ) {x : Fin 2 → ℝ}
    (hv : 0 ≤ x 1) (hρ : |ρ| ≤ 1) :
    (hestonDiffusionMatrix η ρ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨heston_diffusionMatrix_isSymm η ρ x, fun ξ ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.succ_zero_eq_one,
    hestonDiffusionMatrix_zero_zero, hestonDiffusionMatrix_zero_one,
    hestonDiffusionMatrix_one_zero, hestonDiffusionMatrix_one_one, star_trivial]
  have hid : ξ 0 * ((1 / 2) * (x 0) ^ 2 * x 1 * ξ 0 + (1 / 2) * ρ * η * x 0 * x 1 * ξ 1) +
      ξ 1 * ((1 / 2) * ρ * η * x 0 * x 1 * ξ 0 + (1 / 2) * η ^ 2 * x 1 * ξ 1) =
      (1 / 2) * x 1 * ((x 0 * ξ 0) ^ 2 + 2 * ρ * (x 0 * ξ 0) * (η * ξ 1) + (η * ξ 1) ^ 2) := by
    ring
  rw [hid]
  exact mul_nonneg (by positivity) (quadratic_bound_of_abs_le_one hρ (x 0 * ξ 0) (η * ξ 1))

/-! ### Subsection 4.3: Lifted Heston Model -/

/-- Mean variance curve `g^n(t) = V_0 + λ κ ∑_{i=1}^n c_i ∫_0^t e^{-γ_i (t - s)} ds` for the
multifactor lifted Heston model. -/
@[expose]
noncomputable def liftedHestonMeanVariance {n : ℕ} (V₀ κ lam : ℝ)
    (c γ : Fin n → ℝ) (t : ℝ) : ℝ :=
  V₀ + lam * κ * ∑ i : Fin n, c i * ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s))

theorem liftedHestonMeanVariance_def {n : ℕ} (V₀ κ lam : ℝ) (c γ : Fin n → ℝ) :
    liftedHestonMeanVariance V₀ κ lam c γ = fun t ↦
      V₀ + lam * κ * ∑ i : Fin n, c i * ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) :=
  rfl

@[simp]
theorem liftedHestonMeanVariance_apply {n : ℕ} (V₀ κ lam : ℝ) (c γ : Fin n → ℝ) (t : ℝ) :
    liftedHestonMeanVariance V₀ κ lam c γ t =
      V₀ + lam * κ * ∑ i : Fin n, c i * ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) :=
  rfl

/-- Closed-form evaluation of `liftedHestonMeanVariance` when all mean-reversion speeds `γ i` are
non-zero: `g^n(t) = V_0 + λ κ ∑_{i=1}^n c_i (1 - e^{-γ_i t}) / γ_i`. -/
theorem liftedHestonMeanVariance_eq_of_ne_zero {n : ℕ} (V₀ κ lam : ℝ) (c : Fin n → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ i, γ i ≠ 0) (t : ℝ) :
    liftedHestonMeanVariance V₀ κ lam c γ t =
      V₀ + lam * κ * ∑ i : Fin n, c i * ((1 - Real.exp (-γ i * t)) / γ i) := by
  simp only [liftedHestonMeanVariance_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hγi : γ i ≠ 0 := hγ i
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (1 / γ i) * Real.exp (-γ i * (t - r)))
        (Real.exp (-γ i * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun r ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun r ↦ -γ i * (t - r)) (γ i) s := by
      simpa using h1.const_mul (-γ i)
    have h3 : HasDerivAt (fun r ↦ (1 / γ i) * Real.exp (-γ i * (t - r)))
        ((1 / γ i) * (Real.exp (-γ i * (t - s)) * γ i)) s :=
      (h2.exp).const_mul (1 / γ i)
    have hval : (1 / γ i) * (Real.exp (-γ i * (t - s)) * γ i) = Real.exp (-γ i * (t - s)) := by
      field_simp [hγi]
    rwa [hval] at h3
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-γ i * (t - s))) MeasureTheory.volume 0 t :=
    (by continuity : Continuous (fun s ↦ Real.exp (-γ i * (t - s)))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  congr 1
  ring

/-- Time-reversed aggregate variance `\tilde{V}_\tau^n(x) = g^n(T - \tau) + \sum_{i=1}^n c_i v_i`
for state `x = (S, v_1, \dots, v_n) : Fin (n + 1) → ℝ`. -/
@[expose]
noncomputable def liftedHestonTimeReversedVariance {n : ℕ} (V₀ κ lam T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  liftedHestonMeanVariance V₀ κ lam c γ (T - τ) + ∑ i : Fin n, c i * x i.succ

theorem liftedHestonTimeReversedVariance_def {n : ℕ} (V₀ κ lam T τ : ℝ) (c γ : Fin n → ℝ) :
    liftedHestonTimeReversedVariance V₀ κ lam T τ c γ = fun x ↦
      liftedHestonMeanVariance V₀ κ lam c γ (T - τ) + ∑ i : Fin n, c i * x i.succ :=
  rfl

@[simp]
theorem liftedHestonTimeReversedVariance_apply {n : ℕ} (V₀ κ lam T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    liftedHestonTimeReversedVariance V₀ κ lam T τ c γ x =
      liftedHestonMeanVariance V₀ κ lam c γ (T - τ) + ∑ i : Fin n, c i * x i.succ :=
  rfl

/-- Non-divergence option pricing generator for the multifactor lifted Heston model on
`Fin (n + 1) → ℝ`. -/
@[expose]
noncomputable def liftedHestonNonDivGenerator {n : ℕ} (r lam η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (γ : Fin n → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  -r * x 0 * partialDeriv 0 u x +
    ∑ i : Fin n, (γ i * x i.succ + lam * V_tilde x) * partialDeriv i.succ u x -
    (1 / 2) * V_tilde x * (x 0) ^ 2 * secondPartialDeriv 0 0 u x -
    η * ρ * V_tilde x * x 0 * ∑ i : Fin n, secondPartialDeriv 0 i.succ u x -
    (1 / 2) * η ^ 2 * V_tilde x *
      ∑ i : Fin n, ∑ j : Fin n, secondPartialDeriv i.succ j.succ u x

theorem liftedHestonNonDivGenerator_def {n : ℕ} (r lam η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (γ : Fin n → ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) :
    liftedHestonNonDivGenerator r lam η ρ V_tilde γ u = fun x ↦
      -r * x 0 * partialDeriv 0 u x +
        ∑ i : Fin n, (γ i * x i.succ + lam * V_tilde x) * partialDeriv i.succ u x -
        (1 / 2) * V_tilde x * (x 0) ^ 2 * secondPartialDeriv 0 0 u x -
        η * ρ * V_tilde x * x 0 * ∑ i : Fin n, secondPartialDeriv 0 i.succ u x -
        (1 / 2) * η ^ 2 * V_tilde x *
          ∑ i : Fin n, ∑ j : Fin n, secondPartialDeriv i.succ j.succ u x :=
  rfl

@[simp]
theorem liftedHestonNonDivGenerator_apply {n : ℕ} (r lam η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (γ : Fin n → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    liftedHestonNonDivGenerator r lam η ρ V_tilde γ u x =
      -r * x 0 * partialDeriv 0 u x +
        ∑ i : Fin n, (γ i * x i.succ + lam * V_tilde x) * partialDeriv i.succ u x -
        (1 / 2) * V_tilde x * (x 0) ^ 2 * secondPartialDeriv 0 0 u x -
        η * ρ * V_tilde x * x 0 * ∑ i : Fin n, secondPartialDeriv 0 i.succ u x -
        (1 / 2) * η ^ 2 * V_tilde x *
          ∑ i : Fin n, ∑ j : Fin n, secondPartialDeriv i.succ j.succ u x :=
  rfl

/-- `(n + 1) × (n + 1)` divergence-form diffusion matrix `A` for the lifted Heston model:
`a^{00} = (1/2) \tilde{V} x₀²`, `a^{0,i+1} = a^{i+1,0} = (1/2) η ρ \tilde{V} x₀`, and
`a^{i+1,j+1} = (1/2) η² \tilde{V}`. -/
@[expose]
noncomputable def liftedHestonDiffusionMatrix {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun k l ↦ Fin.cases
    (Fin.cases ((1 / 2) * V_tilde x * (x 0) ^ 2)
      (fun _ ↦ (1 / 2) * η * ρ * V_tilde x * x 0) l)
    (fun _ ↦ Fin.cases ((1 / 2) * η * ρ * V_tilde x * x 0)
      (fun _ ↦ (1 / 2) * η ^ 2 * V_tilde x) l) k

theorem liftedHestonDiffusionMatrix_def {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) :
    liftedHestonDiffusionMatrix η ρ V_tilde = fun x k l ↦ Fin.cases
      (Fin.cases ((1 / 2) * V_tilde x * (x 0) ^ 2)
        (fun _ ↦ (1 / 2) * η * ρ * V_tilde x * x 0) l)
      (fun _ ↦ Fin.cases ((1 / 2) * η * ρ * V_tilde x * x 0)
        (fun _ ↦ (1 / 2) * η ^ 2 * V_tilde x) l) k :=
  rfl

@[simp]
theorem liftedHestonDiffusionMatrix_zero_zero {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    liftedHestonDiffusionMatrix η ρ V_tilde x 0 0 = (1 / 2) * V_tilde x * (x 0) ^ 2 :=
  rfl

@[simp]
theorem liftedHestonDiffusionMatrix_zero_succ {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    liftedHestonDiffusionMatrix η ρ V_tilde x 0 j.succ = (1 / 2) * η * ρ * V_tilde x * x 0 :=
  rfl

@[simp]
theorem liftedHestonDiffusionMatrix_succ_zero {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    liftedHestonDiffusionMatrix η ρ V_tilde x i.succ 0 = (1 / 2) * η * ρ * V_tilde x * x 0 :=
  rfl

@[simp]
theorem liftedHestonDiffusionMatrix_succ_succ {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (i j : Fin n) :
    liftedHestonDiffusionMatrix η ρ V_tilde x i.succ j.succ = (1 / 2) * η ^ 2 * V_tilde x :=
  rfl

/-- Modified drift vector `b` for the lifted Heston model:
`b^0 = (\tilde{V} - r + (1/2) η ρ ∑_i c_i) x₀` and
`b^{i+1} = γ_i v_i + λ \tilde{V} + (1/2) η ρ \tilde{V} + (1/2) η² ∑_j c_j`. -/
@[expose]
noncomputable def liftedHestonModifiedDrift {n : ℕ} (r lam η ρ : ℝ) (c γ : Fin n → ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases
    ((V_tilde x - r + (1 / 2) * η * ρ * ∑ i : Fin n, c i) * x 0)
    (fun i ↦ γ i * x i.succ + lam * V_tilde x + (1 / 2) * η * ρ * V_tilde x +
      (1 / 2) * η ^ 2 * ∑ j : Fin n, c j)

theorem liftedHestonModifiedDrift_def {n : ℕ} (r lam η ρ : ℝ) (c γ : Fin n → ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) :
    liftedHestonModifiedDrift r lam η ρ c γ V_tilde = fun x ↦ Fin.cases
      ((V_tilde x - r + (1 / 2) * η * ρ * ∑ i : Fin n, c i) * x 0)
      (fun i ↦ γ i * x i.succ + lam * V_tilde x + (1 / 2) * η * ρ * V_tilde x +
        (1 / 2) * η ^ 2 * ∑ j : Fin n, c j) :=
  rfl

@[simp]
theorem liftedHestonModifiedDrift_zero {n : ℕ} (r lam η ρ : ℝ) (c γ : Fin n → ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    liftedHestonModifiedDrift r lam η ρ c γ V_tilde x 0 =
      (V_tilde x - r + (1 / 2) * η * ρ * ∑ i : Fin n, c i) * x 0 :=
  rfl

@[simp]
theorem liftedHestonModifiedDrift_succ {n : ℕ} (r lam η ρ : ℝ) (c γ : Fin n → ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    liftedHestonModifiedDrift r lam η ρ c γ V_tilde x i.succ =
      γ i * x i.succ + lam * V_tilde x + (1 / 2) * η * ρ * V_tilde x +
        (1 / 2) * η ^ 2 * ∑ j : Fin n, c j :=
  rfl

private theorem differentiableAt_timeReversedVariance {n : ℕ} (V₀ κ lam T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    DifferentiableAt ℝ (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ) x := by
  simp only [liftedHestonTimeReversedVariance_def]
  refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun m _ ↦ ?_)
  exact (differentiableAt_const _).mul (differentiableAt_coord m.succ x)

private theorem partialDeriv_timeReversedVariance_zero {n : ℕ} (V₀ κ lam T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    partialDeriv 0 (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ) x = 0 := by
  have hsum : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ ∑ m : Fin n, c m * y m.succ) x :=
    DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_const _).mul (differentiableAt_coord _ x)
  simp only [liftedHestonTimeReversedVariance_def]
  rw [partialDeriv_add (f := fun _ ↦ liftedHestonMeanVariance V₀ κ lam c γ (T - τ))
      (g := fun y ↦ ∑ m : Fin n, c m * y m.succ) 0 x (differentiableAt_const _) hsum,
    partialDeriv_const,
    partialDeriv_sum (f := fun m y ↦ c m * y m.succ) Finset.univ 0 x fun m _ ↦
      (differentiableAt_const _).mul (differentiableAt_coord m.succ x)]
  simp only [zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [partialDeriv_const_mul (f := fun y : Fin (n + 1) → ℝ ↦ y m.succ) 0 (c m) x
      (differentiableAt_coord m.succ x),
    partialDeriv_coord]
  simp

private theorem partialDeriv_timeReversedVariance_succ {n : ℕ} (V₀ κ lam T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    partialDeriv j.succ (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ) x = c j := by
  have hsum : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ ∑ m : Fin n, c m * y m.succ) x :=
    DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_const _).mul (differentiableAt_coord _ x)
  simp only [liftedHestonTimeReversedVariance_def]
  rw [partialDeriv_add (f := fun _ ↦ liftedHestonMeanVariance V₀ κ lam c γ (T - τ))
      (g := fun y ↦ ∑ m : Fin n, c m * y m.succ) j.succ x (differentiableAt_const _) hsum,
    partialDeriv_const,
    partialDeriv_sum (f := fun m y ↦ c m * y m.succ) Finset.univ j.succ x fun m _ ↦
      (differentiableAt_const _).mul (differentiableAt_coord m.succ x)]
  simp only [zero_add]
  rw [Finset.sum_eq_single j]
  · rw [partialDeriv_const_mul (f := fun y : Fin (n + 1) → ℝ ↦ y j.succ) j.succ (c j) x
        (differentiableAt_coord j.succ x),
      partialDeriv_coord]
    simp
  · intro m _ hm
    rw [partialDeriv_const_mul (f := fun y : Fin (n + 1) → ℝ ↦ y m.succ) j.succ (c m) x
        (differentiableAt_coord m.succ x),
      partialDeriv_coord, Pi.single_eq_of_ne ((Fin.succ_injective n).ne hm)]
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The lifted Heston modified drift `β^k + ∑_l ∂a^{kl}/∂x_l` equals
`liftedHestonModifiedDrift`. -/
theorem liftedHeston_modifiedDrift_eq {n : ℕ} (V₀ κ r lam η ρ T τ : ℝ)
    (c γ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    modifiedDrift
      (liftedHestonDiffusionMatrix η ρ (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ))
      (fun y ↦ Fin.cases (-r * y 0)
        (fun i ↦ γ i * y i.succ + lam * liftedHestonTimeReversedVariance V₀ κ lam T τ c γ y)) x =
      liftedHestonModifiedDrift r lam η ρ c γ
        (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ) x := by
  set V := liftedHestonTimeReversedVariance V₀ κ lam T τ c γ
  have hV : DifferentiableAt ℝ V x := differentiableAt_timeReversedVariance V₀ κ lam T τ c γ x
  have hV0 : partialDeriv 0 V x = 0 := partialDeriv_timeReversedVariance_zero V₀ κ lam T τ c γ x
  have hVj : ∀ j : Fin n, partialDeriv j.succ V x = c j :=
    partialDeriv_timeReversedVariance_succ V₀ κ lam T τ c γ x
  have hx0 : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ y 0) x := differentiableAt_coord 0 x
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [modifiedDrift_apply, Fin.sum_univ_succ, Fin.cases_zero,
      liftedHestonModifiedDrift_zero]
    have ha00 : partialDeriv 0 (fun y ↦ liftedHestonDiffusionMatrix η ρ V y 0 0) x =
        V x * x 0 := by
      have heq : (fun y ↦ liftedHestonDiffusionMatrix η ρ V y 0 0) =
          fun y ↦ (1 / 2) * (V y * (y 0) ^ 2) := by
        ext y
        simp only [liftedHestonDiffusionMatrix_zero_zero]
        ring
      rw [heq, partialDeriv_const_mul (f := fun y ↦ V y * (y 0) ^ 2) 0 (1 / 2) x
          (hV.mul (differentiableAt_coord_sq 0 x)),
        partialDeriv_mul (f := V) (g := fun y ↦ (y 0) ^ 2) 0 x hV (differentiableAt_coord_sq 0 x),
        hV0, partialDeriv_coord_sq]
      simp only [Pi.single_eq_same]
      ring
    have ha0j : ∀ j : Fin n,
        partialDeriv j.succ (fun y ↦ liftedHestonDiffusionMatrix η ρ V y 0 j.succ) x =
          (1 / 2) * η * ρ * c j * x 0 := by
      intro j
      have heq : (fun y ↦ liftedHestonDiffusionMatrix η ρ V y 0 j.succ) =
          fun y ↦ ((1 / 2) * η * ρ) * (V y * y 0) := by
        ext y
        simp only [liftedHestonDiffusionMatrix_zero_succ]
        ring
      rw [heq, partialDeriv_const_mul (f := fun y ↦ V y * y 0) j.succ ((1 / 2) * η * ρ) x
          (hV.mul hx0),
        partialDeriv_fun_mul_coord j.succ 0 x hV, hVj j,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
      ring
    simp_rw [ha00, ha0j, Finset.mul_sum, ← Finset.sum_mul]
    ring
  · simp only [modifiedDrift_apply, Fin.sum_univ_succ, Fin.cases_succ,
      liftedHestonModifiedDrift_succ]
    have hai0 : partialDeriv 0 (fun y ↦ liftedHestonDiffusionMatrix η ρ V y i.succ 0) x =
        (1 / 2) * η * ρ * V x := by
      have heq : (fun y ↦ liftedHestonDiffusionMatrix η ρ V y i.succ 0) =
          fun y ↦ ((1 / 2) * η * ρ) * (V y * y 0) := by
        ext y
        simp only [liftedHestonDiffusionMatrix_succ_zero]
        ring
      rw [heq, partialDeriv_const_mul (f := fun y ↦ V y * y 0) 0 ((1 / 2) * η * ρ) x
          (hV.mul hx0),
        partialDeriv_fun_mul_coord 0 0 x hV, hV0]
      simp only [Pi.single_eq_same]
      ring
    have haij : ∀ j : Fin n,
        partialDeriv j.succ (fun y ↦ liftedHestonDiffusionMatrix η ρ V y i.succ j.succ) x =
          (1 / 2) * η ^ 2 * c j := by
      intro j
      have heq : (fun y ↦ liftedHestonDiffusionMatrix η ρ V y i.succ j.succ) =
          fun y ↦ ((1 / 2) * η ^ 2) * V y := by
        ext y
        simp only [liftedHestonDiffusionMatrix_succ_succ]
      rw [heq, partialDeriv_const_mul (f := V) j.succ ((1 / 2) * η ^ 2) x hV, hVj j]
    simp_rw [hai0, haij, Finset.mul_sum]
    ring

/-- Equivalence of the non-divergence and divergence-form lifted Heston generators for `C^2`
functions `u`. -/
theorem liftedHeston_generator_eq_div_form {n : ℕ} (V₀ κ r lam η ρ T τ : ℝ)
    (c γ : Fin n → ℝ) {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Fin (n + 1) → ℝ) :
    liftedHestonNonDivGenerator r lam η ρ
        (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ) γ u x =
      divGenerator
        (liftedHestonDiffusionMatrix η ρ (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ))
        (liftedHestonModifiedDrift r lam η ρ c γ
          (liftedHestonTimeReversedVariance V₀ κ lam T τ c γ)) u x := by
  set V := liftedHestonTimeReversedVariance V₀ κ lam T τ c γ
  have hnondiv : liftedHestonNonDivGenerator r lam η ρ V γ u x =
      nonDivGenerator (liftedHestonDiffusionMatrix η ρ V)
        (fun y ↦ Fin.cases (-r * y 0) (fun i ↦ γ i * y i.succ + lam * V y)) u x := by
    simp only [liftedHestonNonDivGenerator_apply, nonDivGenerator_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, liftedHestonDiffusionMatrix_zero_zero,
      liftedHestonDiffusionMatrix_zero_succ, liftedHestonDiffusionMatrix_succ_zero,
      liftedHestonDiffusionMatrix_succ_succ]
    have h1 : (∑ j : Fin n, (1 / 2) * η * ρ * V x * x 0 * secondPartialDeriv 0 j.succ u x) =
        ((1 / 2) * η * ρ * V x * x 0) * ∑ j : Fin n, secondPartialDeriv 0 j.succ u x := by
      rw [Finset.mul_sum]
    have h2 : (∑ i : Fin n, ((1 / 2) * η * ρ * V x * x 0 * secondPartialDeriv i.succ 0 u x +
        ∑ j : Fin n, (1 / 2) * η ^ 2 * V x * secondPartialDeriv i.succ j.succ u x)) =
        ((1 / 2) * η * ρ * V x * x 0) * (∑ i : Fin n, secondPartialDeriv 0 i.succ u x) +
          ((1 / 2) * η ^ 2 * V x) *
            ∑ i : Fin n, ∑ j : Fin n, secondPartialDeriv i.succ j.succ u x := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ secondPartialDeriv_comm hu i.succ 0 x
      · simp_rw [← Finset.mul_sum]
    rw [h1, h2]
    ring
  have hsymm : ∀ y, (liftedHestonDiffusionMatrix η ρ V y).IsSymm := fun y ↦ by
    ext k l
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l <;> rfl
  have hV_diff : ContDiff ℝ 1 V := by
    simp only [V, liftedHestonTimeReversedVariance_def]
    refine contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)
    exact contDiff_const.mul (contDiff_coord i.succ)
  have hp0 : ContDiff ℝ 1 (fun y : Fin (n + 1) → ℝ ↦ y 0) := contDiff_coord 0
  have hdiff : ∀ k l, ContDiff ℝ 1 (fun y ↦ liftedHestonDiffusionMatrix η ρ V y k l) := by
    intro k l
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l
    · exact (contDiff_const.mul hV_diff).mul (hp0.pow 2)
    · exact (contDiff_const.mul hV_diff).mul hp0
    · exact (contDiff_const.mul hV_diff).mul hp0
    · exact contDiff_const.mul hV_diff
  rw [hnondiv, generator_eq_div_form hsymm hdiff _ hu x, divGenerator_apply, divGenerator_apply,
    liftedHeston_modifiedDrift_eq]

/-- Symmetry of the lifted Heston diffusion matrix. -/
theorem liftedHeston_diffusionMatrix_isSymm {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    (liftedHestonDiffusionMatrix η ρ V_tilde x).IsSymm := by
  ext k l
  refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l <;> rfl

/-- Positive semi-definiteness of the lifted Heston diffusion matrix when `\tilde{V}(x) ≥ 0` and
`|ρ| ≤ 1`. -/
theorem liftedHeston_diffusionMatrix_posSemidef {n : ℕ} (η ρ : ℝ)
    (V_tilde : (Fin (n + 1) → ℝ) → ℝ) {x : Fin (n + 1) → ℝ}
    (hV : 0 ≤ V_tilde x) (hρ : |ρ| ≤ 1) :
    (liftedHestonDiffusionMatrix η ρ V_tilde x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨liftedHeston_diffusionMatrix_isSymm η ρ V_tilde x, fun ξ ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    liftedHestonDiffusionMatrix_zero_zero, liftedHestonDiffusionMatrix_zero_succ,
    liftedHestonDiffusionMatrix_succ_zero, liftedHestonDiffusionMatrix_succ_succ, star_trivial]
  set S_ξ : ℝ := ∑ i : Fin n, ξ i.succ
  have h1 : ∑ j : Fin n, (1 / 2) * η * ρ * V_tilde x * x 0 * ξ j.succ =
      (1 / 2) * η * ρ * V_tilde x * x 0 * S_ξ := by
    rw [← Finset.mul_sum]
  have h2 : ∑ i : Fin n, ξ i.succ * ((1 / 2) * η * ρ * V_tilde x * x 0 * ξ 0 +
      ∑ j : Fin n, (1 / 2) * η ^ 2 * V_tilde x * ξ j.succ) =
      S_ξ * ((1 / 2) * η * ρ * V_tilde x * x 0 * ξ 0 + (1 / 2) * η ^ 2 * V_tilde x * S_ξ) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [h1, h2]
  have hid : ξ 0 * ((1 / 2) * V_tilde x * (x 0) ^ 2 * ξ 0 +
        (1 / 2) * η * ρ * V_tilde x * x 0 * S_ξ) +
      S_ξ * ((1 / 2) * η * ρ * V_tilde x * x 0 * ξ 0 + (1 / 2) * η ^ 2 * V_tilde x * S_ξ) =
      (1 / 2) * V_tilde x *
        ((x 0 * ξ 0) ^ 2 + 2 * ρ * (x 0 * ξ 0) * (η * S_ξ) + (η * S_ξ) ^ 2) := by
    ring
  rw [hid]
  exact mul_nonneg (by positivity) (quadratic_bound_of_abs_le_one hρ (x 0 * ξ 0) (η * S_ξ))

end

end Papers.arxiv_2403_00746
