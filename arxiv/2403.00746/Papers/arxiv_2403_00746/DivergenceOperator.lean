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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Option Pricing PDE and Divergence-Form Operator Splitting

This module formalizes Section 2 (`sec:problem`) of Papapantoleon and Rou
(`arXiv:2403.00746v1`), rewriting a second-order linear diffusion generator in non-divergence
form into divergence form with a symmetric diffusion matrix and modified drift vector.

## Main declarations

- `Papers.«arxiv-2403.00746».partialDeriv`: first-order coordinate partial derivative
  `∂u/∂xᵢ` on `Fin (n + 1) → ℝ`.
- `Papers.«arxiv-2403.00746».grad`: coordinate gradient vector `∇u` on `Fin (n + 1) → ℝ`.
- `Papers.«arxiv-2403.00746».secondPartialDeriv`: second-order coordinate partial derivative
  `∂²u/(∂xᵢ ∂xⱼ)`.
- `Papers.«arxiv-2403.00746».divergence`: Euclidean divergence `∇ · F`.
- `Papers.«arxiv-2403.00746».nonDivGenerator`: non-divergence second-order differential operator
  `𝒜u = -∑_{i,j} a^{ij} ∂²u/(∂xᵢ ∂xⱼ) + ∑_i β^i ∂u/∂xᵢ`.
- `Papers.«arxiv-2403.00746».divGenerator`: divergence-form differential operator
  `𝒜u = -∇ · (A ∇u) + b · ∇u`.
- `Papers.«arxiv-2403.00746».modifiedDrift`: modified drift coefficients
  `b^i = β^i + ∑_j ∂a^{ij}/∂xⱼ`.
- `Papers.«arxiv-2403.00746».OptionPricingPDE`: initial-value option pricing PDE
  `u_t + 𝒜u + r u = 0` with `u(0, x) = Ψ(x)`.
- `Papers.«arxiv-2403.00746».generator_eq_div_form`: equivalence of `nonDivGenerator` and
  `divGenerator` for symmetric `C^1` diffusion matrices and `C^2` functions.

## Source correspondence

- `eq:non_linear_pde`: `OptionPricingPDE`.
- `eq:generator`: `nonDivGenerator`.
- `eq:operator_form`, `eq:coefficients`: `divGenerator`, `modifiedDrift`, and
  `generator_eq_div_form`.
-/

namespace Papers.arxiv_2403_00746

open scoped Matrix

public section

/-- First-order coordinate partial derivative `∂u/∂xᵢ` on `Fin (n + 1) → ℝ`. -/
@[expose]
noncomputable def partialDeriv {n : ℕ} (i : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

theorem partialDeriv_def {n : ℕ} (i : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ) :
    partialDeriv i u = fun x ↦ fderiv ℝ u x (Pi.single i 1) :=
  rfl

@[simp]
theorem partialDeriv_apply {n : ℕ} (i : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    partialDeriv i u x = fderiv ℝ u x (Pi.single i 1) :=
  rfl

/-- Coordinate gradient vector `∇u(x) = (∂u/∂x₀(x), ..., ∂u/∂xₙ(x))`. -/
@[expose]
noncomputable def grad {n : ℕ} (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ partialDeriv i u x

theorem grad_def {n : ℕ} (u : (Fin (n + 1) → ℝ) → ℝ) :
    grad u = fun x i ↦ partialDeriv i u x :=
  rfl

@[simp]
theorem grad_apply {n : ℕ} (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    grad u x i = partialDeriv i u x :=
  rfl

/-- Second-order coordinate partial derivative `∂²u/(∂xᵢ ∂xⱼ) = ∂/∂xᵢ (∂u/∂xⱼ)`. -/
@[expose]
noncomputable def secondPartialDeriv {n : ℕ} (i j : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  partialDeriv i (partialDeriv j u) x

theorem secondPartialDeriv_def {n : ℕ} (i j : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ) :
    secondPartialDeriv i j u = partialDeriv i (partialDeriv j u) :=
  rfl

@[simp]
theorem secondPartialDeriv_apply {n : ℕ} (i j : Fin (n + 1)) (u : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    secondPartialDeriv i j u x = partialDeriv i (partialDeriv j u) x :=
  rfl

/-- Euclidean divergence `∇ · F(x) = ∑ⱼ ∂Fⱼ/∂xⱼ(x)` on `Fin (n + 1) → ℝ`. -/
@[expose]
noncomputable def divergence {n : ℕ} (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ F y j) x

theorem divergence_def {n : ℕ} (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    divergence F = fun x ↦ ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ F y j) x :=
  rfl

@[simp]
theorem divergence_apply {n : ℕ} (F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    divergence F x = ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ F y j) x :=
  rfl

/-- Second-order diffusion generator in non-divergence form:
`𝒜u = -∑_{i,j} a^{ij} ∂²u/(∂xᵢ ∂xⱼ) + ∑_i β^i ∂u/∂xᵢ`. -/
@[expose]
noncomputable def nonDivGenerator {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  -∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a x i j * secondPartialDeriv i j u x +
    ∑ i : Fin (n + 1), β x i * partialDeriv i u x

theorem nonDivGenerator_def {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) :
    nonDivGenerator a β u = fun x ↦
      -∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a x i j * secondPartialDeriv i j u x +
        ∑ i : Fin (n + 1), β x i * partialDeriv i u x :=
  rfl

@[simp]
theorem nonDivGenerator_apply {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    nonDivGenerator a β u x =
      -∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a x i j * secondPartialDeriv i j u x +
        ∑ i : Fin (n + 1), β x i * partialDeriv i u x :=
  rfl

/-- Second-order diffusion generator in divergence form:
`𝒜u = -∇ · (A ∇u) + b · ∇u`. -/
@[expose]
noncomputable def divGenerator {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  -divergence (fun y ↦ A y *ᵥ grad u y) x + ∑ i : Fin (n + 1), b x i * partialDeriv i u x

theorem divGenerator_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) :
    divGenerator A b u = fun x ↦
      -divergence (fun y ↦ A y *ᵥ grad u y) x + ∑ i : Fin (n + 1), b x i * partialDeriv i u x :=
  rfl

@[simp]
theorem divGenerator_apply {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    divGenerator A b u x =
      -divergence (fun y ↦ A y *ᵥ grad u y) x + ∑ i : Fin (n + 1), b x i * partialDeriv i u x :=
  rfl

/-- Modified drift vector `b^i(x) = β^i(x) + ∑ⱼ ∂a^{ij}/∂xⱼ(x)` arising when writing the
generator in divergence form. -/
@[expose]
noncomputable def modifiedDrift {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ β x i + ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ a y i j) x

theorem modifiedDrift_def {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    modifiedDrift a β = fun x i ↦ β x i + ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ a y i j) x :=
  rfl

@[simp]
theorem modifiedDrift_apply {n : ℕ}
    (a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    modifiedDrift a β x i = β x i + ∑ j : Fin (n + 1), partialDeriv j (fun y ↦ a y i j) x :=
  rfl

/-- Option pricing PDE `u_t(t, x) + 𝒜u(t, x) + r u(t, x) = 0` on `(0, T] × Ω` with initial
condition `u(0, x) = Ψ(x)` on `Ω`. -/
@[expose]
noncomputable def OptionPricingPDE {n : ℕ}
    (A : ℝ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r T : ℝ) (Ω : Set (Fin (n + 1) → ℝ)) (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (u : ℝ → (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω,
    deriv (fun s ↦ u s x) t + divGenerator (A t) (b t) (u t) x + r * u t x = 0) ∧
    (∀ x ∈ Ω, u 0 x = Ψ x)

theorem optionPricingPDE_iff {n : ℕ}
    (A : ℝ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r T : ℝ) (Ω : Set (Fin (n + 1) → ℝ)) (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (u : ℝ → (Fin (n + 1) → ℝ) → ℝ) :
    OptionPricingPDE A b r T Ω Ψ u ↔
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω,
        deriv (fun s ↦ u s x) t + divGenerator (A t) (b t) (u t) x + r * u t x = 0) ∧
        (∀ x ∈ Ω, u 0 x = Ψ x) :=
  Iff.rfl

private theorem differentiableAt_partialDeriv_of_contDiff {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    DifferentiableAt ℝ (partialDeriv j u) x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hf2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (Pi.single j 1)) :=
    hf1.clm_apply contDiff_const
  exact hf2.differentiable one_ne_zero x

private theorem partialDeriv_mul {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ)
    {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv j (fun y ↦ f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  change (fderiv ℝ (f * g) x) (Pi.single j 1) = _
  simp only [partialDeriv_apply, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ)
    {f : ι → (Fin (n + 1) → ℝ) → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv j (f i) x := by
  have hs : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    ext y
    simp
  simp only [partialDeriv_apply, hs, fderiv_sum hf, sum_apply]

private theorem secondPartialDeriv_comm {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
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

/-- Product-rule rewriting of a second-order linear diffusion generator into divergence form:
for a symmetric `C^1` diffusion matrix `a` and `C^2` function `u`,
`nonDivGenerator a β u x = divGenerator a (modifiedDrift a β) u x`. -/
theorem generator_eq_div_form {n : ℕ}
    {a : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_symm : ∀ x, (a x).IsSymm)
    (ha_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ a y i j))
    (β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Fin (n + 1) → ℝ) :
    nonDivGenerator a β u x = divGenerator a (modifiedDrift a β) u x := by
  have ha_entry : ∀ i j, Differentiable ℝ (fun y ↦ a y i j) :=
    fun i j ↦ (ha_diff i j).differentiable one_ne_zero
  have hdiv : divergence (fun y ↦ a y *ᵥ grad u y) x =
      ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        (partialDeriv j (fun y ↦ a y i j) x * partialDeriv i u x +
          a x i j * secondPartialDeriv i j u x) := by
    simp only [divergence_apply, Matrix.mulVec, dotProduct, grad_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym_row : (fun y ↦ ∑ i : Fin (n + 1), a y j i * partialDeriv i u y) =
        fun y ↦ ∑ i : Fin (n + 1), a y i j * partialDeriv i u y := by
      ext y
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.IsSymm.apply (ha_symm y) j i]
    rw [hsym_row, partialDeriv_sum Finset.univ j x]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_mul j x (ha_entry i j x)
        (differentiableAt_partialDeriv_of_contDiff hu i x)]
      change partialDeriv j (fun y ↦ a y i j) x * partialDeriv i u x +
        a x i j * secondPartialDeriv j i u x = _
      rw [secondPartialDeriv_comm hu j i x]
    · intro i _
      exact (ha_entry i j x).mul (differentiableAt_partialDeriv_of_contDiff hu i x)
  simp only [nonDivGenerator_apply, divGenerator_apply, hdiv, modifiedDrift_apply]
  have hswap : (∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
      (partialDeriv j (fun y ↦ a y i j) x * partialDeriv i u x +
        a x i j * secondPartialDeriv i j u x)) =
      (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), partialDeriv j (fun y ↦ a y i j) x) *
        partialDeriv i u x) +
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a x i j * secondPartialDeriv i j u x := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hswap]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

end

end Papers.arxiv_2403_00746
