module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv

/-!
# Periodic Finite-Volume Discretization, Entropy-Stable FOM, and Chan's Linear ROM

This module formalizes Section 2 (`sections/Prelims.tex`) and the ideal linear projection lower
bound of Section 5.1 (`sections/Experiments.tex`, lines 125–129) of Klein, Sanderse, Costa,
Pecnik, and Henkes (`arXiv:2407.12627v1`) under standard Lean axioms:

1. **Continuous entropy compatibility and gradient injectivity** (`Prelims.tex`, eqs. (1)–(3)):
   `smooth_entropy_conservation`, `smooth_entropy_conservation_fderiv`,
   `strictMono_grad_of_strictConvexOn`, and `injective_grad_of_strictConvexOn`.
2. **Periodic 1D finite-volume difference and mass operators** (`Prelims.tex`, eqs. (9)–(11)):
   `deltaBarV`, `deltaBarI`, `omegaBar`, `deltaV`, `deltaI`, `omegaH`, `omegaSqrt`,
   `omegaSqrtInv`, skew-adjointness, zero row/column sums, positive definiteness, square-root
   factorizations, and `weightedNorm_omegaH_eq_norm_omegaSqrt`.
3. **Grid-level state, entropy, flux, and potential functionals** (`Prelims.tex`, eq. (12)):
   `cellState`, `gridEntropyVars`, `gridFluxVec`, `localEntropyVec`, `localPotentialVec`,
   `discreteTotalEntropy`, `discreteTotalEntropy_eq_dotProduct`, and
   `hasDerivAt_discreteTotalEntropy`.
4. **Semi-discrete FOM and Chan's linear ROM** (`Prelims.tex`, eqs. (13)–(16); `Experiments.tex`,
   lines 125–129): `conservative_entropy_production_eq_potential`,
   `conservative_entropy_production_eq_zero`, `dissipative_entropy_production_eq_neg_quad`,
   `dissipative_entropy_production_nonpos`, `fom_entropy_stability`, `fom_entropy_conservation`,
   `linearROMProjector`, `linearProjectedEntropyVars`, `chan_linear_rom_entropy_stability`,
   `chan_linear_rom_entropy_conservation`, `chan_galerkin_rom_entropy_stability`, and
   `ideal_linear_projection_lower_bound`.
-/

public section

namespace Papers.arxiv_2407_12627

open scoped Matrix Kronecker InnerProductSpace RealInnerProductSpace
open NumericalAnalysis.SummationByParts

/-! ### 1. Continuous Entropy Compatibility and Gradient Injectivity -/

/-- Smooth solutions of `∂_t u + Df *ᵥ ∂_x u = 0` satisfy `∂_t s(u) + ∂_x F(u) = 0` whenever the
entropy gradient `η` and entropy-flux gradient `dF` satisfy `Dfᵀ *ᵥ η(u) = dF`. -/
theorem smooth_entropy_conservation {n : ℕ} {u : ℝ → ℝ → Fin n → ℝ} {ut ux : Fin n → ℝ}
    {x t : ℝ} {Df : Matrix (Fin n) (Fin n) ℝ} {s F : (Fin n → ℝ) → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ} {dF : Fin n → ℝ}
    (hut : HasDerivAt (fun τ ↦ u x τ) ut t) (hux : HasDerivAt (fun ξ ↦ u ξ t) ux x)
    (hcons : ut + Df *ᵥ ux = 0) (hs : DifferentiableAt ℝ s (u x t))
    (hη : ∀ v : Fin n → ℝ, fderiv ℝ s (u x t) v = η (u x t) ⬝ᵥ v)
    (hF : DifferentiableAt ℝ F (u x t))
    (hdF : ∀ v : Fin n → ℝ, fderiv ℝ F (u x t) v = dF ⬝ᵥ v) (hcomp : Dfᵀ *ᵥ η (u x t) = dF) :
    HasDerivAt (fun τ ↦ s (u x τ)) (η (u x t) ⬝ᵥ ut) t ∧
      HasDerivAt (fun ξ ↦ F (u ξ t)) (dF ⬝ᵥ ux) x ∧ η (u x t) ⬝ᵥ ut + dF ⬝ᵥ ux = 0 := by
  refine ⟨hasDerivAt_comp_of_gradient hut hs hη,
    hasDerivAt_comp_of_gradient (w := fun _ ↦ dF) hux hF hdF, ?_⟩
  rw [← hcomp, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_add, hcons,
    dotProduct_zero]

/-- Nonlinear-flux form of smooth entropy conservation: if `u` solves `∂_t u + ∂_x (f(u)) = 0` at
`(x, t)` and `η(u) ⬝ᵥ Df(u)[v] = DF(u)[v]`, then `∂_t s(u) + ∂_x F(u) = 0` at `(x, t)`. -/
theorem smooth_entropy_conservation_fderiv {n : ℕ} {u : ℝ → ℝ → Fin n → ℝ} {ut ux : Fin n → ℝ}
    {x t : ℝ} {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ}
    (hut : HasDerivAt (fun τ ↦ u x τ) ut t) (hux : HasDerivAt (fun ξ ↦ u ξ t) ux x)
    (hf : DifferentiableAt ℝ f (u x t)) (hcons : ut + fderiv ℝ f (u x t) ux = 0)
    (hs : DifferentiableAt ℝ s (u x t))
    (hη : ∀ v : Fin n → ℝ, fderiv ℝ s (u x t) v = η (u x t) ⬝ᵥ v)
    (hF : DifferentiableAt ℝ F (u x t))
    (hcomp : ∀ v : Fin n → ℝ, η (u x t) ⬝ᵥ fderiv ℝ f (u x t) v = fderiv ℝ F (u x t) v) :
    HasDerivAt (fun ξ ↦ f (u ξ t)) (fderiv ℝ f (u x t) ux) x ∧
      HasDerivAt (fun τ ↦ s (u x τ)) (η (u x t) ⬝ᵥ ut) t ∧
      HasDerivAt (fun ξ ↦ F (u ξ t)) (fderiv ℝ F (u x t) ux) x ∧
      η (u x t) ⬝ᵥ ut + fderiv ℝ F (u x t) ux = 0 := by
  refine ⟨hf.hasFDerivAt.comp_hasDerivAt x hux, hasDerivAt_comp_of_gradient hut hs hη,
    hF.hasFDerivAt.comp_hasDerivAt x hux, ?_⟩
  rw [← hcomp ux, ← dotProduct_add, hcons, dotProduct_zero]

/-- Strict monotonicity `(η u₁ - η u₂) ⬝ᵥ (u₁ - u₂) > 0` of `η = ∇s` for strictly convex `s`. -/
theorem strictMono_grad_of_strictConvexOn {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {s : (Fin n → ℝ) → ℝ} {η : (Fin n → ℝ) → Fin n → ℝ}
    (hs : StrictConvexOn ℝ Ω s) (hdiff : ∀ u ∈ Ω, DifferentiableAt ℝ s u)
    (hη : ∀ u ∈ Ω, ∀ v : Fin n → ℝ, fderiv ℝ s u v = η u ⬝ᵥ v)
    {u₁ u₂ : Fin n → ℝ} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) (hne : u₁ ≠ u₂) :
    0 < (η u₁ - η u₂) ⬝ᵥ (u₁ - u₂) := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ u₂ + t • (u₁ - u₂)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have hconv : γ t = (1 - t) • u₂ + t • u₁ := by ext k; simp [γ]; ring
    rw [hconv]; exact hs.1 hu₂ hu₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ s (γ t)) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ htne a b ha hb hab ↦ ?_⟩
    have hγne : γ t₁ ≠ γ t₂ := fun heq ↦ by
      have hsub : (t₁ - t₂) • (u₁ - u₂) = 0 := by
        calc (t₁ - t₂) • (u₁ - u₂) = γ t₁ - γ t₂ := by ext k; simp [γ]; ring
          _ = 0 := sub_eq_zero.mpr heq
      exact (smul_eq_zero.mp hsub).elim (htne ∘ sub_eq_zero.mp) (hne ∘ sub_eq_zero.mp)
    have haff : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      ext k; simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (hab.symm) * u₂ k
    dsimp only; rw [haff]; exact hs.2 (hγ_mem t₁ ht₁) (hγ_mem t₂ ht₂) hγne ha hb hab
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u₁ - u₂) t := fun t ↦ by
    simpa [γ] using (hasDerivAt_id t).smul_const (u₁ - u₂) |>.const_add u₂
  have h0 : γ 0 = u₂ := by simp [γ]
  have h1 : γ 1 = u₁ := by simp [γ]
  have hd0 : HasDerivAt (fun t ↦ s (γ t)) (η u₂ ⬝ᵥ (u₁ - u₂)) 0 := by
    have hc := hasDerivAt_comp_of_gradient (hγ_deriv 0) (h0.symm ▸ hdiff u₂ hu₂)
      (h0.symm ▸ hη u₂ hu₂)
    rwa [h0] at hc
  have hd1 : HasDerivAt (fun t ↦ s (γ t)) (η u₁ ⬝ᵥ (u₁ - u₂)) 1 := by
    have hc := hasDerivAt_comp_of_gradient (hγ_deriv 1) (h1.symm ▸ hdiff u₁ hu₁)
      (h1.symm ▸ hη u₁ hu₁)
    rwa [h1] at hc
  have hlt := (hγ_strict.lt_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hd0).trans
    (hγ_strict.slope_lt_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hd1)
  rw [sub_dotProduct]; linarith

/-- Injectivity of the entropy-variable mapping `η = ∇s` on `Ω` for strictly convex `s`. -/
theorem injective_grad_of_strictConvexOn {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {s : (Fin n → ℝ) → ℝ} {η : (Fin n → ℝ) → Fin n → ℝ}
    (hs : StrictConvexOn ℝ Ω s) (hdiff : ∀ u ∈ Ω, DifferentiableAt ℝ s u)
    (hη : ∀ u ∈ Ω, ∀ v : Fin n → ℝ, fderiv ℝ s u v = η u ⬝ᵥ v) : Set.InjOn η Ω := by
  intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
  have hpos := strictMono_grad_of_strictConvexOn hs hdiff hη hu₁ hu₂ hne
  rw [heq, sub_self, zero_dotProduct] at hpos; exact lt_irrefl 0 hpos

/-! ### 2. Periodic 1D Finite-Volume Difference and Mass Operators -/

/-- Scalar periodic volume difference matrix `\bar{Δ}_v ∈ ℝ^{N × N}`. -/
def deltaBarV (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of fun i j ↦ if j = i - 1 then (1 : ℝ) else 0
theorem deltaBarV_def (N : ℕ) [NeZero N] :
    deltaBarV N = 1 - Matrix.of fun i j ↦ if j = i - 1 then (1 : ℝ) else 0 := by rfl
@[simp] theorem deltaBarV_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    deltaBarV N i j = (if i = j then (1 : ℝ) else 0) - if j = i - 1 then (1 : ℝ) else 0 := by
  simp [deltaBarV_def, Matrix.one_apply]

/-- Scalar periodic interface difference matrix `\bar{Δ}_i ∈ ℝ^{N × N}`. -/
def deltaBarI (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j ↦ if j = i + 1 then (1 : ℝ) else 0) - 1
theorem deltaBarI_def (N : ℕ) [NeZero N] :
    deltaBarI N = Matrix.of (fun i j ↦ if j = i + 1 then (1 : ℝ) else 0) - 1 := by rfl
@[simp] theorem deltaBarI_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    deltaBarI N i j = (if j = i + 1 then (1 : ℝ) else 0) - if i = j then (1 : ℝ) else 0 := by
  simp [deltaBarI_def, Matrix.one_apply]

/-- Scalar diagonal finite-volume mass matrix `\bar{Ω}_h = \mathrm{diag}(Δx_i)`. -/
def omegaBar {N : ℕ} (Δx : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal Δx
theorem omegaBar_def {N : ℕ} (Δx : Fin N → ℝ) : omegaBar Δx = Matrix.diagonal Δx := by rfl
@[simp] theorem omegaBar_apply {N : ℕ} (Δx : Fin N → ℝ) (i j : Fin N) :
    omegaBar Δx i j = if i = j then Δx i else 0 := by simp [omegaBar_def, Matrix.diagonal_apply]

/-- System volume difference operator `Δ_v = I_n ⊗ \bar{Δ}_v` on `Fin n × Fin N`. -/
def deltaV (n N : ℕ) [NeZero N] : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ deltaBarV N
theorem deltaV_def (n N : ℕ) [NeZero N] :
    deltaV n N = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ deltaBarV N := by rfl
@[simp] theorem deltaV_apply (n N : ℕ) [NeZero N] (p q : Fin n × Fin N) :
    deltaV n N p q = (if p.1 = q.1 then (1 : ℝ) else 0) *
      ((if p.2 = q.2 then (1 : ℝ) else 0) - if q.2 = p.2 - 1 then (1 : ℝ) else 0) := by
  simp [deltaV_def, Matrix.one_apply]

/-- System interface difference operator `Δ_i = I_n ⊗ \bar{Δ}_i` on `Fin n × Fin N`. -/
def deltaI (n N : ℕ) [NeZero N] : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ deltaBarI N
theorem deltaI_def (n N : ℕ) [NeZero N] :
    deltaI n N = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ deltaBarI N := by rfl
@[simp] theorem deltaI_apply (n N : ℕ) [NeZero N] (p q : Fin n × Fin N) :
    deltaI n N p q = (if p.1 = q.1 then (1 : ℝ) else 0) *
      ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - if p.2 = q.2 then (1 : ℝ) else 0) := by
  simp [deltaI_def, Matrix.one_apply]

private lemma one_kronecker_diagonal (n : ℕ) {N : ℕ} (d : Fin N → ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal d =
      Matrix.diagonal (fun p : Fin n × Fin N ↦ d p.2) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- System finite-volume mass matrix `Ω_h = I_n ⊗ \bar{Ω}_h` on `Fin n × Fin N`. -/
def omegaH (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ omegaBar Δx
theorem omegaH_def (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaH n Δx = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ omegaBar Δx := by rfl
theorem omegaH_eq_diagonal (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaH n Δx = Matrix.diagonal (fun p : Fin n × Fin N ↦ Δx p.2) := one_kronecker_diagonal n Δx
@[simp] theorem omegaH_apply (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) (p q : Fin n × Fin N) :
    omegaH n Δx p q = if p = q then Δx p.2 else 0 := by
  rw [omegaH_eq_diagonal, Matrix.diagonal_apply]

/-- Symmetric square root `Ω_h^{1/2} = I_n ⊗ \mathrm{diag}(√Δx_i)`. -/
noncomputable def omegaSqrt (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal (fun i ↦ Real.sqrt (Δx i))
theorem omegaSqrt_def (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaSqrt n Δx =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal (fun i ↦ Real.sqrt (Δx i)) := by rfl
theorem omegaSqrt_eq_diagonal (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaSqrt n Δx = Matrix.diagonal (fun p : Fin n × Fin N ↦ Real.sqrt (Δx p.2)) :=
  one_kronecker_diagonal n (fun i ↦ Real.sqrt (Δx i))
@[simp] theorem omegaSqrt_apply (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) (p q : Fin n × Fin N) :
    omegaSqrt n Δx p q = if p = q then Real.sqrt (Δx p.2) else 0 := by
  rw [omegaSqrt_eq_diagonal, Matrix.diagonal_apply]

/-- Inverse square root `Ω_h^{-1/2} = I_n ⊗ \mathrm{diag}((√Δx_i)⁻¹)`. -/
noncomputable def omegaSqrtInv (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal (fun i ↦ (Real.sqrt (Δx i))⁻¹)
theorem omegaSqrtInv_def (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaSqrtInv n Δx =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal (fun i ↦ (Real.sqrt (Δx i))⁻¹) := by rfl
theorem omegaSqrtInv_eq_diagonal (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) :
    omegaSqrtInv n Δx = Matrix.diagonal (fun p : Fin n × Fin N ↦ (Real.sqrt (Δx p.2))⁻¹) :=
  one_kronecker_diagonal n (fun i ↦ (Real.sqrt (Δx i))⁻¹)
@[simp] theorem omegaSqrtInv_apply (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) (p q : Fin n × Fin N) :
    omegaSqrtInv n Δx p q = if p = q then (Real.sqrt (Δx p.2))⁻¹ else 0 := by
  rw [omegaSqrtInv_eq_diagonal, Matrix.diagonal_apply]

private lemma one_kronecker_mulVec_apply (n : ℕ) {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin n × Fin N → ℝ) (k : Fin n) (i : Fin N) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B) *ᵥ v) (k, i) = (B *ᵥ fun j ↦ v (k, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp [ite_mul, zero_mul]

section OperatorLemmas

variable {n N : ℕ}

@[simp] theorem deltaBarV_mulVec_apply [NeZero N] (g : Fin N → ℝ) (i : Fin N) :
    (deltaBarV N *ᵥ g) i = g i - g (i - 1) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem deltaBarI_mulVec_apply [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    (deltaBarI N *ᵥ v) i = v (i + 1) - v i := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem omegaBar_mulVec_apply (Δx v : Fin N → ℝ) (i : Fin N) :
    (omegaBar Δx *ᵥ v) i = Δx i * v i := by rw [omegaBar_def, Matrix.mulVec_diagonal]

@[simp] theorem deltaV_mulVec_apply [NeZero N] (g : Fin n × Fin N → ℝ) (k : Fin n) (i : Fin N) :
    (deltaV n N *ᵥ g) (k, i) = g (k, i) - g (k, i - 1) := by
  rw [deltaV_def, one_kronecker_mulVec_apply, deltaBarV_mulVec_apply]

@[simp] theorem deltaI_mulVec_apply [NeZero N] (v : Fin n × Fin N → ℝ) (k : Fin n) (i : Fin N) :
    (deltaI n N *ᵥ v) (k, i) = v (k, i + 1) - v (k, i) := by
  rw [deltaI_def, one_kronecker_mulVec_apply, deltaBarI_mulVec_apply]

@[simp] theorem omegaH_mulVec_apply (Δx : Fin N → ℝ) (v : Fin n × Fin N → ℝ)
    (k : Fin n) (i : Fin N) : (omegaH n Δx *ᵥ v) (k, i) = Δx i * v (k, i) := by
  rw [omegaH_eq_diagonal, Matrix.mulVec_diagonal]

@[simp] theorem omegaSqrt_mulVec_apply (Δx : Fin N → ℝ) (v : Fin n × Fin N → ℝ)
    (k : Fin n) (i : Fin N) : (omegaSqrt n Δx *ᵥ v) (k, i) = Real.sqrt (Δx i) * v (k, i) := by
  rw [omegaSqrt_eq_diagonal, Matrix.mulVec_diagonal]

@[simp] theorem omegaSqrtInv_mulVec_apply (Δx : Fin N → ℝ) (v : Fin n × Fin N → ℝ)
    (k : Fin n) (i : Fin N) :
    (omegaSqrtInv n Δx *ᵥ v) (k, i) = (Real.sqrt (Δx i))⁻¹ * v (k, i) := by
  rw [omegaSqrtInv_eq_diagonal, Matrix.mulVec_diagonal]

end OperatorLemmas

/-- Scalar skew-adjointness relation `\bar{Δ}_v = -\bar{Δ}_iᵀ` (`Prelims.tex`, eq. (9)). -/
theorem deltaBarV_eq_neg_transpose_deltaBarI (N : ℕ) [NeZero N] :
    deltaBarV N = -(deltaBarI N)ᵀ := by
  ext i j
  have heq : (j = i - 1) ↔ (i = j + 1) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp only [deltaBarV_apply, Matrix.neg_apply, Matrix.transpose_apply, deltaBarI_apply, heq]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- System skew-adjointness relation `Δ_v = -Δ_iᵀ`. -/
theorem deltaV_eq_neg_transpose_deltaI (n N : ℕ) [NeZero N] : deltaV n N = -(deltaI n N)ᵀ := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  have hscalar := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i₁ i₂)
    (deltaBarV_eq_neg_transpose_deltaBarI N)
  simp only [deltaBarV_apply, Matrix.neg_apply, Matrix.transpose_apply, deltaBarI_apply] at hscalar
  simp only [deltaV_apply, Matrix.neg_apply, Matrix.transpose_apply, deltaI_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp [hscalar]
  · simp [hk, Ne.symm hk]

/-- Zero column sum of `\bar{Δ}_i`. -/
theorem deltaBarI_sum_col (N : ℕ) [NeZero N] (j : Fin N) : ∑ i : Fin N, deltaBarI N i j = 0 := by
  have hshift : ∀ i : Fin N, (j = i + 1) ↔ (i = j - 1) :=
    fun i ↦ ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp only [deltaBarI_apply, Finset.sum_sub_distrib, hshift, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_self]

/-- Zero row sum of `\bar{Δ}_i`. -/
theorem deltaBarI_sum_row (N : ℕ) [NeZero N] (i : Fin N) : ∑ j : Fin N, deltaBarI N i j = 0 := by
  simp only [deltaBarI_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Zero column sum of `\bar{Δ}_v`. -/
theorem deltaBarV_sum_col (N : ℕ) [NeZero N] (j : Fin N) : ∑ i : Fin N, deltaBarV N i j = 0 := by
  simp only [deltaBarV_eq_neg_transpose_deltaBarI, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, deltaBarI_sum_row, neg_zero]

/-- Zero row sum of `\bar{Δ}_v`. -/
theorem deltaBarV_sum_row (N : ℕ) [NeZero N] (i : Fin N) : ∑ j : Fin N, deltaBarV N i j = 0 := by
  simp only [deltaBarV_eq_neg_transpose_deltaBarI, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, deltaBarI_sum_col, neg_zero]

/-- Periodic telescoping identity `1ᵀ \bar{Δ}_i v = 0`. -/
theorem one_dotProduct_deltaBarI_mulVec {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (deltaBarI N *ᵥ v) = 0 := by
  simp only [dotProduct, one_mul, deltaBarI_mulVec_apply, Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin N)) v

/-- Symmetry of the mass matrix `Ω_h`. -/
theorem isSymm_omegaH (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) : (omegaH n Δx).IsSymm :=
  omegaH_eq_diagonal n Δx ▸ Matrix.isSymm_diagonal _

/-- Symmetry of `Ω_h^{1/2}`. -/
theorem isSymm_omegaSqrt (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) : (omegaSqrt n Δx).IsSymm :=
  omegaSqrt_eq_diagonal n Δx ▸ Matrix.isSymm_diagonal _

/-- Symmetry of `Ω_h^{-1/2}`. -/
theorem isSymm_omegaSqrtInv (n : ℕ) {N : ℕ} (Δx : Fin N → ℝ) : (omegaSqrtInv n Δx).IsSymm :=
  omegaSqrtInv_eq_diagonal n Δx ▸ Matrix.isSymm_diagonal _

/-- Strict positive definiteness of `Ω_h` for positive cell widths `Δx_i > 0`. -/
theorem posDef_omegaH (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i) :
    (omegaH n Δx).PosDef := omegaH_eq_diagonal n Δx ▸ Matrix.PosDef.diagonal fun p ↦ hΔx p.2

/-- Positive semidefiniteness of `Ω_h` for nonnegative cell widths `Δx_i ≥ 0`. -/
theorem posSemidef_omegaH (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 ≤ Δx i) :
    (omegaH n Δx).PosSemidef := omegaH_eq_diagonal n Δx ▸ Matrix.PosSemidef.diagonal fun p ↦ hΔx p.2

/-- Gram factorization `(Ω_h^{1/2})ᵀ Ω_h^{1/2} = Ω_h` for `Δx_i ≥ 0`. -/
theorem omegaSqrt_transpose_mul_self (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i) : (omegaSqrt n Δx)ᵀ * omegaSqrt n Δx = omegaH n Δx := by
  rw [(isSymm_omegaSqrt n Δx).eq, omegaSqrt_eq_diagonal, omegaH_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext p; exact Real.mul_self_sqrt (hΔx p.2)

/-- Right inverse identity `Ω_h^{1/2} Ω_h^{-1/2} = I` for `Δx_i > 0`. -/
theorem omegaSqrt_mul_omegaSqrtInv (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) : omegaSqrt n Δx * omegaSqrtInv n Δx = 1 := by
  rw [omegaSqrt_eq_diagonal, omegaSqrtInv_eq_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext p; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hΔx p.2)).ne'

/-- Left inverse identity `Ω_h^{-1/2} Ω_h^{1/2} = I` for `Δx_i > 0`. -/
theorem omegaSqrtInv_mul_omegaSqrt (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) : omegaSqrtInv n Δx * omegaSqrt n Δx = 1 := by
  rw [omegaSqrtInv_eq_diagonal, omegaSqrt_eq_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext p; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hΔx p.2)).ne'

/-- The `Ω_h`-weighted quadratic norm equals the Euclidean norm after applying `Ω_h^{1/2}`. -/
theorem weightedNorm_omegaH_eq_norm_omegaSqrt (n : ℕ) {N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i) (x : EuclideanSpace ℝ (Fin n × Fin N)) :
    Matrix.weightedNorm (omegaH n Δx) x = ‖(omegaSqrt n Δx).toEuclideanLin x‖ :=
  Matrix.weightedNorm_eq_norm_toEuclideanLin (omegaSqrt_transpose_mul_self n hΔx) x

/-! ### 3. Grid-Level Entropy, Flux, and Potential Vectors -/

/-- Conserved-variable vector `u_i ∈ ℝ^n` in cell `i` extracted from `u : Fin n × Fin N → ℝ`. -/
def cellState {n N : ℕ} (u : Fin n × Fin N → ℝ) (i : Fin N) : Fin n → ℝ := fun k ↦ u (k, i)
theorem cellState_def {n N : ℕ} (u : Fin n × Fin N → ℝ) :
    cellState u = fun i k ↦ u (k, i) := by rfl
@[simp] theorem cellState_apply {n N : ℕ} (u : Fin n × Fin N → ℝ) (i : Fin N) (k : Fin n) :
    cellState u i k = u (k, i) := by rfl

/-- Grid vector `η_h(u)` of entropy variables evaluated cellwise. -/
def gridEntropyVars {n N : ℕ} (η : (Fin n → ℝ) → Fin n → ℝ) (u : Fin n × Fin N → ℝ) :
    Fin n × Fin N → ℝ := fun p ↦ η (cellState u p.2) p.1
theorem gridEntropyVars_def {n N : ℕ} (η : (Fin n → ℝ) → Fin n → ℝ) :
    gridEntropyVars η = fun (u : Fin n × Fin N → ℝ) p ↦ η (cellState u p.2) p.1 := by rfl
@[simp] theorem gridEntropyVars_apply {n N : ℕ} (η : (Fin n → ℝ) → Fin n → ℝ)
    (u : Fin n × Fin N → ℝ) (p : Fin n × Fin N) :
    gridEntropyVars η u p = η (cellState u p.2) p.1 := by rfl

/-- Periodic interface numerical-flux vector `f_h(u)` with `(k, i)`-entry `fNum u_{i+1} u_i k`. -/
def gridFluxVec {n N : ℕ} [NeZero N] (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (u : Fin n × Fin N → ℝ) : Fin n × Fin N → ℝ :=
  fun p ↦ fNum (cellState u (p.2 + 1)) (cellState u p.2) p.1
theorem gridFluxVec_def {n N : ℕ} [NeZero N] (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    gridFluxVec fNum =
      fun (u : Fin n × Fin N → ℝ) p ↦ fNum (cellState u (p.2 + 1)) (cellState u p.2) p.1 := by rfl
@[simp] theorem gridFluxVec_apply {n N : ℕ} [NeZero N]
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (u : Fin n × Fin N → ℝ) (p : Fin n × Fin N) :
    gridFluxVec fNum u p = fNum (cellState u (p.2 + 1)) (cellState u p.2) p.1 := by rfl

/-- Volume-based local entropy vector `s_h(u) = [s(u_0), …, s(u_{N-1})]ᵀ ∈ ℝ^N`. -/
def localEntropyVec {n N : ℕ} (s : (Fin n → ℝ) → ℝ) (u : Fin n × Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ s (cellState u i)
theorem localEntropyVec_def {n N : ℕ} (s : (Fin n → ℝ) → ℝ) :
    localEntropyVec s = fun (u : Fin n × Fin N → ℝ) i ↦ s (cellState u i) := by rfl
@[simp] theorem localEntropyVec_apply {n N : ℕ} (s : (Fin n → ℝ) → ℝ) (u : Fin n × Fin N → ℝ)
    (i : Fin N) : localEntropyVec s u i = s (cellState u i) := by rfl

/-- Volume-based entropy-flux potential vector `ψ_h(u) = [ψ(u_0), …, ψ(u_{N-1})]ᵀ ∈ ℝ^N`. -/
def localPotentialVec {n N : ℕ} (ψ : (Fin n → ℝ) → ℝ) (u : Fin n × Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ ψ (cellState u i)
theorem localPotentialVec_def {n N : ℕ} (ψ : (Fin n → ℝ) → ℝ) :
    localPotentialVec ψ = fun (u : Fin n × Fin N → ℝ) i ↦ ψ (cellState u i) := by rfl
@[simp] theorem localPotentialVec_apply {n N : ℕ} (ψ : (Fin n → ℝ) → ℝ) (u : Fin n × Fin N → ℝ)
    (i : Fin N) : localPotentialVec ψ u i = ψ (cellState u i) := by rfl

/-- Discrete total entropy functional `S_h[u] = ∑_{i=0}^{N-1} Δx_i s(u_i)`. -/
def discreteTotalEntropy {n N : ℕ} (Δx : Fin N → ℝ) (s : (Fin n → ℝ) → ℝ)
    (u : Fin n × Fin N → ℝ) : ℝ := ∑ i : Fin N, Δx i * s (cellState u i)
theorem discreteTotalEntropy_def {n N : ℕ} (Δx : Fin N → ℝ) (s : (Fin n → ℝ) → ℝ) :
    discreteTotalEntropy Δx s =
      fun (u : Fin n × Fin N → ℝ) ↦ ∑ i : Fin N, Δx i * s (cellState u i) := by rfl
@[simp] theorem discreteTotalEntropy_apply {n N : ℕ} (Δx : Fin N → ℝ) (s : (Fin n → ℝ) → ℝ)
    (u : Fin n × Fin N → ℝ) :
    discreteTotalEntropy Δx s u = ∑ i : Fin N, Δx i * s (cellState u i) := by rfl

/-- Matrix-vector representation `S_h[u] = 1ᵀ \bar{Ω}_h s_h(u)` (`Prelims.tex`, eq. (12)). -/
theorem discreteTotalEntropy_eq_dotProduct {n N : ℕ} (Δx : Fin N → ℝ) (s : (Fin n → ℝ) → ℝ)
    (u : Fin n × Fin N → ℝ) :
    discreteTotalEntropy Δx s u =
      (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (omegaBar Δx *ᵥ localEntropyVec s u) := by simp [dotProduct]

/-- Time derivative `d/dt S_h[u(t)] = η_h(u(t))ᵀ Ω_h u'(t)` (`Prelims.tex`, line 209). -/
theorem hasDerivAt_discreteTotalEntropy {n N : ℕ} (Δx : Fin N → ℝ)
    {s : (Fin n → ℝ) → ℝ} {η : (Fin n → ℝ) → Fin n → ℝ}
    {u : ℝ → Fin n × Fin N → ℝ} {u' : Fin n × Fin N → ℝ} {t : ℝ} (hu : HasDerivAt u u' t)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (u t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (u t) i) v = η (cellState (u t) i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (u τ))
      (gridEntropyVars η (u t) ⬝ᵥ (omegaH n Δx *ᵥ u')) t := by
  have hcell : ∀ i : Fin N, HasDerivAt (fun τ ↦ cellState (u τ) i) (cellState u' i) t :=
    fun i ↦ hasDerivAt_pi.mpr fun k ↦ hasDerivAt_pi.mp hu (k, i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_comp_of_gradient (hcell i) (hs i) (hη i)).const_mul (Δx i)
  have heq : ∑ i : Fin N, Δx i * (η (cellState (u t) i) ⬝ᵥ cellState u' i) =
      gridEntropyVars η (u t) ⬝ᵥ (omegaH n Δx *ᵥ u') := by
    simp only [dotProduct, Fintype.sum_prod_type, gridEntropyVars_apply, omegaH_mulVec_apply,
      cellState_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← heq]; exact hsum

/-! ### 4. Entropy Telescoping, Dissipation, FOM, and Chan's Linear ROM -/

section EntropyProduction

variable {n N : ℕ} [NeZero N] {Ω : Set (Fin n → ℝ)}
  {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
  {η : (Fin n → ℝ) → Fin n → ℝ} {fEC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}

/-- Tadmor flux-differencing identity `-η_h(v)ᵀ Δ_v f_h^*(v) = 1ᵀ \bar{Δ}_i ψ_h(v)`. -/
theorem conservative_entropy_production_eq_potential (hEC : IsEntropyConservativeFlux Ω f F η fEC)
    {v : Fin n × Fin N → ℝ} (hv : ∀ i : Fin N, cellState v i ∈ Ω) :
    -(gridEntropyVars η v ⬝ᵥ (deltaV n N *ᵥ gridFluxVec fEC v)) =
      (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (deltaBarI N *ᵥ localPotentialVec (fluxPotential f F η) v) := by
  rw [deltaV_eq_neg_transpose_deltaI, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Fintype.sum_prod_type, deltaI_mulVec_apply, gridEntropyVars_apply,
    gridFluxVec_apply, one_mul, deltaBarI_mulVec_apply, localPotentialVec_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [dotProduct, Pi.sub_apply] using hEC.tadmor_eq (hv (i + 1)) (hv i)

/-- Periodic cancellation `-η_h(v)ᵀ Δ_v f_h^*(v) = 0` for any EC flux (`Prelims.tex`, line 228). -/
theorem conservative_entropy_production_eq_zero (hEC : IsEntropyConservativeFlux Ω f F η fEC)
    {v : Fin n × Fin N → ℝ} (hv : ∀ i : Fin N, cellState v i ∈ Ω) :
    -(gridEntropyVars η v ⬝ᵥ (deltaV n N *ᵥ gridFluxVec fEC v)) = 0 := by
  rw [conservative_entropy_production_eq_potential hEC hv, one_dotProduct_deltaBarI_mulVec]

/-- Interface dissipation identity `ηᵀ Δ_v D Δ_i η = -(Δ_i η)ᵀ D (Δ_i η)`. -/
theorem dissipative_entropy_production_eq_neg_quad
    (D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (ηVec : Fin n × Fin N → ℝ) :
    ηVec ⬝ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ ηVec))) =
      -(deltaI n N *ᵥ ηVec ⬝ᵥ (D *ᵥ (deltaI n N *ᵥ ηVec))) := by
  rw [deltaV_eq_neg_transpose_deltaI, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Nonpositivity of the entropy dissipation rate when `D` is positive semidefinite. -/
theorem dissipative_entropy_production_nonpos
    {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} (hD : D.PosSemidef)
    (ηVec : Fin n × Fin N → ℝ) :
    ηVec ⬝ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ ηVec))) ≤ 0 := by
  have hnn := hD.dotProduct_mulVec_nonneg (deltaI n N *ᵥ ηVec)
  rw [dissipative_entropy_production_eq_neg_quad]
  exact neg_nonpos.mpr (by simpa only [star_trivial] using hnn)

/-- Semi-discrete entropy stability of the finite-volume FOM (`Prelims.tex`, eq. (13)). -/
theorem fom_entropy_stability {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i)
    {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    {u : ℝ → Fin n × Fin N → ℝ} {u' : Fin n × Fin N → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef)
    (hu : HasDerivAt u u' t) (hmem : ∀ i : Fin N, cellState (u t) i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (u t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (u t) i) v = η (cellState (u t) i) ⬝ᵥ v)
    (hfom : omegaH n Δx *ᵥ u' + deltaV n N *ᵥ gridFluxVec fEC (u t) =
      deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t)))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (u τ))
        (-(deltaI n N *ᵥ gridEntropyVars η (u t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t))))) t ∧
      -(deltaI n N *ᵥ gridEntropyVars η (u t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t)))) ≤ 0 := by
  have hderiv := hasDerivAt_discreteTotalEntropy Δx hu hs hη
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_omegaH n hΔx).isUnit
  have hrhs0 : omegaH n Δx *ᵥ u' = -(deltaV n N *ᵥ gridFluxVec fEC (u t)) +
      deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t))) := by rw [← hfom]; abel
  have hrhs : u' = (omegaH n Δx)⁻¹ *ᵥ (-(deltaV n N *ᵥ gridFluxVec fEC (u t)) +
      deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t)))) := by
    have hmul := congrArg ((omegaH n Δx)⁻¹ *ᵥ ·) hrhs0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hmul
  have hω_mulVec : ∀ w : Fin n × Fin N → ℝ, omegaH n Δx *ᵥ ((omegaH n Δx)⁻¹ *ᵥ w) = w :=
    fun w ↦ by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hrate : gridEntropyVars η (u t) ⬝ᵥ (omegaH n Δx *ᵥ u') =
      -(deltaI n N *ᵥ gridEntropyVars η (u t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (u t)))) := by
    rw [hrhs, hω_mulVec, dotProduct_add, dotProduct_neg,
      conservative_entropy_production_eq_zero hEC hmem, zero_add,
      dissipative_entropy_production_eq_neg_quad]
  rw [hrate] at hderiv
  refine ⟨hderiv, ?_⟩
  rw [← dissipative_entropy_production_eq_neg_quad]
  exact dissipative_entropy_production_nonpos hD (gridEntropyVars η (u t))

/-- Exact semi-discrete entropy conservation `d/dt S_h[u_h] = 0` for the dissipation-free FOM. -/
theorem fom_entropy_conservation {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i)
    {u : ℝ → Fin n × Fin N → ℝ} {u' : Fin n × Fin N → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F η fEC)
    (hu : HasDerivAt u u' t) (hmem : ∀ i : Fin N, cellState (u t) i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (u t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (u t) i) v = η (cellState (u t) i) ⬝ᵥ v)
    (hfom : omegaH n Δx *ᵥ u' + deltaV n N *ᵥ gridFluxVec fEC (u t) = 0) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (u τ)) 0 t := by
  simpa using (fom_entropy_stability (D := 0) hΔx hEC Matrix.PosSemidef.zero hu hmem hs hη
    (by simpa using hfom)).1

end EntropyProduction

/-- Linear `Ω_h`-orthogonal projector `Π = Φ Φᵀ Ω_h` onto the reduced subspace spanned by `Φ`. -/
def linearROMProjector {n N r : ℕ} (Δx : Fin N → ℝ)
    (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  Φ * Φᵀ * omegaH n Δx
theorem linearROMProjector_def {n N r : ℕ} (Δx : Fin N → ℝ)
    (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    linearROMProjector Δx Φ = Φ * Φᵀ * omegaH n Δx := by rfl
@[simp] theorem linearROMProjector_apply {n N r : ℕ} (Δx : Fin N → ℝ)
    (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ) (p q : Fin n × Fin N) :
    linearROMProjector Δx Φ p q = (Φ * Φᵀ) p q * Δx q.2 := by
  rw [linearROMProjector_def, omegaH_eq_diagonal, Matrix.mul_diagonal]

/-- Idempotence `Π² = Π` of `linearROMProjector` when `Φᵀ Ω_h Φ = I`. -/
theorem linearROMProjector_mul_self {n N r : ℕ} {Δx : Fin N → ℝ}
    {Φ : Matrix (Fin n × Fin N) (Fin r) ℝ} (hΦ : Φᵀ * omegaH n Δx * Φ = 1) :
    linearROMProjector Δx Φ * linearROMProjector Δx Φ = linearROMProjector Δx Φ := by
  calc linearROMProjector Δx Φ * linearROMProjector Δx Φ
      = Φ * (Φᵀ * omegaH n Δx * Φ) * Φᵀ * omegaH n Δx := by
          simp only [linearROMProjector_def, Matrix.mul_assoc]
    _ = linearROMProjector Δx Φ := by rw [hΦ, Matrix.mul_one, linearROMProjector_def]

/-- `linearROMProjector Δx Φ` fixes the reduced basis `Φ` when `Φᵀ Ω_h Φ = I`. -/
theorem linearROMProjector_mul_basis {n N r : ℕ} {Δx : Fin N → ℝ}
    {Φ : Matrix (Fin n × Fin N) (Fin r) ℝ} (hΦ : Φᵀ * omegaH n Δx * Φ = 1) :
    linearROMProjector Δx Φ * Φ = Φ := by
  calc linearROMProjector Δx Φ * Φ = Φ * (Φᵀ * omegaH n Δx * Φ) := by
        simp only [linearROMProjector_def, Matrix.mul_assoc]
    _ = Φ := by rw [hΦ, Matrix.mul_one]

/-- Projected entropy variables `η̃_r(a) = Φ Φᵀ Ω_h η_h(Φ a)` of Chan's linear ROM. -/
def linearProjectedEntropyVars {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) : Fin n × Fin N → ℝ :=
  linearROMProjector Δx Φ *ᵥ gridEntropyVars η (Φ *ᵥ a)
theorem linearProjectedEntropyVars_def {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    linearProjectedEntropyVars Δx η Φ =
      fun a ↦ linearROMProjector Δx Φ *ᵥ gridEntropyVars η (Φ *ᵥ a) := by rfl
@[simp] theorem linearProjectedEntropyVars_apply {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) (p : Fin n × Fin N) :
    linearProjectedEntropyVars Δx η Φ a p =
      ((Φ * Φᵀ * omegaH n Δx) *ᵥ gridEntropyVars η (Φ *ᵥ a)) p := by
  rw [linearProjectedEntropyVars_def, linearROMProjector_def]

section ChanLinearROM

variable {n N r : ℕ} [NeZero N] {Δx : Fin N → ℝ} {Ω : Set (Fin n → ℝ)}
  {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
  {η : (Fin n → ℝ) → Fin n → ℝ} {fEC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
  {Φ : Matrix (Fin n × Fin N) (Fin r) ℝ} {a : ℝ → Fin r → ℝ} {a' : Fin r → ℝ} {t : ℝ}
  {uTilde : Fin n × Fin N → ℝ}

/-- Entropy stability of Chan's entropy-projected linear ROM (`Prelims.tex`, eq. (16)). -/
theorem chan_linear_rom_entropy_stability {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hΦ : Φᵀ * omegaH n Δx * Φ = 1)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (huTilde : gridEntropyVars η uTilde = linearProjectedEntropyVars Δx η Φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (Φ *ᵥ a t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (Φ *ᵥ a t) i) v = η (cellState (Φ *ᵥ a t) i) ⬝ᵥ v)
    (hrom : a' + Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      Φᵀ *ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (Φ *ᵥ a τ))
        (-(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) t ∧
      -(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))) ≤ 0 := by
  have hΦa : HasDerivAt (fun τ ↦ Φ *ᵥ a τ) (Φ *ᵥ a') t := hasDerivAt_pi.mpr fun p ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp ha j).const_mul (Φ p j)
  have hderiv := hasDerivAt_discreteTotalEntropy Δx hΦa hs hη
  have hω_pos : (omegaH n Δx).PosDef := posDef_omegaH n hΔx
  have hproj : ∀ w : Fin n × Fin N → ℝ,
      gridEntropyVars η (Φ *ᵥ a t) ⬝ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ (Φᵀ *ᵥ w))) =
        linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ w := fun w ↦ by
    have hT : (omegaH n Δx * Φ * Φᵀ)ᵀ = linearROMProjector Δx Φ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hω_pos.isHermitian.isSymm.eq, ← Matrix.mul_assoc, linearROMProjector_def]
    calc gridEntropyVars η (Φ *ᵥ a t) ⬝ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ (Φᵀ *ᵥ w)))
        = (gridEntropyVars η (Φ *ᵥ a t) ᵥ* (omegaH n Δx * Φ * Φᵀ)) ⬝ᵥ w := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.dotProduct_mulVec]
      _ = linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ w := by
            rw [← Matrix.mulVec_transpose, hT, linearProjectedEntropyVars_def]
  have ha'0 : a' = -(Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde)) +
      Φᵀ *ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))) := by
    rw [← hrom]; abel
  have hidem : linearROMProjector Δx Φ * Φ = Φ := linearROMProjector_mul_basis hΦ
  have ha' : Φ *ᵥ a' = -(Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
      Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ
        (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) := by
    have h := congrArg (Φ *ᵥ ·) ha'0
    simpa only [Matrix.mulVec_add, Matrix.mulVec_neg] using h
  have hrate : gridEntropyVars η (Φ *ᵥ a t) ⬝ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ a')) =
      -(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))) := by
    have ha'' : Φ *ᵥ a' = -(Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
        Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ
          (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) := by
      calc Φ *ᵥ a' = (linearROMProjector Δx Φ * Φ) *ᵥ a' := by rw [hidem]
        _ = linearROMProjector Δx Φ *ᵥ (Φ *ᵥ a') := (Matrix.mulVec_mulVec _ _ _).symm
        _ = linearROMProjector Δx Φ *ᵥ
            (-(Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
              Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ
                (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))))) := by
            rw [ha']
        _ = -(Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
            Φ *ᵥ (Φᵀ *ᵥ (deltaV n N *ᵥ
              (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
              ← Matrix.mul_assoc, hidem]
    rw [ha'', Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg, hproj, hproj,
      ← huTilde, conservative_entropy_production_eq_zero hEC hmem, zero_add, huTilde,
      dissipative_entropy_production_eq_neg_quad]
  rw [hrate] at hderiv
  refine ⟨hderiv, ?_⟩
  rw [← dissipative_entropy_production_eq_neg_quad]
  exact dissipative_entropy_production_nonpos hD (linearProjectedEntropyVars Δx η Φ (a t))

/-- Exact entropy conservation `d/dt S_h[Φ a] = 0` for Chan's linear ROM without dissipation. -/
theorem chan_linear_rom_entropy_conservation
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hΦ : Φᵀ * omegaH n Δx * Φ = 1)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (ha : HasDerivAt a a' t)
    (huTilde : gridEntropyVars η uTilde = linearProjectedEntropyVars Δx η Φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (Φ *ᵥ a t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (Φ *ᵥ a t) i) v = η (cellState (Φ *ᵥ a t) i) ⬝ᵥ v)
    (hrom : a' + Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) = 0) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (Φ *ᵥ a τ)) 0 t := by
  simpa using (chan_linear_rom_entropy_stability (D := 0) hΔx hΦ hEC Matrix.PosSemidef.zero ha
    huTilde hmem hs hη (by simpa using hrom)).1

/-- Galerkin-orthogonality form of Chan's linear ROM (`Prelims.tex`, lines 250–260 and eq. (16)). -/
theorem chan_galerkin_rom_entropy_stability {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hΦ : Φᵀ * omegaH n Δx * Φ = 1)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (huTilde : gridEntropyVars η uTilde = linearProjectedEntropyVars Δx η Φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (Φ *ᵥ a t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (Φ *ᵥ a t) i) v = η (cellState (Φ *ᵥ a t) i) ⬝ᵥ v)
    (hgal : Φᵀ *ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ a') + deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      Φᵀ *ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (Φ *ᵥ a τ))
        (-(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) t ∧
      -(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))) ≤ 0 := by
  have hmass : Φᵀ *ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ a')) = a' := by
    calc Φᵀ *ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ a')) = (Φᵀ * omegaH n Δx * Φ) *ᵥ a' := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = a' := by rw [hΦ, Matrix.one_mulVec]
  rw [Matrix.mulVec_add, hmass] at hgal
  exact chan_linear_rom_entropy_stability hΔx hΦ hEC hD ha huTilde hmem hs hη hgal

end ChanLinearROM

/-- Ideal `Ω_h`-orthogonal linear projection error lower bound (`Experiments.tex`, lines 125–129):
for `Δx_i ≥ 0` and `Φᵀ Ω_h Φ = I`, `‖(I - Φ Φᵀ Ω_h) u_h‖_{Ω_h} ≤ ‖u_h - Φ c‖_{Ω_h}`. -/
theorem ideal_linear_projection_lower_bound {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i)
    {Φ : Matrix (Fin n × Fin N) (Fin r) ℝ} (hΦ : Φᵀ * omegaH n Δx * Φ = 1)
    (u_h : EuclideanSpace ℝ (Fin n × Fin N)) (c : Fin r → ℝ) :
    Matrix.weightedNorm (omegaH n Δx) ((1 - linearROMProjector Δx Φ).toEuclideanLin u_h) ≤
      Matrix.weightedNorm (omegaH n Δx) (u_h - WithLp.toLp 2 (Φ *ᵥ c)) := by
  rw [weightedNorm_omegaH_eq_norm_omegaSqrt n hΔx, weightedNorm_omegaH_eq_norm_omegaSqrt n hΔx]
  let W := omegaSqrt n Δx
  let P := linearROMProjector Δx Φ
  let d : Fin r → ℝ := (Φᵀ * omegaH n Δx) *ᵥ u_h.ofLp - c
  let x₁ : EuclideanSpace ℝ (Fin n × Fin N) := W.toEuclideanLin ((1 - P).toEuclideanLin u_h)
  let x₂ : EuclideanSpace ℝ (Fin n × Fin N) := W.toEuclideanLin (WithLp.toLp 2 (Φ *ᵥ d))
  have hdecomp : u_h - WithLp.toLp 2 (Φ *ᵥ c) =
      (1 - P).toEuclideanLin u_h + WithLp.toLp 2 (Φ *ᵥ d) := by
    ext p
    have h1 : ((1 - P).toEuclideanLin u_h).ofLp = (1 - P) *ᵥ u_h.ofLp := rfl
    have hPeq : (Φ * (Φᵀ * omegaH n Δx)) *ᵥ u_h.ofLp = P *ᵥ u_h.ofLp := by
      rw [← Matrix.mul_assoc, ← linearROMProjector_def]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, h1, Matrix.sub_mulVec, Matrix.one_mulVec, d,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPeq, Pi.sub_apply, Pi.add_apply]
    ring
  have hsum : W.toEuclideanLin (u_h - WithLp.toLp 2 (Φ *ᵥ c)) = x₁ + x₂ := by rw [hdecomp, map_add]
  have horth_mat : (W * (1 - P))ᵀ * (W * Φ) = 0 := by
    have hPT : Pᵀ = omegaH n Δx * Φ * Φᵀ := by
      rw [show P = linearROMProjector Δx Φ from rfl, linearROMProjector_def, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_omegaH n Δx).eq,
        Matrix.mul_assoc]
    calc (W * (1 - P))ᵀ * (W * Φ)
        = (1 - P)ᵀ * (Wᵀ * W) * Φ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 - Pᵀ) * omegaH n Δx * Φ := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, omegaSqrt_transpose_mul_self n hΔx]
      _ = omegaH n Δx * Φ - omegaH n Δx * Φ * (Φᵀ * omegaH n Δx * Φ) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hPT]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hΦ, Matrix.mul_one, sub_self]
  have hinner : ⟪x₁, x₂⟫_ℝ = 0 := by
    have hx₁ : x₁.ofLp = (W * (1 - P)) *ᵥ u_h.ofLp := by
      change W *ᵥ ((1 - P) *ᵥ u_h.ofLp) = _; rw [Matrix.mulVec_mulVec]
    have hx₂ : x₂.ofLp = (W * Φ) *ᵥ d := by
      change W *ᵥ (Φ *ᵥ d) = _; rw [Matrix.mulVec_mulVec]
    calc ⟪x₁, x₂⟫_ℝ = x₂.ofLp ⬝ᵥ x₁.ofLp := EuclideanSpace.inner_eq_star_dotProduct x₁ x₂
      _ = ((W * (1 - P)) *ᵥ u_h.ofLp) ⬝ᵥ ((W * Φ) *ᵥ d) := by rw [dotProduct_comm, hx₁, hx₂]
      _ = u_h.ofLp ⬝ᵥ (((W * (1 - P))ᵀ * (W * Φ)) *ᵥ d) := by
          rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
      _ = 0 := by rw [horth_mat, Matrix.zero_mulVec, dotProduct_zero]
  have hsq : ‖x₁‖ ^ 2 ≤ ‖x₁ + x₂‖ ^ 2 := by
    rw [norm_add_sq_real, hinner]; nlinarith [sq_nonneg ‖x₂‖]
  rw [hsum]; nlinarith [norm_nonneg x₁, norm_nonneg (x₁ + x₂)]

end Papers.arxiv_2407_12627
