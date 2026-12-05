module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2404_18457.LinearOscillations1D
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Multi-Dimensional Thermoviscoelastic Oscillations

Formalization of Section 2.3 of `arXiv:2404.18457` (Tzavaras, 2024):
- Multi-dimensional linear thermoviscoelasticity (`lintved`) with symmetric rank-1 convex
  fourth-order elasticity tensor `A_{k l α β}` (`hypsym` H₁, `rank1cvx` H₂) and thermoelastic
  coupling tensor `M_{k α}` (`hypm` H₃);
- Plane-wave ansatz (`oscd`), reduction to the ODE system (`oded`), extraction of real-valued
  solutions via real and imaginary parts, positive-definiteness and spectral eigenbasis of the
  acoustic tensor `Q_{k l} = A_{k l α β} ν_α ν_β` (`eigenv`), automatic satisfaction of (H₃) when
  `rank M = d`, eigenpair reduction (`anform`, `ode3`), exact oscillating progressive waves
  (`oscsold`), and persistent oscillations of `(∇u, ∇v, Δθ)` (`behexa2`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_18457

open Asymptotics Complex Filter Matrix Set Topology
open scoped BigOperators

/-! ### 1. Spatial Partial Derivatives and Plane-Wave Calculus on `ℝ^d` -/

/-- Partial derivative `∂_{x_α} f(x)` along coordinate `α : Fin d` for `f : (Fin d → ℝ) → ℂ`. -/
noncomputable def partialDerivC {d : ℕ} (α : Fin d) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ f (Function.update x α s)) (x α)

/-- Definitional evaluation lemma for `partialDerivC`. -/
@[simp] theorem partialDerivC_apply {d : ℕ} (α : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    partialDerivC α f x = deriv (fun s : ℝ ↦ f (Function.update x α s)) (x α) := by rfl

/-- Spatial Laplacian `Δ f(x) = ∑_α ∂²_{x_α} f(x)` for `f : (Fin d → ℝ) → ℂ`. -/
noncomputable def laplacianC {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ α : Fin d, partialDerivC α (partialDerivC α f) x

/-- Definitional evaluation lemma for `laplacianC`. -/
@[simp] theorem laplacianC_apply {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    laplacianC f x = ∑ α : Fin d, partialDerivC α (partialDerivC α f) x := by rfl

/-- Spatial Jacobian `∇ u(x)` with `(k, α)`-entry `∂_{x_α} u_k(x)`. -/
noncomputable def gradVecC {d : ℕ} (u : (Fin d → ℝ) → Fin d → ℂ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k α ↦ partialDerivC α (fun y ↦ u y k) x

/-- Definitional evaluation lemma for `gradVecC`. -/
@[simp] theorem gradVecC_apply {d : ℕ} (u : (Fin d → ℝ) → Fin d → ℂ) (x : Fin d → ℝ)
    (k α : Fin d) :
    gradVecC u x k α = partialDerivC α (fun y ↦ u y k) x := by rfl

/-- Partial derivative `∂_{x_α} f(x)` along coordinate `α : Fin d` for `f : (Fin d → ℝ) → ℝ`. -/
noncomputable def partialDerivR {d : ℕ} (α : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (Function.update x α s)) (x α)

/-- Definitional evaluation lemma for `partialDerivR`. -/
@[simp] theorem partialDerivR_apply {d : ℕ} (α : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDerivR α f x = deriv (fun s : ℝ ↦ f (Function.update x α s)) (x α) := by rfl

/-- Spatial Laplacian `Δ f(x) = ∑_α ∂²_{x_α} f(x)` for `f : (Fin d → ℝ) → ℝ`. -/
noncomputable def laplacianR {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ α : Fin d, partialDerivR α (partialDerivR α f) x

/-- Definitional evaluation lemma for `laplacianR`. -/
@[simp] theorem laplacianR_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laplacianR f x = ∑ α : Fin d, partialDerivR α (partialDerivR α f) x := by rfl

/-- Plane-wave exponential factor `exp(i n (ν · x))`. -/
noncomputable def planeWave {d : ℕ} (n : ℕ) (ν x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ))

/-- Definitional evaluation lemma for `planeWave`. -/
@[simp] theorem planeWave_apply {d : ℕ} (n : ℕ) (ν x : Fin d → ℝ) :
    planeWave n ν x = Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ)) := by rfl

private lemma hasDerivAt_dotProduct_update {d : ℕ} (ν x : Fin d → ℝ) (α : Fin d) :
    HasDerivAt (fun s : ℝ ↦ dotProduct ν (Function.update x α s)) (ν α) (x α) := by
  have hfun : (fun s : ℝ ↦ dotProduct ν (Function.update x α s)) =
      fun s : ℝ ↦ ν α * s + ∑ β ∈ Finset.univ.erase α, ν β * x β := by
    ext s
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ α), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun β hβ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
  rw [hfun]
  simpa using ((hasDerivAt_id (x α)).const_mul (ν α)).add_const
    (∑ β ∈ Finset.univ.erase α, ν β * x β)

private lemma hasDerivAt_const_mul_planeWave {d : ℕ} (c : ℂ) (n : ℕ) (ν x : Fin d → ℝ)
    (α : Fin d) :
    HasDerivAt (fun s : ℝ ↦ c * planeWave n ν (Function.update x α s))
      (c * (Complex.I * (n : ℂ) * (ν α : ℂ)) * planeWave n ν x) (x α) := by
  have hd : HasDerivAt (fun s : ℝ ↦ ((dotProduct ν (Function.update x α s) : ℝ) : ℂ))
      (ν α : ℂ) (x α) := by
    have h0 := Complex.ofRealCLM.hasFDerivAt (x := dotProduct ν (Function.update x α (x α)))
    simpa [Function.comp_def] using h0.comp_hasDerivAt (x α) (hasDerivAt_dotProduct_update ν x α)
  have hmul : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (n : ℂ) * ((dotProduct ν (Function.update x α s) : ℝ) : ℂ))
      (Complex.I * (n : ℂ) * (ν α : ℂ)) (x α) := hd.const_mul (Complex.I * (n : ℂ))
  have hexp := (hmul.cexp).const_mul c
  convert hexp using 1
  · ext s; simp [planeWave_apply]
  · simp [planeWave_apply, Function.update_eq_self]; ring

/-- Spatial partial derivative of a constant multiple of the plane wave `e^{i n ν·x}`. -/
theorem partialDerivC_const_mul_planeWave {d : ℕ} (c : ℂ) (n : ℕ) (ν x : Fin d → ℝ)
    (α : Fin d) :
    partialDerivC α (fun y ↦ c * planeWave n ν y) x =
      c * (Complex.I * (n : ℂ) * (ν α : ℂ)) * planeWave n ν x :=
  (hasDerivAt_const_mul_planeWave c n ν x α).deriv

private lemma partialDerivC_partialDerivC_const_mul_planeWave {d : ℕ} (c : ℂ) (n : ℕ)
    (ν x : Fin d → ℝ) (α β : Fin d) :
    partialDerivC α (partialDerivC β (fun y ↦ c * planeWave n ν y)) x =
      -(((n : ℂ) ^ 2) * (ν α : ℂ) * (ν β : ℂ)) * c * planeWave n ν x := by
  have heq : partialDerivC β (fun y ↦ c * planeWave n ν y) =
      fun y ↦ (c * (Complex.I * (n : ℂ) * (ν β : ℂ))) * planeWave n ν y :=
    funext fun y ↦ partialDerivC_const_mul_planeWave c n ν y β
  rw [heq, partialDerivC_const_mul_planeWave]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (n : ℂ) ^ 2 * (ν α : ℂ) * (ν β : ℂ) * c * planeWave n ν x * hI

private lemma laplacianC_const_mul_planeWave {d : ℕ} (c : ℂ) (n : ℕ) (ν x : Fin d → ℝ) :
    laplacianC (fun y ↦ c * planeWave n ν y) x =
      -((n : ℂ) ^ 2) * ((dotProduct ν ν : ℝ) : ℂ) * c * planeWave n ν x := by
  simp only [laplacianC_apply, partialDerivC_partialDerivC_const_mul_planeWave, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma hasDerivAt_const_mul_cexp_md (c ρ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * Complex.exp (ρ * (τ : ℂ)))
      (c * ρ * Complex.exp (ρ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ρ * (τ : ℂ)) ρ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ρ
  convert h1.cexp.const_mul c using 1; ring

/-! ### 2. Multi-Dimensional Linear Thermoviscoelasticity (`lintved`, `oscd`, `oded`) -/

/-- Multi-dimensional linear thermoviscoelasticity system (`lintved`, Section 2.3):
`∂_t² u_k = ∑_α ∂_{x_α} (∑_{l, β} A_{k l α β} ∂_{x_β} u_l + M_{k α} θ) + μ Δ(∂_t u_k)` and
`∂_t θ = κ Δ θ + ∑_{k, α} M_{k α} ∂_{x_α} (∂_t u_k)`. -/
def IsLinearThermoViscoMDSol {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu kappa : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℂ) (theta : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ),
    (∀ k : Fin d,
      deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t =
        (∑ α : Fin d, partialDerivC α (fun y ↦
          (∑ l : Fin d, ∑ β : Fin d,
            (A k l α β : ℂ) * partialDerivC β (fun z ↦ u t z l) y) +
          (M k α : ℂ) * theta t y) x) +
        (mu : ℂ) * laplacianC (fun y ↦ deriv (fun τ ↦ u τ y k) t) x) ∧
    deriv (fun τ ↦ theta τ x) t =
      (kappa : ℂ) * laplacianC (theta t) x +
      ∑ k : Fin d, ∑ α : Fin d,
        (M k α : ℂ) * partialDerivC α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x

/-- Definitional unfolding lemma for `IsLinearThermoViscoMDSol`. -/
theorem isLinearThermoViscoMDSol_def {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu kappa : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℂ) (theta : ℝ → (Fin d → ℝ) → ℂ) :
    IsLinearThermoViscoMDSol A M mu kappa u theta ↔
      ∀ (t : ℝ) (x : Fin d → ℝ),
        (∀ k : Fin d,
          deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t =
            (∑ α : Fin d, partialDerivC α (fun y ↦
              (∑ l : Fin d, ∑ β : Fin d,
                (A k l α β : ℂ) * partialDerivC β (fun z ↦ u t z l) y) +
              (M k α : ℂ) * theta t y) x) +
            (mu : ℂ) * laplacianC (fun y ↦ deriv (fun τ ↦ u τ y k) t) x) ∧
        deriv (fun τ ↦ theta τ x) t =
          (kappa : ℂ) * laplacianC (theta t) x +
          ∑ k : Fin d, ∑ α : Fin d,
            (M k α : ℂ) * partialDerivC α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x := by rfl

/-- Real-valued solution of multi-dimensional linear thermoviscoelasticity (`lintved`). -/
def IsLinearThermoViscoMDSolReal {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu kappa : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℝ) (theta : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ),
    (∀ k : Fin d,
      deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t =
        (∑ α : Fin d, partialDerivR α (fun y ↦
          (∑ l : Fin d, ∑ β : Fin d,
            A k l α β * partialDerivR β (fun z ↦ u t z l) y) +
          M k α * theta t y) x) +
        mu * laplacianR (fun y ↦ deriv (fun τ ↦ u τ y k) t) x) ∧
    deriv (fun τ ↦ theta τ x) t =
      kappa * laplacianR (theta t) x +
      ∑ k : Fin d, ∑ α : Fin d,
        M k α * partialDerivR α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x

/-- Definitional unfolding lemma for `IsLinearThermoViscoMDSolReal`. -/
theorem isLinearThermoViscoMDSolReal_def {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu kappa : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℝ) (theta : ℝ → (Fin d → ℝ) → ℝ) :
    IsLinearThermoViscoMDSolReal A M mu kappa u theta ↔
      ∀ (t : ℝ) (x : Fin d → ℝ),
        (∀ k : Fin d,
          deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t =
            (∑ α : Fin d, partialDerivR α (fun y ↦
              (∑ l : Fin d, ∑ β : Fin d,
                A k l α β * partialDerivR β (fun z ↦ u t z l) y) +
              M k α * theta t y) x) +
            mu * laplacianR (fun y ↦ deriv (fun τ ↦ u τ y k) t) x) ∧
        deriv (fun τ ↦ theta τ x) t =
          kappa * laplacianR (theta t) x +
          ∑ k : Fin d, ∑ α : Fin d,
            M k α * partialDerivR α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x := by rfl

/-- Multi-dimensional plane-wave displacement ansatz `u_k(t, x) = (1/n) a_k(t) e^{i n ν · x}`
(`oscd`). -/
noncomputable def ansatzMD_U {d : ℕ} (n : ℕ) (ν : Fin d → ℝ) (a : ℝ → Fin d → ℂ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) : ℂ :=
  ((n : ℂ)⁻¹ * a t k) * planeWave n ν x

/-- Definitional evaluation lemma for `ansatzMD_U`. -/
@[simp] theorem ansatzMD_U_apply {d : ℕ} (n : ℕ) (ν : Fin d → ℝ) (a : ℝ → Fin d → ℂ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    ansatzMD_U n ν a t x k = ((n : ℂ)⁻¹ * a t k) * planeWave n ν x := by rfl

/-- Multi-dimensional plane-wave temperature ansatz `θ(t, x) = -i b(t) e^{i n ν · x}` (`oscd`). -/
noncomputable def ansatzMD_Theta {d : ℕ} (n : ℕ) (ν : Fin d → ℝ) (b : ℝ → ℂ)
    (t : ℝ) (x : Fin d → ℝ) : ℂ :=
  (-Complex.I * b t) * planeWave n ν x

/-- Definitional evaluation lemma for `ansatzMD_Theta`. -/
@[simp] theorem ansatzMD_Theta_apply {d : ℕ} (n : ℕ) (ν : Fin d → ℝ) (b : ℝ → ℂ)
    (t : ℝ) (x : Fin d → ℝ) :
    ansatzMD_Theta n ν b t x = (-Complex.I * b t) * planeWave n ν x := by rfl

/-- Acoustic tensor `Q_{k l}(ν) = ∑_{α, β} A_{k l α β} ν_α ν_β` (`main.tex:694`). -/
def acousticTensor {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) (ν : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l ↦ ∑ α : Fin d, ∑ β : Fin d, A k l α β * ν α * ν β

/-- Entrywise evaluation lemma for `acousticTensor`. -/
@[simp] theorem acousticTensor_apply {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (ν : Fin d → ℝ) (k l : Fin d) :
    acousticTensor A ν k l = ∑ α : Fin d, ∑ β : Fin d, A k l α β * ν α * ν β := by rfl

/-- Multi-dimensional amplitude ODE system (`oded`, `main.tex:673-678`):
`ä_k = -n² ∑_l Q_{k l}(ν) a_l + n² (M ν)_k b - μ n² ȧ_k`,
`ḃ = -n² κ b - ∑_k (M ν)_k ȧ_k`. -/
def IsODEMDSol {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu kappa : ℝ) (n : ℕ) (ν : Fin d → ℝ) (a : ℝ → Fin d → ℂ) (b : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    (∀ k : Fin d,
      deriv (fun s ↦ deriv (fun τ ↦ a τ k) s) t =
        -((n : ℂ) ^ 2) * (∑ l : Fin d, (acousticTensor A ν k l : ℂ) * a t l) +
        (n : ℂ) ^ 2 * ((M.mulVec ν k : ℝ) : ℂ) * b t -
        (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ a τ k) t) ∧
    deriv b t =
      -((n : ℂ) ^ 2) * (kappa : ℂ) * b t -
      ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * deriv (fun τ ↦ a τ k) t

/-- Definitional unfolding lemma for `IsODEMDSol`. -/
theorem isODEMDSol_def {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (mu kappa : ℝ) (n : ℕ) (ν : Fin d → ℝ)
    (a : ℝ → Fin d → ℂ) (b : ℝ → ℂ) :
    IsODEMDSol A M mu kappa n ν a b ↔
      ∀ t : ℝ,
        (∀ k : Fin d,
          deriv (fun s ↦ deriv (fun τ ↦ a τ k) s) t =
            -((n : ℂ) ^ 2) * (∑ l : Fin d, (acousticTensor A ν k l : ℂ) * a t l) +
            (n : ℂ) ^ 2 * ((M.mulVec ν k : ℝ) : ℂ) * b t -
            (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ a τ k) t) ∧
        deriv b t =
          -((n : ℂ) ^ 2) * (kappa : ℂ) * b t -
          ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * deriv (fun τ ↦ a τ k) t := by rfl

/-- Reduction theorem (`oscd` → `oded`): for `n ≠ 0` and unit propagation direction `ν`
(`ν · ν = 1`), the plane-wave ansatz `(ansatzMD_U n ν a, ansatzMD_Theta n ν b)` solves
(`lintved`) if and only if `(a, b)` solves the ODE system (`oded`). -/
theorem ansatzMD_solves_lintved_iff_oded {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {mu kappa : ℝ} {n : ℕ} {ν : Fin d → ℝ} {a : ℝ → Fin d → ℂ} {b : ℝ → ℂ}
    (hn : n ≠ 0) (hν : dotProduct ν ν = 1)
    (ha1 : ∀ t k, DifferentiableAt ℝ (fun τ ↦ a τ k) t)
    (ha2 : ∀ t k, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ a τ k) s) t)
    (hb1 : ∀ t, DifferentiableAt ℝ b t) :
    IsLinearThermoViscoMDSol A M mu kappa (ansatzMD_U n ν a) (ansatzMD_Theta n ν b) ↔
      IsODEMDSol A M mu kappa n ν a b := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hu_t : ∀ t x k, deriv (fun τ ↦ ansatzMD_U n ν a τ x k) t =
      ((n : ℂ)⁻¹ * deriv (fun τ ↦ a τ k) t) * planeWave n ν x := fun t x k ↦ by
    have h1 := ((ha1 t k).hasDerivAt.const_mul ((n : ℂ)⁻¹)).mul_const (planeWave n ν x)
    exact h1.deriv
  have hu_tt : ∀ t x k, deriv (fun s ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ x k) s) t =
      ((n : ℂ)⁻¹ * deriv (fun s ↦ deriv (fun τ ↦ a τ k) s) t) * planeWave n ν x := fun t x k ↦ by
    have hfun : (fun s ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ x k) s) =
        fun s ↦ ((n : ℂ)⁻¹ * deriv (fun τ ↦ a τ k) s) * planeWave n ν x := funext fun s ↦ hu_t s x k
    rw [hfun]
    exact (((ha2 t k).hasDerivAt.const_mul ((n : ℂ)⁻¹)).mul_const (planeWave n ν x)).deriv
  have hθ_t : ∀ t x, deriv (fun τ ↦ ansatzMD_Theta n ν b τ x) t =
      (-Complex.I * deriv b t) * planeWave n ν x := fun t x ↦ by
    exact (((hb1 t).hasDerivAt.const_mul (-Complex.I)).mul_const (planeWave n ν x)).deriv
  have hflux : ∀ t x k α,
      partialDerivC α (fun y ↦
        (∑ l : Fin d, ∑ β : Fin d,
          (A k l α β : ℂ) * partialDerivC β (fun z ↦ ansatzMD_U n ν a t z l) y) +
        (M k α : ℂ) * ansatzMD_Theta n ν b t y) x =
      (-((n : ℂ) * (∑ l : Fin d, ∑ β : Fin d,
          (A k l α β : ℂ) * (ν α : ℂ) * (ν β : ℂ) * a t l)) +
        (n : ℂ) * (M k α : ℂ) * (ν α : ℂ) * b t) * planeWave n ν x := fun t x k α ↦ by
    have hinner : (fun y ↦
        (∑ l : Fin d, ∑ β : Fin d,
          (A k l α β : ℂ) * partialDerivC β (fun z ↦ ansatzMD_U n ν a t z l) y) +
        (M k α : ℂ) * ansatzMD_Theta n ν b t y) =
        fun y ↦ (((∑ l : Fin d, ∑ β : Fin d,
          (A k l α β : ℂ) * (a t l * (Complex.I * (ν β : ℂ)))) +
          (M k α : ℂ) * (-Complex.I * b t)) * planeWave n ν y) := by
      ext y
      simp only [ansatzMD_U_apply, ansatzMD_Theta_apply, partialDerivC_const_mul_planeWave]
      rw [add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        field_simp [hnC]
      · ring
    rw [hinner, partialDerivC_const_mul_planeWave]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [add_mul, Finset.sum_mul]
    have hsum1 : ∑ l : Fin d, (∑ β : Fin d, (A k l α β : ℂ) * (a t l * (Complex.I * (ν β : ℂ)))) *
        (Complex.I * (n : ℂ) * (ν α : ℂ)) =
        -((n : ℂ) * ∑ l : Fin d, ∑ β : Fin d,
          (A k l α β : ℂ) * (ν α : ℂ) * (ν β : ℂ) * a t l) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      linear_combination (A k l α β : ℂ) * a t l * (n : ℂ) * (ν α : ℂ) * (ν β : ℂ) * hI
    have hterm2 : (M k α : ℂ) * (-Complex.I * b t) * (Complex.I * (n : ℂ) * (ν α : ℂ)) =
        (n : ℂ) * (M k α : ℂ) * (ν α : ℂ) * b t := by
      linear_combination -(M k α : ℂ) * b t * (n : ℂ) * (ν α : ℂ) * hI
    rw [hsum1, hterm2]
  have hlap_ut : ∀ t x k, laplacianC (fun y ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ y k) t) x =
      (-((n : ℂ) * deriv (fun τ ↦ a τ k) t)) * planeWave n ν x := fun t x k ↦ by
    have hfun : (fun y ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ y k) t) =
        fun y ↦ ((n : ℂ)⁻¹ * deriv (fun τ ↦ a τ k) t) * planeWave n ν y :=
      funext fun y ↦ hu_t t y k
    rw [hfun, laplacianC_const_mul_planeWave, hν, Complex.ofReal_one, mul_one]
    field_simp [hnC]
  have hlap_θ : ∀ t x, laplacianC (ansatzMD_Theta n ν b t) x =
      (Complex.I * (n : ℂ) ^ 2 * b t) * planeWave n ν x := fun t x ↦ by
    rw [show ansatzMD_Theta n ν b t = fun y ↦ (-Complex.I * b t) * planeWave n ν y from rfl,
      laplacianC_const_mul_planeWave, hν, Complex.ofReal_one, mul_one]
    ring
  have hdx_ut : ∀ t x k α,
      partialDerivC α (fun y ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ y k) t) x =
      (Complex.I * (ν α : ℂ) * deriv (fun τ ↦ a τ k) t) * planeWave n ν x := fun t x k α ↦ by
    have hfun : (fun y ↦ deriv (fun τ ↦ ansatzMD_U n ν a τ y k) t) =
        fun y ↦ ((n : ℂ)⁻¹ * deriv (fun τ ↦ a τ k) t) * planeWave n ν y :=
      funext fun y ↦ hu_t t y k
    rw [hfun, partialDerivC_const_mul_planeWave]
    field_simp [hnC]
  have hQ_sum : ∀ t k,
      ∑ α : Fin d, ∑ l : Fin d, ∑ β : Fin d, (A k l α β : ℂ) * (ν α : ℂ) * (ν β : ℂ) * a t l =
      ∑ l : Fin d, (acousticTensor A ν k l : ℂ) * a t l := fun t k ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [acousticTensor_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have hM_sum : ∀ k, ∑ α : Fin d, (M k α : ℂ) * (ν α : ℂ) = ((M.mulVec ν k : ℝ) : ℂ) := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  constructor
  · intro h t
    have h0 := h t 0
    have hpw : planeWave n ν 0 = 1 := by simp [planeWave_apply]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := h0.1 k
      rw [hu_tt, hlap_ut] at hk
      simp_rw [hflux] at hk
      simp only [hpw, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, hQ_sum] at hk
      have hM_term : ∑ α : Fin d, (n : ℂ) * (M k α : ℂ) * (ν α : ℂ) * b t =
          (n : ℂ) * ((M.mulVec ν k : ℝ) : ℂ) * b t := by
        rw [← hM_sum k, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hM_term] at hk
      have := congr_arg ((n : ℂ) * ·) hk
      field_simp [hnC] at this
      linear_combination this
    · have ht := h0.2
      rw [hθ_t, hlap_θ] at ht
      simp_rw [hdx_ut] at ht
      simp only [hpw, mul_one] at ht
      have hcoup : ∑ k : Fin d, ∑ α : Fin d,
          (M k α : ℂ) * (Complex.I * (ν α : ℂ) * deriv (fun τ ↦ a τ k) t) =
          Complex.I * ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * deriv (fun τ ↦ a τ k) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hM_sum k, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hcoup] at ht
      have := congr_arg (Complex.I * ·) ht
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination this + (deriv b t + (kappa : ℂ) * (n : ℂ) ^ 2 * b t +
        ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * deriv (fun τ ↦ a τ k) t) * hI
  · intro h t x
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hu_tt, hlap_ut]
      simp_rw [hflux]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, hQ_sum]
      have hM_term : ∑ α : Fin d, (n : ℂ) * (M k α : ℂ) * (ν α : ℂ) * b t =
          (n : ℂ) * ((M.mulVec ν k : ℝ) : ℂ) * b t := by
        rw [← hM_sum k, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hM_term, (h t).1 k]
      field_simp [hnC]; ring
    · rw [hθ_t, hlap_θ]
      simp_rw [hdx_ut]
      have hcoup : ∑ k : Fin d, ∑ α : Fin d,
          (M k α : ℂ) * ((Complex.I * (ν α : ℂ) * deriv (fun τ ↦ a τ k) t) * planeWave n ν x) =
          (Complex.I * ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * deriv (fun τ ↦ a τ k) t) *
            planeWave n ν x := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hM_sum k, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hcoup, (h t).2]; ring

/-- Taking real and imaginary parts of a smooth complex solution of (`lintved`) produces
real-valued solutions of (`lintved`) (`main.tex:680-681`). -/
theorem isLinearThermoViscoMDSol_re_im {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {mu kappa : ℝ} {u : ℝ → (Fin d → ℝ) → Fin d → ℂ} {theta : ℝ → (Fin d → ℝ) → ℂ}
    (hsol : IsLinearThermoViscoMDSol A M mu kappa u theta)
    (hu_t : ∀ t x k, DifferentiableAt ℝ (fun τ ↦ u τ x k) t)
    (hu_tt : ∀ t x k, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ u τ x k) s) t)
    (hu_x : ∀ t x k β, DifferentiableAt ℝ (fun s ↦ u t (Function.update x β s) k) (x β))
    (hu_xx : ∀ t x k α β, DifferentiableAt ℝ
      (fun s ↦ partialDerivC β (fun z ↦ u t z k) (Function.update x α s)) (x α))
    (hu_tx : ∀ t x k α, DifferentiableAt ℝ
      (fun s ↦ deriv (fun τ ↦ u τ (Function.update x α s) k) t) (x α))
    (hu_txx : ∀ t x k α, DifferentiableAt ℝ
      (fun s ↦ partialDerivC α (fun y ↦ deriv (fun τ ↦ u τ y k) t) (Function.update x α s))
      (x α))
    (hθ_t : ∀ t x, DifferentiableAt ℝ (fun τ ↦ theta τ x) t)
    (hθ_x : ∀ t x α, DifferentiableAt ℝ (fun s ↦ theta t (Function.update x α s)) (x α))
    (hθ_xx : ∀ t x α, DifferentiableAt ℝ
      (fun s ↦ partialDerivC α (theta t) (Function.update x α s)) (x α)) :
    IsLinearThermoViscoMDSolReal A M mu kappa
        (fun t x k ↦ (u t x k).re) (fun t x ↦ (theta t x).re) ∧
      IsLinearThermoViscoMDSolReal A M mu kappa
        (fun t x k ↦ (u t x k).im) (fun t x ↦ (theta t x).im) := by
  have hre : ∀ {f : ℝ → ℂ} {s : ℝ}, DifferentiableAt ℝ f s →
      deriv (fun τ ↦ (f τ).re) s = (deriv f s).re := fun hf ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv
  have him : ∀ {f : ℝ → ℂ} {s : ℝ}, DifferentiableAt ℝ f s →
      deriv (fun τ ↦ (f τ).im) s = (deriv f s).im := fun hf ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv
  have hflux_diff : ∀ t x k α, DifferentiableAt ℝ (fun s ↦
      (∑ l : Fin d, ∑ β : Fin d,
        (A k l α β : ℂ) * partialDerivC β (fun z ↦ u t z l) (Function.update x α s)) +
      (M k α : ℂ) * theta t (Function.update x α s)) (x α) := fun t x k α ↦
    (DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun β _ ↦
      (hu_xx t x l α β).const_mul _).add ((hθ_x t x α).const_mul _)
  have hre_ut : ∀ t k, (fun y ↦ deriv (fun τ ↦ (u τ y k).re) t) =
      fun y ↦ (deriv (fun τ ↦ u τ y k) t).re := fun t k ↦ funext fun y ↦ hre (hu_t t y k)
  have him_ut : ∀ t k, (fun y ↦ deriv (fun τ ↦ (u τ y k).im) t) =
      fun y ↦ (deriv (fun τ ↦ u τ y k) t).im := fun t k ↦ funext fun y ↦ him (hu_t t y k)
  have hre_ux : ∀ t l β, (fun y ↦ partialDerivR β (fun z ↦ (u t z l).re) y) =
      fun y ↦ (partialDerivC β (fun z ↦ u t z l) y).re := fun t l β ↦
    funext fun y ↦ hre (hu_x t y l β)
  have him_ux : ∀ t l β, (fun y ↦ partialDerivR β (fun z ↦ (u t z l).im) y) =
      fun y ↦ (partialDerivC β (fun z ↦ u t z l) y).im := fun t l β ↦
    funext fun y ↦ him (hu_x t y l β)
  constructor
  · intro t x
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h1 := congr_arg Complex.re ((hsol t x).1 k)
      have hlhs : deriv (fun s ↦ deriv (fun τ ↦ (u τ x k).re) s) t =
          (deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t).re := by
        rw [show (fun s ↦ deriv (fun τ ↦ (u τ x k).re) s) =
          fun s ↦ (deriv (fun τ ↦ u τ x k) s).re from funext fun s ↦ hre (hu_t s x k)]
        exact hre (hu_tt t x k)
      have hsum_re : ∀ α, partialDerivR α (fun y ↦
          (∑ l : Fin d, ∑ β : Fin d, A k l α β * partialDerivR β (fun z ↦ (u t z l).re) y) +
          M k α * (theta t y).re) x =
          (partialDerivC α (fun y ↦
            (∑ l : Fin d, ∑ β : Fin d,
              (A k l α β : ℂ) * partialDerivC β (fun z ↦ u t z l) y) +
            (M k α : ℂ) * theta t y) x).re := fun α ↦ by
        rw [partialDerivR_apply, partialDerivC_apply, ← hre (hflux_diff t x k α)]
        congr 1; ext s
        simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre_ux]
      have hlap_re : laplacianR (fun y ↦ deriv (fun τ ↦ (u τ y k).re) t) x =
          (laplacianC (fun y ↦ deriv (fun τ ↦ u τ y k) t) x).re := by
        simp only [laplacianR_apply, laplacianC_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hre_ut]
        have hstep : partialDerivR α (fun y ↦ (deriv (fun τ ↦ u τ y k) t).re) =
            fun y ↦ (partialDerivC α (fun z ↦ deriv (fun τ ↦ u τ z k) t) y).re :=
          funext fun y ↦ hre (hu_tx t y k α)
        rw [hstep]; exact hre (hu_txx t x k α)
      rw [hlhs, h1]
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hsum_re, hlap_re]
    · have h2 := congr_arg Complex.re (hsol t x).2
      rw [hre (hθ_t t x), h2]
      have hlap_re : laplacianR (fun y ↦ (theta t y).re) x = (laplacianC (theta t) x).re := by
        simp only [laplacianR_apply, laplacianC_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hstep : partialDerivR α (fun y ↦ (theta t y).re) =
            fun y ↦ (partialDerivC α (theta t) y).re := funext fun y ↦ hre (hθ_x t y α)
        rw [hstep]; exact hre (hθ_xx t x α)
      have hc_re : ∀ k α, partialDerivR α (fun y ↦ deriv (fun τ ↦ (u τ y k).re) t) x =
          (partialDerivC α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x).re := fun k α ↦ by
        rw [hre_ut]; exact hre (hu_tx t x k α)
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hlap_re, hc_re]
  · intro t x
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h1 := congr_arg Complex.im ((hsol t x).1 k)
      have hlhs : deriv (fun s ↦ deriv (fun τ ↦ (u τ x k).im) s) t =
          (deriv (fun s ↦ deriv (fun τ ↦ u τ x k) s) t).im := by
        rw [show (fun s ↦ deriv (fun τ ↦ (u τ x k).im) s) =
          fun s ↦ (deriv (fun τ ↦ u τ x k) s).im from funext fun s ↦ him (hu_t s x k)]
        exact him (hu_tt t x k)
      have hsum_im : ∀ α, partialDerivR α (fun y ↦
          (∑ l : Fin d, ∑ β : Fin d, A k l α β * partialDerivR β (fun z ↦ (u t z l).im) y) +
          M k α * (theta t y).im) x =
          (partialDerivC α (fun y ↦
            (∑ l : Fin d, ∑ β : Fin d,
              (A k l α β : ℂ) * partialDerivC β (fun z ↦ u t z l) y) +
            (M k α : ℂ) * theta t y) x).im := fun α ↦ by
        rw [partialDerivR_apply, partialDerivC_apply, ← him (hflux_diff t x k α)]
        congr 1; ext s
        simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, him_ux]
      have hlap_im : laplacianR (fun y ↦ deriv (fun τ ↦ (u τ y k).im) t) x =
          (laplacianC (fun y ↦ deriv (fun τ ↦ u τ y k) t) x).im := by
        simp only [laplacianR_apply, laplacianC_apply, Complex.im_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [him_ut]
        have hstep : partialDerivR α (fun y ↦ (deriv (fun τ ↦ u τ y k) t).im) =
            fun y ↦ (partialDerivC α (fun z ↦ deriv (fun τ ↦ u τ z k) t) y).im :=
          funext fun y ↦ him (hu_tx t y k α)
        rw [hstep]; exact him (hu_txx t x k α)
      rw [hlhs, h1]
      simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hsum_im, hlap_im]
    · have h2 := congr_arg Complex.im (hsol t x).2
      rw [him (hθ_t t x), h2]
      have hlap_im : laplacianR (fun y ↦ (theta t y).im) x = (laplacianC (theta t) x).im := by
        simp only [laplacianR_apply, laplacianC_apply, Complex.im_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hstep : partialDerivR α (fun y ↦ (theta t y).im) =
            fun y ↦ (partialDerivC α (theta t) y).im := funext fun y ↦ him (hθ_x t y α)
        rw [hstep]; exact him (hθ_xx t x α)
      have hc_im : ∀ k α, partialDerivR α (fun y ↦ deriv (fun τ ↦ (u τ y k).im) t) x =
          (partialDerivC α (fun y ↦ deriv (fun τ ↦ u τ y k) t) x).im := fun k α ↦ by
        rw [him_ut]; exact him (hu_tx t x k α)
      simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hlap_im, hc_im]

/-! ### 3. Hypotheses `(H₁)`, `(H₂)`, `(H₃)`, Acoustic Tensor & Eigenpair Reduction -/

/-- Symmetry hypothesis `(H₁)` (`hypsym`): `A_{k l α β} = A_{l k α β}` and
`A_{k l α β} = A_{k l β α}`. -/
def IsSymmetricElasticTensor {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  (∀ k l α β, A k l α β = A l k α β) ∧ (∀ k l α β, A k l α β = A k l β α)

/-- Definitional unfolding lemma for `IsSymmetricElasticTensor`. -/
theorem isSymmetricElasticTensor_def {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) :
    IsSymmetricElasticTensor A ↔
      (∀ k l α β, A k l α β = A l k α β) ∧ (∀ k l α β, A k l α β = A k l β α) := by rfl

/-- Strict rank-1 convexity hypothesis `(H₂)` (`rank1cvx`):
`∑_{k, l, α, β} A_{k l α β} ν_α ν_β ξ_k ξ_l > 0` for all `ξ ≠ 0` and unit `ν` (`ν · ν = 1`). -/
def IsRankOneConvexTensor {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ (ξ ν : Fin d → ℝ), ξ ≠ 0 → dotProduct ν ν = 1 →
    0 < ∑ k : Fin d, ∑ l : Fin d, ∑ α : Fin d, ∑ β : Fin d,
      A k l α β * ν α * ν β * ξ k * ξ l

/-- Definitional unfolding lemma for `IsRankOneConvexTensor`. -/
theorem isRankOneConvexTensor_def {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ) :
    IsRankOneConvexTensor A ↔
      ∀ (ξ ν : Fin d → ℝ), ξ ≠ 0 → dotProduct ν ν = 1 →
        0 < ∑ k : Fin d, ∑ l : Fin d, ∑ α : Fin d, ∑ β : Fin d,
          A k l α β * ν α * ν β * ξ k * ξ l := by rfl

/-- Thermoelastic coupling hypothesis `(H₃)` (`hypm`): `M *ᵥ ν = m • ξ`. -/
def ThermoelasticCouplingHyp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ ν : Fin d → ℝ) (m : ℝ) : Prop :=
  M.mulVec ν = m • ξ

/-- Definitional unfolding lemma for `ThermoelasticCouplingHyp`. -/
theorem thermoelasticCouplingHyp_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ ν : Fin d → ℝ) (m : ℝ) :
    ThermoelasticCouplingHyp M ξ ν m ↔ M.mulVec ν = m • ξ := by rfl

/-- Under `(H₁)`, the acoustic tensor `Q(ν)` is symmetric (`IsHermitian`). -/
theorem acousticTensor_isHermitian {d : ℕ} {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA : IsSymmetricElasticTensor A) (ν : Fin d → ℝ) :
    (acousticTensor A ν).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, acousticTensor_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hA.1 l k α β]

/-- Under `(H₁)` and `(H₂)`, the acoustic tensor `Q(ν)` is symmetric positive definite
(`Matrix.PosDef`) for every unit vector `ν` (`main.tex:694-695`). -/
theorem acousticTensor_posDef {d : ℕ} {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA1 : IsSymmetricElasticTensor A) (hA2 : IsRankOneConvexTensor A)
    {ν : Fin d → ℝ} (hν : dotProduct ν ν = 1) :
    (acousticTensor A ν).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨acousticTensor_isHermitian hA1 ν, fun ξ hξ ↦ ?_⟩
  have hpos := hA2 ξ ν hξ hν
  convert hpos using 1
  simp only [dotProduct, star_trivial, Matrix.mulVec, acousticTensor_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Spectral decomposition (`eigenv`, `main.tex:695-700`): under `(H₁)` and `(H₂)`, for every
unit `ν`, the acoustic tensor `Q(ν)` admits an orthonormal basis of unit eigenvectors `ξ^r` with
strictly positive eigenvalues `λ^r > 0`. -/
theorem exists_acousticTensor_eigenbasis {d : ℕ} {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA1 : IsSymmetricElasticTensor A) (hA2 : IsRankOneConvexTensor A)
    {ν : Fin d → ℝ} (hν : dotProduct ν ν = 1) :
    ∃ (lam : Fin d → ℝ) (ξ : Fin d → Fin d → ℝ),
      (∀ r, 0 < lam r) ∧
      (∀ r, dotProduct (ξ r) (ξ r) = 1) ∧
      (∀ r s, r ≠ s → dotProduct (ξ r) (ξ s) = 0) ∧
      (∀ r, (acousticTensor A ν).mulVec (ξ r) = lam r • ξ r) := by
  have hPD := acousticTensor_posDef hA1 hA2 hν
  have hH := hPD.isHermitian
  refine ⟨hH.eigenvalues, fun r ↦ ⇑(hH.eigenvectorBasis r), ?_, ?_, ?_, ?_⟩
  · intro r
    have hnorm : dotProduct (⇑(hH.eigenvectorBasis r)) (⇑(hH.eigenvectorBasis r)) = 1 := by
      have h := hH.eigenvectorBasis.orthonormal.1 r
      rw [EuclideanSpace.norm_eq] at h
      have hsq : ∑ i : Fin d, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 = 1 := by
        have := congr_arg (· ^ 2) h
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hne : (⇑(hH.eigenvectorBasis r) : Fin d → ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hne
    rw [hH.mulVec_eigenvectorBasis r, dotProduct_smul, smul_eq_mul, star_trivial,
      hnorm, mul_one] at hq
    exact hq
  · intro r
    have h := hH.eigenvectorBasis.orthonormal.1 r
    rw [EuclideanSpace.norm_eq] at h
    have hsq : ∑ i : Fin d, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 = 1 := by
      have := congr_arg (· ^ 2) h
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  · intro r s hrs
    have h : inner ℝ (hH.eigenvectorBasis r) (hH.eigenvectorBasis s) = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hrs
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, star_trivial, mul_comm] using h
  · intro r
    exact hH.mulVec_eigenvectorBasis r

/-- If `|ξ| = 1` and `M *ᵥ ν = m • ξ`, then `m = ξ · (M *ᵥ ν)` (`main.tex:708`). -/
theorem thermoelasticCoupling_m_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {ξ ν : Fin d → ℝ} {m : ℝ} (hξ : dotProduct ξ ξ = 1) (hM : ThermoelasticCouplingHyp M ξ ν m) :
    m = dotProduct ξ (M.mulVec ν) := by
  rw [hM, dotProduct_smul, smul_eq_mul, hξ, mul_one]

/-- Automatic satisfaction of `(H₃)` when `rank M = d` (`IsUnit M.det`, `main.tex:709`): for any
nonzero `ξ`, there exist a unit vector `ν` (`ν · ν = 1`) and `m > 0` with `M *ᵥ ν = m • ξ`. -/
theorem exists_thermoelasticCoupling_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    ∃ (ν : Fin d → ℝ) (m : ℝ), dotProduct ν ν = 1 ∧ 0 < m ∧ ThermoelasticCouplingHyp M ξ ν m := by
  let w : Fin d → ℝ := M⁻¹.mulVec ξ
  have hMw : M.mulVec w = ξ := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  have hw0 : w ≠ 0 := fun h0 ↦ hξ (by rw [← hMw, h0, Matrix.mulVec_zero])
  have hnorm_pos : 0 < dotProduct w w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    have hsq : 0 < w i * w i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le hsq (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j))
      (Finset.mem_univ i))
  let s : ℝ := Real.sqrt (dotProduct w w)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  refine ⟨s⁻¹ • w, s⁻¹, ?_, inv_pos.mpr hs_pos, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : s * s = dotProduct w w := Real.mul_self_sqrt (le_of_lt hnorm_pos)
    field_simp [hs_ne]; linarith
  · rw [thermoelasticCouplingHyp_def, Matrix.mulVec_smul, hMw]

/-- Eigenpair reduction (`anform` ↔ `ode3`, `main.tex:715-728`): for a unit eigenvector `ξ` of
`Q(ν)` with eigenvalue `λ` satisfying `(H₃)` (`M *ᵥ ν = m • ξ`), the rank-1 amplitude ansatz
`a_k(t) = α(t) ξ_k` solves (`oded`) if and only if `(α, b)` solves the 1-d ODE (`ode2`). -/
theorem anform_solves_oded_iff_ode1 {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {mu kappa lam m : ℝ} {n : ℕ} {ν ξ : Fin d → ℝ} {α b : ℝ → ℂ}
    (hξ : dotProduct ξ ξ = 1)
    (heig : (acousticTensor A ν).mulVec ξ = lam • ξ)
    (hM : ThermoelasticCouplingHyp M ξ ν m)
    (hα1 : ∀ t, DifferentiableAt ℝ α t)
    (hα2 : ∀ t, DifferentiableAt ℝ (deriv α) t) :
    IsODEMDSol A M mu kappa n ν (fun t k ↦ α t * (ξ k : ℂ)) b ↔
      IsODE1DSol lam m mu kappa n α b := by
  have hd1 : ∀ t k, deriv (fun τ ↦ α τ * (ξ k : ℂ)) t = deriv α t * (ξ k : ℂ) := fun t k ↦
    ((hα1 t).hasDerivAt.mul_const (ξ k : ℂ)).deriv
  have hd2 : ∀ t k, deriv (fun s ↦ deriv (fun τ ↦ α τ * (ξ k : ℂ)) s) t =
      deriv (deriv α) t * (ξ k : ℂ) := fun t k ↦ by
    rw [show (fun s ↦ deriv (fun τ ↦ α τ * (ξ k : ℂ)) s) = fun s ↦ deriv α s * (ξ k : ℂ) from
      funext fun s ↦ hd1 s k]
    exact ((hα2 t).hasDerivAt.mul_const (ξ k : ℂ)).deriv
  have hQξ : ∀ k, ∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (ξ l : ℂ) =
      (lam : ℂ) * (ξ k : ℂ) := fun k ↦ by
    have hk := congr_fun heig k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    exact_mod_cast hk
  have hMξ : ∀ k, ((M.mulVec ν k : ℝ) : ℂ) = (m : ℂ) * (ξ k : ℂ) := fun k ↦ by
    have hk := congr_fun hM k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact_mod_cast hk
  have hξ_sum : ∑ k : Fin d, (ξ k : ℂ) * (ξ k : ℂ) = 1 := by
    have : (∑ k : Fin d, ξ k * ξ k : ℝ) = 1 := hξ
    exact_mod_cast this
  have hM_dot : ∀ t, ∑ k : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * (deriv α t * (ξ k : ℂ)) =
      (m : ℂ) * deriv α t := fun t ↦ by
    simp_rw [hMξ]
    have : ∑ k : Fin d, (m : ℂ) * (ξ k : ℂ) * (deriv α t * (ξ k : ℂ)) =
        (m : ℂ) * deriv α t * ∑ k : Fin d, (ξ k : ℂ) * (ξ k : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this, hξ_sum, mul_one]
  rw [isODE1DSol_def]
  constructor
  · intro h t
    refine ⟨?_, ?_⟩
    · have hsum : ∑ k : Fin d, (ξ k : ℂ) *
          deriv (fun s ↦ deriv (fun τ ↦ α τ * (ξ k : ℂ)) s) t =
          ∑ k : Fin d, (ξ k : ℂ) *
            (-((n : ℂ) ^ 2) * (∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (α t * (ξ l : ℂ))) +
              (n : ℂ) ^ 2 * ((M.mulVec ν k : ℝ) : ℂ) * b t -
              (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ξ k : ℂ)) t) :=
        Finset.sum_congr rfl fun k _ ↦ congr_arg ((ξ k : ℂ) * ·) ((h t).1 k)
      have hlhs : ∑ k : Fin d, (ξ k : ℂ) *
          deriv (fun s ↦ deriv (fun τ ↦ α τ * (ξ k : ℂ)) s) t = deriv (deriv α) t := by
        simp_rw [hd2]
        have : ∑ k : Fin d, (ξ k : ℂ) * (deriv (deriv α) t * (ξ k : ℂ)) =
            deriv (deriv α) t * ∑ k : Fin d, (ξ k : ℂ) * (ξ k : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [this, hξ_sum, mul_one]
      have hrhs : ∑ k : Fin d, (ξ k : ℂ) *
          (-((n : ℂ) ^ 2) * (∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (α t * (ξ l : ℂ))) +
            (n : ℂ) ^ 2 * ((M.mulVec ν k : ℝ) : ℂ) * b t -
            (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ξ k : ℂ)) t) =
          -((n : ℂ) ^ 2) * (lam : ℂ) * α t + (n : ℂ) ^ 2 * (m : ℂ) * b t -
            (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t := by
        have hstep : ∀ k, (ξ k : ℂ) *
            (-((n : ℂ) ^ 2) * (∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (α t * (ξ l : ℂ))) +
              (n : ℂ) ^ 2 * ((M.mulVec ν k : ℝ) : ℂ) * b t -
              (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ξ k : ℂ)) t) =
            (-((n : ℂ) ^ 2) * (lam : ℂ) * α t + (n : ℂ) ^ 2 * (m : ℂ) * b t -
              (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t) * ((ξ k : ℂ) * (ξ k : ℂ)) := fun k ↦ by
          have hql : ∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (α t * (ξ l : ℂ)) =
              α t * ((lam : ℂ) * (ξ k : ℂ)) := by
            rw [← hQξ k, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hql, hMξ k, hd1]; ring
        simp_rw [hstep]; rw [← Finset.mul_sum, hξ_sum, mul_one]
      rw [hlhs, hrhs] at hsum; linear_combination hsum
    · have hb := (h t).2
      simp_rw [hd1] at hb
      rw [hM_dot t] at hb
      linear_combination hb
  · intro h t
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hd2, hd1, hMξ k]
      have hql : ∑ l : Fin d, (acousticTensor A ν k l : ℂ) * (α t * (ξ l : ℂ)) =
          α t * ((lam : ℂ) * (ξ k : ℂ)) := by
        rw [← hQξ k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hql, (h t).1]; ring
    · simp_rw [hd1]; rw [hM_dot t, (h t).2]; ring

/-! ### 4. Multi-Dimensional Oscillating Progressive Waves (`oscsold`, `behexa2`) -/

/-- Exact multi-dimensional oscillating displacement solution `u_n(t, x)` (`oscsold`). -/
noncomputable def oscSolMD_U {d : ℕ} (lam mu : ℝ) (n : ℕ) (ρ : ℝ) (ν ξ : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) : ℂ :=
  oscSol1DU lam mu n ρ t (dotProduct ν x) * (ξ k : ℂ)

/-- Definitional evaluation lemma for `oscSolMD_U`. -/
@[simp] theorem oscSolMD_U_apply {d : ℕ} (lam mu : ℝ) (n : ℕ) (ρ : ℝ) (ν ξ : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    oscSolMD_U lam mu n ρ ν ξ t x k = oscSol1DU lam mu n ρ t (dotProduct ν x) * (ξ k : ℂ) := by
  rfl

/-- Exact multi-dimensional oscillating temperature solution `θ_n(t, x)` (`oscsold`). -/
noncomputable def oscSolMD_Theta {d : ℕ} (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) (ν : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℂ :=
  oscSol1DTheta lam m mu kappa n ρ t (dotProduct ν x)

/-- Definitional evaluation lemma for `oscSolMD_Theta`. -/
@[simp] theorem oscSolMD_Theta_apply {d : ℕ} (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) (ν : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) :
    oscSolMD_Theta lam m mu kappa n ρ ν t x =
      oscSol1DTheta lam m mu kappa n ρ t (dotProduct ν x) := by rfl

/-- Exact multi-dimensional solution theorem (`oscsold`): for an eigenpair `(λ, ξ)` of `Q(ν)` with
`|ν| = |ξ| = 1` satisfying `(H₃)` (`M *ᵥ ν = m • ξ`), any root `ρ` of `charPoly1D λ m μ κ n` with
`ρ + κ n² ≠ 0` generates an exact solution `(oscSolMD_U, oscSolMD_Theta)` of (`lintved`). -/
theorem oscSolMD_solves {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {lam m mu kappa ρ : ℝ} {n : ℕ} {ν ξ : Fin d → ℝ}
    (hn : n ≠ 0) (hν : dotProduct ν ν = 1) (hξ : dotProduct ξ ξ = 1)
    (heig : (acousticTensor A ν).mulVec ξ = lam • ξ)
    (hM : ThermoelasticCouplingHyp M ξ ν m)
    (hroot : charPoly1D lam m mu kappa n ρ = 0) (hden : ρ + kappa * (n : ℝ) ^ 2 ≠ 0) :
    IsLinearThermoViscoMDSol A M mu kappa (oscSolMD_U lam mu n ρ ν ξ)
      (oscSolMD_Theta lam m mu kappa n ρ ν) := by
  let ca : ℝ := mu - lam / (mu * (n : ℝ) ^ 2)
  let cb : ℝ := -m * ρ * ca / (ρ + kappa * (n : ℝ) ^ 2)
  let α : ℝ → ℂ := fun τ : ℝ ↦ (ca : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ))
  let b : ℝ → ℂ := fun τ : ℝ ↦ (cb : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ))
  have hα_d := fun t : ℝ ↦ hasDerivAt_const_mul_cexp_md (ca : ℂ) (ρ : ℂ) t
  have hb_d := fun t : ℝ ↦ hasDerivAt_const_mul_cexp_md (cb : ℂ) (ρ : ℂ) t
  have hα' : deriv α = fun τ : ℝ ↦ ((ca : ℂ) * (ρ : ℂ)) * Complex.exp ((ρ : ℂ) * (τ : ℂ)) :=
    funext fun t ↦ (hα_d t).deriv
  have hα''_d : ∀ t : ℝ, HasDerivAt (deriv α)
      (((ca : ℂ) * (ρ : ℂ)) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := by
    rw [hα']; exact fun t ↦ hasDerivAt_const_mul_cexp_md _ _ t
  have h1D : IsODE1DSol lam m mu kappa n α b := by
    have hsol1 := oscSol1D_solves (lam := lam) (m := m) (mu := mu) (kappa := kappa)
      (ρ := ρ) hn hroot hden
    have h1 : oscSol1DU lam mu n ρ = ansatzU n α := funext fun t ↦ funext fun x ↦ by
      simp only [oscSol1DU_apply, α, ca]
    have h2 : oscSol1DTheta lam m mu kappa n ρ = ansatzTheta n b := funext fun t ↦ funext fun x ↦ by
      simp only [oscSol1DTheta_apply, b, cb, ca]
    rw [h1, h2] at hsol1
    exact (ansatz_solves_lintve1_iff_ode1 hn (fun t ↦ (hα_d t).differentiableAt)
      (fun t ↦ (hα''_d t).differentiableAt) (fun t ↦ (hb_d t).differentiableAt)).mp hsol1
  have hu_eq : oscSolMD_U lam mu n ρ ν ξ = ansatzMD_U n ν (fun t k ↦ α t * (ξ k : ℂ)) := by
    ext t x k; simp only [oscSolMD_U_apply, oscSol1DU_apply, ansatzU_apply, ansatzMD_U_apply,
      planeWave_apply, α, ca]; ring
  have hθ_eq : oscSolMD_Theta lam m mu kappa n ρ ν = ansatzMD_Theta n ν b := by
    ext t x; simp only [oscSolMD_Theta_apply, oscSol1DTheta_apply, ansatzTheta_apply,
      ansatzMD_Theta_apply, planeWave_apply, b, cb, ca]
  rw [hu_eq, hθ_eq]
  rw [ansatzMD_solves_lintved_iff_oded hn hν
    (fun t k ↦ (hα_d t).differentiableAt.mul_const (ξ k : ℂ))
    (fun t k ↦ by
      have : (fun s ↦ deriv (fun τ ↦ α τ * (ξ k : ℂ)) s) = fun s ↦ deriv α s * (ξ k : ℂ) :=
        funext fun s ↦ by rw [((hα_d s).mul_const (ξ k : ℂ)).deriv, (hα_d s).deriv]
      rw [this]; exact (hα''_d t).differentiableAt.mul_const (ξ k : ℂ))
    (fun t ↦ (hb_d t).differentiableAt)]
  exact (anform_solves_oded_iff_ode1 hξ heig hM (fun t ↦ (hα_d t).differentiableAt)
    (fun t ↦ (hα''_d t).differentiableAt)).mpr h1D

/-- Multi-dimensional asymptotics (`oscsold`, `behexa2`, `main.tex:734-762`): along the slow branch
`ρ₁(n)`, `(u_n, ∂_t u_n, θ_n)` converge to `0` while `(∇ u_n, ∇(∂_t u_n), Δ θ_n)` exhibit
persistent leading-order oscillations `i μ (ξ ⊗ ν) e^{i n ν·x - (λ/μ)t}`,
`-i λ (ξ ⊗ ν) e^{i n ν·x - (λ/μ)t}`, and `i (m λ / κ) e^{i n ν·x - (λ/μ)t}`. -/
theorem oscSolMD_asymptotics {d : ℕ} {lam m mu kappa : ℝ} (hmu : 0 < mu) (hkap : 0 < kappa)
    {ν ξ : Fin d → ℝ} (hν : dotProduct ν ν = 1) {ρ₁ : ℕ → ℝ}
    (hasymp : (fun n : ℕ ↦ ρ₁ n - (r1Coeff1 lam mu + r1Coeff2 lam m mu kappa / (n : ℝ) ^ 2))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4))
    (t : ℝ) (x : Fin d → ℝ) :
    ((∀ k : Fin d, Tendsto (fun n ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ t x k) atTop (𝓝 0)) ∧
     (∀ k : Fin d, Tendsto (fun n ↦ deriv (fun τ ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ τ x k) t)
       atTop (𝓝 0)) ∧
     Tendsto (fun n ↦ oscSolMD_Theta lam m mu kappa n (ρ₁ n) ν t x) atTop (𝓝 0)) ∧
    ((∀ k α : Fin d,
      (fun n ↦ gradVecC (oscSolMD_U lam mu n (ρ₁ n) ν ξ t) x k α -
          Complex.I * (mu : ℂ) * ((ξ k : ℂ) * (ν α : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
              ((lam / mu : ℝ) : ℂ) * t))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) ∧
     (∀ k α : Fin d,
      (fun n ↦ gradVecC (fun y j ↦ deriv (fun τ ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ τ y j) t) x k α -
          Complex.I * ((-lam : ℝ) : ℂ) * ((ξ k : ℂ) * (ν α : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
              ((lam / mu : ℝ) : ℂ) * t))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) ∧
     (fun n ↦ laplacianC (oscSolMD_Theta lam m mu kappa n (ρ₁ n) ν t) x -
          Complex.I * ((m * lam / kappa : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
              ((lam / mu : ℝ) : ℂ) * t))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) := by
  have h1D := oscSol1D_asymptotics hmu hkap hasymp t (dotProduct ν x)
  let cU : ℕ → ℂ := fun n ↦
    (n : ℂ)⁻¹ * (((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.exp ((ρ₁ n : ℂ) * (t : ℂ)))
  have hu1d_x : ∀ n : ℕ, deriv (oscSol1DU lam mu n (ρ₁ n) t) (dotProduct ν x) =
      cU n * (Complex.I * (n : ℂ)) * planeWave n ν x := fun n ↦ by
    have hfun : oscSol1DU lam mu n (ρ₁ n) t =
        fun s : ℝ ↦ cU n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
      ext s; simp only [oscSol1DU_apply, ansatzU_apply, cU]
    rw [hfun, (hasDerivAt_const_mul_cexp_md (cU n) (Complex.I * (n : ℂ)) (dotProduct ν x)).deriv,
      planeWave_apply]
  have hdiff_ut : ∀ (n : ℕ) (s : ℝ),
      DifferentiableAt ℝ (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ s) t := fun n s ↦ by
    have : (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ s) =
        fun τ : ℝ ↦ (((n : ℂ)⁻¹ * ((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) * Complex.exp ((ρ₁ n : ℂ) * (τ : ℂ)) := by
      ext τ; simp only [oscSol1DU_apply, ansatzU_apply]; ring
    rw [this]; exact (hasDerivAt_const_mul_cexp_md _ _ t).differentiableAt
  have hut_formula : ∀ (n : ℕ) (s : ℝ),
      deriv (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ s) t =
        (cU n * (ρ₁ n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := fun n s ↦ by
    have : (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ s) =
        fun τ : ℝ ↦ (((n : ℂ)⁻¹ * ((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) * Complex.exp ((ρ₁ n : ℂ) * (τ : ℂ)) := by
      ext τ; simp only [oscSol1DU_apply, ansatzU_apply]; ring
    rw [this, (hasDerivAt_const_mul_cexp_md _ _ t).deriv]; simp only [cU]; ring
  have hut1d_x : ∀ n : ℕ,
      deriv (fun y : ℝ ↦ deriv (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ y) t) (dotProduct ν x) =
      (cU n * (ρ₁ n : ℂ)) * (Complex.I * (n : ℂ)) * planeWave n ν x := fun n ↦ by
    simp_rw [hut_formula]
    rw [(hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) (dotProduct ν x)).deriv,
      planeWave_apply]
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, h1D.1.2.2.1⟩, ⟨fun k α ↦ ?_, fun k α ↦ ?_, ?_⟩⟩
  · simpa [oscSolMD_U_apply] using h1D.1.1.mul_const (ξ k : ℂ)
  · have hdt : ∀ n, deriv (fun τ : ℝ ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ τ x k) t =
        deriv (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ (dotProduct ν x)) t * (ξ k : ℂ) := fun n ↦
      ((hdiff_ut n (dotProduct ν x)).hasDerivAt.mul_const (ξ k : ℂ)).deriv
    simp_rw [hdt]; simpa using h1D.1.2.1.mul_const (ξ k : ℂ)
  · have hgrad : ∀ n, gradVecC (oscSolMD_U lam mu n (ρ₁ n) ν ξ t) x k α =
        deriv (oscSol1DU lam mu n (ρ₁ n) t) (dotProduct ν x) * ((ξ k : ℂ) * (ν α : ℂ)) := fun n ↦ by
      simp only [gradVecC_apply]
      have hfun : (fun y ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ t y k) =
          fun y ↦ (cU n * (ξ k : ℂ)) * planeWave n ν y := by
        ext y; simp only [oscSolMD_U_apply, oscSol1DU_apply, ansatzU_apply, planeWave_apply, cU]
        ring
      rw [hfun, partialDerivC_const_mul_planeWave, hu1d_x n]; ring
    refine (h1D.2.1.const_mul_left ((ξ k : ℂ) * (ν α : ℂ))).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hgrad n]; ring) EventuallyEq.rfl
  · have hgrad : ∀ n,
        gradVecC (fun y j ↦ deriv (fun τ : ℝ ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ τ y j) t) x k α =
        deriv (fun y : ℝ ↦ deriv (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ y) t) (dotProduct ν x) *
          ((ξ k : ℂ) * (ν α : ℂ)) := fun n ↦ by
      simp only [gradVecC_apply]
      have hfun : (fun y ↦ deriv (fun τ : ℝ ↦ oscSolMD_U lam mu n (ρ₁ n) ν ξ τ y k) t) =
          fun y ↦ (cU n * (ρ₁ n : ℂ) * (ξ k : ℂ)) * planeWave n ν y := by
        ext y
        have hdt := ((hdiff_ut n (dotProduct ν y)).hasDerivAt.mul_const (ξ k : ℂ)).deriv
        change deriv (fun τ : ℝ ↦ oscSol1DU lam mu n (ρ₁ n) τ (dotProduct ν y) * (ξ k : ℂ)) t = _
        rw [hdt, hut_formula, planeWave_apply]; ring
      rw [hfun, partialDerivC_const_mul_planeWave, hut1d_x n]; ring
    refine (h1D.2.2.1.const_mul_left ((ξ k : ℂ) * (ν α : ℂ))).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hgrad n]; ring) EventuallyEq.rfl
  · have hlap : ∀ n, laplacianC (oscSolMD_Theta lam m mu kappa n (ρ₁ n) ν t) x =
        deriv (fun y : ℝ ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) y)
          (dotProduct ν x) := by
      intro n
      let c : ℂ := -Complex.I * (((-m * ρ₁ n * (mu - lam / (mu * (n : ℝ) ^ 2)) /
        (ρ₁ n + kappa * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.exp ((ρ₁ n : ℂ) * (t : ℂ)))
      have hθ_md : oscSolMD_Theta lam m mu kappa n (ρ₁ n) ν t = fun y ↦ c * planeWave n ν y := by
        ext y; simp only [oscSolMD_Theta_apply, oscSol1DTheta_apply, ansatzTheta_apply,
          planeWave_apply, c]
      have hθ_1d : oscSol1DTheta lam m mu kappa n (ρ₁ n) t =
          fun s : ℝ ↦ c * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
        ext s; simp only [oscSol1DTheta_apply, ansatzTheta_apply, c]
      have hd1 : deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) =
          fun s : ℝ ↦ (c * (Complex.I * (n : ℂ))) *
            Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
        rw [hθ_1d]; ext s; exact (hasDerivAt_const_mul_cexp_md c (Complex.I * (n : ℂ)) s).deriv
      have hd2 : deriv (fun y : ℝ ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) y)
          (dotProduct ν x) = -((n : ℂ) ^ 2) * c * planeWave n ν x := by
        rw [hd1, (hasDerivAt_const_mul_cexp_md (c * (Complex.I * (n : ℂ))) (Complex.I * (n : ℂ))
          (dotProduct ν x)).deriv, planeWave_apply]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (n : ℂ) ^ 2 * c *
          Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ)) * hI
      rw [hθ_md, laplacianC_const_mul_planeWave, hν, Complex.ofReal_one, mul_one, hd2]
    exact h1D.2.2.2.congr' (Eventually.of_forall fun n ↦ by dsimp only; rw [hlap n])
      EventuallyEq.rfl


end Papers.arxiv_2404_18457

end
