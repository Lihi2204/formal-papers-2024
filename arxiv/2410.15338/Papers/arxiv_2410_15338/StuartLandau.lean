module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v1), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stuart–Landau Dirac Synchronization: Polar Linearization, Routh–Hurwitz, and Stability Regions

Formalizes Section 7.2, Appendix C, and the Figure 3 chessboard of *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v1`) in Lean with standard axioms:

1. **Limit cycle & coupled ODE**: `stuartLandauField`, `slLimitCycle`, `hasDerivAt_slLimitCycle`,
   `IsDiracSLSolution`, `isDiracSLSolution_limitCycle`.
2. **Polar linearization & projection**: `hasDerivAt_slPolarNode`, `hasDerivAt_slPolarEdge`,
   `hasFDerivAt_slPolarNodeResidual`, `hasFDerivAt_slPolarEdgeResidual`,
   `linearizedPolar_iff_fderiv_zero`, `hasDerivAt_slModeVec_of_linearizedPolar`.
3. **Mode Jacobian & Appendix C**: `slLocalJacobian`, `slCouplingBlock`, `slModeMatrix`,
   `charpoly_slModeMatrix` (repaired `a₄`), `slA1_mul_slA2_sub_slA3`, `slH3_eq_sq_poly`.
4. **Routh–Hurwitz, `b ^ 2`-interval, small-`b` & Figure 3**: `isHurwitzStable_slModeMatrix_iff`,
   `isHurwitzStable_slModeMatrix_iff_b2_interval`, `exists_isHurwitzStable_slModeMatrix_small_b`,
   `exists_exp_decay_slModeMatrix_small_b`, `exists_pos_real_eigenvalue_slModeMatrix_small_b`,
   `exists_re_pos_root_slModeMatrix_red_small_b`, chessboard topology, `fig3_chessboard_rectangles`.

## Source correspondence & errata

- `Global_Dirac_resubmission_final.tex` (`arXiv:2410.15338v1`):
  Sec. 7.2 and App. C.
- Erratum: Sec. 7.2 and App. D print the
  `b_α ^ 4` term of `a_4 = \det(J_α)` as `b_α ^ 4 |\mu^{(0)}_\Re| ^ 2 |\mu^{(1)}| ^ 2`; the exact
  determinant is `b_α ^ 4 |\mu^{(0)}| ^ 2 |\mu^{(1)}| ^ 2` (`det_slModeMatrix`).
-/

@[expose] public section

open Filter Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2410_15338

noncomputable section

/-! ### 1. Stuart–Landau Vector Field, Limit Cycle, and Coupled Complex ODE -/

section LimitCycle

/-- The complex Stuart–Landau vector field `σ * z - β * z * |z| ^ 2`. -/
def stuartLandauField (σ β z : ℂ) : ℂ := σ * z - β * z * ((Complex.normSq z : ℝ) : ℂ)
/-- Definitional unfolding of `stuartLandauField`. -/
@[simp, grind =] theorem stuartLandauField_def (σ β z : ℂ) :
    stuartLandauField σ β z = σ * z - β * z * ((Complex.normSq z : ℝ) : ℂ) := rfl

/-- The Stuart–Landau vector field is odd in the state variable `z`. -/
theorem stuartLandauField_neg (σ β z : ℂ) :
    stuartLandauField σ β (-z) = -stuartLandauField σ β z := by
  simp only [stuartLandauField, Complex.normSq_neg]; ring

/-- Angular frequency `ω = σ.im - β.im * σ.re / β.re` of the Stuart–Landau limit cycle. -/
def slFrequency (σ β : ℂ) : ℝ := σ.im - β.im * σ.re / β.re
/-- Definitional unfolding of `slFrequency`. -/
@[simp, grind =] theorem slFrequency_def (σ β : ℂ) :
    slFrequency σ β = σ.im - β.im * σ.re / β.re := rfl

/-- Amplitude `√(σ.re / β.re)` of the Stuart–Landau limit cycle. -/
def slAmplitude (σ β : ℂ) : ℝ := Real.sqrt (σ.re / β.re)
/-- Definitional unfolding of `slAmplitude`. -/
@[simp, grind =] theorem slAmplitude_def (σ β : ℂ) :
    slAmplitude σ β = Real.sqrt (σ.re / β.re) := rfl

/-- Positivity of `slAmplitude` when `0 < σ.re` and `0 < β.re`. -/
theorem slAmplitude_pos {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) : 0 < slAmplitude σ β :=
  Real.sqrt_pos.mpr (div_pos hσ hβ)

/-- Squared amplitude `slAmplitude σ β ^ 2 = σ.re / β.re`. -/
theorem slAmplitude_sq {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) :
    slAmplitude σ β ^ 2 = σ.re / β.re := Real.sq_sqrt (div_pos hσ hβ).le

/-- Exact limit cycle trajectory `t ↦ √(σ.re / β.re) * exp(i * ω * t)`. -/
def slLimitCycle (σ β : ℂ) (t : ℝ) : ℂ :=
  (slAmplitude σ β : ℂ) * Complex.exp (Complex.I * ((slFrequency σ β * t : ℝ) : ℂ))
/-- Definitional unfolding of `slLimitCycle`. -/
@[simp, grind =] theorem slLimitCycle_def (σ β : ℂ) (t : ℝ) : slLimitCycle σ β t =
    (slAmplitude σ β : ℂ) * Complex.exp (Complex.I * ((slFrequency σ β * t : ℝ) : ℂ)) := rfl

/-- Nonvanishing of `slLimitCycle` when `0 < σ.re` and `0 < β.re`. -/
theorem slLimitCycle_ne_zero {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) :
    slLimitCycle σ β t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (slAmplitude_pos hσ hβ).ne') (Complex.exp_ne_zero _)

private lemma normSq_exp_I_mul_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Squared modulus of `slLimitCycle` equals `σ.re / β.re` at all times. -/
@[grind =] theorem normSq_slLimitCycle {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) :
    Complex.normSq (slLimitCycle σ β t) = σ.re / β.re := by
  rw [slLimitCycle_def, Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_I_mul_ofReal,
    mul_one, ← sq, slAmplitude_sq hσ hβ]

private lemma hasDerivAt_const_mul_complex (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ c * f s) (c * f') t := by
  convert hf.const_mul c

private lemma hasDerivAt_mul_complex {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by convert hf.fun_mul hg

/-- **Limit cycle ODE theorem**: for `0 < σ.re` and `0 < β.re`, `slLimitCycle σ β` solves the
isolated Stuart–Landau ODE `z' = stuartLandauField σ β z` everywhere on `ℝ`. -/
theorem hasDerivAt_slLimitCycle {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) :
    HasDerivAt (slLimitCycle σ β) (stuartLandauField σ β (slLimitCycle σ β t)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ slFrequency σ β * s) (slFrequency σ β) t := by
    simpa using (hasDerivAt_id t).const_mul (slFrequency σ β)
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * ((slFrequency σ β * s : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((slFrequency σ β * t : ℝ) : ℂ)) *
        (Complex.I * (slFrequency σ β : ℂ))) t :=
    (Complex.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_complex Complex.I hmul.ofReal_comp)
  refine (hasDerivAt_const_mul_complex (slAmplitude σ β : ℂ) hexp).congr_deriv ?_
  rw [stuartLandauField_def, normSq_slLimitCycle hσ hβ t]
  have hcoeff : σ - β * ((σ.re / β.re : ℝ) : ℂ) = Complex.I * (slFrequency σ β : ℂ) := by
    apply Complex.ext <;> [simp [Complex.mul_re, mul_div_cancel₀ _ hβ.ne'];
      (simp [slFrequency, Complex.mul_im]; ring)]
  calc (slAmplitude σ β : ℂ) * (Complex.exp (Complex.I * ((slFrequency σ β * t : ℝ) : ℂ)) *
        (Complex.I * (slFrequency σ β : ℂ)))
      = (σ - β * ((σ.re / β.re : ℝ) : ℂ)) * slLimitCycle σ β t := by
          rw [hcoeff, slLimitCycle_def]; ring
    _ = σ * slLimitCycle σ β t - β * slLimitCycle σ β t * ((σ.re / β.re : ℝ) : ℂ) := by ring

end LimitCycle

section CoupledDiracODE

/-- Coupled complex Stuart–Landau node right-hand side on a `1`-complex. -/
def diracSLNodeRHS {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (u : V₀ → ℂ) (v : V₁ → ℂ) (j : V₀) : ℂ :=
  stuartLandauField σ β (u j) - μ₀ * ∑ q : V₁, (B₁ j q : ℂ) * v q
/-- Definitional unfolding of `diracSLNodeRHS`. -/
@[simp, grind =] theorem diracSLNodeRHS_def {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (u : V₀ → ℂ) (v : V₁ → ℂ) (j : V₀) : diracSLNodeRHS σ β μ₀ B₁ u v j =
      stuartLandauField σ β (u j) - μ₀ * ∑ q : V₁, (B₁ j q : ℂ) * v q := rfl

/-- Coupled complex Stuart–Landau edge right-hand side on a `1`-complex. -/
def diracSLEdgeRHS {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (u : V₀ → ℂ) (v : V₁ → ℂ) (l : V₁) : ℂ :=
  stuartLandauField σ β (v l) - μ₁ * ∑ j : V₀, (B₁ᵀ l j : ℂ) * u j
/-- Definitional unfolding of `diracSLEdgeRHS`. -/
@[simp, grind =] theorem diracSLEdgeRHS_def {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (u : V₀ → ℂ) (v : V₁ → ℂ) (l : V₁) : diracSLEdgeRHS σ β μ₁ B₁ u v l =
      stuartLandauField σ β (v l) - μ₁ * ∑ j : V₀, (B₁ᵀ l j : ℂ) * u j := rfl

/-- Solution predicate for the coupled complex Stuart–Landau system on a `1`-complex. -/
def IsDiracSLSolution {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] (σ β μ₀ μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (u : ℝ → V₀ → ℂ) (v : ℝ → V₁ → ℂ) : Prop :=
  (∀ t j, HasDerivAt (fun s ↦ u s j) (diracSLNodeRHS σ β μ₀ B₁ (u t) (v t) j) t) ∧
    (∀ t l, HasDerivAt (fun s ↦ v s l) (diracSLEdgeRHS σ β μ₁ B₁ (u t) (v t) l) t)
/-- Definitional unfolding of `IsDiracSLSolution`. -/
theorem isDiracSLSolution_def {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] (σ β μ₀ μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (u : ℝ → V₀ → ℂ) (v : ℝ → V₁ → ℂ) : IsDiracSLSolution σ β μ₀ μ₁ B₁ u v =
      ((∀ t j, HasDerivAt (fun s ↦ u s j) (diracSLNodeRHS σ β μ₀ B₁ (u t) (v t) j) t) ∧
        (∀ t l, HasDerivAt (fun s ↦ v s l) (diracSLEdgeRHS σ β μ₁ B₁ (u t) (v t) l) t)) := rfl
/-- Characterization of `IsDiracSLSolution`. -/
@[grind =] theorem isDiracSLSolution_iff {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} {u : ℝ → V₀ → ℂ} {v : ℝ → V₁ → ℂ} :
    IsDiracSLSolution σ β μ₀ μ₁ B₁ u v ↔
      (∀ t j, HasDerivAt (fun s ↦ u s j) (diracSLNodeRHS σ β μ₀ B₁ (u t) (v t) j) t) ∧
        (∀ t l, HasDerivAt (fun s ↦ v s l) (diracSLEdgeRHS σ β μ₁ B₁ (u t) (v t) l) t) :=
  Iff.rfl

private lemma sum_zero_mulVec_ofReal {U W : Type*} [Fintype W] (M : Matrix U W ℝ)
    (hM : M *ᵥ (fun _ ↦ 1) = 0) (i : U) (z : ℂ) : ∑ k : W, (M i k : ℂ) * z = 0 := by
  have hrow : ∑ k : W, M i k = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hM i
  calc ∑ k : W, (M i k : ℂ) * z = ((∑ k : W, M i k : ℝ) : ℂ) * z := by
        simp only [Finset.sum_mul, Complex.ofReal_sum]
    _ = 0 := by rw [hrow]; simp

/-- **Existence of synchronized limit cycle solution** when `B₁ *ᵥ 1 = 0` and `B₁ᵀ *ᵥ 1 = 0`. -/
theorem isDiracSLSolution_limitCycle {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (hB1 : B₁ *ᵥ (fun _ ↦ 1) = 0) (hB1T : B₁ᵀ *ᵥ (fun _ ↦ 1) = 0) :
    IsDiracSLSolution σ β μ₀ μ₁ B₁ (fun t _ ↦ slLimitCycle σ β t)
      (fun t _ ↦ slLimitCycle σ β t) :=
  ⟨fun t j ↦ by simpa only [diracSLNodeRHS, sum_zero_mulVec_ofReal B₁ hB1 j _, mul_zero,
      sub_zero] using hasDerivAt_slLimitCycle hσ hβ t,
    fun t l ↦ by simpa only [diracSLEdgeRHS, sum_zero_mulVec_ofReal B₁ᵀ hB1T l _, mul_zero,
      sub_zero] using hasDerivAt_slLimitCycle hσ hβ t⟩

end CoupledDiracODE

/-! ### 2. Polar Linearization and Singular-Mode Projection -/

section PolarLinearization

/-- Polar perturbation state `(ρ, θ, η, φ)` on a `1`-complex. -/
abbrev PolarState (V₀ V₁ : Type*) := (V₀ → ℝ) × (V₀ → ℝ) × (V₁ → ℝ) × (V₁ → ℝ)

/-- Polar-coordinate embedding of node perturbations `(ρ, θ)` around `slLimitCycle σ β t`. -/
def slPolarNode {V₀ : Type*} (σ β : ℂ) (t : ℝ) (ρ θ : V₀ → ℝ) (j : V₀) : ℂ :=
  slLimitCycle σ β t * ((1 + ρ j : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
/-- Definitional unfolding of `slPolarNode`. -/
@[simp, grind =] theorem slPolarNode_def {V₀ : Type*} (σ β : ℂ) (t : ℝ) (ρ θ : V₀ → ℝ)
    (j : V₀) : slPolarNode σ β t ρ θ j =
      slLimitCycle σ β t * ((1 + ρ j : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := rfl

/-- Polar-coordinate embedding of edge perturbations `(η, φ)` around `slLimitCycle σ β t`. -/
def slPolarEdge {V₁ : Type*} (σ β : ℂ) (t : ℝ) (η φ : V₁ → ℝ) (l : V₁) : ℂ :=
  slLimitCycle σ β t * ((1 + η l : ℝ) : ℂ) * Complex.exp (Complex.I * (φ l : ℂ))
/-- Definitional unfolding of `slPolarEdge`. -/
@[simp, grind =] theorem slPolarEdge_def {V₁ : Type*} (σ β : ℂ) (t : ℝ) (η φ : V₁ → ℝ)
    (l : V₁) : slPolarEdge σ β t η φ l =
      slLimitCycle σ β t * ((1 + η l : ℝ) : ℂ) * Complex.exp (Complex.I * (φ l : ℂ)) := rfl

/-- Linearized radial node equation right-hand side. -/
def slPolarLinNodeRe {V₀ V₁ : Type*} [Fintype V₁] (σ μ₀ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (ρ : V₀ → ℝ) (η φ : V₁ → ℝ) (j : V₀) : ℝ :=
  -2 * σ.re * ρ j - ∑ q : V₁, B₁ j q * (μ₀.re * η q - μ₀.im * φ q)
/-- Definitional unfolding of `slPolarLinNodeRe`. -/
@[simp, grind =] theorem slPolarLinNodeRe_def {V₀ V₁ : Type*} [Fintype V₁] (σ μ₀ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (ρ : V₀ → ℝ) (η φ : V₁ → ℝ) (j : V₀) :
    slPolarLinNodeRe σ μ₀ B₁ ρ η φ j =
      -2 * σ.re * ρ j - ∑ q : V₁, B₁ j q * (μ₀.re * η q - μ₀.im * φ q) := rfl

/-- Linearized angular node equation right-hand side. -/
def slPolarLinNodeIm {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (ρ : V₀ → ℝ) (η φ : V₁ → ℝ) (j : V₀) : ℝ :=
  -2 * β.im * (σ.re / β.re) * ρ j - ∑ q : V₁, B₁ j q * (μ₀.im * η q + μ₀.re * φ q)
/-- Definitional unfolding of `slPolarLinNodeIm`. -/
@[simp, grind =] theorem slPolarLinNodeIm_def {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (ρ : V₀ → ℝ) (η φ : V₁ → ℝ) (j : V₀) :
    slPolarLinNodeIm σ β μ₀ B₁ ρ η φ j =
      -2 * β.im * (σ.re / β.re) * ρ j - ∑ q : V₁, B₁ j q * (μ₀.im * η q + μ₀.re * φ q) := rfl

/-- Linearized radial edge equation right-hand side. -/
def slPolarLinEdgeRe {V₀ V₁ : Type*} [Fintype V₀] (σ μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (ρ θ : V₀ → ℝ) (η : V₁ → ℝ) (l : V₁) : ℝ :=
  -2 * σ.re * η l - ∑ j : V₀, B₁ᵀ l j * (μ₁.re * ρ j - μ₁.im * θ j)
/-- Definitional unfolding of `slPolarLinEdgeRe`. -/
@[simp, grind =] theorem slPolarLinEdgeRe_def {V₀ V₁ : Type*} [Fintype V₀] (σ μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (ρ θ : V₀ → ℝ) (η : V₁ → ℝ) (l : V₁) :
    slPolarLinEdgeRe σ μ₁ B₁ ρ θ η l =
      -2 * σ.re * η l - ∑ j : V₀, B₁ᵀ l j * (μ₁.re * ρ j - μ₁.im * θ j) := rfl

/-- Linearized angular edge equation right-hand side. -/
def slPolarLinEdgeIm {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (ρ θ : V₀ → ℝ) (η : V₁ → ℝ) (l : V₁) : ℝ :=
  -2 * β.im * (σ.re / β.re) * η l - ∑ j : V₀, B₁ᵀ l j * (μ₁.im * ρ j + μ₁.re * θ j)
/-- Definitional unfolding of `slPolarLinEdgeIm`. -/
@[simp, grind =] theorem slPolarLinEdgeIm_def {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (ρ θ : V₀ → ℝ) (η : V₁ → ℝ) (l : V₁) :
    slPolarLinEdgeIm σ β μ₁ B₁ ρ θ η l =
      -2 * β.im * (σ.re / β.re) * η l - ∑ j : V₀, B₁ᵀ l j * (μ₁.im * ρ j + μ₁.re * θ j) := rfl

/-- Solution predicate for the four-component real linearized polar ODE system. -/
def IsDiracSLLinearizedPolar {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (σ β μ₀ μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ) (ρ θ : ℝ → V₀ → ℝ) (η φ : ℝ → V₁ → ℝ) : Prop :=
  ∀ t, (∀ j, HasDerivAt (fun s ↦ ρ s j) (slPolarLinNodeRe σ μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
    (∀ j, HasDerivAt (fun s ↦ θ s j) (slPolarLinNodeIm σ β μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
    (∀ l, HasDerivAt (fun s ↦ η s l) (slPolarLinEdgeRe σ μ₁ B₁ (ρ t) (θ t) (η t) l) t) ∧
    (∀ l, HasDerivAt (fun s ↦ φ s l) (slPolarLinEdgeIm σ β μ₁ B₁ (ρ t) (θ t) (η t) l) t)
/-- Definitional unfolding of `IsDiracSLLinearizedPolar`. -/
theorem isDiracSLLinearizedPolar_def {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (σ β μ₀ μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ) (ρ θ : ℝ → V₀ → ℝ) (η φ : ℝ → V₁ → ℝ) :
    IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ =
      (∀ t, (∀ j, HasDerivAt (fun s ↦ ρ s j) (slPolarLinNodeRe σ μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
        (∀ j, HasDerivAt (fun s ↦ θ s j) (slPolarLinNodeIm σ β μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
        (∀ l, HasDerivAt (fun s ↦ η s l) (slPolarLinEdgeRe σ μ₁ B₁ (ρ t) (θ t) (η t) l) t) ∧
        (∀ l, HasDerivAt (fun s ↦ φ s l) (slPolarLinEdgeIm σ β μ₁ B₁ (ρ t) (θ t) (η t) l) t)) :=
  rfl
/-- Characterization of `IsDiracSLLinearizedPolar`. -/
@[grind =] theorem isDiracSLLinearizedPolar_iff {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} {ρ θ : ℝ → V₀ → ℝ} {η φ : ℝ → V₁ → ℝ} :
    IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ ↔
      ∀ t, (∀ j, HasDerivAt (fun s ↦ ρ s j) (slPolarLinNodeRe σ μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
        (∀ j, HasDerivAt (fun s ↦ θ s j) (slPolarLinNodeIm σ β μ₀ B₁ (ρ t) (η t) (φ t) j) t) ∧
        (∀ l, HasDerivAt (fun s ↦ η s l) (slPolarLinEdgeRe σ μ₁ B₁ (ρ t) (θ t) (η t) l) t) ∧
        (∀ l, HasDerivAt (fun s ↦ φ s l) (slPolarLinEdgeIm σ β μ₁ B₁ (ρ t) (θ t) (η t) l) t) :=
  Iff.rfl

section PolarCalculus

/-- Exact time derivative of the node polar ansatz `s ↦ slPolarNode σ β s (ρ s) (θ s) j`. -/
theorem hasDerivAt_slPolarNode {V₀ : Type*} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    {ρ θ : ℝ → V₀ → ℝ} {ρ' θ' : ℝ} {t : ℝ} {j : V₀}
    (hρ : HasDerivAt (fun s ↦ ρ s j) ρ' t) (hθ : HasDerivAt (fun s ↦ θ s j) θ' t) :
    HasDerivAt (fun s ↦ slPolarNode σ β s (ρ s) (θ s) j)
      (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + ρ t j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ t j : ℂ)) +
        slLimitCycle σ β t * ((ρ' : ℂ) + Complex.I * ((1 + ρ t j : ℝ) : ℂ) * (θ' : ℂ)) *
          Complex.exp (Complex.I * (θ t j : ℂ))) t := by
  have hz := hasDerivAt_slLimitCycle hσ hβ t
  have hr : HasDerivAt (fun s ↦ ((1 + ρ s j : ℝ) : ℂ)) (ρ' : ℂ) t :=
    (hρ.const_add (1 : ℝ)).ofReal_comp
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (θ s j : ℂ)))
      (Complex.exp (Complex.I * (θ t j : ℂ)) * (Complex.I * (θ' : ℂ))) t :=
    (Complex.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_complex Complex.I hθ.ofReal_comp)
  refine (hasDerivAt_mul_complex (hasDerivAt_mul_complex hz hr) hexp).congr_deriv ?_; ring

/-- Exact time derivative of the edge polar ansatz `s ↦ slPolarEdge σ β s (η s) (φ s) l`. -/
theorem hasDerivAt_slPolarEdge {V₁ : Type*} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    {η φ : ℝ → V₁ → ℝ} {η' φ' : ℝ} {t : ℝ} {l : V₁}
    (hη : HasDerivAt (fun s ↦ η s l) η' t) (hφ : HasDerivAt (fun s ↦ φ s l) φ' t) :
    HasDerivAt (fun s ↦ slPolarEdge σ β s (η s) (φ s) l)
      (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + η t l : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ t l : ℂ)) +
        slLimitCycle σ β t * ((η' : ℂ) + Complex.I * ((1 + η t l : ℝ) : ℂ) * (φ' : ℂ)) *
          Complex.exp (Complex.I * (φ t l : ℂ))) t := by
  simpa only [slPolarEdge, slPolarNode] using hasDerivAt_slPolarNode hσ hβ hη hφ

/-- Polar node ODE residual at time `t`, state `x`, and velocity `v`. -/
def slPolarNodeResidual {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (t : ℝ) (x v : PolarState V₀ V₁) (j : V₀) : ℂ :=
  diracSLNodeRHS σ β μ₀ B₁ (slPolarNode σ β t x.1 x.2.1) (slPolarEdge σ β t x.2.2.1 x.2.2.2) j -
    (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + x.1 j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (x.2.1 j : ℂ)) + slLimitCycle σ β t *
      ((v.1 j : ℂ) + Complex.I * ((1 + x.1 j : ℝ) : ℂ) * (v.2.1 j : ℂ)) *
      Complex.exp (Complex.I * (x.2.1 j : ℂ)))
/-- Definitional unfolding of `slPolarNodeResidual`. -/
theorem slPolarNodeResidual_def {V₀ V₁ : Type*} [Fintype V₁] (σ β μ₀ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (t : ℝ) (x v : PolarState V₀ V₁) (j : V₀) :
    slPolarNodeResidual σ β μ₀ B₁ t x v j =
      diracSLNodeRHS σ β μ₀ B₁ (slPolarNode σ β t x.1 x.2.1)
          (slPolarEdge σ β t x.2.2.1 x.2.2.2) j -
        (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + x.1 j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x.2.1 j : ℂ)) + slLimitCycle σ β t *
          ((v.1 j : ℂ) + Complex.I * ((1 + x.1 j : ℝ) : ℂ) * (v.2.1 j : ℂ)) *
          Complex.exp (Complex.I * (x.2.1 j : ℂ))) := rfl

/-- Polar edge ODE residual at time `t`, state `x`, and velocity `v`. -/
def slPolarEdgeResidual {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ) (B₁ : Matrix V₀ V₁ ℝ)
    (t : ℝ) (x v : PolarState V₀ V₁) (l : V₁) : ℂ :=
  diracSLEdgeRHS σ β μ₁ B₁ (slPolarNode σ β t x.1 x.2.1) (slPolarEdge σ β t x.2.2.1 x.2.2.2) l -
    (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + x.2.2.1 l : ℝ) : ℂ) *
      Complex.exp (Complex.I * (x.2.2.2 l : ℂ)) + slLimitCycle σ β t *
      ((v.2.2.1 l : ℂ) + Complex.I * ((1 + x.2.2.1 l : ℝ) : ℂ) * (v.2.2.2 l : ℂ)) *
      Complex.exp (Complex.I * (x.2.2.2 l : ℂ)))
/-- Definitional unfolding of `slPolarEdgeResidual`. -/
theorem slPolarEdgeResidual_def {V₀ V₁ : Type*} [Fintype V₀] (σ β μ₁ : ℂ)
    (B₁ : Matrix V₀ V₁ ℝ) (t : ℝ) (x v : PolarState V₀ V₁) (l : V₁) :
    slPolarEdgeResidual σ β μ₁ B₁ t x v l =
      diracSLEdgeRHS σ β μ₁ B₁ (slPolarNode σ β t x.1 x.2.1)
          (slPolarEdge σ β t x.2.2.1 x.2.2.2) l -
        (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + x.2.2.1 l : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x.2.2.2 l : ℂ)) + slLimitCycle σ β t *
          ((v.2.2.1 l : ℂ) + Complex.I * ((1 + x.2.2.1 l : ℝ) : ℂ) * (v.2.2.2 l : ℂ)) *
          Complex.exp (Complex.I * (x.2.2.2 l : ℂ))) := rfl

/-- Equivalence between solving the complex node ODE at `(t, j)` and `slPolarNodeResidual = 0`. -/
theorem hasDerivAt_slPolarNode_sub_iff {V₀ V₁ : Type*} [Fintype V₁] {σ β μ₀ : ℂ}
    {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re) {ρ θ : ℝ → V₀ → ℝ}
    {η φ : ℝ → V₁ → ℝ} {ρ' θ' : ℝ} {t : ℝ} {j : V₀}
    (hρ : HasDerivAt (fun s ↦ ρ s j) ρ' t) (hθ : HasDerivAt (fun s ↦ θ s j) θ' t)
    {v : PolarState V₀ V₁} (hv1 : v.1 j = ρ') (hv2 : v.2.1 j = θ') :
    HasDerivAt (fun s ↦ slPolarNode σ β s (ρ s) (θ s) j)
      (diracSLNodeRHS σ β μ₀ B₁ (slPolarNode σ β t (ρ t) (θ t))
        (slPolarEdge σ β t (η t) (φ t)) j) t ↔
      slPolarNodeResidual σ β μ₀ B₁ t (ρ t, θ t, η t, φ t) v j = 0 := by
  have hd := hasDerivAt_slPolarNode hσ hβ hρ hθ
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · rw [slPolarNodeResidual_def, hv1, hv2, sub_eq_zero]; dsimp only; exact h.unique hd
  · rw [slPolarNodeResidual_def, hv1, hv2, sub_eq_zero] at h0; dsimp only at h0; exact h0 ▸ hd

/-- Equivalence between solving the complex edge ODE at `(t, l)` and `slPolarEdgeResidual = 0`. -/
theorem hasDerivAt_slPolarEdge_sub_iff {V₀ V₁ : Type*} [Fintype V₀] {σ β μ₁ : ℂ}
    {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re) {ρ θ : ℝ → V₀ → ℝ}
    {η φ : ℝ → V₁ → ℝ} {η' φ' : ℝ} {t : ℝ} {l : V₁}
    (hη : HasDerivAt (fun s ↦ η s l) η' t) (hφ : HasDerivAt (fun s ↦ φ s l) φ' t)
    {v : PolarState V₀ V₁} (hv1 : v.2.2.1 l = η') (hv2 : v.2.2.2 l = φ') :
    HasDerivAt (fun s ↦ slPolarEdge σ β s (η s) (φ s) l)
      (diracSLEdgeRHS σ β μ₁ B₁ (slPolarNode σ β t (ρ t) (θ t))
        (slPolarEdge σ β t (η t) (φ t)) l) t ↔
      slPolarEdgeResidual σ β μ₁ B₁ t (ρ t, θ t, η t, φ t) v l = 0 := by
  have hd := hasDerivAt_slPolarEdge hσ hβ hη hφ
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · rw [slPolarEdgeResidual_def, hv1, hv2, sub_eq_zero]; dsimp only; exact h.unique hd
  · rw [slPolarEdgeResidual_def, hv1, hv2, sub_eq_zero] at h0; dsimp only at h0; exact h0 ▸ hd

private lemma hasFDerivAt_cexp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {g' : E →L[ℝ] ℂ} {x₀ : E} (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ Complex.exp (g x))
      ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (g x₀))).comp g') x₀ := by
  have hcexp : HasFDerivAt Complex.exp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (g x₀))) (g x₀) := by
    convert (Complex.hasDerivAt_exp (g x₀)).complexToReal_fderiv
    ext h; simp [ContinuousLinearMap.mul_apply', smul_eq_mul, mul_comm]
  exact hcexp.comp x₀ hg

private lemma hasFDerivAt_polarCoordMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : ℂ) (f g : E →L[ℝ] ℝ) :
    HasFDerivAt (fun x ↦ z₀ * ((1 + f x : ℝ) : ℂ) * Complex.exp (Complex.I * (g x : ℂ)))
      ((ContinuousLinearMap.mul ℝ ℂ z₀).comp
        (Complex.ofRealCLM.comp f + (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
          (Complex.ofRealCLM.comp g))) 0 := by
  have hz1 := (ContinuousLinearMap.mul ℝ ℂ z₀).hasFDerivAt.comp 0
    (Complex.ofRealCLM.hasFDerivAt.comp 0 (f.hasFDerivAt.const_add (1 : ℝ)))
  have harg := (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp 0
    (Complex.ofRealCLM.hasFDerivAt.comp 0 g.hasFDerivAt)
  refine (hz1.fun_mul (hasFDerivAt_cexp_comp harg)).congr_fderiv ?_
  ext δ; simp [ContinuousLinearMap.mul_apply']; ring

private lemma hasFDerivAt_stuartLandauField (σ β z₀ : ℂ) :
    HasFDerivAt (stuartLandauField σ β)
      (ContinuousLinearMap.mul ℝ ℂ (σ - β * ((Complex.normSq z₀ : ℝ) : ℂ)) -
        (ContinuousLinearMap.mul ℝ ℂ (β * z₀)).comp
          (Complex.ofRealCLM.comp
            ((2 * z₀.re) • Complex.reCLM + (2 * z₀.im) • Complex.imCLM))) z₀ := by
  have hre : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * z₀.re) • Complex.reCLM) z₀ := by
    simpa [smul_smul, mul_comm] using (Complex.reCLM.hasFDerivAt (x := z₀)).pow 2
  have him : HasFDerivAt (fun z : ℂ ↦ z.im ^ 2) ((2 * z₀.im) • Complex.imCLM) z₀ := by
    simpa [smul_smul, mul_comm] using (Complex.imCLM.hasFDerivAt (x := z₀)).pow 2
  have hnsR : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2)
      ((2 * z₀.re) • Complex.reCLM + (2 * z₀.im) • Complex.imCLM) z₀ := hre.fun_add him
  have hnsR' : HasFDerivAt Complex.normSq
      ((2 * z₀.re) • Complex.reCLM + (2 * z₀.im) • Complex.imCLM) z₀ :=
    hnsR.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [Complex.normSq_apply, sq])
  have hns := Complex.ofRealCLM.hasFDerivAt.comp z₀ hnsR'
  refine ((ContinuousLinearMap.mul ℝ ℂ σ).hasFDerivAt.fun_sub
    ((ContinuousLinearMap.mul ℝ ℂ β).hasFDerivAt.fun_mul hns)).congr_fderiv ?_
  ext h; simp [ContinuousLinearMap.mul_apply', smul_eq_mul]; ring

private lemma polar_coupling_sum_eq {ι : Type*} (s : Finset ι) (μ : ℂ) (w a b : ι → ℝ) :
    μ * ∑ q ∈ s, (w q : ℂ) * ((a q : ℂ) + Complex.I * (b q : ℂ)) =
      (((∑ q ∈ s, w q * (μ.re * a q - μ.im * b q) : ℝ) : ℂ) +
        Complex.I * ((∑ q ∈ s, w q * (μ.im * a q + μ.re * b q) : ℝ) : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, mul_add, ih, Finset.sum_insert hx, Finset.sum_insert hx]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private def pClm {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] (f : E → ℝ)
    (ha : ∀ x y, f (x + y) = f x + f y := by intros; rfl)
    (hs : ∀ (c : ℝ) (x : E), f (c • x) = c * f x := by intros; rfl)
    (hc : Continuous f := by fun_prop) : E →L[ℝ] ℝ :=
  { toFun := f, map_add' := ha, map_smul' := hs, cont := hc }
private lemma pClm_apply {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (c : ℝ) (x : E), f (c • x) = c * f x) (hc : Continuous f) (x : E) :
    pClm f ha hs hc x = f x := rfl

private lemma hasFDerivAt_slPolarResidual_core (E : Type*) {W : Type*} [Fintype W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ β μ : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (t : ℝ) (u v u' v' : E →L[ℝ] ℝ) (a b : W → E →L[ℝ] ℝ) (w : W → ℝ) :
    ∃ L : E →L[ℝ] ℂ,
      HasFDerivAt (fun p : E ↦
        (stuartLandauField σ β (slLimitCycle σ β t * ((1 + u p : ℝ) : ℂ) *
            Complex.exp (Complex.I * (v p : ℂ))) -
          μ * ∑ q : W, (w q : ℂ) * (slLimitCycle σ β t * ((1 + a q p : ℝ) : ℂ) *
            Complex.exp (Complex.I * (b q p : ℂ)))) -
          (stuartLandauField σ β (slLimitCycle σ β t) * ((1 + u p : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v p : ℂ)) +
            slLimitCycle σ β t * ((u' p : ℂ) + Complex.I * ((1 + u p : ℝ) : ℂ) * (v' p : ℂ)) *
              Complex.exp (Complex.I * (v p : ℂ)))) L 0 ∧
      ∀ δ : E, L δ = slLimitCycle σ β t *
        (((-2 * σ.re * u δ - ∑ q : W, w q * (μ.re * a q δ - μ.im * b q δ) - u' δ : ℝ) : ℂ) +
          Complex.I * ((-2 * β.im * (σ.re / β.re) * u δ -
            ∑ q : W, w q * (μ.im * a q δ + μ.re * b q δ) - v' δ : ℝ) : ℂ)) := by
  let z₀ := slLimitCycle σ β t
  have hu := hasFDerivAt_polarCoordMul z₀ u v
  have hu0 : z₀ * ((1 + u 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (v 0 : ℂ)) = z₀ := by simp
  have hsl := (hasFDerivAt_stuartLandauField σ β
    (z₀ * ((1 + u 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (v 0 : ℂ)))).comp 0 hu
  rw [hu0] at hsl
  change HasFDerivAt (fun p : E ↦ stuartLandauField σ β
      (z₀ * ((1 + u p : ℝ) : ℂ) * Complex.exp (Complex.I * (v p : ℂ)))) _ 0 at hsl
  have hsum := (ContinuousLinearMap.mul ℝ ℂ μ).hasFDerivAt.comp 0
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset W)) fun q _ ↦
      (ContinuousLinearMap.mul ℝ ℂ (w q : ℂ)).hasFDerivAt.comp 0
        (hasFDerivAt_polarCoordMul z₀ (a q) (b q)))
  have hdrift := hasFDerivAt_polarCoordMul (stuartLandauField σ β z₀) u v
  have hvel : HasFDerivAt (fun p : E ↦ z₀ * ((u' p : ℂ) +
        Complex.I * ((1 + u p : ℝ) : ℂ) * (v' p : ℂ)) * Complex.exp (Complex.I * (v p : ℂ)))
      ((ContinuousLinearMap.mul ℝ ℂ z₀).comp (Complex.ofRealCLM.comp u' +
        (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp v'))) 0 := by
    have hlin := (ContinuousLinearMap.mul ℝ ℂ z₀).hasFDerivAt.comp 0
      ((Complex.ofRealCLM.hasFDerivAt.comp 0 u'.hasFDerivAt).fun_add
        (((ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp 0
          (Complex.ofRealCLM.hasFDerivAt.comp 0 (u.hasFDerivAt.const_add (1 : ℝ)))).fun_mul
          (Complex.ofRealCLM.hasFDerivAt.comp 0 v'.hasFDerivAt)))
    have harg := (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp 0
      (Complex.ofRealCLM.hasFDerivAt.comp 0 v.hasFDerivAt)
    refine (hlin.fun_mul (hasFDerivAt_cexp_comp harg)).congr_fderiv ?_
    ext δ; simp [ContinuousLinearMap.mul_apply']
  refine ⟨_, (hsl.fun_sub hsum).fun_sub (hdrift.fun_add hvel), fun δ ↦ ?_⟩
  have hnsz := normSq_slLimitCycle hσ hβ t
  have hfield_eq : stuartLandauField σ β z₀ = (σ - β * ((Complex.normSq z₀ : ℝ) : ℂ)) * z₀ := by
    rw [stuartLandauField_def]; ring
  have hcoup := polar_coupling_sum_eq Finset.univ μ w (fun q ↦ a q δ) (fun q ↦ b q δ)
  let cδ : ℂ := (u δ : ℂ) + Complex.I * (v δ : ℂ)
  have hdot :
      2 * z₀.re * (z₀ * cδ).re + 2 * z₀.im * (z₀ * cδ).im = 2 * Complex.normSq z₀ * u δ := by
    simp [cδ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  have hlin_eval : ((β * z₀) * ((2 * z₀.re * (z₀ * cδ).re + 2 * z₀.im * (z₀ * cδ).im : ℝ) : ℂ)) =
      z₀ * (((2 * σ.re * u δ : ℝ) : ℂ) +
        Complex.I * ((2 * β.im * (σ.re / β.re) * u δ : ℝ) : ℂ)) := by
    rw [hdot, hnsz]; apply Complex.ext
    · simp [Complex.mul_re]; field_simp [hβ.ne']
    · simp [Complex.mul_im]; field_simp [hβ.ne']; ring
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_apply, smul_eq_mul]
  change (σ - β * ((Complex.normSq z₀ : ℝ) : ℂ)) * (z₀ * cδ) -
      (β * z₀) * ((2 * z₀.re * (z₀ * cδ).re + 2 * z₀.im * (z₀ * cδ).im : ℝ) : ℂ) -
      μ * ∑ q : W, (w q : ℂ) * (z₀ * ((a q δ : ℂ) + Complex.I * (b q δ : ℂ))) -
      (stuartLandauField σ β z₀ * cδ + z₀ * ((u' δ : ℂ) + Complex.I * (v' δ : ℂ))) = _
  have hsl_simp : (σ - β * ((Complex.normSq z₀ : ℝ) : ℂ)) * (z₀ * cδ) -
      (β * z₀) * ((2 * z₀.re * (z₀ * cδ).re + 2 * z₀.im * (z₀ * cδ).im : ℝ) : ℂ) -
      stuartLandauField σ β z₀ * cδ = -(z₀ * (((2 * σ.re * u δ : ℝ) : ℂ) +
        Complex.I * ((2 * β.im * (σ.re / β.re) * u δ : ℝ) : ℂ))) := by
    rw [hlin_eval, hfield_eq]; ring
  have hfac : μ * ∑ q : W, (w q : ℂ) * (z₀ * ((a q δ : ℂ) + Complex.I * (b q δ : ℂ))) =
      z₀ * (μ * ∑ q : W, (w q : ℂ) * ((a q δ : ℂ) + Complex.I * (b q δ : ℂ))) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc _ = -(z₀ * (((2 * σ.re * u δ : ℝ) : ℂ) +
            Complex.I * ((2 * β.im * (σ.re / β.re) * u δ : ℝ) : ℂ))) -
          z₀ * (μ * ∑ q : W, (w q : ℂ) * ((a q δ : ℂ) + Complex.I * (b q δ : ℂ))) -
          z₀ * ((u' δ : ℂ) + Complex.I * (v' δ : ℂ)) := by rw [hfac]; linear_combination hsl_simp
    _ = z₀ * (((-2 * σ.re * u δ - ∑ q : W, w q * (μ.re * a q δ - μ.im * b q δ) - u' δ : ℝ) : ℂ) +
          Complex.I * ((-2 * β.im * (σ.re / β.re) * u δ -
            ∑ q : W, w q * (μ.im * a q δ + μ.re * b q δ) - v' δ : ℝ) : ℂ)) := by
        rw [hcoup]; simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_ofNat]; ring

/-- **Exact Fréchet differential of the node polar residual at `(0, 0)`**. -/
theorem hasFDerivAt_slPolarNodeResidual {V₀ V₁ : Type*} [Finite V₀] [Fintype V₁]
    {σ β μ₀ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) (j : V₀) :
    ∃ L : (PolarState V₀ V₁ × PolarState V₀ V₁) →L[ℝ] ℂ,
      HasFDerivAt (fun p : PolarState V₀ V₁ × PolarState V₀ V₁ ↦
        slPolarNodeResidual σ β μ₀ B₁ t p.1 p.2 j) L (0, 0) ∧
      ∀ δx δv : PolarState V₀ V₁, L (δx, δv) = slLimitCycle σ β t *
        (((slPolarLinNodeRe σ μ₀ B₁ δx.1 δx.2.2.1 δx.2.2.2 j - δv.1 j : ℝ) : ℂ) +
          Complex.I * ((slPolarLinNodeIm σ β μ₀ B₁ δx.1 δx.2.2.1 δx.2.2.2 j -
            δv.2.1 j : ℝ) : ℂ)) := by
  have := Fintype.ofFinite V₀; let E := PolarState V₀ V₁ × PolarState V₀ V₁
  obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarResidual_core E (μ := μ₀) hσ hβ t
    (pClm fun p ↦ p.1.1 j) (pClm fun p ↦ p.1.2.1 j)
    (pClm fun p ↦ p.2.1 j) (pClm fun p ↦ p.2.2.1 j)
    (fun q ↦ pClm fun p ↦ p.1.2.2.1 q) (fun q ↦ pClm fun p ↦ p.1.2.2.2 q) (B₁ j)
  refine ⟨L, hL.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl), fun δx δv ↦ ?_⟩
  simpa only [slPolarLinNodeRe_def, slPolarLinNodeIm_def, pClm_apply] using hLeval (δx, δv)

/-- **Exact Fréchet differential of the edge polar residual at `(0, 0)`**. -/
theorem hasFDerivAt_slPolarEdgeResidual {V₀ V₁ : Type*} [Fintype V₀] [Finite V₁]
    {σ β μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) (l : V₁) :
    ∃ L : (PolarState V₀ V₁ × PolarState V₀ V₁) →L[ℝ] ℂ,
      HasFDerivAt (fun p : PolarState V₀ V₁ × PolarState V₀ V₁ ↦
        slPolarEdgeResidual σ β μ₁ B₁ t p.1 p.2 l) L (0, 0) ∧
      ∀ δx δv : PolarState V₀ V₁, L (δx, δv) = slLimitCycle σ β t *
        (((slPolarLinEdgeRe σ μ₁ B₁ δx.1 δx.2.1 δx.2.2.1 l - δv.2.2.1 l : ℝ) : ℂ) +
          Complex.I * ((slPolarLinEdgeIm σ β μ₁ B₁ δx.1 δx.2.1 δx.2.2.1 l -
            δv.2.2.2 l : ℝ) : ℂ)) := by
  have := Fintype.ofFinite V₁; let E := PolarState V₀ V₁ × PolarState V₀ V₁
  obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarResidual_core E (μ := μ₁) hσ hβ t
    (pClm fun p ↦ p.1.2.2.1 l) (pClm fun p ↦ p.1.2.2.2 l)
    (pClm fun p ↦ p.2.2.2.1 l) (pClm fun p ↦ p.2.2.2.2 l)
    (fun j ↦ pClm fun p ↦ p.1.1 j) (fun j ↦ pClm fun p ↦ p.1.2.1 j) (B₁ᵀ l)
  refine ⟨L, hL.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl), fun δx δv ↦ ?_⟩
  simpa only [slPolarLinEdgeRe_def, slPolarLinEdgeIm_def, pClm_apply] using hLeval (δx, δv)

/-- **Exact equivalence between vanishing of the polar Fréchet differentials and the `4`-equation
real linearized system**. -/
theorem linearizedPolar_iff_fderiv_zero {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    {ρ θ : ℝ → V₀ → ℝ} {η φ : ℝ → V₁ → ℝ} {ρ' θ' : ℝ → V₀ → ℝ} {η' φ' : ℝ → V₁ → ℝ}
    (hρ : ∀ t j, HasDerivAt (fun s ↦ ρ s j) (ρ' t j) t)
    (hθ : ∀ t j, HasDerivAt (fun s ↦ θ s j) (θ' t j) t)
    (hη : ∀ t l, HasDerivAt (fun s ↦ η s l) (η' t l) t)
    (hφ : ∀ t l, HasDerivAt (fun s ↦ φ s l) (φ' t l) t) :
    IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ ↔
      ∀ t,
        (∀ j, (fderiv ℝ (fun p : PolarState V₀ V₁ × PolarState V₀ V₁ ↦
          slPolarNodeResidual σ β μ₀ B₁ t p.1 p.2 j) (0, 0))
            ((ρ t, θ t, η t, φ t), (ρ' t, θ' t, η' t, φ' t)) = 0) ∧
        (∀ l, (fderiv ℝ (fun p : PolarState V₀ V₁ × PolarState V₀ V₁ ↦
          slPolarEdgeResidual σ β μ₁ B₁ t p.1 p.2 l) (0, 0))
            ((ρ t, θ t, η t, φ t), (ρ' t, θ' t, η' t, φ' t)) = 0) := by
  constructor
  · intro hlin t; obtain ⟨h1, h2, h3, h4⟩ := hlin t; refine ⟨fun j ↦ ?_, fun l ↦ ?_⟩
    · obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarNodeResidual hσ hβ (B₁ := B₁) (μ₀ := μ₀) t j
      rw [hL.fderiv, hLeval]; dsimp only; rw [(hρ t j).unique (h1 j), (hθ t j).unique (h2 j)]; simp
    · obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarEdgeResidual hσ hβ (B₁ := B₁) (μ₁ := μ₁) t l
      rw [hL.fderiv, hLeval]; dsimp only; rw [(hη t l).unique (h3 l), (hφ t l).unique (h4 l)]; simp
  · intro hfd t; have hz_ne := slLimitCycle_ne_zero hσ hβ t
    have extract_pair {a b : ℝ} (h : slLimitCycle σ β t * ((a : ℂ) + Complex.I * (b : ℂ)) = 0) :
        a = 0 ∧ b = 0 := by
      have hs := (mul_eq_zero.mp h).resolve_left hz_ne
      exact ⟨by simpa using congrArg Complex.re hs, by simpa using congrArg Complex.im hs⟩
    have hNode : ∀ j, slPolarLinNodeRe σ μ₀ B₁ (ρ t) (η t) (φ t) j - ρ' t j = 0 ∧
        slPolarLinNodeIm σ β μ₀ B₁ (ρ t) (η t) (φ t) j - θ' t j = 0 := fun j ↦ by
      obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarNodeResidual hσ hβ (B₁ := B₁) (μ₀ := μ₀) t j
      have hz := (hfd t).1 j; rw [hL.fderiv, hLeval] at hz; exact extract_pair hz
    have hEdge : ∀ l, slPolarLinEdgeRe σ μ₁ B₁ (ρ t) (θ t) (η t) l - η' t l = 0 ∧
        slPolarLinEdgeIm σ β μ₁ B₁ (ρ t) (θ t) (η t) l - φ' t l = 0 := fun l ↦ by
      obtain ⟨L, hL, hLeval⟩ := hasFDerivAt_slPolarEdgeResidual hσ hβ (B₁ := B₁) (μ₁ := μ₁) t l
      have hz := (hfd t).2 l; rw [hL.fderiv, hLeval] at hz; exact extract_pair hz
    exact ⟨fun j ↦ (sub_eq_zero.mp (hNode j).1).symm ▸ hρ t j,
      fun j ↦ (sub_eq_zero.mp (hNode j).2).symm ▸ hθ t j,
      fun l ↦ (sub_eq_zero.mp (hEdge l).1).symm ▸ hη t l,
      fun l ↦ (sub_eq_zero.mp (hEdge l).2).symm ▸ hφ t l⟩

end PolarCalculus

end PolarLinearization

/-! ### 3. `4 × 4` Mode Jacobian `J_α`, Characteristic Polynomial, and Appendix C -/

section ModeMatrix

/-- Local `2 × 2` Stuart–Landau limit-cycle Jacobian `J`. -/
def slLocalJacobian (σ_re β_re β_im : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => -2 * σ_re | 0, 1 => 0 | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0
/-- Definitional unfolding of `slLocalJacobian`. -/
theorem slLocalJacobian_def (σ_re β_re β_im : ℝ) :
    slLocalJacobian σ_re β_re β_im = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => -2 * σ_re | 0, 1 => 0 | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0 := rfl
/-- Entrywise evaluation of `slLocalJacobian`. -/
@[simp, grind =] theorem slLocalJacobian_apply (σ_re β_re β_im : ℝ) (i j : Fin 2) :
    slLocalJacobian σ_re β_re β_im i j = match i, j with
      | 0, 0 => -2 * σ_re | 0, 1 => 0 | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0 := rfl

/-- `2 × 2` real matrix representation `M^{(a)}` of the complex coupling multiplier `μ`. -/
def slCouplingBlock (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 0 => -μ.re | 0, 1 => μ.im | 1, 0 => -μ.im | 1, 1 => -μ.re
/-- Definitional unfolding of `slCouplingBlock`. -/
theorem slCouplingBlock_def (μ : ℂ) : slCouplingBlock μ = Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => -μ.re | 0, 1 => μ.im | 1, 0 => -μ.im | 1, 1 => -μ.re := rfl
/-- Entrywise evaluation of `slCouplingBlock`. -/
@[simp, grind =] theorem slCouplingBlock_apply (μ : ℂ) (i j : Fin 2) : slCouplingBlock μ i j =
    match i, j with | 0, 0 => -μ.re | 0, 1 => μ.im | 1, 0 => -μ.im | 1, 1 => -μ.re := rfl

/-- `4 × 4` mode Jacobian `J_α`. -/
def slModeMatrix (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 * σ_re | 0, 1 => 0 | 0, 2 => -b * μ₀.re | 0, 3 => b * μ₀.im
    | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0 | 1, 2 => -b * μ₀.im | 1, 3 => -b * μ₀.re
    | 2, 0 => -b * μ₁.re | 2, 1 => b * μ₁.im | 2, 2 => -2 * σ_re | 2, 3 => 0
    | 3, 0 => -b * μ₁.im | 3, 1 => -b * μ₁.re | 3, 2 => -2 * β_im * (σ_re / β_re) | 3, 3 => 0
/-- Definitional unfolding of `slModeMatrix`. -/
theorem slModeMatrix_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slModeMatrix σ_re β_re β_im μ₀ μ₁ b = Matrix.of fun i j : Fin 4 ↦ match i, j with
      | 0, 0 => -2 * σ_re | 0, 1 => 0 | 0, 2 => -b * μ₀.re | 0, 3 => b * μ₀.im
      | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0 | 1, 2 => -b * μ₀.im | 1, 3 => -b * μ₀.re
      | 2, 0 => -b * μ₁.re | 2, 1 => b * μ₁.im | 2, 2 => -2 * σ_re | 2, 3 => 0
      | 3, 0 => -b * μ₁.im | 3, 1 => -b * μ₁.re | 3, 2 => -2 * β_im * (σ_re / β_re) | 3, 3 => 0 :=
  rfl
/-- Entrywise evaluation of `slModeMatrix`. -/
@[simp, grind =] theorem slModeMatrix_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ)
    (i j : Fin 4) : slModeMatrix σ_re β_re β_im μ₀ μ₁ b i j = match i, j with
      | 0, 0 => -2 * σ_re | 0, 1 => 0 | 0, 2 => -b * μ₀.re | 0, 3 => b * μ₀.im
      | 1, 0 => -2 * β_im * (σ_re / β_re) | 1, 1 => 0 | 1, 2 => -b * μ₀.im | 1, 3 => -b * μ₀.re
      | 2, 0 => -b * μ₁.re | 2, 1 => b * μ₁.im | 2, 2 => -2 * σ_re | 2, 3 => 0
      | 3, 0 => -b * μ₁.im | 3, 1 => -b * μ₁.re | 3, 2 => -2 * β_im * (σ_re / β_re) | 3, 3 => 0 :=
  rfl

/-- Block-matrix identification of `slModeMatrix` with `slLocalJacobian` and `b • slCouplingBlock`.
-/
theorem slModeMatrix_eq_fromBlocks (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slModeMatrix σ_re β_re β_im μ₀ μ₁ b =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (slLocalJacobian σ_re β_re β_im) (b • slCouplingBlock μ₀)
          (b • slCouplingBlock μ₁) (slLocalJacobian σ_re β_re β_im)) := by
  have hs : ∀ x y : ℝ, -x * y = x * -y := fun x y ↦ by ring
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hs _ _

section ModeProjection

variable {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]

/-- Projected `4`-vector `(⟨ψ₀, ρ⟩, ⟨ψ₀, θ⟩, ⟨ψ₁, η⟩, ⟨ψ₁, φ⟩)` onto `(ψ₀, ψ₁)`. -/
def slModeVec (ψ₀ : V₀ → ℝ) (ψ₁ : V₁ → ℝ) (ρ θ : V₀ → ℝ) (η φ : V₁ → ℝ) : Fin 4 → ℝ
  | 0 => ψ₀ ⬝ᵥ ρ | 1 => ψ₀ ⬝ᵥ θ | 2 => ψ₁ ⬝ᵥ η | 3 => ψ₁ ⬝ᵥ φ
/-- Definitional unfolding of `slModeVec`. -/
theorem slModeVec_def (ψ₀ : V₀ → ℝ) (ψ₁ : V₁ → ℝ) (ρ θ : V₀ → ℝ) (η φ : V₁ → ℝ) :
    slModeVec ψ₀ ψ₁ ρ θ η φ = fun i : Fin 4 ↦
      match i with | 0 => ψ₀ ⬝ᵥ ρ | 1 => ψ₀ ⬝ᵥ θ | 2 => ψ₁ ⬝ᵥ η | 3 => ψ₁ ⬝ᵥ φ := by
  funext i; fin_cases i <;> rfl
/-- Evaluation of `slModeVec`. -/
@[simp, grind =] theorem slModeVec_apply (ψ₀ : V₀ → ℝ) (ψ₁ : V₁ → ℝ) (ρ θ : V₀ → ℝ) (η φ : V₁ → ℝ)
    (i : Fin 4) : slModeVec ψ₀ ψ₁ ρ θ η φ i =
      match i with | 0 => ψ₀ ⬝ᵥ ρ | 1 => ψ₀ ⬝ᵥ θ | 2 => ψ₁ ⬝ᵥ η | 3 => ψ₁ ⬝ᵥ φ := by
  fin_cases i <;> rfl

private lemma dotProduct_mulVec_lin2 {U W : Type*} [Fintype U] [Fintype W]
    {M : Matrix U W ℝ} {ψU : U → ℝ} {ψW : W → ℝ} {b : ℝ} (hMT : Mᵀ *ᵥ ψU = b • ψW)
    (c₀ c₁ c₂ : ℝ) (y : U → ℝ) (x₁ x₂ : W → ℝ) :
    ∑ i : U, ψU i * (c₀ * y i - ∑ k : W, M i k * (c₁ * x₁ k + c₂ * x₂ k)) =
      c₀ * (ψU ⬝ᵥ y) - b * (c₁ * (ψW ⬝ᵥ x₁) + c₂ * (ψW ⬝ᵥ x₂)) := by
  have h1 : (∑ i : U, ψU i * ∑ k : W, M i k * (c₁ * x₁ k + c₂ * x₂ k)) =
      ψU ⬝ᵥ (M *ᵥ fun k ↦ c₁ * x₁ k + c₂ * x₂ k) := rfl
  have h0 : ∑ i : U, ψU i * (c₀ * y i) = c₀ * (ψU ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (ψU ᵥ* M) ⬝ᵥ (fun k ↦ c₁ * x₁ k + c₂ * x₂ k) =
      (b • ψW) ⬝ᵥ (fun k ↦ c₁ * x₁ k + c₂ * x₂ k) := by rw [← Matrix.mulVec_transpose M ψU, hMT]
  simp only [mul_sub, Finset.sum_sub_distrib, h0]
  rw [h1, Matrix.dotProduct_mulVec, h2, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_sub_lin2 {U W : Type*} [Fintype U] [Fintype W]
    {M : Matrix U W ℝ} {ψU : U → ℝ} {ψW : W → ℝ} {b : ℝ} (hMT : Mᵀ *ᵥ ψU = b • ψW)
    (c₀ c₁ c₂ : ℝ) (y : U → ℝ) (x₁ x₂ : W → ℝ) :
    ∑ i : U, ψU i * (c₀ * y i - ∑ k : W, M i k * (c₁ * x₁ k - c₂ * x₂ k)) =
      c₀ * (ψU ⬝ᵥ y) - b * (c₁ * (ψW ⬝ᵥ x₁) - c₂ * (ψW ⬝ᵥ x₂)) := by
  have h := dotProduct_mulVec_lin2 hMT c₀ c₁ (-c₂) y x₁ x₂
  simp only [neg_mul, ← sub_eq_add_neg] at h; exact h

/-- **Singular-mode projection**: projecting a solution `(ρ, θ, η, φ)` of
`IsDiracSLLinearizedPolar` onto singular vectors `(ψ₀, ψ₁)` yields a solution of
`x' = slModeMatrix σ.re β.re β.im μ₀ μ₁ b *ᵥ x`. -/
theorem hasDerivAt_slModeVec_of_linearizedPolar {σ β μ₀ μ₁ : ℂ} {B₁ : Matrix V₀ V₁ ℝ}
    {ψ₀ : V₀ → ℝ} {ψ₁ : V₁ → ℝ} {b : ℝ}
    (hB1ψ : B₁ *ᵥ ψ₁ = b • ψ₀) (hB1Tψ : B₁ᵀ *ᵥ ψ₀ = b • ψ₁)
    {ρ θ : ℝ → V₀ → ℝ} {η φ : ℝ → V₁ → ℝ}
    (hlin : IsDiracSLLinearizedPolar σ β μ₀ μ₁ B₁ ρ θ η φ) (t : ℝ) :
    HasDerivAt (fun s ↦ slModeVec ψ₀ ψ₁ (ρ s) (θ s) (η s) (φ s))
      (slModeMatrix σ.re β.re β.im μ₀ μ₁ b *ᵥ slModeVec ψ₀ ψ₁ (ρ t) (θ t) (η t) (φ t)) t := by
  obtain ⟨hρ, hθ, hη, hφ⟩ := hlin t
  have hB1TT : (B₁ᵀ)ᵀ *ᵥ ψ₁ = b • ψ₀ := by simpa only [Matrix.transpose_transpose] using hB1ψ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · refine (HasDerivAt.fun_sum fun j _ ↦ (hρ j).const_mul (ψ₀ j)).congr_deriv ?_
    simp only [slPolarLinNodeRe_def, dotProduct_mulVec_sub_lin2 hB1Tψ (-2 * σ.re) μ₀.re μ₀.im
      (ρ t) (η t) (φ t), Matrix.mulVec, dotProduct, Fin.sum_univ_four, slModeMatrix_apply,
      slModeVec_apply]; ring
  · refine (HasDerivAt.fun_sum fun j _ ↦ (hθ j).const_mul (ψ₀ j)).congr_deriv ?_
    simp only [slPolarLinNodeIm_def, dotProduct_mulVec_lin2 hB1Tψ (-2 * β.im * (σ.re / β.re))
      μ₀.im μ₀.re (ρ t) (η t) (φ t), Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      slModeMatrix_apply, slModeVec_apply]; ring
  · refine (HasDerivAt.fun_sum fun l _ ↦ (hη l).const_mul (ψ₁ l)).congr_deriv ?_
    simp only [slPolarLinEdgeRe_def, dotProduct_mulVec_sub_lin2 hB1TT (-2 * σ.re) μ₁.re μ₁.im
      (η t) (ρ t) (θ t), Matrix.mulVec, dotProduct, Fin.sum_univ_four, slModeMatrix_apply,
      slModeVec_apply]; ring
  · refine (HasDerivAt.fun_sum fun l _ ↦ (hφ l).const_mul (ψ₁ l)).congr_deriv ?_
    simp only [slPolarLinEdgeIm_def, dotProduct_mulVec_lin2 hB1TT (-2 * β.im * (σ.re / β.re))
      μ₁.im μ₁.re (η t) (ρ t) (θ t), Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      slModeMatrix_apply, slModeVec_apply]; ring

end ModeProjection

section CharacteristicPolynomial

/-- The stability parameter `C₁ = (β.re * μ₀.re + β.im * μ₀.im) * (β.re * μ₁.re + β.im * μ₁.im)`.
-/
def slC1 (β μ₀ μ₁ : ℂ) : ℝ := (β.re * μ₀.re + β.im * μ₀.im) * (β.re * μ₁.re + β.im * μ₁.im)
/-- Definitional unfolding of `slC1`. -/
@[simp, grind =] theorem slC1_def (β μ₀ μ₁ : ℂ) :
    slC1 β μ₀ μ₁ = (β.re * μ₀.re + β.im * μ₀.im) * (β.re * μ₁.re + β.im * μ₁.im) := rfl

/-- Algebraic identity linking `slC1` to `β.re * (β.re * (μ₀ * μ₁).re + β.im * (μ₀ * μ₁).im)`.
-/
theorem slC1_sub_eq (β μ₀ μ₁ : ℂ) :
    slC1 β μ₀ μ₁ - β.re * (β.re * (μ₀ * μ₁).re + β.im * (μ₀ * μ₁).im) =
      Complex.normSq β * (μ₀.im * μ₁.im) := by
  simp only [slC1, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring

/-- Cubic coefficient `a₁ = 4 * σ_re`. -/
def slA1 (σ_re : ℝ) : ℝ := 4 * σ_re
/-- Definitional unfolding of `slA1`. -/
@[simp, grind =] theorem slA1_def (σ_re : ℝ) : slA1 σ_re = 4 * σ_re := rfl

/-- Quadratic coefficient `a₂ = 4 * σ_re ^ 2 - 2 * b ^ 2 * (μ₀ * μ₁).re`. -/
def slA2 (σ_re : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℝ := 4 * σ_re ^ 2 - 2 * b ^ 2 * (μ₀ * μ₁).re
/-- Definitional unfolding of `slA2`. -/
@[simp, grind =] theorem slA2_def (σ_re : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA2 σ_re μ₀ μ₁ b = 4 * σ_re ^ 2 - 2 * b ^ 2 * (μ₀ * μ₁).re := rfl

/-- Linear coefficient `a₃`. -/
def slA3 (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℝ :=
  -4 * b ^ 2 * (σ_re / β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im)
/-- Definitional unfolding of `slA3`. -/
@[simp, grind =] theorem slA3_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA3 σ_re β_re β_im μ₀ μ₁ b =
      -4 * b ^ 2 * (σ_re / β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) := rfl

/-- Constant coefficient `a₄` (repaired determinant). -/
def slA4 (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℝ :=
  b ^ 4 * Complex.normSq μ₀ * Complex.normSq μ₁ -
    4 * b ^ 2 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁
/-- Definitional unfolding of `slA4`. -/
@[simp, grind =] theorem slA4_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA4 σ_re β_re β_im μ₀ μ₁ b = b ^ 4 * Complex.normSq μ₀ * Complex.normSq μ₁ -
      4 * b ^ 2 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ := rfl

/-- Negative trace of `slModeMatrix` equals `slA1`. -/
theorem trace_slModeMatrix (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    -(slModeMatrix σ_re β_re β_im μ₀ μ₁ b).trace = slA1 σ_re := by
  rw [Matrix.trace_fin_four]; simp [slModeMatrix, slA1]; ring

/-- Order-`2` principal minor sum of `slModeMatrix` equals `slA2`. -/
theorem principalMinorSum_two_slModeMatrix (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).principalMinorSum 2 = slA2 σ_re μ₀ μ₁ b := by
  rw [Matrix.principalMinorSum_two_fin_four]; simp [slModeMatrix, slA2, Complex.mul_re]; ring

/-- Negative order-`3` principal minor sum of `slModeMatrix` equals `slA3` when `β_re ≠ 0`. -/
theorem principalMinorSum_three_slModeMatrix (σ_re β_re β_im : ℝ) (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) (b : ℝ) :
    -(slModeMatrix σ_re β_re β_im μ₀ μ₁ b).principalMinorSum 3 =
      slA3 σ_re β_re β_im μ₀ μ₁ b := by
  rw [Matrix.principalMinorSum_three_fin_four]
  simp only [slModeMatrix_apply, slA3, Complex.mul_re, Complex.mul_im]; field_simp [hβ]; ring

/-- Determinant of `slModeMatrix` equals the repaired formula `slA4` when `β_re ≠ 0`. -/
theorem det_slModeMatrix (σ_re β_re β_im : ℝ) (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).det = slA4 σ_re β_re β_im μ₀ μ₁ b := by
  rw [Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [slModeMatrix_apply, slA4, slC1, Complex.normSq_apply]
  field_simp [hβ]; ring

/-- **Exact quartic characteristic polynomial of `J_α`** when `β_re ≠ 0`. -/
theorem charpoly_slModeMatrix {σ_re β_re β_im : ℝ} (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly =
      X ^ 4 + C (slA1 σ_re) * X ^ 3 + C (slA2 σ_re μ₀ μ₁ b) * X ^ 2 +
        C (slA3 σ_re β_re β_im μ₀ μ₁ b) * X + C (slA4 σ_re β_re β_im μ₀ μ₁ b) := by
  rw [Matrix.charpoly_fin_four]
  have htr : (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).trace = -slA1 σ_re := by
    linarith [trace_slModeMatrix σ_re β_re β_im μ₀ μ₁ b]
  have hm3 : (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).principalMinorSum 3 =
      -slA3 σ_re β_re β_im μ₀ μ₁ b := by
    linarith [principalMinorSum_three_slModeMatrix σ_re β_re β_im hβ μ₀ μ₁ b]
  rw [htr, principalMinorSum_two_slModeMatrix, hm3, det_slModeMatrix σ_re β_re β_im hβ,
    map_neg, map_neg]; ring

end CharacteristicPolynomial

end ModeMatrix

section AppendixC

/-- Coefficient of `b ^ 2` in `slA3`. -/
def slA3Coeff (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  -4 * (σ_re / β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im)
/-- Definitional unfolding of `slA3Coeff`. -/
theorem slA3Coeff_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : slA3Coeff σ_re β_re β_im μ₀ μ₁ =
    -4 * (σ_re / β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) := rfl

/-- Linear coefficient of `b ^ 2` in `slA4`. -/
def slA4LinCoeff (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  -4 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁
/-- Definitional unfolding of `slA4LinCoeff`. -/
theorem slA4LinCoeff_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : slA4LinCoeff σ_re β_re β_im μ₀ μ₁ =
    -4 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ := rfl

/-- Quadratic coefficient of `(b ^ 2) ^ 2` in `slA4`. -/
def slA4QuadCoeff (μ₀ μ₁ : ℂ) : ℝ := Complex.normSq μ₀ * Complex.normSq μ₁
/-- Definitional unfolding of `slA4QuadCoeff`. -/
theorem slA4QuadCoeff_def (μ₀ μ₁ : ℂ) :
    slA4QuadCoeff μ₀ μ₁ = Complex.normSq μ₀ * Complex.normSq μ₁ := rfl

/-- Factorization `slA3 ... b = b ^ 2 * slA3Coeff ...`. -/
theorem slA3_eq_sq_mul (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA3 σ_re β_re β_im μ₀ μ₁ b = b ^ 2 * slA3Coeff σ_re β_re β_im μ₀ μ₁ := by
  simp only [slA3, slA3Coeff]; ring

/-- Factorization `slA4 ... b = b ^ 2 * slA4LinCoeff ... + (b ^ 2) ^ 2 * slA4QuadCoeff ...`. -/
theorem slA4_eq_sq_poly (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA4 σ_re β_re β_im μ₀ μ₁ b =
      b ^ 2 * slA4LinCoeff σ_re β_re β_im μ₀ μ₁ + (b ^ 2) ^ 2 * slA4QuadCoeff μ₀ μ₁ := by
  simp only [slA4, slA4LinCoeff, slA4QuadCoeff]; ring

/-- **Appendix C second Hurwitz minor formula**: `a₁ * a₂ - a₃ * 1`. -/
theorem slA1_mul_slA2_sub_slA3 {σ_re β_re β_im : ℝ} (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA1 σ_re * slA2 σ_re μ₀ μ₁ b - slA3 σ_re β_re β_im μ₀ μ₁ b = 16 * σ_re ^ 3 +
      (4 * b ^ 2 * β_im * (μ₀ * μ₁).im / β_re - 4 * b ^ 2 * (μ₀ * μ₁).re) * σ_re := by
  simp only [slA1, slA2, slA3]; field_simp [hβ]; ring

/-- Third Hurwitz minor `H₃(b) = a₃ * (a₁ * a₂ - a₃) - a₄ * a₁ ^ 2`. -/
def slH3 (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℝ :=
  slA3 σ_re β_re β_im μ₀ μ₁ b * (slA1 σ_re * slA2 σ_re μ₀ μ₁ b -
    slA3 σ_re β_re β_im μ₀ μ₁ b) - slA4 σ_re β_re β_im μ₀ μ₁ b * (slA1 σ_re) ^ 2
/-- Definitional unfolding of `slH3`. -/
theorem slH3_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : slH3 σ_re β_re β_im μ₀ μ₁ b =
    slA3 σ_re β_re β_im μ₀ μ₁ b * (slA1 σ_re * slA2 σ_re μ₀ μ₁ b -
      slA3 σ_re β_re β_im μ₀ μ₁ b) - slA4 σ_re β_re β_im μ₀ μ₁ b * (slA1 σ_re) ^ 2 := rfl

/-- Linear coefficient of `b ^ 2` in `H₃(b)`. -/
def slH3Lin (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  64 * (σ_re ^ 4 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ * (μ₀.im * μ₁.im)
/-- Definitional unfolding of `slH3Lin`. -/
theorem slH3Lin_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : slH3Lin σ_re β_re β_im μ₀ μ₁ =
    64 * (σ_re ^ 4 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ * (μ₀.im * μ₁.im) := rfl

/-- Quadratic coefficient of `(b ^ 2) ^ 2` in `H₃(b)`. -/
def slH3Quad (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  -16 * (σ_re ^ 2 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ * ((μ₀ * μ₁).im) ^ 2
/-- Definitional unfolding of `slH3Quad`. -/
theorem slH3Quad_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : slH3Quad σ_re β_re β_im μ₀ μ₁ =
    -16 * (σ_re ^ 2 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ * ((μ₀ * μ₁).im) ^ 2 := rfl

/-- Nonpositivity of `slH3Quad`. -/
theorem slH3Quad_nonpos (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slH3Quad σ_re β_re β_im μ₀ μ₁ ≤ 0 := by
  rw [slH3Quad_def]; have hns := Complex.normSq_nonneg (⟨β_re, β_im⟩ : ℂ)
  linarith [show 0 ≤ 16 * (σ_re ^ 2 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ *
      ((μ₀ * μ₁).im) ^ 2 by positivity]

/-- **Factored third Hurwitz minor identity** for `w = b ^ 2` and `β_re ≠ 0`. -/
theorem slH3_eq_sq_poly {σ_re β_re β_im : ℝ} (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slH3 σ_re β_re β_im μ₀ μ₁ b =
      b ^ 2 * (slH3Lin σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slH3Quad σ_re β_re β_im μ₀ μ₁) := by
  simp only [slH3, slA1, slA2, slA3, slA4, slH3Lin, slH3Quad, slC1,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; field_simp [hβ]; ring

end AppendixC

/-! ### 4. Routh–Hurwitz Stability, Exact `b ^ 2`-Interval, and Small-`b` Analysis -/

section RouthHurwitzAnalysis

/-- **Routh–Hurwitz stability equivalence for `slModeMatrix`**. -/
theorem isHurwitzStable_slModeMatrix_iff {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ↔
      b ≠ 0 ∧ 0 < slA3Coeff σ_re β_re β_im μ₀ μ₁ ∧
        0 < slA4LinCoeff σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slA4QuadCoeff μ₀ μ₁ ∧
        0 < slH3Lin σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slH3Quad σ_re β_re β_im μ₀ μ₁ := by
  rw [Matrix.isHurwitzStable_fin_four_iff_minimal]
  let M := slModeMatrix σ_re β_re β_im μ₀ μ₁ b
  have htr : M.trace = -slA1 σ_re := by linarith [trace_slModeMatrix σ_re β_re β_im μ₀ μ₁ b]
  have hm3 : M.principalMinorSum 3 = -slA3 σ_re β_re β_im μ₀ μ₁ b := by
    linarith [principalMinorSum_three_slModeMatrix σ_re β_re β_im hβ μ₀ μ₁ b]
  have hm2 := principalMinorSum_two_slModeMatrix σ_re β_re β_im μ₀ μ₁ b
  have hdet := det_slModeMatrix σ_re β_re β_im hβ μ₀ μ₁ b
  have htr_neg : M.trace < 0 := by rw [htr, slA1]; linarith
  have hH_eq : M.trace * M.principalMinorSum 2 * M.principalMinorSum 3 -
      (M.principalMinorSum 3 ^ 2 + M.trace ^ 2 * M.det) = slH3 σ_re β_re β_im μ₀ μ₁ b := by
    rw [htr, hm2, hm3, hdet, slH3_def]; ring
  constructor
  · rintro ⟨_, h3, h4, hH⟩; rw [hm3, slA3_eq_sq_mul] at h3; rw [hdet, slA4_eq_sq_poly] at h4
    have hb2 : 0 < b ^ 2 := by
      by_contra h; push Not at h; rw [le_antisymm h (sq_nonneg b), zero_mul] at h3; linarith
    have hH3' : 0 < b ^ 2 * (slH3Lin σ_re β_re β_im μ₀ μ₁ +
        b ^ 2 * slH3Quad σ_re β_re β_im μ₀ μ₁) := by rw [← slH3_eq_sq_poly hβ, ← hH_eq]; linarith
    exact ⟨fun hb0 ↦ by simp [hb0] at hb2, (mul_pos_iff_of_pos_left hb2).mp (by linarith),
      (mul_pos_iff_of_pos_left hb2).mp (by linarith), (mul_pos_iff_of_pos_left hb2).mp hH3'⟩
  · rintro ⟨hb, ha3c, ha4c, hh3c⟩; have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hH3 : 0 < slH3 σ_re β_re β_im μ₀ μ₁ b := by
      rw [slH3_eq_sq_poly hβ]; exact mul_pos hb2 hh3c
    refine ⟨htr_neg, by rw [hm3, slA3_eq_sq_mul]; exact neg_lt_zero.mpr (mul_pos hb2 ha3c),
      by rw [hdet, slA4_eq_sq_poly]; linarith [mul_pos hb2 ha4c], by rw [← hH_eq] at hH3; linarith⟩

/-- **Strict instability off the `a₄ = 0` and `H₃ = 0` boundaries**. -/
theorem exists_re_pos_root_slModeMatrix_of_not_isHurwitzStable {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} {b : ℝ}
    (ha4 : slA4 σ_re β_re β_im μ₀ μ₁ b ≠ 0) (hh3 : slH3 σ_re β_re β_im μ₀ μ₁ b ≠ 0)
    (hn : ¬ (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable) :
    ∃ z : ℂ, aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ∧ 0 < z.re := by
  rw [Matrix.isHurwitzStable_iff] at hn; push Not at hn
  obtain ⟨z, hz, hzre⟩ := hn; rcases lt_or_eq_of_le hzre with hpos | hzero
  · exact ⟨z, hz, hpos⟩
  · exfalso; set ω : ℝ := z.im
    have hz_eq : z = (ω : ℂ) * Complex.I := by apply Complex.ext <;> simp [ω, ← hzero]
    rw [charpoly_slModeMatrix hβ] at hz
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; ring
    have hz' : z ^ 4 + (slA1 σ_re : ℂ) * z ^ 3 + (slA2 σ_re μ₀ μ₁ b : ℂ) * z ^ 2 +
        (slA3 σ_re β_re β_im μ₀ μ₁ b : ℂ) * z + (slA4 σ_re β_re β_im μ₀ μ₁ b : ℂ) = 0 := by
      simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] using hz
    rw [hz_eq] at hz'
    have heval : ((ω ^ 4 - slA2 σ_re μ₀ μ₁ b * ω ^ 2 + slA4 σ_re β_re β_im μ₀ μ₁ b : ℝ) : ℂ) +
        (((-slA1 σ_re * ω ^ 2 + slA3 σ_re β_re β_im μ₀ μ₁ b) * ω : ℝ) : ℂ) * Complex.I = 0 := by
      rw [← hz', mul_pow, mul_pow, mul_pow, hI4, hI3, hI2]; push_cast; ring
    rw [Complex.ext_iff] at heval
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, mul_one, zero_add, Complex.zero_im] at heval
    obtain ⟨hre, him⟩ := heval; rcases mul_eq_zero.mp him with hlin | hω0
    · have ha1 : slA1 σ_re ≠ 0 := by rw [slA1]; linarith
      have hω2 : ω ^ 2 = slA3 σ_re β_re β_im μ₀ μ₁ b / slA1 σ_re := by field_simp [ha1]; linarith
      apply hh3; rw [slH3_def]
      have hsub : slA3 σ_re β_re β_im μ₀ μ₁ b *
          (slA1 σ_re * slA2 σ_re μ₀ μ₁ b - slA3 σ_re β_re β_im μ₀ μ₁ b) -
          slA4 σ_re β_re β_im μ₀ μ₁ b * slA1 σ_re ^ 2 = -(slA1 σ_re ^ 2 *
          (ω ^ 4 - slA2 σ_re μ₀ μ₁ b * ω ^ 2 + slA4 σ_re β_re β_im μ₀ μ₁ b)) := by
        rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring, hω2]; field_simp [ha1]; ring
      rw [hsub, hre, mul_zero, neg_zero]
    · rw [hω0] at hre; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, zero_add] at hre; exact ha4 hre

/-- Lower threshold on `b ^ 2` coming from `a₄ > 0`. -/
def slB2Min (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ := max 0
  (4 * σ_re ^ 2 * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / (β_re ^ 2 * Complex.normSq μ₀ * Complex.normSq μ₁))
/-- Definitional unfolding of `slB2Min`. -/
theorem slB2Min_def (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : slB2Min σ_re β_re β_im μ₀ μ₁ = max 0
    (4 * σ_re ^ 2 * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ /
      (β_re ^ 2 * Complex.normSq μ₀ * Complex.normSq μ₁)) := rfl

/-- Upper threshold on `b ^ 2` coming from `H₃ > 0`. -/
def slB2Max (σ_re : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  4 * σ_re ^ 2 * (μ₀.im * μ₁.im) / ((μ₀ * μ₁).im) ^ 2
/-- Definitional unfolding of `slB2Max`. -/
theorem slB2Max_def (σ_re : ℝ) (μ₀ μ₁ : ℂ) :
    slB2Max σ_re μ₀ μ₁ = 4 * σ_re ^ 2 * (μ₀.im * μ₁.im) / ((μ₀ * μ₁).im) ^ 2 := rfl

/-- **Exact `b ^ 2`-interval characterization of Hurwitz stability**. -/
theorem isHurwitzStable_slModeMatrix_iff_b2_interval {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) (μ₀ μ₁ : ℂ) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ↔ 0 < μ₀.im * μ₁.im ∧
      (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) / β_re < 0 ∧
      slB2Min σ_re β_re β_im μ₀ μ₁ < b ^ 2 ∧
      ((μ₀ * μ₁).im = 0 ∨ b ^ 2 < slB2Max σ_re μ₀ μ₁) := by
  rw [isHurwitzStable_slModeMatrix_iff hσ hβ]
  have hβns : 0 < Complex.normSq ⟨β_re, β_im⟩ := by
    rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero hβ]
  have hfac16 : 0 < 16 * (σ_re ^ 2 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ := by
    have hσ2 : 0 < σ_re ^ 2 := sq_pos_of_ne_zero hσ.ne'
    have hβ2 : 0 < β_re ^ 2 := sq_pos_of_ne_zero hβ; positivity
  have ha3_iff : 0 < slA3Coeff σ_re β_re β_im μ₀ μ₁ ↔
      (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) / β_re < 0 := by
    rw [slA3Coeff_def, show -4 * (σ_re / β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) =
      -(4 * σ_re) * ((β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) / β_re) by ring]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hH3_rew : slH3Lin σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slH3Quad σ_re β_re β_im μ₀ μ₁ =
      (16 * (σ_re ^ 2 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩) *
        (4 * σ_re ^ 2 * (μ₀.im * μ₁.im) - b ^ 2 * ((μ₀ * μ₁).im) ^ 2) := by
    rw [slH3Lin_def, slH3Quad_def]; ring
  have hA4_rew : β_re ^ 2 * (slA4LinCoeff σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slA4QuadCoeff μ₀ μ₁) =
      b ^ 2 * (β_re ^ 2 * Complex.normSq μ₀ * Complex.normSq μ₁) -
        4 * σ_re ^ 2 * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ := by
    rw [slA4LinCoeff_def, slA4QuadCoeff_def]; field_simp [hβ]; ring
  have mkDen (hmim : 0 < μ₀.im * μ₁.im) : 0 < β_re ^ 2 * Complex.normSq μ₀ * Complex.normSq μ₁ :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hβ) (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hmim))
      (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hmim)
  constructor
  · rintro ⟨hb, ha3, ha4, hh3⟩; have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hmim : 0 < μ₀.im * μ₁.im := by
      have hh3' := (mul_pos_iff_of_pos_left hfac16).mp (hH3_rew ▸ hh3)
      nlinarith [mul_nonneg hb2.le (sq_nonneg (μ₀ * μ₁).im), sq_pos_of_ne_zero hσ.ne']
    have hmin : slB2Min σ_re β_re β_im μ₀ μ₁ < b ^ 2 := by
      rw [slB2Min_def, max_lt_iff, div_lt_iff₀ (mkDen hmim)]
      have hm := mul_pos (sq_pos_of_ne_zero hβ) ha4; rw [hA4_rew] at hm; exact ⟨hb2, by linarith⟩
    refine ⟨hmim, ha3_iff.mp ha3, hmin, ?_⟩
    by_cases him0 : (μ₀ * μ₁).im = 0
    · exact Or.inl him0
    · right; rw [slB2Max_def, lt_div_iff₀ (sq_pos_of_ne_zero him0)]
      have hh3' := (mul_pos_iff_of_pos_left hfac16).mp (hH3_rew ▸ hh3); linarith
  · rintro ⟨hmim, ha3', hmin, hmax⟩; have hb2 : 0 < b ^ 2 := lt_of_le_of_lt (le_max_left _ _) hmin
    rw [slB2Min_def, max_lt_iff, div_lt_iff₀ (mkDen hmim)] at hmin
    have ha4 : 0 < slA4LinCoeff σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slA4QuadCoeff μ₀ μ₁ :=
      (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hβ)).mp (by rw [hA4_rew]; linarith [hmin.2])
    have hh3 : 0 < slH3Lin σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slH3Quad σ_re β_re β_im μ₀ μ₁ := by
      rw [hH3_rew]; refine mul_pos hfac16 ?_
      by_cases him0 : (μ₀ * μ₁).im = 0
      · rw [him0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          sub_zero]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hσ.ne')) hmim
      · rw [slB2Max_def, lt_div_iff₀ (sq_pos_of_ne_zero him0)] at hmax
        linarith [hmax.resolve_left him0]
    exact ⟨fun hb0 ↦ by simp [hb0] at hb2, ha3_iff.mpr ha3', ha4, hh3⟩

private lemma a3_dir_neg_of_slC1_nonpos {β_re β_im : ℝ} (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≤ 0) (hmim : 0 < μ₀.im * μ₁.im) :
    (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) / β_re < 0 := by
  have hβns : 0 < Complex.normSq ⟨β_re, β_im⟩ := by
    rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero hβ]
  have hid := slC1_sub_eq ⟨β_re, β_im⟩ μ₀ μ₁
  have hneg : β_re * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) < 0 := by
    nlinarith [mul_pos hβns hmim]
  simpa only [sq, mul_div_mul_left _ _ hβ] using div_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hβ)

private lemma slB2Min_eq_zero_of_slC1_nonpos {σ_re β_re β_im : ℝ} {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≤ 0) : slB2Min σ_re β_re β_im μ₀ μ₁ = 0 := by
  rw [slB2Min_def, max_eq_left]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (sq_nonneg _)) hc1)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))

/-- Exact `b ^ 2` interval `(0, slB2Max)` in the blue region when `(μ₀ * μ₁).im ≠ 0`. -/
theorem isHurwitzStable_slModeMatrix_iff_of_slC1_neg {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im)
    (him : (μ₀ * μ₁).im ≠ 0) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ↔
      b ^ 2 ∈ Set.Ioo 0 (slB2Max σ_re μ₀ μ₁) := by
  rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ, Set.mem_Ioo,
    slB2Min_eq_zero_of_slC1_nonpos hc1.le]
  have hdir := a3_dir_neg_of_slC1_nonpos hβ hc1.le hmim
  exact ⟨fun ⟨_, _, hb0, hmax⟩ ↦ ⟨hb0, hmax.resolve_left him⟩,
    fun ⟨hb0, hbmax⟩ ↦ ⟨hmim, hdir, hb0, Or.inr hbmax⟩⟩

/-- Unbounded stability ray `b ≠ 0` when `slC1 < 0`, `0 < μ₀.im * μ₁.im`, and
`(μ₀ * μ₁).im = 0`. -/
theorem isHurwitzStable_slModeMatrix_iff_of_slC1_neg_of_mul_im_eq_zero {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im)
    (him : (μ₀ * μ₁).im = 0) (b : ℝ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ↔ b ≠ 0 := by
  rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ,
    slB2Min_eq_zero_of_slC1_nonpos hc1.le, sq_pos_iff]
  have hdir := a3_dir_neg_of_slC1_nonpos hβ hc1.le hmim
  exact ⟨fun ⟨_, _, hb, _⟩ ↦ hb, fun hb ↦ ⟨hmim, hdir, hb, Or.inl him⟩⟩

/-- Unconditional instability whenever `μ₀.im * μ₁.im ≤ 0` (red and white regions). -/
theorem not_isHurwitzStable_slModeMatrix_of_mul_im_nonpos (σ_re β_re β_im : ℝ)
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hmim : μ₀.im * μ₁.im ≤ 0) (b : ℝ) :
    ¬ (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable := by
  rw [isHurwitzStable_slModeMatrix_iff_b2_interval hσ hβ]; intro ⟨hpos, _⟩; linarith

/-- **Small-`b` stability in the blue region**. -/
theorem exists_isHurwitzStable_slModeMatrix_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im) :
    ∃ bMax > 0, ∀ b : ℝ, 0 < |b| → |b| < bMax →
      (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable := by
  by_cases him : (μ₀ * μ₁).im = 0
  · refine ⟨1, zero_lt_one, fun b hb0 _ ↦ ?_⟩
    rw [isHurwitzStable_slModeMatrix_iff_of_slC1_neg_of_mul_im_eq_zero hσ hβ hc1 hmim him]
    exact abs_pos.mp hb0
  · have hmax_pos : 0 < slB2Max σ_re μ₀ μ₁ := by
      rw [slB2Max_def]; exact div_pos (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_ne_zero hσ.ne')) hmim) (sq_pos_of_ne_zero him)
    refine ⟨Real.sqrt (slB2Max σ_re μ₀ μ₁), Real.sqrt_pos.mpr hmax_pos, fun b hb0 hbmax ↦ ?_⟩
    rw [isHurwitzStable_slModeMatrix_iff_of_slC1_neg hσ hβ hc1 hmim him, Set.mem_Ioo]
    refine ⟨sq_pos_of_ne_zero (abs_pos.mp hb0), ?_⟩
    have hlo : -Real.sqrt (slB2Max σ_re μ₀ μ₁) < |b| := by
      linarith [abs_nonneg b, Real.sqrt_nonneg (slB2Max σ_re μ₀ μ₁)]
    rw [← sq_abs b]; exact lt_of_lt_of_eq (sq_lt_sq' hlo hbmax) (Real.sq_sqrt hmax_pos.le)

/-- **Exponential decay of linearized modes for small `b` in the blue region**. -/
theorem exists_exp_decay_slModeMatrix_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im) :
    ∃ bMax > 0, ∀ b : ℝ, 0 < |b| → |b| < bMax →
      (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ∧
        ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ → Fin 4 → ℝ,
          (∀ s, HasDerivAt x (slModeMatrix σ_re β_re β_im μ₀ μ₁ b *ᵥ x s) s) →
          ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨bMax, hbMax, hstab⟩ := exists_isHurwitzStable_slModeMatrix_small_b hσ hβ hc1 hmim
  refine ⟨bMax, hbMax, fun b hb0 hbmax ↦ ?_⟩
  have hM := hstab b hb0 hbmax; obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_exp_decay
  exact ⟨hM, K, α, hK, hα, fun t ht x hx ↦ ⟨hdecay t ht x hx, hM.tendsto_atTop_zero hx⟩⟩

/-- **Small-`b` real instability when `0 < C₁`**: positive real eigenvalue and eigenvector. -/
theorem exists_pos_real_eigenvalue_slModeMatrix_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : 0 < slC1 ⟨β_re, β_im⟩ μ₀ μ₁) :
    ∃ bMax > 0, ∀ b : ℝ, 0 < |b| → |b| < bMax →
      ∃ lam : ℝ, 0 < lam ∧
        (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly.eval lam = 0 ∧
        (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ slModeMatrix σ_re β_re β_im μ₀ μ₁ b *ᵥ v = lam • v) ∧
        ¬ (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable := by
  have hm0_ne : μ₀ ≠ 0 := fun h0 ↦ by simp [slC1, h0] at hc1
  have hm1_ne : μ₁ ≠ 0 := fun h0 ↦ by simp [slC1, h0] at hc1
  have hquad_pos : 0 < slA4QuadCoeff μ₀ μ₁ :=
    mul_pos (Complex.normSq_pos.mpr hm0_ne) (Complex.normSq_pos.mpr hm1_ne)
  have hlin_neg : slA4LinCoeff σ_re β_re β_im μ₀ μ₁ < 0 := by
    rw [slA4LinCoeff_def]; have hfac : 0 < 4 * (σ_re ^ 2 / β_re ^ 2) :=
      mul_pos (by norm_num) (div_pos (sq_pos_of_ne_zero hσ.ne') (sq_pos_of_ne_zero hβ)); nlinarith
  let wMax : ℝ := (-slA4LinCoeff σ_re β_re β_im μ₀ μ₁) / slA4QuadCoeff μ₀ μ₁
  have hwMax_pos : 0 < wMax := div_pos (neg_pos.mpr hlin_neg) hquad_pos
  refine ⟨Real.sqrt wMax, Real.sqrt_pos.mpr hwMax_pos, fun b hb0 hbmax ↦ ?_⟩
  let M := slModeMatrix σ_re β_re β_im μ₀ μ₁ b
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hb0)
  have hb2_lt : b ^ 2 < wMax := by
    have hlo : -Real.sqrt wMax < |b| := by linarith [abs_nonneg b, Real.sqrt_nonneg wMax]
    rw [← sq_abs b]; exact lt_of_lt_of_eq (sq_lt_sq' hlo hbmax) (Real.sq_sqrt hwMax_pos.le)
  have ha4_neg : slA4 σ_re β_re β_im μ₀ μ₁ b < 0 := by
    rw [slA4_eq_sq_poly]; have hlt := (lt_div_iff₀ hquad_pos).mp hb2_lt
    nlinarith [mul_neg_of_pos_of_neg hb2_pos
      (show slA4LinCoeff σ_re β_re β_im μ₀ μ₁ + b ^ 2 * slA4QuadCoeff μ₀ μ₁ < 0 by linarith)]
  have heval0 : M.charpoly.eval 0 < 0 := by
    rw [show M = slModeMatrix σ_re β_re β_im μ₀ μ₁ b by rfl, charpoly_slModeMatrix hβ]
    simpa using ha4_neg
  have hdeg : 0 < M.charpoly.degree := by
    rw [Polynomial.degree_eq_natDegree M.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; decide
  have htop : Tendsto (fun x ↦ M.charpoly.eval x) atTop atTop :=
    M.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg
      (by rw [M.charpoly_monic.leadingCoeff]; exact zero_le_one)
  obtain ⟨lam, hlam_ici, hlam_root⟩ :=
    intermediate_value_Ici M.charpoly.continuous.continuousOn htop heval0.le
  dsimp only at hlam_root
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_ici (fun h0 ↦ by rw [← h0] at hlam_root; linarith)
  have hsc : Matrix.scalar (Fin 4) lam = lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  have hsub : (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - M).det = 0 := by
    rw [← hsc, ← Matrix.eval_charpoly, hlam_root]
  have hdet0 : (M - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 0 := by
    have hneg : (-(M - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ))).det =
        (M - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by
      rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    rw [← hneg, show -(M - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - M by abel, hsub]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hmv : M *ᵥ v = lam • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq; exact hv_eq
  have hnot : ¬ M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]; intro hstab
    have hC : aeval (lam : ℂ) M.charpoly = 0 := by
      change aeval (algebraMap ℝ ℂ lam) M.charpoly = 0
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id, hlam_root, map_zero]
    have hre := hstab (lam : ℂ) hC; simp only [Complex.ofReal_re] at hre; linarith
  exact ⟨lam, hlam_pos, hlam_root, ⟨v, hv_ne, hmv⟩, hnot⟩

/-- **Instability in the red region for every `b ≠ 0`**: unstable root with `0 < z.re`. -/
theorem exists_re_pos_root_slModeMatrix_of_red {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : μ₀.im * μ₁.im < 0) {b : ℝ} (hb : b ≠ 0) :
    ¬ (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ∧
      ∃ z : ℂ, aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ∧ 0 < z.re := by
  have hnot := not_isHurwitzStable_slModeMatrix_of_mul_im_nonpos σ_re β_re β_im hσ hβ hmim.le b
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have ha4_pos : 0 < slA4 σ_re β_re β_im μ₀ μ₁ b := by
    rw [slA4_eq_sq_poly]; have hfac : 0 < 4 * (σ_re ^ 2 / β_re ^ 2) :=
      mul_pos (by norm_num) (div_pos (sq_pos_of_ne_zero hσ.ne') (sq_pos_of_ne_zero hβ))
    have hlin : 0 < slA4LinCoeff σ_re β_re β_im μ₀ μ₁ := by rw [slA4LinCoeff_def]; nlinarith
    have hq : 0 ≤ (b ^ 2) ^ 2 * slA4QuadCoeff μ₀ μ₁ :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    nlinarith
  have hh3_neg : slH3 σ_re β_re β_im μ₀ μ₁ b < 0 := by
    rw [slH3_eq_sq_poly hβ]
    have hβns : 0 < Complex.normSq ⟨β_re, β_im⟩ := by
      rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero hβ]
    have hfac : 0 < 64 * (σ_re ^ 4 / β_re ^ 2) * Complex.normSq ⟨β_re, β_im⟩ := by
      have hσ4 : 0 < σ_re ^ 4 := pow_pos hσ 4
      have hβ2 : 0 < β_re ^ 2 := sq_pos_of_ne_zero hβ; positivity
    have hlin : slH3Lin σ_re β_re β_im μ₀ μ₁ < 0 := by
      rw [slH3Lin_def]; exact mul_neg_of_pos_of_neg hfac hmim
    have hq := mul_nonpos_of_nonneg_of_nonpos hb2_pos.le (slH3Quad_nonpos σ_re β_re β_im μ₀ μ₁)
    exact mul_neg_of_pos_of_neg hb2_pos (by linarith)
  exact ⟨hnot, exists_re_pos_root_slModeMatrix_of_not_isHurwitzStable hσ hβ ha4_pos.ne'
    hh3_neg.ne hnot⟩

/-- **Small-`b` instability in the red region**. -/
theorem exists_re_pos_root_slModeMatrix_red_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : μ₀.im * μ₁.im < 0) :
    ∃ bMax > 0, ∀ b : ℝ, 0 < |b| → |b| < bMax →
      ¬ (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable ∧
        ∃ z : ℂ, aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ∧ 0 < z.re :=
  ⟨1, zero_lt_one, fun _ hb0 _ ↦
    exists_re_pos_root_slModeMatrix_of_red hσ hβ hc1 hmim (abs_pos.mp hb0)⟩

end RouthHurwitzAnalysis

/-! ### 5. Chessboard Regions in the `(μ₀.im, μ₁.im)` Plane -/

section Chessboard

/-- Evaluation of `slC1` on the `(μ₀.im, μ₁.im)` plane. -/
def slC1Plane (β : ℂ) (μ₀_re μ₁_re : ℝ) (p : ℝ × ℝ) : ℝ := slC1 β ⟨μ₀_re, p.1⟩ ⟨μ₁_re, p.2⟩
/-- Definitional unfolding of `slC1Plane`. -/
@[simp, grind =] theorem slC1Plane_def (β : ℂ) (μ₀_re μ₁_re : ℝ) (p : ℝ × ℝ) :
    slC1Plane β μ₀_re μ₁_re p = (β.re * μ₀_re + β.im * p.1) * (β.re * μ₁_re + β.im * p.2) := rfl

/-- Blue chessboard region (`C₁ < 0` and `0 < μ₀.im * μ₁.im`). -/
def slBlueRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : Set (ℝ × ℝ) :=
  {p | slC1Plane β μ₀_re μ₁_re p < 0 ∧ 0 < p.1 * p.2}
/-- Definitional unfolding of `slBlueRegion`. -/
theorem slBlueRegion_def (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slBlueRegion β μ₀_re μ₁_re = {p | slC1Plane β μ₀_re μ₁_re p < 0 ∧ 0 < p.1 * p.2} := rfl
/-- Membership characterization for `slBlueRegion`. -/
@[simp, grind =] theorem mem_slBlueRegion_iff {β : ℂ} {μ₀_re μ₁_re : ℝ} {p : ℝ × ℝ} :
    p ∈ slBlueRegion β μ₀_re μ₁_re ↔ slC1Plane β μ₀_re μ₁_re p < 0 ∧ 0 < p.1 * p.2 := Iff.rfl

/-- Red chessboard region (`C₁ < 0` and `μ₀.im * μ₁.im < 0`). -/
def slRedRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : Set (ℝ × ℝ) :=
  {p | slC1Plane β μ₀_re μ₁_re p < 0 ∧ p.1 * p.2 < 0}
/-- Definitional unfolding of `slRedRegion`. -/
theorem slRedRegion_def (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slRedRegion β μ₀_re μ₁_re = {p | slC1Plane β μ₀_re μ₁_re p < 0 ∧ p.1 * p.2 < 0} := rfl
/-- Membership characterization for `slRedRegion`. -/
@[simp, grind =] theorem mem_slRedRegion_iff {β : ℂ} {μ₀_re μ₁_re : ℝ} {p : ℝ × ℝ} :
    p ∈ slRedRegion β μ₀_re μ₁_re ↔ slC1Plane β μ₀_re μ₁_re p < 0 ∧ p.1 * p.2 < 0 := Iff.rfl

/-- Black chessboard region (`0 < C₁` and `0 < μ₀.im * μ₁.im`). -/
def slBlackRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < slC1Plane β μ₀_re μ₁_re p ∧ 0 < p.1 * p.2}
/-- Definitional unfolding of `slBlackRegion`. -/
theorem slBlackRegion_def (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slBlackRegion β μ₀_re μ₁_re = {p | 0 < slC1Plane β μ₀_re μ₁_re p ∧ 0 < p.1 * p.2} := rfl
/-- Membership characterization for `slBlackRegion`. -/
@[simp, grind =] theorem mem_slBlackRegion_iff {β : ℂ} {μ₀_re μ₁_re : ℝ} {p : ℝ × ℝ} :
    p ∈ slBlackRegion β μ₀_re μ₁_re ↔ 0 < slC1Plane β μ₀_re μ₁_re p ∧ 0 < p.1 * p.2 := Iff.rfl

/-- White chessboard region (`0 < C₁` and `μ₀.im * μ₁.im < 0`). -/
def slWhiteRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < slC1Plane β μ₀_re μ₁_re p ∧ p.1 * p.2 < 0}
/-- Definitional unfolding of `slWhiteRegion`. -/
theorem slWhiteRegion_def (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slWhiteRegion β μ₀_re μ₁_re = {p | 0 < slC1Plane β μ₀_re μ₁_re p ∧ p.1 * p.2 < 0} := rfl
/-- Membership characterization for `slWhiteRegion`. -/
@[simp, grind =] theorem mem_slWhiteRegion_iff {β : ℂ} {μ₀_re μ₁_re : ℝ} {p : ℝ × ℝ} :
    p ∈ slWhiteRegion β μ₀_re μ₁_re ↔ 0 < slC1Plane β μ₀_re μ₁_re p ∧ p.1 * p.2 < 0 := Iff.rfl

/-- Union of the four separating boundary lines in the `(μ₀.im, μ₁.im)` plane. -/
def slChessboardBoundary (β : ℂ) (μ₀_re μ₁_re : ℝ) : Set (ℝ × ℝ) :=
  {p | β.re * μ₀_re + β.im * p.1 = 0 ∨ β.re * μ₁_re + β.im * p.2 = 0 ∨ p.1 = 0 ∨ p.2 = 0}
/-- Definitional unfolding of `slChessboardBoundary`. -/
theorem slChessboardBoundary_def (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slChessboardBoundary β μ₀_re μ₁_re = {p | β.re * μ₀_re + β.im * p.1 = 0 ∨
      β.re * μ₁_re + β.im * p.2 = 0 ∨ p.1 = 0 ∨ p.2 = 0} := rfl
/-- Membership characterization for `slChessboardBoundary`. -/
@[simp, grind =] theorem mem_slChessboardBoundary_iff {β : ℂ} {μ₀_re μ₁_re : ℝ} {p : ℝ × ℝ} :
    p ∈ slChessboardBoundary β μ₀_re μ₁_re ↔ β.re * μ₀_re + β.im * p.1 = 0 ∨
      β.re * μ₁_re + β.im * p.2 = 0 ∨ p.1 = 0 ∨ p.2 = 0 := Iff.rfl

private lemma continuous_slC1Plane (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    Continuous (slC1Plane β μ₀_re μ₁_re) := by unfold slC1Plane; simp only [slC1_def]; fun_prop

/-- Openness of `slBlueRegion`. -/
theorem isOpen_slBlueRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : IsOpen (slBlueRegion β μ₀_re μ₁_re) :=
  (isOpen_lt (continuous_slC1Plane β μ₀_re μ₁_re) continuous_const).inter
    (isOpen_lt continuous_const (continuous_fst.mul continuous_snd))
/-- Openness of `slRedRegion`. -/
theorem isOpen_slRedRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : IsOpen (slRedRegion β μ₀_re μ₁_re) :=
  (isOpen_lt (continuous_slC1Plane β μ₀_re μ₁_re) continuous_const).inter
    (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const)
/-- Openness of `slBlackRegion`. -/
theorem isOpen_slBlackRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : IsOpen (slBlackRegion β μ₀_re μ₁_re) :=
  (isOpen_lt continuous_const (continuous_slC1Plane β μ₀_re μ₁_re)).inter
    (isOpen_lt continuous_const (continuous_fst.mul continuous_snd))
/-- Openness of `slWhiteRegion`. -/
theorem isOpen_slWhiteRegion (β : ℂ) (μ₀_re μ₁_re : ℝ) : IsOpen (slWhiteRegion β μ₀_re μ₁_re) :=
  (isOpen_lt continuous_const (continuous_slC1Plane β μ₀_re μ₁_re)).inter
    (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const)

/-- Pairwise disjointness of all six pairs among the four chessboard regions. -/
theorem slChessboard_pairwise_disjoint (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    Disjoint (slBlueRegion β μ₀_re μ₁_re) (slRedRegion β μ₀_re μ₁_re) ∧
    Disjoint (slBlueRegion β μ₀_re μ₁_re) (slBlackRegion β μ₀_re μ₁_re) ∧
    Disjoint (slBlueRegion β μ₀_re μ₁_re) (slWhiteRegion β μ₀_re μ₁_re) ∧
    Disjoint (slRedRegion β μ₀_re μ₁_re) (slBlackRegion β μ₀_re μ₁_re) ∧
    Disjoint (slRedRegion β μ₀_re μ₁_re) (slWhiteRegion β μ₀_re μ₁_re) ∧
    Disjoint (slBlackRegion β μ₀_re μ₁_re) (slWhiteRegion β μ₀_re μ₁_re) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro p hp1 hp2 <;>
    simp only [mem_slBlueRegion_iff, mem_slRedRegion_iff, mem_slBlackRegion_iff,
      mem_slWhiteRegion_iff] at hp1 hp2 <;> linarith

/-- The union of the four open chessboard regions equals the complement of `slChessboardBoundary`.
-/
theorem slChessboard_union_eq_compl (β : ℂ) (μ₀_re μ₁_re : ℝ) :
    slBlueRegion β μ₀_re μ₁_re ∪ slRedRegion β μ₀_re μ₁_re ∪
        slBlackRegion β μ₀_re μ₁_re ∪ slWhiteRegion β μ₀_re μ₁_re =
      (slChessboardBoundary β μ₀_re μ₁_re)ᶜ := by
  ext p; simp only [Set.mem_union, mem_slBlueRegion_iff, mem_slRedRegion_iff, mem_slBlackRegion_iff,
    mem_slWhiteRegion_iff, Set.mem_compl_iff, mem_slChessboardBoundary_iff, slC1Plane_def]
  refine ⟨fun h hb ↦ ?_, fun hnb ↦ ?_⟩
  · rcases h with (((⟨hc, hm⟩ | ⟨hc, hm⟩) | ⟨hc, hm⟩) | ⟨hc, hm⟩) <;>
      rcases hb with h | h | h | h <;> simp [h] at hc hm
  · push Not at hnb; rcases hnb with ⟨h1, h2, h3, h4⟩
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with hc | hc <;>
      rcases lt_or_gt_of_ne (mul_ne_zero h3 h4) with hm | hm <;>
      first | exact Or.inl (Or.inl (Or.inr ⟨hc, hm⟩)) | exact Or.inl (Or.inl (Or.inl ⟨hc, hm⟩)) |
        exact Or.inr ⟨hc, hm⟩ | exact Or.inl (Or.inr ⟨hc, hm⟩)

private lemma exists_in_Ioo_ne_two (a ε c₁ c₂ : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, x ∈ Set.Ioo a (a + ε) ∧ x ≠ c₁ ∧ x ≠ c₂ := by
  by_contra! h
  have h1 := or_iff_not_imp_left.mpr (h (a + ε / 4) ⟨by linarith, by linarith⟩)
  have h2 := or_iff_not_imp_left.mpr (h (a + ε / 2) ⟨by linarith, by linarith⟩)
  have h3 := or_iff_not_imp_left.mpr (h (a + 3 * ε / 4) ⟨by linarith, by linarith⟩)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith

/-- **Density of the union of the four open chessboard regions** whenever `β.im ≠ 0`. -/
theorem dense_slChessboard_union {β : ℂ} (hβim : β.im ≠ 0) (μ₀_re μ₁_re : ℝ) :
    Dense (slBlueRegion β μ₀_re μ₁_re ∪ slRedRegion β μ₀_re μ₁_re ∪
      slBlackRegion β μ₀_re μ₁_re ∪ slWhiteRegion β μ₀_re μ₁_re) := by
  rw [slChessboard_union_eq_compl, Metric.dense_iff]; intro p ε hε
  obtain ⟨x, hxI, hx0, hxlin⟩ := exists_in_Ioo_ne_two p.1 ε 0 (-(β.re * μ₀_re) / β.im) hε
  obtain ⟨y, hyI, hy0, hylin⟩ := exists_in_Ioo_ne_two p.2 ε 0 (-(β.re * μ₁_re) / β.im) hε
  refine ⟨(x, y), Metric.mem_ball.mpr (Prod.dist_eq.trans_lt (max_lt_iff.mpr ?_)), ?_⟩
  · rw [Set.mem_Ioo] at hxI hyI
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rw [Set.mem_compl_iff, mem_slChessboardBoundary_iff]; rintro (h1 | h2 | h3 | h4)
    · apply hxlin; field_simp [hβim]; linarith
    · apply hylin; field_simp [hβim]; linarith
    · exact hx0 h3
    · exact hy0 h4

/-- Benchmark `β = 1 + 1.1i` for the Figure 3 chessboard diagram. -/
def fig3Beta : ℂ := ⟨1, 1.1⟩
/-- Definitional unfolding of `fig3Beta`. -/
theorem fig3Beta_def : fig3Beta = ⟨1, 1.1⟩ := rfl
/-- Benchmark `μ₀.re = 1` for the Figure 3 chessboard diagram. -/
def fig3Mu0Re : ℝ := 1
/-- Definitional unfolding of `fig3Mu0Re`. -/
theorem fig3Mu0Re_def : fig3Mu0Re = 1 := rfl
/-- Benchmark `μ₁.re = -0.5` for the Figure 3 chessboard diagram. -/
def fig3Mu1Re : ℝ := -0.5
/-- Definitional unfolding of `fig3Mu1Re`. -/
theorem fig3Mu1Re_def : fig3Mu1Re = -0.5 := rfl

/-- Exact boundary lines `μ₀.im = -10 / 11`, `μ₁.im = 5 / 11`, `μ₀.im = 0`, and `μ₁.im = 0`. -/
theorem fig3_boundary_iff (p : ℝ × ℝ) :
    p ∈ slChessboardBoundary fig3Beta fig3Mu0Re fig3Mu1Re ↔
      p.1 = -10 / 11 ∨ p.2 = 5 / 11 ∨ p.1 = 0 ∨ p.2 = 0 := by
  simp only [mem_slChessboardBoundary_iff, fig3Beta, fig3Mu0Re, fig3Mu1Re]
  have h1 : 1 * 1 + 1.1 * p.1 = 0 ↔ p.1 = -10 / 11 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : 1 * -0.5 + 1.1 * p.2 = 0 ↔ p.2 = 5 / 11 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, h2]

/-- Exact `3 × 3` open-rectangle chessboard decomposition of the `(μ₀.im, μ₁.im)` plane for the
Figure 3 parameter values `(β = 1 + 1.1i, μ₀.re = 1, μ₁.re = -0.5)`. -/
theorem fig3_chessboard_rectangles :
    (slBlueRegion fig3Beta fig3Mu0Re fig3Mu1Re =
      (Set.Ioo (-10 / 11 : ℝ) 0 ×ˢ Set.Iio (0 : ℝ)) ∪
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (5 / 11 : ℝ))) ∧
    (slRedRegion fig3Beta fig3Mu0Re fig3Mu1Re =
      (Set.Iio (-10 / 11 : ℝ) ×ˢ Set.Ioi (5 / 11 : ℝ)) ∪
        (Set.Ioo (-10 / 11 : ℝ) 0 ×ˢ Set.Ioo (0 : ℝ) (5 / 11 : ℝ)) ∪
        (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))) ∧
    (slBlackRegion fig3Beta fig3Mu0Re fig3Mu1Re =
      (Set.Iio (-10 / 11 : ℝ) ×ˢ Set.Iio (0 : ℝ)) ∪
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (5 / 11 : ℝ))) ∧
    (slWhiteRegion fig3Beta fig3Mu0Re fig3Mu1Re =
      (Set.Iio (-10 / 11 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (5 / 11 : ℝ)) ∪
        (Set.Ioo (-10 / 11 : ℝ) 0 ×ˢ Set.Ioi (5 / 11 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ⟨x, y⟩ <;>
    simp only [mem_slBlueRegion_iff, mem_slRedRegion_iff, mem_slBlackRegion_iff,
      mem_slWhiteRegion_iff, slC1Plane_def, fig3Beta, fig3Mu0Re, fig3Mu1Re, Set.mem_union,
      Set.mem_prod, Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi, mul_neg_iff, mul_pos_iff]
  · refine ⟨?_, ?_⟩
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ <;>
        first | linarith | exact Or.inr ⟨hx, hy, by linarith⟩ | exact Or.inl ⟨⟨by linarith, hx⟩, hy⟩
    · rintro (⟨⟨_, hx2⟩, hy⟩ | ⟨hx, hy1, _⟩) <;> refine ⟨Or.inl ⟨by linarith, by linarith⟩, ?_⟩ <;>
        first | exact Or.inr ⟨hx2, hy⟩ | exact Or.inl ⟨hx, hy1⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith, hx⟩, hy, by linarith⟩)
      · linarith
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · rintro ((⟨hx, hy⟩ | ⟨⟨_, hx2⟩, hy1, _⟩) | ⟨hx, hy⟩) <;>
        [exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩;
         exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨hx2, hy1⟩⟩;
         exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨hx, hy⟩⟩]
  · refine ⟨?_, ?_⟩
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ <;>
        first | linarith | exact Or.inr ⟨hx, by linarith⟩ | exact Or.inl ⟨by linarith, hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
        first | exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, hy⟩⟩ |
          exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨hx, by linarith⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩
      · linarith
      · exact Or.inr ⟨⟨by linarith, hx⟩, by linarith⟩
      · linarith
      · exact Or.inl ⟨by linarith, hy, by linarith⟩
    · rintro (⟨hx, hy1, _⟩ | ⟨⟨_, hx2⟩, hy⟩) <;>
        first | exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, hy1⟩⟩ |
          exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨hx2, by linarith⟩⟩

/-- The benchmark parameter pairs `(-0.5, -0.24)` and `(-1.5, -1.0)` lie in the blue and black
regions of the Figure 3 chessboard, respectively. -/
theorem fig2_witnesses_in_regions :
    ((-0.5 : ℝ), (-0.24 : ℝ)) ∈ slBlueRegion fig3Beta fig3Mu0Re fig3Mu1Re ∧
      ((-1.5 : ℝ), (-1.0 : ℝ)) ∈ slBlackRegion fig3Beta fig3Mu0Re fig3Mu1Re := by
  simp only [mem_slBlueRegion_iff, mem_slBlackRegion_iff, slC1Plane_def, fig3Beta, fig3Mu0Re,
    fig3Mu1Re]; norm_num

end Chessboard

end

end Papers.arxiv_2410_15338
