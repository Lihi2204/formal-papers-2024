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

public import Papers.arxiv_2407_12627.FiniteVolume
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Inviscid Burgers and One-Dimensional Shallow Water Equations

Formalization of inviscid Burgers (`\label{sec:burgers}`, lines 25–57) and 1D shallow water
(`\label{sec:shallow}`, lines 166–217) from `sections/Experiments.tex` of `arXiv:2407.12627v1`,
proved under standard Lean axioms:

* **Inviscid Burgers**: reuses `NumericalAnalysis.SummationByParts` (`burgersFlux`,
  `burgersEntropy`, `burgersEntropyFlux`, `burgersECFlux`) and proves `burgersEntropyVar`,
  `burgers_entropy_compatibility`, `strictConvexOn_burgersEntropy`,
  `burgersDiscreteTotalEntropy_eq_weightedNorm`, `burgersLLFDiss` (`PosSemidef`),
  `burgers_fom_entropy_stability`, and `burgersInitialCondition`.
* **Shallow water**: `shallowWaterDomain`, `shallowWaterFlux`, `shallowWaterEntropy`,
  `shallowWaterDiscreteTotalEntropy_eq`, `shallowWaterEntropyFlux`, `shallowWaterEntropyVar`,
  `shallowWater_entropy_compatibility`, `fluxPotential_shallowWater`, `shallowWaterEntropyHessian`
  (`PosDef`, second Fréchet derivative, strict convexity), `shallowWaterInverse` (bijection,
  Jacobian inverse), `shallowWaterECFlux` (`isEntropyConservativeFlux_shallowWaterECFlux`),
  `shallowWater_fom_entropy_conservation`, and dam-break / perturbation initial data.

Source correspondence: `sections/Experiments.tex` lines 25–58, 166–217. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2407_12627

open NumericalAnalysis.SummationByParts
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Inviscid Burgers Equation (`sec:burgers`) -/

/-- Entropy variable `η(u) = u` for the inviscid Burgers equation (`Experiments.tex`, line 40). -/
def burgersEntropyVar : (Fin 1 → ℝ) → Fin 1 → ℝ := id
theorem burgersEntropyVar_def : burgersEntropyVar = id := by rfl
@[simp] theorem burgersEntropyVar_apply (u : Fin 1 → ℝ) : burgersEntropyVar u = u := by rfl

/-- Differentiability of `burgersEntropy` at every state `u : Fin 1 → ℝ`. -/
theorem differentiableAt_burgersEntropy (u : Fin 1 → ℝ) : DifferentiableAt ℝ burgersEntropy u :=
  (hasFDerivAt_burgersEntropy u).differentiableAt

/-- Gradient identity `fderiv ℝ burgersEntropy u v = burgersEntropyVar u ⬝ᵥ v`. -/
theorem fderiv_burgersEntropy_apply (u v : Fin 1 → ℝ) :
    fderiv ℝ burgersEntropy u v = burgersEntropyVar u ⬝ᵥ v := fderiv_burgersEntropy u v

/-- Fréchet derivative of `burgersFlux` at `u : Fin 1 → ℝ`. -/
theorem hasFDerivAt_burgersFlux (u : Fin 1 → ℝ) :
    HasFDerivAt burgersFlux
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have h0 : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have hmul : HasFDerivAt (fun w : Fin 1 → ℝ ↦ (2⁻¹ : ℝ) * (w 0 * w 0)) ((u 0) • p0) u := by
    convert (h0.mul h0).const_mul (2⁻¹ : ℝ) using 1
    ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  change HasFDerivAt (fun w i ↦ burgersFlux w i) _ u
  rw [hasFDerivAt_pi]; intro _
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp only [burgersFlux_apply]; ring)

/-- Fréchet derivative of `burgersEntropyFlux` at `u : Fin 1 → ℝ`. -/
theorem hasFDerivAt_burgersEntropyFlux (u : Fin 1 → ℝ) :
    HasFDerivAt burgersEntropyFlux
      (((u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have h0 : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have hcube : HasFDerivAt (fun w : Fin 1 → ℝ ↦ (3⁻¹ : ℝ) * (w 0 * w 0 * w 0))
      (((u 0) ^ 2) • p0) u := by
    convert ((h0.mul h0).mul h0).const_mul (3⁻¹ : ℝ) using 1
    ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  exact hcube.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp only [burgersEntropyFlux_apply]; ring)

/-- Continuous entropy compatibility `η(u) ⬝ᵥ Df(u)[v] = DF(u)[v]` for Burgers' equation. -/
theorem burgers_entropy_compatibility (u v : Fin 1 → ℝ) :
    burgersEntropyVar u ⬝ᵥ fderiv ℝ burgersFlux u v = fderiv ℝ burgersEntropyFlux u v := by
  rw [(hasFDerivAt_burgersFlux u).fderiv, (hasFDerivAt_burgersEntropyFlux u).fderiv]
  simp [dotProduct, burgersEntropyVar_apply]; ring

/-- `burgersECFlux` is entropy conservative with `burgersEntropyVar` on `Set.univ`. -/
theorem isEntropyConservativeFlux_burgers :
    IsEntropyConservativeFlux Set.univ burgersFlux burgersEntropyFlux burgersEntropyVar
      burgersECFlux := by
  simpa only [burgersEntropyVar_def] using isEntropyConservativeFlux_burgersECFlux

/-- Strict convexity of `burgersEntropy` on `Set.univ`. -/
theorem strictConvexOn_burgersEntropy : StrictConvexOn ℝ Set.univ burgersEntropy := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hne : u 0 ≠ v 0 := fun h ↦ huv (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h)
  have hdiff : a • burgersEntropy u + b • burgersEntropy v - burgersEntropy (a • u + b • v) =
      (2⁻¹ : ℝ) * (a * b * (u 0 - v 0) ^ 2) := by
    simp only [burgersEntropy_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (a * ((u 0) ^ 2 / 2) + b * ((v 0) ^ 2 / 2)) * hab.symm
  have hpos : 0 < (2⁻¹ : ℝ) * (a * b * (u 0 - v 0) ^ 2) :=
    mul_pos (by norm_num) (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  linarith

/-- Discrete total entropy norm identity `S_h[u_h] = (1/2) ‖u_h‖_{Ω_h}²` for Burgers' equation
(`Experiments.tex`, line 36). -/
theorem burgersDiscreteTotalEntropy_eq_weightedNorm {N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i) (u : Fin 1 × Fin N → ℝ) :
    discreteTotalEntropy Δx burgersEntropy u =
      (2⁻¹ : ℝ) * Matrix.weightedNorm (omegaH 1 Δx) (WithLp.toLp 2 u) ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (posSemidef_omegaH 1 hΔx) (WithLp.toLp 2 u),
    EuclideanSpace.inner_eq_star_dotProduct]
  have hto : ((omegaH 1 Δx).toEuclideanLin (WithLp.toLp 2 u)).ofLp = omegaH 1 Δx *ᵥ u := rfl
  simp only [star_trivial, hto, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue,
    omegaH_mulVec_apply, discreteTotalEntropy_apply, burgersEntropy_apply, cellState_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Local Lax–Friedrichs interface dissipation matrix
`D_h(u) = \mathrm{diag}(\max(|u_{i+1}|, |u_i|))` (`Experiments.tex`, line 52). -/
def burgersLLFDiss {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ) :
    Matrix (Fin 1 × Fin N) (Fin 1 × Fin N) ℝ :=
  Matrix.diagonal (fun p : Fin 1 × Fin N ↦ max |cellState u (p.2 + 1) 0| |cellState u p.2 0|)
theorem burgersLLFDiss_def {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ) :
    burgersLLFDiss u = Matrix.diagonal
      (fun p : Fin 1 × Fin N ↦ max |cellState u (p.2 + 1) 0| |cellState u p.2 0|) := by rfl
@[simp] theorem burgersLLFDiss_apply {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ)
    (p q : Fin 1 × Fin N) :
    burgersLLFDiss u p q = if p = q then max |u (0, p.2 + 1)| |u (0, p.2)| else 0 := by
  simp only [burgersLLFDiss_def, Matrix.diagonal_apply, cellState_apply]
@[simp] theorem burgersLLFDiss_mulVec_apply {N : ℕ} [NeZero N] (u v : Fin 1 × Fin N → ℝ)
    (p : Fin 1 × Fin N) :
    (burgersLLFDiss u *ᵥ v) p = max |u (0, p.2 + 1)| |u (0, p.2)| * v p := by
  simp only [burgersLLFDiss_def, Matrix.mulVec_diagonal, cellState_apply]

/-- Symmetry of the Burgers LLF dissipation matrix. -/
theorem isSymm_burgersLLFDiss {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ) :
    (burgersLLFDiss u).IsSymm := burgersLLFDiss_def u ▸ Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of the Burgers LLF dissipation matrix `D_h(u)`. -/
theorem posSemidef_burgersLLFDiss {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ) :
    (burgersLLFDiss u).PosSemidef :=
  burgersLLFDiss_def u ▸ Matrix.PosSemidef.diagonal fun _ ↦ le_max_of_le_left (abs_nonneg _)

/-- Nonpositivity of the Burgers LLF dissipation rate `η_h(u)ᵀ Δ_v D_h(u) Δ_i η_h(u) ≤ 0`. -/
theorem burgersLLFDiss_entropy_production_nonpos {N : ℕ} [NeZero N] (u : Fin 1 × Fin N → ℝ) :
    gridEntropyVars burgersEntropyVar u ⬝ᵥ
      (deltaV 1 N *ᵥ (burgersLLFDiss u *ᵥ (deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar u))) ≤
        0 :=
  dissipative_entropy_production_nonpos (posSemidef_burgersLLFDiss u)
    (gridEntropyVars burgersEntropyVar u)

/-- Semi-discrete entropy stability of the Burgers FOM with `burgersECFlux` and
`burgersLLFDiss`. -/
theorem burgers_fom_entropy_stability {N : ℕ} [NeZero N] {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) {u : ℝ → Fin 1 × Fin N → ℝ} {u' : Fin 1 × Fin N → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t)
    (hfom : omegaH 1 Δx *ᵥ u' + deltaV 1 N *ᵥ gridFluxVec burgersECFlux (u t) =
      deltaV 1 N *ᵥ
        (burgersLLFDiss (u t) *ᵥ (deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar (u t)))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx burgersEntropy (u τ))
        (-(deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar (u t) ⬝ᵥ
          (burgersLLFDiss (u t) *ᵥ (deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar (u t))))) t ∧
      -(deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar (u t) ⬝ᵥ
        (burgersLLFDiss (u t) *ᵥ (deltaI 1 N *ᵥ gridEntropyVars burgersEntropyVar (u t)))) ≤ 0 :=
  fom_entropy_stability hΔx isEntropyConservativeFlux_burgers (posSemidef_burgersLLFDiss (u t)) hu
    (fun _ ↦ trivial) (fun _ ↦ differentiableAt_burgersEntropy _)
    (fun _ v ↦ fderiv_burgersEntropy_apply _ v) hfom

/-- Offset sine wave initial condition `u₀(x) = sin(2π x) + 1` (`Experiments.tex`, line 56). -/
noncomputable def burgersInitialCondition (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x) + 1
theorem burgersInitialCondition_def :
    burgersInitialCondition = fun x ↦ Real.sin (2 * Real.pi * x) + 1 := by rfl
@[simp] theorem burgersInitialCondition_apply (x : ℝ) :
    burgersInitialCondition x = Real.sin (2 * Real.pi * x) + 1 := by rfl

/-- Nonnegativity `0 ≤ u₀(x)` of `burgersInitialCondition`. -/
theorem burgersInitialCondition_nonneg (x : ℝ) : 0 ≤ burgersInitialCondition x := by
  rw [burgersInitialCondition_apply]; linarith [Real.neg_one_le_sin (2 * Real.pi * x)]

/-- `1`-periodicity `u₀(x + 1) = u₀(x)` on `Ω = T([0, 1])` (`Experiments.tex`, line 54). -/
theorem burgersInitialCondition_periodic (x : ℝ) :
    burgersInitialCondition (x + 1) = burgersInitialCondition x := by
  simp only [burgersInitialCondition_apply, mul_add, mul_one, Real.sin_add_two_pi]

/-! ### 2. One-Dimensional Shallow Water Equations (`sec:shallow`) -/

/-- Physical state domain `{u : Fin 2 → ℝ | 0 < u 0}` (`h > 0`) for the 1D shallow water
equations (`Experiments.tex`, lines 178–191). -/
def shallowWaterDomain : Set (Fin 2 → ℝ) := {u | 0 < u 0}
theorem shallowWaterDomain_def : shallowWaterDomain = {u : Fin 2 → ℝ | 0 < u 0} := by rfl
@[simp] theorem mem_shallowWaterDomain_iff (u : Fin 2 → ℝ) :
    u ∈ shallowWaterDomain ↔ 0 < u 0 := by rfl

/-- Openness of `shallowWaterDomain`. -/
theorem isOpen_shallowWaterDomain : IsOpen shallowWaterDomain :=
  isOpen_lt continuous_const (continuous_apply 0)

/-- Convexity of `shallowWaterDomain`. -/
theorem convex_shallowWaterDomain : Convex ℝ shallowWaterDomain := by
  intro u hu v hv a b ha hb hab
  rw [mem_shallowWaterDomain_iff] at hu hv ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)

/-- Physical flux `f(u) = [hu, (hu)² / h + (1/2) g h²]ᵀ` (`Experiments.tex`, eq. `eq:shallow`). -/
noncomputable def shallowWaterFlux (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, (u 1) ^ 2 / u 0 + (2⁻¹ : ℝ) * g * (u 0) ^ 2]
theorem shallowWaterFlux_def (g : ℝ) :
    shallowWaterFlux g = fun u ↦ ![u 1, (u 1) ^ 2 / u 0 + (2⁻¹ : ℝ) * g * (u 0) ^ 2] := by rfl
@[simp] theorem shallowWaterFlux_apply_zero (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterFlux g u 0 = u 1 := by rfl
@[simp] theorem shallowWaterFlux_apply_one (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterFlux g u 1 = (u 1) ^ 2 / u 0 + (2⁻¹ : ℝ) * g * (u 0) ^ 2 := by rfl

/-- Mathematical entropy `s(u) = (1/2) ((hu)² / h + g h²)` (`Experiments.tex`, line 180). -/
noncomputable def shallowWaterEntropy (g : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0 + g * (u 0) ^ 2)
theorem shallowWaterEntropy_def (g : ℝ) :
    shallowWaterEntropy g = fun u ↦ (2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0 + g * (u 0) ^ 2) := by rfl
@[simp] theorem shallowWaterEntropy_apply (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropy g u = (2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0 + g * (u 0) ^ 2) := by rfl

/-- Discrete total entropy formula `S_h[u_h] = ∑ i, Δx_i (h_i u_i² + g h_i²) / 2` where
`u_i = (hu)_i / h_i` (`Experiments.tex`, line 184). -/
theorem shallowWaterDiscreteTotalEntropy_eq {N : ℕ} (Δx : Fin N → ℝ) (g : ℝ)
    {u : Fin 2 × Fin N → ℝ} (hu : ∀ i : Fin N, cellState u i ∈ shallowWaterDomain) :
    discreteTotalEntropy Δx (shallowWaterEntropy g) u =
      ∑ i : Fin N, Δx i * ((u (0, i) * (u (1, i) / u (0, i)) ^ 2 + g * (u (0, i)) ^ 2) / 2) := by
  simp only [discreteTotalEntropy_apply, shallowWaterEntropy_apply, cellState_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : u (0, i) ≠ 0 := by
    simpa [cellState_apply] using ((mem_shallowWaterDomain_iff _).mp (hu i)).ne'
  field_simp

/-- Mathematical entropy flux `F(u) = (hu / h) ((1/2) ((hu)² / h) + g h²)` for shallow water. -/
noncomputable def shallowWaterEntropyFlux (g : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (u 1 / u 0) * ((2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0) + g * (u 0) ^ 2)
theorem shallowWaterEntropyFlux_def (g : ℝ) :
    shallowWaterEntropyFlux g =
      fun u ↦ (u 1 / u 0) * ((2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0) + g * (u 0) ^ 2) := by rfl
@[simp] theorem shallowWaterEntropyFlux_apply (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyFlux g u =
      (u 1 / u 0) * ((2⁻¹ : ℝ) * ((u 1) ^ 2 / u 0) + g * (u 0) ^ 2) := by rfl

/-- Shallow water entropy variables `η(u) = [g h - (1/2)(hu / h)², hu / h]ᵀ`
(`Experiments.tex`, lines 188–190). -/
noncomputable def shallowWaterEntropyVar (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![g * u 0 - (2⁻¹ : ℝ) * (u 1 / u 0) ^ 2, u 1 / u 0]
theorem shallowWaterEntropyVar_def (g : ℝ) :
    shallowWaterEntropyVar g =
      fun u ↦ ![g * u 0 - (2⁻¹ : ℝ) * (u 1 / u 0) ^ 2, u 1 / u 0] := by rfl
@[simp] theorem shallowWaterEntropyVar_apply_zero (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyVar g u 0 = g * u 0 - (2⁻¹ : ℝ) * (u 1 / u 0) ^ 2 := by rfl
@[simp] theorem shallowWaterEntropyVar_apply_one (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyVar g u 1 = u 1 / u 0 := by rfl

private theorem hasFDerivAt_div2 {f g : (Fin 2 → ℝ) → ℝ} {f' g' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {u : Fin 2 → ℝ} (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hg0 : g u ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((f u * -(g u ^ 2)⁻¹) • g' + (g u)⁻¹ • f') u := by
  have hmul := hf.mul ((hasDerivAt_inv hg0).comp_hasFDerivAt u hg)
  rw [smul_smul] at hmul
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ div_eq_mul_inv (f w) (g w))

private noncomputable def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private noncomputable def coordCLM2 : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ i : Fin 2, w i • proj2 i
      map_add' := fun w₁ w₂ ↦ by ext v; simp [Fin.sum_univ_two, add_mul]; ring
      map_smul' := fun c w ↦ by ext v; simp [Fin.sum_univ_two, mul_assoc] }

private theorem coordCLM2_apply (w v : Fin 2 → ℝ) : coordCLM2 w v = w ⬝ᵥ v := by
  simp [coordCLM2, proj2, dotProduct, Fin.sum_univ_two]

/-- Fréchet derivative of `shallowWaterEntropy g` on `shallowWaterDomain`. -/
theorem hasFDerivAt_shallowWaterEntropy {g : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain) :
    HasFDerivAt (shallowWaterEntropy g)
      (∑ i : Fin 2,
        shallowWaterEntropyVar g u i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) u := by
  have hu0 : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  have hs : HasFDerivAt (shallowWaterEntropy g) _ u :=
    (((hasFDerivAt_div2 ((proj2 1).hasFDerivAt.mul (proj2 1).hasFDerivAt)
      (proj2 0).hasFDerivAt hu0).add
      (((proj2 0).hasFDerivAt.mul (proj2 0).hasFDerivAt).const_mul g)).const_mul
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp only [shallowWaterEntropy_apply, Pi.add_apply, Pi.mul_apply, sq]; rfl)
  convert hs using 1
  ext v
  simp only [Fin.sum_univ_two, Fin.isValue, shallowWaterEntropyVar_apply_zero,
    shallowWaterEntropyVar_apply_one, add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, proj2]
  simp_rw [inv_eq_one_div]; field_simp; ring

/-- Differentiability of `shallowWaterEntropy g` on `shallowWaterDomain`. -/
theorem differentiableAt_shallowWaterEntropy {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) : DifferentiableAt ℝ (shallowWaterEntropy g) u :=
  (hasFDerivAt_shallowWaterEntropy hu).differentiableAt

/-- Directional derivative identity
`fderiv ℝ (shallowWaterEntropy g) u v = shallowWaterEntropyVar g u ⬝ᵥ v`. -/
theorem fderiv_shallowWaterEntropy_apply {g : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain)
    (v : Fin 2 → ℝ) :
    fderiv ℝ (shallowWaterEntropy g) u v = shallowWaterEntropyVar g u ⬝ᵥ v := by
  rw [(hasFDerivAt_shallowWaterEntropy hu).fderiv]; simp [dotProduct, Fin.sum_univ_two]

/-- Continuous entropy compatibility `η(u) ⬝ᵥ Df(u)[v] = DF(u)[v]` on `shallowWaterDomain`. -/
theorem shallowWater_entropy_compatibility {g : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain)
    (v : Fin 2 → ℝ) :
    shallowWaterEntropyVar g u ⬝ᵥ fderiv ℝ (shallowWaterFlux g) u v =
      fderiv ℝ (shallowWaterEntropyFlux g) u v := by
  have hu0 : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  have h0 := (proj2 0).hasFDerivAt (x := u)
  have h1 := (proj2 1).hasFDerivAt (x := u)
  have hvel := hasFDerivAt_div2 h1 h0 hu0
  have hmom := (hasFDerivAt_div2 (h1.mul h1) h0 hu0).add ((h0.mul h0).const_mul ((2⁻¹ : ℝ) * g))
  have hflux : HasFDerivAt (shallowWaterFlux g)
      (ContinuousLinearMap.pi
        ![proj2 1, ((u 1 * u 1 * -(u 0 ^ 2)⁻¹) • proj2 0 +
            (u 0)⁻¹ • (u 1 • proj2 1 + u 1 • proj2 1)) +
          ((2⁻¹ : ℝ) * g) • (u 0 • proj2 0 + u 0 • proj2 0)]) u := by
    change HasFDerivAt (fun w i ↦ shallowWaterFlux g w i) _ u
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp only [Fin.zero_eta, shallowWaterFlux_apply_zero]; rfl)
    · refine (hmom.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp only [Fin.mk_one, shallowWaterFlux_apply_one, Pi.add_apply, Pi.mul_apply, sq]; rfl)
        ).congr_fderiv (by ext w; simp [proj2])
  have hF : HasFDerivAt (shallowWaterEntropyFlux g) _ u :=
    (hvel.mul (((hasFDerivAt_div2 (h1.mul h1) h0 hu0).const_mul (2⁻¹ : ℝ)).add
      ((h0.mul h0).const_mul g))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp only [shallowWaterEntropyFlux_apply, Pi.mul_apply, Pi.add_apply, sq]; rfl)
  rw [hflux.fderiv, hF.fderiv]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, ContinuousLinearMap.coe_pi',
    Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, FunLike.coe_smul, Pi.smul_apply,
    Pi.mul_apply, Pi.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    shallowWaterEntropyVar_apply_zero, shallowWaterEntropyVar_apply_one, proj2]
  simp_rw [inv_eq_one_div]; field_simp; ring

/-- Closed-form Tadmor flux potential `ψ(u) = (1/2) g h (hu)` for the shallow water equations. -/
theorem fluxPotential_shallowWater (g : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain) :
    fluxPotential (shallowWaterFlux g) (shallowWaterEntropyFlux g) (shallowWaterEntropyVar g) u =
      (2⁻¹ : ℝ) * g * u 0 * u 1 := by
  have h0 : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  rw [fluxPotential_apply]
  simp only [dotProduct, Fin.sum_univ_two, shallowWaterEntropyVar_apply_zero,
    shallowWaterEntropyVar_apply_one, shallowWaterFlux_apply_zero, shallowWaterFlux_apply_one,
    shallowWaterEntropyFlux_apply]
  field_simp; ring

/-! ### 3. Shallow Water Entropy Hessian, Convexity, and Inverse Bijection -/

/-- Hessian matrix `∂η/∂u = ∂²s/∂u²` of `shallowWaterEntropy g`. -/
noncomputable def shallowWaterEntropyHessian (g : ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![g + (u 1) ^ 2 / (u 0) ^ 3, -(u 1) / (u 0) ^ 2], ![-(u 1) / (u 0) ^ 2, (u 0)⁻¹]]
theorem shallowWaterEntropyHessian_def (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u =
      ![![g + (u 1) ^ 2 / (u 0) ^ 3, -(u 1) / (u 0) ^ 2], ![-(u 1) / (u 0) ^ 2, (u 0)⁻¹]] := by
  rfl
@[simp] theorem shallowWaterEntropyHessian_apply_zero_zero (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u 0 0 = g + (u 1) ^ 2 / (u 0) ^ 3 := by rfl
@[simp] theorem shallowWaterEntropyHessian_apply_zero_one (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u 0 1 = -(u 1) / (u 0) ^ 2 := by rfl
@[simp] theorem shallowWaterEntropyHessian_apply_one_zero (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u 1 0 = -(u 1) / (u 0) ^ 2 := by rfl
@[simp] theorem shallowWaterEntropyHessian_apply_one_one (g : ℝ) (u : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u 1 1 = (u 0)⁻¹ := by rfl

/-- Symmetry of `shallowWaterEntropyHessian g u`. -/
theorem isSymm_shallowWaterEntropyHessian (g : ℝ) (u : Fin 2 → ℝ) :
    (shallowWaterEntropyHessian g u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Positive definiteness of `shallowWaterEntropyHessian g u` for `0 < g` and
`u ∈ shallowWaterDomain`. -/
theorem posDef_shallowWaterEntropyHessian {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) : (shallowWaterEntropyHessian g u).PosDef := by
  have hu0 : 0 < u 0 := (mem_shallowWaterDomain_iff u).mp hu
  have hu0_ne : u 0 ≠ 0 := hu0.ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_shallowWaterEntropyHessian g u) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (shallowWaterEntropyHessian g u *ᵥ x) =
      g * (x 0) ^ 2 + (u 0)⁻¹ * (u 1 / u 0 * x 0 - x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      shallowWaterEntropyHessian_apply_zero_zero, shallowWaterEntropyHessian_apply_zero_one,
      shallowWaterEntropyHessian_apply_one_zero, shallowWaterEntropyHessian_apply_one_one]
    simp_rw [inv_eq_one_div]; field_simp; ring
  rw [hquad]
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx0]; simpa using mul_pos (inv_pos.mpr hu0) (sq_pos_of_ne_zero hx1)
  · exact add_pos_of_pos_of_nonneg (mul_pos hg (sq_pos_of_ne_zero hx0))
      (mul_nonneg (inv_nonneg.mpr hu0.le) (sq_nonneg _))

/-- Fréchet derivative of `shallowWaterEntropyVar g` on `shallowWaterDomain`. -/
theorem hasFDerivAt_shallowWaterEntropyVar {g : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain) :
    HasFDerivAt (shallowWaterEntropyVar g)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (shallowWaterEntropyHessian g u))) u := by
  have hu0 : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  have h0 := (proj2 0).hasFDerivAt (x := u)
  have h1 := (proj2 1).hasFDerivAt (x := u)
  have hvel := hasFDerivAt_div2 h1 h0 hu0
  have hη0 := (h0.const_mul g).sub ((hvel.mul hvel).const_mul (2⁻¹ : ℝ))
  let D1 : (Fin 2 → ℝ) →L[ℝ] ℝ := (u 1 * -(u 0 ^ 2)⁻¹) • proj2 0 + (u 0)⁻¹ • proj2 1
  let D0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    g • proj2 0 - (2⁻¹ : ℝ) • ((u 1 / u 0) • D1 + (u 1 / u 0) • D1)
  have h0c : HasFDerivAt (fun w ↦ shallowWaterEntropyVar g w 0) D0 u :=
    hη0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [shallowWaterEntropyVar_apply_zero, Pi.sub_apply, Pi.mul_apply, sq]; rfl)
  have h1c : HasFDerivAt (fun w ↦ shallowWaterEntropyVar g w 1) D1 u :=
    hvel.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ shallowWaterEntropyVar_apply_one g w)
  have hpi : HasFDerivAt (shallowWaterEntropyVar g) (ContinuousLinearMap.pi ![D0, D1]) u :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0c; exact h1c]
  refine hpi.congr_fderiv ?_; ext v i; fin_cases i
  · simp only [Fin.zero_eta, ContinuousLinearMap.coe_pi', Matrix.cons_val_zero, sub_apply,
      FunLike.coe_smul, add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, shallowWaterEntropyHessian_apply_zero_zero,
      shallowWaterEntropyHessian_apply_zero_one, D0, D1, proj2]
    simp_rw [inv_eq_one_div]; field_simp; ring
  · simp only [Fin.mk_one, ContinuousLinearMap.coe_pi', Matrix.cons_val_one,
      Matrix.cons_val_zero, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      shallowWaterEntropyHessian_apply_one_zero, shallowWaterEntropyHessian_apply_one_one,
      D1, proj2]
    simp_rw [inv_eq_one_div]; field_simp

/-- Matrix-vector identity `H(u) *ᵥ v = Dη(u)[v]` on `shallowWaterDomain`. -/
theorem fderiv_shallowWaterEntropyVar_apply {g : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ shallowWaterDomain)
    (v : Fin 2 → ℝ) :
    shallowWaterEntropyHessian g u *ᵥ v = fderiv ℝ (shallowWaterEntropyVar g) u v := by
  rw [(hasFDerivAt_shallowWaterEntropyVar hu).fderiv]; rfl

private theorem hasFDerivAt_fderiv_shallowWaterEntropy {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) :
    HasFDerivAt (fderiv ℝ (shallowWaterEntropy g)) (coordCLM2.comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (shallowWaterEntropyHessian g u)))) u := by
  have hev : fderiv ℝ (shallowWaterEntropy g) =ᶠ[nhds u]
      fun w ↦ coordCLM2 (shallowWaterEntropyVar g w) := by
    filter_upwards [isOpen_shallowWaterDomain.mem_nhds hu] with w hw
    rw [(hasFDerivAt_shallowWaterEntropy hw).fderiv]
    ext v; simp [coordCLM2_apply, dotProduct, Fin.sum_univ_two]
  exact (coordCLM2.hasFDerivAt.comp u
    (hasFDerivAt_shallowWaterEntropyVar hu)).congr_of_eventuallyEq hev

/-- Second Fréchet derivative bilinear form of `shallowWaterEntropy g` on `shallowWaterDomain`. -/
theorem fderiv_fderiv_shallowWaterEntropy_apply {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) (v₁ v₂ : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (shallowWaterEntropy g)) u v₁ v₂ =
      v₁ ⬝ᵥ (shallowWaterEntropyHessian g u *ᵥ v₂) := by
  rw [(hasFDerivAt_fderiv_shallowWaterEntropy hu).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, coordCLM2_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_shallowWaterEntropyHessian g u).eq, dotProduct_comm]

/-- Second iterated Fréchet derivative of `shallowWaterEntropy g` via
`shallowWaterEntropyHessian g u`. -/
theorem iteratedFDeriv_two_shallowWaterEntropy_apply {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) (v₁ v₂ : Fin 2 → ℝ) :
    iteratedFDeriv ℝ 2 (shallowWaterEntropy g) u ![v₁, v₂] =
      v₁ ⬝ᵥ (shallowWaterEntropyHessian g u *ᵥ v₂) := by
  rw [iteratedFDeriv_two_apply]; exact fderiv_fderiv_shallowWaterEntropy_apply hu v₁ v₂

/-- Entrywise equality of `shallowWaterEntropyHessian g u` with the second Fréchet derivative
matrix of `shallowWaterEntropy g`. -/
theorem shallowWaterEntropyHessian_eq_fderiv_fderiv {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) (i j : Fin 2) :
    shallowWaterEntropyHessian g u i j =
      fderiv ℝ (fderiv ℝ (shallowWaterEntropy g)) u (Pi.single i 1) (Pi.single j 1) := by
  rw [fderiv_fderiv_shallowWaterEntropy_apply hu]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Matrix.mulVec]

/-- Entrywise equality of `shallowWaterEntropyHessian g u` with `iteratedFDeriv ℝ 2` of
`shallowWaterEntropy g`. -/
theorem shallowWaterEntropyHessian_eq_iteratedFDeriv_two {g : ℝ} {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) (i j : Fin 2) :
    shallowWaterEntropyHessian g u i j =
      iteratedFDeriv ℝ 2 (shallowWaterEntropy g) u ![Pi.single i 1, Pi.single j 1] := by
  rw [iteratedFDeriv_two_shallowWaterEntropy_apply hu]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Matrix.mulVec]

/-- Strict convexity of `shallowWaterEntropy g` on `shallowWaterDomain` for `0 < g`. -/
theorem strictConvexOn_shallowWaterEntropy {g : ℝ} (hg : 0 < g) :
    StrictConvexOn ℝ shallowWaterDomain (shallowWaterEntropy g) := by
  refine ⟨convex_shallowWaterDomain, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hu0 : 0 < u 0 := (mem_shallowWaterDomain_iff u).mp hu
  have hv0 : 0 < v 0 := (mem_shallowWaterDomain_iff v).mp hv
  have hc0 : 0 < a * u 0 + b * v 0 :=
    (mem_shallowWaterDomain_iff _).mp (convex_shallowWaterDomain hu hv ha.le hb.le hab)
  have hu0_ne := hu0.ne'; have hv0_ne := hv0.ne'; have hc0_ne := hc0.ne'
  have h1 : a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
      a * b * (u 0 - v 0) ^ 2 := by
    linear_combination (a * (u 0) ^ 2 + b * (v 0) ^ 2) * hab.symm
  have h2 : a * ((u 1) ^ 2 / u 0) + b * ((v 1) ^ 2 / v 0) -
      (a * u 1 + b * v 1) ^ 2 / (a * u 0 + b * v 0) =
      a * b * (u 1 * v 0 - v 1 * u 0) ^ 2 / (u 0 * v 0 * (a * u 0 + b * v 0)) := by
    field_simp; ring
  have hdiff : a • shallowWaterEntropy g u + b • shallowWaterEntropy g v -
      shallowWaterEntropy g (a • u + b • v) = (2⁻¹ : ℝ) * (a * b * g * (u 0 - v 0) ^ 2 +
        a * b * (u 1 * v 0 - v 1 * u 0) ^ 2 / (u 0 * v 0 * (a * u 0 + b * v 0))) := by
    simp only [shallowWaterEntropy_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ : ℝ) * g * h1 + (2⁻¹ : ℝ) * h2
  have hden : 0 < u 0 * v 0 * (a * u 0 + b * v 0) := mul_pos (mul_pos hu0 hv0) hc0
  have hpos : 0 < (2⁻¹ : ℝ) * (a * b * g * (u 0 - v 0) ^ 2 +
      a * b * (u 1 * v 0 - v 1 * u 0) ^ 2 / (u 0 * v 0 * (a * u 0 + b * v 0))) := by
    by_cases h0eq : u 0 = v 0
    · have h1ne : u 1 ≠ v 1 := fun h1eq ↦ huv (funext fun i ↦ by fin_cases i <;> assumption)
      have hdet : u 1 * v 0 - v 1 * u 0 ≠ 0 := by
        rw [← h0eq, ← sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr h1ne) hu0_ne
      exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (by positivity)
        (div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hdet)) hden))
    · have hsub : u 0 - v 0 ≠ 0 := sub_ne_zero.mpr h0eq
      positivity
  linarith

/-- Inverse map `u(η) = ((2 η₀ + η₁²) / (2 g)) [1, η₁]ᵀ` (`Experiments.tex`, lines 194–196). -/
noncomputable def shallowWaterInverse (g : ℝ) (η : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((2 * η 0 + (η 1) ^ 2) / (2 * g)) • ![1, η 1]
theorem shallowWaterInverse_def (g : ℝ) :
    shallowWaterInverse g = fun η ↦ ((2 * η 0 + (η 1) ^ 2) / (2 * g)) • ![1, η 1] := by rfl
@[simp] theorem shallowWaterInverse_apply_zero (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverse g η 0 = (2 * η 0 + (η 1) ^ 2) / (2 * g) := by
  simp [shallowWaterInverse_def]
@[simp] theorem shallowWaterInverse_apply_one (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverse g η 1 = ((2 * η 0 + (η 1) ^ 2) / (2 * g)) * η 1 := by rfl

/-- Entropy-variable domain `{η : Fin 2 → ℝ | 0 < (2 η₀ + η₁²) / (2 g)}` corresponding to
`shallowWaterDomain`. -/
def shallowWaterInverseDomain (g : ℝ) : Set (Fin 2 → ℝ) :=
  {η | 0 < (2 * η 0 + (η 1) ^ 2) / (2 * g)}
theorem shallowWaterInverseDomain_def (g : ℝ) :
    shallowWaterInverseDomain g = {η : Fin 2 → ℝ | 0 < (2 * η 0 + (η 1) ^ 2) / (2 * g)} := by rfl
@[simp] theorem mem_shallowWaterInverseDomain_iff (g : ℝ) (η : Fin 2 → ℝ) :
    η ∈ shallowWaterInverseDomain g ↔ 0 < (2 * η 0 + (η 1) ^ 2) / (2 * g) := by rfl

/-- `shallowWaterInverse g` maps `shallowWaterInverseDomain g` into `shallowWaterDomain`. -/
theorem shallowWaterInverse_mem_domain {g : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ shallowWaterInverseDomain g) : shallowWaterInverse g η ∈ shallowWaterDomain := by
  simpa only [mem_shallowWaterDomain_iff, shallowWaterInverse_apply_zero,
    mem_shallowWaterInverseDomain_iff] using hη

/-- `shallowWaterEntropyVar g` maps `shallowWaterDomain` into `shallowWaterInverseDomain g`. -/
theorem shallowWaterEntropyVar_mem_inverseDomain {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) : shallowWaterEntropyVar g u ∈ shallowWaterInverseDomain g := by
  have hu0 : 0 < u 0 := (mem_shallowWaterDomain_iff u).mp hu; have hg_ne : g ≠ 0 := hg.ne'
  rw [mem_shallowWaterInverseDomain_iff, shallowWaterEntropyVar_apply_zero,
    shallowWaterEntropyVar_apply_one]
  rwa [show (2 * (g * u 0 - (2⁻¹ : ℝ) * (u 1 / u 0) ^ 2) + (u 1 / u 0) ^ 2) / (2 * g) = u 0 by
    field_simp; ring]

/-- Left-inverse identity `u(η(u)) = u` on `shallowWaterDomain` for `0 < g`. -/
theorem shallowWaterInverse_shallowWaterEntropyVar {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) : shallowWaterInverse g (shallowWaterEntropyVar g u) = u := by
  have hu0_ne : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  have hg_ne : g ≠ 0 := hg.ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, shallowWaterInverse_apply_zero, shallowWaterEntropyVar_apply_zero,
      shallowWaterEntropyVar_apply_one]; field_simp; ring
  · simp only [Fin.mk_one, shallowWaterInverse_apply_one, shallowWaterEntropyVar_apply_zero,
      shallowWaterEntropyVar_apply_one]; field_simp; ring

/-- Right-inverse identity `η(u(η)) = η` on `shallowWaterInverseDomain g` for `0 < g`. -/
theorem shallowWaterEntropyVar_shallowWaterInverse {g : ℝ} (hg : 0 < g) {η : Fin 2 → ℝ}
    (hη : η ∈ shallowWaterInverseDomain g) :
    shallowWaterEntropyVar g (shallowWaterInverse g η) = η := by
  have hh_ne : (2 * η 0 + (η 1) ^ 2) / (2 * g) ≠ 0 :=
    ((mem_shallowWaterInverseDomain_iff g η).mp hη).ne'
  have hnum_ne : 2 * η 0 + (η 1) ^ 2 ≠ 0 := fun h ↦ by simp [h] at hh_ne
  have hg_ne : g ≠ 0 := hg.ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, shallowWaterEntropyVar_apply_zero, shallowWaterInverse_apply_zero,
      shallowWaterInverse_apply_one]; field_simp; ring
  · simp only [Fin.mk_one, shallowWaterEntropyVar_apply_one, shallowWaterInverse_apply_zero,
      shallowWaterInverse_apply_one]; field_simp

/-- Injectivity of `shallowWaterEntropyVar g` on `shallowWaterDomain` for `0 < g`. -/
theorem injOn_shallowWaterEntropyVar {g : ℝ} (hg : 0 < g) :
    Set.InjOn (shallowWaterEntropyVar g) shallowWaterDomain := fun u₁ hu₁ u₂ hu₂ heq ↦ by
  rw [← shallowWaterInverse_shallowWaterEntropyVar hg hu₁, heq,
    shallowWaterInverse_shallowWaterEntropyVar hg hu₂]

/-- Jacobian matrix `∂u/∂η` of `shallowWaterInverse g` at `η`. -/
noncomputable def shallowWaterInverseJacobian (g : ℝ) (η : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![g⁻¹, η 1 / g], ![η 1 / g, (2 * η 0 + (η 1) ^ 2) / (2 * g) + (η 1) ^ 2 / g]]
theorem shallowWaterInverseJacobian_def (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverseJacobian g η =
      ![![g⁻¹, η 1 / g], ![η 1 / g, (2 * η 0 + (η 1) ^ 2) / (2 * g) + (η 1) ^ 2 / g]] := by rfl
@[simp] theorem shallowWaterInverseJacobian_apply_zero_zero (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverseJacobian g η 0 0 = g⁻¹ := by rfl
@[simp] theorem shallowWaterInverseJacobian_apply_zero_one (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverseJacobian g η 0 1 = η 1 / g := by rfl
@[simp] theorem shallowWaterInverseJacobian_apply_one_zero (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverseJacobian g η 1 0 = η 1 / g := by rfl
@[simp] theorem shallowWaterInverseJacobian_apply_one_one (g : ℝ) (η : Fin 2 → ℝ) :
    shallowWaterInverseJacobian g η 1 1 =
      (2 * η 0 + (η 1) ^ 2) / (2 * g) + (η 1) ^ 2 / g := by rfl

/-- Fréchet derivative of `shallowWaterInverse g` at any `η : Fin 2 → ℝ`. -/
theorem hasFDerivAt_shallowWaterInverse {g : ℝ} (hg : 0 < g) (η : Fin 2 → ℝ) :
    HasFDerivAt (shallowWaterInverse g)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (shallowWaterInverseJacobian g η))) η := by
  have hg_ne : g ≠ 0 := hg.ne'
  have h0 := (proj2 0).hasFDerivAt (x := η)
  have h1 := (proj2 1).hasFDerivAt (x := η)
  have hh := ((h0.const_mul 2).add (h1.mul h1)).const_mul (2 * g)⁻¹
  let D0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (2 * g)⁻¹ • ((2 : ℝ) • proj2 0 + (η 1 • proj2 1 + η 1 • proj2 1))
  let D1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ((2 * g)⁻¹ * (2 * η 0 + η 1 * η 1)) • proj2 1 + η 1 • D0
  have h0c : HasFDerivAt (fun w ↦ shallowWaterInverse g w 0) D0 η := by
    refine hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [shallowWaterInverse_apply_zero, proj2]; ring
  have h1c : HasFDerivAt (fun w ↦ shallowWaterInverse g w 1) D1 η := by
    refine ((hh.mul h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv (by ext v; simp [D1, D0, proj2])
    simp only [shallowWaterInverse_apply_one, Pi.add_apply, Pi.mul_apply, sq, proj2,
      ContinuousLinearMap.proj_apply]; ring
  have hpi : HasFDerivAt (shallowWaterInverse g) (ContinuousLinearMap.pi ![D0, D1]) η :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0c; exact h1c]
  refine hpi.congr_fderiv ?_; ext v i; fin_cases i
  · simp only [Fin.zero_eta, ContinuousLinearMap.coe_pi', Matrix.cons_val_zero,
      FunLike.coe_smul, add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, shallowWaterInverseJacobian_apply_zero_zero,
      shallowWaterInverseJacobian_apply_zero_one, D0, proj2]
    field_simp; ring
  · simp only [Fin.mk_one, ContinuousLinearMap.coe_pi', Matrix.cons_val_one,
      Matrix.cons_val_zero, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      shallowWaterInverseJacobian_apply_one_zero, shallowWaterInverseJacobian_apply_one_one,
      D1, D0, proj2]
    field_simp; ring

/-- The Jacobian of `shallowWaterInverse g` at `η(u)` is the matrix inverse of
`shallowWaterEntropyHessian g u` for `0 < g` and `u ∈ shallowWaterDomain`. -/
theorem shallowWaterInverseJacobian_mul_hessian {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) :
    shallowWaterInverseJacobian g (shallowWaterEntropyVar g u) *
        shallowWaterEntropyHessian g u = 1 := by
  have hu0_ne : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  have hg_ne : g ≠ 0 := hg.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      shallowWaterInverseJacobian_apply_zero_zero, shallowWaterInverseJacobian_apply_zero_one,
      shallowWaterInverseJacobian_apply_one_zero, shallowWaterInverseJacobian_apply_one_one,
      shallowWaterEntropyHessian_apply_zero_zero, shallowWaterEntropyHessian_apply_zero_one,
      shallowWaterEntropyHessian_apply_one_zero, shallowWaterEntropyHessian_apply_one_one,
      shallowWaterEntropyVar_apply_zero, shallowWaterEntropyVar_apply_one,
      Matrix.one_apply, ↓reduceIte, Fin.reduceEq] <;>
    · simp_rw [inv_eq_one_div]; field_simp; ring

/-- Right-inverse matrix identity `H(u) * (∂u/∂η)(η(u)) = 1`. -/
theorem hessian_mul_shallowWaterInverseJacobian {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ}
    (hu : u ∈ shallowWaterDomain) :
    shallowWaterEntropyHessian g u *
        shallowWaterInverseJacobian g (shallowWaterEntropyVar g u) = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2))).mp
    (shallowWaterInverseJacobian_mul_hessian hg hu)

/-! ### 4. Shallow Water Entropy-Conservative Flux and Initial Data -/

/-- Shallow water two-point entropy-conservative numerical flux (`Experiments.tex`, line 201). -/
noncomputable def shallowWaterECFlux (g : ℝ) (uL uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let hBar := (uL 0 + uR 0) / 2
  let vBar := (uL 1 / uL 0 + uR 1 / uR 0) / 2
  let hSqBar := ((uL 0) ^ 2 + (uR 0) ^ 2) / 2
  ![hBar * vBar, hBar * vBar ^ 2 + (2⁻¹ : ℝ) * g * hSqBar]
theorem shallowWaterECFlux_def (g : ℝ) :
    shallowWaterECFlux g = fun uL uR ↦
      let hBar := (uL 0 + uR 0) / 2
      let vBar := (uL 1 / uL 0 + uR 1 / uR 0) / 2
      let hSqBar := ((uL 0) ^ 2 + (uR 0) ^ 2) / 2
      ![hBar * vBar, hBar * vBar ^ 2 + (2⁻¹ : ℝ) * g * hSqBar] := by rfl
@[simp] theorem shallowWaterECFlux_apply_zero (g : ℝ) (uL uR : Fin 2 → ℝ) :
    shallowWaterECFlux g uL uR 0 = ((uL 0 + uR 0) / 2) * ((uL 1 / uL 0 + uR 1 / uR 0) / 2) := by
  rfl
@[simp] theorem shallowWaterECFlux_apply_one (g : ℝ) (uL uR : Fin 2 → ℝ) :
    shallowWaterECFlux g uL uR 1 =
      ((uL 0 + uR 0) / 2) * ((uL 1 / uL 0 + uR 1 / uR 0) / 2) ^ 2 +
        (2⁻¹ : ℝ) * g * (((uL 0) ^ 2 + (uR 0) ^ 2) / 2) := by rfl

/-- Consistency of `shallowWaterECFlux g` with `shallowWaterFlux g` on `shallowWaterDomain`. -/
theorem isConsistentFlux_shallowWaterECFlux (g : ℝ) :
    IsConsistentFlux shallowWaterDomain (shallowWaterFlux g) (shallowWaterECFlux g) := by
  intro u hu; have hu0_ne : u 0 ≠ 0 := ((mem_shallowWaterDomain_iff u).mp hu).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, shallowWaterECFlux_apply_zero, shallowWaterFlux_apply_zero]
    field_simp; ring
  · simp only [Fin.mk_one, shallowWaterECFlux_apply_one, shallowWaterFlux_apply_one]
    field_simp; ring

/-- Symmetry of `shallowWaterECFlux g` on `shallowWaterDomain`. -/
theorem isSymmetricFlux_shallowWaterECFlux (g : ℝ) :
    IsSymmetricFlux shallowWaterDomain (shallowWaterECFlux g) := fun uL _ uR _ ↦ by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, shallowWaterECFlux_apply_zero,
      shallowWaterECFlux_apply_one, add_comm (uL 0) (uR 0), add_comm (uL 1 / uL 0) (uR 1 / uR 0),
      add_comm ((uL 0) ^ 2) ((uR 0) ^ 2)]

/-- Tadmor entropy conservation of `shallowWaterECFlux g` on `shallowWaterDomain`. -/
theorem isEntropyConservativeFlux_shallowWaterECFlux (g : ℝ) :
    IsEntropyConservativeFlux shallowWaterDomain (shallowWaterFlux g)
      (shallowWaterEntropyFlux g) (shallowWaterEntropyVar g) (shallowWaterECFlux g) := by
  refine ⟨isConsistentFlux_shallowWaterECFlux g, isSymmetricFlux_shallowWaterECFlux g, ?_⟩
  intro uL huL uR huR
  have hL0 : uL 0 ≠ 0 := ((mem_shallowWaterDomain_iff uL).mp huL).ne'
  have hR0 : uR 0 ≠ 0 := ((mem_shallowWaterDomain_iff uR).mp huR).ne'
  rw [fluxPotential_shallowWater g huL, fluxPotential_shallowWater g huR]
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, shallowWaterEntropyVar_apply_zero,
    shallowWaterEntropyVar_apply_one, shallowWaterECFlux_apply_zero, shallowWaterECFlux_apply_one]
  field_simp; ring

/-- Exact semi-discrete entropy conservation `d/dt S_h[u_h] = 0` for the dissipation-free
shallow water FOM (`Experiments.tex`, lines 167–203). -/
theorem shallowWater_fom_entropy_conservation {N : ℕ} [NeZero N] {Δx : Fin N → ℝ} {g : ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) {u : ℝ → Fin 2 × Fin N → ℝ} {u' : Fin 2 × Fin N → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hmem : ∀ i : Fin N, cellState (u t) i ∈ shallowWaterDomain)
    (hfom : omegaH 2 Δx *ᵥ u' + deltaV 2 N *ᵥ gridFluxVec (shallowWaterECFlux g) (u t) = 0) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx (shallowWaterEntropy g) (u τ)) 0 t :=
  fom_entropy_conservation hΔx (isEntropyConservativeFlux_shallowWaterECFlux g) hu hmem
    (fun i ↦ differentiableAt_shallowWaterEntropy (hmem i))
    (fun i v ↦ fderiv_shallowWaterEntropy_apply (hmem i) v) hfom

/-- Dam-break initial water height `h₀(x) = 1.5` for `|x| < 0.2`, `1` for `|x| ≥ 0.2`. -/
noncomputable def damBreakInitialHeight (x : ℝ) : ℝ :=
  if |x| < (5⁻¹ : ℝ) then (3 / 2 : ℝ) else 1
theorem damBreakInitialHeight_def :
    damBreakInitialHeight = fun x ↦ if |x| < (5⁻¹ : ℝ) then (3 / 2 : ℝ) else 1 := by rfl
@[simp] theorem damBreakInitialHeight_apply (x : ℝ) :
    damBreakInitialHeight x = if |x| < (5⁻¹ : ℝ) then (3 / 2 : ℝ) else 1 := by rfl

/-- Dam-break initial conserved state `[h₀(x), 0]ᵀ` (`Experiments.tex`, lines 208–212). -/
noncomputable def damBreakInitialState (x : ℝ) : Fin 2 → ℝ := ![damBreakInitialHeight x, 0]
theorem damBreakInitialState_def :
    damBreakInitialState = fun x ↦ ![damBreakInitialHeight x, 0] := by rfl
@[simp] theorem damBreakInitialState_apply_zero (x : ℝ) :
    damBreakInitialState x 0 = damBreakInitialHeight x := by rfl
@[simp] theorem damBreakInitialState_apply_one (x : ℝ) :
    damBreakInitialState x 1 = 0 := by rfl

/-- The dam-break initial state takes values in `shallowWaterDomain` everywhere. -/
theorem damBreakInitialState_mem_domain (x : ℝ) :
    damBreakInitialState x ∈ shallowWaterDomain := by
  rw [mem_shallowWaterDomain_iff, damBreakInitialState_apply_zero, damBreakInitialHeight_apply]
  split_ifs <;> norm_num

/-- Smooth perturbation initial water height `h₀(x) = 1 + 0.1 exp(-100 x²)`. -/
noncomputable def perturbationInitialHeight (x : ℝ) : ℝ :=
  1 + (10⁻¹ : ℝ) * Real.exp (-100 * x ^ 2)
theorem perturbationInitialHeight_def :
    perturbationInitialHeight = fun x ↦ 1 + (10⁻¹ : ℝ) * Real.exp (-100 * x ^ 2) := by rfl
@[simp] theorem perturbationInitialHeight_apply (x : ℝ) :
    perturbationInitialHeight x = 1 + (10⁻¹ : ℝ) * Real.exp (-100 * x ^ 2) := by rfl

/-- Smooth perturbation initial conserved state `[h₀(x), 0]ᵀ` (`Experiments.tex`, line 215). -/
noncomputable def perturbationInitialState (x : ℝ) : Fin 2 → ℝ :=
  ![perturbationInitialHeight x, 0]
theorem perturbationInitialState_def :
    perturbationInitialState = fun x ↦ ![perturbationInitialHeight x, 0] := by rfl
@[simp] theorem perturbationInitialState_apply_zero (x : ℝ) :
    perturbationInitialState x 0 = perturbationInitialHeight x := by rfl
@[simp] theorem perturbationInitialState_apply_one (x : ℝ) :
    perturbationInitialState x 1 = 0 := by rfl

/-- The smooth perturbation initial state takes values in `shallowWaterDomain` everywhere. -/
theorem perturbationInitialState_mem_domain (x : ℝ) :
    perturbationInitialState x ∈ shallowWaterDomain := by
  rw [mem_shallowWaterDomain_iff, perturbationInitialState_apply_zero,
    perturbationInitialHeight_apply]
  positivity

end Papers.arxiv_2407_12627
