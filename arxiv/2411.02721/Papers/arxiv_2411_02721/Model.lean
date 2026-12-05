module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.SphericalRadial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.HasCondDistrib

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Gaussian Mixture Chance-Constrained Model, Spherical-Radial Formulation, and Well-Posedness

Canonical Lean 4 formulation of the Gaussian mixture model (GMM) chance-constrained setup,
spherical-radial integral representation, `z`-uniform Slater condition, Proposition 1
(measurability and continuity of the spherical integrand `e_c(·, v)`), and Definition 1
(exponential growth condition) from Sections 2 and 3 of `arXiv:2411.02721` (2026-07-08).

## Main declarations

* `Papers.«arxiv-2411.02721».covMat`, `Papers.«arxiv-2411.02721».gmmKernel`,
  `Papers.«arxiv-2411.02721».gmmMeasure`: conditional Gaussian covariance `L(c) * L(c)ᵀ`,
  Markov kernel, and unconditional Gaussian mixture law.
* `Papers.«arxiv-2411.02721».BoundedMixtureParams`: uniform norm bound `‖z(c)‖ + ‖L(c)‖ ≤ η₀`.
* `Papers.«arxiv-2411.02721».condProb`, `Papers.«arxiv-2411.02721».probFun`,
  `Papers.«arxiv-2411.02721».radialProb`: conditional probability `φ_c(x)`, unconditional
  probability function `Φ(x)`, and radial probability integrand `e_c(x, v)`.
* `Papers.«arxiv-2411.02721».condProb_eq_integral_radialProb`,
  `Papers.«arxiv-2411.02721».probFun_eq_integral_radialProb`,
  `Papers.«arxiv-2411.02721».probFun_eq_integral_prod_radialProb`,
  `Papers.«arxiv-2411.02721».probFun_eq_gmmMeasure_real`: spherical-radial factorization for
  `φ_c(x)` and `Φ(x)`.
* `Papers.«arxiv-2411.02721».IsUniformSlaterAt`: `z`-uniform Slater qualification.
* `Papers.«arxiv-2411.02721».measurable_radialProb`,
  `Papers.«arxiv-2411.02721».continuousAt_radialProb_of_isUniformSlaterAt`,
  `Papers.«arxiv-2411.02721».continuousAt_condProb_of_neg`,
  `Papers.«arxiv-2411.02721».continuousAt_probFun_of_isUniformSlaterAt`: Proposition 1
  (joint measurability of `e` and continuity of `e`, `φ_c`, and `Φ` at a `z`-uniform Slater point).
* `Papers.«arxiv-2411.02721».HasExpGrowthAt`: Definition 1 (exponential growth condition).

## Source correspondence

`Differentiability_Gaussian_Mixture_Models.tex` (`arXiv:2411.02721`,
2026-07-08):

* `\label{sec:theory}`, `\label{eqeta0}`, `\label{eq:condProb}`, `\label{function_e}`,
  `\label{assumption1}`, `\label{exp:Prob}`: `covMat`, `gmmKernel`, `gmmMeasure`,
  `BoundedMixtureParams`, `condProb`, `probFun`, `radialProb`, `IsUniformSlaterAt`.
* `\label{prop:econtinua}` (Proposition 1): `measurable_radialProb`,
  `continuousAt_radialProb_of_isUniformSlaterAt`.
* `\label{def:growthcon}` (Definition 1): `HasExpGrowthAt`.

## Formalization notes

* `\label{eqeta0}` (Section 2.3): writes `Σ(c) := L(c)ᵀ L(c)`, which conflicts with `L Lᵀ = Σ` in
  `\label{SECTION_SRD_GAUSSIAN}` and the conditional representation `ξ | {C = c} = z(c) + R L(c) Θ`
  (covariance `L(c) L(c)ᵀ`). Here `covMat L c = L c * (L c)ᵀ`.
* `\label{prop:econtinua}` (Proposition 1): the second part omits the continuity of `g(·, z)` and
  convexity of `g(x, ·)` used in its own proof (`Appendix A`); we include both hypotheses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace Matrix

namespace Papers.arxiv_2411_02721

/-! ### 1. Gaussian Mixture Kernel, Law, and Bounded Parameter Condition -/

section Parameters

variable {m : ℕ} {C : Type*}

/-- Conditional Gaussian covariance matrix `Σ(c) = L(c) * L(c)ᵀ`. -/
def covMat (L : C → Matrix (Fin m) (Fin m) ℝ) (c : C) : Matrix (Fin m) (Fin m) ℝ :=
  L c * (L c)ᵀ

/-- Definitional unfolding of `covMat`. -/
theorem covMat_def (L : C → Matrix (Fin m) (Fin m) ℝ) (c : C) :
    covMat L c = L c * (L c)ᵀ := by
  rw [covMat]

/-- Evaluation formula for `covMat`. -/
@[simp, grind =]
theorem covMat_apply (L : C → Matrix (Fin m) (Fin m) ℝ) (c : C) :
    covMat L c = L c * (L c)ᵀ := by
  rw [covMat]

/-- Every factorized covariance matrix `L(c) * L(c)ᵀ` is positive semidefinite. -/
theorem posSemidef_covMat (L : C → Matrix (Fin m) (Fin m) ℝ) (c : C) :
    (covMat L c).PosSemidef := by
  rw [covMat_apply]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (L c)

/-- Measurability of the factorized covariance matrix map `c ↦ L(c) * L(c)ᵀ`. -/
theorem measurable_covMat [MeasurableSpace C] {L : C → Matrix (Fin m) (Fin m) ℝ}
    (hL : Measurable L) :
    Measurable (covMat L) := by
  have hcoord : ∀ i j : Fin m, Measurable (fun c : C ↦ covMat L c i j) := fun i j ↦ by
    have heq : (fun c : C ↦ covMat L c i j) = fun c ↦ ∑ k : Fin m, L c i k * L c j k := by
      ext c
      rw [covMat_apply, Matrix.mul_apply]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hL)
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hL)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hcoord i j

/-- Conditional Gaussian Markov kernel `c ↦ N(z(c), L(c) L(c)ᵀ)`. -/
def gmmKernel [MeasurableSpace C] (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) (hz : Measurable z) (hL : Measurable L) :
    Kernel C (EuclideanSpace ℝ (Fin m)) :=
  ⟨fun c ↦ multivariateGaussian (z c) (covMat L c),
    measurable_multivariateGaussian.comp (hz.prodMk (measurable_covMat hL))⟩

/-- Evaluation formula for `gmmKernel`. -/
@[simp]
theorem gmmKernel_apply [MeasurableSpace C] (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) (hz : Measurable z) (hL : Measurable L) (c : C) :
    gmmKernel z L hz hL c = multivariateGaussian (z c) (covMat L c) := by
  rw [gmmKernel]; rfl

/-- `gmmKernel` is a Markov kernel. -/
instance instIsMarkovKernelGmmKernel [MeasurableSpace C] (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) (hz : Measurable z) (hL : Measurable L) :
    IsMarkovKernel (gmmKernel z L hz hL) where
  isProbabilityMeasure c := by
    rw [gmmKernel_apply]
    infer_instance

/-- Unconditional Gaussian mixture law `ν.bind (fun c ↦ N(z(c), L(c) L(c)ᵀ))`. -/
def gmmMeasure [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  ν.bind fun c ↦ multivariateGaussian (z c) (covMat L c)

/-- Definitional unfolding of `gmmMeasure`. -/
theorem gmmMeasure_def [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) :
    gmmMeasure ν z L = ν.bind fun c ↦ multivariateGaussian (z c) (covMat L c) := by
  rw [gmmMeasure]

/-- Measure of a Borel set under `gmmMeasure`. -/
theorem gmmMeasure_apply [MeasurableSpace C] (ν : Measure C) {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ} (hz : Measurable z) (hL : Measurable L)
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s) :
    gmmMeasure ν z L s = ∫⁻ c, multivariateGaussian (z c) (covMat L c) s ∂ν := by
  have hm : AEMeasurable (fun c ↦ multivariateGaussian (z c) (covMat L c)) ν :=
    (measurable_multivariateGaussian.comp (hz.prodMk (measurable_covMat hL))).aemeasurable
  rw [gmmMeasure_def, Measure.bind_apply hs hm]

/-- For a probability mixing law `ν`, `gmmMeasure ν z L` is a probability measure. -/
theorem isProbabilityMeasure_gmmMeasure [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    (hz : Measurable z) (hL : Measurable L) :
    IsProbabilityMeasure (gmmMeasure ν z L) := by
  refine ⟨?_⟩
  rw [gmmMeasure_apply ν hz hL MeasurableSet.univ]
  simp [measure_univ]

/-- Any random vector `(C_rv, ξ)` whose marginal `C_rv` has law `ν` and conditional law
`gmmKernel z L hz hL` induces marginal law `gmmMeasure ν z L` on `ξ`. -/
theorem hasLaw_snd_of_hasCondDistrib [MeasurableSpace C] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure C} {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ} (hz : Measurable z) (hL : Measurable L)
    {C_rv : Ω → C} {ξ : Ω → EuclideanSpace ℝ (Fin m)}
    (hC : HasLaw C_rv ν P) (hξ : HasCondDistrib ξ C_rv (gmmKernel z L hz hL) P) :
    HasLaw ξ (gmmMeasure ν z L) P := by
  refine ⟨hξ.aemeasurable_snd, ?_⟩
  have : IsProbabilityMeasure ν :=
    ⟨by rw [← hC.map_eq, Measure.map_apply_of_aemeasurable hC.aemeasurable MeasurableSet.univ]
        simp⟩
  have hprod := hC.prodMk_of_hasCondDistrib hξ
  have hsnd : P.map ξ = (P.map fun ω ↦ (C_rv ω, ξ ω)).snd := by
    rw [Measure.snd_map_prodMk₀ hC.aemeasurable (by fun_prop)]
  rw [hsnd, hprod.map_eq]
  ext s hs
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set C) ×ˢ s := by ext ⟨_, _⟩; simp
  rw [Measure.snd_apply hs, hpre, Measure.compProd_apply (MeasurableSet.univ.prod hs),
    gmmMeasure_apply ν hz hL hs]
  refine lintegral_congr fun c ↦ ?_
  have hmk : Prod.mk c ⁻¹' ((Set.univ : Set C) ×ˢ s) = s := by ext _; simp
  rw [gmmKernel_apply, hmk]

/-- Uniform boundedness condition on mixture parameters:
`∃ η₀ > 0, ∀ c, ‖z(c)‖ + ‖L(c)‖_{op} ≤ η₀`. -/
def BoundedMixtureParams (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ η₀ > (0 : ℝ), ∀ c : C, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀

/-- Definitional unfolding of `BoundedMixtureParams`. -/
theorem boundedMixtureParams_def (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ) :
    BoundedMixtureParams z L ↔
      ∃ η₀ > (0 : ℝ), ∀ c : C, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀ := by
  rw [BoundedMixtureParams]

/-- Logical characterization of `BoundedMixtureParams`. -/
@[simp, grind =]
theorem boundedMixtureParams_iff {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ} :
    BoundedMixtureParams z L ↔
      ∃ η₀ > (0 : ℝ), ∀ c : C, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀ := by
  rw [BoundedMixtureParams]

/-- Bound on `‖z(c)‖` and `‖L(c) v‖` from `BoundedMixtureParams`. -/
theorem norm_le_of_boundedMixtureParams {η₀ : ℝ} {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    (hη : ∀ c : C, ‖z c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀) (c : C)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖z c‖ ≤ η₀ ∧ ‖(L c).toEuclideanLin (v : EuclideanSpace ℝ (Fin m))‖ ≤ η₀ := by
  have h1 : ‖z c‖ ≤ η₀ := (le_add_of_nonneg_right (norm_nonneg _)).trans (hη c)
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ ≤ η₀ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hη c)
  have hv : ‖(v : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hLv : ‖(L c).toEuclideanLin (v : EuclideanSpace ℝ (Fin m))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)‖ := by
    simpa [hv, mul_one] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (L c)).le_opNorm (v : EuclideanSpace ℝ (Fin m))
  exact ⟨h1, hLv.trans h2⟩

end Parameters

/-! ### 2. Conditional, Unconditional, and Spherical-Radial Probability Functions -/

section ProbabilityFunctions

variable {n m : ℕ} {C : Type*}

/-- Conditional probability function `φ_c(x) = P_c(g(x, ξ) ≤ 0)` under component `c`. -/
def condProb (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (multivariateGaussian (z c) (covMat L c)).real {ξ | g x ξ ≤ 0}

/-- Definitional unfolding of `condProb`. -/
theorem condProb_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) :
    condProb z L g c x = (multivariateGaussian (z c) (covMat L c)).real {ξ | g x ξ ≤ 0} := by
  rw [condProb]

/-- Evaluation formula for `condProb`. -/
@[simp, grind =]
theorem condProb_apply (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) :
    condProb z L g c x = (multivariateGaussian (z c) (covMat L c)).real {ξ | g x ξ ≤ 0} := by
  rw [condProb]

/-- Unconditional probability function `Φ(x) = ∫ φ_c(x) dν(c)`. -/
def probFun [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ c, condProb z L g c x ∂ν

/-- Definitional unfolding of `probFun`. -/
theorem probFun_def [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    probFun ν z L g x = ∫ c, condProb z L g c x ∂ν := by
  rw [probFun]

/-- Evaluation formula for `probFun`. -/
@[simp, grind =]
theorem probFun_apply [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    probFun ν z L g x = ∫ c, condProb z L g c x ∂ν := by
  rw [probFun]

/-- Spherical-radial probability integrand
`e_c(x, v) = ∫_{r > 0, g(x, z(c) + r L(c) v) ≤ 0} χ_m(r) dr`. -/
def radialProb (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : ℝ :=
  ∫ r in Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0},
    TauCeti.Probability.chiPDFReal m 1 r

/-- Definitional unfolding of `radialProb`. -/
theorem radialProb_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialProb z L g c x v =
      ∫ r in Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0},
        TauCeti.Probability.chiPDFReal m 1 r := by
  rw [radialProb]

/-- Evaluation formula for `radialProb`. -/
@[simp, grind =]
theorem radialProb_apply (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialProb z L g c x v =
      ∫ r in Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0},
        TauCeti.Probability.chiPDFReal m 1 r := by
  rw [radialProb]

/-- For `m ≥ 1`, the unit-scale chi density `chiPDFReal m 1` is integrable on `(0, ∞)`. -/
theorem integrableOn_chiPDFReal_Ioi [NeZero m] :
    IntegrableOn (TauCeti.Probability.chiPDFReal m 1) (Ioi (0 : ℝ)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hint := (integrable_chiMeasure_finrank_iff (E := EuclideanSpace ℝ (Fin m))
    (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul, mul_one] using hint

/-- For `m ≥ 1`, the unit-scale chi density `chiPDFReal m 1` is globally integrable on `ℝ`. -/
theorem integrable_chiPDFReal [NeZero m] :
    Integrable (TauCeti.Probability.chiPDFReal m 1) := by
  have hind : (TauCeti.Probability.chiPDFReal m 1) =
      (Ioi (0 : ℝ)).indicator (TauCeti.Probability.chiPDFReal m 1) := by
    ext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [hr, TauCeti.Probability.chiPDFReal_of_nonpos (not_lt.mp hr)]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_chiPDFReal_Ioi

/-- For `m ≥ 1`, the unit-scale chi density integrates to `1` over `(0, ∞)`. -/
theorem integral_chiPDFReal_Ioi [NeZero m] :
    ∫ r in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal m 1 r = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (m : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have h := integral_chiMeasure_finrank_eq_Ioi (E := EuclideanSpace ℝ (Fin m))
    (fun _ : ℝ ↦ (1 : ℝ))
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, mul_one, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one] at h
  exact h.symm

/-- Conditional probability satisfies `0 ≤ φ_c(x)`. -/
theorem condProb_nonneg (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ condProb z L g c x := by
  rw [condProb_apply]
  exact measureReal_nonneg

/-- Conditional probability satisfies `φ_c(x) ≤ 1`. -/
theorem condProb_le_one (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) :
    condProb z L g c x ≤ 1 := by
  rw [condProb_apply]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def, measure_univ])

/-- Radial probability integrand satisfies `0 ≤ e_c(x, v)`. -/
theorem radialProb_nonneg (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    0 ≤ radialProb z L g c x v := by
  rw [radialProb_apply]
  exact integral_nonneg fun r ↦ TauCeti.Probability.chiPDFReal_nonneg m 1 r

/-- Radial probability integrand satisfies `e_c(x, v) ≤ 1` for `m ≥ 1`. -/
theorem radialProb_le_one [NeZero m] (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialProb z L g c x v ≤ 1 := by
  rw [radialProb_apply]
  refine (setIntegral_mono_set integrableOn_chiPDFReal_Ioi
    (Filter.Eventually.of_forall fun r ↦ TauCeti.Probability.chiPDFReal_nonneg m 1 r)
    Set.inter_subset_left.eventuallySubset).trans_eq
    (integral_chiPDFReal_Ioi (m := m))

/-- Measurability of `c ↦ φ_c(x)` when `z`, `L`, and `g x` are measurable. -/
theorem measurable_condProb [MeasurableSpace C] {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) {x : EuclideanSpace ℝ (Fin n)}
    (hgx : Measurable (g x)) :
    Measurable fun c ↦ condProb z L g c x := by
  have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin m) | g x ξ ≤ 0} := hgx measurableSet_Iic
  have hm : Measurable fun c : C ↦ multivariateGaussian (z c) (covMat L c) :=
    measurable_multivariateGaussian.comp (hz.prodMk (measurable_covMat hL))
  have hcoe : Measurable fun c : C ↦
      (multivariateGaussian (z c) (covMat L c)) {ξ | g x ξ ≤ 0} :=
    (Measure.measurable_coe hs).comp hm
  simpa only [condProb_def, measureReal_def] using hcoe.ennreal_toReal

/-- Integrability of `c ↦ φ_c(x)` against a finite mixing measure `ν`. -/
theorem integrable_condProb [MeasurableSpace C] {ν : Measure C} [IsFiniteMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) {x : EuclideanSpace ℝ (Fin n)}
    (hgx : Measurable (g x)) :
    Integrable (fun c ↦ condProb z L g c x) ν := by
  refine Integrable.of_bound (measurable_condProb hz hL hgx).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (condProb_nonneg z L g c x)]
  exact condProb_le_one z L g c x

/-- Unconditional probability `Φ(x)` satisfies `0 ≤ Φ(x)` for any mixing measure `ν`. -/
theorem probFun_nonneg [MeasurableSpace C] (ν : Measure C) (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ probFun ν z L g x := by
  rw [probFun_apply]
  exact integral_nonneg fun c ↦ condProb_nonneg z L g c x

/-- Unconditional probability `Φ(x)` is at most `1` for a probability mixing law `ν`. -/
theorem probFun_le_one [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν]
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    probFun ν z L g x ≤ 1 := by
  by_cases hint : Integrable (fun c ↦ condProb z L g c x) ν
  · calc probFun ν z L g x = ∫ c, condProb z L g c x ∂ν := probFun_apply ν z L g x
      _ ≤ ∫ _ : C, (1 : ℝ) ∂ν :=
          integral_mono hint (integrable_const 1) fun c ↦ condProb_le_one z L g c x
      _ = 1 := by simp
  · rw [probFun_apply, integral_undef hint]
    exact zero_le_one

/-- Under measurability of `z`, `L`, and `g x`, `Φ(x) = (gmmMeasure ν z L).real {ξ | g(x, ξ) ≤ 0}`.
-/
theorem probFun_eq_gmmMeasure_real [MeasurableSpace C] {ν : Measure C}
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) {x : EuclideanSpace ℝ (Fin n)}
    (hgx : Measurable (g x)) :
    probFun ν z L g x = (gmmMeasure ν z L).real {ξ | g x ξ ≤ 0} := by
  have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin m) | g x ξ ≤ 0} := hgx measurableSet_Iic
  rw [probFun_apply, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun c ↦ condProb_nonneg z L g c x)
    (measurable_condProb hz hL hgx).aestronglyMeasurable,
    measureReal_def, gmmMeasure_apply ν hz hL hs]
  congr 1
  refine lintegral_congr fun c ↦ ?_
  rw [condProb_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- On any probability space realizing `(C_rv, ξ)` with marginal `C_rv ~ ν` and conditional law
`gmmKernel z L hz hL`, the chance-constraint probability `P(g(x, ξ) ≤ 0)` equals
`probFun ν z L g x`. -/
theorem probFun_eq_real_of_hasCondDistrib [MeasurableSpace C] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure C}
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    (hz : Measurable z) (hL : Measurable L)
    {C_rv : Ω → C} {ξ : Ω → EuclideanSpace ℝ (Fin m)}
    (hC : HasLaw C_rv ν P) (hξ : HasCondDistrib ξ C_rv (gmmKernel z L hz hL) P)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hgx : Measurable (g x)) :
    P.real {ω | g x (ξ ω) ≤ 0} = probFun ν z L g x := by
  have hs : MeasurableSet {ξ' : EuclideanSpace ℝ (Fin m) | g x ξ' ≤ 0} := hgx measurableSet_Iic
  have hlaw := hasLaw_snd_of_hasCondDistrib hz hL hC hξ
  simp only [probFun_eq_gmmMeasure_real hz hL hgx, measureReal_def, ← hlaw.map_eq]
  rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable hs]
  rfl

/-- **Spherical-radial representation of conditional probability `φ_c(x)`**:
`φ_c(x) = ∫_{S^{m-1}} e_c(x, v) dν_Θ(v)`. -/
theorem condProb_eq_integral_radialProb [NeZero m] (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (c : C)
    {x : EuclideanSpace ℝ (Fin n)} (hgx : Measurable (g x)) :
    condProb z L g c x =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, radialProb z L g c x v
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin m) | g x ξ ≤ 0} := hgx measurableSet_Iic
  have h := measureReal_multivariateGaussian_mul_transpose_eq (z c) (L c) hs
  simpa only [condProb_apply, ← covMat_apply L c, Fintype.card_fin, Set.mem_ofPred_eq,
    radialProb_apply] using h

/-- **Iterated spherical-radial representation of `Φ(x)`**:
`Φ(x) = ∫_C ∫_{S^{m-1}} e_c(x, v) dν_Θ(v) dν(c)`. -/
theorem probFun_eq_integral_radialProb [NeZero m] [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hgx : Measurable (g x)) :
    probFun ν z L g x =
      ∫ c, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, radialProb z L g c x v
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ∂ν := by
  rw [probFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  exact condProb_eq_integral_radialProb z L c hgx

end ProbabilityFunctions

/-! ### 3. Slater Condition, Proposition 1 (Measurability & Continuity), and Exponential Growth -/

section WellPosedness

variable {n m : ℕ}

/-- `z`-uniform Slater qualification at `x̄`: there exist an open neighborhood `U` of `x̄` and
`γ₀ > 0` such that `g(x, z(c)) < -γ₀` for all `x ∈ U` and `ν`-almost every `c ∈ C`. -/
def IsUniformSlaterAt {C : Type*} [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
    ∃ γ₀ > (0 : ℝ), ∀ᵐ c ∂ν, ∀ x ∈ U, g x (z c) < -γ₀

/-- Definitional unfolding of `IsUniformSlaterAt`. -/
theorem isUniformSlaterAt_def {C : Type*} [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsUniformSlaterAt ν z g xBar ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
        ∃ γ₀ > (0 : ℝ), ∀ᵐ c ∂ν, ∀ x ∈ U, g x (z c) < -γ₀ := by
  rw [IsUniformSlaterAt]

/-- Logical characterization of `IsUniformSlaterAt`. -/
@[simp, grind =]
theorem isUniformSlaterAt_iff {C : Type*} [MeasurableSpace C] {ν : Measure C}
    {z : C → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    IsUniformSlaterAt ν z g xBar ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
        ∃ γ₀ > (0 : ℝ), ∀ᵐ c ∂ν, ∀ x ∈ U, g x (z c) < -γ₀ := by
  rw [IsUniformSlaterAt]

private lemma measurable_apply_euclideanLin {α : Type*} [MeasurableSpace α]
    {L : α → Matrix (Fin m) (Fin m) ℝ} {v : α → EuclideanSpace ℝ (Fin m)}
    (hL : Measurable L) (hv : Measurable v) :
    Measurable fun a ↦ (L a).toEuclideanLin (v a) := by
  have hcoord : ∀ i : Fin m, Measurable fun a : α ↦ (L a).toEuclideanLin (v a) i := fun i ↦ by
    have heq : (fun a : α ↦ (L a).toEuclideanLin (v a) i) =
        fun a ↦ ∑ j : Fin m, L a i j * v a j := by
      ext a
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hv
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have heq_all :
      (fun a : α ↦ (L a).toEuclideanLin (v a)) =
        fun a ↦ WithLp.toLp 2 (fun i ↦ (L a).toEuclideanLin (v a) i) := by
    ext a i; rfl
  rw [heq_all]
  exact htoLp.comp (measurable_pi_iff.mpr hcoord)

private lemma radialProb_eq_integral_ite {C : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : C)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hgx : Measurable (g x)) :
    radialProb z L g c x v =
      ∫ r : ℝ, if 0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0 then
        TauCeti.Probability.chiPDFReal m 1 r else 0 := by
  have hm : Measurable (fun r : ℝ ↦ z c + r • (L c).toEuclideanLin (v : _)) := by fun_prop
  have hpre : MeasurableSet {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} :=
    (hgx.comp hm) measurableSet_Iic
  have hind :
      (fun r : ℝ ↦ if 0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0 then
        TauCeti.Probability.chiPDFReal m 1 r else 0) =
      (Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0}).indicator
        (TauCeti.Probability.chiPDFReal m 1) := by
    ext r
    by_cases hr : 0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, indicator_of_mem hr]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, indicator_of_notMem hr]
  rw [radialProb_apply, hind, integral_indicator (measurableSet_Ioi.inter hpre)]

/-- **Proposition 1 (Part 1 — Joint measurability of `e`)**:
If `z`, `L`, and `g` are measurable, then `(c, v, x) ↦ e_c(x, v)` is jointly measurable. -/
theorem measurable_radialProb {C : Type*} [MeasurableSpace C]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : (C × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × EuclideanSpace ℝ (Fin n) ↦
      radialProb z L g p.1.1 p.2 p.1.2) := by
  let Q := ((C × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × EuclideanSpace ℝ (Fin n)) × ℝ
  have hLv : Measurable (fun q : Q ↦ (L q.1.1.1).toEuclideanLin (q.1.1.2 : _)) :=
    measurable_apply_euclideanLin
      (hL.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (continuous_subtype_val.measurable.comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have harg : Measurable (fun q : Q ↦
      (q.1.2, z q.1.1.1 + q.2 • (L q.1.1.1).toEuclideanLin (q.1.1.2 : _))) := by
    refine (measurable_snd.comp measurable_fst).prodMk ?_
    exact (hz.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).add
      (measurable_snd.smul hLv)
  let F : ((C × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × EuclideanSpace ℝ (Fin n)) → ℝ → ℝ :=
    fun p r ↦ if 0 < r ∧ g p.2 (z p.1.1 + r • (L p.1.1).toEuclideanLin (p.1.2 : _)) ≤ 0 then
      TauCeti.Probability.chiPDFReal m 1 r else 0
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ((TauCeti.Probability.measurable_chiPDFReal m 1).comp measurable_snd)
      measurable_const
    exact (measurableSet_Ioi.preimage measurable_snd).inter ((hg.comp harg) measurableSet_Iic)
  have heq : (fun p : (C × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × EuclideanSpace ℝ (Fin n) ↦
      radialProb z L g p.1.1 p.2 p.1.2) = fun p ↦ ∫ r : ℝ, F p r := by
    ext p
    exact radialProb_eq_integral_ite z L g p.1.1 p.2 p.1.2
      (hg.comp (measurable_const.prodMk measurable_id))
  rw [heq]
  exact hF.stronglyMeasurable.integral_prod_right.measurable

/-- For fixed `x`, `(v, c) ↦ e_c(x, v)` is jointly measurable on `S^{m-1} × C`. -/
theorem measurable_radialProb_prod {C : Type*} [MeasurableSpace C]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) {x : EuclideanSpace ℝ (Fin n)}
    (hgx : Measurable (g x)) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C ↦
      radialProb z L g p.2 x p.1) := by
  let Q := (sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C) × ℝ
  have hLv : Measurable (fun q : Q ↦ (L q.1.2).toEuclideanLin (q.1.1 : _)) :=
    measurable_apply_euclideanLin (hL.comp (measurable_snd.comp measurable_fst))
      (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst))
  have harg : Measurable (fun q : Q ↦ z q.1.2 + q.2 • (L q.1.2).toEuclideanLin (q.1.1 : _)) :=
    (hz.comp (measurable_snd.comp measurable_fst)).add (measurable_snd.smul hLv)
  let F : (sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C) → ℝ → ℝ :=
    fun p r ↦ if 0 < r ∧ g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _)) ≤ 0 then
      TauCeti.Probability.chiPDFReal m 1 r else 0
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ((TauCeti.Probability.measurable_chiPDFReal m 1).comp measurable_snd)
      measurable_const
    exact (measurableSet_Ioi.preimage measurable_snd).inter ((hgx.comp harg) measurableSet_Iic)
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C ↦ radialProb z L g p.2 x p.1) =
      fun p ↦ ∫ r : ℝ, F p r := by
    ext p
    exact radialProb_eq_integral_ite z L g p.2 x p.1 hgx
  rw [heq]
  exact hF.stronglyMeasurable.integral_prod_right.measurable

/-- Product spherical-radial representation of `Φ(x)`:
`Φ(x) = ∫_{(v, c) ∈ S^{m-1} × C} e_c(x, v) d(ν_Θ ⊗ ν)`. -/
theorem probFun_eq_integral_prod_radialProb [NeZero m] {C : Type*} [MeasurableSpace C]
    {ν : Measure C} [IsFiniteMeasure ν] {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) {x : EuclideanSpace ℝ (Fin n)}
    (hgx : Measurable (g x)) :
    probFun ν z L g x =
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, radialProb z L g p.2 x p.1
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν) := by
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have hint : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C ↦
      radialProb z L g p.2 x p.1) (μs.prod ν) := by
    refine Integrable.of_bound (measurable_radialProb_prod hz hL hgx).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g p.2 x p.1)]
    exact radialProb_le_one z L g p.2 x p.1
  rw [probFun_eq_integral_radialProb ν z L hgx, integral_prod_symm _ hint]

private lemma ae_ne_zero_ray_of_convex {g₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcvx_fun : ConvexOn ℝ Set.univ g₀) {z₀ dir : EuclideanSpace ℝ (Fin m)}
    (h0 : g₀ z₀ < 0) :
    ∀ᵐ r : ℝ ∂volume, ¬ (0 < r ∧ g₀ (z₀ + r • dir) = 0) := by
  have hsub : Set.Subsingleton {r : ℝ | 0 < r ∧ g₀ (z₀ + r • dir) = 0} := by
    intro r₁ hr₁ r₂ hr₂
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hr₂ hr₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    let t : ℝ := r₁ / r₂
    have ht0 : 0 ≤ t := div_nonneg hr₁.1.le hr₂.1.le
    have ht1 : t < 1 := (div_lt_one hr₂.1).mpr hlt
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htr : t * r₂ = r₁ := div_mul_cancel₀ r₁ hr₂.1.ne'
    have hpt : (1 - t) • z₀ + t • (z₀ + r₂ • dir) = z₀ + r₁ • dir := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, htr]
    have hineq := hcvx_fun.2 (Set.mem_univ z₀) (Set.mem_univ (z₀ + r₂ • dir)) h1t.le ht0
      (sub_add_cancel 1 t)
    rw [hpt, hr₁.2, hr₂.2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hineq
    have hneg : (1 - t) * g₀ z₀ < 0 := mul_neg_of_pos_of_neg h1t h0
    linarith
  have hnull : volume {r : ℝ | 0 < r ∧ g₀ (z₀ + r • dir) = 0} = 0 :=
    hsub.countable.measure_zero volume
  rw [ae_iff]
  simpa only [not_not] using hnull

/-- Pointwise continuity of `x ↦ e_c(x, v)` at `x̄` whenever `g(x̄, z(c)) < 0`, `g(x̄, ·)` is
convex, and `g` is continuous in `x` (uniformly over `v ∈ S^{m-1}`). -/
theorem continuousAt_radialProb_of_neg [NeZero m] {C : Type*}
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : ∀ ξ, ContinuousAt (fun x ↦ g x ξ) xBar)
    (hg_meas : ∀ x, Measurable (g x))
    (hg_cvx : ConvexOn ℝ Set.univ (g xBar))
    (hsl : g xBar (z c) < 0) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ContinuousAt (fun x ↦ radialProb z L g c x v) xBar := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x r ↦
    if 0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0 then
      TauCeti.Probability.chiPDFReal m 1 r else 0
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) volume := fun x ↦ by
    have hm : Measurable (fun r : ℝ ↦ z c + r • (L c).toEuclideanLin (v : _)) := by fun_prop
    have hpre : MeasurableSet {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} :=
      ((hg_meas x).comp hm) measurableSet_Iic
    exact (Measurable.ite (measurableSet_Ioi.inter hpre)
      (TauCeti.Probability.measurable_chiPDFReal m 1) measurable_const).aestronglyMeasurable
  have h_bound : ∀ x, ∀ᵐ r ∂volume, ‖F x r‖ ≤ TauCeti.Probability.chiPDFReal m 1 r := fun x ↦
    Filter.Eventually.of_forall fun r ↦ by
      dsimp only [F]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (TauCeti.Probability.chiPDFReal_nonneg m 1 r)]
      · simpa only [norm_zero] using TauCeti.Probability.chiPDFReal_nonneg m 1 r
  have h_lim : ∀ᵐ r ∂volume, Tendsto (fun x ↦ F x r) (𝓝 xBar) (𝓝 (F xBar r)) := by
    filter_upwards [ae_ne_zero_ray_of_convex hg_cvx hsl] with r hr
    by_cases hrpos : 0 < r
    · have hne0 : g xBar (z c + r • (L c).toEuclideanLin (v : _)) ≠ 0 :=
        fun h0 ↦ hr ⟨hrpos, h0⟩
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hev : ∀ᶠ x in 𝓝 xBar,
            0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0 := by
          filter_upwards [(hg_cont (z c + r • (L c).toEuclideanLin (v : _))).eventually
            (Iio_mem_nhds hlt)] with x hx
          exact ⟨hrpos, hx.le⟩
        have hFxBar : F xBar r = TauCeti.Probability.chiPDFReal m 1 r :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hrpos, hlt.le⟩ h
        rw [hFxBar]
        exact tendsto_const_nhds.congr'
          (hev.mono fun x hx ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm)
      · have hev : ∀ᶠ x in 𝓝 xBar,
            ¬ (0 < r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0) := by
          filter_upwards [(hg_cont (z c + r • (L c).toEuclideanLin (v : _))).eventually
            (Ioi_mem_nhds hgt)] with x hx
          exact fun ⟨_, hle⟩ ↦ not_le_of_gt hx hle
        have hFxBar : F xBar r = 0 :=
          ite_eq_right_iff.mpr fun ⟨_, hle⟩ ↦ absurd hle (not_le_of_gt hgt)
        rw [hFxBar]
        exact tendsto_const_nhds.congr'
          (hev.mono fun x hx ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm)
    · have hev : ∀ x, F x r = 0 := fun x ↦ ite_eq_right_iff.mpr fun ⟨hp, _⟩ ↦ absurd hp hrpos
      simp [hev]
  have htend : ContinuousAt (fun x ↦ ∫ r : ℝ, F x r) xBar :=
    tendsto_integral_filter_of_dominated_convergence (TauCeti.Probability.chiPDFReal m 1)
      (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall h_bound)
      (integrable_chiPDFReal (m := m)) h_lim
  exact htend.congr (Filter.Eventually.of_forall fun x ↦
    (radialProb_eq_integral_ite z L g c x v (hg_meas x)).symm)

/-- **Proposition 1 (Part 2 — Continuity at a `z`-uniform Slater point, repaired hypotheses)**:
Assuming `g` is continuous in `x` (measurable in `ξ`) and convex in its second argument, at any
`z`-uniform Slater point `x̄`, for `ν`-almost every `c ∈ C` and every direction `v ∈ S^{m-1}`,
`x ↦ e_c(x, v)` is continuous at `x̄`. -/
theorem continuousAt_radialProb_of_isUniformSlaterAt [NeZero m] {C : Type*} [MeasurableSpace C]
    {ν : Measure C} {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hg_cont : ∀ ξ, ContinuousAt (fun x ↦ g x ξ) xBar)
    (hg_meas : ∀ x, Measurable (g x))
    (hg_cvx : ConvexOn ℝ Set.univ (g xBar))
    (hsl : IsUniformSlaterAt ν z g xBar) :
    ∀ᵐ c ∂ν, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ContinuousAt (fun x ↦ radialProb z L g c x v) xBar := by
  obtain ⟨U, _, hxBarU, γ₀, hγ₀, h_ae⟩ := hsl
  filter_upwards [h_ae] with c hc v
  exact continuousAt_radialProb_of_neg hg_cont hg_meas hg_cvx
    ((hc xBar hxBarU).trans (neg_lt_zero.mpr hγ₀)) v

/-- Pointwise continuity of `x ↦ φ_c(x)` at `x̄` whenever `g(x̄, z(c)) < 0`, `g(x̄, ·)` is
convex, and `g` is continuous in `x`. -/
theorem continuousAt_condProb_of_neg [NeZero m] {C : Type*}
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : ∀ ξ, ContinuousAt (fun x ↦ g x ξ) xBar)
    (hg_meas : ∀ x, Measurable (g x))
    (hg_cvx : ConvexOn ℝ Set.univ (g xBar))
    (hsl : g xBar (z c) < 0) :
    ContinuousAt (condProb z L g c) xBar := by
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have h_meas : ∀ x, AEStronglyMeasurable (fun v ↦ radialProb z L g c x v) μs := fun x ↦ by
    have hm := measurable_radialProb_prod (z := fun _ : Unit ↦ z c) (L := fun _ : Unit ↦ L c)
      measurable_const measurable_const (hg_meas x)
    exact (hm.comp (measurable_id.prodMk (measurable_const (a := ())))).aestronglyMeasurable
  have h_bound : ∀ x, ∀ᵐ v ∂μs, ‖radialProb z L g c x v‖ ≤ (1 : ℝ) := fun x ↦
    Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g c x v)]
      exact radialProb_le_one z L g c x v
  have h_lim : ∀ᵐ v ∂μs,
      Tendsto (fun x ↦ radialProb z L g c x v) (𝓝 xBar) (𝓝 (radialProb z L g c xBar v)) :=
    Filter.Eventually.of_forall fun v ↦
      continuousAt_radialProb_of_neg hg_cont hg_meas hg_cvx hsl v
  have htend : ContinuousAt (fun x ↦ ∫ v, radialProb z L g c x v ∂μs) xBar :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall h_meas) (Filter.Eventually.of_forall h_bound)
      (integrable_const (1 : ℝ)) h_lim
  exact htend.congr (Filter.Eventually.of_forall fun x ↦
    (condProb_eq_integral_radialProb z L c (hg_meas x)).symm)

/-- **Corollary of Proposition 1**: Under the hypotheses of Proposition 1, the unconditional
probability function `Φ` is continuous at every `z`-uniform Slater point `x̄`. -/
theorem continuousAt_probFun_of_isUniformSlaterAt [NeZero m] {C : Type*} [MeasurableSpace C]
    {ν : Measure C} [IsFiniteMeasure ν] {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hz : Measurable z) (hL : Measurable L)
    (hg_cont : ∀ ξ, ContinuousAt (fun x ↦ g x ξ) xBar)
    (hg_meas : ∀ x, Measurable (g x))
    (hg_cvx : ConvexOn ℝ Set.univ (g xBar))
    (hsl : IsUniformSlaterAt ν z g xBar) :
    ContinuousAt (probFun ν z L g) xBar := by
  have hF_meas : ∀ x, AEStronglyMeasurable (fun c ↦ condProb z L g c x) ν := fun x ↦
    (measurable_condProb hz hL (hg_meas x)).aestronglyMeasurable
  have h_bound : ∀ x, ∀ᵐ c ∂ν, ‖condProb z L g c x‖ ≤ (1 : ℝ) := fun x ↦
    Filter.Eventually.of_forall fun c ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (condProb_nonneg z L g c x)]
      exact condProb_le_one z L g c x
  obtain ⟨U, _, hxBarU, γ₀, hγ₀, h_ae⟩ := hsl
  have h_lim :
      ∀ᵐ c ∂ν, Tendsto (fun x ↦ condProb z L g c x) (𝓝 xBar) (𝓝 (condProb z L g c xBar)) := by
    filter_upwards [h_ae] with c hc
    exact continuousAt_condProb_of_neg hg_cont hg_meas hg_cvx
      ((hc xBar hxBarU).trans (neg_lt_zero.mpr hγ₀))
  have htend : ContinuousAt (fun x ↦ ∫ c, condProb z L g c x ∂ν) xBar :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall h_bound)
      (integrable_const (1 : ℝ)) h_lim
  exact htend.congr (Filter.Eventually.of_forall fun x ↦ (probFun_apply ν z L g x).symm)

/-- **Definition 1 (Exponential growth condition)**:
`g` satisfies the exponential growth condition at `x̄` if there exist `ε, a, b > 0` such that
`‖∇_x g(x, z)‖ ≤ a * exp (b * ‖z‖)` for all `x ∈ ball x̄ ε` and `z ∈ ℝ^m`. -/
def HasExpGrowthAt (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
    ∀ x ∈ ball xBar ε, ∀ z : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun y ↦ g y z) x‖ ≤ a * Real.exp (b * ‖z‖)

/-- Definitional unfolding of `HasExpGrowthAt`. -/
theorem hasExpGrowthAt_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    HasExpGrowthAt g xBar ↔
      ∃ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
        ∀ x ∈ ball xBar ε, ∀ z : EuclideanSpace ℝ (Fin m),
          ‖gradient (fun y ↦ g y z) x‖ ≤ a * Real.exp (b * ‖z‖) := by
  rw [HasExpGrowthAt]

/-- Logical characterization of `HasExpGrowthAt`. -/
@[simp, grind =]
theorem hasExpGrowthAt_iff {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    HasExpGrowthAt g xBar ↔
      ∃ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
        ∀ x ∈ ball xBar ε, ∀ z : EuclideanSpace ℝ (Fin m),
          ‖gradient (fun y ↦ g y z) x‖ ≤ a * Real.exp (b * ‖z‖) := by
  rw [HasExpGrowthAt]

end WellPosedness

end Papers.arxiv_2411_02721
