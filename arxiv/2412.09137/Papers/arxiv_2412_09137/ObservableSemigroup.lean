module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2412_09137.Defs
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Markov Jump Liouville Generators and Observable Semigroup on `C_γ`

This module formalizes the collisional Markov jump generators, sector contraction semigroups, the
Liouville (forward Kolmogorov) Cauchy problem, and the `*`-weakly continuous direct-sum observable
semigroup on `C_γ` for open many-entity systems of self-propelled entities interacting with an
environment.

## Main declarations

- `Papers.arxiv_2412_09137.ManyBodyOpenSystem`,
  `Papers.arxiv_2412_09137.TwoBodyOpenSystem`,
  `Papers.arxiv_2412_09137.TwoBodyOpenSystem.toManyBody`: collision rates and Markov transition
  probability densities for general `M`-body and specialized two-body (`M = 2`) open systems.
- `Papers.arxiv_2412_09137.obsTracerOp`, `Papers.arxiv_2412_09137.obsEnv1Op`,
  `Papers.arxiv_2412_09137.obsEnv2Op`, `Papers.arxiv_2412_09137.obsIntOp`,
  `Papers.arxiv_2412_09137.obsSubsetGenerator`: elementary and subset-restricted bounded
  Liouville operators on `BoundedBorelMap (Config Ω n) ℝ`, with Markov contraction, disjoint
  commutation, and annihilation of independent observables.
- `Papers.arxiv_2412_09137.manyBodyObsGenerator`,
  `Papers.arxiv_2412_09137.twoBodyObsGenerator`: environment-symmetric sector Liouville
  generators on `ObservableSector Ω n` and their identification under
  `TwoBodyOpenSystem.toManyBody`.
- `Papers.arxiv_2412_09137.evolveObservableSector`,
  `Papers.arxiv_2412_09137.hasDerivAt_evolveObservableSector`,
  `Papers.arxiv_2412_09137.obsSectorSemigroup`: sector evolution group/contraction semigroup and
  global classical solution to the Liouville Cauchy problem.
- `Papers.arxiv_2412_09137.observableSemigroup`,
  `Papers.arxiv_2412_09137.lemma1_observableSemigroup_weakStar_continuous`: direct-sum contraction
  semigroup on `C_γ` and its `*`-weak continuity against `L^1_α`.

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
229–331):
- Direct-sum Markov jump semigroup `\label{semi}` (`main.tex:231-234`): `observableSemigroup`,
  `norm_observableSemigroup_le`, `observableSemigroup_zero`, `observableSemigroup_add`.
- Many-body open-system Liouville operators `\label{gen_obs_s}`,
  `\label{gen_obs_int}` (`main.tex:241-285`): `ManyBodyOpenSystem`, `manyBodyObsGenerator`,
  `norm_exp_manyBodyObsGenerator_le`.
- Lemma 1 (`main.tex:290-292`): `lemma1_observableSemigroup_weakStar_continuous`.
- Two-body open-system Liouville generator `\label{gen_2}` (`main.tex:297-305`):
  `TwoBodyOpenSystem`, `TwoBodyOpenSystem.toManyBody`, `obsSubsetGenerator`,
  `twoBodyObsGenerator`, `twoBodyObsGenerator_eq_manyBody`.
- Liouville / forward Kolmogorov Cauchy problem `\label{LK}`, `\label{LKi}` (`main.tex:318-330`):
  `evolveObservableSector`, `evolveObservableSector_zero`, `hasDerivAt_evolveObservableSector`,
  `eq_evolveObservableSector_of_hasDerivWithinAt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2412_09137

/-- Collision rates and Markov transition probability kernels for an open system with up to
`M`-body interactions among environment entities and `(◇ + m)`-body tracer-environment
interactions (`1 ≤ m ≤ M - 1`). -/
structure ManyBodyOpenSystem (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (M : ℕ) where
  /-- Free jump rate `a^{[◇]}(u)` of the tracer entity. -/
  rateTracer : Ω → ℝ
  /-- Uniform upper bound `a^{[◇]}_*` on `rateTracer`. -/
  rateTracerBound : ℝ
  /-- Transition probability density `A^{[◇]}(v; u)` for free jumps of the tracer entity. -/
  kernelTracer : Ω → Ω → ℝ
  /-- Measurability of the tracer jump rate. -/
  measurable_rateTracer : Measurable rateTracer
  /-- Nonnegativity of the tracer jump rate. -/
  rateTracer_nonneg : ∀ u, 0 ≤ rateTracer u
  /-- Uniform boundedness of the tracer jump rate. -/
  rateTracer_le : ∀ u, rateTracer u ≤ rateTracerBound
  /-- Joint measurability of the tracer transition kernel. -/
  measurable_kernelTracer : Measurable (Function.uncurry kernelTracer)
  /-- Nonnegativity of the tracer transition kernel. -/
  kernelTracer_nonneg : ∀ v u, 0 ≤ kernelTracer v u
  /-- Markov normalization `∫ A^{[◇]}(v; u) dμ(v) = 1` of the tracer transition kernel. -/
  integral_kernelTracer : ∀ u, ∫ v, kernelTracer v u ∂μ = 1
  /-- `(m + 1)`-body environment collision rates `a^{[m+1]}(u_{i_1}, ..., u_{i_{m+1}})`. -/
  rateEnv : ∀ m : Fin M, (Fin (m.1 + 1) → Ω) → ℝ
  /-- Uniform upper bounds `a^{[m+1]}_*` on the environment collision rates. -/
  rateEnvBound : Fin M → ℝ
  /-- `(m + 1)`-body environment transition kernels `A^{[m+1]}(v; u_{i_1}, ..., u_{i_{m+1}})`. -/
  kernelEnv : ∀ m : Fin M, Ω → (Fin (m.1 + 1) → Ω) → ℝ
  /-- Measurability of each `(m + 1)`-body environment rate. -/
  measurable_rateEnv : ∀ m, Measurable (rateEnv m)
  /-- Nonnegativity of each `(m + 1)`-body environment rate. -/
  rateEnv_nonneg : ∀ m z, 0 ≤ rateEnv m z
  /-- Uniform boundedness of each `(m + 1)`-body environment rate. -/
  rateEnv_le : ∀ m z, rateEnv m z ≤ rateEnvBound m
  /-- Joint measurability of each `(m + 1)`-body environment transition kernel. -/
  measurable_kernelEnv : ∀ m, Measurable (Function.uncurry (kernelEnv m))
  /-- Nonnegativity of each `(m + 1)`-body environment transition kernel. -/
  kernelEnv_nonneg : ∀ m v z, 0 ≤ kernelEnv m v z
  /-- Markov normalization `∫ A^{[m+1]}(v; z) dμ(v) = 1` of each environment kernel. -/
  integral_kernelEnv : ∀ m z, ∫ v, kernelEnv m v z ∂μ = 1
  /-- `(◇ + (m + 1))`-body tracer-environment interaction rates `a^{[◇+m+1]}(u, z)`. -/
  rateInt : ∀ m : Fin (M - 1), Ω → (Fin (m.1 + 1) → Ω) → ℝ
  /-- Uniform upper bounds `a^{[◇+m+1]}_*` on the tracer-environment interaction rates. -/
  rateIntBound : Fin (M - 1) → ℝ
  /-- `(◇ + (m + 1))`-body tracer-environment transition kernels `A^{[◇+m+1]}(v; u, z)`. -/
  kernelInt : ∀ m : Fin (M - 1), Ω → Ω → (Fin (m.1 + 1) → Ω) → ℝ
  /-- Joint measurability of each tracer-environment interaction rate. -/
  measurable_rateInt : ∀ m, Measurable (Function.uncurry (rateInt m))
  /-- Nonnegativity of each tracer-environment interaction rate. -/
  rateInt_nonneg : ∀ m u z, 0 ≤ rateInt m u z
  /-- Uniform boundedness of each tracer-environment interaction rate. -/
  rateInt_le : ∀ m u z, rateInt m u z ≤ rateIntBound m
  /-- Joint measurability of each tracer-environment transition kernel. -/
  measurable_kernelInt : ∀ m,
    Measurable fun p : Ω × Ω × (Fin (m.1 + 1) → Ω) ↦ kernelInt m p.1 p.2.1 p.2.2
  /-- Nonnegativity of each tracer-environment transition kernel. -/
  kernelInt_nonneg : ∀ m v u z, 0 ≤ kernelInt m v u z
  /-- Markov normalization `∫ A^{[◇+m+1]}(v; u, z) dμ(v) = 1` of each interaction kernel. -/
  integral_kernelInt : ∀ m u z, ∫ v, kernelInt m v u z ∂μ = 1

/-- Collision rates and Markov transition probability kernels for a two-body (`M = 2`) open
system consisting of free tracer jumps, one- and two-body environment jumps, and pairwise
tracer-environment interactions. -/
structure TwoBodyOpenSystem (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Free jump rate `a^{[◇]}(u)` of the tracer entity. -/
  rateTracer : Ω → ℝ
  /-- Uniform upper bound `a^{[◇]}_*` on `rateTracer`. -/
  rateTracerBound : ℝ
  /-- Transition probability density `A^{[◇]}(v; u)` for free jumps of the tracer entity. -/
  kernelTracer : Ω → Ω → ℝ
  /-- Measurability of `rateTracer`. -/
  measurable_rateTracer : Measurable rateTracer
  /-- Nonnegativity of `rateTracer`. -/
  rateTracer_nonneg : ∀ u, 0 ≤ rateTracer u
  /-- Uniform boundedness of `rateTracer`. -/
  rateTracer_le : ∀ u, rateTracer u ≤ rateTracerBound
  /-- Joint measurability of `kernelTracer`. -/
  measurable_kernelTracer : Measurable (Function.uncurry kernelTracer)
  /-- Nonnegativity of `kernelTracer`. -/
  kernelTracer_nonneg : ∀ v u, 0 ≤ kernelTracer v u
  /-- Markov normalization `∫ A^{[◇]}(v; u) dμ(v) = 1`. -/
  integral_kernelTracer : ∀ u, ∫ v, kernelTracer v u ∂μ = 1
  /-- One-body environment jump rate `a^{[1]}(u_1)`. -/
  rateEnv1 : Ω → ℝ
  /-- Uniform upper bound `a^{[1]}_*` on `rateEnv1`. -/
  rateEnv1Bound : ℝ
  /-- One-body environment transition kernel `A^{[1]}(v; u_1)`. -/
  kernelEnv1 : Ω → Ω → ℝ
  /-- Measurability of `rateEnv1`. -/
  measurable_rateEnv1 : Measurable rateEnv1
  /-- Nonnegativity of `rateEnv1`. -/
  rateEnv1_nonneg : ∀ u, 0 ≤ rateEnv1 u
  /-- Uniform boundedness of `rateEnv1`. -/
  rateEnv1_le : ∀ u, rateEnv1 u ≤ rateEnv1Bound
  /-- Joint measurability of `kernelEnv1`. -/
  measurable_kernelEnv1 : Measurable (Function.uncurry kernelEnv1)
  /-- Nonnegativity of `kernelEnv1`. -/
  kernelEnv1_nonneg : ∀ v u, 0 ≤ kernelEnv1 v u
  /-- Markov normalization `∫ A^{[1]}(v; u_1) dμ(v) = 1`. -/
  integral_kernelEnv1 : ∀ u, ∫ v, kernelEnv1 v u ∂μ = 1
  /-- Two-body environment collision rate `a^{[2]}(u_1, u_2)`. -/
  rateEnv2 : Ω → Ω → ℝ
  /-- Uniform upper bound `a^{[2]}_*` on `rateEnv2`. -/
  rateEnv2Bound : ℝ
  /-- Two-body environment transition kernel `A^{[2]}(v; u_1, u_2)`. -/
  kernelEnv2 : Ω → Ω → Ω → ℝ
  /-- Joint measurability of `rateEnv2`. -/
  measurable_rateEnv2 : Measurable (Function.uncurry rateEnv2)
  /-- Nonnegativity of `rateEnv2`. -/
  rateEnv2_nonneg : ∀ u₁ u₂, 0 ≤ rateEnv2 u₁ u₂
  /-- Uniform boundedness of `rateEnv2`. -/
  rateEnv2_le : ∀ u₁ u₂, rateEnv2 u₁ u₂ ≤ rateEnv2Bound
  /-- Joint measurability of `kernelEnv2`. -/
  measurable_kernelEnv2 : Measurable fun p : Ω × Ω × Ω ↦ kernelEnv2 p.1 p.2.1 p.2.2
  /-- Nonnegativity of `kernelEnv2`. -/
  kernelEnv2_nonneg : ∀ v u₁ u₂, 0 ≤ kernelEnv2 v u₁ u₂
  /-- Markov normalization `∫ A^{[2]}(v; u_1, u_2) dμ(v) = 1`. -/
  integral_kernelEnv2 : ∀ u₁ u₂, ∫ v, kernelEnv2 v u₁ u₂ ∂μ = 1
  /-- Pairwise tracer-environment interaction rate `a^{[◇+1]}(u, u_1)`. -/
  rateInt : Ω → Ω → ℝ
  /-- Uniform upper bound `a^{[◇+1]}_*` on `rateInt`. -/
  rateIntBound : ℝ
  /-- Pairwise tracer-environment transition kernel `A^{[◇+1]}(v; u, u_1)`. -/
  kernelInt : Ω → Ω → Ω → ℝ
  /-- Joint measurability of `rateInt`. -/
  measurable_rateInt : Measurable (Function.uncurry rateInt)
  /-- Nonnegativity of `rateInt`. -/
  rateInt_nonneg : ∀ u u₁, 0 ≤ rateInt u u₁
  /-- Uniform boundedness of `rateInt`. -/
  rateInt_le : ∀ u u₁, rateInt u u₁ ≤ rateIntBound
  /-- Joint measurability of `kernelInt`. -/
  measurable_kernelInt : Measurable fun p : Ω × Ω × Ω ↦ kernelInt p.1 p.2.1 p.2.2
  /-- Nonnegativity of `kernelInt`. -/
  kernelInt_nonneg : ∀ v u u₁, 0 ≤ kernelInt v u u₁
  /-- Markov normalization `∫ A^{[◇+1]}(v; u, u_1) dμ(v) = 1`. -/
  integral_kernelInt : ∀ u u₁, ∫ v, kernelInt v u u₁ ∂μ = 1

/-- Canonical realization of a `TwoBodyOpenSystem` as a `ManyBodyOpenSystem` with `M = 2`. -/
def TwoBodyOpenSystem.toManyBody {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (sys : TwoBodyOpenSystem Ω μ) : ManyBodyOpenSystem Ω μ 2 where
  rateTracer := sys.rateTracer
  rateTracerBound := sys.rateTracerBound
  kernelTracer := sys.kernelTracer
  measurable_rateTracer := sys.measurable_rateTracer
  rateTracer_nonneg := sys.rateTracer_nonneg
  rateTracer_le := sys.rateTracer_le
  measurable_kernelTracer := sys.measurable_kernelTracer
  kernelTracer_nonneg := sys.kernelTracer_nonneg
  integral_kernelTracer := sys.integral_kernelTracer
  rateEnv
    | ⟨0, _⟩ => fun z ↦ sys.rateEnv1 (z 0)
    | ⟨1, _⟩ => fun z ↦ sys.rateEnv2 (z 0) (z 1)
  rateEnvBound
    | ⟨0, _⟩ => sys.rateEnv1Bound
    | ⟨1, _⟩ => sys.rateEnv2Bound
  kernelEnv
    | ⟨0, _⟩ => fun v z ↦ sys.kernelEnv1 v (z 0)
    | ⟨1, _⟩ => fun v z ↦ sys.kernelEnv2 v (z 0) (z 1)
  measurable_rateEnv
    | ⟨0, _⟩ => sys.measurable_rateEnv1.comp (by fun_prop : Measurable fun z : Fin 1 → Ω ↦ z 0)
    | ⟨1, _⟩ => sys.measurable_rateEnv2.comp
        (by fun_prop : Measurable fun z : Fin 2 → Ω ↦ (z 0, z 1))
  rateEnv_nonneg
    | ⟨0, _⟩ => fun z ↦ sys.rateEnv1_nonneg (z 0)
    | ⟨1, _⟩ => fun z ↦ sys.rateEnv2_nonneg (z 0) (z 1)
  rateEnv_le
    | ⟨0, _⟩ => fun z ↦ sys.rateEnv1_le (z 0)
    | ⟨1, _⟩ => fun z ↦ sys.rateEnv2_le (z 0) (z 1)
  measurable_kernelEnv
    | ⟨0, _⟩ => sys.measurable_kernelEnv1.comp
        (by fun_prop : Measurable fun p : Ω × (Fin 1 → Ω) ↦ (p.1, p.2 0))
    | ⟨1, _⟩ => sys.measurable_kernelEnv2.comp
        (by fun_prop : Measurable fun p : Ω × (Fin 2 → Ω) ↦ (p.1, p.2 0, p.2 1))
  kernelEnv_nonneg
    | ⟨0, _⟩ => fun v z ↦ sys.kernelEnv1_nonneg v (z 0)
    | ⟨1, _⟩ => fun v z ↦ sys.kernelEnv2_nonneg v (z 0) (z 1)
  integral_kernelEnv
    | ⟨0, _⟩ => fun z ↦ sys.integral_kernelEnv1 (z 0)
    | ⟨1, _⟩ => fun z ↦ sys.integral_kernelEnv2 (z 0) (z 1)
  rateInt
    | ⟨0, _⟩ => fun u z ↦ sys.rateInt u (z 0)
  rateIntBound
    | ⟨0, _⟩ => sys.rateIntBound
  kernelInt
    | ⟨0, _⟩ => fun v u z ↦ sys.kernelInt v u (z 0)
  measurable_rateInt
    | ⟨0, _⟩ => sys.measurable_rateInt.comp
        (by fun_prop : Measurable fun p : Ω × (Fin 1 → Ω) ↦ (p.1, p.2 0))
  rateInt_nonneg
    | ⟨0, _⟩ => fun u z ↦ sys.rateInt_nonneg u (z 0)
  rateInt_le
    | ⟨0, _⟩ => fun u z ↦ sys.rateInt_le u (z 0)
  measurable_kernelInt
    | ⟨0, _⟩ => sys.measurable_kernelInt.comp
        (by fun_prop : Measurable fun p : Ω × Ω × (Fin 1 → Ω) ↦ (p.1, p.2.1, p.2.2 0))
  kernelInt_nonneg
    | ⟨0, _⟩ => fun v u z ↦ sys.kernelInt_nonneg v u (z 0)
  integral_kernelInt
    | ⟨0, _⟩ => fun u z ↦ sys.integral_kernelInt u (z 0)

noncomputable section

/-! ### Internal Markov Jump Operator Engine -/

private structure JumpData (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) where
  a : X → ℝ
  C : ℝ
  K : Ω → X → ℝ
  upd : X → Ω → X
  ha : Measurable a
  ha_nn : ∀ x, 0 ≤ a x
  ha_le : ∀ x, a x ≤ C
  hK : Measurable (Function.uncurry K)
  hK_nn : ∀ v x, 0 ≤ K v x
  hK_int : ∀ x, ∫ v, K v x ∂μ = 1
  hupd : Measurable (Function.uncurry upd)

private lemma JumpData.integrable_kernel {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} (d : JumpData Ω X μ) (x : X) : Integrable (fun v ↦ d.K v x) μ := by
  by_contra hnot
  linarith [integral_undef hnot, d.hK_int x]

private lemma JumpData.integrable_mul {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} (d : JumpData Ω X μ) (b : BoundedBorelMap X ℝ) (x : X) :
    Integrable (fun v ↦ d.K v x * b (d.upd x v)) μ := by
  have hm_K : Measurable fun v ↦ d.K v x := d.hK.comp (measurable_id.prodMk measurable_const)
  have hm_b : Measurable fun v ↦ b (d.upd x v) :=
    b.measurable.comp (d.hupd.comp (measurable_const.prodMk measurable_id))
  refine ((d.integrable_kernel x).norm.const_mul ‖b‖).mono' (hm_K.mul hm_b).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm ‖b‖]
  exact mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b _) (abs_nonneg _)

private lemma JumpData.abs_gain_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} (d : JumpData Ω X μ) (b : BoundedBorelMap X ℝ) (x : X) :
    |∫ v, d.K v x * b (d.upd x v) ∂μ| ≤ ‖b‖ := by
  calc |∫ v, d.K v x * b (d.upd x v) ∂μ|
      ≤ ∫ v, |d.K v x * b (d.upd x v)| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun v ↦ d.K v x * b (d.upd x v))
    _ ≤ ∫ v, ‖b‖ * d.K v x ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((d.integrable_kernel x).const_mul ‖b‖) (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (d.hK_nn v x), mul_comm ‖b‖]
        exact mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b _) (d.hK_nn v x)
    _ = ‖b‖ := by rw [integral_const_mul, d.hK_int x, mul_one]

private lemma JumpData.pointwise_norm_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} (d : JumpData Ω X μ) (b : BoundedBorelMap X ℝ) (x : X) :
    ‖d.a x * ((∫ v, d.K v x * b (d.upd x v) ∂μ) - b x)‖ ≤ (2 * max d.C 0) * ‖b‖ := by
  have ha_bound : |d.a x| ≤ max d.C 0 := by
    rw [abs_of_nonneg (d.ha_nn x)]
    exact (d.ha_le x).trans (le_max_left d.C 0)
  have hdiff : |(∫ v, d.K v x * b (d.upd x v) ∂μ) - b x| ≤ 2 * ‖b‖ := by
    calc |(∫ v, d.K v x * b (d.upd x v) ∂μ) - b x|
        ≤ |∫ v, d.K v x * b (d.upd x v) ∂μ| + |b x| := abs_sub _ _
      _ ≤ ‖b‖ + ‖b‖ := add_le_add (d.abs_gain_le b x) (BoundedBorelMap.norm_coe_le_norm b x)
      _ = 2 * ‖b‖ := by ring
  rw [Real.norm_eq_abs, abs_mul]
  calc |d.a x| * |(∫ v, d.K v x * b (d.upd x v) ∂μ) - b x|
      ≤ max d.C 0 * (2 * ‖b‖) := mul_le_mul ha_bound hdiff (abs_nonneg _) (le_max_right d.C 0)
    _ = (2 * max d.C 0) * ‖b‖ := by ring

private def JumpData.toCLM {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [SigmaFinite μ] (d : JumpData Ω X μ) :
    BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        BoundedBorelMap.ofFunction
          (fun x ↦ d.a x * ((∫ v, d.K v x * b (d.upd x v) ∂μ) - b x))
          (by
            have hF : Measurable fun p : X × Ω ↦ d.K p.2 p.1 * b (d.upd p.1 p.2) :=
              (d.hK.comp measurable_swap).mul (b.measurable.comp d.hupd)
            exact d.ha.mul ((hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub
              b.measurable))
          ⟨(2 * max d.C 0) * ‖b‖, by positivity, d.pointwise_norm_le b⟩
      map_add' := fun b₁ b₂ ↦ by
        ext x
        simp only [BoundedBorelMap.ofFunction_apply, BoundedBorelMap.add_apply, mul_add]
        rw [integral_add (d.integrable_mul b₁ x) (d.integrable_mul b₂ x)]
        ring
      map_smul' := fun r b ↦ by
        ext x
        simp only [BoundedBorelMap.ofFunction_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have heq : (fun v ↦ d.K v x * (r * b (d.upd x v))) =
            fun v ↦ r * (d.K v x * b (d.upd x v)) := by ext v; ring
        rw [heq, integral_const_mul]
        ring }
    (2 * max d.C 0) fun b ↦ (BoundedBorelMap.norm_le (by positivity)).2 fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, BoundedBorelMap.ofFunction_apply] using
        d.pointwise_norm_le b x

@[simp] private lemma JumpData.toCLM_apply {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [SigmaFinite μ] (d : JumpData Ω X μ) (b : BoundedBorelMap X ℝ) (x : X) :
    d.toCLM b x = d.a x * ((∫ v, d.K v x * b (d.upd x v) ∂μ) - b x) := by
  unfold JumpData.toCLM
  simp

private lemma JumpData.toCLM_eq_zero_of_invariant {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} [SigmaFinite μ] (d : JumpData Ω X μ)
    {b : BoundedBorelMap X ℝ} (hb : ∀ x v, b (d.upd x v) = b x) : d.toCLM b = 0 := by
  ext x
  simp only [JumpData.toCLM_apply, hb x, integral_mul_const, d.hK_int x, one_mul, sub_self,
    mul_zero, BoundedBorelMap.zero_apply]

private def HasJumpShiftBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : Prop :=
  ∃ Λ : ℝ, 0 ≤ Λ ∧ ‖L + Λ • (1 : E →L[ℝ] E)‖ ≤ Λ

private lemma hasJumpShiftBound_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasJumpShiftBound (0 : E →L[ℝ] E) :=
  ⟨0, le_rfl, by simp⟩

private lemma HasJumpShiftBound.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : E →L[ℝ] E} (h₁ : HasJumpShiftBound L₁) (h₂ : HasJumpShiftBound L₂) :
    HasJumpShiftBound (L₁ + L₂) := by
  obtain ⟨Λ₁, hΛ₁, hb₁⟩ := h₁
  obtain ⟨Λ₂, hΛ₂, hb₂⟩ := h₂
  refine ⟨Λ₁ + Λ₂, add_nonneg hΛ₁ hΛ₂, ?_⟩
  have heq : (L₁ + L₂) + (Λ₁ + Λ₂) • (1 : E →L[ℝ] E) = (L₁ + Λ₁ • 1) + (L₂ + Λ₂ • 1) := by
    rw [add_smul]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hb₁ hb₂)

private lemma hasJumpShiftBound_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {L : ι → E →L[ℝ] E} (hL : ∀ i ∈ s, HasJumpShiftBound (L i)) :
    HasJumpShiftBound (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasJumpShiftBound_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma HasJumpShiftBound.smul_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] E} (h : HasJumpShiftBound L) {c : ℝ} (hc : 0 ≤ c) :
    HasJumpShiftBound (c • L) := by
  obtain ⟨Λ, hΛ, hb⟩ := h
  refine ⟨c * Λ, mul_nonneg hc hΛ, ?_⟩
  have heq : c • L + (c * Λ) • (1 : E →L[ℝ] E) = c • (L + Λ • 1) := by rw [smul_add, mul_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hb hc

private lemma JumpData.hasJumpShiftBound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [SigmaFinite μ] (d : JumpData Ω X μ) : HasJumpShiftBound d.toCLM := by
  refine ⟨max d.C 0, le_max_right d.C 0, ContinuousLinearMap.opNorm_le_bound _ (le_max_right d.C 0)
    fun b ↦ (BoundedBorelMap.norm_le (mul_nonneg (le_max_right d.C 0) (norm_nonneg b))).2
      fun x ↦ ?_⟩
  change ‖d.toCLM b x + max d.C 0 * b x‖ ≤ max d.C 0 * ‖b‖
  rw [d.toCLM_apply]
  have hrewrite : d.a x * ((∫ v, d.K v x * b (d.upd x v) ∂μ) - b x) + max d.C 0 * b x =
      d.a x * (∫ v, d.K v x * b (d.upd x v) ∂μ) + (max d.C 0 - d.a x) * b x := by ring
  have hsub : 0 ≤ max d.C 0 - d.a x := sub_nonneg.2 ((d.ha_le x).trans (le_max_left d.C 0))
  rw [hrewrite, Real.norm_eq_abs]
  calc |d.a x * (∫ v, d.K v x * b (d.upd x v) ∂μ) + (max d.C 0 - d.a x) * b x|
      ≤ |d.a x * (∫ v, d.K v x * b (d.upd x v) ∂μ)| + |(max d.C 0 - d.a x) * b x| :=
        abs_add_le _ _
    _ = d.a x * |∫ v, d.K v x * b (d.upd x v) ∂μ| + (max d.C 0 - d.a x) * |b x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (d.ha_nn x), abs_of_nonneg hsub]
    _ ≤ d.a x * ‖b‖ + (max d.C 0 - d.a x) * ‖b‖ := add_le_add
        (mul_le_mul_of_nonneg_left (d.abs_gain_le b x) (d.ha_nn x))
        (mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b x) hsub)
    _ = max d.C 0 * ‖b‖ := by ring

private lemma HasJumpShiftBound.norm_exp_smul_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L : E →L[ℝ] E} (h : HasJumpShiftBound L)
    {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • L)‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  obtain ⟨Λ, _, hΛ⟩ := h
  set B : E →L[ℝ] E := L + Λ • 1
  have hdecomp : t • L = t • B + (-(t * Λ)) • (1 : E →L[ℝ] E) := by
    simp only [B, smul_add, smul_smul, neg_smul]; abel
  have hcomm : Commute (t • B) ((-(t * Λ)) • (1 : E →L[ℝ] E)) :=
    (Commute.one_right (t • B)).smul_right (-(t * Λ))
  rw [hdecomp, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
    mul_smul_comm, mul_one, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hB : ‖NormedSpace.exp (t • B)‖ ≤ Real.exp (t * Λ) := by
    calc ‖NormedSpace.exp (t • B)‖
        ≤ Real.exp (‖B‖ * ‖t‖) :=
          TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B t
      _ ≤ Real.exp (t * Λ) := by
          rw [Real.norm_of_nonneg ht, mul_comm ‖B‖ t]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΛ ht)
  calc Real.exp (-(t * Λ)) * ‖NormedSpace.exp (t • B)‖
      ≤ Real.exp (-(t * Λ)) * Real.exp (t * Λ) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private def restrictToSubmodule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (T : V →L[ℝ] V) (hT : ∀ b ∈ S, T b ∈ S) : ↥S →L[ℝ] ↥S :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ⟨T b.1, hT b.1 b.2⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (T.map_add b₁.1 b₂.1)
      map_smul' := fun r b ↦ Subtype.ext (T.map_smul r b.1) }
    ‖T‖ fun b ↦ T.le_opNorm b.1

@[simp] private lemma coe_restrictToSubmodule_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (S : Submodule ℝ V) (T : V →L[ℝ] V) (hT : ∀ b ∈ S, T b ∈ S) (b : ↥S) :
    (restrictToSubmodule S T hT b).1 = T b.1 := rfl

private lemma HasJumpShiftBound.restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Submodule ℝ V} {T : V →L[ℝ] V} (h : HasJumpShiftBound T) (hT : ∀ b ∈ S, T b ∈ S) :
    HasJumpShiftBound (restrictToSubmodule S T hT) := by
  obtain ⟨Λ, hΛ, hb⟩ := h
  refine ⟨Λ, hΛ, ContinuousLinearMap.opNorm_le_bound _ hΛ fun b ↦ ?_⟩
  change ‖(restrictToSubmodule S T hT b).1 + Λ • b.1‖ ≤ Λ * ‖b.1‖
  rw [coe_restrictToSubmodule_apply]
  exact ((T + Λ • 1).le_opNorm b.1).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg b.1))

private lemma coe_exp_restrictToSubmodule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (S : Submodule ℝ V) [CompleteSpace ↥S] (T : V →L[ℝ] V)
    (hT : ∀ b ∈ S, T b ∈ S) (t : ℝ) (b : ↥S) :
    (NormedSpace.exp (t • restrictToSubmodule S T hT) b).1 = NormedSpace.exp (t • T) b.1 := by
  set T_S := restrictToSubmodule S T hT
  have hpow : ∀ k : ℕ, (((t • T_S) ^ k) b).1 = ((t • T) ^ k) b.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul,
        coe_restrictToSubmodule_apply, ih]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T_S)).mapL
    (ContinuousLinearMap.apply ℝ ↥S b)).mapL S.subtypeL
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)).mapL
    (ContinuousLinearMap.apply ℝ V b.1)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  change ((k !⁻¹ : ℝ) • (((t • T_S) ^ k) b)).1 = (k !⁻¹ : ℝ) • (((t • T) ^ k) b.1)
  rw [Submodule.coe_smul, hpow k]

/-! ### Coordinate Support and Fubini Disjoint Commutation -/

private def coordRead {Ω : Type*} {n : ℕ} (x : Config Ω n) : Option (Fin n) → Ω
  | none => x.1
  | some i => x.2 i

private lemma config_ext_coordRead {Ω : Type*} {n : ℕ} {x y : Config Ω n}
    (h : ∀ c : Option (Fin n), coordRead x c = coordRead y c) : x = y :=
  Prod.ext (h none) (funext fun i ↦ h (some i))

private structure JumpData.IsSupported {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (d : JumpData Ω (Config Ω n) μ) (S : Set (Option (Fin n))) : Prop where
  rate_congr : ∀ x y : Config Ω n, (∀ c ∈ S, coordRead x c = coordRead y c) → d.a x = d.a y
  kernel_congr : ∀ v (x y : Config Ω n),
    (∀ c ∈ S, coordRead x c = coordRead y c) → d.K v x = d.K v y
  upd_outside : ∀ (x : Config Ω n) (v : Ω) (c : Option (Fin n)),
    c ∉ S → coordRead (d.upd x v) c = coordRead x c
  upd_congr_on : ∀ (x y : Config Ω n) (v : Ω),
    (∀ c ∈ S, coordRead x c = coordRead y c) →
    ∀ c ∈ S, coordRead (d.upd x v) c = coordRead (d.upd y v) c

private lemma JumpData.IsSupported.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {d : JumpData Ω (Config Ω n) μ} {S T : Set (Option (Fin n))}
    (h : d.IsSupported S) (hST : S ⊆ T) : d.IsSupported T where
  rate_congr x y hxy := h.rate_congr x y fun c hc ↦ hxy c (hST hc)
  kernel_congr v x y hxy := h.kernel_congr v x y fun c hc ↦ hxy c (hST hc)
  upd_outside x v c hcT := h.upd_outside x v c fun hcS ↦ hcT (hST hcS)
  upd_congr_on x y v hxy c hcT := by
    by_cases hcS : c ∈ S
    · exact h.upd_congr_on x y v (fun c' hc' ↦ hxy c' (hST hc')) c hcS
    · exact (h.upd_outside x v c hcS).trans ((hxy c hcT).trans (h.upd_outside y v c hcS).symm)

private lemma gain_comm_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (d₁ d₂ : JumpData Ω (Config Ω n) μ) (b : BoundedBorelMap (Config Ω n) ℝ)
    (x : Config Ω n) (ha₂ : ∀ v₁, d₂.a (d₁.upd x v₁) = d₂.a x)
    (hK₂ : ∀ v₁ v₂, d₂.K v₂ (d₁.upd x v₁) = d₂.K v₂ x)
    (G : Ω → Ω → ℝ) (hG : ∀ v₁ v₂, G v₁ v₂ = d₁.K v₁ x * d₂.K v₂ x * b (d₂.upd (d₁.upd x v₁) v₂))
    (hintG : Integrable (fun v₁ ↦ ∫ v₂, G v₁ v₂ ∂μ) μ) :
    ∫ v₁, d₁.K v₁ x *
      (d₂.a (d₁.upd x v₁) * ((∫ v₂, d₂.K v₂ (d₁.upd x v₁) * b (d₂.upd (d₁.upd x v₁) v₂) ∂μ) -
        b (d₁.upd x v₁))) ∂μ =
      d₂.a x * ((∫ v₁, ∫ v₂, G v₁ v₂ ∂μ ∂μ) - ∫ v₁, d₁.K v₁ x * b (d₁.upd x v₁) ∂μ) := by
  have hcongr : (fun v₁ ↦ d₁.K v₁ x *
      (d₂.a (d₁.upd x v₁) * ((∫ v₂, d₂.K v₂ (d₁.upd x v₁) * b (d₂.upd (d₁.upd x v₁) v₂) ∂μ) -
        b (d₁.upd x v₁)))) =
      fun v₁ ↦ d₂.a x * ((∫ v₂, G v₁ v₂ ∂μ) - d₁.K v₁ x * b (d₁.upd x v₁)) := by
    ext v₁
    rw [ha₂ v₁, mul_left_comm (d₁.K v₁ x) (d₂.a x), mul_sub]
    simp only [hK₂ v₁]
    rw [← integral_const_mul]
    have hint_eq : (fun v₂ ↦ d₁.K v₁ x * (d₂.K v₂ x * b (d₂.upd (d₁.upd x v₁) v₂))) =
        fun v₂ ↦ G v₁ v₂ := by ext v₂; rw [hG]; ring
    rw [hint_eq]
  rw [hcongr, integral_const_mul, integral_sub hintG (d₁.integrable_mul b x)]

private lemma commute_toCLM_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {n : ℕ} {S₁ S₂ : Set (Option (Fin n))}
    (hdisj : Disjoint S₁ S₂) {d₁ d₂ : JumpData Ω (Config Ω n) μ}
    (hsup₁ : d₁.IsSupported S₁) (hsup₂ : d₂.IsSupported S₂) :
    Commute d₁.toCLM d₂.toCLM := by
  have hag₁ : ∀ x v₂, ∀ c ∈ S₁, coordRead (d₂.upd x v₂) c = coordRead x c :=
    fun x v₂ c hc₁ ↦ hsup₂.upd_outside x v₂ c (Set.disjoint_left.1 hdisj hc₁)
  have hag₂ : ∀ x v₁, ∀ c ∈ S₂, coordRead (d₁.upd x v₁) c = coordRead x c :=
    fun x v₁ c hc₂ ↦ hsup₁.upd_outside x v₁ c (Set.disjoint_right.1 hdisj hc₂)
  have hupd_comm : ∀ x v₁ v₂, d₂.upd (d₁.upd x v₁) v₂ = d₁.upd (d₂.upd x v₂) v₁ := by
    intro x v₁ v₂
    refine config_ext_coordRead fun c ↦ ?_
    by_cases hc₁ : c ∈ S₁
    · exact (hsup₂.upd_outside (d₁.upd x v₁) v₂ c (Set.disjoint_left.1 hdisj hc₁)).trans
        (hsup₁.upd_congr_on x (d₂.upd x v₂) v₁ (fun c' hc' ↦ (hag₁ x v₂ c' hc').symm) c hc₁)
    · by_cases hc₂ : c ∈ S₂
      · exact (hsup₂.upd_congr_on (d₁.upd x v₁) x v₂ (hag₂ x v₁) c hc₂).trans
          (hsup₁.upd_outside (d₂.upd x v₂) v₁ c hc₁).symm
      · rw [hsup₂.upd_outside _ v₂ c hc₂, hsup₁.upd_outside _ v₁ c hc₁,
          hsup₁.upd_outside _ v₁ c hc₁, hsup₂.upd_outside _ v₂ c hc₂]
  rw [Commute, SemiconjBy]
  ext b x
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, JumpData.toCLM_apply]
  let G : Ω → Ω → ℝ := fun v₁ v₂ ↦ d₁.K v₁ x * d₂.K v₂ x * b (d₁.upd (d₂.upd x v₂) v₁)
  have hint_prod : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hm₁ : Measurable fun p : Ω × Ω ↦ d₁.K p.1 x :=
      d₁.hK.comp (measurable_fst.prodMk measurable_const)
    have hm₂ : Measurable fun p : Ω × Ω ↦ d₂.K p.2 x :=
      d₂.hK.comp (measurable_snd.prodMk measurable_const)
    have hm_upd : Measurable fun p : Ω × Ω ↦ b (d₁.upd (d₂.upd x p.2) p.1) :=
      b.measurable.comp (d₁.hupd.comp
        ((d₂.hupd.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst))
    refine (((d₁.integrable_kernel x).mul_prod (d₂.integrable_kernel x)).norm.const_mul ‖b‖).mono'
      ((hm₁.mul hm₂).mul hm_upd).aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry, G]
    rw [norm_mul, mul_comm ‖b‖]
    exact mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b _) (norm_nonneg _)
  rw [gain_comm_step d₁ d₂ b x (fun v₁ ↦ hsup₂.rate_congr _ _ (hag₂ x v₁))
      (fun v₁ v₂ ↦ hsup₂.kernel_congr v₂ _ _ (hag₂ x v₁)) G
      (fun v₁ v₂ ↦ by simp only [G, hupd_comm x v₁ v₂]) hint_prod.integral_prod_left,
    gain_comm_step d₂ d₁ b x (fun v₂ ↦ hsup₁.rate_congr _ _ (hag₁ x v₂))
      (fun v₂ v₁ ↦ hsup₁.kernel_congr v₁ _ _ (hag₁ x v₂)) (fun v₂ v₁ ↦ G v₁ v₂)
      (fun v₂ v₁ ↦ by simp only [G]; ring) hint_prod.integral_prod_right,
    integral_integral_swap hint_prod]
  ring

private inductive InCoordSpan {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {n : ℕ} (S : Set (Option (Fin n))) :
    (BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ) → Prop where
  | jump {S' : Set (Option (Fin n))} (d : JumpData Ω (Config Ω n) μ)
      (hS' : S' ⊆ S) (hsup : d.IsSupported S') : InCoordSpan μ S d.toCLM
  | zero : InCoordSpan μ S 0
  | add {L₁ L₂} : InCoordSpan μ S L₁ → InCoordSpan μ S L₂ → InCoordSpan μ S (L₁ + L₂)
  | smul (c : ℝ) {L} : InCoordSpan μ S L → InCoordSpan μ S (c • L)

private lemma InCoordSpan.sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {n : ℕ} {S : Set (Option (Fin n))} (s : Finset ι)
    {L : ι → BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ}
    (hL : ∀ i ∈ s, InCoordSpan μ S (L i)) : InCoordSpan μ S (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InCoordSpan.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma InCoordSpan.commute_of_disjoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {n : ℕ} {S₁ S₂ : Set (Option (Fin n))} (hdisj : Disjoint S₁ S₂)
    {L₁ L₂ : BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ}
    (h₁ : InCoordSpan μ S₁ L₁) (h₂ : InCoordSpan μ S₂ L₂) : Commute L₁ L₂ := by
  induction h₁ with
  | jump d₁ hS₁ hsup₁ =>
    induction h₂ with
    | jump d₂ hS₂ hsup₂ =>
      exact commute_toCLM_of_disjoint hdisj (hsup₁.mono hS₁) (hsup₂.mono hS₂)
    | zero => exact Commute.zero_right _
    | add _ _ ih₁ ih₂ => exact ih₁.add_right ih₂
    | smul c _ ih => exact ih.smul_right c
  | zero => exact Commute.zero_left _
  | add _ _ ih₁ ih₂ => exact ih₁.add_left ih₂
  | smul c _ ih => exact ih.smul_left c

private lemma measurable_updTracer {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} :
    Measurable (Function.uncurry fun (x : Config Ω n) (v : Ω) ↦ ((v, x.2) : Config Ω n)) :=
  measurable_snd.prodMk (measurable_snd.comp measurable_fst)

private lemma measurable_updEnv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (i : Fin n) :
    Measurable (Function.uncurry fun (x : Config Ω n) (v : Ω) ↦
      ((x.1, Function.update x.2 i v) : Config Ω n)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji
    simpa only [Function.uncurry, Function.update_self] using
      (measurable_snd : Measurable fun p : Config Ω n × Ω ↦ p.2)
  · simpa only [Function.uncurry, Function.update_of_ne hji] using
      (by fun_prop : Measurable fun p : Config Ω n × Ω ↦ p.1.2 j)

private lemma isSupported_tracerJump {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {S : Set (Option (Fin n))} (hnone : none ∈ S) (d : JumpData Ω (Config Ω n) μ)
    (hupd : d.upd = fun (x : Config Ω n) v ↦ (v, x.2))
    (ha : ∀ x y, (∀ c ∈ S, coordRead x c = coordRead y c) → d.a x = d.a y)
    (hK : ∀ v x y, (∀ c ∈ S, coordRead x c = coordRead y c) → d.K v x = d.K v y) :
    d.IsSupported S where
  rate_congr := ha
  kernel_congr := hK
  upd_outside x v c hc := by
    rw [hupd]
    cases c with
    | none => exact False.elim (hc hnone)
    | some _ => rfl
  upd_congr_on x y v hxy c hc := by
    rw [hupd]
    cases c with
    | none => rfl
    | some i => exact hxy (some i) hc

private lemma isSupported_envJump {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {S : Set (Option (Fin n))} {i : Fin n} (hi : some i ∈ S) (d : JumpData Ω (Config Ω n) μ)
    (hupd : d.upd = fun (x : Config Ω n) v ↦ (x.1, Function.update x.2 i v))
    (ha : ∀ x y, (∀ c ∈ S, coordRead x c = coordRead y c) → d.a x = d.a y)
    (hK : ∀ v x y, (∀ c ∈ S, coordRead x c = coordRead y c) → d.K v x = d.K v y) :
    d.IsSupported S where
  rate_congr := ha
  kernel_congr := hK
  upd_outside x v c hc := by
    rw [hupd]
    cases c with
    | none => rfl
    | some j =>
      have hji : j ≠ i := fun h ↦ hc (h ▸ hi)
      exact Function.update_of_ne hji v x.2
  upd_congr_on x y v hxy c hc := by
    rw [hupd]
    cases c with
    | none => exact hxy none hc
    | some j =>
      by_cases hji : j = i
      · subst hji
        change Function.update x.2 j v j = Function.update y.2 j v j
        rw [Function.update_self, Function.update_self]
      · change Function.update x.2 i v j = Function.update y.2 i v j
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hxy (some j) hc

private lemma permuteEnv_update {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config Ω n)
    (i : Fin n) (v : Ω) :
    permuteEnv σ (x.1, Function.update x.2 (σ i) v) =
      (x.1, Function.update (permuteEnv σ x).2 i v) := by
  rw [permuteEnv_apply, permuteEnv_apply]
  ext j
  · rfl
  · dsimp only
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Function.update_of_ne (σ.injective.ne hji)]

private def embPostcompEquiv {k n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) where
  toFun e := e.trans σ.toEmbedding
  invFun e := e.trans σ.symm.toEmbedding
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

private def embFin1Equiv (n : ℕ) : (Fin 1 ↪ Fin n) ≃ Fin n where
  toFun e := e 0
  invFun i := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  left_inv e := Function.Embedding.ext fun k ↦ congrArg e (Subsingleton.elim 0 k)
  right_inv _ := rfl

private def embFin2Equiv (n : ℕ) :
    (Fin 2 ↪ Fin n) ≃ Σ i₁ : Fin n, {i₂ : Fin n // i₂ ∈ Finset.univ.erase i₁} where
  toFun e := ⟨e 0, ⟨e 1, Finset.mem_erase.2 ⟨fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := e.injective h.symm
    exact absurd h01 (by decide), Finset.mem_univ _⟩⟩⟩
  invFun p := ⟨fun k ↦ if k = 0 then p.1 else p.2.1, fun a b hab ↦ by
    have hne : p.2.1 ≠ p.1 := (Finset.mem_erase.1 p.2.2).1
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hab hne.symm
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hab hne⟩
  left_inv e := Function.Embedding.ext fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv _ := by ext <;> rfl

/-! ### Elementary and Subset-Restricted Two-Body Observable Liouville Operators -/

section TwoBodyOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def tracerJumpData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) :
    JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ sys.rateTracer x.1, sys.rateTracerBound, fun v x ↦ sys.kernelTracer v x.1,
    fun x v ↦ (v, x.2), sys.measurable_rateTracer.comp measurable_fst,
    fun x ↦ sys.rateTracer_nonneg x.1, fun x ↦ sys.rateTracer_le x.1,
    sys.measurable_kernelTracer.comp
      (by fun_prop : Measurable fun p : Ω × Config Ω n ↦ (p.1, p.2.1)),
    fun v x ↦ sys.kernelTracer_nonneg v x.1, fun x ↦ sys.integral_kernelTracer x.1,
    measurable_updTracer⟩

private def env1JumpData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ sys.rateEnv1 (x.2 i), sys.rateEnv1Bound, fun v x ↦ sys.kernelEnv1 v (x.2 i),
    fun x v ↦ (x.1, Function.update x.2 i v),
    sys.measurable_rateEnv1.comp (by fun_prop : Measurable fun x : Config Ω n ↦ x.2 i),
    fun x ↦ sys.rateEnv1_nonneg (x.2 i), fun x ↦ sys.rateEnv1_le (x.2 i),
    sys.measurable_kernelEnv1.comp
      (by fun_prop : Measurable fun p : Ω × Config Ω n ↦ (p.1, p.2.2 i)),
    fun v x ↦ sys.kernelEnv1_nonneg v (x.2 i), fun x ↦ sys.integral_kernelEnv1 (x.2 i),
    measurable_updEnv i⟩

private def env2JumpData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i₁ i₂ : Fin n) :
    JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ sys.rateEnv2 (x.2 i₁) (x.2 i₂), sys.rateEnv2Bound,
    fun v x ↦ sys.kernelEnv2 v (x.2 i₁) (x.2 i₂), fun x v ↦ (x.1, Function.update x.2 i₁ v),
    sys.measurable_rateEnv2.comp (by fun_prop : Measurable fun x : Config Ω n ↦ (x.2 i₁, x.2 i₂)),
    fun x ↦ sys.rateEnv2_nonneg (x.2 i₁) (x.2 i₂), fun x ↦ sys.rateEnv2_le (x.2 i₁) (x.2 i₂),
    sys.measurable_kernelEnv2.comp
      (by fun_prop : Measurable fun p : Ω × Config Ω n ↦ (p.1, p.2.2 i₁, p.2.2 i₂)),
    fun v x ↦ sys.kernelEnv2_nonneg v (x.2 i₁) (x.2 i₂),
    fun x ↦ sys.integral_kernelEnv2 (x.2 i₁) (x.2 i₂), measurable_updEnv i₁⟩

private def intJumpData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ sys.rateInt x.1 (x.2 i), sys.rateIntBound, fun v x ↦ sys.kernelInt v x.1 (x.2 i),
    fun x v ↦ (v, x.2),
    sys.measurable_rateInt.comp (by fun_prop : Measurable fun x : Config Ω n ↦ (x.1, x.2 i)),
    fun x ↦ sys.rateInt_nonneg x.1 (x.2 i), fun x ↦ sys.rateInt_le x.1 (x.2 i),
    sys.measurable_kernelInt.comp
      (by fun_prop : Measurable fun p : Ω × Config Ω n ↦ (p.1, p.2.1, p.2.2 i)),
    fun v x ↦ sys.kernelInt_nonneg v x.1 (x.2 i), fun x ↦ sys.integral_kernelInt x.1 (x.2 i),
    measurable_updTracer⟩

/-- Elementary free tracer Liouville operator `Λ_s(◇)` on `BoundedBorelMap (Config Ω n) ℝ`. -/
def obsTracerOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (tracerJumpData sys).toCLM

@[simp] theorem obsTracerOp_apply {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    (b : BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    obsTracerOp sys b x =
      sys.rateTracer x.1 * ((∫ v, sys.kernelTracer v x.1 * b (v, x.2) ∂μ) - b x) := by
  unfold obsTracerOp tracerJumpData; simp

/-- Elementary one-body environment Liouville operator `Λ^{[1]}(i)` acting on coordinate `i`. -/
def obsEnv1Op {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (env1JumpData sys i).toCLM

@[simp] theorem obsEnv1Op_apply {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (b : BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    obsEnv1Op sys i b x = sys.rateEnv1 (x.2 i) *
      ((∫ v, sys.kernelEnv1 v (x.2 i) * b (x.1, Function.update x.2 i v) ∂μ) - b x) := by
  unfold obsEnv1Op env1JumpData; simp

/-- Elementary two-body environment collision operator `Λ^{[2]}(i₁, i₂)` updating entity `i₁`
via interaction with entity `i₂`. -/
def obsEnv2Op {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i₁ i₂ : Fin n) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (env2JumpData sys i₁ i₂).toCLM

@[simp] theorem obsEnv2Op_apply {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i₁ i₂ : Fin n)
    (b : BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    obsEnv2Op sys i₁ i₂ b x = sys.rateEnv2 (x.2 i₁) (x.2 i₂) *
      ((∫ v, sys.kernelEnv2 v (x.2 i₁) (x.2 i₂) * b (x.1, Function.update x.2 i₁ v) ∂μ) -
        b x) := by
  unfold obsEnv2Op env2JumpData; simp

/-- Elementary tracer-environment interaction operator `Λ^{[◇+1]}(◇, i)` updating the tracer
entity via interaction with environment entity `i`. -/
def obsIntOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (intJumpData sys i).toCLM

@[simp] theorem obsIntOp_apply {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (b : BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    obsIntOp sys i b x = sys.rateInt x.1 (x.2 i) *
      ((∫ v, sys.kernelInt v x.1 (x.2 i) * b (v, x.2) ∂μ) - b x) := by
  unfold obsIntOp intJumpData; simp

/-- Subset-restricted two-body Liouville generator acting on environment indices `W ⊆ Fin n` and
optionally including the tracer (`◇`) when `hasTracer = true`. -/
def obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (hasTracer : Bool)
    (W : Finset (Fin n)) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (if hasTracer then obsTracerOp sys + ε • ∑ i ∈ W, obsIntOp sys i else 0) +
    ∑ i ∈ W, obsEnv1Op sys i +
    ∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, obsEnv2Op sys i₁ i₂

/-- Unfolding identity for `obsSubsetGenerator`. -/
theorem obsSubsetGenerator_def {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) :
    obsSubsetGenerator sys ε hasTracer W =
      (if hasTracer then obsTracerOp sys + ε • ∑ i ∈ W, obsIntOp sys i else 0) +
        ∑ i ∈ W, obsEnv1Op sys i +
        ∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, obsEnv2Op sys i₁ i₂ := by
  unfold obsSubsetGenerator; rfl

private lemma hasJumpShiftBound_obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hasTracer : Bool) (W : Finset (Fin n)) :
    HasJumpShiftBound (E := BoundedBorelMap (Config Ω n) ℝ)
      (obsSubsetGenerator sys ε hasTracer W) := by
  unfold obsSubsetGenerator obsTracerOp obsIntOp obsEnv1Op obsEnv2Op
  let E := BoundedBorelMap (Config Ω n) ℝ
  have h0 : HasJumpShiftBound
      (if hasTracer then (tracerJumpData (n := n) sys).toCLM +
        ε • ∑ i ∈ W, (intJumpData sys i).toCLM else 0) := by
    cases hasTracer
    · simpa using hasJumpShiftBound_zero (E := E)
    · simpa using (tracerJumpData (n := n) sys).hasJumpShiftBound.add
        ((hasJumpShiftBound_sum (E := E) W fun i _ ↦
          (intJumpData sys i).hasJumpShiftBound).smul_of_nonneg hε)
  exact (h0.add
    (hasJumpShiftBound_sum (E := E) W fun i _ ↦ (env1JumpData sys i).hasJumpShiftBound)).add
      (hasJumpShiftBound_sum (E := E) W fun i₁ _ ↦
        hasJumpShiftBound_sum (E := E) (W.erase i₁) fun i₂ _ ↦
          (env2JumpData sys i₁ i₂).hasJumpShiftBound)

/-- Markov contraction bound for the exponential of `obsSubsetGenerator` when `0 ≤ ε` and
`0 ≤ t`. -/
theorem norm_exp_obsSubsetGenerator_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hasTracer : Bool) (W : Finset (Fin n)) :
    ‖NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W)‖ ≤ 1 :=
  (hasJumpShiftBound_obsSubsetGenerator sys hε hasTracer W).norm_exp_smul_le_one ht

private def coordSet {n : ℕ} (hasTracer : Bool) (W : Finset (Fin n)) : Set (Option (Fin n)) :=
  {c | match c with | none => hasTracer = true | some i => i ∈ W}

private lemma inCoordSpan_obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) :
    InCoordSpan μ (coordSet hasTracer W) (obsSubsetGenerator sys ε hasTracer W) := by
  unfold obsSubsetGenerator obsTracerOp obsIntOp obsEnv1Op obsEnv2Op
  have hEnv1 : ∀ i ∈ W, InCoordSpan μ (coordSet hasTracer W) (env1JumpData sys i).toCLM :=
    fun i hi ↦ InCoordSpan.jump (env1JumpData sys i) subset_rfl
      (isSupported_envJump hi _ rfl
        (fun x y hxy ↦ congrArg sys.rateEnv1 (hxy (some i) hi))
        (fun v x y hxy ↦ congrArg (sys.kernelEnv1 v) (hxy (some i) hi)))
  have hEnv2 : ∀ i₁ ∈ W, ∀ i₂ ∈ W.erase i₁,
      InCoordSpan μ (coordSet hasTracer W) (env2JumpData sys i₁ i₂).toCLM :=
    fun i₁ hi₁ i₂ hi₂ ↦
      let hi₂W : i₂ ∈ W := Finset.mem_of_mem_erase hi₂
      InCoordSpan.jump (env2JumpData sys i₁ i₂) subset_rfl
        (isSupported_envJump hi₁ _ rfl
          (fun x y hxy ↦ congrArg₂ sys.rateEnv2 (hxy (some i₁) hi₁) (hxy (some i₂) hi₂W))
          (fun v x y hxy ↦ congrArg₂ (sys.kernelEnv2 v) (hxy (some i₁) hi₁)
            (hxy (some i₂) hi₂W)))
  have h0 : InCoordSpan μ (coordSet hasTracer W)
      (if hasTracer then (tracerJumpData (n := n) sys).toCLM +
        ε • ∑ i ∈ W, (intJumpData sys i).toCLM else 0) := by
    cases hasTracer
    · simpa using InCoordSpan.zero
    · simp only [↓reduceIte]
      have hnone : (none : Option (Fin n)) ∈ coordSet true W := rfl
      have hTr : InCoordSpan μ (coordSet true W) (tracerJumpData (n := n) sys).toCLM :=
        InCoordSpan.jump (tracerJumpData sys) subset_rfl
          (isSupported_tracerJump hnone _ rfl
            (fun x y hxy ↦ congrArg sys.rateTracer (hxy none hnone))
            (fun v x y hxy ↦ congrArg (sys.kernelTracer v) (hxy none hnone)))
      have hInt : ∀ i ∈ W, InCoordSpan μ (coordSet true W) (intJumpData sys i).toCLM :=
        fun i hi ↦ InCoordSpan.jump (intJumpData sys i) subset_rfl
          (isSupported_tracerJump hnone _ rfl
            (fun x y hxy ↦ congrArg₂ sys.rateInt (hxy none hnone) (hxy (some i) hi))
            (fun v x y hxy ↦ congrArg₂ (sys.kernelInt v) (hxy none hnone) (hxy (some i) hi)))
      exact hTr.add ((InCoordSpan.sum μ W hInt).smul ε)
  exact (h0.add (InCoordSpan.sum μ W hEnv1)).add
    (InCoordSpan.sum μ W fun i₁ hi₁ ↦ InCoordSpan.sum μ (W.erase i₁) (hEnv2 i₁ hi₁))

/-- Subset-restricted Liouville generators on disjoint particle subsets commute. -/
theorem commute_obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {hasTracer₁ hasTracer₂ : Bool} {W₁ W₂ : Finset (Fin n)}
    (htr : (hasTracer₁ && hasTracer₂) = false) (hW : Disjoint W₁ W₂) :
    Commute (obsSubsetGenerator sys ε hasTracer₁ W₁)
      (obsSubsetGenerator sys ε hasTracer₂ W₂) := by
  refine InCoordSpan.commute_of_disjoint μ ?_
    (inCoordSpan_obsSubsetGenerator sys ε hasTracer₁ W₁)
    (inCoordSpan_obsSubsetGenerator sys ε hasTracer₂ W₂)
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  cases c with
  | none =>
    change hasTracer₁ = true at hc₁
    change hasTracer₂ = true at hc₂
    rw [hc₁, hc₂] at htr
    exact Bool.noConfusion htr
  | some i => exact Finset.disjoint_left.1 hW hc₁ hc₂

/-- Semigroup exponentials of subset-restricted Liouville generators on disjoint particle subsets
commute. -/
theorem commute_exp_obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε t₁ t₂ : ℝ)
    {hasTracer₁ hasTracer₂ : Bool} {W₁ W₂ : Finset (Fin n)}
    (htr : (hasTracer₁ && hasTracer₂) = false) (hW : Disjoint W₁ W₂) :
    Commute (NormedSpace.exp (t₁ • obsSubsetGenerator sys ε hasTracer₁ W₁))
      (NormedSpace.exp (t₂ • obsSubsetGenerator sys ε hasTracer₂ W₂)) :=
  (((commute_obsSubsetGenerator sys ε htr hW).smul_left t₁).smul_right t₂).exp

/-- A bounded Borel observable independent of the coordinates in `(hasTracer, W)` lies in the
kernel of `obsSubsetGenerator sys ε hasTracer W`. -/
theorem obsSubsetGenerator_apply_eq_zero {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) {b : BoundedBorelMap (Config Ω n) ℝ}
    (htr : hasTracer = true → ∀ x v, b (v, x.2) = b x)
    (hW : ∀ i ∈ W, ∀ x v, b (x.1, Function.update x.2 i v) = b x) :
    obsSubsetGenerator sys ε hasTracer W b = 0 := by
  have hsum0 : ∀ {ι : Type} (s : Finset ι)
      (F : ι → BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ),
      (∀ i ∈ s, F i b = 0) → (∑ i ∈ s, F i) b = 0 := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply,
        hF a (Finset.mem_insert_self a s),
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), add_zero]
  have h1 : (∑ i ∈ W, obsEnv1Op sys i) b = 0 := hsum0 W _ fun i hi ↦ by
    unfold obsEnv1Op; exact (env1JumpData sys i).toCLM_eq_zero_of_invariant (hW i hi)
  have h2 : (∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, obsEnv2Op sys i₁ i₂) b = 0 :=
    hsum0 W _ fun i₁ hi₁ ↦ hsum0 (W.erase i₁) _ fun i₂ _ ↦ by
      unfold obsEnv2Op; exact (env2JumpData sys i₁ i₂).toCLM_eq_zero_of_invariant (hW i₁ hi₁)
  rw [obsSubsetGenerator_def, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    h1, h2, add_zero, add_zero]
  cases hasTracer
  · rfl
  · simp only [↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
    have htr0 : obsTracerOp sys b = 0 := by
      unfold obsTracerOp; exact (tracerJumpData sys).toCLM_eq_zero_of_invariant (htr rfl)
    have hint0 : (∑ i ∈ W, obsIntOp sys i) b = 0 := hsum0 W _ fun i _ ↦ by
      unfold obsIntOp; exact (intJumpData sys i).toCLM_eq_zero_of_invariant (htr rfl)
    rw [htr0, hint0, smul_zero, add_zero]

/-- The semigroup `exp (t • obsSubsetGenerator sys ε hasTracer W)` fixes every observable
independent of the coordinates in `(hasTracer, W)`. -/
theorem exp_obsSubsetGenerator_apply_eq_self {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) {b : BoundedBorelMap (Config Ω n) ℝ}
    (htr : hasTracer = true → ∀ x v, b (v, x.2) = b x)
    (hW : ∀ i ∈ W, ∀ x v, b (x.1, Function.update x.2 i v) = b x) :
    NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W) b = b :=
  ContinuousLinearMap.exp_apply_of_apply_eq_zero <| by
    rw [FunLike.coe_smul, Pi.smul_apply,
      obsSubsetGenerator_apply_eq_zero sys ε hasTracer W htr hW, smul_zero]

end TwoBodyOperators

/-! ### Sector-Symmetric Many-Body and Two-Body Generators -/

section SectorGenerators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def manyBodyTracerData {M n : ℕ} (ms : ManyBodyOpenSystem Ω μ M) :
    JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ ms.rateTracer x.1, ms.rateTracerBound, fun v x ↦ ms.kernelTracer v x.1,
    fun x v ↦ (v, x.2), ms.measurable_rateTracer.comp measurable_fst,
    fun x ↦ ms.rateTracer_nonneg x.1, fun x ↦ ms.rateTracer_le x.1,
    ms.measurable_kernelTracer.comp
      (by fun_prop : Measurable fun p : Ω × Config Ω n ↦ (p.1, p.2.1)),
    fun v x ↦ ms.kernelTracer_nonneg v x.1, fun x ↦ ms.integral_kernelTracer x.1,
    measurable_updTracer⟩

private def manyBodyEnvData {M n : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (m : Fin M)
    (e : Fin (m.1 + 1) ↪ Fin n) : JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ ms.rateEnv m (fun k ↦ x.2 (e k)), ms.rateEnvBound m,
    fun v x ↦ ms.kernelEnv m v (fun k ↦ x.2 (e k)),
    fun x v ↦ (x.1, Function.update x.2 (e 0) v),
    (ms.measurable_rateEnv m).comp (Measurable.of_eval fun k ↦ by fun_prop),
    fun _ ↦ ms.rateEnv_nonneg m _, fun _ ↦ ms.rateEnv_le m _,
    (ms.measurable_kernelEnv m).comp
      (measurable_fst.prodMk (Measurable.of_eval fun k ↦ by fun_prop)),
    fun v _ ↦ ms.kernelEnv_nonneg m v _, fun _ ↦ ms.integral_kernelEnv m _,
    measurable_updEnv (e 0)⟩

private def manyBodyIntData {M n : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (m : Fin (M - 1))
    (e : Fin (m.1 + 1) ↪ Fin n) : JumpData Ω (Config Ω n) μ :=
  ⟨fun x ↦ ms.rateInt m x.1 (fun k ↦ x.2 (e k)), ms.rateIntBound m,
    fun v x ↦ ms.kernelInt m v x.1 (fun k ↦ x.2 (e k)), fun x v ↦ (v, x.2),
    (ms.measurable_rateInt m).comp
      (measurable_fst.prodMk (Measurable.of_eval fun k ↦ by fun_prop)),
    fun x ↦ ms.rateInt_nonneg m x.1 _, fun x ↦ ms.rateInt_le m x.1 _,
    (ms.measurable_kernelInt m).comp (measurable_fst.prodMk
      ((by fun_prop : Measurable fun p : Ω × Config Ω n ↦ p.2.1).prodMk
        (Measurable.of_eval fun k ↦ by fun_prop))),
    fun v x ↦ ms.kernelInt_nonneg m v x.1 _, fun x ↦ ms.integral_kernelInt m x.1 _,
    measurable_updTracer⟩

private def manyBodyAmbientGen {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ) (n : ℕ) :
    BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ :=
  (manyBodyTracerData ms).toCLM +
    (∑ m : Fin M, ∑ e : Fin (m.1 + 1) ↪ Fin n, (manyBodyEnvData ms m e).toCLM) +
    ε • ∑ m : Fin (M - 1), ∑ e : Fin (m.1 + 1) ↪ Fin n, (manyBodyIntData ms m e).toCLM

private lemma eval_finset_sum {ι : Type} {n : ℕ} (s : Finset ι)
    (F : ι → BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  simpa only [BoundedBorelMap.evalCLM_apply] using map_sum (BoundedBorelMap.evalCLM x) F s

private lemma manyBodyAmbientGen_apply {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    (ε : ℝ) (n : ℕ) (b : BoundedBorelMap (Config Ω n) ℝ) (x : Config Ω n) :
    manyBodyAmbientGen ms ε n b x =
      ms.rateTracer x.1 * ((∫ v, ms.kernelTracer v x.1 * b (v, x.2) ∂μ) - b x) +
      (∑ m : Fin M, ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateEnv m (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelEnv m v (fun k ↦ x.2 (e k)) *
            b (x.1, Function.update x.2 (e 0) v) ∂μ) - b x)) +
      ε * ∑ m : Fin (M - 1), ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateInt m x.1 (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelInt m v x.1 (fun k ↦ x.2 (e k)) * b (v, x.2) ∂μ) - b x) := by
  simp only [manyBodyAmbientGen, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, BoundedBorelMap.add_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul, eval_finset_sum, JumpData.toCLM_apply,
    manyBodyTracerData, manyBodyEnvData, manyBodyIntData]

private lemma isEnvSymmetric_manyBodyAmbientGen {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    (ε : ℝ) (n : ℕ) {b : BoundedBorelMap (Config Ω n) ℝ} (hb : IsEnvSymmetric b) :
    IsEnvSymmetric (manyBodyAmbientGen ms ε n b) := by
  rw [isEnvSymmetric_iff] at hb ⊢
  intro σ x
  rw [manyBodyAmbientGen_apply, manyBodyAmbientGen_apply]
  have hbx : b (permuteEnv σ x) = b x := hb σ x
  have hv : ∀ v, b (v, (permuteEnv σ x).2) = b (v, x.2) := fun v ↦ by
    simpa only [permuteEnv_apply] using hb σ (v, x.2)
  have hx1 : (permuteEnv σ x).1 = x.1 := by simp [permuteEnv_apply]
  have htr : ms.rateTracer (permuteEnv σ x).1 *
      ((∫ v, ms.kernelTracer v (permuteEnv σ x).1 * b (v, (permuteEnv σ x).2) ∂μ) -
        b (permuteEnv σ x)) =
      ms.rateTracer x.1 * ((∫ v, ms.kernelTracer v x.1 * b (v, x.2) ∂μ) - b x) := by
    rw [hbx, hx1]; simp only [hv]
  have henv : ∀ m : Fin M,
      (∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateEnv m (fun k ↦ (permuteEnv σ x).2 (e k)) *
          ((∫ v, ms.kernelEnv m v (fun k ↦ (permuteEnv σ x).2 (e k)) *
            b ((permuteEnv σ x).1, Function.update (permuteEnv σ x).2 (e 0) v) ∂μ) -
            b (permuteEnv σ x))) =
      ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateEnv m (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelEnv m v (fun k ↦ x.2 (e k)) *
            b (x.1, Function.update x.2 (e 0) v) ∂μ) - b x) := by
    intro m
    conv_rhs => rw [← Equiv.sum_comp (embPostcompEquiv σ)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hupd : ∀ v, b ((permuteEnv σ x).1, Function.update (permuteEnv σ x).2 (e 0) v) =
        b (x.1, Function.update x.2 (σ (e 0)) v) := fun v ↦ by
      rw [hx1, ← permuteEnv_update σ x (e 0) v, hb σ]
    have hzk : (fun k ↦ (permuteEnv σ x).2 (e k)) =
        fun k ↦ x.2 (embPostcompEquiv σ e k) := by
      ext k; simp [permuteEnv_apply, embPostcompEquiv]
    have he0 : embPostcompEquiv σ e 0 = σ (e 0) := rfl
    rw [hbx, hzk, he0]; simp only [hupd]
  have hint : ∀ m : Fin (M - 1),
      (∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateInt m (permuteEnv σ x).1 (fun k ↦ (permuteEnv σ x).2 (e k)) *
          ((∫ v, ms.kernelInt m v (permuteEnv σ x).1 (fun k ↦ (permuteEnv σ x).2 (e k)) *
            b (v, (permuteEnv σ x).2) ∂μ) - b (permuteEnv σ x))) =
      ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateInt m x.1 (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelInt m v x.1 (fun k ↦ x.2 (e k)) * b (v, x.2) ∂μ) - b x) := by
    intro m
    conv_rhs => rw [← Equiv.sum_comp (embPostcompEquiv σ)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hzk : (fun k ↦ (permuteEnv σ x).2 (e k)) =
        fun k ↦ x.2 (embPostcompEquiv σ e k) := by
      ext k; simp [permuteEnv_apply, embPostcompEquiv]
    rw [hbx, hx1, hzk]; simp only [hv]
  rw [htr, Finset.sum_congr rfl fun m _ ↦ henv m, Finset.sum_congr rfl fun m _ ↦ hint m]

/-- Sector Liouville generator `Λ_s(◇) + Λ_e(1, ..., n) + ε Λ_int(◇, 1, ..., n)` of a general
`M`-body open system on `ObservableSector Ω n`. -/
def manyBodyObsGenerator {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ) (n : ℕ) :
    ObservableSector Ω n →L[ℝ] ObservableSector Ω n :=
  restrictToSubmodule (observableSectorSubmodule Ω n) (manyBodyAmbientGen ms ε n)
    fun b hb ↦ by
      rw [mem_observableSectorSubmodule] at hb ⊢
      exact isEnvSymmetric_manyBodyAmbientGen ms ε n hb

@[simp] theorem manyBodyObsGenerator_apply {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    (ε : ℝ) (n : ℕ) (b : ObservableSector Ω n) (x : Config Ω n) :
    (manyBodyObsGenerator ms ε n b).1 x =
      ms.rateTracer x.1 * ((∫ v, ms.kernelTracer v x.1 * b.1 (v, x.2) ∂μ) - b.1 x) +
      (∑ m : Fin M, ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateEnv m (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelEnv m v (fun k ↦ x.2 (e k)) *
            b.1 (x.1, Function.update x.2 (e 0) v) ∂μ) - b.1 x)) +
      ε * ∑ m : Fin (M - 1), ∑ e : Fin (m.1 + 1) ↪ Fin n,
        ms.rateInt m x.1 (fun k ↦ x.2 (e k)) *
          ((∫ v, ms.kernelInt m v x.1 (fun k ↦ x.2 (e k)) * b.1 (v, x.2) ∂μ) - b.1 x) := by
  unfold manyBodyObsGenerator
  rw [coe_restrictToSubmodule_apply, manyBodyAmbientGen_apply]

private lemma hasJumpShiftBound_manyBodyObsGenerator {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : HasJumpShiftBound (manyBodyObsGenerator ms ε n) := by
  unfold manyBodyObsGenerator manyBodyAmbientGen
  let E := BoundedBorelMap (Config Ω n) ℝ
  refine HasJumpShiftBound.restrict ?_ _
  exact ((manyBodyTracerData (n := n) ms).hasJumpShiftBound.add
    (hasJumpShiftBound_sum (E := E) Finset.univ fun m _ ↦
      hasJumpShiftBound_sum (E := E) Finset.univ fun e _ ↦
        (manyBodyEnvData (n := n) ms m e).hasJumpShiftBound)).add
    ((hasJumpShiftBound_sum (E := E) Finset.univ fun m _ ↦
      hasJumpShiftBound_sum (E := E) Finset.univ fun e _ ↦
        (manyBodyIntData (n := n) ms m e).hasJumpShiftBound).smul_of_nonneg hε)

/-- Markov contraction bound `‖exp (t • manyBodyObsGenerator ms ε n)‖ ≤ 1` for `0 ≤ ε` and
`0 ≤ t`. -/
theorem norm_exp_manyBodyObsGenerator_le {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
    ‖NormedSpace.exp (t • manyBodyObsGenerator ms ε n)‖ ≤ 1 :=
  (hasJumpShiftBound_manyBodyObsGenerator ms hε n).norm_exp_smul_le_one ht

private lemma obsSubsetGenerator_univ_eq_manyBodyAmbientGen (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (n : ℕ) :
    obsSubsetGenerator (n := n) sys ε true Finset.univ =
      manyBodyAmbientGen sys.toManyBody ε n := by
  have hEnv1 : (∑ e : Fin 1 ↪ Fin n, (manyBodyEnvData sys.toManyBody ⟨0, by decide⟩ e).toCLM) =
      ∑ i : Fin n, obsEnv1Op sys i := by
    rw [← Equiv.sum_comp (embFin1Equiv n).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext b x
    simp [manyBodyEnvData, TwoBodyOpenSystem.toManyBody, embFin1Equiv]; rfl
  have hEnv2 : (∑ e : Fin 2 ↪ Fin n, (manyBodyEnvData sys.toManyBody ⟨1, by decide⟩ e).toCLM) =
      ∑ i₁ ∈ (Finset.univ : Finset (Fin n)), ∑ i₂ ∈ Finset.univ.erase i₁, obsEnv2Op sys i₁ i₂ := by
    rw [← Equiv.sum_comp (embFin2Equiv n).symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.univ.erase i₁)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    ext b x
    simp [manyBodyEnvData, TwoBodyOpenSystem.toManyBody, embFin2Equiv]
  have hInt : (∑ e : Fin 1 ↪ Fin n, (manyBodyIntData sys.toManyBody ⟨0, by decide⟩ e).toCLM) =
      ∑ i : Fin n, obsIntOp sys i := by
    rw [← Equiv.sum_comp (embFin1Equiv n).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext b x
    simp [manyBodyIntData, TwoBodyOpenSystem.toManyBody, embFin1Equiv]; rfl
  have hTr : obsTracerOp (n := n) sys = (manyBodyTracerData sys.toManyBody).toCLM := by
    ext b x
    simp [manyBodyTracerData, TwoBodyOpenSystem.toManyBody]
  rw [obsSubsetGenerator_def, manyBodyAmbientGen, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [↓reduceIte]
  change (obsTracerOp (n := n) sys + ε • ∑ i : Fin n, obsIntOp sys i) +
      (∑ i : Fin n, obsEnv1Op sys i) +
      (∑ i₁ ∈ (Finset.univ : Finset (Fin n)),
        ∑ i₂ ∈ Finset.univ.erase i₁, obsEnv2Op sys i₁ i₂) =
    (manyBodyTracerData sys.toManyBody).toCLM +
      ((∑ e : Fin 1 ↪ Fin n, (manyBodyEnvData sys.toManyBody ⟨0, by decide⟩ e).toCLM) +
        (∑ e : Fin 2 ↪ Fin n, (manyBodyEnvData sys.toManyBody ⟨1, by decide⟩ e).toCLM)) +
      ε • ∑ e : Fin 1 ↪ Fin n, (manyBodyIntData sys.toManyBody ⟨0, by decide⟩ e).toCLM
  rw [hTr, hEnv1, hEnv2, hInt]
  abel

private lemma mem_sector_obsSubsetGenerator_univ (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (b : BoundedBorelMap (Config Ω n) ℝ) (hb : b ∈ observableSectorSubmodule Ω n) :
    obsSubsetGenerator (n := n) sys ε true Finset.univ b ∈ observableSectorSubmodule Ω n := by
  rw [mem_observableSectorSubmodule] at hb ⊢
  rw [obsSubsetGenerator_univ_eq_manyBodyAmbientGen]
  exact isEnvSymmetric_manyBodyAmbientGen sys.toManyBody ε n hb

/-- Sector Liouville generator of a two-body open system on `ObservableSector Ω n`. -/
def twoBodyObsGenerator (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) :
    ObservableSector Ω n →L[ℝ] ObservableSector Ω n :=
  restrictToSubmodule (observableSectorSubmodule Ω n)
    (obsSubsetGenerator (n := n) sys ε true Finset.univ)
    (mem_sector_obsSubsetGenerator_univ sys ε n)

@[simp] theorem coe_twoBodyObsGenerator_apply (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (b : ObservableSector Ω n) :
    (twoBodyObsGenerator sys ε n b).1 =
      obsSubsetGenerator (n := n) sys ε true Finset.univ b.1 := by
  unfold twoBodyObsGenerator; rfl

/-- Agreement of `twoBodyObsGenerator` with `manyBodyObsGenerator` under
`TwoBodyOpenSystem.toManyBody`. -/
theorem twoBodyObsGenerator_eq_manyBody (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ) :
    twoBodyObsGenerator sys ε n = manyBodyObsGenerator sys.toManyBody ε n := by
  ext1 b
  apply Subtype.ext
  rw [coe_twoBodyObsGenerator_apply, obsSubsetGenerator_univ_eq_manyBodyAmbientGen]
  unfold manyBodyObsGenerator; rfl

/-- Markov contraction bound `‖exp (t • twoBodyObsGenerator sys ε n)‖ ≤ 1` for `0 ≤ ε` and
`0 ≤ t`. -/
theorem norm_exp_twoBodyObsGenerator_le (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
    ‖NormedSpace.exp (t • twoBodyObsGenerator sys ε n)‖ ≤ 1 := by
  rw [twoBodyObsGenerator_eq_manyBody]
  exact norm_exp_manyBodyObsGenerator_le sys.toManyBody hε ht n

end SectorGenerators

/-! ### Liouville Cauchy Problem and Direct-Sum Observable Semigroup on `C_γ` -/

section CauchyProblemAndSemigroup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- Sector evolution operator `exp (t • manyBodyObsGenerator ms ε n)` on `ObservableSector Ω n`. -/
def evolveObservableSector {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ) (n : ℕ) (t : ℝ) :
    ObservableSector Ω n →L[ℝ] ObservableSector Ω n :=
  NormedSpace.exp (t • manyBodyObsGenerator ms ε n)

/-- Unfolding identity for `evolveObservableSector`. -/
theorem evolveObservableSector_def {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ) (n : ℕ)
    (t : ℝ) :
    evolveObservableSector ms ε n t = NormedSpace.exp (t • manyBodyObsGenerator ms ε n) := by
  unfold evolveObservableSector; rfl

@[simp] theorem evolveObservableSector_zero {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    (ε : ℝ) (n : ℕ) (O₀ : ObservableSector Ω n) :
    evolveObservableSector ms ε n 0 O₀ = O₀ := by
  have h0 : evolveObservableSector ms ε n 0 =
      ContinuousLinearMap.id ℝ (ObservableSector Ω n) := by
    rw [evolveObservableSector_def, zero_smul ℝ (manyBodyObsGenerator ms ε n),
      NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  rw [h0, ContinuousLinearMap.id_apply]

/-- One-parameter addition law for `evolveObservableSector`. -/
theorem evolveObservableSector_add {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ) (n : ℕ)
    (t₁ t₂ : ℝ) :
    evolveObservableSector ms ε n (t₁ + t₂) =
      (evolveObservableSector ms ε n t₁).comp (evolveObservableSector ms ε n t₂) := by
  simp only [evolveObservableSector_def]
  exact ContinuousLinearMap.exp_add_smul (manyBodyObsGenerator ms ε n) t₁ t₂

/-- Pointwise addition law for `evolveObservableSector`. -/
theorem evolveObservableSector_add_apply {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ)
    (n : ℕ) (t₁ t₂ : ℝ) (O₀ : ObservableSector Ω n) :
    evolveObservableSector ms ε n (t₁ + t₂) O₀ =
      evolveObservableSector ms ε n t₁ (evolveObservableSector ms ε n t₂ O₀) := by
  rw [evolveObservableSector_add, ContinuousLinearMap.comp_apply]

/-- Compatibility of `evolveObservableSector` for `sys.toManyBody` with the ambient exponential of
`obsSubsetGenerator sys ε true Finset.univ`. -/
theorem coe_evolveObservableSector_twoBody (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (n : ℕ)
    (t : ℝ) (b : ObservableSector Ω n) :
    (evolveObservableSector sys.toManyBody ε n t b).1 =
      NormedSpace.exp (t • obsSubsetGenerator (n := n) sys ε true Finset.univ) b.1 := by
  have heq : evolveObservableSector sys.toManyBody ε n t =
      NormedSpace.exp (t • restrictToSubmodule (observableSectorSubmodule Ω n)
        (obsSubsetGenerator (n := n) sys ε true Finset.univ)
        (mem_sector_obsSubsetGenerator_univ sys ε n)) := by
    rw [evolveObservableSector_def, ← twoBodyObsGenerator_eq_manyBody]
    unfold twoBodyObsGenerator; rfl
  rw [heq]
  exact coe_exp_restrictToSubmodule (observableSectorSubmodule Ω n)
    (obsSubsetGenerator (n := n) sys ε true Finset.univ)
    (mem_sector_obsSubsetGenerator_univ sys ε n) t b

/-- Contraction bound `‖evolveObservableSector ms ε n t‖ ≤ 1` for `0 ≤ ε` and `0 ≤ t`. -/
theorem norm_evolveObservableSector_le {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
    ‖evolveObservableSector ms ε n t‖ ≤ 1 := by
  rw [evolveObservableSector_def]
  exact norm_exp_manyBodyObsGenerator_le ms hε ht n

/-- Global-in-time strong derivative solving the Liouville (forward Kolmogorov) Cauchy problem on
`ObservableSector Ω n`. -/
theorem hasDerivAt_evolveObservableSector {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) (ε : ℝ)
    (n : ℕ) (O₀ : ObservableSector Ω n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolveObservableSector ms ε n s O₀)
      (manyBodyObsGenerator ms ε n (evolveObservableSector ms ε n t O₀)) t := by
  have h := (hasDerivAt_exp_smul_const' (manyBodyObsGenerator ms ε n) t).clm_apply
    (hasDerivAt_const t O₀)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, add_zero] at h
  simpa only [evolveObservableSector_def] using h

/-- Uniqueness of solutions to the forward Kolmogorov Cauchy problem on `[0, ∞)` in
`ObservableSector Ω n`. -/
theorem eq_evolveObservableSector_of_hasDerivWithinAt {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M)
    (ε : ℝ) (n : ℕ) {O : ℝ → ObservableSector Ω n} (hcont : ContinuousOn O (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt O (manyBodyObsGenerator ms ε n (O t)) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    O t = evolveObservableSector ms ε n t (O 0) := by
  rw [evolveObservableSector_def]
  exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht

/-- Strongly continuous contraction semigroup on `ObservableSector Ω n` generated by
`manyBodyObsGenerator ms ε n` for `0 ≤ ε`. -/
def obsSectorSemigroup {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    TauCeti.Semigroups.ContractionSemigroup (ObservableSector Ω n) where
  toStronglyContinuousSemigroup :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (manyBodyObsGenerator ms ε n)
  contracting t := by
    change ‖TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (manyBodyObsGenerator ms ε n) t‖ ≤ 1
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply]
    exact norm_exp_manyBodyObsGenerator_le ms hε t.coe_nonneg n

@[simp] theorem obsSectorSemigroup_apply {M : ℕ} (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) (t : ℝ≥0) :
    obsSectorSemigroup ms hε n t = evolveObservableSector ms ε n (t : ℝ) := by
  unfold obsSectorSemigroup evolveObservableSector
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply
    (manyBodyObsGenerator ms ε n) t

private lemma weight_mul_evolve_le {M : ℕ} {γ : ℝ} {hγ : 0 < γ}
    (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (b : ObservableSeq Ω γ hγ) (n : ℕ) :
    (γ ^ n / (n ! : ℝ)) * ‖evolveObservableSector ms ε n (t : ℝ) (b.term n)‖ ≤ b.norm := by
  have hw : 0 ≤ γ ^ n / (n ! : ℝ) := by positivity
  have hnorm : ‖evolveObservableSector ms ε n (t : ℝ) (b.term n)‖ ≤ ‖b.term n‖ := by
    calc ‖evolveObservableSector ms ε n (t : ℝ) (b.term n)‖
        ≤ ‖evolveObservableSector ms ε n (t : ℝ)‖ * ‖b.term n‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖b.term n‖ := mul_le_mul_of_nonneg_right
          (norm_evolveObservableSector_le ms hε t.coe_nonneg n) (norm_nonneg _)
      _ = ‖b.term n‖ := one_mul _
  exact (mul_le_mul_of_nonneg_left hnorm hw).trans (b.weight_mul_term_norm_le n)

/-- Direct-sum one-parameter observable semigroup on `ObservableSeq Ω γ hγ` (`C_γ`) for
`0 ≤ ε`. -/
def observableSemigroup {M : ℕ} {γ : ℝ} {hγ : 0 < γ} (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ≥0) : ObservableSeq Ω γ hγ →ₗ[ℝ] ObservableSeq Ω γ hγ where
  toFun b :=
    { term := fun n ↦ evolveObservableSector ms ε n (t : ℝ) (b.term n)
      bddAbove := ⟨b.norm, by rintro _ ⟨n, rfl⟩; exact weight_mul_evolve_le ms hε t b n⟩ }
  map_add' b₁ b₂ := ObservableSeq.ext fun n ↦
    map_add (evolveObservableSector ms ε n (t : ℝ)) (b₁.term n) (b₂.term n)
  map_smul' r b := ObservableSeq.ext fun n ↦
    map_smul (evolveObservableSector ms ε n (t : ℝ)) r (b.term n)

@[simp] theorem observableSemigroup_term {M : ℕ} {γ : ℝ} {hγ : 0 < γ}
    (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (b : ObservableSeq Ω γ hγ) (n : ℕ) :
    (observableSemigroup ms hε t b).term n =
      evolveObservableSector ms ε n (t : ℝ) (b.term n) := by
  unfold observableSemigroup; rfl

/-- Contraction bound `‖observableSemigroup ms hε t b‖_{C_γ} ≤ ‖b‖_{C_γ}` on `C_γ`. -/
theorem norm_observableSemigroup_le {M : ℕ} {γ : ℝ} {hγ : 0 < γ}
    (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (b : ObservableSeq Ω γ hγ) :
    (observableSemigroup ms hε t b).norm ≤ b.norm :=
  ObservableSeq.norm_le_iff.2 (weight_mul_evolve_le ms hε t b)

@[simp] theorem observableSemigroup_zero {M : ℕ} {γ : ℝ} {hγ : 0 < γ}
    (ms : ManyBodyOpenSystem Ω μ M) {ε : ℝ} (hε : 0 ≤ ε) :
    observableSemigroup (γ := γ) (hγ := hγ) ms hε 0 = LinearMap.id := by
  ext1 b
  exact ObservableSeq.ext fun n ↦ by simp

/-- Semigroup composition law for `observableSemigroup` on `ObservableSeq Ω γ hγ`. -/
theorem observableSemigroup_add {M : ℕ} {γ : ℝ} {hγ : 0 < γ} (ms : ManyBodyOpenSystem Ω μ M)
    {ε : ℝ} (hε : 0 ≤ ε) (t₁ t₂ : ℝ≥0) :
    observableSemigroup (γ := γ) (hγ := hγ) ms hε (t₁ + t₂) =
      (observableSemigroup ms hε t₁).comp (observableSemigroup ms hε t₂) := by
  ext1 b
  exact ObservableSeq.ext fun n ↦ by simp [NNReal.coe_add, evolveObservableSector_add_apply]

/-- Continuity of `sectorPairing` in the observable argument for fixed state `f ∈ L^1_{1+n}`. -/
theorem continuous_sectorPairing_left {n : ℕ} (f : StateSector Ω μ n) :
    Continuous fun b : ObservableSector Ω n ↦ sectorPairing μ b f :=
  (LinearMap.mkContinuous
    { toFun := fun b ↦ sectorPairing μ b f
      map_add' := fun b₁ b₂ ↦ sectorPairing_add_left μ b₁ b₂ f
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        exact sectorPairing_smul_left μ r b f }
    ‖f‖ fun b ↦ by
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_sectorPairing_le μ b f).continuous

/-- `*`-weak continuity in time `t : ℝ≥0` of the direct-sum observable semigroup on `C_γ` paired
against any integrable state sequence `f ∈ L^1_α` under `0 < γ`, `1 < α`, `γ⁻¹ ≤ α`, and
`0 ≤ ε`. -/
theorem lemma1_observableSemigroup_weakStar_continuous {M : ℕ}
    (ms : ManyBodyOpenSystem Ω μ M) {γ α ε : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (hε : 0 ≤ ε) (b : ObservableSeq Ω γ hγ) (f : StateSeq Ω μ α hα) :
    Continuous fun t : ℝ≥0 ↦ seqPairing μ hγα (observableSemigroup ms hε t b) f := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  simp only [seqPairing_def, observableSemigroup_term]
  refine continuous_tsum (fun n ↦ ?_) (f.summable.mul_left b.norm) (fun n t ↦ ?_)
  · have horb : Continuous fun t : ℝ≥0 ↦ evolveObservableSector ms ε n (t : ℝ) (b.term n) := by
      simpa only [evolveObservableSector_def, Function.comp_def] using
        (((differentiable_exp_smul_const ℝ (manyBodyObsGenerator ms ε n)).continuous.comp
          NNReal.continuous_coe).clm_apply continuous_const)
    exact continuous_const.mul ((continuous_sectorPairing_left (f.term n)).comp horb)
  · rw [Real.norm_eq_abs]
    calc |(1 / (n ! : ℝ)) *
          sectorPairing μ (evolveObservableSector ms ε n (t : ℝ) (b.term n)) (f.term n)|
        ≤ (observableSemigroup ms hε t b).norm * (α ^ n * ‖f.term n‖) :=
          abs_seqPairing_term_le μ hγα (observableSemigroup ms hε t b) f n
      _ ≤ b.norm * (α ^ n * ‖f.term n‖) :=
          mul_le_mul_of_nonneg_right (norm_observableSemigroup_le ms hε t b)
            (mul_nonneg (pow_nonneg hα0 n) (norm_nonneg _))

/-- Continuity in time `t : ℝ≥0` of the expectation functional `⟨O⟩(t)` under the observable
semigroup for `O ∈ C_γ` and `D ∈ L^1_α` with `0 < γ`, `1 < α`, `γ⁻¹ ≤ α`, `(I, D) ≠ 0`, and
`0 ≤ ε`. -/
theorem continuous_meanValue_observableSemigroup {M : ℕ}
    (ms : ManyBodyOpenSystem Ω μ M) {γ α ε : ℝ} {hγ : 0 < γ} {hα : 1 < α} (hγα : γ⁻¹ ≤ α)
    (hε : 0 ≤ ε) (O : ObservableSeq Ω γ hγ) (D : StateSeq Ω μ α hα)
    (hD : grandNormFactor μ D ≠ 0) :
    Continuous fun t : ℝ≥0 ↦ meanValue μ hγα (observableSemigroup ms hε t O) D hD := by
  simp only [meanValue_def]
  exact continuous_const.mul (lemma1_observableSemigroup_weakStar_continuous ms hγα hε O D)

end CauchyProblemAndSemigroup

end

end Papers.arxiv_2412_09137
