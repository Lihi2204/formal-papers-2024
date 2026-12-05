module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_08297.Operators

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Signal Spaces, Truncation Projections, Causality, and Passivity

This module formalizes continuous-time and discrete-time Hilbert signal spaces, orthogonal
time-truncation projections, and the passivity and causality properties of (possibly nonlinear)
input-output operators (`arXiv:2404.08297v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.ContHalfLineSignal`, `Papers.arxiv_2404_08297.ContFiniteSignal`,
  `Papers.arxiv_2404_08297.DiscHalfLineSignal`, `Papers.arxiv_2404_08297.DiscFiniteSignal`:
  the four Hilbert signal spaces `L₂(ℝ⁺, R)`, `L₂([0, T], R)`, `ℓ₂(ℤ⁺, R)`, and
  `ℓ₂({0, …, T}, R)` together with their explicit integral and series inner-product formulas.
* `Papers.arxiv_2404_08297.SignalSpace`: typeclass equipping a real Hilbert space `U` over a
  preordered time axis `Time` with orthogonal truncation projections `P_τ : U →L[ℝ] U` converging
  strongly to the identity along `Filter.atTop`, instantiated on all four concrete signal spaces.
* `Papers.arxiv_2404_08297.contFiniteTruncCLM`: real-indexed truncation operator on
  `ContFiniteSignal T R` satisfying
  `⟪contFiniteTruncCLM T τ u, contFiniteTruncCLM T τ v⟫_ℝ = ∫ t in Set.Icc 0 τ, ⟪u t, v t⟫_ℝ`
  for `τ ∈ Set.Icc 0 T`.
* `Papers.arxiv_2404_08297.IsPassiveOp` and `Papers.arxiv_2404_08297.IsCausalOp`: passivity
  (`∀ u τ, 0 ≤ ⟪P_τ u, P_τ (G u)⟫_ℝ`) and causality (`∀ u τ, P_τ (G u) = P_τ (G (P_τ u))`) for
  operators `G : U → U` on any `SignalSpace`.
* `Papers.arxiv_2404_08297.IsPassiveOp.isNonnegOp` and
  `Papers.arxiv_2404_08297.isPassiveOp_iff_isNonnegOp_of_isCausalOp`: every passive operator is
  nonnegative, and for causal operators passivity is equivalent to nonnegativity.
* `Papers.arxiv_2404_08297.exists_isNonnegOp_not_isPassiveOp_discFiniteSignal`: sharpness
  witness constructing a bounded linear nonnegative non-causal operator on `DiscFiniteSignal 1 ℝ`
  that is not passive.

## Source correspondence

* Section II-A (`sec:notation`, `arXiv:2404.08297v1`, lines 164–180, equations (6)–(7) /
  `eq:square_integrable_inner`): `ContHalfLineSignal`, `ContFiniteSignal`, `DiscHalfLineSignal`,
  `DiscFiniteSignal`, `inner_contHalfLineSignal`, `inner_contFiniteSignal`,
  `inner_discHalfLineSignal`, `inner_discFiniteSignal`.
* Section II-B (`sec:notation`, lines 181–208, equations (8)–(10) / `eq:passivity`):
  `SignalSpace`, `contHalfLineTruncCLM`, `contFiniteTruncCLM`, `discHalfLineTruncCLM`,
  `discFiniteTruncCLM`, `IsPassiveOp`, `IsCausalOp`, `IsPassiveOp.isNonnegOp`,
  `isPassiveOp_iff_isNonnegOp_of_isCausalOp`,
  `exists_isNonnegOp_not_isPassiveOp_discFiniteSignal`.
* Section III (`sec:problem`, line 223): `finiteDimensional_discFiniteSignal`,
  `finrank_discFiniteSignal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2404_08297

/-! ### The four concrete Hilbert signal spaces -/

section ConcreteSignalSpaces

/-- Continuous-time half-line signal space `L₂([0, ∞), R)` of square-integrable signals valued in
a normed group `R` with respect to Lebesgue measure restricted to `Set.Ici (0 : ℝ)`. -/
abbrev ContHalfLineSignal (R : Type*) [NormedAddCommGroup R] : Type _ :=
  MeasureTheory.Lp R 2 (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))

/-- Continuous-time finite-horizon signal space `L₂([0, T], R)` of square-integrable signals on
`Set.Icc (0 : ℝ) T` valued in `R`. -/
abbrev ContFiniteSignal (T : ℝ) (R : Type*) [NormedAddCommGroup R] : Type _ :=
  MeasureTheory.Lp R 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T))

/-- Discrete-time half-line signal space `ℓ₂(ℕ, R)` of square-summable sequences valued in `R`. -/
abbrev DiscHalfLineSignal (R : Type*) [NormedAddCommGroup R] : Type _ :=
  lp (fun _ : ℕ ↦ R) 2

/-- Discrete-time finite-horizon signal space `ℓ₂({0, …, T}, R)` of length-`(T + 1)` signals
valued in `R` equipped with the Euclidean `ℓ₂` norm and inner product. -/
abbrev DiscFiniteSignal (T : ℕ) (R : Type*) : Type _ :=
  PiLp 2 (fun _ : Fin (T + 1) ↦ R)

section InnerProducts

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- The inner product on `ContHalfLineSignal R` is the Lebesgue integral over `[0, ∞)` of the
pointwise inner product in `R`. -/
theorem inner_contHalfLineSignal (u v : ContHalfLineSignal R) :
    ⟪u, v⟫_ℝ = ∫ t in Set.Ici (0 : ℝ), ⟪u t, v t⟫_ℝ :=
  MeasureTheory.L2.inner_def u v

/-- The inner product on `ContFiniteSignal T R` is the Lebesgue integral over `[0, T]` of the
pointwise inner product in `R`. -/
theorem inner_contFiniteSignal (T : ℝ) (u v : ContFiniteSignal T R) :
    ⟪u, v⟫_ℝ = ∫ t in Set.Icc (0 : ℝ) T, ⟪u t, v t⟫_ℝ :=
  MeasureTheory.L2.inner_def u v

/-- The inner product on `DiscHalfLineSignal R` is the infinite series over `ℕ` of the pointwise
inner product in `R`. -/
theorem inner_discHalfLineSignal (u v : DiscHalfLineSignal R) :
    ⟪u, v⟫_ℝ = ∑' t : ℕ, ⟪u t, v t⟫_ℝ :=
  lp.inner_eq_tsum u v

/-- The inner product on `DiscFiniteSignal T R` is the finite sum over `Fin (T + 1)` of the
pointwise inner product in `R`. -/
theorem inner_discFiniteSignal (T : ℕ) (u v : DiscFiniteSignal T R) :
    ⟪u, v⟫_ℝ = ∑ t : Fin (T + 1), ⟪u t, v t⟫_ℝ :=
  PiLp.inner_apply u v

/-- When the ambient value space `R` is finite-dimensional, the finite-horizon discrete signal
space `DiscFiniteSignal T R` is finite-dimensional. -/
theorem finiteDimensional_discFiniteSignal (T : ℕ) [FiniteDimensional ℝ R] :
    FiniteDimensional ℝ (DiscFiniteSignal T R) :=
  inferInstance

/-- Dimension formula for the finite-horizon discrete signal space `DiscFiniteSignal T R`. -/
theorem finrank_discFiniteSignal (T : ℕ) [FiniteDimensional ℝ R] :
    Module.finrank ℝ (DiscFiniteSignal T R) = (T + 1) * Module.finrank ℝ R := by
  have hEquiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ R)
  rw [hEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp

end InnerProducts

end ConcreteSignalSpaces

/-! ### Abstract signal-space truncation structure and projection API -/

section SignalSpaceAPI

/-- A real Hilbert space `U` equipped with a family of orthogonal time-truncation projections
`truncProj τ : U →L[ℝ] U` indexed by a nonempty directed-like preordered time axis `Time` (`atTop`
nontrivial) such that `truncProj τ u → u` as `τ → ∞` along `Filter.atTop`. -/
class SignalSpace (Time : outParam Type*) (U : Type*) [Preorder Time]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- Time-truncation bounded linear operator `P_τ : U →L[ℝ] U` at horizon `τ : Time`. -/
  truncProj : Time → (U →L[ℝ] U)
  /-- Each truncation operator `P_τ` is idempotent (`P_τ² = P_τ`). -/
  truncProj_comp_self : ∀ τ : Time, (truncProj τ).comp (truncProj τ) = truncProj τ
  /-- Each truncation operator `P_τ` is self-adjoint (`P_τ* = P_τ`). -/
  isSelfAdjoint_truncProj : ∀ τ : Time, IsSelfAdjoint (truncProj τ)
  /-- Strong convergence `P_τ u → u` as `τ → ∞` along `Filter.atTop`. -/
  tendsto_truncProj_atTop : ∀ u : U,
    Filter.Tendsto (fun τ : Time ↦ truncProj τ u) Filter.atTop (nhds u)
  /-- Nontriviality of the asymptotic time filter `Filter.atTop` on `Time`. -/
  atTop_neBot : (Filter.atTop : Filter Time).NeBot

section GeneralLemmas

variable {Time U : Type*} [Preorder Time] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [CompleteSpace U] [SignalSpace Time U]

@[simp, grind =]
theorem truncProj_idem_apply (τ : Time) (u : U) :
    SignalSpace.truncProj τ (SignalSpace.truncProj τ u) = SignalSpace.truncProj τ u :=
  DFunLike.congr_fun (SignalSpace.truncProj_comp_self (U := U) τ) u

theorem isIdempotentElem_truncProj (τ : Time) :
    IsIdempotentElem (SignalSpace.truncProj (U := U) τ) :=
  SignalSpace.truncProj_comp_self τ

@[simp, grind =]
theorem adjoint_truncProj (τ : Time) :
    (SignalSpace.truncProj (U := U) τ).adjoint = SignalSpace.truncProj τ := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (SignalSpace.isSelfAdjoint_truncProj τ).star_eq

theorem isStarProjection_truncProj (τ : Time) :
    IsStarProjection (SignalSpace.truncProj (U := U) τ) :=
  ⟨isIdempotentElem_truncProj τ, SignalSpace.isSelfAdjoint_truncProj τ⟩

theorem inner_truncProj_left (τ : Time) (u v : U) :
    ⟪SignalSpace.truncProj τ u, v⟫_ℝ = ⟪u, SignalSpace.truncProj τ v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_truncProj]

theorem inner_truncProj_self_right (τ : Time) (u v : U) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ⟪SignalSpace.truncProj τ u, v⟫_ℝ := by
  rw [inner_truncProj_left, truncProj_idem_apply, ← inner_truncProj_left]

theorem inner_truncProj_self_left (τ : Time) (u v : U) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ⟪u, SignalSpace.truncProj τ v⟫_ℝ := by
  rw [inner_truncProj_left, truncProj_idem_apply]

theorem norm_truncProj_sq_eq_inner (τ : Time) (u : U) :
    ‖SignalSpace.truncProj τ u‖ ^ 2 = ⟪SignalSpace.truncProj τ u, u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_truncProj_self_right]

theorem norm_truncProj_sub_self_sq (τ : Time) (u : U) :
    ‖SignalSpace.truncProj τ u - u‖ ^ 2 = ‖u‖ ^ 2 - ‖SignalSpace.truncProj τ u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u, norm_truncProj_sq_eq_inner]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_truncProj_self_right]
  rw [real_inner_comm u (SignalSpace.truncProj τ u)]
  ring

theorem norm_truncProj_le (τ : Time) (u : U) :
    ‖SignalSpace.truncProj τ u‖ ≤ ‖u‖ := by
  have hsq : ‖SignalSpace.truncProj τ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖SignalSpace.truncProj τ u - u‖ ^ 2 := sq_nonneg _
    linarith [norm_truncProj_sub_self_sq τ u]
  nlinarith [norm_nonneg (SignalSpace.truncProj τ u), norm_nonneg u]

theorem opNorm_truncProj_le_one (τ : Time) :
    ‖SignalSpace.truncProj (U := U) τ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_truncProj_le τ u

theorem truncProj_mem_nonnegCLMSet (τ : Time) :
    SignalSpace.truncProj (U := U) τ ∈ nonnegCLMSet U := by
  rw [mem_nonnegCLMSet_iff, isNonnegOp_iff]
  intro u
  rw [← norm_truncProj_sq_eq_inner]
  exact sq_nonneg _

end GeneralLemmas

end SignalSpaceAPI

/-! ### Truncation operators and `SignalSpace` instances on the four concrete spaces -/

section ConcreteInstances

/-- Private helper: strong convergence `P_τ u → u` for any family of self-adjoint idempotent
operators whose quadratic form `⟪P_τ u, u⟫_ℝ` converges to `⟪u, u⟫_ℝ`. -/
private theorem tendsto_of_idempotent_isSelfAdjoint_inner {ι U : Type*} {l : Filter ι}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {P : ι → (U →L[ℝ] U)} (hIdem : ∀ i, (P i).comp (P i) = P i)
    (hSA : ∀ i, IsSelfAdjoint (P i)) {u : U}
    (hInner : Filter.Tendsto (fun i ↦ ⟪P i u, u⟫_ℝ) l (nhds ⟪u, u⟫_ℝ)) :
    Filter.Tendsto (fun i ↦ P i u) l (nhds u) := by
  have hNormSq : ∀ i, ‖P i u - u‖ ^ 2 = ⟪u, u⟫_ℝ - ⟪P i u, u⟫_ℝ := fun i ↦ by
    have hAdj : (P i).adjoint = P i := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (hSA i).star_eq
    have hPP : ⟪P i u, P i u⟫_ℝ = ⟪P i u, u⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
      have hApp := DFunLike.congr_fun (hIdem i) u
      simpa using congrArg (fun x ↦ ⟪x, u⟫_ℝ) hApp
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hPP,
      real_inner_comm u (P i u)]
    ring
  have hSqZero : Filter.Tendsto (fun i ↦ ‖P i u - u‖ ^ 2) l (nhds 0) := by
    have hSub := (tendsto_const_nhds (x := ⟪u, u⟫_ℝ)).sub hInner
    rw [sub_self] at hSub
    exact hSub.congr fun i ↦ (hNormSq i).symm
  have hNormZero : Filter.Tendsto (fun i ↦ ‖P i u - u‖) l (nhds 0) := by
    have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hSqZero
    rw [Real.sqrt_zero] at hSqrt
    exact hSqrt.congr fun i ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNormZero

/-! #### Measurable-set indicator projection on `L₂` -/

section LpIndicatorHelper

variable {α R : Type*} [MeasurableSpace α]

/-- Private linear map multiplying an `Lp R 2 μ` signal by the indicator of a measurable set `s`. -/
private def lpIndicatorLinearMap (μ : Measure α) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s) :
    MeasureTheory.Lp R 2 μ →ₗ[ℝ] MeasureTheory.Lp R 2 μ where
  toFun u := ((MeasureTheory.Lp.memLp u).indicator hs.nullMeasurableSet).toLp (s.indicator u)
  map_add' u v := by
    ext1
    refine (MeasureTheory.MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_add _ _).symm
    filter_upwards [MeasureTheory.Lp.coeFn_add u v, MeasureTheory.MemLp.coeFn_toLp
      ((MeasureTheory.Lp.memLp u).indicator hs.nullMeasurableSet),
      MeasureTheory.MemLp.coeFn_toLp
      ((MeasureTheory.Lp.memLp v).indicator hs.nullMeasurableSet)] with t hadd hu hv
    rw [Pi.add_apply, hu, hv]
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, hadd,
        Pi.add_apply]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht,
        add_zero]
  map_smul' c u := by
    ext1
    refine (MeasureTheory.MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_smul _ _).symm
    filter_upwards [MeasureTheory.Lp.coeFn_smul c u, MeasureTheory.MemLp.coeFn_toLp
      ((MeasureTheory.Lp.memLp u).indicator hs.nullMeasurableSet)] with t hsmul hu
    simp only [RingHom.id_apply, Pi.smul_apply, hu]
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hsmul, Pi.smul_apply]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]

/-- Private bounded linear operator multiplying an `Lp R 2 μ` signal by `s.indicator`. -/
private def lpIndicatorCLM (μ : Measure α) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s) :
    MeasureTheory.Lp R 2 μ →L[ℝ] MeasureTheory.Lp R 2 μ :=
  LinearMap.mkContinuous (lpIndicatorLinearMap μ R hs) 1 fun u ↦ by
    rw [one_mul, lpIndicatorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, MeasureTheory.Lp.norm_toLp,
      MeasureTheory.Lp.norm_def]
    exact ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top u)
      (MeasureTheory.eLpNorm_indicator_le u hs.nullMeasurableSet)

private theorem coeFn_lpIndicatorCLM {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s) (u : MeasureTheory.Lp R 2 μ) :
    lpIndicatorCLM μ R hs u =ᵐ[μ] s.indicator u := by
  exact MeasureTheory.MemLp.coeFn_toLp
    ((MeasureTheory.Lp.memLp u).indicator hs.nullMeasurableSet)

private theorem inner_lpIndicatorCLM_left {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s)
    (u v : MeasureTheory.Lp R 2 μ) :
    ⟪lpIndicatorCLM μ R hs u, v⟫_ℝ = ∫ t in s, ⟪u t, v t⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def, ← MeasureTheory.integral_indicator hs]
  refine MeasureTheory.integral_congr_ae ((coeFn_lpIndicatorCLM hs u).mono fun t ht ↦ ?_)
  dsimp only
  rw [ht]
  by_cases hts : t ∈ s <;> simp [hts]

private theorem inner_lpIndicatorCLM_both {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s)
    (u v : MeasureTheory.Lp R 2 μ) :
    ⟪lpIndicatorCLM μ R hs u, lpIndicatorCLM μ R hs v⟫_ℝ = ∫ t in s, ⟪u t, v t⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def, ← MeasureTheory.integral_indicator hs]
  refine MeasureTheory.integral_congr_ae
    (((coeFn_lpIndicatorCLM hs u).and (coeFn_lpIndicatorCLM hs v)).mono fun t ⟨htu, htv⟩ ↦ ?_)
  dsimp only
  rw [htu, htv]
  by_cases hts : t ∈ s <;> simp [hts]

private theorem lpIndicatorCLM_comp_self {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s) :
    (lpIndicatorCLM μ R hs).comp (lpIndicatorCLM μ R hs) = lpIndicatorCLM μ R hs := by
  ext1 u
  ext1
  filter_upwards [coeFn_lpIndicatorCLM hs (lpIndicatorCLM μ R hs u),
    coeFn_lpIndicatorCLM hs u] with t h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  by_cases hts : t ∈ s <;> simp [hts, h2]

private theorem isSelfAdjoint_lpIndicatorCLM {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] [CompleteSpace R] {s : Set α} (hs : MeasurableSet s) :
    IsSelfAdjoint (lpIndicatorCLM μ R hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_lpIndicatorCLM_left hs u v, real_inner_comm (lpIndicatorCLM μ R hs v) u,
    inner_lpIndicatorCLM_left hs v u]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ real_inner_comm _ _)

private theorem lpIndicatorCLM_eq_id_of_ae_mem {μ : Measure α} [NormedAddCommGroup R]
    [InnerProductSpace ℝ R] {s : Set α} (hs : MeasurableSet s) (hae : ∀ᵐ t ∂μ, t ∈ s) :
    lpIndicatorCLM μ R hs = ContinuousLinearMap.id ℝ (MeasureTheory.Lp R 2 μ) := by
  ext1 u
  ext1
  filter_upwards [coeFn_lpIndicatorCLM hs u, hae] with t ht hts
  rw [ht, ContinuousLinearMap.id_apply, Set.indicator_of_mem hts]

end LpIndicatorHelper

/-! #### 1. Continuous-time half-line signal space `ContHalfLineSignal R` -/

section ContHalfLine

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- Truncation bounded linear operator `P_τ` at horizon `τ : ℝ≥0` on `ContHalfLineSignal R`,
setting a signal to `0` almost everywhere for `t > τ`. -/
def contHalfLineTruncCLM (τ : ℝ≥0) : ContHalfLineSignal R →L[ℝ] ContHalfLineSignal R :=
  lpIndicatorCLM (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) R
    (s := Set.Iic (τ : ℝ)) measurableSet_Iic

theorem contHalfLineTruncCLM_coeFn (τ : ℝ≥0) (u : ContHalfLineSignal R) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
      contHalfLineTruncCLM τ u t = if t ≤ (τ : ℝ) then u t else 0 := by
  filter_upwards [coeFn_lpIndicatorCLM (s := Set.Iic (τ : ℝ)) measurableSet_Iic u] with t ht
  simp only [contHalfLineTruncCLM, ht, Set.indicator_apply, Set.mem_Iic]

theorem inner_contHalfLineTruncCLM_eq_setIntegral (τ : ℝ≥0) (u v : ContHalfLineSignal R) :
    ⟪contHalfLineTruncCLM τ u, contHalfLineTruncCLM τ v⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) (τ : ℝ), ⟪u t, v t⟫_ℝ := by
  rw [contHalfLineTruncCLM, inner_lpIndicatorCLM_both measurableSet_Iic,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
  have hSet : Set.Iic (τ : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (τ : ℝ) := by
    ext t
    simp [and_comm]
  rw [hSet]

private theorem tendsto_contHalfLineTruncCLM_inner_self (u : ContHalfLineSignal R) :
    Filter.Tendsto (fun τ : ℝ≥0 ↦ ⟪contHalfLineTruncCLM τ u, u⟫_ℝ) Filter.atTop
      (nhds ⟪u, u⟫_ℝ) := by
  let μ := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
  let g : ℝ → ℝ := fun t ↦ ⟪u t, u t⟫_ℝ
  have hgInt : Integrable g μ := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u u
  have hSeq : Filter.Tendsto (fun n : ℕ ↦ ∫ t in Set.Iic (n : ℝ), g t ∂μ) Filter.atTop
      (nhds (∫ t, g t ∂μ)) := by
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Filter.Eventually.of_forall fun n ↦ hgInt.aestronglyMeasurable.indicator measurableSet_Iic)
      (Filter.Eventually.of_forall fun n ↦
        Filter.Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t)
      hgInt.norm ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have ht : t ∈ Set.Iic (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact Set.indicator_of_mem ht g
  have hMono : Monotone (fun τ : ℝ≥0 ↦ ∫ t in Set.Iic (τ : ℝ), g t ∂μ) := by
    intro τ₁ τ₂ hτ
    refine MeasureTheory.setIntegral_mono_set hgInt.integrableOn
      (Filter.Eventually.of_forall fun t ↦ real_inner_self_nonneg) ?_
    exact Filter.Eventually.of_forall fun t ht ↦ le_trans ht (NNReal.coe_le_coe.mpr hτ)
  have hLeTop : ∀ τ : ℝ≥0, ∫ t in Set.Iic (τ : ℝ), g t ∂μ ≤ ∫ t, g t ∂μ := fun τ ↦ by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    refine MeasureTheory.integral_mono
      (hgInt.indicator measurableSet_Iic) hgInt fun t ↦ ?_
    by_cases ht : t ∈ Set.Iic (τ : ℝ)
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      exact real_inner_self_nonneg
  rw [Metric.tendsto_atTop] at hSeq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hSeq ε hε
  refine ⟨(N : ℝ≥0), fun τ hτ ↦ ?_⟩
  have hNε : |∫ t in Set.Iic ((N : ℝ≥0) : ℝ), g t ∂μ - ∫ t, g t ∂μ| < ε := by
    have hDist := hN N le_rfl
    rwa [Real.dist_eq] at hDist
  have h1 : ∫ t in Set.Iic ((N : ℝ≥0) : ℝ), g t ∂μ ≤ ∫ t in Set.Iic (τ : ℝ), g t ∂μ := hMono hτ
  have h2 : ∫ t in Set.Iic (τ : ℝ), g t ∂μ ≤ ∫ t, g t ∂μ := hLeTop τ
  have hEqτ : ⟪contHalfLineTruncCLM τ u, u⟫_ℝ = ∫ t in Set.Iic (τ : ℝ), g t ∂μ :=
    inner_lpIndicatorCLM_left measurableSet_Iic u u
  have hEqu : ⟪u, u⟫_ℝ = ∫ t, g t ∂μ := MeasureTheory.L2.inner_def u u
  rw [Real.dist_eq, hEqτ, hEqu, abs_lt]
  rw [abs_lt] at hNε
  exact ⟨by linarith, by linarith⟩

/-- Canonical `SignalSpace` structure on `ContHalfLineSignal R` (`L₂(ℝ⁺, R)`) with truncation
projections `contHalfLineTruncCLM τ` indexed by `τ : ℝ≥0`. -/
instance instSignalSpaceContHalfLineSignal [CompleteSpace R] :
    SignalSpace ℝ≥0 (ContHalfLineSignal R) where
  truncProj := contHalfLineTruncCLM
  truncProj_comp_self τ := by exact lpIndicatorCLM_comp_self measurableSet_Iic
  isSelfAdjoint_truncProj τ := by exact isSelfAdjoint_lpIndicatorCLM measurableSet_Iic
  tendsto_truncProj_atTop u := by
    exact tendsto_of_idempotent_isSelfAdjoint_inner
      (fun _ ↦ lpIndicatorCLM_comp_self measurableSet_Iic)
      (fun _ ↦ isSelfAdjoint_lpIndicatorCLM measurableSet_Iic)
      (tendsto_contHalfLineTruncCLM_inner_self u)
  atTop_neBot := by infer_instance

theorem truncProj_contHalfLineSignal_eq [CompleteSpace R] (τ : ℝ≥0) :
    SignalSpace.truncProj (U := ContHalfLineSignal R) τ = contHalfLineTruncCLM τ := by
  rfl

/-- Almost-everywhere pointwise characterization of the truncation projection `P_τ` on
`ContHalfLineSignal R`: `(P_τ u)(t) = u(t)` for `t ≤ τ` and `0` for `t > τ`. -/
theorem coeFn_truncProj_contHalfLineSignal [CompleteSpace R] (τ : ℝ≥0)
    (u : ContHalfLineSignal R) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
      SignalSpace.truncProj τ u t = if t ≤ (τ : ℝ) then u t else 0 := by
  exact contHalfLineTruncCLM_coeFn τ u

theorem inner_truncProj_contHalfLineSignal [CompleteSpace R] (τ : ℝ≥0)
    (u v : ContHalfLineSignal R) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) (τ : ℝ), ⟪u t, v t⟫_ℝ := by
  exact inner_contHalfLineTruncCLM_eq_setIntegral τ u v

end ContHalfLine

/-! #### 2. Continuous-time finite-horizon signal space `ContFiniteSignal T R` -/

section ContFinite

/-- Scoped helper supplying `Fact (0 ≤ T)` from strict horizon positivity `Fact (0 < T)` for
finite-horizon signal spaces on `[0, T]`. -/
scoped instance instFactNonnegOfFactPos {T : ℝ} [h : Fact (0 < T)] : Fact (0 ≤ T) :=
  ⟨h.out.le⟩

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- Real-indexed truncation bounded linear operator on `ContFiniteSignal T R` cutting off signals
beyond horizon `τ : ℝ`. -/
def contFiniteTruncCLM (T τ : ℝ) : ContFiniteSignal T R →L[ℝ] ContFiniteSignal T R :=
  lpIndicatorCLM (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) R
    (s := Set.Iic τ) measurableSet_Iic

theorem coeFn_contFiniteTruncCLM (T τ : ℝ) (u : ContFiniteSignal T R) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      contFiniteTruncCLM T τ u t = if t ≤ τ then u t else 0 := by
  filter_upwards [coeFn_lpIndicatorCLM (s := Set.Iic τ) measurableSet_Iic u] with t ht
  simp only [contFiniteTruncCLM, ht, Set.indicator_apply, Set.mem_Iic]

theorem contFiniteTruncCLM_comp_self (T τ : ℝ) :
    (contFiniteTruncCLM (R := R) T τ).comp (contFiniteTruncCLM T τ) =
      contFiniteTruncCLM T τ := by
  exact lpIndicatorCLM_comp_self measurableSet_Iic

theorem isSelfAdjoint_contFiniteTruncCLM [CompleteSpace R] (T τ : ℝ) :
    IsSelfAdjoint (contFiniteTruncCLM (R := R) T τ) := by
  exact isSelfAdjoint_lpIndicatorCLM measurableSet_Iic

theorem contFiniteTruncCLM_of_ge {T τ : ℝ} (hT : T ≤ τ) :
    contFiniteTruncCLM (R := R) T τ = ContinuousLinearMap.id ℝ (ContFiniteSignal T R) := by
  refine lpIndicatorCLM_eq_id_of_ae_mem measurableSet_Iic ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ht.2.trans hT

@[simp]
theorem contFiniteTruncCLM_self (T : ℝ) :
    contFiniteTruncCLM (R := R) T T = ContinuousLinearMap.id ℝ (ContFiniteSignal T R) :=
  contFiniteTruncCLM_of_ge le_rfl

theorem inner_contFiniteTruncCLM_of_le {T τ : ℝ} (hτ : τ ≤ T) (u v : ContFiniteSignal T R) :
    ⟪contFiniteTruncCLM T τ u, contFiniteTruncCLM T τ v⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) τ, ⟪u t, v t⟫_ℝ := by
  rw [contFiniteTruncCLM, inner_lpIndicatorCLM_both measurableSet_Iic,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
  have hSet : Set.Iic τ ∩ Set.Icc (0 : ℝ) T = Set.Icc (0 : ℝ) τ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨htτ, h0t, _⟩ ↦ ⟨h0t, htτ⟩, fun ⟨h0t, htτ⟩ ↦ ⟨htτ, h0t, htτ.trans hτ⟩⟩
  rw [hSet]

/-- For any horizon `τ ∈ Set.Icc (0 : ℝ) T`, the inner product of truncated signals in
`ContFiniteSignal T R` equals the integral of the pointwise inner product over `[0, τ]`. -/
theorem inner_contFiniteTruncCLM_eq_setIntegral {T τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) T)
    (u v : ContFiniteSignal T R) :
    ⟪contFiniteTruncCLM T τ u, contFiniteTruncCLM T τ v⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) τ, ⟪u t, v t⟫_ℝ :=
  inner_contFiniteTruncCLM_of_le hτ.2 u v

/-- Canonical `SignalSpace` structure on `ContFiniteSignal T R` (`L₂([0, T], R)`) with truncation
projections `contFiniteTruncCLM T τ` indexed by `τ : Set.Icc (0 : ℝ) T`. -/
instance instSignalSpaceContFiniteSignal (T : ℝ) [hT : Fact (0 ≤ T)] [CompleteSpace R] :
    SignalSpace (Set.Icc (0 : ℝ) T) (ContFiniteSignal T R) where
  truncProj τ := contFiniteTruncCLM T (τ : ℝ)
  truncProj_comp_self τ := by exact contFiniteTruncCLM_comp_self T (τ : ℝ)
  isSelfAdjoint_truncProj τ := by exact isSelfAdjoint_contFiniteTruncCLM T (τ : ℝ)
  tendsto_truncProj_atTop u := by
    let topT : Set.Icc (0 : ℝ) T := ⟨T, hT.out, le_rfl⟩
    refine tendsto_atTop_of_eventually_const (i₀ := topT) fun τ hτ ↦ ?_
    have hEq : (τ : ℝ) = T := le_antisymm τ.2.2 hτ
    rw [hEq, contFiniteTruncCLM_self, ContinuousLinearMap.id_apply]
  atTop_neBot := by
    have _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.out⟩⟩
    infer_instance

theorem truncProj_contFiniteSignal_eq {T : ℝ} [Fact (0 ≤ T)] [CompleteSpace R]
    (τ : Set.Icc (0 : ℝ) T) :
    SignalSpace.truncProj (U := ContFiniteSignal T R) τ = contFiniteTruncCLM T (τ : ℝ) := by
  rfl

/-- Almost-everywhere pointwise characterization of the truncation projection `P_τ` on
`ContFiniteSignal T R`: `(P_τ u)(t) = u(t)` for `t ≤ τ` and `0` for `t > τ`. -/
theorem coeFn_truncProj_contFiniteSignal {T : ℝ} [Fact (0 ≤ T)] [CompleteSpace R]
    (τ : Set.Icc (0 : ℝ) T) (u : ContFiniteSignal T R) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      SignalSpace.truncProj τ u t = if t ≤ (τ : ℝ) then u t else 0 := by
  exact coeFn_contFiniteTruncCLM T (τ : ℝ) u

theorem truncProj_contFiniteSignal_top (T : ℝ) [hT : Fact (0 ≤ T)] [CompleteSpace R] :
    SignalSpace.truncProj (U := ContFiniteSignal T R) ⟨T, hT.out, le_rfl⟩ = 1 := by
  exact contFiniteTruncCLM_self T

theorem inner_truncProj_contFiniteSignal {T : ℝ} [Fact (0 ≤ T)] [CompleteSpace R]
    (τ : Set.Icc (0 : ℝ) T) (u v : ContFiniteSignal T R) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) (τ : ℝ), ⟪u t, v t⟫_ℝ := by
  exact inner_contFiniteTruncCLM_of_le τ.2.2 u v

end ContFinite

/-! #### 3. Discrete-time half-line signal space `DiscHalfLineSignal R` -/

section DiscHalfLine

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- Private underlying linear map for finite-prefix truncation at `τ : ℕ` on
`DiscHalfLineSignal R`. -/
private def discHalfLineTruncLinearMap (τ : ℕ) :
    DiscHalfLineSignal R →ₗ[ℝ] DiscHalfLineSignal R where
  toFun u :=
    ⟨fun t ↦ if t ≤ τ then u t else 0,
      (lp.memℓp u).mono' fun t ↦ by split_ifs <;> simp⟩
  map_add' u v := by
    ext t
    change (if t ≤ τ then (u + v) t else 0) =
      (if t ≤ τ then u t else 0) + (if t ≤ τ then v t else 0)
    split_ifs <;> simp
  map_smul' c u := by
    ext t
    change (if t ≤ τ then (c • u) t else 0) = c • (if t ≤ τ then u t else 0)
    split_ifs <;> simp

/-- Truncation bounded linear operator `P_τ` at horizon `τ : ℕ` on `DiscHalfLineSignal R`,
acting by `(P_τ u)(t) = u(t)` for `t ≤ τ` and `0` for `t > τ`. -/
def discHalfLineTruncCLM (τ : ℕ) : DiscHalfLineSignal R →L[ℝ] DiscHalfLineSignal R :=
  LinearMap.mkContinuous (discHalfLineTruncLinearMap τ) 1 fun u ↦ by
    rw [one_mul]
    refine lp.norm_mono two_ne_zero fun t ↦ ?_
    change ‖if t ≤ τ then u t else 0‖ ≤ ‖u t‖
    split_ifs <;> simp

@[simp, grind =]
theorem discHalfLineTruncCLM_apply (τ : ℕ) (u : DiscHalfLineSignal R) (t : ℕ) :
    discHalfLineTruncCLM τ u t = if t ≤ τ then u t else 0 := by
  rfl

theorem inner_discHalfLineTruncCLM_left (τ : ℕ) (u v : DiscHalfLineSignal R) :
    ⟪discHalfLineTruncCLM τ u, v⟫_ℝ = ∑ t ∈ Finset.range (τ + 1), ⟪u t, v t⟫_ℝ := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range (τ + 1))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t ≤ τ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp [ht']
  · intro t ht
    have ht' : ¬ t ≤ τ := fun hle ↦ ht (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [ht']

theorem inner_discHalfLineTruncCLM_eq_sum (τ : ℕ) (u v : DiscHalfLineSignal R) :
    ⟪discHalfLineTruncCLM τ u, discHalfLineTruncCLM τ v⟫_ℝ =
      ∑ t ∈ Finset.range (τ + 1), ⟪u t, v t⟫_ℝ := by
  rw [inner_discHalfLineTruncCLM_left]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t ≤ τ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  simp [ht']

theorem discHalfLineTruncCLM_comp_self (τ : ℕ) :
    (discHalfLineTruncCLM (R := R) τ).comp (discHalfLineTruncCLM τ) =
      discHalfLineTruncCLM τ := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, discHalfLineTruncCLM_apply]
  split_ifs <;> rfl

theorem isSelfAdjoint_discHalfLineTruncCLM [CompleteSpace R] (τ : ℕ) :
    IsSelfAdjoint (discHalfLineTruncCLM (R := R) τ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_discHalfLineTruncCLM_left, real_inner_comm (discHalfLineTruncCLM τ v) u,
    inner_discHalfLineTruncCLM_left]
  exact Finset.sum_congr rfl fun t _ ↦ real_inner_comm _ _

/-- Canonical `SignalSpace` structure on `DiscHalfLineSignal R` (`ℓ₂(ℤ⁺, R)`) with truncation
projections `discHalfLineTruncCLM τ` indexed by `τ : ℕ`. -/
instance instSignalSpaceDiscHalfLineSignal [CompleteSpace R] :
    SignalSpace ℕ (DiscHalfLineSignal R) where
  truncProj := discHalfLineTruncCLM
  truncProj_comp_self τ := by exact discHalfLineTruncCLM_comp_self τ
  isSelfAdjoint_truncProj τ := by exact isSelfAdjoint_discHalfLineTruncCLM τ
  tendsto_truncProj_atTop u := by
    refine tendsto_of_idempotent_isSelfAdjoint_inner
      discHalfLineTruncCLM_comp_self isSelfAdjoint_discHalfLineTruncCLM ?_
    simp_rw [inner_discHalfLineTruncCLM_left]
    exact (lp.hasSum_inner u u).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  atTop_neBot := by infer_instance

theorem truncProj_discHalfLineSignal_eq [CompleteSpace R] (τ : ℕ) :
    SignalSpace.truncProj (U := DiscHalfLineSignal R) τ = discHalfLineTruncCLM τ := by
  rfl

/-- Pointwise evaluation of the truncation projection `P_τ` on `DiscHalfLineSignal R`. -/
@[simp, grind =]
theorem truncProj_discHalfLineSignal_apply [CompleteSpace R] (τ : ℕ)
    (u : DiscHalfLineSignal R) (t : ℕ) :
    SignalSpace.truncProj τ u t = if t ≤ τ then u t else 0 := by
  rfl

theorem inner_truncProj_discHalfLineSignal [CompleteSpace R] (τ : ℕ)
    (u v : DiscHalfLineSignal R) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ∑ t ∈ Finset.range (τ + 1), ⟪u t, v t⟫_ℝ := by
  exact inner_discHalfLineTruncCLM_eq_sum τ u v

end DiscHalfLine

/-! #### 4. Discrete-time finite-horizon signal space `DiscFiniteSignal T R` -/

section DiscFinite

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- Truncation bounded linear operator `P_τ` at horizon `τ : Fin (T + 1)` on
`DiscFiniteSignal T R`, acting by `(P_τ u)(t) = u(t)` for `t ≤ τ` and `0` for `t > τ`. -/
def discFiniteTruncCLM (T : ℕ) (τ : Fin (T + 1)) :
    DiscFiniteSignal T R →L[ℝ] DiscFiniteSignal T R :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (T + 1) ↦ R)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t : Fin (T + 1) ↦
      if t ≤ τ then PiLp.proj 2 (fun _ : Fin (T + 1) ↦ R) t else 0)

@[simp, grind =]
theorem discFiniteTruncCLM_apply (T : ℕ) (τ : Fin (T + 1))
    (u : DiscFiniteSignal T R) (t : Fin (T + 1)) :
    discFiniteTruncCLM T τ u t = if t ≤ τ then u t else 0 := by
  by_cases ht : t ≤ τ <;> simp [discFiniteTruncCLM, ht]

theorem discFiniteTruncCLM_comp_self (T : ℕ) (τ : Fin (T + 1)) :
    (discFiniteTruncCLM (R := R) T τ).comp (discFiniteTruncCLM T τ) =
      discFiniteTruncCLM T τ := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, discFiniteTruncCLM_apply]
  split_ifs <;> rfl

theorem isSelfAdjoint_discFiniteTruncCLM [CompleteSpace R] (T : ℕ) (τ : Fin (T + 1)) :
    IsSelfAdjoint (discFiniteTruncCLM (R := R) T τ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_discFiniteSignal, inner_discFiniteSignal]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [discFiniteTruncCLM_apply]
  split_ifs <;> simp

@[simp]
theorem discFiniteTruncCLM_last (T : ℕ) :
    discFiniteTruncCLM (R := R) T (Fin.last T) = 1 := by
  ext u t
  simp [Fin.le_last]

/-- Canonical `SignalSpace` structure on `DiscFiniteSignal T R` (`ℓ₂({0, …, T}, R)`) with
truncation projections `discFiniteTruncCLM T τ` indexed by `τ : Fin (T + 1)`. -/
instance instSignalSpaceDiscFiniteSignal (T : ℕ) [CompleteSpace R] :
    SignalSpace (Fin (T + 1)) (DiscFiniteSignal T R) where
  truncProj := discFiniteTruncCLM T
  truncProj_comp_self τ := by exact discFiniteTruncCLM_comp_self T τ
  isSelfAdjoint_truncProj τ := by exact isSelfAdjoint_discFiniteTruncCLM T τ
  tendsto_truncProj_atTop u := by
    refine tendsto_atTop_of_eventually_const (i₀ := Fin.last T) fun τ hτ ↦ ?_
    rw [le_antisymm (Fin.le_last τ) hτ, discFiniteTruncCLM_last, one_apply_eq_self]
  atTop_neBot := by infer_instance

theorem truncProj_discFiniteSignal_eq [CompleteSpace R] (T : ℕ) (τ : Fin (T + 1)) :
    SignalSpace.truncProj (U := DiscFiniteSignal T R) τ = discFiniteTruncCLM T τ := by
  rfl

/-- Pointwise evaluation of the truncation projection `P_τ` on `DiscFiniteSignal T R`. -/
@[simp, grind =]
theorem truncProj_discFiniteSignal_apply [CompleteSpace R] {T : ℕ} (τ : Fin (T + 1))
    (u : DiscFiniteSignal T R) (t : Fin (T + 1)) :
    SignalSpace.truncProj τ u t = if t ≤ τ then u t else 0 := by
  exact discFiniteTruncCLM_apply T τ u t

theorem truncProj_discFiniteSignal_last (T : ℕ) [CompleteSpace R] :
    SignalSpace.truncProj (U := DiscFiniteSignal T R) (Fin.last T) = 1 := by
  exact discFiniteTruncCLM_last T

theorem inner_truncProj_discFiniteSignal [CompleteSpace R] {T : ℕ} (τ : Fin (T + 1))
    (u v : DiscFiniteSignal T R) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ v⟫_ℝ =
      ∑ t ∈ Finset.Iic τ, ⟪u t, v t⟫_ℝ := by
  rw [inner_discFiniteSignal]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic τ))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Iic] at ht
    simp [ht]
  · intro t _ ht
    rw [Finset.mem_Iic] at ht
    simp [ht]

end DiscFinite

end ConcreteInstances

/-! ### Passivity, causality, equivalence with nonnegativity, and sharpness -/

section PassivityAndCausality

section GeneralSignalSpace

variable {Time U : Type*} [Preorder Time] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [CompleteSpace U] [SignalSpace Time U]

/-- An input-output operator `G : U → U` on a signal space is passive if
`0 ≤ ⟪P_τ u, P_τ (G u)⟫_ℝ` for every input signal `u : U` and time horizon `τ : Time`. -/
def IsPassiveOp (G : U → U) : Prop :=
  ∀ (u : U) (τ : Time), 0 ≤ ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ

theorem isPassiveOp_def (G : U → U) :
    IsPassiveOp G =
      ∀ (u : U) (τ : Time), 0 ≤ ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem isPassiveOp_iff {G : U → U} :
    IsPassiveOp G ↔
      ∀ (u : U) (τ : Time), 0 ≤ ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ := by
  rfl

theorem IsPassiveOp.inner_truncProj_nonneg {G : U → U} (hG : IsPassiveOp G) (u : U) (τ : Time) :
    0 ≤ ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ :=
  hG u τ

theorem isPassiveOp_iff_inner_truncProj_left {G : U → U} :
    IsPassiveOp G ↔ ∀ (u : U) (τ : Time), 0 ≤ ⟪SignalSpace.truncProj τ u, G u⟫_ℝ := by
  simp_rw [isPassiveOp_iff, inner_truncProj_self_right]

theorem isPassiveOp_zero : IsPassiveOp (0 : U → U) := fun u τ ↦ by simp

theorem isPassiveOp_id : IsPassiveOp (id : U → U) := fun u τ ↦ by
  simp only [id_eq]
  exact real_inner_self_nonneg

theorem IsPassiveOp.add {G₁ G₂ : U → U} (h₁ : IsPassiveOp G₁) (h₂ : IsPassiveOp G₂) :
    IsPassiveOp (G₁ + G₂) := fun u τ ↦ by
  simp only [Pi.add_apply, map_add, inner_add_right]
  exact add_nonneg (h₁ u τ) (h₂ u τ)

theorem IsPassiveOp.smul {G : U → U} {c : ℝ} (hc : 0 ≤ c) (hG : IsPassiveOp G) :
    IsPassiveOp (c • G) := fun u τ ↦ by
  simp only [Pi.smul_apply, map_smul, real_inner_smul_right]
  exact mul_nonneg hc (hG u τ)

/-- An input-output operator `G : U → U` on a signal space is causal if for every signal `u : U`
and time horizon `τ : Time`, the truncated output `P_τ (G u)` agrees with `P_τ (G (P_τ u))`, i.e.,
depends only on the past of the input up to `τ`. -/
def IsCausalOp (G : U → U) : Prop :=
  ∀ (u : U) (τ : Time),
    SignalSpace.truncProj τ (G u) = SignalSpace.truncProj τ (G (SignalSpace.truncProj τ u))

theorem isCausalOp_def (G : U → U) :
    IsCausalOp G =
      ∀ (u : U) (τ : Time),
        SignalSpace.truncProj τ (G u) = SignalSpace.truncProj τ (G (SignalSpace.truncProj τ u)) :=
  by rfl

@[simp, grind =]
theorem isCausalOp_iff {G : U → U} :
    IsCausalOp G ↔
      ∀ (u : U) (τ : Time),
        SignalSpace.truncProj τ (G u) = SignalSpace.truncProj τ (G (SignalSpace.truncProj τ u)) :=
  by rfl

theorem IsCausalOp.truncProj_eq {G : U → U} (hG : IsCausalOp G) (u : U) (τ : Time) :
    SignalSpace.truncProj τ (G u) = SignalSpace.truncProj τ (G (SignalSpace.truncProj τ u)) :=
  hG u τ

theorem isCausalOp_zero : IsCausalOp (0 : U → U) := fun _ _ ↦ rfl

theorem isCausalOp_id : IsCausalOp (id : U → U) := fun u τ ↦ by simp

theorem IsCausalOp.add {G₁ G₂ : U → U} (h₁ : IsCausalOp G₁) (h₂ : IsCausalOp G₂) :
    IsCausalOp (G₁ + G₂) := fun u τ ↦ by
  simp only [Pi.add_apply, map_add]
  rw [h₁ u τ, h₂ u τ]

theorem IsCausalOp.smul (c : ℝ) {G : U → U} (hG : IsCausalOp G) :
    IsCausalOp (c • G) := fun u τ ↦ by
  simp only [Pi.smul_apply, map_smul]
  rw [hG u τ]

theorem IsCausalOp.comp {G₁ G₂ : U → U} (h₁ : IsCausalOp G₁) (h₂ : IsCausalOp G₂) :
    IsCausalOp (G₁ ∘ G₂) := fun u τ ↦ by
  simp only [Function.comp_apply]
  rw [h₁ (G₂ u) τ, h₂ u τ, ← h₁ (G₂ (SignalSpace.truncProj τ u)) τ]

/-- Every passive operator on a signal space is nonnegative: passing to the limit along
`Filter.atTop` in `0 ≤ ⟪P_τ u, P_τ (G u)⟫_ℝ` yields `0 ≤ ⟪G u, u⟫_ℝ`. -/
theorem IsPassiveOp.isNonnegOp {G : U → U} (hG : IsPassiveOp G) : IsNonnegOp G := by
  rw [isNonnegOp_iff]
  intro u
  have _ : (Filter.atTop : Filter Time).NeBot := SignalSpace.atTop_neBot (U := U)
  have hLim :
      Filter.Tendsto
        (fun τ : Time ↦ ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ)
        Filter.atTop (nhds ⟪u, G u⟫_ℝ) :=
    Filter.Tendsto.inner (SignalSpace.tendsto_truncProj_atTop u)
      (SignalSpace.tendsto_truncProj_atTop (G u))
  have hNonneg : 0 ≤ ⟪u, G u⟫_ℝ :=
    ge_of_tendsto hLim (Filter.Eventually.of_forall fun τ ↦ hG u τ)
  rwa [real_inner_comm] at hNonneg

theorem IsPassiveOp.mem_nonnegCLMSet {G : U →L[ℝ] U} (hG : IsPassiveOp G) :
    G ∈ nonnegCLMSet U :=
  mem_nonnegCLMSet_iff.mpr hG.isNonnegOp

/-- For a causal operator `G : U → U`, the truncated supply inner product reduces to the full
inner product evaluated at the truncated input `P_τ u`:
`⟪P_τ u, P_τ (G u)⟫_ℝ = ⟪P_τ u, G (P_τ u)⟫_ℝ`. -/
theorem IsCausalOp.inner_truncProj_eq {G : U → U} (hcausal : IsCausalOp G) (u : U) (τ : Time) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (G u)⟫_ℝ =
      ⟪SignalSpace.truncProj τ u, G (SignalSpace.truncProj τ u)⟫_ℝ := by
  rw [hcausal u τ, inner_truncProj_self_right]

/-- Every causal nonnegative operator on a signal space is passive. -/
theorem IsCausalOp.isPassiveOp_of_isNonnegOp {G : U → U} (hcausal : IsCausalOp G)
    (hG : IsNonnegOp G) : IsPassiveOp G := fun u τ ↦ by
  rw [hcausal.inner_truncProj_eq u τ]
  exact hG.inner_nonneg_right (SignalSpace.truncProj τ u)

/-- Under causality, passivity of an input-output operator `G : U → U` is equivalent to
nonnegativity of `G`. -/
theorem isPassiveOp_iff_isNonnegOp_of_isCausalOp {G : U → U} (hcausal : IsCausalOp G) :
    IsPassiveOp G ↔ IsNonnegOp G :=
  ⟨IsPassiveOp.isNonnegOp, hcausal.isPassiveOp_of_isNonnegOp⟩

end GeneralSignalSpace

/-! ### Non-causal counterexample showing nonnegativity does not imply passivity -/

/-- Causality cannot be omitted in `isPassiveOp_iff_isNonnegOp_of_isCausalOp`: on the
two-step discrete signal space `DiscFiniteSignal 1 ℝ`, the skew-symmetric anticipation operator
`(u 0, u 1) ↦ (-u 1, u 0)` is bounded linear and nonnegative (`⟪G u, u⟫_ℝ = 0` for all `u`), yet
it is neither causal nor passive (`⟪P_0 u, P_0 (G u)⟫_ℝ = -1 < 0` at `u = (1, 1)`). -/
theorem exists_isNonnegOp_not_isPassiveOp_discFiniteSignal :
    ∃ G : DiscFiniteSignal 1 ℝ →L[ℝ] DiscFiniteSignal 1 ℝ,
      IsNonnegOp G ∧ ¬ IsCausalOp G ∧ ¬ IsPassiveOp G := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let p₀ : DiscFiniteSignal 1 ℝ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : DiscFiniteSignal 1 ℝ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let G : DiscFiniteSignal 1 ℝ →L[ℝ] DiscFiniteSignal 1 ℝ :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then -p₁ else p₀)
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [isNonnegOp_iff]
    intro u
    rw [inner_discFiniteSignal, Fin.sum_univ_two]
    have h0 : G u 0 = -u 1 := rfl
    have h1 : G u 1 = u 0 := rfl
    rw [h0, h1, Real.inner_apply, Real.inner_apply]
    linarith
  · intro hCausal
    let u : DiscFiniteSignal 1 ℝ := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
    have hEq := congrArg (fun v : DiscFiniteSignal 1 ℝ ↦ v 0) (hCausal u 0)
    simp only [truncProj_discFiniteSignal_apply, le_refl, ↓reduceIte] at hEq
    have hLHS : G u 0 = -1 := rfl
    have hP0_1 : (SignalSpace.truncProj (0 : Fin 2) u) 1 = 0 := by
      have h10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
      simp [truncProj_discFiniteSignal_apply, h10]
    have hRHS : G (SignalSpace.truncProj (0 : Fin 2) u) 0 = 0 := by
      change -(SignalSpace.truncProj (0 : Fin 2) u 1) = 0
      rw [hP0_1, neg_zero]
    linarith
  · intro hPass
    let u : DiscFiniteSignal 1 ℝ := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
    have h0 := hPass u (0 : Fin 2)
    rw [inner_truncProj_discFiniteSignal] at h0
    have hIic : (Finset.Iic (0 : Fin 2)) = {0} := by decide
    rw [hIic, Finset.sum_singleton] at h0
    have hu0 : u 0 = 1 := rfl
    have hGu0 : G u 0 = -1 := rfl
    rw [hu0, hGu0, Real.inner_apply] at h0
    norm_num at h0

end PassivityAndCausality

end Papers.arxiv_2404_08297
