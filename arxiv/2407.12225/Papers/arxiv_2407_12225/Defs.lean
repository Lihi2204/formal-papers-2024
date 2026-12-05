module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Core Definitions and Matrix Measure Characterization (`arXiv:2407.12225v1`)

Core trajectory carriers, deterministic and probabilistic reachable sets, Euclidean matrix
measure, system rate bounds, and variance propagation quantities for Sections II and III of
Jafarpour, Liu, and Chen, *Probabilistic Reachability Analysis of Stochastic Control Systems*,
`arXiv:2407.12225v1`.

## Main declarations

* `Papers.arxiv_2407_12225.IsPiecewiseContinuous`: piecewise-continuous curves on `[0, ∞)`.
* `Papers.arxiv_2407_12225.IsDetTrajectory`: Carathéodory solution of
  `\dot{x}_t = f(x_t, u_t, t)`.
* `Papers.arxiv_2407_12225.detReachableSet`: deterministic reachable set `\mathcal{R}_t`.
* `Papers.arxiv_2407_12225.matrixMeasure`: Euclidean matrix measure `\mu(A)`.
* `Papers.arxiv_2407_12225.jacobianMatrix`: spatial Jacobian matrix `D_x g(x)`.
* `Papers.arxiv_2407_12225.lemma_matrix_measure`: variational characterization of uniform
  Jacobian matrix-measure bounds.
* `Papers.arxiv_2407_12225.IsStochTrajectory`: strong continuous solution of the nonlinear
  stochastic control system `dX_t = f(X_t, u_t, t) dt + g_t(X_t) dW_t`.
* `Papers.arxiv_2407_12225.HasBoundedSystemRates`: integrable Jacobian matrix-measure bound
  `\mu(D_x f(x, u, t)) \le c_t` and Loewner diffusion bound
  `g_t(x) g_t(x)^\top \preceq \sigma_t^2 I_n`.
* `Papers.arxiv_2407_12225.rateIntegral`, `Papers.arxiv_2407_12225.varianceFactor`:
  cumulative contraction rate `\psi_t` and variance propagation factor `\Psi_t`.
* `Papers.arxiv_2407_12225.eps1`, `Papers.arxiv_2407_12225.eps2`,
  `Papers.arxiv_2407_12225.stochDevBound`: sub-Gaussian covering constants `\varepsilon_1`,
  `\varepsilon_2` and high-probability deviation radius `r_{\delta,t}`.
* `Papers.arxiv_2407_12225.IsProbReachableSet`: `\delta`-probabilistic reachable set
  (`\delta`-PRS).

## Source correspondence

* `main.tex` (`arXiv:2407.12225v1`, Sections II–III):
  * `\label{def: DRS}`, `\eqref{eq:deterministic}`, `\eqref{eq:reach}`:
    `IsDetTrajectory`, `detReachableSet`.
  * `\label{def:matrix}`: `matrixMeasure`, `tendsto_matrixMeasure`,
    `matrixMeasure_eq_half_maxEigenvalue`.
  * `\label{lemma: matrix measure}`: `lemma_matrix_measure`.
  * `\eqref{eq:stochastic}`, `\label{as: boundness}`: `IsStochTrajectory`, `HasBoundedSystemRates`.
  * `\label{def: p-PRS}`, `\eqref{eq: def p-PRS}`: `IsProbReachableSet`, `IsProbReachableSet.mono`.
  * `\eqref{eq:Psi}`, `\eqref{eq: epsilon val}`: `rateIntegral`, `varianceFactor`, `eps1`, `eps2`,
    `stochDevBound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

/-! ### Half-line Lebesgue measure (`TauCeti.nnvolume`) bridges -/

/-- Restriction of `nnvolume` to `Set.Iic t` agrees with restriction to `Set.Ioc 0 t`. -/
theorem nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

/-- Restriction of `nnvolume` to `Set.Icc 0 t` agrees with restriction to `Set.Iic t`. -/
theorem nnvolume_restrict_Icc_eq_Iic (t : ℝ≥0) :
    nnvolume.restrict (Set.Icc 0 t) = nnvolume.restrict (Set.Iic t) := by
  change nnvolume.restrict (Set.Icc ⊥ t) = nnvolume.restrict (Set.Iic t)
  rw [Set.Icc_bot]

/-- Pushforward of `nnvolume.restrict (Set.Iic t)` along `(↑) : ℝ≥0 → ℝ` is
`volume.restrict (Set.Ioc 0 (t : ℝ))`. -/
theorem map_coe_nnvolume_restrict_Iic (t : ℝ≥0) :
    (nnvolume.restrict (Set.Iic t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc 0 (t : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := rfl
  have hinter : Set.Ioc 0 (t : ℝ) ∩ Set.Ici 0 = Set.Ioc 0 (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hr ↦ hr.1.le
  rw [nnvolume_restrict_Iic_eq_Ioc, ← hpre,
    ← Measure.restrict_map hemb.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter]

/-- Equivalence between `IntegrableOn` on `Set.Iic t` under `nnvolume` and `IntegrableOn` of
`r ↦ g r.toNNReal` on `Set.Icc 0 (t : ℝ)` under `volume`. -/
theorem integrableOn_Iic_nnvolume_iff_Icc_volume {E : Type*} [NormedAddCommGroup E]
    {g : ℝ≥0 → E} (t : ℝ≥0) :
    IntegrableOn g (Set.Iic t) nnvolume ↔
      IntegrableOn (fun r : ℝ ↦ g r.toNNReal) (Set.Icc 0 (t : ℝ)) volume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hcomp : ((fun r : ℝ ↦ g r.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ)) = g := by ext s; simp
  have h1 := hemb.integrable_map_iff (μ := nnvolume.restrict (Set.Iic t))
    (g := fun r : ℝ ↦ g r.toNNReal)
  rw [map_coe_nnvolume_restrict_Iic, hcomp] at h1
  exact h1.symm.trans (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).symm

/-- Bridge from a Bochner integral over `Set.Iic t` under `nnvolume` to a real interval integral
over `(0 : ℝ)..(t : ℝ)`. -/
theorem setIntegral_Iic_nnvolume_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ≥0 → E) (t : ℝ≥0) :
    (∫ s in Set.Iic t, g s ∂nnvolume) =
      ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hcomp : (fun s : ℝ≥0 ↦ g ((s : ℝ).toNNReal)) = g := by ext s; simp
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_nnvolume_restrict_Iic,
    hemb.integral_map, hcomp]

/-- Product of an `nnvolume`-integrable function and a continuous function on `Set.Iic T` is
integrable on `Set.Iic T`. -/
theorem integrableOn_mul_continuousOn_Iic {k u : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hk : IntegrableOn k (Set.Iic T) nnvolume) (hu : ContinuousOn u (Set.Iic T)) :
    IntegrableOn (fun s ↦ k s * u s) (Set.Iic T) nnvolume := by
  rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn] at hk ⊢
  have hsub : Set.Icc (0 : ℝ≥0) T ⊆ Set.Iic T := fun _ (hs : _ ∈ Set.Icc (0 : ℝ≥0) T) ↦ hs.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.mono hsub)
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul ((hu.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-! ### 1. Piecewise-Continuous Inputs and Deterministic Dynamics -/

/-- Piecewise continuity on `[0, ∞)`: locally bounded and continuous outside a finite set on each
compact interval `[0, T]`. -/
def IsPiecewiseContinuous {E : Type*} [NormedAddCommGroup E] (u : ℝ≥0 → E) : Prop :=
  ∀ T : ℝ≥0, (∃ S : Finset ℝ≥0, ContinuousOn u (Set.Icc 0 T \ (S : Set ℝ≥0))) ∧
    BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc 0 T)

/-- Definitional unfolding of `IsPiecewiseContinuous`. -/
theorem isPiecewiseContinuous_def {E : Type*} [NormedAddCommGroup E] (u : ℝ≥0 → E) :
    IsPiecewiseContinuous u =
      (∀ T : ℝ≥0, (∃ S : Finset ℝ≥0, ContinuousOn u (Set.Icc 0 T \ (S : Set ℝ≥0))) ∧
        BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc 0 T)) := by rfl

@[simp, grind =]
theorem isPiecewiseContinuous_iff {E : Type*} [NormedAddCommGroup E] {u : ℝ≥0 → E} :
    IsPiecewiseContinuous u ↔
      ∀ T : ℝ≥0, (∃ S : Finset ℝ≥0, ContinuousOn u (Set.Icc 0 T \ (S : Set ℝ≥0))) ∧
        BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc 0 T) := by rfl

/-- Every continuous curve `u : ℝ≥0 → E` is piecewise continuous. -/
theorem IsPiecewiseContinuous.of_continuous {E : Type*} [NormedAddCommGroup E] {u : ℝ≥0 → E}
    (hu : Continuous u) : IsPiecewiseContinuous u := fun T ↦
  ⟨⟨∅, by simpa using hu.continuousOn⟩,
    (isCompact_Icc.image (continuous_norm.comp hu)).bddAbove⟩

/-- Every constant input is piecewise continuous. -/
theorem IsPiecewiseContinuous.const {E : Type*} [NormedAddCommGroup E] (c : E) :
    IsPiecewiseContinuous (fun _ : ℝ≥0 ↦ c) :=
  IsPiecewiseContinuous.of_continuous continuous_const

/-- A piecewise-continuous function is `nnvolume`-a.e. strongly measurable on `Set.Icc 0 T`. -/
theorem IsPiecewiseContinuous.aestronglyMeasurable_Icc {E : Type*} [NormedAddCommGroup E]
    {u : ℝ≥0 → E} (hu : IsPiecewiseContinuous u) (T : ℝ≥0) :
    AEStronglyMeasurable u (nnvolume.restrict (Set.Icc 0 T)) := by
  obtain ⟨⟨S, hcont⟩, -⟩ := hu T
  have hmeas_diff : MeasurableSet (Set.Icc 0 T \ (S : Set ℝ≥0)) :=
    measurableSet_Icc.diff S.measurableSet
  have hae_notMem : ∀ᵐ x ∂nnvolume, x ∉ (S : Set ℝ≥0) := by
    rw [ae_iff]; simpa using Set.Finite.measure_zero S.finite_toSet nnvolume
  have hae_mem : ∀ᵐ x ∂nnvolume.restrict (Set.Icc 0 T), x ∈ Set.Icc 0 T \ (S : Set ℝ≥0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_notMem] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hrestr : nnvolume.restrict (Set.Icc 0 T \ (S : Set ℝ≥0)) =
      nnvolume.restrict (Set.Icc 0 T) := by
    have h1 := Measure.restrict_eq_self_of_ae_mem hae_mem
    rwa [Measure.restrict_restrict hmeas_diff,
      Set.inter_eq_self_of_subset_left sdiff_subset] at h1
  rw [← hrestr]
  exact hcont.aestronglyMeasurable hmeas_diff

/-- A piecewise-continuous function is `nnvolume`-a.e. strongly measurable on `Set.Iic T`. -/
theorem IsPiecewiseContinuous.aestronglyMeasurable_Iic {E : Type*} [NormedAddCommGroup E]
    {u : ℝ≥0 → E} (hu : IsPiecewiseContinuous u) (T : ℝ≥0) :
    AEStronglyMeasurable u (nnvolume.restrict (Set.Iic T)) := by
  rw [← nnvolume_restrict_Icc_eq_Iic]
  exact hu.aestronglyMeasurable_Icc T

/-- A piecewise-continuous curve into `E` has `r ↦ u r.toNNReal` a.e. strongly measurable on
`Set.Icc 0 (T : ℝ)`. -/
theorem IsPiecewiseContinuous.aestronglyMeasurable_real_Icc {E : Type*} [NormedAddCommGroup E]
    {u : ℝ≥0 → E} (hu : IsPiecewiseContinuous u) (T : ℝ≥0) :
    AEStronglyMeasurable (fun r : ℝ ↦ u r.toNNReal) (volume.restrict (Set.Icc 0 (T : ℝ))) := by
  obtain ⟨⟨S, hcont⟩, -⟩ := hu T
  let S_real : Finset ℝ := S.image ((↑) : ℝ≥0 → ℝ)
  have hmaps : Set.MapsTo Real.toNNReal (Set.Icc 0 (T : ℝ) \ (S_real : Set ℝ))
      (Set.Icc 0 T \ (S : Set ℝ≥0)) := by
    rintro r ⟨⟨hr0, hrT⟩, hrS⟩
    refine ⟨⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hrT⟩, fun hmem ↦ hrS ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨r.toNNReal, hmem, Real.coe_toNNReal r hr0⟩
  have hcont_real : ContinuousOn (fun r : ℝ ↦ u r.toNNReal)
      (Set.Icc 0 (T : ℝ) \ (S_real : Set ℝ)) :=
    hcont.comp continuous_real_toNNReal.continuousOn hmaps
  have hmeas_diff : MeasurableSet (Set.Icc 0 (T : ℝ) \ (S_real : Set ℝ)) :=
    measurableSet_Icc.diff S_real.measurableSet
  have hae_notMem : ∀ᵐ r : ℝ ∂volume, r ∉ (S_real : Set ℝ) := by
    rw [ae_iff]; simpa using Set.Finite.measure_zero S_real.finite_toSet volume
  have hae_mem : ∀ᵐ r ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      r ∈ Set.Icc 0 (T : ℝ) \ (S_real : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_notMem] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  have hrestr : volume.restrict (Set.Icc 0 (T : ℝ) \ (S_real : Set ℝ)) =
      volume.restrict (Set.Icc 0 (T : ℝ)) := by
    have h1 := Measure.restrict_eq_self_of_ae_mem hae_mem
    rwa [Measure.restrict_restrict hmeas_diff,
      Set.inter_eq_self_of_subset_left sdiff_subset] at h1
  rw [← hrestr]
  exact hcont_real.aestronglyMeasurable hmeas_diff

/-- Deterministic Carathéodory trajectory of `\dot{x}_t = f(x_t, u_t, t)`: continuous curve
starting at `x₀` satisfying the integral equation on `[0, ∞)` with locally integrable drift. -/
def IsDetTrajectory {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ Continuous x ∧
    (∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume) ∧
    ∀ t : ℝ≥0, x t = x₀ + ∫ s in Set.Iic t, f (x s) (u s) s ∂nnvolume

/-- Definitional unfolding of `IsDetTrajectory`. -/
theorem isDetTrajectory_def {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin n)) :
    IsDetTrajectory f u x₀ x =
      (x 0 = x₀ ∧ Continuous x ∧
        (∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume) ∧
        ∀ t : ℝ≥0, x t = x₀ + ∫ s in Set.Iic t, f (x s) (u s) s ∂nnvolume) := by rfl

@[simp, grind =]
theorem isDetTrajectory_iff {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} :
    IsDetTrajectory f u x₀ x ↔
      x 0 = x₀ ∧ Continuous x ∧
        (∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume) ∧
        ∀ t : ℝ≥0, x t = x₀ + ∫ s in Set.Iic t, f (x s) (u s) s ∂nnvolume := by rfl

/-- Initial value `x 0 = x₀` of a deterministic trajectory. -/
theorem IsDetTrajectory.init_eq {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) : x 0 = x₀ := hx.1

/-- Path continuity of a deterministic trajectory. -/
theorem IsDetTrajectory.continuous {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) : Continuous x := hx.2.1

/-- Local integrability of the drift along a deterministic trajectory on `Set.Iic T`. -/
theorem IsDetTrajectory.integrableOn {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume := hx.2.2.1 T

/-- Integral equation `x t = x₀ + ∫ s in Iic t, f (x s) (u s) s ∂nnvolume`. -/
theorem IsDetTrajectory.eq_add_integral {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) (t : ℝ≥0) :
    x t = x₀ + ∫ s in Set.Iic t, f (x s) (u s) s ∂nnvolume := hx.2.2.2 t

/-- Coordinatewise integral equation for `IsDetTrajectory`. -/
theorem IsDetTrajectory.ofLp_eq_add_integral {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (t : ℝ≥0) (i : Fin n) :
    (x t).ofLp i = x₀.ofLp i + ∫ s in Set.Iic t, (f (x s) (u s) s).ofLp i ∂nnvolume := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have h1 := congrArg proj (hx.eq_add_integral t)
  rw [map_add, ← ContinuousLinearMap.integral_comp_comm proj (hx.integrableOn t)] at h1
  exact h1

/-- Real-interval integral bridge for `IsDetTrajectory`:
`x t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (x s.toNNReal) (u s.toNNReal) s.toNNReal`. -/
theorem IsDetTrajectory.eq_add_intervalIntegral {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) (t : ℝ≥0) :
    x t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (x s.toNNReal) (u s.toNNReal) s.toNNReal := by
  rw [hx.eq_add_integral t,
    setIntegral_Iic_nnvolume_eq_intervalIntegral (fun s ↦ f (x s) (u s) s) t]

/-- Real-interval absolute continuity and a.e. derivative bridge for `IsDetTrajectory` on
`[0, T]`. -/
theorem IsDetTrajectory.absolutelyContinuousOnInterval_and_ae_hasDerivAt {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) (T : ℝ≥0) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ x r.toNNReal) 0 (T : ℝ) ∧
      ∀ᵐ r ∂volume.restrict (Set.Icc 0 (T : ℝ)),
        HasDerivAt (fun s : ℝ ↦ x s.toNNReal)
          (f (x r.toNNReal) (u r.toNNReal) r.toNNReal) r := by
  have hint_real : IntegrableOn (fun r : ℝ ↦ f (x r.toNNReal) (u r.toNNReal) r.toNNReal)
      (Set.Icc 0 (T : ℝ)) volume :=
    (integrableOn_Iic_nnvolume_iff_Icc_volume T).mp (hx.integrableOn T)
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg hint_real).mpr fun r hr ↦ ?_
  simpa only [Real.toNNReal_zero, hx.init_eq, Real.coe_toNNReal r hr.1] using
    hx.eq_add_intervalIntegral r.toNNReal

/-- Classical right-differentiable curves with continuous drift define a Carathéodory
`IsDetTrajectory`. -/
theorem isDetTrajectory_of_hasDerivWithinAt_Ici {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (h0 : x 0 = x₀) (hx_cont : Continuous x)
    (hf_cont : Continuous (fun t : ℝ≥0 ↦ f (x t) (u t) t))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun r : ℝ ↦ x r.toNNReal)
      (f (x t.toNNReal) (u t.toNNReal) t.toNNReal) (Set.Ici t) t) :
    IsDetTrajectory f u x₀ x := by
  have hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (x s) (u s) s) (Set.Iic T) nnvolume :=
    fun T ↦ by
      rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
      exact hf_cont.continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨h0, hx_cont, hint, fun t ↦ ?_⟩
  rw [setIntegral_Iic_nnvolume_eq_intervalIntegral (fun s ↦ f (x s) (u s) s) t]
  let X_r : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x r.toNNReal
  let G_r : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ f (x r.toNNReal) (u r.toNNReal) r.toNNReal
  have hX_cont : Continuous X_r := hx_cont.comp continuous_real_toNNReal
  have hG_cont : Continuous G_r := hf_cont.comp continuous_real_toNNReal
  have hftc : ∫ r in (0 : ℝ)..(t : ℝ), G_r r = X_r (t : ℝ) - X_r 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hX_cont.continuousOn
      (fun r hr ↦ by
        have hr0 : 0 ≤ r := (min_eq_left t.coe_nonneg ▸ hr.1).le
        exact (hderiv r hr0).mono Ioi_subset_Ici_self)
      (hG_cont.intervalIntegrable 0 (t : ℝ))
  have hXt : X_r (t : ℝ) = x t := by simp [X_r]
  have hX0 : X_r 0 = x₀ := by simp [X_r, h0]
  rw [hftc, hXt, hX0, add_sub_cancel]

/-- Along any `IsDetTrajectory`, at every time `t : ℝ≥0` where `s ↦ f (x s) (u s) s` is continuous
at `t`, the extended trajectory `r ↦ x r.toNNReal` has right-hand derivative `f (x t) (u t) t`
within `Set.Ici (t : ℝ)`. -/
theorem IsDetTrajectory.hasDerivWithinAt_Ici {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    {t : ℝ≥0} (hcont : ContinuousAt (fun s : ℝ≥0 ↦ f (x s) (u s) s) t) :
    HasDerivWithinAt (fun r : ℝ ↦ x r.toNNReal) (f (x t) (u t) t)
      (Set.Ici (t : ℝ)) (t : ℝ) := by
  let T : ℝ≥0 := t + 1
  have htT : (t : ℝ) < (T : ℝ) := by exact_mod_cast lt_add_one t
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ f (x r.toNNReal) (u r.toNNReal) r.toNNReal
  have hG_int_Icc : IntegrableOn G (Set.Icc 0 (T : ℝ)) volume :=
    (integrableOn_Iic_nnvolume_iff_Icc_volume T).mp (hx.integrableOn T)
  have hG_int : IntervalIntegrable G volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
      (hG_int_Icc.mono_set (Set.Icc_subset_Icc_right htT.le))
  have hsub : Set.Ioo (t : ℝ) (T : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
    fun r (hr : r ∈ Set.Ioo (t : ℝ) (T : ℝ)) ↦ ⟨t.coe_nonneg.trans hr.1.le, hr.2.le⟩
  have hG_meas : StronglyMeasurableAtFilter G (𝓝[>] (t : ℝ)) volume :=
    ⟨Set.Ioo (t : ℝ) (T : ℝ), Ioo_mem_nhdsGT htT, (hG_int_Icc.mono_set hsub).aestronglyMeasurable⟩
  have hG_contAt : ContinuousAt G (t : ℝ) := by
    have h1 : ContinuousAt Real.toNNReal (t : ℝ) := continuous_real_toNNReal.continuousAt
    have h2 : ContinuousAt (fun s : ℝ≥0 ↦ f (x s) (u s) s) ((t : ℝ).toNNReal) := by
      simpa using hcont
    exact h2.comp h1
  have hftc : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, G s) (G (t : ℝ))
      (Set.Ici (t : ℝ)) (t : ℝ) :=
    intervalIntegral.integral_hasDerivWithinAt_right hG_int hG_meas
      hG_contAt.continuousWithinAt
  have hadd := hftc.const_add x₀
  simp only [G, Real.toNNReal_coe] at hadd
  have hpt : x ((t : ℝ).toNNReal) =
      x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f (x s.toNNReal) (u s.toNNReal) s.toNNReal := by
    simpa only [Real.toNNReal_coe] using hx.eq_add_intervalIntegral t
  refine hadd.congr_of_eventuallyEq ?_ hpt
  filter_upwards [self_mem_nhdsWithin] with r (hr : (t : ℝ) ≤ r)
  have hr0 : 0 ≤ r := t.coe_nonneg.trans hr
  simpa only [Real.coe_toNNReal r hr0] using hx.eq_add_intervalIntegral r.toNNReal

/-- Deterministic reachable set `\mathcal{R}_t` at time `t` starting from initial set `𝒳₀` under
inputs taking values in `𝒰`. -/
def detReachableSet {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒳₀ : Set (EuclideanSpace ℝ (Fin n)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (t : ℝ≥0) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x₀ ∈ 𝒳₀, ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
    (∀ τ, u τ ∈ 𝒰) ∧ ∃ x, IsDetTrajectory f u x₀ x ∧ x t = y}

/-- Definitional unfolding of `detReachableSet`. -/
theorem detReachableSet_def {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒳₀ : Set (EuclideanSpace ℝ (Fin n)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (t : ℝ≥0) :
    detReachableSet f 𝒳₀ 𝒰 t =
      {y | ∃ x₀ ∈ 𝒳₀, ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
        (∀ τ, u τ ∈ 𝒰) ∧ ∃ x, IsDetTrajectory f u x₀ x ∧ x t = y} := by rfl

@[simp, grind =]
theorem mem_detReachableSet_iff {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {t : ℝ≥0} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ detReachableSet f 𝒳₀ 𝒰 t ↔
      ∃ x₀ ∈ 𝒳₀, ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
        (∀ τ, u τ ∈ 𝒰) ∧ ∃ x, IsDetTrajectory f u x₀ x ∧ x t = y := by rfl

/-- Any deterministic trajectory starting in `𝒳₀` with input in `𝒰` lies in `detReachableSet` at
time `t`. -/
theorem mem_detReachableSet_of_isDetTrajectory {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒳₀)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu : ∀ τ, u τ ∈ 𝒰)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x) (t : ℝ≥0) :
    x t ∈ detReachableSet f 𝒳₀ 𝒰 t :=
  ⟨x₀, hx₀, u, hu, x, hx, rfl⟩

/-- At `t = 0`, the deterministic reachable set is always contained in `𝒳₀`. -/
theorem detReachableSet_zero_subset {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒳₀ : Set (EuclideanSpace ℝ (Fin n)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p))) :
    detReachableSet f 𝒳₀ 𝒰 0 ⊆ 𝒳₀ := by
  rintro y ⟨x₀, hx₀, _, _, x, hx, rfl⟩
  rwa [hx.init_eq]

/-- At `t = 0`, when every initial state in `𝒳₀` admits at least one trajectory with input in `𝒰`,
`detReachableSet f 𝒳₀ 𝒰 0 = 𝒳₀`. -/
theorem detReachableSet_zero {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    (hex : ∀ x₀ ∈ 𝒳₀, ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      (∀ τ, u τ ∈ 𝒰) ∧ ∃ x, IsDetTrajectory f u x₀ x) :
    detReachableSet f 𝒳₀ 𝒰 0 = 𝒳₀ := by
  refine Subset.antisymm (detReachableSet_zero_subset f 𝒳₀ 𝒰) fun x₀ hx₀ ↦ ?_
  obtain ⟨u, hu, x, hx⟩ := hex x₀ hx₀
  exact ⟨x₀, hx₀, u, hu, x, hx, hx.init_eq⟩

/-! ### 2. Matrix Measure and Variational Characterization -/

/-- Euclidean matrix measure `\mu(A)`: the induced `\ell_2` logarithmic norm `Matrix.lpLogNorm 2 A`
of `A : Matrix (Fin n) (Fin n) ℝ`. -/
def matrixMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.lpLogNorm 2 A

/-- Definitional unfolding of `matrixMeasure`. -/
theorem matrixMeasure_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixMeasure A = Matrix.lpLogNorm 2 A := by rfl

@[simp, grind =]
theorem matrixMeasure_zero {n : ℕ} : matrixMeasure (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [matrixMeasure_def, Matrix.lpLogNorm_zero]

@[simp, grind =]
theorem matrixMeasure_one {n : ℕ} [NeZero n] :
    matrixMeasure (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [matrixMeasure_def, Matrix.lpLogNorm_one]

/-- Right-hand directional-derivative limit characterization of `matrixMeasure`:
`\mu(A) = \lim_{\varepsilon \to 0^+} (\|I_n + \varepsilon A\| - 1) / \varepsilon`. -/
theorem tendsto_matrixMeasure {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        (‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
          ε • Matrix.toLpCLM 2 A‖ - 1) / ε)
      (𝓝[>] 0) (𝓝 (matrixMeasure A)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦
      zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp 0) h)⟩
  rw [matrixMeasure_def, Matrix.lpLogNorm_def]
  exact ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT (Matrix.toLpCLM 2 A)

/-- Spectral closed-form formula for the Euclidean matrix measure:
`\mu(A) = \frac{1}{2}\lambda_{\max}(A + A^\top)`. -/
theorem matrixMeasure_eq_half_maxEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixMeasure A = (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose A).maxEigenvalue := by
  rw [matrixMeasure_def, Matrix.lpLogNorm_two_eq_half_maxEigenvalue]

/-- Jacobian matrix `D_x g(x)` of `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`
in the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
def jacobianMatrix {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ g x).toLinearMap

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix g x =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (fderiv ℝ g x).toLinearMap := by rfl

@[simp, grind =]
theorem toLpCLM_jacobianMatrix {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toLpCLM 2 (jacobianMatrix g x) = fderiv ℝ g x := by
  ext v i
  rw [Matrix.toLpCLM_apply]
  change (jacobianMatrix g x *ᵥ v.ofLp) i = ((fderiv ℝ g x) v).ofLp i
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmul := LinearMap.toMatrix_mulVec_repr b b (fderiv ℝ g x).toLinearMap v
  have hvb : b.repr v = v.ofLp := by
    ext j
    exact (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis_repr_apply v j
  have hfb : b.repr ((fderiv ℝ g x) v) = ((fderiv ℝ g x) v).ofLp := by
    ext j
    exact (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis_repr_apply ((fderiv ℝ g x) v) j
  rw [jacobianMatrix_def, ← hvb]
  exact congr_fun (hmul.trans hfb) i

@[simp, grind =]
theorem matrixMeasure_jacobianMatrix {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixMeasure (jacobianMatrix g x) = (fderiv ℝ g x).logNorm := by
  rw [matrixMeasure_def, Matrix.lpLogNorm_def, toLpCLM_jacobianMatrix]

/-- Variational characterization of uniform Euclidean matrix-measure bounds on the spatial Jacobian
`D_x f(x, u, t)`: `\mu(D_x f(x, u, t)) \le c_t` holds for all `(x, u) \in \mathbb{R}^n \times 𝒰`
if and only if `\langle x - y, f(x, u, t) - f(y, u, t)\rangle \le c_t \|x - y\|^2` holds for all
`x, y \in \mathbb{R}^n` and `u \in 𝒰`. -/
theorem lemma_matrix_measure {n p : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {t : ℝ≥0} {c_t : ℝ}
    (hf : ∀ x, ∀ u ∈ 𝒰, DifferentiableAt ℝ (fun z ↦ f z u t) x) :
    (∀ x, ∀ u ∈ 𝒰, matrixMeasure (jacobianMatrix (fun z ↦ f z u t) x) ≤ c_t) ↔
      (∀ x y, ∀ u ∈ 𝒰, ⟪x - y, f x u t - f y u t⟫_ℝ ≤ c_t * ‖x - y‖ ^ 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦
      zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp 0) h)⟩
  constructor
  · intro hmu x y u hu
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ f z u t
    let v : EuclideanSpace ℝ (Fin n) := x - y
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y + s • v
    let Φ : ℝ → ℝ := fun s ↦ ⟪v, g (γ s)⟫_ℝ - (c_t * ‖v‖ ^ 2) * s
    have hΦ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt Φ (⟪v, fderiv ℝ g (γ s) v⟫_ℝ - c_t * ‖v‖ ^ 2) s ∧
          ⟪v, fderiv ℝ g (γ s) v⟫_ℝ - c_t * ‖v‖ ^ 2 ≤ 0 := fun s _ ↦ by
      have hγd : HasDerivAt γ v s :=
        ((hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
      have hgd : HasDerivAt (fun r ↦ g (γ r)) (fderiv ℝ g (γ s) v) s :=
        (hf (γ s) u hu).hasFDerivAt.comp_hasDerivAt s hγd
      have h1 : HasDerivAt (fun r ↦ ⟪v, g (γ r)⟫_ℝ) ⟪v, fderiv ℝ g (γ s) v⟫_ℝ s :=
        ((hasDerivAt_const s v).inner ℝ hgd).congr_deriv (by simp)
      have h2 : HasDerivAt (fun r : ℝ ↦ (c_t * ‖v‖ ^ 2) * r) (c_t * ‖v‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (c_t * ‖v‖ ^ 2)
      have hlog : (fderiv ℝ g (γ s)).logNorm ≤ c_t := by
        rw [← matrixMeasure_jacobianMatrix]
        exact hmu (γ s) u hu
      have hle : ⟪v, fderiv ℝ g (γ s) v⟫_ℝ ≤ c_t * ‖v‖ ^ 2 :=
        (ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (fderiv ℝ g (γ s)) v).trans
          (mul_le_mul_of_nonneg_right hlog (sq_nonneg ‖v‖))
      exact ⟨h1.sub h2, sub_nonpos.mpr hle⟩
    have hanti : AntitoneOn Φ (Set.Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
        (fun s hs ↦ (hΦ s hs).1.continuousAt.continuousWithinAt)
        (fun s hs ↦ (hΦ s (interior_subset hs)).1.hasDerivWithinAt)
        (fun s hs ↦ (hΦ s (interior_subset hs)).2)
    have h10 : Φ 1 ≤ Φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hgx : γ 1 = x := by simp [γ, v]
    have hgy : γ 0 = y := by simp [γ]
    dsimp [Φ] at h10
    rw [hgx, hgy] at h10
    have hinner : ⟪v, g x - g y⟫_ℝ = ⟪v, g x⟫_ℝ - ⟪v, g y⟫_ℝ := inner_sub_right v (g x) (g y)
    linarith
  · intro hquad x u hu
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ f z u t
    rw [matrixMeasure_jacobianMatrix, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    have hv₀ : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp
    refine csSup_le ⟨_, _, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hd : HasDerivAt (fun h : ℝ ↦ ⟪v, g (x + h • v)⟫_ℝ) ⟪v, fderiv ℝ g x v⟫_ℝ 0 := by
      have hγ : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 :=
        ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
          (by simp)
      have hgf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        simpa using (hf x u hu).hasFDerivAt
      have hgd : HasDerivAt (g ∘ fun h : ℝ ↦ x + h • v) (fderiv ℝ g x v) 0 :=
        hgf.comp_hasDerivAt 0 hγ
      exact ((hasDerivAt_const (0 : ℝ) v).inner ℝ hgd).congr_deriv (by simp)
    have hlim : Tendsto (fun h : ℝ ↦ (⟪v, g (x + h • v)⟫_ℝ - ⟪v, g x⟫_ℝ) / h)
        (𝓝[>] 0) (𝓝 ⟪v, fderiv ℝ g x v⟫_ℝ) := by
      have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ (hh : (0 : ℝ) < _) ↦ ne_of_gt hh
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub0)
      refine hs.congr fun h ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hq := hquad (x + h • v) x u hu
    have hdiff : x + h • v - x = h • v := by abel
    rw [hdiff, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hh.le, hv1, mul_one,
      inner_sub_right] at hq
    rw [div_le_iff₀ hh]
    nlinarith

/-! ### 3. Stochastic Control System, Rate Bounds, and Reachability Constants -/

/-- Strong continuous Carathéodory–Itô solution of the nonlinear stochastic control system
`dX_t = f(X_t, u_t, t) dt + g_t(X_t) dW_t` on a filtered probability space `(Ω, mΩ, ℱ, P)`
carrying an `m`-dimensional independent filtered Brownian motion `W`. -/
structure IsStochTrajectory {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ≥0 → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Almost-sure sample-path continuity of each Brownian channel `W j`. -/
  continuous_driver : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)
  /-- Strong predictability of the state process `X`. -/
  isStronglyPredictable : IsStronglyPredictable ℱ X
  /-- Almost-sure sample-path continuity of `X`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  /-- Pathwise local square-integrability and predictability of every diffusion entry. -/
  locallyBrownianIntegrable_diffusion :
    ∀ (i : Fin n) (j : Fin m), LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω) i j)
  /-- Pathwise Lebesgue integrability of the drift on every compact horizon `[0, T]`. -/
  ae_integrableOn_drift :
    ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume
  /-- Simultaneous almost-sure coordinatewise integral SDE identity for all `t : ℝ≥0` and `i`. -/
  ae_eq_sde : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin n,
    (X t ω).ofLp i = x₀.ofLp i +
      multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
      ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume

@[simp, grind =]
theorem isStochTrajectory_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    IsStochTrajectory hW f g u x₀ X ↔
      (∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin n) (j : Fin m), LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω) i j)) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin n,
        (X t ω).ofLp i = x₀.ofLp i +
          multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
          ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Definitional unfolding of `IsStochTrajectory`. -/
theorem isStochTrajectory_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ≥0 → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStochTrajectory hW f g u x₀ X =
      ((∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin n) (j : Fin m), LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω) i j)) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin n,
        (X t ω).ofLp i = x₀.ofLp i +
          multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
          ∫ s in Set.Iic t, (f (X s ω) (u s) s).ofLp i ∂nnvolume)) :=
  propext isStochTrajectory_iff

/-- Almost-sure initial condition `X 0 ω = x₀` of a stochastic trajectory. -/
theorem IsStochTrajectory.X_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStochTrajectory hW f g u x₀ X) :
    ∀ᵐ ω ∂P, X 0 ω = x₀ := by
  have hloc0 : ∀ i : Fin n,
      multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) 0 =ᵐ[P] 0 := fun i ↦
    hW.multiLocalItoIntegral_zero_time_ae_eq hX.continuous_driver
      (fun j ↦ hX.locallyBrownianIntegrable_diffusion i j)
  have hint0 : ∀ i : Fin n, ∀ ω : Ω,
      ∫ s in Set.Iic (0 : ℝ≥0), (f (X s ω) (u s) s).ofLp i ∂nnvolume = 0 := fun i ω ↦ by
    rw [nnvolume_restrict_Iic_eq_Ioc, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
  filter_upwards [hX.ae_eq_sde, ae_all_iff.mpr hloc0] with ω hsde h0
  ext i
  have hi := hsde 0 i
  have h0i : multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) 0 ω = 0 := h0 i
  rw [hi, h0i, hint0 i ω, add_zero, add_zero]

/-- Integrable uniform Jacobian matrix-measure bound `\mu(D_x f(x, u, t)) \le c_t` and Loewner
diffusion bound `g_t(x) g_t(x)^\top \preceq \sigma_t^2 I_n`. -/
structure HasBoundedSystemRates {n p m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (c σ : ℝ≥0 → ℝ) : Prop where
  /-- Spatial differentiability of `x ↦ f(x, u, t)` for all `u ∈ 𝒰` and `t ≥ 0`. -/
  diff_x : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x
  /-- Local integrability of `c` on every compact horizon `[0, T]`. -/
  integrable_c : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume
  /-- Local integrability of `\sigma` on every compact horizon `[0, T]`. -/
  integrable_sigma : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume
  /-- Local square-integrability of `\sigma` on every compact horizon `[0, T]`. -/
  integrable_sigma_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume
  /-- Uniform matrix-measure bound `\mu(D_x f(x, u, t)) \le c_t`. -/
  matrixMeasure_le :
    ∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t
  /-- Uniform Loewner diffusion bound `g_t(x) g_t(x)^\top \preceq \sigma_t^2 I_n`. -/
  diffusion_le :
    ∀ t : ℝ≥0, ∀ x, g t x * (g t x)ᵀ ≤ (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =]
theorem hasBoundedSystemRates_iff {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {c σ : ℝ≥0 → ℝ} :
    HasBoundedSystemRates f g 𝒰 c σ ↔
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) ∧
      (∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume) ∧
      (∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume) ∧
      (∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t) ∧
      (∀ t : ℝ≥0, ∀ x, g t x * (g t x)ᵀ ≤ (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Definitional unfolding of `HasBoundedSystemRates`. -/
theorem hasBoundedSystemRates_def {n p m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (c σ : ℝ≥0 → ℝ) :
    HasBoundedSystemRates f g 𝒰 c σ =
      ((∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) ∧
      (∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume) ∧
      (∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume) ∧
      (∀ t : ℝ≥0, ∀ u ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z u t) x) ≤ c t) ∧
      (∀ t : ℝ≥0, ∀ x, g t x * (g t x)ᵀ ≤ (σ t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  propext hasBoundedSystemRates_iff

/-- Cumulative contraction rate integral `\psi_t = \int_0^t c_\tau \, d\tau`. -/
def rateIntegral (c : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Set.Iic t, c s ∂nnvolume

/-- Definitional unfolding of `rateIntegral`. -/
theorem rateIntegral_def (c : ℝ≥0 → ℝ) (t : ℝ≥0) :
    rateIntegral c t = ∫ s in Set.Iic t, c s ∂nnvolume := by rfl

@[simp, grind =]
theorem rateIntegral_zero (c : ℝ≥0 → ℝ) : rateIntegral c 0 = 0 := by
  rw [rateIntegral_def, nnvolume_restrict_Iic_eq_Ioc, Set.Ioc_self, Measure.restrict_empty,
    integral_zero_measure]

/-- Continuity of `t ↦ rateIntegral c t` when `c` is locally integrable on `[0, T]`. -/
theorem continuous_rateIntegral {c : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) :
    Continuous (rateIntegral c) := by
  have hc_ioc : ∀ T : ℝ≥0, IntegrableOn c (Set.Ioc 0 T) nnvolume := fun T ↦ by
    have h := hc T; rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at h
  exact (continuous_integral_Ioc_of_forall_integrable hc_ioc).congr fun t ↦ by
    rw [rateIntegral_def, nnvolume_restrict_Iic_eq_Ioc]

/-- Closed-form rate integral for constant `c_t ≡ c`: `rateIntegral (fun _ ↦ c) t = c * t`. -/
theorem rateIntegral_const (c : ℝ) (t : ℝ≥0) :
    rateIntegral (fun _ ↦ c) t = c * (t : ℝ) := by
  rw [rateIntegral_def, setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal,
    smul_eq_mul, mul_comm]

/-- Variance propagation factor
`\Psi_t = e^{2\psi_t} \int_0^t \sigma_\tau^2 e^{-2\psi_\tau} d\tau`. -/
def varianceFactor (c σ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (2 * rateIntegral c t) *
    ∫ s in Set.Iic t, (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s) ∂nnvolume

/-- Definitional unfolding of `varianceFactor`. -/
theorem varianceFactor_def (c σ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    varianceFactor c σ t =
      Real.exp (2 * rateIntegral c t) *
        ∫ s in Set.Iic t, (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s) ∂nnvolume := by rfl

@[simp, grind =]
theorem varianceFactor_zero (c σ : ℝ≥0 → ℝ) : varianceFactor c σ 0 = 0 := by
  rw [varianceFactor_def, nnvolume_restrict_Iic_eq_Ioc, Set.Ioc_self, Measure.restrict_empty,
    integral_zero_measure, mul_zero]

/-- Nonnegativity of `varianceFactor c σ t` for all `c, σ` and `t : ℝ≥0`. -/
theorem varianceFactor_nonneg (c σ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    0 ≤ varianceFactor c σ t :=
  mul_nonneg (Real.exp_nonneg _)
    (integral_nonneg fun s ↦ mul_nonneg (sq_nonneg (σ s)) (Real.exp_nonneg _))

/-- When `c = 0`, `varianceFactor 0 σ t = ∫ s in Iic t, (σ s) ^ 2 ∂nnvolume`. -/
theorem varianceFactor_zero_rate (σ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    varianceFactor (fun _ ↦ 0) σ t = ∫ s in Set.Iic t, (σ s) ^ 2 ∂nnvolume := by
  simp [varianceFactor_def, rateIntegral_const]

/-- Closed-form variance factor for `c ≡ 0` and constant `σ`:
`varianceFactor (fun _ ↦ 0) (fun _ ↦ σ) t = σ ^ 2 * t`. -/
theorem varianceFactor_zero_const (σ : ℝ) (t : ℝ≥0) :
    varianceFactor (fun _ ↦ 0) (fun _ ↦ σ) t = σ ^ 2 * (t : ℝ) := by
  rw [varianceFactor_zero_rate, setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal,
    smul_eq_mul, mul_comm]

/-- Closed-form variance factor for nonzero constant `c ≠ 0` and constant `σ`:
`varianceFactor (fun _ ↦ c) (fun _ ↦ σ) t = σ ^ 2 * (exp (2 * c * t) - 1) / (2 * c)`. -/
theorem varianceFactor_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) (σ : ℝ) (t : ℝ≥0) :
    varianceFactor (fun _ ↦ c) (fun _ ↦ σ) t =
      σ ^ 2 * (Real.exp (2 * c * (t : ℝ)) - 1) / (2 * c) := by
  rw [varianceFactor_def, rateIntegral_const]
  have hint_eq : (∫ s in Set.Iic t, σ ^ 2 * Real.exp (-2 * rateIntegral (fun _ ↦ c) s) ∂nnvolume) =
      ∫ r in (0 : ℝ)..(t : ℝ), σ ^ 2 * Real.exp (-2 * (c * r)) := by
    rw [setIntegral_Iic_nnvolume_eq_intervalIntegral]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hr
    simp [rateIntegral_const, Real.coe_toNNReal r hr.1.le]
  rw [hint_eq]
  let F : ℝ → ℝ := fun r ↦ -σ ^ 2 * Real.exp (-2 * c * r) / (2 * c)
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  have hderiv : ∀ r : ℝ, HasDerivAt F (σ ^ 2 * Real.exp (-2 * (c * r))) r := fun r ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * c * u) (-2 * c) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 * c)
    have h2 := ((h1.exp.const_mul (-σ ^ 2)).div_const (2 * c))
    refine h2.congr_deriv ?_
    field_simp [h2c]
  have hftc : (∫ r in (0 : ℝ)..(t : ℝ), σ ^ 2 * Real.exp (-2 * (c * r))) = F (t : ℝ) - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hderiv r)
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul continuous_id))))).intervalIntegrable 0 (t : ℝ))
  rw [hftc]
  dsimp only [F]
  have hexp_eq : 2 * (c * (t : ℝ)) = 2 * c * (t : ℝ) := by ring
  rw [hexp_eq]
  have hexp_prod : Real.exp (2 * c * (t : ℝ)) * Real.exp (-2 * c * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show 2 * c * (t : ℝ) + -2 * c * (t : ℝ) = 0 by ring, Real.exp_zero]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [div_sub_div_same, mul_div_assoc']
  have hnum : Real.exp (2 * c * (t : ℝ)) * (-σ ^ 2 * Real.exp (-2 * c * (t : ℝ)) - -σ ^ 2) =
      σ ^ 2 * (Real.exp (2 * c * (t : ℝ)) - 1) := by
    calc Real.exp (2 * c * (t : ℝ)) * (-σ ^ 2 * Real.exp (-2 * c * (t : ℝ)) - -σ ^ 2)
      _ = σ ^ 2 * (Real.exp (2 * c * (t : ℝ)) -
            Real.exp (2 * c * (t : ℝ)) * Real.exp (-2 * c * (t : ℝ))) := by ring
      _ = σ ^ 2 * (Real.exp (2 * c * (t : ℝ)) - 1) := by rw [hexp_prod]
  rw [hnum]

/-- Covering-number sub-Gaussian constant `\varepsilon_1 = 2 \log(1 + 2 / \varepsilon) /
(1 - \varepsilon)^2`. -/
def eps1 (ε : ℝ) : ℝ :=
  2 * Real.log (1 + 2 / ε) / (1 - ε) ^ 2

/-- Definitional unfolding of `eps1`. -/
theorem eps1_def (ε : ℝ) : eps1 ε = 2 * Real.log (1 + 2 / ε) / (1 - ε) ^ 2 := by rfl

/-- Tail sub-Gaussian constant `\varepsilon_2 = \frac{2}{(1 - \varepsilon)^2}`. -/
def eps2 (ε : ℝ) : ℝ :=
  2 / (1 - ε) ^ 2

/-- Definitional unfolding of `eps2`. -/
theorem eps2_def (ε : ℝ) : eps2 ε = 2 / (1 - ε) ^ 2 := by rfl

/-- Strict positivity of `eps1 ε` for `ε ∈ (0, 1)`. -/
theorem eps1_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 0 < eps1 ε := by
  rw [eps1_def]
  have h1 : 1 < 1 + 2 / ε := lt_add_of_pos_right 1 (div_pos two_pos hε.1)
  have hlog : 0 < Real.log (1 + 2 / ε) := Real.log_pos h1
  have hden : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε.2)
  positivity

/-- Strict positivity of `eps2 ε` for `ε ∈ (0, 1)`. -/
theorem eps2_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 0 < eps2 ε := by
  rw [eps2_def]
  have hden : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε.2)
  positivity

/-- High-probability stochastic deviation radius
`r_{\delta, t} = \sqrt{\Psi_t (\varepsilon_1 n + \varepsilon_2 \log(1/\delta))}`. -/
def stochDevBound (c σ : ℝ≥0 → ℝ) (n : ℕ) (δ ε : ℝ) (t : ℝ≥0) : ℝ :=
  Real.sqrt (varianceFactor c σ t * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)))

/-- Definitional unfolding of `stochDevBound`. -/
theorem stochDevBound_def (c σ : ℝ≥0 → ℝ) (n : ℕ) (δ ε : ℝ) (t : ℝ≥0) :
    stochDevBound c σ n δ ε t =
      Real.sqrt (varianceFactor c σ t * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))) := by rfl

@[simp, grind =]
theorem stochDevBound_zero (c σ : ℝ≥0 → ℝ) (n : ℕ) (δ ε : ℝ) :
    stochDevBound c σ n δ ε 0 = 0 := by
  simp [stochDevBound_def]

/-- Nonnegativity of `stochDevBound c σ n δ ε t`. -/
theorem stochDevBound_nonneg (c σ : ℝ≥0 → ℝ) (n : ℕ) (δ ε : ℝ) (t : ℝ≥0) :
    0 ≤ stochDevBound c σ n δ ε t :=
  Real.sqrt_nonneg _

/-- `\delta`-probabilistic reachable set (`\delta`-PRS) at time `t` with initial set `𝒳₀` and
admissible input set `𝒰`. -/
def IsProbReachableSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (𝒳₀ : Set (EuclideanSpace ℝ (Fin n)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (δ : ℝ) (t : ℝ≥0) (R : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  δ ∈ Set.Ioc 0 1 ∧
    ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) →
      ∀ X, IsStochTrajectory hW f g u x₀ X → P.real {ω | X t ω ∈ R} ≥ 1 - δ

/-- Definitional unfolding of `IsProbReachableSet`. -/
theorem isProbReachableSet_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (𝒳₀ : Set (EuclideanSpace ℝ (Fin n)))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p)))
    (δ : ℝ) (t : ℝ≥0) (R : Set (EuclideanSpace ℝ (Fin n))) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R =
      (δ ∈ Set.Ioc 0 1 ∧
        ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
          IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) →
          ∀ X, IsStochTrajectory hW f g u x₀ X → P.real {ω | X t ω ∈ R} ≥ 1 - δ) := by rfl

@[simp, grind =]
theorem isProbReachableSet_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {δ : ℝ} {t : ℝ≥0} {R : Set (EuclideanSpace ℝ (Fin n))} :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R ↔
      δ ∈ Set.Ioc 0 1 ∧
        ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
          IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) →
          ∀ X, IsStochTrajectory hW f g u x₀ X → P.real {ω | X t ω ∈ R} ≥ 1 - δ := by rfl

/-- Superset monotonicity of `\delta`-probabilistic reachable sets: if `R` is a `\delta`-PRS and
`R ⊆ R'`, then `R'` is also a `\delta`-PRS. -/
theorem IsProbReachableSet.mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {δ : ℝ} {t : ℝ≥0} {R R' : Set (EuclideanSpace ℝ (Fin n))}
    (hR : IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R) (hsub : R ⊆ R') :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R' := by
  have := hW.isProbabilityMeasure
  refine ⟨hR.1, fun x₀ hx₀ u hu_pc hu_mem X hX ↦ ?_⟩
  exact (hR.2 x₀ hx₀ u hu_pc hu_mem X hX).trans
    (measureReal_mono (fun ω hω ↦ hsub hω) (measure_ne_top P _))

end Papers.arxiv_2407_12225
end
