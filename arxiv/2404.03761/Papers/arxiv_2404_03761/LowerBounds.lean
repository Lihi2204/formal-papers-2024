module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2404_03761.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Limits of Learnability from Data: Adaptive `m`-Widths and Lower Bounds

This module formalizes Section 5 ("Limits of learnability from data") of Adcock, Brugiapaglia,
Dexter, and Moraga (`arXiv:2404.03761v1`), establishing information-theoretic lower bounds for
learning `(b, ε)`-holomorphic functions on `U = [-1, 1]^ℕ` from `m` adaptive bounded linear
measurements.

## Main declarations

* **Adaptive sampling operators**: `AdaptiveSamplingOp`,
  `AdaptiveSamplingOp.apply`, `AdaptiveSamplingOp.apply_eq_step`,
  `AdaptiveSamplingOp.apply_eq_of_zero_traj`,
  `pointwiseSamplingOp`, `pointwiseSamplingOp_apply`,
  `exists_adaptiveSamplingOp_nontrivial`.
* **`L^2_ϱ(U)` norm and bridge to `eLpNorm`**: `l2CubeNorm`,
  `l2CubeNorm_continuousMap_eq_eLpNorm`,
  `l2CubeNorm_le_sup_of_continuousMap`,
  `l2CubeNorm_add_le_of_continuousMap`, `coordContMap`,
  `l2CubeNorm_sq_linearComb_coordContMap`.
* **Adaptive `m`-widths and holomorphy class widths**: `adaptiveWidth`,
  `adaptiveWidth_le_one_of_subset_inHoloClass`, `thetaWidth`,
  `thetaMonotoneWidth`, `thetaKnownWidth`,
  `thetaKnownMonotoneWidth`,
  `thetaKnownMonotoneWidth_le_thetaKnownWidth`,
  `thetaKnownMonotoneWidth_le_thetaMonotoneWidth`,
  `thetaKnownWidth_le_thetaWidth`,
  `thetaMonotoneWidth_le_thetaWidth`.
* **Subspace cube-norm geometry and limits of learnability**:
  `exists_subspace_cube_norm_ge_sqrt_dim`,
  `lower_bounds_adaptive_width`,
  `exists_adaptiveWidth_strict_bounds`.

## Source correspondence

`adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
* Section 5.1: Adaptive sampling operators (`AdaptiveSamplingOp`, `AdaptiveSamplingOp.apply`,
  `pointwiseSamplingOp`), Definition `\label{def:m-width}` and `\label{Theta_m-def}`
  (`adaptiveWidth`).
* Section 5.2: Unknown-anisotropy and known-anisotropy widths (`thetaWidth`,
  `thetaMonotoneWidth`, `thetaKnownWidth`, `thetaKnownMonotoneWidth`), monotonicity inequalities,
  and Theorem `\label{t:lower-bounds}` (`\label{known-lower}`, `\label{unknown-lower-1}`,
  `\label{unknown-lower-2}`: `lower_bounds_adaptive_width`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

/-! ### 1. Adaptive Sampling Operators on `C(U, ℝ)` -/

/-- An adaptive linear sampling operator `S : C(U, ℝ) → ℝ^m`: at each step `i < m`, given the
vector `z : Fin i → ℝ` of the previous `i` measurements, `S.step i z` is a bounded linear
functional `C(UnitCubeInf, ℝ) →L[ℝ] ℝ`. -/
@[ext]
structure AdaptiveSamplingOp (m : ℕ) where
  /-- Step-`i` adaptive functional selecting a bounded linear functional from prior outputs. -/
  step : (i : Fin m) → (Fin i → ℝ) → (C(UnitCubeInf, ℝ) →L[ℝ] ℝ)

/-- Strong-induction auxiliary evaluator for an `AdaptiveSamplingOp`. -/
noncomputable def AdaptiveSamplingOp.applyAux {m : ℕ} (S : AdaptiveSamplingOp m)
    (f : C(UnitCubeInf, ℝ)) : (i : ℕ) → i < m → ℝ
  | i, hi => S.step ⟨i, hi⟩ (fun j : Fin i ↦ S.applyAux f j.1 (j.2.trans hi)) f
termination_by i => i
decreasing_by exact j.2

/-- Evaluates an adaptive sampling operator `S : AdaptiveSamplingOp m` on `f ∈ C(UnitCubeInf, ℝ)`,
producing the measurement vector `(S_1(f), S_2(f; S_1(f)), …, S_m(f; …)) ∈ ℝ^m`. -/
noncomputable def AdaptiveSamplingOp.apply {m : ℕ} (S : AdaptiveSamplingOp m)
    (f : C(UnitCubeInf, ℝ)) (i : Fin m) : ℝ :=
  S.applyAux f i.1 i.2

theorem AdaptiveSamplingOp.apply_def {m : ℕ} (S : AdaptiveSamplingOp m)
    (f : C(UnitCubeInf, ℝ)) (i : Fin m) : S.apply f i = S.applyAux f i.1 i.2 := rfl

/-- Unfolding recurrence for `AdaptiveSamplingOp.apply`: the `i`-th measurement feeds the prefix
`j ↦ S.apply f (j.castLT i.2)` into `S.step i`. -/
theorem AdaptiveSamplingOp.apply_eq_step {m : ℕ} (S : AdaptiveSamplingOp m)
    (f : C(UnitCubeInf, ℝ)) (i : Fin m) :
    S.apply f i = S.step i (fun j : Fin i.1 ↦ S.apply f ⟨j.1, j.2.trans i.2⟩) f := by
  rw [AdaptiveSamplingOp.apply_def, AdaptiveSamplingOp.applyAux]
  rfl

/-- Adaptive-to-nonadaptive reduction ("fooling along the zero trajectory"): if `g` lies in the
kernel of every linear functional `S.step i (prefix(S.apply 0))` encountered when `S` is evaluated
at `0`, then `S.apply g = S.apply 0`. -/
theorem AdaptiveSamplingOp.apply_eq_of_zero_traj {m : ℕ} (S : AdaptiveSamplingOp m)
    {g : C(UnitCubeInf, ℝ)}
    (hker : ∀ i : Fin m, S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩) g = 0) :
    S.apply g = S.apply 0 := by
  have haux : ∀ (n : ℕ) (hn : n < m), S.apply g ⟨n, hn⟩ = S.apply 0 ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [S.apply_eq_step g ⟨n, hn⟩, S.apply_eq_step 0 ⟨n, hn⟩]
      have hpref : (fun j : Fin n ↦ S.apply g ⟨j.1, j.2.trans hn⟩) =
          fun j : Fin n ↦ S.apply 0 ⟨j.1, j.2.trans hn⟩ :=
        funext fun j ↦ ih j.1 j.2 (j.2.trans hn)
      rw [hpref, hker ⟨n, hn⟩, map_zero]
  ext i
  exact haux i.1 i.2

/-- Non-adaptive standard information operator evaluating `f` at fixed sample points
`y : Fin m → UnitCubeInf`. -/
noncomputable def pointwiseSamplingOp {m : ℕ} (y : Fin m → UnitCubeInf) :
    AdaptiveSamplingOp m where
  step i _ := ContinuousMap.evalCLM ℝ (y i)

@[simp]
theorem pointwiseSamplingOp_apply {m : ℕ} (y : Fin m → UnitCubeInf)
    (f : C(UnitCubeInf, ℝ)) (i : Fin m) :
    (pointwiseSamplingOp y).apply f i = f (y i) := by
  rw [AdaptiveSamplingOp.apply_eq_step, pointwiseSamplingOp]
  rfl

/-- Concrete non-vacuity witness for `AdaptiveSamplingOp`: exhibits a genuinely adaptive 2-step
pointwise sampling operator whose second query point depends on the sign of the first measurement
`f(0)`, distinguishing functions that any fixed second-step functional would treat identically. -/
theorem exists_adaptiveSamplingOp_nontrivial :
    ∃ (S : AdaptiveSamplingOp 2) (f₁ f₂ : C(UnitCubeInf, ℝ)),
      S.apply f₁ 0 ≠ S.apply f₂ 0 ∧
      S.step ⟨1, by omega⟩ (fun _ ↦ S.apply f₁ 0) ≠
        S.step ⟨1, by omega⟩ (fun _ ↦ S.apply f₂ 0) := by
  let yZero : UnitCubeInf := fun _ ↦ ⟨0, by norm_num⟩
  let yOne : UnitCubeInf := fun _ ↦ ⟨1, by norm_num⟩
  let S : AdaptiveSamplingOp 2 :=
    { step := fun i z ↦
        if hi : i.1 = 0 then ContinuousMap.evalCLM ℝ yZero
        else if 0 ≤ z ⟨0, by omega⟩ then ContinuousMap.evalCLM ℝ yOne
        else ContinuousMap.evalCLM ℝ yZero }
  let f₁ : C(UnitCubeInf, ℝ) := ContinuousMap.const UnitCubeInf 1
  let f₂ : C(UnitCubeInf, ℝ) := ContinuousMap.const UnitCubeInf (-1)
  have hf₁0 : S.apply f₁ 0 = 1 := by rw [S.apply_eq_step]; simp [S, f₁]
  have hf₂0 : S.apply f₂ 0 = -1 := by rw [S.apply_eq_step]; simp [S, f₂]
  refine ⟨S, f₁, f₂, ?_, ?_⟩
  · rw [hf₁0, hf₂0]; norm_num
  · intro heq
    let g : C(UnitCubeInf, ℝ) :=
      ⟨fun y ↦ (y 0 : ℝ), continuous_subtype_val.comp (continuous_apply 0)⟩
    have hval := DFunLike.congr_fun heq g
    rw [hf₁0, hf₂0] at hval
    norm_num [S, g, yZero, yOne] at hval

/-! ### 2. `L^2_ϱ(U)` Norm, Coordinate Functions, and Orthogonality -/

/-- The `L^2_ϱ(U)` norm `√(∫ y, (f y)^2 ∂uniformCubeMeasure)` of a scalar function on
`UnitCubeInf`. -/
noncomputable def l2CubeNorm (f : UnitCubeInf → ℝ) : ℝ :=
  Real.sqrt (∫ y, (f y) ^ 2 ∂uniformCubeMeasure)

theorem l2CubeNorm_def (f : UnitCubeInf → ℝ) :
    l2CubeNorm f = Real.sqrt (∫ y, (f y) ^ 2 ∂uniformCubeMeasure) := rfl

theorem l2CubeNorm_nonneg (f : UnitCubeInf → ℝ) : 0 ≤ l2CubeNorm f := Real.sqrt_nonneg _

@[simp]
theorem l2CubeNorm_zero : l2CubeNorm 0 = 0 := by simp [l2CubeNorm_def]

@[simp]
theorem l2CubeNorm_neg (f : UnitCubeInf → ℝ) : l2CubeNorm (-f) = l2CubeNorm f := by
  simp [l2CubeNorm_def]

/-- Every continuous function on `UnitCubeInf` belongs to `L^p(uniformCubeMeasure)` for all `p`. -/
theorem memLp_continuousMap_uniformCubeMeasure (f : C(UnitCubeInf, ℝ))
    (p : ℝ≥0∞) : MemLp (f : UnitCubeInf → ℝ) p uniformCubeMeasure :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)

/-- For every continuous `f : C(UnitCubeInf, ℝ)`, `l2CubeNorm f` coincides with the canonical
Bochner/Lebesgue `L^2` norm `(MeasureTheory.eLpNorm f 2 uniformCubeMeasure).toReal`. -/
theorem l2CubeNorm_continuousMap_eq_eLpNorm (f : C(UnitCubeInf, ℝ)) :
    l2CubeNorm f = (MeasureTheory.eLpNorm (f : UnitCubeInf → ℝ) 2 uniformCubeMeasure).toReal := by
  have hf : MemLp (f : UnitCubeInf → ℝ) 2 uniformCubeMeasure :=
    memLp_continuousMap_uniformCubeMeasure f 2
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have hnn : 0 ≤ ∫ y, ‖f y‖ ^ (2 : ℝ≥0∞).toReal ∂uniformCubeMeasure :=
    integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, l2CubeNorm_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Supremum domination `‖f‖_{L^2_ϱ(U)} ≤ ‖f‖_{C(U)}` for continuous functions on the probability
space `(UnitCubeInf, uniformCubeMeasure)`. -/
theorem l2CubeNorm_le_sup_of_continuousMap (f : C(UnitCubeInf, ℝ)) :
    l2CubeNorm f ≤ ‖f‖ := by
  have hf_sq : Integrable (fun y : UnitCubeInf ↦ (f y) ^ 2) uniformCubeMeasure := by
    simpa [sq] using (memLp_continuousMap_uniformCubeMeasure f 2).integrable_sq
  have hbound : ∫ y, (f y) ^ 2 ∂uniformCubeMeasure ≤ ‖f‖ ^ 2 := by
    calc ∫ y, (f y) ^ 2 ∂uniformCubeMeasure
        ≤ ∫ _ : UnitCubeInf, ‖f‖ ^ 2 ∂uniformCubeMeasure := by
          refine integral_mono hf_sq (integrable_const _) fun y ↦ ?_
          have hy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
      _ = ‖f‖ ^ 2 := by simp
  calc l2CubeNorm f ≤ Real.sqrt (‖f‖ ^ 2) := Real.sqrt_le_sqrt hbound
    _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f)

/-- Triangle inequality `l2CubeNorm (f + g) ≤ l2CubeNorm f + l2CubeNorm g` on `C(UnitCubeInf, ℝ)`,
inherited directly from `MeasureTheory.eLpNorm_add_le`. -/
theorem l2CubeNorm_add_le_of_continuousMap (f g : C(UnitCubeInf, ℝ)) :
    l2CubeNorm (f + g : C(UnitCubeInf, ℝ)) ≤ l2CubeNorm f + l2CubeNorm g := by
  have hf := memLp_continuousMap_uniformCubeMeasure f 2
  have hg := memLp_continuousMap_uniformCubeMeasure g 2
  rw [l2CubeNorm_continuousMap_eq_eLpNorm (f + g), l2CubeNorm_continuousMap_eq_eLpNorm f,
    l2CubeNorm_continuousMap_eq_eLpNorm g]
  have hle : eLpNorm ((f : UnitCubeInf → ℝ) + (g : UnitCubeInf → ℝ)) 2 uniformCubeMeasure ≤
      eLpNorm (f : UnitCubeInf → ℝ) 2 uniformCubeMeasure +
        eLpNorm (g : UnitCubeInf → ℝ) 2 uniformCubeMeasure :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc (eLpNorm ((f + g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) 2 uniformCubeMeasure).toReal
      = (eLpNorm ((f : UnitCubeInf → ℝ) + (g : UnitCubeInf → ℝ)) 2 uniformCubeMeasure).toReal := rfl
    _ ≤ (eLpNorm (f : UnitCubeInf → ℝ) 2 uniformCubeMeasure +
          eLpNorm (g : UnitCubeInf → ℝ) 2 uniformCubeMeasure).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
          hle
    _ = (eLpNorm (f : UnitCubeInf → ℝ) 2 uniformCubeMeasure).toReal +
          (eLpNorm (g : UnitCubeInf → ℝ) 2 uniformCubeMeasure).toReal :=
        ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne

/-- Scaling homogeneity `l2CubeNorm (c • f) = |c| * l2CubeNorm f` for `f : C(UnitCubeInf, ℝ)`. -/
theorem l2CubeNorm_smul_of_continuousMap (c : ℝ) (f : C(UnitCubeInf, ℝ)) :
    l2CubeNorm (c • f : C(UnitCubeInf, ℝ)) = |c| * l2CubeNorm f := by
  have hrew : (fun y : UnitCubeInf ↦ ((c • f : C(UnitCubeInf, ℝ)) y) ^ 2) =
      fun y : UnitCubeInf ↦ c ^ 2 * (f y) ^ 2 := by
    ext y; simp [mul_pow]
  rw [l2CubeNorm_def, l2CubeNorm_def, hrew, integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- The `j`-th coordinate projection `y ↦ (y j : ℝ)` as an element of `C(UnitCubeInf, ℝ)`. -/
def coordContMap (j : ℕ) : C(UnitCubeInf, ℝ) :=
  ⟨fun y ↦ (y j : ℝ), continuous_subtype_val.comp (continuous_apply j)⟩

@[simp]
theorem coordContMap_apply (j : ℕ) (y : UnitCubeInf) : coordContMap j y = (y j : ℝ) := rfl

@[simp]
theorem norm_coordContMap (j : ℕ) : ‖coordContMap j‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun y ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using abs_le.mpr (y j).2
  · let y₁ : UnitCubeInf := fun _ ↦ ⟨1, by norm_num⟩
    simpa [y₁] using (coordContMap j).norm_coe_le_norm y₁

private lemma integral_coord_uniformIntervalMeasure :
    ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ∂uniformIntervalMeasure = 0 := by
  rw [integral_uniformIntervalMeasure_real (g' := fun t : ℝ ↦ t) (fun _ ↦ rfl)]
  simp

private lemma integral_coord_sq_uniformIntervalMeasure :
    ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ^ 2 ∂uniformIntervalMeasure = 1 / 3 := by
  rw [integral_uniformIntervalMeasure_real (g' := fun t : ℝ ↦ t ^ 2) (fun _ ↦ rfl)]
  norm_num [integral_pow]

private lemma integral_coordContMap_sq (j : ℕ) :
    ∫ y : UnitCubeInf, (coordContMap j y) ^ 2 ∂uniformCubeMeasure = 1 / 3 := by
  have hmeas : Measurable (fun y : UnitCubeInf ↦ y j) := measurable_pi_apply j
  have hf : AEStronglyMeasurable (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ 2)
      uniformIntervalMeasure :=
    (continuous_subtype_val.pow 2).aestronglyMeasurable
  have hmap := integral_map (μ := uniformCubeMeasure) (φ := fun y : UnitCubeInf ↦ y j)
    (f := fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ 2) hmeas.aemeasurable
    (by rwa [uniformCubeMeasure_map_eval j])
  simpa only [coordContMap_apply, uniformCubeMeasure_map_eval j,
    integral_coord_sq_uniformIntervalMeasure] using hmap.symm

private lemma integral_coordContMap_mul_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ y : UnitCubeInf, coordContMap j y * coordContMap k y ∂uniformCubeMeasure = 0 := by
  have hindep : IndepFun (coordContMap j) (coordContMap k) uniformCubeMeasure := by
    rw [uniformCubeMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformIntervalMeasure)
      (X := fun _ (x : Set.Icc (-1 : ℝ) 1) ↦ (x : ℝ))
      (fun _ ↦ continuous_subtype_val.measurable)).indepFun hjk
  rw [hindep.integral_fun_mul_eq_mul_integral (coordContMap j).continuous.aestronglyMeasurable
    (coordContMap k).continuous.aestronglyMeasurable]
  have hmeas : Measurable (fun y : UnitCubeInf ↦ y j) := measurable_pi_apply j
  have hmap := integral_map (μ := uniformCubeMeasure) (φ := fun y : UnitCubeInf ↦ y j)
    (f := fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ)) hmeas.aemeasurable
    (by rw [uniformCubeMeasure_map_eval j]; exact continuous_subtype_val.aestronglyMeasurable)
  have hj0 : ∫ y : UnitCubeInf, coordContMap j y ∂uniformCubeMeasure = 0 := by
    simpa only [coordContMap_apply, uniformCubeMeasure_map_eval j,
      integral_coord_uniformIntervalMeasure] using hmap.symm
  rw [hj0, zero_mul]

/-- Exact `L^2_ϱ(U)` Parseval identity for finite linear combinations of coordinate functions:
`(l2CubeNorm (∑ j ∈ s, c j • coordContMap j))^2 = (1 / 3) * ∑ j ∈ s, (c j)^2`. -/
theorem l2CubeNorm_sq_linearComb_coordContMap (s : Finset ℕ) (c : ℕ → ℝ) :
    (l2CubeNorm (∑ j ∈ s, c j • coordContMap j : C(UnitCubeInf, ℝ))) ^ 2 =
      (1 / 3 : ℝ) * ∑ j ∈ s, (c j) ^ 2 := by
  let F : C(UnitCubeInf, ℝ) := ∑ j ∈ s, c j • coordContMap j
  have hnn : 0 ≤ ∫ y, (F y) ^ 2 ∂uniformCubeMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  rw [l2CubeNorm_def, Real.sq_sqrt hnn]
  have hexpand : (fun y : UnitCubeInf ↦ (F y) ^ 2) = fun y : UnitCubeInf ↦
      ∑ j ∈ s, ∑ k ∈ s, (c j * c k) * (coordContMap j y * coordContMap k y) := by
    ext y
    have hval : F y = ∑ j ∈ s, c j * coordContMap j y := by
      simp [F, ContinuousMap.coe_sum, Finset.sum_apply]
    rw [hval, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ j k : ℕ, Integrable
      (fun y : UnitCubeInf ↦ (c j * c k) * (coordContMap j y * coordContMap k y))
      uniformCubeMeasure := fun j k ↦
    (memLp_continuousMap_uniformCubeMeasure
      ((c j * c k) • (coordContMap j * coordContMap k)) 1).integrable le_rfl
  rw [hexpand, integral_finsetSum s fun j _ ↦ integrable_finsetSum s fun k _ ↦ hint j k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum s fun k _ ↦ hint j k]
  calc ∑ k ∈ s, ∫ y : UnitCubeInf,
        (c j * c k) * (coordContMap j y * coordContMap k y) ∂uniformCubeMeasure
      = ∑ k ∈ s, if k = j then (1 / 3 : ℝ) * (c j) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul]
        rcases eq_or_ne k j with rfl | hkj
        · simp only [↓reduceIte, ← sq, integral_coordContMap_sq k]; ring
        · rw [ite_eq_right hkj, integral_coordContMap_mul_of_ne (Ne.symm hkj), mul_zero]
    _ = (1 / 3 : ℝ) * (c j) ^ 2 := by simp [hj]

/-! ### 3. Adaptive `m`-Widths and Monotonicity Between Anisotropy Regimes -/

/-- The adaptive `m`-width `Θ_m(K)` of a class `K ⊆ C(UnitCubeInf, ℝ)` (represented via its
coercion into `UnitCubeInf → ℝ`), defined as the infimum in `ℝ≥0∞` (converted to `ℝ` via
`.toReal`) over all `m`-step adaptive linear sampling operators `S` and arbitrary (potentially
nonlinear) reconstruction maps `R : ℝ^m → C(U, ℝ)` of the worst-case `L^2_ϱ(U)` recovery error
over continuous members of `K`. -/
noncomputable def adaptiveWidth (m : ℕ) (K : Set (UnitCubeInf → ℝ)) : ℝ :=
  (⨅ (S : AdaptiveSamplingOp m) (R : (Fin m → ℝ) → C(UnitCubeInf, ℝ)),
    ⨆ (f : C(UnitCubeInf, ℝ)) (_ : (f : UnitCubeInf → ℝ) ∈ K),
      ENNReal.ofReal (l2CubeNorm (f - R (S.apply f) : C(UnitCubeInf, ℝ)))).toReal

theorem adaptiveWidth_def (m : ℕ) (K : Set (UnitCubeInf → ℝ)) :
    adaptiveWidth m K =
      (⨅ (S : AdaptiveSamplingOp m) (R : (Fin m → ℝ) → C(UnitCubeInf, ℝ)),
        ⨆ (f : C(UnitCubeInf, ℝ)) (_ : (f : UnitCubeInf → ℝ) ∈ K),
          ENNReal.ofReal (l2CubeNorm (f - R (S.apply f) : C(UnitCubeInf, ℝ)))).toReal := rfl

theorem adaptiveWidth_nonneg (m : ℕ) (K : Set (UnitCubeInf → ℝ)) : 0 ≤ adaptiveWidth m K :=
  ENNReal.toReal_nonneg

private lemma iInf_adaptiveWidth_le_one_of_norm_le_one (m : ℕ) {K : Set (UnitCubeInf → ℝ)}
    (hK : ∀ f : C(UnitCubeInf, ℝ), (f : UnitCubeInf → ℝ) ∈ K → ‖f‖ ≤ 1) :
    (⨅ (S : AdaptiveSamplingOp m) (R : (Fin m → ℝ) → C(UnitCubeInf, ℝ)),
      ⨆ (f : C(UnitCubeInf, ℝ)) (_ : (f : UnitCubeInf → ℝ) ∈ K),
        ENNReal.ofReal (l2CubeNorm (f - R (S.apply f) : C(UnitCubeInf, ℝ)))) ≤ 1 := by
  refine iInf_le_of_le ⟨fun _ _ ↦ 0⟩ (iInf_le_of_le (fun _ ↦ 0) ?_)
  refine iSup₂_le fun f hf ↦ ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using (l2CubeNorm_le_sup_of_continuousMap f).trans (hK f hf)

/-- Every function in `InHoloClass b` is bounded in uniform norm by `1` on `UnitCubeInf`. -/
private lemma norm_le_one_of_inHoloClass {b : ℕ → ℝ} {f : C(UnitCubeInf, ℝ)}
    (hf : InHoloClass b (f : UnitCubeInf → ℝ)) : ‖f‖ ≤ 1 := by
  rw [inHoloClass_real_iff] at hf
  rcases hf with ⟨_, F, _, _, _, _, hext, hbdd⟩
  refine (ContinuousMap.norm_le f zero_le_one).mpr fun y ↦ ?_
  have hy := hbdd _ (unitCubeToComplex_mem_bernsteinRegion zero_le_one y)
  rwa [hext y, Complex.norm_real] at hy

private lemma norm_le_one_of_inHoloClassLp {p : ℝ} {f : C(UnitCubeInf, ℝ)}
    (hf : InHoloClassLp p (f : UnitCubeInf → ℝ)) : ‖f‖ ≤ 1 := by
  rcases hf with ⟨_, _, _, _, hb⟩
  exact norm_le_one_of_inHoloClass hb

private lemma norm_le_one_of_inHoloClassMonotoneLp {p : ℝ} {f : C(UnitCubeInf, ℝ)}
    (hf : InHoloClassMonotoneLp p (f : UnitCubeInf → ℝ)) : ‖f‖ ≤ 1 := by
  rcases hf with ⟨_, _, _, _, hb⟩
  exact norm_le_one_of_inHoloClass hb

/-- Trivial zero-reconstruction upper bound: whenever every `f ∈ K` satisfies `‖f‖_{C(U)} ≤ 1`,
`adaptiveWidth m K ≤ 1`. -/
theorem adaptiveWidth_le_one_of_norm_le_one (m : ℕ) {K : Set (UnitCubeInf → ℝ)}
    (hK : ∀ f : C(UnitCubeInf, ℝ), (f : UnitCubeInf → ℝ) ∈ K → ‖f‖ ≤ 1) :
    adaptiveWidth m K ≤ 1 := by
  have hle := ENNReal.toReal_mono ENNReal.one_ne_top (iInf_adaptiveWidth_le_one_of_norm_le_one m hK)
  rwa [ENNReal.toReal_one] at hle

/-- Specialization of `adaptiveWidth_le_one_of_norm_le_one` to subsets of `InHoloClass b`. -/
theorem adaptiveWidth_le_one_of_subset_inHoloClass (m : ℕ) {b : ℕ → ℝ}
    {K : Set (UnitCubeInf → ℝ)} (hK : K ⊆ {h | InHoloClass b h}) :
    adaptiveWidth m K ≤ 1 :=
  adaptiveWidth_le_one_of_norm_le_one m fun _ hf ↦ norm_le_one_of_inHoloClass (hK hf)

/-- Monotonicity of `adaptiveWidth` under class inclusion `K₁ ⊆ K₂` whenever `K₂` is uniformly
bounded in `C(UnitCubeInf, ℝ)` by `1` (so the `ℝ≥0∞` minimax value is finite). -/
theorem adaptiveWidth_mono_of_norm_le_one (m : ℕ) {K₁ K₂ : Set (UnitCubeInf → ℝ)}
    (hsub : K₁ ⊆ K₂) (hK₂ : ∀ f : C(UnitCubeInf, ℝ), (f : UnitCubeInf → ℝ) ∈ K₂ → ‖f‖ ≤ 1) :
    adaptiveWidth m K₁ ≤ adaptiveWidth m K₂ := by
  have htop : (⨅ (S : AdaptiveSamplingOp m) (R : (Fin m → ℝ) → C(UnitCubeInf, ℝ)),
      ⨆ (f : C(UnitCubeInf, ℝ)) (_ : (f : UnitCubeInf → ℝ) ∈ K₂),
        ENNReal.ofReal (l2CubeNorm (f - R (S.apply f) : C(UnitCubeInf, ℝ)))) ≠ ⊤ :=
    ((iInf_adaptiveWidth_le_one_of_norm_le_one m hK₂).trans_lt ENNReal.one_lt_top).ne
  refine ENNReal.toReal_mono htop (iInf_mono fun S ↦ iInf_mono fun R ↦ ?_)
  exact iSup_mono fun _ ↦ iSup_le fun hf₁ ↦ le_iSup_of_le (hsub hf₁) le_rfl

/-- Core symmetric zero-trajectory lower bound lemma: if `K` is bounded in `C(U)` by `1` and for
every adaptive sampling operator `S` there exists `g ∈ C(U)` with `g, -g ∈ K`, `g` in the kernel of
every zero-trajectory step of `S`, and `c ≤ l2CubeNorm g`, then `c ≤ adaptiveWidth m K`. -/
theorem le_adaptiveWidth_of_forall_zero_traj {m : ℕ} {K : Set (UnitCubeInf → ℝ)} {c : ℝ}
    (hK : ∀ f : C(UnitCubeInf, ℝ), (f : UnitCubeInf → ℝ) ∈ K → ‖f‖ ≤ 1)
    (hfool : ∀ S : AdaptiveSamplingOp m, ∃ g : C(UnitCubeInf, ℝ),
      (g : UnitCubeInf → ℝ) ∈ K ∧ ((-g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) ∈ K ∧
      (∀ i : Fin m, S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩) g = 0) ∧
      c ≤ l2CubeNorm g) :
    c ≤ adaptiveWidth m K := by
  have htop : (⨅ (S : AdaptiveSamplingOp m) (R : (Fin m → ℝ) → C(UnitCubeInf, ℝ)),
      ⨆ (f : C(UnitCubeInf, ℝ)) (_ : (f : UnitCubeInf → ℝ) ∈ K),
        ENNReal.ofReal (l2CubeNorm (f - R (S.apply f) : C(UnitCubeInf, ℝ)))) ≠ ⊤ :=
    ((iInf_adaptiveWidth_le_one_of_norm_le_one m hK).trans_lt ENNReal.one_lt_top).ne
  rw [adaptiveWidth_def, ← ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_iInf fun S ↦ le_iInf fun R ↦ ?_
  obtain ⟨g, hgK, hngK, hker, hcg⟩ := hfool S
  have hSg : S.apply g = S.apply 0 := S.apply_eq_of_zero_traj hker
  have hSng : S.apply (-g) = S.apply 0 := S.apply_eq_of_zero_traj fun i ↦ by
    rw [map_neg, hker i, neg_zero]
  let h : C(UnitCubeInf, ℝ) := R (S.apply 0)
  have h2g : ((2 : ℝ) • g : C(UnitCubeInf, ℝ)) = (g - h) + -(-g - h) := by ext y; simp; ring
  have htri : 2 * l2CubeNorm g ≤
      l2CubeNorm (g - h : C(UnitCubeInf, ℝ)) + l2CubeNorm (-g - h : C(UnitCubeInf, ℝ)) := by
    have h1 := l2CubeNorm_smul_of_continuousMap 2 g
    rw [abs_of_nonneg zero_le_two] at h1
    calc 2 * l2CubeNorm g
        = l2CubeNorm (((2 : ℝ) • g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) := h1.symm
      _ = l2CubeNorm (((g - h) + -(-g - h) : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) :=
          congrArg (fun u : C(UnitCubeInf, ℝ) ↦ l2CubeNorm (u : UnitCubeInf → ℝ)) h2g
      _ ≤ l2CubeNorm (g - h : C(UnitCubeInf, ℝ)) + l2CubeNorm (-(-g - h) : C(UnitCubeInf, ℝ)) :=
          l2CubeNorm_add_le_of_continuousMap _ _
      _ = l2CubeNorm (g - h : C(UnitCubeInf, ℝ)) + l2CubeNorm (-g - h : C(UnitCubeInf, ℝ)) := by
          rw [ContinuousMap.coe_neg, l2CubeNorm_neg]
  have hmax : c ≤ max (l2CubeNorm (g - h : C(UnitCubeInf, ℝ)))
      (l2CubeNorm (-g - h : C(UnitCubeInf, ℝ))) := by
    rcases le_total (l2CubeNorm (g - h : C(UnitCubeInf, ℝ)))
        (l2CubeNorm (-g - h : C(UnitCubeInf, ℝ))) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  rcases le_max_iff.mp hmax with hleft | hright
  · refine (ENNReal.ofReal_le_ofReal hleft).trans ?_
    have heq : R (S.apply g) = h := congrArg R hSg
    rw [← heq]
    exact le_iSup_of_le g (le_iSup_of_le hgK le_rfl)
  · refine (ENNReal.ofReal_le_ofReal hright).trans ?_
    have heq : R (S.apply (-g)) = h := congrArg R hSng
    rw [← heq]
    exact le_iSup_of_le (-g) (le_iSup_of_le hngK le_rfl)

/-- Unknown-anisotropy `ℓ^p` adaptive `m`-width `θ_m(p) = Θ_m(ℋ(p))`. -/
noncomputable def thetaWidth (m : ℕ) (p : ℝ) : ℝ :=
  adaptiveWidth m {f | InHoloClassLp p f}

theorem thetaWidth_def (m : ℕ) (p : ℝ) :
    thetaWidth m p = adaptiveWidth m {f | InHoloClassLp p f} := rfl

/-- Unknown-anisotropy monotone `ℓ^p_M` adaptive `m`-width `θ_m(p, M) = Θ_m(ℋ(p, M))`. -/
noncomputable def thetaMonotoneWidth (m : ℕ) (p : ℝ) : ℝ :=
  adaptiveWidth m {f | InHoloClassMonotoneLp p f}

theorem thetaMonotoneWidth_def (m : ℕ) (p : ℝ) :
    thetaMonotoneWidth m p = adaptiveWidth m {f | InHoloClassMonotoneLp p f} := rfl

/-- Known-anisotropy `ℓ^p` adaptive `m`-width `\overline{θ_m}(p)`, allowing `(S, R)` to depend on
the anisotropy sequence `b ∈ ℓ^p(ℕ)` with `b ≥ 0` and `‖b‖_p ≤ 1`. -/
noncomputable def thetaKnownWidth (m : ℕ) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧
    r = adaptiveWidth m {f | InHoloClass b f}}

theorem thetaKnownWidth_def (m : ℕ) (p : ℝ) :
    thetaKnownWidth m p =
      sSup {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧
        r = adaptiveWidth m {f | InHoloClass b f}} := rfl

/-- Known-anisotropy monotone `ℓ^p_M` adaptive `m`-width `\overline{θ_m}(p, M)`, allowing `(S, R)`
to depend on `b ∈ ℓ^p_M(ℕ)` with `b ≥ 0` and `‖b‖_{p, M} ≤ 1`. -/
noncomputable def thetaKnownMonotoneWidth (m : ℕ) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧
    r = adaptiveWidth m {f | InHoloClass b f}}

theorem thetaKnownMonotoneWidth_def (m : ℕ) (p : ℝ) :
    thetaKnownMonotoneWidth m p =
      sSup {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧
        r = adaptiveWidth m {f | InHoloClass b f}} := rfl

private lemma bddAbove_thetaKnownWidth_set (m : ℕ) (p : ℝ) :
    BddAbove {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧
      r = adaptiveWidth m {f | InHoloClass b f}} := by
  refine ⟨1, ?_⟩
  rintro r ⟨b, _, _, _, rfl⟩
  exact adaptiveWidth_le_one_of_subset_inHoloClass m Subset.rfl

private lemma bddAbove_thetaKnownMonotoneWidth_set (m : ℕ) (p : ℝ) :
    BddAbove {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧
      r = adaptiveWidth m {f | InHoloClass b f}} := by
  refine ⟨1, ?_⟩
  rintro r ⟨b, _, _, _, rfl⟩
  exact adaptiveWidth_le_one_of_subset_inHoloClass m Subset.rfl

private lemma nonempty_thetaKnownMonotoneWidth_set (m : ℕ) {p : ℝ} (hp : 0 < p) :
    {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧
      r = adaptiveWidth m {f | InHoloClass b f}}.Nonempty := by
  let b0 : ℕ → ℝ := fun _ ↦ 0
  refine ⟨adaptiveWidth m {f | InHoloClass b0 f}, b0, fun _ ↦ le_rfl, ?_, ?_, rfl⟩
  · exact inMonotoneLp_of_antitone (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
      (by rw [inLpSeq_def]; simp [b0, Real.zero_rpow hp.ne', summable_zero])
  · rw [monotoneLpNorm_eq_lpNorm_of_antitone (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl), lpNorm_def]
    simp only [norm_zero, Real.zero_rpow hp.ne', tsum_zero,
      Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact zero_le_one

/-- Monotonicity `\overline{θ_m}(p, M) ≤ \overline{θ_m}(p)` for `0 < p`. -/
theorem thetaKnownMonotoneWidth_le_thetaKnownWidth (m : ℕ) {p : ℝ} (hp : 0 < p) :
    thetaKnownMonotoneWidth m p ≤ thetaKnownWidth m p := by
  refine csSup_le_csSup (bddAbove_thetaKnownWidth_set m p)
    (nonempty_thetaKnownMonotoneWidth_set m hp) ?_
  rintro r ⟨b, hb_nn, hb_mon, hb_norm, rfl⟩
  exact ⟨b, hb_nn, hb_mon.inLpSeq hp.le,
    (lpNorm_le_monotoneLpNorm hp.le hb_mon).trans hb_norm, rfl⟩

/-- Monotonicity `\overline{θ_m}(p, M) ≤ θ_m(p, M)` for `0 < p` (known vs unknown anisotropy). -/
theorem thetaKnownMonotoneWidth_le_thetaMonotoneWidth (m : ℕ) {p : ℝ} (hp : 0 < p) :
    thetaKnownMonotoneWidth m p ≤ thetaMonotoneWidth m p := by
  refine csSup_le (nonempty_thetaKnownMonotoneWidth_set m hp) ?_
  rintro r ⟨b, hb_nn, hb_mon, hb_norm, rfl⟩
  exact adaptiveWidth_mono_of_norm_le_one m
    (fun _ hf ↦ ⟨b, hb_nn, hb_mon, hb_norm, hf⟩)
    (fun _ hf ↦ norm_le_one_of_inHoloClassMonotoneLp hf)

/-- Monotonicity `\overline{θ_m}(p) ≤ θ_m(p)` for `0 < p` (known vs unknown anisotropy). -/
theorem thetaKnownWidth_le_thetaWidth (m : ℕ) {p : ℝ} (hp : 0 < p) :
    thetaKnownWidth m p ≤ thetaWidth m p := by
  have hne : {r : ℝ | ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧
      r = adaptiveWidth m {f | InHoloClass b f}}.Nonempty := by
    obtain ⟨r, b, hb_nn, hb_mon, hb_norm, hr⟩ := nonempty_thetaKnownMonotoneWidth_set m hp
    exact ⟨r, b, hb_nn, hb_mon.inLpSeq hp.le,
      (lpNorm_le_monotoneLpNorm hp.le hb_mon).trans hb_norm, hr⟩
  refine csSup_le hne ?_
  rintro r ⟨b, hb_nn, hb_lp, hb_norm, rfl⟩
  exact adaptiveWidth_mono_of_norm_le_one m
    (fun _ hf ↦ ⟨b, hb_nn, hb_lp, hb_norm, hf⟩)
    (fun _ hf ↦ norm_le_one_of_inHoloClassLp hf)

/-- Monotonicity `θ_m(p, M) ≤ θ_m(p)` for `0 ≤ p`. -/
theorem thetaMonotoneWidth_le_thetaWidth (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    thetaMonotoneWidth m p ≤ thetaWidth m p :=
  adaptiveWidth_mono_of_norm_le_one m (fun _ hf ↦ hf.inHoloClassLp hp)
    (fun _ hf ↦ norm_le_one_of_inHoloClassLp hf)

/-! ### 4. Subspace Cube-Norm Geometry and Holomorphic Linear Combinations -/

/-- Every subspace `K₀ ⊆ (Fin N → ℝ)` of dimension `k ≤ Module.finrank ℝ K₀` contains a point in
the unit cube `[-1, 1]^N` with Euclidean norm at least `√k`: maximizing `∑ j, (x j)^2` on the
compact polytope `K₀ ∩ [-1, 1]^N` forces at least `k` active facets `|x j| = 1`. -/
theorem exists_subspace_cube_norm_ge_sqrt_dim {N k : ℕ} (K₀ : Submodule ℝ (Fin N → ℝ))
    (hk : k ≤ Module.finrank ℝ K₀) :
    ∃ x ∈ K₀, (∀ j : Fin N, |x j| ≤ 1) ∧ (k : ℝ) ≤ ∑ j : Fin N, (x j) ^ 2 := by
  classical
  let C : Set K₀ := Metric.closedBall (0 : K₀) 1
  have hC_mem : ∀ u : K₀, u ∈ C ↔ ∀ j : Fin N, |u.1 j| ≤ 1 := by
    intro u
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(u : Fin N → ℝ)‖ ≤ 1 ↔ ∀ j : Fin N, |u.1 j| ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp [Real.norm_eq_abs]
  have hC_comp : IsCompact C := isCompact_closedBall (0 : K₀) 1
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let φ : K₀ → ℝ := fun u ↦ ∑ j : Fin N, (u.1 j) ^ 2
  have hφ_cont : Continuous φ :=
    continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_subtype_val).pow 2
  obtain ⟨u, huC, humax⟩ := hC_comp.exists_isMaxOn hC_ne hφ_cont.continuousOn
  have hu_le : ∀ j : Fin N, |u.1 j| ≤ 1 := (hC_mem u).mp huC
  let active : Finset (Fin N) := Finset.univ.filter (fun j ↦ |u.1 j| = 1)
  have hcard : k ≤ active.card := by
    by_contra! hlt
    let res : K₀ →ₗ[ℝ] (active → ℝ) :=
      { toFun := fun v i ↦ v.1 i.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrank_eq := LinearMap.finrank_range_add_finrank_ker res
    have hrange_le : Module.finrank ℝ (LinearMap.range res) ≤ active.card := by
      calc Module.finrank ℝ (LinearMap.range res)
          ≤ Module.finrank ℝ (active → ℝ) := Submodule.finrank_le _
        _ = active.card := by simp
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) := by omega
    obtain ⟨w, hw_ker, hw_ne⟩ : ∃ w ∈ LinearMap.ker res, w ≠ 0 := by
      have hbot : LinearMap.ker res ≠ ⊥ := fun h ↦ by
        rw [h, finrank_bot] at hker_pos
        exact Nat.lt_irrefl 0 hker_pos
      exact Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hw_ne_val : (w.1 : Fin N → ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hw_ne
    have hw_sq_pos : 0 < ∑ j : Fin N, (w.1 j) ^ 2 := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, w.1 j₀ ≠ 0 := Function.ne_iff.mp hw_ne_val
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
    have hw_act : ∀ j ∈ active, w.1 j = 0 := fun j hj ↦ congrFun hw_ker ⟨j, hj⟩
    let stepBound : Fin N → ℝ := fun j ↦
      if |u.1 j| = 1 then 1 else (1 - |u.1 j|) / (|w.1 j| + 1)
    have hstep_pos : ∀ j : Fin N, 0 < stepBound j := fun j ↦ by
      dsimp only [stepBound]
      split_ifs with hj
      · exact zero_lt_one
      · have hlt1 : |u.1 j| < 1 := lt_of_le_of_ne (hu_le j) hj
        exact div_pos (sub_pos.mpr hlt1) (by positivity)
    let t : ℝ := if hN : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.inf' hN stepBound else 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hN
      · exact (Finset.lt_inf'_iff hN).mpr fun j _ ↦ hstep_pos j
      · exact zero_lt_one
    have ht_le : ∀ j : Fin N, t ≤ stepBound j := fun j ↦ by
      have hN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
      dsimp only [t]
      rw [dite_eq_left hN]
      exact Finset.inf'_le stepBound (Finset.mem_univ j)
    have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → u + (sgn * t) • w ∈ C := by
      intro sgn hsgn
      rw [hC_mem]
      intro j
      change |u.1 j + (sgn * t) * w.1 j| ≤ 1
      by_cases hj : |u.1 j| = 1
      · have hwj : w.1 j = 0 := hw_act j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        rw [hwj, mul_zero, add_zero, hj]
      · have hlt1 : |u.1 j| < 1 := lt_of_le_of_ne (hu_le j) hj
        have htle : t ≤ (1 - |u.1 j|) / (|w.1 j| + 1) := by
          simpa [stepBound, hj] using ht_le j
        have hprod : t * |w.1 j| ≤ 1 - |u.1 j| := by
          calc t * |w.1 j| ≤ t * (|w.1 j| + 1) := by nlinarith [ht_pos, abs_nonneg (w.1 j)]
            _ ≤ 1 - |u.1 j| := (le_div_iff₀ (by positivity)).mp htle
        calc |u.1 j + (sgn * t) * w.1 j|
            ≤ |u.1 j| + |(sgn * t) * w.1 j| := abs_add_le _ _
          _ = |u.1 j| + t * |w.1 j| := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos ht_pos]
          _ ≤ 1 := by linarith
    have hmax_plus : φ (u + ((1 : ℝ) * t) • w) ≤ φ u :=
      humax (hmem_pm 1 (by norm_num))
    have hmax_minus : φ (u + ((-1 : ℝ) * t) • w) ≤ φ u :=
      humax (hmem_pm (-1) (by norm_num))
    have hpar : φ (u + ((1 : ℝ) * t) • w) + φ (u + ((-1 : ℝ) * t) • w) =
        2 * φ u + 2 * t ^ 2 * ∑ j : Fin N, (w.1 j) ^ 2 := by
      simp only [φ, one_mul, neg_one_mul]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin N,
          (u.1 j + t * w.1 j) ^ 2 + (u.1 j + -t * w.1 j) ^ 2 =
            2 * (u.1 j) ^ 2 + 2 * t ^ 2 * (w.1 j) ^ 2 := fun _ ↦ by ring
      calc ∑ x : Fin N, (((u + t • w).1 x) ^ 2 + ((u + (-t) • w).1 x) ^ 2)
          = ∑ x : Fin N, (2 * (u.1 x) ^ 2 + 2 * t ^ 2 * (w.1 x) ^ 2) :=
            Finset.sum_congr rfl fun x _ ↦ hterm x
        _ = 2 * ∑ x : Fin N, (u.1 x) ^ 2 + 2 * t ^ 2 * ∑ x : Fin N, (w.1 x) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpos_term : 0 < 2 * t ^ 2 * ∑ j : Fin N, (w.1 j) ^ 2 :=
      mul_pos (mul_pos zero_lt_two (sq_pos_of_pos ht_pos)) hw_sq_pos
    linarith
  refine ⟨u.1, u.2, hu_le, ?_⟩
  calc (k : ℝ) ≤ (active.card : ℝ) := Nat.cast_le.mpr hcard
    _ = ∑ _j ∈ active, (1 : ℝ) := by simp
    _ = ∑ j ∈ active, (u.1 j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h1 : |u.1 j| = 1 := (Finset.mem_filter.mp hj).2
        rw [← sq_abs, h1, one_pow]
    _ ≤ ∑ j : Fin N, (u.1 j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Criterion for finite linear combinations of coordinate projections to belong to `InHoloClass b`:
whenever `b ≥ 0` and `(∑ j ∈ s, |c j|) + M ≤ 1` with `|c j| ≤ M * b j` for all `j ∈ s`, the linear
combination `∑ j ∈ s, c j • coordContMap j` belongs to `InHoloClass b`. -/
private lemma inHoloClass_linearComb_coordContMap {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (s : Finset ℕ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hcb : ∀ j ∈ s, |c j| ≤ M * b j) (hsum_le : (∑ j ∈ s, |c j|) + M ≤ 1) :
    InHoloClass b ((∑ j ∈ s, c j • coordContMap j : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) := by
  rw [inHoloClass_real_iff]
  let F : (ℕ → ℂ) → ℂ := fun z ↦ ∑ j ∈ s, (c j : ℂ) * z j
  have hF_cont : Continuous F :=
    continuous_finsetSum s fun j _ ↦ continuous_const.mul (continuous_apply j)
  refine ⟨Set.univ, F, isLInfOpen_univ, Set.subset_univ _, fun z _ k ↦ ?_,
    fun _ _ _ ↦ hF_cont.continuousOn, fun y ↦ ?_, fun z hz ↦ ?_⟩
  · refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      have heq : (fun w : ℂ ↦ (c j : ℂ) * Function.update z j w j) = fun w : ℂ ↦ (c j : ℂ) * w :=
        funext fun w ↦ by simp
      rw [heq]
      exact differentiableAt_id.const_mul (c j : ℂ)
    · have heq : (fun w : ℂ ↦ (c j : ℂ) * Function.update z k w j) = fun _ ↦ (c j : ℂ) * z j :=
        funext fun w ↦ by rw [Function.update_of_ne hjk]
      rw [heq]
      exact differentiableAt_const _
  · simp [F, ContinuousMap.coe_sum, Finset.sum_apply]
  · rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
    have hz_bound : ∀ j ∈ s, ‖z j‖ ≤ 1 + bernsteinExcess (ρ j) := fun j _ ↦ by
      have h1 := norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse (hρ j)
        (mem_closedBernsteinPolyellipse_iff.mp hzρ j)
      rw [bernsteinExcess_def]
      linarith
    have hsum_s : ∑ j ∈ s, bernsteinExcess (ρ j) * b j ≤ 1 :=
      (hsum.sum_le_tsum s fun j _ ↦ mul_nonneg (bernsteinExcess_nonneg (hρ j)) (hb j)).trans hle
    calc ‖F z‖ = ‖∑ j ∈ s, (c j : ℂ) * z j‖ := rfl
      _ ≤ ∑ j ∈ s, ‖(c j : ℂ) * z j‖ := norm_sum_le s _
      _ = ∑ j ∈ s, |c j| * ‖z j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ s, |c j| * (1 + bernsteinExcess (ρ j)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hz_bound j hj) (abs_nonneg _)
      _ = (∑ j ∈ s, |c j|) + ∑ j ∈ s, |c j| * bernsteinExcess (ρ j) := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ s, |c j|) + ∑ j ∈ s, (M * b j) * bernsteinExcess (ρ j) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hcb j hj) (bernsteinExcess_nonneg (hρ j))
      _ = (∑ j ∈ s, |c j|) + M * ∑ j ∈ s, bernsteinExcess (ρ j) * b j := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (∑ j ∈ s, |c j|) + M * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_s hM)
      _ ≤ 1 := by linarith

/-! ### 5. Limits of Learnability (Theorem `t:lower-bounds`) -/

/-- Known-anisotropy lower bound: for `m ≥ 1` and `0 < p < 1`, the uniformly weighted prefix
`b_j = (2m)^{-1/p}` (`j < 2m`) lies in `ℓ^p_M(ℕ)` with norm `1` and has adaptive `m`-width at
least `(1 / (4 * √3)) * 2^{-1/p} * m^{1/2 - 1/p}`. -/
private lemma known_monotone_width_lower_bound {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (4 * Real.sqrt 3)) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤
      thetaKnownMonotoneWidth m p := by
  let N : ℕ := 2 * m
  have hN_pos : 0 < N := by omega
  have h2m_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  let w0 : ℝ := (N : ℝ) ^ (-(1 / p))
  have hw0_pos : 0 < w0 := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN_pos) _
  let b : ℕ → ℝ := fun j ↦ if j < N then w0 else 0
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by
    dsimp [b]; split_ifs <;> [exact hw0_pos.le; exact le_rfl]
  have hb_anti : Antitone b := fun i j hij ↦ by
    dsimp [b]
    by_cases hj : j < N
    · have hi : i < N := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · by_cases hi : i < N
      · simp [hi, hj, hw0_pos.le]
      · simp [hi, hj]
  have htsum_b : ∑' j : ℕ, ‖b j‖ ^ p = 1 := by
    have hpow : ∀ j : ℕ, ‖b j‖ ^ p = if j < N then (N : ℝ)⁻¹ else 0 := fun j ↦ by
      rw [Real.norm_eq_abs]
      dsimp [b]
      split_ifs with hj
      · rw [abs_of_nonneg hw0_pos.le]
        dsimp [w0]
        rw [← Real.rpow_mul (Nat.cast_nonneg N), neg_mul, one_div_mul_cancel hp0.ne',
          Real.rpow_neg_one]
      · rw [abs_zero, Real.zero_rpow hp0.ne']
    simp_rw [hpow]
    have hfin : ∑' j : ℕ, (if j < N then (N : ℝ)⁻¹ else 0) =
        ∑ j ∈ Finset.range N, (if j < N then (N : ℝ)⁻¹ else 0) :=
      tsum_eq_sum fun j hj ↦ by
        have hnot : ¬ j < N := fun hlt ↦ hj (Finset.mem_range.mpr hlt)
        simp [hnot]
    rw [hfin]
    have hcongr : ∑ j ∈ Finset.range N, (if j < N then (N : ℝ)⁻¹ else 0) =
        ∑ _j ∈ Finset.range N, (N : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne')]
  have hb_lp : InLpSeq p b := by
    rw [inLpSeq_def]
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    have hnot : ¬ j < N := fun hlt ↦ hj (Finset.mem_range.mpr hlt)
    simp [b, hnot, Real.zero_rpow hp0.ne']
  have hb_mon : InMonotoneLp p b := inMonotoneLp_of_antitone hb_nn hb_anti hb_lp
  have hb_norm : monotoneLpNorm p b ≤ 1 := by
    rw [monotoneLpNorm_eq_lpNorm_of_antitone hb_nn hb_anti, lpNorm_def, htsum_b, Real.one_rpow]
  have htarget_le_b :
      (1 / (4 * Real.sqrt 3)) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤
        adaptiveWidth m {f | InHoloClass b f} := by
    refine le_adaptiveWidth_of_forall_zero_traj (fun _ hf ↦ norm_le_one_of_inHoloClass hf)
      fun S ↦ ?_
    let T : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun α i ↦
          S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩)
            (∑ k : Fin N, α k • coordContMap k.1)
        map_add' := fun α β ↦ by
          ext i; simp [add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun r α ↦ by
          ext i; simp [mul_smul, ← Finset.smul_sum, map_smul] }
    have hker_dim : m ≤ Module.finrank ℝ (LinearMap.ker T) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker T
      have h2 : Module.finrank ℝ (LinearMap.range T) ≤ m :=
        (Submodule.finrank_le _).trans (by simp)
      have h3 : Module.finrank ℝ (Fin N → ℝ) = 2 * m := by simp [N]
      omega
    obtain ⟨α, hα_ker, hα_le, hα_sq⟩ :=
      exists_subspace_cube_norm_ge_sqrt_dim (LinearMap.ker T) hker_dim
    let D : ℝ := 4 * (N : ℝ) ^ (1 / p)
    have hD_pos : 0 < D := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hN_le_pow : (N : ℝ) ≤ (N : ℝ) ^ (1 / p) := by
      have hexp : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).mpr hp1.le
      simpa using Real.rpow_le_rpow_of_exponent_le h2m_ge_one hexp
    let c : ℕ → ℝ := fun j ↦ if hj : j < N then α ⟨j, hj⟩ / D else 0
    let g : C(UnitCubeInf, ℝ) := ∑ j ∈ Finset.range N, c j • coordContMap j
    have hg_eq_fin : g = ∑ k : Fin N, (α k / D) • coordContMap k.1 := by
      dsimp only [g]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c j • coordContMap j) N]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c, k.2]
    have hg_hol : ∀ sgn : ℝ, |sgn| = 1 →
        InHoloClass b (((sgn • g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ)) := by
      intro sgn hsgn
      have hrew : (sgn • g : C(UnitCubeInf, ℝ)) =
          ∑ j ∈ Finset.range N, (sgn * c j) • coordContMap j := by
        simp [g, Finset.smul_sum, smul_smul]
      rw [hrew]
      refine inHoloClass_linearComb_coordContMap hb_nn (Finset.range N) (fun j ↦ sgn * c j)
        (M := (N : ℝ) ^ (1 / p) / D) (by positivity) (fun j hj ↦ ?_) ?_
      · have hjN : j < N := Finset.mem_range.mp hj
        have hcj : |sgn * c j| ≤ 1 / D := by
          rw [abs_mul, hsgn, one_mul]
          dsimp [c]; rw [dite_eq_left hjN, abs_div, abs_of_pos hD_pos]
          exact div_le_div_of_nonneg_right (hα_le ⟨j, hjN⟩) hD_pos.le
        have hprod : ((N : ℝ) ^ (1 / p) / D) * b j = 1 / D := by
          dsimp [b]; rw [ite_eq_left hjN]; dsimp [w0]
          rw [div_mul_eq_mul_div, ← Real.rpow_add (Nat.cast_pos.mpr hN_pos), add_neg_cancel,
            Real.rpow_zero]
        rwa [hprod]
      · have hsum_c : ∑ j ∈ Finset.range N, |sgn * c j| ≤ (N : ℝ) / D := by
          calc ∑ j ∈ Finset.range N, |sgn * c j|
              ≤ ∑ _j ∈ Finset.range N, (1 / D) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjN : j < N := Finset.mem_range.mp hj
                rw [abs_mul, hsgn, one_mul]
                dsimp [c]; rw [dite_eq_left hjN, abs_div, abs_of_pos hD_pos]
                exact div_le_div_of_nonneg_right (hα_le ⟨j, hjN⟩) hD_pos.le
            _ = (N : ℝ) / D := by simp [div_eq_mul_inv]
        calc (∑ j ∈ Finset.range N, |sgn * c j|) + (N : ℝ) ^ (1 / p) / D
            ≤ (N : ℝ) / D + (N : ℝ) ^ (1 / p) / D :=
              add_le_add hsum_c le_rfl
          _ ≤ (N : ℝ) ^ (1 / p) / D + (N : ℝ) ^ (1 / p) / D :=
              add_le_add (div_le_div_of_nonneg_right hN_le_pow hD_pos.le) le_rfl
          _ = (2 * (N : ℝ) ^ (1 / p)) / (4 * (N : ℝ) ^ (1 / p)) := by dsimp [D]; ring
          _ ≤ 1 := by
              rw [div_le_one hD_pos]
              linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN_pos) (1 / p)]
    have hgK : (g : UnitCubeInf → ℝ) ∈ {f | InHoloClass b f} := by
      simpa using hg_hol 1 (by norm_num)
    have hngK : ((-g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) ∈ {f | InHoloClass b f} := by
      simpa using hg_hol (-1) (by norm_num)
    have hker_g : ∀ i : Fin m,
        S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩) g = 0 := fun i ↦ by
      have hscale : g = D⁻¹ • ∑ k : Fin N, α k • coordContMap k.1 := by
        rw [hg_eq_fin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]
      rw [hscale, map_smul]
      have hTi : T α i = 0 := congrFun hα_ker i
      simpa [T] using mul_eq_zero_of_right D⁻¹ hTi
    have hnorm_sq : (l2CubeNorm g) ^ 2 ≥ (m : ℝ) / (3 * D ^ 2) := by
      rw [l2CubeNorm_sq_linearComb_coordContMap (Finset.range N) c]
      have hsum_eq : ∑ j ∈ Finset.range N, (c j) ^ 2 = (∑ k : Fin N, (α k) ^ 2) / D ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (c j) ^ 2) N, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hck : c k.1 = α k / D := by simp [c, k.2]
        rw [hck, div_pow]
      rw [hsum_eq]
      calc (1 / 3 : ℝ) * ((∑ k : Fin N, (α k) ^ 2) / D ^ 2)
          ≥ (1 / 3 : ℝ) * ((m : ℝ) / D ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα_sq (sq_nonneg D))
              (by positivity)
        _ = (m : ℝ) / (3 * D ^ 2) := by ring
    have hnorm_ge :
        (1 / (4 * Real.sqrt 3)) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤
          l2CubeNorm g := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hsqrt_le := Real.sqrt_le_sqrt hnorm_sq
      rw [Real.sqrt_sq (l2CubeNorm_nonneg g), Real.sqrt_div (Nat.cast_nonneg m),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hD_pos.le] at hsqrt_le
      have halg : Real.sqrt (m : ℝ) / (Real.sqrt 3 * D) =
          (1 / (4 * Real.sqrt 3)) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) := by
        dsimp [D, N]
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two hm_pos.le,
          Real.sqrt_eq_rpow, Real.rpow_sub hm_pos, Real.rpow_neg zero_le_two]
        field_simp
      linarith
    exact ⟨g, hgK, hngK, hker_g, hnorm_ge⟩
  refine htarget_le_b.trans ?_
  exact le_csSup (bddAbove_thetaKnownMonotoneWidth_set m p) ⟨b, hb_nn, hb_mon, hb_norm, rfl⟩

/-- Compactness + finite-dimensional span lemma in `ℝ^m`: for any bounded sequence
`v : ℕ → (Fin m → ℝ)` and any `ε > 0`, there exist a finite basis index set `J₀ : Finset ℕ` of
cardinality `J₀.card ≤ m`, two distinct indices `j₁ ≠ j₂` outside `J₀`, and coefficients
`α : ℕ → ℝ` such that `v j₁ - v j₂ = ∑ j ∈ J₀, α j • v j` and `∑ j ∈ J₀, |α j| ≤ ε`. -/
private lemma exists_pair_diff_in_span_with_small_l1 {m : ℕ} (v : ℕ → (Fin m → ℝ))
    {R : ℝ} (hv : ∀ j : ℕ, ‖v j‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J₀ : Finset ℕ) (j₁ j₂ : ℕ) (α : ℕ → ℝ),
      J₀.card ≤ m ∧ j₁ ≠ j₂ ∧ j₁ ∉ J₀ ∧ j₂ ∉ J₀ ∧
      v j₁ - v j₂ = ∑ j ∈ J₀, α j • v j ∧
      ∑ j ∈ J₀, |α j| ≤ ε := by
  classical
  let W : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range v)
  obtain ⟨κ, idx, hidx_inj, hspan_eq, hli⟩ := exists_linearIndependent' ℝ v
  have hκ_fin : Finite κ := hli.finite_of_isNoetherian
  let _ : Fintype κ := Fintype.ofFinite κ
  let J₀ : Finset ℕ := Finset.univ.image idx
  have hJ₀_card : J₀.card ≤ m := by
    calc J₀.card = Fintype.card κ := Finset.card_image_of_injective _ hidx_inj
      _ ≤ Module.finrank ℝ (Fin m → ℝ) := hli.fintype_card_le_finrank
      _ = m := by simp
  let T : (κ → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c ↦ ⟨∑ t : κ, c t • v (idx t),
        Submodule.sum_mem W fun t _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨idx t, rfl⟩)⟩
      map_add' := fun c₁ c₂ ↦ by ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ mul_assoc r (c t) (v (idx t) i) }
  have hT_surj : Function.Surjective T := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ Submodule.span ℝ (Set.range (v ∘ idx)) := by rwa [hspan_eq]
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hw'
    rcases hw' with ⟨c, rfl⟩
    exact ⟨c, Subtype.ext rfl⟩
  obtain ⟨invT, hinvT⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT_surj)
  let A : W →L[ℝ] (κ → ℝ) := invT.toContinuousLinearMap
  have hA_spec : ∀ w : W, ∑ t : κ, A w t • v (idx t) = w.1 := fun w ↦
    congrArg Subtype.val (LinearMap.congr_fun hinvT w)
  let shift : ℕ := J₀.sup id + 1
  have hshift_notMem : ∀ n : ℕ, n + shift ∉ J₀ := fun n hn ↦ by
    have hle : n + shift ≤ J₀.sup id := Finset.le_sup (f := id) hn
    omega
  let u : ℕ → (Fin m → ℝ) := fun n ↦ v (n + shift)
  have hu_mem : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : Fin m → ℝ) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv (n + shift)
  obtain ⟨xLim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) R).tendsto_subseq hu_mem
  let C_norm : ℝ := (Fintype.card κ : ℝ) * ‖A‖ + 1
  have hC_pos : 0 < C_norm := by
    have : 0 ≤ (Fintype.card κ : ℝ) * ‖A‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg A)
    linarith
  let δ : ℝ := ε / C_norm
  have hδ_pos : 0 < δ := div_pos hε hC_pos
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hφ_lim (δ / 2) (half_pos hδ_pos)
  let j₁ : ℕ := φ k₀ + shift
  let j₂ : ℕ := φ (k₀ + 1) + shift
  have hj_ne : j₁ ≠ j₂ := by
    have hlt : φ k₀ < φ (k₀ + 1) := hφ_mono (Nat.lt_succ_self k₀)
    omega
  have hdist : ‖v j₁ - v j₂‖ < δ := by
    rw [← dist_eq_norm]
    calc dist (u (φ k₀)) (u (φ (k₀ + 1)))
        ≤ dist (u (φ k₀)) xLim + dist (u (φ (k₀ + 1))) xLim := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hk₀ k₀ le_rfl) (hk₀ (k₀ + 1) (Nat.le_succ k₀))
      _ = δ := add_halves δ
  let wDiff : W := ⟨v j₁ - v j₂,
    Submodule.sub_mem W (Submodule.subset_span ⟨j₁, rfl⟩) (Submodule.subset_span ⟨j₂, rfl⟩)⟩
  let cVec : κ → ℝ := A wDiff
  let α : ℕ → ℝ := fun j ↦ ∑ t ∈ Finset.univ.filter (fun t : κ ↦ idx t = j), cVec t
  have hinj_on : Set.InjOn idx (↑(Finset.univ : Finset κ) : Set κ) := fun _ _ _ _ h ↦ hidx_inj h
  have hsum_eq : ∑ j ∈ J₀, α j • v j = v j₁ - v j₂ := by
    calc ∑ j ∈ J₀, α j • v j
        = ∑ t : κ, α (idx t) • v (idx t) := by
          dsimp [J₀]; rw [Finset.sum_image hinj_on]
      _ = ∑ t : κ, cVec t • v (idx t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hfilt : Finset.univ.filter (fun s : κ ↦ idx s = idx t) = {t} := by
            ext s; simp [hidx_inj.eq_iff]
          simp [α, hfilt]
      _ = v j₁ - v j₂ := hA_spec wDiff
  have hsum_l1 : ∑ j ∈ J₀, |α j| ≤ ε := by
    have hsum_abs : ∑ j ∈ J₀, |α j| = ∑ t : κ, |cVec t| := by
      dsimp [J₀]; rw [Finset.sum_image hinj_on]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hfilt : Finset.univ.filter (fun s : κ ↦ idx s = idx t) = {t} := by
        ext s; simp [hidx_inj.eq_iff]
      simp [α, hfilt]
    rw [hsum_abs]
    have hnorm_c : ∀ t : κ, |cVec t| ≤ ‖A‖ * ‖wDiff‖ := fun t ↦ by
      calc |cVec t| = ‖cVec t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖cVec‖ := norm_le_pi_norm cVec t
        _ = ‖A wDiff‖ := rfl
        _ ≤ ‖A‖ * ‖wDiff‖ := A.le_opNorm wDiff
    have hw_le : ‖wDiff‖ ≤ δ := hdist.le
    calc ∑ t : κ, |cVec t|
        ≤ ∑ _t : κ, ‖A‖ * ‖wDiff‖ := Finset.sum_le_sum fun t _ ↦ hnorm_c t
      _ = ((Fintype.card κ : ℝ) * ‖A‖) * ‖wDiff‖ := by simp [mul_assoc]
      _ ≤ ((Fintype.card κ : ℝ) * ‖A‖) * δ :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg A))
      _ ≤ C_norm * δ := mul_le_mul_of_nonneg_right (by dsimp [C_norm]; linarith) hδ_pos.le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact ⟨J₀, j₁, j₂, α, hJ₀_card, hj_ne, hshift_notMem (φ k₀), hshift_notMem (φ (k₀ + 1)),
    hsum_eq.symm, hsum_l1⟩

/-- Unknown-anisotropy `ℓ^p` impossibility lower bound: for every `m : ℕ` and `0 < p < 1`,
`thetaWidth m p ≥ (1 / (5 * √3)) * 2^{1/2 - 2/p}`. -/
private lemma unknown_lp_width_lower_bound (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (5 * Real.sqrt 3)) * (2 : ℝ) ^ (1 / 2 - 2 / p) ≤ thetaWidth m p := by
  classical
  refine le_adaptiveWidth_of_forall_zero_traj (fun _ hf ↦ norm_le_one_of_inHoloClassLp hf)
    fun S ↦ ?_
  let L : C(UnitCubeInf, ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩)
  let v : ℕ → (Fin m → ℝ) := fun j ↦ L (coordContMap j)
  have hv_bound : ∀ j : ℕ, ‖v j‖ ≤ ‖L‖ := fun j ↦ by
    simpa [v, norm_coordContMap] using L.le_opNorm (coordContMap j)
  let K_den : ℝ := 2 * ((m : ℝ) + 1)
  have hK_ge_two : (2 : ℝ) ≤ K_den := by dsimp [K_den]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hK_pos : 0 < K_den := by linarith
  let ε : ℝ := K_den ^ (-(1 / p))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hK_pos _
  have hε_le_half : ε ≤ 1 / 2 := by
    have hexp : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).mpr hp1.le
    calc ε = K_den ^ (-(1 / p)) := rfl
      _ ≤ (2 : ℝ) ^ (-(1 / p)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_two hK_ge_two
            (neg_nonpos.mpr (by positivity))
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hexp)
      _ = 1 / 2 := by norm_num
  obtain ⟨J₀, j₁, j₂, α, hJ₀_card, hj_ne, hj₁_not, hj₂_not, hv_eq, hα_l1⟩ :=
    exists_pair_diff_in_span_with_small_l1 v hv_bound hε_pos
  let w_main : ℝ := (4 : ℝ) ^ (-(1 / p))
  have hw_main_pos : 0 < w_main := Real.rpow_pos_of_pos (by norm_num) _
  let b : ℕ → ℝ := fun j ↦
    if j = j₁ ∨ j = j₂ then w_main else if j ∈ J₀ then ε else 0
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by
    dsimp [b]
    split_ifs <;> [exact hw_main_pos.le; exact hε_pos.le; exact le_rfl]
  let supp : Finset ℕ := insert j₁ (insert j₂ J₀)
  have hb_lp : InLpSeq p b := by
    refine inLpSeq_of_finset_support hp0 supp fun j hj ↦ ?_
    have hj1 : j ≠ j₁ := fun h ↦ hj (by simp [supp, h])
    have hj2 : j ≠ j₂ := fun h ↦ hj (by simp [supp, h])
    have hj0 : j ∉ J₀ := fun h ↦ hj (by simp [supp, h])
    simp [b, hj1, hj2, hj0]
  have hj₂_not_ins : j₂ ∉ J₀ := hj₂_not
  have hj₁_not_ins : j₁ ∉ insert j₂ J₀ := by
    rw [Finset.mem_insert]; push Not; exact ⟨hj_ne, hj₁_not⟩
  have hb_norm : lpNorm p b ≤ 1 := by
    rw [lpNorm_def]
    refine Real.rpow_le_one (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_
      (one_div_nonneg.mpr hp0.le)
    have hfin : ∑' j : ℕ, ‖b j‖ ^ p = ∑ j ∈ supp, ‖b j‖ ^ p :=
      tsum_eq_sum fun j hj ↦ by
        have hj1 : j ≠ j₁ := fun h ↦ hj (by simp [supp, h])
        have hj2 : j ≠ j₂ := fun h ↦ hj (by simp [supp, h])
        have hj0 : j ∉ J₀ := fun h ↦ hj (by simp [supp, h])
        simp [b, hj1, hj2, hj0, Real.zero_rpow hp0.ne']
    rw [hfin]
    dsimp [supp]
    rw [Finset.sum_insert hj₁_not_ins, Finset.sum_insert hj₂_not_ins]
    have hbj1 : ‖b j₁‖ ^ p = 1 / 4 := by
      have : b j₁ = w_main := by simp [b]
      rw [this, Real.norm_of_nonneg hw_main_pos.le]
      dsimp [w_main]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), neg_mul, one_div_mul_cancel hp0.ne',
        Real.rpow_neg_one]; norm_num
    have hbj2 : ‖b j₂‖ ^ p = 1 / 4 := by
      have : b j₂ = w_main := by simp [b]
      rw [this, Real.norm_of_nonneg hw_main_pos.le]
      dsimp [w_main]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), neg_mul, one_div_mul_cancel hp0.ne',
        Real.rpow_neg_one]; norm_num
    have hsum_J₀ : ∑ j ∈ J₀, ‖b j‖ ^ p = (J₀.card : ℝ) / K_den := by
      have hcongr : ∑ j ∈ J₀, ‖b j‖ ^ p = ∑ _j ∈ J₀, K_den⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne1 : j ≠ j₁ := fun h ↦ hj₁_not (h ▸ hj)
        have hne2 : j ≠ j₂ := fun h ↦ hj₂_not (h ▸ hj)
        have hbj : b j = ε := by simp [b, hne1, hne2, hj]
        rw [hbj, Real.norm_of_nonneg hε_pos.le]
        dsimp [ε]
        rw [← Real.rpow_mul hK_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hJ₀_le_half : (J₀.card : ℝ) / K_den ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK_pos zero_lt_two]
      have hcm : (J₀.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hJ₀_card
      dsimp [K_den]; linarith
    simp_rw [Real.norm_eq_abs] at hbj1 hbj2 hsum_J₀
    rw [hbj1, hbj2, hsum_J₀]
    linarith
  let D : ℝ := 5 * (4 : ℝ) ^ (1 / p)
  have h4_ge_4 : (4 : ℝ) ≤ (4 : ℝ) ^ (1 / p) := by
    have hexp : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).mpr hp1.le
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (1 / p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let c : ℕ → ℝ := fun j ↦
    if j = j₁ then 1 / D else if j = j₂ then -(1 / D) else if j ∈ J₀ then -(α j / D) else 0
  let g : C(UnitCubeInf, ℝ) := ∑ j ∈ supp, c j • coordContMap j
  have hg_hol : ∀ sgn : ℝ, |sgn| = 1 →
      InHoloClass b (((sgn • g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ)) := by
    intro sgn hsgn
    have hrew : (sgn • g : C(UnitCubeInf, ℝ)) =
        ∑ j ∈ supp, (sgn * c j) • coordContMap j := by
      simp [g, Finset.smul_sum, smul_smul]
    rw [hrew]
    refine inHoloClass_linearComb_coordContMap hb_nn supp (fun j ↦ sgn * c j)
      (M := (4 : ℝ) ^ (1 / p) / D) (by positivity) (fun j hj ↦ ?_) ?_
    · rw [abs_mul, hsgn, one_mul]
      by_cases h1 : j = j₁
      · subst h1
        have hcj : |c j| = 1 / D := by simp [c, abs_of_pos hD_pos]
        have hbj : b j = w_main := by simp [b]
        rw [hcj, hbj]; dsimp [w_main]
        rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
          Real.rpow_zero]
      · by_cases h2 : j = j₂
        · subst h2
          have hcj : |c j| = 1 / D := by simp [c, h1, abs_of_pos hD_pos]
          have hbj : b j = w_main := by simp [b]
          rw [hcj, hbj]; dsimp [w_main]
          rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
            Real.rpow_zero]
        · have hjJ : j ∈ J₀ := by
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact False.elim (h1 rfl)
            · rcases Finset.mem_insert.mp hj' with rfl | hj''
              · exact False.elim (h2 rfl)
              · exact hj''
          have hcj : |c j| = |α j| / D := by simp [c, h1, h2, hjJ, abs_div, abs_of_pos hD_pos]
          have hbj : b j = ε := by simp [b, h1, h2, hjJ]
          have hαj_le : |α j| ≤ ε :=
            (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hjJ).trans hα_l1
          have h1_le_4 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / p) := by linarith
          rw [hcj, hbj]
          calc |α j| / D ≤ (1 * ε) / D := by
                rw [one_mul]; exact div_le_div_of_nonneg_right hαj_le hD_pos.le
            _ ≤ ((4 : ℝ) ^ (1 / p) * ε) / D :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1_le_4 hε_pos.le) hD_pos.le
            _ = ((4 : ℝ) ^ (1 / p) / D) * ε := by ring
    · have hsum_supp : ∑ j ∈ supp, |sgn * c j| =
          1 / D + 1 / D + (∑ j ∈ J₀, |α j|) / D := by
        have hcongr : ∑ j ∈ supp, |sgn * c j| = ∑ j ∈ supp, |c j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, hsgn, one_mul]
        rw [hcongr]
        dsimp [supp]
        rw [Finset.sum_insert hj₁_not_ins, Finset.sum_insert hj₂_not_ins]
        have hc1 : |c j₁| = 1 / D := by simp [c, abs_of_pos hD_pos]
        have hc2 : |c j₂| = 1 / D := by simp [c, hj_ne.symm, abs_of_pos hD_pos]
        have hcJ : ∑ j ∈ J₀, |c j| = (∑ j ∈ J₀, |α j|) / D := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne1 : j ≠ j₁ := fun h ↦ hj₁_not (h ▸ hj)
          have hne2 : j ≠ j₂ := fun h ↦ hj₂_not (h ▸ hj)
          simp [c, hne1, hne2, hj, abs_div, abs_of_pos hD_pos]
        rw [hc1, hc2, hcJ, add_assoc]
      rw [hsum_supp]
      have hα_half : (∑ j ∈ J₀, |α j|) / D ≤ (1 / 2 : ℝ) / D :=
        div_le_div_of_nonneg_right (hα_l1.trans hε_le_half) hD_pos.le
      calc 1 / D + 1 / D + (∑ j ∈ J₀, |α j|) / D + (4 : ℝ) ^ (1 / p) / D
          ≤ 1 / D + 1 / D + (1 / 2 : ℝ) / D + (4 : ℝ) ^ (1 / p) / D := by linarith
        _ = (5 / 2 + (4 : ℝ) ^ (1 / p)) / D := by ring
        _ ≤ 1 := by
            rw [div_le_one hD_pos]
            dsimp [D]; linarith
  have hgLp : (g : UnitCubeInf → ℝ) ∈ {f | InHoloClassLp p f} :=
    ⟨b, hb_nn, hb_lp, hb_norm, by simpa using hg_hol 1 (by norm_num)⟩
  have hngLp : ((-g : C(UnitCubeInf, ℝ)) : UnitCubeInf → ℝ) ∈ {f | InHoloClassLp p f} :=
    ⟨b, hb_nn, hb_lp, hb_norm, by simpa using hg_hol (-1) (by norm_num)⟩
  have hg_decomp : g = D⁻¹ • (coordContMap j₁ - coordContMap j₂ -
      ∑ j ∈ J₀, α j • coordContMap j) := by
    dsimp [g, supp]
    rw [Finset.sum_insert hj₁_not_ins, Finset.sum_insert hj₂_not_ins]
    have hc1 : c j₁ = D⁻¹ := by simp [c, one_div]
    have hc2 : c j₂ = -D⁻¹ := by simp [c, hj_ne.symm, one_div]
    have hcJ : ∑ j ∈ J₀, c j • coordContMap j =
        -(D⁻¹ • ∑ j ∈ J₀, α j • coordContMap j) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne1 : j ≠ j₁ := fun h ↦ hj₁_not (h ▸ hj)
      have hne2 : j ≠ j₂ := fun h ↦ hj₂_not (h ▸ hj)
      simp [c, hne1, hne2, hj, div_eq_inv_mul, smul_smul, neg_smul]
    rw [hc1, hc2, hcJ]
    ext y; simp; ring
  have hL_g : L g = 0 := by
    rw [hg_decomp, map_smul, map_sub, map_sub, map_sum]
    have hsum_v : ∑ j ∈ J₀, L (α j • coordContMap j) = ∑ j ∈ J₀, α j • v j :=
      Finset.sum_congr rfl fun j _ ↦ L.map_smul (α j) (coordContMap j)
    change D⁻¹ • (v j₁ - v j₂ - ∑ j ∈ J₀, L (α j • coordContMap j)) = 0
    rw [hsum_v, ← hv_eq, sub_self, smul_zero]
  have hker_g : ∀ i : Fin m,
      S.step i (fun j : Fin i.1 ↦ S.apply 0 ⟨j.1, j.2.trans i.2⟩) g = 0 := fun i ↦ by
    simpa [L] using congrFun hL_g i
  have hnorm_sq : (l2CubeNorm g) ^ 2 ≥ 2 / (3 * D ^ 2) := by
    rw [l2CubeNorm_sq_linearComb_coordContMap supp c]
    dsimp [supp]
    rw [Finset.sum_insert hj₁_not_ins, Finset.sum_insert hj₂_not_ins]
    have hc1 : (c j₁) ^ 2 = 1 / D ^ 2 := by simp [c]
    have hc2 : (c j₂) ^ 2 = 1 / D ^ 2 := by simp [c, hj_ne.symm]
    have hcJ_nn : 0 ≤ ∑ j ∈ J₀, (c j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hc1, hc2]
    calc (1 / 3 : ℝ) * (1 / D ^ 2 + (1 / D ^ 2 + ∑ j ∈ J₀, (c j) ^ 2))
        ≥ (1 / 3 : ℝ) * (1 / D ^ 2 + (1 / D ^ 2 + 0)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl hcJ_nn)) (by positivity)
      _ = 2 / (3 * D ^ 2) := by ring
  have hnorm_ge : (1 / (5 * Real.sqrt 3)) * (2 : ℝ) ^ (1 / 2 - 2 / p) ≤ l2CubeNorm g := by
    have hsqrt_le := Real.sqrt_le_sqrt hnorm_sq
    rw [Real.sqrt_sq (l2CubeNorm_nonneg g), Real.sqrt_div zero_le_two,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hD_pos.le] at hsqrt_le
    have halg : Real.sqrt 2 / (Real.sqrt 3 * D) =
        (1 / (5 * Real.sqrt 3)) * (2 : ℝ) ^ (1 / 2 - 2 / p) := by
      dsimp [D]
      have h4_eq : (4 : ℝ) ^ (1 / p) = (2 : ℝ) ^ (2 / p) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two, mul_one_div]
      rw [h4_eq, Real.sqrt_eq_rpow, Real.rpow_sub zero_lt_two]
      field_simp
    linarith
  exact ⟨g, hgLp, hngLp, hker_g, hnorm_ge⟩

/-- Limits of learnability for `(b, ε)`-holomorphic classes: there exists an explicit universal
constant `c > 0` (`c = 1 / 20` suffices) such that for all `m ≥ 1` and `0 < p < 1`:
1. `\overline{θ_m}(p) ≥ \overline{θ_m}(p, M) ≥ c * 2^{-1/p} * m^{1/2 - 1/p}`,
2. `θ_m(p) ≥ c * 2^{1/2 - 2/p}`, and
3. `θ_m(p, M) ≥ \overline{θ_m}(p, M) ≥ c * 2^{-1/p} * m^{1/2 - 1/p}`. -/
theorem lower_bounds_adaptive_width :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℝ), 0 < p → p < 1 →
      (c * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤ thetaKnownMonotoneWidth m p ∧
       thetaKnownMonotoneWidth m p ≤ thetaKnownWidth m p) ∧
      c * (2 : ℝ) ^ (1 / 2 - 2 / p) ≤ thetaWidth m p ∧
      (c * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤ thetaKnownMonotoneWidth m p ∧
       thetaKnownMonotoneWidth m p ≤ thetaMonotoneWidth m p) := by
  refine ⟨1 / 20, by norm_num, fun m hm p hp0 hp1 ↦ ?_⟩
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  have hc1 : (1 / 20 : ℝ) ≤ 1 / (4 * Real.sqrt 3) := by
    have hpos : 0 < 4 * Real.sqrt 3 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hc2 : (1 / 20 : ℝ) ≤ 1 / (5 * Real.sqrt 3) := by
    have hpos : 0 < 5 * Real.sqrt 3 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hpow_known_nn : 0 ≤ (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hpow_unk_nn : 0 ≤ (2 : ℝ) ^ (1 / 2 - 2 / p) := Real.rpow_nonneg zero_le_two _
  have hknown : (1 / 20 : ℝ) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) ≤
      thetaKnownMonotoneWidth m p := by
    calc (1 / 20 : ℝ) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p)
        = (1 / 20 : ℝ) * ((2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p)) := by ring
      _ ≤ (1 / (4 * Real.sqrt 3)) * ((2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p)) :=
          mul_le_mul_of_nonneg_right hc1 hpow_known_nn
      _ = (1 / (4 * Real.sqrt 3)) * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) := by ring
      _ ≤ thetaKnownMonotoneWidth m p := known_monotone_width_lower_bound hm hp0 hp1
  have hunk : (1 / 20 : ℝ) * (2 : ℝ) ^ (1 / 2 - 2 / p) ≤ thetaWidth m p := by
    calc (1 / 20 : ℝ) * (2 : ℝ) ^ (1 / 2 - 2 / p)
        ≤ (1 / (5 * Real.sqrt 3)) * (2 : ℝ) ^ (1 / 2 - 2 / p) :=
          mul_le_mul_of_nonneg_right hc2 hpow_unk_nn
      _ ≤ thetaWidth m p := unknown_lp_width_lower_bound m hp0 hp1
  exact ⟨⟨hknown, thetaKnownMonotoneWidth_le_thetaKnownWidth m hp0⟩, hunk,
    ⟨hknown, thetaKnownMonotoneWidth_le_thetaMonotoneWidth m hp0⟩⟩

/-- Non-vacuity and two-sided sanity check for all four adaptive `m`-widths: for every `m ≥ 1` and
`0 < p < 1`, all four widths lie strictly in `(0, 1]`. -/
theorem exists_adaptiveWidth_strict_bounds {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < thetaKnownMonotoneWidth m p ∧
    thetaKnownMonotoneWidth m p ≤ thetaKnownWidth m p ∧
    thetaKnownMonotoneWidth m p ≤ thetaMonotoneWidth m p ∧
    thetaKnownWidth m p ≤ thetaWidth m p ∧
    thetaMonotoneWidth m p ≤ thetaWidth m p ∧
    thetaWidth m p ≤ 1 := by
  obtain ⟨c, hc_pos, hmain⟩ := lower_bounds_adaptive_width
  obtain ⟨⟨h1, h2⟩, _, ⟨_, h3⟩⟩ := hmain m hm p hp0 hp1
  have hpos_rhs : 0 < c * (2 : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / 2 - 1 / p) :=
    mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos zero_lt_two _))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
  refine ⟨hpos_rhs.trans_le h1, h2, h3, thetaKnownWidth_le_thetaWidth m hp0,
    thetaMonotoneWidth_le_thetaWidth m hp0.le, ?_⟩
  exact adaptiveWidth_le_one_of_norm_le_one m fun _ hf ↦ norm_le_one_of_inHoloClassLp hf

end Papers.arxiv_2404_03761
