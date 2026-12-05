module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2410_00472.UniformErgodicity
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Motivating Models and Applications from the Introduction

This module formalizes the two motivating Markov chain models introduced in Section 1 (`tov4.tex`
lines 232–305, `\eqref{eq:bern}`, `\eqref{eq:sm}`, `\eqref{eq:invent}`) and their unified
stability proofs in Section 5.6 (`tov4.tex` lines 1451–1495) of Kamihigashi and Stachurski
(`arXiv:2410.00472`), under standard Lean axioms:

1. **Bernoulli halving Markov chain on `[0, 1]` (`\eqref{eq:bern}`, `\eqref{eq:sm}`,
   Section 5.6)**:
   * Transition step maps `bernoulliStepZero`, `bernoulliStepOne`, `bernoulliStep`, and Markov
     kernel `bernoulliHalvingKernel` on `Set.Icc (0 : ℝ) 1`.
   * Invariance of `rationalUnitSet` and its irrational complement under all powers
     `bernoulliHalvingKernel ^ t`, yielding `MeasureTheory.tvDist = 2` at every time `t : ℕ`
     between rational and irrational initial states (`\eqref{eq:sm}`), instantiated on `x = 0` and
     `y = √2 / 2`, and impossibility of universal total-variation convergence to any finite
     measure.
   * Stochastic monotonicity, explicit antithetic coupling of `(P_1, P_0)` giving
     `orderedErgodicityCoeff bernoulliHalvingKernel = 1 / 2`, and unique stationary distribution
     with geometric `totalOrderedVariation` convergence at rate `(1 / 2) ^ t` plus weak
     convergence on `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`.
2. **Inventory `(s, S)` Markov chain on `[0, K]` (`\eqref{eq:invent}`, Section 5.6)**:
   * Transition map `inventoryStep` on nonnegative shocks `Set.Ici (0 : ℝ)` and Markov kernel
     `inventoryKernel` induced by a shock distribution `shock : Measure ℝ` supported on `[0, ∞)`.
   * Coincidence of the transition law at `x = 0` and `x = K` (`inventoryKernel_zero_eq_top`) and
     failure of standard-order stochastic monotonicity (`¬ IsStochasticallyMonotoneKernel`) when
     `0 < K` and `0 < shock (Set.Ico (K / 2) K)` (instantiated on `logNormalMeasure 0 1` and
     `K = 100`).
   * Common-shock coupling bound `shock.real (Set.Ici K) ≤ affinity (P x) (P y)` when
     `∀ w, 0 < shock (Set.Ici w)`, transport to `EqualityOrder (Set.Icc (0 : ℝ) K)`, unique
     stationary distribution with geometric `MeasureTheory.tvDist` convergence at rate
     `(1 - shock.real (Set.Ici K)) ^ t` and uniform ergodicity
     `sup_x tvDist (((inventoryKernel hK shock) ^ t) x) π ≤ 2 * (1 - shock.real (Set.Ici K)) ^ t`
     tending to `0`, and unconditional instantiation for `TauCeti.Probability.logNormalMeasure 0 1`
     (including `K = 100`).

## Main declarations

All declarations below live in `Papers.arxiv_2410_00472`:

* `bernoulliStepZero`, `bernoulliStepOne`, `bernoulliStep`, `bernoulliHalvingKernel`,
  `instIsMarkovKernelBernoulliHalvingKernel`
* `rationalUnitSet`, `measurableSet_rationalUnitSet`,
  `bernoulliHalvingKernel_pow_rationalUnitSet_eq_one`,
  `bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero`,
  `bernoulliHalvingKernel_tvDist_eq_two`, `bernoulliHalvingKernel_signedTVNorm_eq_two`,
  `bernoulliHalvingKernel_tvDist_zero_sqrtTwoDivTwo`,
  `not_exists_tvDist_tendsto_bernoulliHalvingKernel`
* `isStochasticallyMonotoneKernel_bernoulliHalvingKernel`,
  `bernoulliAntitheticCoupling`, `isCoupling_bernoulliAntitheticCoupling`,
  `half_le_orderedAffinity_bernoulliHalvingKernel`,
  `orderedErgodicityCoeff_bernoulliHalvingKernel`,
  `exists_unique_stationary_bernoulliHalvingKernel`
* `inventoryStep`, `inventoryKernel`, `isMarkovKernel_inventoryKernel`,
  `inventoryKernel_apply_measurableSet`, `inventoryKernel_zero_eq_top`,
  `not_isStochasticallyMonotoneKernel_inventoryKernel`
* `inventoryCommonShockCoupling`, `isCoupling_inventoryCommonShockCoupling`,
  `measureReal_Ici_le_affinity_inventoryKernel`,
  `measureReal_Ici_le_orderedErgodicityCoeff_equalityOrder_inventoryKernel`,
  `exists_unique_stationary_inventoryKernel`,
  `uniform_ergodicity_inventoryKernel`
* `logNormalMeasure_Iio_zero`, `logNormalMeasure_Ico_pos`, `logNormalMeasure_Ici_pos`,
  `not_isStochasticallyMonotoneKernel_inventoryKernel_logNormal`,
  `exists_unique_stationary_inventoryKernel_logNormal`,
  `uniform_ergodicity_inventoryKernel_logNormal`,
  `inventoryKernel_logNormal_hundred_summary`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* Section 1, `\eqref{eq:bern}`, `\eqref{eq:sm}` (lines 232–264): `bernoulliStepZero`,
  `bernoulliStepOne`, `bernoulliStep`, `bernoulliHalvingKernel`, `rationalUnitSet`,
  `bernoulliHalvingKernel_pow_rationalUnitSet_eq_one`,
  `bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero`, `bernoulliHalvingKernel_tvDist_eq_two`,
  `bernoulliHalvingKernel_signedTVNorm_eq_two`,
  `bernoulliHalvingKernel_tvDist_zero_sqrtTwoDivTwo`,
  `not_exists_tvDist_tendsto_bernoulliHalvingKernel`.
* Section 1, `\eqref{eq:invent}` (lines 272–302): `inventoryStep`, `inventoryKernel`,
  `inventoryKernel_apply_measurableSet`, `inventoryKernel_zero_eq_top`,
  `not_isStochasticallyMonotoneKernel_inventoryKernel`,
  `uniform_ergodicity_inventoryKernel`,
  `not_isStochasticallyMonotoneKernel_inventoryKernel_logNormal`,
  `uniform_ergodicity_inventoryKernel_logNormal`.
* Section 5.6 (lines 1453–1478): `isStochasticallyMonotoneKernel_bernoulliHalvingKernel`,
  `bernoulliAntitheticCoupling`, `isCoupling_bernoulliAntitheticCoupling`,
  `half_le_orderedAffinity_bernoulliHalvingKernel`,
  `orderedErgodicityCoeff_bernoulliHalvingKernel`,
  `exists_unique_stationary_bernoulliHalvingKernel`.
* Section 5.6 (lines 1479–1494): `inventoryCommonShockCoupling`,
  `isCoupling_inventoryCommonShockCoupling`, `measureReal_Ici_le_affinity_inventoryKernel`,
  `measureReal_Ici_le_orderedErgodicityCoeff_equalityOrder_inventoryKernel`,
  `exists_unique_stationary_inventoryKernel`,
  `exists_unique_stationary_inventoryKernel_logNormal`,
  `inventoryKernel_logNormal_hundred_summary`.

## Formalization Notes

None in this module. In `\eqref{eq:invent}`, demand shocks `W_{t+1}` are nonnegative (`ln W_t`
standard normal, supported on `(0, ∞)`), ensuring `(X_t - W_{t+1})_+` and `(K - W_{t+1})_+` take
values in `[0, K]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter Function MeasureTheory Set TauCeti Topology
open ProbabilityTheory hiding orderedAffinity totalOrderedVariation
open scoped ENNReal NNReal

local instance instIsMarkovKernelPow {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (t : ℕ) : IsMarkovKernel (P ^ t) :=
  isMarkovKernel_pow P t

private lemma comp_dirac_apply_eq {S₀ S₁ : Type*} [MeasurableSpace S₀] [MeasurableSpace S₁]
    (P : Kernel S₀ S₁) (x : S₀) : P ∘ₘ Measure.dirac x = P x := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, lintegral_dirac' x (P.measurable_coe hB)]

private lemma isProbabilityMeasure_map_of_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ, measure_univ]⟩

private lemma isTightMeasureSet_of_compactSpace {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] (A : Set (Measure S)) : IsTightMeasureSet A := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  exact fun _ _ ↦ ⟨Set.univ, isCompact_univ, by simp⟩

/-! ### Bernoulli Halving Markov Chain on `[0, 1]` -/

section BernoulliHalving

/-- Lower endpoint `0 ∈ [0, 1]` of the unit interval state space. -/
def unitZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

/-- Unfolding formula for `unitZero`. -/
theorem unitZero_def : unitZero = (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem unitZero_coe : (unitZero : ℝ) = 0 := by rfl

/-- Upper endpoint `1 ∈ [0, 1]` of the unit interval state space. -/
def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

/-- Unfolding formula for `unitOne`. -/
theorem unitOne_def : unitOne = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem unitOne_coe : (unitOne : ℝ) = 1 := by rfl

local instance instNonemptyUnitIcc : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨unitZero⟩

/-- Lower halving step `x ↦ x / 2` on `Set.Icc (0 : ℝ) 1`. -/
def bernoulliStepZero (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2, ⟨by have h : (0 : ℝ) ≤ x := x.2.1; linarith,
    by have h : (x : ℝ) ≤ 1 := x.2.2; linarith⟩⟩

/-- Unfolding formula for `bernoulliStepZero`. -/
theorem bernoulliStepZero_def (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStepZero x =
      ⟨(x : ℝ) / 2, ⟨by have h : (0 : ℝ) ≤ x := x.2.1; linarith,
        by have h : (x : ℝ) ≤ 1 := x.2.2; linarith⟩⟩ := by rfl

@[simp, grind =]
theorem bernoulliStepZero_coe (x : Set.Icc (0 : ℝ) 1) :
    ((bernoulliStepZero x : Set.Icc (0 : ℝ) 1) : ℝ) = (x : ℝ) / 2 := by rfl

/-- Upper halving step `x ↦ (x + 1) / 2` on `Set.Icc (0 : ℝ) 1`. -/
def bernoulliStepOne (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨((x : ℝ) + 1) / 2, ⟨by have h : (0 : ℝ) ≤ x := x.2.1; linarith,
    by have h : (x : ℝ) ≤ 1 := x.2.2; linarith⟩⟩

/-- Unfolding formula for `bernoulliStepOne`. -/
theorem bernoulliStepOne_def (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStepOne x =
      ⟨((x : ℝ) + 1) / 2, ⟨by have h : (0 : ℝ) ≤ x := x.2.1; linarith,
        by have h : (x : ℝ) ≤ 1 := x.2.2; linarith⟩⟩ := by rfl

@[simp, grind =]
theorem bernoulliStepOne_coe (x : Set.Icc (0 : ℝ) 1) :
    ((bernoulliStepOne x : Set.Icc (0 : ℝ) 1) : ℝ) = ((x : ℝ) + 1) / 2 := by rfl

/-- General affine halving update `(x, w) ↦ (x + w) / 2` on `Set.Icc (0 : ℝ) 1`. -/
def bernoulliStep (x w : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨((x : ℝ) + (w : ℝ)) / 2,
    ⟨by have hx : (0 : ℝ) ≤ x := x.2.1; have hw : (0 : ℝ) ≤ w := w.2.1; linarith,
     by have hx1 : (x : ℝ) ≤ 1 := x.2.2; have hw1 : (w : ℝ) ≤ 1 := w.2.2; linarith⟩⟩

/-- Unfolding formula for `bernoulliStep`. -/
theorem bernoulliStep_def (x w : Set.Icc (0 : ℝ) 1) :
    bernoulliStep x w =
      ⟨((x : ℝ) + (w : ℝ)) / 2,
        ⟨by have hx : (0 : ℝ) ≤ x := x.2.1; have hw : (0 : ℝ) ≤ w := w.2.1; linarith,
         by have hx1 : (x : ℝ) ≤ 1 := x.2.2; have hw1 : (w : ℝ) ≤ 1 := w.2.2; linarith⟩⟩ := by
  rfl

@[simp, grind =]
theorem bernoulliStep_coe (x w : Set.Icc (0 : ℝ) 1) :
    ((bernoulliStep x w : Set.Icc (0 : ℝ) 1) : ℝ) = ((x : ℝ) + (w : ℝ)) / 2 := by rfl

@[simp]
theorem bernoulliStep_unitZero (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStep x unitZero = bernoulliStepZero x := by ext; simp

@[simp]
theorem bernoulliStep_unitOne (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStep x unitOne = bernoulliStepOne x := by ext; simp

private lemma monotone_bernoulliStepZero : Monotone bernoulliStepZero :=
  fun x y hxy ↦ by
    change (x : ℝ) / 2 ≤ (y : ℝ) / 2
    have h : (x : ℝ) ≤ (y : ℝ) := hxy
    linarith

private lemma monotone_bernoulliStepOne : Monotone bernoulliStepOne :=
  fun x y hxy ↦ by
    change ((x : ℝ) + 1) / 2 ≤ ((y : ℝ) + 1) / 2
    have h : (x : ℝ) ≤ (y : ℝ) := hxy
    linarith

private lemma measurable_bernoulliStep_uncurry :
    Measurable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ bernoulliStep p.1 p.2) :=
  ((((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).div_const 2).subtype_mk _).measurable

private lemma measurable_bernoulliStep (x : Set.Icc (0 : ℝ) 1) : Measurable (bernoulliStep x) :=
  (((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _).measurable

/-- Symmetric `Bernoulli(1/2)` shock distribution `(1/2) δ_0 + (1/2) δ_1` on
`Set.Icc (0 : ℝ) 1`. -/
def bernoulliHalfMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac unitZero + (2⁻¹ : ℝ≥0∞) • Measure.dirac unitOne

/-- Unfolding formula for `bernoulliHalfMeasure`. -/
theorem bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac unitZero + (2⁻¹ : ℝ≥0∞) • Measure.dirac unitOne := by rfl

instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := ⟨by
  rw [bernoulliHalfMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp [ENNReal.inv_two_add_inv_two]⟩

/-- Markov kernel of the Bernoulli halving chain `X_{t+1} = (X_t + W_{t+1}) / 2` on
`Set.Icc (0 : ℝ) 1`. -/
def bernoulliHalvingKernel : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  (Kernel.id ×ₖ Kernel.const (Set.Icc (0 : ℝ) 1) bernoulliHalfMeasure).map
    (fun p ↦ bernoulliStep p.1 p.2)

/-- Unfolding formula for `bernoulliHalvingKernel`. -/
theorem bernoulliHalvingKernel_def :
    bernoulliHalvingKernel =
      (Kernel.id ×ₖ Kernel.const (Set.Icc (0 : ℝ) 1) bernoulliHalfMeasure).map
        (fun p ↦ bernoulliStep p.1 p.2) := by rfl

instance instIsMarkovKernelBernoulliHalvingKernel : IsMarkovKernel bernoulliHalvingKernel := by
  rw [bernoulliHalvingKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_bernoulliStep_uncurry

/-- `bernoulliHalvingKernel x` pushes `bernoulliHalfMeasure` forward along
`w ↦ bernoulliStep x w = (x + w) / 2`. -/
theorem bernoulliHalvingKernel_apply_eq_map (x : Set.Icc (0 : ℝ) 1) :
    bernoulliHalvingKernel x = bernoulliHalfMeasure.map (bernoulliStep x) := by
  rw [bernoulliHalvingKernel_def, Kernel.map_apply _ measurable_bernoulliStep_uncurry,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_bernoulliStep_uncurry measurable_prodMk_left]
  rfl

@[simp, grind =]
theorem bernoulliHalvingKernel_apply (x : Set.Icc (0 : ℝ) 1) :
    bernoulliHalvingKernel x =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (bernoulliStepZero x) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (bernoulliStepOne x) := by
  have hm := measurable_bernoulliStep x
  rw [bernoulliHalvingKernel_apply_eq_map, bernoulliHalfMeasure_def, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, Measure.map_dirac' hm,
    bernoulliStep_unitZero, bernoulliStep_unitOne]

/-! ### Failure of Classical Total-Variation Convergence -/

/-- Set of rational points in `Set.Icc (0 : ℝ) 1`. -/
def rationalUnitSet : Set (Set.Icc (0 : ℝ) 1) :=
  {z | ∃ q : ℚ, (q : ℝ) = (z : ℝ)}

/-- Unfolding formula for `rationalUnitSet`. -/
theorem rationalUnitSet_def :
    rationalUnitSet = {z : Set.Icc (0 : ℝ) 1 | ∃ q : ℚ, (q : ℝ) = (z : ℝ)} := by rfl

@[simp, grind =]
theorem mem_rationalUnitSet {z : Set.Icc (0 : ℝ) 1} :
    z ∈ rationalUnitSet ↔ ∃ q : ℚ, (q : ℝ) = (z : ℝ) := by rfl

/-- Complement characterization: `z ∉ rationalUnitSet` if and only if `(z : ℝ)` is irrational. -/
theorem not_mem_rationalUnitSet_iff {z : Set.Icc (0 : ℝ) 1} :
    z ∉ rationalUnitSet ↔ Irrational (z : ℝ) := by simp [Irrational]

/-- `rationalUnitSet` is a Borel measurable subset of `Set.Icc (0 : ℝ) 1`. -/
theorem measurableSet_rationalUnitSet : MeasurableSet rationalUnitSet := by
  have heq : rationalUnitSet = Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext z; simp [rationalUnitSet]
  rw [heq]
  exact ((Set.countable_range _).preimage Subtype.coe_injective).measurableSet

/-- `bernoulliStepZero` preserves rationality in `Set.Icc (0 : ℝ) 1`. -/
theorem bernoulliStepZero_mem_rationalUnitSet_iff (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStepZero x ∈ rationalUnitSet ↔ x ∈ rationalUnitSet := by
  simp only [mem_rationalUnitSet, bernoulliStepZero_coe]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨2 * q, by push_cast; linarith⟩,
    fun ⟨q, hq⟩ ↦ ⟨q / 2, by push_cast; linarith⟩⟩

/-- `bernoulliStepOne` preserves rationality in `Set.Icc (0 : ℝ) 1`. -/
theorem bernoulliStepOne_mem_rationalUnitSet_iff (x : Set.Icc (0 : ℝ) 1) :
    bernoulliStepOne x ∈ rationalUnitSet ↔ x ∈ rationalUnitSet := by
  simp only [mem_rationalUnitSet, bernoulliStepOne_coe]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨2 * q - 1, by push_cast; linarith⟩,
    fun ⟨q, hq⟩ ↦ ⟨(q + 1) / 2, by push_cast; linarith⟩⟩

/-- Starting from any rational `x ∈ [0, 1]`, the `t`-step law `(bernoulliHalvingKernel ^ t) x`
places full probability `1` on `rationalUnitSet`. -/
theorem bernoulliHalvingKernel_pow_rationalUnitSet_eq_one :
    ∀ (t : ℕ) {x : Set.Icc (0 : ℝ) 1}, x ∈ rationalUnitSet →
      (bernoulliHalvingKernel ^ t) x rationalUnitSet = 1
  | 0, x, hx => by
    rw [pow_zero]
    change Kernel.id x rationalUnitSet = 1
    rw [Kernel.id_apply, Measure.dirac_apply' x measurableSet_rationalUnitSet]
    simp [hx]
  | t + 1, x, hx => by
    have hm := (bernoulliHalvingKernel ^ t).measurable_coe measurableSet_rationalUnitSet
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ measurableSet_rationalUnitSet,
      bernoulliHalvingKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm,
      bernoulliHalvingKernel_pow_rationalUnitSet_eq_one t
        ((bernoulliStepZero_mem_rationalUnitSet_iff x).2 hx),
      bernoulliHalvingKernel_pow_rationalUnitSet_eq_one t
        ((bernoulliStepOne_mem_rationalUnitSet_iff x).2 hx)]
    simp [ENNReal.inv_two_add_inv_two]

/-- Starting from any irrational `y ∈ [0, 1]`, the `t`-step law `(bernoulliHalvingKernel ^ t) y`
places probability `0` on `rationalUnitSet`. -/
theorem bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero :
    ∀ (t : ℕ) {y : Set.Icc (0 : ℝ) 1}, Irrational (y : ℝ) →
      (bernoulliHalvingKernel ^ t) y rationalUnitSet = 0
  | 0, y, hy => by
    have hnot : y ∉ rationalUnitSet := not_mem_rationalUnitSet_iff.2 hy
    rw [pow_zero]
    change Kernel.id y rationalUnitSet = 0
    rw [Kernel.id_apply, Measure.dirac_apply' y measurableSet_rationalUnitSet]
    simp [hnot]
  | t + 1, y, hy => by
    have hnot : y ∉ rationalUnitSet := not_mem_rationalUnitSet_iff.2 hy
    have hy0 : Irrational (bernoulliStepZero y : ℝ) :=
      not_mem_rationalUnitSet_iff.1 (mt (bernoulliStepZero_mem_rationalUnitSet_iff y).1 hnot)
    have hy1 : Irrational (bernoulliStepOne y : ℝ) :=
      not_mem_rationalUnitSet_iff.1 (mt (bernoulliStepOne_mem_rationalUnitSet_iff y).1 hnot)
    have hm := (bernoulliHalvingKernel ^ t).measurable_coe measurableSet_rationalUnitSet
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ measurableSet_rationalUnitSet,
      bernoulliHalvingKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm,
      bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero t hy0,
      bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero t hy1]
    simp

/-- For any rational `x ∈ [0, 1]` and irrational `y ∈ [0, 1]`, the `t`-step transition laws of
`bernoulliHalvingKernel` remain at maximal total-variation distance `2` for all `t : ℕ`. -/
theorem bernoulliHalvingKernel_tvDist_eq_two {x y : Set.Icc (0 : ℝ) 1}
    (hx : ∃ q : ℚ, (q : ℝ) = (x : ℝ)) (hy : Irrational (y : ℝ)) (t : ℕ) :
    MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) x)
      ((bernoulliHalvingKernel ^ t) y) = 2 := by
  set μ := (bernoulliHalvingKernel ^ t) x
  set ν := (bernoulliHalvingKernel ^ t) y
  apply le_antisymm
  · rw [tvDist_eq_two_mul_one_sub_affinity μ ν]
    linarith [(affinity_nonneg_and_le_min μ ν).1]
  · have hsup := sSup_abs_measureReal_sub_eq_tvDist_div_two μ ν
    have hbdd : BddAbove {r : ℝ | ∃ B : Set (Set.Icc (0 : ℝ) 1),
        MeasurableSet B ∧ r = |μ.real B - ν.real B|} := ⟨2, fun _ ⟨B, _, hr⟩ ↦ by
      rw [hr, abs_le]
      have hμ1 : μ.real B ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ B)
      have hν1 : ν.real B ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := ν) (subset_univ B)
      exact ⟨by linarith [measureReal_nonneg (μ := μ) (s := B)],
        by linarith [measureReal_nonneg (μ := ν) (s := B)]⟩⟩
    have hμQ : μ.real rationalUnitSet = 1 := by
      rw [measureReal_def, bernoulliHalvingKernel_pow_rationalUnitSet_eq_one t hx,
        ENNReal.toReal_one]
    have hνQ : ν.real rationalUnitSet = 0 := by
      rw [measureReal_def, bernoulliHalvingKernel_pow_rationalUnitSet_eq_zero t hy,
        ENNReal.toReal_zero]
    have hle : (1 : ℝ) ≤ MeasureTheory.tvDist μ ν / 2 := by
      rw [← hsup]
      exact le_csSup hbdd ⟨rationalUnitSet, measurableSet_rationalUnitSet,
        by rw [hμQ, hνQ]; norm_num⟩
    linarith

/-- Signed-measure `signedTVNorm` form of `bernoulliHalvingKernel_tvDist_eq_two`. -/
theorem bernoulliHalvingKernel_signedTVNorm_eq_two {x y : Set.Icc (0 : ℝ) 1}
    (hx : ∃ q : ℚ, (q : ℝ) = (x : ℝ)) (hy : Irrational (y : ℝ)) (t : ℕ) :
    signedTVNorm (((bernoulliHalvingKernel ^ t) x).toSignedMeasure -
      ((bernoulliHalvingKernel ^ t) y).toSignedMeasure) = 2 := by
  rw [signedTVNorm_toSignedMeasure_sub, bernoulliHalvingKernel_tvDist_eq_two hx hy t]

/-- Irrationality witness point `√2 / 2 ∈ [0, 1]`. -/
def unitSqrtTwoDivTwo : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt 2 / 2, ⟨by positivity, by
    have hle : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith⟩⟩

/-- Unfolding formula for `unitSqrtTwoDivTwo`. -/
theorem unitSqrtTwoDivTwo_def :
    unitSqrtTwoDivTwo =
      ⟨Real.sqrt 2 / 2, ⟨by positivity, by
        have hle : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        linarith⟩⟩ := by rfl

@[simp, grind =]
theorem unitSqrtTwoDivTwo_coe : (unitSqrtTwoDivTwo : ℝ) = Real.sqrt 2 / 2 := by rfl

/-- `√2 / 2` is irrational. -/
theorem irrational_unitSqrtTwoDivTwo : Irrational (unitSqrtTwoDivTwo : ℝ) := by
  rw [unitSqrtTwoDivTwo_coe]
  exact fun ⟨q, hq⟩ ↦ irrational_sqrt_two ⟨2 * q, by push_cast; linarith⟩

/-- Concrete witness for the failure of total-variation contraction: starting from `0` and
`√2 / 2`, `tvDist ((bernoulliHalvingKernel ^ t) 0) ((bernoulliHalvingKernel ^ t) (√2 / 2)) = 2`
for every `t : ℕ`. -/
theorem bernoulliHalvingKernel_tvDist_zero_sqrtTwoDivTwo (t : ℕ) :
    MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) unitZero)
      ((bernoulliHalvingKernel ^ t) unitSqrtTwoDivTwo) = 2 :=
  bernoulliHalvingKernel_tvDist_eq_two ⟨0, by norm_num⟩ irrational_unitSqrtTwoDivTwo t

/-- No finite measure `π` on `Set.Icc (0 : ℝ) 1` (in particular, no stationary probability
distribution) can attract `(bernoulliHalvingKernel ^ t) x` in total variation for every initial
state `x`. -/
theorem not_exists_tvDist_tendsto_bernoulliHalvingKernel :
    ¬ ∃ π : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure π ∧ ∀ x : Set.Icc (0 : ℝ) 1,
      Tendsto (fun t : ℕ ↦ MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) x) π)
        atTop (𝓝 0) := by
  rintro ⟨π, hπ_fin, hπ⟩
  let _ : IsFiniteMeasure π := hπ_fin
  have hsum : Tendsto
      (fun t : ℕ ↦ MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) unitZero) π +
        MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) unitSqrtTwoDivTwo) π)
      atTop (𝓝 0) := by simpa using (hπ unitZero).add (hπ unitSqrtTwoDivTwo)
  have hle : ∀ t : ℕ, (2 : ℝ) ≤
      MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) unitZero) π +
        MeasureTheory.tvDist ((bernoulliHalvingKernel ^ t) unitSqrtTwoDivTwo) π := fun t ↦ by
    rw [← bernoulliHalvingKernel_tvDist_zero_sqrtTwoDivTwo t,
      tvDist_comm ((bernoulliHalvingKernel ^ t) unitSqrtTwoDivTwo) π]
    exact tvDist_triangle _ π _
  linarith [ge_of_tendsto hsum (.of_forall hle)]

/-! ### Monotonicity, Antithetic Coupling, and Global `γ`-Stability -/

/-- `bernoulliHalvingKernel` is stochastically monotone with respect to the standard order on
`Set.Icc (0 : ℝ) 1`. -/
theorem isStochasticallyMonotoneKernel_bernoulliHalvingKernel :
    IsStochasticallyMonotoneKernel bernoulliHalvingKernel :=
  isStochasticallyMonotoneKernel_iff.2 fun x y hxy ↦ by
    rw [bernoulliHalvingKernel_apply, bernoulliHalvingKernel_apply]
    exact ((isStochasticallyDominated_dirac_of_le (monotone_bernoulliStepZero hxy)).smul _).add
      ((isStochasticallyDominated_dirac_of_le (monotone_bernoulliStepOne hxy)).smul _)

/-- Antithetic shock pairing `w ↦ ((1 + w) / 2, (1 - w) / 2)` on `Set.Icc (0 : ℝ) 1`. -/
def bernoulliAntitheticPair (w : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (bernoulliStep unitOne w, ⟨(1 - (w : ℝ)) / 2,
    ⟨by have h : (w : ℝ) ≤ 1 := w.2.2; linarith, by have h : (0 : ℝ) ≤ w := w.2.1; linarith⟩⟩)

/-- Unfolding formula for `bernoulliAntitheticPair`. -/
theorem bernoulliAntitheticPair_def (w : Set.Icc (0 : ℝ) 1) :
    bernoulliAntitheticPair w =
      (bernoulliStep unitOne w, ⟨(1 - (w : ℝ)) / 2,
        ⟨by have h : (w : ℝ) ≤ 1 := w.2.2; linarith,
         by have h : (0 : ℝ) ≤ w := w.2.1; linarith⟩⟩) := by rfl

@[simp]
theorem bernoulliAntitheticPair_fst_coe (w : Set.Icc (0 : ℝ) 1) :
    (((bernoulliAntitheticPair w).1 : Set.Icc (0 : ℝ) 1) : ℝ) = (1 + (w : ℝ)) / 2 := by rfl

@[simp]
theorem bernoulliAntitheticPair_snd_coe (w : Set.Icc (0 : ℝ) 1) :
    (((bernoulliAntitheticPair w).2 : Set.Icc (0 : ℝ) 1) : ℝ) = (1 - (w : ℝ)) / 2 := by rfl

private lemma measurable_bernoulliAntitheticPair : Measurable bernoulliAntitheticPair := by
  have hc1 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (bernoulliAntitheticPair w).1) :=
    ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _
  have hc2 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (bernoulliAntitheticPair w).2) :=
    ((continuous_const.sub continuous_subtype_val).div_const 2).subtype_mk _
  exact (hc1.prodMk hc2).measurable

/-- The antithetic pair `((1 + w) / 2, (1 - w) / 2)` is ordered if and only if `w = 0`. -/
theorem bernoulliAntitheticPair_mem_orderGraph_iff (w : Set.Icc (0 : ℝ) 1) :
    bernoulliAntitheticPair w ∈ orderGraph (Set.Icc (0 : ℝ) 1) ↔ w = unitZero := by
  rw [mem_orderGraph_iff, Subtype.ext_iff, unitZero_coe]
  change (1 + (w : ℝ)) / 2 ≤ (1 - (w : ℝ)) / 2 ↔ (w : ℝ) = 0
  have hw0 : (0 : ℝ) ≤ w := w.2.1
  exact ⟨fun h ↦ by linarith, fun hw ↦ by linarith⟩

/-- Antithetic coupling measure of `(bernoulliHalvingKernel 1, bernoulliHalvingKernel 0)` induced
by `W ~ Bernoulli(1/2)` and `V = 1 - W`. -/
def bernoulliAntitheticCoupling : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  bernoulliHalfMeasure.map bernoulliAntitheticPair

/-- Unfolding formula for `bernoulliAntitheticCoupling`. -/
theorem bernoulliAntitheticCoupling_def :
    bernoulliAntitheticCoupling = bernoulliHalfMeasure.map bernoulliAntitheticPair := by rfl

/-- `bernoulliAntitheticCoupling` is a coupling of `bernoulliHalvingKernel unitOne` and
`bernoulliHalvingKernel unitZero` assigning probability `1 / 2` to `orderGraph [0, 1]`. -/
theorem isCoupling_bernoulliAntitheticCoupling :
    TauCeti.IsCoupling bernoulliAntitheticCoupling
      (bernoulliHalvingKernel unitOne) (bernoulliHalvingKernel unitZero) ∧
      bernoulliAntitheticCoupling.real (orderGraph (Set.Icc (0 : ℝ) 1)) = 1 / 2 := by
  have hm := measurable_bernoulliAntitheticPair
  have hm1 := measurable_fst.comp hm
  have hm2 := measurable_snd.comp hm
  have hz1 : (bernoulliAntitheticPair unitZero).1 = bernoulliStepZero unitOne := by ext; norm_num
  have ho1 : (bernoulliAntitheticPair unitOne).1 = bernoulliStepOne unitOne := by ext; norm_num
  have hz2 : (bernoulliAntitheticPair unitZero).2 = bernoulliStepOne unitZero := by ext; norm_num
  have ho2 : (bernoulliAntitheticPair unitOne).2 = bernoulliStepZero unitZero := by ext; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, bernoulliAntitheticCoupling_def, Measure.map_map measurable_fst hm,
      bernoulliHalfMeasure_def, Measure.map_add _ _ hm1,
      Measure.map_smul _ hm1.aemeasurable, Measure.map_smul _ hm1.aemeasurable,
      Measure.map_dirac' hm1, Measure.map_dirac' hm1,
      Function.comp_apply, Function.comp_apply, hz1, ho1, bernoulliHalvingKernel_apply]
  · rw [Measure.snd, bernoulliAntitheticCoupling_def, Measure.map_map measurable_snd hm,
      bernoulliHalfMeasure_def, Measure.map_add _ _ hm2,
      Measure.map_smul _ hm2.aemeasurable, Measure.map_smul _ hm2.aemeasurable,
      Measure.map_dirac' hm2, Measure.map_dirac' hm2,
      Function.comp_apply, Function.comp_apply, hz2, ho2, bernoulliHalvingKernel_apply, add_comm]
  · have hpre : bernoulliAntitheticPair ⁻¹' orderGraph (Set.Icc (0 : ℝ) 1) = {unitZero} := by
      ext w
      rw [mem_preimage, bernoulliAntitheticPair_mem_orderGraph_iff, mem_singleton_iff]
    have hne : unitOne ≠ unitZero := fun h ↦ by
      have hc := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ)) h; norm_num at hc
    rw [measureReal_def, bernoulliAntitheticCoupling_def,
      Measure.map_apply hm measurableSet_orderGraph, hpre, bernoulliHalfMeasure_def,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton unitZero),
      Measure.dirac_apply' _ (measurableSet_singleton unitZero)]
    simp [hne]

/-- Pointwise ordered-affinity lower bound `1 / 2 ≤ α_O(P_x, P_y)` for all `x, y ∈ [0, 1]`,
derived via the antithetic coupling of `(P_1, P_0)` and monotonicity of `P`. -/
theorem half_le_orderedAffinity_bernoulliHalvingKernel (x y : Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ orderedAffinity (bernoulliHalvingKernel x) (bernoulliHalvingKernel y) := by
  obtain ⟨hcpl, hval⟩ := isCoupling_bernoulliAntitheticCoupling
  have h10 : (1 / 2 : ℝ) ≤
      orderedAffinity (bernoulliHalvingKernel unitOne) (bernoulliHalvingKernel unitZero) :=
    hval ▸ (exists_isCoupling_orderGraph_eq_orderedAffinity _ _).2
      bernoulliAntitheticCoupling hcpl
  have hmid := orderedAffinity_comp_le_of_isStochasticallyDominated
    isStochasticallyMonotoneKernel_bernoulliHalvingKernel
    (isStochasticallyDominated_dirac_of_le (show x ≤ unitOne from x.2.2))
    (isStochasticallyDominated_dirac_of_le (show unitZero ≤ y from y.2.1))
  simp only [comp_dirac_apply_eq] at hmid
  exact h10.trans hmid

/-- Exact ordered ergodicity coefficient
`orderedErgodicityCoeff bernoulliHalvingKernel = 1 / 2`. -/
theorem orderedErgodicityCoeff_bernoulliHalvingKernel :
    orderedErgodicityCoeff bernoulliHalvingKernel = 1 / 2 := by
  apply le_antisymm
  · have hle := orderedErgodicityCoeff_le_orderedAffinity bernoulliHalvingKernel unitOne unitZero
    have hUp : IsUpperSet ({unitOne} : Set (Set.Icc (0 : ℝ) 1)) := fun a b hab ha ↦ by
      rw [mem_singleton_iff] at ha ⊢; exact le_antisymm b.2.2 (ha ▸ hab)
    have hdisc := abs_measureReal_sub_le_totalOrderedVariation_of_isUpperSet
      (μ := bernoulliHalvingKernel unitOne) (ν := bernoulliHalvingKernel unitZero)
      (measurableSet_singleton unitOne) hUp
    have h1 : (bernoulliHalvingKernel unitOne).real {unitOne} = 1 / 2 := by
      have h0 : bernoulliStepZero unitOne ≠ unitOne := fun h ↦ by
        have hc := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ)) h; norm_num at hc
      have h1' : bernoulliStepOne unitOne = unitOne := by ext; norm_num
      rw [measureReal_def, bernoulliHalvingKernel_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton unitOne),
        Measure.dirac_apply' _ (measurableSet_singleton unitOne)]
      simp [h0, h1']
    have h2 : (bernoulliHalvingKernel unitZero).real {unitOne} = 0 := by
      have h0 : bernoulliStepZero unitZero ≠ unitOne := fun h ↦ by
        have hc := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ)) h; norm_num at hc
      have h1' : bernoulliStepOne unitZero ≠ unitOne := fun h ↦ by
        have hc := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ)) h; norm_num at hc
      rw [measureReal_def, bernoulliHalvingKernel_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton unitOne),
        Measure.dirac_apply' _ (measurableSet_singleton unitOne)]
      simp [h0, h1']
    have h01_aff : orderedAffinity
        (bernoulliHalvingKernel unitZero) (bernoulliHalvingKernel unitOne) = 1 :=
      (orderedAffinity_eq_one_iff _ _).2
        (isStochasticallyMonotoneKernel_bernoulliHalvingKernel.isStochasticallyDominated
          (show unitZero ≤ unitOne by change (0 : ℝ) ≤ 1; norm_num))
    rw [totalOrderedVariation_def, h01_aff, h1, h2] at hdisc
    have habs : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
    rw [habs] at hdisc
    linarith
  · rw [orderedErgodicityCoeff_def]
    refine le_csInf ⟨_, ⟨(unitZero, unitZero), rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact half_le_orderedAffinity_bernoulliHalvingKernel x y

/-- The `t`-step law of `bernoulliHalvingKernel` starting from `μ : ProbabilityMeasure [0, 1]`,
packaged in `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`. -/
def bernoulliHalvingIterProbMeasure (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (t : ℕ) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(bernoulliHalvingKernel ^ t : Kernel _ _) ∘ₘ (μ : Measure (Set.Icc (0 : ℝ) 1)), inferInstance⟩

@[simp]
theorem coe_bernoulliHalvingIterProbMeasure (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (t : ℕ) :
    ((bernoulliHalvingIterProbMeasure μ t : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
      Measure (Set.Icc (0 : ℝ) 1)) =
      (bernoulliHalvingKernel ^ t : Kernel _ _) ∘ₘ (μ : Measure (Set.Icc (0 : ℝ) 1)) := by rfl

/-- Global stability of the Bernoulli halving chain on `Set.Icc (0 : ℝ) 1`: there exists a unique
stationary Borel probability measure `π`, and for every initial Borel probability measure `μ`,
`(bernoulliHalvingKernel ^ t) ∘ₘ μ` converges geometrically to `π` in `totalOrderedVariation` at
rate `(1 / 2) ^ t` and converges weakly to `π` on `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`. -/
theorem exists_unique_stationary_bernoulliHalvingKernel :
    ∃ π : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      bernoulliHalvingKernel.Invariant (π : Measure (Set.Icc (0 : ℝ) 1)) ∧
      (∀ π' : Measure (Set.Icc (0 : ℝ) 1),
        IsProbabilityMeasure π' → bernoulliHalvingKernel.Invariant π' →
        π' = (π : Measure (Set.Icc (0 : ℝ) 1))) ∧
      (∀ μ : Measure (Set.Icc (0 : ℝ) 1), IsProbabilityMeasure μ → ∀ t : ℕ,
        totalOrderedVariation ((bernoulliHalvingKernel ^ t : Kernel _ _) ∘ₘ μ)
          (π : Measure (Set.Icc (0 : ℝ) 1)) ≤
          (1 / 2 : ℝ) ^ t *
            totalOrderedVariation μ (π : Measure (Set.Icc (0 : ℝ) 1))) ∧
      (∀ μ : Measure (Set.Icc (0 : ℝ) 1), IsProbabilityMeasure μ →
        Tendsto (fun t : ℕ ↦
          totalOrderedVariation ((bernoulliHalvingKernel ^ t : Kernel _ _) ∘ₘ μ)
            (π : Measure (Set.Icc (0 : ℝ) 1)))
          atTop (𝓝 0)) ∧
      (∀ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
        Tendsto (bernoulliHalvingIterProbMeasure μ) atTop (𝓝 π)) := by
  have hσ1 : 0 < orderedErgodicityCoeff (bernoulliHalvingKernel ^ 1) := by
    rw [pow_one, orderedErgodicityCoeff_bernoulliHalvingKernel]; norm_num
  obtain ⟨π₀, hπ_prob, hπ_inv, hπ_uniq, hgeom, htend⟩ :=
    exists_unique_stationary_and_geometric_totalOrderedVariation
      isStochasticallyMonotoneKernel_bernoulliHalvingKernel Nat.one_pos hσ1
  refine ⟨⟨π₀, hπ_prob⟩, ?_, ?_, fun μ hμ t ↦ ?_, ?_, fun μ ↦ ?_⟩
  · simpa only [ProbabilityMeasure.coe_mk] using hπ_inv
  · intro π' hπ' hinv'
    simpa only [ProbabilityMeasure.coe_mk] using hπ_uniq π' hπ' hinv'
  · have ht := hgeom μ hμ t
    rw [pow_one, orderedErgodicityCoeff_bernoulliHalvingKernel, Nat.div_one] at ht
    norm_num at ht
    simpa only [ProbabilityMeasure.coe_mk] using ht
  · intro μ hμ
    simpa only [ProbabilityMeasure.coe_mk] using htend μ hμ
  · refine tendsto_probabilityMeasure_of_isTightMeasureSet_of_tendsto_totalOrderedVariation
      (μs := bernoulliHalvingIterProbMeasure μ) (μ₀ := ⟨π₀, hπ_prob⟩)
      (isTightMeasureSet_of_compactSpace _) ?_
    simpa only [coe_bernoulliHalvingIterProbMeasure, ProbabilityMeasure.coe_mk] using
      htend (μ : Measure _) μ.prop

end BernoulliHalving

/-! ### Inventory `(s, S)` Markov Chain on `[0, K]` -/

section InventoryModel

private lemma mem_Icc_inventory_pos {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K)
    (w : Set.Ici (0 : ℝ)) : max ((x : ℝ) - (w : ℝ)) 0 ∈ Set.Icc (0 : ℝ) K :=
  ⟨le_max_right _ _, max_le (by
    have hxK : (x : ℝ) ≤ K := x.2.2; have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩

private lemma mem_Icc_inventory_restock {K : ℝ} (hK : 0 ≤ K) (w : Set.Ici (0 : ℝ)) :
    max (K - (w : ℝ)) 0 ∈ Set.Icc (0 : ℝ) K :=
  ⟨le_max_right _ _, max_le (by have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩

/-- One-step `(s, S)` inventory transition on `Set.Icc (0 : ℝ) K` (`0 ≤ K`) driven by a
nonnegative demand shock `w : Set.Ici (0 : ℝ)`: `max (x - w) 0` when `x > 0` and `max (K - w) 0`
when `x = 0`. -/
def inventoryStep {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K)
    (w : Set.Ici (0 : ℝ)) : Set.Icc (0 : ℝ) K :=
  if (0 : ℝ) < (x : ℝ) then
    ⟨max ((x : ℝ) - (w : ℝ)) 0, ⟨le_max_right _ _, max_le (by
      have hxK : (x : ℝ) ≤ K := x.2.2; have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩⟩
  else
    ⟨max (K - (w : ℝ)) 0, ⟨le_max_right _ _, max_le (by
      have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩⟩

/-- Unfolding formula for `inventoryStep`. -/
theorem inventoryStep_def {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K)
    (w : Set.Ici (0 : ℝ)) :
    inventoryStep hK x w =
      if (0 : ℝ) < (x : ℝ) then
        ⟨max ((x : ℝ) - (w : ℝ)) 0, ⟨le_max_right _ _, max_le (by
          have hxK : (x : ℝ) ≤ K := x.2.2; have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩⟩
      else
        ⟨max (K - (w : ℝ)) 0, ⟨le_max_right _ _, max_le (by
          have hw0 : (0 : ℝ) ≤ w := w.2; linarith) hK⟩⟩ := by rfl

@[simp, grind =]
theorem inventoryStep_coe {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K)
    (w : Set.Ici (0 : ℝ)) :
    ((inventoryStep hK x w : Set.Icc (0 : ℝ) K) : ℝ) =
      if (0 : ℝ) < (x : ℝ) then max ((x : ℝ) - (w : ℝ)) 0 else max (K - (w : ℝ)) 0 := by
  rw [inventoryStep_def]; split_ifs <;> rfl

/-- Evaluation of `inventoryStep` at a strictly positive inventory level `x > 0`. -/
theorem inventoryStep_of_pos {K : ℝ} (hK : 0 ≤ K) {x : Set.Icc (0 : ℝ) K}
    (hx : (0 : ℝ) < (x : ℝ)) (w : Set.Ici (0 : ℝ)) :
    ((inventoryStep hK x w : Set.Icc (0 : ℝ) K) : ℝ) = max ((x : ℝ) - (w : ℝ)) 0 := by simp [hx]

/-- Evaluation of `inventoryStep` at zero inventory `x = 0` (restocking to `K`). -/
theorem inventoryStep_of_zero {K : ℝ} (hK : 0 ≤ K) {x : Set.Icc (0 : ℝ) K}
    (hx : (x : ℝ) = 0) (w : Set.Ici (0 : ℝ)) :
    ((inventoryStep hK x w : Set.Icc (0 : ℝ) K) : ℝ) = max (K - (w : ℝ)) 0 := by simp [hx]

/-- Joint Borel measurability of `(x, w) ↦ inventoryStep hK x w`. -/
theorem measurable_inventoryStep_uncurry {K : ℝ} (hK : 0 ≤ K) :
    Measurable (fun p : Set.Icc (0 : ℝ) K × Set.Ici (0 : ℝ) ↦ inventoryStep hK p.1 p.2) := by
  have hs : MeasurableSet {p : Set.Icc (0 : ℝ) K × Set.Ici (0 : ℝ) | (0 : ℝ) < (p.1 : ℝ)} :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).measurableSet
  have hf : Continuous (fun p : Set.Icc (0 : ℝ) K × Set.Ici (0 : ℝ) ↦
      (⟨max ((p.1 : ℝ) - (p.2 : ℝ)) 0, mem_Icc_inventory_pos hK p.1 p.2⟩ : Set.Icc (0 : ℝ) K)) :=
    (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).max continuous_const).subtype_mk _
  have hg : Continuous (fun p : Set.Icc (0 : ℝ) K × Set.Ici (0 : ℝ) ↦
      (⟨max (K - (p.2 : ℝ)) 0, mem_Icc_inventory_restock hK p.2⟩ : Set.Icc (0 : ℝ) K)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
      continuous_const).subtype_mk _
  exact Measurable.ite hs hf.measurable hg.measurable

/-- Borel measurability of `w ↦ inventoryStep hK x w` for fixed `x`. -/
theorem measurable_inventoryStep {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K) :
    Measurable (inventoryStep hK x) :=
  (measurable_inventoryStep_uncurry hK).comp measurable_prodMk_left

private lemma comap_Ici_apply (shock : Measure ℝ) (E : Set (Set.Ici (0 : ℝ))) :
    Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock E =
      shock ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) '' E) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply shock E

private lemma isFiniteMeasure_comap_Ici (shock : Measure ℝ) [IsFiniteMeasure shock] :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock) :=
  ⟨by rw [comap_Ici_apply]
      exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top shock Set.univ)⟩

private lemma isProbabilityMeasure_comap_Ici (shock : Measure ℝ) [IsProbabilityMeasure shock]
    (h_supp : shock (Set.Iio 0) = 0) :
    IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock) :=
  ⟨by rw [comap_Ici_apply, image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, ← compl_Iio]
      exact (prob_compl_eq_one_iff measurableSet_Iio).2 h_supp⟩

/-- Markov kernel on `Set.Icc (0 : ℝ) K` of the `(s, S)` inventory model induced by restricting
`shock : Measure ℝ` to `Set.Ici (0 : ℝ)` and pushing forward along `inventoryStep hK`. -/
def inventoryKernel {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ) :
    Kernel (Set.Icc (0 : ℝ) K) (Set.Icc (0 : ℝ) K) :=
  (Kernel.id ×ₖ Kernel.const (Set.Icc (0 : ℝ) K)
    (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock)).map
    (fun p ↦ inventoryStep hK p.1 p.2)

/-- Unfolding formula for `inventoryKernel`. -/
theorem inventoryKernel_def {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ) :
    inventoryKernel hK shock =
      (Kernel.id ×ₖ Kernel.const (Set.Icc (0 : ℝ) K)
        (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock)).map
        (fun p ↦ inventoryStep hK p.1 p.2) := by rfl

/-- When `shock` is a finite measure, `inventoryKernel hK shock x` is the pushforward of
`Measure.comap Subtype.val shock` along `inventoryStep hK x`. -/
theorem inventoryKernel_apply_eq_map {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsFiniteMeasure shock] (x : Set.Icc (0 : ℝ) K) :
    inventoryKernel hK shock x =
      (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock).map (inventoryStep hK x) := by
  let _ : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock) :=
    isFiniteMeasure_comap_Ici shock
  rw [inventoryKernel_def, Kernel.map_apply _ (measurable_inventoryStep_uncurry hK),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_inventoryStep_uncurry hK) measurable_prodMk_left]
  rfl

/-- Explicit transition-probability formula for `inventoryKernel` on measurable sets `B`:
`(inventoryKernel hK shock x) B = shock {w | ∃ hw : 0 ≤ w, inventoryStep hK x ⟨w, hw⟩ ∈ B}`. -/
theorem inventoryKernel_apply_measurableSet {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsFiniteMeasure shock] (x : Set.Icc (0 : ℝ) K) {B : Set (Set.Icc (0 : ℝ) K)}
    (hB : MeasurableSet B) :
    inventoryKernel hK shock x B =
      shock {w : ℝ | ∃ hw : 0 ≤ w, inventoryStep hK x ⟨w, hw⟩ ∈ B} := by
  rw [inventoryKernel_apply_eq_map hK shock x,
    Measure.map_apply (measurable_inventoryStep hK x) hB, comap_Ici_apply]
  congr 1
  ext w
  simp only [mem_image, mem_preimage, Subtype.exists, mem_Ici, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hu, hstep, hwu⟩ ↦ hwu ▸ ⟨hu, hstep⟩, fun ⟨hw, hstep⟩ ↦ ⟨w, hw, hstep, rfl⟩⟩

/-- When `shock` is a probability measure on `ℝ` supported on `[0, ∞)` (`shock (Set.Iio 0) = 0`),
`inventoryKernel hK shock` is a Markov kernel on `Set.Icc (0 : ℝ) K`. -/
theorem isMarkovKernel_inventoryKernel {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsProbabilityMeasure shock] (h_supp : shock (Set.Iio 0) = 0) :
    IsMarkovKernel (inventoryKernel hK shock) := by
  let _ : IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock) :=
    isProbabilityMeasure_comap_Ici shock h_supp
  rw [inventoryKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_inventoryStep_uncurry hK)

/-! ### Failure of Standard-Order Stochastic Monotonicity -/

/-- Because zero inventory triggers restocking to capacity `K`, the transition law of
`inventoryKernel` at `x = 0` coincides with the transition law at `x = K`. -/
theorem inventoryKernel_zero_eq_top {K : ℝ} (hK : 0 < K) (shock : Measure ℝ)
    [IsFiniteMeasure shock] :
    inventoryKernel hK.le shock ⟨0, le_rfl, hK.le⟩ =
      inventoryKernel hK.le shock ⟨K, hK.le, le_rfl⟩ := by
  rw [inventoryKernel_apply_eq_map, inventoryKernel_apply_eq_map]
  congr 1; funext w; ext
  simp [hK]

/-- Whenever `0 < K` and `shock` assigns positive probability to `[K / 2, K)`, `inventoryKernel`
is not stochastically monotone with respect to the standard order on `Set.Icc (0 : ℝ) K`. -/
theorem not_isStochasticallyMonotoneKernel_inventoryKernel {K : ℝ} (hK : 0 < K)
    (shock : Measure ℝ) [IsFiniteMeasure shock]
    (h_mid : 0 < shock (Set.Ico (K / 2) K)) :
    ¬ IsStochasticallyMonotoneKernel (inventoryKernel hK.le shock) := by
  intro hmono
  let x₀ : Set.Icc (0 : ℝ) K := ⟨0, le_rfl, hK.le⟩
  let x₁ : Set.Icc (0 : ℝ) K := ⟨K / 2, by linarith, by linarith⟩
  have hx₀₁ : x₀ ≤ x₁ := by change (0 : ℝ) ≤ K / 2; linarith
  let I : Set (Set.Icc (0 : ℝ) K) := Set.Ioi x₀
  have hI_meas : MeasurableSet I := isOpen_Ioi.measurableSet
  have hle := (hmono.isStochasticallyDominated hx₀₁).measure_upperSet_le hI_meas
    (IsUpperSet.Ioi x₀)
  have hx₀_eval : inventoryKernel hK.le shock x₀ I = shock (Set.Ico 0 K) := by
    rw [inventoryKernel_apply_measurableSet hK.le shock x₀ hI_meas]
    congr 1; ext w
    simp only [I, Set.mem_ofPred_eq, mem_Ioi, mem_Ico]
    change (∃ hw : 0 ≤ w, (0 : ℝ) < (inventoryStep hK.le x₀ ⟨w, hw⟩ : ℝ)) ↔ 0 ≤ w ∧ w < K
    refine ⟨fun ⟨hw, hpos⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hwK⟩ ↦ ⟨hw, ?_⟩⟩
    · rw [inventoryStep_of_zero hK.le rfl] at hpos
      by_contra hge
      linarith [max_eq_right (a := K - w) (b := 0) (by linarith)]
    · rw [inventoryStep_of_zero hK.le rfl]
      exact lt_max_of_lt_left (by linarith)
  have hx₁_eval : inventoryKernel hK.le shock x₁ I = shock (Set.Ico 0 (K / 2)) := by
    rw [inventoryKernel_apply_measurableSet hK.le shock x₁ hI_meas]
    congr 1; ext w
    simp only [I, Set.mem_ofPred_eq, mem_Ioi, mem_Ico]
    change (∃ hw : 0 ≤ w, (0 : ℝ) < (inventoryStep hK.le x₁ ⟨w, hw⟩ : ℝ)) ↔ 0 ≤ w ∧ w < K / 2
    have hx₁_pos : (0 : ℝ) < (x₁ : ℝ) := by change (0 : ℝ) < K / 2; linarith
    refine ⟨fun ⟨hw, hpos⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hwK⟩ ↦ ⟨hw, ?_⟩⟩
    · rw [inventoryStep_of_pos hK.le hx₁_pos] at hpos
      by_contra hge
      linarith [max_eq_right (a := (x₁ : ℝ) - w) (b := 0) (by change K / 2 - w ≤ 0; linarith)]
    · rw [inventoryStep_of_pos hK.le hx₁_pos]
      exact lt_max_of_lt_left (by change 0 < K / 2 - w; linarith)
  have hadd : shock (Set.Ico 0 K) = shock (Set.Ico 0 (K / 2)) + shock (Set.Ico (K / 2) K) := by
    rw [← Ico_union_Ico_eq_Ico (a := (0 : ℝ)) (b := K / 2) (c := K) (by linarith) (by linarith),
      measure_union Ico_disjoint_Ico_same measurableSet_Ico]
  rw [hx₀_eval, hx₁_eval, hadd] at hle
  have hzero : shock (Set.Ico (K / 2) K) ≤ 0 :=
    (ENNReal.add_le_add_iff_left (measure_ne_top shock _)).1 (by simpa only [add_zero] using hle)
  exact (not_lt_of_ge hzero) h_mid

/-! ### Common-Shock Coupling and Global Stability via `EqualityOrder` -/

/-- Whenever a demand shock satisfies `K ≤ w`, `inventoryStep hK x w` hits `0` regardless of the
current inventory `x ∈ [0, K]`. -/
theorem inventoryStep_eq_zero_of_le {K : ℝ} (hK : 0 ≤ K) (x : Set.Icc (0 : ℝ) K)
    {w : Set.Ici (0 : ℝ)} (hw : K ≤ (w : ℝ)) :
    inventoryStep hK x w = ⟨0, le_rfl, hK⟩ := by
  ext; rw [inventoryStep_coe]
  have hxK : (x : ℝ) ≤ K := x.2.2
  split_ifs <;> exact max_eq_right (by linarith)

/-- Common-shock coupling of `(inventoryKernel hK shock x, inventoryKernel hK shock y)` generated
by driving both states with the same nonnegative shock draw `w`. -/
def inventoryCommonShockCoupling {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    (x y : Set.Icc (0 : ℝ) K) :
    Measure (Set.Icc (0 : ℝ) K × Set.Icc (0 : ℝ) K) :=
  (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock).map
    (fun w ↦ (inventoryStep hK x w, inventoryStep hK y w))

/-- Unfolding formula for `inventoryCommonShockCoupling`. -/
theorem inventoryCommonShockCoupling_def {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    (x y : Set.Icc (0 : ℝ) K) :
    inventoryCommonShockCoupling hK shock x y =
      (Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) shock).map
        (fun w ↦ (inventoryStep hK x w, inventoryStep hK y w)) := by rfl

/-- `inventoryCommonShockCoupling hK shock x y` is a coupling of `inventoryKernel hK shock x` and
`inventoryKernel hK shock y` whose diagonal mass is at least `shock.real (Set.Ici K)`. -/
theorem isCoupling_inventoryCommonShockCoupling {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsFiniteMeasure shock] (x y : Set.Icc (0 : ℝ) K) :
    TauCeti.IsCoupling (inventoryCommonShockCoupling hK shock x y)
      (inventoryKernel hK shock x) (inventoryKernel hK shock y) ∧
      shock.real (Set.Ici K) ≤
        (inventoryCommonShockCoupling hK shock x y).real (Set.diagonal (Set.Icc (0 : ℝ) K)) := by
  have hm_pair : Measurable (fun w : Set.Ici (0 : ℝ) ↦
      (inventoryStep hK x w, inventoryStep hK y w)) :=
    (measurable_inventoryStep hK x).prodMk (measurable_inventoryStep hK y)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, inventoryCommonShockCoupling_def, Measure.map_map measurable_fst hm_pair,
      inventoryKernel_apply_eq_map hK shock x]; rfl
  · rw [Measure.snd, inventoryCommonShockCoupling_def, Measure.map_map measurable_snd hm_pair,
      inventoryKernel_apply_eq_map hK shock y]; rfl
  · rw [measureReal_def, measureReal_def, inventoryCommonShockCoupling_def,
      Measure.map_apply hm_pair isClosed_diagonal.measurableSet, comap_Ici_apply]
    refine ENNReal.toReal_mono (measure_ne_top shock _) (measure_mono fun w hw ↦ ?_)
    have hw0 : 0 ≤ w := hK.trans (mem_Ici.1 hw)
    refine ⟨⟨w, hw0⟩, ?_, rfl⟩
    change inventoryStep hK x ⟨w, hw0⟩ = inventoryStep hK y ⟨w, hw0⟩
    rw [inventoryStep_eq_zero_of_le hK x (mem_Ici.1 hw),
      inventoryStep_eq_zero_of_le hK y (mem_Ici.1 hw)]

/-- Common-shock classical affinity bound: for all `x, y ∈ [0, K]`,
`shock.real (Set.Ici K) ≤ affinity (inventoryKernel hK shock x) (inventoryKernel hK shock y)`. -/
theorem measureReal_Ici_le_affinity_inventoryKernel {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsProbabilityMeasure shock] (h_supp : shock (Set.Iio 0) = 0)
    (x y : Set.Icc (0 : ℝ) K) :
    shock.real (Set.Ici K) ≤
      affinity (inventoryKernel hK shock x) (inventoryKernel hK shock y) := by
  let _ : IsMarkovKernel (inventoryKernel hK shock) :=
    isMarkovKernel_inventoryKernel hK shock h_supp
  obtain ⟨hcpl, hdiag⟩ := isCoupling_inventoryCommonShockCoupling hK shock x y
  exact hdiag.trans ((affinity_eq_max_coupling_diagonal
    (inventoryKernel hK shock x) (inventoryKernel hK shock y)).2 _ hcpl)

/-- Transporting `inventoryKernel hK shock` to `EqualityOrder (Set.Icc (0 : ℝ) K)` yields ordered
ergodicity coefficient bounded below by `shock.real (Set.Ici K)`. -/
theorem measureReal_Ici_le_orderedErgodicityCoeff_equalityOrder_inventoryKernel
    {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ) [IsProbabilityMeasure shock]
    (h_supp : shock (Set.Iio 0) = 0) :
    shock.real (Set.Ici K) ≤
      orderedErgodicityCoeff (equalityOrderKernel (inventoryKernel hK shock)) := by
  let _ : IsMarkovKernel (inventoryKernel hK shock) :=
    isMarkovKernel_inventoryKernel hK shock h_supp
  rw [orderedErgodicityCoeff_equalityOrderKernel (inventoryKernel hK shock)]
  refine le_csInf ⟨_, ⟨((⟨0, le_rfl, hK⟩ : Set.Icc (0 : ℝ) K), ⟨0, le_rfl, hK⟩), rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact measureReal_Ici_le_affinity_inventoryKernel hK shock h_supp x y

/-- Global stability of the `(s, S)` inventory model via `EqualityOrder`: for any `K ≥ 0` and any
probability measure `shock` on `ℝ` supported on `[0, ∞)` with strictly positive upper tails
`∀ w, 0 < shock (Set.Ici w)`, `inventoryKernel hK shock` admits a unique stationary Borel
probability measure `π` on `Set.Icc (0 : ℝ) K`, and `(inventoryKernel hK shock ^ t) ∘ₘ μ`
converges geometrically to `π` in total variation at rate `(1 - shock.real (Set.Ici K)) ^ t`. -/
theorem exists_unique_stationary_inventoryKernel {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsProbabilityMeasure shock] (h_supp : shock (Set.Iio 0) = 0)
    (h_tail : ∀ w : ℝ, 0 < shock (Set.Ici w)) :
    0 < shock.real (Set.Ici K) ∧
      ∃ π : Measure (Set.Icc (0 : ℝ) K),
        IsProbabilityMeasure π ∧ (inventoryKernel hK shock).Invariant π ∧
        (∀ π' : Measure (Set.Icc (0 : ℝ) K),
          IsProbabilityMeasure π' → (inventoryKernel hK shock).Invariant π' → π' = π) ∧
        (∀ μ : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure μ → ∀ t : ℕ,
          MeasureTheory.tvDist (((inventoryKernel hK shock) ^ t) ∘ₘ μ) π ≤
            (1 - shock.real (Set.Ici K)) ^ t * MeasureTheory.tvDist μ π) ∧
        (∀ μ : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure μ →
          Tendsto (fun t : ℕ ↦
            MeasureTheory.tvDist (((inventoryKernel hK shock) ^ t) ∘ₘ μ) π)
            atTop (𝓝 0)) := by
  set P := inventoryKernel hK shock
  let _ : IsMarkovKernel P := isMarkovKernel_inventoryKernel hK shock h_supp
  have _ : Nonempty (Set.Icc (0 : ℝ) K) := ⟨⟨0, le_rfl, hK⟩⟩
  set κ := shock.real (Set.Ici K)
  have hκ_pos : 0 < κ := ENNReal.toReal_pos (h_tail K).ne' (measure_ne_top shock _)
  have hκ_le : κ ≤ orderedErgodicityCoeff (equalityOrderKernel P) :=
    measureReal_Ici_le_orderedErgodicityCoeff_equalityOrder_inventoryKernel hK shock h_supp
  have hσ_pos : 0 < orderedErgodicityCoeff (equalityOrderKernel P ^ 1) := by
    rw [pow_one]; exact hκ_pos.trans_le hκ_le
  obtain ⟨π_eq, hπ_eq_prob, hπ_eq_inv, hπ_eq_uniq, hgeom, htend⟩ :=
    exists_unique_stationary_and_geometric_totalOrderedVariation
      (isStochasticallyMonotoneKernel_equalityOrderKernel P) Nat.one_pos hσ_pos
  let _ : IsProbabilityMeasure π_eq := hπ_eq_prob
  let e := EqualityOrder.measurableEquiv (Set.Icc (0 : ℝ) K)
  let π : Measure (Set.Icc (0 : ℝ) K) := π_eq.map e
  let hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable π_eq e.measurable
  have hπ_map_symm : π.map e.symm = π_eq := by
    dsimp [π]; rw [Measure.map_map e.symm.measurable e.measurable]; simp [Function.comp_def]
  have hmap_symm_inj : ∀ {ν₁ ν₂ : Measure (Set.Icc (0 : ℝ) K)},
      ν₁.map e.symm = ν₂.map e.symm → ν₁ = ν₂ := fun h ↦ by
    simpa [Measure.map_map e.measurable e.symm.measurable, Function.comp_def] using
      congrArg (fun m ↦ m.map e) h
  have hπ_inv : P.Invariant π := hmap_symm_inj <| by
    rw [← equalityOrderKernel_comp_map, hπ_map_symm]; exact hπ_eq_inv
  refine ⟨hκ_pos, π, hπ_prob, hπ_inv, fun π' hπ'_prob hπ'_inv ↦ ?_,
    fun μ hμ_prob t ↦ ?_, fun μ hμ_prob ↦ ?_⟩
  · let _ : IsProbabilityMeasure π' := hπ'_prob
    have hπ'_symm_inv : (equalityOrderKernel P).Invariant (π'.map e.symm) := by
      change equalityOrderKernel P ∘ₘ π'.map e.symm = π'.map e.symm
      rw [equalityOrderKernel_comp_map, hπ'_inv]
    exact hmap_symm_inj ((hπ_eq_uniq (π'.map e.symm)
      (isProbabilityMeasure_map_of_measurable π' e.symm.measurable) hπ'_symm_inv).trans
      hπ_map_symm.symm)
  · let _ : IsProbabilityMeasure μ := hμ_prob
    let hμ_symm_prob : IsProbabilityMeasure (μ.map e.symm) :=
      isProbabilityMeasure_map_of_measurable μ e.symm.measurable
    have hrate := hgeom (μ.map e.symm) hμ_symm_prob t
    rw [pow_one, Nat.div_one, equalityOrderKernel_pow_comp_map, ← hπ_map_symm,
      totalOrderedVariation_map_equalityOrder, totalOrderedVariation_map_equalityOrder] at hrate
    have hpow_le : (1 - orderedErgodicityCoeff (equalityOrderKernel P)) ^ t ≤ (1 - κ) ^ t :=
      pow_le_pow_left₀ (sub_nonneg.2 (orderedErgodicityCoeff_le_one (equalityOrderKernel P)))
        (by linarith) t
    exact hrate.trans (mul_le_mul_of_nonneg_right hpow_le tvDist_nonneg)
  · let _ : IsProbabilityMeasure μ := hμ_prob
    refine (htend (μ.map e.symm) (isProbabilityMeasure_map_of_measurable μ
      e.symm.measurable)).congr fun t ↦ ?_
    rw [equalityOrderKernel_pow_comp_map, ← hπ_map_symm,
      totalOrderedVariation_map_equalityOrder]

/-- Uniform ergodicity of the `(s, S)` inventory Markov chain (`tov4.tex` line 301):
`sup_x tvDist (((inventoryKernel hK shock) ^ t) x) π ≤ 2 * (1 - shock.real (Set.Ici K)) ^ t`,
converging uniformly to `0` as `t → ∞`. -/
theorem uniform_ergodicity_inventoryKernel {K : ℝ} (hK : 0 ≤ K) (shock : Measure ℝ)
    [IsProbabilityMeasure shock] (h_supp : shock (Set.Iio 0) = 0)
    (h_tail : ∀ w : ℝ, 0 < shock (Set.Ici w)) :
    ∃ π : Measure (Set.Icc (0 : ℝ) K),
      IsProbabilityMeasure π ∧ (inventoryKernel hK shock).Invariant π ∧
      (∀ π' : Measure (Set.Icc (0 : ℝ) K),
        IsProbabilityMeasure π' → (inventoryKernel hK shock).Invariant π' → π' = π) ∧
      (∀ t : ℕ,
        sSup (Set.range fun x : Set.Icc (0 : ℝ) K ↦
          MeasureTheory.tvDist (((inventoryKernel hK shock) ^ t : Kernel _ _) x) π) ≤
          2 * (1 - shock.real (Set.Ici K)) ^ t) ∧
      Tendsto (fun t : ℕ ↦
        sSup (Set.range fun x : Set.Icc (0 : ℝ) K ↦
          MeasureTheory.tvDist (((inventoryKernel hK shock) ^ t : Kernel _ _) x) π))
        atTop (𝓝 0) := by
  set P := inventoryKernel hK shock
  let _ : IsMarkovKernel P := isMarkovKernel_inventoryKernel hK shock h_supp
  let x₀ : Set.Icc (0 : ℝ) K := ⟨0, le_rfl, hK⟩
  obtain ⟨_, π, hπ_prob, hπ_inv, hπ_uniq, hgeom, -⟩ :=
    exists_unique_stationary_inventoryKernel hK shock h_supp h_tail
  let _ : IsProbabilityMeasure π := hπ_prob
  have hκ_le : shock.real (Set.Ici K) ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := shock) (subset_univ (Set.Ici K))
  have h1_nn : 0 ≤ 1 - shock.real (Set.Ici K) := sub_nonneg.2 hκ_le
  have h1_lt : 1 - shock.real (Set.Ici K) < 1 := by
    linarith [ENNReal.toReal_pos (h_tail K).ne' (measure_ne_top shock _)]
  have hpoint : ∀ (t : ℕ) (x : Set.Icc (0 : ℝ) K),
      MeasureTheory.tvDist ((P ^ t : Kernel _ _) x) π ≤
        2 * (1 - shock.real (Set.Ici K)) ^ t := fun t x ↦ by
    have hrate := hgeom (Measure.dirac x) inferInstance t
    rw [comp_dirac_apply_eq] at hrate
    have htv2 : MeasureTheory.tvDist (Measure.dirac x) π ≤ 2 := by
      rw [tvDist_eq_two_mul_one_sub_affinity (Measure.dirac x) π]
      linarith [(affinity_nonneg_and_le_min (Measure.dirac x) π).1]
    calc MeasureTheory.tvDist ((P ^ t : Kernel _ _) x) π
        ≤ (1 - shock.real (Set.Ici K)) ^ t * MeasureTheory.tvDist (Measure.dirac x) π := hrate
      _ ≤ (1 - shock.real (Set.Ici K)) ^ t * 2 :=
          mul_le_mul_of_nonneg_left htv2 (pow_nonneg h1_nn t)
      _ = 2 * (1 - shock.real (Set.Ici K)) ^ t := mul_comm _ 2
  have hsup : ∀ t : ℕ,
      sSup (Set.range fun x : Set.Icc (0 : ℝ) K ↦
        MeasureTheory.tvDist ((P ^ t : Kernel _ _) x) π) ≤
        2 * (1 - shock.real (Set.Ici K)) ^ t := fun t ↦ by
    refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hpoint t x
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hsup, ?_⟩
  have hg : Tendsto (fun t : ℕ ↦ 2 * (1 - shock.real (Set.Ici K)) ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one h1_nn h1_lt).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun t ↦ ?_) hsup
  have hbdd : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) K ↦
      MeasureTheory.tvDist ((P ^ t : Kernel _ _) x) π) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hpoint t x⟩
  exact MeasureTheory.tvDist_nonneg.trans (le_csSup hbdd ⟨x₀, rfl⟩)

/-! ### Concrete Log-Normal Demand Shock Instantiation (`ln W_t ~ N(0, 1)`) -/

/-- Every log-normal distribution `TauCeti.Probability.logNormalMeasure m v` assigns probability
`0` to `(-∞, 0)`. -/
theorem logNormalMeasure_Iio_zero (m : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.logNormalMeasure m v (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.logNormalMeasure_Iic_zero m v)

/-- For any non-degenerate log-normal distribution (`v ≠ 0`) and any `a < b` with `0 ≤ a`, the
interval `[a, b)` has strictly positive probability. -/
theorem logNormalMeasure_Ico_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < TauCeti.Probability.logNormalMeasure m v (Set.Ico a b) := by
  let z : ℝ := (a + b) / 2
  have hz_mem_supp : z ∈ (TauCeti.Probability.logNormalMeasure m v).support := by
    rw [TauCeti.Probability.support_logNormalMeasure m hv, mem_Ici]; dsimp [z]; linarith
  have hz_open : z ∈ Set.Ioo a b := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hfreq := (Measure.mem_support_iff.1 hz_mem_supp).and_eventually
    (Filter.Eventually.smallSets (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz_open)
      fun _ hx ↦ hx))
  obtain ⟨U, hU_pos, hU_sub⟩ := hfreq.exists
  exact hU_pos.trans_le (measure_mono fun x hx ↦ Set.Ioo_subset_Ico_self (hU_sub x hx))

/-- Every non-degenerate log-normal distribution (`v ≠ 0`) has strictly positive upper tails
`0 < logNormalMeasure m v (Set.Ici w)` for all `w : ℝ`. -/
theorem logNormalMeasure_Ici_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (w : ℝ) :
    0 < TauCeti.Probability.logNormalMeasure m v (Set.Ici w) := by
  have hpos := logNormalMeasure_Ico_pos m hv (le_max_right w 0) (lt_add_one (max w 0))
  exact hpos.trans_le (measure_mono fun x hx ↦ (le_max_left w 0).trans hx.1)

/-- For standard log-normal demand shocks and any `K > 0`, the inventory Markov kernel fails to be
stochastically monotone for the standard order on `[0, K]`. -/
theorem not_isStochasticallyMonotoneKernel_inventoryKernel_logNormal {K : ℝ} (hK : 0 < K) :
    ¬ IsStochasticallyMonotoneKernel
      (inventoryKernel hK.le (TauCeti.Probability.logNormalMeasure 0 1)) :=
  not_isStochasticallyMonotoneKernel_inventoryKernel hK _
    (logNormalMeasure_Ico_pos 0 one_ne_zero (by linarith) (by linarith))

/-- Unconditional stability of the `(s, S)` inventory model with standard log-normal demand shocks
`TauCeti.Probability.logNormalMeasure 0 1` on `Set.Icc (0 : ℝ) K` for any `K ≥ 0`. -/
theorem exists_unique_stationary_inventoryKernel_logNormal {K : ℝ} (hK : 0 ≤ K) :
    0 < (TauCeti.Probability.logNormalMeasure 0 1).real (Set.Ici K) ∧
      ∃ π : Measure (Set.Icc (0 : ℝ) K),
        IsProbabilityMeasure π ∧
        (inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)).Invariant π ∧
        (∀ π' : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure π' →
          (inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)).Invariant π' →
          π' = π) ∧
        (∀ μ : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure μ → ∀ t : ℕ,
          MeasureTheory.tvDist
            (((inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)) ^ t) ∘ₘ μ) π ≤
            (1 - (TauCeti.Probability.logNormalMeasure 0 1).real (Set.Ici K)) ^ t *
              MeasureTheory.tvDist μ π) ∧
        (∀ μ : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure μ →
          Tendsto (fun t : ℕ ↦
            MeasureTheory.tvDist
              (((inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)) ^ t) ∘ₘ μ) π)
            atTop (𝓝 0)) :=
  exists_unique_stationary_inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)
    (logNormalMeasure_Iio_zero 0 1) (logNormalMeasure_Ici_pos 0 one_ne_zero)

/-- Uniform ergodicity of the `(s, S)` inventory model with standard log-normal demand shocks
`TauCeti.Probability.logNormalMeasure 0 1` on `Set.Icc (0 : ℝ) K` (`K ≥ 0`). -/
theorem uniform_ergodicity_inventoryKernel_logNormal {K : ℝ} (hK : 0 ≤ K) :
    ∃ π : Measure (Set.Icc (0 : ℝ) K),
      IsProbabilityMeasure π ∧
      (inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)).Invariant π ∧
      (∀ π' : Measure (Set.Icc (0 : ℝ) K), IsProbabilityMeasure π' →
        (inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)).Invariant π' →
        π' = π) ∧
      (∀ t : ℕ,
        sSup (Set.range fun x : Set.Icc (0 : ℝ) K ↦ MeasureTheory.tvDist
          (((inventoryKernel hK
            (TauCeti.Probability.logNormalMeasure 0 1)) ^ t : Kernel _ _) x) π) ≤
          2 * (1 - (TauCeti.Probability.logNormalMeasure 0 1).real (Set.Ici K)) ^ t) ∧
      Tendsto (fun t : ℕ ↦
        sSup (Set.range fun x : Set.Icc (0 : ℝ) K ↦ MeasureTheory.tvDist
          (((inventoryKernel hK
            (TauCeti.Probability.logNormalMeasure 0 1)) ^ t : Kernel _ _) x) π))
        atTop (𝓝 0) :=
  uniform_ergodicity_inventoryKernel hK (TauCeti.Probability.logNormalMeasure 0 1)
    (logNormalMeasure_Iio_zero 0 1) (logNormalMeasure_Ici_pos 0 one_ne_zero)

/-- Joint concrete instantiation at capacity `K = 100`: the standard log-normal inventory Markov
kernel on `Set.Icc (0 : ℝ) 100` is a Markov kernel whose zero-inventory transition law equals its
full-capacity transition law, fails standard-order stochastic monotonicity, and admits a unique
stationary Borel probability measure with geometric total-variation convergence. -/
theorem inventoryKernel_logNormal_hundred_summary :
    let hK : (0 : ℝ) ≤ 100 := by norm_num
    let shock := TauCeti.Probability.logNormalMeasure 0 1
    IsMarkovKernel (inventoryKernel hK shock) ∧
      inventoryKernel hK shock ⟨0, le_rfl, hK⟩ = inventoryKernel hK shock ⟨100, hK, le_rfl⟩ ∧
      ¬ IsStochasticallyMonotoneKernel (inventoryKernel hK shock) ∧
      0 < shock.real (Set.Ici (100 : ℝ)) ∧
      ∃ π : Measure (Set.Icc (0 : ℝ) 100),
        IsProbabilityMeasure π ∧ (inventoryKernel hK shock).Invariant π ∧
        (∀ π' : Measure (Set.Icc (0 : ℝ) 100),
          IsProbabilityMeasure π' → (inventoryKernel hK shock).Invariant π' → π' = π) ∧
        (∀ μ : Measure (Set.Icc (0 : ℝ) 100), IsProbabilityMeasure μ → ∀ t : ℕ,
          MeasureTheory.tvDist (((inventoryKernel hK shock) ^ t) ∘ₘ μ) π ≤
            (1 - shock.real (Set.Ici (100 : ℝ))) ^ t * MeasureTheory.tvDist μ π) := by
  dsimp only
  have hK_pos : (0 : ℝ) < 100 := by norm_num
  obtain ⟨hκ, π, hπ_prob, hπ_inv, hπ_uniq, hgeom, -⟩ :=
    exists_unique_stationary_inventoryKernel_logNormal hK_pos.le
  exact ⟨isMarkovKernel_inventoryKernel hK_pos.le _ (logNormalMeasure_Iio_zero 0 1),
    inventoryKernel_zero_eq_top hK_pos _,
    not_isStochasticallyMonotoneKernel_inventoryKernel_logNormal hK_pos,
    hκ, π, hπ_prob, hπ_inv, hπ_uniq, hgeom⟩

end InventoryModel

end Papers.arxiv_2410_00472
