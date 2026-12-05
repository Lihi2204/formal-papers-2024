module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2408_08646.Basic
public import Papers.arxiv_2408_08646.Reversibility
public import Papers.arxiv_2408_08646.SeshadriWesolowski
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance

/-!
# The Skorokhod and Rosenblatt Representations

This module formalizes Section 5 of Mauro Piccioni and Jacek Wesołowski,
*Reversible Markov kernels and involutions on product spaces* (`arXiv:2408.08646`):

1. **Uniform law on `(0, 1)` and extended open intervals `(a, b) ⊆ ℝ`**:
   `unitLebesgue` defines Lebesgue probability measure restricted to `UnitIoo`, and `OpenIvl a b`
   models any nonempty open interval `(a, b)` with extended endpoints `a < b : EReal` (covering
   bounded intervals, half-lines, and `ℝ = (⊥, ⊤)`), proved open, measurable, nonempty, and
   standard Borel (`standardBorelSpace_openIvl`).
2. **Skorokhod representation and involutive augmentation**:
   For a Markov kernel `K : Kernel (OpenIvl a b) (OpenIvl a b)` whose pushforward cumulative
   distribution functions `kernelCdf K x y := cdf ((K x).map Subtype.val) y` are continuous and
   strictly increasing on `OpenIvl a b`, `skF K` applies the lower quantile `genInvCdf` to represent
   `K` as `randFunKernel (skF K) (measurable_skF K) unitLebesgue = K`. We verify
   `accessibleSet (skF K) = Set.univ`, `uniqueAccessibleSet (skF K) = Set.univ`,
   `uniqueRegion (skF K) = Set.univ`, the explicit involutive augmentation
   `augmentationFun (skF K) (x, u) = kernelCdf K (skF K (x, u)) x`, Borel measurability of both
   `skF K` and `augmentationFun (skF K)`, product-measure invariance `map_augmentationMap_skF_eq`,
   and independence `skorokhod_augmentation_laws` under `K.IsReversible μ`.
3. **Rosenblatt conditional CDF identification**:
   Using `ProbabilityTheory.condDistrib`, `rosenblattCdf X Y P y x` defines the conditional
   distribution function `Pr(X ≤ x | Y = y)`. When `K` is `μ`-reversible, `X ~ μ`,
   `U ~ unitLebesgue` with `X ⟂ᵢ[P] U`, and `Y = skF K (X, U)`, `(X, Y)` and `(Y, X)` are
   identically distributed, `condDistrib X Y P =ᵐ[μ] K`, and `rosenblattCdf X Y P (Y ω) (X ω).1`
   agrees almost surely with `augmentationFun (skF K) (X ω, U ω)`, yielding independence of `Y`
   and the Rosenblatt transform.
4. **Gaussian AR(1) kernel on `ℝ`**:
   For `|β| < 1` and `σ > 0`, `gaussK β σ` sends `x ↦ gaussianReal (β * x) σ²` with stationary
   reversible law `gaussMu β σ = gaussianReal 0 (σ² / (1 - β²))`. We verify the explicit involution
   `gaussH β σ (x, u) = (β * x + σ * Φ⁻¹(u), Φ((1 - β²) * x / σ - β * Φ⁻¹(u)))`, compute the
   covariance identity `cov_gauss_ar1_eq_zero`, deduce product-measure preservation `map_gaussH_eq`,
   prove reversibility `isReversible_gaussK`, and bridge `gaussF` and `gaussG` to `skF` and
   `augmentationFun` via `openIvlUnivEquiv : OpenIvl ⊥ ⊤ ≃ᵐ ℝ`.

## Main declarations

* `Papers.arxiv_2408_08646.unitLebesgue`, `Papers.arxiv_2408_08646.OpenIvl`,
  `Papers.arxiv_2408_08646.standardBorelSpace_openIvl`,
  `Papers.arxiv_2408_08646.openIvlUnivEquiv`: uniform driving measure and open-interval state
  space.
* `Papers.arxiv_2408_08646.kernelCdf`, `Papers.arxiv_2408_08646.skF`,
  `Papers.arxiv_2408_08646.coe_augmentationFun_skF`,
  `Papers.arxiv_2408_08646.involutive_augmentationMap_skF`,
  `Papers.arxiv_2408_08646.randFunKernel_skF_eq`,
  `Papers.arxiv_2408_08646.map_augmentationMap_skF_eq`,
  `Papers.arxiv_2408_08646.skorokhod_augmentation_laws`: Skorokhod random-function
  representation and involutive augmentation theorems.
* `Papers.arxiv_2408_08646.rosenblattCdf`,
  `Papers.arxiv_2408_08646.condDistrib_skF_ae_eq`,
  `Papers.arxiv_2408_08646.rosenblattCdf_ae_eq`,
  `Papers.arxiv_2408_08646.rosenblattCdf_skF_ae_eq`,
  `Papers.arxiv_2408_08646.rosenblattCdf_skF_law_and_indep`: Rosenblatt conditional CDF
  identification and independence.
* `Papers.arxiv_2408_08646.gaussK`, `Papers.arxiv_2408_08646.gaussMu`,
  `Papers.arxiv_2408_08646.gaussF`, `Papers.arxiv_2408_08646.gaussG`,
  `Papers.arxiv_2408_08646.gaussH`, `Papers.arxiv_2408_08646.involutive_gaussH`,
  `Papers.arxiv_2408_08646.cov_gauss_ar1_eq_zero`,
  `Papers.arxiv_2408_08646.map_gaussH_eq`, `Papers.arxiv_2408_08646.isReversible_gaussK`,
  `Papers.arxiv_2408_08646.coe_skF_gaussKOpenIvl`,
  `Papers.arxiv_2408_08646.augmentationFun_skF_gaussKOpenIvl`: Gaussian AR(1) kernel,
  covariance-based IP invariance, reversibility, and Skorokhod–Rosenblatt bridge.

## Source correspondence

* Section 5: `unitLebesgue`, `OpenIvl`, `kernelCdf`, `skF`, `coe_augmentationFun_skF`,
  `involutive_augmentationMap_skF`, `measurable_skF`, `measurable_augmentationFun_skF`,
  `randFunKernel_skF_eq`, `map_augmentationMap_skF_eq`, `skorokhod_augmentation_laws`,
  `rosenblattCdf`, `condDistrib_skF_ae_eq`, `rosenblattCdf_ae_eq`, `rosenblattCdf_skF_ae_eq`,
  `rosenblattCdf_skF_law_and_indep`.
* Section 5, Gaussian AR(1) example: `gaussK`, `gaussMu`, `gaussF`, `gaussG`, `gaussH`,
  `involutive_gaussH`, `randFunKernel_gaussF_eq`, `cov_gauss_ar1_eq_zero`, `map_gaussH_eq`,
  `isReversible_gaussK`, `coe_skF_gaussKOpenIvl`, `augmentationFun_skF_gaussKOpenIvl`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2408_08646

/-! ### Uniform law on `(0, 1)` and extended open intervals `(a, b) ⊆ ℝ` -/

section UniformAndOpenIvl

/-- Uniform Lebesgue probability measure on the open unit interval `UnitIoo`. -/
noncomputable def unitLebesgue : Measure UnitIoo :=
  Measure.comap Subtype.val (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Definitional expansion of `unitLebesgue`. -/
theorem unitLebesgue_def :
    unitLebesgue = Measure.comap Subtype.val (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  rfl

/-- Pushing `unitLebesgue` forward along `Subtype.val` recovers Lebesgue measure restricted to
`Set.Ioo (0 : ℝ) 1`. -/
@[simp]
theorem map_coe_unitLebesgue :
    unitLebesgue.map Subtype.val = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [unitLebesgue_def, map_comap_subtype_coe measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]

/-- `unitLebesgue` is a probability measure on `UnitIoo`. -/
instance isProbabilityMeasure_unitLebesgue : IsProbabilityMeasure unitLebesgue where
  measure_univ := by
    have hpre : (Subtype.val : UnitIoo → ℝ) ⁻¹' Set.univ = Set.univ := Set.preimage_univ
    rw [← hpre, ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      map_coe_unitLebesgue, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Singletons have measure zero under `unitLebesgue`. -/
instance nullSingletonClass_unitLebesgue : NullSingletonClass unitLebesgue where
  measure_singleton u := by
    have hpre : (Subtype.val : UnitIoo → ℝ) ⁻¹' {(u : ℝ)} = {u} := by
      ext v
      simp [Subtype.ext_iff]
    rw [← hpre, ← Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
      map_coe_unitLebesgue, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)

/-- Real sublevel probabilities of `unitLebesgue`. -/
theorem unitLebesgue_real_le (t : ℝ) :
    unitLebesgue.real {u : UnitIoo | (u : ℝ) ≤ t} = max 0 (min t 1) := by
  have hpre : {u : UnitIoo | (u : ℝ) ≤ t} = (Subtype.val : UnitIoo → ℝ) ⁻¹' Set.Iic t := rfl
  rw [hpre, ← map_measureReal_apply measurable_subtype_coe measurableSet_Iic,
    map_coe_unitLebesgue, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hemp : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hxt hx0 _
      linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le ht0)]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · have hIoc : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩,
          fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans_lt ht1⟩⟩
      rw [hIoc, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0.le,
        min_eq_left ht1.le, max_eq_right ht0.le]
    · have hIoo : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨_, hx1⟩
        exact hx1.le.trans ht1
      rw [hIoo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
        min_eq_right ht1, max_eq_right zero_le_one]

/-- On `(0, 1)`, `unitLebesgue.real {u | (u : ℝ) ≤ t} = t`. -/
theorem unitLebesgue_real_le_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    unitLebesgue.real {u : UnitIoo | (u : ℝ) ≤ t} = t := by
  rw [unitLebesgue_real_le, min_eq_left ht.2.le, max_eq_right ht.1.le]

/-- Cumulative distribution function of `unitLebesgue.map Subtype.val`. -/
theorem cdf_map_coe_unitLebesgue (t : ℝ) :
    ProbabilityTheory.cdf (unitLebesgue.map Subtype.val) t = max 0 (min t 1) := by
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
  exact unitLebesgue_real_le t

/-- If `U` has law `unitLebesgue` under `P`, then `(U · : ℝ)` is uniform on `Set.Ioo (0 : ℝ) 1`
in the sense of `MeasureTheory.pdf.IsUniform`. -/
theorem isUniform_of_hasLaw_unitLebesgue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → UnitIoo} (hU : HasLaw U unitLebesgue P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ (U ω : ℝ)) (Set.Ioo (0 : ℝ) 1) P volume := by
  refine ⟨measurable_subtype_coe.aemeasurable.comp_aemeasurable hU.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (U ω : ℝ)) = Subtype.val ∘ U := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable
      hU.aemeasurable, hU.map_eq, map_coe_unitLebesgue, ProbabilityTheory.cond,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- `UnitIoo` is a standard Borel space. -/
theorem standardBorelSpace_unitIoo : StandardBorelSpace UnitIoo :=
  measurableSet_Ioo.standardBorel

/-- Open interval `(a, b) ⊆ ℝ` with extended real endpoints `a, b : EReal`. -/
abbrev OpenIvl (a b : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

/-- Definitional expansion of `OpenIvl`. -/
theorem openIvl_def (a b : EReal) :
    OpenIvl a b = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} :=
  rfl

/-- Membership characterization for `OpenIvl a b`. -/
theorem mem_openIvl_iff (a b : EReal) (x : ℝ) :
    x ∈ OpenIvl a b ↔ a < (x : EReal) ∧ (x : EReal) < b :=
  Iff.rfl

/-- For finite endpoints `a₀, b₀ : ℝ`, `OpenIvl a₀ b₀` equals `Set.Ioo a₀ b₀`. -/
theorem openIvl_coe_coe (a₀ b₀ : ℝ) : OpenIvl (a₀ : EReal) (b₀ : EReal) = Set.Ioo a₀ b₀ := by
  ext x
  simp [EReal.coe_lt_coe_iff]

/-- For endpoints `(⊥, ⊤)`, `OpenIvl ⊥ ⊤` is all of `ℝ`. -/
@[simp]
theorem openIvl_bot_top : OpenIvl (⊥ : EReal) (⊤ : EReal) = Set.univ := by
  ext x
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- For endpoints `(a₀, ⊤)`, `OpenIvl a₀ ⊤` equals `Set.Ioi a₀`. -/
theorem openIvl_coe_top (a₀ : ℝ) : OpenIvl (a₀ : EReal) (⊤ : EReal) = Set.Ioi a₀ := by
  ext x
  simp [EReal.coe_lt_coe_iff, EReal.coe_lt_top]

/-- For endpoints `(⊥, b₀)`, `OpenIvl ⊥ b₀` equals `Set.Iio b₀`. -/
theorem openIvl_bot_coe (b₀ : ℝ) : OpenIvl (⊥ : EReal) (b₀ : EReal) = Set.Iio b₀ := by
  ext x
  simp [EReal.bot_lt_coe, EReal.coe_lt_coe_iff]

/-- Every `OpenIvl a b` is an open subset of `ℝ`. -/
theorem isOpen_openIvl (a b : EReal) : IsOpen (OpenIvl a b) := by
  change IsOpen (Real.toEReal ⁻¹' Set.Ioo a b)
  exact isOpen_Ioo.preimage continuous_coe_real_ereal

/-- Every `OpenIvl a b` is Borel measurable in `ℝ`. -/
theorem measurableSet_openIvl (a b : EReal) : MeasurableSet (OpenIvl a b) :=
  (isOpen_openIvl a b).measurableSet

/-- Every `OpenIvl a b` is order-connected. -/
theorem ordConnected_openIvl (a b : EReal) : (OpenIvl a b).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hz.1),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2⟩

/-- `OpenIvl a b` is nonempty if and only if `a < b`. -/
theorem openIvl_nonempty_iff {a b : EReal} : (OpenIvl a b).Nonempty ↔ a < b := by
  simpa only [Set.Nonempty, mem_openIvl_iff] using EReal.lt_iff_exists_real_btwn.symm

/-- When `a < b`, the subtype `OpenIvl a b` is nonempty. -/
theorem nonempty_openIvl {a b : EReal} (hab : a < b) : Nonempty (OpenIvl a b) :=
  (openIvl_nonempty_iff.mpr hab).to_subtype

/-- Every subtype `OpenIvl a b` is a standard Borel space. -/
instance standardBorelSpace_openIvl (a b : EReal) : StandardBorelSpace (OpenIvl a b) :=
  (measurableSet_openIvl a b).standardBorel

/-- Canonical measurable equivalence identifying `OpenIvl ⊥ ⊤` with `ℝ`. -/
def openIvlUnivEquiv : OpenIvl (⊥ : EReal) (⊤ : EReal) ≃ᵐ ℝ where
  toFun := Subtype.val
  invFun x := ⟨x, EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_subtype_coe
  measurable_invFun := measurable_id.subtype_mk

/-- Forward evaluation of `openIvlUnivEquiv`. -/
@[simp]
theorem openIvlUnivEquiv_apply (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) :
    openIvlUnivEquiv x = (x : ℝ) :=
  rfl

/-- Inverse evaluation of `openIvlUnivEquiv`. -/
@[simp]
theorem openIvlUnivEquiv_symm_apply (x : ℝ) :
    (openIvlUnivEquiv.symm x : ℝ) = x :=
  rfl

/-- Left inverse identity for `openIvlUnivEquiv` at `(x : ℝ)`. -/
@[simp]
theorem openIvlUnivEquiv_symm_coe (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) :
    openIvlUnivEquiv.symm (x : ℝ) = x :=
  rfl

end UniformAndOpenIvl

/-! ### Skorokhod representation and involutive augmentation -/

section Skorokhod

variable {a b : EReal}

/-- Pushforward cumulative distribution function `F_x(y) = K(x, (-∞, y])` of a transition kernel
`K : Kernel (OpenIvl a b) (OpenIvl a b)`. -/
noncomputable def kernelCdf (K : Kernel (OpenIvl a b) (OpenIvl a b)) (x : OpenIvl a b)
    (y : ℝ) : ℝ :=
  ProbabilityTheory.cdf ((K x).map Subtype.val) y

/-- Definitional expansion of `kernelCdf`. -/
theorem kernelCdf_def (K : Kernel (OpenIvl a b) (OpenIvl a b)) (x : OpenIvl a b) (y : ℝ) :
    kernelCdf K x y = ProbabilityTheory.cdf ((K x).map Subtype.val) y :=
  rfl

/-- Function-level unfolding of `kernelCdf K x`. -/
theorem kernelCdf_apply (K : Kernel (OpenIvl a b) (OpenIvl a b)) (x : OpenIvl a b) :
    kernelCdf K x = fun y ↦ ProbabilityTheory.cdf ((K x).map Subtype.val) y :=
  rfl

/-- For every `x : OpenIvl a b`, `kernelCdf K x` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_kernelCdf (K : Kernel (OpenIvl a b) (OpenIvl a b)) (x : OpenIvl a b) :
    ProbabilityTheory.IsCdf (kernelCdf K x) :=
  ProbabilityTheory.isCdf_cdf _

/-- At any `y : ℝ` with `(y : EReal) ≤ a`, `kernelCdf K x y = 0`. -/
theorem kernelCdf_eq_zero_of_le (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (x : OpenIvl a b) {y : ℝ} (hy : (y : EReal) ≤ a) :
    kernelCdf K x y = 0 := by
  have hpre : (Subtype.val : OpenIvl a b → ℝ) ⁻¹' Set.Iic y = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hy z.2.1)
  rw [kernelCdf_def, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic, hpre, measureReal_empty]

/-- At a finite left endpoint `a = (a₀ : ℝ)`, `kernelCdf K x a₀ = 0`. -/
theorem kernelCdf_coe_left (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {a₀ : ℝ} (ha : a = (a₀ : EReal)) (x : OpenIvl a b) :
    kernelCdf K x a₀ = 0 :=
  kernelCdf_eq_zero_of_le K x ha.ge

/-- At any `y : ℝ` with `b ≤ (y : EReal)`, `kernelCdf K x y = 1`. -/
theorem kernelCdf_eq_one_of_le (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (x : OpenIvl a b) {y : ℝ} (hy : b ≤ (y : EReal)) :
    kernelCdf K x y = 1 := by
  have hpre : (Subtype.val : OpenIvl a b → ℝ) ⁻¹' Set.Iic y = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact EReal.coe_le_coe_iff.mp (le_trans z.2.2.le hy)
  rw [kernelCdf_def, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic, hpre, probReal_univ]

/-- At a finite right endpoint `b = (b₀ : ℝ)`, the left limit of `kernelCdf K x` at `b₀` is `1`. -/
theorem leftLim_kernelCdf_coe_right (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {b₀ : ℝ} (hb : b = (b₀ : EReal)) (x : OpenIvl a b) :
    Function.leftLim (kernelCdf K x) b₀ = 1 := by
  have hpre : (Subtype.val : OpenIvl a b → ℝ) ⁻¹' Set.Iio b₀ = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
    exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le z.2.2 hb.le)
  rw [kernelCdf_apply, Measure.leftLim_cdf,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iio, hpre, probReal_univ]

/-- `kernelCdf K x` tends to `1` at `+∞`. -/
theorem tendsto_kernelCdf_atTop (K : Kernel (OpenIvl a b) (OpenIvl a b)) (x : OpenIvl a b) :
    Tendsto (kernelCdf K x) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- Continuity of `kernelCdf K x` on `OpenIvl a b` implies global continuity on `ℝ`. -/
theorem continuous_kernelCdf (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (x : OpenIvl a b) : Continuous (kernelCdf K x) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ OpenIvl a b
  · exact (hF_cont x).continuousAt ((isOpen_openIvl a b).mem_nhds hy)
  · rw [kernelCdf_apply, Measure.continuousAt_cdf_iff,
      Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
    have hpre : (Subtype.val : OpenIvl a b → ℝ) ⁻¹' {y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ hy (hz ▸ z.2)
    rw [hpre, measure_empty]

/-- Every point mapped into `(0, 1)` by `kernelCdf K x` lies in `OpenIvl a b`. -/
theorem kernelCdf_preimage_Ioo_subset (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (x : OpenIvl a b) :
    kernelCdf K x ⁻¹' Set.Ioo (0 : ℝ) 1 ⊆ OpenIvl a b := by
  intro y hy
  by_contra hnot
  simp only [mem_openIvl_iff, not_and_or, not_lt] at hnot
  rcases hnot with hle | hge
  · have h0 := kernelCdf_eq_zero_of_le K x hle
    exact hy.1.ne' h0
  · have h1 := kernelCdf_eq_one_of_le K x hge
    exact hy.2.ne h1

/-- When `kernelCdf K x` is strictly increasing on `OpenIvl a b`, its values on `OpenIvl a b`
lie strictly in `(0, 1)`. -/
theorem kernelCdf_mem_Ioo (K : Kernel (OpenIvl a b) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    (x y : OpenIvl a b) : kernelCdf K x y.1 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_openIvl a b) y.1 y.2
  have hy1 : y.1 - r / 2 ∈ OpenIvl a b := by
    refine hr_sub ?_
    simp [Metric.mem_ball, abs_of_pos hr_pos]
    linarith
  have hy2 : y.1 + r / 2 ∈ OpenIvl a b := by
    refine hr_sub ?_
    simp [Metric.mem_ball, abs_of_pos hr_pos]
    linarith
  have h1 : kernelCdf K x (y.1 - r / 2) < kernelCdf K x y.1 :=
    hF_strict x hy1 y.2 (by linarith)
  have h2 : kernelCdf K x y.1 < kernelCdf K x (y.1 + r / 2) :=
    hF_strict x y.2 hy2 (by linarith)
  exact ⟨(ProbabilityTheory.cdf_nonneg _ _).trans_lt h1,
    h2.trans_le (ProbabilityTheory.cdf_le_one _ _)⟩

/-- For any fixed `t : ℝ`, `x ↦ kernelCdf K x t` is Borel measurable on `OpenIvl a b`. -/
@[fun_prop]
theorem measurable_kernelCdf_left (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (t : ℝ) : Measurable (fun x : OpenIvl a b ↦ kernelCdf K x t) := by
  have heq : (fun x : OpenIvl a b ↦ kernelCdf K x t) =
      fun x ↦ ((K x) (Subtype.val ⁻¹' Set.Iic t)).toReal := by
    funext x
    rw [kernelCdf_def, ProbabilityTheory.cdf_eq_real,
      map_measureReal_apply measurable_subtype_coe measurableSet_Iic, Measure.real]
  rw [heq]
  exact (Kernel.measurable_coe K (measurable_subtype_coe measurableSet_Iic)).ennreal_toReal

/-- Joint Borel measurability of `(x, y) ↦ kernelCdf K y x` on `OpenIvl a b × OpenIvl a b`
follows automatically from right-continuity of `cdf` and measurability in `y`. -/
theorem measurable_kernelCdf_joint (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K] :
    Measurable (fun p : OpenIvl a b × OpenIvl a b ↦ kernelCdf K p.2 p.1.1) := by
  let approx : ℕ → OpenIvl a b × OpenIvl a b → ℝ := fun n p ↦
    kernelCdf K p.2 ((⌈(n + 1 : ℝ) * (p.1 : ℝ)⌉ : ℝ) / (n + 1 : ℝ))
  have hmeas : ∀ n : ℕ, Measurable (approx n) := by
    intro n
    let kfun : OpenIvl a b × OpenIvl a b → ℤ := fun p ↦ ⌈(n + 1 : ℝ) * (p.1 : ℝ)⌉
    have hk_meas : Measurable kfun := by
      refine measurable_to_countable' fun k ↦ ?_
      have hpre : kfun ⁻¹' {k} =
          {p : OpenIvl a b × OpenIvl a b |
            ((k : ℝ) - 1) < (n + 1 : ℝ) * (p.1 : ℝ) ∧
              (n + 1 : ℝ) * (p.1 : ℝ) ≤ (k : ℝ)} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, kfun]
        exact Int.ceil_eq_iff
      rw [hpre]
      have h1 : Measurable (fun p : OpenIvl a b × OpenIvl a b ↦ (n + 1 : ℝ) * (p.1 : ℝ)) :=
        measurable_const.mul (measurable_subtype_coe.comp measurable_fst)
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)
    intro s hs
    have hpre : approx n ⁻¹' s =
        ⋃ k : ℤ, kfun ⁻¹' {k} ∩
          ((fun p : OpenIvl a b × OpenIvl a b ↦
            kernelCdf K p.2 ((k : ℝ) / (n + 1 : ℝ))) ⁻¹' s) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        approx, kfun]
      exact ⟨fun hp ↦ ⟨_, rfl, hp⟩, fun ⟨_, h, hp⟩ ↦ h ▸ hp⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ (hk_meas (measurableSet_singleton k)).inter ?_
    exact ((measurable_kernelCdf_left K _).comp measurable_snd) hs
  have htend : ∀ p : OpenIvl a b × OpenIvl a b,
      Tendsto (fun n : ℕ ↦ approx n p) atTop (𝓝 (kernelCdf K p.2 p.1.1)) := by
    intro ⟨x, y⟩
    have hrc : ContinuousWithinAt (kernelCdf K y) (Set.Ici (x : ℝ)) (x : ℝ) :=
      (isCdf_kernelCdf K y).continuousWithinAt_Ici x.1
    refine hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hle : (x : ℝ) ≤ (⌈(n + 1 : ℝ) * (x : ℝ)⌉ : ℝ) / (n + 1 : ℝ) := by
        rw [le_div_iff₀ hn, mul_comm]; exact Int.le_ceil _
      have hlt : (⌈(n + 1 : ℝ) * (x : ℝ)⌉ : ℝ) / (n + 1 : ℝ) <
          (x : ℝ) + 1 / (n + 1 : ℝ) := by
        rw [div_lt_iff₀ hn]
        calc (⌈(n + 1 : ℝ) * (x : ℝ)⌉ : ℝ) < (n + 1 : ℝ) * (x : ℝ) + 1 := Int.ceil_lt_add_one _
          _ = ((x : ℝ) + 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) := by field_simp [hn.ne']
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · refine Eventually.of_forall fun n ↦ ?_
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      change (x : ℝ) ≤ (⌈(n + 1 : ℝ) * (x : ℝ)⌉ : ℝ) / (n + 1 : ℝ)
      rw [le_div_iff₀ hn, mul_comm]; exact Int.le_ceil _
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr htend)

/-- Quantiles of `(K x).map Subtype.val` at interior levels `u ∈ UnitIoo` stay inside
`OpenIvl a b`. -/
theorem skF_mem_openIvl (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (x : OpenIvl a b) (u : UnitIoo) :
    ProbabilityTheory.genInvCdf (kernelCdf K x) (u : ℝ) ∈ OpenIvl a b := by
  rw [kernelCdf_apply, ProbabilityTheory.genInvCdf_cdf]
  have hae : ∀ᵐ z ∂((K x).map Subtype.val), z ∈ OpenIvl a b := by
    rw [ae_iff]
    change ((K x).map Subtype.val) (OpenIvl a b)ᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_openIvl a b).compl]
    have hpre : (Subtype.val : OpenIvl a b → ℝ) ⁻¹' (OpenIvl a b)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ hz z.2
    rw [hpre, measure_empty]
  exact (ordConnected_openIvl a b).quantile_mem hae u.2.1 u.2.2

/-- The Skorokhod random function `f(x, u) = F_x⁻¹(u)` on `OpenIvl a b × UnitIoo`. -/
noncomputable def skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (p : OpenIvl a b × UnitIoo) : OpenIvl a b :=
  ⟨ProbabilityTheory.genInvCdf (kernelCdf K p.1) (p.2 : ℝ), skF_mem_openIvl K p.1 p.2⟩

/-- Definitional expansion of `skF`. -/
theorem skF_def (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (p : OpenIvl a b × UnitIoo) :
    skF K p =
      ⟨ProbabilityTheory.genInvCdf (kernelCdf K p.1) (p.2 : ℝ), skF_mem_openIvl K p.1 p.2⟩ :=
  rfl

/-- Real-valued formula for `skF`. -/
@[simp, grind =]
theorem coe_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (p : OpenIvl a b × UnitIoo) :
    (skF K p : ℝ) = ProbabilityTheory.genInvCdf (kernelCdf K p.1) (p.2 : ℝ) :=
  rfl

/-- Galois characterization of `skF`: `skF K (x, u) ≤ t ↔ u ≤ kernelCdf K x t`. -/
theorem skF_le_iff (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (x : OpenIvl a b) (u : UnitIoo) (t : ℝ) :
    (skF K (x, u) : ℝ) ≤ t ↔ (u : ℝ) ≤ kernelCdf K x t := by
  rw [coe_skF]
  exact (isCdf_kernelCdf K x).genInvCdf_le_iff u.2.1 u.2.2

/-- Sublevel set identity `{(x, u) | skF K (x, u) ≤ t} = {(x, u) | u ≤ kernelCdf K x t}`. -/
theorem setOf_skF_le_eq (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K] (t : ℝ) :
    {p : OpenIvl a b × UnitIoo | (skF K p : ℝ) ≤ t} =
      {p : OpenIvl a b × UnitIoo | (p.2 : ℝ) ≤ kernelCdf K p.1 t} := by
  ext ⟨x, u⟩
  exact skF_le_iff K x u t

/-- Right inverse identity `F_x(skF K (x, u)) = u` under continuity of `kernelCdf K x` on
`OpenIvl a b`. -/
theorem kernelCdf_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (x : OpenIvl a b) (u : UnitIoo) :
    kernelCdf K x (skF K (x, u) : ℝ) = (u : ℝ) :=
  (isCdf_kernelCdf K x).apply_genInvCdf (continuous_kernelCdf K hF_cont x) u.2.1 u.2.2

/-- Left inverse identity `skF K (x, F_x(y)) = y` under strict monotonicity of `kernelCdf K x` on
`OpenIvl a b`. -/
theorem skF_kernelCdf (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    (x y : OpenIvl a b) :
    skF K (x, ⟨kernelCdf K x y.1, kernelCdf_mem_Ioo K hF_strict x y⟩) = y := by
  refine Subtype.ext ?_
  conv_lhs =>
    rw [coe_skF]
    dsimp only
    arg 1
    rw [kernelCdf_apply]
  rw [ProbabilityTheory.genInvCdf_cdf]
  have hmono : StrictMonoOn (ProbabilityTheory.cdf ((K x).map Subtype.val))
      (ProbabilityTheory.cdf ((K x).map Subtype.val) ⁻¹' Set.Ioo 0 1) :=
    (hF_strict x).mono (kernelCdf_preimage_Ioo_subset K x)
  exact Measure.quantile_cdf _ hmono (kernelCdf_mem_Ioo K hF_strict x y)

/-- Unique solution characterization `skF K (x, u) = y ↔ u = F_x(y)`. -/
theorem skF_eq_iff (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    (x y : OpenIvl a b) (u : UnitIoo) :
    skF K (x, u) = y ↔ (u : ℝ) = kernelCdf K x y.1 := by
  constructor
  · rintro rfl
    exact (kernelCdf_skF K hF_cont x u).symm
  · intro hu
    have hu_eq : u = ⟨kernelCdf K x y.1, kernelCdf_mem_Ioo K hF_strict x y⟩ := Subtype.ext hu
    rw [hu_eq]
    exact skF_kernelCdf K hF_strict x y

/-- Every pair `(x, y)` in `OpenIvl a b × OpenIvl a b` is `skF K`-accessible. -/
theorem accessibleSet_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    accessibleSet (skF K) = Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_accessibleSet_iff, Set.mem_univ, iff_true]
  exact ⟨⟨kernelCdf K x y.1, kernelCdf_mem_Ioo K hF_strict x y⟩,
    skF_kernelCdf K hF_strict x y⟩

/-- Every pair `(x, y)` in `OpenIvl a b × OpenIvl a b` is uniquely `skF K`-accessible. -/
theorem uniqueAccessibleSet_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    uniqueAccessibleSet (skF K) = Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_uniqueAccessibleSet_iff, Set.mem_univ, iff_true]
  refine ⟨⟨kernelCdf K x y.1, kernelCdf_mem_Ioo K hF_strict x y⟩,
    skF_kernelCdf K hF_strict x y, fun u hu ↦ ?_⟩
  exact Subtype.ext ((skF_eq_iff K hF_cont hF_strict x y u).1 hu)

/-- Every point of `OpenIvl a b × UnitIoo` lies in `uniqueRegion (skF K)`. -/
theorem uniqueRegion_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    uniqueRegion (skF K) = Set.univ := by
  ext ⟨x, u⟩
  simp [uniqueAccessibleSet_skF K hF_cont hF_strict]

/-- Explicit real value of `uniqueWitness (skF K)` at `(x, y)`. -/
theorem coe_uniqueWitness_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {x y : OpenIvl a b} (h : (x, y) ∈ uniqueAccessibleSet (skF K)) :
    (uniqueWitness (skF K) h).1 = kernelCdf K x y.1 := by
  have heq : skF K (x, uniqueWitness (skF K) h) = y := apply_uniqueWitness (skF K) h
  exact (skF_eq_iff K hF_cont hF_strict x y _).1 heq

/-- Explicit real value of `augmentationFun (skF K) (x, u)`: `g_f(x, u) = F_{f(x, u)}(x)`. -/
theorem coe_augmentationFun_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    (x : OpenIvl a b) (u : UnitIoo) :
    (augmentationFun (skF K) (x, u)).1 = kernelCdf K (skF K (x, u)) x.1 := by
  have hmem : (skF K (x, u), x) ∈ uniqueAccessibleSet (skF K) := by
    simp [uniqueAccessibleSet_skF K hF_cont hF_strict]
  rw [augmentationFun_of_mem hmem, coe_uniqueWitness_skF K hF_cont hF_strict hmem]

private theorem accessibleSet_skF_symm (K : Kernel (OpenIvl a b) (OpenIvl a b))
    [IsMarkovKernel K]
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    ∀ x y : OpenIvl a b, (x, y) ∈ accessibleSet (skF K) →
      (y, x) ∈ accessibleSet (skF K) := by
  intro _ _ _
  simp [accessibleSet_skF K hF_strict]

private theorem accessibleSet_diff_uniqueAccessibleSet_skF
    (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    accessibleSet (skF K) \ uniqueAccessibleSet (skF K) ⊆
      {p : OpenIvl a b × OpenIvl a b | p.1 = p.2} := by
  rw [accessibleSet_skF K hF_strict, uniqueAccessibleSet_skF K hF_cont hF_strict, sdiff_self]
  exact Set.empty_subset _

/-- `augmentationMap (skF K)` is an involution on `OpenIvl a b × UnitIoo`. -/
theorem involutive_augmentationMap_skF (K : Kernel (OpenIvl a b) (OpenIvl a b))
    [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    Function.Involutive (augmentationMap (skF K)) :=
  involutive_augmentationMap (accessibleSet_skF_symm K hF_strict)
    (accessibleSet_diff_uniqueAccessibleSet_skF K hF_cont hF_strict)

/-- Uniqueness of the involutive augmentation on `OpenIvl a b × UnitIoo`: any `g` making
`(skF K, g)` an involution agrees everywhere with `augmentationFun (skF K)`. -/
theorem eq_augmentationFun_skF_of_involutive (K : Kernel (OpenIvl a b) (OpenIvl a b))
    [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {g : OpenIvl a b × UnitIoo → UnitIoo}
    (hg : Function.Involutive (fun p ↦ (skF K p, g p))) :
    g = augmentationFun (skF K) := by
  have heq := (prop_basic (accessibleSet_skF_symm K hF_strict)
    (accessibleSet_diff_uniqueAccessibleSet_skF K hF_cont hF_strict)).2 g hg
  rw [uniqueRegion_skF K hF_cont hF_strict] at heq
  exact funext fun p ↦ heq (Set.mem_univ p)

/-- Borel measurability of `skF K`, proved from `{(x, u) | skF K (x, u) ≤ t} = {(x, u) | u ≤
kernelCdf K x t}` and measurability of `x ↦ kernelCdf K x t`. -/
@[fun_prop]
theorem measurable_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K] :
    Measurable (skF K) := by
  refine Measurable.subtype_mk ?_
  refine measurable_of_Iic fun t ↦ ?_
  change MeasurableSet {p : OpenIvl a b × UnitIoo | (skF K p : ℝ) ≤ t}
  rw [setOf_skF_le_eq K t]
  exact measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    ((measurable_kernelCdf_left K t).comp measurable_fst)

/-- Borel measurability of `augmentationFun (skF K)` from joint Borel measurability of
`(x, y) ↦ kernelCdf K y x` by composition with `p ↦ (p.1, skF K p)`. -/
theorem measurable_augmentationFun_skF_of_joint (K : Kernel (OpenIvl a b) (OpenIvl a b))
    [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    (hF_meas : Measurable (fun p : OpenIvl a b × OpenIvl a b ↦ kernelCdf K p.2 p.1.1)) :
    Measurable (augmentationFun (skF K)) := by
  have hsub : Measurable (fun p : OpenIvl a b × UnitIoo ↦ (augmentationFun (skF K) p).1) := by
    have heq : (fun p : OpenIvl a b × UnitIoo ↦ (augmentationFun (skF K) p).1) =
        (fun p : OpenIvl a b × OpenIvl a b ↦ kernelCdf K p.2 p.1.1) ∘
          (fun p : OpenIvl a b × UnitIoo ↦ (p.1, skF K p)) := by
      funext ⟨x, u⟩
      exact coe_augmentationFun_skF K hF_cont hF_strict x u
    rw [heq]
    exact hF_meas.comp (measurable_fst.prodMk (measurable_skF K))
  have heta : augmentationFun (skF K) =
      fun p ↦ ⟨(augmentationFun (skF K) p).1, (augmentationFun (skF K) p).2⟩ := rfl
  rw [heta]
  exact Measurable.subtype_mk hsub

/-- Unconditional Borel measurability of `augmentationFun (skF K)`. -/
@[fun_prop]
theorem measurable_augmentationFun_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    Measurable (augmentationFun (skF K)) :=
  measurable_augmentationFun_skF_of_joint K hF_cont hF_strict (measurable_kernelCdf_joint K)

/-- Borel measurability of `augmentationMap (skF K)`. -/
@[fun_prop]
theorem measurable_augmentationMap_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b)) :
    Measurable (augmentationMap (skF K)) :=
  (measurable_skF K).prodMk (measurable_augmentationFun_skF K hF_cont hF_strict)

/-- **Skorokhod representation**: `skF K` with driving law `unitLebesgue` generates the Markov
kernel `K`. -/
theorem randFunKernel_skF_eq (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K] :
    randFunKernel (skF K) (measurable_skF K) unitLebesgue = K := by
  ext x : 1
  rw [randFunKernel_apply]
  have he : MeasurableEmbedding (Subtype.val : OpenIvl a b → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_openIvl a b)
  refine he.map_injective ?_
  have hcomp : (Subtype.val : OpenIvl a b → ℝ) ∘ (fun u ↦ skF K (x, u)) =
      ((K x).map Subtype.val).quantile ∘ (Subtype.val : UnitIoo → ℝ) := by
    funext u
    simp only [Function.comp_apply, coe_skF, kernelCdf_apply, ProbabilityTheory.genInvCdf_cdf]
  rw [Measure.map_map measurable_subtype_coe (by fun_prop),
    hcomp, ← Measure.map_map (Measure.measurable_quantile _) measurable_subtype_coe,
    map_coe_unitLebesgue, Measure.map_quantile_volume_Ioo]

/-- If `K` is `μ`-reversible, then `augmentationMap (skF K)` preserves `μ.prod unitLebesgue`. -/
theorem map_augmentationMap_skF_eq (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ) :
    (μ.prod unitLebesgue).map (augmentationMap (skF K)) = μ.prod unitLebesgue := by
  have _ : StandardBorelSpace UnitIoo := standardBorelSpace_unitIoo
  have hrev' : (randFunKernel (skF K) (measurable_skF K) unitLebesgue).IsReversible μ := by
    rwa [randFunKernel_skF_eq K]
  exact prop_twobasic (measurable_skF K) (accessibleSet_skF_symm K hF_strict)
    (accessibleSet_diff_uniqueAccessibleSet_skF K hF_cont hF_strict) hrev'

/-- Random-variable formulation of Skorokhod–augmentation preservation: for independent `X ~ μ` and
`U ~ unitLebesgue` with `K` `μ`-reversible, `Y := skF K (X, U)` has law `μ`,
`V := augmentationFun (skF K) (X, U)` has law `unitLebesgue`, and `Y ⟂ᵢ[P] V`. -/
theorem skorokhod_augmentation_laws (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ (skF K (X ω, U ω), augmentationFun (skF K) (X ω, U ω)))
        (μ.prod unitLebesgue) P ∧
      HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P ∧
      HasLaw (fun ω ↦ augmentationFun (skF K) (X ω, U ω)) unitLebesgue P ∧
      (fun ω ↦ skF K (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ augmentationFun (skF K) (X ω, U ω)) := by
  have hXU : HasLaw (fun ω ↦ (X ω, U ω)) (μ.prod unitLebesgue) P := hIndep.hasLaw_prod hX hU
  have hmp : MeasurePreserving (augmentationMap (skF K)) (μ.prod unitLebesgue)
      (μ.prod unitLebesgue) :=
    ⟨measurable_augmentationMap_skF K hF_cont hF_strict,
      map_augmentationMap_skF_eq K hF_cont hF_strict hrev⟩
  have hYV_pair : HasLaw
      (fun ω ↦ (skF K (X ω, U ω), augmentationFun (skF K) (X ω, U ω)))
      (μ.prod unitLebesgue) P :=
    hmp.fun_comp_hasLaw hXU
  have hY : HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P :=
    (⟨measurable_fst, Measure.map_fst_prod (ν := unitLebesgue) |>.trans (by simp)⟩ :
      MeasurePreserving Prod.fst (μ.prod unitLebesgue) μ).fun_comp_hasLaw hYV_pair
  have hV : HasLaw (fun ω ↦ augmentationFun (skF K) (X ω, U ω)) unitLebesgue P :=
    (⟨measurable_snd, Measure.map_snd_prod (μ := μ) |>.trans (by simp)⟩ :
      MeasurePreserving Prod.snd (μ.prod unitLebesgue) unitLebesgue).fun_comp_hasLaw hYV_pair
  have hYV_indep :
      (fun ω ↦ skF K (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ augmentationFun (skF K) (X ω, U ω)) :=
    (indepFun_iff_hasLaw_prodMk_prod hY hV).mpr hYV_pair
  exact ⟨hYV_pair, hY, hV, hYV_indep⟩

end Skorokhod

/-! ### Rosenblatt conditional CDF identification -/

section Rosenblatt

variable {a b : EReal}

/-- Rosenblatt conditional CDF `G_y(x) = Pr(X ≤ x | Y = y)` of `X` given `Y = y` under `P`. -/
noncomputable def rosenblattCdf {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → OpenIvl a b) (P : Measure Ω) [IsFiniteMeasure P]
    (y : OpenIvl a b) (x : ℝ) : ℝ :=
  let _ : Nonempty (OpenIvl a b) := ⟨y⟩
  ProbabilityTheory.cdf ((ProbabilityTheory.condDistrib X Y P y).map Subtype.val) x

/-- Definitional expansion of `rosenblattCdf`. -/
theorem rosenblattCdf_def {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → OpenIvl a b) (P : Measure Ω) [IsFiniteMeasure P]
    (y : OpenIvl a b) (x : ℝ) [Nonempty (OpenIvl a b)] :
    rosenblattCdf X Y P y x =
      ProbabilityTheory.cdf ((ProbabilityTheory.condDistrib X Y P y).map Subtype.val) x :=
  rfl

/-- Pointwise evaluation of `rosenblattCdf` in terms of `ProbabilityTheory.condDistrib`. -/
@[simp, grind =]
theorem rosenblattCdf_apply {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → OpenIvl a b) (P : Measure Ω) [IsFiniteMeasure P]
    (y : OpenIvl a b) (x : ℝ) [Nonempty (OpenIvl a b)] :
    rosenblattCdf X Y P y x =
      ProbabilityTheory.cdf ((ProbabilityTheory.condDistrib X Y P y).map Subtype.val) x :=
  rfl

/-- Under `K.IsReversible μ`, `(X, skF K (X, U))` and `(skF K (X, U), X)` are identically
distributed for independent `X ~ μ` and `U ~ unitLebesgue`. -/
theorem identDistrib_pair_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    IdentDistrib (fun ω ↦ (X ω, skF K (X ω, U ω))) (fun ω ↦ (skF K (X ω, U ω), X ω)) P P := by
  have hrev' : (randFunKernel (skF K) (measurable_skF K) unitLebesgue).IsReversible μ := by
    rwa [randFunKernel_skF_eq K]
  exact (isReversible_randFunKernel_iff_identDistrib (measurable_skF K) hX hU hIndep).1 hrev'

/-- The joint law of `(X, skF K (X, U))` equals the composition product `μ ⊗ₘ K`. -/
theorem map_pair_skF_eq_compProd (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    P.map (fun ω ↦ (X ω, skF K (X ω, U ω))) = μ ⊗ₘ K := by
  have hXU : HasLaw (fun ω ↦ (X ω, U ω)) (μ.prod unitLebesgue) P := hIndep.hasLaw_prod hX hU
  have hmp : (fun ω ↦ (X ω, skF K (X ω, U ω))) =
      (fun p : OpenIvl a b × UnitIoo ↦ (p.1, skF K p)) ∘ (fun ω ↦ (X ω, U ω)) := rfl
  have hm : Measurable (fun p : OpenIvl a b × UnitIoo ↦ (p.1, skF K p)) :=
    measurable_fst.prodMk (measurable_skF K)
  rw [hmp, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hXU.aemeasurable, hXU.map_eq]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.compProd_apply_prod hA hB,
    Measure.prod_apply (hm (hA.prod hB)), ← MeasureTheory.lintegral_indicator hA]
  congr 1 with x
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    have hrand : K x B = unitLebesgue {u : UnitIoo | skF K (x, u) ∈ B} := by
      rw [← randFunKernel_apply_mem (skF K) (measurable_skF K) unitLebesgue hB x,
        randFunKernel_skF_eq K]
    rw [hrand]
    congr 1 with u
    simp [hx]
  · simp only [Set.indicator_of_notMem hx]
    have hpre : Prod.mk x ⁻¹' ((fun p : OpenIvl a b × UnitIoo ↦ (p.1, skF K p)) ⁻¹' (A ×ˢ B)) =
        ∅ := by
      ext u
      simp [hx]
    simp [hpre]

private theorem hasLaw_skF (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {μ : Measure (OpenIvl a b)} (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P := by
  have hXU : HasLaw (fun ω ↦ (X ω, U ω)) (μ.prod unitLebesgue) P := hIndep.hasLaw_prod hX hU
  refine ⟨(measurable_skF K).comp_aemeasurable hXU.aemeasurable, ?_⟩
  have hmp : (fun ω ↦ skF K (X ω, U ω)) = skF K ∘ (fun ω ↦ (X ω, U ω)) := rfl
  rw [hmp, ← AEMeasurable.map_map_of_aemeasurable (measurable_skF K).aemeasurable hXU.aemeasurable,
    hXU.map_eq]
  have hbind : (μ.prod unitLebesgue).map (skF K) = K ∘ₘ μ := by
    ext s hs
    rw [Measure.map_apply (measurable_skF K) hs, Measure.bind_apply hs K.aemeasurable,
      Measure.prod_apply ((measurable_skF K) hs)]
    congr 1 with x
    have hset : Prod.mk x ⁻¹' (skF K ⁻¹' s) = {u : UnitIoo | skF K (x, u) ∈ s} := rfl
    rw [hset, ← randFunKernel_apply_mem (skF K) (measurable_skF K) unitLebesgue hs x,
      randFunKernel_skF_eq K]
  rw [hbind, hrev.invariant.def]

/-- Under `K.IsReversible μ`, the regular conditional distribution `condDistrib X (skF K (X, U)) P`
agrees `μ`-almost everywhere with `K`. -/
theorem condDistrib_skF_ae_eq
    (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K] [Nonempty (OpenIvl a b)]
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    ProbabilityTheory.condDistrib X (fun ω ↦ skF K (X ω, U ω)) P =ᵐ[μ] K := by
  have hY : HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P := hasLaw_skF K hrev hX hU hIndep
  have hcomp : P.map (fun ω ↦ (skF K (X ω, U ω), X ω)) =
      P.map (fun ω ↦ skF K (X ω, U ω)) ⊗ₘ K := by
    rw [hY.map_eq, ← (identDistrib_pair_skF K hrev hX hU hIndep).map_eq,
      map_pair_skF_eq_compProd K hX hU hIndep]
  have hcd := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
    hY.aemeasurable hX.aemeasurable hcomp
  rwa [hY.map_eq] at hcd

/-- For `μ`-a.e. `y`, the Rosenblatt conditional CDF `rosenblattCdf X Y P y x` agrees with
`kernelCdf K y x` for all `x : ℝ`. -/
theorem rosenblattCdf_ae_eq (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    ∀ᵐ y ∂μ, ∀ x : ℝ,
      rosenblattCdf X (fun ω ↦ skF K (X ω, U ω)) P y x = kernelCdf K y x := by
  have _ : Nonempty (OpenIvl a b) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  filter_upwards [condDistrib_skF_ae_eq K hrev hX hU hIndep] with y hy x
  rw [rosenblattCdf_apply, kernelCdf_def, hy]

/-- Almost sure equality between the Rosenblatt transformation `rosenblattCdf X Y P (Y ω) (X ω)`
and the canonical involutive augmentation `augmentationFun (skF K) (X ω, U ω)`. -/
theorem rosenblattCdf_skF_ae_eq (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    (fun ω ↦ rosenblattCdf X (fun ω' ↦ skF K (X ω', U ω')) P (skF K (X ω, U ω)) (X ω).1) =ᵐ[P]
      fun ω ↦ (augmentationFun (skF K) (X ω, U ω)).1 := by
  have hY : HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P := hasLaw_skF K hrev hX hU hIndep
  have hae_P : ∀ᵐ ω ∂P, ∀ x : ℝ,
      rosenblattCdf X (fun ω' ↦ skF K (X ω', U ω')) P (skF K (X ω, U ω)) x =
        kernelCdf K (skF K (X ω, U ω)) x :=
    ae_of_ae_map hY.aemeasurable (hY.map_eq ▸ rosenblattCdf_ae_eq K hrev hX hU hIndep)
  filter_upwards [hae_P] with ω hω
  rw [hω (X ω).1, coe_augmentationFun_skF K hF_cont hF_strict]

/-- Under `K.IsReversible μ`, `Y = skF K (X, U)` and `W = rosenblattCdf X Y P Y X` are independent
and have laws `μ` and `volume.restrict (Set.Ioo 0 1)`, respectively. -/
theorem rosenblattCdf_skF_law_and_indep (K : Kernel (OpenIvl a b) (OpenIvl a b)) [IsMarkovKernel K]
    (hF_cont : ∀ x : OpenIvl a b, ContinuousOn (kernelCdf K x) (OpenIvl a b))
    (hF_strict : ∀ x : OpenIvl a b, StrictMonoOn (kernelCdf K x) (OpenIvl a b))
    {μ : Measure (OpenIvl a b)} [IsProbabilityMeasure μ] (hrev : K.IsReversible μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl a b} {U : Ω → UnitIoo}
    (hX : HasLaw X μ P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ skF K (X ω, U ω)) μ P ∧
      HasLaw
        (fun ω ↦ rosenblattCdf X (fun ω' ↦ skF K (X ω', U ω')) P (skF K (X ω, U ω)) (X ω).1)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) P ∧
      (fun ω ↦ skF K (X ω, U ω)) ⟂ᵢ[P]
        (fun ω ↦ rosenblattCdf X (fun ω' ↦ skF K (X ω', U ω')) P (skF K (X ω, U ω)) (X ω).1) := by
  obtain ⟨_, hY, hV, hYV⟩ := skorokhod_augmentation_laws K hF_cont hF_strict hrev hX hU hIndep
  have hV_real : HasLaw (fun ω ↦ (augmentationFun (skF K) (X ω, U ω)).1)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rw [← map_coe_unitLebesgue]
    exact (⟨measurable_subtype_coe, rfl⟩ :
      MeasurePreserving (Subtype.val : UnitIoo → ℝ) unitLebesgue
        (unitLebesgue.map Subtype.val)).fun_comp_hasLaw hV
  have hae := rosenblattCdf_skF_ae_eq K hF_cont hF_strict hrev hX hU hIndep
  have hW : HasLaw
      (fun ω ↦ rosenblattCdf X (fun ω' ↦ skF K (X ω', U ω')) P (skF K (X ω, U ω)) (X ω).1)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P :=
    hV_real.congr hae
  have hYV_real : (fun ω ↦ skF K (X ω, U ω)) ⟂ᵢ[P]
      (fun ω ↦ (augmentationFun (skF K) (X ω, U ω)).1) :=
    hYV.comp measurable_id measurable_subtype_coe
  exact ⟨hY, hW, hYV_real.congr (EventuallyEq.rfl) hae.symm⟩

end Rosenblatt

/-! ### Example 8: Gaussian AR(1) kernel on `ℝ` -/

section GaussianAR1

/-- Gaussian AR(1) transition kernel `K(x, ·) = N(β x, σ²)` on `ℝ`. -/
noncomputable def gaussK (β σ : ℝ) : Kernel ℝ ℝ where
  toFun x := gaussianReal (β * x) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

/-- Definitional expansion of `gaussK`. -/
theorem gaussK_def (β σ : ℝ) :
    gaussK β σ =
      ⟨fun x ↦ gaussianReal (β * x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)),
        measurable_gaussianReal.comp
          ((measurable_const.mul measurable_id).prodMk measurable_const)⟩ :=
  rfl

/-- Pointwise evaluation of `gaussK`. -/
@[simp, grind =]
theorem gaussK_apply (β σ x : ℝ) :
    gaussK β σ x = gaussianReal (β * x) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) :=
  rfl

/-- `gaussK β σ` is a Markov kernel. -/
instance isMarkovKernel_gaussK (β σ : ℝ) : IsMarkovKernel (gaussK β σ) :=
  ⟨fun x ↦ inferInstanceAs
    (IsProbabilityMeasure (gaussianReal (β * x) (NNReal.mk (σ ^ 2) (sq_nonneg σ))))⟩

/-- Stationary Gaussian measure `μ = N(0, σ² / (1 - β²))` on `ℝ`. -/
noncomputable def gaussMu (β σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (σ ^ 2 / (1 - β ^ 2)).toNNReal

/-- Definitional expansion of `gaussMu`. -/
theorem gaussMu_def (β σ : ℝ) :
    gaussMu β σ = gaussianReal 0 (σ ^ 2 / (1 - β ^ 2)).toNNReal :=
  rfl

/-- `gaussMu β σ` is a probability measure. -/
instance isProbabilityMeasure_gaussMu (β σ : ℝ) : IsProbabilityMeasure (gaussMu β σ) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (σ ^ 2 / (1 - β ^ 2)).toNNReal))

/-- `gaussMu β σ` is a Gaussian measure. -/
instance isGaussian_gaussMu (β σ : ℝ) : IsGaussian (gaussMu β σ) :=
  inferInstanceAs (IsGaussian (gaussianReal 0 (σ ^ 2 / (1 - β ^ 2)).toNNReal))

private theorem one_sub_sq_pos {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  have hab : -1 < β ∧ β < 1 := abs_lt.mp hβ
  nlinarith

/-- Variance of `gaussMu β σ` for `|β| < 1`. -/
theorem variance_id_gaussMu {β σ : ℝ} (hβ : |β| < 1) :
    Var[id; gaussMu β σ] = σ ^ 2 / (1 - β ^ 2) := by
  have hden : 0 < 1 - β ^ 2 := one_sub_sq_pos hβ
  rw [gaussMu_def, variance_id_gaussianReal, Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) hden.le)]

/-- Mean of `gaussMu β σ`. -/
theorem integral_id_gaussMu (β σ : ℝ) : ∫ x, x ∂gaussMu β σ = 0 :=
  integral_id_gaussianReal

/-- Cumulative distribution function of `gaussK β σ x` for `0 < σ`. -/
theorem cdf_gaussK (β : ℝ) {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    ProbabilityTheory.cdf (gaussK β σ x) y =
      ProbabilityTheory.cdf (gaussianReal 0 1) ((y - β * x) / σ) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h; exact hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  rw [gaussK_apply, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (β * x) hv y,
    NNReal.coe_mk, Real.sqrt_sq hσ.le]

/-- Forward Skorokhod transformation `f(x, u) = β * x + σ * Φ⁻¹(u)` on `ℝ × UnitIoo`. -/
noncomputable def gaussF (β σ : ℝ) (p : ℝ × UnitIoo) : ℝ :=
  β * p.1 + σ * (gaussianReal 0 1).quantile (p.2 : ℝ)

/-- Definitional expansion of `gaussF`. -/
theorem gaussF_def (β σ : ℝ) (p : ℝ × UnitIoo) :
    gaussF β σ p = β * p.1 + σ * (gaussianReal 0 1).quantile (p.2 : ℝ) :=
  rfl

/-- Pointwise evaluation of `gaussF`. -/
@[simp, grind =]
theorem gaussF_apply (β σ x : ℝ) (u : UnitIoo) :
    gaussF β σ (x, u) = β * x + σ * (gaussianReal 0 1).quantile (u : ℝ) :=
  rfl

/-- Membership of `Φ((1 - β²) * x / σ - β * Φ⁻¹(u))` in `UnitIoo`. -/
theorem gaussG_mem_Ioo (β σ x : ℝ) (u : UnitIoo) :
    ProbabilityTheory.cdf (gaussianReal 0 1)
        ((1 - β ^ 2) * x / σ - β * (gaussianReal 0 1).quantile (u : ℝ)) ∈
      Set.Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Second component `g(x, u) = Φ((1 - β²) * x / σ - β * Φ⁻¹(u))` of the Gaussian AR(1)
involution on `ℝ × UnitIoo`. -/
noncomputable def gaussG (β σ : ℝ) (p : ℝ × UnitIoo) : UnitIoo :=
  ⟨ProbabilityTheory.cdf (gaussianReal 0 1)
      ((1 - β ^ 2) * p.1 / σ - β * (gaussianReal 0 1).quantile (p.2 : ℝ)),
    gaussG_mem_Ioo β σ p.1 p.2⟩

/-- Definitional expansion of `gaussG`. -/
theorem gaussG_def (β σ : ℝ) (p : ℝ × UnitIoo) :
    gaussG β σ p =
      ⟨ProbabilityTheory.cdf (gaussianReal 0 1)
          ((1 - β ^ 2) * p.1 / σ - β * (gaussianReal 0 1).quantile (p.2 : ℝ)),
        gaussG_mem_Ioo β σ p.1 p.2⟩ :=
  rfl

/-- Real-valued formula for `gaussG`. -/
@[simp, grind =]
theorem coe_gaussG (β σ x : ℝ) (u : UnitIoo) :
    (gaussG β σ (x, u) : ℝ) =
      ProbabilityTheory.cdf (gaussianReal 0 1)
        ((1 - β ^ 2) * x / σ - β * (gaussianReal 0 1).quantile (u : ℝ)) :=
  rfl

/-- Full involution `H(x, u) = (gaussF β σ (x, u), gaussG β σ (x, u))` on `ℝ × UnitIoo`. -/
noncomputable def gaussH (β σ : ℝ) (p : ℝ × UnitIoo) : ℝ × UnitIoo :=
  (gaussF β σ p, gaussG β σ p)

/-- Definitional expansion of `gaussH`. -/
theorem gaussH_def (β σ : ℝ) (p : ℝ × UnitIoo) :
    gaussH β σ p = (gaussF β σ p, gaussG β σ p) :=
  rfl

/-- Pointwise evaluation of `gaussH`. -/
@[simp, grind =]
theorem gaussH_apply (β σ : ℝ) (p : ℝ × UnitIoo) :
    gaussH β σ p = (gaussF β σ p, gaussG β σ p) :=
  rfl

/-- Borel measurability of `gaussF β σ`. -/
@[fun_prop]
theorem measurable_gaussF (β σ : ℝ) : Measurable (gaussF β σ) := by
  change Measurable (fun p : ℝ × UnitIoo ↦ β * p.1 + σ * (gaussianReal 0 1).quantile (p.2 : ℝ))
  exact (measurable_const.mul measurable_fst).add
    (measurable_const.mul ((Measure.measurable_quantile _).comp
      (measurable_subtype_coe.comp measurable_snd)))

/-- Borel measurability of `gaussG β σ`. -/
@[fun_prop]
theorem measurable_gaussG (β σ : ℝ) : Measurable (gaussG β σ) := by
  refine Measurable.subtype_mk ?_
  refine (ProbabilityTheory.monotone_cdf _).measurable.comp ?_
  exact (((measurable_const.mul measurable_fst).div_const σ).sub
    (measurable_const.mul ((Measure.measurable_quantile _).comp
      (measurable_subtype_coe.comp measurable_snd))))

/-- Borel measurability of `gaussH β σ`. -/
@[fun_prop]
theorem measurable_gaussH (β σ : ℝ) : Measurable (gaussH β σ) :=
  (measurable_gaussF β σ).prodMk (measurable_gaussG β σ)

/-- `gaussH β σ` is an involution on `ℝ × UnitIoo` for every `β : ℝ` and `0 < σ`. -/
theorem involutive_gaussH (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Function.Involutive (gaussH β σ) := by
  intro ⟨x, u⟩
  set q : ℝ := (gaussianReal 0 1).quantile (u : ℝ)
  set y : ℝ := β * x + σ * q
  set w : ℝ := (1 - β ^ 2) * x / σ - β * q
  have hΦ_strict : StrictMonoOn (ProbabilityTheory.cdf (gaussianReal 0 1))
      (ProbabilityTheory.cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  have hw_mem : ProbabilityTheory.cdf (gaussianReal 0 1) w ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w⟩
  have hqw : (gaussianReal 0 1).quantile (ProbabilityTheory.cdf (gaussianReal 0 1) w) = w :=
    Measure.quantile_cdf _ hΦ_strict hw_mem
  have hy_eq : β * y + σ * w = x := by dsimp [y, w]; field_simp [hσ.ne']; ring
  have hw_eq : (1 - β ^ 2) * y / σ - β * w = q := by dsimp [y, w]; field_simp [hσ.ne']; ring
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_q : ProbabilityTheory.cdf (gaussianReal 0 1) q = (u : ℝ) :=
    Measure.cdf_quantile_of_noAtoms _ u.2.1 u.2.2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [gaussH_apply, gaussF_apply, coe_gaussG]
    change β * y + σ *
        (gaussianReal 0 1).quantile (ProbabilityTheory.cdf (gaussianReal 0 1) w) = x
    rw [hqw, hy_eq]
  · simp only [gaussH_apply, gaussF_apply, coe_gaussG]
    change ProbabilityTheory.cdf (gaussianReal 0 1)
        ((1 - β ^ 2) * y / σ -
          β * (gaussianReal 0 1).quantile (ProbabilityTheory.cdf (gaussianReal 0 1) w)) = (u : ℝ)
    rw [hqw, hw_eq, hcdf_q]

/-- `randFunKernel (gaussF β σ) (measurable_gaussF β σ) unitLebesgue = gaussK β σ`. -/
theorem randFunKernel_gaussF_eq (β σ : ℝ) :
    randFunKernel (gaussF β σ) (measurable_gaussF β σ) unitLebesgue = gaussK β σ := by
  ext x : 1
  rw [randFunKernel_apply, gaussK_apply]
  have hcomp : (fun u : UnitIoo ↦ gaussF β σ (x, u)) =
      (fun z : ℝ ↦ β * x + σ * z) ∘ (gaussianReal 0 1).quantile ∘
        (Subtype.val : UnitIoo → ℝ) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop)
      ((Measure.measurable_quantile _).comp measurable_subtype_coe),
    ← Measure.map_map (Measure.measurable_quantile _) measurable_subtype_coe,
    map_coe_unitLebesgue, Measure.map_quantile_volume_Ioo]
  have haff : (fun z : ℝ ↦ β * x + σ * z) = (fun z ↦ β * x + z) ∘ (fun z ↦ σ * z) := rfl
  rw [haff, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]

/-- If `X ~ gaussMu β σ` and `U ~ unitLebesgue` are independent (`|β| < 1`, `σ > 0`), then
`Y := β * X + σ * Φ⁻¹(U)` and `W := (1 - β²) * X / σ - β * Φ⁻¹(U)` are jointly Gaussian with
marginals `gaussMu β σ` and `N(0, 1)`, zero covariance `cov[Y, W; P] = 0`, and are therefore
independent (`Y ⟂ᵢ[P] W`), whence `V := Φ(W) ~ unitLebesgue` and `Y ⟂ᵢ[P] V`. -/
theorem gauss_ar1_covariance_and_indep {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {U : Ω → UnitIoo}
    (hX : HasLaw X (gaussMu β σ) P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    let Y : Ω → ℝ := fun ω ↦ gaussF β σ (X ω, U ω)
    let W : Ω → ℝ := fun ω ↦ (1 - β ^ 2) * X ω / σ - β * (gaussianReal 0 1).quantile (U ω : ℝ)
    let V : Ω → UnitIoo := fun ω ↦ gaussG β σ (X ω, U ω)
    HasGaussianLaw (fun ω ↦ (Y ω, W ω)) P ∧
      HasLaw Y (gaussMu β σ) P ∧
      HasLaw W (gaussianReal 0 1) P ∧
      cov[Y, W; P] = 0 ∧
      Y ⟂ᵢ[P] W ∧
      HasLaw V unitLebesgue P ∧
      Y ⟂ᵢ[P] V := by
  intro Y W V
  have h1β : 0 < 1 - β ^ 2 := one_sub_sq_pos hβ
  let q : UnitIoo → ℝ := fun u ↦ (gaussianReal 0 1).quantile (u : ℝ)
  have hq_meas : Measurable q := (Measure.measurable_quantile _).comp measurable_subtype_coe
  let Z : Ω → ℝ := fun ω ↦ q (U ω)
  have hZ_law : HasLaw Z (gaussianReal 0 1) P := by
    refine ⟨hq_meas.comp_aemeasurable hU.aemeasurable, ?_⟩
    have hz : Z = (gaussianReal 0 1).quantile ∘ (Subtype.val ∘ U) := rfl
    rw [hz, ← AEMeasurable.map_map_of_aemeasurable (Measure.measurable_quantile _).aemeasurable
        (measurable_subtype_coe.aemeasurable.comp_aemeasurable hU.aemeasurable),
      ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hU.aemeasurable,
      hU.map_eq, map_coe_unitLebesgue, Measure.map_quantile_volume_Ioo]
  have hXZ_indep : X ⟂ᵢ[P] Z := hIndep.comp measurable_id hq_meas
  have hX_gauss : HasGaussianLaw X P := hX.hasGaussianLaw
  have hZ_gauss : HasGaussianLaw Z P := hZ_law.hasGaussianLaw
  have hXZ_gauss : HasGaussianLaw (fun ω ↦ (X ω, Z ω)) P :=
    hXZ_indep.hasGaussianLaw hX_gauss hZ_gauss
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (β • ContinuousLinearMap.fst ℝ ℝ ℝ + σ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((1 - β ^ 2) / σ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        β • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hYW_eq : (fun ω ↦ (Y ω, W ω)) = fun ω ↦ L (X ω, Z ω) := by
    funext ω
    refine Prod.ext ?_ ?_
    · simp [L, Y, Z, q, gaussF_apply, smul_eq_mul]
    · simp only [L, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, W, Z, q]
      ring
  have hYW_gauss : HasGaussianLaw (fun ω ↦ (Y ω, W ω)) P := hYW_eq ▸ hXZ_gauss.map_fun L
  have hX_memLp : MemLp X 2 P := hX_gauss.memLp_two
  have hZ_memLp : MemLp Z 2 P := hZ_gauss.memLp_two
  have hX_int : Integrable X P := hX_gauss.integrable
  have hZ_int : Integrable Z P := hZ_gauss.integrable
  have hX_mean : P[X] = 0 := by rw [hX.integral_eq, integral_id_gaussMu]
  have hZ_mean : P[Z] = 0 := by rw [hZ_law.integral_eq, integral_id_gaussianReal]
  have hX_var : Var[X; P] = σ ^ 2 / (1 - β ^ 2) := by
    rw [hX.variance_eq, variance_id_gaussMu hβ]
  have hZ_var : Var[Z; P] = 1 := by
    rw [hZ_law.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hY_mean : P[Y] = 0 := by
    change ∫ ω, β * X ω + σ * Z ω ∂P = 0
    rw [integral_add (hX_int.const_mul β) (hZ_int.const_mul σ), integral_const_mul,
      integral_const_mul, hX_mean, hZ_mean, mul_zero, mul_zero, add_zero]
  have hW_mean : P[W] = 0 := by
    have hW_eq : W = fun ω ↦ ((1 - β ^ 2) / σ) * X ω - β * Z ω := by
      funext ω; dsimp [W, Z, q]; ring
    rw [hW_eq, integral_sub (hX_int.const_mul _) (hZ_int.const_mul _), integral_const_mul,
      integral_const_mul, hX_mean, hZ_mean, mul_zero, mul_zero, sub_zero]
  have hY_var : Var[Y; P] = σ ^ 2 / (1 - β ^ 2) := by
    have h_ind : (fun ω ↦ β * X ω) ⟂ᵢ[P] (fun ω ↦ σ * Z ω) :=
      hXZ_indep.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    change Var[fun ω ↦ β * X ω + σ * Z ω; P] = σ ^ 2 / (1 - β ^ 2)
    rw [h_ind.variance_fun_add (hX_memLp.const_mul β) (hZ_memLp.const_mul σ),
      variance_const_mul, variance_const_mul, hX_var, hZ_var]
    field_simp [h1β.ne']; ring
  have hW_var : Var[W; P] = 1 := by
    have hW_eq : W = fun ω ↦ ((1 - β ^ 2) / σ) * X ω + (-β) * Z ω := by
      funext ω; dsimp [W, Z, q]; ring
    have h_ind : (fun ω ↦ ((1 - β ^ 2) / σ) * X ω) ⟂ᵢ[P] (fun ω ↦ (-β) * Z ω) :=
      hXZ_indep.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    rw [hW_eq, h_ind.variance_fun_add (hX_memLp.const_mul _) (hZ_memLp.const_mul _),
      variance_const_mul, variance_const_mul, hX_var, hZ_var]
    field_simp [hσ.ne', h1β.ne']; ring
  have hY_law : HasLaw Y (gaussMu β σ) P := by
    refine ⟨hYW_gauss.fst.aemeasurable, ?_⟩
    rw [hYW_gauss.fst.map_eq_gaussianReal, hY_mean, hY_var, gaussMu_def]
  have hW_law : HasLaw W (gaussianReal 0 1) P := by
    refine ⟨hYW_gauss.snd.aemeasurable, ?_⟩
    rw [hYW_gauss.snd.map_eq_gaussianReal, hW_mean, hW_var]
    simp
  have hcov : cov[Y, W; P] = 0 := by
    have hY_eq : Y = (fun ω ↦ β * X ω) + (fun ω ↦ σ * Z ω) := rfl
    have hW_eq : W = (fun ω ↦ ((1 - β ^ 2) / σ) * X ω) - (fun ω ↦ β * Z ω) := by
      funext ω; dsimp [W, Z, q]; ring
    rw [hY_eq, hW_eq,
      covariance_add_left (hX_memLp.const_mul β) (hZ_memLp.const_mul σ)
        ((hX_memLp.const_mul ((1 - β ^ 2) / σ)).sub (hZ_memLp.const_mul β)),
      covariance_sub_right (hX_memLp.const_mul β)
        (hX_memLp.const_mul ((1 - β ^ 2) / σ)) (hZ_memLp.const_mul β),
      covariance_sub_right (hZ_memLp.const_mul σ)
        (hX_memLp.const_mul ((1 - β ^ 2) / σ)) (hZ_memLp.const_mul β),
      covariance_const_mul_left, covariance_const_mul_right, covariance_self hX_memLp.aemeasurable,
      hX_var, covariance_const_mul_left, covariance_const_mul_right,
      hXZ_indep.covariance_eq_zero hX_memLp hZ_memLp,
      covariance_const_mul_left, covariance_const_mul_right,
      hXZ_indep.symm.covariance_eq_zero hZ_memLp hX_memLp,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_self hZ_memLp.aemeasurable, hZ_var]
    field_simp [hσ.ne', h1β.ne']; ring
  have hYW_indep : Y ⟂ᵢ[P] W := hYW_gauss.indepFun_of_covariance_eq_zero hcov
  let g_cdf : ℝ → UnitIoo := fun w ↦
    ⟨ProbabilityTheory.cdf (gaussianReal 0 1) w,
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w⟩⟩
  have hg_cdf_meas : Measurable g_cdf :=
    ((ProbabilityTheory.monotone_cdf _).measurable).subtype_mk
  have hV_law : HasLaw V unitLebesgue P := by
    have hV_ae : AEMeasurable V P := hg_cdf_meas.comp_aemeasurable hW_law.aemeasurable
    refine ⟨hV_ae, ?_⟩
    have he : MeasurableEmbedding (Subtype.val : UnitIoo → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioo
    refine he.map_injective ?_
    have hcomp : (Subtype.val : UnitIoo → ℝ) ∘ V =
        ProbabilityTheory.cdf (gaussianReal 0 1) ∘ W := rfl
    rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hV_ae, hcomp,
      ← AEMeasurable.map_map_of_aemeasurable
        (ProbabilityTheory.monotone_cdf _).measurable.aemeasurable hW_law.aemeasurable,
      hW_law.map_eq]
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [Measure.cdf_map_eq_volume_restrict, map_coe_unitLebesgue,
      MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have hYV_indep : Y ⟂ᵢ[P] V := hYW_indep.comp measurable_id hg_cdf_meas
  exact ⟨hYW_gauss, hY_law, hW_law, hcov, hYW_indep, hV_law, hYV_indep⟩

/-- Covariance identity for the Gaussian AR(1) kernel: for independent `X ~ gaussMu β σ` and
`U ~ unitLebesgue`, `cov[β X + σ Φ⁻¹(U), (1 - β²) X / σ - β Φ⁻¹(U); P] = 0`. -/
theorem cov_gauss_ar1_eq_zero {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {U : Ω → UnitIoo}
    (hX : HasLaw X (gaussMu β σ) P) (hU : HasLaw U unitLebesgue P) (hIndep : X ⟂ᵢ[P] U) :
    cov[fun ω ↦ β * X ω + σ * (gaussianReal 0 1).quantile (U ω : ℝ),
        fun ω ↦ (1 - β ^ 2) * X ω / σ - β * (gaussianReal 0 1).quantile (U ω : ℝ); P] = 0 :=
  (gauss_ar1_covariance_and_indep hβ hσ hX hU hIndep).2.2.2.1

/-- The Gaussian AR(1) involution `gaussH β σ` preserves `(gaussMu β σ).prod unitLebesgue`. -/
theorem map_gaussH_eq {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ) :
    ((gaussMu β σ).prod unitLebesgue).map (gaussH β σ) = (gaussMu β σ).prod unitLebesgue := by
  have hfst : HasLaw (Prod.fst : ℝ × UnitIoo → ℝ) (gaussMu β σ)
      ((gaussMu β σ).prod unitLebesgue) :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hsnd : HasLaw (Prod.snd : ℝ × UnitIoo → UnitIoo) unitLebesgue
      ((gaussMu β σ).prod unitLebesgue) :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hind : (Prod.fst : ℝ × UnitIoo → ℝ) ⟂ᵢ[(gaussMu β σ).prod unitLebesgue] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  obtain ⟨_, hY, _, _, _, hV, hYV⟩ := gauss_ar1_covariance_and_indep hβ hσ hfst hsnd hind
  exact (hYV.hasLaw_prod hY hV).map_eq

/-- For `|β| < 1` and `σ > 0`, `gaussK β σ` is `gaussMu β σ`-reversible. -/
theorem isReversible_gaussK {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ) :
    (gaussK β σ).IsReversible (gaussMu β σ) := by
  rw [← randFunKernel_gaussF_eq β σ]
  exact isReversible_randFunKernel_of_involutive_measurePreserving
    (measurable_gaussF β σ) (measurable_gaussG β σ)
    (involutive_gaussH β hσ) (map_gaussH_eq hβ hσ)

/-- For `|β| < 1` and `σ > 0`, `gaussMu β σ` is stationary for `gaussK β σ`. -/
theorem invariant_gaussK {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ) :
    (gaussK β σ).Invariant (gaussMu β σ) :=
  (isReversible_gaussK hβ hσ).invariant

/-- Transport of `gaussK β σ` onto `OpenIvl ⊥ ⊤` via `openIvlUnivEquiv`. -/
noncomputable def gaussKOpenIvl (β σ : ℝ) :
    Kernel (OpenIvl (⊥ : EReal) (⊤ : EReal)) (OpenIvl (⊥ : EReal) (⊤ : EReal)) :=
  ((gaussK β σ).map openIvlUnivEquiv.symm).comap openIvlUnivEquiv openIvlUnivEquiv.measurable

/-- `gaussKOpenIvl β σ` is a Markov kernel. -/
instance isMarkovKernel_gaussKOpenIvl (β σ : ℝ) : IsMarkovKernel (gaussKOpenIvl β σ) where
  isProbabilityMeasure x := by
    rw [gaussKOpenIvl, Kernel.comap_apply, Kernel.map_apply _ openIvlUnivEquiv.symm.measurable]
    infer_instance

/-- Transport of `gaussMu β σ` onto `OpenIvl ⊥ ⊤` via `openIvlUnivEquiv.symm`. -/
noncomputable def gaussMuOpenIvl (β σ : ℝ) : Measure (OpenIvl (⊥ : EReal) (⊤ : EReal)) :=
  (gaussMu β σ).map openIvlUnivEquiv.symm

/-- `gaussMuOpenIvl β σ` is a probability measure. -/
instance isProbabilityMeasure_gaussMuOpenIvl (β σ : ℝ) :
    IsProbabilityMeasure (gaussMuOpenIvl β σ) :=
  inferInstanceAs (IsProbabilityMeasure ((gaussMu β σ).map openIvlUnivEquiv.symm))

/-- Pushing `gaussKOpenIvl β σ x` forward to `ℝ` recovers `gaussK β σ x.1`. -/
theorem map_coe_gaussKOpenIvl (β σ : ℝ) (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) :
    (gaussKOpenIvl β σ x).map Subtype.val = gaussK β σ x.1 := by
  rw [gaussKOpenIvl, Kernel.comap_apply, Kernel.map_apply _ openIvlUnivEquiv.symm.measurable,
    openIvlUnivEquiv_apply]
  change ((gaussK β σ x.1).map openIvlUnivEquiv.symm).map openIvlUnivEquiv = gaussK β σ x.1
  rw [Measure.map_map openIvlUnivEquiv.measurable openIvlUnivEquiv.symm.measurable]
  simp

/-- `kernelCdf (gaussKOpenIvl β σ) x` equals `cdf (gaussK β σ x.1)`. -/
theorem kernelCdf_gaussKOpenIvl (β σ : ℝ) (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) (y : ℝ) :
    kernelCdf (gaussKOpenIvl β σ) x y = ProbabilityTheory.cdf (gaussK β σ x.1) y := by
  rw [kernelCdf_def, map_coe_gaussKOpenIvl]

/-- Continuity of `kernelCdf (gaussKOpenIvl β σ) x` on `OpenIvl ⊥ ⊤` for `0 < σ`. -/
theorem continuousOn_kernelCdf_gaussKOpenIvl (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ x : OpenIvl (⊥ : EReal) (⊤ : EReal),
      ContinuousOn (kernelCdf (gaussKOpenIvl β σ) x) (OpenIvl (⊥ : EReal) (⊤ : EReal)) := by
  intro x
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    exact hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have _ : NullSingletonClass (gaussK β σ x.1) := nullSingletonClass_gaussianReal hv
  have hcont : Continuous (kernelCdf (gaussKOpenIvl β σ) x) := by
    rw [kernelCdf_apply]
    simp_rw [map_coe_gaussKOpenIvl]
    exact Measure.continuous_cdf_of_noAtoms _
  exact hcont.continuousOn

/-- Strict monotonicity of `kernelCdf (gaussKOpenIvl β σ) x` on `OpenIvl ⊥ ⊤` for `0 < σ`. -/
theorem strictMonoOn_kernelCdf_gaussKOpenIvl (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ x : OpenIvl (⊥ : EReal) (⊤ : EReal),
      StrictMonoOn (kernelCdf (gaussKOpenIvl β σ) x) (OpenIvl (⊥ : EReal) (⊤ : EReal)) := by
  intro x
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    exact hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hsm : StrictMono (kernelCdf (gaussKOpenIvl β σ) x) := by
    intro y₁ y₂ hy
    rw [kernelCdf_gaussKOpenIvl, kernelCdf_gaussKOpenIvl, gaussK_apply]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal (β * x.1) hv hy
  exact hsm.strictMonoOn _

/-- Bridge between `skF (gaussKOpenIvl β σ)` and `gaussF β σ` via
`TauCeti.Probability.quantile_gaussianReal_eq_add_mul`. -/
theorem coe_skF_gaussKOpenIvl (β : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) (u : UnitIoo) :
    (skF (gaussKOpenIvl β σ) (x, u) : ℝ) = gaussF β σ (x.1, u) := by
  rw [coe_skF, kernelCdf_apply]
  simp_rw [map_coe_gaussKOpenIvl]
  rw [ProbabilityTheory.genInvCdf_cdf, gaussK_apply,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul (β * x.1)
      (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u.2,
    NNReal.coe_mk, Real.sqrt_sq hσ.le, gaussF_apply]

/-- Bridge between `augmentationFun (skF (gaussKOpenIvl β σ))` and `gaussG β σ` via
`TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one`. -/
theorem augmentationFun_skF_gaussKOpenIvl (β : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : OpenIvl (⊥ : EReal) (⊤ : EReal)) (u : UnitIoo) :
    augmentationFun (skF (gaussKOpenIvl β σ)) (x, u) = gaussG β σ (x.1, u) := by
  refine Subtype.ext ?_
  rw [coe_augmentationFun_skF (gaussKOpenIvl β σ)
      (continuousOn_kernelCdf_gaussKOpenIvl β hσ)
      (strictMonoOn_kernelCdf_gaussKOpenIvl β hσ),
    kernelCdf_gaussKOpenIvl, coe_skF_gaussKOpenIvl β hσ,
    cdf_gaussK β hσ, gaussF_apply, coe_gaussG]
  congr 1
  field_simp [hσ.ne']
  ring

/-- `gaussKOpenIvl β σ` is `gaussMuOpenIvl β σ`-reversible for `|β| < 1` and `σ > 0`. -/
theorem isReversible_gaussKOpenIvl {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ) :
    (gaussKOpenIvl β σ).IsReversible (gaussMuOpenIvl β σ) := by
  have hrev := isReversible_gaussK hβ hσ
  intro A B hA hB
  let A' : Set ℝ := openIvlUnivEquiv.symm ⁻¹' A
  let B' : Set ℝ := openIvlUnivEquiv.symm ⁻¹' B
  have hA' : MeasurableSet A' := openIvlUnivEquiv.symm.measurable hA
  have hB' : MeasurableSet B' := openIvlUnivEquiv.symm.measurable hB
  have lhs_eq : ∫⁻ x in A, gaussKOpenIvl β σ x B ∂gaussMuOpenIvl β σ =
      ∫⁻ y in A', gaussK β σ y B' ∂gaussMu β σ := by
    rw [gaussMuOpenIvl, Measure.restrict_map openIvlUnivEquiv.symm.measurable hA,
      lintegral_map (Kernel.measurable_coe _ hB) openIvlUnivEquiv.symm.measurable]
    congr 1 with y
    rw [gaussKOpenIvl, Kernel.comap_apply, Kernel.map_apply _ openIvlUnivEquiv.symm.measurable,
      Measure.map_apply openIvlUnivEquiv.symm.measurable hB]
    simp [B']
  have rhs_eq : ∫⁻ x in B, gaussKOpenIvl β σ x A ∂gaussMuOpenIvl β σ =
      ∫⁻ y in B', gaussK β σ y A' ∂gaussMu β σ := by
    rw [gaussMuOpenIvl, Measure.restrict_map openIvlUnivEquiv.symm.measurable hB,
      lintegral_map (Kernel.measurable_coe _ hA) openIvlUnivEquiv.symm.measurable]
    congr 1 with y
    rw [gaussKOpenIvl, Kernel.comap_apply, Kernel.map_apply _ openIvlUnivEquiv.symm.measurable,
      Measure.map_apply openIvlUnivEquiv.symm.measurable hA]
    simp [A']
  rw [lhs_eq, rhs_eq]
  exact hrev hA' hB'

/-- Rosenblatt conditional CDF for the Gaussian AR(1) kernel recovers `Φ((x - β y) / σ)`. -/
theorem rosenblattCdf_gaussKOpenIvl_ae_eq {β σ : ℝ} (hβ : |β| < 1) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → OpenIvl (⊥ : EReal) (⊤ : EReal)} {U : Ω → UnitIoo}
    (hX : HasLaw X (gaussMuOpenIvl β σ) P) (hU : HasLaw U unitLebesgue P)
    (hIndep : X ⟂ᵢ[P] U) :
    ∀ᵐ y ∂gaussMuOpenIvl β σ, ∀ x : ℝ,
      rosenblattCdf X (fun ω ↦ skF (gaussKOpenIvl β σ) (X ω, U ω)) P y x =
        ProbabilityTheory.cdf (gaussianReal 0 1) ((x - β * y.1) / σ) := by
  filter_upwards [rosenblattCdf_ae_eq (gaussKOpenIvl β σ) (isReversible_gaussKOpenIvl hβ hσ)
      hX hU hIndep] with y hy x
  rw [hy x, kernelCdf_gaussKOpenIvl, cdf_gaussK β hσ]

end GaussianAR1

end Papers.arxiv_2408_08646
