module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Foundations: Infinite-Dimensional Hypercube, Monotone Sequence Spaces, and (b, ε)-Holomorphy

This module formalizes the foundational domain, measure, sequence spaces, Banach-space
complexification bridge, Bernstein polyellipses, and `(b, ε)`-holomorphy function classes from
Sections 2 and 3 of Adcock, Brugiapaglia, Dexter, and Moraga (`arXiv:2404.03761v1`).

## Main declarations

* **Domain and uniform product measure**: `UnitCubeInf`,
  `compactSpace_unitCubeInf`, `metrizableSpace_unitCubeInf`,
  `borelSpace_unitCubeInf`, `polishSpace_unitCubeInf`,
  `uniformIntervalMeasure`, `integral_uniformIntervalMeasure`,
  `integral_uniformIntervalMeasure_real`, `uniformCubeMeasure`,
  `unitCubeToReal`, `unitCubeToComplex`.
* **Sequence spaces and monotone `ℓ^p_M(ℕ)`**: `InLpSeq`,
  `lpNorm`, `InLInfSeq`, `lInfNorm`,
  `InLpSeq.mono_exponent`, `lpNorm_mono_exponent`,
  `minimalMonotoneMajorant`, `minimalMonotoneMajorant_nonneg`,
  `abs_le_minimalMonotoneMajorant`,
  `antitone_minimalMonotoneMajorant`,
  `minimalMonotoneMajorant_le_of_antitone`,
  `minimalMonotoneMajorant_eq_self`, `InMonotoneLp`,
  `monotoneLpNorm`, `InMonotoneLp.inLpSeq`,
  `lpNorm_le_monotoneLpNorm`.
* **Complexification bridge**: `complexifyRealEquiv`, identifying the Taylor-normed
  complexification `TauCeti.Complexification ℝ` isometrically and `ℂ`-linearly with `ℂ`.
* **Bernstein ellipses, polyellipses, and holomorphy classes**:
  `closedBernsteinEllipse`, `closedBernsteinEllipse_one`,
  `closedBernsteinEllipse_eq_closure`, `bernsteinExcess`,
  `closedBernsteinPolyellipse`, `openBernsteinPolyellipse`,
  `bernsteinRegion`, `bernsteinRegion_anti`,
  `IsLInfOpen`, `IsCoordHolomorphicOn`,
  `HasHolomorphicExtension`, `HasBoundedHolomorphicExtension`,
  `IsBEpsHolomorphic`, `InHoloClass`,
  `InHoloClassLp`, `InHoloClassMonotoneLp`,
  `InHoloClassMonotoneLp.inHoloClassLp`, `InHoloClass.mono`,
  `inHoloClass_real_iff`, `isBEpsHolomorphic_finDim`,
  `continuous_of_inHoloClass`, `norm_sub_le_of_inHoloClass`,
  `eq_const_of_inHoloClass_zero`.
* **Non-vacuity witnesses**: `exists_inHoloClass_nontrivial`,
  `exists_inHoloClassMonotoneLp_nontrivial`.

## Source correspondence

`adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
* Section 2: `UnitCubeInf`, `uniformIntervalMeasure`,
  `uniformCubeMeasure`, `InLpSeq`, `lpNorm`, `InLInfSeq`, `lInfNorm`,
  Eq. (2.3) (`minimalMonotoneMajorant`), Eq. (2.4) (`InMonotoneLp`,
  `monotoneLpNorm`).
* Section 3.1: Definition 3.1 (`IsCoordHolomorphicOn`), Definition 3.2
  (`HasHolomorphicExtension`, `HasBoundedHolomorphicExtension`), Definition 3.3
  (Eq. (3.1): `closedBernsteinEllipse`,
  `bernsteinExcess`, `closedBernsteinPolyellipse`, `bernsteinRegion`, `IsBEpsHolomorphic`,
  `InHoloClass`), Remark 3.4 (`isBEpsHolomorphic_finDim`).
* Section 3.4: `InHoloClassLp`, Eq. (3.8)
  (`InHoloClassMonotoneLp`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

/-! ### 1. Domain `UnitCubeInf`, Uniform Product Measure, and Embeddings -/

/-- The infinite-dimensional hypercube `U = [-1, 1]^ℕ`, equipped with the product topology and
Borel sigma-algebra. -/
abbrev UnitCubeInf := ℕ → Set.Icc (-1 : ℝ) 1

/-- `UnitCubeInf` is compact by Tychonoff's theorem. -/
theorem compactSpace_unitCubeInf : CompactSpace UnitCubeInf := inferInstance

/-- `UnitCubeInf` is metrizable as a countable product of metric spaces. -/
theorem metrizableSpace_unitCubeInf : TopologicalSpace.MetrizableSpace UnitCubeInf :=
  inferInstance

/-- `UnitCubeInf` carries the Borel sigma-algebra of the product topology. -/
theorem borelSpace_unitCubeInf : BorelSpace UnitCubeInf := inferInstance

/-- `UnitCubeInf` is a Polish space (second-countable and completely metrizable). -/
theorem polishSpace_unitCubeInf : PolishSpace UnitCubeInf := by
  let _ : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace UnitCubeInf := inferInstance
  infer_instance

/-- The uniform probability measure `(1 / 2) • volume` on `[-1, 1]`, restricted to the subtype
`Set.Icc (-1 : ℝ) 1`. -/
@[expose] noncomputable def uniformIntervalMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  (1 / 2 : ℝ≥0∞) • Measure.comap Subtype.val volume

theorem uniformIntervalMeasure_def :
    uniformIntervalMeasure = (1 / 2 : ℝ≥0∞) • Measure.comap Subtype.val volume := rfl

/-- `uniformIntervalMeasure` is a probability measure on `[-1, 1]`. -/
scoped instance instIsProbabilityMeasureUniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure := by
  constructor
  rw [uniformIntervalMeasure_def, smul_apply, smul_eq_mul,
    Measure.comap_apply _ Subtype.coe_injective (fun _ hs ↦ measurableSet_Icc.subtype_image hs) _
      MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Real.volume_Icc, show (1 - (-1 : ℝ)) = 2 by norm_num, ENNReal.ofReal_ofNat, one_div]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Integration of `f : ℝ → E` against `uniformIntervalMeasure` equals
`(1 / 2) • ∫ t in (-1)..1, f t`. -/
theorem integral_uniformIntervalMeasure_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x : Set.Icc (-1 : ℝ) 1, f x ∂uniformIntervalMeasure =
      (1 / 2 : ℝ) • ∫ t in (-1 : ℝ)..1, f t := by
  rw [uniformIntervalMeasure_def, integral_smul_measure,
    integral_subtype_comap measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp

/-- Integration bridge for `g : Set.Icc (-1 : ℝ) 1 → E` coinciding with `g' : ℝ → E` on
`[-1, 1]`. -/
theorem integral_uniformIntervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Set.Icc (-1 : ℝ) 1 → E} {g' : ℝ → E} (hg : ∀ x : Set.Icc (-1 : ℝ) 1, g x = g' x) :
    ∫ x : Set.Icc (-1 : ℝ) 1, g x ∂uniformIntervalMeasure =
      (1 / 2 : ℝ) • ∫ t in (-1 : ℝ)..1, g' t := by
  rw [show g = fun x : Set.Icc (-1 : ℝ) 1 ↦ g' x from funext hg,
    integral_uniformIntervalMeasure_coe]

/-- Real-valued specialization of the `uniformIntervalMeasure` integral bridge. -/
theorem integral_uniformIntervalMeasure_real {g : Set.Icc (-1 : ℝ) 1 → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ x : Set.Icc (-1 : ℝ) 1, g x = g' x) :
    ∫ x : Set.Icc (-1 : ℝ) 1, g x ∂uniformIntervalMeasure =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, g' t := by
  simpa only [smul_eq_mul] using integral_uniformIntervalMeasure hg

/-- The uniform infinite product probability measure `ϱ = ⨂_{j ∈ ℕ} uniformIntervalMeasure` on
`UnitCubeInf`. -/
@[expose] noncomputable def uniformCubeMeasure : Measure UnitCubeInf :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformIntervalMeasure)

theorem uniformCubeMeasure_def :
    uniformCubeMeasure = Measure.infinitePi (fun _ : ℕ ↦ uniformIntervalMeasure) := rfl

/-- `uniformCubeMeasure` is a probability measure on `UnitCubeInf`. -/
scoped instance instIsProbabilityMeasureUniformCubeMeasure :
    IsProbabilityMeasure uniformCubeMeasure := by rw [uniformCubeMeasure_def]; infer_instance

/-- Every coordinate marginal of `uniformCubeMeasure` is `uniformIntervalMeasure`. -/
theorem uniformCubeMeasure_map_eval (j : ℕ) :
    uniformCubeMeasure.map (fun y : UnitCubeInf ↦ y j) = uniformIntervalMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformIntervalMeasure) j

/-- Canonical embedding `UnitCubeInf → (ℕ → ℝ)` forgetting the `[-1, 1]` bounds. -/
@[expose] def unitCubeToReal (y : UnitCubeInf) : ℕ → ℝ := fun j ↦ (y j : ℝ)

theorem unitCubeToReal_def (y : UnitCubeInf) : unitCubeToReal y = fun j ↦ (y j : ℝ) := rfl

@[simp, grind =]
theorem unitCubeToReal_apply (y : UnitCubeInf) (j : ℕ) : unitCubeToReal y j = (y j : ℝ) := rfl

@[fun_prop] theorem continuous_unitCubeToReal : Continuous unitCubeToReal :=
  continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)

@[fun_prop] theorem measurable_unitCubeToReal : Measurable unitCubeToReal :=
  continuous_unitCubeToReal.measurable

theorem unitCubeToReal_injective : Function.Injective unitCubeToReal := fun _ _ h ↦ by
  ext j; exact congrArg (fun f : ℕ → ℝ ↦ f j) h

/-- Canonical embedding `UnitCubeInf → (ℕ → ℂ)` into complex sequence space. -/
@[expose] def unitCubeToComplex (y : UnitCubeInf) : ℕ → ℂ := fun j ↦ ((y j : ℝ) : ℂ)

theorem unitCubeToComplex_def (y : UnitCubeInf) :
    unitCubeToComplex y = fun j ↦ ((y j : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem unitCubeToComplex_apply (y : UnitCubeInf) (j : ℕ) :
    unitCubeToComplex y j = ((y j : ℝ) : ℂ) := rfl

theorem unitCubeToComplex_eq_ofReal_comp (y : UnitCubeInf) :
    unitCubeToComplex y = Complex.ofReal ∘ unitCubeToReal y := rfl

@[simp]
theorem unitCubeToComplex_update (y : UnitCubeInf) (j : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    unitCubeToComplex (Function.update y j x) =
      Function.update (unitCubeToComplex y) j (x : ℂ) := by
  ext k; rcases eq_or_ne k j with rfl | hk <;> [simp; simp [hk]]

@[fun_prop] theorem continuous_unitCubeToComplex : Continuous unitCubeToComplex :=
  continuous_pi fun j ↦
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply j))

@[fun_prop] theorem measurable_unitCubeToComplex : Measurable unitCubeToComplex :=
  continuous_unitCubeToComplex.measurable

theorem unitCubeToComplex_injective : Function.Injective unitCubeToComplex := fun _ _ h ↦ by
  ext j; exact Complex.ofReal_injective (congrArg (fun f : ℕ → ℂ ↦ f j) h)

theorem isCompact_range_unitCubeToComplex : IsCompact (Set.range unitCubeToComplex) :=
  isCompact_range continuous_unitCubeToComplex

/-! ### 2. Sequence Spaces and Monotone `ℓ^p_M(ℕ)` -/

section SequenceSpaces

variable {ι V : Type*} [NormedAddCommGroup V]

/-- Predicate asserting that `c : ι → V` belongs to `ℓ^p(ι; V)`, i.e., `∑ i, ‖c i‖ ^ p < ∞`. -/
@[expose] def InLpSeq (p : ℝ) (c : ι → V) : Prop := Summable (fun i ↦ ‖c i‖ ^ p)

theorem inLpSeq_def (p : ℝ) (c : ι → V) : InLpSeq p c ↔ Summable (fun i ↦ ‖c i‖ ^ p) := Iff.rfl

/-- The `ℓ^p`-quasinorm/norm `(∑' i, ‖c i‖ ^ p) ^ (1 / p)` of `c : ι → V`. -/
@[expose] noncomputable def lpNorm (p : ℝ) (c : ι → V) : ℝ := (∑' i, ‖c i‖ ^ p) ^ (1 / p)

theorem lpNorm_def (p : ℝ) (c : ι → V) : lpNorm p c = (∑' i, ‖c i‖ ^ p) ^ (1 / p) := rfl

/-- Predicate asserting that `c : ι → V` belongs to `ℓ^∞(ι; V)`, i.e., has bounded norms. -/
@[expose] def InLInfSeq (c : ι → V) : Prop := BddAbove (Set.range (fun i ↦ ‖c i‖))

theorem inLInfSeq_def (c : ι → V) :
    InLInfSeq c ↔ BddAbove (Set.range (fun i ↦ ‖c i‖)) := Iff.rfl

/-- The `ℓ^∞` supremum norm `⨆ i, ‖c i‖` of `c : ι → V`. -/
@[expose] noncomputable def lInfNorm (c : ι → V) : ℝ := ⨆ i, ‖c i‖

theorem lInfNorm_def (c : ι → V) : lInfNorm c = ⨆ i, ‖c i‖ := rfl

theorem lpNorm_nonneg (p : ℝ) (c : ι → V) : 0 ≤ lpNorm p c :=
  Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

theorem lInfNorm_nonneg (c : ι → V) : 0 ≤ lInfNorm c := Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_apply_le_lInfNorm {c : ι → V} (hc : InLInfSeq c) (i : ι) : ‖c i‖ ≤ lInfNorm c :=
  le_ciSup hc i

theorem inLpSeq_iff_memℓp {p : ℝ} (hp : 0 < p) {c : ι → V} :
    InLpSeq p c ↔ Memℓp c (ENNReal.ofReal p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [inLpSeq_def, memℓp_gen_iff hp', ENNReal.toReal_ofReal hp.le]

theorem inLInfSeq_iff_memℓp {c : ι → V} : InLInfSeq c ↔ Memℓp c ∞ := (memℓp_infty_iff).symm

/-- Monotonicity of `ℓ^p` sequence membership in the exponent: if `0 < p ≤ q`, then
`InLpSeq p c → InLpSeq q c`. -/
theorem InLpSeq.mono_exponent {p q : ℝ} {c : ι → V} (hp : 0 < p) (hpq : p ≤ q)
    (hc : InLpSeq p c) : InLpSeq q c := by
  rw [inLpSeq_iff_memℓp (hp.trans_le hpq)]
  exact ((inLpSeq_iff_memℓp hp).mp hc).of_exponent_ge (ENNReal.ofReal_le_ofReal hpq)

/-- Monotonicity of the `ℓ^p` norm in the exponent: for `0 < p ≤ q`, `lpNorm q c ≤ lpNorm p c`.
-/
theorem lpNorm_mono_exponent {p q : ℝ} {c : ι → V} (hp : 0 < p) (hpq : p ≤ q)
    (hc : InLpSeq p c) : lpNorm q c ≤ lpNorm p c := by
  have hq : 0 < q := hp.trans_le hpq
  have hqc : InLpSeq q c := hc.mono_exponent hp hpq
  have hsum_eq : ∑' i, ‖c i‖ ^ p = lpNorm p c ^ p := by
    rw [lpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rcases eq_or_lt_of_le (lpNorm_nonneg p c) with hS0 | hS_pos
  · have hsum0 : ∑' i, ‖c i‖ ^ p = 0 := by rw [hsum_eq, ← hS0, Real.zero_rpow hp.ne']
    have hc0 : ∀ i, c i = 0 := fun i ↦ norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _)
      hp.ne').mp (le_antisymm (hsum0 ▸ hc.le_tsum i fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)))
    have hq0 : lpNorm q c = 0 := by
      simp [lpNorm_def, hc0, Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]
    linarith
  · have hle_one : ∀ i, ‖c i‖ / lpNorm p c ≤ 1 := fun i ↦ by
      have hi_le : (‖c i‖ / lpNorm p c) ^ p ≤ 1 := by
        rw [Real.div_rpow (norm_nonneg (c i)) hS_pos.le]
        exact (div_le_one (Real.rpow_pos_of_pos hS_pos p)).mpr
          (hsum_eq ▸ hc.le_tsum i fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      by_contra! hgt; linarith [Real.one_lt_rpow hgt hp]
    have hpow_le : ∀ i, (‖c i‖ / lpNorm p c) ^ q ≤ (‖c i‖ / lpNorm p c) ^ p := fun i ↦ by
      rcases eq_or_lt_of_le (div_nonneg (norm_nonneg (c i)) hS_pos.le) with h0 | hpos
      · rw [← h0, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos (hle_one i) hpq
    have hdiv_p : (fun i ↦ (‖c i‖ / lpNorm p c) ^ p) = fun i ↦ ‖c i‖ ^ p / lpNorm p c ^ p :=
      funext fun i ↦ Real.div_rpow (norm_nonneg (c i)) hS_pos.le p
    have hdiv_q : (fun i ↦ (‖c i‖ / lpNorm p c) ^ q) = fun i ↦ ‖c i‖ ^ q / lpNorm p c ^ q :=
      funext fun i ↦ Real.div_rpow (norm_nonneg (c i)) hS_pos.le q
    have htsum_div := (hdiv_q ▸ hqc.div_const _).tsum_le_tsum hpow_le (hdiv_p ▸ hc.div_const _)
    have htsum_q : ∑' i, ‖c i‖ ^ q ≤ lpNorm p c ^ q := by
      refine (div_le_one (Real.rpow_pos_of_pos hS_pos q)).mp ?_
      rw [← tsum_div_const, ← hdiv_q]
      exact htsum_div.trans_eq (by
        rw [hdiv_p, tsum_div_const, hsum_eq, div_self (Real.rpow_pos_of_pos hS_pos p).ne'])
    calc lpNorm q c ≤ (lpNorm p c ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
            htsum_q (one_div_nonneg.mpr hq.le)
      _ = lpNorm p c := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem InLpSeq.inLInfSeq {p : ℝ} (hp : 0 < p) {c : ι → V} (hc : InLpSeq p c) : InLInfSeq c :=
  inLInfSeq_iff_memℓp.mpr (((inLpSeq_iff_memℓp hp).mp hc).of_exponent_ge le_top)

theorem InLpSeq.of_norm_le {W : Type*} [NormedAddCommGroup W] {p : ℝ} (hp : 0 ≤ p)
    {c : ι → V} {d : ι → W} (hd : InLpSeq p d) (hcd : ∀ i, ‖c i‖ ≤ ‖d i‖) : InLpSeq p c :=
  Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (fun i ↦ Real.rpow_le_rpow (norm_nonneg _) (hcd i) hp) hd

theorem lpNorm_le_of_le {W : Type*} [NormedAddCommGroup W] {p : ℝ} (hp : 0 ≤ p)
    {c : ι → V} {d : ι → W} (hd : InLpSeq p d) (hcd : ∀ i, ‖c i‖ ≤ ‖d i‖) :
    lpNorm p c ≤ lpNorm p d :=
  Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    ((hd.of_norm_le hp hcd).tsum_le_tsum
      (fun i ↦ Real.rpow_le_rpow (norm_nonneg _) (hcd i) hp) hd) (one_div_nonneg.mpr hp)

theorem inLpSeq_of_finset_support {p : ℝ} (hp : 0 < p) {c : ι → V} (s : Finset ι)
    (hs : ∀ i, i ∉ s → c i = 0) : InLpSeq p c :=
  summable_of_ne_finset_zero (s := s) fun i hi ↦ by rw [hs i hi, norm_zero, Real.zero_rpow hp.ne']

end SequenceSpaces

section MonotoneLp

/-- The minimal monotone majorant `z̃_i = sup_{j ≥ i} |z_j|` of a real sequence `z : ℕ → ℝ`. -/
@[expose] noncomputable def minimalMonotoneMajorant (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ⨆ j : {j : ℕ // i ≤ j}, |z j.1|

theorem minimalMonotoneMajorant_def (z : ℕ → ℝ) (i : ℕ) :
    minimalMonotoneMajorant z i = ⨆ j : {j : ℕ // i ≤ j}, |z j.1| := rfl

theorem minimalMonotoneMajorant_nonneg (z : ℕ → ℝ) (i : ℕ) : 0 ≤ minimalMonotoneMajorant z i :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma bddAbove_tail_abs {z : ℕ → ℝ} (hz : InLInfSeq z) (i : ℕ) :
    BddAbove (Set.range fun j : {j : ℕ // i ≤ j} ↦ |z j.1|) := by
  rcases hz with ⟨M, hM⟩; exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨j.1, rfl⟩⟩

theorem abs_le_minimalMonotoneMajorant_of_le {z : ℕ → ℝ} (hz : InLInfSeq z) {i j : ℕ}
    (hij : i ≤ j) : |z j| ≤ minimalMonotoneMajorant z i :=
  le_ciSup (bddAbove_tail_abs hz i) ⟨j, hij⟩

theorem abs_le_minimalMonotoneMajorant {z : ℕ → ℝ} (hz : InLInfSeq z) (i : ℕ) :
    |z i| ≤ minimalMonotoneMajorant z i := abs_le_minimalMonotoneMajorant_of_le hz le_rfl

theorem antitone_minimalMonotoneMajorant {z : ℕ → ℝ} (hz : InLInfSeq z) :
    Antitone (minimalMonotoneMajorant z) := fun _ _ hik ↦
  ciSup_le fun j ↦ abs_le_minimalMonotoneMajorant_of_le hz (hik.trans j.2)

theorem minimalMonotoneMajorant_le_of_antitone {z m : ℕ → ℝ} (hm : Antitone m)
    (hzm : ∀ j, |z j| ≤ m j) (i : ℕ) : minimalMonotoneMajorant z i ≤ m i :=
  ciSup_le fun j ↦ (hzm j.1).trans (hm j.2)

private lemma inLInfSeq_of_antitone_nonneg {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_anti : Antitone z) : InLInfSeq z :=
  ⟨z 0, by rintro _ ⟨j, rfl⟩; simpa [Real.norm_eq_abs, abs_of_nonneg (hz_nn j)] using
    hz_anti (Nat.zero_le j)⟩

theorem minimalMonotoneMajorant_eq_self {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_anti : Antitone z) (i : ℕ) : minimalMonotoneMajorant z i = z i :=
  le_antisymm (minimalMonotoneMajorant_le_of_antitone hz_anti
      (fun j ↦ by rw [abs_of_nonneg (hz_nn j)]) i)
    ((abs_of_nonneg (hz_nn i)).symm ▸
      abs_le_minimalMonotoneMajorant (inLInfSeq_of_antitone_nonneg hz_nn hz_anti) i)

/-- Predicate asserting membership in the monotone sequence space `ℓ^p_M(ℕ)`. -/
@[expose] def InMonotoneLp (p : ℝ) (z : ℕ → ℝ) : Prop :=
  InLInfSeq z ∧ InLpSeq p (minimalMonotoneMajorant z)

theorem inMonotoneLp_def (p : ℝ) (z : ℕ → ℝ) :
    InMonotoneLp p z ↔ InLInfSeq z ∧ InLpSeq p (minimalMonotoneMajorant z) := Iff.rfl

/-- The monotone `ℓ^p_M(ℕ)` quasinorm/norm `‖z‖_{p, M} = ‖z̃‖_p`. -/
@[expose] noncomputable def monotoneLpNorm (p : ℝ) (z : ℕ → ℝ) : ℝ :=
  lpNorm p (minimalMonotoneMajorant z)

theorem monotoneLpNorm_def (p : ℝ) (z : ℕ → ℝ) :
    monotoneLpNorm p z = lpNorm p (minimalMonotoneMajorant z) := rfl

theorem monotoneLpNorm_nonneg (p : ℝ) (z : ℕ → ℝ) : 0 ≤ monotoneLpNorm p z := lpNorm_nonneg p _

theorem InMonotoneLp.inLpSeq {p : ℝ} (hp : 0 ≤ p) {z : ℕ → ℝ} (hz : InMonotoneLp p z) :
    InLpSeq p z :=
  hz.2.of_norm_le hp fun i ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (minimalMonotoneMajorant_nonneg z i)]
    exact abs_le_minimalMonotoneMajorant hz.1 i

theorem lpNorm_le_monotoneLpNorm {p : ℝ} (hp : 0 ≤ p) {z : ℕ → ℝ} (hz : InMonotoneLp p z) :
    lpNorm p z ≤ monotoneLpNorm p z :=
  lpNorm_le_of_le hp hz.2 fun i ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (minimalMonotoneMajorant_nonneg z i)]
    exact abs_le_minimalMonotoneMajorant hz.1 i

theorem InMonotoneLp.mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {z : ℕ → ℝ}
    (hz : InMonotoneLp p z) : InMonotoneLp q z := ⟨hz.1, hz.2.mono_exponent hp hpq⟩

theorem inMonotoneLp_of_antitone {p : ℝ} {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_anti : Antitone z) (hz_lp : InLpSeq p z) : InMonotoneLp p z :=
  ⟨inLInfSeq_of_antitone_nonneg hz_nn hz_anti,
    (show minimalMonotoneMajorant z = z from
      funext (minimalMonotoneMajorant_eq_self hz_nn hz_anti)).symm ▸ hz_lp⟩

theorem monotoneLpNorm_eq_lpNorm_of_antitone {p : ℝ} {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_anti : Antitone z) : monotoneLpNorm p z = lpNorm p z := by
  rw [monotoneLpNorm_def, show minimalMonotoneMajorant z = z from
    funext (minimalMonotoneMajorant_eq_self hz_nn hz_anti)]

end MonotoneLp

/-! ### 3. Complexification Bridge -/

/-- The Taylor norm on `TauCeti.Complexification ℝ` coincides with `‖⟨z.re, z.im⟩‖` in `ℂ`. -/
theorem norm_complexification_real_eq (z : TauCeti.Complexification ℝ) :
    ‖(⟨z.re, z.im⟩ : ℂ)‖ = ‖z‖ := by
  let ζ : ℂ := ⟨z.re, z.im⟩
  have hrot : ∀ w : Circle, ((w : ℂ) • z).re = ((w : ℂ) * ζ).re := fun w ↦ by
    simp [ζ, TauCeti.Complexification.smul_re, Complex.mul_re]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne ζ 0 with hζ | hζ
    · simp [ζ, hζ, norm_nonneg]
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      let w₀ : Circle := ⟨starRingEnd ℂ ζ / (‖ζ‖ : ℂ), by
        simp [Submonoid.unitSphere, hnorm_pos.ne']⟩
      have hmul : ((w₀ : ℂ) * ζ) = (‖ζ‖ : ℂ) := by
        calc (w₀ : ℂ) * ζ = (ζ * starRingEnd ℂ ζ) / (‖ζ‖ : ℂ) := by dsimp [w₀]; ring
          _ = ((‖ζ‖ ^ 2 / ‖ζ‖ : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_pow]
          _ = (‖ζ‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
      have hre : ‖((w₀ : ℂ) • z).re‖ = ‖ζ‖ := by
        rw [hrot w₀, hmul, Complex.ofReal_re, Real.norm_of_nonneg hnorm_pos.le]
      exact hre ▸ TauCeti.Complexification.norm_circle_smul_re_le w₀ z
  · refine (TauCeti.Complexification.norm_le_iff).2 fun w ↦ ?_
    rw [hrot w, Real.norm_eq_abs]
    calc |((w : ℂ) * ζ).re| ≤ ‖(w : ℂ) * ζ‖ := Complex.abs_re_le_norm _
      _ = ‖ζ‖ := by simp

/-- Canonical `ℂ`-linear isometric equivalence `TauCeti.Complexification ℝ ≃ₗᵢ[ℂ] ℂ` identifying
the Taylor-normed complexification of `ℝ` with `ℂ`. -/
@[expose] noncomputable def complexifyRealEquiv : TauCeti.Complexification ℝ ≃ₗᵢ[ℂ] ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  map_add' _ _ := rfl
  map_smul' c z := by
    apply Complex.ext
    · simp [TauCeti.Complexification.smul_re, Complex.mul_re]
    · simp [TauCeti.Complexification.smul_im, Complex.mul_im, add_comm]
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' := norm_complexification_real_eq

theorem complexifyRealEquiv_apply (z : TauCeti.Complexification ℝ) :
    complexifyRealEquiv z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [complexifyRealEquiv]

@[simp, grind =]
theorem complexifyRealEquiv_ofReal (r : ℝ) :
    complexifyRealEquiv (TauCeti.Complexification.ofReal r) = (r : ℂ) := by
  apply Complex.ext <;> simp [complexifyRealEquiv]

@[simp]
theorem complexifyRealEquiv_symm_apply (w : ℂ) :
    complexifyRealEquiv.symm w = ⟨w.re, w.im⟩ := rfl

@[grind =]
theorem complexifyRealEquiv_symm_ofReal (r : ℝ) :
    complexifyRealEquiv.symm (r : ℂ) = TauCeti.Complexification.ofReal r := by
  ext <;> simp [Complex.ofReal_re, Complex.ofReal_im]

/-! ### 4. Bernstein Ellipses, Polyellipses, Coordinatewise Holomorphy, and `(b, ε)`-Holomorphy -/

/-- The closed Bernstein ellipse `E_cl(ρ) = { (z + z⁻¹) / 2 : 1 ≤ ‖z‖ ≤ ρ }`. -/
@[expose] def closedBernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {w : ℂ | ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ ∧ Complex.joukowsky z = w}

theorem closedBernsteinEllipse_def (ρ : ℝ) :
    closedBernsteinEllipse ρ =
      {w : ℂ | ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ ∧ Complex.joukowsky z = w} := rfl

/-- At `ρ = 1`, `closedBernsteinEllipse 1` degenerates to the real interval `[-1, 1] ⊂ ℂ`. -/
theorem closedBernsteinEllipse_one :
    closedBernsteinEllipse 1 = Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  rw [← Complex.image_joukowsky_sphere_one]
  ext w
  exact ⟨fun ⟨z, h1, h2, h⟩ ↦ ⟨z, mem_sphere_zero_iff_norm.mpr (le_antisymm h2 h1), h⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨z, (mem_sphere_zero_iff_norm.mp hz).ge,
      (mem_sphere_zero_iff_norm.mp hz).le, h⟩⟩

private lemma closedBernsteinEllipse_eq_image_symm {ρ : ℝ} (hρ : 1 ≤ ρ) :
    closedBernsteinEllipse ρ = Complex.joukowsky '' {z : ℂ | ρ⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  ext w
  refine ⟨fun ⟨z, hz1, hz2, h⟩ ↦ ⟨z, ⟨(inv_le_one_of_one_le₀ hρ).trans hz1, hz2⟩, h⟩, ?_⟩
  rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
  rcases le_or_gt 1 ‖z‖ with h1 | h1
  · exact ⟨z, h1, hz2, rfl⟩
  · have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans_le hz1
    exact ⟨z⁻¹, by rw [norm_inv]; exact (one_le_inv₀ hz_pos).mpr h1.le,
      by rw [norm_inv]; exact (inv_le_comm₀ hρ0 hz_pos).mp hz1, Complex.joukowsky_inv z⟩

theorem isCompact_closedBernsteinEllipse (ρ : ℝ) : IsCompact (closedBernsteinEllipse ρ) := by
  rcases lt_or_ge ρ 1 with hρ | hρ
  · rw [show closedBernsteinEllipse ρ = ∅ from by
      ext w; simp only [closedBernsteinEllipse_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨z, hz1, hz2, _⟩; linarith]
    exact isCompact_empty
  · rw [closedBernsteinEllipse_eq_image_symm hρ]
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
    have hA : IsCompact {z : ℂ | ρ⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} := by
      rw [show {z : ℂ | ρ⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} =
          Metric.closedBall (0 : ℂ) ρ ∩ {z : ℂ | ρ⁻¹ ≤ ‖z‖} by ext z; simp [and_comm]]
      exact (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const continuous_norm)
    exact hA.image_of_continuousOn fun z hz ↦ (Complex.differentiableAt_joukowsky
      (norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans_le hz.1).ne')).continuousAt.continuousWithinAt

theorem isClosed_closedBernsteinEllipse (ρ : ℝ) : IsClosed (closedBernsteinEllipse ρ) :=
  (isCompact_closedBernsteinEllipse ρ).isClosed

/-- For `ρ > 1`, `closedBernsteinEllipse ρ = closure (Complex.bernsteinEllipse ρ)`. -/
theorem closedBernsteinEllipse_eq_closure {ρ : ℝ} (hρ : 1 < ρ) :
    closedBernsteinEllipse ρ = closure (Complex.bernsteinEllipse ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  refine le_antisymm ?_ (closure_minimal ?_ (isClosed_closedBernsteinEllipse ρ))
  · rintro w hw; rw [closedBernsteinEllipse_eq_image_symm hρ.le] at hw
    rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans_le hz1
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let r : ℕ → ℝ := fun n ↦ (1 - t n) * ‖z‖ + t n
    let zseq : ℕ → ℂ := fun n ↦ ((r n / ‖z‖ : ℝ) : ℂ) * z
    have hr_ann : ∀ n : ℕ, ρ⁻¹ < r n ∧ r n < ρ := fun n ↦ by
      have ht0 : 0 < t n := by positivity
      have ht1 : t n < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      constructor <;> dsimp [r] <;> nlinarith
    have hnorm : ∀ n : ℕ, ‖zseq n‖ = r n := fun n ↦ by
      have hr0 : 0 < r n := (inv_pos.mpr hρ0).trans (hr_ann n).1
      dsimp [zseq]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hr0 hz_pos).le,
        div_mul_cancel₀ _ hz_pos.ne']
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_lim : Tendsto r atTop (𝓝 ‖z‖) := by
      have h1 : Tendsto (fun n ↦ (1 - t n) * ‖z‖) atTop (𝓝 ((1 - 0) * ‖z‖)) :=
        (tendsto_const_nhds.sub ht_lim).mul tendsto_const_nhds
      simpa [r] using h1.add ht_lim
    have hz_lim : Tendsto zseq atTop (𝓝 z) := by
      have hdiv := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hr_lim.div_const ‖z‖)).mul (tendsto_const_nhds (x := z))
      rwa [div_self hz_pos.ne', Complex.ofReal_one, one_mul] at hdiv
    have hdj := (Complex.differentiableAt_joukowsky (norm_ne_zero_iff.mp hz_pos.ne')).continuousAt
    exact mem_closure_of_tendsto (hdj.tendsto.comp hz_lim)
      (Eventually.of_forall fun n ↦ Complex.joukowsky_mem_bernsteinEllipse
        (hnorm n ▸ (hr_ann n).1) (hnorm n ▸ (hr_ann n).2))
  · rw [closedBernsteinEllipse_eq_image_symm hρ.le, Complex.bernsteinEllipse_def]
    exact Set.image_mono fun z hz ↦ ⟨hz.1.le, hz.2.le⟩

theorem bernsteinEllipse_subset_closedBernsteinEllipse (ρ : ℝ) :
    Complex.bernsteinEllipse ρ ⊆ closedBernsteinEllipse ρ := by
  rcases lt_or_ge 1 ρ with hρ | hρ
  · exact (closedBernsteinEllipse_eq_closure hρ).symm ▸ subset_closure
  · rw [Complex.bernsteinEllipse_eq_empty_of_le_one hρ]; exact Set.empty_subset _

theorem ofReal_Icc_subset_closedBernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Complex.ofReal '' Set.Icc (-1 : ℝ) 1 ⊆ closedBernsteinEllipse ρ := by
  rw [← Complex.image_joukowsky_sphere_one]
  rintro w ⟨z, hz, rfl⟩
  exact ⟨z, (mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ, rfl⟩

theorem closedBernsteinEllipse_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    closedBernsteinEllipse ρ₁ ⊆ closedBernsteinEllipse ρ₂ :=
  fun _ ⟨z, hz1, hz2, hzw⟩ ↦ ⟨z, hz1, hz2.trans h, hzw⟩

theorem norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ)
    {w : ℂ} (hw : w ∈ closedBernsteinEllipse ρ) : ‖w‖ ≤ Complex.bernsteinSemiMajor ρ := by
  rcases hw with ⟨z, hz1, hz2, rfl⟩
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h1 : ‖Complex.joukowsky z‖ ≤ Complex.bernsteinSemiMajor ‖z‖ := by
    rw [Complex.joukowsky_def, Complex.bernsteinSemiMajor_def, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le z z⁻¹).trans (by rw [norm_inv])) (by positivity)
  have hdiff : Complex.bernsteinSemiMajor ρ - Complex.bernsteinSemiMajor ‖z‖ =
      (ρ - ‖z‖) * (‖z‖ * ρ - 1) / (2 * ρ * ‖z‖) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; field_simp; ring
  have hmul : 1 ≤ ‖z‖ * ρ := by nlinarith
  linarith [show 0 ≤ (ρ - ‖z‖) * (‖z‖ * ρ - 1) / (2 * ρ * ‖z‖) from
    div_nonneg (mul_nonneg (sub_nonneg.mpr hz2) (sub_nonneg.mpr hmul)) (by positivity)]

private lemma exists_complex_sq_eq (u : ℂ) : ∃ s : ℂ, s ^ 2 = u := by
  let x := u.re; let y := u.im; let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hrx : |x| ≤ r := Real.sqrt_sq_eq_abs x ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  let a := Real.sqrt ((r + x) / 2); let sgn : ℝ := if 0 ≤ y then 1 else -1
  let b := sgn * Real.sqrt ((r - x) / 2)
  have ha_sq : a ^ 2 = (r + x) / 2 := Real.sq_sqrt (by linarith [neg_abs_le x])
  have hb_sq : b ^ 2 = (r - x) / 2 := by
    have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> ring
    dsimp [b]; rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (by linarith [le_abs_self x])]
  have hab_sq : (2 * a * b) ^ 2 = y ^ 2 := by
    rw [show (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 by ring, ha_sq, hb_sq]; linarith [hr_sq]
  have hab_sign : 2 * a * b = y := by
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hs0 : 0 ≤ Real.sqrt ((r - x) / 2) := Real.sqrt_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with h | h
    · exact h
    · by_cases hy : 0 ≤ y
      · have hsgn0 : 0 ≤ sgn := by dsimp [sgn]; rw [ite_eq_left hy]; norm_num
        linarith [mul_nonneg (mul_nonneg zero_le_two ha0) (mul_nonneg hsgn0 hs0)]
      · have hsgn0 : sgn ≤ 0 := by dsimp [sgn]; rw [ite_eq_right hy]; norm_num
        linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two ha0)
          (mul_nonpos_of_nonpos_of_nonneg hsgn0 hs0)]
  refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]; linarith [ha_sq, hb_sq]
  · simp only [sq, Complex.mul_im]; linarith [hab_sign]

theorem exists_mem_closedBernsteinEllipse (w : ℂ) : ∃ ρ ≥ 1, w ∈ closedBernsteinEllipse ρ := by
  obtain ⟨s, hs⟩ := exists_complex_sq_eq (w ^ 2 - 1)
  have hmul : (w + s) * (w - s) = 1 := by linear_combination -hs
  have hj : Complex.joukowsky (w + s) = w := by
    rw [Complex.joukowsky_def, inv_eq_of_mul_eq_one_right hmul]; ring
  rcases le_or_gt 1 ‖w + s‖ with h1 | h1
  · exact ⟨‖w + s‖, h1, w + s, h1, le_rfl, hj⟩
  · have hpos : 0 < ‖w + s‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hmul)
    have h1' : 1 ≤ ‖(w + s)⁻¹‖ := by rw [norm_inv]; exact (one_le_inv₀ hpos).mpr h1.le
    exact ⟨‖(w + s)⁻¹‖, h1', (w + s)⁻¹, h1', le_rfl, (Complex.joukowsky_inv (w + s)).trans hj⟩

/-- The Bernstein excess `bernsteinExcess ρ = (ρ + ρ⁻¹) / 2 - 1 = Complex.bernsteinSemiMajor ρ - 1`.
-/
@[expose] noncomputable def bernsteinExcess (ρ : ℝ) : ℝ := Complex.bernsteinSemiMajor ρ - 1

theorem bernsteinExcess_def (ρ : ℝ) : bernsteinExcess ρ = Complex.bernsteinSemiMajor ρ - 1 := rfl

@[simp, grind =]
theorem bernsteinExcess_one : bernsteinExcess 1 = 0 := by simp [bernsteinExcess_def]

theorem bernsteinExcess_eq_sq_div {ρ : ℝ} (hρ : 0 < ρ) :
    bernsteinExcess ρ = (ρ - 1) ^ 2 / (2 * ρ) := by
  rw [bernsteinExcess_def, Complex.bernsteinSemiMajor_def]; field_simp; ring

theorem bernsteinExcess_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ bernsteinExcess ρ := by
  rw [bernsteinExcess_eq_sq_div (zero_lt_one.trans_le hρ)]; positivity

theorem bernsteinExcess_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinExcess ρ := by
  rw [bernsteinExcess_eq_sq_div (zero_lt_one.trans hρ)]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) (by positivity)

theorem bernsteinExcess_strictMono : StrictMonoOn bernsteinExcess (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans hxy
  have hmul : 1 < x * y := by have : 1 ≤ x := hx; have : 1 < y := this.trans_lt hxy; nlinarith
  have hdiff : bernsteinExcess y - bernsteinExcess x = (y - x) * (x * y - 1) / (2 * x * y) := by
    rw [bernsteinExcess_def, bernsteinExcess_def, Complex.bernsteinSemiMajor_def,
      Complex.bernsteinSemiMajor_def]; field_simp; ring
  linarith [show 0 < (y - x) * (x * y - 1) / (2 * x * y) from
    div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hmul)) (by positivity)]

theorem bernsteinExcess_mono {ρ₁ ρ₂ : ℝ} (h₁ : 1 ≤ ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) :
    bernsteinExcess ρ₁ ≤ bernsteinExcess ρ₂ :=
  bernsteinExcess_strictMono.monotoneOn h₁ (h₁.trans h₁₂) h₁₂

/-- Explicit right inverse `t ↦ 1 + t + √((1 + t)^2 - 1)` to `bernsteinExcess` on `[0, ∞)`. -/
@[expose] noncomputable def invBernsteinExcess (t : ℝ) : ℝ := 1 + t + Real.sqrt ((1 + t) ^ 2 - 1)

theorem invBernsteinExcess_def (t : ℝ) :
    invBernsteinExcess t = 1 + t + Real.sqrt ((1 + t) ^ 2 - 1) := rfl

theorem one_le_invBernsteinExcess {t : ℝ} (ht : 0 ≤ t) : 1 ≤ invBernsteinExcess t := by
  rw [invBernsteinExcess_def]; linarith [Real.sqrt_nonneg ((1 + t) ^ 2 - 1)]

theorem one_lt_invBernsteinExcess {t : ℝ} (ht : 0 < t) : 1 < invBernsteinExcess t := by
  rw [invBernsteinExcess_def]; linarith [Real.sqrt_nonneg ((1 + t) ^ 2 - 1)]

@[simp] theorem bernsteinExcess_invBernsteinExcess {t : ℝ} (ht : 0 ≤ t) :
    bernsteinExcess (invBernsteinExcess t) = t := by
  have hsq : Real.sqrt ((1 + t) ^ 2 - 1) ^ 2 = (1 + t) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hinv : (invBernsteinExcess t)⁻¹ = 1 + t - Real.sqrt ((1 + t) ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_; rw [invBernsteinExcess_def]; linear_combination -hsq
  rw [bernsteinExcess_def, Complex.bernsteinSemiMajor_def, hinv, invBernsteinExcess_def]; ring

theorem exists_bernsteinExcess_eq {t : ℝ} (ht : 0 ≤ t) : ∃ ρ ≥ 1, bernsteinExcess ρ = t :=
  ⟨invBernsteinExcess t, one_le_invBernsteinExcess ht, bernsteinExcess_invBernsteinExcess ht⟩

private lemma closedBall_subset_bernsteinEllipse_of_invBernsteinExcess {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Metric.closedBall (x : ℂ) (t / 4) ⊆ Complex.bernsteinEllipse (invBernsteinExcess t) := by
  let ρ := invBernsteinExcess t
  have hρ : 1 < ρ := one_lt_invBernsteinExcess ht
  have ha : Complex.bernsteinSemiMajor ρ = 1 + t := by
    have hex := bernsteinExcess_invBernsteinExcess ht.le; rw [bernsteinExcess_def] at hex; linarith
  have hb_sq : Complex.bernsteinSemiMinor ρ ^ 2 = 2 * t + t ^ 2 := by
    have hconf := Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (zero_lt_one.trans hρ).ne'
    rw [ha] at hconf; linarith
  have ha_pos : 0 < 1 + t := by linarith
  have hb_pos : 0 < 2 * t + t ^ 2 := by positivity
  intro w hw
  rw [Complex.mem_bernsteinEllipse_iff hρ, div_pow, div_pow, ha, hb_sq]
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have hre : |w.re| ≤ 1 + t / 4 := by
    have h1 : |w.re - x| ≤ ‖w - (x : ℂ)‖ := by simpa using Complex.abs_re_le_norm (w - (x : ℂ))
    calc |w.re| = |(w.re - x) + x| := by ring_nf
      _ ≤ t / 4 + 1 := (abs_add_le _ _).trans (add_le_add (h1.trans hw) (abs_le.mpr hx))
      _ = 1 + t / 4 := by ring
  have him : |w.im| ≤ t / 4 :=
    (by simpa using Complex.abs_im_le_norm (w - (x : ℂ)) : |w.im| ≤ ‖w - (x : ℂ)‖).trans hw
  have hle1 : w.re ^ 2 / (1 + t) ^ 2 ≤ (1 + t / 4) ^ 2 / (1 + t) ^ 2 :=
    div_le_div_of_nonneg_right (sq_abs w.re ▸ pow_le_pow_left₀ (abs_nonneg _) hre 2) (by positivity)
  have hle2 : w.im ^ 2 / (2 * t + t ^ 2) ≤ (t / 4) ^ 2 / (2 * t + t ^ 2) :=
    div_le_div_of_nonneg_right (sq_abs w.im ▸ pow_le_pow_left₀ (abs_nonneg _) him 2) hb_pos.le
  have hsum_lt : (1 + t / 4) ^ 2 / (1 + t) ^ 2 + (t / 4) ^ 2 / (2 * t + t ^ 2) < 1 := by
    rw [div_add_div _ _ (pow_ne_zero 2 ha_pos.ne') hb_pos.ne',
      div_lt_one (mul_pos (pow_pos ha_pos 2) hb_pos)]
    linarith [show 0 < 47 / 16 * t ^ 2 + 52 / 16 * t ^ 3 + 14 / 16 * t ^ 4 by positivity,
      show (1 + t) ^ 2 * (2 * t + t ^ 2) -
        ((1 + t / 4) ^ 2 * (2 * t + t ^ 2) + (t / 4) ^ 2 * (1 + t) ^ 2) =
        47 / 16 * t ^ 2 + 52 / 16 * t ^ 3 + 14 / 16 * t ^ 4 by ring]
  linarith

/-- The closed Bernstein polyellipse `∏_{j ∈ ℕ} closedBernsteinEllipse (ρ j) ⊆ ℂ^ℕ`. -/
@[expose] def closedBernsteinPolyellipse (ρ : ℕ → ℝ) : Set (ℕ → ℂ) :=
  Set.univ.pi (fun j ↦ closedBernsteinEllipse (ρ j))

theorem closedBernsteinPolyellipse_def (ρ : ℕ → ℝ) :
    closedBernsteinPolyellipse ρ = Set.univ.pi (fun j ↦ closedBernsteinEllipse (ρ j)) := rfl

@[simp]
theorem mem_closedBernsteinPolyellipse_iff {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    z ∈ closedBernsteinPolyellipse ρ ↔ ∀ j, z j ∈ closedBernsteinEllipse (ρ j) := by
  simp [closedBernsteinPolyellipse_def]

/-- The open Bernstein polyellipse `∏_{j ∈ ℕ} Complex.bernsteinEllipse (ρ j) ⊆ ℂ^ℕ`. -/
@[expose] noncomputable def openBernsteinPolyellipse (ρ : ℕ → ℝ) : Set (ℕ → ℂ) :=
  Set.univ.pi (fun j ↦ Complex.bernsteinEllipse (ρ j))

theorem openBernsteinPolyellipse_def (ρ : ℕ → ℝ) :
    openBernsteinPolyellipse ρ = Set.univ.pi (fun j ↦ Complex.bernsteinEllipse (ρ j)) := rfl

@[simp]
theorem mem_openBernsteinPolyellipse_iff {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    z ∈ openBernsteinPolyellipse ρ ↔ ∀ j, z j ∈ Complex.bernsteinEllipse (ρ j) := by
  simp [openBernsteinPolyellipse_def]

theorem isCompact_closedBernsteinPolyellipse (ρ : ℕ → ℝ) :
    IsCompact (closedBernsteinPolyellipse ρ) :=
  isCompact_univ_pi fun j ↦ isCompact_closedBernsteinEllipse (ρ j)

theorem isClosed_closedBernsteinPolyellipse (ρ : ℕ → ℝ) :
    IsClosed (closedBernsteinPolyellipse ρ) := (isCompact_closedBernsteinPolyellipse ρ).isClosed

/-- At `ρ ≡ 1`, `closedBernsteinPolyellipse (fun _ ↦ 1)` equals `Set.range unitCubeToComplex`. -/
theorem closedBernsteinPolyellipse_one :
    closedBernsteinPolyellipse (fun _ ↦ 1) = Set.range unitCubeToComplex := by
  ext z; simp only [mem_closedBernsteinPolyellipse_iff, closedBernsteinEllipse_one, Set.mem_image,
    Set.mem_range]
  refine ⟨fun hz ↦ ?_, fun ⟨y, h⟩ j ↦ h ▸ ⟨(y j : ℝ), (y j).2, rfl⟩⟩
  choose x hx_mem hx_eq using hz; exact ⟨fun j ↦ ⟨x j, hx_mem j⟩, funext fun j ↦ hx_eq j⟩

/-- The Bernstein polyellipse union region `R(b, ε) ⊆ ℂ^ℕ` from Eq. (3.1). -/
@[expose] def bernsteinRegion (b : ℕ → ℝ) (ε : ℝ) : Set (ℕ → ℂ) :=
  ⋃ (ρ : ℕ → ℝ) (_ : (∀ j, 1 ≤ ρ j) ∧ Summable (fun j ↦ bernsteinExcess (ρ j) * b j) ∧
    ∑' j, bernsteinExcess (ρ j) * b j ≤ ε), closedBernsteinPolyellipse ρ

theorem bernsteinRegion_def (b : ℕ → ℝ) (ε : ℝ) :
    bernsteinRegion b ε =
      ⋃ (ρ : ℕ → ℝ) (_ : (∀ j, 1 ≤ ρ j) ∧ Summable (fun j ↦ bernsteinExcess (ρ j) * b j) ∧
        ∑' j, bernsteinExcess (ρ j) * b j ≤ ε), closedBernsteinPolyellipse ρ := rfl

theorem mem_bernsteinRegion_iff {b : ℕ → ℝ} {ε : ℝ} {z : ℕ → ℂ} :
    z ∈ bernsteinRegion b ε ↔
      ∃ ρ : ℕ → ℝ, (∀ j, 1 ≤ ρ j) ∧ Summable (fun j ↦ bernsteinExcess (ρ j) * b j) ∧
        ∑' j, bernsteinExcess (ρ j) * b j ≤ ε ∧ z ∈ closedBernsteinPolyellipse ρ := by
  simp only [bernsteinRegion_def, Set.mem_iUnion, exists_prop]; exact exists_congr fun _ ↦ by tauto

theorem closedBernsteinPolyellipse_subset_bernsteinRegion {b : ℕ → ℝ} {ε : ℝ} {ρ : ℕ → ℝ}
    (hρ : ∀ j, 1 ≤ ρ j) (hsum : Summable (fun j ↦ bernsteinExcess (ρ j) * b j))
    (hle : ∑' j, bernsteinExcess (ρ j) * b j ≤ ε) :
    closedBernsteinPolyellipse ρ ⊆ bernsteinRegion b ε :=
  fun _ hz ↦ mem_bernsteinRegion_iff.mpr ⟨ρ, hρ, hsum, hle, hz⟩

theorem range_unitCubeToComplex_subset_bernsteinRegion {b : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    Set.range unitCubeToComplex ⊆ bernsteinRegion b ε := by
  rw [← closedBernsteinPolyellipse_one]
  exact closedBernsteinPolyellipse_subset_bernsteinRegion (fun _ ↦ le_rfl)
    (by simp [summable_zero]) (by simpa using hε)

theorem unitCubeToComplex_mem_bernsteinRegion {b : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (y : UnitCubeInf) : unitCubeToComplex y ∈ bernsteinRegion b ε :=
  range_unitCubeToComplex_subset_bernsteinRegion hε ⟨y, rfl⟩

/-- Antitonicity of `bernsteinRegion b ε` in `b`: if `0 ≤ b' ≤ b`, then
`bernsteinRegion b ε ⊆ bernsteinRegion b' ε`. -/
theorem bernsteinRegion_anti {b b' : ℕ → ℝ} {ε : ℝ} (hb' : ∀ j, 0 ≤ b' j)
    (hble : ∀ j, b' j ≤ b j) : bernsteinRegion b ε ⊆ bernsteinRegion b' ε := fun z hz ↦ by
  rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
  have hle_term : ∀ j, bernsteinExcess (ρ j) * b' j ≤ bernsteinExcess (ρ j) * b j := fun j ↦
    mul_le_mul_of_nonneg_left (hble j) (bernsteinExcess_nonneg (hρ j))
  have hsum' := Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (bernsteinExcess_nonneg (hρ j)) (hb' j)) hle_term hsum
  exact mem_bernsteinRegion_iff.mpr ⟨ρ, hρ, hsum', (hsum'.tsum_le_tsum hle_term hsum).trans hle,
    hzρ⟩

theorem bernsteinRegion_mono_eps {b : ℕ → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    bernsteinRegion b ε₁ ⊆ bernsteinRegion b ε₂ := fun _ hz ↦ by
  rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
  exact mem_bernsteinRegion_iff.mpr ⟨ρ, hρ, hsum, hle.trans hε, hzρ⟩

/-- Openness in the `ℓ^∞` topology on `ℂ^ℕ`: every `z ∈ O` admits an `ℓ^∞`-ball
`{w | ∀ j, ‖w j - z j‖ < δ}` contained in `O`. -/
@[expose] def IsLInfOpen (O : Set (ℕ → ℂ)) : Prop :=
  ∀ z ∈ O, ∃ δ > 0, ∀ w, (∀ j, ‖w j - z j‖ < δ) → w ∈ O

theorem isLInfOpen_def (O : Set (ℕ → ℂ)) :
    IsLInfOpen O ↔ ∀ z ∈ O, ∃ δ > 0, ∀ w, (∀ j, ‖w j - z j‖ < δ) → w ∈ O := Iff.rfl

theorem isLInfOpen_univ : IsLInfOpen Set.univ := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩

/-- Every product-open subset of `ℕ → ℂ` is `ℓ^∞`-open. -/
theorem IsLInfOpen.of_isOpen {O : Set (ℕ → ℂ)} (hO : IsOpen O) : IsLInfOpen O := by
  intro z hz
  rw [isOpen_pi_iff] at hO
  obtain ⟨I, U, hU, hIU⟩ := hO z hz
  classical
  have hδ : ∀ i : I, ∃ δ > 0, Metric.ball (z i) δ ⊆ U i := fun i ↦
    Metric.isOpen_iff.mp (hU i i.2).1 (z i) (hU i i.2).2
  choose δ hδ_pos hδ_sub using hδ
  let r : ℝ := if hI : I.Nonempty then
      (I.attach.inf' (Finset.attach_nonempty_iff.mpr hI) fun i ↦ δ i) else 1
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs
    · exact (Finset.lt_inf'_iff _).2 fun i _ ↦ hδ_pos i
    · exact one_pos
  refine ⟨r, hr_pos, fun w hw ↦ hIU fun i hi ↦ hδ_sub ⟨i, hi⟩ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (hw i).trans_le ?_
  have hI : I.Nonempty := ⟨i, hi⟩
  dsimp only [r]; rw [dite_eq_left hI]
  exact Finset.inf'_le (fun j : I ↦ δ j) (Finset.mem_attach I ⟨i, hi⟩)

theorem IsLInfOpen.ball_update_subset {O : Set (ℕ → ℂ)} (hO : IsLInfOpen O) {z : ℕ → ℂ}
    (hz : z ∈ O) (j : ℕ) : ∃ δ > 0, Metric.ball (z j) δ ⊆ {w : ℂ | Function.update z j w ∈ O} := by
  obtain ⟨δ, hδ, hball⟩ := hO z hz
  refine ⟨δ, hδ, fun w hw ↦ hball (Function.update z j w) fun k ↦ ?_⟩
  rcases eq_or_ne k j with rfl | hk <;> [simpa [dist_eq_norm] using hw; simpa [hk] using hδ]

/-- Definition 3.1 (coordinatewise holomorphy): `F : (ℕ → ℂ) → E` is holomorphic in `O` if for
every `z ∈ O` and every `j : ℕ`, the single-variable slice `w ↦ F (Function.update z j w)` is
complex differentiable at `z j`. -/
@[expose] def IsCoordHolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → E) : Prop :=
  ∀ z ∈ O, ∀ j : ℕ, DifferentiableAt ℂ (fun w : ℂ ↦ F (Function.update z j w)) (z j)

theorem isCoordHolomorphicOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → E) :
    IsCoordHolomorphicOn O F ↔
      ∀ z ∈ O, ∀ j : ℕ, DifferentiableAt ℂ (fun w : ℂ ↦ F (Function.update z j w)) (z j) :=
  Iff.rfl

section HolomorphyClasses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Definition 3.2 (holomorphic extension to `R ⊆ ℂ^ℕ` for real Banach-valued functions). -/
@[expose] def HasHolomorphicExtension (R : Set (ℕ → ℂ)) (f : UnitCubeInf → V) : Prop :=
  ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → TauCeti.Complexification V),
    IsLInfOpen O ∧ R ⊆ O ∧ IsCoordHolomorphicOn O F ∧
      (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) → Set.univ.pi S ⊆ R →
        ContinuousOn F (Set.univ.pi S)) ∧
      ∀ y : UnitCubeInf, F (unitCubeToComplex y) = TauCeti.Complexification.ofReal (f y)

/-- Bounded holomorphic extension to `R ⊆ ℂ^ℕ` with uniform norm bound `‖F z‖ ≤ M` on `R`. -/
@[expose]
def HasBoundedHolomorphicExtension (R : Set (ℕ → ℂ)) (M : ℝ) (f : UnitCubeInf → V) : Prop :=
  ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → TauCeti.Complexification V),
    IsLInfOpen O ∧ R ⊆ O ∧ IsCoordHolomorphicOn O F ∧
      (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) → Set.univ.pi S ⊆ R →
        ContinuousOn F (Set.univ.pi S)) ∧
      (∀ y : UnitCubeInf, F (unitCubeToComplex y) = TauCeti.Complexification.ofReal (f y)) ∧
      ∀ z ∈ R, ‖F z‖ ≤ M

/-- Definition 3.3 (`(b, ε)`-holomorphy): `f : UnitCubeInf → V`
has a holomorphic extension to `bernsteinRegion b ε`. -/
@[expose] def IsBEpsHolomorphic (b : ℕ → ℝ) (ε : ℝ) (f : UnitCubeInf → V) : Prop :=
  HasHolomorphicExtension (bernsteinRegion b ε) f

/-- The unit-ball `(b, 1)`-holomorphic class `ℋ(b)` of functions with `‖f‖_{L^∞(R(b, 1); V)} ≤ 1`.
-/
@[expose] def InHoloClass (b : ℕ → ℝ) (f : UnitCubeInf → V) : Prop :=
  HasBoundedHolomorphicExtension (bernsteinRegion b 1) 1 f

/-- The unknown-anisotropy `ℓ^p` holomorphic class `ℋ(p) = ⋃ {ℋ(b) : b ≥ 0, ‖b‖_p ≤ 1}`. -/
@[expose] def InHoloClassLp (p : ℝ) (f : UnitCubeInf → V) : Prop :=
  ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧ InHoloClass b f

/-- The unknown-anisotropy monotone `ℓ^p_M` holomorphic class `ℋ(p, M)` (Eq. (3.8)). -/
@[expose] def InHoloClassMonotoneLp (p : ℝ) (f : UnitCubeInf → V) : Prop :=
  ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧ InHoloClass b f

theorem hasHolomorphicExtension_def (R : Set (ℕ → ℂ)) (f : UnitCubeInf → V) :
    HasHolomorphicExtension R f ↔ ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → TauCeti.Complexification V),
      IsLInfOpen O ∧ R ⊆ O ∧ IsCoordHolomorphicOn O F ∧
        (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) → Set.univ.pi S ⊆ R →
          ContinuousOn F (Set.univ.pi S)) ∧
        ∀ y : UnitCubeInf, F (unitCubeToComplex y) = TauCeti.Complexification.ofReal (f y) :=
  Iff.rfl

theorem hasBoundedHolomorphicExtension_def (R : Set (ℕ → ℂ)) (M : ℝ) (f : UnitCubeInf → V) :
    HasBoundedHolomorphicExtension R M f ↔
      ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → TauCeti.Complexification V),
        IsLInfOpen O ∧ R ⊆ O ∧ IsCoordHolomorphicOn O F ∧
          (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) → Set.univ.pi S ⊆ R →
            ContinuousOn F (Set.univ.pi S)) ∧
          (∀ y : UnitCubeInf, F (unitCubeToComplex y) = TauCeti.Complexification.ofReal (f y)) ∧
          ∀ z ∈ R, ‖F z‖ ≤ M := Iff.rfl

theorem isBEpsHolomorphic_def (b : ℕ → ℝ) (ε : ℝ) (f : UnitCubeInf → V) :
    IsBEpsHolomorphic b ε f ↔ HasHolomorphicExtension (bernsteinRegion b ε) f := Iff.rfl

theorem inHoloClass_def (b : ℕ → ℝ) (f : UnitCubeInf → V) :
    InHoloClass b f ↔ HasBoundedHolomorphicExtension (bernsteinRegion b 1) 1 f := Iff.rfl

theorem inHoloClassLp_def (p : ℝ) (f : UnitCubeInf → V) : InHoloClassLp p f ↔
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq p b ∧ lpNorm p b ≤ 1 ∧ InHoloClass b f := Iff.rfl

theorem inHoloClassMonotoneLp_def (p : ℝ) (f : UnitCubeInf → V) : InHoloClassMonotoneLp p f ↔
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧ InHoloClass b f :=
  Iff.rfl

theorem HasHolomorphicExtension.mono {R R' : Set (ℕ → ℂ)} {f : UnitCubeInf → V}
    (h : HasHolomorphicExtension R f) (hR : R' ⊆ R) : HasHolomorphicExtension R' f :=
  let ⟨O, F, hO, hRO, hhol, hcont, hext⟩ := h
  ⟨O, F, hO, hR.trans hRO, hhol, fun S hS hSR ↦ hcont S hS (hSR.trans hR), hext⟩

theorem HasBoundedHolomorphicExtension.mono {R R' : Set (ℕ → ℂ)} {M M' : ℝ} {f : UnitCubeInf → V}
    (h : HasBoundedHolomorphicExtension R M f) (hR : R' ⊆ R) (hM : M ≤ M') :
    HasBoundedHolomorphicExtension R' M' f :=
  let ⟨O, F, hO, hRO, hhol, hcont, hext, hbdd⟩ := h
  ⟨O, F, hO, hR.trans hRO, hhol, fun S hS hSR ↦ hcont S hS (hSR.trans hR), hext,
    fun z hz ↦ (hbdd z (hR hz)).trans hM⟩

theorem InHoloClass.isBEpsHolomorphic {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f) :
    IsBEpsHolomorphic b 1 f :=
  let ⟨O, F, hO, hRO, hhol, hcont, hext, _⟩ := hf; ⟨O, F, hO, hRO, hhol, hcont, hext⟩

theorem InHoloClass.mono {b b' : ℕ → ℝ} {f : UnitCubeInf → V} (hb' : ∀ j, 0 ≤ b' j)
    (hble : ∀ j, b' j ≤ b j) (hf : InHoloClass b' f) : InHoloClass b f :=
  HasBoundedHolomorphicExtension.mono hf (bernsteinRegion_anti hb' hble) le_rfl

theorem InHoloClassMonotoneLp.inHoloClassLp {p : ℝ} (hp : 0 ≤ p) {f : UnitCubeInf → V}
    (hf : InHoloClassMonotoneLp p f) : InHoloClassLp p f :=
  let ⟨b, hb_nn, hb_mon, hb_norm, hb_hol⟩ := hf
  ⟨b, hb_nn, hb_mon.inLpSeq hp, (lpNorm_le_monotoneLpNorm hp hb_mon).trans hb_norm, hb_hol⟩

theorem InHoloClassLp.mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : UnitCubeInf → V}
    (hf : InHoloClassLp p f) : InHoloClassLp q f :=
  let ⟨b, hb_nn, hb_lp, hb_norm, hb_hol⟩ := hf
  ⟨b, hb_nn, hb_lp.mono_exponent hp hpq, (lpNorm_mono_exponent hp hpq hb_lp).trans hb_norm,
    hb_hol⟩

end HolomorphyClasses

private lemma isCoordHolomorphicOn_comp_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (L : E₁ →L[ℂ] E₂) {O : Set (ℕ → ℂ)} {F : (ℕ → ℂ) → E₁}
    (hF : IsCoordHolomorphicOn O F) : IsCoordHolomorphicOn O (fun z ↦ L (F z)) :=
  fun z hz j ↦ L.differentiableAt.comp _ (hF z hz j)

/-- For real-valued `f : UnitCubeInf → ℝ`, `InHoloClass b f` holds iff `f` admits a `ℂ`-valued
coordinatewise holomorphic extension on an `ℓ^∞`-open neighborhood of `bernsteinRegion b 1`,
continuous on every compact product box inside `bernsteinRegion b 1` and bounded in norm by `1`. -/
theorem inHoloClass_real_iff {b : ℕ → ℝ} {f : UnitCubeInf → ℝ} : InHoloClass b f ↔
    ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → ℂ), IsLInfOpen O ∧ bernsteinRegion b 1 ⊆ O ∧
      IsCoordHolomorphicOn O F ∧ (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) →
        Set.univ.pi S ⊆ bernsteinRegion b 1 → ContinuousOn F (Set.univ.pi S)) ∧
      (∀ y : UnitCubeInf, F (unitCubeToComplex y) = (f y : ℂ)) ∧
      ∀ z ∈ bernsteinRegion b 1, ‖F z‖ ≤ 1 := by
  let L : TauCeti.Complexification ℝ →L[ℂ] ℂ := complexifyRealEquiv.toContinuousLinearEquiv
  let L' : ℂ →L[ℂ] TauCeti.Complexification ℝ := complexifyRealEquiv.symm.toContinuousLinearEquiv
  refine ⟨fun ⟨O, F, hO, hRO, hhol, hcont, hext, hbdd⟩ ↦
    ⟨O, fun z ↦ complexifyRealEquiv (F z), hO, hRO, isCoordHolomorphicOn_comp_clm L hhol,
      fun S hS hSR ↦ L.continuous.comp_continuousOn (hcont S hS hSR),
      fun y ↦ by dsimp only; rw [hext y, complexifyRealEquiv_ofReal],
      fun z hz ↦ by dsimp only; rw [complexifyRealEquiv.norm_map]; exact hbdd z hz⟩,
    fun ⟨O, F, hO, hRO, hhol, hcont, hext, hbdd⟩ ↦
    ⟨O, fun z ↦ complexifyRealEquiv.symm (F z), hO, hRO, isCoordHolomorphicOn_comp_clm L' hhol,
      fun S hS hSR ↦ L'.continuous.comp_continuousOn (hcont S hS hSR),
      fun y ↦ by dsimp only; rw [hext y, complexifyRealEquiv_symm_ofReal],
      fun z hz ↦ by dsimp only; rw [complexifyRealEquiv.symm.norm_map]; exact hbdd z hz⟩⟩

/-- Real-valued `(b, ε)`-holomorphy equivalence with `ℂ`-valued holomorphic extensions. -/
theorem isBEpsHolomorphic_real_iff {b : ℕ → ℝ} {ε : ℝ} {f : UnitCubeInf → ℝ} :
    IsBEpsHolomorphic b ε f ↔ ∃ (O : Set (ℕ → ℂ)) (F : (ℕ → ℂ) → ℂ),
      IsLInfOpen O ∧ bernsteinRegion b ε ⊆ O ∧ IsCoordHolomorphicOn O F ∧
        (∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) → Set.univ.pi S ⊆ bernsteinRegion b ε →
          ContinuousOn F (Set.univ.pi S)) ∧
        ∀ y : UnitCubeInf, F (unitCubeToComplex y) = (f y : ℂ) := by
  let L : TauCeti.Complexification ℝ →L[ℂ] ℂ := complexifyRealEquiv.toContinuousLinearEquiv
  let L' : ℂ →L[ℂ] TauCeti.Complexification ℝ := complexifyRealEquiv.symm.toContinuousLinearEquiv
  refine ⟨fun ⟨O, F, hO, hRO, hhol, hcont, hext⟩ ↦
    ⟨O, fun z ↦ complexifyRealEquiv (F z), hO, hRO, isCoordHolomorphicOn_comp_clm L hhol,
      fun S hS hSR ↦ L.continuous.comp_continuousOn (hcont S hS hSR),
      fun y ↦ by dsimp only; rw [hext y, complexifyRealEquiv_ofReal]⟩,
    fun ⟨O, F, hO, hRO, hhol, hcont, hext⟩ ↦
    ⟨O, fun z ↦ complexifyRealEquiv.symm (F z), hO, hRO, isCoordHolomorphicOn_comp_clm L' hhol,
      fun S hS hSR ↦ L'.continuous.comp_continuousOn (hcont S hS hSR),
      fun y ↦ by dsimp only; rw [hext y, complexifyRealEquiv_symm_ofReal]⟩⟩

private lemma finDim_bernsteinRegion_subset {d : ℕ} {ρbar : Fin d → ℝ}
    (hρbar : ∀ i, 1 < ρbar i) {ε : ℝ} (hε : 0 < ε) :
    let b : ℕ → ℝ := fun i ↦ if h : i < d then ε / bernsteinExcess (ρbar ⟨i, h⟩) else 0
    bernsteinRegion b ε ⊆
      (fun (z : ℕ → ℂ) (i : Fin d) ↦ z i.1) ⁻¹'
        Set.univ.pi (fun i ↦ closedBernsteinEllipse (ρbar i)) := by
  intro b z hz i _
  rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
  have hterm_le : bernsteinExcess (ρ i.1) * b i.1 ≤ ∑' j, bernsteinExcess (ρ j) * b j :=
    hsum.le_tsum i.1 fun j _ ↦ mul_nonneg (bernsteinExcess_nonneg (hρ j)) (by
      dsimp [b]; split_ifs with hj
      · exact div_nonneg hε.le (bernsteinExcess_nonneg (hρbar ⟨j, hj⟩).le)
      · exact le_rfl)
  have hbi : b i.1 = ε / bernsteinExcess (ρbar i) := by simp [b, i.2]
  have hex_le : bernsteinExcess (ρ i.1) ≤ bernsteinExcess (ρbar i) := by
    have hmul_le' := (le_div_iff₀ (div_pos hε (bernsteinExcess_pos (hρbar i)))).mpr
      ((hbi ▸ hterm_le).trans hle)
    simpa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hε.ne'] using hmul_le'
  have hρ_le : ρ i.1 ≤ ρbar i := by
    by_contra! hgt; linarith [bernsteinExcess_strictMono (hρbar i).le (hρ i.1) hgt]
  exact closedBernsteinEllipse_mono hρ_le (mem_closedBernsteinPolyellipse_iff.mp hzρ i.1)

private lemma finDim_isCoordHolomorphicOn {d : ℕ} {O₀ : Set (Fin d → ℂ)} (hO₀ : IsOpen O₀)
    {F₀ : (Fin d → ℂ) → ℂ} (hF₀ : DifferentiableOn ℂ F₀ O₀) :
    let proj : (ℕ → ℂ) → (Fin d → ℂ) := fun z i ↦ z i.1
    IsCoordHolomorphicOn (proj ⁻¹' O₀) (F₀ ∘ proj) := by
  intro proj z hz j
  by_cases hj : j < d
  · let idx : Fin d := ⟨j, hj⟩
    have hproj_eq : (fun w : ℂ ↦ proj (Function.update z j w)) =
        fun w : ℂ ↦ Function.update (proj z) idx w := by
      ext w k; rcases eq_or_ne k idx with rfl | hk
      · simp [proj, idx]
      · simp [proj, hk, show (k : ℕ) ≠ j from fun h ↦ hk (Fin.ext h)]
    have hd_proj : DifferentiableAt ℂ (fun w : ℂ ↦ Function.update (proj z) idx w) (z j) := by
      rw [differentiableAt_pi]; intro k; rcases eq_or_ne k idx with rfl | hk <;> [simp; simp [hk]]
    have hF_at : DifferentiableAt ℂ F₀ (Function.update (proj z) idx (z j)) := by
      rw [Function.update_eq_self]; exact hF₀.differentiableAt (hO₀.mem_nhds hz)
    have heq : (fun w : ℂ ↦ F₀ (proj (Function.update z j w))) =
        F₀ ∘ (fun w : ℂ ↦ Function.update (proj z) idx w) := by
      ext w; exact congrArg F₀ (congrFun hproj_eq w)
    change DifferentiableAt ℂ (fun w : ℂ ↦ F₀ (proj (Function.update z j w))) (z j)
    rw [heq]; exact hF_at.comp (z j) hd_proj
  · have hconst : (fun w : ℂ ↦ F₀ (proj (Function.update z j w))) = fun _ ↦ F₀ (proj z) := by
      ext w; congr 1; funext k; simp [proj, show (k : ℕ) ≠ j from fun h ↦ hj (h ▸ k.2)]
    rw [Function.comp_def, hconst]; exact differentiableAt_const _

/-- Remark 3.4: any function `f : (Fin d → Set.Icc (-1 : ℝ) 1) → ℝ` admitting a
holomorphic extension `F₀` to an open neighborhood `O₀` of
`∏ i : Fin d, closedBernsteinEllipse (ρ̄ i)` (with `ρ̄ i > 1`) has cylinder extension
`f̄(y) = f(y₀, …, y_{d-1})` that is `(b, ε)`-holomorphic for `b_i = ε / bernsteinExcess (ρ̄ i)`
(`i < d`) and `b_i = 0` (`i ≥ d`). -/
theorem isBEpsHolomorphic_finDim {d : ℕ} {ρbar : Fin d → ℝ} (hρbar : ∀ i, 1 < ρbar i)
    {ε : ℝ} (hε : 0 < ε) {O₀ : Set (Fin d → ℂ)} (hO₀ : IsOpen O₀)
    (hpoly : Set.univ.pi (fun i ↦ closedBernsteinEllipse (ρbar i)) ⊆ O₀)
    {f : (Fin d → Set.Icc (-1 : ℝ) 1) → ℝ} {F₀ : (Fin d → ℂ) → ℂ}
    (hF₀ : DifferentiableOn ℂ F₀ O₀)
    (hext : ∀ x : Fin d → Set.Icc (-1 : ℝ) 1, F₀ (fun i ↦ (x i : ℂ)) = (f x : ℂ)) :
    let b : ℕ → ℝ := fun i ↦ if h : i < d then ε / bernsteinExcess (ρbar ⟨i, h⟩) else 0
    IsBEpsHolomorphic b ε (fun y : UnitCubeInf ↦ f (fun i : Fin d ↦ y i.1)) := by
  intro b; rw [isBEpsHolomorphic_real_iff]
  let proj : (ℕ → ℂ) → (Fin d → ℂ) := fun z i ↦ z i.1
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.1
  have hreg := (finDim_bernsteinRegion_subset hρbar hε).trans (Set.preimage_mono hpoly)
  exact ⟨proj ⁻¹' O₀, F₀ ∘ proj, IsLInfOpen.of_isOpen (hO₀.preimage hproj_cont), hreg,
    finDim_isCoordHolomorphicOn hO₀ hF₀, fun _ _ hSR ↦ hF₀.continuousOn.comp
      hproj_cont.continuousOn (fun _ hz ↦ hreg (hSR hz)), fun y ↦ hext (fun i ↦ y i.1)⟩

/-- Bounded finite-dimensional specialization: when `‖F₀ z‖ ≤ 1` on the closed polyellipse and
`ε = 1`, the cylinder extension lies in `InHoloClass b`. -/
theorem inHoloClass_finDim {d : ℕ} {ρbar : Fin d → ℝ} (hρbar : ∀ i, 1 < ρbar i)
    {O₀ : Set (Fin d → ℂ)} (hO₀ : IsOpen O₀)
    (hpoly : Set.univ.pi (fun i ↦ closedBernsteinEllipse (ρbar i)) ⊆ O₀)
    {f : (Fin d → Set.Icc (-1 : ℝ) 1) → ℝ} {F₀ : (Fin d → ℂ) → ℂ}
    (hF₀ : DifferentiableOn ℂ F₀ O₀)
    (hbdd : ∀ z ∈ Set.univ.pi (fun i ↦ closedBernsteinEllipse (ρbar i)), ‖F₀ z‖ ≤ 1)
    (hext : ∀ x : Fin d → Set.Icc (-1 : ℝ) 1, F₀ (fun i ↦ (x i : ℂ)) = (f x : ℂ)) :
    let b : ℕ → ℝ := fun i ↦ if h : i < d then 1 / bernsteinExcess (ρbar ⟨i, h⟩) else 0
    InHoloClass b (fun y : UnitCubeInf ↦ f (fun i : Fin d ↦ y i.1)) := by
  intro b; rw [inHoloClass_real_iff]
  let proj : (ℕ → ℂ) → (Fin d → ℂ) := fun z i ↦ z i.1
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.1
  have hsub := finDim_bernsteinRegion_subset hρbar zero_lt_one
  exact ⟨proj ⁻¹' O₀, F₀ ∘ proj, IsLInfOpen.of_isOpen (hO₀.preimage hproj_cont),
    hsub.trans (Set.preimage_mono hpoly), finDim_isCoordHolomorphicOn hO₀ hF₀,
    fun _ _ hSR ↦ hF₀.continuousOn.comp hproj_cont.continuousOn (fun _ hz ↦ hpoly (hsub (hSR hz))),
    fun y ↦ hext (fun i ↦ y i.1), fun _ hz ↦ hbdd _ (hsub hz)⟩

section HolomorphyRegularity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity on `UnitCubeInf` for any function having a holomorphic extension on a region
containing `Set.range unitCubeToComplex` (in particular any `f ∈ InHoloClass b`). -/
theorem HasHolomorphicExtension.continuous_of_subset {R : Set (ℕ → ℂ)} {f : UnitCubeInf → V}
    (hf : HasHolomorphicExtension R f) (hR : Set.range unitCubeToComplex ⊆ R) : Continuous f := by
  rcases hf with ⟨O, F, _, _, _, hcont, hext⟩
  have hS : Set.range unitCubeToComplex =
      Set.univ.pi (fun _ : ℕ ↦ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := by
    rw [← closedBernsteinPolyellipse_one, closedBernsteinPolyellipse_def]
    simp_rw [closedBernsteinEllipse_one]
  have hcont_range : ContinuousOn F (Set.range unitCubeToComplex) := by
    rw [hS]; exact hcont _ (fun _ ↦ isCompact_Icc.image Complex.continuous_ofReal) (hS ▸ hR)
  have hcont_comp : Continuous (fun y : UnitCubeInf ↦ TauCeti.Complexification.ofReal (f y)) := by
    rw [show (fun y : UnitCubeInf ↦ TauCeti.Complexification.ofReal (f y)) =
        F ∘ unitCubeToComplex from funext fun y ↦ (hext y).symm]
    exact hcont_range.comp_continuous continuous_unitCubeToComplex fun y ↦ ⟨y, rfl⟩
  rw [show f = (TauCeti.Complexification.reCLM V) ∘
      (fun y ↦ TauCeti.Complexification.ofReal (f y)) from funext fun y ↦ by simp]
  exact (TauCeti.Complexification.reCLM V).continuous.comp hcont_comp

/-- Continuity of every `f ∈ InHoloClass b` on `UnitCubeInf`. -/
theorem continuous_of_inHoloClass {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f) :
    Continuous f := hf.isBEpsHolomorphic.continuous_of_subset
  (range_unitCubeToComplex_subset_bernsteinRegion zero_le_one)

private lemma update_mem_bernsteinRegion_of_single {b : ℕ → ℝ} {y : UnitCubeInf} {j : ℕ}
    {ρj : ℝ} (hρj : 1 ≤ ρj)
    (hsum : Summable (fun k ↦
      bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj k) * b k))
    (hle : ∑' k, bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj k) * b k ≤ 1)
    {w : ℂ} (hw : w ∈ closedBernsteinEllipse ρj) :
    Function.update (unitCubeToComplex y) j w ∈ bernsteinRegion b 1 := by
  let ρ : ℕ → ℝ := Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj
  refine mem_bernsteinRegion_iff.mpr ⟨ρ, fun k ↦ by
    rcases eq_or_ne k j with rfl | hk <;> [simpa [ρ] using hρj; simp [ρ, hk]], hsum, hle, ?_⟩
  rw [mem_closedBernsteinPolyellipse_iff]; intro k
  rcases eq_or_ne k j with rfl | hk
  · simpa [ρ] using hw
  · dsimp only [ρ]; rw [Function.update_of_ne hk, Function.update_of_ne hk]
    rw [closedBernsteinEllipse_one]; exact ⟨(y k : ℝ), (y k).2, rfl⟩

/-- Single-coordinate Cauchy/Liouville Lipschitz bound for `f ∈ InHoloClass b`:
changing coordinate `j` from `y j` to `x` changes `f` by at most `4 * b j * |(x : ℝ) - (y j : ℝ)|`.
-/
theorem norm_update_sub_le_of_inHoloClass {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {f : UnitCubeInf → V}
    (hf : InHoloClass b f) (y : UnitCubeInf) (j : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    ‖f (Function.update y j x) - f y‖ ≤ 4 * b j * |(x : ℝ) - (y j : ℝ)| := by
  rcases hf with ⟨O, F, _, hRO, hhol, _, hext, hbdd⟩
  let z := unitCubeToComplex y
  let g : ℂ → TauCeti.Complexification V := fun w ↦ F (Function.update z j w)
  have hdiff_eq : ‖f (Function.update y j x) - f y‖ = ‖g (x : ℂ) - g ((y j : ℝ) : ℂ)‖ := by
    have h1 : g (x : ℂ) = TauCeti.Complexification.ofReal (f (Function.update y j x)) := by
      dsimp [g, z]; rw [← unitCubeToComplex_update, hext]
    have h2 : g ((y j : ℝ) : ℂ) = TauCeti.Complexification.ofReal (f y) := by
      dsimp [g, z]; rw [← unitCubeToComplex_apply y j, Function.update_eq_self, hext]
    rw [h1, h2, ← TauCeti.Complexification.ofRealLI_apply,
      ← TauCeti.Complexification.ofRealLI_apply, ← (TauCeti.Complexification.ofRealLI V).map_sub,
      (TauCeti.Complexification.ofRealLI V).norm_map]
  have hg_upd : ∀ w w' : ℂ, F (Function.update (Function.update z j w) j w') = g w' := fun w w' ↦ by
    dsimp [g]; rw [Function.update_idem]
  rw [hdiff_eq]
  rcases eq_or_lt_of_le (hb j) with hbj0 | hbj_pos
  · have hg_mem : ∀ w : ℂ, Function.update z j w ∈ bernsteinRegion b 1 := fun w ↦ by
      obtain ⟨ρw, hρw, hw⟩ := exists_mem_closedBernsteinEllipse w
      have hterm0 : ∀ k,
          bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρw k) * b k = 0 := fun k ↦ by
        rcases eq_or_ne k j with rfl | hk <;> [simp [← hbj0]; simp [hk]]
      exact update_mem_bernsteinRegion_of_single hρw (by simp [hterm0, summable_zero])
        (by simp [hterm0]) hw
    have hg_diff : Differentiable ℂ g := fun w ↦ by
      simpa [hg_upd w] using hhol (Function.update z j w) (hRO (hg_mem w)) j
    have hg_bdd : Bornology.IsBounded (Set.range g) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨w, rfl⟩; exact hbdd _ (hg_mem w)⟩
    rw [hg_diff.apply_eq_apply_of_bounded hg_bdd (x : ℂ) ((y j : ℝ) : ℂ), sub_self, norm_zero]
    positivity
  · let t : ℝ := 1 / b j; have ht_pos : 0 < t := one_div_pos.mpr hbj_pos
    let ρj : ℝ := invBernsteinExcess t
    have hterm : ∀ k, bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj k) * b k =
        if k = j then 1 else 0 := fun k ↦ by
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self, ite_eq_left rfl]; dsimp [ρj, t]
        rw [bernsteinExcess_invBernsteinExcess ht_pos.le, one_div_mul_cancel hbj_pos.ne']
      · simp [hk]
    have hsum : Summable (fun k ↦
        bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj k) * b k) := by
      simp_rw [hterm]; exact summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by
        rw [Finset.mem_singleton] at hk; simp [hk]
    have hle1 : ∑' k,
        bernsteinExcess (Function.update (fun _ : ℕ ↦ (1 : ℝ)) j ρj k) * b k ≤ 1 := by
      simp_rw [hterm]; rw [tsum_ite_eq]
    have hg_mem_ell : ∀ w ∈ closedBernsteinEllipse ρj,
        Function.update z j w ∈ bernsteinRegion b 1 := fun w hw ↦
      update_mem_bernsteinRegion_of_single (one_lt_invBernsteinExcess ht_pos).le hsum hle1 hw
    let r : ℝ := t / 4; have hr_pos : 0 < r := by positivity
    have hball_sub : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        Metric.closedBall (s : ℂ) r ⊆ closedBernsteinEllipse ρj := fun s hs ↦
      (closedBall_subset_bernsteinEllipse_of_invBernsteinExcess ht_pos hs).trans
        (bernsteinEllipse_subset_closedBernsteinEllipse ρj)
    let sI : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    have hsI_conv : Convex ℝ sI := by
      simpa [sI] using (convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
    have hfderiv : ∀ w ∈ sI, HasFDerivWithinAt g (fderiv ℂ g w) sI w := by
      rintro _ ⟨s, hs, rfl⟩
      exact (by simpa [hg_upd (s : ℂ)] using hhol (Function.update z j (s : ℂ)) (hRO (hg_mem_ell
        (s : ℂ) (hball_sub s hs (Metric.mem_closedBall_self hr_pos.le)))) j :
        DifferentiableAt ℂ g (s : ℂ)).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ w ∈ sI, ‖fderiv ℂ g w‖ ≤ 4 * b j := by
      rintro _ ⟨s, hs, rfl⟩
      rw [← norm_deriv_eq_norm_fderiv]
      have hdiff_on : DifferentiableOn ℂ g (Metric.closedBall (s : ℂ) r) := fun w hw ↦
        DifferentiableAt.differentiableWithinAt (by
          simpa [hg_upd w] using hhol (Function.update z j w)
            (hRO (hg_mem_ell w (hball_sub s hs hw))) j)
      calc ‖deriv g (s : ℂ)‖ ≤ 1 / r :=
            Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
              (hdiff_on.mono Metric.closure_ball_subset_closedBall).diffContOnCl
              fun w hw ↦ hbdd _ (hg_mem_ell w
                (hball_sub s hs (Metric.sphere_subset_closedBall hw)))
        _ = 4 * b j := by simp [r, t]
    simpa only [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      hsI_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfderiv hbound
        ⟨(y j : ℝ), (y j).2, rfl⟩ ⟨(x : ℝ), x.2, rfl⟩

/-- Quantitative `ℓ^1` modulus of continuity for `f ∈ InHoloClass b` when `b ≥ 0` and
`b ∈ ℓ^1(ℕ)`: `‖f y' - f y‖ ≤ 4 * ∑' j, b j * |y'_j - y_j|`. -/
theorem norm_sub_le_of_inHoloClass {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb1 : InLpSeq 1 b)
    {f : UnitCubeInf → V} (hf : InHoloClass b f) (y y' : UnitCubeInf) :
    ‖f y' - f y‖ ≤ 4 * ∑' j, b j * |(y' j : ℝ) - (y j : ℝ)| := by
  let ySeq : ℕ → UnitCubeInf := fun N k ↦ if k < N then y' k else y k
  have hprefix : ∀ N : ℕ,
      ‖f (ySeq N) - f y‖ ≤ 4 * ∑ k ∈ Finset.range N, b k * |(y' k : ℝ) - (y k : ℝ)| := by
    intro N; induction N with
    | zero => simp [show ySeq 0 = y from funext fun k ↦ by simp [ySeq]]
    | succ N ih =>
      have hupd : ySeq (N + 1) = Function.update (ySeq N) N (y' N) := by
        ext k; rcases lt_trichotomy k N with hk | rfl | hk
        · simp [ySeq, hk, Nat.lt_succ_of_lt hk, hk.ne]
        · simp [ySeq]
        · simp [ySeq, show ¬ k < N + 1 by omega, show ¬ k < N by omega, hk.ne']
      have hstep : ‖f (ySeq (N + 1)) - f (ySeq N)‖ ≤ 4 * b N * |(y' N : ℝ) - (y N : ℝ)| := by
        rw [hupd]; simpa [ySeq] using norm_update_sub_le_of_inHoloClass hb hf (ySeq N) N (y' N)
      have htri := norm_sub_le_norm_sub_add_norm_sub (f (ySeq (N + 1))) (f (ySeq N)) (f y)
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hsum : Summable (fun k ↦ b k * |(y' k : ℝ) - (y k : ℝ)|) := by
    have hb' : Summable b := by simpa [InLpSeq, Real.norm_eq_abs, abs_of_nonneg (hb _)] using hb1
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hb k) (abs_nonneg _)) (fun k ↦ ?_)
      (hb'.mul_left 2)
    have hdiff_le : |(y' k : ℝ) - (y k : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [(y' k).2.1, (y' k).2.2, (y k).2.1, (y k).2.2]
    rw [mul_comm 2 (b k)]; exact mul_le_mul_of_nonneg_left hdiff_le (hb k)
  have hy_lim : Tendsto ySeq atTop (𝓝 y') := by
    rw [tendsto_pi_nhds]; intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    simp [ySeq, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN]
  exact le_of_tendsto ((((continuous_of_inHoloClass hf).continuousAt.tendsto.comp hy_lim).sub
    tendsto_const_nhds).norm) (Eventually.of_forall fun N ↦ (hprefix N).trans
    (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range N)
      fun k _ ↦ mul_nonneg (hb k) (abs_nonneg _)) (by positivity)))

/-- Sharp boundary behavior at `b = 0`: every function in `InHoloClass 0` is constant. -/
theorem eq_const_of_inHoloClass_zero {f : UnitCubeInf → V} (hf : InHoloClass (0 : ℕ → ℝ) f)
    (y y' : UnitCubeInf) : f y' = f y := by
  have hle := norm_sub_le_of_inHoloClass (fun _ ↦ le_rfl)
    (by simp [InLpSeq, summable_zero]) hf y y'
  simp only [zero_mul, tsum_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end HolomorphyRegularity

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `InHoloClass b`: for every nonnegative `b : ℕ → ℝ` with some
strictly positive entry `0 < b j₀`, there exists a concrete non-constant function in
`InHoloClass b` and a concrete function outside `InHoloClass b`. -/
theorem exists_inHoloClass_nontrivial {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hb_pos : ∃ j₀, 0 < b j₀) :
    (∃ f : UnitCubeInf → ℝ, InHoloClass b f ∧ ∃ y₁ y₂ : UnitCubeInf, f y₁ ≠ f y₂) ∧
      (∃ g : UnitCubeInf → ℝ, ¬ InHoloClass b g) := by
  rcases hb_pos with ⟨j₀, hj₀⟩
  let c : ℝ := b j₀ / (b j₀ + 1); have hc_pos : 0 < c := div_pos hj₀ (by linarith)
  let f : UnitCubeInf → ℝ := fun y ↦ c * (y j₀ : ℝ)
  have hf_hol : InHoloClass b f := by
    rw [inHoloClass_real_iff]
    let F : (ℕ → ℂ) → ℂ := fun z ↦ (c : ℂ) * z j₀
    refine ⟨Set.univ, F, isLInfOpen_univ, Set.subset_univ _, fun z _ j ↦ ?_,
      fun _ _ _ ↦ (continuous_const.mul (continuous_apply j₀)).continuousOn,
      fun y ↦ by simp [F, f], fun z hz ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simpa [F] using (differentiableAt_id.const_mul (c : ℂ))
      · rw [show (fun w : ℂ ↦ F (Function.update z j w)) = fun _ ↦ F z from
          funext fun w ↦ by dsimp [F]; rw [Function.update_of_ne (Ne.symm hj)]]
        exact differentiableAt_const _
    · rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
      have hterm := (hsum.le_tsum j₀ fun j _ ↦ mul_nonneg (bernsteinExcess_nonneg (hρ j))
        (hb j)).trans hle
      have ha_le : Complex.bernsteinSemiMajor (ρ j₀) ≤ 1 + 1 / b j₀ := by
        have := (le_div_iff₀ hj₀).mpr hterm; rw [bernsteinExcess_def] at this; linarith
      have hz_norm := (norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse (hρ j₀)
        (mem_closedBernsteinPolyellipse_iff.mp hzρ j₀)).trans ha_le
      calc ‖F z‖ = c * ‖z j₀‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        _ ≤ c * (1 + 1 / b j₀) := mul_le_mul_of_nonneg_left hz_norm hc_pos.le
        _ = 1 := by dsimp [c]; field_simp [hj₀.ne']
  let y₁ : UnitCubeInf := fun _ ↦ ⟨0, by norm_num⟩
  let y₂ : UnitCubeInf := fun _ ↦ ⟨1, by norm_num⟩
  have hf_ne : f y₁ ≠ f y₂ := by
    simp only [f, ne_eq, mul_eq_mul_left_iff, hc_pos.ne', or_false]
    intro h; norm_num [y₁, y₂] at h
  have hg_not : ¬ InHoloClass b (fun _ : UnitCubeInf ↦ (2 : ℝ)) := by
    rw [inHoloClass_real_iff]; rintro ⟨_, F, _, _, _, _, hext, hbdd⟩
    have hle1 := hbdd _ (unitCubeToComplex_mem_bernsteinRegion zero_le_one y₁)
    rw [hext y₁] at hle1; norm_num at hle1
  exact ⟨⟨f, hf_hol, y₁, y₂, hf_ne⟩, ⟨_, hg_not⟩⟩

private lemma summable_inv_add_one_sq : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-2 : ℝ)) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (2 : ℝ)))).congr fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), ← one_div]

private lemma tsum_inv_add_one_sq_le_two : ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 := by
  have htail : ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 - 1 / (N : ℝ) := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : ((N : ℝ) + 1) ^ (-2 : ℝ) ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        rw [Real.rpow_neg hN1.le, ← one_div,
          show ((N : ℝ) + 1) ^ (2 : ℝ) = ((N : ℝ) + 1) ^ 2 by norm_cast,
          show 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) from by
            field_simp; ring]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hN0 hN1) (by nlinarith)
      linarith
  refine summable_inv_add_one_sq.tsum_le_of_sum_le fun s ↦ ?_
  have hs_le : ∑ j ∈ s, ((j : ℝ) + 1) ^ (-2 : ℝ) ≤
      ∑ j ∈ Finset.range (s.sup id + 1), ((j : ℝ) + 1) ^ (-2 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hdiv0 : (0 : ℝ) ≤ 1 / ((s.sup id + 1 : ℕ) : ℝ) := by positivity
  exact hs_le.trans ((htail (s.sup id + 1) (Nat.succ_pos _)).trans (by linarith))

/-- Non-vacuity witness for `InHoloClassMonotoneLp p` (`0 < p < 1`): constructs a concrete
non-constant function in `ℋ(p, M)` (and hence in `ℋ(1)`) and a concrete function outside
`ℋ(p, M)`. -/
theorem exists_inHoloClassMonotoneLp_nontrivial {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ f : UnitCubeInf → ℝ,
      InHoloClassMonotoneLp p f ∧ InHoloClassLp 1 f ∧ ∃ y₁ y₂ : UnitCubeInf, f y₁ ≠ f y₂) ∧
      (∃ g : UnitCubeInf → ℝ, ¬ InHoloClassMonotoneLp p g) := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / p)); have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  let b : ℕ → ℝ := fun j ↦ c * ((j : ℝ) + 1) ^ (-(2 / p))
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg hc_pos.le (Real.rpow_nonneg (by positivity) _)
  have hb_anti : Antitone b := fun _ _ hij ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (neg_nonpos.mpr (div_nonneg zero_le_two hp0.le))) hc_pos.le
  have hpow_eq : ∀ j : ℕ, ‖b j‖ ^ p = (1 / 2 : ℝ) * ((j : ℝ) + 1) ^ (-2 : ℝ) := fun j ↦ by
    have hb_pos : 0 < b j := mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)
    rw [Real.norm_of_nonneg hb_pos.le, Real.mul_rpow hc_pos.le (Real.rpow_nonneg (by positivity) _),
      show c ^ p = 1 / 2 by dsimp [c]; rw [← Real.rpow_mul zero_le_two, neg_mul,
        one_div_mul_cancel hp0.ne', Real.rpow_neg_one, one_div],
      show (((j : ℝ) + 1) ^ (-(2 / p))) ^ p = ((j : ℝ) + 1) ^ (-2 : ℝ) by
        rw [← Real.rpow_mul (by positivity), neg_mul, div_mul_cancel₀ _ hp0.ne']]
  have hb_mon : InMonotoneLp p b := inMonotoneLp_of_antitone hb_nn hb_anti (by
    rw [inLpSeq_def]; simp_rw [hpow_eq]; exact summable_inv_add_one_sq.mul_left _)
  have hb_norm : monotoneLpNorm p b ≤ 1 := by
    rw [monotoneLpNorm_eq_lpNorm_of_antitone hb_nn hb_anti, lpNorm_def]
    exact Real.rpow_le_one (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (by simp_rw [hpow_eq]; rw [tsum_mul_left]; linarith [tsum_inv_add_one_sq_le_two])
      (one_div_nonneg.mpr hp0.le)
  have hpos0 : (0 : ℝ) < (0 : ℕ) + 1 := by positivity
  obtain ⟨⟨f, hf_hol, y₁, y₂, hne⟩, _⟩ := exists_inHoloClass_nontrivial hb_nn
    ⟨0, mul_pos hc_pos (Real.rpow_pos_of_pos hpos0 _)⟩
  have hf_mon : InHoloClassMonotoneLp p f := ⟨b, hb_nn, hb_mon, hb_norm, hf_hol⟩
  have hg_not : ¬ InHoloClassMonotoneLp p (fun _ : UnitCubeInf ↦ (2 : ℝ)) := by
    rintro ⟨b', _, _, _, hb'_hol⟩; rw [inHoloClass_real_iff] at hb'_hol
    rcases hb'_hol with ⟨_, F, _, _, _, _, hext, hbdd⟩
    have hle1 := hbdd _ (unitCubeToComplex_mem_bernsteinRegion zero_le_one y₁)
    rw [hext y₁] at hle1; norm_num at hle1
  exact ⟨⟨f, hf_mon, (hf_mon.inHoloClassLp hp0.le).mono_exponent hp0 hp1.le, y₁, y₂, hne⟩,
    ⟨_, hg_not⟩⟩

end Papers.arxiv_2404_03761
