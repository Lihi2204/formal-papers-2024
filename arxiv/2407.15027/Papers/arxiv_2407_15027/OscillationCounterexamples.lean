module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MeasureEntropy
public import Papers.arxiv_2407_15027.ScaleCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Non-Constant Potential Oscillation Counterexamples

This module constructs under standard Lean axioms a `(1 / 1000)`-rescaled invertible two-sided
binary shift `(TinyBitShiftSpace, tinyBitShift)` equipped with the uniform i.i.d. Bernoulli
probability measure `tinyBitMeasure` and the non-constant nonnegative continuous coordinate
indicator potential `tinyBitIndicator` (`0` when coordinate `0` is `false`, `1` when `true`).

Because `TinyBitShiftSpace` is a nontrivial compact Borel metric space of diameter at most
`3 / 1000` on which `tinyBitShift` is a homeomorphism satisfying `Dynamics.HasSpecification` and
ergodicity with respect to `tinyBitMeasure`, every Bowen ball of radius `r > 3 / 1000` equals
`Set.univ`, while `tinyBitIndicator` has integral `1 / 2`, modulus of oscillation `1` at every
scale `ε > 1 / 1000`, and vanishing Birkhoff sums along the fixed point `tinyBitZero`. This yields
two standing-assumption counterexamples:

1. **`counterexample_potential_span_nonconstant_nonneg`**: even when `f` is bijective with
   specification, `ψ ≥ 0` is continuous, and Katok scale entropies use standard `(f, ε, δ)`
   argument order, omitting `- potentialOsc ψ ε * Real.log (1 / ε)` from the ergodic potential
   spanning lower bound fails at `ε = 1 / 80`.
2. **`counterexample_riesz_ball_omitted_log_oscillation`**: in the Riesz-product Bowen-ball upper
   bound and pressure-distribution step on `birkhoffLevelSet`, subtracting unscaled
   `potentialOsc ψ ε₀` instead of `potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))` fails at
   `ε₀ = 1 / 160` for every sequence of Borel probability measures and every `n ≥ 1`, as well as
   for the critical Bowen Carathéodory threshold `bowenPotCrit`.

## Main declarations

- `Papers.arxiv_2407_15027.TinyBitShiftSpace`, `Papers.arxiv_2407_15027.tinyBitDist`,
  `Papers.arxiv_2407_15027.tinyBitHomeomorph`, `Papers.arxiv_2407_15027.tinyBitShift`,
  `Papers.arxiv_2407_15027.tinyBitMeasure`, `Papers.arxiv_2407_15027.tinyBitZero`,
  `Papers.arxiv_2407_15027.tinyBitIndicator`
- `Papers.arxiv_2407_15027.hasSpecification_tinyBitShift`,
  `Papers.arxiv_2407_15027.ergodic_tinyBitShift`,
  `Papers.arxiv_2407_15027.bowenBall_tinyBit_eq_univ`
- `Papers.arxiv_2407_15027.continuous_tinyBitIndicator`,
  `Papers.arxiv_2407_15027.tinyBitIndicator_nonneg`,
  `Papers.arxiv_2407_15027.integral_tinyBitIndicator`,
  `Papers.arxiv_2407_15027.potentialOsc_tinyBitIndicator`,
  `Papers.arxiv_2407_15027.birkhoffSum_tinyBitIndicator_tinyBitZero`
- `Papers.arxiv_2407_15027.smallDiamPartitionEntropy_tinyBitShift_eq_zero`,
  `Papers.arxiv_2407_15027.bowenPotCrit_tinyBitShift_univ_eq_zero`
- `Papers.arxiv_2407_15027.counterexample_potential_span_nonconstant_nonneg`,
  `Papers.arxiv_2407_15027.counterexample_riesz_ball_omitted_log_oscillation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- `\label{lem 3.4}` (`main.tex` lines 633–637): `counterexample_potential_span_nonconstant_nonneg`.
- `\label{lem 3.20}` (`main.tex` line 1076) and inline inequality (`main.tex` line 1108):
  `counterexample_riesz_ball_omitted_log_oscillation`.

## Formalization Notes

Documents statement discrepancies in `\label{lem 3.4}` (omitted `- Var(ψ, ε) log(1 / ε)` term for
non-constant nonnegative potentials) and `\label{lem 3.20}` / line 1108 (omitted `log(1 / (5 ε₀))`
factor on `Var(ψ, ε₀)`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_15027

open Bornology Dynamics ExpGrowth Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ## Section 1: `(1 / 1000)`-Rescaled Two-Sided Binary Shift -/

/-- Dedicated wrapper around `ℤ → Bool` equipped with `(1 / 1000)` times the dyadically weighted
two-sided shift metric so that `diam Set.univ ≤ 3 / 1000` and all instances stay local. -/
@[ext]
structure TinyBitShiftSpace where
  /-- Underlying bi-infinite `Bool`-valued sequence. -/
  seq : ℤ → Bool

/-- Rescaled weighted shift distance `(1 / 1000) * shiftWeightedDist x.seq y.seq` on
`TinyBitShiftSpace`. -/
noncomputable def tinyBitDist (x y : TinyBitShiftSpace) : ℝ :=
  (1 / 1000 : ℝ) *
    @Dynamics.shiftWeightedDist Bool Dynamics.boolDiscreteMetricSpace.toPseudoMetricSpace
      x.seq y.seq

/-- Unapplied definitional unfolding of `tinyBitDist`. -/
theorem tinyBitDist_def :
    tinyBitDist = fun x y : TinyBitShiftSpace ↦
      (1 / 1000 : ℝ) *
        @Dynamics.shiftWeightedDist Bool Dynamics.boolDiscreteMetricSpace.toPseudoMetricSpace
          x.seq y.seq := by rfl

/-- Pointwise evaluation of `tinyBitDist`. -/
@[simp]
theorem tinyBitDist_apply (x y : TinyBitShiftSpace) :
    tinyBitDist x y =
      (1 / 1000 : ℝ) *
        @Dynamics.shiftWeightedDist Bool Dynamics.boolDiscreteMetricSpace.toPseudoMetricSpace
          x.seq y.seq := by rfl

private lemma isOpen_tinyBit_iff (s : Set TinyBitShiftSpace) :
    @IsOpen TinyBitShiftSpace
        (TopologicalSpace.induced TinyBitShiftSpace.seq Pi.topologicalSpace) s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, tinyBitDist x y < ε → y ∈ s := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine ⟨fun ⟨t, ht_open, hts⟩ x hx ↦ ?_, fun hs ↦ ?_⟩
  · subst hts
    obtain ⟨ε, hε, hball⟩ := (isOpen_pi_iff_shiftWeightedDist t).mp ht_open x.seq hx
    exact ⟨ε / 1000, by positivity,
      fun y hy ↦ hball y.seq (by simp only [tinyBitDist_apply] at hy; linarith)⟩
  · refine ⟨TinyBitShiftSpace.mk ⁻¹' s,
      (isOpen_pi_iff_shiftWeightedDist _).mpr fun ω hω ↦ ?_, by ext ⟨_⟩; rfl⟩
    obtain ⟨ε, hε, hball⟩ := hs ⟨ω⟩ hω
    exact ⟨1000 * ε, by positivity,
      fun η hη ↦ hball ⟨η⟩ (by simp only [tinyBitDist_apply]; linarith)⟩

noncomputable instance instMetricSpaceTinyBitShift : MetricSpace TinyBitShiftSpace :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  @MetricSpace.ofDistTopology TinyBitShiftSpace
    (TopologicalSpace.induced TinyBitShiftSpace.seq Pi.topologicalSpace) tinyBitDist
    (fun x ↦ by simp [tinyBitDist_apply])
    (fun x y ↦ by simp [tinyBitDist_apply, shiftWeightedDist_comm])
    (fun x y z ↦ by
      simp only [tinyBitDist_apply]; linarith [shiftWeightedDist_triangle x.seq y.seq z.seq])
    (by exact isOpen_tinyBit_iff)
    fun {x y} h ↦ TinyBitShiftSpace.ext <| funext fun n ↦ by
      simp only [tinyBitDist_apply] at h
      have hw0 : shiftWeightedDist x.seq y.seq = 0 := by linarith
      have hle : dist (x.seq n) (y.seq n) / (2 : ℝ) ^ n.natAbs ≤ 0 := by
        simpa [hw0] using div_two_pow_le_shiftWeightedDist x.seq y.seq n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
      have h0 : dist (x.seq n) (y.seq n) ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at hm
      exact eq_of_dist_eq_zero (le_antisymm h0 dist_nonneg)

private lemma dist_tinyBit_eq (x y : TinyBitShiftSpace) : dist x y = tinyBitDist x y := rfl

private lemma isInducing_tinyBit_seq : Topology.IsInducing TinyBitShiftSpace.seq := ⟨rfl⟩

/-- Every pair of points in `TinyBitShiftSpace` has distance at most `3 / 1000`. -/
theorem dist_tinyBit_le (x y : TinyBitShiftSpace) : dist x y ≤ 3 / 1000 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  have hdiam_bool : Metric.diam (Set.univ : Set Bool) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ by
      change (if a = b then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num
  rw [dist_tinyBit_eq, tinyBitDist_apply]
  linarith [shiftWeightedDist_le_diam x.seq y.seq]

/-- The diameter of `TinyBitShiftSpace` is at most `3 / 1000`. -/
theorem diam_tinyBit_univ_le : Metric.diam (Set.univ : Set TinyBitShiftSpace) ≤ 3 / 1000 :=
  Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ dist_tinyBit_le x y

/-- Every Bowen ball of radius `r > 3 / 1000` in `TinyBitShiftSpace` equals `Set.univ`. -/
theorem bowenBall_tinyBit_eq_univ (f : TinyBitShiftSpace → TinyBitShiftSpace) (n : ℕ)
    (c : TinyBitShiftSpace) {r : ℝ} (hr : 3 / 1000 < r) :
    Dynamics.bowenBall f n c r = Set.univ :=
  Set.eq_univ_of_forall fun y ↦
    Dynamics.mem_bowenBall_iff.mpr fun k _ ↦ (dist_tinyBit_le (f^[k] y) (f^[k] c)).trans_lt hr

/-- Homeomorphism identifying `TinyBitShiftSpace` with `ℤ → Bool` in the product topology. -/
def tinyBitHomeomorph : TinyBitShiftSpace ≃ₜ (ℤ → Bool) where
  toFun := TinyBitShiftSpace.seq
  invFun := TinyBitShiftSpace.mk
  left_inv := by intro ⟨_⟩; rfl
  right_inv := by intro _; rfl
  continuous_toFun := isInducing_tinyBit_seq.continuous
  continuous_invFun := isInducing_tinyBit_seq.continuous_iff.mpr continuous_id

/-- Definitional characterization of `tinyBitHomeomorph` via its underlying function. -/
theorem tinyBitHomeomorph_def :
    (tinyBitHomeomorph : TinyBitShiftSpace → (ℤ → Bool)) = TinyBitShiftSpace.seq := by rfl

/-- Evaluation of `tinyBitHomeomorph`. -/
@[simp] theorem tinyBitHomeomorph_apply (x : TinyBitShiftSpace) :
    tinyBitHomeomorph x = x.seq := by rfl

/-- Evaluation of `tinyBitHomeomorph.symm`. -/
@[simp] theorem tinyBitHomeomorph_symm_apply (ω : ℤ → Bool) :
    tinyBitHomeomorph.symm ω = ⟨ω⟩ := by rfl

instance instCompactSpaceTinyBitShift : CompactSpace TinyBitShiftSpace :=
  tinyBitHomeomorph.symm.compactSpace

instance instNontrivialTinyBitShift : Nontrivial TinyBitShiftSpace :=
  ⟨⟨fun _ ↦ false⟩, ⟨fun _ ↦ true⟩,
    fun h ↦ by simpa using congrFun (congrArg TinyBitShiftSpace.seq h) 0⟩

noncomputable instance instMeasurableSpaceTinyBitShift : MeasurableSpace TinyBitShiftSpace :=
  borel TinyBitShiftSpace

instance instBorelSpaceTinyBitShift : BorelSpace TinyBitShiftSpace := ⟨rfl⟩

instance instStandardBorelSpaceTinyBitShift : StandardBorelSpace TinyBitShiftSpace := by
  have : SecondCountableTopology TinyBitShiftSpace := tinyBitHomeomorph.secondCountableTopology
  have : PolishSpace TinyBitShiftSpace := inferInstance
  infer_instance

/-- Two-sided left shift homeomorphism `x ↦ (k ↦ x.seq (k + 1))` on `TinyBitShiftSpace`. -/
def tinyBitShift : TinyBitShiftSpace ≃ₜ TinyBitShiftSpace where
  toFun x := ⟨fun k ↦ x.seq (k + 1)⟩
  invFun x := ⟨fun k ↦ x.seq (k - 1)⟩
  left_inv x := TinyBitShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.sub_add_cancel k 1))
  right_inv x := TinyBitShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.add_sub_cancel k 1))
  continuous_toFun :=
    isInducing_tinyBit_seq.continuous_iff.mpr <|
      continuous_pi fun k ↦ (continuous_apply (k + 1)).comp isInducing_tinyBit_seq.continuous
  continuous_invFun :=
    isInducing_tinyBit_seq.continuous_iff.mpr <|
      continuous_pi fun k ↦ (continuous_apply (k - 1)).comp isInducing_tinyBit_seq.continuous

/-- Unapplied definitional action of `tinyBitShift` as a map. -/
theorem tinyBitShift_def :
    (tinyBitShift : TinyBitShiftSpace → TinyBitShiftSpace) =
      fun x ↦ ⟨fun k ↦ x.seq (k + 1)⟩ := by rfl

/-- Pointwise evaluation of `tinyBitShift`. -/
theorem tinyBitShift_apply (x : TinyBitShiftSpace) :
    tinyBitShift x = ⟨fun k ↦ x.seq (k + 1)⟩ := by rfl

/-- Pointwise evaluation of `tinyBitShift.symm`. -/
theorem tinyBitShift_symm_apply (x : TinyBitShiftSpace) :
    tinyBitShift.symm x = ⟨fun k ↦ x.seq (k - 1)⟩ := by rfl

/-- Coordinatewise evaluation of `tinyBitShift`. -/
@[simp, grind =] theorem tinyBitShift_seq (x : TinyBitShiftSpace) (k : ℤ) :
    (tinyBitShift x).seq k = x.seq (k + 1) := by rfl

/-- Coordinatewise evaluation of `tinyBitShift.symm`. -/
@[simp, grind =] theorem tinyBitShift_symm_seq (x : TinyBitShiftSpace) (k : ℤ) :
    (tinyBitShift.symm x).seq k = x.seq (k - 1) := by rfl

/-- `tinyBitShift` satisfies the specification property `Dynamics.HasSpecification`. -/
theorem hasSpecification_tinyBitShift : Dynamics.HasSpecification ⇑tinyBitShift := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let mZ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  exact (@hasSpecification_iff_of_homeomorph_compactSpace (ℤ → Bool) TinyBitShiftSpace
    mZ.toPseudoMetricSpace inferInstance inferInstance inferInstance tinyBitHomeomorph.symm
    ⇑(twoSidedShift Bool) ⇑tinyBitShift (fun _ ↦ rfl)).mp
    (hasSpecification_twoSidedShift_weighted Bool)

/-- Uniform i.i.d. Bernoulli probability measure on `TinyBitShiftSpace`. -/
noncomputable def tinyBitMeasure : Measure TinyBitShiftSpace :=
  (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)).map
    tinyBitHomeomorph.symm.toMeasurableEquiv

/-- Definitional unfolding of `tinyBitMeasure`. -/
theorem tinyBitMeasure_def :
    tinyBitMeasure =
      (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)).map
        tinyBitHomeomorph.symm.toMeasurableEquiv := by rfl

instance instIsProbabilityMeasureTinyBitMeasure : IsProbabilityMeasure tinyBitMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    tinyBitHomeomorph.symm.toMeasurableEquiv.measurable.aemeasurable).mpr inferInstance

private def projIntToNatTiny (x : ℤ → Bool) (n : ℕ) : Bool := x (n : ℤ)

private lemma ergodic_twoSidedShift_bool_tiny :
    Ergodic ⇑(twoSidedShift Bool)
      (Measure.infinitePi fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool)) := by
  let p₂ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let νZ := Measure.infinitePi fun _ : ℤ ↦ p₂
  let νN := Measure.infinitePi fun _ : ℕ ↦ p₂
  have hproj : MeasurePreserving projIntToNatTiny νZ νN :=
    ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n : ℤ),
      Measure.map_infinitePi_infinitePi_of_inj Int.ofNat_injective⟩
  have hmpZ : MeasurePreserving ⇑(twoSidedShift Bool) νZ νZ :=
    ⟨(twoSidedShift Bool).continuous.measurable,
      Measure.map_infinitePi_infinitePi_of_inj (add_left_injective (1 : ℤ))⟩
  let shNeg : ℕ → (ℤ → Bool) → (ℕ → Bool) := fun M x n ↦ x ((n : ℤ) - (M : ℤ))
  have hshNeg_meas (M : ℕ) : Measurable (shNeg M) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply ((n : ℤ) - (M : ℤ))
  let 𝒜 : Set (Set (ℤ → Bool)) :=
    {A | ∃ (M : ℕ) (C : Set (ℕ → Bool)), MeasurableSet C ∧ A = shNeg M ⁻¹' C}
  have h𝒜_alg : IsSetAlgebra 𝒜 :=
    { empty_mem := ⟨0, ∅, .empty, rfl⟩
      compl_mem := fun {_} ⟨M, C, hC, hA⟩ ↦ ⟨M, Cᶜ, hC.compl, hA ▸ rfl⟩
      union_mem := fun {_ _} ⟨M₁, C₁, hC₁, hA₁⟩ ⟨M₂, C₂, hC₂, hA₂⟩ ↦ by
        let M := max M₁ M₂
        refine ⟨M, (TauCeti.Probability.shift Bool)^[M - M₁] ⁻¹' C₁ ∪
          (TauCeti.Probability.shift Bool)^[M - M₂] ⁻¹' C₂,
          (TauCeti.Probability.measurable_shift_iterate (M - M₁) hC₁).union
            (TauCeti.Probability.measurable_shift_iterate (M - M₂) hC₂), ?_⟩
        have hrel (m : ℕ) (hm : m ≤ M) (D : Set (ℕ → Bool)) :
            shNeg M ⁻¹' ((TauCeti.Probability.shift Bool)^[M - m] ⁻¹' D) = shNeg m ⁻¹' D := by
          ext x; simp only [Set.mem_preimage]
          suffices (TauCeti.Probability.shift Bool)^[M - m] (shNeg M x) = shNeg m x by rw [this]
          funext n; rw [TauCeti.Probability.shift_iterate_apply]
          exact congrArg x (by dsimp [shNeg]; omega)
        rw [hA₁, hA₂, Set.preimage_union, hrel M₁ (le_max_left _ _), hrel M₂ (le_max_right _ _)] }
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = MeasurableSpace.pi := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ⟨M, _, hC, hA⟩ ↦
        hA ▸ hshNeg_meas M hC)
      (iSup_le fun z ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s hs ↦ ?_)
    let M : ℕ := z.natAbs
    let n : ℕ := (z + (M : ℤ)).toNat
    have hzn : (n : ℤ) - (M : ℤ) = z := by dsimp [M, n]; omega
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨M, (fun y : ℕ → Bool ↦ y n) ⁻¹' s, measurable_pi_apply n hs, by
        ext x; simp only [Set.mem_preimage]; dsimp only [shNeg]; rw [hzn]⟩
  rw [hmpZ.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜_alg h𝒜_gen]
  rintro A ⟨M, C, hC, rfl⟩
  have hErgN : Ergodic (TauCeti.Probability.shift Bool) νN :=
    Measure.ergodic_shift_infinitePi_const p₂
  have hiterM : (⇑(twoSidedShift Bool))^[M] ⁻¹' (shNeg M ⁻¹' C) = projIntToNatTiny ⁻¹' C := by
    ext x; simp only [Set.mem_preimage]
    suffices shNeg M ((⇑(twoSidedShift Bool))^[M] x) = projIntToNatTiny x by rw [this]
    funext n; dsimp only [shNeg, projIntToNatTiny]; rw [twoSidedShift_iterate_apply]
    exact congrArg x (by omega)
  have hA_real : νZ.real (shNeg M ⁻¹' C) = νN.real C := by
    rw [← (hmpZ.iterate M).measureReal_preimage (hshNeg_meas M hC).nullMeasurableSet,
      hiterM, hproj.measureReal_preimage hC.nullMeasurableSet]
  have hinter_real (k : ℕ) :
      νZ.real ((shNeg M ⁻¹' C) ∩ (⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) =
        νN.real (C ∩ (TauCeti.Probability.shift Bool)^[k] ⁻¹' C) := by
    have hm_inter : MeasurableSet
        ((shNeg M ⁻¹' C) ∩ (⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) :=
      (hshNeg_meas M hC).inter ((hmpZ.iterate k).measurable (hshNeg_meas M hC))
    have hcomm : (⇑(twoSidedShift Bool))^[M] ⁻¹'
        ((⇑(twoSidedShift Bool))^[k] ⁻¹' (shNeg M ⁻¹' C)) =
        (⇑(twoSidedShift Bool))^[k] ⁻¹' ((⇑(twoSidedShift Bool))^[M] ⁻¹' (shNeg M ⁻¹' C)) := by
      ext x; simp only [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm]
    have hsemik : (⇑(twoSidedShift Bool))^[k] ⁻¹' (projIntToNatTiny ⁻¹' C) =
        projIntToNatTiny ⁻¹' ((TauCeti.Probability.shift Bool)^[k] ⁻¹' C) := by
      ext x; simp only [Set.mem_preimage]
      suffices projIntToNatTiny ((⇑(twoSidedShift Bool))^[k] x) =
          (TauCeti.Probability.shift Bool)^[k] (projIntToNatTiny x) by rw [this]
      funext n; rw [TauCeti.Probability.shift_iterate_apply, projIntToNatTiny,
        twoSidedShift_iterate_apply]; exact congrArg x (by omega)
    rw [← (hmpZ.iterate M).measureReal_preimage hm_inter.nullMeasurableSet,
      Set.preimage_inter, hcomm, hiterM, hsemik, ← Set.preimage_inter,
      hproj.measureReal_preimage
        (hC.inter (TauCeti.Probability.measurable_shift_iterate k hC)).nullMeasurableSet]
  have hlim := (hErgN.toMeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hErgN)
    C C hC hC
  simpa only [hA_real, hinter_real, probReal_univ, mul_one, sq, Set.inter_comm] using hlim

/-- `tinyBitShift` is ergodic with respect to `tinyBitMeasure`. -/
theorem ergodic_tinyBitShift : Ergodic ⇑tinyBitShift tinyBitMeasure :=
  MeasurePreserving.ergodic_of_ergodic_semiconj
    ⟨tinyBitHomeomorph.symm.toMeasurableEquiv.measurable, rfl⟩ ergodic_twoSidedShift_bool_tiny
    tinyBitShift.continuous.measurable fun _ ↦ rfl

/-! ## Section 2: Non-Constant Nonnegative Coordinate Indicator Potential -/

/-- All-`false` fixed point of `tinyBitShift` in `TinyBitShiftSpace`. -/
def tinyBitZero : TinyBitShiftSpace := ⟨fun _ ↦ false⟩

/-- Definitional unfolding of `tinyBitZero`. -/
theorem tinyBitZero_def : tinyBitZero = ⟨fun _ ↦ false⟩ := by rfl

/-- Coordinatewise evaluation of `tinyBitZero`. -/
@[simp] theorem tinyBitZero_seq (k : ℤ) : tinyBitZero.seq k = false := by rfl

/-- `tinyBitZero` is a fixed point of `tinyBitShift`. -/
@[simp] theorem tinyBitShift_tinyBitZero : tinyBitShift tinyBitZero = tinyBitZero := by
  ext k; rfl

private def tinyBitPulse : TinyBitShiftSpace := ⟨fun k ↦ decide (k = 0)⟩

private lemma dist_tinyBitZero_pulse : dist tinyBitZero tinyBitPulse = 1 / 1000 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  rw [dist_tinyBit_eq, tinyBitDist_apply, shiftWeightedDist_def]
  have hterm : (fun n : ℤ ↦ dist (tinyBitZero.seq n) (tinyBitPulse.seq n) / (2 : ℝ) ^ n.natAbs) =
      fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn
      change (if false = decide ((0 : ℤ) = 0) then (0 : ℝ) else 1) / (2 : ℝ) ^ (0 : ℤ).natAbs = _
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      have hfalse : tinyBitPulse.seq n = false := decide_eq_false hn
      rw [tinyBitZero_seq, hfalse, dist_self, zero_div]
  rw [hterm, tsum_ite_eq, mul_one]

/-- Non-constant nonnegative continuous potential equal to `1` when coordinate `0` is `true` and
`0` when coordinate `0` is `false`. -/
def tinyBitIndicator (x : TinyBitShiftSpace) : ℝ :=
  if x.seq 0 then 1 else 0

/-- Unapplied definitional unfolding of `tinyBitIndicator`. -/
theorem tinyBitIndicator_def :
    tinyBitIndicator = fun x : TinyBitShiftSpace ↦ if x.seq 0 then 1 else 0 := by rfl

/-- Pointwise evaluation of `tinyBitIndicator`. -/
@[simp] theorem tinyBitIndicator_apply (x : TinyBitShiftSpace) :
    tinyBitIndicator x = if x.seq 0 then 1 else 0 := by rfl

/-- `tinyBitIndicator` is continuous on `TinyBitShiftSpace`. -/
theorem continuous_tinyBitIndicator : Continuous tinyBitIndicator := by
  have hcoord : Continuous (fun x : TinyBitShiftSpace ↦ x.seq 0) :=
    (continuous_apply (0 : ℤ)).comp tinyBitHomeomorph.continuous
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp hcoord

/-- `tinyBitIndicator` is nonnegative everywhere. -/
theorem tinyBitIndicator_nonneg (x : TinyBitShiftSpace) : 0 ≤ tinyBitIndicator x := by
  rw [tinyBitIndicator_apply]; split_ifs <;> norm_num

private lemma tinyBitIndicator_le_one (x : TinyBitShiftSpace) : tinyBitIndicator x ≤ 1 := by
  rw [tinyBitIndicator_apply]; split_ifs <;> norm_num

/-- Along the fixed point `tinyBitZero`, all Birkhoff sums of `tinyBitIndicator` vanish. -/
@[simp] theorem birkhoffSum_tinyBitIndicator_tinyBitZero (n : ℕ) :
    birkhoffSum ⇑tinyBitShift tinyBitIndicator n tinyBitZero = 0 := by
  have hfp : Function.IsFixedPt (⇑tinyBitShift) tinyBitZero := tinyBitShift_tinyBitZero
  rw [birkhoffSum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hfp.iterate k]; simp

/-- The integral of `tinyBitIndicator` against `tinyBitMeasure` equals `1 / 2`. -/
theorem integral_tinyBitIndicator :
    ∫ x, tinyBitIndicator x ∂tinyBitMeasure = 1 / 2 := by
  let S : Set TinyBitShiftSpace := {x : TinyBitShiftSpace | x.seq 0 = true}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton true).preimage
      ((continuous_apply (0 : ℤ)).comp tinyBitHomeomorph.continuous).measurable
  have hind : tinyBitIndicator = S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    by_cases hx : x.seq 0 = true
    · simp [S, hx]
    · simp [S, Bool.eq_false_iff.mpr hx]
  have hmeas_S : tinyBitMeasure S = 1 / 2 := by
    rw [tinyBitMeasure_def, Measure.map_apply
      tinyBitHomeomorph.symm.toMeasurableEquiv.measurable hS_meas]
    have hpre : tinyBitHomeomorph.symm.toMeasurableEquiv ⁻¹' S =
        Set.pi (({(0 : ℤ)} : Finset ℤ) : Set ℤ) (fun _ ↦ ({true} : Set Bool)) := by
      ext ω; simp [S]
    rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℤ ↦ uniformOn (Set.univ : Set Bool))
        (mt := fun _ _ ↦ measurableSet_singleton true),
      Finset.prod_singleton, uniformOn_univ, Measure.count_singleton', Fintype.card_bool]
    · norm_num
    · exact measurableSet_singleton true
  rw [hind, integral_indicator hS_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    hmeas_S]
  norm_num

/-- At every scale `ε > 1 / 1000`, the modulus of oscillation `potentialOsc tinyBitIndicator ε`
equals `1`. -/
theorem potentialOsc_tinyBitIndicator {ε : ℝ} (hε : 1 / 1000 < ε) :
    potentialOsc tinyBitIndicator ε = 1 := by
  refine le_antisymm ?_ ?_
  · rw [potentialOsc_def]
    have hε0 : 0 < ε := by linarith
    refine csSup_le ⟨0, tinyBitZero, tinyBitZero, by simpa using hε0, by simp⟩ ?_
    rintro _ ⟨x, y, -, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [tinyBitIndicator_le_one x, tinyBitIndicator_nonneg y],
       by linarith [tinyBitIndicator_le_one y, tinyBitIndicator_nonneg x]⟩
  · have hdist : dist tinyBitZero tinyBitPulse < ε := dist_tinyBitZero_pulse.trans_lt hε
    have habs : |tinyBitIndicator tinyBitZero - tinyBitIndicator tinyBitPulse| = 1 := by
      simp [tinyBitPulse]
    exact habs ▸ abs_sub_le_potentialOsc continuous_tinyBitIndicator hdist

/-! ## Section 3: Scale-Entropy, Spanning-Sum, and Bowen Threshold Evaluations -/

private lemma katokScaleEntropy_tinyBit_eq_zero {r : ℝ} (hr : 3 / 1000 < r) {δ : ℝ≥0∞}
    (hδ0 : 0 < δ) :
    MeasureTheory.katokLowerScaleEntropy tinyBitMeasure ⇑tinyBitShift r δ = 0 ∧
      MeasureTheory.katokUpperScaleEntropy tinyBitMeasure ⇑tinyBitShift r δ = 0 := by
  have hup0 : MeasureTheory.katokUpperScaleEntropy tinyBitMeasure ⇑tinyBitShift r δ = 0 := by
    have hcard1 (n : ℕ) :
        MeasureTheory.katokBallMincard tinyBitMeasure ⇑tinyBitShift n r δ ≤ 1 := by
      have hcov : 1 - δ < tinyBitMeasure (⋃ x ∈ ({tinyBitZero} : Finset TinyBitShiftSpace),
          Dynamics.bowenBall ⇑tinyBitShift n x r) := by
        simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
          bowenBall_tinyBit_eq_univ _ _ _ hr, measure_univ]
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0.ne'
      exact (iInf₂_le ({tinyBitZero} : Finset TinyBitShiftSpace) hcov).trans (by simp)
    rw [MeasureTheory.katokUpperScaleEntropy_def]
    have hle : expGrowthSup (fun n ↦
        (MeasureTheory.katokBallMincard tinyBitMeasure ⇑tinyBitShift n r δ : ℝ≥0∞)) ≤ 0 :=
      (expGrowthSup_monotone fun n ↦
        (ENat.toENNReal_mono (hcard1 n)).trans_eq ENat.toENNReal_one).trans_eq
          (expGrowthSup_const one_ne_zero ENNReal.one_ne_top)
    exact nonpos_iff_eq_zero.mp ((EReal.toENNReal_le_toENNReal hle).trans_eq EReal.toENNReal_zero)
  exact ⟨nonpos_iff_eq_zero.mp
    ((MeasureTheory.katokLowerScaleEntropy_le_upper _ _ _ _).trans_eq hup0), hup0⟩

private lemma katokScaledSpanSum_tinyBitIndicator_eq_one {r : ℝ} (hr0 : 3 / 1000 < r)
    (hr1 : r ≤ 1) (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n δ r = 1 := by
  have hr_pos : 0 < r := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr_pos).mpr hr1)
  refine le_antisymm ?_ ?_
  · have huniv : ENNReal.ofReal (1 - δ) ≤ tinyBitMeasure Set.univ := by
      rw [measure_univ]; exact ENNReal.ofReal_le_one.mpr (by linarith)
    have hspan : Dynamics.IsMetricSpanning ⇑tinyBitShift Set.univ n r
        (({tinyBitZero} : Finset TinyBitShiftSpace) : Set TinyBitShiftSpace) := by
      rw [Dynamics.isMetricSpanning_iff]
      intro y _; exact ⟨tinyBitZero, by simp, by rw [bowenBall_tinyBit_eq_univ _ _ _ hr0]; trivial⟩
    refine (katokScaledSpanSum_le_scaledSpanSum ⇑tinyBitShift tinyBitIndicator n r huniv).trans ?_
    exact (scaledSpanSum_le_sum hspan).trans_eq (by simp [potWeight_def])
  · rw [katokScaledSpanSum_def]
    refine le_iInf₂ fun G hG ↦ le_iInf₂ fun E hE ↦ ?_
    have hGne : G.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hG
      exact not_lt_of_ge hG (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨y₀, hy₀⟩ := hGne
    obtain ⟨x₀, hx₀E, _⟩ := Dynamics.isMetricSpanning_iff.mp hE y₀ hy₀
    have hbirk_nn : 0 ≤ birkhoffSum ⇑tinyBitShift tinyBitIndicator n x₀ :=
      Finset.sum_nonneg fun k _ ↦ tinyBitIndicator_nonneg _
    have hw_ge : (1 : ℝ≥0∞) ≤ potWeight ⇑tinyBitShift r 0 tinyBitIndicator x₀ n := by
      rw [potWeight_def, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using Real.one_le_exp (mul_nonneg hbirk_nn hlog_nn))
    exact hw_ge.trans (Finset.single_le_sum
      (f := fun x ↦ potWeight ⇑tinyBitShift r 0 tinyBitIndicator x n)
      (fun _ _ ↦ zero_le) (Finset.mem_coe.mp hx₀E))

private lemma katokPotentialSpanSum_tinyBitIndicator_eq_one {r : ℝ} (hr0 : 3 / 1000 < r)
    (hr1 : r ≤ 1) (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    katokPotentialSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n δ r = 1 := by
  have hr_pos : 0 < r := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr_pos).mpr hr1)
  rw [katokPotentialSpanSum_def]
  let S : Set ℝ := {w : ℝ | ∃ G : Set TinyBitShiftSpace,
    ENNReal.ofReal (1 - δ) ≤ tinyBitMeasure G ∧
    ∃ E : Finset TinyBitShiftSpace,
      Dynamics.IsMetricSpanning ⇑tinyBitShift G n r (E : Set TinyBitShiftSpace) ∧
      w = ∑ x ∈ E, Real.exp (Real.log (1 / r) * birkhoffSum ⇑tinyBitShift tinyBitIndicator n x)}
  change sInf S = 1
  have hmem_one : (1 : ℝ) ∈ S := by
    refine ⟨Set.univ, ?_, {tinyBitZero}, ?_, by simp⟩
    · rw [measure_univ]; exact ENNReal.ofReal_le_one.mpr (by linarith)
    · rw [Dynamics.isMetricSpanning_iff]
      intro y _; exact ⟨tinyBitZero, by simp, by rw [bowenBall_tinyBit_eq_univ _ _ _ hr0]; trivial⟩
  have hle_all : ∀ w ∈ S, (1 : ℝ) ≤ w := by
    rintro _ ⟨G, hG, E, hE, rfl⟩
    have hGne : G.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hG
      exact not_lt_of_ge hG (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨y₀, hy₀⟩ := hGne
    obtain ⟨x₀, hx₀E, _⟩ := Dynamics.isMetricSpanning_iff.mp hE y₀ hy₀
    have hbirk_nn : 0 ≤ birkhoffSum ⇑tinyBitShift tinyBitIndicator n x₀ :=
      Finset.sum_nonneg fun k _ ↦ tinyBitIndicator_nonneg _
    have hexp_ge : (1 : ℝ) ≤
        Real.exp (Real.log (1 / r) * birkhoffSum ⇑tinyBitShift tinyBitIndicator n x₀) :=
      Real.one_le_exp (mul_nonneg hlog_nn hbirk_nn)
    exact hexp_ge.trans (Finset.single_le_sum
      (f := fun x ↦ Real.exp (Real.log (1 / r) * birkhoffSum ⇑tinyBitShift tinyBitIndicator n x))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_coe.mp hx₀E))
  exact le_antisymm (csInf_le ⟨1, hle_all⟩ hmem_one) (le_csInf ⟨1, hmem_one⟩ hle_all)

/-- Whenever `r > 3 / 1000`, `Dynamics.smallDiamPartitionEntropy ⇑tinyBitShift tinyBitMeasure r`
vanishes because `{Set.univ}` is a measurable finite partition of diameter `≤ 3 / 1000 < r`. -/
theorem smallDiamPartitionEntropy_tinyBitShift_eq_zero {r : ℝ} (hr : 3 / 1000 < r) :
    Dynamics.smallDiamPartitionEntropy ⇑tinyBitShift tinyBitMeasure r = 0 := by
  classical
  have htop_meas : ∀ C ∈ (⊤ : Finpartition (Set.univ : Set TinyBitShiftSpace)).parts,
      MeasurableSet C := fun C hC ↦ by
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hC)]; exact MeasurableSet.univ
  have htop_diam : ∀ C ∈ (⊤ : Finpartition (Set.univ : Set TinyBitShiftSpace)).parts,
      Metric.diam C < r := fun C hC ↦ by
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hC)]
    exact diam_tinyBit_univ_le.trans_lt hr
  have hle1 := Dynamics.smallDiamPartitionEntropy_le_of_finpartition ⇑tinyBitShift tinyBitMeasure
    htop_meas htop_diam
  have hdpe0 : dynamicalPartitionEntropy ⇑tinyBitShift tinyBitMeasure
      (⊤ : Finpartition (Set.univ : Set TinyBitShiftSpace)) ≤ 0 :=
    (ergodic_tinyBitShift.toMeasurePreserving.dynamicalPartitionEntropy_le_partitionEntropy
      htop_meas).trans_eq partitionEntropy_top
  exact nonpos_iff_eq_zero.mp (hle1.trans_eq (ENNReal.ofReal_eq_zero.mpr hdpe0))

/-- For every radius `r ∈ (3 / 1000, 1]`, the critical Bowen Carathéodory parameter
`bowenPotCrit ⇑tinyBitShift Set.univ r tinyBitIndicator` equals `0`. -/
theorem bowenPotCrit_tinyBitShift_univ_eq_zero {r : ℝ} (hr0 : 3 / 1000 < r) (hr1 : r ≤ 1) :
    bowenPotCrit ⇑tinyBitShift Set.univ r tinyBitIndicator = 0 := by
  have hr_pos : 0 < r := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr_pos).mpr hr1)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    obtain ⟨s, hs0, hsy⟩ := EReal.exists_between_coe_real hy
    have hs_pos : 0 < s := EReal.coe_pos.mp hs0
    have hm0 : bowenPotMeasure ⇑tinyBitShift Set.univ r s tinyBitIndicator = 0 := by
      rw [bowenPotMeasure_def]
      refine nonpos_iff_eq_zero.mp (iSup_le fun N ↦ ?_)
      have hle_m : ∀ m : ℕ,
          bowenPotPremeasure ⇑tinyBitShift Set.univ (N + 1) r s tinyBitIndicator ≤
            ENNReal.ofReal (Real.exp (-s * ((m + (N + 1) : ℕ) : ℝ))) := fun m ↦ by
        let p₀ : TinyBitShiftSpace × ℕ := (tinyBitZero, m + (N + 1))
        have hcov : (Set.univ : Set TinyBitShiftSpace) ⊆
            ⋃ p ∈ ({p₀} : Set (TinyBitShiftSpace × ℕ)),
              Dynamics.bowenBall ⇑tinyBitShift p.2 p.1 r := by
          intro x _
          simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, p₀,
            bowenBall_tinyBit_eq_univ _ _ _ hr0, Set.mem_univ]
        refine (bowenPotPremeasure_le_tsum (Set.countable_singleton p₀)
          (fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; dsimp [p₀]; omega) hcov).trans ?_
        rw [tsum_fintype, Fintype.sum_unique, potWeight_def]
        simp [p₀]
      have hexp : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-s * (k : ℝ))))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos) tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal (Real.exp (-s * ((m + (N + 1) : ℕ) : ℝ)))) atTop (𝓝 0) :=
        hexp.comp (tendsto_add_atTop_nat (N + 1))
      exact ge_of_tendsto hlim (Eventually.of_forall hle_m)
    rw [bowenPotCrit_def]
    exact (sInf_le (s := {(t : EReal) | (t : ℝ)
      (_ : bowenPotMeasure ⇑tinyBitShift Set.univ r t tinyBitIndicator = 0)})
      ⟨s, hm0, rfl⟩).trans hsy.le
  · refine le_bowenPotCrit_of_ne_zero ?_
    have hpre_ge : (1 : ℝ≥0∞) ≤
        bowenPotPremeasure ⇑tinyBitShift Set.univ (0 + 1) r 0 tinyBitIndicator := by
      rw [bowenPotPremeasure_def]
      refine le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
      obtain ⟨p₀, hp₀, _⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ tinyBitZero))
      have hbirk_nn : 0 ≤ birkhoffSum ⇑tinyBitShift tinyBitIndicator p₀.2 p₀.1 :=
        Finset.sum_nonneg fun k _ ↦ tinyBitIndicator_nonneg _
      have hw_ge : (1 : ℝ≥0∞) ≤ potWeight ⇑tinyBitShift r 0 tinyBitIndicator p₀.1 p₀.2 := by
        rw [potWeight_def, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (by simpa using Real.one_le_exp (mul_nonneg hbirk_nn hlog_nn))
      exact hw_ge.trans
        (le_tsum (fun p : I ↦ potWeight ⇑tinyBitShift r 0 tinyBitIndicator p.1.1 p.1.2) ⟨p₀, hp₀⟩)
    rw [bowenPotMeasure_def]
    have hmeas_ge : (1 : ℝ≥0∞) ≤
        ⨆ N : ℕ, bowenPotPremeasure ⇑tinyBitShift Set.univ (N + 1) r 0 tinyBitIndicator :=
      hpre_ge.trans (le_iSup
        (fun N ↦ bowenPotPremeasure ⇑tinyBitShift Set.univ (N + 1) r 0 tinyBitIndicator) 0)
    exact (zero_lt_one.trans_le hmeas_ge).ne'

/-! ## Section 4: Standing-Assumption Counterexample Theorems -/

/-- **Standing-assumption counterexample for non-constant nonnegative potential spanning sums**:
on `TinyBitShiftSpace` at scale `ε = 1 / 80` (`0 < ε < 1`, `4 * ε = 1 / 20 < 1`):
- `tinyBitShift` is a continuous bijection satisfying `Dynamics.HasSpecification` and ergodicity
  with respect to `tinyBitMeasure`;
- `tinyBitIndicator` is continuous and nonnegative with `potentialOsc tinyBitIndicator ε = 1`;
- for every `δ ∈ (0, 1)`, both `katokLowerScaleEntropy` and `katokUpperScaleEntropy` at
  `(ε, ENNReal.ofReal δ)` vanish, and both `katokScaledSpanSum` and `katokPotentialSpanSum` at
  `(n, δ / 2, ε)` equal `1` for every `n : ℕ` (so `liminf` and `limsup` of normalized logarithms
  equal `0`);
- yet `0 + Real.log (1 / (4 * ε)) * ∫ x, tinyBitIndicator x ∂tinyBitMeasure` is strictly positive,
  demonstrating the necessity of subtracting `potentialOsc ψ ε * Real.log (1 / ε)`. -/
theorem counterexample_potential_span_nonconstant_nonneg :
    let ε : ℝ := 1 / 80
    (Continuous ⇑tinyBitShift ∧
      Function.Bijective ⇑tinyBitShift ∧
      Dynamics.HasSpecification ⇑tinyBitShift ∧
      Ergodic ⇑tinyBitShift tinyBitMeasure) ∧
    (Continuous tinyBitIndicator ∧
      (∀ x, 0 ≤ tinyBitIndicator x) ∧
      potentialOsc tinyBitIndicator ε = 1) ∧
    0 < ε ∧ 4 * ε < 1 ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      MeasureTheory.katokLowerScaleEntropy tinyBitMeasure ⇑tinyBitShift ε
          (ENNReal.ofReal δ) = 0 ∧
      MeasureTheory.katokUpperScaleEntropy tinyBitMeasure ⇑tinyBitShift ε
          (ENNReal.ofReal δ) = 0 ∧
      (∀ n : ℕ,
        katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε = 1 ∧
        katokPotentialSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε = 1) ∧
      liminf (fun n : ℕ ↦
          (katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε).log /
            (n : EReal)) atTop = 0 ∧
      limsup (fun n : ℕ ↦
          (katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε).log /
            (n : EReal)) atTop = 0) ∧
    0 < (0 : ℝ) + Real.log (1 / (4 * ε)) * ∫ x, tinyBitIndicator x ∂tinyBitMeasure := by
  intro ε
  refine ⟨⟨tinyBitShift.continuous, tinyBitShift.bijective, hasSpecification_tinyBitShift,
      ergodic_tinyBitShift⟩,
    ⟨continuous_tinyBitIndicator, tinyBitIndicator_nonneg,
      potentialOsc_tinyBitIndicator (by dsimp [ε]; norm_num)⟩,
    by dsimp [ε]; norm_num, by dsimp [ε]; norm_num, ?_, ?_⟩
  · intro δ hδ
    have h0 := katokScaleEntropy_tinyBit_eq_zero (r := ε) (by dsimp [ε]; norm_num)
      (ENNReal.ofReal_pos.mpr hδ.1)
    have hspan : ∀ n : ℕ,
        katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε = 1 ∧
        katokPotentialSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε = 1 :=
      fun n ↦
        ⟨katokScaledSpanSum_tinyBitIndicator_eq_one (by dsimp [ε]; norm_num)
          (by dsimp [ε]; norm_num) n (by linarith [hδ.1]) (by linarith [hδ.2]),
         katokPotentialSpanSum_tinyBitIndicator_eq_one (by dsimp [ε]; norm_num)
          (by dsimp [ε]; norm_num) n (by linarith [hδ.1]) (by linarith [hδ.2])⟩
    have hseq0 : (fun n : ℕ ↦
        (katokScaledSpanSum tinyBitMeasure ⇑tinyBitShift tinyBitIndicator n (δ / 2) ε).log /
          (n : EReal)) = fun _ ↦ (0 : EReal) := by
      funext n; rw [(hspan n).1, ENNReal.log_one, EReal.zero_div]
    refine ⟨h0.1, h0.2, hspan, ?_, ?_⟩
    · rw [hseq0, liminf_const]
    · rw [hseq0, limsup_const]
  · rw [integral_tinyBitIndicator]
    have hlog20 : 0 < Real.log (1 / (4 * ε)) := Real.log_pos (by dsimp [ε]; norm_num)
    linarith

/-- **Standing-assumption counterexample for unscaled potential oscillation in Riesz-product
Bowen-ball and critical threshold bounds**:
on `TinyBitShiftSpace` with `φ = 0`, `α = 0`, `ψ = tinyBitIndicator`, `ε₀ = 1 / 160`
(`1 < Real.log (1 / (5 * ε₀))`), `μ = ⟨tinyBitMeasure, inferInstance⟩ ∈ invMeasureLevelSet`,
`γ = 1 / 100 ∈ (0, 1)`, and `q = tinyBitZero ∈ birkhoffLevelSet ⇑tinyBitShift φ α`:
- `C := smallDiamPartitionEntropy(5 * ε₀) + log(1 / (5 * ε₀)) * ∫ ψ dμ = (5 / 2) * log 2`,
  `potentialOsc ψ ε₀ = 1`, and `0 < C - 6 * γ - potentialOsc ψ ε₀`;
- for **every** sequence of probability measures `μs : ℕ → ProbabilityMeasure TinyBitShiftSpace`
  and **every** `n ≥ 1`, `bowenBall ⇑tinyBitShift n q (ε₀ / 2)` meets `birkhoffLevelSet` yet
  `exp(-n * (C - 6 * γ - potentialOsc ψ ε₀) + S_n ψ(q) * log(1 / (5 * ε₀))) < 1 =
  limsup_k μs_k(B_n(q, ε₀ / 2))`;
- `bowenPotCrit ⇑tinyBitShift (birkhoffLevelSet ⇑tinyBitShift φ α) (ε₀ / 2) ψ = 0`, so
  `bowenPotCrit + 6 * γ + potentialOsc ψ ε₀ < C`. -/
theorem counterexample_riesz_ball_omitted_log_oscillation :
    let φ : TinyBitShiftSpace → ℝ := fun _ ↦ 0
    let α : ℝ := 0
    let ψ : TinyBitShiftSpace → ℝ := tinyBitIndicator
    let ε₀ : ℝ := 1 / 160
    let μ : ProbabilityMeasure TinyBitShiftSpace := ⟨tinyBitMeasure, inferInstance⟩
    let γ : ℝ := 1 / 100
    let q : TinyBitShiftSpace := tinyBitZero
    let C : ℝ :=
      (Dynamics.smallDiamPartitionEntropy ⇑tinyBitShift (μ : Measure TinyBitShiftSpace)
          (5 * ε₀)).toReal +
        Real.log (1 / (5 * ε₀)) * ∫ x, ψ x ∂(μ : Measure TinyBitShiftSpace)
    Continuous ⇑tinyBitShift ∧
      Dynamics.HasSpecification ⇑tinyBitShift ∧
      Continuous φ ∧
      Continuous ψ ∧
      (∀ x, 0 ≤ ψ x) ∧
      0 < ε₀ ∧
      1 < Real.log (1 / (5 * ε₀)) ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      μ ∈ invMeasureLevelSet ⇑tinyBitShift φ α ∧
      q ∈ birkhoffLevelSet ⇑tinyBitShift φ α ∧
      C = (5 / 2) * Real.log 2 ∧
      potentialOsc ψ ε₀ = 1 ∧
      0 < C - 6 * γ - potentialOsc ψ ε₀ ∧
      (∀ (μs : ℕ → ProbabilityMeasure TinyBitShiftSpace) (n : ℕ), 1 ≤ n →
        (Dynamics.bowenBall ⇑tinyBitShift n q (ε₀ / 2) ∩
            birkhoffLevelSet ⇑tinyBitShift φ α).Nonempty ∧
          ENNReal.ofReal
              (Real.exp (-(n : ℝ) * (C - 6 * γ - potentialOsc ψ ε₀) +
                birkhoffSum ⇑tinyBitShift ψ n q * Real.log (1 / (5 * ε₀)))) <
            limsup (fun k ↦
              (μs k : Measure TinyBitShiftSpace)
                (Dynamics.bowenBall ⇑tinyBitShift n q (ε₀ / 2))) atTop) ∧
      bowenPotCrit ⇑tinyBitShift (birkhoffLevelSet ⇑tinyBitShift φ α) (ε₀ / 2) ψ = 0 ∧
      bowenPotCrit ⇑tinyBitShift (birkhoffLevelSet ⇑tinyBitShift φ α) (ε₀ / 2) ψ +
          ((6 * γ + potentialOsc ψ ε₀ : ℝ) : EReal) <
        (C : EReal) := by
  intro φ α ψ ε₀ μ γ q C
  have hlevel : birkhoffLevelSet ⇑tinyBitShift φ α = Set.univ :=
    birkhoffLevelSet_const_eq_univ ⇑tinyBitShift (0 : ℝ)
  have hexp_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp_lt4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog32_gt : 1 < Real.log (1 / (5 * ε₀)) := by
    have h32 : 1 / (5 * ε₀) = (32 : ℝ) := by dsimp [ε₀]; norm_num
    rw [h32, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hC_eq : C = (5 / 2) * Real.log 2 := by
    dsimp only [C, μ, ψ]
    have hent0 : Dynamics.smallDiamPartitionEntropy ⇑tinyBitShift tinyBitMeasure (5 * ε₀) = 0 :=
      smallDiamPartitionEntropy_tinyBitShift_eq_zero (by dsimp [ε₀]; norm_num)
    have hlog32 : Real.log (1 / (5 * ε₀)) = 5 * Real.log 2 := by
      rw [show 1 / (5 * ε₀) = (2 : ℝ) ^ (5 : ℕ) by dsimp [ε₀]; norm_num, Real.log_pow]; norm_num
    change (Dynamics.smallDiamPartitionEntropy ⇑tinyBitShift tinyBitMeasure (5 * ε₀)).toReal +
        Real.log (1 / (5 * ε₀)) * ∫ x, tinyBitIndicator x ∂tinyBitMeasure = _
    rw [hent0, ENNReal.toReal_zero, zero_add, hlog32, integral_tinyBitIndicator]; ring
  have hosc_eq : potentialOsc ψ ε₀ = 1 :=
    potentialOsc_tinyBitIndicator (by dsimp [ε₀]; norm_num)
  have hgap_pos : 0 < C - 6 * γ - potentialOsc ψ ε₀ := by
    rw [hC_eq, hosc_eq]; dsimp [γ]; linarith
  have hcrit0 : bowenPotCrit ⇑tinyBitShift (birkhoffLevelSet ⇑tinyBitShift φ α) (ε₀ / 2) ψ = 0 := by
    rw [hlevel]
    exact bowenPotCrit_tinyBitShift_univ_eq_zero (by dsimp [ε₀]; norm_num) (by dsimp [ε₀]; norm_num)
  refine ⟨tinyBitShift.continuous, hasSpecification_tinyBitShift, continuous_const,
    continuous_tinyBitIndicator, tinyBitIndicator_nonneg, by dsimp [ε₀]; norm_num,
    hlog32_gt, ⟨by dsimp [γ]; norm_num, by dsimp [γ]; norm_num⟩,
    mem_invMeasureLevelSet.mpr ⟨ergodic_tinyBitShift.toMeasurePreserving, by simp [φ, α]⟩,
    by rw [hlevel]; trivial, hC_eq, hosc_eq, hgap_pos, ?_, hcrit0, ?_⟩
  · intro μs n hn
    have hball_univ : Dynamics.bowenBall ⇑tinyBitShift n q (ε₀ / 2) = Set.univ :=
      bowenBall_tinyBit_eq_univ _ _ _ (by dsimp [ε₀]; norm_num)
    refine ⟨⟨q, by rw [hball_univ, hlevel]; exact ⟨trivial, trivial⟩⟩, ?_⟩
    have hmeas1 : (fun k : ℕ ↦
        (μs k : Measure TinyBitShiftSpace) (Dynamics.bowenBall ⇑tinyBitShift n q (ε₀ / 2))) =
        fun _ ↦ (1 : ℝ≥0∞) := by
      funext k; rw [hball_univ, measure_univ]
    rw [hmeas1, limsup_const]
    have hbirk0 : birkhoffSum ⇑tinyBitShift ψ n q = 0 :=
      birkhoffSum_tinyBitIndicator_tinyBitZero n
    rw [hbirk0, zero_mul, add_zero, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hneg : -(n : ℝ) * (C - 6 * γ - potentialOsc ψ ε₀) < 0 := by nlinarith
    exact Real.exp_lt_one_iff.mpr hneg
  · rw [hcrit0, zero_add, EReal.coe_lt_coe_iff]
    linarith

end Papers.arxiv_2407_15027
