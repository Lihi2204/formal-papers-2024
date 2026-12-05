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

public import Papers.arxiv_2407_15027.MisiurewiczLevelSet
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Explicit Multifractal Metric Mean Dimension Evaluation on the Hilbert-Cube Shift

This module constructs under standard Lean axioms the concrete infinite-entropy intended-domain
dynamical system on the two-sided Hilbert cube `[0, 1]^ℤ` (`UnitCubeShiftSpace`) equipped with the
dyadically weighted shift metric and left shift homeomorphism `unitCubeShift`, verifies all
standing hypotheses (`CompactSpace`, `BorelSpace`, `Nontrivial`, `Continuous`, `Bijective`,
`Dynamics.HasSpecification`, proper nonempty Birkhoff level set `K_{1/2}`), and evaluates the
variational multifractal metric mean dimensions with potential explicitly for all affine
potentials `ψ(x) = a * x_0 + c` (`a, c ∈ ℝ`) at `φ(x) = x_0` and `α = 1 / 2`:
$$\mathrm{H}_\varphi \underline{\mathrm{mdim}}_M = \mathrm{H}_\varphi \overline{\mathrm{mdim}}_M
  = 1 + \frac{a}{2} + c.$$

## Main declarations

- `Papers.arxiv_2407_15027.UnitCubeShiftSpace`, `Papers.arxiv_2407_15027.unitCubeHomeomorph`,
  `Papers.arxiv_2407_15027.unitCubeShift`: the Hilbert-cube shift space `[0, 1]^ℤ` with the
  dyadically weighted product metric and two-sided shift homeomorphism.
- `Papers.arxiv_2407_15027.hasSpecification_unitCubeShift`,
  `Papers.arxiv_2407_15027.upperMetricMeanDim_unitCubeShift`,
  `Papers.arxiv_2407_15027.lowerMetricMeanDim_unitCubeShift`: specification property and full
  metric mean dimension `= 1`.
- `Papers.arxiv_2407_15027.unitCubeCoord0`, `Papers.arxiv_2407_15027.unitCubeLinearPot`,
  `Papers.arxiv_2407_15027.nonempty_birkhoffLevelSet_unitCubeCoord0_half`,
  `Papers.arxiv_2407_15027.birkhoffLevelSet_unitCubeCoord0_half_ne_univ`: zero-coordinate
  observable, affine potential family, and proper nonemptiness of `K_{1/2}`.
- `Papers.arxiv_2407_15027.unitIntervalMeasure`,
  `Papers.arxiv_2407_15027.unitCubeLebesgueMeasure`,
  `Papers.arxiv_2407_15027.unitCubeLebesgueMeasure_mem_invMeasureLevelSet`,
  `Papers.arxiv_2407_15027.le_smallDiamPartitionEntropy_unitCubeLebesgueMeasure`: i.i.d.
  Lebesgue probability measure in `invMeasureLevelSet` and its small-diameter entropy lower bound.
- `Papers.arxiv_2407_15027.hLowerMetricMeanDimPot_unitCubeLinearPot_eq`,
  `Papers.arxiv_2407_15027.hUpperMetricMeanDimPot_unitCubeLinearPot_eq`,
  `Papers.arxiv_2407_15027.hRomagnoliLowerMetricMeanDimPot_unitCubeLinearPot_eq`,
  `Papers.arxiv_2407_15027.hRomagnoliUpperMetricMeanDimPot_unitCubeLinearPot_eq`: exact
  evaluation `= ((1 + a / 2 + c : ℝ) : EReal)` for all `a, c : ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §1, Theorem 1.1 / `\label{thm 2.3}` (`main.tex` lines 139–149) and §2.5 (`main.tex`
  lines 366–382): concrete intended-domain instantiation and exact evaluation of the multifractal
  variational metric mean dimensions with potential on `[0, 1]^ℤ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15027

open Bornology Dynamics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Section 1: Hilbert-Cube Shift Carrier `UnitCubeShiftSpace` -/

section Carrier

/-- Dedicated structure wrapping bi-infinite `[0, 1]`-valued sequences `ℤ → Set.Icc (0 : ℝ) 1`
equipped with the dyadically weighted shift metric `Dynamics.shiftWeightedDist`. -/
@[ext]
structure UnitCubeShiftSpace where
  /-- Underlying bi-infinite `Set.Icc (0 : ℝ) 1`-valued sequence. -/
  seq : ℤ → Set.Icc (0 : ℝ) 1

noncomputable instance instMetricSpaceUnitCubeShiftSpace : MetricSpace UnitCubeShiftSpace :=
  @MetricSpace.induced UnitCubeShiftSpace (ℤ → Set.Icc (0 : ℝ) 1) UnitCubeShiftSpace.seq
    (fun _ _ h ↦ UnitCubeShiftSpace.ext h)
    (Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1))

/-- Distance on `UnitCubeShiftSpace` is `Dynamics.shiftWeightedDist` on the underlying sequences. -/
@[simp, grind =]
theorem unitCubeShiftSpace_dist_eq (x y : UnitCubeShiftSpace) :
    dist x y = Dynamics.shiftWeightedDist x.seq y.seq := by rfl

private lemma isInducing_unitCube_seq : Topology.IsInducing UnitCubeShiftSpace.seq := by
  refine ⟨?_⟩
  rw [← Dynamics.shiftWeightedPseudoMetricSpace_toTopologicalSpace (Set.Icc (0 : ℝ) 1)]
  rfl

/-- Homeomorphism identifying `UnitCubeShiftSpace` with `ℤ → Set.Icc (0 : ℝ) 1` in the product
topology. -/
def unitCubeHomeomorph : UnitCubeShiftSpace ≃ₜ (ℤ → Set.Icc (0 : ℝ) 1) where
  toFun := UnitCubeShiftSpace.seq
  invFun := UnitCubeShiftSpace.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_unitCube_seq.continuous
  continuous_invFun := isInducing_unitCube_seq.continuous_iff.mpr continuous_id

/-- Definitional unfolding of `unitCubeHomeomorph` on points. -/
lemma unitCubeHomeomorph_def (x : UnitCubeShiftSpace) : unitCubeHomeomorph x = x.seq := by rfl

/-- Forward application of `unitCubeHomeomorph`. -/
@[simp, grind =]
theorem unitCubeHomeomorph_apply (x : UnitCubeShiftSpace) : unitCubeHomeomorph x = x.seq := by rfl

/-- Inverse application of `unitCubeHomeomorph`. -/
@[simp, grind =]
theorem unitCubeHomeomorph_symm_apply (ω : ℤ → Set.Icc (0 : ℝ) 1) :
    unitCubeHomeomorph.symm ω = ⟨ω⟩ := by rfl

instance instCompactSpaceUnitCubeShiftSpace : CompactSpace UnitCubeShiftSpace :=
  unitCubeHomeomorph.symm.compactSpace

instance instNontrivialUnitCubeShiftSpace : Nontrivial UnitCubeShiftSpace :=
  ⟨⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩, ⟨fun _ ↦ ⟨1, zero_le_one, le_rfl⟩⟩, fun h ↦ by
    have h0 := congrArg Subtype.val (congrFun (congrArg UnitCubeShiftSpace.seq h) 0)
    norm_num at h0⟩

noncomputable instance instMeasurableSpaceUnitCubeShiftSpace :
    MeasurableSpace UnitCubeShiftSpace :=
  borel UnitCubeShiftSpace

instance instBorelSpaceUnitCubeShiftSpace : BorelSpace UnitCubeShiftSpace := ⟨rfl⟩

/-- Two-sided left shift homeomorphism `x ↦ ⟨fun k ↦ x.seq (k + 1)⟩` on `UnitCubeShiftSpace`. -/
def unitCubeShift : UnitCubeShiftSpace ≃ₜ UnitCubeShiftSpace where
  toFun x := ⟨fun k ↦ x.seq (k + 1)⟩
  invFun x := ⟨fun k ↦ x.seq (k - 1)⟩
  left_inv x := UnitCubeShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.sub_add_cancel k 1))
  right_inv x := UnitCubeShiftSpace.ext (funext fun k ↦ congrArg x.seq (Int.add_sub_cancel k 1))
  continuous_toFun := isInducing_unitCube_seq.continuous_iff.mpr <|
    continuous_pi fun k ↦ (continuous_apply (k + 1)).comp isInducing_unitCube_seq.continuous
  continuous_invFun := isInducing_unitCube_seq.continuous_iff.mpr <|
    continuous_pi fun k ↦ (continuous_apply (k - 1)).comp isInducing_unitCube_seq.continuous

/-- Definitional action of `unitCubeShift` on points. -/
lemma unitCubeShift_def (x : UnitCubeShiftSpace) :
    unitCubeShift x = ⟨fun k ↦ x.seq (k + 1)⟩ := by rfl

/-- Coordinatewise evaluation of `unitCubeShift`. -/
@[simp, grind =]
theorem unitCubeShift_seq (x : UnitCubeShiftSpace) (k : ℤ) :
    (unitCubeShift x).seq k = x.seq (k + 1) := by rfl

/-- Coordinatewise evaluation of `unitCubeShift.symm`. -/
@[simp, grind =]
theorem unitCubeShift_symm_seq (x : UnitCubeShiftSpace) (k : ℤ) :
    (unitCubeShift.symm x).seq k = x.seq (k - 1) := by rfl

/-- Coordinatewise evaluation of iterates `(⇑unitCubeShift)^[n]`. -/
@[simp]
theorem unitCubeShift_iterate_seq (n : ℕ) (x : UnitCubeShiftSpace) (k : ℤ) :
    ((⇑unitCubeShift)^[n] x).seq k = x.seq (k + (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, unitCubeShift_seq]
    exact congrArg x.seq (by omega)

/-- Continuity of `unitCubeShift` as a self-map of `UnitCubeShiftSpace`. -/
theorem continuous_unitCubeShift : Continuous ⇑unitCubeShift :=
  unitCubeShift.continuous

/-- Bijectivity of `unitCubeShift` as a self-map of `UnitCubeShiftSpace`. -/
theorem bijective_unitCubeShift : Function.Bijective ⇑unitCubeShift :=
  unitCubeShift.bijective

/-- `unitCubeShift` satisfies Bowen's specification property (`Dynamics.HasSpecification`). -/
theorem hasSpecification_unitCubeShift : Dynamics.HasSpecification ⇑unitCubeShift := by
  let mZ : MetricSpace (ℤ → Set.Icc (0 : ℝ) 1) :=
    Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)
  exact (@Dynamics.hasSpecification_iff_of_homeomorph_compactSpace (ℤ → Set.Icc (0 : ℝ) 1)
    UnitCubeShiftSpace mZ.toPseudoMetricSpace inferInstance inferInstance inferInstance
    unitCubeHomeomorph.symm ⇑(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) ⇑unitCubeShift
    (fun _ ↦ rfl)).mp (Dynamics.hasSpecification_twoSidedShift_weighted (Set.Icc (0 : ℝ) 1))

/-- Full-space upper metric mean dimension of `unitCubeShift` equals `1`. -/
theorem upperMetricMeanDim_unitCubeShift :
    Dynamics.upperMetricMeanDim ⇑unitCubeShift Set.univ = 1 := by
  let mZ : MetricSpace (ℤ → Set.Icc (0 : ℝ) 1) :=
    Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)
  let e : UnitCubeShiftSpace ≃ (ℤ → Set.Icc (0 : ℝ) 1) := unitCubeHomeomorph.toEquiv
  have hiso : @Isometry UnitCubeShiftSpace (ℤ → Set.Icc (0 : ℝ) 1)
      instMetricSpaceUnitCubeShiftSpace.toPseudoEMetricSpace
      mZ.toPseudoEMetricSpace e := fun _ _ ↦ rfl
  have hbi := @Dynamics.upperMetricMeanDim_biLipschitz_eq UnitCubeShiftSpace
    (ℤ → Set.Icc (0 : ℝ) 1) instMetricSpaceUnitCubeShiftSpace.toPseudoMetricSpace
    mZ.toPseudoMetricSpace ⇑unitCubeShift ⇑(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) e 1 1
    hiso.biLipschitzWith (fun _ ↦ rfl) Set.univ
  rw [Set.image_univ, e.range_eq_univ] at hbi
  exact hbi.symm.trans Dynamics.upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one

/-- Full-space lower metric mean dimension of `unitCubeShift` equals `1`. -/
theorem lowerMetricMeanDim_unitCubeShift :
    Dynamics.lowerMetricMeanDim ⇑unitCubeShift Set.univ = 1 := by
  let mZ : MetricSpace (ℤ → Set.Icc (0 : ℝ) 1) :=
    Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)
  let e : UnitCubeShiftSpace ≃ (ℤ → Set.Icc (0 : ℝ) 1) := unitCubeHomeomorph.toEquiv
  have hiso : @Isometry UnitCubeShiftSpace (ℤ → Set.Icc (0 : ℝ) 1)
      instMetricSpaceUnitCubeShiftSpace.toPseudoEMetricSpace
      mZ.toPseudoEMetricSpace e := fun _ _ ↦ rfl
  have hbi := @Dynamics.lowerMetricMeanDim_biLipschitz_eq UnitCubeShiftSpace
    (ℤ → Set.Icc (0 : ℝ) 1) instMetricSpaceUnitCubeShiftSpace.toPseudoMetricSpace
    mZ.toPseudoMetricSpace ⇑unitCubeShift ⇑(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) e 1 1
    hiso.biLipschitzWith (fun _ ↦ rfl) Set.univ
  rw [Set.image_univ, e.range_eq_univ] at hbi
  exact hbi.symm.trans Dynamics.lowerMetricMeanDim_twoSidedShift_icc_weighted_eq_one

end Carrier

/-! ## Section 2: Observables and Proper Nonempty Multifractal Level Set `K_{1/2}` -/

section Observables

/-- Zero-coordinate observable `φ(x) = x_0 ∈ [0, 1] ⊆ ℝ` on `UnitCubeShiftSpace`. -/
def unitCubeCoord0 (x : UnitCubeShiftSpace) : ℝ := (x.seq 0 : ℝ)

/-- Definitional unfolding of `unitCubeCoord0`. -/
lemma unitCubeCoord0_def : unitCubeCoord0 = fun x : UnitCubeShiftSpace ↦ (x.seq 0 : ℝ) := by rfl

/-- Pointwise evaluation of `unitCubeCoord0`. -/
@[simp, grind =]
theorem unitCubeCoord0_apply (x : UnitCubeShiftSpace) : unitCubeCoord0 x = (x.seq 0 : ℝ) := by rfl

/-- Continuity of `unitCubeCoord0`. -/
theorem continuous_unitCubeCoord0 : Continuous unitCubeCoord0 :=
  continuous_subtype_val.comp ((continuous_apply (0 : ℤ)).comp isInducing_unitCube_seq.continuous)

/-- Two-parameter affine potential family `ψ_{a, c}(x) = a * x_0 + c` on `UnitCubeShiftSpace`. -/
def unitCubeLinearPot (a c : ℝ) (x : UnitCubeShiftSpace) : ℝ :=
  a * unitCubeCoord0 x + c

/-- Definitional unfolding of `unitCubeLinearPot`. -/
lemma unitCubeLinearPot_def (a c : ℝ) :
    unitCubeLinearPot a c = fun x : UnitCubeShiftSpace ↦ a * unitCubeCoord0 x + c := by rfl

/-- Pointwise evaluation of `unitCubeLinearPot`. -/
@[simp, grind =]
theorem unitCubeLinearPot_apply (a c : ℝ) (x : UnitCubeShiftSpace) :
    unitCubeLinearPot a c x = a * unitCubeCoord0 x + c := by rfl

/-- Continuity of `unitCubeLinearPot a c` for all `a, c : ℝ`. -/
theorem continuous_unitCubeLinearPot (a c : ℝ) : Continuous (unitCubeLinearPot a c) :=
  (continuous_const.mul continuous_unitCubeCoord0).add continuous_const

/-- The multifractal Birkhoff level set `K_{1/2}` of `unitCubeCoord0` under `unitCubeShift` is
nonempty (witnessed by the constant `1 / 2` sequence). -/
theorem nonempty_birkhoffLevelSet_unitCubeCoord0_half :
    (birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2)).Nonempty := by
  let xHalf : UnitCubeShiftSpace := ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hfix : Function.IsFixedPt ⇑unitCubeShift xHalf := by
    ext k; simp [xHalf]
  exact ⟨xHalf, by simpa [xHalf] using hfix.mem_birkhoffLevelSet unitCubeCoord0⟩

/-- The multifractal Birkhoff level set `K_{1/2}` of `unitCubeCoord0` under `unitCubeShift` is a
proper subset of `UnitCubeShiftSpace` (witnessed by the constant `0` sequence). -/
theorem birkhoffLevelSet_unitCubeCoord0_half_ne_univ :
    birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2) ≠ Set.univ := by
  let xZero : UnitCubeShiftSpace := ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩
  have hfix : Function.IsFixedPt ⇑unitCubeShift xZero := by
    ext k; simp [xZero]
  have hmem0 : xZero ∈ birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 0 := by
    simpa [xZero] using hfix.mem_birkhoffLevelSet unitCubeCoord0
  have hdisj := disjoint_birkhoffLevelSet (T := ⇑unitCubeShift) (φ := unitCubeCoord0)
    (show (0 : ℝ) ≠ 1 / 2 by norm_num)
  have hnot : xZero ∉ birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2) :=
    Set.disjoint_left.mp hdisj hmem0
  intro heq
  exact hnot (heq ▸ Set.mem_univ xZero)

end Observables

/-! ## Section 3: Affine Potential Reduction on Invariant Measure Level Sets -/

section AffineReduction

private noncomputable def addRealIsoShiftEval (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private lemma log_one_div_pos_shiftEval {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma ereal_add_div_pos_shiftEval (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (a + ((c * d : ℝ) : EReal)) / (d : EReal) = a / (d : EReal) + (c : EReal) := by
  have hd_er : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases a with
  | bot => rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top hd_er hd_top, EReal.bot_add]
  | top => rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hd_er hd_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
    congr 1; rw [add_div, mul_div_cancel_right₀ c hd.ne']

private lemma limsup_div_log_add_const_shiftEval (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_shiftEval (M ε) c (log_one_div_pos_shiftEval hε.1 hε.2)]
  rw [limsup_congr hev]
  exact ((addRealIsoShiftEval c).limsup_apply).symm

private lemma liminf_div_log_add_const_shiftEval (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_shiftEval (M ε) c (log_one_div_pos_shiftEval hε.1 hε.2)]
  rw [liminf_congr hev]
  exact ((addRealIsoShiftEval c).liminf_apply).symm

/-- Every `μ ∈ invMeasureLevelSet ⇑unitCubeShift unitCubeCoord0 α` integrates
`unitCubeLinearPot a c` to `a * α + c`. -/
theorem integral_unitCubeLinearPot_of_mem_invMeasureLevelSet {α : ℝ}
    {μ : ProbabilityMeasure UnitCubeShiftSpace}
    (hμ : μ ∈ invMeasureLevelSet ⇑unitCubeShift unitCubeCoord0 α) (a c : ℝ) :
    ∫ x, unitCubeLinearPot a c x ∂(μ : Measure UnitCubeShiftSpace) = a * α + c := by
  have hint : Integrable unitCubeCoord0 (μ : Measure UnitCubeShiftSpace) :=
    continuous_unitCubeCoord0.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace unitCubeCoord0)
  simp only [unitCubeLinearPot_apply]
  rw [integral_add (hint.const_mul a) (integrable_const c), integral_const_mul,
    (mem_invMeasureLevelSet.mp hμ).2, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact scale-pressure reduction from `unitCubeLinearPot a c` to the `0` potential for
`hScalePot`. -/
theorem hScalePot_unitCubeLinearPot (α ε a c : ℝ) :
    hScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c) =
      hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0 +
        (((a * α + c) * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := (a * α + c) * Real.log (1 / ε)
  let iso := addRealIsoShiftEval k
  change hScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c) =
    iso (hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
  rw [hScalePot_def, hScalePot_def, iso.map_iSup]
  congr 1 with μ
  rw [iso.map_iSup]
  congr 1 with hμ
  change (Dynamics.smallDiamPartitionEntropy ⇑unitCubeShift (μ : Measure _) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, unitCubeLinearPot a c x ∂(μ : Measure _) : ℝ) : EReal) =
    ((Dynamics.smallDiamPartitionEntropy ⇑unitCubeShift (μ : Measure _) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, (0 : UnitCubeShiftSpace → ℝ) x ∂(μ : Measure _) : ℝ) : EReal)) +
      (k : EReal)
  rw [integral_unitCubeLinearPot_of_mem_invMeasureLevelSet hμ a c]
  simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
  congr 1; dsimp only [k]; congr 1; ring

/-- Exact scale-pressure reduction from `unitCubeLinearPot a c` to the `0` potential for
`hRomagnoliScalePot`. -/
theorem hRomagnoliScalePot_unitCubeLinearPot (α ε a c : ℝ) :
    hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c) =
      hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0 +
        (((a * α + c) * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := (a * α + c) * Real.log (1 / ε)
  let iso := addRealIsoShiftEval k
  change hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c) =
    iso (hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
  rw [hRomagnoliScalePot_def, hRomagnoliScalePot_def, iso.map_iSup]
  congr 1 with μ
  rw [iso.map_iSup]
  congr 1 with hμ
  change (romagnoliSmallDiamEntropy ⇑unitCubeShift (μ : Measure _) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, unitCubeLinearPot a c x ∂(μ : Measure _) : ℝ) : EReal) =
    ((romagnoliSmallDiamEntropy ⇑unitCubeShift (μ : Measure _) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, (0 : UnitCubeShiftSpace → ℝ) x ∂(μ : Measure _) : ℝ) : EReal)) +
      (k : EReal)
  rw [integral_unitCubeLinearPot_of_mem_invMeasureLevelSet hμ a c]
  simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
  congr 1; dsimp only [k]; congr 1; ring

/-- Reduction of `hUpperMetricMeanDimPot` for `unitCubeLinearPot a c` to the `0` potential. -/
theorem hUpperMetricMeanDimPot_unitCubeLinearPot (α a c : ℝ) :
    hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α (unitCubeLinearPot a c) =
      hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 + ((a * α + c : ℝ) : EReal) := by
  rw [hUpperMetricMeanDimPot_def, hUpperMetricMeanDimPot_def]
  exact limsup_div_log_add_const_shiftEval
    (fun ε ↦ hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
    (fun ε ↦ hScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c))
    (a * α + c) (fun ε _ ↦ hScalePot_unitCubeLinearPot α ε a c)

/-- Reduction of `hLowerMetricMeanDimPot` for `unitCubeLinearPot a c` to the `0` potential. -/
theorem hLowerMetricMeanDimPot_unitCubeLinearPot (α a c : ℝ) :
    hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α (unitCubeLinearPot a c) =
      hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 + ((a * α + c : ℝ) : EReal) := by
  rw [hLowerMetricMeanDimPot_def, hLowerMetricMeanDimPot_def]
  exact liminf_div_log_add_const_shiftEval
    (fun ε ↦ hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
    (fun ε ↦ hScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c))
    (a * α + c) (fun ε _ ↦ hScalePot_unitCubeLinearPot α ε a c)

/-- Reduction of `hRomagnoliUpperMetricMeanDimPot` for `unitCubeLinearPot a c` to the `0`
potential. -/
theorem hRomagnoliUpperMetricMeanDimPot_unitCubeLinearPot (α a c : ℝ) :
    hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α (unitCubeLinearPot a c) =
      hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 +
        ((a * α + c : ℝ) : EReal) := by
  rw [hRomagnoliUpperMetricMeanDimPot_def, hRomagnoliUpperMetricMeanDimPot_def]
  exact limsup_div_log_add_const_shiftEval
    (fun ε ↦ hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
    (fun ε ↦ hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c))
    (a * α + c) (fun ε _ ↦ hRomagnoliScalePot_unitCubeLinearPot α ε a c)

/-- Reduction of `hRomagnoliLowerMetricMeanDimPot` for `unitCubeLinearPot a c` to the `0`
potential. -/
theorem hRomagnoliLowerMetricMeanDimPot_unitCubeLinearPot (α a c : ℝ) :
    hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α (unitCubeLinearPot a c) =
      hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 +
        ((a * α + c : ℝ) : EReal) := by
  rw [hRomagnoliLowerMetricMeanDimPot_def, hRomagnoliLowerMetricMeanDimPot_def]
  exact liminf_div_log_add_const_shiftEval
    (fun ε ↦ hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0)
    (fun ε ↦ hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 α ε (unitCubeLinearPot a c))
    (a * α + c) (fun ε _ ↦ hRomagnoliScalePot_unitCubeLinearPot α ε a c)

end AffineReduction

/-! ## Section 4: Zero-Potential Upper Bound via Full-Space Metric Mean Dimension -/

section UpperBound

private lemma limsup_coe_ennreal_shiftEval {α : Type*} {l : Filter α} [l.NeBot] (u : α → ℝ≥0∞) :
    limsup (fun x ↦ (u x : EReal)) l = ((limsup u l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    have hy_eq : (y.toENNReal : EReal) = y :=
      EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg _).trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_lt_coe_ennreal_iff] at hy
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      hy_eq ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx.le)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    have h0_le : (0 : EReal) ≤ limsup (fun x ↦ (u x : EReal)) l := by
      rw [← limsup_const (f := l) (0 : EReal)]
      exact limsup_le_limsup (Eventually.of_forall fun x ↦ EReal.coe_ennreal_nonneg (u x))
    have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal (h0_le.trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      EReal.coe_ennreal_le_coe_ennreal_iff.mp (hy_eq.symm ▸ hx.le))

private lemma coe_ennreal_div_pos_eq (u : ℝ≥0∞) {d : ℝ} (hd : 0 < d) :
    (u : EReal) / (d : EReal) = ((u / ENNReal.ofReal d : ℝ≥0∞) : EReal) := by
  rcases eq_top_or_lt_top u with rfl | hu
  · rw [EReal.coe_ennreal_top, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd)
      (EReal.coe_ne_top d), ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top]
  · have hu_eq : u = ENNReal.ofReal u.toReal := (ENNReal.ofReal_toReal hu.ne).symm
    rw [hu_eq, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_div,
      ← ENNReal.ofReal_div_of_pos hd, EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg ENNReal.toReal_nonneg hd.le)]

/-- At `ψ = 0`, `hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 ≤ 1` for every level
`α : ℝ` (and in particular at `α = 1 / 2`). -/
theorem hUpperMetricMeanDimPot_unitCubeShift_zero_le_one (α : ℝ) :
    hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α 0 ≤ 1 := by
  rw [hUpperMetricMeanDimPot_def]
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0 / (Real.log (1 / ε) : EReal) ≤
        ((Dynamics.supSmallDiamPartitionEntropy ⇑unitCubeShift ε /
          ENNReal.ofReal (-Real.log ε) : ℝ≥0∞) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hd : 0 < Real.log (1 / ε) := log_one_div_pos_shiftEval hε.1 hε.2
    have hlog_eq : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hsup : hScalePot ⇑unitCubeShift unitCubeCoord0 α ε 0 ≤
        (Dynamics.supSmallDiamPartitionEntropy ⇑unitCubeShift ε : EReal) := by
      rw [hScalePot_def]
      refine iSup₂_le fun μ hμ ↦ ?_
      simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      exact Dynamics.le_supSmallDiamPartitionEntropy μ (mem_invMeasureLevelSet.mp hμ).1 ε
    refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hsup).trans_eq ?_
    rw [coe_ennreal_div_pos_eq _ hd, hlog_eq]
  refine (limsup_le_limsup hle_ev).trans_eq ?_
  rw [limsup_coe_ennreal_shiftEval,
    ← Dynamics.upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy unitCubeShift,
    upperMetricMeanDim_unitCubeShift, EReal.coe_ennreal_one]

end UpperBound

/-! ## Section 5: Product Lebesgue Measure and Zero-Potential Lower Bound -/

section LebesgueLowerBound

/-- Restriction of Lebesgue measure to the unit interval `Set.Icc (0 : ℝ) 1` as a measure on the
subtype `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
lemma unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.comap Subtype.val (volume : Measure ℝ) := by rfl

private lemma unitIntervalMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).comap_apply volume s

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := ⟨by
  rw [unitIntervalMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc]
  norm_num⟩

/-- Bi-infinite i.i.d. Lebesgue product probability measure on `UnitCubeShiftSpace`. -/
noncomputable def unitCubeLebesgueMeasure : ProbabilityMeasure UnitCubeShiftSpace :=
  ⟨(Measure.infinitePi fun _ : ℤ ↦ unitIntervalMeasure).map
      unitCubeHomeomorph.symm.toMeasurableEquiv,
    (Measure.isProbabilityMeasure_map_iff
      unitCubeHomeomorph.symm.toMeasurableEquiv.measurable.aemeasurable).mpr inferInstance⟩

/-- Underlying `Measure` coercion of `unitCubeLebesgueMeasure`. -/
lemma unitCubeLebesgueMeasure_coe :
    (unitCubeLebesgueMeasure : Measure UnitCubeShiftSpace) =
      (Measure.infinitePi fun _ : ℤ ↦ unitIntervalMeasure).map
        unitCubeHomeomorph.symm.toMeasurableEquiv := by rfl

/-- Definitional unfolding of `unitCubeLebesgueMeasure`. -/
lemma unitCubeLebesgueMeasure_def :
    unitCubeLebesgueMeasure =
      ⟨(Measure.infinitePi fun _ : ℤ ↦ unitIntervalMeasure).map
          unitCubeHomeomorph.symm.toMeasurableEquiv,
        (Measure.isProbabilityMeasure_map_iff
          unitCubeHomeomorph.symm.toMeasurableEquiv.measurable.aemeasurable).mpr inferInstance⟩ :=
  by rfl

/-- `unitCubeLebesgueMeasure` is `unitCubeShift`-invariant and has expected zero coordinate
`1 / 2`, hence belongs to `invMeasureLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2)`. -/
theorem unitCubeLebesgueMeasure_mem_invMeasureLevelSet :
    unitCubeLebesgueMeasure ∈ invMeasureLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2) := by
  let νZ : Measure (ℤ → Set.Icc (0 : ℝ) 1) := Measure.infinitePi fun _ : ℤ ↦ unitIntervalMeasure
  let e := unitCubeHomeomorph.symm.toMeasurableEquiv
  rw [mem_invMeasureLevelSet, unitCubeLebesgueMeasure_coe]
  refine ⟨⟨unitCubeShift.continuous.measurable, ?_⟩, ?_⟩
  · have hmpZ : MeasurePreserving ⇑(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) νZ νZ :=
      ⟨(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)).continuous.measurable,
        Measure.map_infinitePi_infinitePi_of_inj (add_left_injective (1 : ℤ))⟩
    rw [Measure.map_map unitCubeShift.continuous.measurable e.measurable,
      show ⇑unitCubeShift ∘ ⇑e = ⇑e ∘ ⇑(Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) from
        funext fun _ ↦ rfl,
      ← Measure.map_map e.measurable (Dynamics.twoSidedShift _).continuous.measurable,
      hmpZ.map_eq]
  · rw [integral_map e.measurable.aemeasurable continuous_unitCubeCoord0.aestronglyMeasurable]
    have hcomp : ∀ ω : ℤ → Set.Icc (0 : ℝ) 1, unitCubeCoord0 (e ω) = (ω 0 : ℝ) := fun _ ↦ rfl
    simp_rw [hcomp]
    have hmap0 : νZ.map (fun ω : ℤ → Set.Icc (0 : ℝ) 1 ↦ ω 0) = unitIntervalMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ unitIntervalMeasure) (0 : ℤ)
    have hint0 : ∫ ω, (ω 0 : ℝ) ∂νZ = ∫ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ∂unitIntervalMeasure := by
      rw [← hmap0]
      exact (integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
        continuous_subtype_val.aestronglyMeasurable).symm
    rw [hint0, unitIntervalMeasure_def,
      integral_subtype_comap isClosed_Icc.measurableSet (fun t : ℝ ↦ t),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num

private lemma measure_unitCubeLebesgueMeasure_le_pow {n : ℕ} {ε : ℝ}
    {D : Set UnitCubeShiftSpace}
    (hD_diam : ∀ x ∈ D, ∀ y ∈ D, ∀ k < n,
      dist ((⇑unitCubeShift)^[k] x) ((⇑unitCubeShift)^[k] y) < ε) :
    (unitCubeLebesgueMeasure : Measure UnitCubeShiftSpace) D ≤
      ENNReal.ofReal (2 * ε) ^ n := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let μ : Measure UnitCubeShiftSpace := unitCubeLebesgueMeasure
  let proj : UnitCubeShiftSpace → (Fin n → Set.Icc (0 : ℝ) 1) := fun x k ↦ x.seq (k.1 : ℤ)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦
      ((continuous_apply (k.1 : ℤ)).comp isInducing_unitCube_seq.continuous).measurable
  have hmap_proj : μ.map proj = Measure.infinitePi (fun _ : Fin n ↦ unitIntervalMeasure) := by
    dsimp only [μ]
    rw [unitCubeLebesgueMeasure_coe,
      Measure.map_map hproj_meas unitCubeHomeomorph.symm.toMeasurableEquiv.measurable]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun k : Fin n ↦ (k.1 : ℤ))
      (fun k₁ k₂ h ↦ Fin.ext (Int.ofNat.inj h))
  let t : Fin n → Set (Set.Icc (0 : ℝ) 1) := fun k ↦
    Subtype.val ⁻¹' Set.Icc ((x₀.seq (k.1 : ℤ) : ℝ) - ε) ((x₀.seq (k.1 : ℤ) : ℝ) + ε)
  have ht_meas : ∀ k : Fin n, MeasurableSet (t k) :=
    fun _ ↦ (isClosed_Icc.preimage continuous_subtype_val).measurableSet
  let S : Finset (Fin n) := Finset.univ
  have hsub : D ⊆ proj ⁻¹' Set.pi (S : Set (Fin n)) t := fun y hy k _ ↦ by
    have hd := hD_diam y hy x₀ hx₀ k.1 k.2
    have hcoord := (Dynamics.div_two_pow_le_shiftWeightedDist
      (((⇑unitCubeShift)^[k.1] y).seq) (((⇑unitCubeShift)^[k.1] x₀).seq) 0).trans_lt hd
    simp only [unitCubeShift_iterate_seq, zero_add, Int.natAbs_zero, pow_zero, div_one] at hcoord
    change |(y.seq (k.1 : ℤ) : ℝ) - (x₀.seq (k.1 : ℤ) : ℝ)| < ε at hcoord
    exact ⟨by linarith [(abs_lt.mp hcoord).1], by linarith [(abs_lt.mp hcoord).2]⟩
  calc μ D
      ≤ μ (proj ⁻¹' Set.pi (S : Set (Fin n)) t) := measure_mono hsub
    _ = (μ.map proj) (Set.pi (S : Set (Fin n)) t) :=
        (Measure.map_apply hproj_meas
          (MeasurableSet.pi S.countable_toSet fun k _ ↦ ht_meas k)).symm
    _ = ∏ k ∈ S, unitIntervalMeasure (t k) := by
        rw [hmap_proj,
          Measure.infinitePi_pi (fun _ : Fin n ↦ unitIntervalMeasure) (fun k _ ↦ ht_meas k)]
    _ ≤ ∏ _k ∈ S, ENNReal.ofReal (2 * ε) := by
        refine Finset.prod_le_prod fun k _ ↦ ?_
        rw [unitIntervalMeasure_apply]
        refine (measure_mono (Set.image_preimage_subset Subtype.val _)).trans_eq ?_
        rw [Real.volume_Icc]
        exact congrArg ENNReal.ofReal (by ring)
    _ = ENNReal.ofReal (2 * ε) ^ n := by simp [S]

private lemma le_partitionEntropy_unitCubeLebesgueMeasure {n : ℕ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {P : Finpartition (Set.univ : Set UnitCubeShiftSpace)}
    (hP_meas : ∀ D ∈ P.parts, MeasurableSet D)
    (hP_diam : ∀ D ∈ P.parts, ∀ x ∈ D, ∀ y ∈ D, ∀ k < n,
      dist ((⇑unitCubeShift)^[k] x) ((⇑unitCubeShift)^[k] y) < ε) :
    (n : ℝ) * Real.log (1 / (2 * ε)) ≤
      partitionEntropy (unitCubeLebesgueMeasure : Measure UnitCubeShiftSpace) P := by
  let μ : Measure UnitCubeShiftSpace := unitCubeLebesgueMeasure
  have h2ε_pos : 0 < 2 * ε := by linarith [hε.1]
  have hsum1 : ∑ D ∈ P.parts, μ.real D = 1 := by
    have hsup : (⋃ D ∈ P.parts, D) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    have hbi := measureReal_biUnion_finset (μ := μ) (f := id)
      (fun _ h₁ _ h₂ hne ↦ P.disjoint h₁ h₂ hne) hP_meas
    simpa [hsup] using hbi.symm
  have hterm : ∀ D ∈ P.parts,
      μ.real D * ((n : ℝ) * Real.log (1 / (2 * ε))) ≤ Real.negMulLog (μ.real D) := fun D hD ↦ by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := D)) with h0 | hpos
    · rw [← h0, zero_mul, Real.negMulLog_zero]
    · have hμD : μ D ≤ ENNReal.ofReal ((2 * ε) ^ n) := by
        rw [ENNReal.ofReal_pow h2ε_pos.le]
        exact measure_unitCubeLebesgueMeasure_le_pow (hP_diam D hD)
      have hreal_le : μ.real D ≤ (2 * ε) ^ n := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμD
        rwa [ENNReal.toReal_ofReal (pow_nonneg h2ε_pos.le n)] at h
      have hlog_le : Real.log (μ.real D) ≤ (n : ℝ) * Real.log (2 * ε) :=
        (Real.log_le_log hpos hreal_le).trans_eq (Real.log_pow (2 * ε) n)
      have hlog_inv : Real.log (1 / (2 * ε)) = -Real.log (2 * ε) := by
        rw [one_div, Real.log_inv]
      have hneg_ge : (n : ℝ) * Real.log (1 / (2 * ε)) ≤ -Real.log (μ.real D) := by
        rw [hlog_inv]; linarith
      have hmul := mul_le_mul_of_nonneg_left hneg_ge hpos.le
      rwa [Real.negMulLog, neg_mul, ← mul_neg]
  calc (n : ℝ) * Real.log (1 / (2 * ε))
      = 1 * ((n : ℝ) * Real.log (1 / (2 * ε))) := (one_mul _).symm
    _ = (∑ D ∈ P.parts, μ.real D) * ((n : ℝ) * Real.log (1 / (2 * ε))) := by rw [hsum1]
    _ = ∑ D ∈ P.parts, μ.real D * ((n : ℝ) * Real.log (1 / (2 * ε))) := Finset.sum_mul _ _ _
    _ ≤ ∑ D ∈ P.parts, Real.negMulLog (μ.real D) := Finset.sum_le_sum hterm
    _ = partitionEntropy μ P := by rw [partitionEntropy_def]

private lemma dynamicalRefinement_le_preimage_iterate {X : Type*} (T : X → X)
    (ξ : Finpartition (Set.univ : Set X)) {n k : ℕ} (hk : k < n) :
    ξ.dynamicalRefinement T n ≤ ξ.preimage (T^[k]) := by
  have hn : n = k + (1 + (n - k - 1)) := by omega
  rw [hn, Finpartition.dynamicalRefinement_add]
  refine inf_le_right.trans (Finpartition.preimage_mono ?_ (T^[k]))
  rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
  exact inf_le_left

/-- For every scale `ε ∈ (0, 1 / 2)`, the small-diameter partition entropy of
`unitCubeLebesgueMeasure` under `unitCubeShift` is at least `log (1 / (2 * ε))`. -/
theorem le_smallDiamPartitionEntropy_unitCubeLebesgueMeasure {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (Real.log (1 / (2 * ε))) ≤
      Dynamics.smallDiamPartitionEntropy ⇑unitCubeShift
        (unitCubeLebesgueMeasure : Measure UnitCubeShiftSpace) ε := by
  rw [Dynamics.smallDiamPartitionEntropy_def]
  refine le_iInf₂ fun ξ ⟨hξ_meas, hξ_diam⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [dynamicalPartitionEntropy_def]
  refine le_csInf ((Set.nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos, mul_comm]
  refine le_partitionEntropy_unitCubeLebesgueMeasure hε
    (fun D hD ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ_meas
      unitCubeShift.continuous.measurable n hD)
    (fun D hD x hx y hy k hk ↦ ?_)
  obtain ⟨B, hB, hDB⟩ := dynamicalRefinement_le_preimage_iterate ⇑unitCubeShift ξ hk hD
  obtain ⟨_, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ C))
    (hDB hx) (hDB hy)).trans_lt (hξ_diam C hC)

/-- For every scale `ε ∈ (0, 1 / 2)`, the Romagnoli small-diameter open-cover entropy of
`unitCubeLebesgueMeasure` under `unitCubeShift` is at least `log (1 / (2 * ε))`. -/
theorem le_romagnoliSmallDiamEntropy_unitCubeLebesgueMeasure {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (Real.log (1 / (2 * ε))) ≤
      romagnoliSmallDiamEntropy ⇑unitCubeShift
        (unitCubeLebesgueMeasure : Measure UnitCubeShiftSpace) ε := by
  let μ : Measure UnitCubeShiftSpace := unitCubeLebesgueMeasure
  rw [romagnoliSmallDiamEntropy_def]
  refine le_iInf₂ fun 𝒰 ⟨h𝒰_open, h𝒰_diam⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [romagnoliOpenCoverEntropy_def]
  refine le_csInf ((Set.nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [le_div_iff₀ hm_pos, mul_comm, openCoverStaticEntropy_def]
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set UnitCubeShiftSpace)), MeasurableSet U :=
    fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet
  have hdyn_cov : IsSetCover Set.univ
      (dynSetCover ⇑unitCubeShift (𝒰 : Set (Set UnitCubeShiftSpace)) (m + 1)) := fun x _ ↦ by
    have hex : ∀ k : Fin (m + 1), ∃ U ∈ (𝒰 : Set (Set UnitCubeShiftSpace)),
        (⇑unitCubeShift)^[k.1] x ∈ U := fun k ↦
      Set.mem_sUnion.mp (h𝒰_open.isSetCover (Set.mem_univ ((⇑unitCubeShift)^[k.1] x)))
    choose U hU hxU using hex
    exact Set.mem_sUnion.mpr ⟨⋂ k : Fin (m + 1), (⇑unitCubeShift)^[k.1] ⁻¹' U k,
      mem_dynSetCover_succ_iff.mpr ⟨U, hU, rfl⟩, Set.mem_iInter.mpr hxU⟩
  obtain ⟨Q₀, hQ₀_meas, hQ₀_ref, _⟩ := exists_finpartition_refining_cover_card
    (dynSetCover_finite 𝒰.finite_toSet (m + 1))
    (dynSetCover_measurable unitCubeShift.continuous.measurable h𝒰_meas (m + 1)) hdyn_cov
  refine le_csInf ⟨partitionEntropy μ Q₀, Q₀, hQ₀_meas, hQ₀_ref, rfl⟩ ?_
  rintro _ ⟨Q, hQ_meas, hQ_ref, rfl⟩
  refine le_partitionEntropy_unitCubeLebesgueMeasure hε hQ_meas fun D hD x hx y hy k hk ↦ ?_
  obtain ⟨E, hE, hDE⟩ := hQ_ref D (Finset.mem_coe.mpr hD)
  obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
  have hUk : U ⟨k, hk⟩ ∈ 𝒰 := Finset.mem_coe.mp (hU ⟨k, hk⟩)
  exact (Metric.dist_le_diam_of_mem (h𝒰_diam _ hUk).1
    (Set.mem_iInter.mp (hDE hx) ⟨k, hk⟩)
    (Set.mem_iInter.mp (hDE hy) ⟨k, hk⟩)).trans_lt (h𝒰_diam _ hUk).2

private lemma tendsto_log_one_div_two_mul_div_ereal :
    Tendsto (fun ε : ℝ ↦ ((Real.log (1 / (2 * ε)) / Real.log (1 / ε) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (1 : EReal)) := by
  have hlog_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun ε ↦ by simp [one_div]
  have hdiv0 : Tendsto (fun ε : ℝ ↦ Real.log 2 / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hsub1 : Tendsto (fun ε : ℝ ↦ 1 - Real.log 2 / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
  have hreal : Tendsto (fun ε : ℝ ↦ Real.log (1 / (2 * ε)) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 1) := by
    refine hsub1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
    have hd : Real.log (1 / ε) ≠ 0 :=
      (log_one_div_pos_shiftEval hε.1 (by linarith [hε.2])).ne'
    have hlog2 : Real.log (1 / (2 * ε)) = Real.log (1 / ε) - Real.log 2 := by
      rw [one_div (2 * ε), one_div ε, Real.log_inv, Real.log_inv,
        Real.log_mul two_pos.ne' hε.1.ne']
      ring
    rw [hlog2, sub_div, div_self hd]
  exact (continuous_coe_real_ereal.tendsto 1).comp hreal

/-- At `ψ = 0` and `α = 1 / 2`, `1 ≤ hRomagnoliLowerMetricMeanDimPot` on `UnitCubeShiftSpace`. -/
theorem one_le_hRomagnoliLowerMetricMeanDimPot_unitCubeShift_zero :
    1 ≤ hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 := by
  rw [hRomagnoliLowerMetricMeanDimPot_def, ← tendsto_log_one_div_two_mul_div_ereal.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
  have hd : 0 < Real.log (1 / ε) := log_one_div_pos_shiftEval hε.1 (by linarith [hε.2])
  have h2ε : 0 < Real.log (1 / (2 * ε)) :=
    log_one_div_pos_shiftEval (by linarith [hε.1]) (by linarith [hε.2])
  have hnum : ((Real.log (1 / (2 * ε)) : ℝ) : EReal) ≤
      hRomagnoliScalePot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ε 0 := by
    have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_romagnoliSmallDiamEntropy_unitCubeLebesgueMeasure hε)
    rw [EReal.coe_ennreal_ofReal, max_eq_left h2ε.le] at h1
    have h2 :=
      le_hRomagnoliScalePot (ε := ε) (ψ := 0) unitCubeLebesgueMeasure_mem_invMeasureLevelSet
    simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero] at h2
    exact h1.trans h2
  rw [EReal.coe_div]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hnum

/-- At `ψ = 0` and `α = 1 / 2`, `1 ≤ hLowerMetricMeanDimPot` on `UnitCubeShiftSpace`. -/
theorem one_le_hLowerMetricMeanDimPot_unitCubeShift_zero :
    1 ≤ hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 := by
  rw [hLowerMetricMeanDimPot_def, ← tendsto_log_one_div_two_mul_div_ereal.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
  have hd : 0 < Real.log (1 / ε) := log_one_div_pos_shiftEval hε.1 (by linarith [hε.2])
  have h2ε : 0 < Real.log (1 / (2 * ε)) :=
    log_one_div_pos_shiftEval (by linarith [hε.1]) (by linarith [hε.2])
  have hnum : ((Real.log (1 / (2 * ε)) : ℝ) : EReal) ≤
      hScalePot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ε 0 := by
    have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_smallDiamPartitionEntropy_unitCubeLebesgueMeasure hε)
    rw [EReal.coe_ennreal_ofReal, max_eq_left h2ε.le] at h1
    have h2 := le_hScalePot (ε := ε) (ψ := 0) unitCubeLebesgueMeasure_mem_invMeasureLevelSet
    simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero] at h2
    exact h1.trans h2
  rw [EReal.coe_div]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hnum

end LebesgueLowerBound

/-! ## Section 6: Exact Multifractal Metric Mean Dimension Evaluations -/

section ExactEvaluations

private lemma hLower_le_hUpper_unitCubeShift (α : ℝ) (ψ : UnitCubeShiftSpace → ℝ) :
    hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α ψ ≤
      hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α ψ := by
  rw [hLowerMetricMeanDimPot_def, hUpperMetricMeanDimPot_def]
  exact Filter.liminf_le_limsup

private lemma hRomagnoliLower_le_hRomagnoliUpper_unitCubeShift (α : ℝ)
    (ψ : UnitCubeShiftSpace → ℝ) :
    hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α ψ ≤
      hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 α ψ := by
  rw [hRomagnoliLowerMetricMeanDimPot_def, hRomagnoliUpperMetricMeanDimPot_def]
  exact Filter.liminf_le_limsup

/-- Exact evaluation `hLowerMetricMeanDimPot = 1` at `ψ = 0`, `α = 1 / 2` on
`UnitCubeShiftSpace`. -/
theorem hLowerMetricMeanDimPot_unitCubeShift_zero :
    hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 = 1 :=
  le_antisymm
    ((hLower_le_hUpper_unitCubeShift (1 / 2) 0).trans
      (hUpperMetricMeanDimPot_unitCubeShift_zero_le_one (1 / 2)))
    one_le_hLowerMetricMeanDimPot_unitCubeShift_zero

/-- Exact evaluation `hUpperMetricMeanDimPot = 1` at `ψ = 0`, `α = 1 / 2` on
`UnitCubeShiftSpace`. -/
theorem hUpperMetricMeanDimPot_unitCubeShift_zero :
    hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 = 1 :=
  le_antisymm
    (hUpperMetricMeanDimPot_unitCubeShift_zero_le_one (1 / 2))
    (one_le_hLowerMetricMeanDimPot_unitCubeShift_zero.trans
      (hLower_le_hUpper_unitCubeShift (1 / 2) 0))

/-- Exact evaluation `hRomagnoliLowerMetricMeanDimPot = 1` at `ψ = 0`, `α = 1 / 2` on
`UnitCubeShiftSpace`. -/
theorem hRomagnoliLowerMetricMeanDimPot_unitCubeShift_zero :
    hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 = 1 :=
  le_antisymm
    ((hRomagnoliLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot
      ⇑unitCubeShift unitCubeCoord0 (1 / 2) continuous_const).trans_eq
      hLowerMetricMeanDimPot_unitCubeShift_zero)
    one_le_hRomagnoliLowerMetricMeanDimPot_unitCubeShift_zero

/-- Exact evaluation `hRomagnoliUpperMetricMeanDimPot = 1` at `ψ = 0`, `α = 1 / 2` on
`UnitCubeShiftSpace`. -/
theorem hRomagnoliUpperMetricMeanDimPot_unitCubeShift_zero :
    hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) 0 = 1 :=
  le_antisymm
    ((hRomagnoliUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot
      ⇑unitCubeShift unitCubeCoord0 (1 / 2) continuous_const).trans_eq
      hUpperMetricMeanDimPot_unitCubeShift_zero)
    (one_le_hRomagnoliLowerMetricMeanDimPot_unitCubeShift_zero.trans
      (hRomagnoliLower_le_hRomagnoliUpper_unitCubeShift (1 / 2) 0))

/-- Exact evaluation of the lower variational multifractal metric mean dimension with potential
`unitCubeLinearPot a c` on `UnitCubeShiftSpace` at `α = 1 / 2`:
`hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c)
  = ((1 + a / 2 + c : ℝ) : EReal)` for all `a, c : ℝ`. -/
theorem hLowerMetricMeanDimPot_unitCubeLinearPot_eq (a c : ℝ) :
    hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c) =
      ((1 + a / 2 + c : ℝ) : EReal) := by
  rw [hLowerMetricMeanDimPot_unitCubeLinearPot (1 / 2) a c,
    hLowerMetricMeanDimPot_unitCubeShift_zero, ← EReal.coe_one, ← EReal.coe_add]
  congr 1; ring

/-- Exact evaluation of the upper variational multifractal metric mean dimension with potential
`unitCubeLinearPot a c` on `UnitCubeShiftSpace` at `α = 1 / 2`:
`hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c)
  = ((1 + a / 2 + c : ℝ) : EReal)` for all `a, c : ℝ`. -/
theorem hUpperMetricMeanDimPot_unitCubeLinearPot_eq (a c : ℝ) :
    hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c) =
      ((1 + a / 2 + c : ℝ) : EReal) := by
  rw [hUpperMetricMeanDimPot_unitCubeLinearPot (1 / 2) a c,
    hUpperMetricMeanDimPot_unitCubeShift_zero, ← EReal.coe_one, ← EReal.coe_add]
  congr 1; ring

/-- Exact evaluation of the lower Romagnoli variational multifractal metric mean dimension with
potential `unitCubeLinearPot a c` on `UnitCubeShiftSpace` at `α = 1 / 2`:
`hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c)
  = ((1 + a / 2 + c : ℝ) : EReal)` for all `a, c : ℝ`. -/
theorem hRomagnoliLowerMetricMeanDimPot_unitCubeLinearPot_eq (a c : ℝ) :
    hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c) =
      ((1 + a / 2 + c : ℝ) : EReal) := by
  rw [hRomagnoliLowerMetricMeanDimPot_unitCubeLinearPot (1 / 2) a c,
    hRomagnoliLowerMetricMeanDimPot_unitCubeShift_zero, ← EReal.coe_one, ← EReal.coe_add]
  congr 1; ring

/-- Exact evaluation of the upper Romagnoli variational multifractal metric mean dimension with
potential `unitCubeLinearPot a c` on `UnitCubeShiftSpace` at `α = 1 / 2`:
`hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c)
  = ((1 + a / 2 + c : ℝ) : EReal)` for all `a, c : ℝ`. -/
theorem hRomagnoliUpperMetricMeanDimPot_unitCubeLinearPot_eq (a c : ℝ) :
    hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) (unitCubeLinearPot a c) =
      ((1 + a / 2 + c : ℝ) : EReal) := by
  rw [hRomagnoliUpperMetricMeanDimPot_unitCubeLinearPot (1 / 2) a c,
    hRomagnoliUpperMetricMeanDimPot_unitCubeShift_zero, ← EReal.coe_one, ← EReal.coe_add]
  congr 1; ring

end ExactEvaluations

end Papers.arxiv_2407_15027
