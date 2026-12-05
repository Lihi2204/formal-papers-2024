module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.HalfspaceDepth.Basic
public import PaperLib.Topology.Semicontinuity.LevelSetHausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Desiderata `(D₁)–(D₇)` and Theorems 2–8 for Angular Halfspace Depth

Formalization of Section 3 (`arxiv.tex:234-459`, proofs `arxiv.tex:649-692,722-749`) of
Stanislav Nagy and Petra Laketa, *Theoretical properties of angular halfspace depth*
(`arXiv:2402.08285v1`).

## Main declarations

1. **Directional depth desiderata `(D₁)–(D₇)`**:
   `geodesicLerp`, `IsClosedSphericalCap`, `IsSphericalCap`, `SatisfiesRotationalInvariance`,
   `SatisfiesSphericalMaximality`, `SatisfiesSphericalMonotonicity`,
   `SatisfiesAntiMedianMinimality`, `SatisfiesSphericalUSC`,
   `SatisfiesSphericalQuasiConcavity`, `SatisfiesSphericalQuasiConcavityNonUniv`,
   `SatisfiesNonRigidity`, `SatisfiesStrongNonRigidity`.
2. **Invariance (`\label{theorem: rotational}`, eq. (10))**:
   `angularHalfspaceDepth_satisfiesRotationalInvariance`,
   `angularHalfspaceDepth_small_linear_invariance`.
3. **Joint semicontinuity and smoothness continuity**:
   `upperSemicontinuous_hemisphere_prob`, `continuousAt_hemisphere_prob_of_isSmooth`,
   `isContinuousCorrespondence_closedHemisphere`, `upperSemicontinuous_angularHalfspaceDepth_prod`,
   `continuousAt_angularHalfspaceDepth_prod_of_isSmooth`,
   `limsup_angularHalfspaceDepth_le_of_tendsto`, `angularHalfspaceDepth_satisfiesSphericalUSC`,
   `tendsto_angularHalfspaceDepth_of_isSmooth`, and the `S¹` non-attainment remark
   `nonAttainmentMeasure`, `angularHalfspaceDepth_nonAttainmentMeasure_east`,
   `forall_measureReal_closedHemisphere_pos_nonAttainmentMeasure`,
   `angularHalfspaceDepth_nonAttainment_witness`.
4. **Quasi-concavity, monotonicity, and closed-hemisphere bound**:
   `angularHalfspaceRegion_eq_iInter_openHemisphere`,
   `angularHalfspaceDepth_satisfiesSphericalQuasiConcavityNonUniv`,
   `isSphericalConvex_angularHalfspaceRegion_of_iInf_lt`,
   `angularHalfspaceDepth_satisfiesSphericalMonotonicity`,
   `iInter_closedHemisphere_subset_angularHalfspaceRegion`.
5. **Flag attainment, anti-median minimality, and maximality**:
   `exists_flagHalfspace_angularHalfspaceDepth_eq`, `angularHalfspaceDepth_eq_iInf_flagHalfspace`,
   `exists_flagHalfspace_min_angularHalfspaceDepth`, `min_angularHalfspaceDepth_neg_eq_iInf`,
   `angularHalfspaceDepth_satisfiesAntiMedianMinimality`,
   `angularHalfspaceDepth_satisfiesSphericalMaximality`.

## Source correspondence

* `arxiv.tex`:
  - Section 3 desiderata `(D₁)–(D₇)` (lines 238–265).
  - Theorem 2 `\label{theorem: rotational}` and eq. (10) (lines 282–302).
  - Theorem 3 `\label{theorem:angular depth continuity}` (lines 343–355, proof lines 649–674).
  - Theorem 4 `\label{theorem: quasi-concavity}` (lines 367–373, proof lines 675–680).
  - Theorem 5 `\label{theorem: intersection}` (lines 377–382, proof lines 681–692).
  - Theorem 6 `\label{theorem: flag}` (lines 417–421, proof lines 722–725).
  - Theorem 7 `\label{theorem: minimizing}` (lines 425–436, proof lines 726–731).
  - Theorem 8 `\label{theorem: maximality}` (lines 447–451, proof lines 732–749).

## Formalization notes

See `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`) for `(D₆)` at
`angularHalfspaceRegion P α = Set.univ` and `(D₇)` dimensional scope.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BoundedContinuousFunction

namespace Papers.arxiv_2402_08285

/-- Radial normalization `‖v‖⁻¹ • v` of a nonzero vector `v` onto the unit sphere. -/
noncomputable def unitNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne'])⟩

theorem unitNormalize_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) :
    unitNormalize v hv = ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
      have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne'])⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_unitNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) : (unitNormalize v hv : E) = ‖v‖⁻¹ • v := (rfl)

/-! ### 1. Directional Depth Desiderata `(D₁)–(D₇)` -/

section Desiderata

section GeodesicAndCaps

variable {E : Type*} [NormedAddCommGroup E]

/-- Nonvanishing of the chordal denominator `μ + α (x - μ)` for `x ≠ -μ` and `α ∈ [0, 1]`. -/
theorem geodesicLerp_denom_ne_zero [NormedSpace ℝ E]
    (μ x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (μ : E) + α • ((x : E) - (μ : E)) ≠ 0 := by
  intro h0
  have hlin : (1 - α) • (μ : E) + α • (x : E) = 0 := by
    calc (1 - α) • (μ : E) + α • (x : E)
        = (μ : E) + α • ((x : E) - (μ : E)) := by rw [sub_smul, one_smul, smul_sub]; abel
      _ = 0 := h0
  have hrew : (1 - α) • (μ : E) = -(α • (x : E)) := eq_neg_of_add_eq_zero_left hlin
  have hnorm := congrArg norm hrew
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα.2),
    Real.norm_of_nonneg hα.1, norm_eq_of_mem_sphere μ, norm_eq_of_mem_sphere x,
    mul_one, mul_one] at hnorm
  have hα_half : α = 1 / 2 := by linarith
  rw [hα_half] at hrew; norm_num at hrew
  have hsum : (1 / 2 : ℝ) • ((x : E) + (μ : E)) = 0 := by
    rw [smul_add, add_comm, hrew, neg_add_cancel]
  exact hx (Subtype.ext (eq_neg_of_add_eq_zero_left
    ((smul_eq_zero.1 hsum).resolve_left (by norm_num))))

/-- Normalized chordal interpolant `(μ + α (x - μ)) / ‖μ + α (x - μ)‖` on the unit sphere,
parametrizing the shortest great-circle geodesic from `μ` to `x ≠ -μ` for `α ∈ [0, 1]`. -/
noncomputable def geodesicLerp [NormedSpace ℝ E] (μ x : Metric.sphere (0 : E) 1)
    (hx : x ≠ -μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Metric.sphere (0 : E) 1 :=
  unitNormalize ((μ : E) + α • ((x : E) - (μ : E))) (geodesicLerp_denom_ne_zero μ x hx hα)

theorem geodesicLerp_def [NormedSpace ℝ E] (μ x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    geodesicLerp μ x hx hα = unitNormalize ((μ : E) + α • ((x : E) - (μ : E)))
      (geodesicLerp_denom_ne_zero μ x hx hα) := (rfl)

@[simp, grind =]
theorem coe_geodesicLerp [NormedSpace ℝ E] (μ x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (geodesicLerp μ x hx hα : E) =
      ‖(μ : E) + α • ((x : E) - (μ : E))‖⁻¹ • ((μ : E) + α • ((x : E) - (μ : E))) := (rfl)

@[simp]
theorem geodesicLerp_zero [NormedSpace ℝ E] (μ x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) :
    geodesicLerp μ x hx ⟨le_rfl, zero_le_one⟩ = μ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  ext1; rw [coe_geodesicLerp μ x hx h0]; simp [norm_eq_of_mem_sphere μ]

@[simp]
theorem geodesicLerp_one [NormedSpace ℝ E] (μ x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) :
    geodesicLerp μ x hx ⟨zero_le_one, le_rfl⟩ = x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  ext1; rw [coe_geodesicLerp μ x hx h1]; simp [norm_eq_of_mem_sphere x]

variable [InnerProductSpace ℝ E]

/-- A subset of `Metric.sphere (0 : E) 1` is a **closed spherical cap** if it equals
`Metric.closedSphericalCap a t` for some `a : E` and `t : ℝ`. -/
def IsClosedSphericalCap (A : Set (Metric.sphere (0 : E) 1)) : Prop :=
  ∃ a : E, ∃ t : ℝ, A = Metric.closedSphericalCap a t

theorem isClosedSphericalCap_def (A : Set (Metric.sphere (0 : E) 1)) :
    IsClosedSphericalCap A = (∃ a : E, ∃ t : ℝ, A = Metric.closedSphericalCap a t) := (rfl)

@[simp, grind =]
theorem isClosedSphericalCap_iff {A : Set (Metric.sphere (0 : E) 1)} :
    IsClosedSphericalCap A ↔ ∃ a : E, ∃ t : ℝ, A = Metric.closedSphericalCap a t := Iff.rfl

/-- In a nontrivial real inner product space, every closed spherical cap is cut out by a unit
direction `a : Metric.sphere (0 : E) 1`. -/
theorem isClosedSphericalCap_iff_sphere [Nontrivial E]
    {A : Set (Metric.sphere (0 : E) 1)} :
    IsClosedSphericalCap A ↔
      ∃ a : Metric.sphere (0 : E) 1, ∃ t : ℝ, A = Metric.closedSphericalCap (a : E) t := by
  constructor
  · rintro ⟨a, t, rfl⟩
    by_cases ha : a = 0
    · subst ha
      obtain ⟨u⟩ : Nonempty (Metric.sphere (0 : E) 1) :=
        (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
      rcases le_or_gt t 0 with ht | ht
      · refine ⟨u, -1, ?_⟩
        rw [Metric.closedSphericalCap_eq_univ_of_le_neg_one u le_rfl]
        ext x; simp [Metric.mem_closedSphericalCap, ht]
      · refine ⟨u, 2, ?_⟩
        rw [Metric.closedSphericalCap_eq_empty_of_one_lt u one_lt_two]
        ext x; simp [Metric.mem_closedSphericalCap, ht]
    · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
      let u := unitNormalize a ha
      refine ⟨u, t / ‖a‖, ?_⟩
      ext x
      rw [Metric.mem_closedSphericalCap, Metric.mem_closedSphericalCap, coe_unitNormalize,
        real_inner_smul_right, div_eq_mul_inv, mul_comm t ‖a‖⁻¹,
        mul_le_mul_iff_right₀ (inv_pos.2 hna)]
  · rintro ⟨a, t, rfl⟩; exact ⟨(a : E), t, rfl⟩

/-- A subset of `Metric.sphere (0 : E) 1` is a **spherical cap** if it is either a closed
spherical cap or an open spherical cap. -/
def IsSphericalCap (A : Set (Metric.sphere (0 : E) 1)) : Prop :=
  IsClosedSphericalCap A ∨ ∃ a : E, ∃ t : ℝ, A = Metric.openSphericalCap a t

theorem isSphericalCap_def (A : Set (Metric.sphere (0 : E) 1)) :
    IsSphericalCap A =
      (IsClosedSphericalCap A ∨ ∃ a : E, ∃ t : ℝ, A = Metric.openSphericalCap a t) := (rfl)

@[simp, grind =]
theorem isSphericalCap_iff {A : Set (Metric.sphere (0 : E) 1)} :
    IsSphericalCap A ↔
      IsClosedSphericalCap A ∨ ∃ a : E, ∃ t : ℝ, A = Metric.openSphericalCap a t := Iff.rfl

theorem IsClosedSphericalCap.isSphericalCap {A : Set (Metric.sphere (0 : E) 1)}
    (hA : IsClosedSphericalCap A) : IsSphericalCap A := Or.inl hA

end GeodesicAndCaps

section DepthDesiderataBase

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

omit [MeasurableSpace E] in
/-- Equivalence between global maximization and equality to `⨆` when bounded above. -/
theorem forall_le_iff_bddAbove_eq_iSup {f : Metric.sphere (0 : E) 1 → ℝ}
    (μ : Metric.sphere (0 : E) 1) :
    (∀ y, f y ≤ f μ) ↔ BddAbove (Set.range f) ∧ f μ = ⨆ y, f y := by
  have : Nonempty (Metric.sphere (0 : E) 1) := ⟨μ⟩
  refine ⟨fun h ↦ let hb : BddAbove (Set.range f) := ⟨f μ, Set.forall_mem_range.2 h⟩
    ⟨hb, le_antisymm (le_ciSup hb μ) (ciSup_le h)⟩,
    fun ⟨hb, heq⟩ y ↦ heq ▸ le_ciSup hb y⟩

/-- Desideratum `(D₄)`: **minimality at the anti-median**, guarding `⨅` with `BddBelow`. -/
def SatisfiesAntiMedianMinimality
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (μ : Metric.sphere (0 : E) 1),
    (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
      BddBelow (Set.range (AD P)) ∧ AD P (-μ) = ⨅ x, AD P x

theorem satisfiesAntiMedianMinimality_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesAntiMedianMinimality AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
          BddBelow (Set.range (AD P)) ∧ AD P (-μ) = ⨅ x, AD P x) := (rfl)

@[simp, grind =]
theorem satisfiesAntiMedianMinimality_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesAntiMedianMinimality AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
          BddBelow (Set.range (AD P)) ∧ AD P (-μ) = ⨅ x, AD P x := Iff.rfl

/-- Pointwise characterization of anti-median minimality `(D₄)` free of `ciInf`. -/
theorem satisfiesAntiMedianMinimality_iff_forall_le
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesAntiMedianMinimality AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
          ∀ x : Metric.sphere (0 : E) 1, AD P (-μ) ≤ AD P x := by
  refine ⟨fun h P _ μ hμ x ↦ ?_, fun h P _ μ hμ ↦ ?_⟩
  · obtain ⟨hbdd, heq⟩ := h P μ hμ; exact heq ▸ ciInf_le hbdd x
  · have : Nonempty (Metric.sphere (0 : E) 1) := ⟨μ⟩
    have hbdd : BddBelow (Set.range (AD P)) :=
      ⟨AD P (-μ), Set.forall_mem_range.2 (h P μ hμ)⟩
    exact ⟨hbdd, le_antisymm (le_ciInf (h P μ hμ)) (ciInf_le hbdd (-μ))⟩

/-- Desideratum `(D₅)`: **upper semicontinuity** of `x ↦ AD P x` on the unit sphere for every
probability measure `P`. -/
def SatisfiesSphericalUSC
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P],
    UpperSemicontinuous (AD P)

theorem satisfiesSphericalUSC_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesSphericalUSC AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P],
        UpperSemicontinuous (AD P)) := (rfl)

@[simp, grind =]
theorem satisfiesSphericalUSC_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalUSC AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P],
        UpperSemicontinuous (AD P) := Iff.rfl

/-- Sequential `limsup` consequence of `(D₅)` under a coboundedness guard on the sequence. -/
theorem SatisfiesSphericalUSC.limsup_comp_le
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ}
    (hAD : SatisfiesSphericalUSC AD) (P : Measure (Metric.sphere (0 : E) 1))
    [IsProbabilityMeasure P] {x : ℕ → Metric.sphere (0 : E) 1} {x₀ : Metric.sphere (0 : E) 1}
    (hx : Tendsto x atTop (𝓝 x₀))
    (hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ AD P (x n))) :
    limsup (fun n ↦ AD P (x n)) atTop ≤ AD P x₀ := by
  have husc := hAD P x₀
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ AD P (x n)) :=
    ⟨AD P x₀ + 1, (hx.eventually (husc (AD P x₀ + 1) (lt_add_one _))).mono fun _ h ↦ h.le⟩
  exact (Filter.limsup_le_iff hcob hbdd).2 fun y hy ↦ hx.eventually (husc y hy)

/-- Sequential `limsup` consequence of `(D₅)` for nonnegative depth functions. -/
theorem SatisfiesSphericalUSC.limsup_comp_le_of_nonneg
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ}
    (hAD : SatisfiesSphericalUSC AD) (P : Measure (Metric.sphere (0 : E) 1))
    [IsProbabilityMeasure P] (hnn : ∀ y, 0 ≤ AD P y)
    {x : ℕ → Metric.sphere (0 : E) 1} {x₀ : Metric.sphere (0 : E) 1}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    limsup (fun n ↦ AD P (x n)) atTop ≤ AD P x₀ :=
  hAD.limsup_comp_le P hx (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ hnn (x n))

/-- Equivalence between `(D₅)` and sequential `limsup` upper bounds for bounded depth functions.
-/
theorem satisfiesSphericalUSC_iff_forall_limsup_le_of_bounded
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ}
    (hbound : ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P],
      ∃ a b : ℝ, ∀ x : Metric.sphere (0 : E) 1, AD P x ∈ Set.Icc a b) :
    SatisfiesSphericalUSC AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (x : ℕ → Metric.sphere (0 : E) 1) (x₀ : Metric.sphere (0 : E) 1),
        Tendsto x atTop (𝓝 x₀) → limsup (fun n ↦ AD P (x n)) atTop ≤ AD P x₀ := by
  refine ⟨fun h P _ x x₀ hx ↦ ?_, fun h P _ x₀ b hb ↦ ?_⟩
  · obtain ⟨a, _, hab⟩ := hbound P
    exact h.limsup_comp_le P hx (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ (hab (x n)).1)
  · by_contra hnot
    have hfreq : ∃ᶠ y in 𝓝 x₀, b ≤ AD P y := by
      have : ∃ᶠ y in 𝓝 x₀, ¬ AD P y < b := Filter.not_eventually.1 hnot
      exact this.mono fun _ hy ↦ not_lt.1 hy
    obtain ⟨u, hu_tend, hu_mem⟩ := Filter.exists_seq_forall_of_frequently hfreq
    obtain ⟨_, M, hM⟩ := hbound P
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ AD P (u n)) :=
      Filter.isBoundedUnder_of ⟨M, fun n ↦ (hM (u n)).2⟩
    have hle : b ≤ limsup (fun n ↦ AD P (u n)) atTop :=
      Filter.le_limsup_of_frequently_le (Eventually.of_forall hu_mem).frequently hbdd
    exact not_lt_of_ge (hle.trans (h P u x₀ hu_tend)) hb

end DepthDesiderataBase

section DepthDesiderataNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Desideratum `(D₃)`: **monotonicity along great circles** from any global maximizer `μ`. -/
def SatisfiesSphericalMonotonicity
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (μ : Metric.sphere (0 : E) 1),
    (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
      ∀ (x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1),
        AD P x ≤ AD P (geodesicLerp μ x hx hα)

theorem satisfiesSphericalMonotonicity_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesSphericalMonotonicity AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
          ∀ (x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) {α : ℝ}
            (hα : α ∈ Set.Icc (0 : ℝ) 1), AD P x ≤ AD P (geodesicLerp μ x hx hα)) := (rfl)

@[simp, grind =]
theorem satisfiesSphericalMonotonicity_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalMonotonicity AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        (∀ y : Metric.sphere (0 : E) 1, AD P y ≤ AD P μ) →
          ∀ (x : Metric.sphere (0 : E) 1) (hx : x ≠ -μ) {α : ℝ}
            (hα : α ∈ Set.Icc (0 : ℝ) 1), AD P x ≤ AD P (geodesicLerp μ x hx hα) := Iff.rfl

/-- Desideratum `(D₆)` (raw literal form): every upper level set `{x | α ≤ AD P x}` with
`0 ≤ α` is spherically convex. Note: fails for `ahD` when `{x | α ≤ ahD P x} = Set.univ`. -/
def SatisfiesSphericalQuasiConcavity
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
    0 ≤ α → Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}

theorem satisfiesSphericalQuasiConcavity_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesSphericalQuasiConcavity AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
        0 ≤ α → Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}) := (rfl)

@[simp, grind =]
theorem satisfiesSphericalQuasiConcavity_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalQuasiConcavity AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
        0 ≤ α → Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} := Iff.rfl

/-- Desideratum `(D₆)` (proper non-universal central regions): every upper level set
`{x | α ≤ AD P x}` with `0 ≤ α` that is not `Set.univ` is spherically convex. -/
def SatisfiesSphericalQuasiConcavityNonUniv
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
    0 ≤ α → {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} ≠ Set.univ →
      Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}

theorem satisfiesSphericalQuasiConcavityNonUniv_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesSphericalQuasiConcavityNonUniv AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
        0 ≤ α → {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} ≠ Set.univ →
          Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}) := (rfl)

@[simp, grind =]
theorem satisfiesSphericalQuasiConcavityNonUniv_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalQuasiConcavityNonUniv AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] (α : ℝ),
        0 ≤ α → {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} ≠ Set.univ →
          Metric.IsSphericalConvex {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} := Iff.rfl

/-- Non-universal spherical quasi-concavity implies spherical monotonicity `(D₃)` for any
nonnegative directional depth function. -/
theorem satisfiesSphericalMonotonicity_of_satisfiesSphericalQuasiConcavityNonUniv
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ}
    (hnonneg : ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
      (x : Metric.sphere (0 : E) 1), 0 ≤ AD P x)
    (hD6 : SatisfiesSphericalQuasiConcavityNonUniv AD) :
    SatisfiesSphericalMonotonicity AD := by
  intro P _ μ hμ x hx α hα
  let R : Set (Metric.sphere (0 : E) 1) := {y | AD P x ≤ AD P y}
  by_cases hR : R = Set.univ
  · have : geodesicLerp μ x hx hα ∈ R := by rw [hR]; exact Set.mem_univ _
    exact this
  · have hconv : Convex ℝ (Metric.posRadialCone (Subtype.val '' R)) :=
      Metric.isSphericalConvex_iff.1 (hD6 P (AD P x) (hnonneg P x) hR)
    have hw_cone : (μ : E) + α • ((x : E) - (μ : E)) ∈
        Metric.posRadialCone (Subtype.val '' R) := by
      have heq : (1 - α) • (μ : E) + α • (x : E) = (μ : E) + α • ((x : E) - (μ : E)) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← heq]
      exact hconv (Metric.subset_posRadialCone _ ⟨μ, hμ x, rfl⟩)
        (Metric.subset_posRadialCone _ ⟨x, show AD P x ≤ AD P x from le_rfl, rfl⟩)
        (sub_nonneg.2 hα.2) hα.1 (by ring)
    have hpos : 0 < ‖(μ : E) + α • ((x : E) - (μ : E))‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (geodesicLerp_denom_ne_zero μ x hx hα))
    obtain ⟨a, haR, s, hs, heq_w⟩ := Metric.mem_posRadialCone.1 hw_cone
    refine Metric.coe_mem_posRadialCone_iff.1 (Metric.mem_posRadialCone.2 ⟨a, haR,
      ‖(μ : E) + α • ((x : E) - (μ : E))‖⁻¹ * s, mul_pos hpos hs, ?_⟩)
    rw [coe_geodesicLerp, heq_w, smul_smul]

end DepthDesiderataNormed

section DepthDesiderataInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Desideratum `(D₁)`: **rotational invariance** of a directional depth function `AD` under all
linear isometries `O : E ≃ₗᵢ[ℝ] E`. -/
def SatisfiesRotationalInvariance
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (O : E ≃ₗᵢ[ℝ] E) (x : Metric.sphere (0 : E) 1),
    AD P x = AD (P.map O.unitSphereEquiv) (O.unitSphereEquiv x)

theorem satisfiesRotationalInvariance_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesRotationalInvariance AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (O : E ≃ₗᵢ[ℝ] E) (x : Metric.sphere (0 : E) 1),
        AD P x = AD (P.map O.unitSphereEquiv) (O.unitSphereEquiv x)) := (rfl)

@[simp, grind =]
theorem satisfiesRotationalInvariance_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesRotationalInvariance AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (O : E ≃ₗᵢ[ℝ] E) (x : Metric.sphere (0 : E) 1),
        AD P x = AD (P.map O.unitSphereEquiv) (O.unitSphereEquiv x) := Iff.rfl

/-- Desideratum `(D₂)`: **maximality at the center** of rotational symmetry, guarding `⨆` with
`BddAbove`. -/
def SatisfiesSphericalMaximality
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (μ : Metric.sphere (0 : E) 1),
    ProbabilityTheory.IsRotSymmetricSphereMeasure P μ →
      BddAbove (Set.range (AD P)) ∧ max (AD P μ) (AD P (-μ)) = ⨆ x, AD P x

theorem satisfiesSphericalMaximality_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesSphericalMaximality AD =
      (∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        ProbabilityTheory.IsRotSymmetricSphereMeasure P μ →
          BddAbove (Set.range (AD P)) ∧ max (AD P μ) (AD P (-μ)) = ⨆ x, AD P x) := (rfl)

@[simp, grind =]
theorem satisfiesSphericalMaximality_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalMaximality AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        ProbabilityTheory.IsRotSymmetricSphereMeasure P μ →
          BddAbove (Set.range (AD P)) ∧ max (AD P μ) (AD P (-μ)) = ⨆ x, AD P x := Iff.rfl

/-- Pointwise characterization of spherical maximality `(D₂)` free of `ciSup`. -/
theorem satisfiesSphericalMaximality_iff_forall_le
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesSphericalMaximality AD ↔
      ∀ (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
        (μ : Metric.sphere (0 : E) 1),
        ProbabilityTheory.IsRotSymmetricSphereMeasure P μ →
          ∀ x : Metric.sphere (0 : E) 1, AD P x ≤ max (AD P μ) (AD P (-μ)) := by
  refine ⟨fun h P _ μ hrot x ↦ ?_, fun h P _ μ hrot ↦ ?_⟩
  · obtain ⟨hbdd, heq⟩ := h P μ hrot; exact heq ▸ le_ciSup hbdd x
  · have : Nonempty (Metric.sphere (0 : E) 1) := ⟨μ⟩
    have hbdd : BddAbove (Set.range (AD P)) :=
      ⟨max (AD P μ) (AD P (-μ)), Set.forall_mem_range.2 (h P μ hrot)⟩
    exact ⟨hbdd, le_antisymm (max_le (le_ciSup hbdd μ) (le_ciSup hbdd (-μ)))
      (ciSup_le (h P μ hrot))⟩

/-- Desideratum `(D₇)` (closed-cap non-rigidity): some probability measure `P` has a positive
level `α > 0` whose central region is not a closed spherical cap. -/
def SatisfiesNonRigidity
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
    0 < α ∧ ¬ IsClosedSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}

theorem satisfiesNonRigidity_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesNonRigidity AD =
      (∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
        0 < α ∧ ¬ IsClosedSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}) := (rfl)

@[simp, grind =]
theorem satisfiesNonRigidity_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesNonRigidity AD ↔
      ∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
        0 < α ∧ ¬ IsClosedSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} := Iff.rfl

/-- Strong desideratum `(D₇)`: some probability measure `P` has a positive level `α > 0` whose
central region is neither a closed nor an open spherical cap. -/
def SatisfiesStrongNonRigidity
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) : Prop :=
  ∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
    0 < α ∧ ¬ IsSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}

theorem satisfiesStrongNonRigidity_def
    (AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ) :
    SatisfiesStrongNonRigidity AD =
      (∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
        0 < α ∧ ¬ IsSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x}) := (rfl)

@[simp, grind =]
theorem satisfiesStrongNonRigidity_iff
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ} :
    SatisfiesStrongNonRigidity AD ↔
      ∃ (P : Measure (Metric.sphere (0 : E) 1)), IsProbabilityMeasure P ∧ ∃ α : ℝ,
        0 < α ∧ ¬ IsSphericalCap {x : Metric.sphere (0 : E) 1 | α ≤ AD P x} := Iff.rfl

theorem SatisfiesStrongNonRigidity.satisfiesNonRigidity
    {AD : Measure (Metric.sphere (0 : E) 1) → Metric.sphere (0 : E) 1 → ℝ}
    (h : SatisfiesStrongNonRigidity AD) : SatisfiesNonRigidity AD := by
  obtain ⟨P, hP, α, hα, hnot⟩ := h
  exact ⟨P, hP, α, hα, fun hcap ↦ hnot hcap.isSphericalCap⟩

end DepthDesiderataInner

end Desiderata

/-! ### 2. Rotational and Linear Invariance (`\label{theorem: rotational}`, Eq. (10)) -/

section RotationalInvariance

/-- Angular halfspace depth satisfies rotational invariance `(D₁)`. -/
theorem angularHalfspaceDepth_satisfiesRotationalInvariance {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    SatisfiesRotationalInvariance
      (ProbabilityTheory.angularHalfspaceDepth (E := E)) := fun P _ O x ↦
  (ProbabilityTheory.angularHalfspaceDepth_map_unitSphereEquiv P O x).symm

/-- Angular halfspace depth is invariant under every nonsingular continuous linear automorphism
projected radially back onto the unit sphere. -/
theorem angularHalfspaceDepth_small_linear_invariance {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) (A : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    ProbabilityTheory.angularHalfspaceDepth P x =
      ProbabilityTheory.angularHalfspaceDepth
        (P.map (ProbabilityTheory.radialLinearEquiv A))
        (ProbabilityTheory.radialLinearEquiv A x) :=
  (ProbabilityTheory.angularHalfspaceDepth_map_radialLinearEquiv P A x).symm

end RotationalInvariance

/-! ### 3. Joint Semicontinuity, Smooth Continuity, and Non-Attainment -/

section SemicontinuityAndContinuity

section HemisphereProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma exists_closedSphericalCap_measureReal_lt_of_prob
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    (u₀ : Metric.sphere (0 : E) 1) {b : ℝ}
    (hb : P.real (Metric.closedHemisphere (u₀ : E)) < b) :
    ∃ δ : ℝ, 0 < δ ∧ P.real (Metric.closedSphericalCap (u₀ : E) (-δ)) < b := by
  let s : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun n ↦ Metric.closedSphericalCap (u₀ : E) (-(1 / ((n : ℝ) + 1)))
  have hs_anti : Antitone s :=
    fun _ _ hmn ↦ Metric.closedSphericalCap_anti (u₀ : E) (by gcongr)
  have hs_inter : (⋂ n : ℕ, s n) = Metric.closedHemisphere (u₀ : E) := by
    ext y
    simp only [s, Set.mem_iInter, Metric.mem_closedSphericalCap, Metric.mem_closedHemisphere]
    refine ⟨fun hy ↦ le_of_tendsto_of_tendsto ?_ (tendsto_const_nhds (f := atTop))
        (Eventually.of_forall hy), fun hy n ↦ le_trans (neg_nonpos.2 (by positivity)) hy⟩
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg
  have htend : Tendsto (fun n ↦ P.real (s n)) atTop
      (𝓝 (P.real (Metric.closedHemisphere (u₀ : E)))) := by
    rw [← hs_inter]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (Metric.isClosed_closedSphericalCap _ _).measurableSet.nullMeasurableSet)
        hs_anti ⟨0, measure_ne_top P _⟩)
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hb)).exists
  exact ⟨1 / ((N : ℝ) + 1), by positivity, hN⟩

/-- The hemisphere probability map `(P, u) ↦ P.real (Metric.closedHemisphere u)` is jointly
upper semicontinuous on `ProbabilityMeasure (Metric.sphere (0 : E) 1) × Metric.sphere (0 : E) 1`.
-/
theorem upperSemicontinuous_hemisphere_prob :
    UpperSemicontinuous (fun p :
        ProbabilityMeasure (Metric.sphere (0 : E) 1) × Metric.sphere (0 : E) 1 ↦
      (p.1 : Measure (Metric.sphere (0 : E) 1)).real (Metric.closedHemisphere (p.2 : E))) := by
  intro ⟨P₀, u₀⟩ b hb
  let ε : ℝ := (b - (P₀ : Measure _).real (Metric.closedHemisphere (u₀ : E))) / 2
  obtain ⟨δ, hδ_pos, hcap⟩ := exists_closedSphericalCap_measureReal_lt_of_prob
    (P₀ : Measure _) u₀ (b := (P₀ : Measure _).real (Metric.closedHemisphere (u₀ : E)) + ε)
    (lt_add_of_pos_right _ (half_pos (sub_pos.2 hb)))
  let gFun : Metric.sphere (0 : E) 1 → ℝ :=
    fun y ↦ max 0 (min 1 (2 * ⟪(y : E), (u₀ : E)⟫ / δ + 2))
  have hg_cont : Continuous gFun :=
    continuous_const.max (continuous_const.min
      (((continuous_const.mul ((continuous_subtype_val.inner continuous_const))).div_const δ).add
        continuous_const))
  have hg_range : ∀ y, gFun y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g : Metric.sphere (0 : E) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gFun, hg_cont⟩ 1 fun y z ↦ by
      rw [Real.dist_eq, abs_le]
      change -1 ≤ gFun y - gFun z ∧ gFun y - gFun z ≤ 1
      exact ⟨by linarith [(hg_range y).1, (hg_range z).2],
        by linarith [(hg_range y).2, (hg_range z).1]⟩
  have hg_le_cap : ∀ y, g y ≤
      (Metric.closedSphericalCap (u₀ : E) (-δ)).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    change gFun y ≤ _
    by_cases hy : y ∈ Metric.closedSphericalCap (u₀ : E) (-δ)
    · rw [Set.indicator_of_mem hy]; exact (hg_range y).2
    · rw [Set.indicator_of_notMem hy]; rw [Metric.mem_closedSphericalCap, not_le] at hy
      have hlt : 2 * ⟪(y : E), (u₀ : E)⟫ < -2 * δ := by linarith
      have hdiv := div_lt_div_of_pos_right hlt hδ_pos
      rw [show (-2 * δ) / δ = -2 from by field_simp] at hdiv
      exact max_le le_rfl (le_trans (min_le_right _ _) (by linarith))
  have hP₀_prob : IsProbabilityMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)) := P₀.prop
  have hint_P₀ : ∫ y, g y ∂(P₀ : Measure _) < b := by
    have h1 : ∫ y, g y ∂(P₀ : Measure _) ≤
        ∫ y, (Metric.closedSphericalCap (u₀ : E) (-δ)).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(P₀ : Measure _) :=
      integral_mono (g.integrable (μ := (P₀ : Measure _))) ((integrable_const (1 : ℝ)).indicator
        (Metric.isClosed_closedSphericalCap _ _).measurableSet) hg_le_cap
    rw [MeasureTheory.integral_indicator_const (1 : ℝ)
      (Metric.isClosed_closedSphericalCap _ _).measurableSet, smul_eq_mul, mul_one] at h1
    linarith [show (P₀ : Measure _).real (Metric.closedHemisphere (u₀ : E)) + ε < b by
      dsimp only [ε]; linarith]
  have hP_ev : ∀ᶠ P : ProbabilityMeasure (Metric.sphere (0 : E) 1) in 𝓝 P₀,
      ∫ y, g y ∂(P : Measure _) < b :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto P₀
      (Iio_mem_nhds hint_P₀)
  rw [nhds_prod_eq]
  filter_upwards [hP_ev.prod_mk (Metric.ball_mem_nhds u₀ (half_pos hδ_pos))] with ⟨P, u⟩
    ⟨hP_lt, hu_ball⟩
  have hP_prob : IsProbabilityMeasure (P : Measure (Metric.sphere (0 : E) 1)) := P.prop
  have h_ind_le : ∀ y,
      (Metric.closedHemisphere (u : E)).indicator (fun _ ↦ (1 : ℝ)) y ≤ g y := fun y ↦ by
    change _ ≤ gFun y
    by_cases hy : y ∈ Metric.closedHemisphere (u : E)
    · rw [Set.indicator_of_mem hy]
      have hdist : ‖(u₀ : E) - (u : E)‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_comm, Subtype.dist_eq, dist_eq_norm] using hu_ball
      have hcs : |⟪(y : E), (u₀ : E) - (u : E)⟫| ≤ ‖(u₀ : E) - (u : E)‖ := by
        simpa [norm_eq_of_mem_sphere y] using abs_real_inner_le_norm (y : E) ((u₀ : E) - (u : E))
      have hsub : ⟪(y : E), (u₀ : E)⟫ = ⟪(y : E), (u : E)⟫ + ⟪(y : E), (u₀ : E) - (u : E)⟫ := by
        rw [inner_sub_right]; ring
      have h2 : -δ ≤ 2 * ⟪(y : E), (u₀ : E)⟫ := by
        linarith [Metric.mem_closedHemisphere.1 hy, (abs_le.1 hcs).1]
      have hdiv := div_le_div_of_nonneg_right h2 hδ_pos.le
      rw [show (-δ) / δ = -1 from by field_simp] at hdiv
      exact le_trans (le_min le_rfl (by linarith)) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hy]; exact (hg_range y).1
  have hmono : ∫ y, (Metric.closedHemisphere (u : E)).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(P : Measure _) ≤ ∫ y, g y ∂(P : Measure _) :=
    integral_mono
      ((integrable_const (1 : ℝ)).indicator (Metric.isClosed_closedHemisphere _).measurableSet)
      (g.integrable (μ := (P : Measure _))) h_ind_le
  rw [MeasureTheory.integral_indicator_const (1 : ℝ)
    (Metric.isClosed_closedHemisphere _).measurableSet, smul_eq_mul, mul_one] at hmono
  exact lt_of_le_of_lt hmono hP_lt

private lemma probReal_closedHemisphere_neg_add_openHemisphere
    (P : ProbabilityMeasure (Metric.sphere (0 : E) 1)) (u : Metric.sphere (0 : E) 1) :
    (P : Measure (Metric.sphere (0 : E) 1)).real
        (Metric.closedHemisphere ((-u : Metric.sphere (0 : E) 1) : E)) +
      (P : Measure (Metric.sphere (0 : E) 1)).real (Metric.openHemisphere (u : E)) = 1 := by
  have hcompl : (Metric.closedHemisphere ((-u : Metric.sphere (0 : E) 1) : E))ᶜ =
      Metric.openHemisphere (u : E) := by
    rw [Metric.closedHemisphere_def, Metric.openHemisphere_def, coe_neg_sphere,
      Metric.compl_closedSphericalCap, neg_neg, neg_zero]
  have hmeas : MeasurableSet (Metric.closedHemisphere ((-u : Metric.sphere (0 : E) 1) : E)) :=
    (Metric.isClosed_closedHemisphere _).measurableSet
  rw [← hcompl, ← measureReal_union disjoint_compl_right hmeas.compl,
    Set.union_compl_self, probReal_univ]

/-- At any smooth sphere measure `P₀`, `(P, u) ↦ P.real (Metric.closedHemisphere u)` is
jointly continuous at `(P₀, u₀)`. -/
theorem continuousAt_hemisphere_prob_of_isSmooth
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : ProbabilityTheory.IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    (u₀ : Metric.sphere (0 : E) 1) :
    ContinuousAt (fun p :
        ProbabilityMeasure (Metric.sphere (0 : E) 1) × Metric.sphere (0 : E) 1 ↦
      (p.1 : Measure (Metric.sphere (0 : E) 1)).real (Metric.closedHemisphere (p.2 : E)))
      (P₀, u₀) := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨?_, upperSemicontinuous_hemisphere_prob _⟩
  intro b hb
  let f : ProbabilityMeasure (Metric.sphere (0 : E) 1) × Metric.sphere (0 : E) 1 → ℝ :=
    fun p ↦ (p.1 : Measure _).real (Metric.closedHemisphere (p.2 : E))
  have hdual : ∀ (P : ProbabilityMeasure (Metric.sphere (0 : E) 1))
      (u : Metric.sphere (0 : E) 1), 1 - f (P, -u) ≤ f (P, u) := fun P u ↦ by
    have hsub := measureReal_mono (μ := (P : Measure _))
      (Metric.openSphericalCap_subset_closedSphericalCap (u : E) 0)
    rw [← Metric.openHemisphere_def, ← Metric.closedHemisphere_def] at hsub
    have hsum := probReal_closedHemisphere_neg_add_openHemisphere P u
    change 1 - (P : Measure _).real (Metric.closedHemisphere ((-u : Metric.sphere (0 : E) 1) : E)) ≤
      (P : Measure _).real (Metric.closedHemisphere (u : E))
    linarith
  have hP₀_eq : 1 - f (P₀, -u₀) = f (P₀, u₀) := by
    have hsum := probReal_closedHemisphere_neg_add_openHemisphere P₀ u₀
    have hsm := hP₀.measureReal_closedHemisphere_eq_openHemisphere u₀
    change 1 - (P₀ : Measure _).real
        (Metric.closedHemisphere ((-u₀ : Metric.sphere (0 : E) 1) : E)) =
      (P₀ : Measure _).real (Metric.closedHemisphere (u₀ : E))
    linarith
  have hflip_cont : Continuous (fun p :
      ProbabilityMeasure (Metric.sphere (0 : E) 1) × Metric.sphere (0 : E) 1 ↦
      (p.1, -p.2)) :=
    continuous_fst.prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).neg) _)
  have hev : ∀ᶠ p in 𝓝 (P₀, u₀), f (p.1, -p.2) < 1 - b :=
    (hflip_cont.continuousAt (x := (P₀, u₀))).tendsto.eventually
      (upperSemicontinuous_hemisphere_prob (P₀, -u₀) (1 - b) (by linarith))
  exact hev.mono fun p hp ↦ by linarith [hdual p.1 p.2]

end HemisphereProbability

section DepthContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The admissible-normal correspondence `x ↦ {u | x ∈ Metric.closedHemisphere u}` on
`Metric.sphere (0 : E) 1` is a continuous correspondence with nonempty compact fibers. -/
theorem isContinuousCorrespondence_closedHemisphere :
    MeasureTheory.IsContinuousCorrespondence
      (fun x : Metric.sphere (0 : E) 1 ↦
        {u : Metric.sphere (0 : E) 1 | x ∈ Metric.closedHemisphere (u : E)}) := by
  let S := Metric.sphere (0 : E) 1
  let Γ : S → Set S := fun x ↦ {u : S | x ∈ Metric.closedHemisphere (u : E)}
  have hΓ_eq : ∀ x : S, Γ x = Metric.closedHemisphere (x : E) := fun x ↦ by
    ext u
    change x ∈ Metric.closedHemisphere (u : E) ↔ u ∈ Metric.closedHemisphere (x : E)
    rw [Metric.mem_closedHemisphere, Metric.mem_closedHemisphere, real_inner_comm]
  refine MeasureTheory.isContinuousCorrespondence_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · intro x; exact ⟨x, Metric.mem_closedHemisphere.2 real_inner_self_nonneg⟩
  · intro x; change IsCompact (Γ x); rw [hΓ_eq x, Metric.closedHemisphere_def]
    exact Metric.isCompact_closedSphericalCap (x : E) 0
  · intro x₀
    have hcomp : IsCompact (Set.univ : Set S) :=
      isCompact_iff_isCompact_univ.1 (isCompact_sphere (0 : E) 1)
    refine UpperHemicontinuousAt.of_sequences hcomp.isSeqCompact (Eventually.of_forall fun _ ↦
      Set.subset_univ _) fun x hx u hu u₀ hu₀ ↦ ?_
    have hinner : Tendsto (fun n ↦ ⟪(x n : E), (u n : E)⟫) atTop (𝓝 ⟪(x₀ : E), (u₀ : E)⟫) :=
      (continuous_subtype_val.tendsto x₀ |>.comp hx).inner
        (continuous_subtype_val.tendsto u₀ |>.comp hu₀)
    exact Metric.mem_closedHemisphere.2 (le_of_tendsto_of_tendsto tendsto_const_nhds hinner
      (Eventually.of_forall fun n ↦ Metric.mem_closedHemisphere.1 (hu n)))
  · intro x₀; change LowerHemicontinuousAt Γ x₀; rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨u₀, hu₀Γ, hu₀U⟩
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let w : ℕ → E := fun n ↦ (u₀ : E) + t n • (x₀ : E)
    have hw_norm_ge : ∀ n : ℕ, 1 ≤ ‖w n‖ := fun n ↦ by
      have hsq : 1 ≤ ‖w n‖ ^ 2 := by
        have h0 : 0 ≤ ⟪(u₀ : E), (x₀ : E)⟫ := by
          rw [real_inner_comm]; exact Metric.mem_closedHemisphere.1 hu₀Γ
        have ht : 0 < t n := by dsimp only [t]; positivity
        dsimp only [w]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
          norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere x₀]
        nlinarith [sq_nonneg (t n)]
      nlinarith [norm_nonneg (w n)]
    have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n h0 ↦ by
      have := hw_norm_ge n; rw [h0, norm_zero] at this; linarith
    let u : ℕ → S := fun n ↦ unitNormalize (w n) (hw_ne n)
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hw_lim : Tendsto w atTop (𝓝 (u₀ : E)) := by
      have h1 : Tendsto (fun n ↦ (u₀ : E) + t n • (x₀ : E)) atTop
          (𝓝 ((u₀ : E) + (0 : ℝ) • (x₀ : E))) :=
        tendsto_const_nhds.add (ht_lim.smul tendsto_const_nhds)
      simpa [w] using h1
    have hu_lim : Tendsto u atTop (𝓝 u₀) := by
      refine tendsto_subtype_rng.2 ?_
      have hnorm_lim : Tendsto (fun n ↦ ‖w n‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa [norm_eq_of_mem_sphere u₀] using (hw_lim.norm.inv₀ (by
          rw [norm_eq_of_mem_sphere u₀]; exact one_ne_zero))
      simpa [u] using hnorm_lim.smul hw_lim
    obtain ⟨n, hnU⟩ := (hu_lim.eventually (hU.mem_nhds hu₀U)).exists
    have hpos_inner : 0 < ⟪(x₀ : E), (u n : E)⟫ := by
      have h0 : 0 ≤ ⟪(x₀ : E), (u₀ : E)⟫ := Metric.mem_closedHemisphere.1 hu₀Γ
      have ht : 0 < t n := by dsimp only [t]; positivity
      have hwn : 0 < ‖w n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw_ne n))
      have h1 : ⟪(x₀ : E), (x₀ : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow]
      rw [show (u n : E) = ‖w n‖⁻¹ • ((u₀ : E) + t n • (x₀ : E)) from rfl,
        real_inner_smul_right, inner_add_right, real_inner_smul_right, h1, mul_one]
      exact mul_pos hwn (add_pos_of_nonneg_of_pos h0 ht)
    have hopen : ∀ᶠ x : S in 𝓝 x₀, 0 < ⟪(x : E), (u n : E)⟫ :=
      ((continuous_subtype_val.inner continuous_const).tendsto x₀) (Ioi_mem_nhds hpos_inner)
    exact hopen.mono fun x hx ↦ ⟨u n, Metric.mem_closedHemisphere.2 hx.le, hnU⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma angularHalfspaceDepth_eq_sInf_image (P : Measure (Metric.sphere (0 : E) 1))
    (x : Metric.sphere (0 : E) 1) :
    ProbabilityTheory.angularHalfspaceDepth P x =
      sInf ((fun u : Metric.sphere (0 : E) 1 ↦ P.real (Metric.closedHemisphere (u : E))) ''
        {u : Metric.sphere (0 : E) 1 | x ∈ Metric.closedHemisphere (u : E)}) := by
  rw [ProbabilityTheory.angularHalfspaceDepth_def, iInf]
  congr 1; ext r
  simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq, exists_prop]

/-- Joint upper semicontinuity of angular halfspace depth on `S × ProbabilityMeasure S`. -/
theorem upperSemicontinuous_angularHalfspaceDepth_prod :
    UpperSemicontinuous (fun p :
        Metric.sphere (0 : E) 1 × ProbabilityMeasure (Metric.sphere (0 : E) 1) ↦
      ProbabilityTheory.angularHalfspaceDepth (p.2 : Measure (Metric.sphere (0 : E) 1)) p.1) := by
  let S := Metric.sphere (0 : E) 1
  let Γ : S × ProbabilityMeasure S → Set S :=
    fun p ↦ {u : S | p.1 ∈ Metric.closedHemisphere (u : E)}
  let F : S × ProbabilityMeasure S → S → ℝ :=
    fun p u ↦ (p.2 : Measure S).real (Metric.closedHemisphere (u : E))
  have heq : (fun p : S × ProbabilityMeasure S ↦
      ProbabilityTheory.angularHalfspaceDepth (p.2 : Measure S) p.1) =
      fun p ↦ sInf (F p '' Γ p) :=
    funext fun p ↦ angularHalfspaceDepth_eq_sInf_image (p.2 : Measure S) p.1
  rw [heq]
  have hΓ := isContinuousCorrespondence_closedHemisphere (E := E)
  have hΓ_lhc : LowerHemicontinuous Γ := hΓ.lowerHemicontinuous.comp continuous_fst
  let proj : (S × ProbabilityMeasure S) × S → ProbabilityMeasure S × S := fun q ↦ (q.1.2, q.2)
  have hproj : Continuous proj := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hF_usc : UpperSemicontinuous (Function.uncurry F) := fun q b hb ↦
    hproj.continuousAt.tendsto.eventually (upperSemicontinuous_hemisphere_prob (proj q) b hb)
  exact Topology.upperSemicontinuous_sInf_image_of_lowerHemicontinuous
    (fun p ↦ hΓ.nonempty p.1)
    (fun p ↦ ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg⟩) hΓ_lhc hF_usc

/-- Joint continuity of angular halfspace depth at `(x₀, P₀)` whenever `P₀` is smooth. -/
theorem continuousAt_angularHalfspaceDepth_prod_of_isSmooth
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : ProbabilityTheory.IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    (x₀ : Metric.sphere (0 : E) 1) :
    ContinuousAt (fun p :
        Metric.sphere (0 : E) 1 × ProbabilityMeasure (Metric.sphere (0 : E) 1) ↦
      ProbabilityTheory.angularHalfspaceDepth (p.2 : Measure (Metric.sphere (0 : E) 1)) p.1)
      (x₀, P₀) := by
  let S := Metric.sphere (0 : E) 1
  let Γ : S × ProbabilityMeasure S → Set S :=
    fun p ↦ {u : S | p.1 ∈ Metric.closedHemisphere (u : E)}
  let F : S × ProbabilityMeasure S → S → ℝ :=
    fun p u ↦ (p.2 : Measure S).real (Metric.closedHemisphere (u : E))
  have heq : (fun p : S × ProbabilityMeasure S ↦
      ProbabilityTheory.angularHalfspaceDepth (p.2 : Measure S) p.1) =
      fun p ↦ sInf (F p '' Γ p) :=
    funext fun p ↦ angularHalfspaceDepth_eq_sInf_image (p.2 : Measure S) p.1
  rw [heq]
  have hΓ := isContinuousCorrespondence_closedHemisphere (E := E)
  have hΓ_prod : MeasureTheory.IsContinuousCorrespondence Γ :=
    MeasureTheory.isContinuousCorrespondence_iff.2 ⟨fun p ↦ hΓ.nonempty p.1,
      fun p ↦ hΓ.isCompact p.1, hΓ.upperHemicontinuous.comp continuous_fst,
      hΓ.lowerHemicontinuous.comp continuous_fst⟩
  let proj : (S × ProbabilityMeasure S) × S → ProbabilityMeasure S × S := fun q ↦ (q.1.2, q.2)
  have hproj : Continuous proj := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hF_usc : UpperSemicontinuous (Function.uncurry F) := fun q b hb ↦
    hproj.continuousAt.tendsto.eventually (upperSemicontinuous_hemisphere_prob (proj q) b hb)
  have hF_cont : ∀ u ∈ Γ (x₀, P₀), ContinuousAt (Function.uncurry F) ((x₀, P₀), u) :=
    fun u _ ↦ (continuousAt_hemisphere_prob_of_isSmooth hP₀ u).comp_of_eq
      hproj.continuousAt rfl
  exact Topology.continuousAt_sInf_image_of_isContinuousCorrespondence hΓ_prod
    (fun p ↦ ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg⟩) hF_usc hF_cont

/-- Sequential `limsup` upper semicontinuity inequality for angular halfspace depth under joint
convergence `x n → x₀` and `P n → P₀`. -/
theorem limsup_angularHalfspaceDepth_le_of_tendsto
    {x : ℕ → Metric.sphere (0 : E) 1} {x₀ : Metric.sphere (0 : E) 1}
    {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hx : Tendsto x atTop (𝓝 x₀)) (hP : Tendsto P atTop (𝓝 P₀)) :
    limsup (fun n ↦
        ProbabilityTheory.angularHalfspaceDepth (P n : Measure (Metric.sphere (0 : E) 1)) (x n))
      atTop ≤
      ProbabilityTheory.angularHalfspaceDepth (P₀ : Measure (Metric.sphere (0 : E) 1)) x₀ := by
  have husc := upperSemicontinuous_angularHalfspaceDepth_prod (E := E) (x₀, P₀)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦
      ProbabilityTheory.angularHalfspaceDepth (P n : Measure _) (x n)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun n ↦
      ProbabilityTheory.angularHalfspaceDepth_nonneg (P n : Measure _) (x n)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦
      ProbabilityTheory.angularHalfspaceDepth (P n : Measure _) (x n)) :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦
      ProbabilityTheory.angularHalfspaceDepth_le_one (P n : Measure _) (x n)⟩
  exact (Filter.limsup_le_iff hcob hbdd).2 fun y hy ↦
    (hx.prodMk_nhds hP).eventually (husc y hy)

/-- Angular halfspace depth satisfies upper semicontinuity `(D₅)`. -/
theorem angularHalfspaceDepth_satisfiesSphericalUSC :
    SatisfiesSphericalUSC (ProbabilityTheory.angularHalfspaceDepth (E := E)) := by
  intro P _
  let P₀ := P.toProbabilityMeasure
  have heq : ProbabilityTheory.angularHalfspaceDepth P = fun x ↦
      ProbabilityTheory.angularHalfspaceDepth (P₀ : Measure (Metric.sphere (0 : E) 1)) x := by
    ext x; simp [P₀]
  rw [heq]
  intro x b hb
  exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
    (upperSemicontinuous_angularHalfspaceDepth_prod (E := E) (x, P₀) b hb)

/-- Sequential continuity of angular halfspace depth at smooth distributions: if `P₀` is smooth,
`x n → x₀`, and `P n → P₀`, then `angularHalfspaceDepth (P n) (x n) → angularHalfspaceDepth P₀ x₀`.
-/
theorem tendsto_angularHalfspaceDepth_of_isSmooth
    {x : ℕ → Metric.sphere (0 : E) 1} {x₀ : Metric.sphere (0 : E) 1}
    {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : ProbabilityTheory.IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    (hx : Tendsto x atTop (𝓝 x₀)) (hP : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun n ↦
        ProbabilityTheory.angularHalfspaceDepth (P n : Measure (Metric.sphere (0 : E) 1)) (x n))
      atTop
      (𝓝 (ProbabilityTheory.angularHalfspaceDepth
        (P₀ : Measure (Metric.sphere (0 : E) 1)) x₀)) := by
  have hcont : ContinuousAt (fun p :
      Metric.sphere (0 : E) 1 × ProbabilityMeasure (Metric.sphere (0 : E) 1) ↦
      ProbabilityTheory.angularHalfspaceDepth (p.2 : Measure (Metric.sphere (0 : E) 1)) p.1)
      (x₀, P₀) := continuousAt_angularHalfspaceDepth_prod_of_isSmooth hP₀ x₀
  exact hcont.tendsto.comp (hx.prodMk_nhds hP)

end DepthContinuity

section NonAttainmentRemark

/-- The `i`-th standard basis vector on the unit circle `S¹ ⊂ ℝ²`. -/
noncomputable def unitVecFin2 (i : Fin 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

theorem unitVecFin2_def (i : Fin 2) :
    unitVecFin2 i = ⟨EuclideanSpace.single i 1, by simp⟩ := (rfl)

/-- Mixture distribution on `S¹` (`EuclideanSpace ℝ (Fin 2)`) combining the uniform distribution
conditioned on the open upper semicircle `{x | 0 < ⟪x, e₂⟫}` and a point mass at `(-1, 0)` with
equal weights `1 / 2`. -/
noncomputable def nonAttainmentMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) •
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).restrict
      (Metric.openHemisphere (unitVecFin2 1 : EuclideanSpace ℝ (Fin 2)))) +
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-unitVecFin2 0)

theorem nonAttainmentMeasure_def :
    nonAttainmentMeasure =
      (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) •
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).restrict
          (Metric.openHemisphere (unitVecFin2 1 : EuclideanSpace ℝ (Fin 2)))) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-unitVecFin2 0) := (rfl)

private lemma nonAttainmentMeasure_apply {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hs : MeasurableSet s) :
    nonAttainmentMeasure s =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        (s ∩ Metric.openHemisphere (unitVecFin2 1 : EuclideanSpace ℝ (Fin 2))) +
      (2⁻¹ : ℝ≥0∞) * (Measure.dirac (-unitVecFin2 0) s) := by
  rw [nonAttainmentMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, Measure.restrict_apply hs]

private lemma uniformSphereMeasure_openHemisphere_eq_half :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      (Metric.openHemisphere (unitVecFin2 1 : EuclideanSpace ℝ (Fin 2))) = 2⁻¹ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let μ₀ := TauCeti.Probability.uniformSphereMeasure E₂
  let e₂ : Metric.sphere (0 : E₂) 1 := unitVecFin2 1
  have h1 : 1 / 2 ≤ μ₀.real (Metric.closedHemisphere (e₂ : E₂)) := by
    rw [← ProbabilityTheory.angularHalfspaceDepth_uniformSphereMeasure e₂]
    exact ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere μ₀
      (Metric.mem_closedHemisphere.2 real_inner_self_nonneg)
  have h2 : 1 / 2 ≤
      μ₀.real (Metric.closedHemisphere ((-e₂ : Metric.sphere (0 : E₂) 1) : E₂)) := by
    rw [← ProbabilityTheory.angularHalfspaceDepth_uniformSphereMeasure (-e₂)]
    exact ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere μ₀
      (Metric.mem_closedHemisphere.2 real_inner_self_nonneg)
  have hsm := (ProbabilityTheory.isSmoothSphereMeasure_uniformSphereMeasure
    (E := E₂)).measureReal_closedHemisphere_eq_openHemisphere e₂
  have hcompl : (Metric.closedHemisphere ((-e₂ : Metric.sphere (0 : E₂) 1) : E₂))ᶜ =
      Metric.openHemisphere (e₂ : E₂) := by
    rw [Metric.closedHemisphere_def, Metric.openHemisphere_def, coe_neg_sphere,
      Metric.compl_closedSphericalCap, neg_neg, neg_zero]
  have hsum : μ₀.real (Metric.closedHemisphere ((-e₂ : Metric.sphere (0 : E₂) 1) : E₂)) +
      μ₀.real (Metric.openHemisphere (e₂ : E₂)) = 1 := by
    have hm :=
      (Metric.isClosed_closedHemisphere ((-e₂ : Metric.sphere (0 : E₂) 1) : E₂)).measurableSet
    rw [← hcompl, ← measureReal_union disjoint_compl_right hm.compl,
      Set.union_compl_self, probReal_univ]
  have hreal : μ₀.real (Metric.openHemisphere (e₂ : E₂)) = 1 / 2 := by linarith
  have hne_top : μ₀ (Metric.openHemisphere (e₂ : E₂)) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, hreal, one_div]
  simp [ENNReal.ofReal_inv_of_pos]

/-- `nonAttainmentMeasure` is a probability measure on `S¹`. -/
theorem isProbabilityMeasure_nonAttainmentMeasure :
    IsProbabilityMeasure nonAttainmentMeasure := by
  refine ⟨?_⟩
  rw [nonAttainmentMeasure_apply MeasurableSet.univ, Set.univ_inter,
    uniformSphereMeasure_openHemisphere_eq_half,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one, ENNReal.inv_two_add_inv_two]

/-- For the non-attainment mixture measure on `S¹`, the east pole `(1, 0)` has zero angular
halfspace depth. -/
theorem angularHalfspaceDepth_nonAttainmentMeasure_east :
    ProbabilityTheory.angularHalfspaceDepth nonAttainmentMeasure (unitVecFin2 0) = 0 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := Metric.sphere (0 : E₂) 1
  let e₁ : S₁ := unitVecFin2 0; let e₂ : S₁ := unitVecFin2 1
  let μ₀ := TauCeti.Probability.uniformSphereMeasure E₂
  have horth : ⟪(e₁ : E₂), (e₂ : E₂)⟫ = 0 := by
    dsimp only [e₁, e₂, unitVecFin2]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let u : ℕ → S₁ := fun n ↦ TauCeti.greatCircle e₁ e₂ horth (-Real.pi / 2 + ε n)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lt : ∀ n : ℕ, ε n < Real.pi / 2 := fun n ↦ by
    have hge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : ε n ≤ 2⁻¹ := inv_anti₀ (by norm_num) hge
    linarith [Real.two_le_pi]
  have he₁_mem : ∀ n : ℕ, e₁ ∈ Metric.closedHemisphere (u n : E₂) := fun n ↦ by
    rw [Metric.mem_closedHemisphere, real_inner_comm, TauCeti.inner_greatCircle_left,
      show -Real.pi / 2 + ε n = -(Real.pi / 2 - ε n) by ring, Real.cos_neg,
      Real.cos_pi_div_two_sub]
    exact (Real.sin_pos_of_pos_of_lt_pi (hε_pos n)
      ((hε_lt n).trans (by linarith [Real.two_le_pi]))).le
  have hneg_e₁_not : ∀ n : ℕ, -e₁ ∉ Metric.closedHemisphere (u n : E₂) := fun n hmem ↦ by
    rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_left, real_inner_comm,
      TauCeti.inner_greatCircle_left, show -Real.pi / 2 + ε n = -(Real.pi / 2 - ε n) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub] at hmem
    have hsin := Real.sin_pos_of_pos_of_lt_pi (hε_pos n)
      ((hε_lt n).trans (by linarith [Real.two_le_pi]))
    linarith
  have hu_tend : Tendsto u atTop (𝓝 (-e₂)) := by
    have hlim : Tendsto (fun n ↦ -Real.pi / 2 + ε n) atTop (𝓝 (-Real.pi / 2 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at hlim
    have hgc_cont : Continuous (TauCeti.greatCircle e₁ e₂ horth) := by
      refine continuous_induced_rng.2 ?_
      simp_rw [Function.comp_def, TauCeti.coe_greatCircle_apply]
      exact (Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)
    have hgc_val : TauCeti.greatCircle e₁ e₂ horth (-Real.pi / 2) = -e₂ := by
      ext1
      rw [TauCeti.coe_greatCircle_apply, coe_neg_sphere,
        show -Real.pi / 2 = -(Real.pi / 2) by ring]
      simp
    have hcomp_tend : Tendsto (fun n ↦ TauCeti.greatCircle e₁ e₂ horth (-Real.pi / 2 + ε n))
        atTop (𝓝 (TauCeti.greatCircle e₁ e₂ horth (-Real.pi / 2))) :=
      (hgc_cont.tendsto (-Real.pi / 2)).comp hlim
    simpa [u, hgc_val] using hcomp_tend
  have hmass : Tendsto (fun n ↦ nonAttainmentMeasure.real (Metric.closedHemisphere (u n : E₂)))
      atTop (𝓝 0) := by
    have h_eq : ∀ n : ℕ, nonAttainmentMeasure.real (Metric.closedHemisphere (u n : E₂)) =
        μ₀.real (Metric.closedHemisphere (u n : E₂) ∩
          Metric.openHemisphere (e₂ : E₂)) := fun n ↦ by
      rw [measureReal_def,
        nonAttainmentMeasure_apply (Metric.isClosed_closedHemisphere _).measurableSet,
        Measure.dirac_apply' _ (Metric.isClosed_closedHemisphere _).measurableSet,
        Set.indicator_of_notMem (hneg_e₁_not n), mul_zero, add_zero, measureReal_def]
    simp_rw [h_eq]
    have h_int : ∀ n : ℕ,
        μ₀.real (Metric.closedHemisphere (u n : E₂) ∩ Metric.openHemisphere (e₂ : E₂)) =
        ∫ y : S₁, (Metric.closedHemisphere (u n : E₂) ∩
          Metric.openHemisphere (e₂ : E₂)).indicator (1 : S₁ → ℝ) y ∂μ₀ := fun n ↦ by
      rw [integral_indicator_one (((Metric.isClosed_closedHemisphere _).measurableSet).inter
        (Metric.isOpen_openHemisphere _).measurableSet)]
    simp_rw [h_int]
    have hlim_int : Tendsto (fun n ↦ ∫ y : S₁, (Metric.closedHemisphere (u n : E₂) ∩
        Metric.openHemisphere (e₂ : E₂)).indicator (1 : S₁ → ℝ) y ∂μ₀)
        atTop (𝓝 (∫ _y : S₁, (0 : ℝ) ∂μ₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator
          (((Metric.isClosed_closedHemisphere _).measurableSet).inter
            (Metric.isOpen_openHemisphere _).measurableSet)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all μ₀ fun y ↦ by
          by_cases hy : y ∈ Metric.closedHemisphere (u n : E₂) ∩
              Metric.openHemisphere (e₂ : E₂)
          · simp [hy]
          · simp [hy])
        (ae_of_all μ₀ fun y ↦ ?_)
      by_cases hy2 : y ∈ Metric.openHemisphere (e₂ : E₂)
      · have hy_pos : 0 < ⟪(y : E₂), (e₂ : E₂)⟫ := Metric.mem_openHemisphere.1 hy2
        have hinner_lim : Tendsto (fun n ↦ ⟪(y : E₂), (u n : E₂)⟫) atTop
            (𝓝 ⟪(y : E₂), ((-e₂ : S₁) : E₂)⟫) :=
          (continuous_const.inner continuous_subtype_val).tendsto (-e₂) |>.comp hu_tend
        have hneg_val : ⟪(y : E₂), ((-e₂ : S₁) : E₂)⟫ < 0 := by
          rw [coe_neg_sphere, inner_neg_right]; linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
          (hinner_lim.eventually (Iio_mem_nhds hneg_val))
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
        have hnot : y ∉ Metric.closedHemisphere (u n : E₂) ∩
            Metric.openHemisphere (e₂ : E₂) := fun ⟨h1, _⟩ ↦
          not_le_of_gt (hN n hn) (Metric.mem_closedHemisphere.1 h1)
        simp [hnot]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hnot : y ∉ Metric.closedHemisphere (u n : E₂) ∩
            Metric.openHemisphere (e₂ : E₂) := fun ⟨_, h2⟩ ↦ hy2 h2
        simp [hnot]
    rw [MeasureTheory.integral_zero S₁ ℝ] at hlim_int
    exact hlim_int
  refine le_antisymm ?_ (ProbabilityTheory.angularHalfspaceDepth_nonneg _ _)
  exact ge_of_tendsto'
    (f := fun n ↦ nonAttainmentMeasure.real (Metric.closedHemisphere (u n : E₂)))
    hmass fun n ↦
      ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere nonAttainmentMeasure
        (he₁_mem n)

/-- Every closed hemisphere has strictly positive `nonAttainmentMeasure` probability. -/
theorem forall_measureReal_closedHemisphere_pos_nonAttainmentMeasure
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < nonAttainmentMeasure.real (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin 2))) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := Metric.sphere (0 : E₂) 1
  let e₁ : S₁ := unitVecFin2 0; let e₂ : S₁ := unitVecFin2 1
  let μ₀ := TauCeti.Probability.uniformSphereMeasure E₂
  have hprob : IsProbabilityMeasure nonAttainmentMeasure :=
    isProbabilityMeasure_nonAttainmentMeasure
  have hne_top : nonAttainmentMeasure (Metric.closedHemisphere (u : E₂)) ≠ ⊤ :=
    measure_ne_top _ _
  suffices hpos : 0 < nonAttainmentMeasure (Metric.closedHemisphere (u : E₂)) from
    ENNReal.toReal_pos hpos.ne' hne_top
  rw [nonAttainmentMeasure_apply (Metric.isClosed_closedHemisphere _).measurableSet]
  by_cases hneg : -e₁ ∈ Metric.closedHemisphere (u : E₂)
  · rw [Measure.dirac_apply' _ (Metric.isClosed_closedHemisphere _).measurableSet,
      Set.indicator_of_mem hneg, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (by norm_num) le_add_self
  · have hu_ne : u ≠ -e₂ := fun heq ↦ hneg <| by
      subst heq
      rw [Metric.mem_closedHemisphere, coe_neg_sphere, coe_neg_sphere, inner_neg_left,
        inner_neg_right, neg_neg]
      dsimp only [e₁, e₂, unitVecFin2]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp
    have hsum_ne : (u : E₂) + (e₂ : E₂) ≠ 0 := fun h0 ↦
      hu_ne (Subtype.ext (eq_neg_of_add_eq_zero_left h0))
    let w : S₁ := unitNormalize ((u : E₂) + (e₂ : E₂)) hsum_ne
    have hsn : 0 < ‖(u : E₂) + (e₂ : E₂)‖ := norm_pos_iff.2 hsum_ne
    have hinner_u_e2_gt : -1 < ⟪(u : E₂), (e₂ : E₂)⟫ := by
      have hle := (abs_le.1 (by
        simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e₂] using
          abs_real_inner_le_norm (u : E₂) (e₂ : E₂))).1
      refine lt_of_le_of_ne hle fun heq ↦ hu_ne (Subtype.ext ?_)
      rw [coe_neg_sphere]
      have h1 : ⟪(u : E₂), -(e₂ : E₂)⟫ = 1 := by rw [inner_neg_right, ← heq]; norm_num
      exact (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere u)
        (by rw [norm_neg, norm_eq_of_mem_sphere e₂])).1 h1
    have hw_in_u : w ∈ Metric.openHemisphere (u : E₂) := by
      rw [Metric.mem_openHemisphere,
        show (w : E₂) = ‖(u : E₂) + (e₂ : E₂)‖⁻¹ • ((u : E₂) + (e₂ : E₂)) from rfl,
        real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, real_inner_comm (u : E₂) (e₂ : E₂)]
      exact mul_pos (inv_pos.2 hsn) (by linarith)
    have hw_in_e2 : w ∈ Metric.openHemisphere (e₂ : E₂) := by
      rw [Metric.mem_openHemisphere,
        show (w : E₂) = ‖(u : E₂) + (e₂ : E₂)‖⁻¹ • ((u : E₂) + (e₂ : E₂)) from rfl,
        real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere e₂]
      exact mul_pos (inv_pos.2 hsn) (by linarith)
    let U : Set S₁ := Metric.openHemisphere (u : E₂) ∩ Metric.openHemisphere (e₂ : E₂)
    have hU_open : IsOpen U :=
      (Metric.isOpen_openHemisphere _).inter (Metric.isOpen_openHemisphere _)
    have hU_pos_vol : 0 < (volume : Measure E₂).toSphere U :=
      hU_open.measure_pos _ ⟨w, hw_in_u, hw_in_e2⟩
    have hU_pos_unif : 0 < μ₀ U := by
      dsimp only [μ₀]
      rw [TauCeti.Probability.uniformSphereMeasure_def, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hU_pos_vol.ne'
    have hU_sub : U ⊆ Metric.closedHemisphere (u : E₂) ∩ Metric.openHemisphere (e₂ : E₂) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨Metric.mem_closedHemisphere.2 (Metric.mem_openHemisphere.1 h1).le, h2⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le hU_pos_unif (measure_mono hU_sub)) le_self_add

/-- Combined non-attainment witness: for `nonAttainmentMeasure` on `S¹`, `ahD` vanishes at
`e₁ = (1, 0)`, yet every closed hemisphere containing `e₁` has strictly positive mass. -/
theorem angularHalfspaceDepth_nonAttainment_witness :
    ∃ (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.angularHalfspaceDepth P x = 0 ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin 2)) →
          ProbabilityTheory.angularHalfspaceDepth P x <
            P.real (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin 2))) :=
  ⟨nonAttainmentMeasure, unitVecFin2 0, isProbabilityMeasure_nonAttainmentMeasure,
    angularHalfspaceDepth_nonAttainmentMeasure_east, fun u _ ↦
      angularHalfspaceDepth_nonAttainmentMeasure_east ▸
        forall_measureReal_closedHemisphere_pos_nonAttainmentMeasure u⟩

end NonAttainmentRemark

end SemicontinuityAndContinuity

/-! ### 4. Quasi-Concavity, Spherical Monotonicity, and Closed Hemispheres -/

section QuasiConcavityAndIntersection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Open-hemisphere intersection representation of the angular halfspace central region at level
`α`. -/
theorem angularHalfspaceRegion_eq_iInter_openHemisphere
    (P : Measure (Metric.sphere (0 : E) 1)) (α : ℝ) :
    ProbabilityTheory.angularHalfspaceRegion P α =
      ⋂ u ∈ {u : Metric.sphere (0 : E) 1 | P.real (Metric.closedHemisphere (u : E)) < α},
        Metric.openHemisphere (-u : E) :=
  ProbabilityTheory.angularHalfspaceRegion_eq_iInter_openHemisphere P α

/-- Angular halfspace depth satisfies non-universal spherical quasi-concavity `(D₆)`. -/
theorem angularHalfspaceDepth_satisfiesSphericalQuasiConcavityNonUniv :
    SatisfiesSphericalQuasiConcavityNonUniv
      (ProbabilityTheory.angularHalfspaceDepth (E := E)) := fun _ _ _ _ hne ↦
  ProbabilityTheory.isSphericalConvex_angularHalfspaceRegion_of_ne_univ hne

/-- For every level `α` strictly above the global infimum depth, the angular halfspace central
region is spherically convex. -/
theorem isSphericalConvex_angularHalfspaceRegion_of_iInf_lt
    (P : Measure (Metric.sphere (0 : E) 1)) {α : ℝ}
    (hα : (⨅ x : Metric.sphere (0 : E) 1,
      ProbabilityTheory.angularHalfspaceDepth P x) < α) :
    Metric.IsSphericalConvex (ProbabilityTheory.angularHalfspaceRegion P α) :=
  ProbabilityTheory.isSphericalConvex_angularHalfspaceRegion_of_iInf_lt P hα

/-- Angular halfspace depth satisfies spherical monotonicity along great circles `(D₃)` in every
dimension `d ≥ 1` and for every probability measure `P`. -/
theorem angularHalfspaceDepth_satisfiesSphericalMonotonicity :
    SatisfiesSphericalMonotonicity (ProbabilityTheory.angularHalfspaceDepth (E := E)) :=
  satisfiesSphericalMonotonicity_of_satisfiesSphericalQuasiConcavityNonUniv
    (fun P _ x ↦ ProbabilityTheory.angularHalfspaceDepth_nonneg P x)
    angularHalfspaceDepth_satisfiesSphericalQuasiConcavityNonUniv

/-- The intersection of all closed hemispheres whose open complement has `P.real` mass strictly
less than `α` is contained in `angularHalfspaceRegion P α`. -/
theorem iInter_closedHemisphere_subset_angularHalfspaceRegion [OpensMeasurableSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P] (α : ℝ) :
    (⋂ u ∈ {u : Metric.sphere (0 : E) 1 | P.real (Metric.openHemisphere (-u : E)) < α},
      Metric.closedHemisphere (u : E)) ⊆ ProbabilityTheory.angularHalfspaceRegion P α :=
  ProbabilityTheory.iInter_closedHemisphere_subset_angularHalfspaceRegion P α

end QuasiConcavityAndIntersection

/-! ### 5. Flag-Halfspace Attainment, Anti-Median Minimality, and Maximality -/

section FlagMinimalityMaximality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise flag-halfspace attainment: for any finite Borel measure `P` on the unit sphere and
any `x`, there exists a flag halfspace containing `(x : E)` attaining
`angularHalfspaceDepth P x`. -/
theorem exists_flagHalfspace_angularHalfspaceDepth_eq
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    (x : Metric.sphere (0 : E) 1) :
    ∃ F : Convex.FlagHalfspace E, (x : E) ∈ F.toSet ∧
      ProbabilityTheory.angularHalfspaceDepth P x =
        P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} :=
  ProbabilityTheory.exists_flagHalfspace_angularHalfspaceDepth_eq P x

/-- Flag-halfspace infimum formula: `angularHalfspaceDepth P x` equals the infimum of `P.real`
over all flag halfspaces containing `(x : E)`. -/
theorem angularHalfspaceDepth_eq_iInf_flagHalfspace
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    (x : Metric.sphere (0 : E) 1) :
    ProbabilityTheory.angularHalfspaceDepth P x =
      ⨅ F : {F : Convex.FlagHalfspace E // (x : E) ∈ F.toSet},
        P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.1.toSet} :=
  ProbabilityTheory.angularHalfspaceDepth_eq_iInf_flagHalfspace P x

/-- Global minimum flag halfspace: some flag halfspace minimizes `P.real` over all flag
halfspaces, and `angularHalfspaceDepth P` is constant and minimal on it. -/
theorem exists_flagHalfspace_min_angularHalfspaceDepth
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P] :
    ∃ F : Convex.FlagHalfspace E,
      P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} =
        (⨅ G : Convex.FlagHalfspace E,
          P.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.toSet}) ∧
      ∀ x : Metric.sphere (0 : E) 1, (x : E) ∈ F.toSet →
        ProbabilityTheory.angularHalfspaceDepth P x =
          ⨅ y : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P y :=
  ProbabilityTheory.exists_flagHalfspace_min_angularHalfspaceDepth P

/-- Antipodal minimum identity: at least one of each antipodal pair `{x, -x}` attains the global
minimum angular halfspace depth. -/
theorem min_angularHalfspaceDepth_neg_eq_iInf
    (P : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure P]
    (x : Metric.sphere (0 : E) 1) :
    min (ProbabilityTheory.angularHalfspaceDepth P x)
        (ProbabilityTheory.angularHalfspaceDepth P (-x)) =
      ⨅ y : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P y :=
  ProbabilityTheory.min_angularHalfspaceDepth_neg_eq_iInf P x

/-- Angular halfspace depth satisfies minimality at the anti-median `(D₄)`. -/
theorem angularHalfspaceDepth_satisfiesAntiMedianMinimality :
    SatisfiesAntiMedianMinimality (ProbabilityTheory.angularHalfspaceDepth (E := E)) := by
  intro P _ μ hmax
  refine ⟨⟨0, Set.forall_mem_range.2 (ProbabilityTheory.angularHalfspaceDepth_nonneg P)⟩, ?_⟩
  exact ProbabilityTheory.angularHalfspaceDepth_neg_eq_iInf_of_isMax P hmax

/-- Angular halfspace depth satisfies maximality at the center of rotational symmetry `(D₂)`. -/
theorem angularHalfspaceDepth_satisfiesSphericalMaximality :
    SatisfiesSphericalMaximality (ProbabilityTheory.angularHalfspaceDepth (E := E)) := by
  intro P _ μ hrot
  refine ⟨⟨1, Set.forall_mem_range.2 (ProbabilityTheory.angularHalfspaceDepth_le_one P)⟩, ?_⟩
  rw [← ProbabilityTheory.angularHalfspaceMaxDepth_def P]
  exact ProbabilityTheory.max_angularHalfspaceDepth_neg_of_isRotSymmetricSphereMeasure P hrot

end FlagMinimalityMaximality

end Papers.arxiv_2402_08285
