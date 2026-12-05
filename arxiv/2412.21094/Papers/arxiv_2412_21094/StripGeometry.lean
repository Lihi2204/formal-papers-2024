module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Papers.arxiv_2412_21094.CylinderFock

/-!
# Cylindrical Strip Rectangles, Modulo-1 Reduction, and Bounded Strip Counts

Formalization of the cylindrical strip geometry on `[0, 1) × ℝ` from `arXiv:2412.21094v2`:
1. Vertical strip rectangles `stripRect w r = [0, 1) × [Im w - r/2, Im w + r/2]` (`\label{Idisc}`),
   measurability, vertical shift covariance, and closed-disk inclusions.
2. Modulo-`1` horizontal strip reduction `reduceStrip`, `ℤ`-periodic lift `cylinderLift`, and
   cylindrical separation `IsCylinderSeparated` with invariance under translations and conjugation.
3. Uniformly bounded strip counts `HasBoundedStripCounts` and exact equivalence with finite
   unions of uniformly discrete sets.

## Main declarations

- `stripRect`, `stripRect_def`, `mem_stripRect_iff`, `measurableSet_stripRect`,
  `stripRect_subset_cylinderStrip`, `stripRect_mono_radius`, `stripRect_vadd_im`,
  `stripRect_subset_closedBall`, `closedBall_inter_cylinderStrip_subset_stripRect`
- `reduceStrip`, `reduceStrip_def`, `reduceStrip_apply`, `reduceStrip_re`, `reduceStrip_im`,
  `reduceStrip_mem_cylinderStrip`, `reduceStrip_eq_self_of_mem`, `reduceStrip_add_int`,
  `reduceStrip_injOn_cylinderStrip`, `norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic`,
  `cylinderLift`, `IsCylinderSeparated`, `IsCylinderSeparated.reduceStrip_add`,
  `IsCylinderSeparated.reduceStrip_star`
- `HasBoundedStripCounts`, `HasBoundedStripCounts.hasBoundedDiskCounts`,
  `hasBoundedStripCounts_of_hasBoundedDiskCounts`,
  `HasBoundedStripCounts.finite_inter_stripRect`,
  `hasBoundedStripCounts_iff_finite_union_isUniformlyDiscrete`,
  `IsCylinderSeparated.hasBoundedStripCounts`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- `\label{Idisc}` (`L563`–`L570`): `stripRect`.
- Separated sets and finite unions (`L485`–`L490`, `L508`–`L511`, `L1030`–`L1031`):
  `IsCylinderSeparated`, `HasBoundedStripCounts`,
  `hasBoundedStripCounts_iff_finite_union_isUniformlyDiscrete`.

## Formalization notes

None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology Complex
open scoped Real ENNReal NNReal Pointwise

namespace Papers.arxiv_2412_21094

/-! ### 1. Fundamental Strip Rectangles `I_{w, r}` -/

/-- The cylindrical strip rectangle
`I_{w, r} = [0, 1) × [Im w - r / 2, Im w + r / 2] ⊆ cylinderStrip`. -/
def stripRect (w : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ cylinderStrip | w.im - r / 2 ≤ z.im ∧ z.im ≤ w.im + r / 2}

/-- Definitional equation for `stripRect`. -/
theorem stripRect_def (w : ℂ) (r : ℝ) :
    stripRect w r = {z ∈ cylinderStrip | w.im - r / 2 ≤ z.im ∧ z.im ≤ w.im + r / 2} := by
  simp only [stripRect]

/-- Membership characterization for `stripRect w r`. -/
@[simp, grind =]
theorem mem_stripRect_iff {w z : ℂ} {r : ℝ} :
    z ∈ stripRect w r ↔ z ∈ cylinderStrip ∧ w.im - r / 2 ≤ z.im ∧ z.im ≤ w.im + r / 2 := Iff.rfl

/-- Measurability of `stripRect w r`. -/
@[measurability]
theorem measurableSet_stripRect (w : ℂ) (r : ℝ) : MeasurableSet (stripRect w r) :=
  measurableSet_cylinderStrip.inter
    ((continuous_im.measurable measurableSet_Ici).inter
      (continuous_im.measurable measurableSet_Iic))

/-- Every strip rectangle `stripRect w r` is contained in `cylinderStrip`. -/
theorem stripRect_subset_cylinderStrip (w : ℂ) (r : ℝ) : stripRect w r ⊆ cylinderStrip :=
  fun _ hz ↦ hz.1

/-- Monotonicity of `stripRect w r` in the height parameter `r`. -/
theorem stripRect_mono_radius (w : ℂ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    stripRect w r₁ ⊆ stripRect w r₂ := fun _ ⟨hz, hlo, hhi⟩ ↦
  ⟨hz, by linarith, by linarith⟩

/-- Vertical shift covariance of `stripRect`. -/
theorem stripRect_vadd_im (w : ℂ) (r y : ℝ) :
    stripRect (w + (y : ℂ) * Complex.I) r =
      (fun z : ℂ ↦ z + (y : ℂ) * Complex.I) '' stripRect w r := by
  ext z
  simp only [mem_stripRect_iff, mem_cylinderStrip_iff, mem_image, add_im, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]
  refine ⟨fun ⟨hre, hlo, hhi⟩ ↦ ⟨z - (y : ℂ) * Complex.I, ?_, sub_add_cancel z _⟩, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hre.1, hre.2] <;> linarith
  · rintro ⟨u, ⟨hre, hlo, hhi⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hre.1, hre.2] <;> linarith

/-- Every strip rectangle `stripRect w r` (`w ∈ cylinderStrip`) is contained in the
closed Euclidean disk `Metric.closedBall w (1 + r / 2)`. -/
theorem stripRect_subset_closedBall {w : ℂ} (hw : w ∈ cylinderStrip) (r : ℝ) :
    stripRect w r ⊆ Metric.closedBall w (1 + r / 2) := by
  intro z ⟨hz, hlo, hhi⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : |(z - w).re| ≤ 1 := by
    rw [sub_re, abs_le]; constructor <;> linarith [hw.1, hw.2, hz.1, hz.2]
  have him : |(z - w).im| ≤ r / 2 := by
    rw [sub_im, abs_le]; constructor <;> linarith
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    _ ≤ 1 + r / 2 := add_le_add hre him

/-- Every closed disk `Metric.closedBall w r` intersected with `cylinderStrip` is
contained in `stripRect w (2 * r)`. -/
theorem closedBall_inter_cylinderStrip_subset_stripRect (w : ℂ) (r : ℝ) :
    Metric.closedBall w r ∩ cylinderStrip ⊆ stripRect w (2 * r) := by
  intro z ⟨hzb, hzs⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hzb
  have him : |(z - w).im| ≤ r := (Complex.abs_im_le_norm (z - w)).trans hzb
  rw [sub_im, abs_le] at him
  exact ⟨hzs, by linarith, by linarith⟩

/-! ### 2. Modulo-`1` Strip Reduction and Cylindrical Separation -/

/-- Horizontal reduction modulo `1` mapping `ℂ` into `cylinderStrip = [0, 1) × ℝ`. -/
def reduceStrip (z : ℂ) : ℂ := z - (⌊z.re⌋ : ℂ)

/-- Definitional equation for `reduceStrip`. -/
theorem reduceStrip_def (z : ℂ) : reduceStrip z = z - (⌊z.re⌋ : ℂ) := by
  simp only [reduceStrip]

/-- Pointwise evaluation of `reduceStrip`. -/
@[simp, grind =]
theorem reduceStrip_apply (z : ℂ) : reduceStrip z = z - (⌊z.re⌋ : ℂ) := by
  simp only [reduceStrip]

/-- Real part of `reduceStrip z`. -/
theorem reduceStrip_re (z : ℂ) : (reduceStrip z).re = z.re - (⌊z.re⌋ : ℝ) := by
  simp [reduceStrip]

/-- Imaginary part of `reduceStrip z`. -/
theorem reduceStrip_im (z : ℂ) : (reduceStrip z).im = z.im := by
  simp [reduceStrip]

/-- `reduceStrip z` always belongs to `cylinderStrip = [0, 1) × ℝ`. -/
theorem reduceStrip_mem_cylinderStrip (z : ℂ) : reduceStrip z ∈ cylinderStrip :=
  ⟨sub_nonneg.mpr (Int.floor_le z.re), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.re)⟩

/-- `reduceStrip` fixes points already in `cylinderStrip`. -/
theorem reduceStrip_eq_self_of_mem {z : ℂ} (hz : z ∈ cylinderStrip) : reduceStrip z = z := by
  have hfl : ⌊z.re⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hz.1, by simpa using hz.2⟩
  simp [reduceStrip, hfl]

/-- `reduceStrip` is `ℤ`-invariant under integer horizontal translations. -/
theorem reduceStrip_add_int (z : ℂ) (k : ℤ) : reduceStrip (z + (k : ℂ)) = reduceStrip z := by
  have hfl : ⌊(z + (k : ℂ)).re⌋ = ⌊z.re⌋ + k := by
    rw [add_re, intCast_re, Int.floor_add_intCast]
  apply Complex.ext
  · rw [reduceStrip_re, reduceStrip_re, hfl, add_re, intCast_re, Int.cast_add]; ring
  · simp

/-- `reduceStrip (· + y)` is injective on `cylinderStrip`. -/
theorem reduceStrip_injOn_cylinderStrip (y : ℂ) :
    Set.InjOn (fun z : ℂ ↦ reduceStrip (z + y)) cylinderStrip := by
  intro z₁ hz₁ z₂ hz₂ heq
  have him : z₁.im = z₂.im := by
    have := congrArg Complex.im heq; simpa using this
  have hre_diff : z₁.re - z₂.re = ((⌊(z₁ + y).re⌋ - ⌊(z₂ + y).re⌋ : ℤ) : ℝ) := by
    have := congrArg Complex.re heq
    simp only [reduceStrip_re, add_re] at this ⊢
    rw [Int.cast_sub]; linarith
  have hlt1 : z₁.re - z₂.re < 1 := by linarith [hz₁.2, hz₂.1]
  have hgt1 : (-1 : ℝ) < z₁.re - z₂.re := by linarith [hz₁.1, hz₂.2]
  have hk0 : ⌊(z₁ + y).re⌋ - ⌊(z₂ + y).re⌋ = 0 := by
    have h1 : (⌊(z₁ + y).re⌋ - ⌊(z₂ + y).re⌋ : ℤ) < 1 := by exact_mod_cast (hre_diff ▸ hlt1)
    have h2 : (-1 : ℤ) < ⌊(z₁ + y).re⌋ - ⌊(z₂ + y).re⌋ := by exact_mod_cast (hre_diff ▸ hgt1)
    omega
  have hre : z₁.re = z₂.re := sub_eq_zero.mp (by rw [hre_diff, hk0, Int.cast_zero])
  exact Complex.ext hre him

/-- Quasi-periodic functions preserve Gaussian-weighted modulus under `reduceStrip`. -/
theorem norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic {α ν : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (z : ℂ) :
    ‖F (reduceStrip z)‖ * Real.exp (-(α / 2) * ‖reduceStrip z‖ ^ 2) =
      ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  rw [reduceStrip_def, sub_eq_add_neg, ← Int.cast_neg]
  exact norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hF z (-⌊z.re⌋)

/-- The `ℤ`-periodic lift `Z + ℤ ⊆ ℂ` of a subset `Z ⊆ ℂ`. -/
def cylinderLift (Z : Set ℂ) : Set ℂ :=
  {ζ : ℂ | ∃ z ∈ Z, ∃ k : ℤ, ζ = z + (k : ℂ)}

/-- Definitional equation for `cylinderLift`. -/
theorem cylinderLift_def (Z : Set ℂ) :
    cylinderLift Z = {ζ : ℂ | ∃ z ∈ Z, ∃ k : ℤ, ζ = z + (k : ℂ)} := by
  simp only [cylinderLift]

/-- Membership characterization for `cylinderLift Z`. -/
@[simp, grind =]
theorem mem_cylinderLift_iff {Z : Set ℂ} {ζ : ℂ} :
    ζ ∈ cylinderLift Z ↔ ∃ z ∈ Z, ∃ k : ℤ, ζ = z + (k : ℂ) := Iff.rfl

/-- Every `Z` is contained in its periodic lift `cylinderLift Z`. -/
theorem subset_cylinderLift (Z : Set ℂ) : Z ⊆ cylinderLift Z :=
  fun z hz ↦ ⟨z, hz, 0, by simp⟩

/-- A subset `Z ⊆ cylinderStrip` is cylindrically separated if its `ℤ`-periodic lift
`cylinderLift Z` is uniformly discrete in `ℂ`. -/
def IsCylinderSeparated (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧ Metric.IsUniformlyDiscrete (cylinderLift Z)

/-- Definitional equation for `IsCylinderSeparated`. -/
theorem isCylinderSeparated_def (Z : Set ℂ) :
    IsCylinderSeparated Z = (Z ⊆ cylinderStrip ∧ Metric.IsUniformlyDiscrete (cylinderLift Z)) := by
  simp only [IsCylinderSeparated]

/-- Any cylindrically separated set is uniformly discrete in `ℂ`. -/
theorem IsCylinderSeparated.isUniformlyDiscrete {Z : Set ℂ} (hZ : IsCylinderSeparated Z) :
    Metric.IsUniformlyDiscrete Z :=
  hZ.2.subset (subset_cylinderLift Z)

/-- Subsets of cylindrically separated sets are cylindrically separated. -/
theorem IsCylinderSeparated.subset {Z₁ Z₂ : Set ℂ} (hsub : Z₁ ⊆ Z₂)
    (hZ₂ : IsCylinderSeparated Z₂) : IsCylinderSeparated Z₁ := by
  have hlift : cylinderLift Z₁ ⊆ cylinderLift Z₂ := by
    rintro _ ⟨z, hz, k, rfl⟩; exact ⟨z, hsub hz, k, rfl⟩
  exact ⟨hsub.trans hZ₂.1, hZ₂.2.subset hlift⟩

/-- Cylinder separation is invariant under modulo-`1` strip translations
`z ↦ reduceStrip (z + w)`. -/
theorem IsCylinderSeparated.reduceStrip_add {Z : Set ℂ} (hZ : IsCylinderSeparated Z) (w : ℂ) :
    IsCylinderSeparated ((fun z ↦ reduceStrip (z + w)) '' Z) := by
  refine ⟨fun _ ⟨z, _, hz⟩ ↦ hz ▸ reduceStrip_mem_cylinderStrip _, ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := hZ.2
  refine ⟨δ, hδpos, fun ζ₁ hζ₁ ζ₂ hζ₂ hne ↦ ?_⟩
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, k₁, rfl⟩ := hζ₁
  obtain ⟨_, ⟨z₂, hz₂, rfl⟩, k₂, rfl⟩ := hζ₂
  have h1 : reduceStrip (z₁ + w) + (k₁ : ℂ) = (z₁ + ((k₁ - ⌊(z₁ + w).re⌋ : ℤ) : ℂ)) + w := by
    simp only [reduceStrip_def]; push_cast; ring
  have h2 : reduceStrip (z₂ + w) + (k₂ : ℂ) = (z₂ + ((k₂ - ⌊(z₂ + w).re⌋ : ℤ) : ℂ)) + w := by
    simp only [reduceStrip_def]; push_cast; ring
  rw [h1, h2, dist_add_right]
  refine hδ ⟨z₁, hz₁, k₁ - ⌊(z₁ + w).re⌋, rfl⟩ ⟨z₂, hz₂, k₂ - ⌊(z₂ + w).re⌋, rfl⟩ ?_
  intro heq; apply hne; rw [h1, h2, heq]

/-- Cylinder separation is invariant under reflection `z ↦ reduceStrip (star z)`. -/
theorem IsCylinderSeparated.reduceStrip_star {Z : Set ℂ} (hZ : IsCylinderSeparated Z) :
    IsCylinderSeparated ((fun z ↦ reduceStrip (star z)) '' Z) := by
  refine ⟨fun _ ⟨z, _, hz⟩ ↦ hz ▸ reduceStrip_mem_cylinderStrip _, ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := hZ.2
  refine ⟨δ, hδpos, fun ζ₁ hζ₁ ζ₂ hζ₂ hne ↦ ?_⟩
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, k₁, rfl⟩ := hζ₁
  obtain ⟨_, ⟨z₂, hz₂, rfl⟩, k₂, rfl⟩ := hζ₂
  have h1 : reduceStrip (star z₁) + (k₁ : ℂ) =
      star (z₁ + ((k₁ - ⌊(star z₁).re⌋ : ℤ) : ℂ)) := by
    apply Complex.ext <;>
      simp only [reduceStrip_def, sub_re, sub_im, add_re, add_im, conj_re, conj_im,
        Complex.star_def, intCast_re, intCast_im, Int.cast_sub] <;> ring
  have h2 : reduceStrip (star z₂) + (k₂ : ℂ) =
      star (z₂ + ((k₂ - ⌊(star z₂).re⌋ : ℤ) : ℂ)) := by
    apply Complex.ext <;>
      simp only [reduceStrip_def, sub_re, sub_im, add_re, add_im, conj_re, conj_im,
        Complex.star_def, intCast_re, intCast_im, Int.cast_sub] <;> ring
  rw [h1, h2, dist_star_star]
  refine hδ ⟨z₁, hz₁, k₁ - ⌊(star z₁).re⌋, rfl⟩ ⟨z₂, hz₂, k₂ - ⌊(star z₂).re⌋, rfl⟩ ?_
  intro heq; apply hne; rw [h1, h2, heq]

/-! ### 3. Bounded Strip Counts and Finite Unions of Separated Sets -/

/-- A subset `Z ⊆ cylinderStrip` has bounded strip counts if `Z ∩ stripRect w 1` is finite with
cardinality uniformly bounded over all `w ∈ cylinderStrip`. -/
def HasBoundedStripCounts (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧ ∃ K : ℕ, ∀ w ∈ cylinderStrip,
    (Z ∩ stripRect w 1).Finite ∧ (Z ∩ stripRect w 1).ncard ≤ K

/-- Definitional equation for `HasBoundedStripCounts`. -/
theorem hasBoundedStripCounts_def (Z : Set ℂ) : HasBoundedStripCounts Z =
    (Z ⊆ cylinderStrip ∧ ∃ K : ℕ, ∀ w ∈ cylinderStrip,
      (Z ∩ stripRect w 1).Finite ∧ (Z ∩ stripRect w 1).ncard ≤ K) := by
  simp only [HasBoundedStripCounts]

/-- Any subset `Z ⊆ cylinderStrip` with bounded closed-disk counts has bounded strip counts. -/
theorem hasBoundedStripCounts_of_hasBoundedDiskCounts {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    (hD : Complex.HasBoundedDiskCounts Z) : HasBoundedStripCounts Z := by
  obtain ⟨K, hK⟩ := hD.forall_radius zero_lt_two
  refine ⟨hZ, K, fun w hw ↦ ?_⟩
  have hsub : Z ∩ stripRect w 1 ⊆ Z ∩ Metric.closedBall w 2 :=
    inter_subset_inter_right Z
      ((stripRect_subset_closedBall hw 1).trans (Metric.closedBall_subset_closedBall
        (by norm_num)))
  exact ⟨(hK w).1.subset hsub, (Set.ncard_le_ncard hsub (hK w).1).trans (hK w).2⟩

/-- Any set with bounded strip counts has bounded closed-disk counts in `ℂ`. -/
theorem HasBoundedStripCounts.hasBoundedDiskCounts {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    Complex.HasBoundedDiskCounts Z := by
  obtain ⟨hZsub, K, hK⟩ := hZ
  refine ⟨1, zero_lt_one, 4 * K, fun w ↦ ?_⟩
  let m : ℤ := ⌊w.im⌋
  let w₀ : ℂ := ((m : ℝ) : ℂ) * Complex.I
  let w₁ : ℂ := (((m + 1 : ℤ) : ℝ) : ℂ) * Complex.I
  let w₂ : ℂ := (((m - 1 : ℤ) : ℝ) : ℂ) * Complex.I
  let w₃ : ℂ := (((m + 2 : ℤ) : ℝ) : ℂ) * Complex.I
  have hw₀ : w₀ ∈ cylinderStrip := by simp [w₀]
  have hw₁ : w₁ ∈ cylinderStrip := by simp [w₁]
  have hw₂ : w₂ ∈ cylinderStrip := by simp [w₂]
  have hw₃ : w₃ ∈ cylinderStrip := by simp [w₃]
  have hcov : Z ∩ Metric.closedBall w 1 ⊆
      (Z ∩ stripRect w₀ 1) ∪ (Z ∩ stripRect w₁ 1) ∪
        ((Z ∩ stripRect w₂ 1) ∪ (Z ∩ stripRect w₃ 1)) := by
    intro z ⟨hzZ, hzb⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hzb
    have him : |(z - w).im| ≤ 1 := (Complex.abs_im_le_norm (z - w)).trans hzb
    rw [sub_im, abs_le] at him
    have hm_le : (m : ℝ) ≤ w.im := Int.floor_le w.im
    have hm_gt : w.im < (m : ℝ) + 1 := Int.lt_floor_add_one w.im
    by_cases h1 : z.im ≤ (m : ℝ) + 1 / 2
    · by_cases h2 : (m : ℝ) - 1 / 2 ≤ z.im
      · left; left; exact ⟨hzZ, hZsub hzZ, by simp [w₀]; linarith, by simp [w₀]; linarith⟩
      · right; left; exact ⟨hzZ, hZsub hzZ, by simp [w₂]; linarith, by simp [w₂]; linarith⟩
    · by_cases h3 : z.im ≤ (m : ℝ) + 3 / 2
      · left; right; exact ⟨hzZ, hZsub hzZ, by simp [w₁]; linarith, by simp [w₁]; linarith⟩
      · right; right; exact ⟨hzZ, hZsub hzZ, by simp [w₃]; linarith, by simp [w₃]; linarith⟩
  have hfin_all := ((hK w₀ hw₀).1.union (hK w₁ hw₁).1).union ((hK w₂ hw₂).1.union (hK w₃ hw₃).1)
  refine ⟨hfin_all.subset hcov, ?_⟩
  calc (Z ∩ Metric.closedBall w 1).ncard
      ≤ ((Z ∩ stripRect w₀ 1) ∪ (Z ∩ stripRect w₁ 1) ∪
          ((Z ∩ stripRect w₂ 1) ∪ (Z ∩ stripRect w₃ 1))).ncard :=
        Set.ncard_le_ncard hcov hfin_all
    _ ≤ ((Z ∩ stripRect w₀ 1) ∪ (Z ∩ stripRect w₁ 1)).ncard +
          ((Z ∩ stripRect w₂ 1) ∪ (Z ∩ stripRect w₃ 1)).ncard :=
        Set.ncard_union_le _ _
    _ ≤ ((Z ∩ stripRect w₀ 1).ncard + (Z ∩ stripRect w₁ 1).ncard) +
          ((Z ∩ stripRect w₂ 1).ncard + (Z ∩ stripRect w₃ 1).ncard) :=
        add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)
    _ ≤ (K + K) + (K + K) :=
        add_le_add (add_le_add (hK w₀ hw₀).2 (hK w₁ hw₁).2)
          (add_le_add (hK w₂ hw₂).2 (hK w₃ hw₃).2)
    _ = 4 * K := by ring

/-- Finiteness of `Z ∩ stripRect w r` under `HasBoundedStripCounts Z`. -/
theorem HasBoundedStripCounts.finite_inter_stripRect {Z : Set ℂ} (hZ : HasBoundedStripCounts Z)
    (w : ℂ) (r : ℝ) : (Z ∩ stripRect w r).Finite := by
  by_cases hw : w ∈ cylinderStrip
  · exact (hZ.hasBoundedDiskCounts.finite_inter_closedBall w (1 + r / 2)).subset
      (inter_subset_inter_right Z (stripRect_subset_closedBall hw r))
  · let w' : ℂ := ((w.im : ℝ) : ℂ) * Complex.I
    have hw' : w' ∈ cylinderStrip := by simp [w']
    have heq : stripRect w r = stripRect w' r := by ext z; simp [stripRect, w']
    rw [heq]
    exact (hZ.hasBoundedDiskCounts.finite_inter_closedBall w' (1 + r / 2)).subset
      (inter_subset_inter_right Z (stripRect_subset_closedBall hw' r))

/-- Exact characterization: `Z ⊆ cylinderStrip` has bounded strip counts if and only if `Z` is a
finite union of uniformly discrete sets. -/
theorem hasBoundedStripCounts_iff_finite_union_isUniformlyDiscrete {Z : Set ℂ} :
    HasBoundedStripCounts Z ↔
      Z ⊆ cylinderStrip ∧
        ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, Metric.IsUniformlyDiscrete (S i)) ∧ Z = ⋃ i, S i := by
  constructor
  · intro hZ
    refine ⟨hZ.1, ?_⟩
    exact (Complex.finite_union_uniformlyDiscrete_tfae Z zero_lt_one).out 2 1 |>.mp
      (hZ.hasBoundedDiskCounts.forall_radius zero_lt_one)
  · rintro ⟨hZsub, n, S, hSsep, hSunion⟩
    have hex : ∃ (m : ℕ) (S' : Fin m → Set ℂ),
        (∀ j, Metric.IsUniformlyDiscrete (S' j)) ∧ Z = ⋃ j, S' j := ⟨n, S, hSsep, hSunion⟩
    obtain ⟨K, hK⟩ := (Complex.finite_union_uniformlyDiscrete_tfae Z zero_lt_one).out 1 2 |>.mp hex
    exact hasBoundedStripCounts_of_hasBoundedDiskCounts hZsub ⟨1, zero_lt_one, K, hK⟩

/-- Every cylindrically separated set has bounded strip counts. -/
theorem IsCylinderSeparated.hasBoundedStripCounts {Z : Set ℂ} (hZ : IsCylinderSeparated Z) :
    HasBoundedStripCounts Z := by
  obtain ⟨δ, hδpos, hδ⟩ := hZ.isUniformlyDiscrete
  have hud : Metric.IsUniformlyDiscreteWith δ Z := ⟨hδpos, hδ⟩
  refine ⟨hZ.1, (Nat.floor (4 / δ) + 2) ^ 2, fun w hw ↦ ?_⟩
  have hsub : Z ∩ stripRect w 1 ⊆ Z ∩ Metric.closedBall w 2 :=
    inter_subset_inter_right Z
      ((stripRect_subset_closedBall hw 1).trans
        (Metric.closedBall_subset_closedBall (by norm_num)))
  have hfin : (Z ∩ Metric.closedBall w 2).Finite := hud.finite_inter_closedBall w 2
  have hle := hud.ncard_inter_closedBall_le w zero_le_two
  have hnat : (Z ∩ Metric.closedBall w 2).ncard ≤ (Nat.floor (4 / δ) + 2) ^ 2 := by
    have h1 : (2 * 2 / δ + 1 : ℝ) ≤ ((Nat.floor (4 / δ) + 2 : ℕ) : ℝ) := by
      rw [show (2 : ℝ) * 2 = 4 by norm_num]; push_cast
      have := (Nat.lt_floor_add_one (4 / δ)).le
      linarith
    have h2 : ((Z ∩ Metric.closedBall w 2).ncard : ℝ) ≤
        (((Nat.floor (4 / δ) + 2) ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact hle.trans (pow_le_pow_left₀ (by positivity) h1 2)
    exact_mod_cast h2
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hnat⟩

end Papers.arxiv_2412_21094
