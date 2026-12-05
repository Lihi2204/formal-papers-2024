module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2405_20360.Duality

/-!
# Cross-Section Measure on the Unit Square and a Non-Representable Germ

This module formalizes the cross-section measure space $(\Omega, \mathcal{A}, \mu)$ on the Borel
unit square $\Omega = [0, 1] \times [0, 1]$ (`unitInterval × unitInterval`), constructs the bounded
linear functional
$$T f = \sum_{x \in [0, 1]} \int_0^1 f(x, y) y \, dy
  + \sum_{y \in [0, 1]} \int_0^1 f(x, y) x \, dx$$
on $L_1(\mu)$, exhibits the measure germ $G = (g_A)_{A \in \mathcal{S}(\mu)}$ representing $T$, and
proves via Tonelli's theorem on $[0, 1]^2$ that $G$ cannot be represented by any single Borel
measurable function on $[0, 1]^2$.

## Main declarations

- `MeasureTheory.verticalSection`, `MeasureTheory.horizontalSection`,
  `MeasureTheory.crossSectionMeasure`, `MeasureTheory.crossSectionMeasure_apply`,
  `MeasureTheory.volume_verticalSection_eq_subtype_coe_image`,
  `MeasureTheory.volume_horizontalSection_eq_subtype_coe_image`: vertical and horizontal sections
  and the cross-section measure on `unitInterval × unitInterval`.
- `MeasureTheory.countable_sections_of_isSigmaFiniteSet_crossSectionMeasure`,
  `MeasureTheory.isSigmaFiniteSet_crossSectionMeasure_iff`,
  `MeasureTheory.exists_seq_sections_null_of_isSigmaFiniteSet`: characterization of $\sigma$-finite
  Borel sets under `crossSectionMeasure`.
- `MeasureTheory.crossSectionFunctional`, `MeasureTheory.abs_crossSectionFunctional_apply_le`,
  `MeasureTheory.norm_crossSectionFunctional`: the bounded linear functional $T$ on
  $L_1(\mathrm{crossSectionMeasure})$ and its operator norm $\|T\| = 1$.
- `MeasureTheory.crossSection_literal_or_condition_trivial`,
  `MeasureTheory.zero_germ_toDual_ne_crossSectionFunctional`,
  `MeasureTheory.crossSectionSliceFn`, `MeasureTheory.crossSectionGerm`,
  `MeasureTheory.crossSectionGerm_toDual`, `MeasureTheory.norm_crossSectionGerm`: compiled
  discrepancy witness for the literal disjunction, repaired slice functions, and the measure germ
  $G = (g_A)$ representing $T$.
- `MeasureTheory.not_isRepresentable_crossSectionGerm`,
  `MeasureTheory.not_exists_measurable_real_representing_crossSectionGerm`,
  `MeasureTheory.exists_measure_exists_germ_not_isRepresentable`: non-representability of
  `crossSectionGerm` by any single measurable function.

## Source correspondence

Formalizes lines 65–98 of Alok Goswami and B. V. Rao,
*"A Note on the Dual of $L_1$ for general measure spaces"*, `arXiv:2405.20360v1`
(`main.tex`):

- Lines 65–68 (general representability question and negative answer):
  `MeasureTheory.not_isRepresentable_crossSectionGerm`,
  `MeasureTheory.not_exists_measurable_real_representing_crossSectionGerm`,
  `MeasureTheory.exists_measure_exists_germ_not_isRepresentable`.
- Lines 70–75 (Borel unit square $[0, 1]^2$, sections $A_x^v$ and $A_y^h$, and cross-section
  measure $\mu(A) = \sum_x \lambda(A_x^v) + \sum_y \lambda(A_y^h)$):
  `MeasureTheory.verticalSection`, `MeasureTheory.horizontalSection`,
  `MeasureTheory.crossSectionMeasure`, `MeasureTheory.crossSectionMeasure_apply`,
  `MeasureTheory.volume_verticalSection_eq_subtype_coe_image`,
  `MeasureTheory.volume_horizontalSection_eq_subtype_coe_image`.
- Lines 76–77 and 85–88 (countability of non-null sections of $\sigma$-finite sets and existence of
  enumerating sequences $(x_i)$ and $(y_j)$):
  `MeasureTheory.countable_sections_of_isSigmaFiniteSet_crossSectionMeasure`,
  `MeasureTheory.isSigmaFiniteSet_crossSectionMeasure_iff`,
  `MeasureTheory.exists_seq_sections_null_of_isSigmaFiniteSet`.
- Lines 77–82 (countable support, absolute convergence, norm bound $|Tf| \le \|f\|_1$, and bounded
  linear functional $T$ on $L_1(\mu)$):
  `MeasureTheory.countable_support_vertical_integral_crossSectionMeasure`,
  `MeasureTheory.countable_support_horizontal_integral_crossSectionMeasure`,
  `MeasureTheory.summable_vertical_integral_crossSectionMeasure`,
  `MeasureTheory.summable_horizontal_integral_crossSectionMeasure`,
  `MeasureTheory.tsum_abs_vertical_add_horizontal_le_norm`,
  `MeasureTheory.crossSectionFunctional`, `MeasureTheory.abs_crossSectionFunctional_apply_le`,
  `MeasureTheory.norm_crossSectionFunctional`.
- Lines 85–94 (construction of $G = (g_A)$ and representation $T = G.\mathrm{toDual}$):
  `MeasureTheory.crossSectionSliceFn`, `MeasureTheory.crossSectionGerm`,
  `MeasureTheory.crossSectionGerm_toDual`,
  `MeasureTheory.dualOneEquiv_symm_crossSectionFunctional`,
  `MeasureTheory.norm_crossSectionGerm`.
- Lines 96–98 (no single measurable function on $\Omega$ represents $G$):
  `MeasureTheory.ae_vertical_of_isRepresentedBy_crossSectionGerm`,
  `MeasureTheory.ae_horizontal_of_isRepresentedBy_crossSectionGerm`,
  `MeasureTheory.not_isRepresentable_crossSectionGerm`.

-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2405_20360

open MeasureTheory

/-! ### 1. Vertical and Horizontal Sections and `crossSectionMeasure` -/

section CrossSectionMeasure

/-- Vertical section `A_x^v = {y ∈ I | (x, y) ∈ A}` of a subset `A ⊆ I × I` at `x : I`. -/
def verticalSection (A : Set (I × I)) (x : I) : Set I := {y : I | (x, y) ∈ A}

/-- Unfolding equation for `MeasureTheory.verticalSection`. -/
theorem verticalSection_def (A : Set (I × I)) (x : I) :
    verticalSection A x = {y : I | (x, y) ∈ A} := rfl

@[simp, grind =]
theorem mem_verticalSection {A : Set (I × I)} {x y : I} :
    y ∈ verticalSection A x ↔ (x, y) ∈ A := Iff.rfl

/-- Preimage of `A ⊆ I × I` under `y ↦ (x, y)` coincides with `verticalSection A x`. -/
@[simp]
theorem preimage_prodMk_left_eq_verticalSection (A : Set (I × I)) (x : I) :
    Prod.mk x ⁻¹' A = verticalSection A x := rfl

/-- Horizontal section `A_y^h = {x ∈ I | (x, y) ∈ A}` of a subset `A ⊆ I × I` at `y : I`. -/
def horizontalSection (A : Set (I × I)) (y : I) : Set I := {x : I | (x, y) ∈ A}

/-- Unfolding equation for `MeasureTheory.horizontalSection`. -/
theorem horizontalSection_def (A : Set (I × I)) (y : I) :
    horizontalSection A y = {x : I | (x, y) ∈ A} := rfl

@[simp, grind =]
theorem mem_horizontalSection {A : Set (I × I)} {x y : I} :
    x ∈ horizontalSection A y ↔ (x, y) ∈ A := Iff.rfl

/-- Preimage of `A ⊆ I × I` under `x ↦ (x, y)` coincides with `horizontalSection A y`. -/
@[simp]
theorem preimage_prodMk_right_eq_horizontalSection (A : Set (I × I)) (y : I) :
    (fun x : I ↦ (x, y)) ⁻¹' A = horizontalSection A y := rfl

/-- Every vertical section of a Borel set `A ⊆ I × I` is Borel measurable in `I`. -/
theorem measurableSet_verticalSection {A : Set (I × I)} (hA : MeasurableSet A) (x : I) :
    MeasurableSet (verticalSection A x) := measurable_prodMk_left hA

/-- Every horizontal section of a Borel set `A ⊆ I × I` is Borel measurable in `I`. -/
theorem measurableSet_horizontalSection {A : Set (I × I)} (hA : MeasurableSet A) (y : I) :
    MeasurableSet (horizontalSection A y) := measurable_prodMk_right hA

@[simp] theorem verticalSection_empty (x : I) : verticalSection ∅ x = ∅ := rfl
@[simp] theorem horizontalSection_empty (y : I) : horizontalSection ∅ y = ∅ := rfl
@[simp] theorem verticalSection_univ (x : I) : verticalSection Set.univ x = Set.univ := rfl
@[simp] theorem horizontalSection_univ (y : I) : horizontalSection Set.univ y = Set.univ := rfl

@[simp]
theorem verticalSection_union (A B : Set (I × I)) (x : I) :
    verticalSection (A ∪ B) x = verticalSection A x ∪ verticalSection B x := rfl

@[simp]
theorem horizontalSection_union (A B : Set (I × I)) (y : I) :
    horizontalSection (A ∪ B) y = horizontalSection A y ∪ horizontalSection B y := rfl

@[simp]
theorem verticalSection_iUnion {ι : Type*} (A : ι → Set (I × I)) (x : I) :
    verticalSection (⋃ i, A i) x = ⋃ i, verticalSection (A i) x := by ext y; simp

@[simp]
theorem horizontalSection_iUnion {ι : Type*} (A : ι → Set (I × I)) (y : I) :
    horizontalSection (⋃ i, A i) y = ⋃ i, horizontalSection (A i) y := by ext x; simp

/-- The subspace Lebesgue measure `volume (verticalSection A x)` on `I` agrees with the ambient
real Lebesgue measure `(volume : Measure ℝ)` of `Subtype.val '' verticalSection A x`. -/
theorem volume_verticalSection_eq_subtype_coe_image (A : Set (I × I)) (x : I) :
    volume (verticalSection A x) = (volume : Measure ℝ) (Subtype.val '' verticalSection A x) :=
  unitInterval.volume_apply

/-- The subspace Lebesgue measure `volume (horizontalSection A y)` on `I` agrees with the ambient
real Lebesgue measure `(volume : Measure ℝ)` of `Subtype.val '' horizontalSection A y`. -/
theorem volume_horizontalSection_eq_subtype_coe_image (A : Set (I × I)) (y : I) :
    volume (horizontalSection A y) = (volume : Measure ℝ) (Subtype.val '' horizontalSection A y) :=
  unitInterval.volume_apply

private abbrev verticalSumMeasure : Measure (I × I) :=
  Measure.sum fun x : I ↦ (volume : Measure I).map (fun y : I ↦ (x, y))

private abbrev horizontalSumMeasure : Measure (I × I) :=
  Measure.sum fun y : I ↦ (volume : Measure I).map (fun x : I ↦ (x, y))

/-- The cross-section measure `μ` on the Borel unit square `I × I`, assigning to each Borel set `A`
the sum of the Lebesgue measures of all its vertical sections and all its horizontal sections. -/
def crossSectionMeasure : Measure (I × I) :=
  Measure.sum (fun x : I ↦ (volume : Measure I).map (fun y : I ↦ (x, y))) +
    Measure.sum (fun y : I ↦ (volume : Measure I).map (fun x : I ↦ (x, y)))

/-- Unfolding equation for `MeasureTheory.crossSectionMeasure`. -/
theorem crossSectionMeasure_def :
    crossSectionMeasure =
      Measure.sum (fun x : I ↦ (volume : Measure I).map (fun y : I ↦ (x, y))) +
        Measure.sum (fun y : I ↦ (volume : Measure I).map (fun x : I ↦ (x, y))) :=
  rfl

private lemma verticalSumMeasure_apply {A : Set (I × I)} (hA : MeasurableSet A) :
    verticalSumMeasure A = ∑' x : I, volume (verticalSection A x) := by
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun x ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left hA, preimage_prodMk_left_eq_verticalSection]

private lemma horizontalSumMeasure_apply {A : Set (I × I)} (hA : MeasurableSet A) :
    horizontalSumMeasure A = ∑' y : I, volume (horizontalSection A y) := by
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun y ↦ ?_
  rw [Measure.map_apply measurable_prodMk_right hA, preimage_prodMk_right_eq_horizontalSection]

/-- For every Borel set `A ⊆ I × I`, `crossSectionMeasure A` equals the sum over `x : I` of the
Lebesgue measure of `verticalSection A x` plus the sum over `y : I` of the Lebesgue measure of
`horizontalSection A y`. -/
theorem crossSectionMeasure_apply {A : Set (I × I)} (hA : MeasurableSet A) :
    crossSectionMeasure A =
      (∑' x : I, volume (verticalSection A x)) +
        (∑' y : I, volume (horizontalSection A y)) := by
  change (verticalSumMeasure + horizontalSumMeasure) A = _
  rw [FunLike.coe_add, Pi.add_apply, verticalSumMeasure_apply hA, horizontalSumMeasure_apply hA]

/-- Formulation of `MeasureTheory.crossSectionMeasure_apply` directly in terms of ambient real
Lebesgue measure `(volume : Measure ℝ)` on `ℝ`. -/
theorem crossSectionMeasure_apply_real_volume {A : Set (I × I)} (hA : MeasurableSet A) :
    crossSectionMeasure A =
      (∑' x : I, (volume : Measure ℝ) (Subtype.val '' verticalSection A x)) +
        (∑' y : I, (volume : Measure ℝ) (Subtype.val '' horizontalSection A y)) := by
  simp_rw [← volume_verticalSection_eq_subtype_coe_image,
    ← volume_horizontalSection_eq_subtype_coe_image]
  exact crossSectionMeasure_apply hA

/-- Singletons in `I × I` have `crossSectionMeasure` zero (`NullSingletonClass`). -/
instance instNullSingletonClassCrossSectionMeasure : NullSingletonClass crossSectionMeasure where
  measure_singleton p := by
    rw [crossSectionMeasure_apply (measurableSet_singleton p)]
    have hv : ∀ x : I, volume (verticalSection {p} x) = 0 := fun x ↦
      measure_mono_null (fun y hy ↦ congrArg Prod.snd (mem_singleton_iff.mp hy))
        (measure_singleton p.2)
    have hh : ∀ y : I, volume (horizontalSection {p} y) = 0 := fun y ↦
      measure_mono_null (fun x hx ↦ congrArg Prod.fst (mem_singleton_iff.mp hx))
        (measure_singleton p.1)
    simp [hv, hh]

/-- Every countable subset of `I × I` has `crossSectionMeasure` equal to zero. -/
theorem crossSectionMeasure_eq_zero_of_countable {s : Set (I × I)} (hs : s.Countable) :
    crossSectionMeasure s = 0 :=
  hs.measure_zero crossSectionMeasure

/-- For any `x₀ : I` and Borel set `E ⊆ I`, `crossSectionMeasure ({x₀} ×ˢ E) = volume E`. -/
theorem crossSectionMeasure_singleton_prod (x₀ : I) {E : Set I} (hE : MeasurableSet E) :
    crossSectionMeasure ({x₀} ×ˢ E) = volume E := by
  rw [crossSectionMeasure_apply ((measurableSet_singleton x₀).prod hE)]
  have hv : ∀ x : I, volume (verticalSection ({x₀} ×ˢ E) x) = if x = x₀ then volume E else 0 := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      have hsec : verticalSection ({x} ×ˢ E) x = E := by ext y; simp
      rw [ite_eq_left rfl, hsec]
    · have hsec : verticalSection ({x₀} ×ˢ E) x = ∅ := by ext y; simp [hx]
      rw [ite_eq_right hx, hsec, measure_empty]
  have hh : ∀ y : I, volume (horizontalSection ({x₀} ×ˢ E) y) = 0 := fun y ↦
    measure_mono_null (fun x hx ↦ hx.1) (measure_singleton x₀)
  simp [hv, hh]

/-- Every vertical fiber `{x₀} ×ˢ Set.univ` has `crossSectionMeasure` equal to `1`. -/
@[simp]
theorem crossSectionMeasure_singleton_prod_univ (x₀ : I) :
    crossSectionMeasure ({x₀} ×ˢ (Set.univ : Set I)) = 1 := by
  rw [crossSectionMeasure_singleton_prod x₀ MeasurableSet.univ, measure_univ]

/-- For any `y₀ : I` and Borel set `E ⊆ I`, `crossSectionMeasure (E ×ˢ {y₀}) = volume E`. -/
theorem crossSectionMeasure_prod_singleton {E : Set I} (hE : MeasurableSet E) (y₀ : I) :
    crossSectionMeasure (E ×ˢ {y₀}) = volume E := by
  rw [crossSectionMeasure_apply (hE.prod (measurableSet_singleton y₀))]
  have hv : ∀ x : I, volume (verticalSection (E ×ˢ {y₀}) x) = 0 := fun x ↦
    measure_mono_null (fun y hy ↦ hy.2) (measure_singleton y₀)
  have hh : ∀ y : I, volume (horizontalSection (E ×ˢ {y₀}) y) = if y = y₀ then volume E else 0 := by
    intro y
    by_cases hy : y = y₀
    · subst hy
      have hsec : horizontalSection (E ×ˢ {y}) y = E := by ext x; simp
      rw [ite_eq_left rfl, hsec]
    · have hsec : horizontalSection (E ×ˢ {y₀}) y = ∅ := by ext x; simp [hy]
      rw [ite_eq_right hy, hsec, measure_empty]
  simp [hv, hh]

/-- Every horizontal fiber `(Set.univ : Set I) ×ˢ {y₀}` has `crossSectionMeasure` equal to `1`. -/
@[simp]
theorem crossSectionMeasure_univ_prod_singleton (y₀ : I) :
    crossSectionMeasure ((Set.univ : Set I) ×ˢ {y₀}) = 1 := by
  rw [crossSectionMeasure_prod_singleton MeasurableSet.univ y₀, measure_univ]

/-- Vertical fiber `{x₀} ×ˢ Set.univ` bundled as an element of
`SigmaFiniteSets crossSectionMeasure`. -/
def SigmaFiniteSets.verticalLine (x₀ : I) : SigmaFiniteSets crossSectionMeasure :=
  SigmaFiniteSets.ofMeasureLtTop ({x₀} ×ˢ (Set.univ : Set I))
    ((measurableSet_singleton x₀).prod MeasurableSet.univ)
    (by simp)

@[simp, norm_cast, grind =]
theorem SigmaFiniteSets.coe_verticalLine (x₀ : I) :
    ((SigmaFiniteSets.verticalLine x₀ : SigmaFiniteSets crossSectionMeasure) : Set (I × I)) =
      {x₀} ×ˢ (Set.univ : Set I) :=
  rfl

/-- Horizontal fiber `Set.univ ×ˢ {y₀}` bundled as an element of
`SigmaFiniteSets crossSectionMeasure`. -/
def SigmaFiniteSets.horizontalLine (y₀ : I) : SigmaFiniteSets crossSectionMeasure :=
  SigmaFiniteSets.ofMeasureLtTop ((Set.univ : Set I) ×ˢ {y₀})
    (MeasurableSet.univ.prod (measurableSet_singleton y₀))
    (by simp)

@[simp, norm_cast, grind =]
theorem SigmaFiniteSets.coe_horizontalLine (y₀ : I) :
    ((SigmaFiniteSets.horizontalLine y₀ : SigmaFiniteSets crossSectionMeasure) : Set (I × I)) =
      (Set.univ : Set I) ×ˢ {y₀} :=
  rfl

end CrossSectionMeasure

/-! ### 2. Sigma-Finite Sets in `crossSectionMeasure` -/

section SigmaFiniteCharacterization

/-- Every Borel set `B ⊆ I × I` of finite `crossSectionMeasure` has at most countably many vertical
sections and at most countably many horizontal sections of nonzero Lebesgue measure. -/
theorem countable_sections_of_measure_lt_top_crossSectionMeasure
    {B : Set (I × I)} (hB : MeasurableSet B) (hfin : crossSectionMeasure B < ∞) :
    {x : I | volume (verticalSection B x) ≠ 0}.Countable ∧
      {y : I | volume (horizontalSection B y) ≠ 0}.Countable := by
  rw [crossSectionMeasure_apply hB, ENNReal.add_lt_top] at hfin
  exact ⟨Summable.countable_support_ennreal hfin.1.ne,
    Summable.countable_support_ennreal hfin.2.ne⟩

/-- Every σ-finite Borel set `A` with respect to `crossSectionMeasure` has at most countably many
vertical sections and at most countably many horizontal sections of nonzero Lebesgue measure. -/
theorem countable_sections_of_isSigmaFiniteSet_crossSectionMeasure
    {A : Set (I × I)} (hA : IsSigmaFiniteSet crossSectionMeasure A) :
    {x : I | volume (verticalSection A x) ≠ 0}.Countable ∧
      {y : I | volume (horizontalSection A y) ≠ 0}.Countable := by
  rcases (isSigmaFiniteSet_def crossSectionMeasure A).mp hA with ⟨_, B, hBm, hBfin, rfl⟩
  have hB := fun n ↦ countable_sections_of_measure_lt_top_crossSectionMeasure (hBm n) (hBfin n)
  have hv_sub : {x : I | volume (verticalSection (⋃ n, B n) x) ≠ 0} ⊆
      ⋃ n, {x : I | volume (verticalSection (B n) x) ≠ 0} := by
    intro x hx
    rw [mem_ofPred_eq, verticalSection_iUnion, Ne, measure_iUnion_null_iff, not_forall] at hx
    rcases hx with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hh_sub : {y : I | volume (horizontalSection (⋃ n, B n) y) ≠ 0} ⊆
      ⋃ n, {y : I | volume (horizontalSection (B n) y) ≠ 0} := by
    intro y hy
    rw [mem_ofPred_eq, horizontalSection_iUnion, Ne, measure_iUnion_null_iff, not_forall] at hy
    rcases hy with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, hn⟩
  exact ⟨(Set.countable_iUnion fun n ↦ (hB n).1).mono hv_sub,
    (Set.countable_iUnion fun n ↦ (hB n).2).mono hh_sub⟩

private lemma exists_seq_of_countable_unitInterval {s : Set I} (hs : s.Countable) :
    ∃ seq : ℕ → I, ∀ x : I, (∀ i, x ≠ seq i) → x ∉ s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ _ hx ↦ hx⟩
  · obtain ⟨seq, rfl⟩ := hs.exists_eq_range hne
    exact ⟨seq, fun x hx ⟨i, hi⟩ ↦ hx i hi.symm⟩

/-- For every σ-finite Borel set `A` with respect to `crossSectionMeasure`, there exist sequences
`xSeq ySeq : ℕ → I` such that `volume (verticalSection A x) = 0` whenever `x ≠ xSeq i` for all `i`,
and `volume (horizontalSection A y) = 0` whenever `y ≠ ySeq j` for all `j`. -/
theorem exists_seq_sections_null_of_isSigmaFiniteSet
    {A : Set (I × I)} (hA : IsSigmaFiniteSet crossSectionMeasure A) :
    ∃ (xSeq ySeq : ℕ → I),
      (∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0) ∧
        (∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0) := by
  obtain ⟨hv, hh⟩ := countable_sections_of_isSigmaFiniteSet_crossSectionMeasure hA
  obtain ⟨xSeq, hxSeq⟩ := exists_seq_of_countable_unitInterval hv
  obtain ⟨ySeq, hySeq⟩ := exists_seq_of_countable_unitInterval hh
  exact ⟨xSeq, ySeq,
    fun x hx ↦ not_ne_iff.mp (hxSeq x hx),
    fun y hy ↦ not_ne_iff.mp (hySeq y hy)⟩

private lemma measurableSet_off_grid {A : Set (I × I)} (hA : MeasurableSet A)
    (xSeq ySeq : ℕ → I) :
    MeasurableSet {p ∈ A | (∀ i, p.1 ≠ xSeq i) ∧ (∀ j, p.2 ≠ ySeq j)} := by
  have heq : {p ∈ A | (∀ i, p.1 ≠ xSeq i) ∧ (∀ j, p.2 ≠ ySeq j)} =
      A ∩ ((⋂ i, (Prod.fst ⁻¹' {xSeq i})ᶜ) ∩ (⋂ j, (Prod.snd ⁻¹' {ySeq j})ᶜ)) := by
    ext p
    simp only [mem_sep_iff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage,
      mem_singleton_iff]
  rw [heq]
  exact hA.inter
    ((MeasurableSet.iInter fun i ↦ (measurable_fst (measurableSet_singleton (xSeq i))).compl).inter
      (MeasurableSet.iInter fun j ↦ (measurable_snd (measurableSet_singleton (ySeq j))).compl))

private lemma crossSectionMeasure_off_grid_eq_zero {A : Set (I × I)} (hA : MeasurableSet A)
    {xSeq ySeq : ℕ → I}
    (hx : ∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0)
    (hy : ∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0) :
    crossSectionMeasure {p ∈ A | (∀ i, p.1 ≠ xSeq i) ∧ (∀ j, p.2 ≠ ySeq j)} = 0 := by
  let R := {p ∈ A | (∀ i, p.1 ≠ xSeq i) ∧ (∀ j, p.2 ≠ ySeq j)}
  have hv : ∀ x : I, volume (verticalSection R x) = 0 := fun x ↦ by
    by_cases hxi : ∀ i, x ≠ xSeq i
    · exact measure_mono_null (fun y hyR ↦ hyR.1) (hx x hxi)
    · rw [eq_empty_of_forall_notMem (s := verticalSection R x) fun y hyR ↦ hxi hyR.2.1,
        measure_empty]
  have hh : ∀ y : I, volume (horizontalSection R y) = 0 := fun y ↦ by
    by_cases hyj : ∀ j, y ≠ ySeq j
    · exact measure_mono_null (fun x hxR ↦ hxR.1) (hy y hyj)
    · rw [eq_empty_of_forall_notMem (s := horizontalSection R y) fun x hxR ↦ hyj hxR.2.2,
        measure_empty]
  change crossSectionMeasure R = 0
  rw [crossSectionMeasure_apply (measurableSet_off_grid hA xSeq ySeq),
    tsum_congr hv, tsum_congr hh, tsum_zero, add_zero]

/-- A subset `A ⊆ I × I` is a σ-finite Borel set for `crossSectionMeasure` if and only if `A` is
Borel measurable and both `{x : I | volume (verticalSection A x) ≠ 0}` and
`{y : I | volume (horizontalSection A y) ≠ 0}` are countable. -/
theorem isSigmaFiniteSet_crossSectionMeasure_iff {A : Set (I × I)} :
    IsSigmaFiniteSet crossSectionMeasure A ↔
      MeasurableSet A ∧
        {x : I | volume (verticalSection A x) ≠ 0}.Countable ∧
        {y : I | volume (horizontalSection A y) ≠ 0}.Countable := by
  refine ⟨fun hA ↦
    ⟨hA.measurableSet, countable_sections_of_isSigmaFiniteSet_crossSectionMeasure hA⟩,
    fun ⟨hA, hv, hh⟩ ↦ ?_⟩
  obtain ⟨xSeq, hxSeq⟩ := exists_seq_of_countable_unitInterval hv
  obtain ⟨ySeq, hySeq⟩ := exists_seq_of_countable_unitInterval hh
  have hx0 : ∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0 :=
    fun x hx ↦ not_ne_iff.mp (hxSeq x hx)
  have hy0 : ∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0 :=
    fun y hy ↦ not_ne_iff.mp (hySeq y hy)
  let R := {p ∈ A | (∀ i, p.1 ≠ xSeq i) ∧ (∀ j, p.2 ≠ ySeq j)}
  have hR_sf : IsSigmaFiniteSet crossSectionMeasure R :=
    IsSigmaFiniteSet.of_measure_lt_top (measurableSet_off_grid hA xSeq ySeq)
      (by rw [crossSectionMeasure_off_grid_eq_zero hA hx0 hy0]; exact ENNReal.zero_lt_top)
  have hVx_sf : IsSigmaFiniteSet crossSectionMeasure
      (⋃ i, A ∩ ({xSeq i} ×ˢ (Set.univ : Set I))) :=
    IsSigmaFiniteSet.iUnion fun i ↦
      (SigmaFiniteSets.verticalLine (xSeq i)).isSigmaFiniteSet.inter_right hA
  have hHy_sf : IsSigmaFiniteSet crossSectionMeasure
      (⋃ j, A ∩ ((Set.univ : Set I) ×ˢ {ySeq j})) :=
    IsSigmaFiniteSet.iUnion fun j ↦
      (SigmaFiniteSets.horizontalLine (ySeq j)).isSigmaFiniteSet.inter_right hA
  have hEq : A = R ∪ (⋃ i, A ∩ ({xSeq i} ×ˢ (Set.univ : Set I))) ∪
      (⋃ j, A ∩ ((Set.univ : Set I) ×ˢ {ySeq j})) := by
    refine Subset.antisymm (fun p hp ↦ ?_) ?_
    · by_cases hxi : ∃ i, p.1 = xSeq i
      · rcases hxi with ⟨i, hi⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hp, hi, trivial⟩))
      · by_cases hyj : ∃ j, p.2 = ySeq j
        · rcases hyj with ⟨j, hj⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, hp, trivial, hj⟩)
        · push Not at hxi hyj
          exact Or.inl (Or.inl ⟨hp, hxi, hyj⟩)
    · refine union_subset (union_subset (fun _ hp ↦ hp.1) ?_) ?_
      · exact iUnion_subset fun _ ↦ inter_subset_left
      · exact iUnion_subset fun _ ↦ inter_subset_left
  rw [hEq]
  exact (hR_sf.union hVx_sf).union hHy_sf

/-- The full unit square `Set.univ : Set (I × I)` is not σ-finite under `crossSectionMeasure`. -/
theorem not_isSigmaFiniteSet_univ_crossSectionMeasure :
    ¬ IsSigmaFiniteSet crossSectionMeasure (Set.univ : Set (I × I)) := by
  intro huniv
  have hcnt := (countable_sections_of_isSigmaFiniteSet_crossSectionMeasure huniv).1
  have hset : {x : I | volume (verticalSection (Set.univ : Set (I × I)) x) ≠ 0} = Set.univ := by
    ext x
    simp
  rw [hset] at hcnt
  have hvol : (volume : Measure I) Set.univ = 0 := hcnt.measure_zero volume
  simp at hvol

/-- The measure `crossSectionMeasure` on `I × I` is not `SigmaFinite`. -/
theorem not_sigmaFinite_crossSectionMeasure : ¬ SigmaFinite crossSectionMeasure :=
  fun hsf ↦ not_isSigmaFiniteSet_univ_crossSectionMeasure (@isSigmaFiniteSet_univ _ _ _ hsf)

end SigmaFiniteCharacterization

/-! ### 3. Bounded Linear Functional $T f = \sum_x \int f(x,y)y\,dy + \sum_y \int f(x,y)x\,dx$ -/

section CrossSectionFunctional

private lemma integrable_mul_snd_verticalSumMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Integrable (fun p : I × I ↦ (f : I × I → ℝ) p * (p.2 : ℝ)) verticalSumMeasure := by
  have hf : Integrable (f : I × I → ℝ) verticalSumMeasure :=
    (integrable_add_measure.mp (L1.integrable_coeFn f)).1
  have hm : AEStronglyMeasurable (fun p : I × I ↦ (f : I × I → ℝ) p * (p.2 : ℝ))
      verticalSumMeasure :=
    hf.aestronglyMeasurable.mul
      (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  refine hf.norm.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg p.2.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) p.2.2.2

private lemma integrable_mul_fst_horizontalSumMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Integrable (fun p : I × I ↦ (f : I × I → ℝ) p * (p.1 : ℝ)) horizontalSumMeasure := by
  have hf : Integrable (f : I × I → ℝ) horizontalSumMeasure :=
    (integrable_add_measure.mp (L1.integrable_coeFn f)).2
  have hm : AEStronglyMeasurable (fun p : I × I ↦ (f : I × I → ℝ) p * (p.1 : ℝ))
      horizontalSumMeasure :=
    hf.aestronglyMeasurable.mul
      (continuous_subtype_val.comp continuous_fst).aestronglyMeasurable
  refine hf.norm.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg p.1.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) p.1.2.2

private lemma integral_map_vertical_eq {g : I × I → ℝ}
    (hg : Integrable g verticalSumMeasure) (x : I) :
    ∫ p, g p ∂((volume : Measure I).map (fun y : I ↦ (x, y))) = ∫ y : I, g (x, y) := by
  have hgx : Integrable g ((volume : Measure I).map (fun y : I ↦ (x, y))) :=
    hg.mono_measure (Measure.le_sum (fun x' : I ↦ (volume : Measure I).map (fun y : I ↦ (x', y))) x)
  exact integral_map measurable_prodMk_left.aemeasurable hgx.aestronglyMeasurable

private lemma integral_map_horizontal_eq {g : I × I → ℝ}
    (hg : Integrable g horizontalSumMeasure) (y : I) :
    ∫ p, g p ∂((volume : Measure I).map (fun x : I ↦ (x, y))) = ∫ x : I, g (x, y) := by
  have hgy : Integrable g ((volume : Measure I).map (fun x : I ↦ (x, y))) :=
    hg.mono_measure (Measure.le_sum (fun y' : I ↦ (volume : Measure I).map (fun x : I ↦ (x, y'))) y)
  exact integral_map measurable_prodMk_right.aemeasurable hgy.aestronglyMeasurable

private lemma hasSum_vertical_integral_mul_snd (f : Lp ℝ 1 crossSectionMeasure) :
    HasSum (fun x : I ↦ ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ))
      (∫ p : I × I, (f : I × I → ℝ) p * (p.2 : ℝ) ∂verticalSumMeasure) := by
  have hg := integrable_mul_snd_verticalSumMeasure f
  simpa only [integral_map_vertical_eq hg] using hasSum_integral_measure hg

private lemma hasSum_horizontal_integral_mul_fst (f : Lp ℝ 1 crossSectionMeasure) :
    HasSum (fun y : I ↦ ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ))
      (∫ p : I × I, (f : I × I → ℝ) p * (p.1 : ℝ) ∂horizontalSumMeasure) := by
  have hg := integrable_mul_fst_horizontalSumMeasure f
  simpa only [integral_map_horizontal_eq hg] using hasSum_integral_measure hg

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, the family of weighted vertical-section integrals
`x ↦ ∫ y : I, |f (x, y) * y|` is summable over `I`. -/
theorem summable_abs_vertical_integral_crossSectionMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Summable (fun x : I ↦ |∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)|) := by
  have hg := integrable_mul_snd_verticalSumMeasure f
  have hsum := hg.summable_integral
  simp_rw [integral_map_vertical_eq hg.norm] at hsum
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) hsum
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm fun y : I ↦ (f : I × I → ℝ) (x, y) * (y : ℝ)

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, the family of weighted vertical-section integrals
`x ↦ ∫ y : I, f (x, y) * y` is summable over `I`. -/
theorem summable_vertical_integral_crossSectionMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Summable (fun x : I ↦ ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) :=
  (hasSum_vertical_integral_mul_snd f).summable

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, at most countably many `x : I` have nonzero
weighted vertical-section integral `∫ y : I, f (x, y) * y`. -/
theorem countable_support_vertical_integral_crossSectionMeasure
    (f : Lp ℝ 1 crossSectionMeasure) :
    {x : I | (∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) ≠ 0}.Countable :=
  (summable_vertical_integral_crossSectionMeasure f).countable_support

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, the family of weighted horizontal-section integrals
`y ↦ ∫ x : I, |f (x, y) * x|` is summable over `I`. -/
theorem summable_abs_horizontal_integral_crossSectionMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Summable (fun y : I ↦ |∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)|) := by
  have hg := integrable_mul_fst_horizontalSumMeasure f
  have hsum := hg.summable_integral
  simp_rw [integral_map_horizontal_eq hg.norm] at hsum
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_) hsum
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm fun x : I ↦ (f : I × I → ℝ) (x, y) * (x : ℝ)

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, the family of weighted horizontal-section integrals
`y ↦ ∫ x : I, f (x, y) * x` is summable over `I`. -/
theorem summable_horizontal_integral_crossSectionMeasure (f : Lp ℝ 1 crossSectionMeasure) :
    Summable (fun y : I ↦ ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)) :=
  (hasSum_horizontal_integral_mul_fst f).summable

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, at most countably many `y : I` have nonzero
weighted horizontal-section integral `∫ x : I, f (x, y) * x`. -/
theorem countable_support_horizontal_integral_crossSectionMeasure
    (f : Lp ℝ 1 crossSectionMeasure) :
    {y : I | (∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)) ≠ 0}.Countable :=
  (summable_horizontal_integral_crossSectionMeasure f).countable_support

private lemma integrable_vertical_of_verticalSumMeasure {g : I × I → ℝ}
    (hg : Integrable g verticalSumMeasure) (x : I) :
    Integrable (fun y : I ↦ g (x, y)) volume := by
  have hm := hg.mono_measure
    (Measure.le_sum (fun x' : I ↦ (volume : Measure I).map (fun y : I ↦ (x', y))) x)
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp hm

private lemma integrable_horizontal_of_horizontalSumMeasure {g : I × I → ℝ}
    (hg : Integrable g horizontalSumMeasure) (y : I) :
    Integrable (fun x : I ↦ g (x, y)) volume := by
  have hm := hg.mono_measure
    (Measure.le_sum (fun y' : I ↦ (volume : Measure I).map (fun x : I ↦ (x, y'))) y)
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_prodMk_right.aemeasurable).mp hm

/-- For every `f : Lp ℝ 1 crossSectionMeasure`, the sum of the absolute values of all weighted
vertical-section and horizontal-section integrals of `f` is bounded by `‖f‖`. -/
theorem tsum_abs_vertical_add_horizontal_le_norm (f : Lp ℝ 1 crossSectionMeasure) :
    (∑' x : I, |∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)|) +
      (∑' y : I, |∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)|) ≤ ‖f‖ := by
  have hfi := integrable_add_measure.mp (L1.integrable_coeFn f).norm
  have hfv : Summable (fun x : I ↦ ∫ y : I, ‖(f : I × I → ℝ) (x, y)‖) := by
    simpa only [integral_map_vertical_eq hfi.1] using (hasSum_integral_measure hfi.1).summable
  have hfh : Summable (fun y : I ↦ ∫ x : I, ‖(f : I × I → ℝ) (x, y)‖) := by
    simpa only [integral_map_horizontal_eq hfi.2] using (hasSum_integral_measure hfi.2).summable
  have hv_le : (∑' x : I, |∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)|) ≤
      ∫ p : I × I, ‖(f : I × I → ℝ) p‖ ∂verticalSumMeasure := by
    rw [integral_sum_measure hfi.1]
    simp_rw [integral_map_vertical_eq hfi.1]
    refine (summable_abs_vertical_integral_crossSectionMeasure f).tsum_le_tsum (fun x ↦ ?_) hfv
    have hfx := integrable_vertical_of_verticalSumMeasure hfi.1 x
    have hgx := integrable_vertical_of_verticalSumMeasure
      (integrable_mul_snd_verticalSumMeasure f).norm x
    calc |∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)|
        ≤ ∫ y : I, ‖(f : I × I → ℝ) (x, y) * (y : ℝ)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun y : I ↦ (f : I × I → ℝ) (x, y) * (y : ℝ)
      _ ≤ ∫ y : I, ‖(f : I × I → ℝ) (x, y)‖ :=
          integral_mono hgx hfx fun y ↦ by
            rw [norm_mul, Real.norm_of_nonneg y.2.1]
            exact mul_le_of_le_one_right (norm_nonneg _) y.2.2
  have hh_le : (∑' y : I, |∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)|) ≤
      ∫ p : I × I, ‖(f : I × I → ℝ) p‖ ∂horizontalSumMeasure := by
    rw [integral_sum_measure hfi.2]
    simp_rw [integral_map_horizontal_eq hfi.2]
    refine (summable_abs_horizontal_integral_crossSectionMeasure f).tsum_le_tsum (fun y ↦ ?_) hfh
    have hfy := integrable_horizontal_of_horizontalSumMeasure hfi.2 y
    have hgy := integrable_horizontal_of_horizontalSumMeasure
      (integrable_mul_fst_horizontalSumMeasure f).norm y
    calc |∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)|
        ≤ ∫ x : I, ‖(f : I × I → ℝ) (x, y) * (x : ℝ)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun x : I ↦ (f : I × I → ℝ) (x, y) * (x : ℝ)
      _ ≤ ∫ x : I, ‖(f : I × I → ℝ) (x, y)‖ :=
          integral_mono hgy hfy fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg x.2.1]
            exact mul_le_of_le_one_right (norm_nonneg _) x.2.2
  calc (∑' x : I, |∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)|) +
        (∑' y : I, |∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)|)
      ≤ (∫ p : I × I, ‖(f : I × I → ℝ) p‖ ∂verticalSumMeasure) +
          (∫ p : I × I, ‖(f : I × I → ℝ) p‖ ∂horizontalSumMeasure) := add_le_add hv_le hh_le
    _ = ∫ p : I × I, ‖(f : I × I → ℝ) p‖ ∂crossSectionMeasure :=
        (integral_add_measure hfi.1 hfi.2).symm
    _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm

private lemma crossSectionFunctional_sum_add (f₁ f₂ : Lp ℝ 1 crossSectionMeasure) :
    ((∑' x : I, ∫ y : I, ((f₁ + f₂ : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, ((f₁ + f₂ : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) (x, y) * (x : ℝ))) =
    ((∑' x : I, ∫ y : I, (f₁ : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, (f₁ : I × I → ℝ) (x, y) * (x : ℝ))) +
    ((∑' x : I, ∫ y : I, (f₂ : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, (f₂ : I × I → ℝ) (x, y) * (x : ℝ))) := by
  rw [(hasSum_vertical_integral_mul_snd (f₁ + f₂)).tsum_eq,
    (hasSum_horizontal_integral_mul_fst (f₁ + f₂)).tsum_eq,
    (hasSum_vertical_integral_mul_snd f₁).tsum_eq,
    (hasSum_horizontal_integral_mul_fst f₁).tsum_eq,
    (hasSum_vertical_integral_mul_snd f₂).tsum_eq,
    (hasSum_horizontal_integral_mul_fst f₂).tsum_eq]
  have hae := Lp.coeFn_add f₁ f₂
  have hae_v : ∀ᵐ p ∂verticalSumMeasure,
      ((f₁ + f₂ : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) p * (p.2 : ℝ) =
        (f₁ : I × I → ℝ) p * (p.2 : ℝ) + (f₂ : I × I → ℝ) p * (p.2 : ℝ) := by
    filter_upwards [ae_mono (Measure.le_add_right le_rfl) hae] with p hp
    rw [hp, Pi.add_apply, add_mul]
  have hae_h : ∀ᵐ p ∂horizontalSumMeasure,
      ((f₁ + f₂ : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) p * (p.1 : ℝ) =
        (f₁ : I × I → ℝ) p * (p.1 : ℝ) + (f₂ : I × I → ℝ) p * (p.1 : ℝ) := by
    filter_upwards [ae_mono (Measure.le_add_left le_rfl) hae] with p hp
    rw [hp, Pi.add_apply, add_mul]
  rw [integral_congr_ae hae_v,
    integral_add (integrable_mul_snd_verticalSumMeasure f₁)
      (integrable_mul_snd_verticalSumMeasure f₂),
    integral_congr_ae hae_h,
    integral_add (integrable_mul_fst_horizontalSumMeasure f₁)
      (integrable_mul_fst_horizontalSumMeasure f₂)]
  ring

private lemma crossSectionFunctional_sum_smul (c : ℝ) (f : Lp ℝ 1 crossSectionMeasure) :
    ((∑' x : I, ∫ y : I, ((c • f : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, ((c • f : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) (x, y) * (x : ℝ))) =
    c * ((∑' x : I, ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ))) := by
  rw [(hasSum_vertical_integral_mul_snd (c • f)).tsum_eq,
    (hasSum_horizontal_integral_mul_fst (c • f)).tsum_eq,
    (hasSum_vertical_integral_mul_snd f).tsum_eq,
    (hasSum_horizontal_integral_mul_fst f).tsum_eq]
  have hae := Lp.coeFn_smul c f
  have hae_v : ∀ᵐ p ∂verticalSumMeasure,
      ((c • f : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) p * (p.2 : ℝ) =
        c * ((f : I × I → ℝ) p * (p.2 : ℝ)) := by
    filter_upwards [ae_mono (Measure.le_add_right le_rfl) hae] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hae_h : ∀ᵐ p ∂horizontalSumMeasure,
      ((c • f : Lp ℝ 1 crossSectionMeasure) : I × I → ℝ) p * (p.1 : ℝ) =
        c * ((f : I × I → ℝ) p * (p.1 : ℝ)) := by
    filter_upwards [ae_mono (Measure.le_add_left le_rfl) hae] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae_v, integral_const_mul,
    integral_congr_ae hae_h, integral_const_mul, mul_add]

private lemma abs_tsum_le_tsum_abs_of_summable {g : I → ℝ} (hg : Summable g)
    (hga : Summable fun x ↦ |g x|) : |∑' x : I, g x| ≤ ∑' x : I, |g x| :=
  abs_le.mpr
    ⟨neg_le.mp ((tsum_neg (f := g)).symm.trans_le
      (hg.neg.tsum_le_tsum (fun x ↦ neg_le_abs (g x)) hga)),
      hg.tsum_le_tsum (fun x ↦ le_abs_self (g x)) hga⟩

private lemma abs_crossSectionFunctional_sum_le (f : Lp ℝ 1 crossSectionMeasure) :
    |(∑' x : I, ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) +
      (∑' y : I, ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ))| ≤ ‖f‖ :=
  (abs_add_le _ _).trans <|
    (add_le_add
      (abs_tsum_le_tsum_abs_of_summable (summable_vertical_integral_crossSectionMeasure f)
        (summable_abs_vertical_integral_crossSectionMeasure f))
      (abs_tsum_le_tsum_abs_of_summable (summable_horizontal_integral_crossSectionMeasure f)
        (summable_abs_horizontal_integral_crossSectionMeasure f))).trans
      (tsum_abs_vertical_add_horizontal_le_norm f)

/-- The continuous linear functional `T` on `Lp ℝ 1 crossSectionMeasure` given by
`Tf = (∑' x : I, ∫ y : I, f (x, y) * y) + (∑' y : I, ∫ x : I, f (x, y) * x)`. -/
def crossSectionFunctional : StrongDual ℝ (Lp ℝ 1 crossSectionMeasure) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (∑' x : I, ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) +
          (∑' y : I, ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ))
      map_add' := fun f₁ f₂ ↦ by exact crossSectionFunctional_sum_add f₁ f₂
      map_smul' := fun c f ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using crossSectionFunctional_sum_smul c f }
    1
    fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        abs_crossSectionFunctional_sum_le f

@[simp, grind =]
theorem crossSectionFunctional_apply (f : Lp ℝ 1 crossSectionMeasure) :
    crossSectionFunctional f =
      (∑' x : I, ∫ y : I, (f : I × I → ℝ) (x, y) * (y : ℝ)) +
        (∑' y : I, ∫ x : I, (f : I × I → ℝ) (x, y) * (x : ℝ)) := rfl

/-- Norm bound `|crossSectionFunctional f| ≤ ‖f‖` for every `f : Lp ℝ 1 crossSectionMeasure`. -/
theorem abs_crossSectionFunctional_apply_le (f : Lp ℝ 1 crossSectionMeasure) :
    |crossSectionFunctional f| ≤ ‖f‖ := by
  exact abs_crossSectionFunctional_sum_le f

private lemma crossSectionFunctional_indicatorConstLp_vertical (x₀ : I) {E : Set I}
    (hE : MeasurableSet E) :
    crossSectionFunctional
        (indicatorConstLp 1 ((measurableSet_singleton x₀).prod hE)
          (by
            rw [crossSectionMeasure_singleton_prod x₀ hE]
            exact measure_ne_top volume E) (1 : ℝ)) =
      ∫ y in E, (y : ℝ) ∂volume := by
  let S : Set (I × I) := {x₀} ×ˢ E
  have hSm : MeasurableSet S := (measurableSet_singleton x₀).prod hE
  have hSfin : crossSectionMeasure S ≠ ∞ := by
    rw [crossSectionMeasure_singleton_prod x₀ hE]
    exact measure_ne_top volume E
  let f : Lp ℝ 1 crossSectionMeasure := indicatorConstLp 1 hSm hSfin (1 : ℝ)
  have hcoe : (f : I × I → ℝ) =ᵐ[crossSectionMeasure] S.indicator fun _ ↦ (1 : ℝ) :=
    indicatorConstLp_coeFn
  have hv_int : ∫ p : I × I, (f : I × I → ℝ) p * (p.2 : ℝ) ∂verticalSumMeasure =
      ∫ y in E, (y : ℝ) ∂volume := by
    have hae_v : ∀ᵐ p ∂verticalSumMeasure,
        (f : I × I → ℝ) p * (p.2 : ℝ) = S.indicator (fun q : I × I ↦ (q.2 : ℝ)) p := by
      filter_upwards [ae_mono (Measure.le_add_right le_rfl) hcoe] with p hp
      rw [hp]
      by_cases hpS : p ∈ S <;> simp [hpS]
    have hg : Integrable (S.indicator fun q : I × I ↦ (q.2 : ℝ)) verticalSumMeasure :=
      (integrable_mul_snd_verticalSumMeasure f).congr hae_v
    rw [integral_congr_ae hae_v, integral_sum_measure hg]
    simp_rw [integral_map_vertical_eq hg]
    have hterm : ∀ x : I,
        ∫ y : I, S.indicator (fun q : I × I ↦ (q.2 : ℝ)) (x, y) =
          if x = x₀ then ∫ y in E, (y : ℝ) ∂volume else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        have heq : (fun y : I ↦ S.indicator (fun q : I × I ↦ (q.2 : ℝ)) (x, y)) =
            E.indicator fun y : I ↦ (y : ℝ) := by
          ext y
          by_cases hy : y ∈ E <;> simp [S, hy]
        rw [ite_eq_left rfl, heq, integral_indicator hE]
      · have heq : (fun y : I ↦ S.indicator (fun q : I × I ↦ (q.2 : ℝ)) (x, y)) = 0 := by
          ext y
          simp [S, hx]
        rw [ite_eq_right hx, heq, Pi.zero_def, integral_zero]
    simp [hterm]
  have hh_int : ∫ p : I × I, (f : I × I → ℝ) p * (p.1 : ℝ) ∂horizontalSumMeasure = 0 := by
    have hae_h : ∀ᵐ p ∂horizontalSumMeasure,
        (f : I × I → ℝ) p * (p.1 : ℝ) = S.indicator (fun q : I × I ↦ (q.1 : ℝ)) p := by
      filter_upwards [ae_mono (Measure.le_add_left le_rfl) hcoe] with p hp
      rw [hp]
      by_cases hpS : p ∈ S <;> simp [hpS]
    have hg : Integrable (S.indicator fun q : I × I ↦ (q.1 : ℝ)) horizontalSumMeasure :=
      (integrable_mul_fst_horizontalSumMeasure f).congr hae_h
    rw [integral_congr_ae hae_h, integral_sum_measure hg]
    simp_rw [integral_map_horizontal_eq hg]
    have hterm : ∀ y : I, ∫ x : I, S.indicator (fun q : I × I ↦ (q.1 : ℝ)) (x, y) = 0 := by
      intro y
      have hae0 : (fun x : I ↦ S.indicator (fun q : I × I ↦ (q.1 : ℝ)) (x, y)) =ᵐ[volume] 0 := by
        filter_upwards [Measure.ae_ne volume x₀] with x hx
        simp [S, hx]
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
    simp [hterm]
  change crossSectionFunctional f = ∫ y in E, (y : ℝ) ∂volume
  rw [crossSectionFunctional_apply, (hasSum_vertical_integral_mul_snd f).tsum_eq,
    (hasSum_horizontal_integral_mul_fst f).tsum_eq, hv_int, hh_int, add_zero]

/-- The operator norm of `crossSectionFunctional` equals `1`. -/
@[simp]
theorem norm_crossSectionFunctional : ‖crossSectionFunctional‖ = 1 := by
  have hle : ‖crossSectionFunctional‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa only [Real.norm_eq_abs, one_mul] using abs_crossSectionFunctional_apply_le f
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have h0 : 0 ≤ ‖crossSectionFunctional‖ := norm_nonneg _
  let c : ℝ := (1 + ‖crossSectionFunctional‖) / 2
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hc_gt : ‖crossSectionFunctional‖ < c := by dsimp [c]; linarith
  let a : I := ⟨c, hc0, hc1.le⟩
  let E : Set I := Set.Icc a 1
  have hE : MeasurableSet E := measurableSet_Icc
  let f : Lp ℝ 1 crossSectionMeasure :=
    indicatorConstLp 1 ((measurableSet_singleton (0 : I)).prod hE)
      (by rw [crossSectionMeasure_singleton_prod 0 hE]; exact measure_ne_top volume E) (1 : ℝ)
  have hvol : (volume : Measure I) E = ENNReal.ofReal (1 - c) := by
    simp [E, a]
  have hnorm : ‖f‖ = 1 - c := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real_def,
      crossSectionMeasure_singleton_prod 0 hE, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hc1.le)]
  have hint_id : IntegrableOn (fun y : I ↦ (y : ℝ)) E volume :=
    (Integrable.mono' (integrable_const (1 : ℝ))
      (continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)).integrableOn
  have hlow : c * (1 - c) ≤ ∫ y in E, (y : ℝ) ∂volume := by
    have hconst : ∫ _ in E, c ∂volume = c * (1 - c) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hc1.le), mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [hvol])) hint_id hE fun y hy ↦ hy.1
  have hup : crossSectionFunctional f ≤ ‖crossSectionFunctional‖ * ‖f‖ :=
    (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using crossSectionFunctional.le_opNorm f)
  rw [crossSectionFunctional_indicatorConstLp_vertical 0 hE, hnorm] at hup
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  nlinarith

end CrossSectionFunctional

/-! ### 4. Discrepancy Witness and Repaired Measure Germ `crossSectionGerm` -/

section CrossSectionGerm

attribute [local instance] Classical.propDecidable

/-- For any sequences `xSeq ySeq : ℕ → I` and any point `p : I × I`, the literal three-way
disjunction `(∀ i, p.1 ≠ xSeq i) ∨ (∀ j, p.2 ≠ ySeq j) ∨ (∃ i j, p = (xSeq i, ySeq j))` holds
unconditionally. -/
theorem crossSection_literal_or_condition_trivial (xSeq ySeq : ℕ → I) (p : I × I) :
    (∀ i, p.1 ≠ xSeq i) ∨ (∀ j, p.2 ≠ ySeq j) ∨ (∃ i j, p = (xSeq i, ySeq j)) := by
  by_cases hx : ∃ i, p.1 = xSeq i
  · by_cases hy : ∃ j, p.2 = ySeq j
    · rcases hx with ⟨i, hi⟩
      rcases hy with ⟨j, hj⟩
      exact Or.inr (Or.inr ⟨i, j, Prod.ext hi hj⟩)
    · push Not at hy
      exact Or.inr (Or.inl hy)
  · push Not at hx
    exact Or.inl hx

/-- Literal piecewise formula with `∨` between `(∀ i, p.1.1 ≠ xSeq i)` and `(∀ j, p.1.2 ≠ ySeq j)`
on `A : SigmaFiniteSets crossSectionMeasure`. -/
def crossSectionLiteralOrSliceFn (A : SigmaFiniteSets crossSectionMeasure) (xSeq ySeq : ℕ → I)
    (p : ↥A) : EReal :=
  if (∀ i, p.1.1 ≠ xSeq i) ∨ (∀ j, p.1.2 ≠ ySeq j) ∨ (∃ i j, p.1 = (xSeq i, ySeq j)) then
    0
  else if ∃ i, p.1.1 = xSeq i then
    ((p.1.2 : ℝ) : EReal)
  else
    ((p.1.1 : ℝ) : EReal)

/-- Because `crossSection_literal_or_condition_trivial` holds at every point, the literal
`∨`-formula evaluates identically to `0`. -/
@[simp]
theorem crossSectionLiteralOrSliceFn_eq_zero (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) (p : ↥A) :
    crossSectionLiteralOrSliceFn A xSeq ySeq p = 0 :=
  ite_eq_left (crossSection_literal_or_condition_trivial xSeq ySeq p.1)

/-- Indicator in `Lp ℝ 1 crossSectionMeasure` of the vertical fiber `{(0 : I)} ×ˢ Set.univ`. -/
def crossSectionZeroLineIndicator : Lp ℝ 1 crossSectionMeasure :=
  indicatorConstLp 1 ((measurableSet_singleton (0 : I)).prod MeasurableSet.univ)
    (by simp) (1 : ℝ)

/-- Unfolding equation for `MeasureTheory.crossSectionZeroLineIndicator`. -/
theorem crossSectionZeroLineIndicator_def :
    crossSectionZeroLineIndicator =
      indicatorConstLp 1 ((measurableSet_singleton (0 : I)).prod MeasurableSet.univ)
        (by simp) (1 : ℝ) :=
  rfl

private lemma integral_unitInterval_coe : ∫ y : I, (y : ℝ) ∂volume = 1 / 2 := by
  have hint : Integrable (fun y : I ↦ (y : ℝ)) volume :=
    Integrable.mono' (integrable_const (1 : ℝ)) continuous_subtype_val.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)
  have hsymm : ∫ y : I, ((unitInterval.symm y : I) : ℝ) ∂volume = ∫ y : I, (y : ℝ) ∂volume :=
    unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding fun y : I ↦ (y : ℝ)
  have hsub : ∫ y : I, ((unitInterval.symm y : I) : ℝ) ∂volume =
      1 - ∫ y : I, (y : ℝ) ∂volume := by
    simp_rw [unitInterval.coe_symm_eq]
    rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  linarith

/-- Evaluating `crossSectionFunctional` on `crossSectionZeroLineIndicator` gives `1 / 2`. -/
theorem crossSectionFunctional_zeroLineIndicator :
    crossSectionFunctional crossSectionZeroLineIndicator = 1 / 2 := by
  rw [crossSectionZeroLineIndicator_def,
    crossSectionFunctional_indicatorConstLp_vertical (0 : I) MeasurableSet.univ,
    Measure.restrict_univ, integral_unitInterval_coe]

/-- `crossSectionFunctional` is nonzero in `StrongDual ℝ (Lp ℝ 1 crossSectionMeasure)`. -/
theorem crossSectionFunctional_ne_zero : crossSectionFunctional ≠ 0 := by
  intro h0
  have h := congrArg (fun T : StrongDual ℝ (Lp ℝ 1 crossSectionMeasure) ↦
    T crossSectionZeroLineIndicator) h0
  rw [crossSectionFunctional_zeroLineIndicator, zero_apply] at h
  norm_num at h

/-- The zero germ `0 : MeasureGerm crossSectionMeasure` (which corresponds to the identically zero
literal `∨`-formula) does not represent `crossSectionFunctional`. -/
theorem zero_germ_toDual_ne_crossSectionFunctional :
    (0 : MeasureGerm crossSectionMeasure).toDual ≠ crossSectionFunctional := by
  have h0 : (0 : MeasureGerm crossSectionMeasure).toDual = 0 := by
    rw [← norm_eq_zero, MeasureGerm.norm_toDual, MeasureGerm.norm_zero]
  rw [h0]
  exact crossSectionFunctional_ne_zero.symm

/-- Repaired piecewise extended-real slice function `g_A` on
`A : SigmaFiniteSets crossSectionMeasure` associated with null-section sequences
`xSeq ySeq : ℕ → I`: equal to `0` when both `p.1.1 ≠ xSeq i` for all `i` and `p.1.2 ≠ ySeq j` for
all `j`, or when `p.1 = (xSeq i, ySeq j)` for some `(i, j)`; equal to `p.1.2` when
`p.1.1 = xSeq i` for some `i` and `p.1.2 ≠ ySeq j` for all `j`; and equal to `p.1.1` when
`p.1.1 ≠ xSeq i` for all `i` and `p.1.2 = ySeq j` for some `j`. -/
def crossSectionSliceFn (A : SigmaFiniteSets crossSectionMeasure) (xSeq ySeq : ℕ → I)
    (p : ↥A) : EReal :=
  if ((∀ i, p.1.1 ≠ xSeq i) ∧ (∀ j, p.1.2 ≠ ySeq j)) ∨ (∃ i j, p.1 = (xSeq i, ySeq j)) then
    0
  else if ∃ i, p.1.1 = xSeq i then
    ((p.1.2 : ℝ) : EReal)
  else
    ((p.1.1 : ℝ) : EReal)

/-- Unfolding equation for `MeasureTheory.crossSectionSliceFn`. -/
theorem crossSectionSliceFn_def (A : SigmaFiniteSets crossSectionMeasure) (xSeq ySeq : ℕ → I)
    (p : ↥A) :
    crossSectionSliceFn A xSeq ySeq p =
      if ((∀ i, p.1.1 ≠ xSeq i) ∧ (∀ j, p.1.2 ≠ ySeq j)) ∨ (∃ i j, p.1 = (xSeq i, ySeq j)) then
        0
      else if ∃ i, p.1.1 = xSeq i then
        ((p.1.2 : ℝ) : EReal)
      else
        ((p.1.1 : ℝ) : EReal) :=
  rfl

/-- Logical characterization of the second branch of `crossSectionSliceFn`: the first condition is
false and `∃ i, p.1.1 = xSeq i` holds if and only if `(∃ i, p.1.1 = xSeq i)` and
`(∀ j, p.1.2 ≠ ySeq j)`. -/
theorem crossSectionSliceFn_snd_branch_iff (xSeq ySeq : ℕ → I) (q : I × I) :
    (¬ (((∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)) ∨ (∃ i j, q = (xSeq i, ySeq j))) ∧
        (∃ i, q.1 = xSeq i)) ↔
      (∃ i, q.1 = xSeq i) ∧ (∀ j, q.2 ≠ ySeq j) := by
  constructor
  · rintro ⟨hnot, ⟨i, hi⟩⟩
    refine ⟨⟨i, hi⟩, fun j hj ↦ hnot (Or.inr ⟨i, j, Prod.ext hi hj⟩)⟩
  · rintro ⟨⟨i, hi⟩, hy⟩
    refine ⟨?_, ⟨i, hi⟩⟩
    rintro (⟨hx, -⟩ | ⟨i', j, hq⟩)
    · exact hx i hi
    · exact hy j (congrArg Prod.snd hq)

/-- Logical characterization of the final `else` branch of `crossSectionSliceFn`: both the first
and second conditions fail if and only if `(∀ i, q.1 ≠ xSeq i) ∧ (∃ j, q.2 = ySeq j)`. -/
theorem crossSectionSliceFn_fst_branch_iff (xSeq ySeq : ℕ → I) (q : I × I) :
    (¬ (((∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)) ∨ (∃ i j, q = (xSeq i, ySeq j))) ∧
        ¬ (∃ i, q.1 = xSeq i)) ↔
      (∀ i, q.1 ≠ xSeq i) ∧ (∃ j, q.2 = ySeq j) := by
  constructor
  · rintro ⟨hnot, hnx⟩
    push Not at hnx
    refine ⟨hnx, ?_⟩
    by_contra hny
    push Not at hny
    exact hnot (Or.inl ⟨hnx, hny⟩)
  · rintro ⟨hx, ⟨j, hj⟩⟩
    refine ⟨?_, fun ⟨i, hi⟩ ↦ hx i hi⟩
    rintro (⟨-, hy⟩ | ⟨i, _, hq⟩)
    · exact hy j hj
    · exact hx i (congrArg Prod.fst hq)

/-- Case 1 of `crossSectionSliceFn`: evaluates to `0` off all `xSeq i` and `ySeq j`. -/
theorem crossSectionSliceFn_eq_zero_of_forall_ne (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) {p : ↥A}
    (hx : ∀ i, p.1.1 ≠ xSeq i) (hy : ∀ j, p.1.2 ≠ ySeq j) :
    crossSectionSliceFn A xSeq ySeq p = 0 :=
  ite_eq_left (Or.inl ⟨hx, hy⟩)

/-- Case 2 of `crossSectionSliceFn`: evaluates to `0` on the grid `(xSeq i, ySeq j)`. -/
theorem crossSectionSliceFn_eq_zero_of_mem_grid (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) {p : ↥A} (hgrid : ∃ i j, p.1 = (xSeq i, ySeq j)) :
    crossSectionSliceFn A xSeq ySeq p = 0 :=
  ite_eq_left (Or.inr hgrid)

/-- Case 3 of `crossSectionSliceFn`: evaluates to `((p.1.2 : ℝ) : EReal)` when `p.1.1 = xSeq i` for
some `i` and `p.1.2 ≠ ySeq j` for all `j`. -/
theorem crossSectionSliceFn_eq_snd (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) {p : ↥A}
    (hx : ∃ i, p.1.1 = xSeq i) (hy : ∀ j, p.1.2 ≠ ySeq j) :
    crossSectionSliceFn A xSeq ySeq p = ((p.1.2 : ℝ) : EReal) := by
  obtain ⟨hnot, hx'⟩ := (crossSectionSliceFn_snd_branch_iff xSeq ySeq p.1).mpr ⟨hx, hy⟩
  rw [crossSectionSliceFn_def, ite_eq_right hnot, ite_eq_left hx']

/-- Case 4 of `crossSectionSliceFn`: evaluates to `((p.1.1 : ℝ) : EReal)` when `p.1.1 ≠ xSeq i` for
all `i` and `p.1.2 = ySeq j` for some `j`. -/
theorem crossSectionSliceFn_eq_fst (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) {p : ↥A}
    (hx : ∀ i, p.1.1 ≠ xSeq i) (hy : ∃ j, p.1.2 = ySeq j) :
    crossSectionSliceFn A xSeq ySeq p = ((p.1.1 : ℝ) : EReal) := by
  obtain ⟨hnot, hnx⟩ := (crossSectionSliceFn_fst_branch_iff xSeq ySeq p.1).mpr ⟨hx, hy⟩
  rw [crossSectionSliceFn_def, ite_eq_right hnot, ite_eq_right hnx]

private lemma measurableSet_zero_branch (xSeq ySeq : ℕ → I) :
    MeasurableSet {q : I × I |
      ((∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)) ∨ (∃ i j, q = (xSeq i, ySeq j))} := by
  have heq : {q : I × I |
      ((∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)) ∨ (∃ i j, q = (xSeq i, ySeq j))} =
      ((⋂ i, (Prod.fst ⁻¹' {xSeq i})ᶜ) ∩ (⋂ j, (Prod.snd ⁻¹' {ySeq j})ᶜ)) ∪
        ⋃ i, ⋃ j, {(xSeq i, ySeq j)} := by
    ext q
    simp [eq_comm]
  rw [heq]
  refine ((MeasurableSet.iInter fun i ↦
      (measurable_fst (measurableSet_singleton (xSeq i))).compl).inter
    (MeasurableSet.iInter fun j ↦
      (measurable_snd (measurableSet_singleton (ySeq j))).compl)).union ?_
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    measurableSet_singleton (xSeq i, ySeq j)

private lemma measurableSet_fst_mem_seq (xSeq : ℕ → I) :
    MeasurableSet {q : I × I | ∃ i, q.1 = xSeq i} := by
  have heq : {q : I × I | ∃ i, q.1 = xSeq i} = ⋃ i, Prod.fst ⁻¹' {xSeq i} := by
    ext q
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurable_fst (measurableSet_singleton (xSeq i))

/-- Subspace Borel measurability of `crossSectionSliceFn A xSeq ySeq` on `↥A`. -/
theorem measurable_crossSectionSliceFn (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) :
    Measurable (crossSectionSliceFn A xSeq ySeq) := by
  have hs₀ : MeasurableSet {p : ↥A |
      ((∀ i, p.1.1 ≠ xSeq i) ∧ (∀ j, p.1.2 ≠ ySeq j)) ∨ (∃ i j, p.1 = (xSeq i, ySeq j))} :=
    measurable_subtype_coe (measurableSet_zero_branch xSeq ySeq)
  have hs_x : MeasurableSet {p : ↥A | ∃ i, p.1.1 = xSeq i} :=
    measurable_subtype_coe (measurableSet_fst_mem_seq xSeq)
  have hm_fst : Measurable fun p : ↥A ↦ ((p.1.1 : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_subtype_coe))
  have hm_snd : Measurable fun p : ↥A ↦ ((p.1.2 : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp (measurable_subtype_coe.comp
      (measurable_snd.comp measurable_subtype_coe))
  exact Measurable.ite hs₀ measurable_const (Measurable.ite hs_x hm_snd hm_fst)

/-- Pointwise bound `(crossSectionSliceFn A xSeq ySeq p).abs ≤ 1` for every `p : ↥A`. -/
theorem abs_crossSectionSliceFn_le_one (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) (p : ↥A) :
    (crossSectionSliceFn A xSeq ySeq p).abs ≤ 1 := by
  rw [crossSectionSliceFn_def]
  split_ifs
  · simp
  · rw [EReal.abs_def, abs_of_nonneg p.1.2.2.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal p.1.2.2.2
  · rw [EReal.abs_def, abs_of_nonneg p.1.1.2.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal p.1.1.2.2

private lemma crossSectionSliceFn_ae_eq_on_le
    {A B C : SigmaFiniteSets crossSectionMeasure} (hCA : C ≤ A) (hCB : C ≤ B)
    {xSeq ySeq xSeq' ySeq' : ℕ → I}
    (hxA : ∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0)
    (hyA : ∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0)
    (hxB : ∀ x, (∀ i, x ≠ xSeq' i) → volume (verticalSection B x) = 0)
    (hyB : ∀ y, (∀ j, y ≠ ySeq' j) → volume (horizontalSection B y) = 0) :
    (fun p : ↥C ↦ crossSectionSliceFn A xSeq ySeq ⟨p.1, hCA p.2⟩) =ᵐ[C.subMeasure]
      (fun p : ↥C ↦ crossSectionSliceFn B xSeq' ySeq' ⟨p.1, hCB p.2⟩) := by
  let R_A := {q ∈ (A : Set (I × I)) | (∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)}
  let R_B := {q ∈ (B : Set (I × I)) | (∀ i, q.1 ≠ xSeq' i) ∧ (∀ j, q.2 ≠ ySeq' j)}
  let G_AA : Set (I × I) := Set.range xSeq ×ˢ Set.range ySeq
  let G_BB : Set (I × I) := Set.range xSeq' ×ˢ Set.range ySeq'
  let G_AB : Set (I × I) := Set.range xSeq ×ˢ Set.range ySeq'
  let G_BA : Set (I × I) := Set.range xSeq' ×ˢ Set.range ySeq
  let N : Set (I × I) := R_A ∪ R_B ∪ G_AA ∪ G_BB ∪ G_AB ∪ G_BA
  have hRA : crossSectionMeasure R_A = 0 :=
    crossSectionMeasure_off_grid_eq_zero A.measurableSet_coe hxA hyA
  have hRB : crossSectionMeasure R_B = 0 :=
    crossSectionMeasure_off_grid_eq_zero B.measurableSet_coe hxB hyB
  have hGAA : crossSectionMeasure G_AA = 0 :=
    crossSectionMeasure_eq_zero_of_countable ((countable_range xSeq).prod (countable_range ySeq))
  have hGBB : crossSectionMeasure G_BB = 0 :=
    crossSectionMeasure_eq_zero_of_countable ((countable_range xSeq').prod (countable_range ySeq'))
  have hGAB : crossSectionMeasure G_AB = 0 :=
    crossSectionMeasure_eq_zero_of_countable ((countable_range xSeq).prod (countable_range ySeq'))
  have hGBA : crossSectionMeasure G_BA = 0 :=
    crossSectionMeasure_eq_zero_of_countable ((countable_range xSeq').prod (countable_range ySeq))
  have hN : crossSectionMeasure N = 0 := by
    dsimp only [N]
    refine measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null hRA hRB) hGAA) hGBB) hGAB) hGBA
  rw [EventuallyEq, ae_iff, C.subMeasure_apply]
  refine measure_mono_null (fun q hq ↦ ?_) hN
  rcases hq with ⟨p, hp_ne, rfl⟩
  by_contra hnotN
  have hnRA : p.1 ∉ R_A := fun h ↦ hnotN (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hnRB : p.1 ∉ R_B := fun h ↦ hnotN (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hnGAA : p.1 ∉ G_AA := fun h ↦ hnotN (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hnGBB : p.1 ∉ G_BB := fun h ↦ hnotN (Or.inl (Or.inl (Or.inr h)))
  have hnGAB : p.1 ∉ G_AB := fun h ↦ hnotN (Or.inl (Or.inr h))
  have hnGBA : p.1 ∉ G_BA := fun h ↦ hnotN (Or.inr h)
  have hA_or : (∃ i, p.1.1 = xSeq i) ∨ (∃ j, p.1.2 = ySeq j) := by
    by_contra hnor
    push Not at hnor
    exact hnRA ⟨hCA p.2, hnor.1, hnor.2⟩
  rcases hA_or with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hy_ne : ∀ j, p.1.2 ≠ ySeq j := fun j hj ↦ hnGAA ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
    have hy'_ne : ∀ j', p.1.2 ≠ ySeq' j' := fun j' hj' ↦ hnGAB ⟨⟨i, hi.symm⟩, ⟨j', hj'.symm⟩⟩
    have hx' : ∃ i', p.1.1 = xSeq' i' := by
      by_contra hnx'
      push Not at hnx'
      exact hnRB ⟨hCB p.2, hnx', hy'_ne⟩
    have h1 := crossSectionSliceFn_eq_snd A xSeq ySeq (p := ⟨p.1, hCA p.2⟩) ⟨i, hi⟩ hy_ne
    have h2 := crossSectionSliceFn_eq_snd B xSeq' ySeq' (p := ⟨p.1, hCB p.2⟩) hx' hy'_ne
    exact hp_ne (h1.trans h2.symm)
  · have hx_ne : ∀ i, p.1.1 ≠ xSeq i := fun i hi ↦ hnGAA ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
    have hx'_ne : ∀ i', p.1.1 ≠ xSeq' i' := fun i' hi' ↦ hnGBA ⟨⟨i', hi'.symm⟩, ⟨j, hj.symm⟩⟩
    have hy' : ∃ j', p.1.2 = ySeq' j' := by
      by_contra hny'
      push Not at hny'
      exact hnRB ⟨hCB p.2, hx'_ne, hny'⟩
    have h1 := crossSectionSliceFn_eq_fst A xSeq ySeq (p := ⟨p.1, hCA p.2⟩) hx_ne ⟨j, hj⟩
    have h2 := crossSectionSliceFn_eq_fst B xSeq' ySeq' (p := ⟨p.1, hCB p.2⟩) hx'_ne hy'
    exact hp_ne (h1.trans h2.symm)

/-- Independence of `crossSectionSliceFn` up to `A.subMeasure`-almost-everywhere equality from the
choice of null-section sequences `(xSeq, ySeq)`. -/
theorem crossSectionSliceFn_ae_congr (A : SigmaFiniteSets crossSectionMeasure)
    {xSeq ySeq xSeq' ySeq' : ℕ → I}
    (hx : ∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0)
    (hy : ∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0)
    (hx' : ∀ x, (∀ i, x ≠ xSeq' i) → volume (verticalSection A x) = 0)
    (hy' : ∀ y, (∀ j, y ≠ ySeq' j) → volume (horizontalSection A y) = 0) :
    crossSectionSliceFn A xSeq ySeq =ᵐ[A.subMeasure] crossSectionSliceFn A xSeq' ySeq' :=
  crossSectionSliceFn_ae_eq_on_le le_rfl le_rfl hx hy hx' hy'

/-- The measure germ `G = (g_A)` on `(I × I, crossSectionMeasure)` constructed from
`crossSectionSliceFn` by choosing null-section sequences `(xSeq, ySeq)` for each σ-finite set
`A`. -/
def crossSectionGerm : MeasureGerm crossSectionMeasure where
  fn A :=
    let h := exists_seq_sections_null_of_isSigmaFiniteSet A.isSigmaFiniteSet
    crossSectionSliceFn A h.choose h.choose_spec.choose
  measurable_fn A := measurable_crossSectionSliceFn A _ _
  iSup_essSup_lt_top := by
    refine lt_of_le_of_lt (iSup_le fun A ↦ ?_) ENNReal.one_lt_top
    exact essSup_le_of_ae_le 1 (ae_of_all _ fun p ↦ abs_crossSectionSliceFn_le_one A _ _ p)
  consistent A B := by
    let hA := exists_seq_sections_null_of_isSigmaFiniteSet A.isSigmaFiniteSet
    let hB := exists_seq_sections_null_of_isSigmaFiniteSet B.isSigmaFiniteSet
    exact crossSectionSliceFn_ae_eq_on_le (inf_le_left : A ⊓ B ≤ A) (inf_le_right : A ⊓ B ≤ B)
      hA.choose_spec.choose_spec.1 hA.choose_spec.choose_spec.2
      hB.choose_spec.choose_spec.1 hB.choose_spec.choose_spec.2

/-- On any `A : SigmaFiniteSets crossSectionMeasure`, `crossSectionGerm.fn A` agrees
`A.subMeasure`-almost everywhere with `crossSectionSliceFn A xSeq ySeq` for any sequences
`xSeq ySeq : ℕ → I` outside which all vertical and horizontal sections of `A` have Lebesgue
measure zero. -/
theorem crossSectionGerm_fn_ae_eq (A : SigmaFiniteSets crossSectionMeasure)
    {xSeq ySeq : ℕ → I}
    (hx : ∀ x, (∀ i, x ≠ xSeq i) → volume (verticalSection A x) = 0)
    (hy : ∀ y, (∀ j, y ≠ ySeq j) → volume (horizontalSection A y) = 0) :
    crossSectionGerm.fn A =ᵐ[A.subMeasure] crossSectionSliceFn A xSeq ySeq := by
  let hA := exists_seq_sections_null_of_isSigmaFiniteSet A.isSigmaFiniteSet
  exact crossSectionSliceFn_ae_congr A hA.choose_spec.choose_spec.1 hA.choose_spec.choose_spec.2
    hx hy

private def crossSectionAmbientRealFn (xSeq ySeq : ℕ → I) (q : I × I) : ℝ :=
  if ((∀ i, q.1 ≠ xSeq i) ∧ (∀ j, q.2 ≠ ySeq j)) ∨ (∃ i j, q = (xSeq i, ySeq j)) then
    0
  else if ∃ i, q.1 = xSeq i then
    (q.2 : ℝ)
  else
    (q.1 : ℝ)

private lemma toReal_crossSectionSliceFn_eq_ambient (A : SigmaFiniteSets crossSectionMeasure)
    (xSeq ySeq : ℕ → I) (p : ↥A) :
    (crossSectionSliceFn A xSeq ySeq p).toReal = crossSectionAmbientRealFn xSeq ySeq p.1 := by
  rw [crossSectionSliceFn_def, crossSectionAmbientRealFn]
  split_ifs <;> simp

private lemma measurable_crossSectionAmbientRealFn (xSeq ySeq : ℕ → I) :
    Measurable (crossSectionAmbientRealFn xSeq ySeq) :=
  Measurable.ite (measurableSet_zero_branch xSeq ySeq) measurable_const
    (Measurable.ite (measurableSet_fst_mem_seq xSeq)
      (measurable_subtype_coe.comp measurable_snd)
      (measurable_subtype_coe.comp measurable_fst))

private lemma abs_crossSectionAmbientRealFn_le_one (xSeq ySeq : ℕ → I) (q : I × I) :
    |crossSectionAmbientRealFn xSeq ySeq q| ≤ 1 := by
  rw [crossSectionAmbientRealFn]
  split_ifs
  · simp
  · rw [abs_of_nonneg q.2.2.1]; exact q.2.2.2
  · rw [abs_of_nonneg q.1.2.1]; exact q.1.2.2

/-- The continuous linear functional induced by `crossSectionGerm` via `MeasureGerm.toDual`
equals `crossSectionFunctional`. -/
@[simp, grind =]
theorem crossSectionGerm_toDual : crossSectionGerm.toDual = crossSectionFunctional := by
  ext f
  let F : SigmaFiniteSets crossSectionMeasure := SigmaFiniteSets.supportLp f
  obtain ⟨xSeq, ySeq, hx, hy⟩ := exists_seq_sections_null_of_isSigmaFiniteSet F.isSigmaFiniteSet
  rw [MeasureGerm.toDual_apply, MeasureGerm.evalLp_def]
  have hae_slice : (fun p : ↥F ↦
        (f : I × I → ℝ) p.1 * (crossSectionGerm.fn F p).toReal) =ᵐ[F.subMeasure]
      fun p : ↥F ↦ (f : I × I → ℝ) p.1 * crossSectionAmbientRealFn xSeq ySeq p.1 := by
    filter_upwards [crossSectionGerm_fn_ae_eq F hx hy] with p hp
    rw [hp, toReal_crossSectionSliceFn_eq_ambient]
  rw [integral_congr_ae hae_slice,
    F.integral_subMeasure
      (fun q : I × I ↦ (f : I × I → ℝ) q * crossSectionAmbientRealFn xSeq ySeq q),
    ← integral_indicator F.measurableSet_coe]
  have hind : (F : Set (I × I)).indicator
      (fun q : I × I ↦ (f : I × I → ℝ) q * crossSectionAmbientRealFn xSeq ySeq q) =
      fun q : I × I ↦ (f : I × I → ℝ) q * crossSectionAmbientRealFn xSeq ySeq q := by
    ext q
    by_cases hq : q ∈ (F : Set (I × I))
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      have hf0 : (f : I × I → ℝ) q = 0 := not_not.mp hq
      simp [hf0]
  rw [hind]
  let h := crossSectionAmbientRealFn xSeq ySeq
  have hfh_int : Integrable (fun q : I × I ↦ (f : I × I → ℝ) q * h q) crossSectionMeasure := by
    refine (L1.integrable_coeFn f).norm.mono'
      ((L1.integrable_coeFn f).aestronglyMeasurable.mul
        (measurable_crossSectionAmbientRealFn xSeq ySeq).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (h q)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_crossSectionAmbientRealFn_le_one xSeq ySeq q)
  obtain ⟨hfh_v, hfh_h⟩ := integrable_add_measure.mp hfh_int
  change ∫ q : I × I, (f : I × I → ℝ) q * h q ∂(verticalSumMeasure + horizontalSumMeasure) =
    crossSectionFunctional f
  rw [integral_add_measure hfh_v hfh_h, integral_sum_measure hfh_v, integral_sum_measure hfh_h,
    crossSectionFunctional_apply]
  congr 1
  · refine tsum_congr fun x ↦ ?_
    rw [integral_map_vertical_eq hfh_v]
    by_cases hxi : ∃ i, x = xSeq i
    · refine integral_congr_ae ?_
      filter_upwards [(countable_range ySeq).ae_notMem volume] with y hy_mem
      have hy_ne : ∀ j, y ≠ ySeq j := fun j hj ↦ hy_mem ⟨j, hj.symm⟩
      obtain ⟨hnot, hxi'⟩ := (crossSectionSliceFn_snd_branch_iff xSeq ySeq (x, y)).mpr ⟨hxi, hy_ne⟩
      dsimp only [h, crossSectionAmbientRealFn]
      rw [ite_eq_right hnot, ite_eq_left hxi']
    · push Not at hxi
      have hae0 : ∀ᵐ y : I ∂volume, (f : I × I → ℝ) (x, y) = 0 := by
        rw [ae_iff]
        exact measure_mono_null (fun y hyF ↦ hyF) (hx x hxi)
      rw [integral_eq_zero_of_ae (hae0.mono fun _ hy0 ↦ by simp [hy0]),
        integral_eq_zero_of_ae (hae0.mono fun _ hy0 ↦ by simp [hy0])]
  · refine tsum_congr fun y ↦ ?_
    rw [integral_map_horizontal_eq hfh_h]
    by_cases hyj : ∃ j, y = ySeq j
    · refine integral_congr_ae ?_
      filter_upwards [(countable_range xSeq).ae_notMem volume] with x hx_mem
      have hx_ne : ∀ i, x ≠ xSeq i := fun i hi ↦ hx_mem ⟨i, hi.symm⟩
      obtain ⟨hnot, hnx⟩ := (crossSectionSliceFn_fst_branch_iff xSeq ySeq (x, y)).mpr ⟨hx_ne, hyj⟩
      dsimp only [h, crossSectionAmbientRealFn]
      rw [ite_eq_right hnot, ite_eq_right hnx]
    · push Not at hyj
      have hae0 : ∀ᵐ x : I ∂volume, (f : I × I → ℝ) (x, y) = 0 := by
        rw [ae_iff]
        exact measure_mono_null (fun x hxF ↦ hxF) (hy y hyj)
      rw [integral_eq_zero_of_ae (hae0.mono fun _ hx0 ↦ by simp [hx0]),
        integral_eq_zero_of_ae (hae0.mono fun _ hx0 ↦ by simp [hx0])]

/-- Under the inverse duality isomorphism `LInftyInfty.dualOneEquiv`, `crossSectionFunctional` maps
to the equivalence class `LInftyInfty.mk crossSectionGerm`. -/
@[grind =]
theorem dualOneEquiv_symm_crossSectionFunctional :
    (LInftyInfty.dualOneEquiv crossSectionMeasure).symm crossSectionFunctional =
      LInftyInfty.mk crossSectionGerm := by
  rw [← crossSectionGerm_toDual, ← LInftyInfty.toDual_mk, LInftyInfty.dualOneEquiv_symm_toDual]

/-- The germ norm of `crossSectionGerm` equals `1`. -/
@[simp]
theorem norm_crossSectionGerm : ‖crossSectionGerm‖ = 1 := by
  rw [← crossSectionGerm.norm_toDual, crossSectionGerm_toDual, norm_crossSectionFunctional]

end CrossSectionGerm

/-! ### 5. Non-Representability of `crossSectionGerm` by Any Single Measurable Function -/

section NonRepresentability

private def mkVerticalLine (x₀ y : I) : ↥(SigmaFiniteSets.verticalLine x₀) :=
  ⟨(x₀, y), ⟨mem_singleton x₀, mem_univ y⟩⟩

private def mkHorizontalLine (x y₀ : I) : ↥(SigmaFiniteSets.horizontalLine y₀) :=
  ⟨(x, y₀), ⟨mem_univ x, mem_singleton y₀⟩⟩

private lemma volume_le_verticalLine_subMeasure (x₀ : I) {s : Set I} :
    volume s ≤ (SigmaFiniteSets.verticalLine x₀).subMeasure
      {p : ↥(SigmaFiniteSets.verticalLine x₀) | p.1.2 ∈ s} := by
  rw [(SigmaFiniteSets.verticalLine x₀).subMeasure_apply]
  let T : Set (I × I) := toMeasurable crossSectionMeasure
    (Subtype.val '' {p : ↥(SigmaFiniteSets.verticalLine x₀) | p.1.2 ∈ s})
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hsub : s ⊆ verticalSection T x₀ := by
    intro y hy
    apply subset_toMeasurable crossSectionMeasure _
    exact ⟨mkVerticalLine x₀ y, hy, rfl⟩
  calc volume s
      ≤ volume (verticalSection T x₀) := measure_mono hsub
    _ ≤ ∑' x : I, volume (verticalSection T x) :=
        le_tsum (fun x : I ↦ volume (verticalSection T x)) x₀
    _ ≤ crossSectionMeasure T := by
        rw [crossSectionMeasure_apply hTm]
        exact le_self_add
    _ = crossSectionMeasure
          (Subtype.val '' {p : ↥(SigmaFiniteSets.verticalLine x₀) | p.1.2 ∈ s}) :=
        measure_toMeasurable _

private lemma volume_le_horizontalLine_subMeasure (y₀ : I) {s : Set I} :
    volume s ≤ (SigmaFiniteSets.horizontalLine y₀).subMeasure
      {p : ↥(SigmaFiniteSets.horizontalLine y₀) | p.1.1 ∈ s} := by
  rw [(SigmaFiniteSets.horizontalLine y₀).subMeasure_apply]
  let T : Set (I × I) := toMeasurable crossSectionMeasure
    (Subtype.val '' {p : ↥(SigmaFiniteSets.horizontalLine y₀) | p.1.1 ∈ s})
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hsub : s ⊆ horizontalSection T y₀ := by
    intro x hx
    apply subset_toMeasurable crossSectionMeasure _
    exact ⟨mkHorizontalLine x y₀, hx, rfl⟩
  calc volume s
      ≤ volume (horizontalSection T y₀) := measure_mono hsub
    _ ≤ ∑' y : I, volume (horizontalSection T y) :=
        le_tsum (fun y : I ↦ volume (horizontalSection T y)) y₀
    _ ≤ crossSectionMeasure T := by
        rw [crossSectionMeasure_apply hTm]
        exact le_add_self
    _ = crossSectionMeasure
          (Subtype.val '' {p : ↥(SigmaFiniteSets.horizontalLine y₀) | p.1.1 ∈ s}) :=
        measure_toMeasurable _

/-- Any function `g : I × I → EReal` representing `crossSectionGerm` must satisfy
`g (x, y) = y` for Lebesgue-almost-every `y ∈ I` along every vertical fiber `x : I`. -/
theorem ae_vertical_of_isRepresentedBy_crossSectionGerm {g : I × I → EReal}
    (hg : crossSectionGerm.IsRepresentedBy g) (x : I) :
    ∀ᵐ y : I ∂volume, g (x, y) = ((y : ℝ) : EReal) := by
  let A := SigmaFiniteSets.verticalLine x
  have hx : ∀ x', (∀ _ : ℕ, x' ≠ x) → volume (verticalSection A x') = 0 := by
    intro x' hx'
    have hemp : verticalSection A x' = ∅ := by ext y; simp [A, hx' 0]
    simp [hemp]
  have hy : ∀ y, (∀ _ : ℕ, y ≠ (0 : I)) → volume (horizontalSection A y) = 0 := fun y _ ↦
    measure_mono_null (fun x' hx' ↦ hx'.1) (measure_singleton x)
  have haeA : (fun p : ↥A ↦ g p.1) =ᵐ[A.subMeasure]
      crossSectionSliceFn A (fun _ ↦ x) (fun _ ↦ 0) :=
    ((MeasureGerm.isRepresentedBy_def.mp hg).2 A).trans (crossSectionGerm_fn_ae_eq A hx hy)
  have hae_pull : ∀ᵐ y : I ∂volume,
      g (x, y) = crossSectionSliceFn A (fun _ ↦ x) (fun _ ↦ 0) (mkVerticalLine x y) := by
    rw [ae_iff]
    refine nonpos_iff_eq_zero.mp ((volume_le_verticalLine_subMeasure x).trans ?_)
    have hsub : {p : ↥A | g (x, p.1.2) ≠
        crossSectionSliceFn A (fun _ ↦ x) (fun _ ↦ 0) (mkVerticalLine x p.1.2)} ⊆
        {p : ↥A | g p.1 ≠ crossSectionSliceFn A (fun _ ↦ x) (fun _ ↦ 0) p} := by
      intro p hp
      rw [mem_ofPred_eq] at hp ⊢
      have hp1 : (x, p.1.2) = p.1 := Prod.ext p.2.1.symm rfl
      have hp_sub : mkVerticalLine x p.1.2 = p := Subtype.ext hp1
      rwa [hp1, hp_sub] at hp
    exact (measure_mono hsub).trans_eq (ae_iff.mp haeA)
  filter_upwards [hae_pull, Measure.ae_ne volume (0 : I)] with y hy_eq hy0
  rw [hy_eq]
  exact crossSectionSliceFn_eq_snd A (fun _ ↦ x) (fun _ ↦ 0) (p := mkVerticalLine x y)
    ⟨0, rfl⟩ (fun _ ↦ hy0)

/-- Any function `g : I × I → EReal` representing `crossSectionGerm` must satisfy
`g (x, y) = x` for Lebesgue-almost-every `x ∈ I` along every horizontal fiber `y : I`. -/
theorem ae_horizontal_of_isRepresentedBy_crossSectionGerm {g : I × I → EReal}
    (hg : crossSectionGerm.IsRepresentedBy g) (y : I) :
    ∀ᵐ x : I ∂volume, g (x, y) = ((x : ℝ) : EReal) := by
  let B := SigmaFiniteSets.horizontalLine y
  have hx : ∀ x, (∀ _ : ℕ, x ≠ (0 : I)) → volume (verticalSection B x) = 0 := fun x _ ↦
    measure_mono_null (fun y' hy' ↦ hy'.2) (measure_singleton y)
  have hy : ∀ y', (∀ _ : ℕ, y' ≠ y) → volume (horizontalSection B y') = 0 := by
    intro y' hy'
    have hemp : horizontalSection B y' = ∅ := by ext x; simp [B, hy' 0]
    simp [hemp]
  have haeB : (fun p : ↥B ↦ g p.1) =ᵐ[B.subMeasure]
      crossSectionSliceFn B (fun _ ↦ 0) (fun _ ↦ y) :=
    ((MeasureGerm.isRepresentedBy_def.mp hg).2 B).trans (crossSectionGerm_fn_ae_eq B hx hy)
  have hae_pull : ∀ᵐ x : I ∂volume,
      g (x, y) = crossSectionSliceFn B (fun _ ↦ 0) (fun _ ↦ y) (mkHorizontalLine x y) := by
    rw [ae_iff]
    refine nonpos_iff_eq_zero.mp ((volume_le_horizontalLine_subMeasure y).trans ?_)
    have hsub : {p : ↥B | g (p.1.1, y) ≠
        crossSectionSliceFn B (fun _ ↦ 0) (fun _ ↦ y) (mkHorizontalLine p.1.1 y)} ⊆
        {p : ↥B | g p.1 ≠ crossSectionSliceFn B (fun _ ↦ 0) (fun _ ↦ y) p} := by
      intro p hp
      rw [mem_ofPred_eq] at hp ⊢
      have hp1 : (p.1.1, y) = p.1 := Prod.ext rfl p.2.2.symm
      have hp_sub : mkHorizontalLine p.1.1 y = p := Subtype.ext hp1
      rwa [hp1, hp_sub] at hp
    exact (measure_mono hsub).trans_eq (ae_iff.mp haeB)
  filter_upwards [hae_pull, Measure.ae_ne volume (0 : I)] with x hx_eq hx0
  rw [hx_eq]
  exact crossSectionSliceFn_eq_fst B (fun _ ↦ 0) (fun _ ↦ y) (p := mkHorizontalLine x y)
    (fun _ ↦ hx0) ⟨0, rfl⟩

/-- The measure germ `crossSectionGerm` on `(I × I, crossSectionMeasure)` is not representable by
any single Borel measurable extended-real-valued function on `I × I`. -/
theorem not_isRepresentable_crossSectionGerm : ¬ crossSectionGerm.IsRepresentable := by
  rw [MeasureGerm.isRepresentable_def]
  rintro ⟨g, hg⟩
  have hgR_m : Measurable fun p : I × I ↦ (g p).toReal :=
    (MeasureGerm.isRepresentedBy_def.mp hg).1.ereal_toReal
  let μProd : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hm₁ : MeasurableSet {p : I × I | (g p).toReal = (p.2 : ℝ)} :=
    measurableSet_eq_fun hgR_m (measurable_subtype_coe.comp measurable_snd)
  have hm₂ : MeasurableSet {p : I × I | (g p).toReal = (p.1 : ℝ)} :=
    measurableSet_eq_fun hgR_m (measurable_subtype_coe.comp measurable_fst)
  have hm_ne : MeasurableSet {p : I × I | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae₁ : ∀ᵐ p : I × I ∂μProd, (g p).toReal = (p.2 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae hm₁).mpr <| ae_of_all _ fun x ↦
      (ae_vertical_of_isRepresentedBy_crossSectionGerm hg x).mono fun y hy ↦ by simp [hy]
  have hae₂ : ∀ᵐ p : I × I ∂μProd, (g p).toReal = (p.1 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae hm₂).mpr <| (Measure.ae_ae_comm hm₂).mpr <| ae_of_all _ fun y ↦
      (ae_horizontal_of_isRepresentedBy_crossSectionGerm hg y).mono fun x hx ↦ by simp [hx]
  have hae_ne : ∀ᵐ p : I × I ∂μProd, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae hm_ne).mpr <| ae_of_all _ fun x ↦
      (Measure.ae_ne volume x).mono fun y hy ↦ hy.symm
  have hae_false : ∀ᵐ _ : I × I ∂μProd, False := by
    filter_upwards [hae₁, hae₂, hae_ne] with p hp₁ hp₂ hp_ne
    exact hp_ne (Subtype.ext (hp₂.symm.trans hp₁))
  have hzero : μProd Set.univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, compl_empty] using hae_false
  have hone : μProd Set.univ = 1 := measure_univ
  exact one_ne_zero (hone.symm.trans hzero)

/-- The quotient germ class `LInftyInfty.mk crossSectionGerm` is not representable in
`LInftyInfty crossSectionMeasure`. -/
theorem not_isRepresentable_mk_crossSectionGerm :
    ¬ (LInftyInfty.mk crossSectionGerm).IsRepresentable := by
  rw [LInftyInfty.isRepresentable_mk]
  exact not_isRepresentable_crossSectionGerm

/-- There is no Borel measurable real-valued function `g : I × I → ℝ` agreeing almost everywhere
with `crossSectionGerm.fn A` on every σ-finite set `A : SigmaFiniteSets crossSectionMeasure`. -/
theorem not_exists_measurable_real_representing_crossSectionGerm :
    ¬ ∃ g : I × I → ℝ, Measurable g ∧
      ∀ A : SigmaFiniteSets crossSectionMeasure,
        (fun p : ↥A ↦ (g p.1 : EReal)) =ᵐ[A.subMeasure] crossSectionGerm.fn A := by
  rw [← MeasureGerm.isRepresentable_iff_exists_real]
  exact not_isRepresentable_crossSectionGerm

/-- Not every measure germ on a general measure space is given by a single measurable function:
there exist a measurable space `(Ω, 𝒜)`, a measure `μ` on `Ω`, and a germ `G : MeasureGerm μ` such
that `¬ G.IsRepresentable`. -/
theorem exists_measure_exists_germ_not_isRepresentable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (G : MeasureGerm μ),
      ¬ G.IsRepresentable :=
  ⟨I × I, inferInstance, crossSectionMeasure, crossSectionGerm,
    not_isRepresentable_crossSectionGerm⟩

end NonRepresentability

end Papers.arxiv_2405_20360
