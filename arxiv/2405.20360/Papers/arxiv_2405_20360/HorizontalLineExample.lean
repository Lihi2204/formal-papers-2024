module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2405_20360.Decomposition

/-!
# Horizontal-Line Counterexample on $[0, 1] \times [0, 1]$ without Local Measurability

This module formalizes the counterexample on $[0, 1] \times [0, 1]$ showing that when a measure
space $(\Omega, \mathcal{A}, \mu)$ is partitioned into a disjoint family
$\{\Omega_y\}_{y \in [0, 1]}$ of $\sigma$-finite sets satisfying both conditions of Dunford and
Schwartz's remark (every finite-measure set in $\mathcal{A}$ meets at most countably many
$\Omega_y$, and local nullity implies global nullity) — so condition $(*)$ holds — but the local
measurability condition $(**)$ fails, a measure germ arising from a bounded linear functional on
$L_1(\mu)$ need not be representable by a single $\mathcal{A}$-measurable function.

Concretely:
1. `MeasureTheory.HorizontalLineSquare` models $\Omega = [0, 1] \times [0, 1]$ equipped with the
   sub-$\sigma$-field $\mathcal{A}$ (`MeasureTheory.HorizontalLineSquare.instMeasurableSpace`) of
   all Borel subsets $A \subseteq [0, 1] \times [0, 1]$ such that either $A$ or $A^c$ is contained
   in countably many horizontal lines $\Omega_y = \{p \in \Omega \mid p.\mathrm{snd} = y\}$
   (`MeasureTheory.horizontalLineSet`).
2. `MeasureTheory.horizontalLineMeasure` defines $\mu(A) = \sum_{y \in [0, 1]} \lambda(A_y^h)$ for
   $A \in \mathcal{A}$, where $A_y^h = \{x \in [0, 1] \mid (x, y) \in A\}$
   (`MeasureTheory.horizSection`) and $\lambda$ is Lebesgue `volume` on $[0, 1]$. Each $\Omega_y$
   belongs to $\mathcal{A}$ with $\mu(\Omega_y) = 1$, so $\{\Omega_y\}_{y \in [0, 1]}$ forms a
   $\sigma$-finite partition (`MeasureTheory.isSigmaFinitePartition_horizontalLineSet`) of a
   genuinely non-$\sigma$-finite space (`MeasureTheory.not_sigmaFinite_horizontalLineMeasure`).
3. Both conditions in Dunford and Schwartz's remark hold:
   `MeasureTheory.hasCountableFiniteMeasureIntersections_horizontalLineSet` and
   `MeasureTheory.hasNullDetermination_horizontalLineSet` (condition $(*)$). However, the vertical
   edge $\{p \mid p.\mathrm{fst} = 0\}$ intersects every $\Omega_y$ in a measurable singleton while
   failing to lie in $\mathcal{A}$, refuting local measurability $(**)$
   (`MeasureTheory.not_hasLocalMeasurability_horizontalLineSet`).
4. For every $f \in L_1(\mu)$, the horizontal-line integrals $\int_{[0, 1]} f(x, y) x \, dx$ are
   summable over $y \in [0, 1]$ (`MeasureTheory.summable_integral_mul_fst`), defining a continuous
   linear functional $T f = \sum_y \int f(x, y) x \, dx$
   (`MeasureTheory.horizontalLineFunctional`) of norm $1$ induced by the horizontal-coordinate germ
   `MeasureTheory.horizontalCoordGerm`. Its associated germ
   `MeasureTheory.MeasureGerm.ofDual MeasureTheory.horizontalLineFunctional` (and quotient class in
   $L_{\infty\infty}(\mu)$) is not representable by any single $\mathcal{A}$-measurable function
   (`MeasureTheory.not_isRepresentable_ofDual_horizontalLineFunctional`,
   `MeasureTheory.not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional`), and $T$ admits
   no representing element in $L^\infty(\mu)$
   (`MeasureTheory.not_exists_lp_top_representing_horizontalLineFunctional`).

## Main declarations

- `MeasureTheory.HorizontalLineSquare`, `MeasureTheory.HorizontalLineSquare.equivProd`,
  `MeasureTheory.horizontalLineSet`, `MeasureTheory.HorizontalLineSquare.instMeasurableSpace`:
  the square $[0, 1] \times [0, 1]$, horizontal lines $\Omega_y$, and the countable/cocountable
  horizontal-support Borel sub-$\sigma$-field $\mathcal{A}$.
- `MeasureTheory.horizSection`, `MeasureTheory.horizontalLineMeasure`,
  `MeasureTheory.horizontalLineMeasure_apply`,
  `MeasureTheory.horizontalLineMeasure_horizontalLineSet`,
  `MeasureTheory.isSigmaFinitePartition_horizontalLineSet`: horizontal sections $A_y^h$, the
  horizontal-section sum measure $\mu(A) = \sum_y \lambda(A_y^h)$, $\mu(\Omega_y) = 1$, and the
  $\sigma$-finite partition property.
- `MeasureTheory.not_countable_univ_unitInterval`,
  `MeasureTheory.hasCountableFiniteMeasureIntersections_horizontalLineSet`,
  `MeasureTheory.hasNullDetermination_horizontalLineSet`,
  `MeasureTheory.not_hasLocalMeasurability_horizontalLineSet`: uncountability of `[0, 1]` and
  satisfaction of both Dunford–Schwartz conditions (including $(*)$) alongside failure of local
  measurability $(**)$.
- `MeasureTheory.horizontalCoordGerm`, `MeasureTheory.horizontalLineFunctional`,
  `MeasureTheory.horizontalLineFunctional_apply`, `MeasureTheory.norm_horizontalLineFunctional`,
  `MeasureTheory.ofDual_horizontalLineFunctional_equiv`: the bounded linear functional
  $T f = \sum_y \int f(x, y) x \, dx$ on $L_1(\mu)$ and identification of its dual germ.
- `MeasureTheory.not_isRepresentable_ofDual_horizontalLineFunctional`,
  `MeasureTheory.not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional`,
  `MeasureTheory.not_exists_lp_top_representing_horizontalLineFunctional`,
  `MeasureTheory.dunford_schwartz_remark_counterexample`: non-representability of the dual germ of
  $T$ by any single measurable function and headline counterexample summary.

## Source correspondence

Formalizes lines 18–26 and 113–122 of Alok Goswami and B. V. Rao,
*"A Note on the Dual of $L_1$ for general measure spaces"*, `arXiv:2405.20360v1`
(`main.tex`):

- Lines 114–116 ($\Omega = [0, 1] \times [0, 1]$, horizontal lines
  $\Omega_y = L_y \cap \Omega$, and the $\sigma$-field $\mathcal{A}$ of Borel sets $A$ with $A$ or
  $A^c$ contained in countably many $\Omega_y$): `MeasureTheory.HorizontalLineSquare`,
  `MeasureTheory.horizontalLineSet`, `MeasureTheory.HorizontalLineSquare.instMeasurableSpace`,
  `MeasureTheory.measurableSet_horizontalLineSquare_iff`,
  `MeasureTheory.HorizontalLineSquare.instMeasurableSpace_le_comap_equivProd`,
  `MeasureTheory.measurable_equivProd_symm`.
- Lines 116–119 (measure $\mu(A) = \sum_y \lambda(A_y^h)$, $\mu(\Omega_y) = 1$, disjoint
  $\sigma$-finite family $\{\Omega_y\}$, satisfaction of both Dunford–Schwartz conditions, and
  failure of $(**)$): `MeasureTheory.horizSection`, `MeasureTheory.horizontalLineMeasure`,
  `MeasureTheory.horizontalLineMeasure_apply`,
  `MeasureTheory.horizontalLineMeasure_horizontalLineSet`,
  `MeasureTheory.isSigmaFiniteSet_horizontalLineSet`,
  `MeasureTheory.isSigmaFinitePartition_horizontalLineSet`,
  `MeasureTheory.hasCountableFiniteMeasureIntersections_horizontalLineSet`,
  `MeasureTheory.hasNullDetermination_horizontalLineSet`,
  `MeasureTheory.not_hasLocalMeasurability_horizontalLineSet`.
- Lines 120–122 (bounded linear functional $T f = \sum_y \int f(x, y) x \, dx$ on $L_1(\mu)$ and
  non-representability of its associated germ by a single measurable function):
  `MeasureTheory.summable_integral_mul_fst`, `MeasureTheory.horizontalLineFunctional`,
  `MeasureTheory.horizontalLineFunctional_apply`,
  `MeasureTheory.abs_horizontalLineFunctional_apply_le`,
  `MeasureTheory.norm_horizontalLineFunctional`, `MeasureTheory.horizontalCoordGerm`,
  `MeasureTheory.ofDual_horizontalLineFunctional_equiv`,
  `MeasureTheory.not_isRepresentable_ofDual_horizontalLineFunctional`,
  `MeasureTheory.not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional`,
  `MeasureTheory.not_exists_measurable_real_representing_horizontalLineFunctional`,
  `MeasureTheory.not_exists_lp_top_representing_horizontalLineFunctional`,
  `MeasureTheory.dunford_schwartz_remark_counterexample`.

-/

@[expose] public noncomputable section

open Filter Function Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_20360

open MeasureTheory

/-! ### 1. Carrier `[0, 1] × [0, 1]`, Horizontal Lines `Ω_y`, and `σ`-Field `𝒜` -/

section MeasurableStructure

/-- Copy of the unit square `[0, 1] × [0, 1]` equipped with the horizontal-line sub-σ-field `𝒜`
consisting of all Borel subsets `A` such that either `A` or `Aᶜ` is contained in countably many
horizontal lines `Ω_y`. -/
@[ext]
structure HorizontalLineSquare where
  /-- Horizontal coordinate in `[0, 1]`. -/
  fst : unitInterval
  /-- Vertical coordinate in `[0, 1]`. -/
  snd : unitInterval

namespace HorizontalLineSquare

/-- `HorizontalLineSquare` is inhabited by the origin `⟨0, 0⟩`. -/
instance instInhabited : Inhabited HorizontalLineSquare := ⟨⟨0, 0⟩⟩

/-- Canonical bijection between `HorizontalLineSquare` and `unitInterval × unitInterval`. -/
def equivProd : HorizontalLineSquare ≃ unitInterval × unitInterval where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply (p : HorizontalLineSquare) : equivProd p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (q : unitInterval × unitInterval) : equivProd.symm q = ⟨q.1, q.2⟩ :=
  rfl

end HorizontalLineSquare

/-- The horizontal line segment `Ω_y = {p ∈ [0, 1] × [0, 1] | p.snd = y}` at height `y ∈ [0, 1]`. -/
def horizontalLineSet (y : unitInterval) : Set HorizontalLineSquare := {p | p.snd = y}

/-- Unfolding equation for `MeasureTheory.horizontalLineSet`. -/
theorem horizontalLineSet_def (y : unitInterval) : horizontalLineSet y = {p | p.snd = y} := rfl

@[simp, grind =]
theorem mem_horizontalLineSet {y : unitInterval} {p : HorizontalLineSquare} :
    p ∈ horizontalLineSet y ↔ p.snd = y := Iff.rfl

/-- Embedding of `[0, 1]` as the horizontal line at height `y ∈ [0, 1]`, sending `x ↦ ⟨x, y⟩`. -/
def horizLineEmbed (y : unitInterval) (x : unitInterval) : HorizontalLineSquare := ⟨x, y⟩

@[simp, grind =]
theorem horizLineEmbed_apply (y x : unitInterval) : horizLineEmbed y x = ⟨x, y⟩ := rfl

@[simp]
theorem range_horizLineEmbed (y : unitInterval) :
    Set.range (horizLineEmbed y) = horizontalLineSet y := by
  ext p
  exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; rfl, fun hp ↦ ⟨p.fst, HorizontalLineSquare.ext rfl hp.symm⟩⟩

private lemma exists_countable_subset_biUnion_horizontalLineSet_iff
    {B : Set HorizontalLineSquare} :
    (∃ C : Set unitInterval, C.Countable ∧ B ⊆ ⋃ y ∈ C, horizontalLineSet y) ↔
      (HorizontalLineSquare.snd '' B).Countable := by
  constructor
  · rintro ⟨C, hC, hB⟩
    refine hC.mono ?_
    rintro _ ⟨p, hpB, rfl⟩
    rcases mem_iUnion₂.mp (hB hpB) with ⟨y, hyC, hpy⟩
    rwa [mem_horizontalLineSet.mp hpy]
  · intro hcnt
    refine ⟨HorizontalLineSquare.snd '' B, hcnt, fun p hpB ↦ ?_⟩
    exact mem_iUnion₂.mpr ⟨p.snd, mem_image_of_mem _ hpB, rfl⟩

namespace HorizontalLineSquare

/-- The horizontal-line sub-σ-field `𝒜` on `HorizontalLineSquare`, consisting of all Borel subsets
`A` of `[0, 1] × [0, 1]` such that either `A` or `Aᶜ` is contained in countably many horizontal
lines `horizontalLineSet y`. -/
instance instMeasurableSpace : MeasurableSpace HorizontalLineSquare where
  MeasurableSet' A :=
    MeasurableSet (equivProd '' A) ∧
      ((∃ C : Set unitInterval, C.Countable ∧ A ⊆ ⋃ y ∈ C, horizontalLineSet y) ∨
        (∃ C : Set unitInterval, C.Countable ∧ Aᶜ ⊆ ⋃ y ∈ C, horizontalLineSet y))
  measurableSet_empty :=
    ⟨by simp, Or.inl ⟨∅, countable_empty, empty_subset _⟩⟩
  measurableSet_compl A hA :=
    ⟨by rw [equivProd.image_compl]; exact hA.1.compl, by rw [compl_compl]; exact hA.2.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨by rw [image_iUnion]; exact MeasurableSet.iUnion fun i ↦ (hf i).1, ?_⟩
    simp only [exists_countable_subset_biUnion_horizontalLineSet_iff]
    by_cases hall : ∀ i, (HorizontalLineSquare.snd '' f i).Countable
    · exact Or.inl (by rw [image_iUnion]; exact countable_iUnion hall)
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hcompl : (HorizontalLineSquare.snd '' (f i₀)ᶜ).Countable := by
        rcases (hf i₀).2 with h₁ | h₂
        · exact absurd (exists_countable_subset_biUnion_horizontalLineSet_iff.mp h₁) hi₀
        · exact exists_countable_subset_biUnion_horizontalLineSet_iff.mp h₂
      exact Or.inr (hcompl.mono (image_mono (compl_subset_compl.mpr (subset_iUnion f i₀))))

end HorizontalLineSquare

/-- Characterization of measurable sets in `(HorizontalLineSquare, 𝒜)`: `A` is measurable if and
only if its image in `[0, 1] × [0, 1]` is Borel and either `A` or `Aᶜ` is contained in countably
many horizontal lines `horizontalLineSet y`. -/
theorem measurableSet_horizontalLineSquare_iff {A : Set HorizontalLineSquare} :
    MeasurableSet A ↔
      MeasurableSet (HorizontalLineSquare.equivProd '' A) ∧
        ((∃ C : Set unitInterval, C.Countable ∧ A ⊆ ⋃ y ∈ C, horizontalLineSet y) ∨
          (∃ C : Set unitInterval, C.Countable ∧ Aᶜ ⊆ ⋃ y ∈ C, horizontalLineSet y)) :=
  Iff.rfl

/-- Equivalent vertical-projection form of `measurableSet_horizontalLineSquare_iff`. -/
theorem measurableSet_horizontalLineSquare_iff_countable_image_snd {A : Set HorizontalLineSquare} :
    MeasurableSet A ↔
      MeasurableSet (HorizontalLineSquare.equivProd '' A) ∧
        ((HorizontalLineSquare.snd '' A).Countable ∨
          (HorizontalLineSquare.snd '' Aᶜ).Countable) := by
  rw [measurableSet_horizontalLineSquare_iff,
    exists_countable_subset_biUnion_horizontalLineSet_iff,
    exists_countable_subset_biUnion_horizontalLineSet_iff]

/-- `𝒜` is a sub-σ-field of the Borel σ-field pulled back along `HorizontalLineSquare.equivProd`. -/
theorem HorizontalLineSquare.instMeasurableSpace_le_comap_equivProd :
    HorizontalLineSquare.instMeasurableSpace ≤
      MeasurableSpace.comap HorizontalLineSquare.equivProd inferInstance := by
  intro A hA
  refine ⟨HorizontalLineSquare.equivProd '' A, hA.1, ?_⟩
  exact HorizontalLineSquare.equivProd.preimage_image A

/-- `HorizontalLineSquare.equivProd.symm` is `(Borel, 𝒜)`-measurable, expressing that every set in
`𝒜` corresponds to a Borel subset of `[0, 1] × [0, 1]`. -/
theorem measurable_equivProd_symm : Measurable HorizontalLineSquare.equivProd.symm := by
  intro A hA
  rw [← HorizontalLineSquare.equivProd.image_eq_preimage_symm]
  exact hA.1

/-- For each `y : unitInterval`, `horizLineEmbed y : unitInterval → HorizontalLineSquare` is a
measurable embedding with respect to `𝒜`. -/
theorem measurableEmbedding_horizLineEmbed (y : unitInterval) :
    MeasurableEmbedding (horizLineEmbed y) where
  injective x₁ x₂ h := congrArg HorizontalLineSquare.fst h
  measurable := by
    intro A hA
    have heq : horizLineEmbed y ⁻¹' A =
        (fun x : unitInterval ↦ (x, y)) ⁻¹' (HorizontalLineSquare.equivProd '' A) := by
      ext x
      simp [horizLineEmbed]
    rw [heq]
    exact (measurable_id.prodMk measurable_const) hA.1
  measurableSet_image' := by
    intro s hs
    rw [measurableSet_horizontalLineSquare_iff]
    refine ⟨?_, Or.inl ⟨{y}, countable_singleton y, ?_⟩⟩
    · have himg : HorizontalLineSquare.equivProd '' (horizLineEmbed y '' s) =
          s ×ˢ ({y} : Set unitInterval) := by
        ext ⟨u, v⟩
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨hx, rfl⟩
        · rintro ⟨hu, hv⟩
          have hvy : v = y := hv
          rw [hvy]
          exact ⟨horizLineEmbed y u, ⟨u, hu, rfl⟩, rfl⟩
      rw [himg]
      exact hs.prod (measurableSet_singleton y)
    · rintro _ ⟨x, _, rfl⟩
      exact mem_iUnion₂.mpr ⟨y, mem_singleton y, rfl⟩

/-- `horizLineEmbed y` is `(Borel, 𝒜)`-measurable for every `y : unitInterval`. -/
@[fun_prop]
theorem measurable_horizLineEmbed (y : unitInterval) : Measurable (horizLineEmbed y) :=
  (measurableEmbedding_horizLineEmbed y).measurable

/-- Every horizontal line `horizontalLineSet y` belongs to `𝒜`. -/
@[simp, measurability]
theorem measurableSet_horizontalLineSet (y : unitInterval) :
    MeasurableSet (horizontalLineSet y) := by
  rw [← range_horizLineEmbed y, ← image_univ]
  exact (measurableEmbedding_horizLineEmbed y).measurableSet_image.mpr MeasurableSet.univ

end MeasurableStructure

/-! ### 2. Horizontal Sections and the Sum Measure `μ(A) = ∑_y λ(A_y^h)` -/

section HorizontalMeasure

/-- Horizontal section `A_y^h = {x ∈ [0, 1] | ⟨x, y⟩ ∈ A}` of `A ⊆ HorizontalLineSquare` at height
`y ∈ [0, 1]`. -/
def horizSection (A : Set HorizontalLineSquare) (y : unitInterval) : Set unitInterval :=
  {x : unitInterval | ⟨x, y⟩ ∈ A}

/-- Unfolding equation for `MeasureTheory.horizSection`. -/
theorem horizSection_def (A : Set HorizontalLineSquare) (y : unitInterval) :
    horizSection A y = {x : unitInterval | ⟨x, y⟩ ∈ A} := rfl

@[simp, grind =]
theorem mem_horizSection {A : Set HorizontalLineSquare} {y x : unitInterval} :
    x ∈ horizSection A y ↔ ⟨x, y⟩ ∈ A := Iff.rfl

@[simp]
theorem preimage_horizLineEmbed (A : Set HorizontalLineSquare) (y : unitInterval) :
    horizLineEmbed y ⁻¹' A = horizSection A y := rfl

/-- Every `𝒜`-measurable set has Borel-measurable horizontal sections in `[0, 1]`. -/
theorem measurableSet_horizSection {A : Set HorizontalLineSquare} (hA : MeasurableSet A)
    (y : unitInterval) : MeasurableSet (horizSection A y) :=
  measurable_horizLineEmbed y hA

/-- The horizontal-section measure `μ` on `(HorizontalLineSquare, 𝒜)` given by summing the
pushforwards of Lebesgue `volume` on `[0, 1]` along all horizontal lines `y ∈ [0, 1]`. -/
def horizontalLineMeasure : Measure HorizontalLineSquare :=
  Measure.sum fun y : unitInterval ↦ (volume : Measure unitInterval).map (horizLineEmbed y)

/-- Unfolding equation for `MeasureTheory.horizontalLineMeasure`. -/
theorem horizontalLineMeasure_def :
    horizontalLineMeasure =
      Measure.sum fun y : unitInterval ↦ (volume : Measure unitInterval).map (horizLineEmbed y) :=
  rfl

/-- `horizontalLineMeasure` agrees with pulling the Borel horizontal-section sum measure on
`[0, 1] × [0, 1]` back along `equivProd` and trimming to `𝒜`. -/
theorem horizontalLineMeasure_eq_trim :
    horizontalLineMeasure =
      (@Measure.comap _ _
        (MeasurableSpace.comap HorizontalLineSquare.equivProd inferInstance) _
        HorizontalLineSquare.equivProd
        (Measure.sum fun y : unitInterval ↦
          (volume : Measure unitInterval).map (fun x : unitInterval ↦ (x, y)))).trim
        HorizontalLineSquare.instMeasurableSpace_le_comap_equivProd := by
  ext A hA
  rw [horizontalLineMeasure_def, Measure.sum_apply _ hA,
    trim_measurableSet_eq HorizontalLineSquare.instMeasurableSpace_le_comap_equivProd hA]
  have hcomap :
      @Measure.comap _ _
        (MeasurableSpace.comap HorizontalLineSquare.equivProd inferInstance) _
        HorizontalLineSquare.equivProd
        (Measure.sum fun y : unitInterval ↦
          (volume : Measure unitInterval).map (fun x : unitInterval ↦ (x, y))) A =
      (Measure.sum fun y : unitInterval ↦
        (volume : Measure unitInterval).map (fun x : unitInterval ↦ (x, y)))
        (HorizontalLineSquare.equivProd '' A) := by
    refine @Measure.comap_apply HorizontalLineSquare (unitInterval × unitInterval) A
      (MeasurableSpace.comap HorizontalLineSquare.equivProd inferInstance) inferInstance
      HorizontalLineSquare.equivProd HorizontalLineSquare.equivProd.injective ?_ _
      (HorizontalLineSquare.instMeasurableSpace_le_comap_equivProd A hA)
    rintro B ⟨C, hC, rfl⟩
    rwa [HorizontalLineSquare.equivProd.image_preimage]
  rw [hcomap, Measure.sum_apply _ hA.1]
  congr 1 with y
  have hm_prod : Measurable (fun x : unitInterval ↦ (x, y)) := by fun_prop
  rw [Measure.map_apply (measurable_horizLineEmbed y) hA,
    Measure.map_apply hm_prod hA.1]
  congr 1
  ext x
  simp

/-- Evaluation formula `μ(A) = ∑' y, volume (horizSection A y)` for any `𝒜`-measurable set `A`. -/
theorem horizontalLineMeasure_apply {A : Set HorizontalLineSquare} (hA : MeasurableSet A) :
    horizontalLineMeasure A = ∑' y : unitInterval, volume (horizSection A y) := by
  rw [horizontalLineMeasure_def, Measure.sum_apply _ hA]
  congr 1 with y
  rw [Measure.map_apply (measurable_horizLineEmbed y) hA, preimage_horizLineEmbed]

private lemma horizSection_horizontalLineSet (y z : unitInterval) :
    horizSection (horizontalLineSet y) z = if z = y then Set.univ else ∅ := by
  split_ifs with hzy
  · subst hzy; ext x; simp
  · ext x; simp [hzy]

/-- Each horizontal line `Ω_y` has `horizontalLineMeasure` equal to `1`. -/
@[simp]
theorem horizontalLineMeasure_horizontalLineSet (y : unitInterval) :
    horizontalLineMeasure (horizontalLineSet y) = 1 := by
  rw [horizontalLineMeasure_apply (measurableSet_horizontalLineSet y)]
  have hsec (z : unitInterval) :
      (volume : Measure unitInterval) (horizSection (horizontalLineSet y) z) =
        if z = y then 1 else 0 := by
    rw [horizSection_horizontalLineSet]; split_ifs <;> simp
  simp_rw [hsec, tsum_ite_eq]

/-- Intersecting any `𝒜`-measurable set `A` with `horizontalLineSet y` has measure
`volume (horizSection A y)`. -/
@[simp]
theorem horizontalLineMeasure_inter_horizontalLineSet {A : Set HorizontalLineSquare}
    (hA : MeasurableSet A) (y : unitInterval) :
    horizontalLineMeasure (A ∩ horizontalLineSet y) = volume (horizSection A y) := by
  rw [horizontalLineMeasure_apply (hA.inter (measurableSet_horizontalLineSet y))]
  have hsec (z : unitInterval) :
      (volume : Measure unitInterval) (horizSection (A ∩ horizontalLineSet y) z) =
        if z = y then volume (horizSection A y) else 0 := by
    split_ifs with hzy
    · subst hzy; congr 1; ext x; simp
    · convert measure_empty (μ := (volume : Measure unitInterval)); ext x; simp [hzy]
  simp_rw [hsec, tsum_ite_eq]

/-- Every horizontal line `Ω_y` is a σ-finite (in fact, measure-`1`) measurable set. -/
theorem isSigmaFiniteSet_horizontalLineSet (y : unitInterval) :
    IsSigmaFiniteSet horizontalLineMeasure (horizontalLineSet y) :=
  IsSigmaFiniteSet.of_measure_lt_top (measurableSet_horizontalLineSet y)
    (by simp [horizontalLineMeasure_horizontalLineSet])

/-- The horizontal lines `{Ω_y}_{y ∈ [0, 1]}` form a σ-finite partition of
`(HorizontalLineSquare, horizontalLineMeasure)`. -/
theorem isSigmaFinitePartition_horizontalLineSet :
    IsSigmaFinitePartition horizontalLineMeasure horizontalLineSet := by
  rw [isSigmaFinitePartition_iff]
  refine ⟨isSigmaFiniteSet_horizontalLineSet, fun y₁ y₂ hy ↦ ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hy ?_
    exact hp₁.symm.trans hp₂
  · ext p
    exact ⟨fun _ ↦ mem_univ p, fun _ ↦ mem_iUnion.mpr ⟨p.snd, rfl⟩⟩

end HorizontalMeasure

/-! ### 3. Dunford–Schwartz Conditions Hold, while Local Measurability `(**)` Fails -/

section DunfordSchwartzConditions

/-- The unit interval `[0, 1]` is uncountable (`volume Set.univ = 1 ≠ 0`). -/
theorem not_countable_univ_unitInterval : ¬ (Set.univ : Set unitInterval).Countable := fun h ↦ by
  have h0 := h.measure_zero (volume : Measure unitInterval)
  simp at h0

/-- Every `𝒜`-measurable set of finite `horizontalLineMeasure` projects to a countable subset of
vertical coordinates `[0, 1]`. -/
theorem countable_image_snd_of_measure_lt_top {A : Set HorizontalLineSquare}
    (hA : MeasurableSet A) (hfin : horizontalLineMeasure A < ∞) :
    (HorizontalLineSquare.snd '' A).Countable := by
  rcases (measurableSet_horizontalLineSquare_iff_countable_image_snd.mp hA).2 with hcnt | hcnt_compl
  · exact hcnt
  · exfalso
    let C : Set unitInterval := HorizontalLineSquare.snd '' Aᶜ
    have hC_inf : Cᶜ.Infinite := fun hCfin ↦
      not_countable_univ_unitInterval <| by
        rw [← union_compl_self C]
        exact hcnt_compl.union hCfin.countable
    have : Infinite ↥Cᶜ := hC_inf.to_subtype
    have hsec_univ : ∀ z : ↥Cᶜ,
        (volume : Measure unitInterval) (horizSection A z.1) = 1 := fun z ↦ by
      have huniv : horizSection A z.1 = Set.univ := by
        ext x
        simp only [mem_horizSection, mem_univ, iff_true]
        by_contra hxA
        exact z.2 ⟨⟨x, z.1⟩, hxA, rfl⟩
      rw [huniv, measure_univ]
    have htop : horizontalLineMeasure A = ∞ := by
      rw [horizontalLineMeasure_apply hA]
      refine top_unique ?_
      calc (∞ : ℝ≥0∞)
          = ∑' z : ↥Cᶜ, (1 : ℝ≥0∞) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
        _ = ∑' z : ↥Cᶜ, (volume : Measure unitInterval) (horizSection A z.1) := by
            simp_rw [hsec_univ]
        _ ≤ ∑' y : unitInterval, (volume : Measure unitInterval) (horizSection A y) :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun y ↦ (volume : Measure unitInterval) (horizSection A y))
    exact hfin.ne htop

/-- Dunford–Schwartz Condition 1 holds: every `𝒜`-measurable set `A` of finite
`horizontalLineMeasure` intersects at most countably many horizontal lines `horizontalLineSet y`. -/
theorem hasCountableFiniteMeasureIntersections_horizontalLineSet :
    HasCountableFiniteMeasureIntersections horizontalLineMeasure horizontalLineSet := by
  rw [hasCountableFiniteMeasureIntersections_iff]
  intro A hA hfin
  have heq : {y : unitInterval | (A ∩ horizontalLineSet y).Nonempty} =
      HorizontalLineSquare.snd '' A := by
    ext y
    exact ⟨fun ⟨p, hpA, hpy⟩ ↦ ⟨p, hpA, hpy⟩, fun ⟨p, hpA, hpy⟩ ↦ ⟨p, hpA, hpy⟩⟩
  rw [heq]
  exact countable_image_snd_of_measure_lt_top hA hfin

/-- Every σ-finite measurable set in `(HorizontalLineSquare, horizontalLineMeasure)` projects to a
countable subset of vertical coordinates `[0, 1]`. -/
theorem countable_image_snd_of_isSigmaFiniteSet {A : Set HorizontalLineSquare}
    (hA : IsSigmaFiniteSet horizontalLineMeasure A) :
    (HorizontalLineSquare.snd '' A).Countable := by
  have heq : HorizontalLineSquare.snd '' A =
      {y : unitInterval | (A ∩ horizontalLineSet y).Nonempty} := by
    ext y; exact ⟨fun ⟨p, hpA, hpy⟩ ↦ ⟨p, hpA, hpy⟩, fun ⟨p, hpA, hpy⟩ ↦ ⟨p, hpA, hpy⟩⟩
  rw [heq]
  exact hasCountableFiniteMeasureIntersections_horizontalLineSet.countable_of_isSigmaFiniteSet hA

/-- `horizontalLineMeasure` is genuinely not `SigmaFinite`. -/
theorem not_sigmaFinite_horizontalLineMeasure : ¬ SigmaFinite horizontalLineMeasure := fun hsf ↦ by
  have hcnt := countable_image_snd_of_isSigmaFiniteSet
    (isSigmaFiniteSet_univ (μ := horizontalLineMeasure))
  have himg : HorizontalLineSquare.snd '' (Set.univ : Set HorizontalLineSquare) = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨⟨0, y⟩, mem_univ _, rfl⟩⟩
  exact not_countable_univ_unitInterval (himg ▸ hcnt)

/-- Dunford–Schwartz Condition 2 / Condition `(*)` holds: if `A ∈ 𝒜` satisfies
`horizontalLineMeasure (A ∩ horizontalLineSet y) = 0` for every `y`, then
`horizontalLineMeasure A = 0`. -/
theorem hasNullDetermination_horizontalLineSet :
    HasNullDetermination horizontalLineMeasure horizontalLineSet := by
  rw [hasNullDetermination_iff]
  intro A hA h0
  rw [horizontalLineMeasure_apply hA]
  simp_rw [← horizontalLineMeasure_inter_horizontalLineSet hA, h0, tsum_zero]

/-- The vertical edge `{p : HorizontalLineSquare | p.fst = 0}` does not belong to `𝒜`. -/
theorem not_measurableSet_fst_eq_zero :
    ¬ MeasurableSet {p : HorizontalLineSquare | p.fst = 0} := by
  intro hA
  let A : Set HorizontalLineSquare := {p | p.fst = 0}
  have hsndA : HorizontalLineSquare.snd '' A = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨⟨0, y⟩, rfl, rfl⟩⟩
  have hsndAc : HorizontalLineSquare.snd '' Aᶜ = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨⟨1, y⟩, (one_ne_zero : (1 : unitInterval) ≠ 0), rfl⟩⟩
  rcases (measurableSet_horizontalLineSquare_iff_countable_image_snd.mp hA).2 with h₁ | h₂
  · exact not_countable_univ_unitInterval (hsndA ▸ h₁)
  · exact not_countable_univ_unitInterval (hsndAc ▸ h₂)

/-- `HorizontalLineSquare.equivProd` is not `(𝒜, Borel)`-measurable, confirming that `𝒜` is a
strict sub-σ-field of the Borel σ-field on `[0, 1] × [0, 1]`. -/
theorem HorizontalLineSquare.not_measurable_equivProd :
    ¬ Measurable HorizontalLineSquare.equivProd := fun hm ↦ by
  have hpre : HorizontalLineSquare.equivProd ⁻¹'
      (({(0 : unitInterval)} : Set unitInterval) ×ˢ (Set.univ : Set unitInterval)) =
      {p : HorizontalLineSquare | p.fst = 0} := by ext p; simp
  exact not_measurableSet_fst_eq_zero
    (hpre ▸ hm ((measurableSet_singleton 0).prod MeasurableSet.univ))

/-- Local measurability `(**)` fails for `horizontalLineSet`: the vertical edge
`A = {p | p.fst = 0}` intersects every horizontal line `Ω_y` in `{⟨0, y⟩} ∈ 𝒜`, yet `A ∉ 𝒜`. -/
theorem not_hasLocalMeasurability_horizontalLineSet :
    ¬ HasLocalMeasurability horizontalLineSet := by
  rw [hasLocalMeasurability_iff]
  intro hloc
  refine not_measurableSet_fst_eq_zero (hloc {p | p.fst = 0} fun y ↦ ?_)
  have heq : {p : HorizontalLineSquare | p.fst = 0} ∩ horizontalLineSet y =
      horizLineEmbed y '' {(0 : unitInterval)} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_horizontalLineSet, mem_image, mem_singleton_iff,
      exists_eq_left, horizLineEmbed_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ HorizontalLineSquare.ext h1.symm h2.symm,
      fun h ↦ by rw [← h]; exact ⟨rfl, rfl⟩⟩
  rw [heq]
  exact (measurableEmbedding_horizLineEmbed y).measurableSet_image.mpr (measurableSet_singleton 0)

end DunfordSchwartzConditions

/-! ### 4. Bounded Linear Functional `Tf = ∑_y ∫ f(x, y) x dx` and Non-Representability -/

section FunctionalAndGerm

/-- Bundled σ-finite set `Ω_y` in `SigmaFiniteSets horizontalLineMeasure`. -/
def horizontalLinePiece (y : unitInterval) : SigmaFiniteSets horizontalLineMeasure :=
  ⟨horizontalLineSet y, isSigmaFiniteSet_horizontalLineSet y⟩

@[simp, norm_cast, grind =]
theorem coe_horizontalLinePiece (y : unitInterval) :
    ((horizontalLinePiece y : SigmaFiniteSets horizontalLineMeasure) : Set HorizontalLineSquare) =
      horizontalLineSet y := rfl

/-- Measurable equivalence between `unitInterval` and `↥(horizontalLinePiece y)` sending
`x ↦ ⟨⟨x, y⟩, rfl⟩`. -/
def horizLineMeasurableEquiv (y : unitInterval) :
    unitInterval ≃ᵐ ↥(horizontalLinePiece y) where
  toFun x := ⟨horizLineEmbed y x, show horizLineEmbed y x ∈ horizontalLineSet y from rfl⟩
  invFun p := p.1.fst
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, hy⟩ ↦
    Subtype.ext (HorizontalLineSquare.ext rfl (mem_horizontalLineSet.mp hy).symm)
  measurable_toFun := (measurable_horizLineEmbed y).subtype_mk
  measurable_invFun := by
    intro s hs
    change MeasurableSet ((fun p : ↥(horizontalLinePiece y) ↦ p.1.fst) ⁻¹' s)
    have heq : (fun p : ↥(horizontalLinePiece y) ↦ p.1.fst) ⁻¹' s =
        Subtype.val ⁻¹' (horizLineEmbed y '' s) := by
      ext ⟨⟨x, z⟩, hz⟩
      cases mem_horizontalLineSet.mp hz
      simp [horizLineEmbed]
    rw [heq]
    exact measurable_subtype_coe
      ((measurableEmbedding_horizLineEmbed y).measurableSet_image.mpr hs)

@[simp, grind =]
theorem horizLineMeasurableEquiv_apply (y x : unitInterval) :
    (horizLineMeasurableEquiv y x : HorizontalLineSquare) = ⟨x, y⟩ := rfl

/-- `horizLineMeasurableEquiv y` pushes Lebesgue `volume` on `[0, 1]` forward to the subspace
measure `(horizontalLinePiece y).subMeasure`. -/
theorem map_volume_horizLineMeasurableEquiv (y : unitInterval) :
    (volume : Measure unitInterval).map (horizLineMeasurableEquiv y) =
      (horizontalLinePiece y).subMeasure := by
  ext t ht
  rw [Measure.map_apply (horizLineMeasurableEquiv y).measurable ht,
    (horizontalLinePiece y).subMeasure_apply]
  have himg_meas : MeasurableSet (Subtype.val '' t) :=
    (MeasurableEmbedding.subtype_coe (horizontalLinePiece y).measurableSet_coe).measurableSet_image
      |>.mpr ht
  have hsub : (Subtype.val : ↥(horizontalLinePiece y) → HorizontalLineSquare) '' t ⊆
      horizontalLineSet y := by rintro _ ⟨p, _, rfl⟩; exact p.2
  rw [(inter_eq_self_of_subset_left hsub).symm,
    horizontalLineMeasure_inter_horizontalLineSet himg_meas y]
  congr 1; ext x
  simp only [mem_preimage, mem_horizSection, mem_image, Subtype.exists]
  exact ⟨fun hx ↦ ⟨⟨x, y⟩, rfl, hx, rfl⟩, fun ⟨p, hp, hpt, hpx⟩ ↦ by subst hpx; exact hpt⟩

/-- Every Borel subset of a σ-finite set `A` in `HorizontalLineSquare` belongs to `𝒜`. -/
private lemma measurableSet_of_subset_isSigmaFiniteSet {A B : Set HorizontalLineSquare}
    (hA : IsSigmaFiniteSet horizontalLineMeasure A) (hBA : B ⊆ A)
    (hB_borel : MeasurableSet (HorizontalLineSquare.equivProd '' B)) :
    MeasurableSet B := by
  rw [measurableSet_horizontalLineSquare_iff_countable_image_snd]
  exact ⟨hB_borel, Or.inl ((countable_image_snd_of_isSigmaFiniteSet hA).mono (image_mono hBA))⟩

/-- Restricting the horizontal coordinate `fst` to any `A : SigmaFiniteSets horizontalLineMeasure`
is measurable with respect to the subspace σ-field on `↥A`. -/
theorem measurable_fst_on_sigmaFiniteSet (A : SigmaFiniteSets horizontalLineMeasure) :
    Measurable (fun p : ↥A ↦ p.1.fst) := by
  intro s hs
  let B : Set HorizontalLineSquare := (A : Set HorizontalLineSquare) ∩ {q | q.fst ∈ s}
  have hBm : MeasurableSet B := by
    refine measurableSet_of_subset_isSigmaFiniteSet A.isSigmaFiniteSet inter_subset_left ?_
    have himg : HorizontalLineSquare.equivProd '' B =
        (HorizontalLineSquare.equivProd '' (A : Set HorizontalLineSquare)) ∩
          (s ×ˢ (Set.univ : Set unitInterval)) := by ext ⟨u, v⟩; simp [B]
    rw [himg]
    exact A.measurableSet_coe.1.inter (hs.prod MeasurableSet.univ)
  have hpre : (fun p : ↥A ↦ p.1.fst) ⁻¹' s = Subtype.val ⁻¹' B := by ext p; simp [B]
  rw [hpre]
  exact measurable_subtype_coe hBm

/-- The horizontal-coordinate measure germ `G = (g_A)` on `horizontalLineMeasure`, assigning
`g_A(x, y) = x` on every σ-finite set `A ∈ 𝒮(μ)`. -/
def horizontalCoordGerm : MeasureGerm horizontalLineMeasure where
  fn _ p := ((p.1.fst : ℝ) : EReal)
  measurable_fn A :=
    measurable_coe_real_ereal.comp
      (measurable_subtype_coe.comp (measurable_fst_on_sigmaFiniteSet A))
  iSup_essSup_lt_top := by
    refine lt_of_le_of_lt (iSup_le fun A ↦ ?_) ENNReal.one_lt_top
    refine essSup_le_of_ae_le 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [EReal.abs_def, abs_of_nonneg (unitInterval.nonneg p.1.fst)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (unitInterval.le_one p.1.fst)
  consistent _ _ := EventuallyEq.rfl

@[simp, grind =]
theorem horizontalCoordGerm_fn (A : SigmaFiniteSets horizontalLineMeasure) (p : ↥A) :
    horizontalCoordGerm.fn A p = ((p.1.fst : ℝ) : EReal) := rfl

/-- The germ norm of `horizontalCoordGerm` equals `1`. -/
@[simp]
theorem norm_horizontalCoordGerm : ‖horizontalCoordGerm‖ = 1 := by
  apply le_antisymm
  · rw [MeasureGerm.norm_le_iff_eSliceNorm_le zero_le_one, ENNReal.ofReal_one]
    intro A
    refine essSup_le_of_ae_le 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [horizontalCoordGerm_fn, EReal.abs_def, abs_of_nonneg (unitInterval.nonneg p.1.fst)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (unitInterval.le_one p.1.fst)
  · refine le_trans ?_ (horizontalCoordGerm.sliceNorm_le_norm (horizontalLinePiece 0))
    by_contra! hlt
    set r : ℝ := horizontalCoordGerm.sliceNorm (horizontalLinePiece 0)
    have hr_nonneg : 0 ≤ r := horizontalCoordGerm.sliceNorm_nonneg (horizontalLinePiece 0)
    set m : ℝ := (1 + r) / 2
    have hm_def : m = (1 + r) / 2 := rfl
    let a : unitInterval := ⟨m, by linarith, by linarith⟩
    have hrm : r < m := by linarith
    have haeL := horizontalCoordGerm.ae_abs_le_eSliceNorm (horizontalLinePiece 0)
    rw [← horizontalCoordGerm.ofReal_sliceNorm (horizontalLinePiece 0),
      ← map_volume_horizLineMeasurableEquiv 0,
      (horizLineMeasurableEquiv 0).measurableEmbedding.ae_map_iff] at haeL
    have hae_vol : ∀ᵐ x : unitInterval ∂volume, ENNReal.ofReal (x : ℝ) ≤ ENNReal.ofReal r := by
      filter_upwards [haeL] with x hx
      simpa [r, horizontalCoordGerm_fn, EReal.abs_def,
        abs_of_nonneg (unitInterval.nonneg x)] using hx
    have hnull : (volume : Measure unitInterval) (Set.Ici a) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_vol)
      rw [mem_ofPred_eq]
      exact fun hle ↦ (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hrm).trans_le
        (ENNReal.ofReal_le_ofReal (hx : m ≤ (x : ℝ)))).not_ge hle
    rw [unitInterval.volume_Ici, ENNReal.ofReal_eq_zero] at hnull
    linarith [show (a : ℝ) = m from rfl]

/-- For every `f : Lp ℝ 1 horizontalLineMeasure`, `p ↦ f p * p.fst` is `𝒜`-measurable. -/
private lemma measurable_mul_fst_of_lp (f : Lp ℝ 1 horizontalLineMeasure) :
    Measurable (fun p : HorizontalLineSquare ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ)) := by
  let h : HorizontalLineSquare → ℝ :=
    fun p ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ)
  let F : Set HorizontalLineSquare := {p | (f : HorizontalLineSquare → ℝ) p ≠ 0}
  have hF_sf : IsSigmaFiniteSet horizontalLineMeasure F := lp_isSigmaFiniteSet_support f
  have hF_cnt : (HorizontalLineSquare.snd '' F).Countable :=
    countable_image_snd_of_isSigmaFiniteSet hF_sf
  have h_borel : Measurable (h ∘ HorizontalLineSquare.equivProd.symm) := by
    have hf_borel : Measurable
        ((f : HorizontalLineSquare → ℝ) ∘ HorizontalLineSquare.equivProd.symm) :=
      (Lp.stronglyMeasurable f).measurable.comp measurable_equivProd_symm
    have hfst_borel : Measurable
        (fun q : unitInterval × unitInterval ↦ (q.1 : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    exact hf_borel.mul hfst_borel
  intro U hU
  rw [measurableSet_horizontalLineSquare_iff_countable_image_snd]
  have himg : HorizontalLineSquare.equivProd '' (h ⁻¹' U) =
      (h ∘ HorizontalLineSquare.equivProd.symm) ⁻¹' U := by
    rw [HorizontalLineSquare.equivProd.image_eq_preimage_symm, preimage_comp]
  refine ⟨himg ▸ h_borel hU, ?_⟩
  by_cases h0 : (0 : ℝ) ∈ U
  · refine Or.inr (hF_cnt.mono (image_mono ?_))
    intro p hp
    rw [mem_ofPred_eq]
    exact fun hfp0 ↦ hp (by change h p ∈ U; simpa [h, hfp0] using h0)
  · refine Or.inl (hF_cnt.mono (image_mono ?_))
    intro p hp
    rw [mem_ofPred_eq]
    exact fun hfp0 ↦ h0 ((show h p = 0 by simp [h, hfp0]) ▸ hp)

/-- For every `f : Lp ℝ 1 horizontalLineMeasure`, `p ↦ f p * p.fst` is integrable with respect to
`horizontalLineMeasure`. -/
theorem integrable_mul_fst_horizontalLineMeasure (f : Lp ℝ 1 horizontalLineMeasure) :
    Integrable (fun p : HorizontalLineSquare ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ))
      horizontalLineMeasure := by
  have hfi : Integrable (f : HorizontalLineSquare → ℝ) horizontalLineMeasure :=
    memLp_one_iff_integrable.mp (Lp.memLp f)
  refine hfi.mono (measurable_mul_fst_of_lp f).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (p.fst : ℝ), abs_of_nonneg (unitInterval.nonneg p.fst)]
  exact mul_le_of_le_one_right (_root_.norm_nonneg ((f : HorizontalLineSquare → ℝ) p))
    (unitInterval.le_one p.fst)

/-- For every `f : Lp ℝ 1 horizontalLineMeasure` and every `y : unitInterval`, the horizontal-line
slice `x ↦ f ⟨x, y⟩ * x` is Lebesgue integrable on `unitInterval`. -/
theorem integrable_mul_fst_horizSection (f : Lp ℝ 1 horizontalLineMeasure) (y : unitInterval) :
    Integrable (fun x : unitInterval ↦ (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ))
      volume := by
  have hle : (volume : Measure unitInterval).map (horizLineEmbed y) ≤ horizontalLineMeasure := by
    rw [horizontalLineMeasure_def]
    exact Measure.le_sum
      (fun z : unitInterval ↦ (volume : Measure unitInterval).map (horizLineEmbed z)) y
  have hmap := (integrable_mul_fst_horizontalLineMeasure f).mono_measure hle
  exact (measurableEmbedding_horizLineEmbed y).integrable_map_iff.mp hmap

/-- For every `f : Lp ℝ 1 horizontalLineMeasure`, the horizontal-line integrals
`y ↦ ∫ x : unitInterval, f ⟨x, y⟩ * x` have sum equal to the global Bochner integral against
`horizontalLineMeasure`. -/
theorem hasSum_integral_mul_fst (f : Lp ℝ 1 horizontalLineMeasure) :
    HasSum (fun y : unitInterval ↦
        ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ))
      (∫ p : HorizontalLineSquare,
        (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ) ∂horizontalLineMeasure) := by
  have hsum := hasSum_integral_measure (integrable_mul_fst_horizontalLineMeasure f)
  refine hsum.congr_fun fun y ↦ ?_
  simpa [horizLineEmbed] using ((measurableEmbedding_horizLineEmbed y).integral_map
    (fun p : HorizontalLineSquare ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ))).symm

/-- For every `f : Lp ℝ 1 horizontalLineMeasure`, `y ↦ ∫ x : unitInterval, f ⟨x, y⟩ * x` is
summable over `y : unitInterval`. -/
theorem summable_integral_mul_fst (f : Lp ℝ 1 horizontalLineMeasure) :
    Summable (fun y : unitInterval ↦
      ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ)) :=
  (hasSum_integral_mul_fst f).summable

/-- `horizontalCoordGerm.toDual f` evaluates to the horizontal-section sum
`∑' y, ∫ x, f ⟨x, y⟩ * x`. -/
theorem horizontalCoordGerm_toDual_apply (f : Lp ℝ 1 horizontalLineMeasure) :
    horizontalCoordGerm.toDual f =
      ∑' y : unitInterval,
        ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ) := by
  let F := SigmaFiniteSets.supportLp f
  rw [MeasureGerm.toDual_apply, MeasureGerm.evalLp_def]
  have hreal : ∀ q : ↥F,
      (f : HorizontalLineSquare → ℝ) q.1 * (horizontalCoordGerm.fn F q).toReal =
        (f : HorizontalLineSquare → ℝ) q.1 * (q.1.fst : ℝ) := fun q ↦ by
    rw [horizontalCoordGerm_fn, EReal.toReal_coe]
  rw [integral_congr_ae (ae_of_all _ hreal),
    F.integral_subMeasure (fun p ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ)),
    ← integral_indicator F.measurableSet_coe]
  have hind : (F : Set HorizontalLineSquare).indicator
      (fun p ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ)) =
      fun p ↦ (f : HorizontalLineSquare → ℝ) p * (p.fst : ℝ) := by
    ext p
    by_cases hp : p ∈ (F : Set HorizontalLineSquare)
    · exact indicator_of_mem hp _
    · have hf0 : (f : HorizontalLineSquare → ℝ) p = 0 := not_not.mp hp
      simp [indicator_of_notMem hp, hf0]
  rw [hind, (hasSum_integral_mul_fst f).tsum_eq]

/-- The continuous linear functional `Tf = ∑' y, ∫ x, f ⟨x, y⟩ * x` on
`Lp ℝ 1 horizontalLineMeasure`. -/
def horizontalLineFunctional : StrongDual ℝ (Lp ℝ 1 horizontalLineMeasure) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∑' y : unitInterval,
          ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ)
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [← horizontalCoordGerm_toDual_apply]
        exact map_add horizontalCoordGerm.toDual f₁ f₂
      map_smul' := fun c f ↦ by
        simp_rw [RingHom.id_apply, ← horizontalCoordGerm_toDual_apply]
        exact map_smul horizontalCoordGerm.toDual c f }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← horizontalCoordGerm_toDual_apply]
      simpa only [MeasureGerm.norm_toDual, norm_horizontalCoordGerm, one_mul] using
        horizontalCoordGerm.toDual.le_opNorm f

/-- Evaluation formula `horizontalLineFunctional f = ∑' y, ∫ x, f ⟨x, y⟩ * x`. -/
@[simp, grind =]
theorem horizontalLineFunctional_apply (f : Lp ℝ 1 horizontalLineMeasure) :
    horizontalLineFunctional f =
      ∑' y : unitInterval,
        ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ) :=
  rfl

/-- `horizontalCoordGerm.toDual` coincides with `horizontalLineFunctional`. -/
theorem horizontalCoordGerm_toDual :
    horizontalCoordGerm.toDual = horizontalLineFunctional :=
  ContinuousLinearMap.ext horizontalCoordGerm_toDual_apply

/-- The dual germ `MeasureGerm.ofDual horizontalLineFunctional` is equivalent (`≈`) to
`horizontalCoordGerm`. -/
theorem ofDual_horizontalLineFunctional_equiv :
    MeasureGerm.ofDual horizontalLineFunctional ≈ horizontalCoordGerm := by
  rw [← horizontalCoordGerm_toDual]
  exact MeasureGerm.ofDual_toDual_equiv horizontalCoordGerm

/-- `horizontalLineFunctional` is contractive: `|horizontalLineFunctional f| ≤ ‖f‖`. -/
theorem abs_horizontalLineFunctional_apply_le (f : Lp ℝ 1 horizontalLineMeasure) :
    |horizontalLineFunctional f| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs, ← horizontalCoordGerm_toDual]
  simpa only [MeasureGerm.norm_toDual, norm_horizontalCoordGerm, one_mul] using
    horizontalCoordGerm.toDual.le_opNorm f

/-- The operator norm of `horizontalLineFunctional` equals `1`. -/
@[simp]
theorem norm_horizontalLineFunctional : ‖horizontalLineFunctional‖ = 1 := by
  rw [← horizontalCoordGerm_toDual, MeasureGerm.norm_toDual, norm_horizontalCoordGerm]

/-- `Lp ℝ 1 horizontalLineMeasure` is nontrivial. -/
instance instNontrivialLpOneHorizontalLineMeasure :
    Nontrivial (Lp ℝ 1 horizontalLineMeasure) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 : horizontalLineFunctional = 0 := Subsingleton.elim _ _
  have hnorm := norm_horizontalLineFunctional
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `horizontalCoordGerm` is not representable by any single `𝒜`-measurable function. -/
theorem not_isRepresentable_horizontalCoordGerm : ¬ horizontalCoordGerm.IsRepresentable := by
  rw [MeasureGerm.isRepresentable_def]
  rintro ⟨g, hg⟩
  rw [MeasureGerm.isRepresentedBy_def] at hg
  rcases hg with ⟨hgm, hgae⟩
  let halfReal : ℝ := 1 / 2
  let halfUI : unitInterval := ⟨halfReal, by norm_num [halfReal], by norm_num [halfReal]⟩
  let S : Set HorizontalLineSquare := {p | g p ≤ (halfReal : EReal)}
  have hSm : MeasurableSet S := hgm measurableSet_Iic
  have hae_line : ∀ y : unitInterval,
      ∀ᵐ x : unitInterval ∂volume, g ⟨x, y⟩ = ((x : ℝ) : EReal) := fun y ↦ by
    have hy := hgae (horizontalLinePiece y)
    rw [EventuallyEq, ← map_volume_horizLineMeasurableEquiv y,
      (horizLineMeasurableEquiv y).measurableEmbedding.ae_map_iff] at hy
    filter_upwards [hy] with x hx
    exact hx
  rcases (measurableSet_horizontalLineSquare_iff_countable_image_snd.mp hSm).2 with hcntS | hcntSc
  · have hne : (HorizontalLineSquare.snd '' S)ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      exact not_countable_univ_unitInterval (hemp ▸ hcntS)
    rcases hne with ⟨y₀, hy₀⟩
    have hnotS : ∀ x : unitInterval, ⟨x, y₀⟩ ∉ S := fun x hxS ↦ hy₀ ⟨⟨x, y₀⟩, hxS, rfl⟩
    have hnull : (volume : Measure unitInterval) (Set.Icc 0 halfUI) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hae_line y₀))
      intro x hx
      rw [mem_ofPred_eq]
      exact fun hgx ↦ hnotS x (by change g ⟨x, y₀⟩ ≤ _; rw [hgx, EReal.coe_le_coe_iff]; exact hx.2)
    rw [unitInterval.volume_Icc] at hnull
    norm_num [halfUI, halfReal] at hnull
  · have hne : (HorizontalLineSquare.snd '' Sᶜ)ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      exact not_countable_univ_unitInterval (hemp ▸ hcntSc)
    rcases hne with ⟨y₀, hy₀⟩
    have hmemS : ∀ x : unitInterval, ⟨x, y₀⟩ ∈ S := fun x ↦ by
      by_contra hxS
      exact hy₀ ⟨⟨x, y₀⟩, hxS, rfl⟩
    have hnull : (volume : Measure unitInterval) (Set.Ioc halfUI 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (hae_line y₀))
      rw [mem_ofPred_eq]
      exact fun hgx ↦ hx.1.not_ge (EReal.coe_le_coe_iff.mp (hgx ▸ hmemS x))
    rw [unitInterval.volume_Ioc] at hnull
    norm_num [halfUI, halfReal] at hnull

/-- The germ `MeasureGerm.ofDual horizontalLineFunctional` associated with
`horizontalLineFunctional` cannot be represented by a single `𝒜`-measurable function. -/
theorem not_isRepresentable_ofDual_horizontalLineFunctional :
    ¬ (MeasureGerm.ofDual horizontalLineFunctional).IsRepresentable := by
  rw [MeasureGerm.isRepresentable_congr_equiv ofDual_horizontalLineFunctional_equiv]
  exact not_isRepresentable_horizontalCoordGerm

/-- The element `(LInftyInfty.dualOneEquiv horizontalLineMeasure).symm horizontalLineFunctional` in
`L_{∞,∞}(μ)` corresponding to `horizontalLineFunctional` is not representable by a single
`𝒜`-measurable function. -/
theorem not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional :
    ¬ ((LInftyInfty.dualOneEquiv horizontalLineMeasure).symm
        horizontalLineFunctional).IsRepresentable := by
  rw [LInftyInfty.dualOneEquiv_symm_apply, LInftyInfty.isRepresentable_mk]
  exact not_isRepresentable_ofDual_horizontalLineFunctional

/-- No `𝒜`-measurable real-valued function `g : HorizontalLineSquare → ℝ` agrees slicewise almost
everywhere on every `A ∈ 𝒮(μ)` with `(MeasureGerm.ofDual horizontalLineFunctional).fn A`. -/
theorem not_exists_measurable_real_representing_horizontalLineFunctional :
    ¬ ∃ g : HorizontalLineSquare → ℝ, Measurable g ∧
      ∀ A : SigmaFiniteSets horizontalLineMeasure,
        (fun p : ↥A ↦ (g p.1 : EReal)) =ᵐ[A.subMeasure]
          (MeasureGerm.ofDual horizontalLineFunctional).fn A := by
  rw [← MeasureGerm.isRepresentable_iff_exists_real]
  exact not_isRepresentable_ofDual_horizontalLineFunctional

/-- No global `L∞` element `g : Lp ℝ ∞ horizontalLineMeasure` represents
`horizontalLineFunctional` via `horizontalLineFunctional f = ∫ p, g p * f p ∂μ`. -/
theorem not_exists_lp_top_representing_horizontalLineFunctional :
    ¬ ∃ g : Lp ℝ ∞ horizontalLineMeasure,
      ∀ f : Lp ℝ 1 horizontalLineMeasure,
        horizontalLineFunctional f =
          ∫ p : HorizontalLineSquare,
            (g : HorizontalLineSquare → ℝ) p * (f : HorizontalLineSquare → ℝ) p
            ∂horizontalLineMeasure := by
  rintro ⟨g, hg⟩
  have hdual : LInftyInfty.dualOneEquiv horizontalLineMeasure (LInftyInfty.ofLpTop g) =
      horizontalLineFunctional := by
    ext f
    rw [LInftyInfty.dualOneEquiv_apply, LInftyInfty.toDual_ofLpTop_apply, hg f]
  have hsymm : (LInftyInfty.dualOneEquiv horizontalLineMeasure).symm horizontalLineFunctional =
      LInftyInfty.ofLpTop g := by
    rw [← hdual, LinearIsometryEquiv.symm_apply_apply]
  exact not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional
    (hsymm ▸ LInftyInfty.isRepresentable_ofLpTop g)

/-- Headline summary of the horizontal-line counterexample on `[0, 1] × [0, 1]`:
`(HorizontalLineSquare, horizontalLineMeasure)` is partitioned into disjoint measure-`1` sets
`horizontalLineSet y` satisfying both Dunford–Schwartz conditions
(`HasCountableFiniteMeasureIntersections` and `HasNullDetermination`), yet local measurability
(`HasLocalMeasurability`) fails, and the norm-`1` functional
`Tf = ∑' y, ∫ x, f ⟨x, y⟩ * x` on `L₁(μ)` induces a dual germ that cannot be represented by any
single measurable function (nor by any element of `L∞(μ)`). -/
theorem dunford_schwartz_remark_counterexample :
    ¬ SigmaFinite horizontalLineMeasure ∧
      (∀ y : unitInterval, horizontalLineMeasure (horizontalLineSet y) = 1) ∧
      IsSigmaFinitePartition horizontalLineMeasure horizontalLineSet ∧
      HasCountableFiniteMeasureIntersections horizontalLineMeasure horizontalLineSet ∧
      HasNullDetermination horizontalLineMeasure horizontalLineSet ∧
      ¬ HasLocalMeasurability horizontalLineSet ∧
      (∀ f : Lp ℝ 1 horizontalLineMeasure,
        Summable (fun y : unitInterval ↦
          ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ)) ∧
        horizontalLineFunctional f =
          ∑' y : unitInterval,
            ∫ x : unitInterval, (f : HorizontalLineSquare → ℝ) ⟨x, y⟩ * (x : ℝ)) ∧
      ‖horizontalLineFunctional‖ = 1 ∧
      ¬ (MeasureGerm.ofDual horizontalLineFunctional).IsRepresentable ∧
      ¬ ((LInftyInfty.dualOneEquiv horizontalLineMeasure).symm
          horizontalLineFunctional).IsRepresentable ∧
      ¬ ∃ g : Lp ℝ ∞ horizontalLineMeasure,
        ∀ f : Lp ℝ 1 horizontalLineMeasure,
          horizontalLineFunctional f =
            ∫ p : HorizontalLineSquare,
              (g : HorizontalLineSquare → ℝ) p * (f : HorizontalLineSquare → ℝ) p
              ∂horizontalLineMeasure :=
  ⟨not_sigmaFinite_horizontalLineMeasure,
    horizontalLineMeasure_horizontalLineSet,
    isSigmaFinitePartition_horizontalLineSet,
    hasCountableFiniteMeasureIntersections_horizontalLineSet,
    hasNullDetermination_horizontalLineSet,
    not_hasLocalMeasurability_horizontalLineSet,
    fun f ↦ ⟨summable_integral_mul_fst f, horizontalLineFunctional_apply f⟩,
    norm_horizontalLineFunctional, not_isRepresentable_ofDual_horizontalLineFunctional,
    not_isRepresentable_dualOneEquiv_symm_horizontalLineFunctional,
    not_exists_lp_top_representing_horizontalLineFunctional⟩

end FunctionalAndGerm

end Papers.arxiv_2405_20360
