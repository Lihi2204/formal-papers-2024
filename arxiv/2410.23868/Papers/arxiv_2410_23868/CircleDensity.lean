module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Small-Difference Measures and Unit-Arc Densities on the Additive Circle

Measure-theoretic foundations on the additive circle $S = \mathbb{R} / L\mathbb{Z}$
(`AddCircle L`) equipped with its canonical Haar measure of total mass $L$, formalizing unit
arcs, circle intervals, the small-difference pair measure $\Phi(A)$, and the forward and
symmetric unit-arc density functions $f_A$ and $g_A$.

## Main declarations

* **Unit arcs, close pairs, and circle intervals**:
  * `unitArc`, `unitArc_def`, `mem_unitArc_iff`, `unitArc_coe_eq`, `measurableSet_unitArc`,
    `volume_unitArc_inter_eq_real`, `volume_unitArc`.
  * `closePairs`, `closePairs_def`, `mem_closePairs_iff`, `closePairs_empty`,
    `measurableSet_closePairs`.
  * `IsCircleInterval`, `isCircleInterval_def`, `isCircleInterval_iff`,
    `IsCircleInterval.measurableSet`, `IsCircleInterval.vadd`.
  * `IsFiniteCircleIntervalUnion`, `isFiniteCircleIntervalUnion_def`,
    `isFiniteCircleIntervalUnion_iff`, `IsFiniteCircleIntervalUnion.measurableSet`.
* **Small-difference measure and unit-arc densities**:
  * `smallDiffMeasure`, `smallDiffMeasure_def`, `smallDiffMeasure_empty`,
    `smallDiffMeasure_nonneg`, `smallDiffMeasure_vadd`, `smallDiffMeasure_congr_ae`,
    `smallDiffMeasure_eq_sq_of_eq_one`.
  * `forwardUnitDensity`, `forwardUnitDensity_def`, `forwardUnitDensity_empty`,
    `forwardUnitDensity_nonneg`, `forwardUnitDensity_mono`, `forwardUnitDensity_le_one`,
    `forwardUnitDensity_congr_ae`, `forwardUnitDensity_vadd`, `forwardUnitDensity_coe_eq`,
    `lipschitzWith_forwardUnitDensity_coe`, `continuous_forwardUnitDensity`,
    `smallDiffMeasure_eq_setIntegral_forwardUnitDensity`, `integral_forwardUnitDensity`,
    `forwardUnitDensity_add_eq_one_of_partition`.
  * `symmUnitDensity`, `symmUnitDensity_def`, `symmUnitDensity_empty`, `symmUnitDensity_nonneg`,
    `symmUnitDensity_mono`, `symmUnitDensity_congr_ae`, `symmUnitDensity_vadd`,
    `symmUnitDensity_coe_eq`, `lipschitzWith_symmUnitDensity_coe`, `continuous_symmUnitDensity`,
    `setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure`.

## Source correspondence

Formalizes the unit-arc density definitions and integral identities of
`main.tex` (`arXiv:2410.23868`):

* Section 1.1 (`main.tex`, lines 304–312): `unitArc`, `closePairs`, `smallDiffMeasure`.
* Section 2, Fubini identity & Equation `(2.1)` (`\label{eq:1}`, `main.tex`, lines 448–486):
  `forwardUnitDensity`, `smallDiffMeasure_eq_setIntegral_forwardUnitDensity`,
  `integral_forwardUnitDensity`, `forwardUnitDensity_add_eq_one_of_partition`.
* Section 2, symmetric density $g_A$ and Lemma 2.3 (`main.tex`, lines 502–553):
  `symmUnitDensity`, `symmUnitDensity_coe_eq`,
  `setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure`.
* Section 3, $1$-Lipschitz regularity of $g_A$ (`main.tex`, lines 990–1000):
  `lipschitzWith_forwardUnitDensity_coe`, `lipschitzWith_symmUnitDensity_coe`,
  `continuous_forwardUnitDensity`, `continuous_symmUnitDensity`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Unit arcs, close pairs, and circle intervals -/

section BasicDefs

variable {L : ℝ}

/-- The forward unit arc $[x, x + 1]$ in the additive circle $\mathbb{R} / L\mathbb{Z}$, defined as
the set of points $y$ such that $y - x$ belongs to the image of $[0, 1] \subseteq \mathbb{R}$ under
the canonical quotient projection. -/
def unitArc (x : AddCircle L) : Set (AddCircle L) :=
  {y : AddCircle L | y - x ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `unitArc`. -/
theorem unitArc_def (x : AddCircle L) :
    unitArc x = {y : AddCircle L | y - x ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_unitArc_iff {x y : AddCircle L} :
    y ∈ unitArc x ↔ y - x ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- For any real representative $x'$, the forward unit arc at $(x' : \mathrm{AddCircle}\ L)$ is the
quotient image of the real closed interval $[x', x' + 1]$. -/
theorem unitArc_coe_eq (x' : ℝ) :
    unitArc (x' : AddCircle L) = ((↑) : ℝ → AddCircle L) '' Set.Icc x' (x' + 1) := by
  ext y
  simp only [mem_unitArc_iff, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hty⟩
    exact ⟨x' + t, ⟨by linarith, by linarith⟩, by rw [coe_add L, hty, add_sub_cancel]⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨s - x', ⟨by linarith, by linarith⟩, coe_sub L s x'⟩

private lemma mem_unitArc_iff_mem_unitArc_sub_one {x y : AddCircle L} :
    y ∈ unitArc x ↔ x ∈ unitArc (y - ((1 : ℝ) : AddCircle L)) := by
  simp only [mem_unitArc_iff, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hty⟩
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [coe_sub L 1 t, hty]
    abel
  · rintro ⟨s, ⟨hs0, hs1⟩, hsx⟩
    refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [coe_sub L 1 s, hsx]
    abel

/-- Every forward unit arc in $\mathrm{AddCircle}\ L$ is measurable. -/
theorem measurableSet_unitArc (x : AddCircle L) : MeasurableSet (unitArc x) := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [unitArc_coe_eq]
  exact (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet

/-- The set of ordered pairs $(x, y) \in A \times A$ in $\mathrm{AddCircle}\ L$ whose circular
difference $y - x$ lies in the image of $[0, 1]$. -/
def closePairs (A : Set (AddCircle L)) : Set (AddCircle L × AddCircle L) :=
  {p ∈ A ×ˢ A | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `closePairs`. -/
theorem closePairs_def (A : Set (AddCircle L)) :
    closePairs A = {p ∈ A ×ˢ A | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_closePairs_iff {A : Set (AddCircle L)} {p : AddCircle L × AddCircle L} :
    p ∈ closePairs A ↔
      p ∈ A ×ˢ A ∧ p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp, grind =]
theorem closePairs_empty : closePairs (∅ : Set (AddCircle L)) = ∅ := by
  ext p
  simp

/-- For any measurable set $A \subseteq \mathrm{AddCircle}\ L$, `closePairs A` is measurable in the
product space. -/
theorem measurableSet_closePairs {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    MeasurableSet (closePairs A) := by
  have hK : MeasurableSet (((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  exact (hA.prod hA).inter ((measurable_snd.sub measurable_fst) hK)

/-- A subset of $\mathrm{AddCircle}\ L$ is a circle interval if it is the quotient image of an
order-connected subset of $\mathbb{R}$. -/
def IsCircleInterval (I : Set (AddCircle L)) : Prop :=
  ∃ J : Set ℝ, J.OrdConnected ∧ ((↑) : ℝ → AddCircle L) '' J = I

/-- Definitional equality for `IsCircleInterval`. -/
theorem isCircleInterval_def (I : Set (AddCircle L)) :
    IsCircleInterval I = (∃ J : Set ℝ, J.OrdConnected ∧ ((↑) : ℝ → AddCircle L) '' J = I) :=
  rfl

@[simp, grind =]
theorem isCircleInterval_iff {I : Set (AddCircle L)} :
    IsCircleInterval I ↔ ∃ J : Set ℝ, J.OrdConnected ∧ ((↑) : ℝ → AddCircle L) '' J = I :=
  Iff.rfl

/-- Circle intervals are preserved under additive translation on $\mathrm{AddCircle}\ L$. -/
theorem IsCircleInterval.vadd (c : AddCircle L) {I : Set (AddCircle L)} (hI : IsCircleInterval I) :
    IsCircleInterval (c +ᵥ I) := by
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨J, hJ, rfl⟩ := hI
  refine ⟨(c' + ·) '' J, ⟨?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    exact ⟨z - c', hJ.out ha hb ⟨by linarith, by linarith⟩, by ring⟩
  · ext y
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨(a : AddCircle L), ⟨a, ha, rfl⟩, (coe_add L c' a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c' + a, ⟨a, ha, rfl⟩, coe_add L c' a⟩

/-- Every circle interval in $\mathrm{AddCircle}\ L$ is measurable. -/
theorem IsCircleInterval.measurableSet {I : Set (AddCircle L)} (hI : IsCircleInterval I) :
    MeasurableSet I := by
  obtain ⟨J, hJ, rfl⟩ := hI
  rw [← union_sdiff_cancel (interior_subset (s := J)), image_union]
  have hopen : IsOpen (((↑) : ℝ → AddCircle L) '' interior J) :=
    QuotientAddGroup.isOpenMap_coe (interior J) isOpen_interior
  have hfin : (J \ interior J).Finite := by
    have hmin : {x ∈ J | ∀ y ∈ J, x ≤ y}.Subsingleton := fun x hx y hy ↦
      le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    have hmax : {x ∈ J | ∀ y ∈ J, y ≤ x}.Subsingleton := fun x hx y hy ↦
      le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    refine (hmin.finite.union hmax.finite).subset ?_
    rintro x ⟨hxJ, hxint⟩
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, hxJ, true_and, not_or, not_forall, not_le] at hnot
    obtain ⟨⟨a, haJ, hax⟩, ⟨b, hbJ, hxb⟩⟩ := hnot
    exact hxint (mem_interior.mpr
      ⟨Set.Ioo a b, Ioo_subset_Icc_self.trans (hJ.out haJ hbJ), isOpen_Ioo, ⟨hax, hxb⟩⟩)
  exact hopen.measurableSet.union ((hfin.image _).isClosed.measurableSet)

/-- A subset of $\mathrm{AddCircle}\ L$ is a finite union of circle intervals if it can be written
as $\bigcup_{i < n} I_i$ for a finite family of circle intervals. -/
def IsFiniteCircleIntervalUnion (A : Set (AddCircle L)) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Set (AddCircle L)), (∀ i, IsCircleInterval (I i)) ∧ A = ⋃ i, I i

/-- Definitional equality for `IsFiniteCircleIntervalUnion`. -/
theorem isFiniteCircleIntervalUnion_def (A : Set (AddCircle L)) :
    IsFiniteCircleIntervalUnion A =
      (∃ (n : ℕ) (I : Fin n → Set (AddCircle L)), (∀ i, IsCircleInterval (I i)) ∧ A = ⋃ i, I i) :=
  rfl

@[simp, grind =]
theorem isFiniteCircleIntervalUnion_iff {A : Set (AddCircle L)} :
    IsFiniteCircleIntervalUnion A ↔
      ∃ (n : ℕ) (I : Fin n → Set (AddCircle L)), (∀ i, IsCircleInterval (I i)) ∧ A = ⋃ i, I i :=
  Iff.rfl

/-- Every finite union of circle intervals in $\mathrm{AddCircle}\ L$ is measurable. -/
theorem IsFiniteCircleIntervalUnion.measurableSet {A : Set (AddCircle L)}
    (hA : IsFiniteCircleIntervalUnion A) : MeasurableSet A := by
  obtain ⟨n, I, hI, rfl⟩ := hA
  exact MeasurableSet.iUnion fun i ↦ (hI i).measurableSet

end BasicDefs

/-! ### Measure of unit arcs and small-difference pairs -/

section CircleMeasure

variable {L : ℝ} [Fact (0 < L)]

private lemma volume_singleton_eq_zero (x : AddCircle L) :
    volume ({x} : Set (AddCircle L)) = 0 := by
  have hpos : 0 < L := Fact.out
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
    min_eq_right hpos.le, ENNReal.ofReal_zero]

private instance instNullSingletonClassVolume :
    NullSingletonClass (volume : Measure (AddCircle L)) :=
  ⟨volume_singleton_eq_zero⟩

private lemma volume_real_univ : volume.real (Set.univ : Set (AddCircle L)) = L := by
  have hpos : 0 < L := Fact.out
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hpos.le]

private lemma preimage_coe_image_Ioc_inter_Ioc {a b : ℝ} (habL : b - a ≤ L) :
    ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ∩
      Set.Ioc a (a + L) = Set.Ioc a b := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ioc]
  constructor
  · rintro ⟨⟨s, ⟨has, hsb⟩, hst⟩, hat, htL⟩
    have hst_eq : s = t :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨has, by linarith⟩ ⟨hat, htL⟩).mp hst
    exact hst_eq ▸ ⟨has, hsb⟩
  · rintro ⟨hat, htb⟩
    exact ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hat, by linarith⟩

private lemma coe_image_Ioc_ae_eq_Icc (a b : ℝ) :
    (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) =ᵐ[volume]
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b) := by
  have hempty : (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Icc a b) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h2 (image_mono Ioc_subset_Icc_self h1)
  have hdiff : (((↑) : ℝ → AddCircle L) '' Set.Icc a b) \
      (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ⊆ {(a : AddCircle L)} := by
    rintro _ ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le hat with rfl | hat'
    · exact mem_singleton _
    · exact (hnot ⟨t, ⟨hat', htb⟩, rfl⟩).elim
  exact ae_eq_set.mpr ⟨by simp [hempty], measure_mono_null hdiff (measure_singleton _)⟩

private lemma volume_coe_image_Icc_inter_eq_real {a b : ℝ} (habL : b - a ≤ L)
    {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    volume.real ((((↑) : ℝ → AddCircle L) '' Set.Icc a b) ∩ A) =
      volume.real (Set.Icc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
  let U₀ : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' Set.Ioc a b
  have hU₀_meas : MeasurableSet U₀ :=
    IsCircleInterval.measurableSet ⟨Set.Ioc a b, Set.ordConnected_Ioc, rfl⟩
  have hU₀_ae : U₀ ∩ A =ᵐ[volume] (((↑) : ℝ → AddCircle L) '' Set.Icc a b) ∩ A :=
    Filter.EventuallyEqSet.inter (coe_image_Ioc_ae_eq_Icc a b) .rfl
  rw [← measureReal_congr hU₀_ae, measureReal_def,
    AddCircle.add_projection_respects_measure L a (hU₀_meas.inter hA)]
  have hset : ((↑) : ℝ → AddCircle L) ⁻¹' (U₀ ∩ A) ∩ Set.Ioc a (a + L) =
      Set.Ioc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A := by
    calc
      ((↑) : ℝ → AddCircle L) ⁻¹' (U₀ ∩ A) ∩ Set.Ioc a (a + L)
          = (((↑) : ℝ → AddCircle L) ⁻¹' U₀ ∩ Set.Ioc a (a + L)) ∩
              ((↑) : ℝ → AddCircle L) ⁻¹' A := by
            ext t; simp only [mem_inter_iff, mem_preimage]; tauto
      _ = Set.Ioc a b ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A := by
            rw [preimage_coe_image_Ioc_inter_Ioc habL]
  rw [hset, ← measureReal_def]
  exact measureReal_congr (Filter.EventuallyEqSet.inter Ioc_ae_eq_Icc .rfl)

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the Haar measure of
$\mathrm{unitArc}(x') \cap A$ equals the Lebesgue measure of $[x', x' + 1] \cap \pi^{-1}(A)$
for every real representative $x'$. -/
theorem volume_unitArc_inter_eq_real (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A)
    (x' : ℝ) :
    volume.real (unitArc (x' : AddCircle L) ∩ A) =
      volume.real (Set.Icc x' (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
  rw [unitArc_coe_eq]
  exact volume_coe_image_Icc_inter_eq_real (by linarith) hA

/-- When $1 \le L$, every forward unit arc in $\mathrm{AddCircle}\ L$ has Haar measure $1$. -/
theorem volume_unitArc (hL : 1 ≤ L) (x : AddCircle L) : volume.real (unitArc x) = 1 := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa only [inter_univ, preimage_univ, Real.volume_real_Icc_of_le (by linarith : x' ≤ x' + 1),
    add_sub_cancel_left] using volume_unitArc_inter_eq_real hL MeasurableSet.univ x'

/-- The small-difference pair measure $\Phi(A)$ of a subset $A \subseteq \mathrm{AddCircle}\ L$,
defined as the product Haar measure of `closePairs A`. -/
noncomputable def smallDiffMeasure (A : Set (AddCircle L)) : ℝ :=
  volume.real (closePairs A)

/-- Definitional equality for `smallDiffMeasure`. -/
theorem smallDiffMeasure_def (A : Set (AddCircle L)) :
    smallDiffMeasure A = volume.real (closePairs A) :=
  rfl

@[simp, grind =]
theorem smallDiffMeasure_empty : smallDiffMeasure (∅ : Set (AddCircle L)) = 0 := by
  simp [smallDiffMeasure]

/-- The small-difference measure $\Phi(A)$ is always nonnegative. -/
theorem smallDiffMeasure_nonneg (A : Set (AddCircle L)) : 0 ≤ smallDiffMeasure A :=
  measureReal_nonneg

/-- Translation invariance of the small-difference measure $\Phi(A)$ on $\mathrm{AddCircle}\ L$. -/
theorem smallDiffMeasure_vadd (c : AddCircle L) (A : Set (AddCircle L)) :
    smallDiffMeasure (c +ᵥ A) = smallDiffMeasure A := by
  let tr : AddCircle L → AddCircle L × AddCircle L → AddCircle L × AddCircle L :=
    fun d p ↦ (d + p.1, d + p.2)
  have hmp : ∀ d : AddCircle L, MeasurePreserving (tr d) volume volume := fun d ↦
    (measurePreserving_add_left volume d).prod (measurePreserving_add_left volume d)
  have hpre_le : ∀ (d : AddCircle L) (S : Set (AddCircle L × AddCircle L)),
      volume (tr d ⁻¹' S) ≤ volume S := fun d S ↦ by
    calc
      volume (tr d ⁻¹' S) ≤ volume (tr d ⁻¹' toMeasurable volume S) :=
        measure_mono (preimage_mono (subset_toMeasurable volume S))
      _ = volume (toMeasurable volume S) :=
        (hmp d).measure_preimage (measurableSet_toMeasurable volume S).nullMeasurableSet
      _ = volume S := measure_toMeasurable S
  have hset : closePairs (c +ᵥ A) = tr (-c) ⁻¹' closePairs A := by
    ext ⟨x, y⟩
    simp only [tr, mem_preimage, mem_closePairs_iff, mem_prod, mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    have hdiff : -c + y - (-c + x) = y - x := by abel
    rw [hdiff]
  have hvol : volume (closePairs (c +ᵥ A)) = volume (closePairs A) := by
    rw [hset]
    refine le_antisymm (hpre_le (-c) (closePairs A)) ?_
    have hinv : tr c ⁻¹' (tr (-c) ⁻¹' closePairs A) = closePairs A := by
      ext ⟨x, y⟩
      simp [tr]
    simpa only [hinv] using hpre_le c (tr (-c) ⁻¹' closePairs A)
  simp only [smallDiffMeasure, measureReal_def, hvol]

omit [Fact (0 < L)] in
private lemma symmDiff_closePairs_subset (A B : Set (AddCircle L)) :
    symmDiff (closePairs A) (closePairs B) ⊆
      (symmDiff A B) ×ˢ Set.univ ∪ Set.univ ×ˢ (symmDiff A B) := by
  rintro ⟨x, y⟩ hp
  by_cases hx : x ∈ symmDiff A B
  · exact Or.inl ⟨hx, trivial⟩
  · by_cases hy : y ∈ symmDiff A B
    · exact Or.inr ⟨trivial, hy⟩
    · exfalso
      have hxAB : x ∈ A ↔ x ∈ B :=
        ⟨fun h ↦ by by_contra h'; exact hx (Or.inl ⟨h, h'⟩),
         fun h ↦ by by_contra h'; exact hx (Or.inr ⟨h, h'⟩)⟩
      have hyAB : y ∈ A ↔ y ∈ B :=
        ⟨fun h ↦ by by_contra h'; exact hy (Or.inl ⟨h, h'⟩),
         fun h ↦ by by_contra h'; exact hy (Or.inr ⟨h, h'⟩)⟩
      rcases hp with ⟨hpA, hpB⟩ | ⟨hpB, hpA⟩
      · exact hpB ⟨⟨hxAB.mp hpA.1.1, hyAB.mp hpA.1.2⟩, hpA.2⟩
      · exact hpA ⟨⟨hxAB.mpr hpB.1.1, hyAB.mpr hpB.1.2⟩, hpB.2⟩

/-- Almost-everywhere congruence invariance of `smallDiffMeasure`. -/
theorem smallDiffMeasure_congr_ae {A B : Set (AddCircle L)} (h : A =ᵐ[volume] B) :
    smallDiffMeasure A = smallDiffMeasure B := by
  have hAB := ae_eq_set.mp h
  have hnullAB : volume (symmDiff A B) = 0 := measure_union_null hAB.1 hAB.2
  have hnull_prod : volume ((symmDiff A B) ×ˢ (Set.univ : Set (AddCircle L)) ∪
      (Set.univ : Set (AddCircle L)) ×ˢ (symmDiff A B)) = 0 := by
    have h1 : volume ((symmDiff A B) ×ˢ (Set.univ : Set (AddCircle L))) = 0 := by
      change (volume.prod volume) _ = 0; simp [prod_prod, hnullAB]
    have h2 : volume ((Set.univ : Set (AddCircle L)) ×ˢ (symmDiff A B)) = 0 := by
      change (volume.prod volume) _ = 0; simp [prod_prod, hnullAB]
    exact measure_union_null h1 h2
  have hnull_cp : volume (symmDiff (closePairs A) (closePairs B)) = 0 :=
    measure_mono_null (symmDiff_closePairs_subset A B) hnull_prod
  exact measureReal_congr (ae_eq_set.mpr
    ⟨measure_mono_null subset_union_left hnull_cp, measure_mono_null subset_union_right hnull_cp⟩)

private lemma volume_real_prod_eq_integral_fst {E : Set (AddCircle L × AddCircle L)}
    (hE : MeasurableSet E) :
    volume.real E = ∫ x : AddCircle L, volume.real (Prod.mk x ⁻¹' E) := by
  have hm : Measurable (fun x : AddCircle L ↦ volume (Prod.mk x ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have hfin : ∀ᵐ x : AddCircle L ∂volume, volume (Prod.mk x ⁻¹' E) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  symm
  calc
    (∫ x : AddCircle L, volume.real (Prod.mk x ⁻¹' E))
        = (∫⁻ x : AddCircle L, volume (Prod.mk x ⁻¹' E) ∂volume).toReal :=
        integral_toReal hm.aemeasurable hfin
    _ = ((volume.prod volume) E).toReal := by rw [← Measure.prod_apply hE]
    _ = volume.real E := rfl

private lemma volume_real_prod_eq_integral_snd {E : Set (AddCircle L × AddCircle L)}
    (hE : MeasurableSet E) :
    volume.real E = ∫ y : AddCircle L, volume.real ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) := by
  have hm : Measurable (fun y : AddCircle L ↦ volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E)) :=
    measurable_measure_prodMk_left (measurable_swap hE)
  have hfin : ∀ᵐ y : AddCircle L ∂volume, volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  symm
  calc
    (∫ y : AddCircle L, volume.real ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E))
        = (∫⁻ y : AddCircle L, volume ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E) ∂volume).toReal :=
        integral_toReal hm.aemeasurable hfin
    _ = ((volume.prod volume) E).toReal := by rw [← Measure.prod_apply_symm hE]
    _ = volume.real E := rfl

/-! ### Forward unit-arc density $f_A$ -/

/-- The forward unit-arc density $f_A(x) = \lambda([x, x + 1] \cap A)$ of a subset
$A \subseteq \mathrm{AddCircle}\ L$. -/
noncomputable def forwardUnitDensity (A : Set (AddCircle L)) (x : AddCircle L) : ℝ :=
  volume.real (unitArc x ∩ A)

/-- Definitional equality for `forwardUnitDensity`. -/
theorem forwardUnitDensity_def (A : Set (AddCircle L)) (x : AddCircle L) :
    forwardUnitDensity A x = volume.real (unitArc x ∩ A) :=
  rfl

@[simp, grind =]
theorem forwardUnitDensity_empty (x : AddCircle L) :
    forwardUnitDensity (∅ : Set (AddCircle L)) x = 0 := by
  simp [forwardUnitDensity]

/-- The forward unit-arc density $f_A(x)$ is nonnegative at every point. -/
theorem forwardUnitDensity_nonneg (A : Set (AddCircle L)) (x : AddCircle L) :
    0 ≤ forwardUnitDensity A x :=
  measureReal_nonneg

/-- Monotonicity of `forwardUnitDensity` with respect to set inclusion. -/
@[gcongr]
theorem forwardUnitDensity_mono {A B : Set (AddCircle L)} (h : A ⊆ B) (x : AddCircle L) :
    forwardUnitDensity A x ≤ forwardUnitDensity B x :=
  measureReal_mono (inter_subset_inter_right _ h)

/-- When $1 \le L$, the forward unit-arc density $f_A(x)$ of a measurable set $A$ is at most $1$. -/
theorem forwardUnitDensity_le_one (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A)
    (x : AddCircle L) : forwardUnitDensity A x ≤ 1 := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [forwardUnitDensity, volume_unitArc_inter_eq_real hL hA x']
  calc
    volume.real (Set.Icc x' (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A)
        ≤ volume.real (Set.Icc x' (x' + 1)) :=
          measureReal_mono inter_subset_left measure_Icc_lt_top.ne
    _ = 1 := by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring

/-- Almost-everywhere equal sets have identical forward unit-arc density functions. -/
theorem forwardUnitDensity_congr_ae {A B : Set (AddCircle L)} (h : A =ᵐ[volume] B) :
    forwardUnitDensity A = forwardUnitDensity B := by
  ext x
  exact measureReal_congr (Filter.EventuallyEqSet.inter .rfl h)

@[simp, grind =]
theorem forwardUnitDensity_vadd (c : AddCircle L) (A : Set (AddCircle L)) (x : AddCircle L) :
    forwardUnitDensity (c +ᵥ A) x = forwardUnitDensity A (x - c) := by
  have hset : unitArc x ∩ (c +ᵥ A) = c +ᵥ (unitArc (x - c) ∩ A) := by
    ext y
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_unitArc_iff]
    have hdiff : -c + y - (x - c) = y - x := by abel
    rw [hdiff]
  rw [forwardUnitDensity, forwardUnitDensity, hset, measureReal_def, measure_vadd,
    ← measureReal_def]

/-- Real-line pullback representation of `forwardUnitDensity` at a lifted point
$(x' : \mathrm{AddCircle}\ L)$ when $1 \le L$. -/
theorem forwardUnitDensity_coe_eq (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A)
    (x' : ℝ) :
    forwardUnitDensity A (x' : AddCircle L) =
      volume.real (Set.Icc x' (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) :=
  volume_unitArc_inter_eq_real hL hA x'

private lemma lipschitzWith_one_volume_real_Icc_inter (a b : ℝ) {P : Set ℝ}
    (hP : MeasurableSet P) :
    LipschitzWith 1 (fun x' : ℝ ↦ volume.real (Set.Icc (x' + a) (x' + b) ∩ P)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x' y'
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have bound : ∀ u v : ℝ, u ≤ v →
      |volume.real (Set.Icc (u + a) (u + b) ∩ P) -
          volume.real (Set.Icc (v + a) (v + b) ∩ P)| ≤ v - u := by
    intro u v huv
    let S₁ := Set.Icc (u + a) (u + b) ∩ P
    let S₂ := Set.Icc (v + a) (v + b) ∩ P
    have hS₁_meas : MeasurableSet S₁ := measurableSet_Icc.inter hP
    have hS₂_meas : MeasurableSet S₂ := measurableSet_Icc.inter hP
    have hS₁_fin : volume S₁ ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
    have hS₂_fin : volume S₂ ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
    have heq₁ := measureReal_inter_add_sdiff hS₂_meas hS₁_fin
    have heq₂ := measureReal_inter_add_sdiff hS₁_meas hS₂_fin
    rw [inter_comm S₂ S₁] at heq₂
    have hdiff_eq : volume.real S₁ - volume.real S₂ =
        volume.real (S₁ \ S₂) - volume.real (S₂ \ S₁) := by linarith
    have hd₁ : volume.real (S₁ \ S₂) ≤ v - u := by
      have hsub₁ : S₁ \ S₂ ⊆ Set.Icc (u + a) (v + a) := by
        rintro t ⟨⟨⟨hta, htb⟩, htP⟩, htnot⟩
        exact ⟨hta, by by_contra hlt; exact htnot ⟨⟨by linarith, by linarith⟩, htP⟩⟩
      calc
        volume.real (S₁ \ S₂) ≤ volume.real (Set.Icc (u + a) (v + a)) :=
          measureReal_mono hsub₁ measure_Icc_lt_top.ne
        _ = v - u := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hd₂ : volume.real (S₂ \ S₁) ≤ v - u := by
      have hsub₂ : S₂ \ S₁ ⊆ Set.Icc (u + b) (v + b) := by
        rintro t ⟨⟨⟨hta, htb⟩, htP⟩, htnot⟩
        exact ⟨by by_contra hlt; exact htnot ⟨⟨by linarith, by linarith⟩, htP⟩, htb⟩
      calc
        volume.real (S₂ \ S₁) ≤ volume.real (Set.Icc (u + b) (v + b)) :=
          measureReal_mono hsub₂ measure_Icc_lt_top.ne
        _ = v - u := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hnn₁ : 0 ≤ volume.real (S₁ \ S₂) := measureReal_nonneg
    have hnn₂ : 0 ≤ volume.real (S₂ \ S₁) := measureReal_nonneg
    rw [hdiff_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  rcases le_total x' y' with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact bound x' y' hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
    exact bound y' x' hyx

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the lifted forward
unit-arc density $x' \mapsto f_A(x')$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_forwardUnitDensity_coe (hL : 1 ≤ L) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) :
    LipschitzWith 1 (fun x' : ℝ ↦ forwardUnitDensity A (x' : AddCircle L)) := by
  have hlip := lipschitzWith_one_volume_real_Icc_inter 0 1 (hA.preimage AddCircle.measurable_mk')
  convert hlip using 1
  ext x'
  rw [forwardUnitDensity_coe_eq hL hA x', add_zero]

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the forward unit-arc
density $f_A$ is continuous on $\mathrm{AddCircle}\ L$. -/
theorem continuous_forwardUnitDensity (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Continuous (forwardUnitDensity A) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (lipschitzWith_forwardUnitDensity_coe hL hA).continuous

private lemma measurable_forwardUnitDensity {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Measurable (forwardUnitDensity A) := by
  let E : Set (AddCircle L × AddCircle L) :=
    (Set.univ ×ˢ A) ∩ {p | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}
  have hK : MeasurableSet (((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  have hE : MeasurableSet E :=
    (MeasurableSet.univ.prod hA).inter ((measurable_snd.sub measurable_fst) hK)
  have hm : Measurable (fun x : AddCircle L ↦ (volume (Prod.mk x ⁻¹' E)).toReal) :=
    (measurable_measure_prodMk_left hE).ennreal_toReal
  convert hm using 1
  ext x
  rw [forwardUnitDensity, measureReal_def]
  congr 2
  ext y
  simp [E, and_comm]

private lemma integrable_forwardUnitDensity {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Integrable (forwardUnitDensity A) volume := by
  refine Integrable.of_bound (measurable_forwardUnitDensity hA).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (forwardUnitDensity_nonneg A x)]
  exact (measureReal_mono (subset_univ _)).trans_eq volume_real_univ

private lemma integrable_forwardUnitDensity_sub_one {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Integrable (fun x ↦ forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L))) volume := by
  let c : AddCircle L := (1 : ℝ)
  have hcA : MeasurableSet (c +ᵥ A) := by
    have heq : c +ᵥ A = (-c + ·) ⁻¹' A := by
      ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact heq ▸ hA.preimage (measurable_const_add (-c))
  have hfun : (fun x ↦ forwardUnitDensity A (x - c)) = forwardUnitDensity (c +ᵥ A) :=
    funext fun x ↦ (forwardUnitDensity_vadd c A x).symm
  exact hfun ▸ integrable_forwardUnitDensity hcA

/-- For every measurable set $A \subseteq \mathrm{AddCircle}\ L$, the small-difference measure
$\Phi(A)$ equals $\int_A f_A(x)\,\mathrm{d}x$. -/
theorem smallDiffMeasure_eq_setIntegral_forwardUnitDensity {A : Set (AddCircle L)}
    (hA : MeasurableSet A) :
    smallDiffMeasure A = ∫ x in A, forwardUnitDensity A x := by
  rw [smallDiffMeasure, volume_real_prod_eq_integral_fst (measurableSet_closePairs hA),
    ← integral_indicator hA]
  congr 1 with x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, forwardUnitDensity]
    congr 1
    ext y
    simp [hx, and_comm]
  · rw [indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' closePairs A = ∅ := by ext y; simp [hx]
    simp [hempty]

/-- When $L = 1$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, every ordered pair in
$A \times A$ has circular difference in the image of $[0, 1]$, so $\Phi(A) = \lambda(A)^2$. -/
theorem smallDiffMeasure_eq_sq_of_eq_one (hL : L = 1) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) :
    smallDiffMeasure A = (volume.real A) ^ 2 := by
  have hIcc : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (0 + L) := by rw [zero_add, hL]
  have huniv : ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1 = Set.univ := by
    rw [hIcc, AddCircle.coe_image_Icc_eq L 0]
  have hdens : ∀ x : AddCircle L, forwardUnitDensity A x = volume.real A := fun x ↦ by
    have harc : unitArc x = Set.univ := by ext y; simp [huniv]
    simp [forwardUnitDensity, harc]
  rw [smallDiffMeasure_eq_setIntegral_forwardUnitDensity hA]
  simp [hdens, sq]

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the integral of the
forward unit-arc density $f_A$ over the entire circle equals $\lambda(A)$. -/
theorem integral_forwardUnitDensity (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    ∫ x : AddCircle L, forwardUnitDensity A x = volume.real A := by
  let E : Set (AddCircle L × AddCircle L) :=
    (Set.univ ×ˢ A) ∩ {p | p.2 - p.1 ∈ ((↑) : ℝ → AddCircle L) '' Set.Icc (0 : ℝ) 1}
  have hE : MeasurableSet E := (MeasurableSet.univ.prod hA).inter <|
    (measurable_snd.sub measurable_fst)
      (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  have hfst : volume.real E = ∫ x : AddCircle L, forwardUnitDensity A x := by
    rw [volume_real_prod_eq_integral_fst hE]
    congr 1 with x; rw [forwardUnitDensity]; congr 1; ext y; simp [E, and_comm]
  have hsnd : volume.real E = volume.real A := by
    rw [volume_real_prod_eq_integral_snd hE]
    have hslice : (fun y : AddCircle L ↦ volume.real ((fun x : AddCircle L ↦ (x, y)) ⁻¹' E)) =
        A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have heq : (fun x : AddCircle L ↦ (x, y)) ⁻¹' E =
            unitArc (y - ((1 : ℝ) : AddCircle L)) := by
          ext x; simpa [E, hy] using mem_unitArc_iff_mem_unitArc_sub_one (x := x) (y := y)
        rw [heq, volume_unitArc hL]
      · rw [indicator_of_notMem hy]
        have hempty : (fun x : AddCircle L ↦ (x, y)) ⁻¹' E = ∅ := by ext x; simp [E, hy]
        simp [hempty]
    rw [hslice, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  exact hfst.symm.trans hsnd

/-- When $1 \le L$ and $A, B$ form a measurable two-part partition of $\mathrm{AddCircle}\ L$,
their forward unit-arc densities satisfy $f_A(x) + f_B(x) = 1$ everywhere. -/
theorem forwardUnitDensity_add_eq_one_of_partition (hL : 1 ≤ L) {A B : Set (AddCircle L)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Set.univ) (x : AddCircle L) :
    forwardUnitDensity A x + forwardUnitDensity B x = 1 := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [forwardUnitDensity_coe_eq hL hA x', forwardUnitDensity_coe_eq hL hB x']
  let IA := Set.Icc x' (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A
  let IB := Set.Icc x' (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' B
  have hIB_meas : MeasurableSet IB :=
    measurableSet_Icc.inter (hB.preimage AddCircle.measurable_mk')
  have hIA_fin : volume IA ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
  have hIB_fin : volume IB ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
  have hdisj' : Disjoint IA IB :=
    (hdisj.preimage ((↑) : ℝ → AddCircle L)).mono inter_subset_right inter_subset_right
  have hunion : IA ∪ IB = Set.Icc x' (x' + 1) := by
    rw [← inter_union_distrib_left, ← preimage_union, hcov, preimage_univ, inter_univ]
  rw [← measureReal_union hdisj' hIB_meas hIA_fin hIB_fin, hunion,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-! ### Symmetric unit-arc density $g_A$ -/

/-- The symmetric unit-arc density $g_A(x) = f_A(x) + f_A(x - 1)$ on $\mathrm{AddCircle}\ L$. -/
noncomputable def symmUnitDensity (A : Set (AddCircle L)) (x : AddCircle L) : ℝ :=
  forwardUnitDensity A x + forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L))

/-- Definitional equality for `symmUnitDensity`. -/
theorem symmUnitDensity_def (A : Set (AddCircle L)) (x : AddCircle L) :
    symmUnitDensity A x =
      forwardUnitDensity A x + forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L)) :=
  rfl

@[simp, grind =]
theorem symmUnitDensity_empty (x : AddCircle L) :
    symmUnitDensity (∅ : Set (AddCircle L)) x = 0 := by
  simp [symmUnitDensity]

/-- The symmetric unit-arc density $g_A(x)$ is nonnegative everywhere. -/
theorem symmUnitDensity_nonneg (A : Set (AddCircle L)) (x : AddCircle L) :
    0 ≤ symmUnitDensity A x :=
  add_nonneg (forwardUnitDensity_nonneg A x) (forwardUnitDensity_nonneg A _)

/-- Monotonicity of `symmUnitDensity` with respect to set inclusion. -/
@[gcongr]
theorem symmUnitDensity_mono {A B : Set (AddCircle L)} (h : A ⊆ B) (x : AddCircle L) :
    symmUnitDensity A x ≤ symmUnitDensity B x :=
  add_le_add (forwardUnitDensity_mono h x) (forwardUnitDensity_mono h _)

/-- Almost-everywhere equal sets have identical symmetric unit-arc density functions. -/
theorem symmUnitDensity_congr_ae {A B : Set (AddCircle L)} (h : A =ᵐ[volume] B) :
    symmUnitDensity A = symmUnitDensity B := by
  ext x
  simp only [symmUnitDensity, forwardUnitDensity_congr_ae h]

@[simp, grind =]
theorem symmUnitDensity_vadd (c : AddCircle L) (A : Set (AddCircle L)) (x : AddCircle L) :
    symmUnitDensity (c +ᵥ A) x = symmUnitDensity A (x - c) := by
  simp only [symmUnitDensity, forwardUnitDensity_vadd, sub_right_comm]

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, $g_A(x')$ equals the
Lebesgue measure of $[x' - 1, x' + 1] \cap \pi^{-1}(A)$ for every real representative $x'$. -/
theorem symmUnitDensity_coe_eq (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A)
    (x' : ℝ) :
    symmUnitDensity A (x' : AddCircle L) =
      volume.real (Set.Icc (x' - 1) (x' + 1) ∩ ((↑) : ℝ → AddCircle L) ⁻¹' A) := by
  let P := ((↑) : ℝ → AddCircle L) ⁻¹' A
  have hP : MeasurableSet P := hA.preimage AddCircle.measurable_mk'
  have hsub : (x' : AddCircle L) - ((1 : ℝ) : AddCircle L) = ((x' - 1 : ℝ) : AddCircle L) :=
    (coe_sub L x' 1).symm
  rw [symmUnitDensity, hsub, forwardUnitDensity_coe_eq hL hA x',
    forwardUnitDensity_coe_eq hL hA (x' - 1), sub_add_cancel]
  let S₁ := Set.Icc x' (x' + 1) ∩ P
  let S₂ := Set.Icc (x' - 1) x' ∩ P
  have hS₂_meas : NullMeasurableSet S₂ volume := (measurableSet_Icc.inter hP).nullMeasurableSet
  have hS₁_fin : volume S₁ ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
  have hS₂_fin : volume S₂ ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
  have hae : AEDisjoint volume S₁ S₂ := by
    have hsub_pt : S₁ ∩ S₂ ⊆ {x'} := fun t ⟨⟨⟨ht1, _⟩, _⟩, ⟨⟨_, ht2⟩, _⟩⟩ ↦
      mem_singleton_iff.mpr (le_antisymm ht2 ht1)
    exact measure_mono_null hsub_pt (measure_singleton x')
  rw [← measureReal_union₀ hS₂_meas hae hS₁_fin hS₂_fin]
  have hunion : S₁ ∪ S₂ = Set.Icc (x' - 1) (x' + 1) ∩ P := by
    dsimp only [S₁, S₂]
    rw [← union_inter_distrib_right, union_comm,
      Icc_union_Icc_eq_Icc (by linarith : x' - 1 ≤ x') (by linarith : x' ≤ x' + 1)]
  rw [hunion]

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the lifted symmetric
unit-arc density $x' \mapsto g_A(x')$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_symmUnitDensity_coe (hL : 1 ≤ L) {A : Set (AddCircle L)}
    (hA : MeasurableSet A) :
    LipschitzWith 1 (fun x' : ℝ ↦ symmUnitDensity A (x' : AddCircle L)) := by
  have hlip := lipschitzWith_one_volume_real_Icc_inter (-1) 1 (hA.preimage AddCircle.measurable_mk')
  convert hlip using 1
  ext x'
  rw [symmUnitDensity_coe_eq hL hA x', sub_eq_add_neg]

/-- When $1 \le L$ and $A \subseteq \mathrm{AddCircle}\ L$ is measurable, the symmetric unit-arc
density $g_A$ is continuous on $\mathrm{AddCircle}\ L$. -/
theorem continuous_symmUnitDensity (hL : 1 ≤ L) {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    Continuous (symmUnitDensity A) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (lipschitzWith_symmUnitDensity_coe hL hA).continuous

/-- For every measurable set $A \subseteq \mathrm{AddCircle}\ L$, the integral of the symmetric
unit-arc density $g_A$ over $A$ equals $2 \Phi(A)$. -/
theorem setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure {A : Set (AddCircle L)}
    (hA : MeasurableSet A) :
    ∫ x in A, symmUnitDensity A x = 2 * smallDiffMeasure A := by
  have hint₁ : IntegrableOn (forwardUnitDensity A) A volume :=
    (integrable_forwardUnitDensity hA).integrableOn
  have hint₂ : IntegrableOn (fun x ↦ forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L))) A volume :=
    (integrable_forwardUnitDensity_sub_one hA).integrableOn
  have hback : smallDiffMeasure A =
      ∫ y in A, forwardUnitDensity A (y - ((1 : ℝ) : AddCircle L)) := by
    rw [smallDiffMeasure, volume_real_prod_eq_integral_snd (measurableSet_closePairs hA),
      ← integral_indicator hA]
    congr 1 with y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, forwardUnitDensity]
      congr 1
      ext x
      simp only [mem_preimage, mem_closePairs_iff, mem_prod, hy, and_true, mem_inter_iff]
      rw [and_comm, ← mem_unitArc_iff, mem_unitArc_iff_mem_unitArc_sub_one]
    · rw [indicator_of_notMem hy]
      have hempty : (fun x : AddCircle L ↦ (x, y)) ⁻¹' closePairs A = ∅ := by ext x; simp [hy]
      simp [hempty]
  calc
    (∫ x in A, symmUnitDensity A x)
        = (∫ x in A, forwardUnitDensity A x) +
            ∫ x in A, forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L)) :=
          integral_add hint₁ hint₂
    _ = smallDiffMeasure A + smallDiffMeasure A := by
          rw [← smallDiffMeasure_eq_setIntegral_forwardUnitDensity hA, ← hback]
    _ = 2 * smallDiffMeasure A := (two_mul _).symm

end CircleMeasure

end Papers.arxiv_2410_23868
