module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2410_12094.Defs

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Topology.Circle.Arc

/-!
# Closed Unit-Circle Arcs and Angelesco Measure Systems

Under standard Lean axioms, this module formalizes the geometric foundations of Angelesco systems
on the complex unit circle `Circle`: closed circle arcs and their topological characterization,
pairwise intersection cardinality bounds, Angelesco arc families and Angelesco measure systems,
the two-point intersection rigidity characterization (`r = 2` and covering `Circle`), and
counterclockwise arc ordering along `[t₀, t₀ + 2π]` up to permutation of the `r` measures,
including branch-cut selection avoiding point masses at `Circle.exp t₀`.

## Main declarations

* Closed circle arcs and intersection geometry: `IsClosedCircleArc`, `isClosedCircleArc_def`,
  `isClosedCircleArc_univ`, `isClosedCircleArc_circleExp_image_Icc`,
  `isClosedCircleArc_iff_exists_Icc`, `isClosedCircleArc_iff_isClosed_isPreconnected_nonempty`,
  `IsClosedCircleArc.union_eq_univ_of_ncard_inter_eq_two`.
* Angelesco arc families and Angelesco systems: `IsAngelescoArcFamily`, `IsAngelescoSystem`,
  `angelesco_card_inter_eq_two`.
* Counterclockwise arc ordering and branch selection: `IsOrderedCircleArcs`,
  `IsOrderedCircleArcs.inter_finite_and_ncard_le_two`,
  `IsOrderedCircleArcs.isAngelescoArcFamily`, `IsOrderedAngelescoSystem`,
  `IsOrderedAngelescoSystem.isAngelescoSystem`, `IsOrderedAngelescoSystem.exists_ordered_Icc`,
  `IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem`,
  `IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem_of_no_shared_atom`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section `\label{ss:Angelesco}`,
lines 853–869):
* `\label{def:Angelesco}`: `IsClosedCircleArc`, `IsAngelescoArcFamily`, `IsAngelescoSystem`.
* Remark following `\label{def:Angelesco}` (lines 857–859):
  `IsClosedCircleArc.union_eq_univ_of_ncard_inter_eq_two`, `angelesco_card_inter_eq_two`.
* Counterclockwise ordering and branch-cut convention (lines 867–868): `IsOrderedCircleArcs`,
  `IsOrderedAngelescoSystem`, `IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem`,
  `IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem_of_no_shared_atom`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Closed Arcs on the Unit Circle -/

/-- A subset `Γ ⊆ Circle` is a closed arc of the unit circle if it is the image
`Circle.exp '' Set.Icc a b` of a nonempty closed real interval `[a, b]` of length at most `2π`. -/
def IsClosedCircleArc (Γ : Set Circle) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * π ∧ Γ = Circle.exp '' Set.Icc a b

theorem isClosedCircleArc_def (Γ : Set Circle) :
    IsClosedCircleArc Γ ↔ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * π ∧ Γ = Circle.exp '' Set.Icc a b :=
  Iff.rfl

/-- The full unit circle `Set.univ` is a closed circle arc `Circle.exp '' [0, 2π]`. -/
theorem isClosedCircleArc_univ : IsClosedCircleArc (Set.univ : Set Circle) := by
  refine ⟨0, 2 * π, Real.two_pi_pos.le, by linarith, ?_⟩
  have himg := Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  rw [zero_add, Circle.exp_surjective.range_eq] at himg
  exact himg.symm

/-- For any `a ≤ b`, the image `Circle.exp '' Set.Icc a b` is a closed circle arc. -/
theorem isClosedCircleArc_circleExp_image_Icc {a b : ℝ} (hab : a ≤ b) :
    IsClosedCircleArc (Circle.exp '' Set.Icc a b) := by
  rcases le_or_gt (b - a) (2 * π) with hlen | hlen
  · exact ⟨a, b, hab, hlen, rfl⟩
  · have huniv : Circle.exp '' Set.Icc a b = Set.univ := by
      rw [← univ_subset_iff, ← Circle.exp_surjective.range_eq,
        ← Circle.periodic_exp.image_Icc Real.two_pi_pos a]
      exact image_mono (Icc_subset_Icc_right (by linarith))
    rw [huniv]
    exact isClosedCircleArc_univ

/-- A subset `Γ ⊆ Circle` is a closed circle arc if and only if `Γ = Circle.exp '' Set.Icc a b`
for some `a ≤ b`. -/
theorem isClosedCircleArc_iff_exists_Icc (Γ : Set Circle) :
    IsClosedCircleArc Γ ↔ ∃ a b : ℝ, a ≤ b ∧ Γ = Circle.exp '' Set.Icc a b :=
  ⟨fun ⟨a, b, hab, _, hΓ⟩ ↦ ⟨a, b, hab, hΓ⟩,
    fun ⟨_, _, hab, hΓ⟩ ↦ hΓ ▸ isClosedCircleArc_circleExp_image_Icc hab⟩

/-- Topological characterization: `Γ ⊆ Circle` is a closed circle arc if and only if `Γ` is
closed, preconnected, and nonempty. -/
theorem isClosedCircleArc_iff_isClosed_isPreconnected_nonempty (Γ : Set Circle) :
    IsClosedCircleArc Γ ↔ IsClosed Γ ∧ IsPreconnected Γ ∧ Γ.Nonempty := by
  constructor
  · rintro ⟨a, b, hab, _, rfl⟩
    exact ⟨TauCeti.isClosed_circleExp_image_Icc a b,
      isPreconnected_Icc.image Circle.exp Circle.exp.continuous.continuousOn,
      (Set.nonempty_Icc.2 hab).image Circle.exp⟩
  · rintro ⟨hcl, hpre, hne⟩
    rcases eq_or_ne Γ Set.univ with rfl | hne_univ
    · exact isClosedCircleArc_univ
    · obtain ⟨a, b, hab, hlt, hΓ⟩ :=
        TauCeti.exists_eq_circleExp_image_Icc hcl hpre hne hne_univ
      exact ⟨a, b, hab, hlt.le, hΓ⟩

/-- Every closed circle arc is a closed subset of `Circle`. -/
theorem IsClosedCircleArc.isClosed {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ) : IsClosed Γ :=
  ((isClosedCircleArc_iff_isClosed_isPreconnected_nonempty Γ).1 hΓ).1

/-- Every closed circle arc is preconnected. -/
theorem IsClosedCircleArc.isPreconnected {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ) :
    IsPreconnected Γ :=
  ((isClosedCircleArc_iff_isClosed_isPreconnected_nonempty Γ).1 hΓ).2.1

/-- Every closed circle arc is nonempty. -/
theorem IsClosedCircleArc.nonempty {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ) : Γ.Nonempty :=
  ((isClosedCircleArc_iff_isClosed_isPreconnected_nonempty Γ).1 hΓ).2.2

/-- Every closed circle arc is compact. -/
theorem IsClosedCircleArc.isCompact {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ) : IsCompact Γ :=
  hΓ.isClosed.isCompact

/-- Every closed circle arc is Borel measurable. -/
theorem IsClosedCircleArc.measurableSet {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ) :
    MeasurableSet Γ :=
  hΓ.isClosed.measurableSet

private lemma real_Icc_infinite {a b : ℝ} (hab : a < b) : (Set.Icc a b).Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ a + (b - a) / ((m : ℝ) + 2)) := by
    intro m₁ m₂ h
    have hsub : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    have h1 := add_left_cancel h
    have h2 : (((m₁ : ℝ) + 2)⁻¹ : ℝ) = (((m₂ : ℝ) + 2)⁻¹ : ℝ) := by
      apply mul_left_cancel₀ hsub
      simpa only [div_eq_mul_inv] using h1
    exact Nat.cast_injective (add_right_cancel (inv_inj.1 h2))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  have hpos : (0 : ℝ) < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.2 hab) (by positivity)
  have hle : (b - a) / ((m : ℝ) + 2) ≤ b - a :=
    div_le_self (sub_pos.2 hab).le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact ⟨by linarith, by linarith⟩

private lemma circleExp_image_Icc_infinite {a b : ℝ} (hab : a < b) :
    (Circle.exp '' Set.Icc a b).Infinite := by
  set b' : ℝ := min b (a + π)
  have hab' : a < b' := lt_min hab (by linarith [Real.pi_pos])
  have hsub : Set.Icc a b' ⊆ Set.Icc a b := Icc_subset_Icc_right (min_le_left _ _)
  have hinj : Set.InjOn Circle.exp (Set.Icc a b') :=
    (Circle.exp_injOn_Icc (by linarith [Real.pi_pos])).mono
      (Icc_subset_Icc_right (min_le_right _ _))
  exact ((real_Icc_infinite hab').image hinj).mono (image_mono hsub)

private lemma exists_Icc_subset_Ioo_of_notMem {Γ : Set Circle} (hΓ : IsClosedCircleArc Γ)
    {t : ℝ} (ht : Circle.exp t ∉ Γ) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ Set.Ioo t (t + 2 * π) ∧
      Γ = Circle.exp '' Set.Icc a b := by
  have hne_univ : Γ ≠ Set.univ := fun h ↦ ht (h ▸ Set.mem_univ _)
  obtain ⟨α, β, hαβ, hlen, hΓeq⟩ :=
    TauCeti.exists_eq_circleExp_image_Icc hΓ.isClosed hΓ.isPreconnected hΓ.nonempty hne_univ
  let mid : ℝ := (α + β) / 2
  let k : ℤ := toIcoDiv Real.two_pi_pos t mid
  let a : ℝ := α - (k : ℝ) * (2 * π)
  let b : ℝ := β - (k : ℝ) * (2 * π)
  have hmid_shift : mid - (k : ℝ) * (2 * π) = toIcoMod Real.two_pi_pos t mid := by
    simp [k]
  have hmid_Ico : mid - (k : ℝ) * (2 * π) ∈ Set.Ico t (t + 2 * π) :=
    hmid_shift ▸ toIcoMod_mem_Ico Real.two_pi_pos t mid
  have hΓ_ab : Γ = Circle.exp '' Set.Icc a b := by
    rw [hΓeq]
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - (k : ℝ) * (2 * π), ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y + (k : ℝ) * (2 * π), ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        Circle.exp_eq_exp.2 ⟨k, by ring⟩⟩
  have hnot_t : t ∉ Set.Icc a b := fun h ↦ ht (hΓ_ab ▸ ⟨t, h, rfl⟩)
  have hnot_end : t + 2 * π ∉ Set.Icc a b := fun h ↦
    ht (hΓ_ab ▸ ⟨t + 2 * π, h, Circle.exp_add_two_pi t⟩)
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hmid_ab : a ≤ mid - (k : ℝ) * (2 * π) ∧ mid - (k : ℝ) * (2 * π) ≤ b := by
    dsimp only [a, b, mid]; constructor <;> linarith
  have hta : t < a := by
    by_contra hle
    exact hnot_t ⟨not_lt.1 hle, hmid_Ico.1.trans hmid_ab.2⟩
  have hbt : b < t + 2 * π := by
    by_contra hle
    have hlt_end : mid - (k : ℝ) * (2 * π) < t + 2 * π := hmid_Ico.2
    exact hnot_end ⟨hmid_ab.1.trans hlt_end.le, not_lt.1 hle⟩
  exact ⟨a, b, hab, Set.Icc_subset_Ioo hta hbt, hΓ_ab⟩

/-- Two closed arcs of `Circle` whose intersection consists of exactly two points necessarily
cover the entire unit circle. -/
theorem IsClosedCircleArc.union_eq_univ_of_ncard_inter_eq_two {Γ₁ Γ₂ : Set Circle}
    (h₁ : IsClosedCircleArc Γ₁) (h₂ : IsClosedCircleArc Γ₂)
    (hcard : (Γ₁ ∩ Γ₂).ncard = 2) :
    Γ₁ ∪ Γ₂ = Set.univ := by
  obtain ⟨z₁, z₂, _, hinter_eq⟩ := Set.ncard_eq_two.1 hcard
  have hfin : (Γ₁ ∩ Γ₂).Finite := by rw [hinter_eq]; exact Set.toFinite _
  by_contra hne
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have hw₁ : Circle.exp t ∉ Γ₁ := fun h ↦ hw (Or.inl h)
  have hw₂ : Circle.exp t ∉ Γ₂ := fun h ↦ hw (Or.inr h)
  obtain ⟨a₁, b₁, _, hsub₁, rfl⟩ := exists_Icc_subset_Ioo_of_notMem h₁ hw₁
  obtain ⟨a₂, b₂, _, hsub₂, rfl⟩ := exists_Icc_subset_Ioo_of_notMem h₂ hw₂
  have hinj : Set.InjOn Circle.exp (Set.Ioo t (t + 2 * π)) :=
    (Circle.exp_injOn_Ioc (by simp)).mono Ioo_subset_Ioc_self
  have himg_inter :
      (Circle.exp '' Set.Icc a₁ b₁) ∩ (Circle.exp '' Set.Icc a₂ b₂) =
        Circle.exp '' (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂) :=
    (hinj.image_inter hsub₁ hsub₂).symm
  rw [himg_inter, Set.Icc_inter_Icc] at hcard hfin
  set u := max a₁ a₂
  set v := min b₁ b₂
  rcases lt_trichotomy u v with huv | huv_eq | hvu
  · exact hfin.not_infinite (circleExp_image_Icc_infinite huv)
  · rw [huv_eq, Set.Icc_self, Set.image_singleton, Set.ncard_singleton] at hcard
    omega
  · rw [Set.Icc_eq_empty_of_lt hvu, image_empty, Set.ncard_empty] at hcard
    omega

/-! ### Section 2: Angelesco Systems, Two-Point Intersection Rigidity, and Arc Ordering -/

/-- A family of subsets `Γ : Fin r → Set Circle` is an Angelesco arc family for
`μ : Fin r → Measure Circle` if each `Γ j` is a closed circle arc containing `(μ j).support` and
every pairwise intersection `Γ j ∩ Γ k` (`j ≠ k`) is finite of cardinality at most `2`. -/
def IsAngelescoArcFamily {r : ℕ} (μ : Fin r → Measure Circle) (Γ : Fin r → Set Circle) : Prop :=
  (∀ j : Fin r, IsClosedCircleArc (Γ j)) ∧
    (∀ j : Fin r, (μ j).support ⊆ Γ j) ∧
    (∀ j k : Fin r, j ≠ k → (Γ j ∩ Γ k).Finite ∧ (Γ j ∩ Γ k).ncard ≤ 2)

theorem isAngelescoArcFamily_def {r : ℕ} (μ : Fin r → Measure Circle) (Γ : Fin r → Set Circle) :
    IsAngelescoArcFamily μ Γ ↔
      (∀ j : Fin r, IsClosedCircleArc (Γ j)) ∧
        (∀ j : Fin r, (μ j).support ⊆ Γ j) ∧
        (∀ j k : Fin r, j ≠ k → (Γ j ∩ Γ k).Finite ∧ (Γ j ∩ Γ k).ncard ≤ 2) :=
  Iff.rfl

/-- A system of Borel measures `μ : Fin r → Measure Circle` is an Angelesco system on the unit
circle if each `μ j` is a probability measure with infinite support and there exists an Angelesco
arc family `Γ : Fin r → Set Circle` covering the supports with `|Γ j ∩ Γ k| ∈ {0, 1, 2}` for
`j ≠ k`. -/
def IsAngelescoSystem {r : ℕ} (μ : Fin r → Measure Circle) : Prop :=
  (∀ j : Fin r, IsProbabilityMeasure (μ j)) ∧
    (∀ j : Fin r, (μ j).support.Infinite) ∧
    ∃ Γ : Fin r → Set Circle, IsAngelescoArcFamily μ Γ

theorem isAngelescoSystem_def {r : ℕ} (μ : Fin r → Measure Circle) :
    IsAngelescoSystem μ ↔
      (∀ j : Fin r, IsProbabilityMeasure (μ j)) ∧
        (∀ j : Fin r, (μ j).support.Infinite) ∧
        ∃ Γ : Fin r → Set Circle, IsAngelescoArcFamily μ Γ :=
  Iff.rfl

/-- Every component measure of an Angelesco system is a probability measure on `Circle`. -/
theorem IsAngelescoSystem.isProbabilityMeasure {r : ℕ} {μ : Fin r → Measure Circle}
    (hμ : IsAngelescoSystem μ) (j : Fin r) : IsProbabilityMeasure (μ j) :=
  hμ.1 j

/-- Every component measure of an Angelesco system has infinite topological support. -/
theorem IsAngelescoSystem.support_infinite {r : ℕ} {μ : Fin r → Measure Circle}
    (hμ : IsAngelescoSystem μ) (j : Fin r) : (μ j).support.Infinite :=
  hμ.2.1 j

/-- Characterization of the two-point intersection case in an Angelesco system: if two distinct
supporting closed arcs `Γ j` and `Γ k` meet in two points, then necessarily `r = 2` and
`Γ j ∪ Γ k = Set.univ`. -/
theorem angelesco_card_inter_eq_two {r : ℕ} {μ : Fin r → Measure Circle}
    {Γ : Fin r → Set Circle} (hinf : ∀ l : Fin r, (μ l).support.Infinite)
    (hΓ : IsAngelescoArcFamily μ Γ) {j k : Fin r} (hjk : j ≠ k)
    (hcard : (Γ j ∩ Γ k).ncard = 2) :
    r = 2 ∧ Γ j ∪ Γ k = Set.univ ∧ (⋃ l : Fin r, Γ l) = Set.univ := by
  have hunion : Γ j ∪ Γ k = Set.univ :=
    (hΓ.1 j).union_eq_univ_of_ncard_inter_eq_two (hΓ.1 k) hcard
  have hiUnion : (⋃ l : Fin r, Γ l) = Set.univ := by
    rw [← univ_subset_iff, ← hunion]
    exact union_subset (subset_iUnion Γ j) (subset_iUnion Γ k)
  have hr2 : r = 2 := by
    have hge2 : 2 ≤ r := by
      by_contra hlt
      have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact hjk (Subsingleton.elim j k)
    by_contra hne2
    have hgt2 : 2 < r := lt_of_le_of_ne hge2 (Ne.symm hne2)
    have hexists : ∃ l : Fin r, l ≠ j ∧ l ≠ k := by
      have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := Finset.card_fin r
      have hcard_pair : ({j, k} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
      obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
        ({j, k} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact ⟨l, hl.1, hl.2⟩
    obtain ⟨l, hlj, hlk⟩ := hexists
    have hsub : (μ l).support ⊆ (Γ l ∩ Γ j) ∪ (Γ l ∩ Γ k) := by
      intro x hx
      have hxl : x ∈ Γ l := hΓ.2.1 l hx
      have hxjk : x ∈ Γ j ∪ Γ k := hunion.symm ▸ mem_univ x
      rcases hxjk with hxj | hxk
      · exact Or.inl ⟨hxl, hxj⟩
      · exact Or.inr ⟨hxl, hxk⟩
    have hfin_l : ((Γ l ∩ Γ j) ∪ (Γ l ∩ Γ k)).Finite :=
      (hΓ.2.2 l j hlj).1.union (hΓ.2.2 l k hlk).1
    exact (hinf l) (hfin_l.subset hsub)
  exact ⟨hr2, hunion, hiUnion⟩

/-- Counterclockwise arc parameterization on `[t₀, t₀ + 2π]`: there exist interval endpoints
`a b : Fin r → ℝ` satisfying `t₀ ≤ a j ≤ b j ≤ t₀ + 2π`, `b j ≤ a k` for `j < k`, and
`Γ j = Circle.exp '' Set.Icc (a j) (b j)`. -/
def IsOrderedCircleArcs (t₀ : ℝ) {r : ℕ} (Γ : Fin r → Set Circle) : Prop :=
  ∃ a b : Fin r → ℝ,
    (∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π) ∧
      (∀ j k : Fin r, j < k → b j ≤ a k) ∧
      (∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))

theorem isOrderedCircleArcs_def (t₀ : ℝ) {r : ℕ} (Γ : Fin r → Set Circle) :
    IsOrderedCircleArcs t₀ Γ ↔
      ∃ a b : Fin r → ℝ,
        (∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π) ∧
          (∀ j k : Fin r, j < k → b j ≤ a k) ∧
          (∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j)) :=
  Iff.rfl

/-- Any family of closed arcs ordered along `[t₀, t₀ + 2π]` has pairwise intersections of
cardinality at most `2` (contained in `{Circle.exp (b j), Circle.exp t₀}`). -/
theorem IsOrderedCircleArcs.inter_finite_and_ncard_le_two {t₀ : ℝ} {r : ℕ}
    {Γ : Fin r → Set Circle} (hord : IsOrderedCircleArcs t₀ Γ) {j k : Fin r} (hjk : j ≠ k) :
    (Γ j ∩ Γ k).Finite ∧ (Γ j ∩ Γ k).ncard ≤ 2 := by
  obtain ⟨a, b, hab, hchain, hΓ⟩ := hord
  suffices haux : ∀ u v : Fin r, u < v → (Γ u ∩ Γ v).Finite ∧ (Γ u ∩ Γ v).ncard ≤ 2 by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact haux j k hlt
    · rw [Set.inter_comm]
      exact haux k j hgt
  intro u v huv
  have hsub : Γ u ∩ Γ v ⊆ ({Circle.exp (b u), Circle.exp t₀} : Set Circle) := by
    rintro z ⟨hzu, hzv⟩
    rw [hΓ u] at hzu
    rw [hΓ v] at hzv
    obtain ⟨θ₁, hθ₁, rfl⟩ := hzu
    obtain ⟨θ₂, hθ₂, hexp⟩ := hzv
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp.symm
    have hbu_av : b u ≤ a v := hchain u v huv
    have hdiff_nonneg : 0 ≤ θ₂ - θ₁ := by linarith [hθ₁.2, hθ₂.1]
    have hdiff_le : θ₂ - θ₁ ≤ 2 * π := by linarith [(hab u).1, (hab v).2.2, hθ₁.1, hθ₂.2]
    have hm_eq : θ₁ - θ₂ = (m : ℝ) * (2 * π) := by linarith
    have hm0 : (0 : ℝ) ≤ (-m : ℝ) * (2 * π) := by linarith
    have hm1 : (-m : ℝ) * (2 * π) ≤ 1 * (2 * π) := by linarith
    have hm_ge : (0 : ℤ) ≤ -m := by
      exact_mod_cast nonneg_of_mul_nonneg_left hm0 Real.two_pi_pos
    have hm_le : -m ≤ 1 := by
      exact_mod_cast le_of_mul_le_mul_right hm1 Real.two_pi_pos
    have hm_cases : m = 0 ∨ m = -1 := by omega
    rcases hm_cases with rfl | rfl
    · have hθ_eq : θ₁ = b u := by
        simp only [Int.cast_zero, zero_mul] at hm_eq
        linarith [hθ₁.2, hθ₂.1]
      subst hθ_eq
      exact Set.mem_insert _ _
    · have hθ_eq : θ₁ = t₀ := by
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hm_eq
        linarith [(hab u).1, (hab v).2.2, hθ₁.1, hθ₂.2]
      subst hθ_eq
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hpair_fin : ({Circle.exp (b u), Circle.exp t₀} : Set Circle).Finite := Set.toFinite _
  refine ⟨hpair_fin.subset hsub, ?_⟩
  have hle_two : ({Circle.exp (b u), Circle.exp t₀} : Set Circle).ncard ≤ 2 :=
    (Set.ncard_insert_le (Circle.exp (b u)) {Circle.exp t₀}).trans (by simp)
  exact (Set.ncard_le_ncard hsub hpair_fin).trans hle_two

/-- Ordered circle arcs covering the supports of `μ` automatically form an `IsAngelescoArcFamily`.
-/
theorem IsOrderedCircleArcs.isAngelescoArcFamily {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    {Γ : Fin r → Set Circle} (hord : IsOrderedCircleArcs t₀ Γ)
    (hsupp : ∀ j : Fin r, (μ j).support ⊆ Γ j) :
    IsAngelescoArcFamily μ Γ := by
  have hiter : ∀ j k : Fin r, j ≠ k → (Γ j ∩ Γ k).Finite ∧ (Γ j ∩ Γ k).ncard ≤ 2 :=
    fun j k hjk ↦ IsOrderedCircleArcs.inter_finite_and_ncard_le_two hord hjk
  obtain ⟨a, b, hab, _, hΓ⟩ := hord
  refine ⟨fun j ↦ ?_, hsupp, hiter⟩
  exact ⟨a j, b j, (hab j).2.1, by linarith [(hab j).1, (hab j).2.2], hΓ j⟩

/-- An Angelesco system `μ : Fin r → Measure Circle` whose supporting closed arcs are ordered
counterclockwise along `[t₀, t₀ + 2π]`. -/
def IsOrderedAngelescoSystem (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) : Prop :=
  (∀ j : Fin r, IsProbabilityMeasure (μ j)) ∧
    (∀ j : Fin r, (μ j).support.Infinite) ∧
    ∃ Γ : Fin r → Set Circle, IsOrderedCircleArcs t₀ Γ ∧ ∀ j : Fin r, (μ j).support ⊆ Γ j

theorem isOrderedAngelescoSystem_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) :
    IsOrderedAngelescoSystem t₀ μ ↔
      (∀ j : Fin r, IsProbabilityMeasure (μ j)) ∧
        (∀ j : Fin r, (μ j).support.Infinite) ∧
        ∃ Γ : Fin r → Set Circle, IsOrderedCircleArcs t₀ Γ ∧ ∀ j : Fin r, (μ j).support ⊆ Γ j :=
  Iff.rfl

/-- Every ordered Angelesco system is an Angelesco system on the unit circle. -/
theorem IsOrderedAngelescoSystem.isAngelescoSystem {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    (h : IsOrderedAngelescoSystem t₀ μ) : IsAngelescoSystem μ := by
  obtain ⟨hprob, hinf, Γ, hord, hsupp⟩ := h
  exact ⟨hprob, hinf, Γ, hord.isAngelescoArcFamily hsupp⟩

private lemma lt_of_infinite_subset_circleExp_Icc {a b : ℝ} {S : Set Circle}
    (hS : S.Infinite) (hsub : S ⊆ Circle.exp '' Set.Icc a b) : a < b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exfalso
    rw [Set.Icc_self, Set.image_singleton] at hsub
    exact hS ((Set.finite_singleton _).subset hsub)
  · exfalso
    rw [Set.Icc_eq_empty_of_lt hgt, Set.image_empty] at hsub
    exact hS (Set.finite_empty.subset hsub)

/-- Unpacks an ordered Angelesco system into positive-length real intervals `[a j, b j]` ordered
along `[t₀, t₀ + 2π]` whose `Circle.exp` images contain `(μ j).support`. -/
theorem IsOrderedAngelescoSystem.exists_ordered_Icc {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ) :
    ∃ (a b : Fin r → ℝ) (Γ : Fin r → Set Circle),
      (∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π) ∧
      (∀ j k : Fin r, j < k → b j ≤ a k) ∧
      (∀ j : Fin r, a j < b j) ∧
      (∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j)) ∧
      (∀ j : Fin r, (μ j).support ⊆ Γ j) := by
  obtain ⟨_, hinf, Γ, ⟨a, b, hab, hchain, hΓ⟩, hsupp⟩ := hμ
  exact ⟨a, b, Γ, hab, hchain,
    fun j ↦ lt_of_infinite_subset_circleExp_Icc (hinf j) (hΓ j ▸ hsupp j), hΓ, hsupp⟩

private lemma order_proper_circle_arcs {r : ℕ} (hr_pos : 0 < r)
    {Γ : Fin r → Set Circle} {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, a j < b j)
    (hlen : ∀ j : Fin r, b j - a j < 2 * π)
    (hΓ_eq : ∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))
    (hΓ_inter : ∀ j k : Fin r, j ≠ k → (Γ j ∩ Γ k).Finite) :
    let j₀ : Fin r := ⟨0, hr_pos⟩
    let t₀ : ℝ := a j₀
    ∃ (σ : Equiv.Perm (Fin r)) (α β : Fin r → ℝ),
      α j₀ = t₀ ∧
      (∀ j : Fin r, t₀ ≤ α j ∧ α j < β j ∧ β j ≤ t₀ + 2 * π) ∧
      (∀ j k : Fin r, j < k → β (σ j) ≤ α (σ k)) ∧
      (∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (α j) (β j)) := by
  intro j₀ t₀
  have hnot_int (j : Fin r) : ∀ θ ∈ Set.Ioo (a j) (b j), Circle.exp θ ≠ Circle.exp t₀ := by
    intro θ hθ h_eq
    by_cases hjj₀ : j = j₀
    · rw [hjj₀] at hθ
      have hinj : Set.InjOn Circle.exp (Set.Ioc (a j₀) (a j₀ + 2 * π)) :=
        Circle.exp_injOn_Ioc (by simp)
      have h1 : θ ∈ Set.Ioc (a j₀) (a j₀ + 2 * π) := ⟨hθ.1, by linarith [hθ.2, hlen j₀]⟩
      have h2 : a j₀ + 2 * π ∈ Set.Ioc (a j₀) (a j₀ + 2 * π) :=
        ⟨by linarith [Real.two_pi_pos], le_rfl⟩
      have heq' : Circle.exp θ = Circle.exp (a j₀ + 2 * π) := by
        rw [Circle.exp_add_two_pi]; exact h_eq
      have h_eq' := hinj h1 h2 heq'
      linarith [hθ.2, hlen j₀]
    · let δ : ℝ := min (min (b j₀ - a j₀) (b j - θ)) π / 2
      have hδ_pos : 0 < δ := by
        have hm : 0 < min (min (b j₀ - a j₀) (b j - θ)) π :=
          lt_min (lt_min (sub_pos.2 (hab j₀)) (sub_pos.2 hθ.2)) Real.pi_pos
        dsimp only [δ]; linarith
      have hsub_inter : Circle.exp '' Set.Icc t₀ (t₀ + δ) ⊆ Γ j₀ ∩ Γ j := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hΓ_eq j₀]
          refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
          have hm : min (min (b j₀ - a j₀) (b j - θ)) π ≤ b j₀ - a j₀ :=
            (min_le_left _ _).trans (min_le_left _ _)
          have hle_half : δ ≤ b j₀ - a j₀ := by
            dsimp only [δ]
            linarith [Real.pi_pos, sub_pos.2 (hab j₀)]
          dsimp only [t₀] at hs
          linarith [hs.2]
        · rw [hΓ_eq j]
          refine ⟨θ + (s - t₀), ⟨by linarith [hθ.1, hs.1], ?_⟩, ?_⟩
          · have hm : min (min (b j₀ - a j₀) (b j - θ)) π ≤ b j - θ :=
              (min_le_left _ _).trans (min_le_right _ _)
            have hle_half : δ ≤ b j - θ := by
              dsimp only [δ]
              linarith [Real.pi_pos, sub_pos.2 hθ.2]
            linarith [hs.2]
          · rw [Circle.exp_add, h_eq, ← Circle.exp_add]
            congr 1; ring
      exact (hΓ_inter j₀ j (Ne.symm hjj₀)).not_infinite
        ((circleExp_image_Icc_infinite (by linarith)).mono hsub_inter)
  let kShift : Fin r → ℤ := fun j ↦ toIcoDiv Real.two_pi_pos t₀ ((a j + b j) / 2)
  let α : Fin r → ℝ := fun j ↦ a j - (kShift j : ℝ) * (2 * π)
  let β : Fin r → ℝ := fun j ↦ b j - (kShift j : ℝ) * (2 * π)
  have hα_j₀ : α j₀ = t₀ := by
    have hmid_Ico : (a j₀ + b j₀) / 2 ∈ Set.Ico t₀ (t₀ + 2 * π) := by
      dsimp only [t₀]
      exact ⟨by linarith [hab j₀], by linarith [hab j₀, hlen j₀]⟩
    have hmod : (a j₀ + b j₀) / 2 - (kShift j₀ : ℝ) * (2 * π) = (a j₀ + b j₀) / 2 := by
      have hm : (a j₀ + b j₀) / 2 - (kShift j₀ : ℝ) * (2 * π) =
          toIcoMod Real.two_pi_pos t₀ ((a j₀ + b j₀) / 2) := by simp [kShift]
      rw [hm, (toIcoMod_eq_self Real.two_pi_pos).2 hmid_Ico]
    dsimp only [α, t₀]
    linarith
  have hshift (j : Fin r) :
      t₀ ≤ α j ∧ α j < β j ∧ β j ≤ t₀ + 2 * π ∧ Γ j = Circle.exp '' Set.Icc (α j) (β j) := by
    let mid : ℝ := (a j + b j) / 2
    have hmid_shift : mid - (kShift j : ℝ) * (2 * π) = toIcoMod Real.two_pi_pos t₀ mid := by
      simp [kShift, mid]
    have hmid_Ico : mid - (kShift j : ℝ) * (2 * π) ∈ Set.Ico t₀ (t₀ + 2 * π) :=
      hmid_shift ▸ toIcoMod_mem_Ico Real.two_pi_pos t₀ mid
    have hIoo_not_t₀ : t₀ ∉ Set.Ioo (α j) (β j) := by
      intro ht
      have hmem : t₀ + (kShift j : ℝ) * (2 * π) ∈ Set.Ioo (a j) (b j) := by
        dsimp only [α, β] at ht; constructor <;> linarith [ht.1, ht.2]
      have hexp : Circle.exp (t₀ + (kShift j : ℝ) * (2 * π)) = Circle.exp t₀ :=
        Circle.exp_eq_exp.2 ⟨kShift j, by ring⟩
      exact hnot_int j _ hmem hexp
    have hIoo_not_end : t₀ + 2 * π ∉ Set.Ioo (α j) (β j) := by
      intro ht
      have hmem : t₀ + ((kShift j + 1 : ℤ) : ℝ) * (2 * π) ∈ Set.Ioo (a j) (b j) := by
        dsimp only [α, β] at ht; push_cast; constructor <;> linarith [ht.1, ht.2]
      have hexp : Circle.exp (t₀ + ((kShift j + 1 : ℤ) : ℝ) * (2 * π)) = Circle.exp t₀ :=
        Circle.exp_eq_exp.2 ⟨kShift j + 1, by ring⟩
      exact hnot_int j _ hmem hexp
    have hmid_αβ : α j < mid - (kShift j : ℝ) * (2 * π) ∧
        mid - (kShift j : ℝ) * (2 * π) < β j := by
      dsimp only [α, β, mid]; constructor <;> linarith [hab j]
    have ht₀_le_α : t₀ ≤ α j := by
      by_contra hlt
      exact hIoo_not_t₀ ⟨not_le.1 hlt, lt_of_le_of_lt hmid_Ico.1 hmid_αβ.2⟩
    have hβ_le : β j ≤ t₀ + 2 * π := by
      by_contra hgt
      exact hIoo_not_end ⟨lt_of_lt_of_le hmid_αβ.1 hmid_Ico.2.le, not_le.1 hgt⟩
    have himg_eq : Circle.exp '' Set.Icc (α j) (β j) = Γ j := by
      rw [hΓ_eq j]
      ext z
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x + (kShift j : ℝ) * (2 * π), ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
        exact Circle.exp_eq_exp.2 ⟨kShift j, by ring⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y - (kShift j : ℝ) * (2 * π), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
        exact Circle.exp_eq_exp.2 ⟨-kShift j, by push_cast; ring⟩
    exact ⟨ht₀_le_α, by dsimp only [α, β]; linarith [hab j], hβ_le, himg_eq.symm⟩
  let σ : Equiv.Perm (Fin r) := Tuple.sort (fun j ↦ (α j + β j) / 2)
  have hmono_mid : Monotone (fun j ↦ (α (σ j) + β (σ j)) / 2) :=
    Tuple.monotone_sort (fun j ↦ (α j + β j) / 2)
  refine ⟨σ, α, β, hα_j₀, fun j ↦ ⟨(hshift j).1, (hshift j).2.1, (hshift j).2.2.1⟩,
    fun j k hjk ↦ ?_, fun j ↦ (hshift j).2.2.2⟩
  by_contra hgt
  replace hgt : α (σ k) < β (σ j) := not_le.1 hgt
  have hjk_ne : σ j ≠ σ k := σ.injective.ne hjk.ne
  have hmid_le : (α (σ j) + β (σ j)) / 2 ≤ (α (σ k) + β (σ k)) / 2 := hmono_mid hjk.le
  set u := max (α (σ j)) (α (σ k))
  set v := min (β (σ j)) (β (σ k))
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    have hjk_lt : α (σ j) < β (σ k) :=
      by linarith [(hshift (σ j)).2.1, (hshift (σ k)).2.1, hmid_le]
    exact ⟨⟨(hshift (σ j)).2.1, hgt⟩, ⟨hjk_lt, (hshift (σ k)).2.1⟩⟩
  have hsub : Circle.exp '' Set.Icc u v ⊆ Γ (σ j) ∩ Γ (σ k) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [(hshift (σ j)).2.2.2]
      exact Set.image_mono (Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)) hz
    · rw [(hshift (σ k)).2.2.2]
      exact Set.image_mono (Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)) hz
  exact (hΓ_inter (σ j) (σ k) hjk_ne).not_infinite ((circleExp_image_Icc_infinite huv).mono hsub)

/-- Every Angelesco system `μ : Fin r → Measure Circle` admits a branch angle `t₀ : ℝ` and a
permutation `σ : Equiv.Perm (Fin r)` ordering its supporting closed arcs counterclockwise along
`[t₀, t₀ + 2π]`. -/
theorem IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem {r : ℕ} {μ : Fin r → Measure Circle}
    (hμ : IsAngelescoSystem μ) :
    ∃ (t₀ : ℝ) (σ : Equiv.Perm (Fin r)), IsOrderedAngelescoSystem t₀ (μ ∘ σ) := by
  obtain ⟨hprob, hinf, Γ, hΓ_arc, hΓ_supp, hΓ_inter⟩ := hμ
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨0, Equiv.refl (Fin 0), fun j ↦ j.elim0, fun j ↦ j.elim0,
      ⟨Fin.elim0, ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
        fun j ↦ j.elim0⟩⟩
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · obtain ⟨a₀, b₀, hab₀, _, hΓ₀⟩ := hΓ_arc 0
    refine ⟨a₀, Equiv.refl (Fin 1), hprob, hinf, Γ, ?_, hΓ_supp⟩
    refine ⟨fun _ ↦ a₀, fun _ ↦ b₀, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j; exact ⟨le_rfl, hab₀, by linarith⟩
    · fin_cases j; fin_cases k; exact (lt_irrefl _ hjk).elim
    · fin_cases j; exact hΓ₀
  have hr2 : 2 ≤ r := by omega
  have hproper (j : Fin r) : Γ j ≠ Set.univ := by
    intro huniv
    let k : Fin r := if (j : ℕ) = 0 then ⟨1, hr2⟩ else ⟨0, hr_pos⟩
    have hjk : j ≠ k := by
      intro h
      by_cases hj0 : (j : ℕ) = 0 <;> { have := congrArg Fin.val h; simp [k, hj0] at this }
    have hfin := (hΓ_inter j k hjk).1
    rw [huniv, Set.univ_inter] at hfin
    exact (hinf k) (hfin.subset (hΓ_supp k))
  have hexists_proper (j : Fin r) :
      ∃ a b : ℝ, a < b ∧ b - a < 2 * π ∧ Γ j = Circle.exp '' Set.Icc a b := by
    obtain ⟨a, b, _, hlt, hΓj⟩ :=
      TauCeti.exists_eq_circleExp_image_Icc (hΓ_arc j).isClosed (hΓ_arc j).isPreconnected
        (hΓ_arc j).nonempty (hproper j)
    refine ⟨a, b, lt_of_infinite_subset_circleExp_Icc (hinf j) (hΓj ▸ hΓ_supp j), hlt, hΓj⟩
  choose a b hab hlen hΓ_eq using hexists_proper
  obtain ⟨σ, α, β, _, hαβ, hchain, hΓ_αβ⟩ :=
    order_proper_circle_arcs hr_pos hab hlen hΓ_eq (fun j k hjk ↦ (hΓ_inter j k hjk).1)
  refine ⟨a ⟨0, hr_pos⟩, σ, fun j ↦ hprob (σ j), fun j ↦ hinf (σ j), Γ ∘ σ, ?_,
    fun j ↦ hΓ_supp (σ j)⟩
  exact ⟨α ∘ σ, β ∘ σ, fun j ↦ ⟨(hαβ (σ j)).1, (hαβ (σ j)).2.1.le, (hαβ (σ j)).2.2⟩,
    hchain, fun j ↦ hΓ_αβ (σ j)⟩

private lemma nat_lt_two_pow : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_lt_two_pow k
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

private lemma exists_circleExp_singleton_measure_zero (ν : Measure Circle) [IsFiniteMeasure ν] :
    ∃ t₀ : ℝ, ν {Circle.exp t₀} = 0 := by
  let step : ℝ × ℝ → ℝ × ℝ := fun ab ↦
    let l1 := (3 * ab.1 + ab.2) / 4
    let r1 := (ab.1 + 3 * ab.2) / 4
    if (ν (Circle.exp '' Set.Icc ab.1 l1)).toReal ≤
        (ν (Circle.exp '' Set.Icc r1 ab.2)).toReal then
      (ab.1, l1)
    else
      (r1, ab.2)
  let p : ℕ → ℝ × ℝ := fun k ↦ step^[k] (0, π)
  have hp_succ (k : ℕ) : p (k + 1) = step (p k) := Function.iterate_succ_apply' step k (0, π)
  have hp_inv : ∀ k : ℕ,
      0 ≤ (p k).1 ∧ (p k).1 < (p k).2 ∧ (p k).2 ≤ π ∧
      (ν (Circle.exp '' Set.Icc (p k).1 (p k).2)).toReal ≤ (ν Set.univ).toReal / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [p, Function.iterate_zero_apply, pow_zero, div_one]
      refine ⟨le_rfl, Real.pi_pos, le_rfl, ?_⟩
      exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
    | succ k ih =>
      rcases ih with ⟨ha0, hab, hb_pi, hmeas⟩
      rw [hp_succ]
      set a := (p k).1
      set b := (p k).2
      set l1 := (3 * a + b) / 4
      set r1 := (a + 3 * b) / 4
      have hl_gt : a < l1 := by dsimp only [l1]; linarith
      have hlr : l1 < r1 := by dsimp only [l1, r1]; linarith
      have hr_lt : r1 < b := by dsimp only [r1]; linarith
      let A₁ : Set Circle := Circle.exp '' Set.Icc a l1
      let A₂ : Set Circle := Circle.exp '' Set.Icc r1 b
      have hA₂_meas : MeasurableSet A₂ :=
        (TauCeti.isClosed_circleExp_image_Icc r1 b).measurableSet
      have hdisj : Disjoint A₁ A₂ := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        have hinj : Set.InjOn Circle.exp (Set.Icc (0 : ℝ) π) :=
          Circle.exp_injOn_Icc (by linarith [Real.pi_pos])
        have hxy := hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ heq.symm
        linarith [hx.2, hy.1]
      have hunion_sub : A₁ ∪ A₂ ⊆ Circle.exp '' Set.Icc a b :=
        Set.union_subset (Set.image_mono (Set.Icc_subset_Icc_right (by linarith)))
          (Set.image_mono (Set.Icc_subset_Icc_left (by linarith)))
      have hsum_le :
          (ν A₁).toReal + (ν A₂).toReal ≤ (ν (Circle.exp '' Set.Icc a b)).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top ν A₁) (measure_ne_top ν A₂),
          ← measure_union hdisj hA₂_meas]
        exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hunion_sub)
      dsimp only [step]
      change (if (ν A₁).toReal ≤ (ν A₂).toReal then (a, l1) else (r1, b)).1 ≥ 0 ∧ _
      split_ifs with hle
      · refine ⟨ha0, hl_gt, by linarith, ?_⟩
        calc (ν A₁).toReal ≤ (ν (Circle.exp '' Set.Icc a b)).toReal / 2 := by linarith
          _ ≤ ((ν Set.univ).toReal / (2 : ℝ) ^ k) / 2 :=
              div_le_div_of_nonneg_right hmeas zero_le_two
          _ = (ν Set.univ).toReal / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]
      · refine ⟨by linarith, hr_lt, hb_pi, ?_⟩
        calc (ν A₂).toReal ≤ (ν (Circle.exp '' Set.Icc a b)).toReal / 2 := by linarith
          _ ≤ ((ν Set.univ).toReal / (2 : ℝ) ^ k) / 2 :=
              div_le_div_of_nonneg_right hmeas zero_le_two
          _ = (ν Set.univ).toReal / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]
  have hp_mono_step (k : ℕ) : (p k).1 ≤ (p (k + 1)).1 ∧ (p (k + 1)).2 ≤ (p k).2 := by
    have hab := (hp_inv k).2.1
    rw [hp_succ]
    dsimp only [step]
    split_ifs <;> constructor <;> linarith
  have hp_fst_mono : Monotone (fun k ↦ (p k).1) :=
    monotone_nat_of_le_succ fun k ↦ (hp_mono_step k).1
  have hp_snd_anti : Antitone (fun k ↦ (p k).2) :=
    antitone_nat_of_succ_le fun k ↦ (hp_mono_step k).2
  have hcross (m k : ℕ) : (p m).1 ≤ (p k).2 :=
    (hp_fst_mono (le_max_left m k)).trans
      ((hp_inv (max m k)).2.1.le.trans (hp_snd_anti (le_max_right m k)))
  have hbdd : BddAbove (Set.range fun m ↦ (p m).1) :=
    ⟨π, by rintro _ ⟨m, rfl⟩; exact (hcross m 0).trans (hp_inv 0).2.2.1⟩
  let t₀ : ℝ := sSup (Set.range fun m ↦ (p m).1)
  have ht₀_mem (k : ℕ) : t₀ ∈ Set.Icc (p k).1 (p k).2 :=
    ⟨le_csSup hbdd ⟨k, rfl⟩,
      csSup_le ⟨(p 0).1, 0, rfl⟩ (by rintro _ ⟨m, rfl⟩; exact hcross m k)⟩
  refine ⟨t₀, ?_⟩
  have htoReal0 : (ν {Circle.exp t₀}).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (ν {Circle.exp t₀}).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_gt ((ν Set.univ).toReal / (ν {Circle.exp t₀}).toReal)
    have hlt_pow : (ν Set.univ).toReal / (ν {Circle.exp t₀}).toReal < (2 : ℝ) ^ k :=
      hk.trans (nat_lt_two_pow k)
    have hle_k : (ν {Circle.exp t₀}).toReal ≤ (ν Set.univ).toReal / (2 : ℝ) ^ k := by
      have hsub : ({Circle.exp t₀} : Set Circle) ⊆ Circle.exp '' Set.Icc (p k).1 (p k).2 :=
        Set.singleton_subset_iff.2 ⟨t₀, ht₀_mem k, rfl⟩
      exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)).trans (hp_inv k).2.2.2
    have hmul1 : (ν {Circle.exp t₀}).toReal * (2 : ℝ) ^ k ≤ (ν Set.univ).toReal :=
      (le_div_iff₀ (by positivity)).1 hle_k
    have hmul2 : (ν Set.univ).toReal < (ν {Circle.exp t₀}).toReal * (2 : ℝ) ^ k := by
      have := (div_lt_iff₀ hpos).1 hlt_pow
      linarith
    linarith
  exact (ENNReal.toReal_eq_zero_iff _).1 htoReal0 |>.resolve_right (measure_ne_top ν _)

private lemma mem_support_of_singleton_ne_zero {ν : Measure Circle} {z : Circle}
    (hz : ν {z} ≠ 0) : z ∈ ν.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 hz)
    (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

/-- If no shared support point in `(μ j).support ∩ (μ k).support` (`j ≠ k`) carries a point mass of
`μ k` (in particular, whenever the supports are pairwise disjoint, the measures are atomless, or
`r ≤ 1`), then `μ` admits a branch angle `t₀ : ℝ` and a permutation `σ : Equiv.Perm (Fin r)` such
that `μ ∘ σ` is an ordered Angelesco system along `[t₀, t₀ + 2π]` whose last measure has zero mass
at `Circle.exp t₀`. -/
theorem IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem_of_no_shared_atom {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ)
    (hno_shared_atom : ∀ j k : Fin r, j ≠ k →
      ∀ z ∈ (μ j).support ∩ (μ k).support, μ k {z} = 0) :
    ∃ (t₀ : ℝ) (σ : Equiv.Perm (Fin r)),
      IsOrderedAngelescoSystem t₀ (μ ∘ σ) ∧
        ∀ h : 0 < r, (μ ∘ σ) ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0 := by
  obtain ⟨hprob, hinf, Γ, hΓ_arc, hΓ_supp, hΓ_inter⟩ := hμ
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨0, Equiv.refl (Fin 0),
      ⟨fun j ↦ j.elim0, fun j ↦ j.elim0,
        ⟨Fin.elim0, ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
          fun j ↦ j.elim0⟩⟩,
      fun h ↦ (Nat.not_lt_zero 0 h).elim⟩
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · let _ : IsProbabilityMeasure (μ 0) := hprob 0
    by_cases huniv : Γ 0 = Set.univ
    · obtain ⟨t₀, ht₀⟩ := exists_circleExp_singleton_measure_zero (μ 0)
      refine ⟨t₀, Equiv.refl (Fin 1), ⟨hprob, hinf, Γ, ?_, hΓ_supp⟩, fun _ ↦ ht₀⟩
      refine ⟨fun _ ↦ t₀, fun _ ↦ t₀ + 2 * π, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
      · fin_cases j; exact ⟨le_rfl, by linarith [Real.two_pi_pos], le_rfl⟩
      · fin_cases j; fin_cases k; exact (lt_irrefl _ hjk).elim
      · fin_cases j
        dsimp
        rw [huniv]
        have himg := Circle.periodic_exp.image_Icc Real.two_pi_pos t₀
        rw [Circle.exp_surjective.range_eq] at himg
        exact himg.symm
    · obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 huniv
      obtain ⟨t₀, rfl⟩ := Circle.exp_surjective w
      obtain ⟨a₀, b₀, hab₀, hsub₀, hΓ₀⟩ := exists_Icc_subset_Ioo_of_notMem (hΓ_arc 0) hw
      have ha_ge : t₀ ≤ a₀ := (hsub₀ (Set.left_mem_Icc.2 hab₀)).1.le
      have hb_le : b₀ ≤ t₀ + 2 * π := (hsub₀ (Set.right_mem_Icc.2 hab₀)).2.le
      have hzero : μ 0 {Circle.exp t₀} = 0 := by
        by_contra hne
        exact hw (hΓ_supp 0 (mem_support_of_singleton_ne_zero hne))
      refine ⟨t₀, Equiv.refl (Fin 1), ⟨hprob, hinf, Γ, ?_, hΓ_supp⟩, fun _ ↦ hzero⟩
      refine ⟨fun _ ↦ a₀, fun _ ↦ b₀, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
      · fin_cases j; exact ⟨ha_ge, hab₀, hb_le⟩
      · fin_cases j; fin_cases k; exact (lt_irrefl _ hjk).elim
      · fin_cases j; dsimp; exact hΓ₀
  have hr2 : 2 ≤ r := by omega
  have hproper (j : Fin r) : Γ j ≠ Set.univ := by
    intro huniv
    let k : Fin r := if (j : ℕ) = 0 then ⟨1, hr2⟩ else ⟨0, hr_pos⟩
    have hjk : j ≠ k := by
      intro h
      by_cases hj0 : (j : ℕ) = 0 <;> { have := congrArg Fin.val h; simp [k, hj0] at this }
    have hfin := (hΓ_inter j k hjk).1
    rw [huniv, Set.univ_inter] at hfin
    exact (hinf k) (hfin.subset (hΓ_supp k))
  have hexists_min (j : Fin r) :
      ∃ a' b' : ℝ, a' < b' ∧ b' - a' < 2 * π ∧
        Circle.exp a' ∈ (μ j).support ∧
        (μ j).support ⊆ Circle.exp '' Set.Icc a' b' ∧
        Circle.exp '' Set.Icc a' b' ⊆ Γ j := by
    obtain ⟨a, b, _, hlt, hΓj⟩ :=
      TauCeti.exists_eq_circleExp_image_Icc (hΓ_arc j).isClosed (hΓ_arc j).isPreconnected
        (hΓ_arc j).nonempty (hproper j)
    let K : Set ℝ := Circle.exp ⁻¹' (μ j).support ∩ Set.Icc a b
    have hK_comp : IsCompact K :=
      isCompact_Icc.inter_left
        ((Measure.isClosed_support (μ := μ j)).preimage Circle.exp.continuous)
    have hK_img : Circle.exp '' K = (μ j).support := by
      rw [Set.image_preimage_inter, ← hΓj]
      exact Set.inter_eq_self_of_subset_left (hΓ_supp j)
    have hK_ne : K.Nonempty := Set.image_nonempty.1 (hK_img ▸ (hinf j).nonempty)
    let a' : ℝ := sInf K
    let b' : ℝ := sSup K
    have ha'_mem : a' ∈ K := hK_comp.sInf_mem hK_ne
    have hb'_mem : b' ∈ K := hK_comp.sSup_mem hK_ne
    have hK_sub : K ⊆ Set.Icc a' b' := fun x hx ↦
      ⟨csInf_le hK_comp.bddBelow hx, le_csSup hK_comp.bddAbove hx⟩
    have hsupp_sub : (μ j).support ⊆ Circle.exp '' Set.Icc a' b' := by
      rw [← hK_img]
      exact Set.image_mono hK_sub
    have hab' : a' < b' := lt_of_infinite_subset_circleExp_Icc (hinf j) hsupp_sub
    have hsub_Γ : Circle.exp '' Set.Icc a' b' ⊆ Γ j := by
      rw [hΓj]
      exact Set.image_mono (Set.Icc_subset_Icc ha'_mem.2.1 hb'_mem.2.2)
    exact ⟨a', b', hab', by linarith [ha'_mem.2.1, hb'_mem.2.2, hlt], ha'_mem.1, hsupp_sub, hsub_Γ⟩
  choose a' b' hab' hlen' ha'_supp hsupp' hsub_Γ using hexists_min
  let Γ' : Fin r → Set Circle := fun j ↦ Circle.exp '' Set.Icc (a' j) (b' j)
  have hΓ'_inter (j k : Fin r) (hjk : j ≠ k) : (Γ' j ∩ Γ' k).Finite :=
    (hΓ_inter j k hjk).1.subset (Set.inter_subset_inter (hsub_Γ j) (hsub_Γ k))
  obtain ⟨σ, α, β, hα_j₀, hαβ, hchain, hΓ'_αβ⟩ :=
    order_proper_circle_arcs hr_pos hab' hlen' (fun _ ↦ rfl) hΓ'_inter
  let j₀ : Fin r := ⟨0, hr_pos⟩
  let t₀ : ℝ := a' j₀
  refine ⟨t₀, σ, ⟨fun j ↦ hprob (σ j), fun j ↦ hinf (σ j), Γ' ∘ σ,
    ⟨α ∘ σ, β ∘ σ, fun j ↦ ⟨(hαβ (σ j)).1, (hαβ (σ j)).2.1.le, (hαβ (σ j)).2.2⟩,
      hchain, fun j ↦ hΓ'_αβ (σ j)⟩,
    fun j ↦ hsupp' (σ j)⟩, fun _ ↦ ?_⟩
  let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
  have hne_j₀ : σ idxLast ≠ j₀ := by
    intro heq
    have hlt_idx : (⟨0, hr_pos⟩ : Fin r) < idxLast := Fin.lt_def.2 (by dsimp [idxLast]; omega)
    have hle_β : β (σ ⟨0, hr_pos⟩) ≤ α (σ idxLast) := hchain ⟨0, hr_pos⟩ idxLast hlt_idx
    rw [heq, hα_j₀] at hle_β
    linarith [(hαβ (σ ⟨0, hr_pos⟩)).1, (hαβ (σ ⟨0, hr_pos⟩)).2.1]
  by_contra hne0
  have hmem_last : Circle.exp t₀ ∈ (μ (σ idxLast)).support :=
    mem_support_of_singleton_ne_zero hne0
  exact hne0 (hno_shared_atom j₀ (σ idxLast) hne_j₀.symm (Circle.exp t₀) ⟨ha'_supp j₀, hmem_last⟩)

end Papers.arxiv_2410_12094
