module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Tomasz Natkaniec, Piotr
   Szuca, "Point-set games and functions with the hereditary small oscillation property",
   arXiv:2405.15263, https://arxiv.org/abs/2405.15263. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.MarczewskiIdeal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import PaperLib.Topology.Baire.Lavrentiev
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.Topology.Bases
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Descriptive, Measure-Theoretic, and Cardinal Foundations

This module develops descriptive, measure-theoretic, and cardinal-arithmetic foundations under
standard Lean axioms for Sections 4 and 6 of `arXiv:2405.15263`:

1. **Marczewski $(s)$-sets and $(s)$-measurable functions**: `IsMarczewskiSet`,
   `marczewskiMeasurableSpace`, inclusion of $s_0$ and Borel sets in Polish spaces,
   `IsMarczewskiMeasurable`, and Szpilrajn's continuous-restriction theorem
   (`isMarczewskiMeasurable_iff_forall_perfect_exists_continuousOn`).
2. **Condensation kernels, self-supporting positive-measure perfect sets, and $\overline{\mu}$**:
   `condensationKernel`, `relMeasureSupport` (closed, perfect, full-measure, and self-supporting
   on neighborhoods), countability of pairwise disjoint positive-measure families
   (`countable_of_pairwiseDisjoint_measure_pos`), and the positive-measure perfect
   continuous-restriction characterization
   (`nullMeasurable_iff_forall_perfect_pos_measure_exists_continuousOn`).
3. **$\mathfrak{c}$-condensation, Kuratowski $G_\delta$-extension bound, and SZ functions**:
   König's unconditional countable-union bound (`card_iUnion_lt_continuum_of_countable`),
   `continuumCondensation`, `card_le_continuum_of_separableSpace`, universal $G_\delta$-continuous
   families of size $\mathfrak{c}$ (`exists_continuum_family_isGδ_continuous`,
   `exists_continuum_family_isGδ_continuousOn`), and existence of Sierpiński–Zygmund functions
   (`exists_sierpinskiZygmund_of_continuum_le`).

## Main declarations

- `Papers.«arxiv-2405.15263».IsMarczewskiSet`, `Papers.«arxiv-2405.15263».IsMarczewskiMeasurable`,
  `Papers.«arxiv-2405.15263».marczewskiMeasurableSpace`,
  `Papers.«arxiv-2405.15263».isMarczewskiMeasurable_iff_forall_perfect_exists_continuousOn`
- `Papers.«arxiv-2405.15263».condensationKernel`, `Papers.«arxiv-2405.15263».relMeasureSupport`,
  `Papers.«arxiv-2405.15263».measure_relMeasureSupport_inter_pos`,
  `Papers.«arxiv-2405.15263».countable_of_pairwiseDisjoint_measure_pos`,
  `Papers.«arxiv-2405.15263».nullMeasurable_iff_forall_perfect_pos_measure_exists_continuousOn`
- `Papers.«arxiv-2405.15263».card_iUnion_lt_continuum_of_countable`,
  `Papers.«arxiv-2405.15263».continuumCondensation`,
  `Papers.«arxiv-2405.15263».card_sdiff_continuumCondensation_lt_continuum`,
  `Papers.«arxiv-2405.15263».card_le_continuum_of_separableSpace`,
  `Papers.«arxiv-2405.15263».exists_continuum_family_isGδ_continuous`,
  `Papers.«arxiv-2405.15263».exists_sierpinskiZygmund_of_continuum_le`

## Source correspondence

- `games.tex` (`arXiv:2405.15263v1`): Section 4 (lines 395–478) and
  Section 6 (lines 538–585).
-/

@[expose] public section

namespace Papers.arxiv_2405_15263

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Cardinal Topology ENNReal

/-! ### 1. Marczewski $(s)$-sets and $(s)$-measurable functions -/

section MarczewskiSets

/-- A subset $E$ of a topological space $X$ is a **Marczewski $(s)$-set** (`IsMarczewskiSet E`) if
every nonempty perfect $P \subseteq X$ contains a nonempty perfect $Q \subseteq P$ contained in or
disjoint from $E$. -/
def IsMarczewskiSet {X : Type*} [TopologicalSpace X] (E : Set X) : Prop :=
  ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
    ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ (Q ⊆ E ∨ Disjoint Q E)

/-- Definitional unfolding of `IsMarczewskiSet`. -/
lemma isMarczewskiSet_def {X : Type*} [TopologicalSpace X] (E : Set X) :
    IsMarczewskiSet E = (∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
      ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ (Q ⊆ E ∨ Disjoint Q E)) := rfl

/-- Characterization of `IsMarczewskiSet`. -/
@[simp, grind =] theorem isMarczewskiSet_iff {X : Type*} [TopologicalSpace X] {E : Set X} :
    IsMarczewskiSet E ↔ ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
      ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ (Q ⊆ E ∨ Disjoint Q E) := Iff.rfl

/-- The empty subset of any topological space is a Marczewski $(s)$-set. -/
@[grind .] theorem isMarczewskiSet_empty {X : Type*} [TopologicalSpace X] :
    IsMarczewskiSet (∅ : Set X) := fun P hP h ↦ ⟨P, Subset.rfl, hP, h, Or.inr (disjoint_empty P)⟩

/-- The full space is a Marczewski $(s)$-set in any topological space. -/
@[grind .] theorem isMarczewskiSet_univ {X : Type*} [TopologicalSpace X] :
    IsMarczewskiSet (univ : Set X) := fun P hP h ↦ ⟨P, Subset.rfl, hP, h, Or.inl (subset_univ P)⟩

/-- The family of Marczewski $(s)$-sets is closed under complementation. -/
theorem IsMarczewskiSet.compl {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsMarczewskiSet E) : IsMarczewskiSet Eᶜ := fun _ hP hne ↦
  let ⟨Q, hQP, hQ_perf, hQ_ne, hQ⟩ := hE hP hne
  ⟨Q, hQP, hQ_perf, hQ_ne, hQ.elim (fun hQE ↦ Or.inr (disjoint_compl_right_iff_subset.mpr hQE))
    fun hQd ↦ Or.inl (subset_compl_iff_disjoint_right.mpr hQd)⟩

/-- A subset is a Marczewski $(s)$-set if and only if its complement is. -/
@[grind =] theorem isMarczewskiSet_compl_iff {X : Type*} [TopologicalSpace X] {E : Set X} :
    IsMarczewskiSet Eᶜ ↔ IsMarczewskiSet E :=
  ⟨fun h ↦ compl_compl E ▸ h.compl, IsMarczewskiSet.compl⟩

/-- Every Marczewski null subset ($s_0$-set) is a Marczewski $(s)$-set. -/
theorem isMarczewskiSet_of_isMarczewskiNull {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : Descriptive.IsMarczewskiNull E) : IsMarczewskiSet E := fun _ hP hne ↦
  let ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj⟩ := Descriptive.isMarczewskiNull_iff.mp hE hP hne
  ⟨Q, hQP, hQ_perf, hQ_ne, Or.inr hQ_disj⟩

/-- A Marczewski $(s)$-set belongs to $s_0$ iff it contains no nonempty perfect subset. -/
theorem IsMarczewskiSet.isMarczewskiNull_iff {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsMarczewskiSet E) :
    Descriptive.IsMarczewskiNull E ↔ ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty → ¬ P ⊆ E :=
  ⟨fun h _ hP hne hPE ↦ Descriptive.not_isMarczewskiNull_of_perfect_nonempty hP hne (h.mono hPE),
    fun h ↦ Descriptive.isMarczewskiNull_iff.mpr fun _ hP hne ↦
      let ⟨Q, hQP, hQp, hQn, hQ⟩ := hE hP hne
      ⟨Q, hQP, hQp, hQn, hQ.resolve_left (h hQp hQn)⟩⟩

/-- Binary intersections of Marczewski $(s)$-sets are Marczewski $(s)$-sets. -/
theorem IsMarczewskiSet.inter {X : Type*} [TopologicalSpace X] {E₁ E₂ : Set X}
    (h₁ : IsMarczewskiSet E₁) (h₂ : IsMarczewskiSet E₂) : IsMarczewskiSet (E₁ ∩ E₂) := by
  intro P hP hne
  obtain ⟨Q₁, hQ₁P, hQ₁_perf, hQ₁_ne, hQ₁E | hQ₁_disj⟩ := h₁ hP hne
  · obtain ⟨Q₂, hQ₂Q₁, hQ₂_perf, hQ₂_ne, hQ₂E | hQ₂_disj⟩ := h₂ hQ₁_perf hQ₁_ne
    · exact ⟨Q₂, hQ₂Q₁.trans hQ₁P, hQ₂_perf, hQ₂_ne,
        Or.inl (subset_inter (hQ₂Q₁.trans hQ₁E) hQ₂E)⟩
    · exact ⟨Q₂, hQ₂Q₁.trans hQ₁P, hQ₂_perf, hQ₂_ne,
        Or.inr (hQ₂_disj.mono_right inter_subset_right)⟩
  · exact ⟨Q₁, hQ₁P, hQ₁_perf, hQ₁_ne, Or.inr (hQ₁_disj.mono_right inter_subset_left)⟩

/-- Binary unions of Marczewski $(s)$-sets are Marczewski $(s)$-sets. -/
theorem IsMarczewskiSet.union {X : Type*} [TopologicalSpace X] {E₁ E₂ : Set X}
    (h₁ : IsMarczewskiSet E₁) (h₂ : IsMarczewskiSet E₂) : IsMarczewskiSet (E₁ ∪ E₂) := by
  rw [← compl_compl (E₁ ∪ E₂), compl_union]; exact (h₁.compl.inter h₂.compl).compl

/-- Set differences of Marczewski $(s)$-sets are Marczewski $(s)$-sets. -/
theorem IsMarczewskiSet.sdiff {X : Type*} [TopologicalSpace X] {E₁ E₂ : Set X}
    (h₁ : IsMarczewskiSet E₁) (h₂ : IsMarczewskiSet E₂) : IsMarczewskiSet (E₁ \ E₂) :=
  h₁.inter h₂.compl

private lemma perfect_range_of_continuous_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : (ℕ → Bool) → X} (hg_cont : Continuous g) (hg_inj : Injective g) :
    IsCompact (range g) ∧ Perfect (range g) ∧ (range g).Nonempty := by
  have hcomp : IsCompact (range g) := isCompact_range hg_cont
  refine ⟨hcomp, ⟨hcomp.isClosed, preperfect_iff_nhds.mpr ?_⟩, range_nonempty g⟩
  rintro _ ⟨w, rfl⟩ U hU
  let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
  have h_tendsto : Tendsto wSeq atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
      fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
  obtain ⟨n, hnU⟩ := ((hg_cont.tendsto w).comp h_tendsto).eventually hU |>.exists
  refine ⟨g (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩, hg_inj.ne fun h ↦ ?_⟩
  have h_coord : wSeq n n = w n := congrFun h n
  simp [wSeq] at h_coord

/-- In a Polish space, countable unions of Marczewski $(s)$-sets are Marczewski $(s)$-sets. -/
theorem IsMarczewskiSet.iUnion {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {E : ℕ → Set X} (h : ∀ n, IsMarczewskiSet (E n)) : IsMarczewskiSet (⋃ n, E n) := by
  intro P hP hne
  by_cases hex : ∃ (n : ℕ) (Q : Set X), Q ⊆ P ∧ Perfect Q ∧ Q.Nonempty ∧ Q ⊆ E n
  · obtain ⟨n, Q, hQP, hQ_perf, hQ_ne, hQE⟩ := hex
    exact ⟨Q, hQP, hQ_perf, hQ_ne, Or.inl (hQE.trans (subset_iUnion E n))⟩
  · push Not at hex
    have hnull : ∀ n, Descriptive.IsMarczewskiNull (P ∩ E n) := fun n ↦ by
      rw [Descriptive.isMarczewskiNull_iff]
      intro R hR hR_ne
      by_cases hcnt : (R ∩ P).Countable
      · obtain ⟨Q, hQR, hQ_perf, hQ_ne, hQ_disj⟩ :=
          Descriptive.isMarczewskiNull_iff.mp hcnt.isMarczewskiNull hR hR_ne
        exact ⟨Q, hQR, hQ_perf, hQ_ne, disjoint_left.mpr fun x hxQ ⟨hxP, _⟩ ↦
          Set.disjoint_left.mp hQ_disj hxQ ⟨hQR hxQ, hxP⟩⟩
      · obtain ⟨P', hP'_perf, hP'_ne, hP'_sub⟩ :=
          exists_perfect_nonempty_of_isClosed_of_not_countable (hR.closed.inter hP.closed) hcnt
        obtain ⟨Q, hQP', hQ_perf, hQ_ne, hQE | hQ_disj⟩ := h n hP'_perf hP'_ne
        · exact False.elim (hex n Q (hQP'.trans (hP'_sub.trans inter_subset_right))
            hQ_perf hQ_ne hQE)
        · exact ⟨Q, hQP'.trans (hP'_sub.trans inter_subset_left), hQ_perf, hQ_ne,
            hQ_disj.mono_right inter_subset_right⟩
    obtain ⟨Q, hQP, hQ_perf, hQ_ne, hQ_disj⟩ :=
      Descriptive.isMarczewskiNull_iff.mp (Descriptive.IsMarczewskiNull.iUnion hnull) hP hne
    exact ⟨Q, hQP, hQ_perf, hQ_ne, Or.inr <| disjoint_iUnion_right.mpr fun n ↦
      disjoint_left.mpr fun x hxQ hxEn ↦
        Set.disjoint_left.mp hQ_disj hxQ (mem_iUnion.mpr ⟨n, hQP hxQ, hxEn⟩)⟩

/-- In a Polish space, countable intersections of Marczewski $(s)$-sets are $(s)$-sets. -/
theorem IsMarczewskiSet.iInter {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {E : ℕ → Set X} (h : ∀ n, IsMarczewskiSet (E n)) : IsMarczewskiSet (⋂ n, E n) := by
  rw [← compl_compl (⋂ n, E n), compl_iInter]
  exact (IsMarczewskiSet.iUnion fun n ↦ (h n).compl).compl

/-- The $\sigma$-algebra of Marczewski $(s)$-sets on a Polish space $X$. -/
@[instance_reducible]
def marczewskiMeasurableSpace (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    MeasurableSpace X where
  MeasurableSet' := IsMarczewskiSet
  measurableSet_empty := by exact isMarczewskiSet_empty
  measurableSet_compl _ h := by exact h.compl
  measurableSet_iUnion _ h := by exact IsMarczewskiSet.iUnion h

/-- Measurable sets in `marczewskiMeasurableSpace X` are precisely the Marczewski $(s)$-sets. -/
@[simp, grind =] theorem measurableSet_marczewskiMeasurableSpace_iff {X : Type*}
    [TopologicalSpace X] [PolishSpace X] {E : Set X} :
    @MeasurableSet X (marczewskiMeasurableSpace X) E ↔ IsMarczewskiSet E := Iff.rfl

/-- Every Borel subset of a Polish space is a Marczewski $(s)$-set. -/
theorem IsMarczewskiSet.of_measurableSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {B : Set X} (hB : MeasurableSet B) : IsMarczewskiSet B := by
  intro P hP hne
  have hP_unc : ¬ P.Countable := Descriptive.not_countable_of_perfect_nonempty hP hne
  by_cases hPB_cnt : (P ∩ B).Countable
  · have hPdiff_unc : ¬ (P \ B).Countable := fun hcnt ↦
      hP_unc (by rw [← inter_union_sdiff P B]; exact hPB_cnt.union hcnt)
    obtain ⟨g, hg_sub, hg_cont, hg_inj⟩ :=
      (hP.closed.measurableSet.diff hB).exists_nat_bool_injection_of_not_countable hPdiff_unc
    obtain ⟨_, hQ_perf, hQ_ne⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
    exact ⟨range g, hg_sub.trans sdiff_subset, hQ_perf, hQ_ne,
      Or.inr (disjoint_left.mpr fun x hx hxB ↦ (hg_sub hx).2 hxB)⟩
  · obtain ⟨g, hg_sub, hg_cont, hg_inj⟩ :=
      (hP.closed.measurableSet.inter hB).exists_nat_bool_injection_of_not_countable hPB_cnt
    obtain ⟨_, hQ_perf, hQ_ne⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
    exact ⟨range g, hg_sub.trans inter_subset_left, hQ_perf, hQ_ne,
      Or.inl (hg_sub.trans inter_subset_right)⟩

/-- On any Polish space $X$, `borel X` is contained in `marczewskiMeasurableSpace X`. -/
theorem borel_le_marczewskiMeasurableSpace (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    borel X ≤ marczewskiMeasurableSpace X := fun _ hB ↦ by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  exact IsMarczewskiSet.of_measurableSet hB

/-- A function $f : X \to \mathbb{R}$ on a Polish space $X$ is **Marczewski $(s)$-measurable** if
it is measurable with respect to `marczewskiMeasurableSpace X` and the Borel $\sigma$-algebra on
$\mathbb{R}$. -/
def IsMarczewskiMeasurable {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) : Prop :=
  @Measurable X ℝ (marczewskiMeasurableSpace X) _ f

/-- Definitional unfolding of `IsMarczewskiMeasurable`. -/
lemma isMarczewskiMeasurable_def {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsMarczewskiMeasurable f = @Measurable X ℝ (marczewskiMeasurableSpace X) _ f := rfl

/-- Characterization of `IsMarczewskiMeasurable` via `marczewskiMeasurableSpace X`. -/
@[simp, grind =] theorem isMarczewskiMeasurable_iff {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsMarczewskiMeasurable f ↔ @Measurable X ℝ (marczewskiMeasurableSpace X) _ f := Iff.rfl

/-- Characterization of `IsMarczewskiMeasurable` via Borel preimages. -/
theorem isMarczewskiMeasurable_iff_forall_measurableSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsMarczewskiMeasurable f ↔ ∀ ⦃B : Set ℝ⦄, MeasurableSet B → IsMarczewskiSet (f ⁻¹' B) := Iff.rfl

/-- Characterization of `IsMarczewskiMeasurable` via open preimages in $\mathbb{R}$. -/
theorem isMarczewskiMeasurable_iff_forall_isOpen {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} : IsMarczewskiMeasurable f ↔ ∀ U : Set ℝ, IsOpen U → IsMarczewskiSet (f ⁻¹' U) :=
  ⟨fun hf _ hU ↦ hf hU.measurableSet,
    fun h ↦ @measurable_of_isOpen ℝ X _ _ _ (marczewskiMeasurableSpace X) f h⟩

/-- Every Borel-measurable function $f : X \to \mathbb{R}$ on a Polish space is $(s)$-measurable. -/
theorem IsMarczewskiMeasurable.of_measurable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} (hf : Measurable f) : IsMarczewskiMeasurable f :=
  fun _ hB ↦ IsMarczewskiSet.of_measurableSet (hf hB)

/-- **Szpilrajn's Characterization of Marczewski Measurable Functions**: on a Polish space $X$, a
function $f : X \to \mathbb{R}$ is Marczewski $(s)$-measurable if and only if every nonempty
perfect subset $P \subseteq X$ contains a nonempty perfect subset $Q \subseteq P$ on which $f$ is
continuous. -/
theorem isMarczewskiMeasurable_iff_forall_perfect_exists_continuousOn {X : Type*}
    [TopologicalSpace X] [PolishSpace X] {f : X → ℝ} :
    IsMarczewskiMeasurable f ↔ ∀ ⦃P : Set X⦄, Perfect P → P.Nonempty →
      ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ ContinuousOn f Q := by
  refine ⟨fun hf P hP hne ↦ ?_, fun h ↦ isMarczewskiMeasurable_iff_forall_isOpen.mpr fun U hU ↦ ?_⟩
  · let _ := upgradeIsCompletelyMetrizable X
    let B := countableBasis ℝ
    have hB : IsTopologicalBasis B := isBasis_countableBasis ℝ
    obtain ⟨b₀, hb₀, _, _⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
    obtain ⟨u, hu_surj⟩ := (countable_countableBasis ℝ).exists_surjective ⟨b₀, hb₀⟩
    have hE (n : ℕ) : IsMarczewskiSet (f ⁻¹' (u n).1) :=
      isMarczewskiMeasurable_iff_forall_isOpen.mp hf (u n).1 (hB.isOpen (u n).2)
    let ε : ℕ → ℝ≥0∞ := fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)
    have hε_pos (n : ℕ) : 0 < ε n := ENNReal.pow_pos (by simp) (n + 1)
    have hε_tendsto : Tendsto ε atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    let Node := {S : Set X // Perfect S ∧ S.Nonempty}
    have hex_step (S : Node) (n : ℕ) : ∃ T Q₀ Q₁ : Set X,
        T ⊆ S.1 ∧ (T ⊆ f ⁻¹' (u n).1 ∨ Disjoint T (f ⁻¹' (u n).1)) ∧
        (Perfect Q₀ ∧ Q₀.Nonempty ∧ Q₀ ⊆ T ∧ Metric.ediam Q₀ ≤ ε n) ∧
        (Perfect Q₁ ∧ Q₁.Nonempty ∧ Q₁ ⊆ T ∧ Metric.ediam Q₁ ≤ ε n) ∧ Disjoint Q₀ Q₁ :=
      let ⟨T, hTS, hTp, hTn, hTd⟩ := hE n S.2.1 S.2.2
      let ⟨Q₀, Q₁, hQ₀, hQ₁, hd⟩ := hTp.small_diam_splitting hTn (hε_pos n)
      ⟨T, Q₀, Q₁, hTS, hTd, hQ₀, hQ₁, hd⟩
    choose T split0 split1 hTS hT_dec hsplit0 hsplit1 hsplit_disj using hex_step
    let D : List Bool → Node := fun l ↦ l.rec ⟨P, hP, hne⟩ fun b l S ↦ match b with
      | false => ⟨split0 S l.length, (hsplit0 S l.length).1, (hsplit0 S l.length).2.1⟩
      | true => ⟨split1 S l.length, (hsplit1 S l.length).1, (hsplit1 S l.length).2.1⟩
    let A : List Bool → Set X := fun l ↦ (D l).1
    have hchild_sub (l : List Bool) (b : Bool) : A (b :: l) ⊆ T (D l) l.length := by
      cases b; exacts [(hsplit0 (D l) l.length).2.2.1, (hsplit1 (D l) l.length).2.2.1]
    have hanti : CantorScheme.ClosureAntitone A := CantorScheme.Antitone.closureAntitone
      (fun l b ↦ (hchild_sub l b).trans (hTS (D l) l.length)) fun l ↦ (D l).2.1.closed
    have hdisj : CantorScheme.Disjoint A := by
      rintro l (a | a) (b | b) hab
      exacts [absurd rfl hab, hsplit_disj (D l) l.length, (hsplit_disj (D l) l.length).symm,
        absurd rfl hab]
    have hdiam : CantorScheme.VanishingDiam A := fun x ↦ by
      refine (tendsto_add_atTop_iff_nat 1).mp <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tendsto
          (fun _ ↦ bot_le) fun n ↦ ?_
      rw [PiNat.res_succ]
      change Metric.ediam (A (x n :: PiNat.res x n)) ≤ ε n
      cases hx : x n
      · simpa [A, D, hx, PiNat.res_length] using (hsplit0 (D (PiNat.res x n)) n).2.2.2
      · simpa [A, D, hx, PiNat.res_length] using (hsplit1 (D (PiNat.res x n)) n).2.2.2
    have hdom : (CantorScheme.inducedMap A).1 = Set.univ :=
      hanti.map_of_vanishingDiam hdiam fun l ↦ (D l).2.2
    let g : (ℕ → Bool) → X := fun x ↦ (CantorScheme.inducedMap A).2 ⟨x, hdom ▸ mem_univ x⟩
    have hg_cont : Continuous g := hdiam.map_continuous.comp (by fun_prop)
    have hg_inj : Injective g := fun _ _ hxy ↦ congrArg Subtype.val (hdisj.map_injective hxy)
    obtain ⟨_, hQ_perf, hQ_ne⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
    have hg_mem_T (x : ℕ → Bool) (n : ℕ) : g x ∈ T (D (PiNat.res x n)) n := by
      have h1 : g x ∈ A (x n :: PiNat.res x n) := by
        simpa [PiNat.res_succ] using CantorScheme.map_mem (A := A) ⟨x, hdom ▸ mem_univ x⟩ (n + 1)
      simpa [PiNat.res_length] using hchild_sub (PiNat.res x n) (x n) h1
    have hfg_cont : Continuous (f ∘ g) := by
      refine hB.continuous_iff.mpr fun V hVB ↦ ?_
      obtain ⟨n, hn⟩ := hu_surj ⟨V, hVB⟩
      have hV_eq : (u n).1 = V := congrArg Subtype.val hn
      rw [← hV_eq, isOpen_iff_mem_nhds]
      intro x hx
      have hT_sub : T (D (PiNat.res x n)) n ⊆ f ⁻¹' (u n).1 :=
        (hT_dec (D (PiNat.res x n)) n).resolve_right fun hdisj_T ↦
          Set.disjoint_left.mp hdisj_T (hg_mem_T x n) hx
      have hnhds : {y : ℕ → Bool | ∀ i < n, y i = x i} ∈ 𝓝 x := by
        have heq : {y : ℕ → Bool | ∀ i < n, y i = x i} =
            ⋂ i ∈ Finset.range n, (fun y : ℕ → Bool ↦ y i) ⁻¹' {x i} := by ext; simp
        rw [heq]
        exact (Finset.finite_toSet _).isOpen_biInter
          (fun i _ ↦ (isOpen_discrete {x i}).preimage (continuous_apply i)) |>.mem_nhds (by simp)
      refine Filter.mem_of_superset hnhds fun y hy ↦ ?_
      have hres_eq : ∀ k ≤ n, PiNat.res y k = PiNat.res x k := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [PiNat.res_succ, PiNat.res_succ, hy m (Nat.lt_of_succ_le hk),
            ih (Nat.le_of_succ_le hk)]
      exact hT_sub (hres_eq n le_rfl ▸ hg_mem_T y n)
    have hfQ_cont : ContinuousOn f (range g) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let e : (ℕ → Bool) ≃ₜ range g := (hg_cont.isClosedEmbedding hg_inj).toHomeomorph
      have heq : (range g).domRestrict f = (f ∘ g) ∘ e.symm := funext fun z ↦
        congrArg f (congrArg Subtype.val (e.apply_symm_apply z)).symm
      exact heq ▸ hfg_cont.comp e.symm.continuous
    refine ⟨range g, ?_, hQ_perf, hQ_ne, hfQ_cont⟩
    rintro _ ⟨x, rfl⟩
    simpa [A, D] using CantorScheme.map_mem (A := A) ⟨x, hdom ▸ mem_univ x⟩ 0
  · borelize X
    intro P hP hne
    obtain ⟨Q, hQP, hQ_perf, hQ_ne, hfQ⟩ := h hP hne
    obtain ⟨V, hV_open, hVQ⟩ := continuousOn_iff'.mp hfQ U hU
    have hQ_inter_B : IsMarczewskiSet (Q ∩ V) :=
      IsMarczewskiSet.of_measurableSet (hQ_perf.closed.measurableSet.inter hV_open.measurableSet)
    obtain ⟨R, hRQ, hR_perf, hR_ne, hR_sub | hR_disj⟩ := hQ_inter_B hQ_perf hQ_ne
    · exact ⟨R, hRQ.trans hQP, hR_perf, hR_ne,
        Or.inl fun x hxR ↦ (hVQ ▸ (inter_comm Q V ▸ hR_sub hxR)).1⟩
    · refine ⟨R, hRQ.trans hQP, hR_perf, hR_ne, Or.inr (disjoint_left.mpr fun x hxR hxU ↦ ?_)⟩
      have hxVQ : x ∈ V ∩ Q := hVQ ▸ ⟨hxU, hRQ hxR⟩
      exact Set.disjoint_left.mp hR_disj hxR ⟨hxVQ.2, hxVQ.1⟩

end MarczewskiSets

/-! ### 2. Condensation kernel, relative measure support, and $\overline{\mu}$ -/

section CondensationAndMeasureSupport

/-- The **condensation kernel** (`condensationKernel S`) of $S \subseteq X$ is the set of points
$x \in S$ every neighborhood of which intersects $S$ in an uncountable set. -/
def condensationKernel {X : Type*} [TopologicalSpace X] (S : Set X) : Set X :=
  {x ∈ S | ∀ U ∈ 𝓝 x, ¬ (S ∩ U).Countable}

/-- Definitional unfolding of `condensationKernel`. -/
lemma condensationKernel_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    condensationKernel S = {x ∈ S | ∀ U ∈ 𝓝 x, ¬ (S ∩ U).Countable} := rfl

/-- Membership characterization for `condensationKernel`. -/
@[simp, grind =] theorem mem_condensationKernel_iff {X : Type*} [TopologicalSpace X] {S : Set X}
    {x : X} : x ∈ condensationKernel S ↔ x ∈ S ∧ ∀ U ∈ 𝓝 x, ¬ (S ∩ U).Countable := Iff.rfl

/-- The condensation kernel of $S$ is contained in $S$. -/
theorem condensationKernel_subset {X : Type*} [TopologicalSpace X] (S : Set X) :
    condensationKernel S ⊆ S := fun _ hx ↦ hx.1

/-- Monotonicity of `condensationKernel`. -/
theorem condensationKernel_mono {X : Type*} [TopologicalSpace X] {S T : Set X} (hST : S ⊆ T) :
    condensationKernel S ⊆ condensationKernel T :=
  fun _ ⟨hxS, hx⟩ ↦ ⟨hST hxS, fun U hU hcnt ↦ hx U hU (hcnt.mono (inter_subset_inter_left U hST))⟩

/-- The condensation kernel of a closed set is closed. -/
theorem isClosed_condensationKernel {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) : IsClosed (condensationKernel S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  by_cases hxS : x ∈ S
  · simp only [mem_compl_iff, mem_condensationKernel_iff, hxS, true_and, not_forall, not_not] at hx
    obtain ⟨U, hU, hcnt⟩ := hx; obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact Filter.mem_of_superset (hV_open.mem_nhds hxV) fun y hyV hyK ↦
      hyK.2 V (hV_open.mem_nhds hyV) (hcnt.mono (inter_subset_inter_right S hVU))
  · exact Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hxS) fun _ hyS hyK ↦ hyS hyK.1

/-- In a second-countable space, $S \setminus \mathrm{condensationKernel}\;S$ is countable. -/
theorem countable_sdiff_condensationKernel {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (S : Set X) : (S \ condensationKernel S).Countable := by
  let B := countableBasis X; have hB : IsTopologicalBasis B := isBasis_countableBasis X
  let ℬ := {b ∈ B | (S ∩ b).Countable}
  have hℬ_cnt : ℬ.Countable := (countable_countableBasis X).mono (sep_subset _ _)
  refine (hℬ_cnt.biUnion fun _ hb ↦ hb.2).mono fun x ⟨hxS, hxK⟩ ↦ ?_
  simp only [mem_condensationKernel_iff, hxS, true_and, not_forall, not_not] at hxK
  obtain ⟨U, hU, hcnt⟩ := hxK; obtain ⟨b, hbB, hxb, hbU⟩ := hB.mem_nhds_iff.mp hU
  exact mem_biUnion ⟨hbB, hcnt.mono (inter_subset_inter_right S hbU)⟩ ⟨hxS, hxb⟩

/-- Every neighborhood of $x \in \mathrm{condensationKernel}\;S$ meets `condensationKernel S` in an
uncountable set. -/
theorem not_countable_condensationKernel_inter_of_mem_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X} {x : X} (hx : x ∈ condensationKernel S) {U : Set X}
    (hU : U ∈ 𝓝 x) : ¬ (condensationKernel S ∩ U).Countable := fun hcnt ↦ by
  have hsub : S ∩ U ⊆ (condensationKernel S ∩ U) ∪ (S \ condensationKernel S) := fun y ⟨hyS, hyU⟩ ↦
    (em (y ∈ condensationKernel S)).elim (fun hyK ↦ Or.inl ⟨hyK, hyU⟩) (fun hyK ↦ Or.inr ⟨hyS, hyK⟩)
  exact hx.2 U hU ((hcnt.union (countable_sdiff_condensationKernel S)).mono hsub)

/-- In a second-countable space, the condensation kernel of any closed set is perfect. -/
theorem perfect_condensationKernel {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set X} (hS : IsClosed S) : Perfect (condensationKernel S) := by
  refine ⟨isClosed_condensationKernel hS, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  by_contra! hall
  exact not_countable_condensationKernel_inter_of_mem_nhds hx hU
    ((countable_singleton x).mono fun y ⟨hyK, hyU⟩ ↦ hall y ⟨hyU, hyK⟩)

/-- Under an atomless measure on a second-countable space,
$\mu(S \setminus \mathrm{condensationKernel}\;S) = 0$. -/
theorem measure_sdiff_condensationKernel_eq_zero {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ]
    (S : Set X) : μ (S \ condensationKernel S) = 0 :=
  (countable_sdiff_condensationKernel S).measure_zero μ

/-- Under an atomless measure on a second-countable space,
$\mu(\mathrm{condensationKernel}\;S) = \mu(S)$. -/
theorem measure_condensationKernel_eq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] (S : Set X) :
    μ (condensationKernel S) = μ S := by
  refine le_antisymm (measure_mono (condensationKernel_subset S)) ?_
  conv_lhs => rw [← union_sdiff_cancel (condensationKernel_subset S)]
  exact (measure_union_le _ _).trans_eq
    (by rw [measure_sdiff_condensationKernel_eq_zero μ S, add_zero])

/-- The **relative measure support** (`relMeasureSupport μ F`) of $F \subseteq X$ with respect to
$\mu$ is the set of points $x \in F$ every neighborhood of which meets $F$ in positive measure. -/
def relMeasureSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (F : Set X) : Set X := {x ∈ F | ∀ U ∈ 𝓝 x, 0 < μ (F ∩ U)}

/-- Definitional unfolding of `relMeasureSupport`. -/
lemma relMeasureSupport_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (F : Set X) : relMeasureSupport μ F = {x ∈ F | ∀ U ∈ 𝓝 x, 0 < μ (F ∩ U)} := rfl

/-- Membership characterization for `relMeasureSupport`. -/
@[simp, grind =] theorem mem_relMeasureSupport_iff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {F : Set X} {x : X} :
    x ∈ relMeasureSupport μ F ↔ x ∈ F ∧ ∀ U ∈ 𝓝 x, 0 < μ (F ∩ U) := Iff.rfl

/-- The relative measure support of $F$ is contained in $F$. -/
theorem relMeasureSupport_subset {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (F : Set X) : relMeasureSupport μ F ⊆ F := fun _ hx ↦ hx.1

/-- The relative measure support of a closed set is closed. -/
theorem isClosed_relMeasureSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {F : Set X} (hF : IsClosed F) : IsClosed (relMeasureSupport μ F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxF : x ∈ F
  · simp only [mem_compl_iff, mem_relMeasureSupport_iff, hxF, true_and, not_forall, not_lt,
      nonpos_iff_eq_zero] at hx
    obtain ⟨U, hU, hzero⟩ := hx
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact Filter.mem_of_superset (hV_open.mem_nhds hxV) fun y hyV hyS ↦
      (hyS.2 V (hV_open.mem_nhds hyV)).ne'
        (measure_mono_null (inter_subset_inter_right F hVU) hzero)
  · exact Filter.mem_of_superset (hF.isOpen_compl.mem_nhds hxF) fun _ hyF hyS ↦ hyF hyS.1

/-- In a second-countable space, $\mu(F \setminus \mathrm{relMeasureSupport}\;\mu\;F) = 0$. -/
theorem measure_sdiff_relMeasureSupport_eq_zero {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) (F : Set X) :
    μ (F \ relMeasureSupport μ F) = 0 := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  have hnull : μ (⋃ b ∈ {b ∈ B | μ (F ∩ b) = 0}, F ∩ b) = 0 :=
    (measure_biUnion_null_iff ((countable_countableBasis X).mono (sep_subset _ _))).mpr
      fun _ hb ↦ hb.2
  refine measure_mono_null (fun x ⟨hxF, hxS⟩ ↦ ?_) hnull
  simp only [mem_relMeasureSupport_iff, hxF, true_and, not_forall, not_lt,
    nonpos_iff_eq_zero] at hxS
  obtain ⟨U, hU, hzero⟩ := hxS
  obtain ⟨b, hbB, hxb, hbU⟩ := hB.mem_nhds_iff.mp hU
  exact mem_biUnion ⟨hbB, measure_mono_null (inter_subset_inter_right F hbU) hzero⟩ ⟨hxF, hxb⟩

/-- In a second-countable space, `relMeasureSupport μ F` has the same $\mu$-measure as $F$. -/
theorem measure_relMeasureSupport_eq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (F : Set X) : μ (relMeasureSupport μ F) = μ F := by
  refine le_antisymm (measure_mono (relMeasureSupport_subset μ F)) ?_
  conv_lhs => rw [← union_sdiff_cancel (relMeasureSupport_subset μ F)]
  exact (measure_union_le _ _).trans_eq
    (by rw [measure_sdiff_relMeasureSupport_eq_zero μ F, add_zero])

/-- **Self-Supporting Positivity of `relMeasureSupport`**: in a second-countable space, for every
$x \in \mathrm{relMeasureSupport}\;\mu\;F$ and $U \in \mathcal{N}(x)$,
`0 < μ (relMeasureSupport μ F ∩ U)`. -/
theorem measure_relMeasureSupport_inter_pos {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {F : Set X} {x : X}
    (hx : x ∈ relMeasureSupport μ F) {U : Set X} (hU : U ∈ 𝓝 x) :
    0 < μ (relMeasureSupport μ F ∩ U) := by
  by_contra hnot
  have hzero : μ (relMeasureSupport μ F ∩ U) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hsub : F ∩ U ⊆ (relMeasureSupport μ F ∩ U) ∪ (F \ relMeasureSupport μ F) :=
    fun y ⟨hyF, hyU⟩ ↦ (em (y ∈ relMeasureSupport μ F)).elim
      (fun hyS ↦ Or.inl ⟨hyS, hyU⟩) (fun hyS ↦ Or.inr ⟨hyF, hyS⟩)
  exact (hx.2 U hU).ne' <| nonpos_iff_eq_zero.mp <|
    (measure_mono hsub).trans <| (measure_union_le _ _).trans_eq <| by
      rw [hzero, measure_sdiff_relMeasureSupport_eq_zero μ F, add_zero]

/-- Idempotence of `relMeasureSupport` on second-countable spaces. -/
@[simp] theorem relMeasureSupport_idem {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) (F : Set X) :
    relMeasureSupport μ (relMeasureSupport μ F) = relMeasureSupport μ F :=
  Subset.antisymm (relMeasureSupport_subset μ _) fun _ hx ↦
    ⟨hx, fun _ hU ↦ measure_relMeasureSupport_inter_pos hx hU⟩

/-- Under an atomless measure on a second-countable space, `relMeasureSupport μ F` is perfect
whenever $F$ is closed. -/
theorem perfect_relMeasureSupport {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] {F : Set X} (hF : IsClosed F) :
    Perfect (relMeasureSupport μ F) := by
  refine ⟨isClosed_relMeasureSupport μ hF, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  by_contra! hall
  exact (measure_relMeasureSupport_inter_pos hx hU).ne'
    (measure_mono_null (fun y ⟨hyS, hyU⟩ ↦ hall y ⟨hyU, hyS⟩) (measure_singleton x))

/-- If $\mu(F) > 0$ in a second-countable space, then `relMeasureSupport μ F` is nonempty. -/
theorem relMeasureSupport_nonempty_of_measure_pos {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {F : Set X} (hF : 0 < μ F) :
    (relMeasureSupport μ F).Nonempty := by
  rw [nonempty_iff_ne_empty]; intro hemp
  exact hF.ne' (by rw [← measure_relMeasureSupport_eq μ F, hemp, measure_empty])

private lemma measure_pos_of_sdiff_lt_half {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A F : Set X} (hpos : 0 < μ A) (hfin : μ A ≠ ∞) (hdiff : μ (A \ F) < μ A / 2) : 0 < μ F := by
  by_contra hnot
  have hF0 : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hle : μ A ≤ μ (A \ F) := by
    conv_lhs => rw [← inter_union_sdiff A F]
    exact ((measure_mono (union_subset_union_left _ inter_subset_right)).trans
      (measure_union_le _ _)).trans_eq (by rw [hF0, zero_add])
  exact not_lt_of_ge hle (hdiff.trans (ENNReal.half_lt_self hpos.ne' hfin))

/-- Any pairwise disjoint family of measurable subsets of positive measure under a finite measure is
countable. -/
theorem countable_of_pairwiseDisjoint_measure_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {𝒥 : Set (Set X)}
    (hmeas : ∀ Q ∈ 𝒥, MeasurableSet Q) (hpos : ∀ Q ∈ 𝒥, 0 < μ Q)
    (hdisj : 𝒥.PairwiseDisjoint id) : 𝒥.Countable := by
  let 𝒥n (n : ℕ) : Set (Set X) := {Q ∈ 𝒥 | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ Q}
  have hsub_all : 𝒥 ⊆ ⋃ n : ℕ, 𝒥n n := fun Q hQ ↦ by
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hpos Q hQ).ne'
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have heq : ((m - 1 : ℕ) : ℝ≥0∞) + 1 = m := by
      exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
    exact mem_iUnion.mpr ⟨m - 1, hQ, heq ▸ hm.le⟩
  have hfin (n : ℕ) : (𝒥n n).Finite := by
    by_contra hinf_not
    have hinf : (𝒥n n).Infinite := hinf_not
    have hc_ne0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have hc_netop : ((n : ℝ≥0∞) + 1) ≠ ∞ := by simp
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt
      (ENNReal.mul_ne_top (measure_ne_top μ Set.univ) hc_netop)
    obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq k
    have hsum_le : (k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ Set.univ := by
      calc
        (k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ = ∑ _ ∈ s, ((n : ℝ≥0∞) + 1)⁻¹ := by simp [hs_card]
        _ ≤ ∑ Q ∈ s, μ Q := Finset.sum_le_sum fun Q hQs ↦ (hs_sub hQs).2
        _ = μ (⋃ Q ∈ s, Q) := (measure_biUnion_finset
            (hdisj.subset (hs_sub.trans (sep_subset _ _)))
            fun Q hQs ↦ hmeas Q (hs_sub hQs).1).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    have hmul_le : (k : ℝ≥0∞) ≤ μ Set.univ * ((n : ℝ≥0∞) + 1) := by
      calc
        (k : ℝ≥0∞) = ((k : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) * ((n : ℝ≥0∞) + 1) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, mul_one]
        _ ≤ μ Set.univ * ((n : ℝ≥0∞) + 1) := by gcongr
    exact not_lt_of_ge hmul_le hk
  exact (countable_iUnion fun n ↦ (hfin n).countable).mono hsub_all

/-- **Continuous-Restriction Characterization of $\overline{\mu}$-Measurable Functions**: let $X$
be a Polish space and $\mu$ a finite atomless Borel measure on $X$. A function $f : X \to
\mathbb{R}$ is measurable with respect to the completion of $\mu$ (`NullMeasurable f μ`) iff every
perfect $P \subseteq X$ with $0 < \mu(P)$ contains a perfect $Q \subseteq P$ with $0 < \mu(Q)$ on
which $f$ is continuous. -/
theorem nullMeasurable_iff_forall_perfect_pos_measure_exists_continuousOn {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NullSingletonClass μ] {f : X → ℝ} :
    NullMeasurable f μ ↔ ∀ ⦃P : Set X⦄, Perfect P → 0 < μ P →
      ∃ Q ⊆ P, Perfect Q ∧ 0 < μ Q ∧ ContinuousOn f Q := by
  have _ : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  refine ⟨fun hf P hP hμP ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hFP, hF_closed, hμ_diff, hfF⟩ :=
      hf.aemeasurable.exists_isClosed_measure_sdiff_lt_continuousOn
        hP.closed.measurableSet.nullMeasurableSet (measure_ne_top μ P)
        (ENNReal.half_pos hμP.ne').ne'
    have hμF : 0 < μ F := measure_pos_of_sdiff_lt_half hμP (measure_ne_top μ P) hμ_diff
    refine ⟨relMeasureSupport μ F, (relMeasureSupport_subset μ F).trans hFP,
      perfect_relMeasureSupport μ hF_closed, ?_, hfF.mono (relMeasureSupport_subset μ F)⟩
    rwa [measure_relMeasureSupport_eq]
  · let Good : Set (Set X) → Prop := fun 𝒥 ↦
      (∀ Q ∈ 𝒥, Perfect Q ∧ 0 < μ Q ∧ ContinuousOn f Q) ∧ 𝒥.PairwiseDisjoint id
    obtain ⟨𝒥, _, h𝒥_max⟩ := zorn_subset_nonempty {𝒥 : Set (Set X) | Good 𝒥}
      (fun c hc_sub hc_chain _ ↦ ⟨⋃₀ c, ⟨⟨fun Q ⟨𝒥, h𝒥c, hQ𝒥⟩ ↦ (hc_sub h𝒥c).1 Q hQ𝒥,
        fun Q₁ ⟨𝒥₁, h𝒥₁c, hQ₁⟩ Q₂ ⟨𝒥₂, h𝒥₂c, hQ₂⟩ hne ↦
          (hc_chain.total h𝒥₁c h𝒥₂c).elim (fun h12 ↦ (hc_sub h𝒥₂c).2 (h12 hQ₁) hQ₂ hne)
            (fun h21 ↦ (hc_sub h𝒥₁c).2 hQ₁ (h21 hQ₂) hne)⟩,
        fun _ h𝒥 ↦ subset_sUnion_of_mem h𝒥⟩⟩)
      ∅ ⟨fun _ hmem ↦ hmem.elim, pairwiseDisjoint_empty⟩
    have h𝒥_cnt : 𝒥.Countable := countable_of_pairwiseDisjoint_measure_pos μ
      (fun Q hQ ↦ (h𝒥_max.1.1 Q hQ).1.closed.measurableSet)
      (fun Q hQ ↦ (h𝒥_max.1.1 Q hQ).2.1) h𝒥_max.1.2
    let S : Set X := ⋃ Q ∈ 𝒥, Q
    have hS_meas : MeasurableSet S :=
      MeasurableSet.biUnion h𝒥_cnt fun Q hQ ↦ (h𝒥_max.1.1 Q hQ).1.closed.measurableSet
    have hSc_null : μ Sᶜ = 0 := by
      by_contra hne0
      obtain ⟨F, hFSc, hF_closed, hμ_diff⟩ :=
        hS_meas.compl.exists_isClosed_sdiff_lt (measure_ne_top μ Sᶜ) (ENNReal.half_pos hne0).ne'
      have hμF : 0 < μ F :=
        measure_pos_of_sdiff_lt_half (pos_iff_ne_zero.mpr hne0) (measure_ne_top μ Sᶜ) hμ_diff
      obtain ⟨Q₀, hQ₀P, hQ₀_perf, hQ₀_pos, hfQ₀⟩ :=
        h (perfect_relMeasureSupport μ hF_closed) (by rwa [measure_relMeasureSupport_eq])
      have hQ₀_Sc : Q₀ ⊆ Sᶜ := hQ₀P.trans ((relMeasureSupport_subset μ F).trans hFSc)
      have hQ₀_disj : ∀ Q ∈ 𝒥, Disjoint Q₀ Q := fun Q hQ ↦
        disjoint_left.mpr fun x hxQ₀ hxQ ↦ hQ₀_Sc hxQ₀ (mem_biUnion hQ hxQ)
      have h_ins : Good (insert Q₀ 𝒥) :=
        ⟨fun Q hQ ↦ hQ.elim (fun h_eq ↦ h_eq ▸ ⟨hQ₀_perf, hQ₀_pos, hfQ₀⟩) (h𝒥_max.1.1 Q),
          h𝒥_max.1.2.insert fun Q hQ _ ↦ hQ₀_disj Q hQ⟩
      have hQ₀_mem : Q₀ ∈ 𝒥 :=
        ((h𝒥_max.2 h_ins (subset_insert Q₀ 𝒥)).antisymm (subset_insert Q₀ 𝒥)) ▸ mem_insert Q₀ 𝒥
      exact hQ₀_pos.ne' (by simp [(hQ₀_disj Q₀ hQ₀_mem).eq_bot_of_self])
    refine @measurable_of_isOpen ℝ (NullMeasurableSpace X μ) _ _ _ _ f fun U hU ↦ ?_
    change NullMeasurableSet (f ⁻¹' U) μ
    have hdecomp : f ⁻¹' U = (⋃ Q ∈ 𝒥, Q ∩ f ⁻¹' U) ∪ (Sᶜ ∩ f ⁻¹' U) := by
      ext x; by_cases hxS : x ∈ S <;> simp [S] at hxS <;> aesop
    rw [hdecomp]
    refine NullMeasurableSet.union (NullMeasurableSet.biUnion h𝒥_cnt fun Q hQ ↦ ?_)
      (NullMeasurableSet.of_null (measure_mono_null inter_subset_left hSc_null))
    obtain ⟨V, hV_open, hVQ⟩ := continuousOn_iff'.mp (h𝒥_max.1.1 Q hQ).2.2 U hU
    rw [inter_comm Q (f ⁻¹' U), hVQ, inter_comm]
    exact ((h𝒥_max.1.1 Q hQ).1.closed.measurableSet.inter hV_open.measurableSet).nullMeasurableSet

end CondensationAndMeasureSupport

/-! ### 3. $\mathfrak{c}$-condensation, Kuratowski $G_\delta$ family, and SZ functions -/

section ContinuumCondensationAndSZ

universe u

/-- By König's cofinality theorem ($\aleph_0 < \mathrm{cof}(\mathfrak{c})$), any countable union of
subsets of $X$ each of cardinality $< \mathfrak{c}$ has cardinality $< \mathfrak{c}$. -/
theorem card_iUnion_lt_continuum_of_countable {X : Type u} {ι : Type*} [Countable ι]
    {A : ι → Set X} (hA : ∀ i, #(A i) < Cardinal.continuum.{u}) :
    #(⋃ i, A i : Set X) < Cardinal.continuum.{u} := by
  obtain ⟨e, he_inj⟩ := exists_injective_nat ι
  let g : ι → ULift.{u} ℕ := fun i ↦ ULift.up (e i)
  have hg_inj : Injective g := fun _ _ h ↦ he_inj (ULift.up.inj h)
  let B : ULift.{u} ℕ → Set X := fun n ↦ ⋃ (i : ι) (_ : g i = n), A i
  have hB_lt (n : ULift.{u} ℕ) : #(B n) < Cardinal.continuum.{u} := by
    by_cases hex : ∃ i : ι, g i = n
    · obtain ⟨i₀, rfl⟩ := hex
      have hB_eq : B (g i₀) = A i₀ := Set.ext fun x ↦ by
        simp only [B, mem_iUnion, exists_prop]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ hg_inj hi ▸ hx, fun hx ↦ ⟨i₀, rfl, hx⟩⟩
      exact hB_eq ▸ hA i₀
    · have hB_emp : B n = ∅ := Set.ext fun x ↦ by
        simp only [B, mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun i hi _ ↦ hex ⟨i, hi⟩
      simpa [hB_emp] using Cardinal.continuum_pos
  have h_eq : (⋃ i, A i) = ⋃ n : ULift.{u} ℕ, B n := Set.ext fun x ↦ by
    simp only [B, mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨g i, i, rfl, hx⟩, fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩⟩
  have h_nat : #(ULift.{u} ℕ) = ℵ₀ := by simp
  have hcof : ℵ₀ < (Cardinal.continuum.{u}).ord.cof :=
    Cardinal.two_power_aleph0 ▸ Cardinal.lt_cof_ord_power le_rfl (by norm_num)
  rw [h_eq]
  exact Cardinal.mk_iUnion_le_sum_mk.trans_lt <| (Cardinal.sum_le_mk_mul_iSup _).trans_lt <|
    Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
      (h_nat.symm ▸ Cardinal.aleph0_lt_continuum)
      (Cardinal.iSup_lt_of_lt_cof_ord (h_nat.symm ▸ hcof) hB_lt)

/-- The **$\mathfrak{c}$-condensation kernel** (`continuumCondensation S`) of $S \subseteq X$ is
the set of points $x \in S$ every neighborhood of which meets $S$ in size $\ge \mathfrak{c}$. -/
def continuumCondensation {X : Type u} [TopologicalSpace X] (S : Set X) : Set X :=
  {x ∈ S | ∀ U ∈ 𝓝 x, Cardinal.continuum.{u} ≤ #(S ∩ U : Set X)}

/-- Definitional unfolding of `continuumCondensation`. -/
lemma continuumCondensation_def {X : Type u} [TopologicalSpace X] (S : Set X) :
    continuumCondensation S = {x ∈ S | ∀ U ∈ 𝓝 x, Cardinal.continuum.{u} ≤ #(S ∩ U : Set X)} := rfl

/-- Membership characterization for `continuumCondensation`. -/
@[simp, grind =] theorem mem_continuumCondensation_iff {X : Type u} [TopologicalSpace X]
    {S : Set X} {x : X} : x ∈ continuumCondensation S ↔
      x ∈ S ∧ ∀ U ∈ 𝓝 x, Cardinal.continuum.{u} ≤ #(S ∩ U : Set X) := Iff.rfl

/-- `continuumCondensation S` is contained in $S$. -/
theorem continuumCondensation_subset {X : Type u} [TopologicalSpace X] (S : Set X) :
    continuumCondensation S ⊆ S := fun _ hx ↦ hx.1

/-- Monotonicity of `continuumCondensation`. -/
theorem continuumCondensation_mono {X : Type u} [TopologicalSpace X] {S T : Set X}
    (hST : S ⊆ T) : continuumCondensation S ⊆ continuumCondensation T :=
  fun _ ⟨hxS, hx⟩ ↦ ⟨hST hxS,
    fun U hU ↦ (hx U hU).trans (Cardinal.mk_le_mk_of_subset (inter_subset_inter_left U hST))⟩

/-- **Unconditional $\mathfrak{c}$-Condensation Remainder Bound**: in any second-countable space,
$\#(S \setminus \mathrm{continuumCondensation}\;S) < \mathfrak{c}$ without assuming $\mathfrak{c}$
is regular. -/
theorem card_sdiff_continuumCondensation_lt_continuum {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] (S : Set X) :
    #(S \ continuumCondensation S : Set X) < Cardinal.continuum.{u} := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  let ℬ := {b ∈ B | #(S ∩ b : Set X) < Cardinal.continuum.{u}}
  have : Countable ℬ := ((countable_countableBasis X).mono (sep_subset _ _)).to_subtype
  have hsub : S \ continuumCondensation S ⊆ ⋃ b : ℬ, (S ∩ b.1) := fun x ⟨hxS, hxK⟩ ↦ by
    simp only [mem_continuumCondensation_iff, hxS, true_and, not_forall, not_le] at hxK
    obtain ⟨U, hU, hlt⟩ := hxK
    obtain ⟨b, hbB, hxb, hbU⟩ := hB.mem_nhds_iff.mp hU
    exact mem_iUnion.mpr ⟨⟨b, hbB,
      (Cardinal.mk_le_mk_of_subset (inter_subset_inter_right S hbU)).trans_lt hlt⟩, hxS, hxb⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    (card_iUnion_lt_continuum_of_countable fun b ↦ b.2.2)

/-- Every neighborhood of $x \in \mathrm{continuumCondensation}\;S$ meets `continuumCondensation S`
in a set of cardinality at least $\mathfrak{c}$. -/
theorem continuum_le_card_continuumCondensation_inter {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X} {x : X} (hx : x ∈ continuumCondensation S)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    Cardinal.continuum.{u} ≤ #(continuumCondensation S ∩ U : Set X) := by
  by_contra! hlt
  have hsub : S ∩ U ⊆ (continuumCondensation S ∩ U) ∪ (S \ continuumCondensation S) :=
    fun y ⟨hyS, hyU⟩ ↦ (em (y ∈ continuumCondensation S)).elim
      (fun hyK ↦ Or.inl ⟨hyK, hyU⟩) (fun hyK ↦ Or.inr ⟨hyS, hyK⟩)
  exact not_lt_of_ge (hx.2 U hU) <|
    (Cardinal.mk_le_mk_of_subset hsub).trans_lt <| (Cardinal.mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt
        (card_sdiff_continuumCondensation_lt_continuum S)

/-- Idempotence of `continuumCondensation` in second-countable spaces. -/
@[simp] theorem continuumCondensation_idem {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] (S : Set X) :
    continuumCondensation (continuumCondensation S) = continuumCondensation S :=
  Subset.antisymm (continuumCondensation_subset _) fun _ hx ↦
    ⟨hx, fun _ hU ↦ continuum_le_card_continuumCondensation_inter hx hU⟩

/-- If $\mathfrak{c} \le \#S$ in a second-countable space, then
$\mathfrak{c} \le \#(\mathrm{continuumCondensation}\;S)$. -/
theorem continuum_le_card_continuumCondensation {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X} (hS : Cardinal.continuum.{u} ≤ #S) :
    Cardinal.continuum.{u} ≤ #(continuumCondensation S : Set X) := by
  by_contra! hlt
  have hS_lt : #S < Cardinal.continuum.{u} := by
    conv_lhs => rw [← union_sdiff_cancel (continuumCondensation_subset S)]
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt
        (card_sdiff_continuumCondensation_lt_continuum S))
  exact not_lt_of_ge hS hS_lt

/-- If $\#S = \mathfrak{c}$ in a second-countable space, then
$\#(\mathrm{continuumCondensation}\;S) = \mathfrak{c}$. -/
theorem card_continuumCondensation_eq_continuum {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X} (hS : #S = Cardinal.continuum.{u}) :
    #(continuumCondensation S : Set X) = Cardinal.continuum.{u} :=
  le_antisymm ((Cardinal.mk_le_mk_of_subset (continuumCondensation_subset S)).trans_eq hS)
    (continuum_le_card_continuumCondensation hS.ge)

/-- If $\mathfrak{c} \le \#S$ in a second-countable space, then `continuumCondensation S` is
nonempty. -/
theorem continuumCondensation_nonempty {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {S : Set X} (hS : Cardinal.continuum.{u} ≤ #S) :
    (continuumCondensation S).Nonempty := by
  rw [nonempty_iff_ne_empty]; intro hemp
  exact Cardinal.continuum_ne_zero <| nonpos_iff_eq_zero.mp <| by
    simpa [hemp] using continuum_le_card_continuumCondensation hS

/-- Every separable metric space has cardinality at most $\mathfrak{c}$. -/
theorem card_le_continuum_of_separableSpace (X : Type u) [MetricSpace X] [SeparableSpace X] :
    #X ≤ Cardinal.continuum.{u} := TauCeti.mk_le_continuum_of_secondCountableTopology X

private lemma card_isGδ_le_continuum (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] : #{G : Set X // IsGδ G} ≤ Cardinal.continuum.{u} := by
  let 𝒪 := {U : Set X // IsOpen U}
  let Φ : (ULift.{u} ℕ → 𝒪) → {G : Set X // IsGδ G} :=
    fun U ↦ ⟨⋂ n : ℕ, (U (ULift.up n)).1, .iInter_of_isOpen fun n ↦ (U (ULift.up n)).2⟩
  have hΦ_surj : Surjective Φ := fun ⟨_, hG⟩ ↦
    let ⟨V, hVo, hGV⟩ := hG.eq_iInter_nat
    ⟨fun k ↦ ⟨V k.down, hVo k.down⟩, Subtype.ext hGV.symm⟩
  calc
    #{G : Set X // IsGδ G} ≤ #(ULift.{u} ℕ → 𝒪) := Cardinal.mk_le_of_surjective hΦ_surj
    _ = #𝒪 ^ ℵ₀ := by simp
    _ ≤ (Cardinal.continuum.{u}) ^ ℵ₀ :=
      Cardinal.power_le_power_right (Descriptive.card_isOpen_le_continuum X)
    _ = Cardinal.continuum.{u} := Cardinal.continuum_power_aleph0

private lemma card_continuous_real_le_continuum (Y : Type u) [TopologicalSpace Y]
    [SecondCountableTopology Y] : #{f : Y → ℝ // Continuous f} ≤ Cardinal.continuum.{u} := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hinj : Injective (fun _ : {f : Y → ℝ // Continuous f} ↦ PUnit.unit.{u + 1}) :=
      fun _ _ _ ↦ Subtype.ext (funext fun y ↦ isEmptyElim y)
    exact (Cardinal.mk_le_of_injective hinj).trans
      (by simp [Cardinal.one_le_iff_pos, Cardinal.continuum_pos])
  · let ψ : {f : Y → ℝ // Continuous f} → (ULift.{u} ℕ → ULift.{u} ℝ) :=
      fun f n ↦ ULift.up (f.1 (denseSeq Y n.down))
    have hψ_inj : Injective ψ := fun f₁ f₂ h ↦ Subtype.ext <|
      (denseRange_denseSeq Y).equalizer f₁.2 f₂.2
        (funext fun n ↦ ULift.up.inj (congrFun h (ULift.up n)))
    have hR : #(ULift.{u} ℝ) = Cardinal.continuum.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    calc
      #{f : Y → ℝ // Continuous f}
        ≤ #(ULift.{u} ℕ → ULift.{u} ℝ) := Cardinal.mk_le_of_injective hψ_inj
      _ = (Cardinal.continuum.{u}) ^ ℵ₀ := by simp [hR]
      _ = Cardinal.continuum.{u} := Cardinal.continuum_power_aleph0

/-- **Kuratowski $G_\delta$-Extension Universal Family (`ContinuousOn` form)**: in any separable
metric space $X$, there exists a family $(G_\alpha, g_\alpha)_{\alpha < \mathfrak{c}}$ of $G_\delta$
subsets $G_\alpha \subseteq X$ and functions $g_\alpha : X \to \mathbb{R}$ continuous on $G_\alpha$
such that every partial continuous function $h : X \to \mathbb{R}$ on $A \subseteq X$ agrees on $A$
with some $g_\alpha$ satisfying $A \subseteq G_\alpha$. -/
theorem exists_continuum_family_isGδ_continuousOn (X : Type u) [MetricSpace X] [SeparableSpace X] :
    ∃ (G : Cardinal.continuum.{u}.ord.ToType → Set X)
      (g : Cardinal.continuum.{u}.ord.ToType → X → ℝ),
      (∀ α, IsGδ (G α) ∧ ContinuousOn (g α) (G α)) ∧
      ∀ (A : Set X) (h : X → ℝ), ContinuousOn h A →
        ∃ α, A ⊆ G α ∧ ∀ x ∈ A, g α x = h x := by
  classical
  let Pair := Σ G : {S : Set X // IsGδ S}, {f : G.1 → ℝ // Continuous f}
  have hPair_le : #Pair ≤ #(Cardinal.continuum.{u}.ord.ToType) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_sum _ _ fun G ↦ card_continuous_real_le_continuum G.1).trans_eq
      (Cardinal.sum_const' _ _)).trans <|
      (mul_le_mul' (card_isGδ_le_continuum X) le_rfl).trans_eq Cardinal.continuum_mul_self
  have _ : Nonempty Pair :=
    ⟨⟨⟨∅, IsGδ.empty⟩, ⟨fun x ↦ x.2.elim, continuous_of_discreteTopology⟩⟩⟩
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hPair_le
  let enum : Cardinal.continuum.{u}.ord.ToType → Pair := Function.invFun emb
  have henum_surj : Surjective enum := Function.invFun_surjective emb.injective
  let extZero : Pair → Set X × (X → ℝ) := fun p ↦
    (p.1.1, fun x ↦ if hx : x ∈ p.1.1 then p.2.1 ⟨x, hx⟩ else 0)
  let G : Cardinal.continuum.{u}.ord.ToType → Set X := fun α ↦ (extZero (enum α)).1
  let g : Cardinal.continuum.{u}.ord.ToType → X → ℝ := fun α ↦ (extZero (enum α)).2
  refine ⟨G, g, fun α ↦ ⟨(enum α).1.2, ?_⟩, fun A h hh ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (G α).domRestrict (g α) = (enum α).2.1 := funext fun ⟨x, hx⟩ ↦ by
      simp [G, g, extZero, hx]
    exact heq ▸ (enum α).2.2
  · obtain ⟨G₀, F, hG₀, hAG₀, _, _, hFrest, hFeq⟩ :=
      hh.exists_isGδ_extension isClosed_closure.isGδ
    let p₀ : Pair := ⟨⟨G₀, hG₀⟩, ⟨G₀.domRestrict F, hFrest⟩⟩
    obtain ⟨α, hα⟩ := henum_surj p₀
    have hpair : extZero (enum α) = extZero p₀ := congrArg extZero hα
    have hGα : G α = G₀ := congrArg Prod.fst hpair
    refine ⟨α, hGα ▸ hAG₀, fun x hxA ↦ ?_⟩
    have hxG₀ : x ∈ G₀ := hAG₀ hxA
    exact (congrFun (congrArg Prod.snd hpair) x).trans
      ((by simp [extZero, p₀, hxG₀] : (extZero p₀).2 x = F x).trans (hFeq x hxA))

/-- **Kuratowski $G_\delta$-Extension Universal Family (subtype `Continuous` form)**: in any
separable metric space $X$, there exists a family $(G_\alpha, g_\alpha)_{\alpha < \mathfrak{c}}$ of
$G_\delta$ subsets $G_\alpha \subseteq X$ and continuous maps $g_\alpha : G_\alpha \to \mathbb{R}$
such that every continuous restriction $h \upharpoonright A$ extends to some $(G_\alpha, g_\alpha)$
with $A \subseteq G_\alpha$. -/
theorem exists_continuum_family_isGδ_continuous (X : Type u) [MetricSpace X] [SeparableSpace X] :
    ∃ (G : Cardinal.continuum.{u}.ord.ToType → Set X) (g : ∀ α, G α → ℝ),
      (∀ α, IsGδ (G α) ∧ Continuous (g α)) ∧
      ∀ (A : Set X) (h : X → ℝ), ContinuousOn h A →
        ∃ (α : Cardinal.continuum.{u}.ord.ToType) (hAG : A ⊆ G α),
          ∀ x (hx : x ∈ A), g α ⟨x, hAG hx⟩ = h x := by
  obtain ⟨G, g₀, hGg₀, hext⟩ := exists_continuum_family_isGδ_continuousOn X
  refine ⟨G, fun α ↦ (G α).domRestrict (g₀ α),
    fun α ↦ ⟨(hGg₀ α).1, continuousOn_iff_continuous_domRestrict.mp (hGg₀ α).2⟩, fun A h hh ↦ ?_⟩
  obtain ⟨α, hAG, h_eq⟩ := hext A h hh
  exact ⟨α, hAG, fun x hx ↦ h_eq x hx⟩

/-- **Existence of Sierpiński–Zygmund Functions**: on every separable metric space $X$ of
cardinality at least $\mathfrak{c}$, there exists a function $f : X \to \mathbb{R}$ that is not
continuous on any subset $A \subseteq X$ of cardinality $\mathfrak{c}$. -/
theorem exists_sierpinskiZygmund_of_continuum_le {X : Type u} [MetricSpace X] [SeparableSpace X]
    (hX : Cardinal.continuum.{u} ≤ #X) :
    ∃ f : X → ℝ, ∀ A : Set X, #A = Cardinal.continuum.{u} → ¬ ContinuousOn f A := by
  classical
  have hX_eq : #X = #(Cardinal.continuum.{u}.ord.ToType) :=
    (Cardinal.mk_ord_toType _).symm ▸ le_antisymm (card_le_continuum_of_separableSpace X) hX
  obtain ⟨e⟩ := Cardinal.eq.mp hX_eq
  obtain ⟨G, g, _, hext⟩ := exists_continuum_family_isGδ_continuousOn X
  have hex_val (x : X) : ∃ r : ℝ, ∀ β < e x, r ≠ g β x := by
    by_contra! hall
    let ι := {β : Cardinal.continuum.{u}.ord.ToType // β < e x}
    have hι_lt : #ι < Cardinal.continuum.{u} :=
      (Cardinal.mk_Iio_lt (e x) (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
        (Cardinal.mk_ord_toType _)
    have hφ_surj : Surjective (fun β : ι ↦ ULift.up.{u} (g β.1 x)) := fun ⟨r⟩ ↦
      let ⟨β, hβ_lt, hβ_eq⟩ := hall r
      ⟨⟨β, hβ_lt⟩, congrArg ULift.up hβ_eq.symm⟩
    have hR : #(ULift.{u} ℝ) = Cardinal.continuum.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    exact not_lt_of_ge (hR ▸ Cardinal.mk_le_of_surjective hφ_surj) hι_lt
  choose f hf using hex_val
  refine ⟨f, fun A hA hfA ↦ ?_⟩
  obtain ⟨α, _, hg_eq⟩ := hext A f hfA
  have hle_α (x : A) : e x.1 ≤ α := by by_contra! hlt; exact hf x.1 α hlt (hg_eq x.1 x.2).symm
  have hψ_inj : Injective (fun x : A ↦ (⟨e x.1, hle_α x⟩ : Set.Iic α)) :=
    fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  have hIic_lt : #(Set.Iic α) < Cardinal.continuum.{u} := by
    refine (Cardinal.mk_Iic_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType]) ?_).trans_eq
      (Cardinal.mk_ord_toType _)
    rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph0_le_continuum
  exact (hA ▸ (Cardinal.mk_le_of_injective hψ_inj).trans_lt hIic_lt).false

end ContinuumCondensationAndSZ

end Papers.arxiv_2405_15263

end
