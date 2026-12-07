module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Preliminary Notions for Extended Divergence-Measure Fields

This module formalizes Section 2.1 ("Preliminary notions", lines 497–632) of Gui-Qiang G. Chen,
Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula
and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- **Compact containment (`A ⋐ B`)**: `IsCompactlyContained`, `isCompactlyContained_def`,
  `isCompactlyContained_iff`, `isCompactlyContained_iff_isBounded_and_closure_subset`, and closure,
  monotonicity, and union lemmas.
- **Parallel sets `U^ε` and boundary distance `d_U`**: `parallelSet`, `frontierDist`,
  `lipschitzWith_frontierDist`, `parallelSet_eq_setOf_frontierDist_gt`,
  `parallelSet_neg_eq_setOf_infDist_lt`, `isCompactlyContained_parallelSet`, `parallelSet_antitone`,
  and `biUnion_parallelSet_pos`.
- **Bounded Lipschitz functions $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ and $W^{1,\infty}(\Omega)$**:
  `IsBoundedLipschitzOn`, algebraic closure lemmas, Rademacher Sobolev inclusion
  `IsBoundedLipschitzOn.exists_w1p_top`, and strictness on general open domains
  `exists_open_w1p_top_not_isBoundedLipschitzOn`.
- **Measure concentration and support**: `IsMeasureConcentratedOn`, `IsConcentratedOn`,
  `support_eq_sInter_isClosed_isMeasureConcentratedOn`,
  `compl_support_eq_setOf_exists_ball_measure_zero`, and variation/Jordan characterizations.
- **Open-ball Lebesgue–Besicovitch differentiation and Lemma 2.1 **:
  `upperMeasureDensity`, `lowerMeasureDensity`, `measureDensity`, `singularMeasurePart`,
  `signedMeasureDensity`, `signedSingularMeasurePart`, `vectorMeasureDensity`,
  `vectorSingularMeasurePart`, `measureDensity_singularMeasurePart_ae_eq_zero`,
  `signedMeasureDensity_signedSingularMeasurePart_ae_eq_zero`, and
  `vectorMeasureDensity_vectorSingularMeasurePart_ae_eq_zero`.
- **Coincidence of measures on generating $\pi$-systems **:
  `measure_eq_of_eq_on_piSystem_exhausting`, `signedMeasure_eq_of_eq_on_piSystem_concentrated`,
  `vectorMeasure_eq_of_eq_on_piSystem_concentrated`, and the counterexample
  `exists_signedMeasure_ne_of_eq_on_piSystem_generating`.

## Source correspondence

- Line 506: `IsCompactlyContained` ($A \Subset \Omega$) and Heine–Borel characterization
  `isCompactlyContained_iff_isBounded_and_closure_subset`.
- Lines 517–523: `IsBoundedLipschitzOn` ($\mathrm{Lip}_{\mathrm{b}}(\Omega)$), Rademacher Sobolev
  inclusion `IsBoundedLipschitzOn.exists_w1p_top`, and strictness on general open domains
  `exists_open_w1p_top_not_isBoundedLipschitzOn`.
- Lines 525–537: `parallelSet` ($U^\varepsilon$ for $\varepsilon > 0$, $\varepsilon = 0$, and
  $\varepsilon < 0$) and `frontierDist` ($d_U(x) = \mathrm{dist}(x, \partial U)$).
- Lines 545–560, Eq. (2.6): `IsMeasureConcentratedOn`, `IsConcentratedOn`,
  `support_eq_sInter_isClosed_isMeasureConcentratedOn`,
  `compl_support_eq_setOf_exists_ball_measure_zero`, and
  `compl_support_variation_eq_setOf_exists_ball_eq_zero`.
- Lines 563–596, Eq. (2.7): `upperMeasureDensity`
  ($D_\mu^+\lambda$), `lowerMeasureDensity` ($D_\mu^-\lambda$), `measureDensity` ($D_\mu\lambda$),
  `singularMeasurePart` ($\lambda_{\mathrm{sing}}$), `ae_tendsto_measure_ball_div_rnDeriv`, and
  `measure_eq_withDensity_measureDensity_add_singularMeasurePart`.
- Lines 599–620, Lemma 2.1: `measureDensity_singularMeasurePart_ae_eq_zero`,
  `signedMeasureDensity_signedSingularMeasurePart_ae_eq_zero`, and
  `vectorMeasureDensity_vectorSingularMeasurePart_ae_eq_zero`.
- Lines 622–631, Lemma 2.2:
  `measure_eq_of_eq_on_piSystem_exhausting`, `signedMeasure_eq_of_eq_on_piSystem_exhausting`,
  `vectorMeasure_eq_of_eq_on_piSystem_exhausting`, and
  `exists_signedMeasure_ne_of_eq_on_piSystem_generating`.

## Formalization notes

- In Lemma 2.2 (lines 622–627 of `arXiv:2410.09214v1`), the
  statement omits the hypothesis from Proposition 1.8 of Ambrosio–Fusco–Pallara that $\mathcal{A}$
  contains a countable sequence $(B_k)$ of sets of finite measure exhausting the space (or a set
  on which both measures are concentrated). Without an exhausting sequence in $\mathcal{A}$, the
  family $\mathcal{A} = \{A \subset \mathbb{R}^2: A\text{ Borel},\, 0 \notin A\}$ is closed under
  intersections and generates $\mathcal{B}(\mathbb{R}^2)$, yet the zero measure and $\delta_0$
  agree on $\mathcal{A}$ (`exists_signedMeasure_ne_of_eq_on_piSystem_generating`). Restoring the
  countable exhaustion hypothesis yields `measure_eq_of_eq_on_piSystem_exhausting`,
  `signedMeasure_eq_of_eq_on_piSystem_exhausting`, and
  `vectorMeasure_eq_of_eq_on_piSystem_exhausting`.
-/

public section

namespace Papers.arxiv_2410_09214

open MeasureTheory

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Function NNReal Topology

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Compact containment (`A ⋐ B`) -/

section CompactContainment

variable {X : Type*} [TopologicalSpace X]

/-- A set `A` is compactly contained in `B` (`A ⋐ B`) if `closure A` is compact and
`closure A ⊆ B`. -/
def IsCompactlyContained (A B : Set X) : Prop := IsCompact (closure A) ∧ closure A ⊆ B

/-- Definitional equality for `IsCompactlyContained`. -/
theorem isCompactlyContained_def (A B : Set X) :
    IsCompactlyContained A B = (IsCompact (closure A) ∧ closure A ⊆ B) := (rfl)

@[grind =] theorem isCompactlyContained_iff {A B : Set X} :
    IsCompactlyContained A B ↔ IsCompact (closure A) ∧ closure A ⊆ B := Iff.rfl

/-- If `A` is compactly contained in `B`, then `closure A` is compact. -/
theorem IsCompactlyContained.isCompact_closure {A B : Set X} (h : IsCompactlyContained A B) :
    IsCompact (closure A) := h.1

/-- If `A` is compactly contained in `B`, then `closure A ⊆ B`. -/
theorem IsCompactlyContained.closure_subset {A B : Set X} (h : IsCompactlyContained A B) :
    closure A ⊆ B := h.2

/-- Compact containment implies ordinary set inclusion. -/
theorem IsCompactlyContained.subset {A B : Set X} (h : IsCompactlyContained A B) :
    A ⊆ B := subset_closure.trans h.2

/-- The empty set is compactly contained in every set. -/
@[simp] theorem isCompactlyContained_empty (B : Set X) : IsCompactlyContained (∅ : Set X) B := by
  simp [isCompactlyContained_iff]

/-- Compact containment is monotone downwards in its left argument. -/
theorem IsCompactlyContained.mono_left {A' A B : Set X} (h : IsCompactlyContained A B)
    (hA : A' ⊆ A) : IsCompactlyContained A' B :=
  ⟨h.1.of_isClosed_subset isClosed_closure (closure_mono hA), (closure_mono hA).trans h.2⟩

/-- Compact containment is monotone upwards in its right argument. -/
theorem IsCompactlyContained.mono_right {A B B' : Set X} (h : IsCompactlyContained A B)
    (hB : B ⊆ B') : IsCompactlyContained A B' := ⟨h.1, h.2.trans hB⟩

/-- Finite unions preserve compact containment in the left argument. -/
theorem IsCompactlyContained.union {A₁ A₂ B : Set X} (h₁ : IsCompactlyContained A₁ B)
    (h₂ : IsCompactlyContained A₂ B) : IsCompactlyContained (A₁ ∪ A₂) B := by
  rw [isCompactlyContained_iff, closure_union]
  exact ⟨h₁.1.union h₂.1, Set.union_subset h₁.2 h₂.2⟩
end CompactContainment

section CompactContainmentProper
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space, `A` is compactly contained in `B` iff `A` is bounded and
`closure A ⊆ B`. -/
theorem isCompactlyContained_iff_isBounded_and_closure_subset {A B : Set X} :
    IsCompactlyContained A B ↔ Bornology.IsBounded A ∧ closure A ⊆ B := by
  rw [isCompactlyContained_iff, Metric.isCompact_iff_isClosed_bounded,
    and_iff_right isClosed_closure, Metric.isBounded_closure_iff]
end CompactContainmentProper

/-! ### 2. Interior and exterior parallel sets `U^ε` and boundary distance `d_U` -/

section ParallelSets
variable {n : ℕ}

/-- The interior or exterior `ε`-parallel set `U^ε` of `U ⊆ ℝ^n`:
- for `ε > 0`, `{x ∈ U | ENNReal.ofReal ε < Metric.infEDist x (frontier U)}` (using `infEDist` so
  that an empty boundary `frontier U = ∅` gives `∞` rather than the totalized real `0`),
- for `ε = 0`, `U` itself,
- for `ε < 0`, the open `(-ε)`-thickening `Metric.thickening (-ε) U`. -/
noncomputable def parallelSet (U : Set (Euc (Fin n))) (ε : ℝ) : Set (Euc (Fin n)) :=
  if 0 < ε then {x ∈ U | ENNReal.ofReal ε < Metric.infEDist x (frontier U)}
  else if ε = 0 then U
  else Metric.thickening (-ε) U

/-- The Euclidean distance $d_U(x) = \mathrm{dist}(x, \partial U)$ from `x` to `∂U`. -/
noncomputable def frontierDist (U : Set (Euc (Fin n))) (x : Euc (Fin n)) : ℝ :=
  Metric.infDist x (frontier U)

/-- Definitional equality for `parallelSet`. -/
theorem parallelSet_def (U : Set (Euc (Fin n))) (ε : ℝ) :
    parallelSet U ε =
      if 0 < ε then {x ∈ U | ENNReal.ofReal ε < Metric.infEDist x (frontier U)}
      else if ε = 0 then U else Metric.thickening (-ε) U := (rfl)

/-- Formula for the interior parallel set `U^ε` when `ε > 0`. -/
theorem parallelSet_of_pos (U : Set (Euc (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    parallelSet U ε = {x ∈ U | ENNReal.ofReal ε < Metric.infEDist x (frontier U)} := by
  rw [parallelSet_def, ite_eq_left hε]

@[simp, grind =] theorem parallelSet_zero (U : Set (Euc (Fin n))) : parallelSet U 0 = U := by
  simp [parallelSet_def]

/-- Formula for the exterior parallel set `U^ε` when `ε < 0`. -/
theorem parallelSet_of_neg (U : Set (Euc (Fin n))) {ε : ℝ} (hε : ε < 0) :
    parallelSet U ε = Metric.thickening (-ε) U := by
  rw [parallelSet_def, ite_eq_right hε.not_gt, ite_eq_right hε.ne]

@[simp, grind =] theorem parallelSet_empty (ε : ℝ) : parallelSet (∅ : Set (Euc (Fin n))) ε = ∅ := by
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · simp [parallelSet_of_pos _ hpos]
  · simp
  · simp [parallelSet_of_neg _ hneg]

@[simp, grind =] theorem parallelSet_univ (ε : ℝ) :
    parallelSet (Set.univ : Set (Euc (Fin n))) ε = Set.univ := by
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · ext x; simp [parallelSet_of_pos _ hpos, ENNReal.ofReal_lt_top]
  · simp
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [parallelSet_of_neg _ hneg]
    exact Metric.self_subset_thickening (neg_pos.mpr hneg) Set.univ (Set.mem_univ x)

/-- Definitional equality for `frontierDist`. -/
theorem frontierDist_def (U : Set (Euc (Fin n))) (x : Euc (Fin n)) :
    frontierDist U x = Metric.infDist x (frontier U) := (rfl)

/-- The boundary distance `d_U` is `1`-Lipschitz on `ℝ^n`. -/
theorem lipschitzWith_frontierDist (U : Set (Euc (Fin n))) : LipschitzWith 1 (frontierDist U) :=
  Metric.lipschitz_infDist_pt (frontier U)

/-- The boundary distance `d_U` is continuous on `ℝ^n`. -/
theorem continuous_frontierDist (U : Set (Euc (Fin n))) : Continuous (frontierDist U) :=
  (lipschitzWith_frontierDist U).continuous

/-- The boundary distance `d_U` is strictly positive on an open set `U` with nonempty boundary. -/
theorem frontierDist_pos_of_mem_open {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hfr : (frontier U).Nonempty) {x : Euc (Fin n)} (hx : x ∈ U) : 0 < frontierDist U x := by
  rw [frontierDist_def, ← isClosed_frontier.notMem_iff_infDist_pos hfr]
  exact fun hxfr ↦ hxfr.2 (hU.interior_eq.symm ▸ hx)

/-- When `0 < ε` and `frontier U` is nonempty, `U^ε = {x ∈ U | ε < frontierDist U x}`. -/
theorem parallelSet_eq_setOf_frontierDist_gt {U : Set (Euc (Fin n))} {ε : ℝ}
    (hε : 0 < ε) (hfr : (frontier U).Nonempty) :
    parallelSet U ε = {x ∈ U | ε < frontierDist U x} := by
  ext x
  rw [parallelSet_of_pos U hε]
  simp only [Set.mem_sep_iff]
  rw [frontierDist_def, Metric.infDist,
    ENNReal.ofReal_lt_iff_lt_toReal hε.le (Metric.infEDist_ne_top hfr)]

/-- When `0 < ε` and `U` is nonempty, `U^{-ε} = {x | Metric.infDist x U < ε}`. -/
theorem parallelSet_neg_eq_setOf_infDist_lt {U : Set (Euc (Fin n))} {ε : ℝ}
    (hε : 0 < ε) (hU : U.Nonempty) : parallelSet U (-ε) = {x | Metric.infDist x U < ε} := by
  ext x
  rw [parallelSet_of_neg U (neg_lt_zero.mpr hε), neg_neg,
    Metric.mem_thickening_iff_infDist_lt hU, Set.mem_ofPred_eq]

/-- For every open set `U` and every `ε : ℝ`, the parallel set `U^ε` is open. -/
theorem isOpen_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U) (ε : ℝ) :
    IsOpen (parallelSet U ε) := by
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · rw [parallelSet_of_pos U hpos]
    exact hU.inter (isOpen_Ioi.preimage Metric.continuous_infEDist)
  · simpa using hU
  · rw [parallelSet_of_neg U hneg]; exact Metric.isOpen_thickening

/-- For `0 ≤ ε`, the interior parallel set satisfies `U^ε ⊆ U`. -/
theorem parallelSet_subset_self (U : Set (Euc (Fin n))) {ε : ℝ} (hε : 0 ≤ ε) :
    parallelSet U ε ⊆ U := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simp
  · rw [parallelSet_of_pos U hpos]; exact fun _ hx ↦ hx.1

/-- For `ε ≤ 0`, the exterior parallel set satisfies `U ⊆ U^ε`. -/
theorem self_subset_parallelSet (U : Set (Euc (Fin n))) {ε : ℝ} (hε : ε ≤ 0) :
    U ⊆ parallelSet U ε := by
  rcases eq_or_lt_of_le hε with rfl | hneg
  · simp
  · rw [parallelSet_of_neg U hneg]; exact Metric.self_subset_thickening (neg_pos.mpr hneg) U

/-- For an open set `U` and `0 < ε`, the closure of `U^ε` is contained in `U`. -/
theorem closure_parallelSet_subset {U : Set (Euc (Fin n))} (hU : IsOpen U) {ε : ℝ}
    (hε : 0 < ε) : closure (parallelSet U ε) ⊆ U := by
  intro x hx
  have hxcl : x ∈ closure U := closure_mono (parallelSet_subset_self U hε.le) hx
  have hclosed : IsClosed {y : Euc (Fin n) | ENNReal.ofReal ε ≤ Metric.infEDist y (frontier U)} :=
    isClosed_Ici.preimage Metric.continuous_infEDist
  have hsub : parallelSet U ε ⊆
      {y : Euc (Fin n) | ENNReal.ofReal ε ≤ Metric.infEDist y (frontier U)} := by
    rw [parallelSet_of_pos U hε]; exact fun _ hy ↦ hy.2.le
  have hdist : ENNReal.ofReal ε ≤ Metric.infEDist x (frontier U) :=
    closure_minimal hsub hclosed hx
  have hxnotfr : x ∉ frontier U := fun hxfr ↦
    (ENNReal.ofReal_pos.mpr hε).not_ge (Metric.infEDist_zero_of_mem hxfr ▸ hdist)
  by_contra hxU
  exact hxnotfr ⟨hxcl, hU.interior_eq.symm ▸ hxU⟩

/-- For a bounded open set `U` and `0 < ε`, `U^ε` is compactly contained in `U`. -/
theorem isCompactlyContained_parallelSet {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) :
    IsCompactlyContained (parallelSet U ε) U :=
  isCompactlyContained_iff_isBounded_and_closure_subset.mpr
    ⟨hbdd.subset (parallelSet_subset_self U hε.le), closure_parallelSet_subset hU hε⟩

/-- The family `ε ↦ U^ε` is antitone on `ℝ`: if `ε₁ ≤ ε₂`, then `U^{ε₂} ⊆ U^{ε₁}`. -/
theorem parallelSet_antitone (U : Set (Euc (Fin n))) : Antitone (parallelSet U) := by
  intro ε₁ ε₂ hle
  rcases lt_trichotomy 0 ε₁ with h₁pos | rfl | h₁neg
  · rw [parallelSet_of_pos U h₁pos, parallelSet_of_pos U (h₁pos.trans_le hle)]
    exact fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hle).trans_lt hx.2⟩
  · simpa using parallelSet_subset_self U hle
  · rcases le_or_gt 0 ε₂ with h₂nonneg | h₂neg
    · exact (parallelSet_subset_self U h₂nonneg).trans (self_subset_parallelSet U h₁neg.le)
    · rw [parallelSet_of_neg U h₁neg, parallelSet_of_neg U h₂neg]
      exact Metric.thickening_mono (neg_le_neg hle) U

/-- Every open set `U ⊆ ℝ^n` is the union of its strictly positive interior parallel sets `U^ε`. -/
theorem biUnion_parallelSet_pos {U : Set (Euc (Fin n))} (hU : IsOpen U) :
    (⋃ ε > (0 : ℝ), parallelSet U ε) = U := by
  refine Subset.antisymm (Set.iUnion₂_subset fun ε hε ↦ parallelSet_subset_self U hε.le) ?_
  intro x hx
  have hxnotcl : x ∉ closure (frontier U) := by
    rw [isClosed_frontier.closure_eq]; exact fun hxfr ↦ hxfr.2 (hU.interior_eq.symm ▸ hx)
  obtain ⟨ε, hεpos, hεlt⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure hxnotcl
  exact Set.mem_iUnion₂.mpr ⟨ε, hεpos, by rw [parallelSet_of_pos U hεpos]; exact ⟨hx, hεlt⟩⟩

end ParallelSets

/-! ### 3. Bounded Lipschitz functions `Lip_b(Ω)` and inclusion in `W^{1,∞}(Ω)` -/

section BoundedLipschitz
variable {n : ℕ}

/-- A scalar function `φ : ℝ^n → ℝ` belongs to $\mathrm{Lip}_{\mathrm{b}}(\Omega)$
(`IsBoundedLipschitzOn Ω φ`) if it is uniformly bounded and Lipschitz on `Ω`. -/
def IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Ω, |φ x| ≤ M) ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ Ω

/-- Definitional equality for `IsBoundedLipschitzOn`. -/
theorem isBoundedLipschitzOn_def (Ω : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ) :
    IsBoundedLipschitzOn Ω φ =
      ((∃ M : ℝ, ∀ x ∈ Ω, |φ x| ≤ M) ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ Ω) := (rfl)

@[grind =] theorem isBoundedLipschitzOn_iff {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ} :
    IsBoundedLipschitzOn Ω φ ↔
      (∃ M : ℝ, ∀ x ∈ Ω, |φ x| ≤ M) ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ Ω := Iff.rfl

/-- Extract a nonnegative uniform bound on `Ω` from `IsBoundedLipschitzOn Ω φ`. -/
theorem IsBoundedLipschitzOn.exists_nonneg_bound {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := h.1
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩

/-- Extract a Lipschitz constant on `Ω` from `IsBoundedLipschitzOn Ω φ`. -/
theorem IsBoundedLipschitzOn.exists_lipschitzOnWith {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) : ∃ K : ℝ≥0, LipschitzOnWith K φ Ω := h.2

/-- Every bounded Lipschitz function on `Ω` is locally Lipschitz on `Ω`. -/
theorem IsBoundedLipschitzOn.locallyLipschitzOn {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) : LocallyLipschitzOn Ω φ := by
  obtain ⟨K, hK⟩ := h.2; exact fun _ _ ↦ ⟨K, Ω, self_mem_nhdsWithin, hK⟩

/-- Every bounded Lipschitz function on `Ω` is continuous on `Ω`. -/
theorem IsBoundedLipschitzOn.continuousOn {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) : ContinuousOn φ Ω := by
  obtain ⟨_, hK⟩ := h.2; exact hK.continuousOn

/-- Restriction to a subset preserves `IsBoundedLipschitzOn`. -/
theorem IsBoundedLipschitzOn.mono {Ω' Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) (hsub : Ω' ⊆ Ω) : IsBoundedLipschitzOn Ω' φ := by
  obtain ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ := h
  exact ⟨⟨M, fun x hx ↦ hM x (hsub hx)⟩, ⟨K, hK.mono hsub⟩⟩

@[simp] theorem isBoundedLipschitzOn_empty (φ : Euc (Fin n) → ℝ) :
    IsBoundedLipschitzOn (∅ : Set (Euc (Fin n))) φ := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- Constant functions belong to $\mathrm{Lip}_{\mathrm{b}}(\Omega)$. -/
theorem isBoundedLipschitzOn_const (Ω : Set (Euc (Fin n))) (c : ℝ) :
    IsBoundedLipschitzOn Ω (fun _ ↦ c) :=
  ⟨⟨|c|, fun _ _ ↦ le_rfl⟩, ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩⟩

/-- The zero function belongs to $\mathrm{Lip}_{\mathrm{b}}(\Omega)$. -/
@[simp] theorem isBoundedLipschitzOn_zero (Ω : Set (Euc (Fin n))) :
    IsBoundedLipschitzOn Ω (0 : Euc (Fin n) → ℝ) := isBoundedLipschitzOn_const Ω 0

/-- $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ is closed under pointwise negation. -/
theorem IsBoundedLipschitzOn.neg {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (h : IsBoundedLipschitzOn Ω φ) : IsBoundedLipschitzOn Ω (-φ) := by
  obtain ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ := h
  refine ⟨⟨M, fun x hx ↦ by simpa using hM x hx⟩,
    ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
  simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hK.dist_le_mul x hx y hy

/-- $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ is closed under pointwise addition. -/
theorem IsBoundedLipschitzOn.add {Ω : Set (Euc (Fin n))} {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn Ω φ) (hψ : IsBoundedLipschitzOn Ω ψ) :
    IsBoundedLipschitzOn Ω (φ + ψ) := by
  obtain ⟨⟨M₁, hM₁⟩, ⟨K₁, hK₁⟩⟩ := hφ; obtain ⟨⟨M₂, hM₂⟩, ⟨K₂, hK₂⟩⟩ := hψ
  refine ⟨⟨M₁ + M₂, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))⟩,
    ⟨K₁ + K₂, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
  calc
    dist ((φ + ψ) x) ((φ + ψ) y) = |(φ x - φ y) + (ψ x - ψ y)| := by
      simp [Real.dist_eq, add_sub_add_comm]
    _ ≤ K₁ * dist x y + K₂ * dist x y :=
      (abs_add_le _ _).trans (add_le_add (hK₁.dist_le_mul x hx y hy) (hK₂.dist_le_mul x hx y hy))
    _ = ↑(K₁ + K₂) * dist x y := by push_cast; ring

/-- $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ is closed under pointwise subtraction. -/
theorem IsBoundedLipschitzOn.sub {Ω : Set (Euc (Fin n))} {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn Ω φ) (hψ : IsBoundedLipschitzOn Ω ψ) :
    IsBoundedLipschitzOn Ω (φ - ψ) := by rw [sub_eq_add_neg]; exact hφ.add hψ.neg

/-- $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ is closed under scalar multiplication by real constants. -/
theorem IsBoundedLipschitzOn.const_smul {Ω : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn Ω φ) (c : ℝ) : IsBoundedLipschitzOn Ω (c • φ) := by
  obtain ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ := hφ
  refine ⟨⟨|c| * max M 0, fun x hx ↦ ?_⟩,
    ⟨‖c‖₊ * K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (abs_nonneg c)
  · calc
      dist ((c • φ) x) ((c • φ) y) = |c| * dist (φ x) (φ y) := by
        simp [Real.dist_eq, ← mul_sub, abs_mul]
      _ ≤ |c| * (K * dist x y) :=
        mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (abs_nonneg c)
      _ = ↑(‖c‖₊ * K) * dist x y := by simp [NNReal.coe_mul, mul_assoc]

/-- $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ is closed under pointwise multiplication (an algebra). -/
theorem IsBoundedLipschitzOn.mul {Ω : Set (Euc (Fin n))} {φ ψ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn Ω φ) (hψ : IsBoundedLipschitzOn Ω ψ) :
    IsBoundedLipschitzOn Ω (φ * ψ) := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := hφ.exists_nonneg_bound
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := hψ.exists_nonneg_bound
  obtain ⟨K₁, hK₁⟩ := hφ.2; obtain ⟨K₂, hK₂⟩ := hψ.2
  refine ⟨⟨M₁ * M₂, fun x hx ↦ ?_⟩,
    ⟨Real.toNNReal (M₁ * K₂ + M₂ * K₁), LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩⟩
  · simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hM₁ x hx) (hM₂ x hx) (abs_nonneg _) hM₁_nonneg
  · calc
      dist ((φ * ψ) x) ((φ * ψ) y) = |φ x * (ψ x - ψ y) + ψ y * (φ x - φ y)| := by
        simp only [Pi.mul_apply, Real.dist_eq]; ring_nf
      _ ≤ |φ x| * dist (ψ x) (ψ y) + |ψ y| * dist (φ x) (φ y) := by
        simpa [Real.dist_eq, abs_mul] using abs_add_le (φ x * (ψ x - ψ y)) (ψ y * (φ x - φ y))
      _ ≤ M₁ * (K₂ * dist x y) + M₂ * (K₁ * dist x y) := add_le_add
        (mul_le_mul (hM₁ x hx) (hK₂.dist_le_mul x hx y hy) dist_nonneg hM₁_nonneg)
        (mul_le_mul (hM₂ y hy) (hK₁.dist_le_mul x hx y hy) dist_nonneg hM₂_nonneg)
      _ = (M₁ * K₂ + M₂ * K₁) * dist x y := by ring

/-- Every function in $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ on an open set $\Omega$ belongs to
$L^\infty(\Omega, \mu)$. -/
theorem IsBoundedLipschitzOn.memLp_top {μ : Measure (Euc (Fin n))} {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn Ω φ) :
    MemLp φ ⊤ (μ.restrict Ω) := by
  obtain ⟨M, hM⟩ := hφ.1
  refine memLp_top_of_bound (hφ.continuousOn.aestronglyMeasurable hΩ.measurableSet) M ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

/-- By Rademacher's theorem, every function in $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ on an open set
$\Omega$ has `fderiv ℝ φ` as its weak Fréchet derivative on $\Omega$. -/
theorem IsBoundedLipschitzOn.hasWeakFDerivOn_fderiv {μ : Measure (Euc (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    TauCeti.HasWeakFDerivOn μ Ω φ (fderiv ℝ φ) :=
  hφ.locallyLipschitzOn.hasWeakFDerivOn_fderiv

/-- For any function in $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ on an open set $\Omega$, its Fréchet
derivative belongs to $L^\infty(\Omega, \mu)$. -/
theorem IsBoundedLipschitzOn.memLp_fderiv_top {μ : Measure (Euc (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : Opens (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    MemLp (fderiv ℝ φ) ⊤ (μ.restrict (Ω : Set (Euc (Fin n)))) := by
  obtain ⟨K, hK⟩ := hφ.2
  refine memLp_top_of_bound
    (hφ.hasWeakFDerivOn_fderiv (μ := μ)).locallyIntegrableOn_deriv.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) hK

/-- **Inclusion $\mathrm{Lip}_{\mathrm{b}}(\Omega) \subset W^{1,\infty}(\Omega)$**: by Rademacher's
theorem, every bounded Lipschitz function on an open set $\Omega \subseteq \mathbb{R}^n$ represents
an element of the first-order Sobolev space $W^{1,\infty}(\Omega)$ whose weak gradient is dual to
`fderiv ℝ φ`. -/
theorem IsBoundedLipschitzOn.exists_w1p_top {μ : Measure (Euc (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : Opens (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    ∃ u : TauCeti.W1p μ Ω ⊤,
      TauCeti.W1p.value u =ᵐ[μ.restrict (Ω : Set (Euc (Fin n)))] φ ∧
      TauCeti.W1p.gradient u =ᵐ[μ.restrict (Ω : Set (Euc (Fin n)))]
        fun x ↦ (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm (fderiv ℝ φ x) :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hφ.memLp_top Ω.isOpen) hφ.memLp_fderiv_top hφ.hasWeakFDerivOn_fderiv

/-- **Strictness of $\mathrm{Lip}_{\mathrm{b}}(\Omega) \subset W^{1,\infty}(\Omega)$ on general
open sets**: on the disconnected open set $\Omega = \{x \in \mathbb{R}^2 : x_1 \neq 0\}$, the
locally constant sign function belongs to $W^{1,\infty}(\Omega)$ (with zero weak gradient), yet is
not Lipschitz on $\Omega$. -/
theorem exists_open_w1p_top_not_isBoundedLipschitzOn :
    ∃ (Ω : Opens (Euc (Fin 2))) (u : TauCeti.W1p volume Ω ⊤),
      ∀ ψ : Euc (Fin 2) → ℝ,
        TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (Euc (Fin 2)))] ψ →
        ¬ IsBoundedLipschitzOn (Ω : Set (Euc (Fin 2))) ψ := by
  let p : Euc (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Ω : Opens (Euc (Fin 2)) := ⟨{x | p x ≠ 0}, isOpen_ne.preimage p.continuous⟩
  let φ : Euc (Fin 2) → ℝ := fun x ↦ if 0 < p x then 1 else -1
  have hloc : ∀ x ∈ (Ω : Set (Euc (Fin 2))), ∃ c : ℝ, φ =ᶠ[𝓝 x] fun _ ↦ c := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · exact ⟨-1, Filter.eventually_of_mem ((isOpen_lt p.continuous continuous_const).mem_nhds hneg)
        fun _ hy ↦ ite_eq_right (not_lt.mpr (LT.lt.le hy))⟩
    · exact ⟨1, Filter.eventually_of_mem ((isOpen_lt continuous_const p.continuous).mem_nhds hpos)
        fun _ hy ↦ ite_eq_left hy⟩
  have hcd : ContDiffOn ℝ 1 φ (Ω : Set (Euc (Fin 2))) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := hloc x hx
    obtain ⟨V, hVmem, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hc
    exact ⟨V, hVopen, hxV, (contDiffOn_const (c := c)).congr fun y hy ↦ hVmem hy.2⟩
  have hgrad_zero : Set.EqOn (gradient φ) 0 (Ω : Set (Euc (Fin 2))) := by
    intro x hx; obtain ⟨c, hc⟩ := hloc x hx
    have hfderiv : fderiv ℝ φ x = 0 := hc.fderiv_eq.trans (fderiv_const_apply c)
    simp [gradient, hfderiv]
  have hmem_val : MemLp φ ⊤ (volume.restrict (Ω : Set (Euc (Fin 2)))) := by
    refine memLp_top_of_bound (hcd.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) 1 ?_
    filter_upwards with x; by_cases h : 0 < p x <;> simp [φ, h]
  have hmem_grad : MemLp (gradient φ) ⊤ (volume.restrict (Ω : Set (Euc (Fin 2)))) := by
    refine (MemLp.zero : MemLp (0 : Euc (Fin 2) → Euc (Fin 2)) ⊤ _).ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hgrad_zero hx).symm
  obtain ⟨u, hu_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) (p := ⊤)
      hcd hmem_val hmem_grad
  refine ⟨Ω, u, fun ψ hψ_ae hψ_lip ↦ ?_⟩
  have hφψ : φ =ᵐ[volume.restrict (Ω : Set (Euc (Fin 2)))] ψ := hu_val.symm.trans hψ_ae
  have hEqOn : Set.EqOn φ ψ (Ω : Set (Euc (Fin 2))) := by
    intro x hx
    by_contra hne
    have hcont : ContinuousAt (fun y ↦ φ y - ψ y) x :=
      (hcd.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx)).sub
        (hψ_lip.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx))
    have hev := (hcont.eventually_ne (sub_ne_zero.mpr hne)).and (Ω.isOpen.mem_nhds hx)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hfalse : ∀ᵐ _ ∂volume.restrict (ball x r), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hball y hy).2) hφψ,
        ae_restrict_mem measurableSet_ball] with y hy hyb
      exact (hball y hyb).1 (sub_eq_zero.mpr hy)
    exact (Metric.measure_ball_pos volume x hr).ne' (by simpa [ae_iff] using hfalse)
  have hφ_lip : IsBoundedLipschitzOn (Ω : Set (Euc (Fin 2))) φ := by
    obtain ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ := hψ_lip
    refine ⟨⟨M, fun x hx ↦ by rw [hEqOn hx]; exact hM x hx⟩,
      ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩⟩
    rw [hEqOn hx, hEqOn hy]
    exact hK.dist_le_mul x hx y hy
  rcases hφ_lip with ⟨_, K, hK⟩
  let δ : ℝ := 1 / ((K : ℝ) + 2)
  have hδpos : 0 < δ := by positivity
  let e₀ : Euc (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hp_e₀ : p e₀ = 1 := by simp [p, e₀]
  let x₁ : Euc (Fin 2) := δ • e₀
  let x₂ : Euc (Fin 2) := (-δ) • e₀
  have hx₁ : x₁ ∈ (Ω : Set (Euc (Fin 2))) := by change p x₁ ≠ 0; simp [x₁, hp_e₀, hδpos.ne']
  have hx₂ : x₂ ∈ (Ω : Set (Euc (Fin 2))) := by change p x₂ ≠ 0; simp [x₂, hp_e₀, hδpos.ne']
  have hφ₁ : φ x₁ = 1 := ite_eq_left (by simp [x₁, hp_e₀, hδpos])
  have hφ₂ : φ x₂ = -1 := ite_eq_right (by simp [x₂, hp_e₀, hδpos.le])
  have hdist_x : dist x₁ x₂ = 2 * δ := by
    rw [dist_eq_norm,
      show x₁ - x₂ = (2 * δ) • e₀ by simp [x₁, x₂, two_mul, add_smul, sub_eq_add_neg],
      norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hlip := hK.dist_le_mul x₁ hx₁ x₂ hx₂
  rw [hφ₁, hφ₂, Real.dist_eq, show |(1 : ℝ) - -1| = 2 by norm_num, hdist_x] at hlip
  have hlt : (K : ℝ) * (2 * δ) < 2 := by
    have hdenom : 0 < (K : ℝ) + 2 := by positivity
    dsimp [δ]
    rw [show (K : ℝ) * (2 * (1 / ((K : ℝ) + 2))) = (2 * (K : ℝ)) / ((K : ℝ) + 2) by ring,
      div_lt_iff₀ hdenom]
    linarith [NNReal.coe_nonneg K]
  exact hlt.not_ge hlip

end BoundedLipschitz

/-! ### 4. Measure concentration and support -/

section MeasureConcentration

variable {X : Type*} [MeasurableSpace X]

/-- A nonnegative measure `μ` is concentrated on `E` if `μ Eᶜ = 0`. -/
def IsMeasureConcentratedOn (μ : Measure X) (E : Set X) : Prop := μ Eᶜ = 0

/-- Definitional equality for `IsMeasureConcentratedOn`. -/
theorem isMeasureConcentratedOn_def (μ : Measure X) (E : Set X) :
    IsMeasureConcentratedOn μ E = (μ Eᶜ = 0) := (rfl)

@[grind =] theorem isMeasureConcentratedOn_iff {μ : Measure X} {E : Set X} :
    IsMeasureConcentratedOn μ E ↔ μ Eᶜ = 0 := Iff.rfl

@[simp] theorem isMeasureConcentratedOn_univ (μ : Measure X) :
    IsMeasureConcentratedOn μ (Set.univ : Set X) := by simp [isMeasureConcentratedOn_iff]

@[simp] theorem isMeasureConcentratedOn_zero (E : Set X) :
    IsMeasureConcentratedOn (0 : Measure X) E := by simp [isMeasureConcentratedOn_iff]

/-- Enlarging the carrier set preserves `IsMeasureConcentratedOn`. -/
theorem IsMeasureConcentratedOn.mono {μ : Measure X} {E F : Set X}
    (h : IsMeasureConcentratedOn μ E) (hEF : E ⊆ F) : IsMeasureConcentratedOn μ F :=
  measure_mono_null (Set.compl_subset_compl.mpr hEF) h

/-- Binary intersections preserve `IsMeasureConcentratedOn`. -/
theorem IsMeasureConcentratedOn.inter {μ : Measure X} {E₁ E₂ : Set X}
    (h₁ : IsMeasureConcentratedOn μ E₁) (h₂ : IsMeasureConcentratedOn μ E₂) :
    IsMeasureConcentratedOn μ (E₁ ∩ E₂) := by
  rw [isMeasureConcentratedOn_iff, Set.compl_inter]; exact measure_union_null h₁ h₂

/-- Sums of measures concentrated on `E` remain concentrated on `E`. -/
theorem IsMeasureConcentratedOn.add {μ ν : Measure X} {E : Set X}
    (hμ : IsMeasureConcentratedOn μ E) (hν : IsMeasureConcentratedOn ν E) :
    IsMeasureConcentratedOn (μ + ν) E := by
  rw [isMeasureConcentratedOn_iff] at hμ hν ⊢; simp [hμ, hν]

/-- Scalar multiples of a measure concentrated on `E` remain concentrated on `E`. -/
theorem IsMeasureConcentratedOn.smul {μ : Measure X} {E : Set X}
    (hμ : IsMeasureConcentratedOn μ E) (c : ℝ≥0∞) : IsMeasureConcentratedOn (c • μ) E := by
  rw [isMeasureConcentratedOn_iff] at hμ ⊢; simp [hμ]

/-- Restricting a measure to a measurable set `E` concentrates it on `E`. -/
theorem isMeasureConcentratedOn_restrict_self (μ : Measure X) {E : Set X} (hE : MeasurableSet E) :
    IsMeasureConcentratedOn (μ.restrict E) E := by
  rw [isMeasureConcentratedOn_iff, Measure.restrict_apply hE.compl, Set.compl_inter_self,
    measure_empty]

/-- Restricting a measure concentrated on `E` to `F` keeps it concentrated on `E`. -/
theorem IsMeasureConcentratedOn.restrict {μ : Measure X} {E : Set X}
    (hμ : IsMeasureConcentratedOn μ E) (F : Set X) : IsMeasureConcentratedOn (μ.restrict F) E := by
  rw [isMeasureConcentratedOn_iff] at hμ ⊢
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ := μ) (s := F) Eᶜ).trans_eq hμ)

/-- For a measurable set `E`, `μ` is concentrated on `E` if and only if `μ.restrict E = μ`. -/
theorem isMeasureConcentratedOn_iff_restrict_eq_self {μ : Measure X} {E : Set X}
    (hE : MeasurableSet E) : IsMeasureConcentratedOn μ E ↔ μ.restrict E = μ := by
  refine ⟨fun h ↦ Measure.restrict_eq_self_of_ae_mem ?_, fun h ↦ ?_⟩
  · rw [ae_iff]; exact h
  · rw [← h]; exact isMeasureConcentratedOn_restrict_self μ hE

end MeasureConcentration

section MeasureSupport

/-- The support of `μ` is the intersection of all closed sets on which `μ` is concentrated. -/
theorem support_eq_sInter_isClosed_isMeasureConcentratedOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    Measure.support μ = ⋂₀ {E : Set X | IsClosed E ∧ IsMeasureConcentratedOn μ E} := by
  simpa only [isMeasureConcentratedOn_iff] using Measure.support_eq_sInter (μ := μ)

/-- In a hereditarily Lindelöf space, every measure is concentrated on its support. -/
theorem isMeasureConcentratedOn_support {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] (μ : Measure X) :
    IsMeasureConcentratedOn μ (Measure.support μ) := Measure.measure_compl_support (μ := μ)

/-- On a pseudo-metric space, `(Measure.support μ)ᶜ` is the set of points with a null open ball. -/
theorem compl_support_eq_setOf_exists_ball_measure_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    (Measure.support μ)ᶜ = {x : X | ∃ r > (0 : ℝ), μ (Metric.ball x r) = 0} := by
  ext x; simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq] using
    Metric.nhds_basis_ball.notMem_measureSupport (μ := μ) (x := x)
end MeasureSupport

section VectorMeasureConcentration

variable {X M : Type*} [MeasurableSpace X] [TopologicalSpace M] [ENormedAddCommMonoid M] [T2Space M]

/-- A vector-valued measure `v` is concentrated on `E` if its total variation vanishes on `Eᶜ`. -/
def IsConcentratedOn (v : VectorMeasure X M) (E : Set X) : Prop := v.variation Eᶜ = 0

/-- Definitional equality for `IsConcentratedOn`. -/
theorem isConcentratedOn_def (v : VectorMeasure X M) (E : Set X) :
    IsConcentratedOn v E = (v.variation Eᶜ = 0) := (rfl)

@[grind =] theorem isConcentratedOn_iff {v : VectorMeasure X M} {E : Set X} :
    IsConcentratedOn v E ↔ v.variation Eᶜ = 0 := Iff.rfl

/-- `v` is concentrated on `E` if and only if `v.variation` is concentrated on `E`. -/
theorem isConcentratedOn_iff_isMeasureConcentratedOn_variation {v : VectorMeasure X M}
    {E : Set X} : IsConcentratedOn v E ↔ IsMeasureConcentratedOn v.variation E := Iff.rfl

@[simp] theorem isConcentratedOn_univ (v : VectorMeasure X M) :
    IsConcentratedOn v (Set.univ : Set X) := by simp [isConcentratedOn_iff]

@[simp] theorem isConcentratedOn_zero (E : Set X) :
    IsConcentratedOn (0 : VectorMeasure X M) E := by simp [isConcentratedOn_iff]

/-- Enlarging the carrier set preserves `IsConcentratedOn`. -/
theorem IsConcentratedOn.mono {v : VectorMeasure X M} {E F : Set X}
    (h : IsConcentratedOn v E) (hEF : E ⊆ F) : IsConcentratedOn v F :=
  IsMeasureConcentratedOn.mono h hEF

/-- Binary intersections preserve `IsConcentratedOn`. -/
theorem IsConcentratedOn.inter {v : VectorMeasure X M} {E₁ E₂ : Set X}
    (h₁ : IsConcentratedOn v E₁) (h₂ : IsConcentratedOn v E₂) :
    IsConcentratedOn v (E₁ ∩ E₂) :=
  IsMeasureConcentratedOn.inter h₁ h₂

/-- Sums of vector measures concentrated on `E` remain concentrated on `E`. -/
theorem IsConcentratedOn.add [ContinuousAdd M] {v w : VectorMeasure X M} {E : Set X}
    (hv : IsConcentratedOn v E) (hw : IsConcentratedOn w E) : IsConcentratedOn (v + w) E := by
  rw [isConcentratedOn_iff] at hv hw ⊢
  exact nonpos_iff_eq_zero.mp
    (((VectorMeasure.variation_add_le (μ := v) (ν := w)) Eᶜ).trans_eq (by simp [hv, hw]))

/-- Restricting a vector measure to a measurable set `E` concentrates it on `E`. -/
theorem isConcentratedOn_restrict_self (v : VectorMeasure X M) {E : Set X} (hE : MeasurableSet E) :
    IsConcentratedOn (v.restrict E) E := by
  rw [isConcentratedOn_iff, VectorMeasure.variation_restrict hE]
  exact isMeasureConcentratedOn_restrict_self v.variation hE

/-- Restricting a vector measure concentrated on `E` to `F` keeps it concentrated on `E`. -/
theorem IsConcentratedOn.restrict {v : VectorMeasure X M} {E : Set X}
    (hv : IsConcentratedOn v E) (F : Set X) : IsConcentratedOn (v.restrict F) E := by
  have hv' : (v.variation.restrict F) Eᶜ = 0 := IsMeasureConcentratedOn.restrict hv F
  rw [isConcentratedOn_iff]
  exact nonpos_iff_eq_zero.mp
    (((VectorMeasure.variation_restrict_le (μ := v) (s := F)) Eᶜ).trans_eq hv')

end VectorMeasureConcentration

section VectorMeasureConcentrationNormed

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]

@[simp, grind =]
theorem isConcentratedOn_neg_iff {v : VectorMeasure X V} {E : Set X} :
    IsConcentratedOn (-v) E ↔ IsConcentratedOn v E := by simp [isConcentratedOn_iff]

/-- Negation preserves `IsConcentratedOn`. -/
theorem IsConcentratedOn.neg {v : VectorMeasure X V} {E : Set X} (hv : IsConcentratedOn v E) :
    IsConcentratedOn (-v) E := isConcentratedOn_neg_iff.mpr hv

/-- Differences of vector measures concentrated on `E` remain concentrated on `E`. -/
theorem IsConcentratedOn.sub {v w : VectorMeasure X V} {E : Set X}
    (hv : IsConcentratedOn v E) (hw : IsConcentratedOn w E) : IsConcentratedOn (v - w) E := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg

/-- Scalar multiplication preserves `IsConcentratedOn`. -/
theorem IsConcentratedOn.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    {v : VectorMeasure X V} {E : Set X} (hv : IsConcentratedOn v E) (c : 𝕜) :
    IsConcentratedOn (c • v) E := by
  rw [isConcentratedOn_iff] at hv ⊢; rw [VectorMeasure.variation_smul]; simp [hv]

/-- The complement of `Measure.support v.variation` consists of points with a `|v|`-null ball. -/
theorem compl_support_variation_eq_setOf_exists_ball_eq_zero {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (v : VectorMeasure Y V) :
    (Measure.support v.variation)ᶜ = {x : Y | ∃ r > (0 : ℝ), v.variation (Metric.ball x r) = 0} :=
  compl_support_eq_setOf_exists_ball_measure_zero v.variation

/-- For a signed measure `s`, `IsConcentratedOn s E` is equivalent to `s.totalVariation Eᶜ = 0`. -/
theorem isConcentratedOn_signedMeasure_iff_totalVariation {s : SignedMeasure X} {E : Set X} :
    IsConcentratedOn s E ↔ s.totalVariation Eᶜ = 0 := by
  rw [isConcentratedOn_iff, SignedMeasure.totalVariation_eq_variation]

/-- A signed measure is concentrated on `E` iff both Jordan parts are concentrated on `E`. -/
theorem isConcentratedOn_signedMeasure_iff_jordanParts {s : SignedMeasure X} {E : Set X} :
    IsConcentratedOn s E ↔ IsMeasureConcentratedOn s.toJordanDecomposition.posPart E ∧
      IsMeasureConcentratedOn s.toJordanDecomposition.negPart E := by
  rw [isConcentratedOn_signedMeasure_iff_totalVariation, SignedMeasure.totalVariation,
    add_apply, add_eq_zero, isMeasureConcentratedOn_iff, isMeasureConcentratedOn_iff]

@[simp, grind =]
theorem isConcentratedOn_toSignedMeasure_iff {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} :
    IsConcentratedOn μ.toSignedMeasure E ↔ IsMeasureConcentratedOn μ E := by
  simp [isConcentratedOn_iff, isMeasureConcentratedOn_iff]
end VectorMeasureConcentrationNormed

/-! ### 5. Open-ball Lebesgue–Besicovitch differentiation and density of the singular part -/

section LebesgueBesicovitch

variable {n : ℕ}

/-- Upper `μ`-density $D_\mu^+\lambda(x) = \limsup_{r \to 0^+} \frac{\lambda(B_r(x))}{\mu(B_r(x))}$
evaluated over open Euclidean balls. -/
noncomputable def upperMeasureDensity (μ lam : Measure (Euc (Fin n))) (x : Euc (Fin n)) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0)

/-- Lower `μ`-density $D_\mu^-\lambda(x) = \liminf_{r \to 0^+} \frac{\lambda(B_r(x))}{\mu(B_r(x))}$
evaluated over open Euclidean balls. -/
noncomputable def lowerMeasureDensity (μ lam : Measure (Euc (Fin n))) (x : Euc (Fin n)) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0)

/-- The `μ`-density $D_\mu\lambda(x)$ on $\mathrm{spt}(\mu)$ where
$D_\mu^+\lambda(x) = D_\mu^-\lambda(x)$ (and `0` elsewhere). -/
noncomputable def measureDensity (μ lam : Measure (Euc (Fin n))) (x : Euc (Fin n)) : ℝ≥0∞ := by
  classical
  exact if x ∈ Measure.support μ ∧ upperMeasureDensity μ lam x = lowerMeasureDensity μ lam x then
    upperMeasureDensity μ lam x
  else 0

/-- The singular part $\lambda_{\mathrm{sing}} = \lambda \mathbin{\llcorner} Y$ where
$Y = \mathrm{spt}(\mu)^{\mathrm{c}} \cup \{x \in \mathrm{spt}(\mu) : D_\mu^+\lambda(x)=\infty\}$. -/
noncomputable def singularMeasurePart (μ lam : Measure (Euc (Fin n))) : Measure (Euc (Fin n)) :=
  lam.restrict ((Measure.support μ)ᶜ ∪ {x ∈ Measure.support μ | upperMeasureDensity μ lam x = ⊤})

/-- If `lam` is a finite measure, then `singularMeasurePart μ lam` is finite. -/
instance isFiniteMeasure_singularMeasurePart (μ lam : Measure (Euc (Fin n)))
    [IsFiniteMeasure lam] : IsFiniteMeasure (singularMeasurePart μ lam) :=
  isFiniteMeasure_of_le _ Measure.restrict_le_self

/-- Definitional equality for `upperMeasureDensity`. -/
theorem upperMeasureDensity_def (μ lam : Measure (Euc (Fin n))) (x : Euc (Fin n)) :
    upperMeasureDensity μ lam x =
      Filter.limsup (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) := (rfl)

/-- Definitional equality for `lowerMeasureDensity`. -/
theorem lowerMeasureDensity_def (μ lam : Measure (Euc (Fin n))) (x : Euc (Fin n)) :
    lowerMeasureDensity μ lam x =
      Filter.liminf (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) := (rfl)

/-- Definitional equality for `singularMeasurePart`. -/
theorem singularMeasurePart_def (μ lam : Measure (Euc (Fin n))) :
    singularMeasurePart μ lam =
      lam.restrict
        ((Measure.support μ)ᶜ ∪ {x ∈ Measure.support μ | upperMeasureDensity μ lam x = ⊤}) := (rfl)

/-- When `x ∈ Measure.support μ` and `upperMeasureDensity μ lam x = lowerMeasureDensity μ lam x`,
`measureDensity μ lam x` equals that common value. -/
theorem measureDensity_of_eq {μ lam : Measure (Euc (Fin n))} {x : Euc (Fin n)}
    (hx : x ∈ Measure.support μ) (heq : upperMeasureDensity μ lam x = lowerMeasureDensity μ lam x) :
    measureDensity μ lam x = upperMeasureDensity μ lam x := by
  classical
  change (if x ∈ Measure.support μ ∧ upperMeasureDensity μ lam x = lowerMeasureDensity μ lam x then
      upperMeasureDensity μ lam x else 0) = upperMeasureDensity μ lam x
  exact ite_eq_left ⟨hx, heq⟩

private lemma iUnion_closedBall_mul_one_sub_eq_ball (x : Euc (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⋃ k : ℕ, Metric.closedBall x (r * (1 - 1 / ((k : ℝ) + 2)))) = Metric.ball x r := by
  refine Subset.antisymm (Set.iUnion_subset fun k ↦ Metric.closedBall_subset_ball ?_) ?_
  · have hpos : 0 < r * (1 / ((k : ℝ) + 2)) := by positivity
    linarith
  · intro y hy
    have hgap : 0 < 1 - dist y x / r := sub_pos.mpr ((div_lt_one hr).mpr (Metric.mem_ball.mp hy))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
    refine Set.mem_iUnion.mpr ⟨k, Metric.mem_closedBall.mpr ?_⟩
    have hk' : 1 / ((k : ℝ) + 2) < 1 - dist y x / r := lt_trans (by gcongr; linarith) hk
    have hmul := mul_lt_mul_of_pos_left hk' hr
    have hmul_eq : r * (1 - dist y x / r) = r - dist y x := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
    linarith

private lemma monotone_closedBall_mul_one_sub (x : Euc (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (fun k : ℕ ↦ Metric.closedBall x (r * (1 - 1 / ((k : ℝ) + 2)))) := by
  intro i j hij
  apply Metric.closedBall_subset_closedBall
  have hij' : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hij') 1) hr

private lemma tendsto_measure_ball_div_of_tendsto_closedBall {μ lam : Measure (Euc (Fin n))}
    [IsLocallyFiniteMeasure μ] {x : Euc (Fin n)} {L : ℝ≥0∞} (hx : x ∈ Measure.support μ)
    (h : Tendsto (fun s : ℝ ↦ lam (Metric.closedBall x s) / μ (Metric.closedBall x s))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨U₀, hU₀_nhds, hμU₀⟩ := μ.finiteAt_nhds x
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀_nhds
  refine (closed_nhds_basis L).tendsto_right_iff.mpr fun V ⟨hV_nhds, hV_closed⟩ ↦ ?_
  obtain ⟨W, hW_open, h0W, hWV⟩ := mem_nhdsWithin.mp (h hV_nhds)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀_pos hδ_pos)] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_lt_r₀ : r < r₀ := hr.2.trans_le (min_le_left _ _)
  have hr_lt_δ : r < δ := hr.2.trans_le (min_le_right _ _)
  let s : ℕ → ℝ := fun k ↦ r * (1 - 1 / ((k : ℝ) + 2))
  have hs_mem : ∀ k : ℕ, s k ∈ Set.Ioo 0 r := fun k ↦ by
    have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hk_lt : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact ⟨mul_pos hr_pos (by linarith), mul_lt_of_lt_one_right hr_pos hk_lt⟩
  have hlam_lim :
      Tendsto (fun k ↦ lam (Metric.closedBall x (s k))) atTop (𝓝 (lam (Metric.ball x r))) := by
    rw [← iUnion_closedBall_mul_one_sub_eq_ball x hr_pos]
    exact tendsto_measure_iUnion_atTop (monotone_closedBall_mul_one_sub x hr_pos.le)
  have hμ_lim :
      Tendsto (fun k ↦ μ (Metric.closedBall x (s k))) atTop (𝓝 (μ (Metric.ball x r))) := by
    rw [← iUnion_closedBall_mul_one_sub_eq_ball x hr_pos]
    exact tendsto_measure_iUnion_atTop (monotone_closedBall_mul_one_sub x hr_pos.le)
  have hμ_pos : 0 < μ (Metric.ball x r) :=
    (Metric.nhds_basis_ball.mem_measureSupport.mp hx) r hr_pos
  have hμ_lt_top : μ (Metric.ball x r) < ⊤ :=
    (measure_mono ((Metric.ball_subset_ball hr_lt_r₀.le).trans hr₀_sub)).trans_lt hμU₀
  have hdiv_lim :
      Tendsto (fun k ↦ lam (Metric.closedBall x (s k)) / μ (Metric.closedBall x (s k)))
        atTop (𝓝 (lam (Metric.ball x r) / μ (Metric.ball x r))) :=
    ENNReal.Tendsto.div hlam_lim (Or.inr hμ_pos.ne') hμ_lim (Or.inl hμ_lt_top.ne)
  refine hV_closed.mem_of_tendsto hdiv_lim (Filter.Eventually.of_forall fun k ↦ hWV ⟨?_, ?_⟩)
  · apply hδ_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (hs_mem k).1]
    exact (hs_mem k).2.trans hr_lt_δ
  · exact (hs_mem k).1

/-- **Open-ball Lebesgue–Besicovitch differentiation**: for locally finite Borel measures `μ` and
`lam` on `ℝ^n`, the ratio `lam (Metric.ball x r) / μ (Metric.ball x r)` converges to
`lam.rnDeriv μ x` as `r → 0+` for `μ`-almost every `x`. -/
theorem ae_tendsto_measure_ball_div_rnDeriv (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r))
      (𝓝[>] 0) (𝓝 (lam.rnDeriv μ x)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv lam μ, Measure.support_mem_ae (μ := μ)]
    with x htend hx
  exact tendsto_measure_ball_div_of_tendsto_closedBall hx htend

/-- For `μ`-almost every `x`, the lower and upper `μ`-densities of `lam` coincide. -/
theorem ae_lowerMeasureDensity_eq_upperMeasureDensity (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂μ, lowerMeasureDensity μ lam x = upperMeasureDensity μ lam x := by
  filter_upwards [ae_tendsto_measure_ball_div_rnDeriv μ lam] with x htend
  rw [lowerMeasureDensity_def, upperMeasureDensity_def, htend.liminf_eq, htend.limsup_eq]

/-- For `μ`-almost every `x`, the upper `μ`-density $D_\mu^+\lambda(x)$ is finite. -/
theorem ae_upperMeasureDensity_lt_top (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂μ, upperMeasureDensity μ lam x < ⊤ := by
  filter_upwards [ae_tendsto_measure_ball_div_rnDeriv μ lam, Measure.rnDeriv_lt_top lam μ]
    with x htend hlt
  rwa [upperMeasureDensity_def, htend.limsup_eq]

/-- The open-ball density `measureDensity μ lam` agrees `μ`-a.e. with `lam.rnDeriv μ`. -/
theorem measureDensity_ae_eq_rnDeriv (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    measureDensity μ lam =ᵐ[μ] lam.rnDeriv μ := by
  filter_upwards [ae_tendsto_measure_ball_div_rnDeriv μ lam, Measure.support_mem_ae (μ := μ)]
    with x htend hx
  have hup : upperMeasureDensity μ lam x = lam.rnDeriv μ x := htend.limsup_eq
  have hlow : lowerMeasureDensity μ lam x = lam.rnDeriv μ x := htend.liminf_eq
  rw [measureDensity_of_eq hx (hup.trans hlow.symm), hup]

/-- The density `measureDensity μ lam` is `μ`-almost everywhere measurable. -/
theorem aemeasurable_measureDensity (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    AEMeasurable (measureDensity μ lam) μ :=
  (Measure.measurable_rnDeriv lam μ).aemeasurable.congr (measureDensity_ae_eq_rnDeriv μ lam).symm

/-- The real-valued density `x ↦ (measureDensity μ lam x).toReal` is locally `μ`-integrable. -/
theorem locallyIntegrable_toReal_measureDensity (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    LocallyIntegrable (fun x ↦ (measureDensity μ lam x).toReal) μ := by
  have hrn : LocallyIntegrable (fun x ↦ (lam.rnDeriv μ x).toReal) μ := fun x ↦ by
    obtain ⟨U, hU_nhds, hlamU⟩ := lam.finiteAt_nhds x
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr_pos,
      (Measure.measurable_rnDeriv lam μ).ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top ?_⟩
    rw [← withDensity_apply _ measurableSet_ball]
    exact (((Measure.withDensity_rnDeriv_le lam μ) (Metric.ball x r)).trans_lt
      ((measure_mono hr_sub).trans_lt hlamU)).ne
  exact hrn.congr ((measureDensity_ae_eq_rnDeriv μ lam).symm.fun_comp ENNReal.toReal)

/-- The singular concentration set
$Y = \mathrm{spt}(\mu)^{\mathrm{c}} \cup \{x \in \mathrm{spt}(\mu) : D_\mu^+\lambda(x) = \infty\}$
has `μ`-measure zero. -/
theorem measure_singularSet_eq_zero (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    μ ((Measure.support μ)ᶜ ∪ {x ∈ Measure.support μ | upperMeasureDensity μ lam x = ⊤}) = 0 := by
  refine measure_union_null (Measure.measure_compl_support (μ := μ)) ?_
  have hae : ∀ᵐ x ∂μ, x ∉ {x ∈ Measure.support μ | upperMeasureDensity μ lam x = ⊤} := by
    filter_upwards [ae_upperMeasureDensity_lt_top μ lam] with x hlt hx; exact hlt.ne hx.2
  simpa [ae_iff] using hae

/-- The density-defined `singularMeasurePart μ lam` coincides with `lam.singularPart μ`. -/
theorem singularMeasurePart_eq_singularPart (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    singularMeasurePart μ lam = lam.singularPart μ := by
  let Y : Set (Euc (Fin n)) :=
    (Measure.support μ)ᶜ ∪ {x ∈ Measure.support μ | upperMeasureDensity μ lam x = ⊤}
  let ν : Measure (Euc (Fin n)) := lam.singularPart μ
  let _ : IsLocallyFiniteMeasure ν :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le lam μ)
  have hac_zero : (μ.withDensity (lam.rnDeriv μ)).restrict Y = 0 :=
    Measure.restrict_eq_zero.mpr
      (withDensity_absolutelyContinuous μ (lam.rnDeriv μ) (measure_singularSet_eq_zero μ lam))
  have hμν_rn : μ.rnDeriv ν =ᵐ[ν] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular (Measure.mutuallySingular_singularPart lam μ).symm
      Measure.AbsolutelyContinuous.rfl
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Y := by
    filter_upwards [ae_tendsto_measure_ball_div_rnDeriv ν μ, hμν_rn,
      Measure.support_mem_ae (μ := ν)] with x htend hzero hxν
    rw [hzero, Pi.zero_apply] at htend
    by_cases hxμ : x ∈ Measure.support μ
    · refine Or.inr ⟨hxμ, ?_⟩
      suffices htop :
          Tendsto (fun r : ℝ ↦ lam (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) (𝓝 ⊤) by
        rw [upperMeasureDensity_def, htop.limsup_eq]
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      obtain ⟨U₀, hU₀_nhds, hμU₀⟩ := μ.finiteAt_nhds x
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀_nhds
      have hpos_inv : (0 : ℝ≥0∞) < ((M + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr ENNReal.coe_ne_top
      filter_upwards [htend.eventually (Iio_mem_nhds hpos_inv), Ioo_mem_nhdsGT hr₀_pos]
        with r hr_lt hr_r₀
      have hμ_lt_top : μ (Metric.ball x r) < ⊤ :=
        (measure_mono ((Metric.ball_subset_ball hr_r₀.2.le).trans hr₀_sub)).trans_lt hμU₀
      have hν_pos : 0 < ν (Metric.ball x r) :=
        (Metric.nhds_basis_ball.mem_measureSupport.mp hxν) r hr_r₀.1
      have hν_le_lam : ν (Metric.ball x r) ≤ lam (Metric.ball x r) :=
        Measure.singularPart_le lam μ (Metric.ball x r)
      rcases eq_or_ne (ν (Metric.ball x r)) ⊤ with hν_top | hν_ne_top
      · have hlam_top : lam (Metric.ball x r) = ⊤ := top_unique (hν_top ▸ hν_le_lam)
        rw [hlam_top, ENNReal.top_div_of_ne_top hμ_lt_top.ne]; exact ENNReal.coe_lt_top
      · rw [ENNReal.div_lt_iff (Or.inl hν_pos.ne') (Or.inl hν_ne_top)] at hr_lt
        have hM1_ne_zero : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
        have hmul_lt : ((M + 1 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) < ν (Metric.ball x r) := by
          have h1 := ENNReal.mul_lt_mul_left hM1_ne_zero ENNReal.coe_ne_top hr_lt
          rwa [mul_comm (μ _), mul_right_comm,
            ENNReal.inv_mul_cancel hM1_ne_zero ENNReal.coe_ne_top, one_mul] at h1
        have hμ_pos : 0 < μ (Metric.ball x r) :=
          (Metric.nhds_basis_ball.mem_measureSupport.mp hxμ) r hr_r₀.1
        have hle_div : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ lam (Metric.ball x r) / μ (Metric.ball x r) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hμ_pos.ne') (Or.inl hμ_lt_top.ne)]
          exact hmul_lt.le.trans hν_le_lam
        exact (show (M : ℝ≥0∞) < ((M + 1 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast lt_add_one M).trans_le
          hle_div
    · exact Or.inl hxμ
  calc
    singularMeasurePart μ lam = (ν + μ.withDensity (lam.rnDeriv μ)).restrict Y := by
      rw [singularMeasurePart_def, ← lam.haveLebesgueDecomposition_add μ]
    _ = ν.restrict Y + (μ.withDensity (lam.rnDeriv μ)).restrict Y := Measure.restrict_add _ _ Y
    _ = ν := by rw [Measure.restrict_eq_self_of_ae_mem hν_ae, hac_zero, add_zero]

/-- **Lebesgue–Besicovitch decomposition**:
$\lambda = (D_\mu\lambda)\,\mu + \lambda_{\mathrm{sing}}$ for locally finite Borel measures $\mu$
and $\lambda$ on $\mathbb{R}^n$. -/
theorem measure_eq_withDensity_measureDensity_add_singularMeasurePart
    (μ lam : Measure (Euc (Fin n))) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    lam = μ.withDensity (measureDensity μ lam) + singularMeasurePart μ lam := by
  rw [withDensity_congr_ae (measureDensity_ae_eq_rnDeriv μ lam),
    singularMeasurePart_eq_singularPart μ lam, lam.rnDeriv_add_singularPart μ]

/-- The `μ`-density of the singular part $\lambda_{\mathrm{sing}}$ vanishes `μ`-almost everywhere:
$D_\mu\lambda_{\mathrm{sing}}(x) = 0$ for `μ`-a.e. $x \in \mathbb{R}^n$. -/
theorem measureDensity_singularMeasurePart_ae_eq_zero (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂μ, measureDensity μ (singularMeasurePart μ lam) x = 0 := by
  rw [singularMeasurePart_eq_singularPart μ lam]
  let _ : IsLocallyFiniteMeasure (lam.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le lam μ)
  filter_upwards [measureDensity_ae_eq_rnDeriv μ (lam.singularPart μ),
    Measure.rnDeriv_singularPart lam μ] with x hx hrn
  rw [hx, hrn, Pi.zero_apply]

/-- Open-ball differentiation of the singular part:
$\frac{\lambda_{\mathrm{sing}}(B_r(x))}{\mu(B_r(x))} \to 0$ as $r \to 0^+$ for `μ`-almost every
$x \in \mathbb{R}^n$. -/
theorem ae_tendsto_singularMeasurePart_ball_div_zero (μ lam : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ ↦ singularMeasurePart μ lam (Metric.ball x r) / μ (Metric.ball x r))
      (𝓝[>] 0) (𝓝 0) := by
  rw [singularMeasurePart_eq_singularPart μ lam]
  let _ : IsLocallyFiniteMeasure (lam.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le lam μ)
  filter_upwards [ae_tendsto_measure_ball_div_rnDeriv μ (lam.singularPart μ),
    Measure.rnDeriv_singularPart lam μ] with x htend hrn
  simpa only [hrn, Pi.zero_apply] using htend

/-! #### Signed and vector-valued measure extensions -/

/-- The `μ`-density of a signed measure `s` on `ℝ^n`, defined via its Jordan decomposition
$D_\mu s = D_\mu s^+ - D_\mu s^-$. -/
noncomputable def signedMeasureDensity (μ : Measure (Euc (Fin n)))
    (s : SignedMeasure (Euc (Fin n))) (x : Euc (Fin n)) : ℝ :=
  (measureDensity μ s.toJordanDecomposition.posPart x).toReal -
    (measureDensity μ s.toJordanDecomposition.negPart x).toReal

/-- The singular part of a signed measure `s` with respect to `μ`, defined via the singular parts
of its Jordan components. -/
noncomputable def signedSingularMeasurePart (μ : Measure (Euc (Fin n)))
    (s : SignedMeasure (Euc (Fin n))) : SignedMeasure (Euc (Fin n)) :=
  (singularMeasurePart μ s.toJordanDecomposition.posPart).toSignedMeasure -
    (singularMeasurePart μ s.toJordanDecomposition.negPart).toSignedMeasure

/-- Definitional equality for `signedMeasureDensity`. -/
theorem signedMeasureDensity_def (μ : Measure (Euc (Fin n)))
    (s : SignedMeasure (Euc (Fin n))) (x : Euc (Fin n)) :
    signedMeasureDensity μ s x =
      (measureDensity μ s.toJordanDecomposition.posPart x).toReal -
        (measureDensity μ s.toJordanDecomposition.negPart x).toReal := (rfl)

/-- For a locally finite measure `μ`, `signedMeasureDensity μ s` agrees `μ`-a.e. with
`SignedMeasure.rnDeriv s μ`. -/
theorem signedMeasureDensity_ae_eq_rnDeriv (μ : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] (s : SignedMeasure (Euc (Fin n))) :
    signedMeasureDensity μ s =ᵐ[μ] s.rnDeriv μ := by
  filter_upwards [measureDensity_ae_eq_rnDeriv μ s.toJordanDecomposition.posPart,
    measureDensity_ae_eq_rnDeriv μ s.toJordanDecomposition.negPart] with x hpos hneg
  rw [signedMeasureDensity_def, SignedMeasure.rnDeriv_def, hpos, hneg]

/-- For a locally finite measure `μ`, `signedSingularMeasurePart μ s` equals `s.singularPart μ`. -/
theorem signedSingularMeasurePart_eq_singularPart (μ : Measure (Euc (Fin n)))
    [IsLocallyFiniteMeasure μ] (s : SignedMeasure (Euc (Fin n))) :
    signedSingularMeasurePart μ s = s.singularPart μ := by
  ext A hA
  change ((singularMeasurePart μ s.toJordanDecomposition.posPart).toSignedMeasure -
      (singularMeasurePart μ s.toJordanDecomposition.negPart).toSignedMeasure) A =
    (s.singularPart μ) A
  rw [SignedMeasure.singularPart, Measure.toSignedMeasure_sub_apply hA,
    Measure.toSignedMeasure_sub_apply hA,
    singularMeasurePart_eq_singularPart μ s.toJordanDecomposition.posPart,
    singularMeasurePart_eq_singularPart μ s.toJordanDecomposition.negPart]

/-- **Lebesgue–Besicovitch decomposition for signed measures**:
$s = (D_\mu s)\,\mu + s_{\mathrm{sing}}$. -/
theorem signedMeasure_eq_withDensity_signedMeasureDensity_add_singular
    (μ : Measure (Euc (Fin n))) [IsLocallyFiniteMeasure μ] (s : SignedMeasure (Euc (Fin n))) :
    s = μ.withDensityᵥ (signedMeasureDensity μ s) + signedSingularMeasurePart μ s := by
  rw [WithDensityᵥEq.congr_ae (signedMeasureDensity_ae_eq_rnDeriv μ s),
    signedSingularMeasurePart_eq_singularPart μ s, add_comm,
    SignedMeasure.singularPart_add_withDensity_rnDeriv_eq μ s]

/-- For a signed measure `s` and locally finite `μ`, $D_\mu(s_{\mathrm{sing}}) = 0$ `μ`-almost
everywhere. -/
theorem signedMeasureDensity_signedSingularMeasurePart_ae_eq_zero
    (μ : Measure (Euc (Fin n))) [IsLocallyFiniteMeasure μ] (s : SignedMeasure (Euc (Fin n))) :
    ∀ᵐ x ∂μ, signedMeasureDensity μ (signedSingularMeasurePart μ s) x = 0 := by
  rw [signedSingularMeasurePart_eq_singularPart μ s]
  have hJD : (s.singularPart μ).toJordanDecomposition =
      ⟨s.toJordanDecomposition.posPart.singularPart μ,
        s.toJordanDecomposition.negPart.singularPart μ,
        SignedMeasure.singularPart_mutuallySingular s μ⟩ := by
    refine JordanDecomposition.toSignedMeasure_injective ?_
    rw [SignedMeasure.toSignedMeasure_toJordanDecomposition, SignedMeasure.singularPart,
      JordanDecomposition.toSignedMeasure]
  let _ : IsLocallyFiniteMeasure (s.toJordanDecomposition.posPart.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le _ _)
  let _ : IsLocallyFiniteMeasure (s.toJordanDecomposition.negPart.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le _ _)
  filter_upwards [measureDensity_ae_eq_rnDeriv μ (s.toJordanDecomposition.posPart.singularPart μ),
    Measure.rnDeriv_singularPart s.toJordanDecomposition.posPart μ,
    measureDensity_ae_eq_rnDeriv μ (s.toJordanDecomposition.negPart.singularPart μ),
    Measure.rnDeriv_singularPart s.toJordanDecomposition.negPart μ] with x hp1 hp2 hn1 hn2
  rw [signedMeasureDensity_def, hJD]; simp [hp1, hp2, hn1, hn2]

private lemma vectorMeasure_finset_sum_apply {X V ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] (s : Finset ι) (f : ι → VectorMeasure X V) (A : Set X) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma integrable_finset_sum_fun {X V ι : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} (s : Finset ι) {f : ι → X → V} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The `i`-th coordinate signed measure of an `ℝ^m`-valued vector measure. -/
noncomputable def coordSignedMeasure {X : Type*} [MeasurableSpace X] {m : ℕ}
    (v : VectorMeasure X (Euc (Fin m))) (i : Fin m) : SignedMeasure X :=
  v.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous

@[simp, grind =]
theorem coordSignedMeasure_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (v : VectorMeasure X (Euc (Fin m))) (i : Fin m) (A : Set X) :
    coordSignedMeasure v i A = (v A).ofLp i := (rfl)

/-- Every `ℝ^m`-valued vector measure automatically has finite total variation. -/
scoped instance isFiniteMeasure_variation_euclideanSpace {X : Type*} [MeasurableSpace X] {m : ℕ}
    (v : VectorMeasure X (Euc (Fin m))) : IsFiniteMeasure v.variation := by
  have hle : v.variation ≤ ∑ i : Fin m, (coordSignedMeasure v i).totalVariation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_
    have hdecomp : v E = ∑ i : Fin m, ((v E).ofLp i) • EuclideanSpace.single i (1 : ℝ) :=
      PiLp.ext fun j ↦ by simp [EuclideanSpace.single, Pi.single_apply]
    calc
      ‖v E‖ₑ = ENNReal.ofReal ‖v E‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑ i : Fin m, ‖coordSignedMeasure v i E‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            ‖v E‖ = ‖∑ i : Fin m, ((v E).ofLp i) • EuclideanSpace.single i (1 : ℝ)‖ := by
              rw [← hdecomp]
            _ ≤ ∑ i : Fin m, ‖((v E).ofLp i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
            _ = ∑ i : Fin m, ‖coordSignedMeasure v i E‖ := Finset.sum_congr rfl fun i _ ↦ by
              rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
                coordSignedMeasure_apply]
      _ = ∑ i : Fin m, ‖coordSignedMeasure v i E‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
          exact Finset.sum_congr rfl fun i _ ↦ ofReal_norm _
      _ ≤ ∑ i : Fin m, (coordSignedMeasure v i).totalVariation E :=
          Finset.sum_le_sum fun i _ ↦ (coordSignedMeasure v i).eNorm_le_totalVariation E
      _ = (∑ i : Fin m, (coordSignedMeasure v i).totalVariation) E := by simp
  exact isFiniteMeasure_of_le _ hle

/-- Componentwise `μ`-density $D_\mu v : \mathbb{R}^n \to \mathbb{R}^m$ of an $\mathbb{R}^m$-valued
vector measure `v`. -/
noncomputable def vectorMeasureDensity {m : ℕ} (μ : Measure (Euc (Fin n)))
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) (x : Euc (Fin n)) : Euc (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ signedMeasureDensity μ (coordSignedMeasure v i) x

/-- Componentwise singular part $v_{\mathrm{sing}}$ of an $\mathbb{R}^m$-valued vector measure `v`
with respect to `μ`. -/
noncomputable def vectorSingularMeasurePart {m : ℕ} (μ : Measure (Euc (Fin n)))
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) : VectorMeasure (Euc (Fin n)) (Euc (Fin m)) :=
  ∑ i : Fin m,
    (signedSingularMeasurePart μ (coordSignedMeasure v i)).mapRange
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))).toAddMonoidHom
      (ContinuousLinearMap.continuous _)

@[simp, grind =]
theorem vectorMeasureDensity_ofLp_apply {m : ℕ} (μ : Measure (Euc (Fin n)))
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) (x : Euc (Fin n)) (i : Fin m) :
    (vectorMeasureDensity μ v x).ofLp i = signedMeasureDensity μ (coordSignedMeasure v i) x :=
  (rfl)

@[simp, grind =]
theorem coordSignedMeasure_vectorSingularMeasurePart {m : ℕ} (μ : Measure (Euc (Fin n)))
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) (i : Fin m) :
    coordSignedMeasure (vectorSingularMeasurePart μ v) i =
      signedSingularMeasurePart μ (coordSignedMeasure v i) := by
  ext A _
  rw [coordSignedMeasure_apply, vectorSingularMeasurePart, vectorMeasure_finset_sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji; have hne : j ≠ i := hji; simp [EuclideanSpace.single, hne]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- **Lebesgue–Besicovitch decomposition for vector-valued measures**:
$v = (D_\mu v)\,\mu + v_{\mathrm{sing}}$. -/
theorem vectorMeasure_eq_withDensity_vectorMeasureDensity_add_singular {m : ℕ}
    (μ : Measure (Euc (Fin n))) [IsLocallyFiniteMeasure μ]
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) :
    v = μ.withDensityᵥ (vectorMeasureDensity μ v) + vectorSingularMeasurePart μ v := by
  have hint_coord : ∀ i : Fin m, Integrable (signedMeasureDensity μ (coordSignedMeasure v i)) μ :=
    fun i ↦ (SignedMeasure.integrable_rnDeriv _ μ).congr
      (signedMeasureDensity_ae_eq_rnDeriv μ (coordSignedMeasure v i)).symm
  have hint_vec : Integrable (vectorMeasureDensity μ v) μ := by
    have heq : vectorMeasureDensity μ v = fun x ↦ ∑ i : Fin m,
        (signedMeasureDensity μ (coordSignedMeasure v i) x) • EuclideanSpace.single i (1 : ℝ) := by
      ext x i; simp [EuclideanSpace.single, Pi.single_apply]
    rw [heq]; exact integrable_finset_sum_fun _ fun i _ ↦ (hint_coord i).smul_const _
  ext A hA i
  rw [add_apply, WithLp.ofLp_add, Pi.add_apply, MeasureTheory.withDensityᵥ_apply hint_vec hA]
  have hproj : (∫ x in A, vectorMeasureDensity μ v x ∂μ).ofLp i =
      ∫ x in A, signedMeasureDensity μ (coordSignedMeasure v i) x ∂μ := by
    simpa [EuclideanSpace.proj] using (ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i) (hint_vec.integrableOn (s := A))).symm
  rw [hproj, ← MeasureTheory.withDensityᵥ_apply (hint_coord i) hA]
  have hsing_i : (vectorSingularMeasurePart μ v A).ofLp i =
      signedSingularMeasurePart μ (coordSignedMeasure v i) A := by
    rw [← coordSignedMeasure_apply, coordSignedMeasure_vectorSingularMeasurePart]
  rw [hsing_i, ← add_apply,
    ← signedMeasure_eq_withDensity_signedMeasureDensity_add_singular μ (coordSignedMeasure v i),
    coordSignedMeasure_apply]

/-- For an `ℝ^m`-valued vector measure `v` and locally finite `μ`, $D_\mu(v_{\mathrm{sing}}) = 0$
`μ`-a.e. -/
theorem vectorMeasureDensity_vectorSingularMeasurePart_ae_eq_zero {m : ℕ}
    (μ : Measure (Euc (Fin n))) [IsLocallyFiniteMeasure μ]
    (v : VectorMeasure (Euc (Fin n)) (Euc (Fin m))) :
    ∀ᵐ x ∂μ, vectorMeasureDensity μ (vectorSingularMeasurePart μ v) x = 0 := by
  have hae : ∀ i : Fin m, ∀ᵐ x ∂μ,
      signedMeasureDensity μ (coordSignedMeasure (vectorSingularMeasurePart μ v) i) x = 0 :=
    fun i ↦ by
      rw [coordSignedMeasure_vectorSingularMeasurePart]
      exact signedMeasureDensity_signedSingularMeasurePart_ae_eq_zero μ (coordSignedMeasure v i)
  filter_upwards [ae_all_iff.mpr hae] with x hx; exact PiLp.ext fun i ↦ hx i
end LebesgueBesicovitch

/-! ### 6. Coincidence of measures on generating `π`-systems -/

section MeasureCoincidence

private lemma vectorMeasure_restrict_eq_of_piSystem {α M : Type*} [MeasurableSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {v w : VectorMeasure α M} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›) (heq : ∀ A ∈ 𝒜, v A = w A)
    {B : Set α} (hB : B ∈ 𝒜) : v.restrict B = w.restrict B := by
  have hmeas𝒜 : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hmeasB : MeasurableSet B := hmeas𝒜 B hB
  refine VectorMeasure.ext_of_generateFrom 𝒜 (fun A hA ↦ ?_) hgen.symm hpi ?_
  · rw [VectorMeasure.restrict_apply _ hmeasB (hmeas𝒜 A hA),
      VectorMeasure.restrict_apply _ hmeasB (hmeas𝒜 A hA)]
    rcases (A ∩ B).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · exact heq _ (hpi _ hA _ hB hne)
  · rw [VectorMeasure.restrict_apply _ hmeasB MeasurableSet.univ,
      VectorMeasure.restrict_apply _ hmeasB MeasurableSet.univ, Set.univ_inter]
    exact heq B hB

/-- Two nonnegative measures agreeing on a generating `π`-system `𝒜` that contains a countable
`μ`-finite exhausting sequence `B` are equal. -/
theorem measure_eq_of_eq_on_piSystem_exhausting {α : Type*} [MeasurableSpace α]
    {μ lam : Measure α} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜 ∧ μ (B k) ≠ ⊤) ∧ (⋃ k, B k) = Set.univ)
    (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam := by
  obtain ⟨B, hB, hU⟩ := hexh
  exact Measure.ext_of_generateFrom_of_iUnion 𝒜 B hgen.symm hpi hU (fun k ↦ (hB k).1)
    (fun k ↦ (hB k).2) heq

private lemma vectorMeasure_apply_inter_iUnion_eq {α M : Type*} [MeasurableSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {v w : VectorMeasure α M} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›) (heq : ∀ A ∈ 𝒜, v A = w A)
    {B : ℕ → Set α} (hB : ∀ k, B k ∈ 𝒜) {S : Set α} (hS : MeasurableSet S) :
    v (S ∩ ⋃ k, B k) = w (S ∩ ⋃ k, B k) := by
  have hmeasB : ∀ k, MeasurableSet (B k) := fun k ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom (hB k)
  let D : ℕ → Set α := disjointed B
  have hmeasD : ∀ k, MeasurableSet (S ∩ D k) :=
    fun k ↦ hS.inter (MeasurableSet.disjointed hmeasB k)
  have hdisjD : Pairwise (Disjoint on fun k ↦ S ∩ D k) :=
    (disjoint_disjointed B).mono fun _ _ hij ↦
      hij.mono Set.inter_subset_right Set.inter_subset_right
  have hunionD : (⋃ k, S ∩ D k) = S ∩ ⋃ k, B k := by rw [← Set.inter_iUnion, iUnion_disjointed]
  rw [← hunionD, v.of_disjoint_iUnion hmeasD hdisjD, w.of_disjoint_iUnion hmeasD hdisjD]
  refine tsum_congr fun k ↦ ?_
  have hsub : S ∩ D k ⊆ B k := Set.inter_subset_right.trans (disjointed_subset B k)
  have h1 : v.restrict (B k) (S ∩ D k) = w.restrict (B k) (S ∩ D k) := by
    rw [vectorMeasure_restrict_eq_of_piSystem hpi hgen heq (hB k)]
  rwa [VectorMeasure.restrict_eq_self _ (hmeasB k) (hmeasD k) hsub,
    VectorMeasure.restrict_eq_self _ (hmeasB k) (hmeasD k) hsub] at h1

/-- Two vector measures into a Hausdorff topological abelian group agreeing on a generating
`π`-system `𝒜` that contains a countable exhausting sequence `B` are equal. -/
theorem vectorMeasure_eq_of_eq_on_piSystem_exhausting {α M : Type*} [MeasurableSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {v w : VectorMeasure α M} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜) ∧ (⋃ k, B k) = Set.univ)
    (heq : ∀ A ∈ 𝒜, v A = w A) : v = w := by
  obtain ⟨B, hB, hU⟩ := hexh
  ext E hE
  simpa [hU] using vectorMeasure_apply_inter_iUnion_eq hpi hgen heq hB hE

/-- Two signed measures agreeing on a generating `π`-system `𝒜` that contains a countable
exhausting sequence `B` are equal. -/
theorem signedMeasure_eq_of_eq_on_piSystem_exhausting {α : Type*} [MeasurableSpace α]
    {μ lam : SignedMeasure α} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜) ∧ (⋃ k, B k) = Set.univ)
    (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam :=
  vectorMeasure_eq_of_eq_on_piSystem_exhausting hpi hgen hexh heq

/-- Corollary of `measure_eq_of_eq_on_piSystem_exhausting` when `Set.univ ∈ 𝒜` and
`μ Set.univ ≠ ⊤`. -/
theorem measure_eq_of_eq_on_piSystem_univ {α : Type*} [MeasurableSpace α]
    {μ lam : Measure α} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›) (huniv : Set.univ ∈ 𝒜)
    (hfin : μ Set.univ ≠ ⊤) (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam :=
  measure_eq_of_eq_on_piSystem_exhausting hpi hgen
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨huniv, hfin⟩, Set.iUnion_const Set.univ⟩ heq

/-- Corollary of `signedMeasure_eq_of_eq_on_piSystem_exhausting` when `Set.univ ∈ 𝒜`. -/
theorem signedMeasure_eq_of_eq_on_piSystem_univ {α : Type*} [MeasurableSpace α]
    {μ lam : SignedMeasure α} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›) (huniv : Set.univ ∈ 𝒜)
    (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam :=
  signedMeasure_eq_of_eq_on_piSystem_exhausting hpi hgen
    ⟨fun _ ↦ Set.univ, fun _ ↦ huniv, Set.iUnion_const Set.univ⟩ heq

/-- Corollary of `vectorMeasure_eq_of_eq_on_piSystem_exhausting` when `Set.univ ∈ 𝒜`. -/
theorem vectorMeasure_eq_of_eq_on_piSystem_univ {α M : Type*} [MeasurableSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {v w : VectorMeasure α M} {𝒜 : Set (Set α)} (hpi : IsPiSystem 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›) (huniv : Set.univ ∈ 𝒜)
    (heq : ∀ A ∈ 𝒜, v A = w A) : v = w :=
  vectorMeasure_eq_of_eq_on_piSystem_exhausting hpi hgen
    ⟨fun _ ↦ Set.univ, fun _ ↦ huniv, Set.iUnion_const Set.univ⟩ heq

/-- Coincidence on a generating `π`-system for nonnegative measures concentrated on a set `E`
covered by a sequence `B` in `𝒜` of `μ`-finite measure. -/
theorem measure_eq_of_eq_on_piSystem_concentrated {α : Type*} [MeasurableSpace α]
    {μ lam : Measure α} {𝒜 : Set (Set α)} {E : Set α}
    (hpi : IsPiSystem 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hμE : IsMeasureConcentratedOn μ E) (hlamE : IsMeasureConcentratedOn lam E)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜 ∧ μ (B k) ≠ ⊤) ∧ E ⊆ ⋃ k, B k)
    (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam := by
  obtain ⟨B, hB, hcov⟩ := hexh
  have hmeas𝒜 : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hmeasB : ∀ k, MeasurableSet (B k) := fun k ↦ hmeas𝒜 (B k) (hB k).1
  let U : Set α := ⋃ k, B k
  have hmeasU : MeasurableSet U := MeasurableSet.iUnion hmeasB
  have hμU : μ.restrict U = μ :=
    (isMeasureConcentratedOn_iff_restrict_eq_self hmeasU).mp (hμE.mono hcov)
  have hlamU : lam.restrict U = lam :=
    (isMeasureConcentratedOn_iff_restrict_eq_self hmeasU).mp (hlamE.mono hcov)
  have hrest : ∀ k, μ.restrict (B k) = lam.restrict (B k) := fun k ↦ by
    let _ : Fact (μ (B k) < ⊤) := ⟨(hB k).2.lt_top⟩
    refine ext_of_generate_finite 𝒜 hgen.symm hpi (fun A hA ↦ ?_) ?_
    · rw [Measure.restrict_apply (hmeas𝒜 A hA), Measure.restrict_apply (hmeas𝒜 A hA)]
      rcases (A ∩ B k).eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · exact heq _ (hpi _ hA _ (hB k).1 hne)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]; exact heq (B k) (hB k).1
  rw [← hμU, ← hlamU]
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  let D : ℕ → Set α := disjointed B
  have hU_eq : (⋃ k, S ∩ D k) = S ∩ U := by rw [← Set.inter_iUnion, iUnion_disjointed]
  have hmeasD : ∀ k, MeasurableSet (S ∩ D k) :=
    fun k ↦ hS.inter (MeasurableSet.disjointed hmeasB k)
  have hdisjD : Pairwise (Disjoint on fun k ↦ S ∩ D k) :=
    (disjoint_disjointed B).mono fun _ _ hij ↦
      hij.mono Set.inter_subset_right Set.inter_subset_right
  rw [← hU_eq, measure_iUnion hdisjD hmeasD, measure_iUnion hdisjD hmeasD]
  refine tsum_congr fun k ↦ ?_
  have hsub : S ∩ D k ⊆ B k := Set.inter_subset_right.trans (disjointed_subset B k)
  rw [← Measure.restrict_eq_self μ hsub, ← Measure.restrict_eq_self lam hsub, hrest k]

/-- Coincidence on a generating `π`-system for normed-space-valued vector measures concentrated on
a set `E` covered by a countable sequence `B` in `𝒜`. -/
theorem vectorMeasure_eq_of_eq_on_piSystem_concentrated {α M : Type*} [MeasurableSpace α]
    [NormedAddCommGroup M] {v w : VectorMeasure α M} {𝒜 : Set (Set α)} {E : Set α}
    (hpi : IsPiSystem 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hvE : IsConcentratedOn v E) (hwE : IsConcentratedOn w E)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜) ∧ E ⊆ ⋃ k, B k)
    (heq : ∀ A ∈ 𝒜, v A = w A) : v = w := by
  obtain ⟨B, hB, hcov⟩ := hexh
  have hmeasB : ∀ k, MeasurableSet (B k) := fun k ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom (hB k)
  let U : Set α := ⋃ k, B k
  have hmeasU : MeasurableSet U := MeasurableSet.iUnion hmeasB
  have hvU : v.variation Uᶜ = 0 := hvE.mono hcov
  have hwU : w.variation Uᶜ = 0 := hwE.mono hcov
  ext S hS
  have hv_compl : v (S ∩ Uᶜ) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hmeasU.compl).mp hvU _ Set.inter_subset_right
      (hS.inter hmeasU.compl)
  have hw_compl : w (S ∩ Uᶜ) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hmeasU.compl).mp hwU _ Set.inter_subset_right
      (hS.inter hmeasU.compl)
  have hsplit : ∀ u : VectorMeasure α M, u (S ∩ Uᶜ) = 0 → u S = u (S ∩ U) := fun u hu0 ↦ by
    have hdisj : Disjoint (S ∩ U) (S ∩ Uᶜ) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    conv_lhs => rw [← Set.inter_union_compl S U]
    rw [u.of_union hdisj (hS.inter hmeasU) (hS.inter hmeasU.compl), hu0, add_zero]
  rw [hsplit v hv_compl, hsplit w hw_compl]
  exact vectorMeasure_apply_inter_iUnion_eq hpi hgen heq hB hS

/-- Coincidence on a generating `π`-system for signed measures concentrated on `E` covered by a
countable sequence `B` in `𝒜`. -/
theorem signedMeasure_eq_of_eq_on_piSystem_concentrated {α : Type*} [MeasurableSpace α]
    {μ lam : SignedMeasure α} {𝒜 : Set (Set α)} {E : Set α}
    (hpi : IsPiSystem 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹_›)
    (hμE : IsConcentratedOn μ E) (hlamE : IsConcentratedOn lam E)
    (hexh : ∃ B : ℕ → Set α, (∀ k, B k ∈ 𝒜) ∧ E ⊆ ⋃ k, B k)
    (heq : ∀ A ∈ 𝒜, μ A = lam A) : μ = lam :=
  vectorMeasure_eq_of_eq_on_piSystem_concentrated hpi hgen hμE hlamE hexh heq

/-- **Counterexample without an exhausting sequence**: on $\mathbb{R}^2$ ($n = 2 \ge 2$), the
family $\mathcal{A} = \{A \subseteq \mathbb{R}^2 : A\text{ Borel},\, 0 \notin A\}$ is a
$\pi$-system of Borel sets generating $\mathcal{B}(\mathbb{R}^2)$, and the finite signed Radon
measures $\mu = 0$ and $\lambda = \delta_0$ agree on every $A \in \mathcal{A}$ while
$\mu \neq \lambda$. -/
theorem exists_signedMeasure_ne_of_eq_on_piSystem_generating :
    ∃ (μ lam : SignedMeasure (Euc (Fin 2))) (𝒜 : Set (Set (Euc (Fin 2)))),
      IsPiSystem 𝒜 ∧
      MeasurableSpace.generateFrom 𝒜 = borel (Euc (Fin 2)) ∧
      (∀ A ∈ 𝒜, MeasurableSet A) ∧
      (∀ A ∈ 𝒜, μ A = lam A) ∧
      μ ≠ lam := by
  let 𝒜 : Set (Set (Euc (Fin 2))) := {A | MeasurableSet A ∧ (0 : Euc (Fin 2)) ∉ A}
  let μ : SignedMeasure (Euc (Fin 2)) := 0
  let lam : SignedMeasure (Euc (Fin 2)) := (Measure.dirac 0).toSignedMeasure
  refine ⟨μ, lam, 𝒜, ?_, ?_, fun A hA ↦ hA.1, ?_, ?_⟩
  · exact fun A hA B hB _ ↦ ⟨hA.1.inter hB.1, fun h0 ↦ hA.2 h0.1⟩
  · rw [← BorelSpace.measurable_eq (α := Euc (Fin 2))]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA ↦ hA.1) fun B hB ↦ ?_
    by_cases h0 : (0 : Euc (Fin 2)) ∈ B
    · have hcompl : Bᶜ ∈ 𝒜 := ⟨hB.compl, fun hc ↦ hc h0⟩
      simpa only [compl_compl] using (MeasurableSpace.measurableSet_generateFrom hcompl).compl
    · exact MeasurableSpace.measurableSet_generateFrom ⟨hB, h0⟩
  · intro A hA
    simp [μ, lam, hA.1, Measure.real, Measure.dirac_apply' 0 hA.1, Set.indicator_of_notMem hA.2]
  · intro h_eq
    have heval : μ Set.univ = lam Set.univ := by rw [h_eq]
    simp [μ, lam, Measure.real] at heval

end MeasureCoincidence

end Papers.arxiv_2410_09214
