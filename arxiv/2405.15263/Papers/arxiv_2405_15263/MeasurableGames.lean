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

public import Papers.arxiv_2405_15263.MeasurableApplications

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.Baire.Perfect

/-!
# Point-Set Game Characterizations of Measurable Functions

This module completes Section 4 ("Applications") of Marek Balcerzak, Tomasz Natkaniec, and Piotr
Szuca, *Point-set games and functions with the hereditary small oscillation property*
(`arXiv:2405.15263v1`), under standard Lean axioms, building on the continuous-restriction,
small-oscillation, and set-family density results in
`Papers.«arxiv-2405.15263».MeasurableApplications`.

For a Polish space `X` and `f : X → ℝ`, we prove nonemptiness of the three large-set families
(`perf X`, `gRes X`, and `perfPos μ` for any nonzero atomless Borel measure `μ`), establish
determinacy and winning-strategy characterizations in both the single-point game `G_1` and the
finite-block game `G_{<ω}` for:
* `perfPos μ` (`NullMeasurable f μ`, deduced via coinitial transfer from the dense closed
  self-supporting subfamily `selfSupportingPerfPos μ`);
* `perf X` (`IsMarczewskiMeasurable f`, deduced from density and closedness of `perf X`);
* `gRes X` (`IsBaireMeasurable f`, proved for Player II by tracking nested closures inside open
  approximants of a comeager `G_δ` continuity set of `f`);

and construct concrete intended-domain witnesses on `ℝ` inhabiting both the Player II and Player I
branches simultaneously across all three families.

## Main declarations

* `Papers.«arxiv-2405.15263».perf_nonempty`, `univ_mem_gRes`, `gRes_nonempty`,
  `relMeasureSupport_univ_mem_selfSupportingPerfPos`, `selfSupportingPerfPos_nonempty`,
  `perfPos_nonempty`: nonemptiness of `perf X`, `gRes X`, and `perfPos μ`.
* `Papers.«arxiv-2405.15263».isDeterminedG1_perfPos`,
  `nullMeasurable_imp_hasWinningStrategyIIG1_perfPos`,
  `not_nullMeasurable_imp_hasWinningStrategyIG1_perfPos`,
  `nullMeasurable_iff_hasWinningStrategyIIG1_perfPos`,
  `not_nullMeasurable_iff_hasWinningStrategyIG1_perfPos`, `corollary_4_2`,
  `isDeterminedGFin_perfPos`, `nullMeasurable_iff_hasWinningStrategyIIGFin_perfPos`,
  `not_nullMeasurable_iff_hasWinningStrategyIGFin_perfPos`: determinacy and game characterizations
  of `μ`-completion measurability for `perfPos μ`.
* `Papers.«arxiv-2405.15263».isDeterminedG1_perf`,
  `isMarczewskiMeasurable_imp_hasWinningStrategyIIG1_perf`,
  `not_isMarczewskiMeasurable_imp_hasWinningStrategyIG1_perf`,
  `isMarczewskiMeasurable_iff_hasWinningStrategyIIG1_perf`,
  `not_isMarczewskiMeasurable_iff_hasWinningStrategyIG1_perf`, `corollary_4_3`,
  `isDeterminedGFin_perf`, `isMarczewskiMeasurable_iff_hasWinningStrategyIIGFin_perf`,
  `not_isMarczewskiMeasurable_iff_hasWinningStrategyIGFin_perf`: determinacy and game
  characterizations of Marczewski `(s)`-measurability for `perf X`.
* `Papers.«arxiv-2405.15263».not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes`,
  `isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes`, `isDeterminedG1_gRes`,
  `isBaireMeasurable_iff_hasWinningStrategyIIG1_gRes`,
  `not_isBaireMeasurable_iff_hasWinningStrategyIG1_gRes`, `corollary_4_4`,
  `isDeterminedGFin_gRes`, `isBaireMeasurable_iff_hasWinningStrategyIIGFin_gRes`,
  `not_isBaireMeasurable_iff_hasWinningStrategyIGFin_gRes`: determinacy and game characterizations
  of Baire measurability for `gRes X`.
* `Papers.«arxiv-2405.15263».unitLebesgue`, `perfPos_unitLebesgue_nonempty`,
  `perf_real_nonempty`, `gRes_real_nonempty`, `id_measurable_and_hasWinningStrategyIIG1_real`,
  `exists_not_measurable_and_hasWinningStrategyIG1_real`: concrete intended-domain witnesses on `ℝ`
  for both Player II and Player I across all three games.

## Source correspondence

* Nonemptiness of large-set families on Polish spaces without isolated points in
  `arXiv:2405.15263v1` (lines 387–396): `perf_nonempty`, `gRes_nonempty`, `perfPos_nonempty`.
* Corollary 4.3 (`\label{c1}`, lines 452–462): `isDeterminedG1_perfPos`,
  `nullMeasurable_imp_hasWinningStrategyIIG1_perfPos`,
  `not_nullMeasurable_imp_hasWinningStrategyIG1_perfPos`,
  `nullMeasurable_iff_hasWinningStrategyIIG1_perfPos`,
  `not_nullMeasurable_iff_hasWinningStrategyIG1_perfPos`, `corollary_4_2`, and `G_{<ω}`
  counterparts.
* Corollary 4.4 (`\label{c2}`, lines 467–478): `isDeterminedG1_perf`,
  `isMarczewskiMeasurable_imp_hasWinningStrategyIIG1_perf`,
  `not_isMarczewskiMeasurable_imp_hasWinningStrategyIG1_perf`,
  `isMarczewskiMeasurable_iff_hasWinningStrategyIIG1_perf`,
  `not_isMarczewskiMeasurable_iff_hasWinningStrategyIG1_perf`, `corollary_4_3`, and `G_{<ω}`
  counterparts.
* Corollary 4.5 (`\label{c3}`, lines 483–500):
  `not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes`,
  `isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes`, `isDeterminedG1_gRes`,
  `isBaireMeasurable_iff_hasWinningStrategyIIG1_gRes`,
  `not_isBaireMeasurable_iff_hasWinningStrategyIG1_gRes`, `corollary_4_4`, and `G_{<ω}`
  counterparts.
-/

public section

namespace Papers.arxiv_2405_15263

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Cardinal Topology ENNReal

/-! ### 1. Nonemptiness of the three large-set families -/

section Nonemptiness

/-- In any nonempty topological space without isolated points (`PerfectSpace X`), the family
`perf X` of nonempty perfect subsets is nonempty. -/
theorem perf_nonempty (X : Type*) [TopologicalSpace X] [PerfectSpace X] [Nonempty X] :
    (perf X).Nonempty :=
  ⟨Set.univ, univ_mem_perf X⟩

/-- In any nonempty topological space `X`, `Set.univ` belongs to `gRes X`. -/
theorem univ_mem_gRes (X : Type*) [TopologicalSpace X] [Nonempty X] :
    (Set.univ : Set X) ∈ gRes X :=
  isOpen_mem_gRes isOpen_univ Set.univ_nonempty

/-- In any nonempty topological space `X` (in particular when `[PerfectSpace X] [Nonempty X]`),
the family `gRes X` of locally comeager `G_δ` subsets is nonempty. -/
theorem gRes_nonempty (X : Type*) [TopologicalSpace X] [Nonempty X] :
    (gRes X).Nonempty :=
  ⟨Set.univ, univ_mem_gRes X⟩

/-- On a second-countable space `X` equipped with a nonzero atomless measure `μ`, the relative
measure support `relMeasureSupport μ Set.univ` belongs to `selfSupportingPerfPos μ`. -/
theorem relMeasureSupport_univ_mem_selfSupportingPerfPos {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ]
    [NeZero μ] : relMeasureSupport μ Set.univ ∈ selfSupportingPerfPos μ := by
  have hpos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr (NeZero.ne μ)
  exact mem_selfSupportingPerfPos_iff.mpr ⟨perfect_relMeasureSupport μ isClosed_univ,
    (measure_relMeasureSupport_eq μ Set.univ).symm ▸ hpos, relMeasureSupport_idem μ Set.univ⟩

/-- On a second-countable space `X` equipped with a nonzero atomless measure `μ`, the
self-supporting subfamily `selfSupportingPerfPos μ` is nonempty. -/
theorem selfSupportingPerfPos_nonempty {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ]
    [NeZero μ] : (selfSupportingPerfPos μ).Nonempty :=
  ⟨relMeasureSupport μ Set.univ, relMeasureSupport_univ_mem_selfSupportingPerfPos μ⟩

/-- On a second-countable space `X` equipped with a nonzero atomless measure `μ`, the family
`perfPos μ` of perfect subsets of positive `μ`-measure is nonempty. -/
theorem perfPos_nonempty {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] [NeZero μ] :
    (perfPos μ).Nonempty :=
  ⟨relMeasureSupport μ Set.univ,
    selfSupportingPerfPos_subset_perfPos μ (relMeasureSupport_univ_mem_selfSupportingPerfPos μ)⟩

end Nonemptiness

/-! ### 2. Point-set games on `perfPos μ` and `μ`-completion measurability -/

section PerfPosGames

private lemma hasHSOP_and_determined_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] (f : X → ℝ) :
    (HasHSOP (perfPos μ) f ↔ HasWinningStrategyIIG1 (perfPos μ) f) ∧
      (¬ HasHSOP (perfPos μ) f ↔ HasWinningStrategyIG1 (perfPos μ) f) ∧
      IsDeterminedG1 (perfPos μ) f :=
  hasHSOP_and_determined_of_dense_closed_coinitial_completelyMetrizable
    (selfSupportingPerfPos_subset_perfPos μ)
    (fun _ hP ↦ let ⟨Q, hQ, hQP, _⟩ := exists_mem_selfSupportingPerfPos_subset μ hP; ⟨Q, hQ, hQP⟩)
    (isDenseFamily_selfSupportingPerfPos μ)
    (fun _ ↦ nonempty_of_mem_selfSupportingPerfPos)
    (fun _ ↦ isClosed_of_mem_selfSupportingPerfPos)

/-- On a Polish space `X` with an atomless measure `μ`, the single-point game `G_1(perfPos μ, f)`
is determined for every `f : X → ℝ`. -/
theorem isDeterminedG1_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] (f : X → ℝ) :
    IsDeterminedG1 (perfPos μ) f :=
  (hasHSOP_and_determined_perfPos μ f).2.2

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, `f : X → ℝ` is `μ`-completion
measurable (`NullMeasurable f μ`) if and only if Player II has a winning strategy in
`G_1(perfPos μ, f)`. -/
theorem nullMeasurable_iff_hasWinningStrategyIIG1_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} :
    NullMeasurable f μ ↔ HasWinningStrategyIIG1 (perfPos μ) f :=
  (nullMeasurable_iff_hasHCRP_perfPos μ).trans <|
    (hasHSOP_perfPos_iff_hasHCRP_perfPos μ).symm.trans (hasHSOP_and_determined_perfPos μ f).1

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, if `f : X → ℝ` is
`μ`-completion measurable (`NullMeasurable f μ`), then Player II has a winning strategy in
`G_1(perfPos μ, f)`. -/
theorem nullMeasurable_imp_hasWinningStrategyIIG1_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} (hf : NullMeasurable f μ) :
    HasWinningStrategyIIG1 (perfPos μ) f :=
  (nullMeasurable_iff_hasWinningStrategyIIG1_perfPos μ).mp hf

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, `f : X → ℝ` fails to be
`μ`-completion measurable (`¬ NullMeasurable f μ`) if and only if Player I has a winning strategy
in `G_1(perfPos μ, f)`. -/
theorem not_nullMeasurable_iff_hasWinningStrategyIG1_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} :
    ¬ NullMeasurable f μ ↔ HasWinningStrategyIG1 (perfPos μ) f :=
  (not_congr ((nullMeasurable_iff_hasHCRP_perfPos μ).trans
    (hasHSOP_perfPos_iff_hasHCRP_perfPos μ).symm)).trans
    (hasHSOP_and_determined_perfPos μ f).2.1

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, if `f : X → ℝ` is not
`μ`-completion measurable (`¬ NullMeasurable f μ`), then Player I has a winning strategy in
`G_1(perfPos μ, f)`. -/
theorem not_nullMeasurable_imp_hasWinningStrategyIG1_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} (hf : ¬ NullMeasurable f μ) :
    HasWinningStrategyIG1 (perfPos μ) f :=
  (not_nullMeasurable_iff_hasWinningStrategyIG1_perfPos μ).mp hf

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, the game `G_1(perfPos μ, f)`
is determined, Player II has a winning strategy when `NullMeasurable f μ` holds, and Player I has
a winning strategy when `¬ NullMeasurable f μ` holds. -/
theorem corollary_4_2 {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] (f : X → ℝ) :
    IsDeterminedG1 (perfPos μ) f ∧
      (NullMeasurable f μ → HasWinningStrategyIIG1 (perfPos μ) f) ∧
      (¬ NullMeasurable f μ → HasWinningStrategyIG1 (perfPos μ) f) :=
  ⟨isDeterminedG1_perfPos μ f, nullMeasurable_imp_hasWinningStrategyIIG1_perfPos μ,
    not_nullMeasurable_imp_hasWinningStrategyIG1_perfPos μ⟩

/-- On a Polish space `X` with an atomless measure `μ`, the finite-block game
`G_{<ω}(perfPos μ, f)` is determined for every `f : X → ℝ`. -/
theorem isDeterminedGFin_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] (f : X → ℝ) :
    IsDeterminedGFin (perfPos μ) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact (isDeterminedG1_iff_isDeterminedGFin (perfPos μ) f).mp (isDeterminedG1_perfPos μ f)

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, `NullMeasurable f μ` is
equivalent to Player II having a winning strategy in the finite-block game
`G_{<ω}(perfPos μ, f)`. -/
theorem nullMeasurable_iff_hasWinningStrategyIIGFin_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} :
    NullMeasurable f μ ↔ HasWinningStrategyIIGFin (perfPos μ) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact (nullMeasurable_iff_hasWinningStrategyIIG1_perfPos μ).trans
    (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin (perfPos μ) f)

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, `¬ NullMeasurable f μ` is
equivalent to Player I having a winning strategy in the finite-block game
`G_{<ω}(perfPos μ, f)`. -/
theorem not_nullMeasurable_iff_hasWinningStrategyIGFin_perfPos {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} :
    ¬ NullMeasurable f μ ↔ HasWinningStrategyIGFin (perfPos μ) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact (not_nullMeasurable_iff_hasWinningStrategyIG1_perfPos μ).trans
    (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin (perfPos μ) f)

end PerfPosGames

/-! ### 3. Point-set games on `perf X` and Marczewski measurability -/

section PerfGames

private lemma hasHSOP_and_determined_perf {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ) :
    (HasHSOP (perf X) f ↔ HasWinningStrategyIIG1 (perf X) f) ∧
      (¬ HasHSOP (perf X) f ↔ HasWinningStrategyIG1 (perf X) f) ∧
      IsDeterminedG1 (perf X) f :=
  hasHSOP_and_determined_of_isDenseFamily_completelyMetrizable isDenseFamily_perf
    (fun _ ↦ nonempty_of_mem_perf) (fun _ ↦ isClosed_of_mem_perf)

/-- On any Polish space `X`, the single-point game `G_1(perf X, f)` is determined for every
function `f : X → ℝ`. -/
theorem isDeterminedG1_perf {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedG1 (perf X) f :=
  (hasHSOP_and_determined_perf f).2.2

/-- On a Polish space `X`, `f : X → ℝ` is Marczewski `(s)`-measurable if and only if Player II has
a winning strategy in `G_1(perf X, f)`. -/
theorem isMarczewskiMeasurable_iff_hasWinningStrategyIIG1_perf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsMarczewskiMeasurable f ↔ HasWinningStrategyIIG1 (perf X) f :=
  isMarczewskiMeasurable_iff_hasHCRP_perf.trans <|
    hasHSOP_perf_iff_hasHCRP_perf.symm.trans (hasHSOP_and_determined_perf f).1

/-- On a Polish space `X`, if `f : X → ℝ` is Marczewski `(s)`-measurable, then Player II has a
winning strategy in `G_1(perf X, f)`. -/
theorem isMarczewskiMeasurable_imp_hasWinningStrategyIIG1_perf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} (hf : IsMarczewskiMeasurable f) :
    HasWinningStrategyIIG1 (perf X) f :=
  isMarczewskiMeasurable_iff_hasWinningStrategyIIG1_perf.mp hf

/-- On a Polish space `X`, `f : X → ℝ` is not Marczewski `(s)`-measurable if and only if Player I
has a winning strategy in `G_1(perf X, f)`. -/
theorem not_isMarczewskiMeasurable_iff_hasWinningStrategyIG1_perf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    ¬ IsMarczewskiMeasurable f ↔ HasWinningStrategyIG1 (perf X) f :=
  (not_congr (isMarczewskiMeasurable_iff_hasHCRP_perf.trans
    hasHSOP_perf_iff_hasHCRP_perf.symm)).trans (hasHSOP_and_determined_perf f).2.1

/-- On a Polish space `X`, if `f : X → ℝ` is not Marczewski `(s)`-measurable, then Player I has a
winning strategy in `G_1(perf X, f)`. -/
theorem not_isMarczewskiMeasurable_imp_hasWinningStrategyIG1_perf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} (hf : ¬ IsMarczewskiMeasurable f) :
    HasWinningStrategyIG1 (perf X) f :=
  not_isMarczewskiMeasurable_iff_hasWinningStrategyIG1_perf.mp hf

/-- On a Polish space `X`, the game `G_1(perf X, f)` is determined, Player II has a winning
strategy when `IsMarczewskiMeasurable f` holds, and Player I has a winning strategy when
`¬ IsMarczewskiMeasurable f` holds. -/
theorem corollary_4_3 {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedG1 (perf X) f ∧
      (IsMarczewskiMeasurable f → HasWinningStrategyIIG1 (perf X) f) ∧
      (¬ IsMarczewskiMeasurable f → HasWinningStrategyIG1 (perf X) f) :=
  ⟨isDeterminedG1_perf f, isMarczewskiMeasurable_imp_hasWinningStrategyIIG1_perf,
    not_isMarczewskiMeasurable_imp_hasWinningStrategyIG1_perf⟩

/-- On any Polish space `X`, the finite-block game `G_{<ω}(perf X, f)` is determined for every
function `f : X → ℝ`. -/
theorem isDeterminedGFin_perf {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedGFin (perf X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact (isDeterminedG1_iff_isDeterminedGFin (perf X) f).mp (isDeterminedG1_perf f)

/-- On a Polish space `X`, `IsMarczewskiMeasurable f` is equivalent to Player II having a winning
strategy in the finite-block game `G_{<ω}(perf X, f)`. -/
theorem isMarczewskiMeasurable_iff_hasWinningStrategyIIGFin_perf {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsMarczewskiMeasurable f ↔ HasWinningStrategyIIGFin (perf X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact isMarczewskiMeasurable_iff_hasWinningStrategyIIG1_perf.trans
    (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin (perf X) f)

/-- On a Polish space `X`, `¬ IsMarczewskiMeasurable f` is equivalent to Player I having a winning
strategy in the finite-block game `G_{<ω}(perf X, f)`. -/
theorem not_isMarczewskiMeasurable_iff_hasWinningStrategyIGFin_perf {X : Type*}
    [TopologicalSpace X] [PolishSpace X] {f : X → ℝ} :
    ¬ IsMarczewskiMeasurable f ↔ HasWinningStrategyIGFin (perf X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact not_isMarczewskiMeasurable_iff_hasWinningStrategyIG1_perf.trans
    (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin (perf X) f)

end PerfGames

/-! ### 4. Point-set games on `gRes X` and Baire measurability -/

section GResGames

/-- On a Polish space `X`, if `f : X → ℝ` is not Baire measurable, then Player I has a winning
strategy in `G_1(gRes X, f)`. -/
theorem not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} (hf : ¬ IsBaireMeasurable f) :
    HasWinningStrategyIG1 (gRes X) f :=
  not_hasHSOP_imp_hasWinningStrategyIG1 (fun _ ↦ nonempty_of_mem_gRes)
    (mt (hasHSOP_gRes_iff_hasHCRP_gRes.trans isBaireMeasurable_iff_hasHCRP_gRes.symm).mp hf)

/-- On a Polish space `X`, if `f : X → ℝ` is Baire measurable, then Player II has a winning
strategy in `G_1(gRes X, f)`. -/
theorem isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} (hf : IsBaireMeasurable f) :
    HasWinningStrategyIIG1 (gRes X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨H, hH_gδ, hH_res, hfH⟩ :=
    TauCeti.exists_isGδ_mem_residual_continuousOn (isBaireMeasurable_iff.mp hf)
  have hHc_meagre : IsMeagre Hᶜ := by
    rw [IsMeagre, compl_compl]
    exact hH_res
  obtain ⟨O, hO_open, hH_eq⟩ := isGδ_iff_eq_iInter_nat.mp hH_gδ
  let R₀ : Set X → Set X → Prop := fun _ P₀ ↦ P₀ ⊆ H ∧ closure P₀ ⊆ O 0
  let R : Set X → ℕ → Set X → X → Set X → Prop := fun _ n _ y Q' ↦
    Q' ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) ∧ (y ∈ H → closure Q' ⊆ O (n + 1))
  refine HasWinningStrategyIIG1.of_stepRelation R₀ R
    (fun P hP ↦ ?_) (fun _ _ n Q hQ _ y hyQ ↦ ?_) (fun _ _ Q x hR₀ hplay ↦ ?_)
  · rcases mem_gRes_iff.mp hP with ⟨hP_gδ, U, hUo, hUne, hPU, hUP⟩
    have hPH_gRes : P ∩ H ∈ gRes X := by
      rw [mem_gRes_iff]
      refine ⟨hP_gδ.inter hH_gδ, U, hUo, hUne, inter_subset_left.trans hPU, ?_⟩
      refine IsMeagre.mono (fun z hz ↦ ?_) (hUP.union hHc_meagre)
      by_cases hzP : z ∈ P
      · exact Or.inr fun hzH ↦ hz.2 ⟨hzP, hzH⟩
      · exact Or.inl ⟨hz.1, hzP⟩
    obtain ⟨y₀, hy₀PH⟩ := nonempty_of_mem_gRes hPH_gRes
    have hy₀O0 : y₀ ∈ O 0 := mem_iInter.mp (hH_eq ▸ hy₀PH.2) 0
    obtain ⟨F₀, hF₀_nhds, hF₀_cl, hF₀_sub⟩ :=
      exists_mem_nhds_isClosed_subset ((hO_open 0).mem_nhds hy₀O0)
    obtain ⟨P₀, hP₀_gRes, hP₀_sub⟩ :=
      (isDenseFamily_iff _).mp isDenseFamily_gRes (P ∩ H) hPH_gRes y₀ hy₀PH F₀ hF₀_nhds
    exact ⟨P₀, hP₀_gRes, hP₀_sub.trans (inter_subset_left.trans inter_subset_left),
      hP₀_sub.trans (inter_subset_left.trans inter_subset_right),
      (closure_minimal (hP₀_sub.trans inter_subset_right) hF₀_cl).trans hF₀_sub⟩
  · have hrad : 0 < ((1 / 2 : ℝ) ^ (n + 1)) := by positivity
    by_cases hyH : y ∈ H
    · have hyOn : y ∈ O (n + 1) := mem_iInter.mp (hH_eq ▸ hyH) (n + 1)
      have hnhds : Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) ∩ O (n + 1) ∈ 𝓝 y :=
        (Metric.isOpen_ball.inter (hO_open (n + 1))).mem_nhds ⟨Metric.mem_ball_self hrad, hyOn⟩
      obtain ⟨F, hF_nhds, hF_cl, hF_sub⟩ := exists_mem_nhds_isClosed_subset hnhds
      obtain ⟨Q', hQ'_gRes, hQ'_sub⟩ :=
        (isDenseFamily_iff _).mp isDenseFamily_gRes Q hQ y hyQ F hF_nhds
      exact ⟨Q', hQ'_gRes, hQ'_sub.trans inter_subset_left,
        (hQ'_sub.trans inter_subset_right).trans (hF_sub.trans inter_subset_left),
        fun _ ↦ (closure_minimal (hQ'_sub.trans inter_subset_right) hF_cl).trans
          (hF_sub.trans inter_subset_right)⟩
    · obtain ⟨Q', hQ'_gRes, hQ'_sub⟩ :=
        (isDenseFamily_iff_ball _).mp isDenseFamily_gRes Q hQ y hyQ _ hrad
      exact ⟨Q', hQ'_gRes, hQ'_sub.trans inter_subset_left,
        hQ'_sub.trans inter_subset_right, fun hyH' ↦ (hyH hyH').elim⟩
  · have hanti : Antitone Q := antitone_nat_of_succ_le fun n ↦ (hplay n).2.2.2.1
    have hxH (n : ℕ) : x n ∈ H := hR₀.1 (hanti (Nat.zero_le n) (hplay n).2.2.1)
    have hcl_sub : ∀ m : ℕ, closure (Q m) ⊆ O m
      | 0 => hR₀.2
      | n + 1 => (hplay n).2.2.2.2.2 (hxH n)
    have hdist (n : ℕ) : dist (x n) (x (n + 1)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      have hmem : x (n + 1) ∈ Metric.ball (x n) ((1 / 2 : ℝ) ^ (n + 1)) :=
        (hplay n).2.2.2.2.1 (hplay (n + 1)).2.2.1
      rw [Metric.mem_ball, dist_comm] at hmem
      linarith [pow_succ' (1 / 2 : ℝ) n]
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) hdist)
    have haO (m : ℕ) : a ∈ O m := by
      refine hcl_sub m (isClosed_closure.mem_of_tendsto ha ?_)
      rw [eventually_atTop]
      exact ⟨m, fun k hk ↦ subset_closure (hanti hk (hplay k).2.2.1)⟩
    have haH : a ∈ H := hH_eq.symm ▸ mem_iInter.mpr haO
    have hx_nhdsWithin : Tendsto x atTop (𝓝[H] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hxH⟩
    exact (winsPlayII_iff f x).mpr ⟨a, ha, (hfH a haH).tendsto.comp hx_nhdsWithin⟩

/-- On any Polish space `X`, the single-point game `G_1(gRes X, f)` is determined for every
function `f : X → ℝ`. -/
theorem isDeterminedG1_gRes {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedG1 (gRes X) f := by
  rw [isDeterminedG1_iff]
  by_cases hf : IsBaireMeasurable f
  · exact Or.inr (isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes hf)
  · exact Or.inl (not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes hf)

/-- On a Polish space `X`, `f : X → ℝ` is Baire measurable if and only if Player II has a winning
strategy in `G_1(gRes X, f)`. -/
theorem isBaireMeasurable_iff_hasWinningStrategyIIG1_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsBaireMeasurable f ↔ HasWinningStrategyIIG1 (gRes X) f :=
  ⟨isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes, fun hII ↦
    (hII.hasHSOP fun _ ↦ nonempty_of_mem_gRes).isBaireMeasurable⟩

/-- On a Polish space `X`, `f : X → ℝ` is not Baire measurable if and only if Player I has a
winning strategy in `G_1(gRes X, f)`. -/
theorem not_isBaireMeasurable_iff_hasWinningStrategyIG1_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    ¬ IsBaireMeasurable f ↔ HasWinningStrategyIG1 (gRes X) f :=
  ⟨not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes, fun hI hf ↦
    hI.not_hasWinningStrategyIIG1 (isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes hf)⟩

/-- On a Polish space `X`, the game `G_1(gRes X, f)` is determined, Player II has a winning
strategy when `IsBaireMeasurable f` holds, and Player I has a winning strategy when
`¬ IsBaireMeasurable f` holds. -/
theorem corollary_4_4 {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedG1 (gRes X) f ∧
      (IsBaireMeasurable f → HasWinningStrategyIIG1 (gRes X) f) ∧
      (¬ IsBaireMeasurable f → HasWinningStrategyIG1 (gRes X) f) :=
  ⟨isDeterminedG1_gRes f, isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes,
    not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes⟩

/-- On any Polish space `X`, the finite-block game `G_{<ω}(gRes X, f)` is determined for every
function `f : X → ℝ`. -/
theorem isDeterminedGFin_gRes {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → ℝ) :
    IsDeterminedGFin (gRes X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact (isDeterminedG1_iff_isDeterminedGFin (gRes X) f).mp (isDeterminedG1_gRes f)

/-- On a Polish space `X`, `IsBaireMeasurable f` is equivalent to Player II having a winning
strategy in the finite-block game `G_{<ω}(gRes X, f)`. -/
theorem isBaireMeasurable_iff_hasWinningStrategyIIGFin_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    IsBaireMeasurable f ↔ HasWinningStrategyIIGFin (gRes X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact isBaireMeasurable_iff_hasWinningStrategyIIG1_gRes.trans
    (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin (gRes X) f)

/-- On a Polish space `X`, `¬ IsBaireMeasurable f` is equivalent to Player I having a winning
strategy in the finite-block game `G_{<ω}(gRes X, f)`. -/
theorem not_isBaireMeasurable_iff_hasWinningStrategyIGFin_gRes {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {f : X → ℝ} :
    ¬ IsBaireMeasurable f ↔ HasWinningStrategyIGFin (gRes X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  exact not_isBaireMeasurable_iff_hasWinningStrategyIG1_gRes.trans
    (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin (gRes X) f)

end GResGames

/-! ### 5. Concrete intended-domain witnesses on `ℝ` -/

section RealWitnesses

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ`, a finite nonzero atomless Borel measure on the
Polish space `ℝ` without isolated points. -/
noncomputable def unitLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitLebesgue_def : unitLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `unitLebesgue` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureUnitLebesgue : IsFiniteMeasure unitLebesgue := ⟨by
  rw [unitLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top⟩

/-- `unitLebesgue` assigns measure zero to singletons. -/
instance instNullSingletonClassUnitLebesgue : NullSingletonClass unitLebesgue := by
  rw [unitLebesgue_def]
  infer_instance

/-- `unitLebesgue` is nonzero since `unitLebesgue [0, 1] = 1`. -/
instance instNeZeroUnitLebesgue : NeZero unitLebesgue := ⟨Measure.measure_univ_pos.mp <| by
  rw [unitLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num⟩

/-- The family `perfPos unitLebesgue` on `ℝ` is nonempty. -/
theorem perfPos_unitLebesgue_nonempty : (perfPos unitLebesgue).Nonempty :=
  perfPos_nonempty unitLebesgue

/-- The family `perf ℝ` of nonempty perfect subsets of `ℝ` is nonempty. -/
theorem perf_real_nonempty : (perf ℝ).Nonempty :=
  perf_nonempty ℝ

/-- The family `gRes ℝ` of locally comeager `G_δ` subsets of `ℝ` is nonempty. -/
theorem gRes_real_nonempty : (gRes ℝ).Nonempty :=
  gRes_nonempty ℝ

/-- Positive intended-domain witness on `ℝ`: the identity map `id : ℝ → ℝ` is `unitLebesgue`-null
measurable, Marczewski measurable, and Baire measurable, and gives Player II a winning strategy in
`G_1(perfPos unitLebesgue, id)`, `G_1(perf ℝ, id)`, and `G_1(gRes ℝ, id)`. -/
theorem id_measurable_and_hasWinningStrategyIIG1_real :
    NullMeasurable (id : ℝ → ℝ) unitLebesgue ∧
      IsMarczewskiMeasurable (id : ℝ → ℝ) ∧
      IsBaireMeasurable (id : ℝ → ℝ) ∧
      HasWinningStrategyIIG1 (perfPos unitLebesgue) (id : ℝ → ℝ) ∧
      HasWinningStrategyIIG1 (perf ℝ) (id : ℝ → ℝ) ∧
      HasWinningStrategyIIG1 (gRes ℝ) (id : ℝ → ℝ) := by
  have hnull : NullMeasurable (id : ℝ → ℝ) unitLebesgue := measurable_id.nullMeasurable
  have hmarc : IsMarczewskiMeasurable (id : ℝ → ℝ) :=
    IsMarczewskiMeasurable.of_measurable measurable_id
  have hbaire : IsBaireMeasurable (id : ℝ → ℝ) := Continuous.isBaireMeasurable continuous_id
  exact ⟨hnull, hmarc, hbaire,
    nullMeasurable_imp_hasWinningStrategyIIG1_perfPos unitLebesgue hnull,
    isMarczewskiMeasurable_imp_hasWinningStrategyIIG1_perf hmarc,
    isBaireMeasurable_imp_hasWinningStrategyIIG1_gRes hbaire⟩

private lemma card_eq_continuum_of_mem_perf_real {Q : Set ℝ} (hQ : Q ∈ perf ℝ) :
    #Q = Cardinal.continuum := by
  obtain ⟨hQp, hQne⟩ := mem_perf_iff.mp hQ
  exact MeasurableSet.mk_eq_continuum_of_not_countable hQp.closed.measurableSet
    (Descriptive.not_countable_of_perfect_nonempty hQp hQne)

private lemma card_eq_continuum_of_mem_gRes_real {Q : Set ℝ} (hQ : Q ∈ gRes ℝ) :
    #Q = Cardinal.continuum := by
  rcases mem_gRes_iff.mp hQ with ⟨hQ_gδ, U, hUo, hUne, hQU, hUQ⟩
  have hunc : ¬ Q.Countable := fun hcnt ↦ by
    have hU_meagre : IsMeagre U := by
      rw [← sdiff_union_of_subset hQU]
      exact hUQ.union hcnt.isMeagre
    exact not_isMeagre_of_isOpen hUo hUne hU_meagre
  exact MeasurableSet.mk_eq_continuum_of_not_countable hQ_gδ.measurableSet hunc

/-- Negative intended-domain witness on `ℝ`: any Sierpiński–Zygmund function on `ℝ` simultaneously
fails `NullMeasurable` for `unitLebesgue`, `IsMarczewskiMeasurable`, and `IsBaireMeasurable`, and
gives Player I a winning strategy in `G_1(perfPos unitLebesgue, f)`, `G_1(perf ℝ, f)`, and
`G_1(gRes ℝ, f)`. -/
theorem exists_not_measurable_and_hasWinningStrategyIG1_real :
    ∃ f : ℝ → ℝ,
      ¬ NullMeasurable f unitLebesgue ∧
      ¬ IsMarczewskiMeasurable f ∧
      ¬ IsBaireMeasurable f ∧
      HasWinningStrategyIG1 (perfPos unitLebesgue) f ∧
      HasWinningStrategyIG1 (perf ℝ) f ∧
      HasWinningStrategyIG1 (gRes ℝ) f := by
  obtain ⟨f, hfSZ⟩ := exists_sierpinskiZygmund_of_continuum_le (X := ℝ) Cardinal.mk_real.ge
  have hnot_null : ¬ NullMeasurable f unitLebesgue := fun hn ↦ by
    obtain ⟨P₀, hP₀⟩ := perfPos_unitLebesgue_nonempty
    obtain ⟨Q, hQ, _, hfQ⟩ :=
      (hasHCRP_iff _ _).mp ((nullMeasurable_iff_hasHCRP_perfPos unitLebesgue).mp hn) P₀ hP₀
    exact hfSZ Q (card_eq_continuum_of_mem_perf_real (perfPos_subset_perf unitLebesgue hQ)) hfQ
  have hnot_marc : ¬ IsMarczewskiMeasurable f := fun hm ↦ by
    obtain ⟨Q, hQ, _, hfQ⟩ :=
      (hasHCRP_iff _ _).mp (isMarczewskiMeasurable_iff_hasHCRP_perf.mp hm) Set.univ
        (univ_mem_perf ℝ)
    exact hfSZ Q (card_eq_continuum_of_mem_perf_real hQ) hfQ
  have hnot_baire : ¬ IsBaireMeasurable f := fun hb ↦ by
    obtain ⟨Q, hQ, _, hfQ⟩ :=
      (hasHCRP_iff _ _).mp (isBaireMeasurable_iff_hasHCRP_gRes.mp hb) Set.univ (univ_mem_gRes ℝ)
    exact hfSZ Q (card_eq_continuum_of_mem_gRes_real hQ) hfQ
  exact ⟨f, hnot_null, hnot_marc, hnot_baire,
    not_nullMeasurable_imp_hasWinningStrategyIG1_perfPos unitLebesgue hnot_null,
    not_isMarczewskiMeasurable_imp_hasWinningStrategyIG1_perf hnot_marc,
    not_isBaireMeasurable_imp_hasWinningStrategyIG1_gRes hnot_baire⟩

end RealWitnesses

end Papers.arxiv_2405_15263

end
