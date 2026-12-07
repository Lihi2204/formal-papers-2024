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

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Baire.Lemmas
public import Papers.arxiv_2405_15263.Oscillation

import PaperLib.Topology.Baire.BaireClassOne
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cliquish Functions, Closed Sets with Nonempty Interior, and Point-Set Games

This module formalizes Section 5 ("Cliquish functions") of Marek Balcerzak, Tomasz Natkaniec, and
Piotr Szuca, *Point-set games and functions with the hereditary small oscillation property*
(`arXiv:2405.15263v2`), under standard Lean axioms.

For a real-valued function `f : X → ℝ` on a topological space `X`, we define cliquishness
(`IsCliquish`) and pointwise discontinuity (`IsPointwiseDiscontinuous`), prove their equivalence on
Baire spaces, and establish the closure-diameter characterization of cliquishness on regular
spaces. Introducing the family `clo X` of closed subsets of `X` with nonempty interior together
with its regular-closed coinitial subfamily `regClo X` (which satisfies `IsDenseFamily` on every
regular space, whereas `clo ℝ` itself does not because of isolated points), we prove that `f` is
cliquish if and only if `HasHSOP (clo X) f` holds, deduce determinacy and winning-strategy
characterizations for `G_1(clo X, f)` and `G_{<ω}(clo X, f)` on complete metric and completely
metrizable spaces, characterize `HasHCRP (clo X) f` via density of
`interior {x | ContinuousAt f x}`, and construct the rational-enumeration separation witness
`ratEnumFunction : ℝ → ℝ`.

## Main declarations

* `Papers.«arxiv-2405.15263».IsCliquish`, `isCliquish_iff_isBounded_diam`,
  `IsPointwiseDiscontinuous`, `Continuous.isCliquish`, `Continuous.isPointwiseDiscontinuous`,
  `IsPointwiseDiscontinuous.isCliquish`, `IsCliquish.isPointwiseDiscontinuous`,
  `isCliquish_iff_isPointwiseDiscontinuous`: cliquish and pointwise discontinuous functions and
  their equivalence on Baire spaces.
* `Papers.«arxiv-2405.15263».isCliquish_iff_exists_closure_ediam_lt`,
  `isCliquish_iff_exists_closure_isBounded_diam`: closure-diameter characterizations of cliquish
  functions on regular spaces.
* `Papers.«arxiv-2405.15263».clo`, `regClo`, `regClo_subset_clo`,
  `exists_mem_regClo_subset_of_mem_clo`, `isDenseFamily_regClo`, `not_isDenseFamily_clo_real`,
  `isCliquish_iff_hasHSOP_clo`: the family `CLO(X)` of closed sets with nonempty interior, its
  dense regular-closed coinitial subfamily, non-density of `CLO(ℝ)`, and the equivalence between
  cliquishness and `HasHSOP (clo X) f`.
* `Papers.«arxiv-2405.15263».isDeterminedG1_clo`, `IsCliquish.hasWinningStrategyIIG1_clo`,
  `hasWinningStrategyIG1_clo_of_not_isCliquish`, `isCliquish_iff_hasWinningStrategyIIG1_clo`,
  `not_isCliquish_iff_hasWinningStrategyIG1_clo`, `corollary_5_2`, `isDeterminedGFin_clo`,
  `isCliquish_iff_hasWinningStrategyIIGFin_clo`, `not_isCliquish_iff_hasWinningStrategyIGFin_clo`:
  determinacy and game characterizations of cliquishness for `G_1(clo X, f)` and `G_{<ω}(clo X, f)`
  on complete metric and completely metrizable spaces.
* `Papers.«arxiv-2405.15263».hasHCRP_clo_iff_dense_interior_continuousAt`, `ratEnumFunction`,
  `continuousAt_ratEnumFunction_iff`, `isCliquish_ratEnumFunction`,
  `hasHSOP_clo_ratEnumFunction`, `not_hasHCRP_clo_ratEnumFunction`,
  `exists_hasHSOP_not_hasHCRP_clo_real`, `not_isCliquish_dirichletIndicator`,
  `hasWinningStrategyIG1_clo_dirichletIndicator`: characterization of `HasHCRP (clo X) f`,
  separation of `HasHSOP (clo ℝ)` from `HasHCRP (clo ℝ)`, and Player I/II witnesses on `ℝ`.

## Source correspondence

* Definitions of cliquish and pointwise discontinuous functions and Baire-space equivalence
  (lines 505–512): `IsCliquish`, `isCliquish_iff_isBounded_diam`, `IsPointwiseDiscontinuous`,
  `IsPointwiseDiscontinuous.isCliquish`, `isCliquish_iff_isPointwiseDiscontinuous`.
* Lemma 5.1 (`\label{lemma}`, lines 513–515): `isCliquish_iff_exists_closure_ediam_lt` and
  `isCliquish_iff_exists_closure_isBounded_diam`.
* Definition of `\mathrm{CLO}(X)` and Corollary 5.2 (lines 517–529): `clo`, `regClo`,
  `isDenseFamily_regClo`, `isCliquish_iff_hasHSOP_clo`, `isDeterminedG1_clo`,
  `IsCliquish.hasWinningStrategyIIG1_clo`, `hasWinningStrategyIG1_clo_of_not_isCliquish`,
  `isCliquish_iff_hasWinningStrategyIIG1_clo`, `not_isCliquish_iff_hasWinningStrategyIG1_clo`,
  `corollary_5_2`, and completely metrizable / `G_{<ω}` counterparts.
* Characterization of `\mathrm{HCRP}` for `\mathrm{CLO}(X)` (line 531):
  `hasHCRP_clo_iff_dense_interior_continuousAt`.
* Example 5.3 (lines 533–535): `ratEnumFunction`, `ratEnumFunction_ratCast`,
  `ratEnumFunction_of_irrational`, `continuousAt_ratEnumFunction_iff`,
  `isPointwiseDiscontinuous_ratEnumFunction`, `isCliquish_ratEnumFunction`,
  `hasHSOP_clo_ratEnumFunction`, `hasWinningStrategyIIG1_clo_ratEnumFunction`,
  `interior_continuousAt_ratEnumFunction_eq_empty`, `not_hasHCRP_clo_ratEnumFunction`,
  `exists_hasHSOP_not_hasHCRP_clo_real`.
-/

public section

namespace Papers.arxiv_2405_15263

open scoped ENNReal Topology

/-! ### Cliquish and pointwise discontinuous functions -/

section CliquishAndPointwiseDiscontinuous

private lemma ediam_lt_ofReal_iff_isBounded_diam_lt {s : Set ℝ} {ε : ℝ} :
    Metric.ediam s < ENNReal.ofReal ε ↔ Bornology.IsBounded s ∧ Metric.diam s < ε := by
  by_cases hε : 0 < ε
  · refine ⟨fun h ↦ ?_, fun ⟨hbdd, hdiam⟩ ↦ ?_⟩
    · have hne : Metric.ediam s ≠ ⊤ := (h.trans ENNReal.ofReal_lt_top).ne
      refine ⟨Metric.isBounded_iff_ediam_ne_top.mpr hne, ?_⟩
      have hof : ENNReal.ofReal (Metric.diam s) < ENNReal.ofReal ε := by
        simpa only [Metric.diam, ENNReal.ofReal_toReal hne] using h
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hof
    · have hne : Metric.ediam s ≠ ⊤ := hbdd.ediam_ne_top
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hdiam
  · have hε_le : ε ≤ 0 := le_of_not_gt hε
    rw [ENNReal.ofReal_of_nonpos hε_le]
    refine ⟨fun h ↦ False.elim (not_lt_zero h), fun ⟨_, hdiam⟩ ↦ ?_⟩
    exact False.elim (not_lt_of_ge (hε_le.trans Metric.diam_nonneg) hdiam)

/-- A function `f : X → ℝ` on a topological space `X` is *cliquish* when every nonempty open set
`W ⊆ X` and every `ε > 0` admit a nonempty open subset `U ⊆ W` with
`Metric.ediam (f '' U) < ENNReal.ofReal ε`. -/
def IsCliquish {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' U) < ENNReal.ofReal ε

theorem isCliquish_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    IsCliquish f = ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' U) < ENNReal.ofReal ε := by rfl

@[simp, grind =] theorem isCliquish_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    IsCliquish f ↔ ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' U) < ENNReal.ofReal ε := by rfl

/-- Characterization of `IsCliquish f` in terms of boundedness and real diameter `Metric.diam`. -/
theorem isCliquish_iff_isBounded_diam {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    IsCliquish f ↔ ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded (f '' U) ∧ Metric.diam (f '' U) < ε := by
  simp_rw [isCliquish_iff, ediam_lt_ofReal_iff_isBounded_diam_lt]

/-- A function `f : X → ℝ` on a topological space `X` is *pointwise discontinuous* when its set of
continuity points `{x : X | ContinuousAt f x}` is dense in `X`. -/
def IsPointwiseDiscontinuous {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  Dense {x : X | ContinuousAt f x}

theorem isPointwiseDiscontinuous_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    IsPointwiseDiscontinuous f = Dense {x : X | ContinuousAt f x} := by rfl

@[simp, grind =] theorem isPointwiseDiscontinuous_iff {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) : IsPointwiseDiscontinuous f ↔ Dense {x : X | ContinuousAt f x} := by rfl

/-- Every continuous function `f : X → ℝ` is pointwise discontinuous. -/
theorem Continuous.isPointwiseDiscontinuous {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : IsPointwiseDiscontinuous f := by
  rw [isPointwiseDiscontinuous_iff]
  exact dense_univ.mono fun x _ ↦ hf.continuousAt

/-- Every constant function `X → ℝ` is pointwise discontinuous. -/
theorem isPointwiseDiscontinuous_const {X : Type*} [TopologicalSpace X] (c : ℝ) :
    IsPointwiseDiscontinuous (fun _ : X ↦ c) :=
  Continuous.isPointwiseDiscontinuous continuous_const

/-- Every pointwise discontinuous function `f : X → ℝ` on a topological space is cliquish. -/
theorem IsPointwiseDiscontinuous.isCliquish {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : IsPointwiseDiscontinuous f) : IsCliquish f := by
  rw [isPointwiseDiscontinuous_iff] at hf
  rw [isCliquish_iff]
  intro W hWo hWne ε hε
  obtain ⟨x, hxW, hxcont⟩ := hf.inter_open_nonempty W hWo hWne
  have hmem : f ⁻¹' Metric.ball (f x) (ε / 3) ∈ 𝓝 x :=
    hxcont.preimage_mem_nhds (Metric.ball_mem_nhds (f x) (by positivity))
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hmem
  refine ⟨W ∩ V, Set.inter_subset_left, hWo.inter hVo, ⟨x, hxW, hxV⟩, ?_⟩
  have hediam : Metric.ediam (f '' (W ∩ V)) ≤ ENNReal.ofReal (2 * ε / 3) := by
    refine Metric.ediam_image_le_iff.mpr fun y ⟨_, hyV⟩ z ⟨_, hzV⟩ ↦ ?_
    have hy : dist (f y) (f x) < ε / 3 := hVsub hyV
    have hz : dist (f z) (f x) < ε / 3 := hVsub hzV
    have hdist : dist (f y) (f z) ≤ 2 * ε / 3 := by
      have htri := dist_triangle_right (f y) (f z) (f x)
      linarith
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist
  exact hediam.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

/-- Every continuous function `f : X → ℝ` is cliquish. -/
theorem Continuous.isCliquish {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : IsCliquish f :=
  (Continuous.isPointwiseDiscontinuous hf).isCliquish

/-- Every constant function `X → ℝ` is cliquish. -/
theorem isCliquish_const {X : Type*} [TopologicalSpace X] (c : ℝ) :
    IsCliquish (fun _ : X ↦ c) :=
  Continuous.isCliquish continuous_const

/-- If `f : X → ℝ` is cliquish, then `{x : X | oscillation f x < ENNReal.ofReal ε}` is dense in `X`
for every `ε > 0`. -/
theorem IsCliquish.dense_setOf_oscillation_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : IsCliquish f) {ε : ℝ} (hε : 0 < ε) :
    Dense {x : X | oscillation f x < ENNReal.ofReal ε} := by
  refine dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_
  obtain ⟨U, hUW, hUo, ⟨x, hxU⟩, hdiam⟩ := (isCliquish_iff f).mp hf hWo hWne ε hε
  refine ⟨x, hUW hxU, ?_⟩
  have hosc_eq : oscillation f x = oscillationWithin f U x := by
    rw [← oscillationWithin_univ_eq_oscillation]
    exact oscillationWithin_congr_nhds (hUo.mem_nhds hxU) (by simp) f
  exact (hosc_eq.trans_le (oscillationWithin_le_ediam_image f U x)).trans_lt hdiam

/-- On a Baire space `X`, every cliquish function `f : X → ℝ` is pointwise discontinuous. -/
theorem IsCliquish.isPointwiseDiscontinuous {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {f : X → ℝ} (hf : IsCliquish f) : IsPointwiseDiscontinuous f := by
  rw [isPointwiseDiscontinuous_iff]
  let G : ℕ → Set X := fun n ↦ {x : X | oscillation f x < ENNReal.ofReal (1 / ((n : ℝ) + 1))}
  have hG_open : ∀ n, IsOpen (G n) :=
    fun n ↦ isOpen_setOf_oscillation_lt f (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
  have hG_dense : ∀ n, Dense (G n) :=
    fun n ↦ hf.dense_setOf_oscillation_lt (by positivity)
  refine (dense_iInter_of_isOpen hG_open hG_dense).mono fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  rw [Set.mem_ofPred_eq, ← Oscillation.eq_zero_iff_continuousAt,
    ← oscillationWithin_univ_eq_oscillation]
  refine oscillationWithin_eq_zero_of_forall_pos_lt fun α hα ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hα
  have hlt : oscillation f x < ENNReal.ofReal α :=
    (hx n).trans ((ENNReal.ofReal_lt_ofReal_iff hα).mpr hn)
  rwa [oscillationWithin_univ_eq_oscillation]

/-- On a Baire space `X`, a function `f : X → ℝ` is cliquish if and only if it is pointwise
discontinuous. -/
theorem isCliquish_iff_isPointwiseDiscontinuous {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (f : X → ℝ) : IsCliquish f ↔ IsPointwiseDiscontinuous f :=
  ⟨IsCliquish.isPointwiseDiscontinuous, IsPointwiseDiscontinuous.isCliquish⟩

end CliquishAndPointwiseDiscontinuous

/-! ### Closure-diameter characterization on regular spaces (Lemma 5.1) -/

section RegularClosureCharacterization

/-- On a regular space `X`, if `f : X → ℝ` is cliquish, then every `ε > 0` and nonempty open set
`W ⊆ X` admit a nonempty open `U ⊆ W` with `Metric.ediam (f '' closure U) < ENNReal.ofReal ε`. -/
theorem IsCliquish.exists_closure_ediam_lt {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f : X → ℝ} (hf : IsCliquish f) {ε : ℝ} (hε : 0 < ε) {W : Set X} (hWo : IsOpen W)
    (hWne : W.Nonempty) :
    ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' closure U) < ENNReal.ofReal ε := by
  obtain ⟨U₁, hU₁W, hU₁o, ⟨x, hxU₁⟩, hdiam⟩ := (isCliquish_iff f).mp hf hWo hWne ε hε
  obtain ⟨U, ⟨hxU, hUo⟩, hclU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU₁o.mem_nhds hxU₁)
  refine ⟨U, subset_closure.trans (hclU.trans hU₁W), hUo, ⟨x, hxU⟩, ?_⟩
  exact (Metric.ediam_mono (Set.image_mono hclU)).trans_lt hdiam

/-- On any topological space `X`, if every `ε > 0` and nonempty open `W ⊆ X` admit a nonempty open
`U ⊆ W` with `Metric.ediam (f '' closure U) < ENNReal.ofReal ε`, then `f` is cliquish. -/
theorem isCliquish_of_forall_exists_closure_ediam_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' closure U) < ENNReal.ofReal ε) :
    IsCliquish f := by
  rw [isCliquish_iff]
  intro W hWo hWne ε hε
  obtain ⟨U, hUW, hUo, hUne, hdiam⟩ := h ε hε hWo hWne
  refine ⟨U, hUW, hUo, hUne, ?_⟩
  exact (Metric.ediam_mono (Set.image_mono subset_closure)).trans_lt hdiam

/-- On a regular space `X`, `f : X → ℝ` is cliquish if and only if for every `ε > 0` and each
nonempty open `W ⊆ X` there is a nonempty open `U ⊆ W` with
`Metric.ediam (f '' closure U) < ENNReal.ofReal ε`. -/
theorem isCliquish_iff_exists_closure_ediam_lt {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (f : X → ℝ) :
    IsCliquish f ↔ ∀ ε : ℝ, 0 < ε → ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧ Metric.ediam (f '' closure U) < ENNReal.ofReal ε :=
  ⟨fun hf _ hε _ hWo hWne ↦ hf.exists_closure_ediam_lt hε hWo hWne,
    isCliquish_of_forall_exists_closure_ediam_lt⟩

/-- Real-diameter and boundedness formulation of the closure characterization of `IsCliquish f` on
a regular space `X`. -/
theorem isCliquish_iff_exists_closure_isBounded_diam {X : Type*} [TopologicalSpace X]
    [RegularSpace X] (f : X → ℝ) :
    IsCliquish f ↔ ∀ ε : ℝ, 0 < ε → ∀ ⦃W : Set X⦄, IsOpen W → W.Nonempty →
      ∃ U ⊆ W, IsOpen U ∧ U.Nonempty ∧
        Bornology.IsBounded (f '' closure U) ∧ Metric.diam (f '' closure U) < ε := by
  simp_rw [isCliquish_iff_exists_closure_ediam_lt, ediam_lt_ofReal_iff_isBounded_diam_lt]

end RegularClosureCharacterization

/-! ### Closed sets with nonempty interior `CLO(X)` and Corollary 5.2 -/

section CloAndGameCharacterization

/-- The family `CLO(X)` of all closed subsets of `X` having nonempty interior. -/
def clo (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | IsClosed F ∧ (interior F).Nonempty}

theorem clo_def (X : Type*) [TopologicalSpace X] :
    clo X = {F : Set X | IsClosed F ∧ (interior F).Nonempty} := by rfl

@[simp, grind =] theorem mem_clo_iff {X : Type*} [TopologicalSpace X] (F : Set X) :
    F ∈ clo X ↔ IsClosed F ∧ (interior F).Nonempty := by rfl

/-- Every member of `clo X` is closed. -/
theorem isClosed_of_mem_clo {X : Type*} [TopologicalSpace X] {F : Set X} (hF : F ∈ clo X) :
    IsClosed F :=
  hF.1

/-- Every member of `clo X` has nonempty interior. -/
theorem interior_nonempty_of_mem_clo {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : F ∈ clo X) : (interior F).Nonempty :=
  hF.2

/-- Every member of `clo X` is nonempty. -/
theorem nonempty_of_mem_clo {X : Type*} [TopologicalSpace X] {F : Set X} (hF : F ∈ clo X) :
    F.Nonempty :=
  hF.2.mono interior_subset

/-- On any nonempty topological space `X`, `Set.univ` belongs to `clo X`. -/
theorem univ_mem_clo (X : Type*) [TopologicalSpace X] [Nonempty X] : Set.univ ∈ clo X :=
  ⟨isClosed_univ, by simp [Set.univ_nonempty]⟩

/-- The regular-closed subfamily of `clo X` consisting of closures of nonempty open sets in `X`. -/
def regClo (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ F = closure U}

theorem regClo_def (X : Type*) [TopologicalSpace X] :
    regClo X = {F : Set X | ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ F = closure U} := by rfl

@[simp, grind =] theorem mem_regClo_iff {X : Type*} [TopologicalSpace X] (F : Set X) :
    F ∈ regClo X ↔ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ F = closure U := by rfl

/-- The closure of any nonempty open set belongs to `regClo X`. -/
theorem closure_mem_regClo {X : Type*} [TopologicalSpace X] {U : Set X} (hUo : IsOpen U)
    (hUne : U.Nonempty) : closure U ∈ regClo X :=
  ⟨U, hUo, hUne, rfl⟩

/-- Every member of `regClo X` is closed. -/
theorem isClosed_of_mem_regClo {X : Type*} [TopologicalSpace X] {F : Set X} (hF : F ∈ regClo X) :
    IsClosed F := by
  rcases hF with ⟨_, _, _, rfl⟩
  exact isClosed_closure

/-- Every member of `regClo X` is nonempty. -/
theorem nonempty_of_mem_regClo {X : Type*} [TopologicalSpace X] {F : Set X} (hF : F ∈ regClo X) :
    F.Nonempty := by
  rcases hF with ⟨U, _, hUne, rfl⟩
  exact hUne.mono subset_closure

/-- Every regular-closed nonempty set belongs to `clo X`. -/
theorem regClo_subset_clo {X : Type*} [TopologicalSpace X] : regClo X ⊆ clo X := by
  rintro _ ⟨U, hUo, hUne, rfl⟩
  exact ⟨isClosed_closure, hUne.mono (interior_maximal subset_closure hUo)⟩

/-- For any `P ∈ clo X`, `closure (interior P)` belongs to `regClo X` and is contained in `P`. -/
theorem closure_interior_mem_regClo {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : P ∈ clo X) : closure (interior P) ∈ regClo X ∧ closure (interior P) ⊆ P :=
  ⟨⟨interior P, isOpen_interior, hP.2, rfl⟩, closure_minimal interior_subset hP.1⟩

/-- The regular-closed subfamily `regClo X` is coinitial in `clo X`. -/
theorem exists_mem_regClo_subset_of_mem_clo {X : Type*} [TopologicalSpace X] :
    ∀ P ∈ clo X, ∃ Q ∈ regClo X, Q ⊆ P :=
  fun P hP ↦ ⟨closure (interior P), (closure_interior_mem_regClo hP).1,
    (closure_interior_mem_regClo hP).2⟩

/-- On any regular space `X`, the regular-closed family `regClo X` is a dense set family. -/
theorem isDenseFamily_regClo {X : Type*} [TopologicalSpace X] [RegularSpace X] :
    IsDenseFamily (regClo X) := by
  rw [isDenseFamily_iff]
  rintro _ ⟨U, hUo, _, rfl⟩ x hx V hV
  obtain ⟨V₀, hV₀V, hV₀o, hxV₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨y, hyV₀, hyU⟩ := mem_closure_iff.mp hx V₀ hV₀o hxV₀
  have hnhds : U ∩ V₀ ∈ 𝓝 y := (hUo.inter hV₀o).mem_nhds ⟨hyU, hyV₀⟩
  obtain ⟨W, ⟨hyW, hWo⟩, hclW⟩ := (hasBasis_opens_closure y).mem_iff.mp hnhds
  exact ⟨closure W, closure_mem_regClo hWo ⟨y, hyW⟩,
    hclW.trans (Set.inter_subset_inter subset_closure hV₀V)⟩

/-- `clo ℝ` itself is not a dense set family because members of `clo ℝ` may possess isolated points
outside their interior, witnessed by `{0} ∪ [1, 2]`. -/
theorem not_isDenseFamily_clo_real : ¬ IsDenseFamily (clo ℝ) := by
  intro hd
  let P : Set ℝ := {(0 : ℝ)} ∪ Set.Icc 1 2
  have hP : P ∈ clo ℝ := by
    refine ⟨isClosed_singleton.union isClosed_Icc, ⟨3 / 2, mem_interior.mpr ?_⟩⟩
    exact ⟨Set.Ioo 1 2, Set.Ioo_subset_Icc_self.trans Set.subset_union_right, isOpen_Ioo,
      by norm_num⟩
  have h0P : (0 : ℝ) ∈ P := Or.inl rfl
  have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  obtain ⟨Q, hQclo, hQsub⟩ := (isDenseFamily_iff (clo ℝ)).mp hd P hP 0 h0P _ hball
  obtain ⟨z, hz⟩ := hQclo.2
  have hQ_nhds : Q ∈ 𝓝 z := mem_nhds_iff.mpr ⟨interior Q, interior_subset, isOpen_interior, hz⟩
  obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.mp hQ_nhds
  have hsingle : ∀ y ∈ Q, y = (0 : ℝ) := by
    intro y hyQ
    obtain ⟨hyP, hyB⟩ := hQsub hyQ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hyB
    rcases hyP with rfl | ⟨h1, _⟩
    · rfl
    · linarith
  have hz0 : z = 0 := hsingle z (interior_subset hz)
  have hzr_mem : z + r / 2 ∈ Metric.ball z r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith
  have hzr0 : z + r / 2 = 0 := hsingle (z + r / 2) (hrQ hzr_mem)
  linarith

/-- Coinitial invariance of `HasHSOP` between `regClo X` and `clo X`. -/
theorem hasHSOP_regClo_iff_hasHSOP_clo {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    HasHSOP (regClo X) f ↔ HasHSOP (clo X) f :=
  hasHSOP_iff_of_coinitial_subset regClo_subset_clo exists_mem_regClo_subset_of_mem_clo

/-- Coinitial invariance of `HasHCRP` between `regClo X` and `clo X`. -/
theorem hasHCRP_regClo_iff_hasHCRP_clo {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    HasHCRP (regClo X) f ↔ HasHCRP (clo X) f :=
  hasHCRP_iff_of_coinitial_subset regClo_subset_clo exists_mem_regClo_subset_of_mem_clo

/-- On a regular space `X`, a function `f : X → ℝ` is cliquish if and only if it has the hereditary
small oscillation property (`HasHSOP`) with respect to `clo X`. -/
theorem isCliquish_iff_hasHSOP_clo {X : Type*} [TopologicalSpace X] [RegularSpace X] (f : X → ℝ) :
    IsCliquish f ↔ HasHSOP (clo X) f := by
  rw [isCliquish_iff_exists_closure_ediam_lt, hasHSOP_iff]
  refine ⟨fun hf α hα P hP ↦ ?_, fun hhsop ε hε W hWo ⟨w, hwW⟩ ↦ ?_⟩
  · obtain ⟨U, hUsub, hUo, hUne, hdiam⟩ := hf α hα isOpen_interior hP.2
    refine ⟨closure U, regClo_subset_clo (closure_mem_regClo hUo hUne),
      closure_minimal (hUsub.trans interior_subset) hP.1, fun x _ ↦ ?_⟩
    exact (oscillationWithin_le_ediam_image f (closure U) x).trans_lt hdiam
  · obtain ⟨V, ⟨hwV, hVo⟩, hclV⟩ := (hasBasis_opens_closure w).mem_iff.mp (hWo.mem_nhds hwW)
    have hPclo : closure V ∈ clo X := regClo_subset_clo (closure_mem_regClo hVo ⟨w, hwV⟩)
    obtain ⟨Q, hQclo, hQsub, hQosc⟩ := hhsop ε hε (closure V) hPclo
    obtain ⟨x, hx_intQ⟩ := hQclo.2
    have hlt : oscillationWithin f Q x < ENNReal.ofReal ε := hQosc x (interior_subset hx_intQ)
    have hex_nhds : ∃ T : Set ℝ, f ⁻¹' T ∈ 𝓝[Q] x ∧ Metric.ediam T < ENNReal.ofReal ε := by
      simpa only [oscillationWithin, Filter.mem_map, iInf_lt_iff, exists_prop] using hlt
    obtain ⟨T, hT, hTdiam⟩ := hex_nhds
    obtain ⟨O, hOo, hxO, hOT⟩ := mem_nhdsWithin.mp hT
    let U₁ : Set X := O ∩ interior Q
    have hU₁o : IsOpen U₁ := hOo.inter isOpen_interior
    have hxU₁ : x ∈ U₁ := ⟨hxO, hx_intQ⟩
    obtain ⟨U, ⟨hxU, hUo⟩, hclU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU₁o.mem_nhds hxU₁)
    have him_T : f '' closure U ⊆ T := by
      rintro _ ⟨z, hz, rfl⟩
      exact hOT ⟨(hclU hz).1, interior_subset (hclU hz).2⟩
    have hUW : U ⊆ W :=
      subset_closure.trans (hclU.trans (Set.inter_subset_right.trans
        (interior_subset.trans (hQsub.trans hclV))))
    exact ⟨U, hUW, hUo, ⟨x, hxU⟩, (Metric.ediam_mono him_T).trans_lt hTdiam⟩

/-- On a regular space `X`, `f : X → ℝ` is cliquish if and only if `HasHSOP (regClo X) f` holds. -/
theorem isCliquish_iff_hasHSOP_regClo {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (f : X → ℝ) : IsCliquish f ↔ HasHSOP (regClo X) f :=
  (isCliquish_iff_hasHSOP_clo f).trans (hasHSOP_regClo_iff_hasHSOP_clo f).symm

/-- On any regular topological space `X`, if `f : X → ℝ` is not cliquish, then Player I has a
winning strategy in `G_1(clo X, f)`. -/
theorem hasWinningStrategyIG1_clo_of_not_isCliquish {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {f : X → ℝ} (hf : ¬ IsCliquish f) : HasWinningStrategyIG1 (clo X) f :=
  not_hasHSOP_imp_hasWinningStrategyIG1 (fun _ ↦ nonempty_of_mem_clo)
    (mt (isCliquish_iff_hasHSOP_clo f).mpr hf)

/-- On any regular topological space `X`, if Player II has a winning strategy in `G_1(clo X, f)`,
then `f` is cliquish. -/
theorem HasWinningStrategyIIG1.isCliquish_of_clo {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f : X → ℝ} (hII : HasWinningStrategyIIG1 (clo X) f) : IsCliquish f :=
  (isCliquish_iff_hasHSOP_clo f).mpr (hII.hasHSOP fun _ ↦ nonempty_of_mem_clo)

/-- On a complete metric space `X`, the single-point game `G_1(clo X, f)` is determined for every
function `f : X → ℝ`. -/
theorem isDeterminedG1_clo {X : Type*} [MetricSpace X] [CompleteSpace X] (f : X → ℝ) :
    IsDeterminedG1 (clo X) f :=
  (hasHSOP_and_determined_of_dense_closed_coinitial (f := f) regClo_subset_clo
    exists_mem_regClo_subset_of_mem_clo isDenseFamily_regClo
    (fun _ ↦ nonempty_of_mem_regClo) (fun _ ↦ isClosed_of_mem_regClo)).2.2

/-- On a complete metric space `X`, if `f : X → ℝ` is cliquish, then Player II has a winning
strategy in `G_1(clo X, f)`. -/
theorem IsCliquish.hasWinningStrategyIIG1_clo {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : IsCliquish f) : HasWinningStrategyIIG1 (clo X) f :=
  (hasHSOP_and_determined_of_dense_closed_coinitial (f := f) regClo_subset_clo
    exists_mem_regClo_subset_of_mem_clo isDenseFamily_regClo
    (fun _ ↦ nonempty_of_mem_regClo) (fun _ ↦ isClosed_of_mem_regClo)).1.mp
    ((isCliquish_iff_hasHSOP_clo f).mp hf)

/-- On a complete metric space `X`, `f : X → ℝ` is cliquish if and only if Player II has a winning
strategy in `G_1(clo X, f)`. -/
theorem isCliquish_iff_hasWinningStrategyIIG1_clo {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → ℝ) : IsCliquish f ↔ HasWinningStrategyIIG1 (clo X) f :=
  ⟨IsCliquish.hasWinningStrategyIIG1_clo, HasWinningStrategyIIG1.isCliquish_of_clo⟩

/-- On a complete metric space `X`, `f : X → ℝ` is not cliquish if and only if Player I has a
winning strategy in `G_1(clo X, f)`. -/
theorem not_isCliquish_iff_hasWinningStrategyIG1_clo {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → ℝ) : ¬ IsCliquish f ↔ HasWinningStrategyIG1 (clo X) f :=
  ⟨hasWinningStrategyIG1_clo_of_not_isCliquish,
    fun hI hc ↦ hI.not_hasWinningStrategyIIG1 hc.hasWinningStrategyIIG1_clo⟩

/-- On a complete metric space `X`, the game `G_1(clo X, f)` is determined, Player II has a winning
strategy when `f` is cliquish, and Player I has a winning strategy when `f` is not cliquish. -/
theorem corollary_5_2 {X : Type*} [MetricSpace X] [CompleteSpace X] (f : X → ℝ) :
    IsDeterminedG1 (clo X) f ∧
      (IsCliquish f → HasWinningStrategyIIG1 (clo X) f) ∧
      (¬ IsCliquish f → HasWinningStrategyIG1 (clo X) f) :=
  ⟨isDeterminedG1_clo f, IsCliquish.hasWinningStrategyIIG1_clo,
    hasWinningStrategyIG1_clo_of_not_isCliquish⟩

/-- On a complete metric space `X`, the finite-block game `G_{<ω}(clo X, f)` is determined for
every function `f : X → ℝ`. -/
theorem isDeterminedGFin_clo {X : Type*} [MetricSpace X] [CompleteSpace X] (f : X → ℝ) :
    IsDeterminedGFin (clo X) f :=
  (isDeterminedG1_iff_isDeterminedGFin (clo X) f).mp (isDeterminedG1_clo f)

/-- On a complete metric space `X`, `f : X → ℝ` is cliquish if and only if Player II has a winning
strategy in the finite-block game `G_{<ω}(clo X, f)`. -/
theorem isCliquish_iff_hasWinningStrategyIIGFin_clo {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → ℝ) : IsCliquish f ↔ HasWinningStrategyIIGFin (clo X) f :=
  (isCliquish_iff_hasWinningStrategyIIG1_clo f).trans
    (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin (clo X) f)

/-- On a complete metric space `X`, `f : X → ℝ` is not cliquish if and only if Player I has a
winning strategy in the finite-block game `G_{<ω}(clo X, f)`. -/
theorem not_isCliquish_iff_hasWinningStrategyIGFin_clo {X : Type*} [MetricSpace X]
    [CompleteSpace X] (f : X → ℝ) : ¬ IsCliquish f ↔ HasWinningStrategyIGFin (clo X) f :=
  (not_isCliquish_iff_hasWinningStrategyIG1_clo f).trans
    (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin (clo X) f)

/-- On any completely metrizable topological space `X`, the game `G_1(clo X, f)` is determined. -/
theorem isDeterminedG1_clo_completelyMetrizable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] (f : X → ℝ) : IsDeterminedG1 (clo X) f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact isDeterminedG1_clo f

/-- On any completely metrizable topological space `X`, `f : X → ℝ` is cliquish if and only if
Player II has a winning strategy in `G_1(clo X, f)`. -/
theorem isCliquish_iff_hasWinningStrategyIIG1_clo_completelyMetrizable {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] (f : X → ℝ) :
    IsCliquish f ↔ HasWinningStrategyIIG1 (clo X) f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact isCliquish_iff_hasWinningStrategyIIG1_clo f

/-- On any completely metrizable topological space `X`, `f : X → ℝ` is not cliquish if and only if
Player I has a winning strategy in `G_1(clo X, f)`. -/
theorem not_isCliquish_iff_hasWinningStrategyIG1_clo_completelyMetrizable {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] (f : X → ℝ) :
    ¬ IsCliquish f ↔ HasWinningStrategyIG1 (clo X) f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact not_isCliquish_iff_hasWinningStrategyIG1_clo f

/-- Completely metrizable topological formulation of determinacy and winning-strategy
characterization for `G_1(clo X, f)`. -/
theorem corollary_5_2_completelyMetrizable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] (f : X → ℝ) :
    IsDeterminedG1 (clo X) f ∧
      (IsCliquish f → HasWinningStrategyIIG1 (clo X) f) ∧
      (¬ IsCliquish f → HasWinningStrategyIG1 (clo X) f) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact corollary_5_2 f

end CloAndGameCharacterization

/-! ### Characterization of `HCRP(CLO(X))` and Example 5.3 -/

section HCRPAndExamples

/-- On a regular space `X`, a function `f : X → ℝ` has the hereditary continuous restriction
property (`HasHCRP`) with respect to `clo X` if and only if the interior of its continuity locus
`interior {x : X | ContinuousAt f x}` is dense in `X`. -/
theorem hasHCRP_clo_iff_dense_interior_continuousAt {X : Type*} [TopologicalSpace X]
    [RegularSpace X] (f : X → ℝ) :
    HasHCRP (clo X) f ↔ Dense (interior {x : X | ContinuousAt f x}) := by
  rw [hasHCRP_iff]
  refine ⟨fun hhcrp ↦ dense_iff_inter_open.mpr fun W hWo ⟨w, hwW⟩ ↦ ?_, fun hdense P hP ↦ ?_⟩
  · obtain ⟨V, ⟨hwV, hVo⟩, hclV⟩ := (hasBasis_opens_closure w).mem_iff.mp (hWo.mem_nhds hwW)
    have hPclo : closure V ∈ clo X := regClo_subset_clo (closure_mem_regClo hVo ⟨w, hwV⟩)
    obtain ⟨Q, hQclo, hQsub, hQcont⟩ := hhcrp (closure V) hPclo
    obtain ⟨x, hx_intQ⟩ := hQclo.2
    have hint_sub : interior Q ⊆ interior {y : X | ContinuousAt f y} := by
      refine interior_maximal (fun y hy ↦ ?_) isOpen_interior
      have hQ_nhds : Q ∈ 𝓝 y := mem_nhds_iff.mpr ⟨interior Q, interior_subset, isOpen_interior, hy⟩
      exact (hQcont y (interior_subset hy)).continuousAt hQ_nhds
    exact ⟨x, hclV (hQsub (interior_subset hx_intQ)), hint_sub hx_intQ⟩
  · obtain ⟨y, hy_intP, hy_intC⟩ := hdense.inter_open_nonempty (interior P) isOpen_interior hP.2
    have hU₀_nhds : interior P ∩ interior {x : X | ContinuousAt f x} ∈ 𝓝 y :=
      (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hy_intP, hy_intC⟩
    obtain ⟨V, ⟨hyV, hVo⟩, hclV⟩ := (hasBasis_opens_closure y).mem_iff.mp hU₀_nhds
    refine ⟨closure V, regClo_subset_clo (closure_mem_regClo hVo ⟨y, hyV⟩),
      (hclV.trans Set.inter_subset_left).trans interior_subset, fun z hz ↦ ?_⟩
    have hz_cont : ContinuousAt f z := interior_subset (hclV hz).2
    exact hz_cont.continuousWithinAt

/-- On a regular space `X`, any function satisfying `HasHCRP (clo X) f` is cliquish. -/
theorem HasHCRP.isCliquish_of_clo {X : Type*} [TopologicalSpace X] [RegularSpace X] {f : X → ℝ}
    (hf : HasHCRP (clo X) f) : IsCliquish f :=
  (isCliquish_iff_hasHSOP_clo f).mpr hf.hasHSOP

/-- Rational-enumeration function `ℝ → ℝ` sending each rational `q : ℚ` to
`1 / ((Denumerable.eqv ℚ q : ℝ) + 1)` and each irrational `x : ℝ` to `0`. -/
noncomputable def ratEnumFunction (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ q : ℚ, (q : ℝ) = x then 1 / ((Denumerable.eqv ℚ hx.choose : ℝ) + 1) else 0

/-- At any rational number `q : ℚ`, `ratEnumFunction q = 1 / ((Denumerable.eqv ℚ q : ℝ) + 1)`. -/
theorem ratEnumFunction_ratCast (q : ℚ) :
    ratEnumFunction q = 1 / ((Denumerable.eqv ℚ q : ℝ) + 1) := by
  classical
  have hex : ∃ q' : ℚ, (q' : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  dsimp only [ratEnumFunction]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hq : hex.choose = q := Rat.cast_injective hex.choose_spec
  rw [hq]

/-- At any real number outside `Set.range ((↑) : ℚ → ℝ)`, `ratEnumFunction` takes the value `0`. -/
theorem ratEnumFunction_of_not_mem_range_ratCast {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    ratEnumFunction x = 0 := by
  classical
  have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  dsimp only [ratEnumFunction]
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- At any irrational real number `x`, `ratEnumFunction x = 0`. -/
theorem ratEnumFunction_of_irrational {x : ℝ} (hx : Irrational x) : ratEnumFunction x = 0 :=
  ratEnumFunction_of_not_mem_range_ratCast hx

/-- `ratEnumFunction` is nonnegative everywhere on `ℝ`. -/
theorem ratEnumFunction_nonneg (x : ℝ) : 0 ≤ ratEnumFunction x := by
  by_cases hx : Irrational x
  · rw [ratEnumFunction_of_irrational hx]
  · simp only [Irrational, Set.mem_range, not_not] at hx
    rcases hx with ⟨q, rfl⟩
    rw [ratEnumFunction_ratCast]
    positivity

/-- `ratEnumFunction` is strictly positive at every rational number. -/
theorem ratEnumFunction_ratCast_pos (q : ℚ) : 0 < ratEnumFunction q := by
  rw [ratEnumFunction_ratCast]
  positivity

/-- `ratEnumFunction` is continuous at `x : ℝ` if and only if `x` is irrational. -/
theorem continuousAt_ratEnumFunction_iff {x : ℝ} :
    ContinuousAt ratEnumFunction x ↔ Irrational x := by
  refine ⟨fun hcont ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hnot
    simp only [Irrational, Set.mem_range, not_not] at hnot
    rcases hnot with ⟨q, rfl⟩
    have hc_pos : 0 < ratEnumFunction q := ratEnumFunction_ratCast_pos q
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ratEnumFunction q) hc_pos
    obtain ⟨z, hzirr, hzq, hzδ⟩ := exists_irrational_btwn (lt_add_of_pos_right (q : ℝ) hδ)
    have hdist_z : dist z (q : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzq)]
      linarith
    have hlt := hball hdist_z
    rw [ratEnumFunction_of_irrational hzirr, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hc_pos] at hlt
    exact lt_irrefl _ hlt
  · rw [ContinuousAt, ratEnumFunction_of_irrational hx, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let S : Finset ℝ :=
      (Finset.range (N + 1)).image fun n ↦ (((Denumerable.eqv ℚ).symm n : ℚ) : ℝ)
    have hxS : x ∉ (S : Set ℝ) := by
      intro hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨n, _, rfl⟩ := hmem
      exact Rat.not_irrational ((Denumerable.eqv ℚ).symm n) hx
    filter_upwards [S.finite_toSet.isClosed.compl_mem_nhds hxS] with y hyS
    by_cases hy : Irrational y
    · simpa [ratEnumFunction_of_irrational hy] using hε
    · simp only [Irrational, Set.mem_range, not_not] at hy
      rcases hy with ⟨q, rfl⟩
      have hge : N + 1 ≤ Denumerable.eqv ℚ q := by
        by_contra hlt
        apply hyS
        rw [Set.mem_compl_iff] at hyS
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨Denumerable.eqv ℚ q, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), by simp⟩
      have hN_le : (N : ℝ) + 1 ≤ (Denumerable.eqv ℚ q : ℝ) + 1 := by
        have hcast : ((N + 1 : ℕ) : ℝ) ≤ (Denumerable.eqv ℚ q : ℝ) := Nat.cast_le.mpr hge
        push_cast at hcast
        linarith
      have hval_le : ratEnumFunction q ≤ 1 / ((N : ℝ) + 1) := by
        rw [ratEnumFunction_ratCast]
        exact one_div_le_one_div_of_le (by positivity) hN_le
      rw [Real.dist_eq, sub_zero, abs_of_pos (ratEnumFunction_ratCast_pos q)]
      exact hval_le.trans_lt hN

/-- The continuity locus of `ratEnumFunction` is `{x : ℝ | Irrational x}`. -/
theorem setOf_continuousAt_ratEnumFunction :
    {x : ℝ | ContinuousAt ratEnumFunction x} = {x : ℝ | Irrational x} := by
  ext x
  exact continuousAt_ratEnumFunction_iff

/-- The continuity locus of `ratEnumFunction` equals `(Set.range ((↑) : ℚ → ℝ))ᶜ`. -/
theorem setOf_continuousAt_ratEnumFunction_eq_compl_range :
    {x : ℝ | ContinuousAt ratEnumFunction x} = (Set.range ((↑) : ℚ → ℝ))ᶜ := by
  ext x
  exact continuousAt_ratEnumFunction_iff

/-- `ratEnumFunction` is pointwise discontinuous on `ℝ`. -/
theorem isPointwiseDiscontinuous_ratEnumFunction : IsPointwiseDiscontinuous ratEnumFunction := by
  rw [isPointwiseDiscontinuous_iff, setOf_continuousAt_ratEnumFunction, Metric.dense_iff]
  intro x r hr
  obtain ⟨z, hzirr, hxz, hzr⟩ := exists_irrational_btwn (lt_add_of_pos_right x hr)
  refine ⟨z, ?_, hzirr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
  linarith

/-- `ratEnumFunction` is cliquish on `ℝ`. -/
theorem isCliquish_ratEnumFunction : IsCliquish ratEnumFunction :=
  isPointwiseDiscontinuous_ratEnumFunction.isCliquish

/-- `ratEnumFunction` satisfies `HasHSOP (clo ℝ) ratEnumFunction`. -/
theorem hasHSOP_clo_ratEnumFunction : HasHSOP (clo ℝ) ratEnumFunction :=
  (isCliquish_iff_hasHSOP_clo ratEnumFunction).mp isCliquish_ratEnumFunction

/-- Player II has a winning strategy in `G_1(clo ℝ, ratEnumFunction)`. -/
theorem hasWinningStrategyIIG1_clo_ratEnumFunction :
    HasWinningStrategyIIG1 (clo ℝ) ratEnumFunction :=
  isCliquish_ratEnumFunction.hasWinningStrategyIIG1_clo

/-- Player II has a winning strategy in `G_{<ω}(clo ℝ, ratEnumFunction)`. -/
theorem hasWinningStrategyIIGFin_clo_ratEnumFunction :
    HasWinningStrategyIIGFin (clo ℝ) ratEnumFunction :=
  hasWinningStrategyIIG1_clo_ratEnumFunction.hasWinningStrategyIIGFin

/-- The interior of the continuity locus of `ratEnumFunction` in `ℝ` is empty. -/
theorem interior_continuousAt_ratEnumFunction_eq_empty :
    interior {x : ℝ | ContinuousAt ratEnumFunction x} = ∅ := by
  rw [setOf_continuousAt_ratEnumFunction, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hnhds : {y : ℝ | Irrational y} ∈ 𝓝 x :=
    mem_nhds_iff.mpr ⟨_, interior_subset, isOpen_interior, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have hq_mem : (q : ℝ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]
    linarith
  exact Rat.not_irrational q (hball hq_mem)

/-- `ratEnumFunction` fails the hereditary continuous restriction property (`HasHCRP`) with respect
to `clo ℝ`. -/
theorem not_hasHCRP_clo_ratEnumFunction : ¬ HasHCRP (clo ℝ) ratEnumFunction := by
  intro hhcrp
  have hd := (hasHCRP_clo_iff_dense_interior_continuousAt ratEnumFunction).mp hhcrp
  rw [interior_continuousAt_ratEnumFunction_eq_empty] at hd
  exact Set.not_nonempty_empty hd.nonempty

/-- There exists a cliquish function `f : ℝ → ℝ` that satisfies `HasHSOP (clo ℝ) f` while failing
`HasHCRP (clo ℝ) f`. -/
theorem exists_hasHSOP_not_hasHCRP_clo_real :
    ∃ f : ℝ → ℝ, IsCliquish f ∧ HasHSOP (clo ℝ) f ∧ ¬ HasHCRP (clo ℝ) f :=
  ⟨ratEnumFunction, isCliquish_ratEnumFunction, hasHSOP_clo_ratEnumFunction,
    not_hasHCRP_clo_ratEnumFunction⟩

/-- Dirichlet's indicator function `dirichletIndicator : ℝ → ℝ` is not cliquish. -/
theorem not_isCliquish_dirichletIndicator : ¬ IsCliquish dirichletIndicator := by
  intro hc
  obtain ⟨U, _, hUo, ⟨x, hxU⟩, hdiam⟩ :=
    (isCliquish_iff dirichletIndicator).mp hc isOpen_univ Set.univ_nonempty 1 zero_lt_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU)
  obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  obtain ⟨z, hzirr, hxz, hzr⟩ := exists_irrational_btwn (lt_add_of_pos_right x hr)
  have hqU : (q : ℝ) ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]
    linarith
  have hzU : z ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
    linarith
  have h1_mem : (1 : ℝ) ∈ dirichletIndicator '' U := ⟨q, hqU, dirichletIndicator_ratCast q⟩
  have h0_mem : (0 : ℝ) ∈ dirichletIndicator '' U :=
    ⟨z, hzU, dirichletIndicator_of_irrational hzirr⟩
  have hle : (1 : ENNReal) ≤ Metric.ediam (dirichletIndicator '' U) := by
    calc (1 : ENNReal)
      _ = edist (1 : ℝ) 0 := by rw [edist_dist, Real.dist_eq]; norm_num
      _ ≤ Metric.ediam (dirichletIndicator '' U) := Metric.edist_le_ediam_of_mem h1_mem h0_mem
  have hlt : Metric.ediam (dirichletIndicator '' U) < 1 := by simpa using hdiam
  exact not_lt_of_ge hle hlt

/-- Dirichlet's indicator function `dirichletIndicator : ℝ → ℝ` is not pointwise discontinuous. -/
theorem not_isPointwiseDiscontinuous_dirichletIndicator :
    ¬ IsPointwiseDiscontinuous dirichletIndicator :=
  mt IsPointwiseDiscontinuous.isCliquish not_isCliquish_dirichletIndicator

/-- Dirichlet's indicator function fails `HasHSOP` with respect to `clo ℝ`. -/
theorem not_hasHSOP_clo_dirichletIndicator : ¬ HasHSOP (clo ℝ) dirichletIndicator :=
  mt (isCliquish_iff_hasHSOP_clo dirichletIndicator).mpr not_isCliquish_dirichletIndicator

/-- Player I has a winning strategy in `G_1(clo ℝ, dirichletIndicator)`. -/
theorem hasWinningStrategyIG1_clo_dirichletIndicator :
    HasWinningStrategyIG1 (clo ℝ) dirichletIndicator :=
  hasWinningStrategyIG1_clo_of_not_isCliquish not_isCliquish_dirichletIndicator

/-- Player II does not have a winning strategy in `G_1(clo ℝ, dirichletIndicator)`. -/
theorem not_hasWinningStrategyIIG1_clo_dirichletIndicator :
    ¬ HasWinningStrategyIIG1 (clo ℝ) dirichletIndicator :=
  hasWinningStrategyIG1_clo_dirichletIndicator.not_hasWinningStrategyIIG1

/-- Player I has a winning strategy in the finite-block game `G_{<ω}(clo ℝ, dirichletIndicator)`. -/
theorem hasWinningStrategyIGFin_clo_dirichletIndicator :
    HasWinningStrategyIGFin (clo ℝ) dirichletIndicator :=
  hasWinningStrategyIG1_clo_dirichletIndicator.hasWinningStrategyIGFin

end HCRPAndExamples

end Papers.arxiv_2405_15263

end
