module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import PaperLib.Topology.MetricSpace.CompatibleMetric.HomeomorphInvariance
public import Mathlib.Data.Rat.Floor
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2407_03030.EmbeddingJ

import PaperLib.Topology.Baire.BanachCategory
import Mathlib.Order.Zorn
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Global Isometric Extensor of Metrics, Continuous Pseudometric Extension, and Applications

This module completes the formalization of Yoshito Ishiki's *An isometric extensor of metrics*
(`arXiv:2407.03030v1`) under standard Lean axioms:

1. **Global isometric metric extensor `metricExtensor`**:
   gluing the classwise pullback extensors `extClassMetric` across the partition of
   `CompatibleMetric ↥A` into finite-distance equivalence classes
   `CompatibleMetric.FiniteDistClass ↥A` (with the empty-subspace edge case handled uniformly),
   establishing subspace restriction (`metricExtensor_restrict`), global supremum-metric isometry
   (`edist_metricExtensor`, `isometry_metricExtensor`), preservation of bounded metrics
   (`isBounded_metricExtensor`, `image_metricExtensor_boundedSet_subset`), and preservation of
   complete metrics whenever `X` is completely metrizable (`isComplete_metricExtensor`,
   `image_metricExtensor_completeSet_subset`).
2. **Continuous pseudometric extensor `pseudometricExtensor` and closedness of the image**:
   unique isometric extension of `metricExtensor` from the dense subspace `CompatibleMetric ↥A` to
   the complete space `ContinuousPseudometric ↥A` (`pseudometricExtensor`,
   `pseudometricExtensor_toContinuousPseudometric`, `pseudometricExtensor_restrict`,
   `isometry_pseudometricExtensor`, `pseudometricExtensor_unique`), the intersection formula
   `range_toContinuousPseudometric_metricExtensor_eq_inter`, and closedness of the image
   `Set.range (metricExtensor hA)` in `CompatibleMetric X` (`isClosed_range_metricExtensor`,
   `isClosedEmbedding_metricExtensor`), packaged in `exists_isometric_extensor` and
   `exists_isometric_extensor_of_isCompletelyMetrizableSpace`.
3. **Counterexample to unconditional completeness preservation when `X` is not completely
   metrizable**:
   for `X = ℚ` and the closed discrete subset `A = Set.range (Int.cast : ℤ → ℚ)`,
   `CompatibleMetric.completeSet ↥A` is nonempty whereas `CompatibleMetric.completeSet ℚ = ∅`
   (`not_isCompletelyMetrizableSpace_rat`, `completeSet_rat_eq_empty`,
   `not_exists_extensor_completeSet_subset_rat_intRange`).
4. **Concrete intended-domain non-vacuity witness on `X = ℝ`, `A = Set.Ici (0 : ℝ)`**:
   simultaneous extension of bounded complete, unbounded complete, and bounded incomplete
   compatible metrics across distinct finite-distance classes together with a genuine non-metric
   continuous pseudometric (`metricExtensor_real_Ici_joint_witness`).
5. **Conditional separability consequence of Ishiki's uncountable-discrete conjecture**:
   every non-separable metrizable space contains a closed discrete subset of cardinality `ℵ₁`
   (`exists_isClosed_discrete_card_aleph_one_of_not_separableSpace`), hence assuming
   `CompatibleMetric.UncountableDiscreteConjecture`, complete metrizability of `CompatibleMetric X`
   implies separability of `X`
   (`separableSpace_of_isCompletelyMetrizableSpace_compatibleMetric`).

## Main declarations

- `Papers.arxiv_2407_03030.metricExtensor`,
  `Papers.arxiv_2407_03030.metricExtensor_restrict`,
  `Papers.arxiv_2407_03030.edist_metricExtensor`,
  `Papers.arxiv_2407_03030.isometry_metricExtensor`,
  `Papers.arxiv_2407_03030.isBounded_metricExtensor`,
  `Papers.arxiv_2407_03030.image_metricExtensor_boundedSet_subset`,
  `Papers.arxiv_2407_03030.isComplete_metricExtensor`,
  `Papers.arxiv_2407_03030.image_metricExtensor_completeSet_subset`.
- `Papers.arxiv_2407_03030.pseudometricExtensor`,
  `Papers.arxiv_2407_03030.pseudometricExtensor_toContinuousPseudometric`,
  `Papers.arxiv_2407_03030.pseudometricExtensor_restrict`,
  `Papers.arxiv_2407_03030.edist_pseudometricExtensor`,
  `Papers.arxiv_2407_03030.isometry_pseudometricExtensor`,
  `Papers.arxiv_2407_03030.pseudometricExtensor_unique`,
  `Papers.arxiv_2407_03030.range_toContinuousPseudometric_metricExtensor_eq_inter`,
  `Papers.arxiv_2407_03030.isClosed_range_metricExtensor`,
  `Papers.arxiv_2407_03030.isClosedEmbedding_metricExtensor`,
  `Papers.arxiv_2407_03030.exists_isometric_extensor`,
  `Papers.arxiv_2407_03030.exists_isometric_extensor_of_isCompletelyMetrizableSpace`.
- `Papers.arxiv_2407_03030.ratIntRange`,
  `Papers.arxiv_2407_03030.isClosed_ratIntRange`,
  `Papers.arxiv_2407_03030.completeSet_ratIntRange_nonempty`,
  `Papers.arxiv_2407_03030.not_isCompletelyMetrizableSpace_rat`,
  `Papers.arxiv_2407_03030.completeSet_rat_eq_empty`,
  `Papers.arxiv_2407_03030.not_exists_extensor_completeSet_subset_rat_intRange`.
- `Papers.arxiv_2407_03030.metricExtensor_real_Ici_joint_witness`.
- `Papers.arxiv_2407_03030.exists_isClosed_discrete_card_aleph_one_of_not_separableSpace`,
  `Papers.arxiv_2407_03030.separableSpace_of_isCompletelyMetrizableSpace_compatibleMetric`.

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v1`.
- Section 1 (`extmet.tex` lines 905–957) and Section 4 (`extmet.tex` lines 5992–6167),
  Theorem 1.1:
  - `(1)`: `metricExtensor_restrict`.
  - `(2)`: `edist_metricExtensor`, `isometry_metricExtensor`.
  - `(3)`: `isBounded_metricExtensor`,
    `image_metricExtensor_boundedSet_subset`.
  - `(4)`: `isComplete_metricExtensor`,
    `image_metricExtensor_completeSet_subset`, and counterexample
    `not_exists_extensor_completeSet_subset_rat_intRange`.
  - Continuous pseudometric extension and closedness of `E(Met(A))` (`extmet.tex` lines 945–956 and
    6116–6167): `pseudometricExtensor`, `pseudometricExtensor_toContinuousPseudometric`,
    `pseudometricExtensor_restrict`, `isometry_pseudometricExtensor`,
    `range_toContinuousPseudometric_metricExtensor_eq_inter`, `isClosed_range_metricExtensor`,
    `isClosedEmbedding_metricExtensor`, `exists_isometric_extensor`,
    `exists_isometric_extensor_of_isCompletelyMetrizableSpace`.
- Section 5 (`extmet.tex` lines 6220–6261), conditional consequence of Conjecture 5.1:
  `exists_isClosed_discrete_card_aleph_one_of_not_separableSpace`,
  `separableSpace_of_isCompletelyMetrizableSpace_compatibleMetric`.

## Formalization Notes

- In Theorem 1.1(4) of `arXiv:2407.03030v1`, the inclusion
  $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$ is stated assuming only that $X$ is metrizable.
  However, if $X$ is metrizable but not completely metrizable (so $\mathrm{Comp}(X) = \emptyset$)
  while $A$ is a nonempty closed completely metrizable subset (so
  $\mathrm{Comp}(A) \neq \emptyset$),
  no map $E \colon \mathrm{Met}(A) \to \mathrm{Met}(X)$ can satisfy
  $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$, and the proof of Proposition 4.9 implicitly
  chooses a complete ambient metric $w \in \mathrm{Comp}(X)$ extending $m \in \mathrm{Comp}(A)$
  via Bacon's theorem. Theorem
  `not_exists_extensor_completeSet_subset_rat_intRange` disproves the unconditional inclusion on
  $X = \mathbb{Q}$ with $A = \mathbb{Z}$, while `metricExtensor` is defined for all metrizable $X$
  and proves `image_metricExtensor_completeSet_subset` whenever `IsCompletelyMetrizableSpace X`.
-/

public section

open Filter Function PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped Cardinal ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u

/-! ### 1. Gluing Classwise Extensors into the Global Metric Extensor -/

section MetricExtensorHelpers

private lemma edist_restrict_le_edist {X : Type*} [TopologicalSpace X]
    (w₁ w₂ : CompatibleMetric X) (s : Set X) :
    edist (w₁.restrict s) (w₂.restrict s) ≤ edist w₁ w₂ := by
  rw [← CompatibleMetric.isometry_toContinuousPseudometric.edist_eq,
    ← CompatibleMetric.isometry_toContinuousPseudometric.edist_eq,
    CompatibleMetric.toContinuousPseudometric_restrict,
    CompatibleMetric.toContinuousPseudometric_restrict]
  exact ContinuousPseudometric.edist_restrict_le _ _ s

private lemma continuous_continuousPseudometric_restrict {X : Type*} [TopologicalSpace X]
    (s : Set X) :
    Continuous (fun ψ : ContinuousPseudometric X ↦ ψ.restrict s) := by
  rw [EMetric.continuous_iff]
  intro ψ ε hε
  exact ⟨ε, hε, fun φ hφ ↦ (ContinuousPseudometric.edist_restrict_le φ ψ s).trans_lt hφ⟩

private lemma exists_defaultMetric (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ w : CompatibleMetric X,
      w.IsBounded Set.univ ∧ (IsCompletelyMetrizableSpace X → w.IsComplete) := by
  obtain ⟨d₀⟩ := (CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
  by_cases hcm : IsCompletelyMetrizableSpace X
  · obtain ⟨m, -, hm_comp⟩ := (CompatibleMetric.FiniteDistClass.mk d₀).exists_isComplete
    exact ⟨m.minConst zero_lt_one, m.isBounded_univ_minConst zero_lt_one,
      fun _ ↦ hm_comp.minConst zero_lt_one⟩
  · exact ⟨d₀.minConst zero_lt_one, d₀.isBounded_univ_minConst zero_lt_one,
      fun h ↦ (hcm h).elim⟩

private noncomputable def defaultMetric (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    CompatibleMetric X :=
  (exists_defaultMetric X).choose

private lemma defaultMetric_isBounded (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    (defaultMetric X).IsBounded Set.univ :=
  (exists_defaultMetric X).choose_spec.1

private lemma defaultMetric_isComplete (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    (hcm : IsCompletelyMetrizableSpace X) : (defaultMetric X).IsComplete :=
  (exists_defaultMetric X).choose_spec.2 hcm

end MetricExtensorHelpers

section MetricExtensor

variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {A : Set X}

private lemma exists_classBaseMetric (hA : IsClosed A)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    ∃ (m : CompatibleMetric ↥A) (w : CompatibleMetric X),
      m ∈ ℭ ∧ w.restrict A = m ∧ (IsCompletelyMetrizableSpace X → w.IsComplete) := by
  by_cases hcm : IsCompletelyMetrizableSpace X
  · have _ : IsCompletelyMetrizableSpace ↥A := hA.isCompletelyMetrizableSpace
    obtain ⟨m, hm, hm_comp⟩ := ℭ.exists_isComplete
    obtain ⟨w, hw_comp, hw_res⟩ :=
      CompatibleMetric.exists_isComplete_restrict_eq_of_isClosed hA hm_comp
    exact ⟨m, w, hm, hw_res, fun _ ↦ hw_comp⟩
  · obtain ⟨m, hm⟩ := ℭ.nonempty
    obtain ⟨w, hw_res⟩ := CompatibleMetric.exists_restrict_eq_of_isClosed hA m
    exact ⟨m, w, hm, hw_res, fun h ↦ (hcm h).elim⟩

private noncomputable def classBaseM (hA : IsClosed A)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) : CompatibleMetric ↥A :=
  (exists_classBaseMetric hA ℭ).choose

private noncomputable def classBaseW (hA : IsClosed A)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) : CompatibleMetric X :=
  (exists_classBaseMetric hA ℭ).choose_spec.choose

private lemma classBaseM_mem (hA : IsClosed A) (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    classBaseM hA ℭ ∈ ℭ :=
  (exists_classBaseMetric hA ℭ).choose_spec.choose_spec.1

private lemma classBaseW_restrict (hA : IsClosed A) (ℭ : CompatibleMetric.FiniteDistClass ↥A) :
    (classBaseW hA ℭ).restrict A = classBaseM hA ℭ :=
  (exists_classBaseMetric hA ℭ).choose_spec.choose_spec.2.1

private lemma classBaseW_isComplete (hA : IsClosed A) (ℭ : CompatibleMetric.FiniteDistClass ↥A)
    (hcm : IsCompletelyMetrizableSpace X) : (classBaseW hA ℭ).IsComplete :=
  (exists_classBaseMetric hA ℭ).choose_spec.choose_spec.2.2 hcm

private noncomputable def classWD (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ) :
    WDCollection X A s (classBaseW hA ℭ) :=
  (exists_strong_wdCollection hA hAne (classBaseW hA ℭ) s).choose

private lemma classWD_isStrong (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ) :
    (classWD hA hAne ℭ s).IsStrong :=
  (exists_strong_wdCollection hA hAne (classBaseW hA ℭ) s).choose_spec

private noncomputable def classSupPart (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ) :
    (classWD hA hAne ℭ s).cover → C(X, ℝ) :=
  ((classWD hA hAne ℭ s).exists_supPartition hA).choose

private lemma classSupPart_range (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ)
    (O : (classWD hA hAne ℭ s).cover) (x : X) :
    classSupPart hA hAne ℭ s O x ∈ Set.Icc (0 : ℝ) 1 :=
  ((classWD hA hAne ℭ s).exists_supPartition hA).choose_spec.1 O x

private lemma classSupPart_supp (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ)
    (O : (classWD hA hAne ℭ s).cover) :
    Function.support (classSupPart hA hAne ℭ s O) =
      Function.support ((classWD hA hAne ℭ s).partFun O) :=
  ((classWD hA hAne ℭ s).exists_supPartition hA).choose_spec.2.1 O

private lemma classSupPart_one (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) (s : ℕ) :
    ∀ x ∈ Aᶜ, ∃ O : (classWD hA hAne ℭ s).cover, classSupPart hA hAne ℭ s O x = 1 :=
  ((classWD hA hAne ℭ s).exists_supPartition hA).choose_spec.2.2

private noncomputable def classExtensor (hA : IsClosed A) (hAne : A.Nonempty)
    (ℭ : CompatibleMetric.FiniteDistClass ↥A) {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    CompatibleMetric X :=
  extClassMetric hA hAne (classBaseM_mem hA ℭ) (classBaseW_restrict hA ℭ)
    (classWD hA hAne ℭ) (classWD_isStrong hA hAne ℭ)
    (classSupPart hA hAne ℭ) (classSupPart_range hA hAne ℭ)
    (classSupPart_supp hA hAne ℭ) (classSupPart_one hA hAne ℭ) hd

private lemma classExtensor_congr (hA : IsClosed A) (hAne : A.Nonempty)
    {ℭ₁ ℭ₂ : CompatibleMetric.FiniteDistClass ↥A} (hℭ : ℭ₁ = ℭ₂)
    {e : CompatibleMetric ↥A} (he₁ : e ∈ ℭ₁) (he₂ : e ∈ ℭ₂) :
    classExtensor hA hAne ℭ₁ he₁ = classExtensor hA hAne ℭ₂ he₂ := by
  subst hℭ
  rfl

/-- Global isometric metric extensor `E : CompatibleMetric ↥A → CompatibleMetric X` associated to a
closed subset `A` of a metrizable space `X`, gluing the classwise pullback operators across the
finite-distance equivalence classes of `CompatibleMetric ↥A`. -/
noncomputable def metricExtensor (hA : IsClosed A) (d : CompatibleMetric ↥A) :
    CompatibleMetric X := by
  classical
  exact if hAne : A.Nonempty then
    classExtensor hA hAne (CompatibleMetric.FiniteDistClass.mk d)
      (CompatibleMetric.FiniteDistClass.self_mem_mk d)
  else
    defaultMetric X

/-- Restricting `metricExtensor hA d` to `A` recovers `d`. -/
@[simp]
theorem metricExtensor_restrict (hA : IsClosed A) (d : CompatibleMetric ↥A) :
    (metricExtensor hA d).restrict A = d := by
  classical
  unfold metricExtensor
  split_ifs with hAne
  · exact extClassMetric_restrict hA hAne _ _ _ _ _ _ _ _ _
  · ext x
    exact (hAne ⟨x.1, x.2⟩).elim

/-- `metricExtensor hA` preserves the extended supremum distance between all pairs of compatible
metrics on `↥A`. -/
theorem edist_metricExtensor (hA : IsClosed A) (d e : CompatibleMetric ↥A) :
    edist (metricExtensor hA d) (metricExtensor hA e) = edist d e := by
  classical
  by_cases hAne : A.Nonempty
  · by_cases hfin : edist e d < ⊤
    · have he_mem : e ∈ CompatibleMetric.FiniteDistClass.mk d :=
        CompatibleMetric.FiniteDistClass.mem_mk_iff.mpr hfin
      have hclass :
          CompatibleMetric.FiniteDistClass.mk e = CompatibleMetric.FiniteDistClass.mk d :=
        CompatibleMetric.FiniteDistClass.eq_of_mem
          (CompatibleMetric.FiniteDistClass.self_mem_mk e) he_mem
      have hEq : metricExtensor hA e =
          classExtensor hA hAne (CompatibleMetric.FiniteDistClass.mk d) he_mem := by
        unfold metricExtensor
        split_ifs
        exact classExtensor_congr hA hAne hclass _ he_mem
      have hdEq : metricExtensor hA d =
          classExtensor hA hAne (CompatibleMetric.FiniteDistClass.mk d)
            (CompatibleMetric.FiniteDistClass.self_mem_mk d) := by
        unfold metricExtensor
        split_ifs
        rfl
      rw [hdEq, hEq]
      exact edist_extClassMetric hA hAne _ _ _ _ _ _ _ _ _ he_mem
    · have hde_top : edist d e = ⊤ := by
        rw [edist_comm]
        exact top_unique (le_of_not_gt hfin)
      have hle : edist d e ≤ edist (metricExtensor hA d) (metricExtensor hA e) := by
        conv_lhs => rw [← metricExtensor_restrict hA d, ← metricExtensor_restrict hA e]
        exact edist_restrict_le_edist (metricExtensor hA d) (metricExtensor hA e) A
      rw [hde_top] at hle ⊢
      exact top_unique hle
  · have hsub : d = e := by
      ext x
      exact (hAne ⟨x.1, x.2⟩).elim
    subst hsub
    simp

/-- `metricExtensor hA : CompatibleMetric ↥A → CompatibleMetric X` is an isometric embedding with
respect to the supremum extended metrics. -/
theorem isometry_metricExtensor (hA : IsClosed A) :
    Isometry (metricExtensor hA) :=
  fun d e ↦ edist_metricExtensor hA d e

/-- `metricExtensor hA` maps every bounded compatible metric on `↥A` to a bounded compatible metric
on `X`. -/
theorem isBounded_metricExtensor (hA : IsClosed A) {d : CompatibleMetric ↥A}
    (hbd : d.IsBounded Set.univ) :
    (metricExtensor hA d).IsBounded Set.univ := by
  classical
  unfold metricExtensor
  split_ifs with hAne
  · exact isBounded_extClassMetric hA hAne _ _ _ _ _ _ _ _ _ hbd
  · exact defaultMetric_isBounded X

/-- Set-inclusion form of boundedness preservation:
`metricExtensor hA '' CompatibleMetric.boundedSet ↥A ⊆ CompatibleMetric.boundedSet X`. -/
theorem image_metricExtensor_boundedSet_subset (hA : IsClosed A) :
    metricExtensor hA '' CompatibleMetric.boundedSet ↥A ⊆ CompatibleMetric.boundedSet X := by
  rintro _ ⟨d, hd, rfl⟩
  exact isBounded_metricExtensor hA hd

/-- When `X` is completely metrizable, `metricExtensor hA` maps every complete compatible metric on
`↥A` to a complete compatible metric on `X`. -/
theorem isComplete_metricExtensor (hA : IsClosed A) (hcm : IsCompletelyMetrizableSpace X)
    {d : CompatibleMetric ↥A} (hd : d.IsComplete) :
    (metricExtensor hA d).IsComplete := by
  classical
  unfold metricExtensor
  split_ifs with hAne
  · exact isComplete_extClassMetric hA hAne _ _ (classBaseW_isComplete hA _ hcm)
      _ _ _ _ _ _ _ hd
  · exact defaultMetric_isComplete X hcm

/-- Set-inclusion form of completeness preservation on completely metrizable ambient spaces:
`metricExtensor hA '' CompatibleMetric.completeSet ↥A ⊆ CompatibleMetric.completeSet X`. -/
theorem image_metricExtensor_completeSet_subset (hA : IsClosed A)
    (hcm : IsCompletelyMetrizableSpace X) :
    metricExtensor hA '' CompatibleMetric.completeSet ↥A ⊆ CompatibleMetric.completeSet X := by
  rintro _ ⟨d, hd, rfl⟩
  exact isComplete_metricExtensor hA hcm hd

end MetricExtensor

/-! ### 2. Isometric Extension to Continuous Pseudometrics and Closedness of the Image -/

section PseudometricExtensor

variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {A : Set X}

private lemma isDenseInducing_toContinuousPseudometric (Y : Type*) [TopologicalSpace Y]
    [MetrizableSpace Y] :
    IsDenseInducing (CompatibleMetric.toContinuousPseudometric (X := Y)) :=
  CompatibleMetric.isometry_toContinuousPseudometric.isUniformInducing.isDenseInducing
    CompatibleMetric.denseRange_toContinuousPseudometric

/-- Isometric extensor `Ẽ : ContinuousPseudometric ↥A → ContinuousPseudometric X` extending
`metricExtensor hA` from the dense subspace `CompatibleMetric ↥A` to `ContinuousPseudometric ↥A`. -/
noncomputable def pseudometricExtensor (hA : IsClosed A) :
    ContinuousPseudometric ↥A → ContinuousPseudometric X :=
  (isDenseInducing_toContinuousPseudometric ↥A).extend
    (fun d ↦ (metricExtensor hA d).toContinuousPseudometric)

/-- `pseudometricExtensor hA` agrees with `metricExtensor hA` on `CompatibleMetric ↥A`. -/
@[simp]
theorem pseudometricExtensor_toContinuousPseudometric (hA : IsClosed A)
    (d : CompatibleMetric ↥A) :
    pseudometricExtensor hA d.toContinuousPseudometric =
      (metricExtensor hA d).toContinuousPseudometric := by
  have hiso : Isometry (fun d : CompatibleMetric ↥A ↦
      (metricExtensor hA d).toContinuousPseudometric) :=
    CompatibleMetric.isometry_toContinuousPseudometric.comp (isometry_metricExtensor hA)
  exact uniformly_extend_of_ind
    CompatibleMetric.isometry_toContinuousPseudometric.isUniformInducing
    CompatibleMetric.denseRange_toContinuousPseudometric
    hiso.uniformContinuous d

/-- Uniform continuity of `pseudometricExtensor hA`. -/
theorem uniformContinuous_pseudometricExtensor (hA : IsClosed A) :
    UniformContinuous (pseudometricExtensor hA) := by
  have hiso : Isometry (fun d : CompatibleMetric ↥A ↦
      (metricExtensor hA d).toContinuousPseudometric) :=
    CompatibleMetric.isometry_toContinuousPseudometric.comp (isometry_metricExtensor hA)
  exact uniformContinuous_uniformly_extend
    CompatibleMetric.isometry_toContinuousPseudometric.isUniformInducing
    CompatibleMetric.denseRange_toContinuousPseudometric
    hiso.uniformContinuous

/-- Continuity of `pseudometricExtensor hA`. -/
theorem continuous_pseudometricExtensor (hA : IsClosed A) :
    Continuous (pseudometricExtensor hA) :=
  (uniformContinuous_pseudometricExtensor hA).continuous

/-- Uniqueness of `pseudometricExtensor hA` as a continuous extension of `metricExtensor hA` from
`CompatibleMetric ↥A` to `ContinuousPseudometric ↥A`. -/
theorem pseudometricExtensor_unique (hA : IsClosed A)
    {G : ContinuousPseudometric ↥A → ContinuousPseudometric X}
    (hG_ext : ∀ d : CompatibleMetric ↥A,
      G d.toContinuousPseudometric = (metricExtensor hA d).toContinuousPseudometric)
    (hG_cont : Continuous G) :
    pseudometricExtensor hA = G :=
  uniformly_extend_unique
    CompatibleMetric.isometry_toContinuousPseudometric.isUniformInducing
    CompatibleMetric.denseRange_toContinuousPseudometric
    hG_ext hG_cont

/-- Restricting `pseudometricExtensor hA ψ` to `A` recovers `ψ` for every continuous pseudometric
`ψ` on `↥A`. -/
@[simp]
theorem pseudometricExtensor_restrict (hA : IsClosed A) (ψ : ContinuousPseudometric ↥A) :
    (pseudometricExtensor hA ψ).restrict A = ψ := by
  have hEq : (fun φ : ContinuousPseudometric ↥A ↦ (pseudometricExtensor hA φ).restrict A) = id := by
    refine CompatibleMetric.denseRange_toContinuousPseudometric.equalizer
      ((continuous_continuousPseudometric_restrict A).comp (continuous_pseudometricExtensor hA))
      continuous_id ?_
    ext d x y
    simp [← CompatibleMetric.toContinuousPseudometric_restrict]
  exact congrFun hEq ψ

/-- `pseudometricExtensor hA` preserves the extended supremum distance on
`ContinuousPseudometric ↥A`. -/
theorem edist_pseudometricExtensor (hA : IsClosed A) (ψ φ : ContinuousPseudometric ↥A) :
    edist (pseudometricExtensor hA ψ) (pseudometricExtensor hA φ) = edist ψ φ := by
  have hdense : DenseRange (Prod.map
      (CompatibleMetric.toContinuousPseudometric (X := ↥A))
      (CompatibleMetric.toContinuousPseudometric (X := ↥A))) :=
    CompatibleMetric.denseRange_toContinuousPseudometric.prodMap
      CompatibleMetric.denseRange_toContinuousPseudometric
  have hEq :
      (fun p : ContinuousPseudometric ↥A × ContinuousPseudometric ↥A ↦
        edist (pseudometricExtensor hA p.1) (pseudometricExtensor hA p.2)) =
      (fun p : ContinuousPseudometric ↥A × ContinuousPseudometric ↥A ↦ edist p.1 p.2) := by
    refine hdense.equalizer
      (continuous_edist.comp
        ((continuous_pseudometricExtensor hA).prodMap (continuous_pseudometricExtensor hA)))
      continuous_edist ?_
    ext ⟨d, e⟩
    simp only [Function.comp_apply, Prod.map_apply, pseudometricExtensor_toContinuousPseudometric,
      CompatibleMetric.isometry_toContinuousPseudometric.edist_eq, edist_metricExtensor]
  exact congrFun hEq (ψ, φ)

/-- `pseudometricExtensor hA` is an isometric embedding from `ContinuousPseudometric ↥A` into
`ContinuousPseudometric X`. -/
theorem isometry_pseudometricExtensor (hA : IsClosed A) :
    Isometry (pseudometricExtensor hA) :=
  fun ψ φ ↦ edist_pseudometricExtensor hA ψ φ

/-- Exact intersection identity `Ẽ(Met(A)) = Ẽ(CPM(A)) ∩ Met(X)` inside
`ContinuousPseudometric X`. -/
theorem range_toContinuousPseudometric_metricExtensor_eq_inter (hA : IsClosed A) :
    Set.range (fun d : CompatibleMetric ↥A ↦
        pseudometricExtensor hA d.toContinuousPseudometric) =
      Set.range (pseudometricExtensor hA) ∩
        Set.range (CompatibleMetric.toContinuousPseudometric (X := X)) := by
  ext χ
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d.toContinuousPseudometric, rfl⟩,
      ⟨metricExtensor hA d, (pseudometricExtensor_toContinuousPseudometric hA d).symm⟩⟩
  · rintro ⟨⟨ψ, rfl⟩, ⟨e, he⟩⟩
    have hψ : ψ = (e.restrict A).toContinuousPseudometric := by
      calc
        ψ = (pseudometricExtensor hA ψ).restrict A := (pseudometricExtensor_restrict hA ψ).symm
        _ = e.toContinuousPseudometric.restrict A := by rw [he]
        _ = (e.restrict A).toContinuousPseudometric :=
          (CompatibleMetric.toContinuousPseudometric_restrict e A).symm
    exact ⟨e.restrict A, by rw [hψ]⟩

/-- The preimage of `Set.range (pseudometricExtensor hA)` under
`CompatibleMetric.toContinuousPseudometric` equals `Set.range (metricExtensor hA)`. -/
theorem preimage_toContinuousPseudometric_range_pseudometricExtensor (hA : IsClosed A) :
    CompatibleMetric.toContinuousPseudometric ⁻¹' Set.range (pseudometricExtensor hA) =
      Set.range (metricExtensor hA) := by
  ext e
  constructor
  · rintro ⟨ψ, hψ⟩
    have hψ_eq : ψ = (e.restrict A).toContinuousPseudometric := by
      calc
        ψ = (pseudometricExtensor hA ψ).restrict A := (pseudometricExtensor_restrict hA ψ).symm
        _ = e.toContinuousPseudometric.restrict A := by rw [hψ]
        _ = (e.restrict A).toContinuousPseudometric :=
          (CompatibleMetric.toContinuousPseudometric_restrict e A).symm
    refine ⟨e.restrict A, CompatibleMetric.isometry_toContinuousPseudometric.injective ?_⟩
    rw [← pseudometricExtensor_toContinuousPseudometric hA (e.restrict A), ← hψ_eq, hψ]
  · rintro ⟨d, rfl⟩
    exact ⟨d.toContinuousPseudometric, pseudometricExtensor_toContinuousPseudometric hA d⟩

/-- The image `Set.range (pseudometricExtensor hA)` is closed in `ContinuousPseudometric X`. -/
theorem isClosed_range_pseudometricExtensor (hA : IsClosed A) :
    IsClosed (Set.range (pseudometricExtensor hA)) :=
  ((completeSpace_iff_isComplete_range
    (isometry_pseudometricExtensor hA).isUniformInducing).mp inferInstance).isClosed

/-- `pseudometricExtensor hA` is a closed topological embedding. -/
theorem isClosedEmbedding_pseudometricExtensor (hA : IsClosed A) :
    Topology.IsClosedEmbedding (pseudometricExtensor hA) :=
  ⟨(isometry_pseudometricExtensor hA).isEmbedding, isClosed_range_pseudometricExtensor hA⟩

/-- The image `Set.range (metricExtensor hA)` is closed in `CompatibleMetric X`. -/
theorem isClosed_range_metricExtensor (hA : IsClosed A) :
    IsClosed (Set.range (metricExtensor hA)) := by
  rw [← preimage_toContinuousPseudometric_range_pseudometricExtensor hA]
  exact (isClosed_range_pseudometricExtensor hA).preimage
    CompatibleMetric.isometry_toContinuousPseudometric.continuous

/-- `metricExtensor hA` is a closed topological embedding from `CompatibleMetric ↥A` into
`CompatibleMetric X`. -/
theorem isClosedEmbedding_metricExtensor (hA : IsClosed A) :
    Topology.IsClosedEmbedding (metricExtensor hA) :=
  ⟨(isometry_metricExtensor hA).isEmbedding, isClosed_range_metricExtensor hA⟩

end PseudometricExtensor

/-- Combined existence statement for the isometric extensor of compatible metrics and continuous
pseudometrics on a closed subset `A` of a metrizable space `X`. -/
theorem exists_isometric_extensor {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    {A : Set X} (hA : IsClosed A) :
    ∃ (E : CompatibleMetric ↥A → CompatibleMetric X)
      (Etilde : ContinuousPseudometric ↥A → ContinuousPseudometric X),
      (∀ d : CompatibleMetric ↥A, (E d).restrict A = d) ∧
      Isometry E ∧
      E '' CompatibleMetric.boundedSet ↥A ⊆ CompatibleMetric.boundedSet X ∧
      (IsCompletelyMetrizableSpace X →
        E '' CompatibleMetric.completeSet ↥A ⊆ CompatibleMetric.completeSet X) ∧
      (∀ ψ : ContinuousPseudometric ↥A, (Etilde ψ).restrict A = ψ) ∧
      Isometry Etilde ∧
      (∀ d : CompatibleMetric ↥A,
        Etilde d.toContinuousPseudometric = (E d).toContinuousPseudometric) ∧
      Set.range (fun d : CompatibleMetric ↥A ↦ Etilde d.toContinuousPseudometric) =
        Set.range Etilde ∩ Set.range (CompatibleMetric.toContinuousPseudometric (X := X)) ∧
      IsClosed (Set.range E) :=
  ⟨metricExtensor hA, pseudometricExtensor hA,
    metricExtensor_restrict hA,
    isometry_metricExtensor hA,
    image_metricExtensor_boundedSet_subset hA,
    image_metricExtensor_completeSet_subset hA,
    pseudometricExtensor_restrict hA,
    isometry_pseudometricExtensor hA,
    pseudometricExtensor_toContinuousPseudometric hA,
    range_toContinuousPseudometric_metricExtensor_eq_inter hA,
    isClosed_range_metricExtensor hA⟩

/-- Specialization of `exists_isometric_extensor` to completely metrizable ambient spaces `X`,
yielding unconditional inclusion `E '' completeSet ↥A ⊆ completeSet X`. -/
theorem exists_isometric_extensor_of_isCompletelyMetrizableSpace {X : Type u}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] {A : Set X} (hA : IsClosed A) :
    ∃ (E : CompatibleMetric ↥A → CompatibleMetric X)
      (Etilde : ContinuousPseudometric ↥A → ContinuousPseudometric X),
      (∀ d : CompatibleMetric ↥A, (E d).restrict A = d) ∧
      Isometry E ∧
      E '' CompatibleMetric.boundedSet ↥A ⊆ CompatibleMetric.boundedSet X ∧
      E '' CompatibleMetric.completeSet ↥A ⊆ CompatibleMetric.completeSet X ∧
      (∀ ψ : ContinuousPseudometric ↥A, (Etilde ψ).restrict A = ψ) ∧
      Isometry Etilde ∧
      (∀ d : CompatibleMetric ↥A,
        Etilde d.toContinuousPseudometric = (E d).toContinuousPseudometric) ∧
      Set.range (fun d : CompatibleMetric ↥A ↦ Etilde d.toContinuousPseudometric) =
        Set.range Etilde ∩ Set.range (CompatibleMetric.toContinuousPseudometric (X := X)) ∧
      IsClosed (Set.range E) :=
  ⟨metricExtensor hA, pseudometricExtensor hA,
    metricExtensor_restrict hA,
    isometry_metricExtensor hA,
    image_metricExtensor_boundedSet_subset hA,
    image_metricExtensor_completeSet_subset hA inferInstance,
    pseudometricExtensor_restrict hA,
    isometry_pseudometricExtensor hA,
    pseudometricExtensor_toContinuousPseudometric hA,
    range_toContinuousPseudometric_metricExtensor_eq_inter hA,
    isClosed_range_metricExtensor hA⟩

/-! ### 3. Counterexample to Unconditional Completeness Preservation on $X = \mathbb{Q}$ -/

section RatCounterexample

/-- The integer subset `Set.range (Int.cast : ℤ → ℚ)` inside `ℚ`. -/
def ratIntRange : Set ℚ := Set.range (Int.cast : ℤ → ℚ)

/-- `ratIntRange` is nonempty. -/
theorem ratIntRange_nonempty : ratIntRange.Nonempty := ⟨0, 0, Int.cast_zero⟩

/-- `ratIntRange` is closed in `ℚ`. -/
theorem isClosed_ratIntRange : IsClosed ratIntRange := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro q hq
  let n : ℤ := ⌊q⌋
  have hnq : (n : ℚ) < q := by
    refine lt_of_le_of_ne (Int.floor_le q) fun hEq ↦ hq ⟨n, hEq⟩
  have hqn1 : q < (n : ℚ) + 1 := Int.lt_floor_add_one q
  let r : ℝ := min ((q : ℝ) - (n : ℝ)) (((n : ℝ) + 1) - (q : ℝ))
  have hr_pos : 0 < r := by
    refine lt_min ?_ ?_
    · exact sub_pos.mpr (by exact_mod_cast hnq)
    · exact sub_pos.mpr (by exact_mod_cast hqn1)
  refine ⟨r, hr_pos, fun p hp hp_mem ↦ ?_⟩
  rcases hp_mem with ⟨m, rfl⟩
  rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_intCast, abs_lt] at hp
  by_cases hmn : m ≤ n
  · have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hr_le : r ≤ (q : ℝ) - (n : ℝ) := min_le_left _ _
    linarith [hp.1]
  · have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by
      have h1 : n + 1 ≤ m := by omega
      exact_mod_cast h1
    have hr_le : r ≤ ((n : ℝ) + 1) - (q : ℝ) := min_le_right _ _
    linarith [hp.2]

/-- The standard restricted metric on `ratIntRange` is complete, so
`CompatibleMetric.completeSet ↥ratIntRange` is nonempty. -/
theorem completeSet_ratIntRange_nonempty :
    (CompatibleMetric.completeSet ↥ratIntRange).Nonempty := by
  let dℤ : CompatibleMetric ↥ratIntRange := (CompatibleMetric.ofSelf ℚ).restrict ratIntRange
  refine ⟨dℤ, ?_⟩
  rw [CompatibleMetric.mem_completeSet_iff, CompatibleMetric.isComplete_iff]
  refine @Metric.complete_of_cauchySeq_tendsto ↥ratIntRange dℤ.toMetricSpace.toPseudoMetricSpace
    fun u hu ↦ ?_
  obtain ⟨N, hN⟩ :=
    (@Metric.cauchySeq_iff ↥ratIntRange ℕ dℤ.toMetricSpace.toPseudoMetricSpace _ _ u).mp hu
      (1 / 2 : ℝ) (by positivity)
  have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
    by_contra hne
    rcases (u k).2 with ⟨mk, hmk⟩
    rcases (u N).2 with ⟨mN, hmN⟩
    have hm_ne : mk ≠ mN := fun hEq ↦ hne (Subtype.ext (by rw [← hmk, ← hmN, hEq]))
    have h1 : (1 : ℝ) ≤ |(mk : ℝ) - (mN : ℝ)| := by
      have hsub : (1 : ℤ) ≤ |mk - mN| := Int.one_le_abs (sub_ne_zero.mpr hm_ne)
      have hcast : ((|mk - mN| : ℤ) : ℝ) = |(mk : ℝ) - (mN : ℝ)| := by
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hsub
    have hdist_lt : dℤ (u k) (u N) < 1 / 2 := hN k hk N le_rfl
    have hdist_eq : dℤ (u k) (u N) = |(mk : ℝ) - (mN : ℝ)| := by
      change Dist.dist (u k).1 (u N).1 = _
      rw [← hmk, ← hmN, Rat.dist_eq]
      push_cast
      rfl
    linarith
  exact ⟨u N, tendsto_atTop_of_eventually_const hconst⟩

/-- `ℚ` with its standard order/metric topology is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace_rat : ¬ IsCompletelyMetrizableSpace ℚ := fun hcm ↦
  not_baireSpace_rat (@BaireSpace.of_completelyPseudoMetrizable ℚ _
    (@IsCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace ℚ _ hcm))

/-- `ℚ` admits no complete compatible metric (`CompatibleMetric.completeSet ℚ = ∅`). -/
theorem completeSet_rat_eq_empty : CompatibleMetric.completeSet ℚ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro D hD
  exact not_isCompletelyMetrizableSpace_rat
    ⟨⟨D.toMetricSpace, D.toMetricSpace_toTopologicalSpace, hD⟩⟩

/-- Disproof of unconditional completeness preservation when `X` is metrizable but not completely
metrizable: for `X = ℚ` and the nonempty closed subset `A = ratIntRange`, no map
`E : CompatibleMetric ↥ratIntRange → CompatibleMetric ℚ` satisfies
`E '' CompatibleMetric.completeSet ↥ratIntRange ⊆ CompatibleMetric.completeSet ℚ`. -/
theorem not_exists_extensor_completeSet_subset_rat_intRange :
    MetrizableSpace ℚ ∧ IsClosed ratIntRange ∧ ratIntRange.Nonempty ∧
      ¬ ∃ E : CompatibleMetric ↥ratIntRange → CompatibleMetric ℚ,
          E '' CompatibleMetric.completeSet ↥ratIntRange ⊆ CompatibleMetric.completeSet ℚ := by
  refine ⟨inferInstance, isClosed_ratIntRange, ratIntRange_nonempty, ?_⟩
  rintro ⟨E, hsub⟩
  obtain ⟨d, hd⟩ := completeSet_ratIntRange_nonempty
  have hmem : E d ∈ CompatibleMetric.completeSet ℚ := hsub ⟨d, hd, rfl⟩
  rw [completeSet_rat_eq_empty] at hmem
  exact hmem

end RatCounterexample

/-! ### 4. Intended-Domain Non-Vacuity Witness on $X = \mathbb{R}$, $A = [0, \infty)$ -/

section RealIciWitness

private noncomputable def iciHomeoIco : Set.Ici (0 : ℝ) ≃ₜ Set.Ico (0 : ℝ) 1 where
  toFun x := ⟨x.1 / (x.1 + 1), by
    have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
    exact Set.mem_Ico.mpr ⟨div_nonneg hx0 (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩⟩
  invFun y := ⟨y.1 / (1 - y.1), by
    obtain ⟨hy0, hy1⟩ := Set.mem_Ico.mp y.2
    exact Set.mem_Ici.mpr (div_nonneg hy0 (sub_nonneg.mpr hy1.le))⟩
  left_inv x := by
    ext
    dsimp only
    have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
    have hx : x.1 + 1 ≠ 0 := by linarith
    have h1 : 1 - x.1 / (x.1 + 1) = 1 / (x.1 + 1) := by field_simp; ring
    rw [h1]
    field_simp
  right_inv y := by
    ext
    dsimp only
    obtain ⟨_, hy1⟩ := Set.mem_Ico.mp y.2
    have hy : 1 - y.1 ≠ 0 := sub_ne_zero.mpr hy1.ne'
    have h1 : y.1 / (1 - y.1) + 1 = 1 / (1 - y.1) := by field_simp; ring
    rw [h1]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (continuous_subtype_val.add continuous_const) fun x ↦ by
      have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
      linarith
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (continuous_const.sub continuous_subtype_val) fun y ↦
      sub_ne_zero.mpr (Set.mem_Ico.mp y.2).2.ne'

/-- Joint non-vacuity witness on the completely metrizable non-compact pair
`X = ℝ`, `A = Set.Ici (0 : ℝ)` (`∅ ⊂ A ⊂ ℝ`): `metricExtensor isClosed_Ici` simultaneously extends
an unbounded complete metric `d_unbd`, a bounded complete metric `d_bd` in a distinct
finite-distance class (`edist d_unbd d_bd = ⊤`), a second bounded complete metric `d_bd₂` at exact
distance `1` from `d_bd`, and a bounded incomplete metric `d_inc`, while `pseudometricExtensor`
extends the zero pseudometric on `[0, ∞)` to a genuine non-metric continuous pseudometric on `ℝ`. -/
theorem metricExtensor_real_Ici_joint_witness :
    let A : Set ℝ := Set.Ici 0
    ∃ (d_unbd d_bd d_bd₂ d_inc : CompatibleMetric ↥A) (ψ₀ : ContinuousPseudometric ↥A),
      d_unbd ∈ CompatibleMetric.completeSet ↥A ∧
      d_unbd ∉ CompatibleMetric.boundedSet ↥A ∧
      d_bd ∈ CompatibleMetric.completeSet ↥A ∩ CompatibleMetric.boundedSet ↥A ∧
      d_bd₂ ∈ CompatibleMetric.completeSet ↥A ∩ CompatibleMetric.boundedSet ↥A ∧
      d_inc ∈ CompatibleMetric.boundedSet ↥A \ CompatibleMetric.completeSet ↥A ∧
      edist d_unbd d_bd = ⊤ ∧
      edist (metricExtensor isClosed_Ici d_unbd) (metricExtensor isClosed_Ici d_bd) = ⊤ ∧
      edist (metricExtensor isClosed_Ici d_bd) (metricExtensor isClosed_Ici d_bd₂) = 1 ∧
      metricExtensor isClosed_Ici d_unbd ∈ CompatibleMetric.completeSet ℝ ∧
      metricExtensor isClosed_Ici d_bd ∈
        CompatibleMetric.completeSet ℝ ∩ CompatibleMetric.boundedSet ℝ ∧
      metricExtensor isClosed_Ici d_inc ∈ CompatibleMetric.boundedSet ℝ ∧
      pseudometricExtensor isClosed_Ici ψ₀ ∉
        Set.range (CompatibleMetric.toContinuousPseudometric (X := ℝ)) := by
  intro A
  let d_unbd : CompatibleMetric ↥A := (CompatibleMetric.ofSelf ℝ).restrict A
  let d_bd : CompatibleMetric ↥A := d_unbd.minConst zero_lt_one
  let d_bd₂ : CompatibleMetric ↥A := d_unbd.minConst two_pos
  let d_ico : CompatibleMetric ↥(Set.Ico (0 : ℝ) 1) :=
    (CompatibleMetric.ofSelf ℝ).restrict (Set.Ico 0 1)
  let d_inc : CompatibleMetric ↥A :=
    PaperLib.Homeomorph.compatibleMetricIsometryEquiv iciHomeoIco.symm d_ico
  let ψ₀ : ContinuousPseudometric ↥A :=
    { dist _ _ := 0
      dist_self _ := rfl
      dist_comm _ _ := rfl
      dist_triangle _ _ _ := by norm_num
      continuous_dist := continuous_const }
  have hd_unbd_comp : d_unbd.IsComplete := by
    have hX_comp : (CompatibleMetric.ofSelf ℝ).IsComplete := by
      rw [CompatibleMetric.isComplete_iff]
      exact Real.instCompleteSpace
    exact PaperLib.Topology.IsClosedEmbedding.comapCompatibleMetric_isComplete
      isClosed_Ici.isClosedEmbedding_subtypeVal hX_comp
  have hd_unbd_not_bd : ¬ d_unbd.IsBounded Set.univ := by
    rw [CompatibleMetric.isBounded_iff]
    rintro ⟨C, hC⟩
    let x : ↥A := ⟨max C 0 + 1, show (0 : ℝ) ≤ max C 0 + 1 by positivity⟩
    let z : ↥A := ⟨0, le_rfl⟩
    have hle := hC x trivial z trivial
    have heq : d_unbd x z = max C 0 + 1 := by
      change |max C 0 + 1 - 0| = max C 0 + 1
      rw [sub_zero, abs_of_nonneg (by positivity)]
    linarith [le_max_left C 0]
  have hd_bd_comp : d_bd.IsComplete := hd_unbd_comp.minConst zero_lt_one
  have hd_bd_bd : d_bd.IsBounded Set.univ := d_unbd.isBounded_univ_minConst zero_lt_one
  have hd_bd₂_comp : d_bd₂.IsComplete := hd_unbd_comp.minConst two_pos
  have hd_bd₂_bd : d_bd₂.IsBounded Set.univ := d_unbd.isBounded_univ_minConst two_pos
  have hd_ico_bd : d_ico.IsBounded Set.univ := by
    rw [CompatibleMetric.isBounded_iff]
    refine ⟨1, fun x _ y _ ↦ ?_⟩
    obtain ⟨hx0, hx1⟩ := Set.mem_Ico.mp x.2
    obtain ⟨hy0, hy1⟩ := Set.mem_Ico.mp y.2
    change |x.1 - y.1| ≤ 1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hd_ico_not_comp : ¬ d_ico.IsComplete := by
    rw [CompatibleMetric.isComplete_iff]
    intro hcomp
    have hiso :
        @Isometry ↥(Set.Ico (0 : ℝ) 1) ℝ
          d_ico.toMetricSpace.toPseudoMetricSpace.toPseudoEMetricSpace _ Subtype.val :=
      @Isometry.of_dist_eq _ _ d_ico.toMetricSpace.toPseudoMetricSpace _ Subtype.val fun _ _ ↦ rfl
    have hui :
        @IsUniformInducing ↥(Set.Ico (0 : ℝ) 1) ℝ d_ico.toMetricSpace.toUniformSpace _
          Subtype.val :=
      @Isometry.isUniformInducing _ _
        d_ico.toMetricSpace.toPseudoMetricSpace.toPseudoEMetricSpace _ _ hiso
    have hcr : IsComplete (Set.range (Subtype.val : ↥(Set.Ico (0 : ℝ) 1) → ℝ)) :=
      (@completeSpace_iff_isComplete_range _ _ d_ico.toMetricSpace.toUniformSpace _ Subtype.val
        hui).mp hcomp
    have hcl : IsClosed (Set.Ico (0 : ℝ) 1) := by
      simpa only [Subtype.range_val] using hcr.isClosed
    have hmem : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [← hcl.closure_eq, closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    exact lt_irrefl (1 : ℝ) (Set.mem_Ico.mp hmem).2
  have hd_inc_bd : d_inc.IsBounded Set.univ :=
    (PaperLib.Homeomorph.isBounded_univ_compatibleMetricIsometryEquiv_iff
      iciHomeoIco.symm d_ico).mpr hd_ico_bd
  have hd_inc_not_comp : ¬ d_inc.IsComplete := by
    rwa [PaperLib.Homeomorph.isComplete_compatibleMetricIsometryEquiv_iff]
  have hed_top : edist d_unbd d_bd = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max r.toReal 0)
    have hN_pos : (0 : ℝ) < N := (le_max_right r.toReal 0).trans_lt hN
    have hN_gt : r.toReal < N := (le_max_left r.toReal 0).trans_lt hN
    let x : ↥A := ⟨(N : ℝ) + 1, show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity⟩
    let z : ↥A := ⟨0, le_rfl⟩
    have hx_val : |d_unbd x z - d_bd x z| = (N : ℝ) := by
      have hd1 : d_unbd x z = (N : ℝ) + 1 := by
        change |(N : ℝ) + 1 - 0| = (N : ℝ) + 1
        rw [sub_zero, abs_of_nonneg (by positivity)]
      have hd2 : d_bd x z = 1 := by
        change min (d_unbd x z) 1 = 1
        rw [hd1]
        exact min_eq_right (by linarith)
      rw [hd1, hd2, add_sub_cancel_right, abs_of_nonneg hN_pos.le]
    have hle_sup : ENNReal.ofReal (N : ℝ) ≤ edist d_unbd d_bd := by
      rw [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def, ← hx_val]
      exact le_iSup (fun p : ↥A × ↥A ↦ ENNReal.ofReal |d_unbd p.1 p.2 - d_bd p.1 p.2|) (x, z)
    have hlt : r < ENNReal.ofReal (N : ℝ) := by
      rw [← ENNReal.ofReal_toReal hr.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hN_pos).mpr hN_gt
    exact hlt.trans_le hle_sup
  have hed_one : edist d_bd d_bd₂ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_one, CompatibleMetric.edist_le_ofReal_iff zero_le_one]
      intro x y
      change |min (d_unbd x y) 1 - min (d_unbd x y) 2| ≤ 1
      have hnn : 0 ≤ d_unbd x y := d_unbd.dist_nonneg x y
      rw [abs_le]
      constructor
      · by_cases h1 : d_unbd x y ≤ 1
        · rw [min_eq_left h1, min_eq_left (by linarith)]; norm_num
        · rw [min_eq_right (le_of_not_ge h1)]
          linarith [min_le_right (d_unbd x y) 2]
      · linarith [min_le_min_left (d_unbd x y) (by norm_num : (1 : ℝ) ≤ 2)]
    · let x : ↥A := ⟨2, show (0 : ℝ) ≤ 2 by norm_num⟩
      let z : ↥A := ⟨0, le_rfl⟩
      have hval : |d_bd x z - d_bd₂ x z| = 1 := by
        have hu : d_unbd x z = 2 := by change |(2 : ℝ) - 0| = 2; norm_num
        change |min (d_unbd x z) 1 - min (d_unbd x z) 2| = 1
        rw [hu]
        norm_num
      rw [← ENNReal.ofReal_one, ← hval, CompatibleMetric.edist_eq_supEDist,
        CompatibleMetric.supEDist_def]
      exact le_iSup (fun p : ↥A × ↥A ↦ ENNReal.ofReal |d_bd p.1 p.2 - d_bd₂ p.1 p.2|) (x, z)
  have hψ₀_not_met :
      pseudometricExtensor isClosed_Ici ψ₀ ∉
        Set.range (CompatibleMetric.toContinuousPseudometric (X := ℝ)) := by
    rintro ⟨e, he⟩
    have h01 : pseudometricExtensor isClosed_Ici ψ₀ 0 1 = 0 := by
      have hres := pseudometricExtensor_restrict isClosed_Ici ψ₀
      exact congrArg (fun φ : ContinuousPseudometric ↥A ↦
        φ ⟨0, le_rfl⟩ ⟨1, zero_le_one⟩) hres
    have he01 : e 0 1 = 0 := by
      rw [← CompatibleMetric.toContinuousPseudometric_apply, he, h01]
    exact zero_ne_one (e.eq_of_dist_eq_zero he01)
  refine ⟨d_unbd, d_bd, d_bd₂, d_inc, ψ₀,
    hd_unbd_comp, hd_unbd_not_bd, ⟨hd_bd_comp, hd_bd_bd⟩, ⟨hd_bd₂_comp, hd_bd₂_bd⟩,
    ⟨hd_inc_bd, hd_inc_not_comp⟩, hed_top, ?_, ?_,
    isComplete_metricExtensor isClosed_Ici inferInstance hd_unbd_comp,
    ⟨isComplete_metricExtensor isClosed_Ici inferInstance hd_bd_comp,
      isBounded_metricExtensor isClosed_Ici hd_bd_bd⟩,
    isBounded_metricExtensor isClosed_Ici hd_inc_bd,
    hψ₀_not_met⟩
  · rw [edist_metricExtensor, hed_top]
  · rw [edist_metricExtensor, hed_one]

end RealIciWitness

/-! ### 5. Conditional Separability Consequence of Ishiki's Conjecture -/

section IshikiConjectureApplication

private lemma isClosed_and_discrete_of_separated {X : Type u} [TopologicalSpace X]
    (d : CompatibleMetric X) {r : ℝ} (hr : 0 < r) {D : Set X}
    (hsep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r ≤ d x y) :
    IsClosed D ∧ DiscreteTopology ↥D := by
  have hcont_pt : ∀ a : X, Continuous (fun z : X ↦ d a z) := fun a ↦ by
    let _ : MetricSpace X := d.toMetricSpace
    have h : @Continuous X ℝ d.toMetricSpace.toUniformSpace.toTopologicalSpace _
        (fun z ↦ d a z) := continuous_const.dist continuous_id
    rwa [d.toMetricSpace_toTopologicalSpace] at h
  have hclosed : IsClosed D := by
    rw [← isOpen_compl_iff, d.isOpen_iff]
    intro x hx
    by_cases hex : ∃ a ∈ D, d x a < r / 2
    · obtain ⟨a, haD, hxa⟩ := hex
      have hxne : x ≠ a := fun hEq ↦ hx (hEq ▸ haD)
      have hdpos : 0 < d x a := d.dist_pos'.mpr hxne
      refine ⟨min (d x a) (r / 2), lt_min hdpos (half_pos hr), fun z hz hzD ↦ ?_⟩
      have hza : z ≠ a := fun hEq ↦ by
        rw [hEq] at hz
        exact lt_irrefl (d x a) (hz.trans_le (min_le_left _ _))
      have hge : r ≤ d a z := hsep a haD z hzD hza.symm
      have htri : d a z ≤ d x a + d x z := by
        rw [d.dist_comm x a]
        exact d.dist_triangle a x z
      linarith [hz.trans_le (min_le_right _ _)]
    · push Not at hex
      refine ⟨r / 2, half_pos hr, fun z hz hzD ↦ ?_⟩
      linarith [hex z hzD]
  have hdisc : DiscreteTopology ↥D := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have hopen_X : IsOpen {z : X | d a.1 z < r} := isOpen_Iio.preimage (hcont_pt a.1)
    have hpre : (((↑) : ↥D → X) ⁻¹' {z : X | d a.1 z < r}) = ({a} : Set ↥D) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hlt
        by_contra hne
        have hbne : a.1 ≠ b.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
        linarith [hsep a.1 a.2 b.1 b.2 hbne]
      · rintro rfl
        rw [d.dist_self]
        exact hr
    rw [← hpre]
    exact hopen_X.preimage continuous_subtype_val
  exact ⟨hclosed, hdisc⟩

/-- Every non-separable metrizable space `X` contains a closed subset `D` whose subspace topology
is discrete and whose cardinality equals `ℵ₁`. -/
theorem exists_isClosed_discrete_card_aleph_one_of_not_separableSpace
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] (hnot : ¬ SeparableSpace X) :
    ∃ D : Set X, IsClosed D ∧ DiscreteTopology ↥D ∧ #↥D = Cardinal.aleph 1 := by
  obtain ⟨d⟩ := (CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  let sepFam : ℕ → Set (Set X) := fun n ↦
    {S : Set X | ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r n ≤ d x y}
  have hex_max : ∀ n : ℕ, ∃ M : Set X, Maximal (· ∈ sepFam n) M := fun n ↦ by
    refine zorn_subset (sepFam n) fun C hC hchain ↦
      ⟨⋃₀ C, ?_, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    intro x ⟨Sx, hSxC, hxS⟩ y ⟨Sy, hSyC, hyS⟩ hxy
    rcases hchain.total hSxC hSyC with hsub | hsub
    · exact hC hSyC x (hsub hxS) y hyS hxy
    · exact hC hSxC x hxS y (hsub hyS) hxy
  choose M hM using hex_max
  have hdense : Dense (⋃ n : ℕ, M n) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    obtain ⟨ε, hε, hball⟩ := (d.isOpen_iff U).mp hU x hxU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hrn_lt : r n < ε := hn
    by_cases hall : ∀ y ∈ M n, r n ≤ d x y
    · have hins : insert x (M n) ∈ sepFam n := by
        intro a ha b hb hab
        rcases ha with rfl | haM <;> rcases hb with rfl | hbM
        · exact (hab rfl).elim
        · exact hall b hbM
        · rw [d.dist_comm]
          exact hall a haM
        · exact (hM n).prop a haM b hbM hab
      have hxM : x ∈ M n :=
        (hM n).eq_of_subset hins (Set.subset_insert x (M n)) ▸ Set.mem_insert x (M n)
      exact ⟨x, hxU, Set.mem_iUnion.mpr ⟨n, hxM⟩⟩
    · push Not at hall
      obtain ⟨y, hyM, hxy⟩ := hall
      exact ⟨y, hball y (hxy.trans hrn_lt), Set.mem_iUnion.mpr ⟨n, hyM⟩⟩
  have hnot_all_cnt : ¬ ∀ n : ℕ, (M n).Countable := fun hall ↦
    hnot ⟨⟨⋃ n : ℕ, M n, Set.countable_iUnion hall, hdense⟩⟩
  push Not at hnot_all_cnt
  obtain ⟨n, hn_uncnt⟩ := hnot_all_cnt
  have haleph1_le : Cardinal.aleph 1 ≤ #↥(M n) := by
    rw [Cardinal.aleph_one_le_iff]
    by_contra! hle
    exact hn_uncnt (Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle))
  obtain ⟨D, hD_sub, hD_card⟩ := Cardinal.le_mk_iff_exists_subset.mp haleph1_le
  have hD_sep : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r n ≤ d x y :=
    fun x hx y hy hxy ↦ (hM n).prop x (hD_sub hx) y (hD_sub hy) hxy
  obtain ⟨hD_closed, hD_disc⟩ := isClosed_and_discrete_of_separated d (hr_pos n) hD_sep
  exact ⟨D, hD_closed, hD_disc, hD_card⟩

/-- Conditional consequence of `CompatibleMetric.UncountableDiscreteConjecture`: if
`(CompatibleMetric D, supEDist)` is not completely metrizable for discrete spaces `D` of
cardinality `ℵ₁`, then for every metrizable space `X`, complete metrizability of
`CompatibleMetric X` implies separability of `X`. -/
theorem separableSpace_of_isCompletelyMetrizableSpace_compatibleMetric
    (hconj : CompatibleMetric.UncountableDiscreteConjecture.{u})
    (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsCompletelyMetrizableSpace (CompatibleMetric X)] :
    SeparableSpace X := by
  by_contra hnot
  obtain ⟨D, hD_closed, hD_disc, hD_card⟩ :=
    exists_isClosed_discrete_card_aleph_one_of_not_separableSpace hnot
  have _ : IsCompletelyMetrizableSpace (CompatibleMetric ↥D) :=
    (isClosedEmbedding_metricExtensor hD_closed).IsCompletelyMetrizableSpace
  exact hconj ↥D hD_card inferInstance

end IshikiConjectureApplication

end Papers.arxiv_2407_03030
