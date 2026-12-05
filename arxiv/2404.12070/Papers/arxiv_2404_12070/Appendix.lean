module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Anyszka, "Towards an Approximation
   Theory of Observable Operator Models", arXiv:2404.12070, https://arxiv.org/abs/2404.12070.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Appendix A: Measure-Theoretic Background

Formalization of the measure-theoretic background in Appendix A (`appendixA.tex`) of Wojciech
Anyszka, *Towards an Approximation Theory of Observable Operator Models* (`arXiv:2404.12070`),
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2404_12070.IsBooleanSetAlgebra`: Boolean algebra of subsets of a set `X`,
  equivalent to `MeasureTheory.IsSetAlgebra`.
* `Papers.arxiv_2404_12070.IsPremeasure`: countably additive `[0, ∞]`-valued pre-measure on a
  collection of subsets `B₀`.
* `Papers.arxiv_2404_12070.IsFinitePremeasure`: pre-measure with finite total mass `μ₀ Set.univ`.
* `Papers.arxiv_2404_12070.IsSigmaFinitePremeasure`: pre-measure admitting a countable cover of
  `Set.univ` by sets in `B₀` of finite pre-measure.
* `Papers.arxiv_2404_12070.hahnKolmogorovMeasure`: the measure on
  `MeasurableSpace.generateFrom B₀` extending a pre-measure `μ₀` on a set algebra `B₀`.
* `Papers.arxiv_2404_12070.IsMajorizedBy`: majorization relation `lam ≤ mu` between measures.
* `Papers.arxiv_2404_12070.majorizedRnDeriv`: the `[0, 1]`-valued Radon–Nikodym density
  `(lam.rnDeriv μ ·).toReal` for a finite measure `lam` majorized by a finite measure `μ`.

## Main statements

* `Papers.arxiv_2404_12070.existsUnique_measurableSpace_generateFrom`: existence and uniqueness
  of the smallest `σ`-algebra containing a given collection of sets.
* `Papers.arxiv_2404_12070.hahnKolmogorov_extension`: existence and outer-measure infimum
  formula for the Hahn–Kolmogorov extension of a pre-measure on a Boolean set algebra.
* `Papers.arxiv_2404_12070.hahnKolmogorov_finite_extension`: uniqueness and finiteness of the
  Hahn–Kolmogorov extension when the pre-measure is finite.
* `Papers.arxiv_2404_12070.radonNikodym_majorization`: Radon–Nikodym theorem in the
  majorization case for finite measures, including `0 ≤ f ≤ 1` a.e. and a.e. uniqueness.

## Source correspondence

* `appendixA.tex` lines 7–14: Boolean algebra on `X` (`IsBooleanSetAlgebra`, `IsSetAlgebra`).
* `appendixA.tex` lines 16–22, 43–45: pre-measure, finite and `σ`-finite pre-measure.
* `appendixA.tex` lines 24–54: `σ`-algebras, measures, generated `σ`-algebra (`existsUnique`).
* `appendixA.tex` lines 57–62: Hahn–Kolmogorov extension theorem and infimum formula.
* `appendixA.tex` lines 64–74: majorization and Radon–Nikodym theorem (majorization case).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Function MeasureTheory

namespace Papers.arxiv_2404_12070

section BooleanAlgebra

variable {X : Type*} {B₀ : Set (Set X)} {E F : Set X}

/-- A Boolean algebra of sets on `X` is a collection `B₀` of subsets of `X` containing `∅` and
closed under complements and finite unions. -/
structure IsBooleanSetAlgebra (B₀ : Set (Set X)) : Prop where
  empty_mem : ∅ ∈ B₀
  compl_mem : ∀ ⦃E : Set X⦄, E ∈ B₀ → Eᶜ ∈ B₀
  union_mem : ∀ ⦃E F : Set X⦄, E ∈ B₀ → F ∈ B₀ → E ∪ F ∈ B₀

/-- Unfolding characterization of `IsBooleanSetAlgebra`. -/
theorem isBooleanSetAlgebra_def :
    IsBooleanSetAlgebra B₀ ↔
      ∅ ∈ B₀ ∧ (∀ ⦃E : Set X⦄, E ∈ B₀ → Eᶜ ∈ B₀) ∧
        ∀ ⦃E F : Set X⦄, E ∈ B₀ → F ∈ B₀ → E ∪ F ∈ B₀ :=
  ⟨fun h ↦ ⟨h.empty_mem, h.compl_mem, h.union_mem⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence between `IsBooleanSetAlgebra` and Mathlib's `MeasureTheory.IsSetAlgebra`. -/
@[simp, grind =]
theorem isBooleanSetAlgebra_iff_isSetAlgebra :
    IsBooleanSetAlgebra B₀ ↔ IsSetAlgebra B₀ :=
  ⟨fun h ↦ ⟨h.empty_mem, h.compl_mem, h.union_mem⟩,
    fun h ↦ ⟨h.empty_mem, h.compl_mem, h.union_mem⟩⟩

/-- Convert `IsBooleanSetAlgebra B₀` to `MeasureTheory.IsSetAlgebra B₀`. -/
theorem IsBooleanSetAlgebra.isSetAlgebra (hB₀ : IsBooleanSetAlgebra B₀) : IsSetAlgebra B₀ :=
  isBooleanSetAlgebra_iff_isSetAlgebra.mp hB₀

/-- Convert `MeasureTheory.IsSetAlgebra B₀` to `IsBooleanSetAlgebra B₀`. -/
theorem IsBooleanSetAlgebra.of_isSetAlgebra (hB₀ : IsSetAlgebra B₀) :
    IsBooleanSetAlgebra B₀ :=
  isBooleanSetAlgebra_iff_isSetAlgebra.mpr hB₀

/-- A Boolean algebra of sets contains the whole space `Set.univ`. -/
theorem IsBooleanSetAlgebra.univ_mem (hB₀ : IsBooleanSetAlgebra B₀) : Set.univ ∈ B₀ :=
  hB₀.isSetAlgebra.univ_mem

/-- A Boolean algebra of sets is closed under binary intersection. -/
theorem IsBooleanSetAlgebra.inter_mem (hB₀ : IsBooleanSetAlgebra B₀)
    (hE : E ∈ B₀) (hF : F ∈ B₀) : E ∩ F ∈ B₀ :=
  hB₀.isSetAlgebra.inter_mem hE hF

/-- A Boolean algebra of sets is closed under set difference. -/
theorem IsBooleanSetAlgebra.sdiff_mem (hB₀ : IsBooleanSetAlgebra B₀)
    (hE : E ∈ B₀) (hF : F ∈ B₀) : E \ F ∈ B₀ :=
  hB₀.isSetAlgebra.sdiff_mem hE hF

/-- Every Boolean algebra of sets is a `MeasureTheory.IsSetRing`. -/
theorem IsBooleanSetAlgebra.isSetRing (hB₀ : IsBooleanSetAlgebra B₀) : IsSetRing B₀ :=
  hB₀.isSetAlgebra.isSetRing

/-- Every Boolean algebra of sets is a `MeasureTheory.IsPiSystem`. -/
theorem IsBooleanSetAlgebra.isPiSystem (hB₀ : IsBooleanSetAlgebra B₀) : IsPiSystem B₀ :=
  hB₀.isSetRing.isSetSemiring.isPiSystem

end BooleanAlgebra

section Premeasure

variable {X : Type*} {B₀ : Set (Set X)} {μ₀ : Set X → ℝ≥0∞}

/-- A pre-measure on a collection `B₀` of subsets of `X` is a `[0, ∞]`-valued set function
assigning `0` to `∅` and satisfying countable additivity whenever a countable disjoint union of
sets in `B₀` lies in `B₀`. -/
structure IsPremeasure {X : Type*} (B₀ : Set (Set X)) (μ₀ : Set X → ℝ≥0∞) : Prop where
  map_empty : μ₀ ∅ = 0
  map_iUnion : ∀ ⦃E : ℕ → Set X⦄, (∀ n, E n ∈ B₀) → Pairwise (Disjoint on E) →
    (⋃ n, E n) ∈ B₀ → μ₀ (⋃ n, E n) = ∑' n, μ₀ (E n)

/-- Unfolding characterization of `IsPremeasure`. -/
theorem isPremeasure_def :
    IsPremeasure B₀ μ₀ ↔
      μ₀ ∅ = 0 ∧ ∀ ⦃E : ℕ → Set X⦄, (∀ n, E n ∈ B₀) → Pairwise (Disjoint on E) →
        (⋃ n, E n) ∈ B₀ → μ₀ (⋃ n, E n) = ∑' n, μ₀ (E n) :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_iUnion⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Equational characterization of `IsPremeasure`. -/
@[simp, grind =]
theorem isPremeasure_iff :
    IsPremeasure B₀ μ₀ ↔
      μ₀ ∅ = 0 ∧ ∀ ⦃E : ℕ → Set X⦄, (∀ n, E n ∈ B₀) → Pairwise (Disjoint on E) →
        (⋃ n, E n) ∈ B₀ → μ₀ (⋃ n, E n) = ∑' n, μ₀ (E n) :=
  isPremeasure_def

private lemma two_set_iUnion_eq {X : Type*} (s t : Set X) :
    (⋃ n : ℕ, match n with | 0 => s | 1 => t | _ + 2 => ∅) = s ∪ t := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨_ | _ | n, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
    · exact False.elim hx
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

private lemma two_set_pairwise_disjoint {X : Type*} {s t : Set X} (hst : Disjoint s t) :
    Pairwise (Disjoint on fun n : ℕ ↦ match n with | 0 => s | 1 => t | _ + 2 => ∅) := by
  intro m n hmn
  rcases m with _ | _ | m <;> rcases n with _ | _ | n
  · exact absurd rfl hmn
  · exact hst
  · exact disjoint_empty _
  · exact hst.symm
  · exact absurd rfl hmn
  · exact disjoint_empty _
  · exact empty_disjoint _
  · exact empty_disjoint _
  · exact empty_disjoint _

/-- A pre-measure on a set algebra is finitely additive on disjoint pairs. -/
theorem IsPremeasure.map_union (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀)
    {s t : Set X} (hs : s ∈ B₀) (ht : t ∈ B₀) (hst : Disjoint s t) :
    μ₀ (s ∪ t) = μ₀ s + μ₀ t := by
  let E : ℕ → Set X := fun n ↦ match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hE : ∀ n, E n ∈ B₀ := by
    rintro (_ | _ | n)
    · exact hs
    · exact ht
    · exact hB₀.empty_mem
  have hUnion_eq : (⋃ n, E n) = s ∪ t := two_set_iUnion_eq s t
  have hUnion_mem : (⋃ n, E n) ∈ B₀ := hUnion_eq ▸ hB₀.union_mem hs ht
  have h_add := hμ₀.map_iUnion hE (two_set_pairwise_disjoint hst) hUnion_mem
  rw [hUnion_eq] at h_add
  have h_tsum : (∑' n, μ₀ (E n)) = μ₀ s + μ₀ t := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [E]
    · intro n hn
      rcases n with _ | _ | n
      · simp at hn
      · simp at hn
      · exact hμ₀.map_empty
  exact h_add.trans h_tsum

/-- Package a pre-measure on a set algebra `B₀` as a `MeasureTheory.AddContent ℝ≥0∞ B₀`. -/
noncomputable def IsPremeasure.toAddContent (hB₀ : IsSetAlgebra B₀)
    (hμ₀ : IsPremeasure B₀ μ₀) : AddContent ℝ≥0∞ B₀ :=
  hB₀.isSetRing.addContent_of_union μ₀ hμ₀.map_empty fun hs ht hst ↦
    hμ₀.map_union hB₀ hs ht hst

@[simp]
theorem IsPremeasure.toAddContent_apply (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀)
    (s : Set X) : hμ₀.toAddContent hB₀ s = μ₀ s :=
  rfl

/-- A pre-measure on a set algebra induces a `σ`-subadditive `AddContent`. -/
theorem IsPremeasure.isSigmaSubadditive (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀) :
    (hμ₀.toAddContent hB₀).IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum hB₀.isSetRing
    fun _ hf hf_Union hf_disj ↦ hμ₀.map_iUnion hf hf_disj hf_Union

/-- A pre-measure `μ₀` on `B₀` is finite if `μ₀ Set.univ < ∞`. -/
def IsFinitePremeasure {X : Type*} (B₀ : Set (Set X)) (μ₀ : Set X → ℝ≥0∞) : Prop :=
  IsPremeasure B₀ μ₀ ∧ μ₀ Set.univ < ∞

/-- Unfolding characterization of `IsFinitePremeasure`. -/
theorem isFinitePremeasure_def :
    IsFinitePremeasure B₀ μ₀ ↔ IsPremeasure B₀ μ₀ ∧ μ₀ Set.univ < ∞ :=
  Iff.rfl

/-- Equational characterization of `IsFinitePremeasure`. -/
@[simp, grind =]
theorem isFinitePremeasure_iff :
    IsFinitePremeasure B₀ μ₀ ↔ IsPremeasure B₀ μ₀ ∧ μ₀ Set.univ < ∞ :=
  Iff.rfl

/-- A pre-measure `μ₀` on `B₀` is `σ`-finite if `Set.univ` is covered by a countable family of
sets in `B₀` of finite pre-measure. -/
def IsSigmaFinitePremeasure {X : Type*} (B₀ : Set (Set X)) (μ₀ : Set X → ℝ≥0∞) : Prop :=
  IsPremeasure B₀ μ₀ ∧
    ∃ E : ℕ → Set X, (∀ n, E n ∈ B₀) ∧ (∀ n, μ₀ (E n) < ∞) ∧ (⋃ n, E n) = Set.univ

/-- Unfolding characterization of `IsSigmaFinitePremeasure`. -/
theorem isSigmaFinitePremeasure_def :
    IsSigmaFinitePremeasure B₀ μ₀ ↔
      IsPremeasure B₀ μ₀ ∧
        ∃ E : ℕ → Set X, (∀ n, E n ∈ B₀) ∧ (∀ n, μ₀ (E n) < ∞) ∧ (⋃ n, E n) = Set.univ :=
  Iff.rfl

/-- Equational characterization of `IsSigmaFinitePremeasure`. -/
@[simp, grind =]
theorem isSigmaFinitePremeasure_iff :
    IsSigmaFinitePremeasure B₀ μ₀ ↔
      IsPremeasure B₀ μ₀ ∧
        ∃ E : ℕ → Set X, (∀ n, E n ∈ B₀) ∧ (∀ n, μ₀ (E n) < ∞) ∧ (⋃ n, E n) = Set.univ :=
  Iff.rfl

/-- Every finite pre-measure on a set algebra is `σ`-finite. -/
theorem IsFinitePremeasure.isSigmaFinitePremeasure (hB₀ : IsSetAlgebra B₀)
    (hμ₀ : IsFinitePremeasure B₀ μ₀) : IsSigmaFinitePremeasure B₀ μ₀ :=
  ⟨hμ₀.1, fun _ ↦ Set.univ, fun _ ↦ hB₀.univ_mem, fun _ ↦ hμ₀.2, iUnion_const _⟩

end Premeasure

section GeneratedSigmaAlgebra

variable {X : Type*}

/-- For any family of subsets `E`, there exists a unique smallest `σ`-algebra on `X` containing `E`,
namely `MeasurableSpace.generateFrom E`. -/
theorem existsUnique_measurableSpace_generateFrom (E : Set (Set X)) :
    ∃! m : MeasurableSpace X,
      (∀ A ∈ E, @MeasurableSet X m A) ∧
        ∀ m' : MeasurableSpace X, (∀ A ∈ E, @MeasurableSet X m' A) → m ≤ m' := by
  refine ⟨MeasurableSpace.generateFrom E,
    ⟨fun _ hA ↦ MeasurableSpace.measurableSet_generateFrom hA,
      fun _ hm' ↦ MeasurableSpace.generateFrom_le hm'⟩,
    ?_⟩
  rintro m' ⟨hm'_mem, hm'_min⟩
  exact le_antisymm
    (hm'_min (MeasurableSpace.generateFrom E) fun _ hA ↦
      MeasurableSpace.measurableSet_generateFrom hA)
    (MeasurableSpace.generateFrom_le hm'_mem)

end GeneratedSigmaAlgebra

section HahnKolmogorov

variable {X : Type*} {B₀ : Set (Set X)} {μ₀ : Set X → ℝ≥0∞}

/-- The Hahn–Kolmogorov extension of a pre-measure `μ₀` on a set algebra `B₀` to a measure on the
generated `σ`-algebra `MeasurableSpace.generateFrom B₀`. -/
noncomputable def hahnKolmogorovMeasure (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀) :
    @Measure X (MeasurableSpace.generateFrom B₀) :=
  @AddContent.measure X B₀ (MeasurableSpace.generateFrom B₀) (hμ₀.toAddContent hB₀)
    hB₀.isSetRing.isSetSemiring le_rfl (hμ₀.isSigmaSubadditive hB₀)

/-- On every set `A ∈ B₀`, the Hahn–Kolmogorov measure coincides with `μ₀ A`. -/
@[simp]
theorem hahnKolmogorovMeasure_apply_of_mem (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀)
    {A : Set X} (hA : A ∈ B₀) :
    hahnKolmogorovMeasure hB₀ hμ₀ A = μ₀ A :=
  @AddContent.measure_eq X B₀ A (MeasurableSpace.generateFrom B₀) (hμ₀.toAddContent hB₀)
    hB₀.isSetRing.isSetSemiring rfl (hμ₀.isSigmaSubadditive hB₀) hA

/-- Outer-measure infimum formula for the Hahn–Kolmogorov extension on every set `A` measurable in
`MeasurableSpace.generateFrom B₀`. -/
theorem hahnKolmogorovMeasure_apply_eq_iInf (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀)
    {A : Set X} (hA : @MeasurableSet X (MeasurableSpace.generateFrom B₀) A) :
    hahnKolmogorovMeasure hB₀ hμ₀ A =
      ⨅ (cover : ℕ → Set X) (_ : ∀ i, cover i ∈ B₀) (_ : A ⊆ ⋃ i, cover i),
        ∑' i, μ₀ (cover i) := by
  let m := hμ₀.toAddContent hB₀
  let hC := hB₀.isSetRing.isSetSemiring
  let hm := hμ₀.isSigmaSubadditive hB₀
  have h_trim : hahnKolmogorovMeasure hB₀ hμ₀ A = m.measureCaratheodory hC hm A := by
    let m0 := (inducedOuterMeasure (fun x _ ↦ m x) hC.empty_mem addContent_empty).caratheodory
    have h_le : MeasurableSpace.generateFrom B₀ ≤ m0 :=
      fun s hs ↦ AddContent.isCaratheodory_inducedOuterMeasure hC m s hs
    exact @trim_measurableSet_eq X (MeasurableSpace.generateFrom B₀) m0
      (m.measureCaratheodory hC hm) A h_le hA
  rw [h_trim, m.measureCaratheodory_eq_inducedOuterMeasure hC hm]
  have h_ofFun :
      inducedOuterMeasure (fun x _ ↦ m x) hC.empty_mem addContent_empty A =
        OuterMeasure.ofFunction (m.extend hC) addContent_empty A := rfl
  rw [h_ofFun, OuterMeasure.ofFunction_eq_iInf_mem _ _ (fun _ ↦ m.extend_eq_top hC)]
  refine iInf_congr fun cover ↦ ?_
  refine iInf_congr fun h_cov ↦ ?_
  refine iInf_congr fun _ ↦ ?_
  refine tsum_congr fun i ↦ ?_
  rw [m.extend_eq hC (h_cov i), hμ₀.toAddContent_apply]

/-- Hahn–Kolmogorov extension theorem: every pre-measure `μ₀` on a set algebra `B₀` extends to a
measure `μ` on `MeasurableSpace.generateFrom B₀` satisfying the countable-cover infimum formula. -/
theorem hahnKolmogorov_extension (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsPremeasure B₀ μ₀) :
    ∃ μ : @Measure X (MeasurableSpace.generateFrom B₀),
      (∀ A ∈ B₀, μ A = μ₀ A) ∧
      ∀ A : Set X, @MeasurableSet X (MeasurableSpace.generateFrom B₀) A →
        μ A =
          ⨅ (cover : ℕ → Set X) (_ : ∀ i, cover i ∈ B₀) (_ : A ⊆ ⋃ i, cover i),
            ∑' i, μ₀ (cover i) :=
  ⟨hahnKolmogorovMeasure hB₀ hμ₀, fun _ hA ↦ hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀ hA,
    fun _ hA ↦ hahnKolmogorovMeasure_apply_eq_iInf hB₀ hμ₀ hA⟩

/-- Hahn–Kolmogorov extension theorem stated for `IsBooleanSetAlgebra`. -/
theorem hahnKolmogorov_extension_of_boolean (hB₀ : IsBooleanSetAlgebra B₀)
    (hμ₀ : IsPremeasure B₀ μ₀) :
    ∃ μ : @Measure X (MeasurableSpace.generateFrom B₀),
      (∀ A ∈ B₀, μ A = μ₀ A) ∧
      ∀ A : Set X, @MeasurableSet X (MeasurableSpace.generateFrom B₀) A →
        μ A =
          ⨅ (cover : ℕ → Set X) (_ : ∀ i, cover i ∈ B₀) (_ : A ⊆ ⋃ i, cover i),
            ∑' i, μ₀ (cover i) :=
  hahnKolmogorov_extension hB₀.isSetAlgebra hμ₀

/-- When `μ₀` is a finite pre-measure on `B₀`, its Hahn–Kolmogorov extension is a finite measure. -/
theorem isFiniteMeasure_hahnKolmogorovMeasure (hB₀ : IsSetAlgebra B₀)
    (hμ₀ : IsFinitePremeasure B₀ μ₀) :
    @IsFiniteMeasure X (MeasurableSpace.generateFrom B₀)
      (hahnKolmogorovMeasure hB₀ hμ₀.1) := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom B₀
  exact ⟨by simpa [hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀.1 hB₀.univ_mem] using hμ₀.2⟩

/-- Any two measures on `MeasurableSpace.generateFrom B₀` extending a finite pre-measure `μ₀`
coincide with `hahnKolmogorovMeasure`. -/
theorem hahnKolmogorovMeasure_unique (hB₀ : IsSetAlgebra B₀) (hμ₀ : IsFinitePremeasure B₀ μ₀)
    {μ : @Measure X (MeasurableSpace.generateFrom B₀)} (hμ : ∀ A ∈ B₀, μ A = μ₀ A) :
    μ = hahnKolmogorovMeasure hB₀ hμ₀.1 := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom B₀
  have _ : IsFiniteMeasure μ := ⟨by simpa [hμ Set.univ hB₀.univ_mem] using hμ₀.2⟩
  have h_univ : μ Set.univ = hahnKolmogorovMeasure hB₀ hμ₀.1 Set.univ := by
    rw [hμ Set.univ hB₀.univ_mem, hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀.1 hB₀.univ_mem]
  exact ext_of_generate_finite B₀ rfl hB₀.isSetRing.isSetSemiring.isPiSystem
    (fun s hs ↦ by rw [hμ s hs, hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀.1 hs]) h_univ

/-- Finite Hahn–Kolmogorov extension theorem: a finite pre-measure on `B₀` admits a unique finite
extension to `MeasurableSpace.generateFrom B₀`. -/
theorem hahnKolmogorov_finite_extension (hB₀ : IsSetAlgebra B₀)
    (hμ₀ : IsFinitePremeasure B₀ μ₀) :
    ∃! μ : @Measure X (MeasurableSpace.generateFrom B₀),
      (∀ A ∈ B₀, μ A = μ₀ A) ∧ @IsFiniteMeasure X (MeasurableSpace.generateFrom B₀) μ :=
  ⟨hahnKolmogorovMeasure hB₀ hμ₀.1,
    ⟨fun _ hA ↦ hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀.1 hA,
      isFiniteMeasure_hahnKolmogorovMeasure hB₀ hμ₀⟩,
    fun _ hμ ↦ hahnKolmogorovMeasure_unique hB₀ hμ₀ hμ.1⟩

/-- Uniqueness of any measure extending a finite pre-measure on `B₀` to
`MeasurableSpace.generateFrom B₀`. -/
theorem existsUnique_hahnKolmogorovMeasure_of_finite (hB₀ : IsSetAlgebra B₀)
    (hμ₀ : IsFinitePremeasure B₀ μ₀) :
    ∃! μ : @Measure X (MeasurableSpace.generateFrom B₀), ∀ A ∈ B₀, μ A = μ₀ A :=
  ⟨hahnKolmogorovMeasure hB₀ hμ₀.1,
    fun _ hA ↦ hahnKolmogorovMeasure_apply_of_mem hB₀ hμ₀.1 hA,
    fun _ hμ ↦ hahnKolmogorovMeasure_unique hB₀ hμ₀ hμ⟩

end HahnKolmogorov

section MajorizationAndRadonNikodym

variable {X : Type*} [MeasurableSpace X] {lam mu : Measure X}

/-- A measure `lam` is majorized by a measure `mu` if `lam A ≤ mu A` for every measurable set `A`,
equivalently `lam ≤ mu`. -/
def IsMajorizedBy (lam mu : Measure X) : Prop :=
  lam ≤ mu

/-- Unfolding characterization of `IsMajorizedBy`. -/
theorem isMajorizedBy_def : IsMajorizedBy lam mu ↔ lam ≤ mu :=
  Iff.rfl

/-- Characterization of `IsMajorizedBy` in terms of measurable sets. -/
@[simp, grind =]
theorem isMajorizedBy_iff :
    IsMajorizedBy lam mu ↔ ∀ A : Set X, MeasurableSet A → lam A ≤ mu A :=
  Measure.le_iff

/-- A measure majorized by a finite measure is itself finite. -/
theorem isFiniteMeasure_of_isMajorizedBy [IsFiniteMeasure mu] (h_maj : IsMajorizedBy lam mu) :
    IsFiniteMeasure lam :=
  isFiniteMeasure_of_le mu h_maj

/-- A measure majorized by `mu` is absolutely continuous with respect to `mu`. -/
theorem IsMajorizedBy.absolutelyContinuous (h_maj : IsMajorizedBy lam mu) : lam ≪ mu :=
  Measure.absolutelyContinuous_of_le h_maj

/-- The real-valued Radon–Nikodym derivative of `lam` with respect to `mu`. -/
noncomputable def majorizedRnDeriv (lam mu : Measure X) : X → ℝ :=
  fun x ↦ (lam.rnDeriv mu x).toReal

/-- Unfolding characterization of `majorizedRnDeriv`. -/
theorem majorizedRnDeriv_def (lam mu : Measure X) (x : X) :
    majorizedRnDeriv lam mu x = (lam.rnDeriv mu x).toReal :=
  rfl

/-- `majorizedRnDeriv lam mu` is measurable. -/
theorem measurable_majorizedRnDeriv (lam mu : Measure X) :
    Measurable (majorizedRnDeriv lam mu) :=
  (Measure.measurable_rnDeriv lam mu).ennreal_toReal

/-- `majorizedRnDeriv lam mu` is `mu`-integrable whenever `mu` is finite and `lam ≤ mu`. -/
theorem integrable_majorizedRnDeriv [IsFiniteMeasure mu] (h_maj : IsMajorizedBy lam mu) :
    Integrable (majorizedRnDeriv lam mu) mu := by
  have _ : IsFiniteMeasure lam := isFiniteMeasure_of_isMajorizedBy h_maj
  rw [← integrableOn_univ]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top lam Set.univ)

/-- `majorizedRnDeriv lam mu` is non-negative everywhere. -/
theorem majorizedRnDeriv_nonneg (lam mu : Measure X) (x : X) :
    0 ≤ majorizedRnDeriv lam mu x :=
  ENNReal.toReal_nonneg

/-- If `mu` is finite and `lam ≤ mu`, then `0 ≤ majorizedRnDeriv lam mu ≤ 1` `mu`-a.e. -/
theorem ae_nonneg_and_le_one_majorizedRnDeriv [IsFiniteMeasure mu]
    (h_maj : IsMajorizedBy lam mu) :
    ∀ᵐ x ∂mu, 0 ≤ majorizedRnDeriv lam mu x ∧ majorizedRnDeriv lam mu x ≤ 1 := by
  have h_le : lam.rnDeriv mu ≤ᵐ[mu] 1 := Measure.rnDeriv_le_one_of_le h_maj
  filter_upwards [h_le] with x hx
  refine ⟨majorizedRnDeriv_nonneg lam mu x, ?_⟩
  have h_toReal : (lam.rnDeriv mu x).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top hx
  simpa [majorizedRnDeriv] using h_toReal

/-- Set-integral identity for `majorizedRnDeriv` when `mu` is finite and `lam ≤ mu`. -/
theorem setIntegral_majorizedRnDeriv_eq [IsFiniteMeasure mu] (h_maj : IsMajorizedBy lam mu)
    (A : Set X) :
    ∫ x in A, majorizedRnDeriv lam mu x ∂mu = (lam A).toReal := by
  have _ : IsFiniteMeasure lam := isFiniteMeasure_of_isMajorizedBy h_maj
  simpa [majorizedRnDeriv, Measure.real] using
    Measure.setIntegral_toReal_rnDeriv h_maj.absolutelyContinuous A

/-- `ℝ≥0∞`-valued set-integral identity for `majorizedRnDeriv` when `mu` is finite and
`lam ≤ mu`. -/
theorem measure_eq_ofReal_setIntegral_majorizedRnDeriv [IsFiniteMeasure mu]
    (h_maj : IsMajorizedBy lam mu) (A : Set X) :
    lam A = ENNReal.ofReal (∫ x in A, majorizedRnDeriv lam mu x ∂mu) := by
  have _ : IsFiniteMeasure lam := isFiniteMeasure_of_isMajorizedBy h_maj
  rw [setIntegral_majorizedRnDeriv_eq h_maj A, ENNReal.ofReal_toReal (measure_ne_top lam A)]

/-- Any `mu`-integrable function `g` whose set integrals recover `lam` on all measurable sets
agrees `mu`-a.e. with `majorizedRnDeriv lam mu`. -/
theorem ae_eq_majorizedRnDeriv_of_setIntegral_eq [IsFiniteMeasure mu]
    (h_maj : IsMajorizedBy lam mu) {g : X → ℝ} (hg : Integrable g mu)
    (h_eq : ∀ A : Set X, MeasurableSet A → (lam A).toReal = ∫ x in A, g x ∂mu) :
    g =ᵐ[mu] majorizedRnDeriv lam mu := by
  refine hg.ae_eq_of_forall_setIntegral_eq g (majorizedRnDeriv lam mu)
    (integrable_majorizedRnDeriv h_maj) fun A hA _ ↦ ?_
  rw [← h_eq A hA, setIntegral_majorizedRnDeriv_eq h_maj A]

/-- Radon–Nikodym theorem (majorization case): if `mu` is a finite measure on `(X, B)` and `lam`
is majorized by `mu` (hence also finite), then there exists a `mu`-integrable function `f : X → ℝ`
with `0 ≤ f ≤ 1` `mu`-a.e. such that `(lam A).toReal = ∫ x in A, f x ∂mu` for every measurable set
`A`, and `f` is unique up to `mu`-a.e. equality. -/
theorem radonNikodym_majorization [IsFiniteMeasure mu]
    (h_maj : IsMajorizedBy lam mu) :
    ∃ f : X → ℝ,
      Integrable f mu ∧
      (∀ᵐ x ∂mu, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ A : Set X, MeasurableSet A → (lam A).toReal = ∫ x in A, f x ∂mu) ∧
      (∀ g : X → ℝ, Integrable g mu →
        (∀ A : Set X, MeasurableSet A → (lam A).toReal = ∫ x in A, g x ∂mu) →
        g =ᵐ[mu] f) :=
  ⟨majorizedRnDeriv lam mu,
    integrable_majorizedRnDeriv h_maj,
    ae_nonneg_and_le_one_majorizedRnDeriv h_maj,
    fun A _ ↦ (setIntegral_majorizedRnDeriv_eq h_maj A).symm,
    fun _ hg h_eq ↦ ae_eq_majorizedRnDeriv_of_setIntegral_eq h_maj hg h_eq⟩

end MajorizationAndRadonNikodym

end Papers.arxiv_2404_12070
