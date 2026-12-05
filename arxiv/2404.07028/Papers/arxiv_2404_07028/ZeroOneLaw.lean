module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galit Ashkenazi-Golan, János Flesch, Arkadi
   Predtetchinski, Eilon Solan, "Approximations of expectations under infinite product
   measures", arXiv:2404.07028, https://arxiv.org/abs/2404.07028. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.Tail.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tail Equivalence, Universal Kolmogorov Zero-One Law, and Tail-Function Exact Expectations

This module formalizes the tail-equivalence framework, the universal-measurability extension of
Kolmogorov's zero-one law (Appendix Lemma 10), and the exact-point expectation property for bounded
real-valued and $\mathbb{R}^d$-valued tail functions from Galit Ashkenazi-Golan, János Flesch,
Arkadi Predtetchinski, and Eilon Solan, *Approximations of expectations under infinite product
measures* (`arXiv:2404.07028`, `main.tex`).

## Main declarations

- **Tail equivalence & tail subsets**: `ProbabilityTheory.TailEquiv`,
  `ProbabilityTheory.tailEquiv_def`, `ProbabilityTheory.tailEquiv_iff`,
  `ProbabilityTheory.TailEquiv.refl`, `ProbabilityTheory.TailEquiv.symm`,
  `ProbabilityTheory.TailEquiv.trans`, `ProbabilityTheory.equivalence_tailEquiv`,
  `ProbabilityTheory.tailSetoid`, `ProbabilityTheory.tailSetoid_rel`,
  `ProbabilityTheory.TailEquiv.update`, `ProbabilityTheory.measurableSet_tailEquiv`,
  `ProbabilityTheory.IsTailSet`, `ProbabilityTheory.isTailSet_def`,
  `ProbabilityTheory.isTailSet_iff`, `ProbabilityTheory.IsTailSet.mem_iff`,
  `ProbabilityTheory.isTailSet_empty`, `ProbabilityTheory.isTailSet_univ`,
  `ProbabilityTheory.IsTailSet.compl`, `ProbabilityTheory.isTailSet_compl_iff`,
  `ProbabilityTheory.IsTailSet.inter`, `ProbabilityTheory.IsTailSet.union`,
  `ProbabilityTheory.IsTailSet.diff`, `ProbabilityTheory.IsTailSet.iUnion`,
  `ProbabilityTheory.IsTailSet.iInter`, `ProbabilityTheory.isTailSet_preimage_quotientMk`,
  `ProbabilityTheory.isTailSet_of_measurableSet_tailProcess`.
- **Universal zero-one law (`\label{lemKolg}`)**:
  `ProbabilityTheory.infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet`,
  `ProbabilityTheory.toUniversallyMeasurable_infinitePi_eq_zero_or_one_of_isTailSet`,
  `ProbabilityTheory.infinitePi_eq_zero_or_one_of_measurableSet_tailProcess`.
- **Tail-function exact expectations & non-tail obstruction**:
  `ProbabilityTheory.ae_eq_integral_of_measurable_tailProcess_real`,
  `ProbabilityTheory.exists_eq_integral_of_measurable_tailProcess_real`,
  `ProbabilityTheory.ae_eq_integral_of_measurable_tailProcess_euclideanSpace`,
  `ProbabilityTheory.exists_eq_integral_of_measurable_tailProcess_euclideanSpace`,
  `ProbabilityTheory.exists_non_tail_not_exists_eq_integral`.

## Source correspondence

Corresponds to `main.tex`:
- Introduction (`line 79`): `ProbabilityTheory.ae_eq_integral_of_measurable_tailProcess_real`,
  `ProbabilityTheory.exists_eq_integral_of_measurable_tailProcess_real`,
  `ProbabilityTheory.exists_non_tail_not_exists_eq_integral`.
- Section 2, Claim 0 (`lines 171, 190–192`): `ProbabilityTheory.TailEquiv`,
  `ProbabilityTheory.tailSetoid`, `ProbabilityTheory.measurableSet_tailEquiv`,
  `ProbabilityTheory.IsTailSet`.
- Section 5 (`lines 302–304`):
  `ProbabilityTheory.ae_eq_integral_of_measurable_tailProcess_euclideanSpace`,
  `ProbabilityTheory.exists_eq_integral_of_measurable_tailProcess_euclideanSpace`.
- Appendix, Lemma 10 (`\label{lemKolg}`, `lines 309–324`):
  `Papers.«arxiv_2404_07028».infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet`,
  `Papers.«arxiv_2404_07028».toUniversallyMeasurable_infinitePi_eq_zero_or_one_of_isTailSet`,
  `Papers.«arxiv_2404_07028».infinitePi_eq_zero_or_one_of_measurableSet_tailProcess`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology symmDiff

namespace Papers.«arxiv_2404_07028»

/-! ### Tail equivalence relation and tail subsets -/

section TailEquiv

/-- Two sequences `x, y : ∀ i, X i` are *tail-equivalent* if they agree on all coordinates from some
cutoff index `n` onward. -/
def TailEquiv {X : ℕ → Type*} (x y : ∀ i, X i) : Prop :=
  ∃ n : ℕ, ∀ i ≥ n, x i = y i

/-- Definitional unfolding of `ProbabilityTheory.TailEquiv`. -/
theorem tailEquiv_def {X : ℕ → Type*} (x y : ∀ i, X i) :
    TailEquiv x y = (∃ n : ℕ, ∀ i ≥ n, x i = y i) :=
  rfl

/-- Characterization of `ProbabilityTheory.TailEquiv`. -/
@[simp, grind =]
theorem tailEquiv_iff {X : ℕ → Type*} {x y : ∀ i, X i} :
    TailEquiv x y ↔ ∃ n : ℕ, ∀ i ≥ n, x i = y i :=
  Iff.rfl

/-- Tail equivalence `ProbabilityTheory.TailEquiv` is reflexive. -/
@[refl]
protected theorem TailEquiv.refl {X : ℕ → Type*} (x : ∀ i, X i) : TailEquiv x x :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Tail equivalence `ProbabilityTheory.TailEquiv` is symmetric. -/
@[symm]
theorem TailEquiv.symm {X : ℕ → Type*} {x y : ∀ i, X i} (h : TailEquiv x y) :
    TailEquiv y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun i hi ↦ (hn i hi).symm⟩

/-- Tail equivalence `ProbabilityTheory.TailEquiv` is transitive. -/
@[trans]
theorem TailEquiv.trans {X : ℕ → Type*} {x y z : ∀ i, X i}
    (hxy : TailEquiv x y) (hyz : TailEquiv y z) : TailEquiv x z := by
  obtain ⟨n₁, hn₁⟩ := hxy
  obtain ⟨n₂, hn₂⟩ := hyz
  exact ⟨max n₁ n₂, fun i hi ↦
    (hn₁ i (le_of_max_le_left hi)).trans (hn₂ i (le_of_max_le_right hi))⟩

/-- Tail equivalence `ProbabilityTheory.TailEquiv` is an equivalence relation on `∀ i, X i`. -/
theorem equivalence_tailEquiv (X : ℕ → Type*) : Equivalence (@TailEquiv X) :=
  ⟨TailEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid` on `∀ i, X i` induced by tail equivalence `ProbabilityTheory.TailEquiv`. -/
def tailSetoid (X : ℕ → Type*) : Setoid (∀ i, X i) where
  r := TailEquiv
  iseqv := equivalence_tailEquiv X

/-- Relation characterization for `ProbabilityTheory.tailSetoid`. -/
@[simp, grind =]
theorem tailSetoid_rel {X : ℕ → Type*} {x y : ∀ i, X i} :
    (tailSetoid X).r x y ↔ TailEquiv x y :=
  Iff.rfl

/-- Updating a single coordinate `k` produces a sequence tail-equivalent to the original. -/
theorem TailEquiv.update {X : ℕ → Type*} (x : ∀ i, X i) (k : ℕ) (u : X k) :
    TailEquiv x (Function.update x k u) :=
  ⟨k + 1, fun i hi ↦ (Function.update_of_ne (by omega) u x).symm⟩

/-- When each coordinate measurable space has a measurable diagonal (`MeasurableEq`), the graph
of `ProbabilityTheory.TailEquiv` is measurable in `(∀ i, X i) × (∀ i, X i)`. -/
theorem measurableSet_tailEquiv {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableEq (X i)] :
    MeasurableSet {p : (∀ i, X i) × (∀ i, X i) | TailEquiv p.1 p.2} := by
  have h_eq : {p : (∀ i, X i) × (∀ i, X i) | TailEquiv p.1 p.2} =
      ⋃ n : ℕ, ⋂ i : {i : ℕ // n ≤ i}, {p : (∀ i, X i) × (∀ i, X i) | p.1 i.1 = p.2 i.1} := by
    ext ⟨x, y⟩
    simp [tailEquiv_iff]
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_eq_fun ((measurable_pi_apply i.1).comp measurable_fst)
    ((measurable_pi_apply i.1).comp measurable_snd)

end TailEquiv

section IsTailSet

/-- A subset `U : Set (∀ i, X i)` is a *tail set* if it is saturated under tail equivalence
`ProbabilityTheory.TailEquiv`. -/
def IsTailSet {X : ℕ → Type*} (U : Set (∀ i, X i)) : Prop :=
  ∀ ⦃x y : ∀ i, X i⦄, TailEquiv x y → (x ∈ U ↔ y ∈ U)

/-- Definitional unfolding of `ProbabilityTheory.IsTailSet`. -/
theorem isTailSet_def {X : ℕ → Type*} (U : Set (∀ i, X i)) :
    IsTailSet U = (∀ ⦃x y : ∀ i, X i⦄, TailEquiv x y → (x ∈ U ↔ y ∈ U)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsTailSet`. -/
theorem isTailSet_iff {X : ℕ → Type*} {U : Set (∀ i, X i)} :
    IsTailSet U ↔ ∀ ⦃x y : ∀ i, X i⦄, TailEquiv x y → (x ∈ U ↔ y ∈ U) :=
  Iff.rfl

/-- Membership invariance of a tail set along tail-equivalent sequences. -/
theorem IsTailSet.mem_iff {X : ℕ → Type*} {U : Set (∀ i, X i)} (hU : IsTailSet U)
    {x y : ∀ i, X i} (hxy : TailEquiv x y) : x ∈ U ↔ y ∈ U :=
  hU hxy

/-- The empty set is a tail set. -/
@[simp]
theorem isTailSet_empty {X : ℕ → Type*} : IsTailSet (∅ : Set (∀ i, X i)) :=
  fun _ _ _ ↦ Iff.rfl

/-- The whole space `Set.univ` is a tail set. -/
@[simp]
theorem isTailSet_univ {X : ℕ → Type*} : IsTailSet (Set.univ : Set (∀ i, X i)) :=
  fun _ _ _ ↦ Iff.rfl

/-- The complement of a tail set is a tail set. -/
theorem IsTailSet.compl {X : ℕ → Type*} {U : Set (∀ i, X i)} (hU : IsTailSet U) :
    IsTailSet Uᶜ :=
  fun _ _ hxy ↦ not_congr (hU hxy)

/-- Complement invariance for `ProbabilityTheory.IsTailSet`. -/
@[simp]
theorem isTailSet_compl_iff {X : ℕ → Type*} {U : Set (∀ i, X i)} :
    IsTailSet Uᶜ ↔ IsTailSet U :=
  ⟨fun h _ _ hxy ↦ not_iff_not.mp (h hxy), IsTailSet.compl⟩

/-- The intersection of two tail sets is a tail set. -/
theorem IsTailSet.inter {X : ℕ → Type*} {U V : Set (∀ i, X i)}
    (hU : IsTailSet U) (hV : IsTailSet V) : IsTailSet (U ∩ V) :=
  fun _ _ hxy ↦ and_congr (hU hxy) (hV hxy)

/-- The union of two tail sets is a tail set. -/
theorem IsTailSet.union {X : ℕ → Type*} {U V : Set (∀ i, X i)}
    (hU : IsTailSet U) (hV : IsTailSet V) : IsTailSet (U ∪ V) :=
  fun _ _ hxy ↦ or_congr (hU hxy) (hV hxy)

/-- The set difference of two tail sets is a tail set. -/
theorem IsTailSet.diff {X : ℕ → Type*} {U V : Set (∀ i, X i)}
    (hU : IsTailSet U) (hV : IsTailSet V) : IsTailSet (U \ V) :=
  hU.inter hV.compl

/-- Any indexed union of tail sets is a tail set. -/
theorem IsTailSet.iUnion {X : ℕ → Type*} {ι : Sort*} {U : ι → Set (∀ i, X i)}
    (hU : ∀ i, IsTailSet (U i)) : IsTailSet (⋃ i, U i) :=
  fun _ _ hxy ↦ by simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hU i hxy

/-- Any indexed intersection of tail sets is a tail set. -/
theorem IsTailSet.iInter {X : ℕ → Type*} {ι : Sort*} {U : ι → Set (∀ i, X i)}
    (hU : ∀ i, IsTailSet (U i)) : IsTailSet (⋂ i, U i) :=
  fun _ _ hxy ↦ by simp only [Set.mem_iInter]; exact forall_congr' fun i ↦ hU i hxy

/-- Every preimage of a subset of `Quotient (tailSetoid X)` under `Quotient.mk` is a tail set. -/
theorem isTailSet_preimage_quotientMk {X : ℕ → Type*} (S : Set (Quotient (tailSetoid X))) :
    IsTailSet (Quotient.mk (tailSetoid X) ⁻¹' S) := by
  intro x y hxy
  have hq : Quotient.mk (tailSetoid X) x = Quotient.mk (tailSetoid X) y :=
    Quotient.sound hxy
  simp only [Set.mem_preimage, hq]

/-- Every set measurable with respect to the Borel coordinate tail $\sigma$-algebra
`TauCeti.Probability.tailProcess` is a tail set. -/
theorem isTailSet_of_measurableSet_tailProcess {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {U : Set (∀ i, X i)}
    (hU : MeasurableSet[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] U) :
    IsTailSet U := by
  intro x y hxy
  obtain ⟨n, hn⟩ := hxy
  have hU_fam := TauCeti.Probability.tailProcess_le_tailFamily
    (fun k (z : ∀ i, X i) ↦ z k) n U hU
  rw [TauCeti.Probability.tailFamily_eq_comap_shift] at hU_fam
  obtain ⟨S, -, rfl⟩ := hU_fam
  have hshift : (fun k ↦ x (n + k)) = (fun k ↦ y (n + k)) :=
    funext fun k ↦ hn (n + k) (Nat.le_add_right n k)
  simp only [Set.mem_preimage, hshift]

end IsTailSet

/-! ### Universal Kolmogorov zero-one law -/

section UniversalZeroOne

private lemma exists_comap_tail_ae_eq {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)] {U : Set (∀ i, X i)}
    (hU_meas : MeasureTheory.UniversallyMeasurableSet U) (hU_tail : IsTailSet U)
    (x₀ : ∀ i, X i) (n : ℕ) :
    ∃ U' : Set (∀ i, X i),
      MeasurableSet[MeasurableSpace.comap (Set.Ici n).domRestrict inferInstance] U' ∧
        U =ᵐ[Measure.infinitePi σ] U' := by
  let ins : (∀ i : Set.Ici n, X i) → (∀ i, X i) :=
    fun z i ↦ if hi : n ≤ i then z ⟨i, hi⟩ else x₀ i
  have hins_meas : Measurable ins := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : n ≤ i
    · have hfn : (fun z ↦ ins z i) = fun z ↦ z ⟨i, hi⟩ :=
        funext fun z ↦ dite_eq_left hi
      rw [hfn]
      exact measurable_pi_apply (⟨i, hi⟩ : Set.Ici n)
    · have hfn : (fun z ↦ ins z i) = fun _ ↦ x₀ i :=
        funext fun z ↦ dite_eq_right hi
      rw [hfn]
      exact measurable_const
  let μT : Measure (∀ i : Set.Ici n, X i) := Measure.infinitePi fun i : Set.Ici n ↦ σ i
  let V : Set (∀ i : Set.Ici n, X i) := ins ⁻¹' U
  have hV_pre : U = (Set.Ici n).domRestrict ⁻¹' V := by
    ext x
    refine hU_tail ⟨n, fun i hi ↦ ?_⟩
    dsimp only [ins]
    split_ifs with h
    · rfl
    · exact absurd hi h
  obtain ⟨D, hD_meas, hVD⟩ := (hU_meas.preimage hins_meas).nullMeasurableSet μT
  refine ⟨(Set.Ici n).domRestrict ⁻¹' D, ⟨D, hD_meas, rfl⟩, ?_⟩
  let N : Set (∀ i : Set.Ici n, X i) := toMeasurable μT (V ∆ D)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μT (V ∆ D)
  have hN_zero : μT N = 0 := by
    rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]
    exact hVD
  have hpre_zero : (Measure.infinitePi σ) ((Set.Ici n).domRestrict ⁻¹' N) = 0 := by
    rw [← Measure.map_apply (Set.measurable_restrict (Set.Ici n)) hN_meas,
      Measure.infinitePi_map_restrict']
    exact hN_zero
  rw [← measure_symmDiff_eq_zero_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hpre_zero
  rw [hV_pre, ← Set.preimage_symmDiff] at hx
  exact subset_toMeasurable μT (V ∆ D) hx

private noncomputable def prefixFiltration (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    Filtration ℕ (inferInstance : MeasurableSpace (∀ i, X i)) where
  seq n := MeasurableSpace.comap (Set.Iio n).domRestrict inferInstance
  mono' _ _ hmn := by
    let proj : (∀ i : Set.Iio _, X i) → (∀ i : Set.Iio _, X i) :=
      fun y i ↦ y ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    have hproj : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact (hproj.comp (comap_measurable (Set.Iio _).domRestrict)).comap_le
  le' n := (Set.measurable_restrict (Set.Iio n)).comap_le

private lemma iSup_prefixFiltration (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    ⨆ n, prefixFiltration X n = (inferInstance : MeasurableSpace (∀ i, X i)) := by
  refine le_antisymm (iSup_le fun n ↦ (prefixFiltration X).le n) ?_
  refine iSup_le fun i ↦ Measurable.comap_le ?_
  have heval : (fun x : ∀ j, X j ↦ x i) =
      (fun y : ∀ j : Set.Iio (i + 1), X j ↦ y ⟨i, Nat.lt_succ_self i⟩) ∘
        (Set.Iio (i + 1)).domRestrict := rfl
  rw [heval]
  have h1 : Measurable (fun y : ∀ j : Set.Iio (i + 1), X j ↦ y ⟨i, Nat.lt_succ_self i⟩) :=
    measurable_pi_apply _
  have h2 : Measurable[prefixFiltration X (i + 1)] (Set.Iio (i + 1)).domRestrict :=
    comap_measurable _
  exact (h1.comp h2).mono (le_iSup (prefixFiltration X) (i + 1)) le_rfl

/-- **Universal Kolmogorov zero-one law**: under an infinite product of probability measures
`Measure.infinitePi σ`, every universally measurable tail set has measure `0` or `1`. -/
theorem infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {U : Set (∀ i, X i)}
    (hU_meas : MeasureTheory.UniversallyMeasurableSet U) (hU_tail : IsTailSet U) :
    (Measure.infinitePi σ) U = 0 ∨ (Measure.infinitePi σ) U = 1 := by
  classical
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  have hne : ∀ i, Nonempty (X i) := fun i ↦ MeasureTheory.nonempty_of_isProbabilityMeasure (σ i)
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (hne i)
  let ℱ := prefixFiltration X
  obtain ⟨B, hB_meas, hUB⟩ := hU_meas.nullMeasurableSet μ
  let g : (∀ i, X i) → ℝ := B.indicator 1
  have hg_meas : StronglyMeasurable g := stronglyMeasurable_one.indicator hB_meas
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hB_meas
  have hg_mul : (fun x ↦ g x * g x) = g := by
    ext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hg_le_one : ∀ x, ‖g x‖ₑ ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hint_g : ∫ x, g x ∂μ = (μ U).toReal := by
    rw [integral_indicator_one hB_meas, Measure.real_def, measure_congr hUB]
  have h_eq_step (n : ℕ) : ∫ x, μ[g | ℱ n] x * g x ∂μ = (μ U).toReal * (μ U).toReal := by
    obtain ⟨U', hU'_comap, hUU'⟩ := exists_comap_tail_ae_eq σ hU_meas hU_tail x₀ n
    have hU'_meas : MeasurableSet U' :=
      ((Set.measurable_restrict (Set.Ici n)).comap_le) U' hU'_comap
    let h : (∀ i, X i) → ℝ := U'.indicator 1
    have hh_ae : h =ᵐ[μ] g := by
      filter_upwards [hUU'.symm.trans hUB] with x hx
      dsimp only [h, g]
      rw [Set.indicator_apply, Set.indicator_apply, hx]
    have hdisj : Disjoint (Set.Iio n) (Set.Ici n) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
    have hind_dom : IndepFun (Set.Iio n).domRestrict (Set.Ici n).domRestrict μ :=
      TauCeti.Probability.indepFun_domRestrict_infinitePi σ hdisj
    have hce_meas : Measurable[ℱ n] μ[g | ℱ n] := stronglyMeasurable_condExp.measurable
    have hh_meas : Measurable[MeasurableSpace.comap (Set.Ici n).domRestrict inferInstance] h :=
      (measurable_const : Measurable[MeasurableSpace.comap (Set.Ici n).domRestrict inferInstance]
        (1 : (∀ i, X i) → ℝ)).indicator hU'_comap
    have hind : IndepFun μ[g | ℱ n] h μ :=
      (IndepFun_iff_Indep _ _ _).mpr
        (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp hind_dom)
          hce_meas.comap_le hh_meas.comap_le)
    have hmul_ae : (fun x ↦ μ[g | ℱ n] x * h x) =ᵐ[μ] fun x ↦ μ[g | ℱ n] x * g x :=
      hh_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [← integral_congr_ae hmul_ae,
      hind.integral_fun_mul_eq_mul_integral
        (stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable
        (measurable_one.indicator hU'_meas).aestronglyMeasurable,
      integral_condExp (ℱ.le n), integral_congr_ae hh_ae, hint_g]
  have hFi : ∀ n, Integrable (fun x ↦ μ[g | ℱ n] x * g x) μ := fun n ↦
    integrable_condExp.mul_bdd (c := 1) hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B <;> simp [g, hx])
  have hce_top : μ[g | ⨆ n, ℱ n] =ᵐ[μ] g := by
    rw [iSup_prefixFiltration X]
    exact condExp_of_aestronglyMeasurable' le_rfl hg_meas.aestronglyMeasurable hg_int
  have hL1_ce : Tendsto (fun n ↦ eLpNorm (μ[g | ℱ n] - g) 1 μ) atTop (𝓝 0) := by
    refine (MeasureTheory.tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ) g).congr fun n ↦ ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hce_top] with x hx
    simp only [Pi.sub_apply, hx]
  have hL1_prod : Tendsto
      (fun n ↦ eLpNorm ((fun x ↦ μ[g | ℱ n] x * g x) - fun x ↦ g x * g x) 1 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_ce
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono_eNorm
        ((hFi n).aestronglyMeasurable.sub
          (hg_meas.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)) fun x ↦ ?_
    calc ‖μ[g | ℱ n] x * g x - g x * g x‖ₑ
        = ‖(μ[g | ℱ n] x - g x) * g x‖ₑ := by rw [sub_mul]
      _ = ‖μ[g | ℱ n] x - g x‖ₑ * ‖g x‖ₑ := eNorm_mul _ _
      _ ≤ ‖μ[g | ℱ n] x - g x‖ₑ * 1 := mul_le_mul_right (hg_le_one x) _
      _ = ‖μ[g | ℱ n] x - g x‖ₑ := mul_one _
  have htend : Tendsto (fun n ↦ ∫ x, μ[g | ℱ n] x * g x ∂μ) atTop (𝓝 (∫ x, g x * g x ∂μ)) :=
    tendsto_integral_of_L1' (fun x ↦ g x * g x) (Eventually.of_forall hFi) hL1_prod
  have hconst : Tendsto (fun _ : ℕ ↦ (μ U).toReal * (μ U).toReal) atTop (𝓝 (μ U).toReal) := by
    simpa only [h_eq_step, hg_mul, hint_g] using htend
  have hsq : (μ U).toReal * (μ U).toReal = (μ U).toReal :=
    tendsto_const_nhds_iff.mp hconst
  have h01 : (μ U).toReal = 0 ∨ (μ U).toReal = 1 := by
    rcases eq_or_ne (μ U).toReal 0 with h0 | hne0
    · exact Or.inl h0
    · exact Or.inr ((mul_eq_right₀ hne0).mp hsq)
  rcases h01 with h0 | h1
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff (μ U)).mp h0 |>.resolve_right (measure_ne_top μ U))
  · exact Or.inr ((ENNReal.toReal_eq_one_iff (μ U)).mp h1)

/-- Corollary of the universal Kolmogorov zero-one law for the canonical extension
`Measure.toUniversallyMeasurable` on `MeasurableSpace.universallyMeasurable (∀ i, X i)`. -/
theorem toUniversallyMeasurable_infinitePi_eq_zero_or_one_of_isTailSet
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {U : Set (∀ i, X i)}
    (hU_meas : MeasureTheory.UniversallyMeasurableSet U) (hU_tail : IsTailSet U) :
    (Measure.infinitePi σ).toUniversallyMeasurable U = 0 ∨
      (Measure.infinitePi σ).toUniversallyMeasurable U = 1 := by
  rw [MeasureTheory.toUniversallyMeasurable_apply_of_universallyMeasurableSet _ hU_meas]
  exact infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet σ hU_meas hU_tail

private lemma tailProcess_le_pi (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k) ≤
      (inferInstance : MeasurableSpace (∀ i, X i)) :=
  TauCeti.Probability.tailProcess_le_ambient 0 fun k _ ↦ measurable_pi_apply k

/-- Borel Kolmogorov zero-one law for the coordinate tail $\sigma$-algebra
`TauCeti.Probability.tailProcess`: every Borel tail event has `Measure.infinitePi σ`-measure
`0` or `1`. -/
theorem infinitePi_eq_zero_or_one_of_measurableSet_tailProcess
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {U : Set (∀ i, X i)}
    (hU : MeasurableSet[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] U) :
    (Measure.infinitePi σ) U = 0 ∨ (Measure.infinitePi σ) U = 1 :=
  infinitePi_eq_zero_or_one_of_universallyMeasurableSet_isTailSet σ
    (tailProcess_le_pi X U hU).universallyMeasurableSet
    (isTailSet_of_measurableSet_tailProcess hU)

end UniversalZeroOne

/-! ### Exact-point expectations for tail-measurable functions and non-tail obstruction -/

section TailExpectation

private lemma integrable_of_bounded_range {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {f : Ω → E} (hf_meas : AEStronglyMeasurable f μ) (hf_bdd : Bornology.IsBounded (Set.range f)) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf_bdd.exists_norm_le
  exact Integrable.of_bound hf_meas C (Eventually.of_forall fun x ↦ hC (f x) ⟨x, rfl⟩)

private lemma ae_eq_integral_of_measurable_tailProcess_aux
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : (∀ i, X i) → E}
    (hf_tail : Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ x ∂(Measure.infinitePi σ), f x = ∫ y, f y ∂(Measure.infinitePi σ) := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  have hm_le : TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k) ≤
      (inferInstance : MeasurableSpace (∀ i, X i)) := tailProcess_le_pi X
  have htriv : ∀ s,
      MeasurableSet[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] s →
        μ s = 0 ∨ μ s = 1 :=
    fun _ hs ↦ infinitePi_eq_zero_or_one_of_measurableSet_tailProcess σ hs
  have hf_strong :
      StronglyMeasurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f :=
    hf_tail.stronglyMeasurable
  have hf_int : Integrable f μ :=
    integrable_of_bounded_range (hf_strong.mono hm_le).aestronglyMeasurable hf_bdd
  have hce_const :
      μ[f | TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] =ᵐ[μ]
        fun _ ↦ ∫ y, f y ∂μ :=
    TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one hm_le htriv f
  rwa [condExp_of_stronglyMeasurable hm_le hf_strong hf_int] at hce_const

/-- A bounded real-valued tail-measurable function on a countable product of probability spaces
equals its expectation `Measure.infinitePi σ`-almost everywhere. -/
theorem ae_eq_integral_of_measurable_tailProcess_real
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ}
    (hf_tail : Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ x ∂(Measure.infinitePi σ), f x = ∫ y, f y ∂(Measure.infinitePi σ) :=
  ae_eq_integral_of_measurable_tailProcess_aux σ hf_tail hf_bdd

/-- Every bounded real-valued tail-measurable function on a countable product of probability spaces
attains its expectation at some point `x`. -/
theorem exists_eq_integral_of_measurable_tailProcess_real
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ}
    (hf_tail : Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ x : ∀ i, X i, f x = ∫ y, f y ∂(Measure.infinitePi σ) :=
  (ae_eq_integral_of_measurable_tailProcess_real σ hf_tail hf_bdd).exists

/-- A bounded `EuclideanSpace ℝ (Fin d)`-valued tail-measurable function on a countable product of
probability spaces equals its expectation `Measure.infinitePi σ`-almost everywhere. -/
theorem ae_eq_integral_of_measurable_tailProcess_euclideanSpace
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {d : ℕ}
    {f : (∀ i, X i) → EuclideanSpace ℝ (Fin d)}
    (hf_tail : Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ x ∂(Measure.infinitePi σ), f x = ∫ y, f y ∂(Measure.infinitePi σ) :=
  ae_eq_integral_of_measurable_tailProcess_aux σ hf_tail hf_bdd

/-- Every bounded `EuclideanSpace ℝ (Fin d)`-valued tail-measurable function on a countable product
of probability spaces attains the coordinatewise expectations
`∫ y, (f y).ofLp j ∂(Measure.infinitePi σ)` simultaneously at some point `x`. -/
theorem exists_eq_integral_of_measurable_tailProcess_euclideanSpace
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {d : ℕ}
    {f : (∀ i, X i) → EuclideanSpace ℝ (Fin d)}
    (hf_tail : Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∃ x : ∀ i, X i, ∀ j : Fin d,
      (f x).ofLp j = ∫ y, (f y).ofLp j ∂(Measure.infinitePi σ) := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  have hf_int : Integrable f μ :=
    integrable_of_bounded_range
      (hf_tail.mono (tailProcess_le_pi X) le_rfl).stronglyMeasurable.aestronglyMeasurable hf_bdd
  obtain ⟨x, hx⟩ :=
    (ae_eq_integral_of_measurable_tailProcess_euclideanSpace σ hf_tail hf_bdd).exists
  refine ⟨x, fun j ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j
  have hL : ∫ y, L (f y) ∂μ = L (∫ y, f y ∂μ) := L.integral_comp_comm hf_int
  change L (f x) = ∫ y, L (f y) ∂μ
  rw [hL, hx]

/-- Without the tail-measurability assumption, a bounded Borel-measurable function on `ℕ → Bool`
under a product probability measure need not attain its expectation at any point. -/
theorem exists_non_tail_not_exists_eq_integral :
    ∃ (σ : ℕ → Measure Bool) (f : (ℕ → Bool) → ℝ),
      (∀ i, IsProbabilityMeasure (σ i)) ∧
        Measurable f ∧ Bornology.IsBounded (Set.range f) ∧
        ¬ ∃ x : ℕ → Bool, f x = ∫ y, f y ∂(Measure.infinitePi σ) := by
  let σ₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  let σ : ℕ → Measure Bool := fun _ ↦ σ₀
  have hσ₀ : IsProbabilityMeasure σ₀ := by
    refine ⟨?_⟩
    simp [σ₀, ENNReal.inv_two_add_inv_two]
  have hσ : ∀ i, IsProbabilityMeasure (σ i) := fun _ ↦ hσ₀
  let A : Set (ℕ → Bool) := (fun x : ℕ → Bool ↦ x 0) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton true)
  let f : (ℕ → Bool) → ℝ := A.indicator 1
  have hf_meas : Measurable f := measurable_one.indicator hA
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hint : ∫ y, f y ∂(Measure.infinitePi σ) = 1 / 2 := by
    have hmeasA : (Measure.infinitePi σ) A = 1 / 2 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        Measure.infinitePi_map_eval σ 0]
      simp [σ, σ₀]
    rw [integral_indicator_one hA, Measure.real_def, hmeasA]
    norm_num
  refine ⟨σ, f, hσ, hf_meas, hf_bdd, ?_⟩
  rintro ⟨x, hx⟩
  rw [hint] at hx
  by_cases hxA : x ∈ A <;> simp [f, hxA] at hx

end TailExpectation

end Papers.«arxiv_2404_07028»
