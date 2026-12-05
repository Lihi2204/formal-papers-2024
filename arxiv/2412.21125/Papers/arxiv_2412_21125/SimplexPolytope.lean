module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21125.ConvexGeometry
public import Papers.arxiv_2412_21125.TestingGame
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Papers.arxiv_2412_21125.FiniteDomain

/-!
# Finite-Polytope Extreme Points, Simplex Bijection, and Full-Support Witnesses

This module formalizes the finite-polytope vertex representation and finite-domain simplex
correspondence used in Section 6 (`sec:finite`) and Appendix C (`app:loose`) of Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`), under
standard Lean axioms:

- Closedness (`isClosed_polyhedron`), finiteness of extreme points
  (`finite_extremePoints_polyhedron`), and Krein–Milman polytope representation
  (`compact_polyhedron_eq_convexHull_extremePoints`) for finite-index `TauCeti.polyhedron` sets
  in `ℝᵈ`.
- Compactness of `stdSimplexEuc d` (`isCompact_stdSimplexEuc`) and the inverse bijection between
  `probSpace X` and `stdSimplexEuc d` on a finite domain `X ≃ Fin d` (`simplexToProb`,
  `probToSimplex_simplexToProb`, `simplexToProb_probToSimplex`, `probToSimplex_injOn`,
  `expectReal_eq_sum_probToSimplex`, `expectVec_eq_sum_probToSimplex`).
- Existence of a fully supported witness `P★ ∈ H` with `⟨P★, E⟩ = 1` for every maximal
  e-variable `E ∈ maxEVars X H` (`exists_fullSupport_expect_eq_one_of_maximal`).
- Finite-index polyhedron representations (`exists_polyhedron_of_isLooseConstraintPair`,
  `exists_polyhedron_of_isConstraint`), positivity of `atomSup`
  (`atomSup_pos_of_isProperLooseConstraintPair`), and existence of fully supported hypothesis
  elements (`exists_fullSupport_of_isProperLooseConstraintPair`) for proper loose constraints.

## Main declarations

- `Papers.«arxiv-2412.21125».isClosed_polyhedron`,
  `Papers.«arxiv-2412.21125».finite_extremePoints_polyhedron`,
  `Papers.«arxiv-2412.21125».compact_polyhedron_eq_convexHull_extremePoints`
- `Papers.«arxiv-2412.21125».simplexToProb`, `Papers.«arxiv-2412.21125».probToSimplex_injOn`,
  `Papers.«arxiv-2412.21125».expectReal_eq_sum_probToSimplex`,
  `Papers.«arxiv-2412.21125».expectVec_eq_sum_probToSimplex`
- `Papers.«arxiv-2412.21125».exists_fullSupport_expect_eq_one_of_maximal`
- `Papers.«arxiv-2412.21125».exists_polyhedron_of_isLooseConstraintPair`,
  `Papers.«arxiv-2412.21125».exists_polyhedron_of_isConstraint`,
  `Papers.«arxiv-2412.21125».atomSup_pos_of_isProperLooseConstraintPair`,
  `Papers.«arxiv-2412.21125».exists_fullSupport_of_isProperLooseConstraintPair`

## Source correspondence

- Section 6 (`sec:finite`, `main.tex:380–390`): `finite_extremePoints_polyhedron`,
  `compact_polyhedron_eq_convexHull_extremePoints`,
  `exists_fullSupport_expect_eq_one_of_maximal`.
- Appendix C (`app:loose`, `main.tex:855, 875`):
  `exists_polyhedron_of_isLooseConstraintPair`,
  `atomSup_pos_of_isProperLooseConstraintPair`,
  `exists_fullSupport_of_isProperLooseConstraintPair`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Finite-polytope extreme points and finite-domain simplex correspondence -/

/-- Every intersection `TauCeti.polyhedron f c` of linear half-spaces in `ℝᵈ` is closed. -/
theorem isClosed_polyhedron {d : ℕ} {ι : Type*}
    (f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : ι → ℝ) :
    IsClosed (TauCeti.polyhedron f c) := by
  have heq : TauCeti.polyhedron f c = ⋂ j : ι, {x | c j ≤ f j x} := by
    ext x; simp [TauCeti.mem_polyhedron]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le continuous_const (f j).continuous_of_finiteDimensional

/-- A polyhedron in `ℝᵈ` defined by finitely many linear inequalities has finitely many extreme
points. -/
theorem finite_extremePoints_polyhedron {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : ι → ℝ) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f c)).Finite := by
  refine (Set.toFinite (Set.univ : Set (Set ι))).of_injOn
    (mapsTo_univ (TauCeti.activeSet f c) _) ?_
  intro x₁ hx₁ x₂ hx₂ hact
  obtain ⟨_, h₁⟩ := TauCeti.mem_extremePoints_polyhedron_iff.mp hx₁
  refine sub_eq_zero.mp (h₁ (x₁ - x₂) fun j hj ↦ ?_)
  have hj₂ : j ∈ TauCeti.activeSet f c x₂ := hact ▸ hj
  rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hj₂, sub_self]

/-- Every compact finite-index polyhedron in `ℝᵈ` equals the convex hull of its extreme points. -/
theorem compact_polyhedron_eq_convexHull_extremePoints {d : ℕ} {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))} {c : ι → ℝ}
    (hcomp : IsCompact (TauCeti.polyhedron f c)) :
    TauCeti.polyhedron f c = convexHull ℝ (Set.extremePoints ℝ (TauCeti.polyhedron f c)) := by
  have hfin := finite_extremePoints_polyhedron f c
  conv_lhs => rw [← closure_convexHull_extremePoints hcomp TauCeti.convex_polyhedron]
  exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq

/-- The Euclidean probability simplex `stdSimplexEuc d ⊆ ℝᵈ` is compact. -/
theorem isCompact_stdSimplexEuc (d : ℕ) : IsCompact (stdSimplexEuc d) := by
  have hclosed : IsClosed (stdSimplexEuc d) := by
    rw [stdSimplexEuc_def, show {v : EuclideanSpace ℝ (Fin d) |
        (∀ i : Fin d, 0 ≤ v i) ∧ ∑ i : Fin d, v i = 1} =
        (⋂ i : Fin d, {v | 0 ≤ v i}) ∩ {v | ∑ i : Fin d, v i = 1} by ext; simp]
    refine (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
      Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hbox.of_isClosed_subset hclosed fun v hv ↦ ?_
  obtain ⟨hnn, hsum⟩ := mem_stdSimplexEuc_iff.mp hv
  refine ⟨fun i ↦ v i, fun i _ ↦ ⟨hnn i, ?_⟩, rfl⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

private lemma finset_sum_measure_apply' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) : (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma support_finset_sum_measure' {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) :
    (∑ i ∈ s, ν i).support = ⋃ i ∈ s, (ν i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add, ih, Finset.set_biUnion_insert]

private lemma support_smul_measure' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x; simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
  exact ⟨fun h U hU ↦ pos_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using h U hU,
    fun h U hU ↦ ENNReal.mul_pos hc0 (h U hU).ne'⟩

/-- Probability measure on `ℝⁿ` supported in `X` associated with a simplex vector
`v ∈ stdSimplexEuc d` along an enumeration `e : X ≃ Fin d`. -/
noncomputable def simplexToProb {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨∑ i : Fin d, ENNReal.ofReal (v.1 i) • Measure.dirac (e.symm i).1,
    ⟨by
      obtain ⟨hnn, hsum⟩ := mem_stdSimplexEuc_iff.mp v.2
      rw [finset_sum_measure_apply']
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, hsum, ENNReal.ofReal_one]⟩⟩

theorem simplexToProb_def {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) :
    ((simplexToProb e v : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin d, ENNReal.ofReal (v.1 i) • Measure.dirac (e.symm i).1 := by
  rfl

@[simp]
theorem coe_simplexToProb {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) :
    ((simplexToProb e v : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin d, ENNReal.ofReal (v.1 i) • Measure.dirac (e.symm i).1 := by
  rfl

/-- Every probability measure constructed by `simplexToProb e` belongs to `probSpace X`. -/
theorem simplexToProb_mem_probSpace {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) :
    simplexToProb e v ∈ probSpace X := by
  rw [mem_probSpace_iff, coe_simplexToProb, support_finset_sum_measure']
  refine iUnion₂_subset fun i _ ↦ ?_
  by_cases h0 : ENNReal.ofReal (v.1 i) = 0
  · simp [h0]
  · rw [support_smul_measure' h0, ← coe_diracProb, support_diracProb, singleton_subset_iff]
    exact (e.symm i).2

/-- `probToSimplex e` is a left inverse to `simplexToProb e` on `stdSimplexEuc d`. -/
@[simp]
theorem probToSimplex_simplexToProb {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) :
    probToSimplex e (simplexToProb e v) = v.1 := by
  obtain ⟨hnn, -⟩ := mem_stdSimplexEuc_iff.mp v.2
  ext i
  rw [probToSimplex_apply, coe_simplexToProb, finset_sum_measure_apply']
  have hterm : ∀ j : Fin d,
      (ENNReal.ofReal (v.1 j) • Measure.dirac (e.symm j).1) {(e.symm i).1} =
        if j = i then ENNReal.ofReal (v.1 i) else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (e.symm j).1 ≠ (e.symm i).1 := fun h ↦
        hji (e.symm.injective (Subtype.ext h))
      have hnot : (e.symm j).1 ∉ ({(e.symm i).1} : Set (EuclideanSpace ℝ (Fin n))) := hne
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hnot,
        mul_zero]
      simp [hji]
  simp [hterm, ENNReal.toReal_ofReal (hnn i)]

/-- `simplexToProb e` recovers every `P ∈ probSpace X` from `probToSimplex e P`. -/
theorem simplexToProb_probToSimplex {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ probSpace X) :
    simplexToProb e ⟨probToSimplex e P,
      (probToSimplex_mem_intrinsicInterior_iff e hP).1⟩ = P := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_simplexToProb]
  let μP : Measure (EuclideanSpace ℝ (Fin n)) := P
  let s : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image fun i : Fin d ↦ (e.symm i).1
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin n))) = X := by
    ext z; simp only [s, Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hz ↦ ⟨e ⟨z, hz⟩, by simp⟩⟩
  have hae_s : ∀ᵐ z ∂μP, z ∈ s := by
    rw [ae_iff, show {z | z ∉ s} = Xᶜ by ext z; simp [← hs_coe]]
    exact measure_compl_eq_zero_of_mem_probSpace hP
  have h1 := Measure.ae_mem_finset_iff.mp hae_s
  have hinj : Function.Injective fun i : Fin d ↦ (e.symm i).1 :=
    Subtype.val_injective.comp e.symm.injective
  dsimp only [s] at h1
  rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h] at h1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1.symm
  rw [probToSimplex_apply, ENNReal.ofReal_toReal (measure_ne_top μP _)]

/-- On a finite domain `X ⊆ ℝⁿ` enumerated by `e : X ≃ Fin d`, `probToSimplex e` is injective on
`probSpace X`. -/
theorem probToSimplex_injOn {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (e : X ≃ Fin d) :
    Set.InjOn (probToSimplex e) (probSpace X) := by
  intro P₁ hP₁ P₂ hP₂ heq
  have hsub : (⟨probToSimplex e P₁, (probToSimplex_mem_intrinsicInterior_iff e hP₁).1⟩ :
      {v : EuclideanSpace ℝ (Fin d) // v ∈ stdSimplexEuc d}) =
      ⟨probToSimplex e P₂, (probToSimplex_mem_intrinsicInterior_iff e hP₂).1⟩ :=
    Subtype.ext heq
  calc
    P₁ = simplexToProb e ⟨probToSimplex e P₁,
          (probToSimplex_mem_intrinsicInterior_iff e hP₁).1⟩ :=
      (simplexToProb_probToSimplex e hP₁).symm
    _ = simplexToProb e ⟨probToSimplex e P₂,
          (probToSimplex_mem_intrinsicInterior_iff e hP₂).1⟩ := congrArg (simplexToProb e) hsub
    _ = P₂ := simplexToProb_probToSimplex e hP₂

private lemma isFiniteMeasure_subMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (subMeasure X P) :=
  ⟨by rw [subMeasure_apply hX P MeasurableSet.univ]; exact measure_lt_top _ _⟩

/-- Finite-domain scalar expectation formula along an enumeration `e : X ≃ Fin d`. -/
theorem expectReal_eq_sum_probToSimplex {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    expectReal X P f = ∑ i : Fin d, probToSimplex e P i * f (e.symm i) := by
  have _ : Fintype X := Fintype.ofEquiv (Fin d) e.symm
  have hX : IsClosed X := X.toFinite.isClosed
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure hX P
  rw [expectReal_apply, integral_fintype Integrable.of_finite, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, Measure.real, subMeasure_singleton hX P (e.symm i), probToSimplex_apply]

/-- Finite-domain vector expectation formula along an enumeration `e : X ≃ Fin d`. -/
theorem expectVec_eq_sum_probToSimplex {n d m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    expectVec X P Φ = ∑ i : Fin d, probToSimplex e P i • Φ (e.symm i) := by
  have _ : Fintype X := Fintype.ofEquiv (Fin d) e.symm
  have hX : IsClosed X := X.toFinite.isClosed
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure hX P
  rw [expectVec_apply, integral_fintype Integrable.of_finite, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real, subMeasure_singleton hX P (e.symm i), probToSimplex_apply]

/-! ### Full-support witness for maximal e-variables on finite domains -/

private lemma expectENN_eq_ofReal_expectReal_of_nonneg {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    expectENN X P f = ENNReal.ofReal (expectReal X P f) := by
  cases nonempty_fintype X
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure hX P
  rw [expectENN_apply, expectReal_apply, lintegral_fintype, integral_fintype Integrable.of_finite]
  have hnn : ∀ x : X, 0 ≤ (subMeasure X P).real {x} * f x := fun x ↦
    mul_nonneg measureReal_nonneg (hf x)
  simp only [smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfin : subMeasure X P {x} ≠ ⊤ := by
    rw [subMeasure_singleton hX P x]; exact measure_ne_top _ _
  rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal hfin, mul_comm]

private lemma euc_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum ((LinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap) g s

/-- For a probability measure `P ∈ probSpace X` on a finite set `X ⊆ ℝⁿ`, a point `x ∈ X` belongs
to `supp P` if and only if `P({x}) > 0`. -/
theorem mem_support_iff_measure_singleton_pos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} [Finite X]
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probSpace X) (x : X) :
    (x : EuclideanSpace ℝ (Fin n)) ∈ (P : Measure (EuclideanSpace ℝ (Fin n))).support ↔
      0 < (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} := by
  refine ⟨fun hx ↦ ?_, fun hpos ↦ (Measure.mem_support_iff_forall _).mpr fun U hU ↦
    hpos.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := (X \ {(x : EuclideanSpace ℝ (Fin n))})ᶜ
  have hU_open : IsOpen U := X.toFinite.sdiff.isClosed.isOpen_compl
  have hxU : (x : EuclideanSpace ℝ (Fin n)) ∈ U := fun h ↦ h.2 rfl
  have hposU : 0 < (P : Measure (EuclideanSpace ℝ (Fin n))) U :=
    (Measure.mem_support_iff_forall _).mp hx U (hU_open.mem_nhds hxU)
  have hsub : U ⊆ {(x : EuclideanSpace ℝ (Fin n))} ∪ Xᶜ := fun z hz ↦ by
    by_cases hzX : z ∈ X
    · exact Or.inl (by_contra fun hzx ↦ hz ⟨hzX, hzx⟩)
    · exact Or.inr hzX
  have hle := (measure_mono hsub).trans
    (measure_union_le (μ := (P : Measure (EuclideanSpace ℝ (Fin n))))
      {(x : EuclideanSpace ℝ (Fin n))} Xᶜ)
  rw [measure_compl_eq_zero_of_mem_probSpace hP, add_zero] at hle
  exact hposU.trans_le hle

/-- On a closed finite domain `X ⊆ ℝⁿ`, `E ∈ eVars X H` if and only if `E ≥ 0` and
`expectReal X P E ≤ 1` for every `P ∈ H`. -/
theorem mem_eVars_iff_expectReal_le_one {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    E ∈ eVars X H ↔ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ H, expectReal X P E ≤ 1 := by
  cases nonempty_fintype X
  rw [mem_eVars_iff, isEVariable_iff]
  refine ⟨fun ⟨_, hnn, hexp⟩ ↦ ⟨hnn, fun P hPH ↦ ?_⟩,
    fun ⟨hnn, hexp⟩ ↦ ⟨Measurable.of_discrete, hnn, fun P hPH ↦ ?_⟩⟩
  · have h := hexp P hPH
    rwa [expectENN_eq_ofReal_expectReal_of_nonneg hX P hnn, ENNReal.ofReal_le_one] at h
  · rw [expectENN_eq_ofReal_expectReal_of_nonneg hX P hnn]
    exact ENNReal.ofReal_le_one.mpr (hexp P hPH)

/-- For a hypothesis `H` on a closed finite domain `X ≃ Fin d` whose simplex image
`probToSimplex e '' H` is a finite-index polyhedron and which contains a fully supported measure,
every maximal e-variable `E ∈ maxEVars X H` admits a fully supported `Pstar ∈ H` with
`expectReal X Pstar E = 1` and `expectENN X Pstar E = 1`. -/
theorem exists_fullSupport_expect_eq_one_of_maximal {n d : ℕ} {ι : Type*} [Finite ι]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H)
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))} {c : ι → ℝ}
    (hpoly : probToSimplex e '' H = TauCeti.polyhedron f c)
    (hfull : ∃ P₀ ∈ H, (P₀ : Measure (EuclideanSpace ℝ (Fin n))).support = X)
    {E : X → ℝ} (hE : E ∈ maxEVars X H) :
    ∃ Pstar ∈ H,
      (Pstar : Measure (EuclideanSpace ℝ (Fin n))).support = X ∧
      expectReal X Pstar E = 1 ∧
      expectENN X Pstar E = 1 := by
  classical
  have _ : Finite X := Finite.of_equiv (Fin d) e.symm
  have _ : Fintype X := Fintype.ofEquiv (Fin d) e.symm
  obtain ⟨P₀, hP₀H, hP₀_supp⟩ := hfull
  obtain ⟨_, hH_sub⟩ := isHypothesis_iff.mp hH
  obtain ⟨hE_mem, hE_max⟩ := isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)
  obtain ⟨hE_nn, hE_le⟩ := (mem_eVars_iff_expectReal_le_one hX).mp hE_mem
  have hpoly_sub : TauCeti.polyhedron f c ⊆ stdSimplexEuc d := by
    rw [← hpoly]
    rintro _ ⟨P, hPH, rfl⟩
    exact (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPH)).1
  have hcomp : IsCompact (TauCeti.polyhedron f c) :=
    (isCompact_stdSimplexEuc d).of_isClosed_subset (isClosed_polyhedron f c) hpoly_sub
  let V_vec : Set (EuclideanSpace ℝ (Fin d)) := Set.extremePoints ℝ (TauCeti.polyhedron f c)
  have hV_vec_fin : V_vec.Finite := finite_extremePoints_polyhedron f c
  have hconv : TauCeti.polyhedron f c = convexHull ℝ V_vec :=
    compact_polyhedron_eq_convexHull_extremePoints hcomp
  let V : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    {P ∈ H | probToSimplex e P ∈ V_vec}
  have hV_sub_H : V ⊆ H := sep_subset _ _
  have hV_img : probToSimplex e '' V = V_vec := by
    ext v; simp only [mem_image, V, mem_sep_iff]
    refine ⟨fun ⟨_, ⟨_, hv⟩, heq⟩ ↦ heq ▸ hv, fun hv ↦ ?_⟩
    have hv_poly : v ∈ probToSimplex e '' H := hpoly.symm ▸ extremePoints_subset hv
    obtain ⟨P, hPH, rfl⟩ := hv_poly
    exact ⟨P, ⟨hPH, hv⟩, rfl⟩
  have hV_fin : V.Finite :=
    hV_vec_fin.of_injOn (fun _ hP ↦ hP.2) ((probToSimplex_injOn e).mono (hV_sub_H.trans hH_sub))
  have hV_ne : V.Nonempty := by
    have hpoly_ne : (TauCeti.polyhedron f c).Nonempty :=
      hpoly ▸ ⟨probToSimplex e P₀, mem_image_of_mem _ hP₀H⟩
    obtain ⟨v, hv⟩ := hcomp.extremePoints_nonempty hpoly_ne
    have hv_Vvec : v ∈ probToSimplex e '' V := hV_img.symm ▸ hv
    obtain ⟨P, hPV, _⟩ := hv_Vvec
    exact ⟨P, hPV⟩
  have hlin_bound : ∀ (F : X → ℝ) (M : ℝ),
      (∀ P ∈ V, expectReal X P F ≤ M) → ∀ P ∈ H, expectReal X P F ≤ M := by
    intro F M hVM P hPH
    let SM : Set (EuclideanSpace ℝ (Fin d)) := {v | ∑ i : Fin d, v i * F (e.symm i) ≤ M}
    have hSM_conv : Convex ℝ SM := fun u hu w hw a b ha hb hab ↦ by
      change ∑ i : Fin d, (a * u i + b * w i) * F (e.symm i) ≤ M
      have hsplit : (∑ i : Fin d, (a * u i + b * w i) * F (e.symm i)) =
          a * (∑ i : Fin d, u i * F (e.symm i)) + b * (∑ i : Fin d, w i * F (e.symm i)) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit]
      calc
        a * (∑ i : Fin d, u i * F (e.symm i)) + b * (∑ i : Fin d, w i * F (e.symm i))
          ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hu ha)
              (mul_le_mul_of_nonneg_left hw hb)
        _ = M := by linear_combination M * hab
    have hVvec_SM : V_vec ⊆ SM := by
      rw [← hV_img]; rintro _ ⟨P', hP'V, rfl⟩
      change ∑ i : Fin d, probToSimplex e P' i * F (e.symm i) ≤ M
      rw [← expectReal_eq_sum_probToSimplex e]; exact hVM P' hP'V
    have hv_mem : probToSimplex e P ∈ SM :=
      convexHull_min hVvec_SM hSM_conv (hconv ▸ hpoly ▸ mem_image_of_mem _ hPH)
    rwa [expectReal_eq_sum_probToSimplex e]
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    obtain ⟨x₀⟩ := hH.nonempty_domain.to_subtype
    exact Fin.elim0 (hd0 ▸ e x₀)
  have hP₀_pos : ∀ i : Fin d, 0 < probToSimplex e P₀ i := fun i ↦ by
    have hint := (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hP₀H)).2.mpr ⟨hd, hP₀_supp⟩
    rw [lemma_relintsupp] at hint
    exact hint.2 i
  have hE_ne_zero : ∃ x₁ : X, 0 < E x₁ := by
    by_contra! hall
    have hE0 : E = 0 := funext fun x ↦ le_antisymm (hall x) (hE_nn x)
    have h1_mem := const_one_mem_eVars hX hH_sub
    refine hE_max ⟨fun _ ↦ 1, h1_mem, lt_of_le_of_ne (fun x ↦ by simp [hE0]) fun h ↦ ?_⟩
    have := congr_fun h (e.symm ⟨0, hd⟩)
    simp [hE0] at this
  obtain ⟨x₁, hx₁_pos⟩ := hE_ne_zero
  have hP₀E_pos : 0 < expectReal X P₀ E := by
    rw [expectReal_eq_sum_probToSimplex e]
    refine lt_of_lt_of_le (mul_pos (hP₀_pos (e x₁)) hx₁_pos) ?_
    have hEx₁ : E x₁ = E (e.symm (e x₁)) := by rw [e.symm_apply_apply]
    rw [hEx₁]
    refine Finset.single_le_sum (f := fun i : Fin d ↦ probToSimplex e P₀ i * E (e.symm i))
      (fun i _ ↦ mul_nonneg ?_ (hE_nn _)) (Finset.mem_univ (e x₁))
    rw [probToSimplex_apply]; exact ENNReal.toReal_nonneg
  let VF := hV_fin.toFinset
  have hVF_ne : VF.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
  let C : ℝ := VF.sup' hVF_ne fun P ↦ expectReal X P E
  have hC_ge : ∀ P ∈ H, expectReal X P E ≤ C :=
    hlin_bound E C fun P hPV ↦ Finset.le_sup' (f := fun Q ↦ expectReal X Q E)
      (hV_fin.mem_toFinset.mpr hPV)
  have hC_pos : 0 < C := hP₀E_pos.trans_le (hC_ge P₀ hP₀H)
  have hC_le_one : C ≤ 1 :=
    (Finset.sup'_le_iff hVF_ne _).mpr fun P hPV ↦ hE_le P (hV_sub_H (hV_fin.mem_toFinset.mp hPV))
  have hC_eq_one : C = 1 := by
    refine le_antisymm hC_le_one ?_
    by_contra hlt; push Not at hlt
    let E' : X → ℝ := fun x ↦ E x / C
    have hE'_mem : E' ∈ eVars X H := (mem_eVars_iff_expectReal_le_one hX).mpr
      ⟨fun x ↦ div_nonneg (hE_nn x) hC_pos.le, fun P hPH ↦ by
        have hdiv : expectReal X P E' = expectReal X P E / C := by
          simp only [expectReal_eq_sum_probToSimplex e, E', div_eq_mul_inv, Finset.sum_mul,
            mul_assoc]
        rw [hdiv, div_le_one hC_pos]
        exact hC_ge P hPH⟩
    have hle : E ≤ E' := fun x ↦ (le_div_iff₀ hC_pos).mpr
      (by nlinarith [hE_nn x, hlt])
    have hlt_x₁ : E x₁ < E' x₁ := (lt_div_iff₀ hC_pos).mpr (by nlinarith [hx₁_pos, hlt])
    exact hE_max ⟨E', hE'_mem, lt_of_le_of_ne hle fun h ↦ hlt_x₁.ne (congr_fun h x₁)⟩
  obtain ⟨P_v0, hPv0_mem, hPv0_eq⟩ := VF.exists_mem_eq_sup' hVF_ne fun P ↦ expectReal X P E
  let V₀ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    {P ∈ V | expectReal X P E = 1}
  have hV₀_fin : V₀.Finite := hV_fin.subset (sep_subset _ _)
  have hV₀_ne : V₀.Nonempty := ⟨P_v0, hV_fin.mem_toFinset.mp hPv0_mem, hPv0_eq.symm.trans hC_eq_one⟩
  have hexp_ind_apply : ∀ (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (x : X),
      expectReal X P (fun y ↦ if y = x then (1 : ℝ) else 0) = probToSimplex e P (e x) := by
    intro P x
    rw [expectReal_eq_sum_probToSimplex e]
    have hterm : ∀ i : Fin d,
        probToSimplex e P i * (if e.symm i = x then (1 : ℝ) else 0) =
          if i = e x then probToSimplex e P (e x) else 0 := fun i ↦ by
      by_cases hi : i = e x
      · subst hi; simp
      · have hne : e.symm i ≠ x := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
        simp [hi, hne]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp
  have hsupp_cover : ∀ x : X, ∃ P ∈ V₀,
      (x : EuclideanSpace ℝ (Fin n)) ∈ (P : Measure (EuclideanSpace ℝ (Fin n))).support := by
    intro x
    by_contra! hx_none
    have hx_zero : ∀ P ∈ V₀, probToSimplex e P (e x) = 0 := by
      intro P hPV₀
      have hnot := hx_none P hPV₀
      have hle0 : (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} = 0 :=
        nonpos_iff_eq_zero.mp (le_of_not_gt fun hp ↦
          hnot ((mem_support_iff_measure_singleton_pos (hH_sub (hV_sub_H hPV₀.1)) x).mpr hp))
      simp [probToSimplex_apply, hle0]
    have hdiff_fin : (V \ V₀).Finite := hV_fin.sdiff
    let W := hdiff_fin.toFinset
    have hex_W : ∃ P₁ ∈ V \ V₀, 0 < probToSimplex e P₁ (e x) := by
      by_contra! hallW
      have hallV : ∀ P ∈ V, expectReal X P (fun y ↦ if y = x then (1 : ℝ) else 0) ≤ 0 := by
        intro P hPV
        rw [hexp_ind_apply P x]
        by_cases hPV₀ : P ∈ V₀
        · exact (hx_zero P hPV₀).le
        · exact hallW P ⟨hPV, hPV₀⟩
      have hP₀_le := hlin_bound (fun y ↦ if y = x then (1 : ℝ) else 0) 0 hallV P₀ hP₀H
      linarith [hP₀_pos (e x), hexp_ind_apply P₀ x]
    obtain ⟨P₁, hP₁W, hP₁_pos⟩ := hex_W
    have hW_ne : W.Nonempty := ⟨P₁, hdiff_fin.mem_toFinset.mpr hP₁W⟩
    let φ : ℝ → ℝ := fun ε ↦ W.sup' hW_ne fun P ↦ expectReal X P E + ε * probToSimplex e P (e x)
    have hφ_cont : Continuous φ := by
      rw [show φ = W.sup' hW_ne (fun P (ε : ℝ) ↦
        expectReal X P E + ε * probToSimplex e P (e x)) by ext ε; simp [φ, Finset.sup'_apply]]
      exact Continuous.finset_sup' hW_ne fun P _ ↦ by fun_prop
    have hφ0 : φ 0 < 1 := by
      rw [Finset.sup'_lt_iff]
      intro P hPW
      obtain ⟨hPV, hnotV₀⟩ := hdiff_fin.mem_toFinset.mp hPW
      simp only [zero_mul, add_zero]
      exact lt_of_le_of_ne (hE_le P (hV_sub_H hPV)) fun heq ↦ hnotV₀ ⟨hPV, heq⟩
    let M : ℝ := (2 - expectReal X P₁ E) / probToSimplex e P₁ (e x)
    have hP₁_lt1 : expectReal X P₁ E ≤ 1 := hE_le P₁ (hV_sub_H hP₁W.1)
    have hM_pos : 0 < M := div_pos (by linarith) hP₁_pos
    have hφM : 1 ≤ φ M := by
      have hmemW : P₁ ∈ W := hdiff_fin.mem_toFinset.mpr hP₁W
      have hle_sup := Finset.le_sup'
        (f := fun P ↦ expectReal X P E + M * probToSimplex e P (e x)) hmemW
      dsimp only [M] at hle_sup
      rw [div_mul_cancel₀ _ hP₁_pos.ne'] at hle_sup
      linarith
    obtain ⟨ε₀, hε₀_mem, hφε₀⟩ :=
      intermediate_value_Icc hM_pos.le hφ_cont.continuousOn ⟨hφ0.le, hφM⟩
    have hε₀_pos : 0 < ε₀ := lt_of_le_of_ne hε₀_mem.1 fun h0 ↦ by rw [← h0] at hφε₀; linarith
    let Etilde : X → ℝ := fun y ↦ E y + if y = x then ε₀ else 0
    have hexp_Etilde : ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        expectReal X P Etilde = expectReal X P E + ε₀ * probToSimplex e P (e x) := by
      intro P
      simp only [expectReal_eq_sum_probToSimplex e, Etilde, mul_add, Finset.sum_add_distrib]
      congr 1
      have hterm : ∀ i : Fin d,
          probToSimplex e P i * (if e.symm i = x then ε₀ else 0) =
            if i = e x then ε₀ * probToSimplex e P (e x) else 0 := fun i ↦ by
        by_cases hi : i = e x
        · subst hi; simp [mul_comm]
        · have hne : e.symm i ≠ x := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
          simp [hi, hne]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp
    have hEtilde_V : ∀ P ∈ V, expectReal X P Etilde ≤ 1 := by
      intro P hPV
      rw [hexp_Etilde]
      by_cases hPV₀ : P ∈ V₀
      · rw [hPV₀.2, hx_zero P hPV₀, mul_zero, add_zero]
      · have hPW : P ∈ W := hdiff_fin.mem_toFinset.mpr ⟨hPV, hPV₀⟩
        exact (Finset.le_sup'
          (f := fun Q ↦ expectReal X Q E + ε₀ * probToSimplex e Q (e x)) hPW).trans hφε₀.le
    have hEtilde_mem : Etilde ∈ eVars X H := (mem_eVars_iff_expectReal_le_one hX).mpr
      ⟨fun y ↦ add_nonneg (hE_nn y) (by split_ifs <;> linarith),
        hlin_bound Etilde 1 hEtilde_V⟩
    have hle : E ≤ Etilde := fun y ↦ le_add_of_nonneg_right (by split_ifs <;> linarith)
    have hlt_x : E x < Etilde x := by simp [Etilde, hε₀_pos]
    exact hE_max ⟨Etilde, hEtilde_mem, lt_of_le_of_ne hle fun h ↦ hlt_x.ne (congr_fun h x)⟩
  let V₀F := hV₀_fin.toFinset
  have hV₀F_ne : V₀F.Nonempty := hV₀_fin.toFinset_nonempty.mpr hV₀_ne
  let N : ℝ := (V₀F.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hV₀F_ne.card_pos
  let vstar : EuclideanSpace ℝ (Fin d) := ∑ P ∈ V₀F, N⁻¹ • probToSimplex e P
  have hvstar_poly : vstar ∈ TauCeti.polyhedron f c := by
    have hcm : vstar = V₀F.centerMass (fun _ ↦ N⁻¹) (probToSimplex e) := by
      simp [Finset.centerMass, vstar, N, hN_pos.ne']
    rw [hcm]
    exact TauCeti.convex_polyhedron.centerMass_mem
      (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
      (by simp [N, hN_pos.ne'])
      (fun P hP ↦ extremePoints_subset (hV₀_fin.mem_toFinset.mp hP).1.2)
  obtain ⟨Pstar, hPstarH, hPstar_eq⟩ := hpoly ▸ hvstar_poly
  have hvstar_pos : ∀ i : Fin d, 0 < probToSimplex e Pstar i := by
    intro i
    rw [hPstar_eq, euc_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    obtain ⟨Pᵢ, hPᵢV₀, hPᵢ_supp⟩ := hsupp_cover (e.symm i)
    have hPᵢ_pos : 0 < probToSimplex e Pᵢ i := by
      have hp := (mem_support_iff_measure_singleton_pos
        (hH_sub (hV_sub_H hPᵢV₀.1)) (e.symm i)).mp hPᵢ_supp
      rw [probToSimplex_apply]
      exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    refine lt_of_lt_of_le (mul_pos (inv_pos.mpr hN_pos) hPᵢ_pos) ?_
    refine Finset.single_le_sum (f := fun P ↦ N⁻¹ * probToSimplex e P i)
      (fun P _ ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le) ?_) (hV₀_fin.mem_toFinset.mpr hPᵢV₀)
    rw [probToSimplex_apply]; exact ENNReal.toReal_nonneg
  have hPstar_supp : (Pstar : Measure (EuclideanSpace ℝ (Fin n))).support = X := by
    have hint : probToSimplex e Pstar ∈ intrinsicInterior ℝ (stdSimplexEuc d) := by
      rw [lemma_relintsupp]
      exact ⟨(probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPstarH)).1, hvstar_pos⟩
    exact ((probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPstarH)).2.mp hint).2
  have hPstar_exp : expectReal X Pstar E = 1 := by
    rw [expectReal_eq_sum_probToSimplex e, hPstar_eq]
    have hrew : (∑ i : Fin d, vstar i * E (e.symm i)) =
        ∑ i : Fin d, ∑ P ∈ V₀F, (N⁻¹ * probToSimplex e P i) * E (e.symm i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [euc_sum_apply, Finset.sum_mul]
      rfl
    rw [hrew, Finset.sum_comm]
    have hinner : ∀ P ∈ V₀F,
        (∑ i : Fin d, (N⁻¹ * probToSimplex e P i) * E (e.symm i)) = N⁻¹ := by
      intro P hPF
      have hpull : (∑ i : Fin d, (N⁻¹ * probToSimplex e P i) * E (e.symm i)) =
          N⁻¹ * expectReal X P E := by
        rw [expectReal_eq_sum_probToSimplex e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, (hV₀_fin.mem_toFinset.mp hPF).2, mul_one]
    rw [Finset.sum_congr rfl hinner]
    simp [N, hN_pos.ne']
  refine ⟨Pstar, hPstarH, hPstar_supp, hPstar_exp, ?_⟩
  rw [expectENN_eq_ofReal_expectReal_of_nonneg hX Pstar hE_nn, hPstar_exp, ENNReal.ofReal_one]

/-! ### Finite-domain constraint polyhedra and full-support measures -/

private lemma exists_polyhedron_of_simplex_constraints {n d m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hH_eq : H = {P ∈ probSpace X |
      expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j}) :
    ∃ (κ : ℕ) (f : Fin κ → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin κ → ℝ),
      probToSimplex e '' H = TauCeti.polyhedron f c := by
  let ι := Fin d ⊕ Bool ⊕ (Fin m' × Bool) ⊕ Fin m''
  let proj : Fin d → Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦
    (LinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap
  have hproj : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)), proj i v = v i := fun _ _ ↦ rfl
  let f₀ : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) := fun idx ↦
    match idx with
    | Sum.inl i => proj i
    | Sum.inr (Sum.inl true) => ∑ i : Fin d, proj i
    | Sum.inr (Sum.inl false) => -(∑ i : Fin d, proj i)
    | Sum.inr (Sum.inr (Sum.inl (k, true))) => ∑ i : Fin d, Φ' (e.symm i) k • proj i
    | Sum.inr (Sum.inr (Sum.inl (k, false))) => -(∑ i : Fin d, Φ' (e.symm i) k • proj i)
    | Sum.inr (Sum.inr (Sum.inr j)) => ∑ i : Fin d, Φ'' (e.symm i) j • proj i
  let c₀ : ι → ℝ := fun idx ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl true) => 1
    | Sum.inr (Sum.inl false) => -1
    | Sum.inr (Sum.inr _) => 0
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, f₀ ∘ eqv.symm, c₀ ∘ eqv.symm, ?_⟩
  ext v
  simp only [mem_image, TauCeti.mem_polyhedron, Function.comp_apply]
  have heqv : (∀ j : Fin (Fintype.card ι), c₀ (eqv.symm j) ≤ f₀ (eqv.symm j) v) ↔
      ∀ idx : ι, c₀ idx ≤ f₀ idx v :=
    ⟨fun h idx ↦ by simpa using h (eqv idx), fun h j ↦ h (eqv.symm j)⟩
  rw [heqv]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hPH, rfl⟩
    rw [hH_eq] at hPH
    rcases hPH with ⟨hPX, hP', hP''⟩
    obtain ⟨hnn, hsum⟩ := mem_stdSimplexEuc_iff.mp
      (probToSimplex_mem_intrinsicInterior_iff e hPX).1
    rintro (i | b | ⟨⟨k, b⟩ | j⟩)
    · simp only [f₀, c₀, hproj]; exact hnn i
    · cases b
      · simp only [f₀, c₀, LinearMap.neg_apply, LinearMap.sum_apply, hproj]; linarith
      · simp only [f₀, c₀, LinearMap.sum_apply, hproj]; linarith
    · have hk : ∑ i : Fin d, Φ' (e.symm i) k * probToSimplex e P i = 0 := by
        have hvec := congr_arg (fun w : EuclideanSpace ℝ (Fin m') ↦ w k) hP'
        rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hvec
        simpa [PiLp.smul_apply, mul_comm] using hvec
      cases b
      · simp only [f₀, c₀, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, hproj]
        linarith
      · simp only [f₀, c₀, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hproj]
        linarith
    · have hj : 0 ≤ ∑ i : Fin d, Φ'' (e.symm i) j * probToSimplex e P i := by
        have hvec := hP'' j
        rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hvec
        simpa [PiLp.smul_apply, mul_comm] using hvec
      simp only [f₀, c₀, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hproj]
      exact hj
  · intro hall
    have hnn : ∀ i : Fin d, 0 ≤ v i := fun i ↦ by
      simpa only [f₀, c₀, hproj] using hall (Sum.inl i)
    have hge1 : 1 ≤ ∑ i : Fin d, v i := by
      simpa only [f₀, c₀, LinearMap.sum_apply, hproj] using hall (Sum.inr (Sum.inl true))
    have hle1 : ∑ i : Fin d, v i ≤ 1 := by
      have h := hall (Sum.inr (Sum.inl false))
      simp only [f₀, c₀, LinearMap.neg_apply, LinearMap.sum_apply, hproj] at h
      linarith
    have hv_simp : v ∈ stdSimplexEuc d := mem_stdSimplexEuc_iff.mpr ⟨hnn, le_antisymm hle1 hge1⟩
    let P := simplexToProb e ⟨v, hv_simp⟩
    refine ⟨P, ?_, probToSimplex_simplexToProb e ⟨v, hv_simp⟩⟩
    rw [hH_eq]
    refine ⟨simplexToProb_mem_probSpace e ⟨v, hv_simp⟩, ?_, ?_⟩
    · ext k
      rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have h1 := hall (Sum.inr (Sum.inr (Sum.inl (k, true))))
      have h2 := hall (Sum.inr (Sum.inr (Sum.inl (k, false))))
      simp only [f₀, c₀, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hproj] at h1
      simp only [f₀, c₀, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, hproj] at h2
      have hcomm : (∑ i : Fin d, v i * Φ' (e.symm i) k) =
          ∑ i : Fin d, Φ' (e.symm i) k * v i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    · intro j
      rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hj := hall (Sum.inr (Sum.inr (Sum.inr j)))
      simp only [f₀, c₀, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hproj] at hj
      have hcomm : (∑ i : Fin d, v i * Φ'' (e.symm i) j) =
          ∑ i : Fin d, Φ'' (e.symm i) j * v i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith

/-- On a closed finite domain `X ≃ Fin d`, the simplex image `probToSimplex e '' H` of any loosely
constrained hypothesis `H` is a finite-index polyhedron in `ℝᵈ`. -/
theorem exists_polyhedron_of_isLooseConstraintPair {n d m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsLooseConstraintPair X H Φ' Φ'') :
    ∃ (κ : ℕ) (f : Fin κ → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin κ → ℝ),
      probToSimplex e '' H = TauCeti.polyhedron f c := by
  have _ : Finite X := Finite.of_equiv (Fin d) e.symm
  obtain ⟨_, _, _, _, hH_eq⟩ := isLooseConstraintPair_iff.mp hΦ
  rw [probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'',
    inter_self] at hH_eq
  exact exists_polyhedron_of_simplex_constraints e hH_eq

/-- On a closed finite domain `X ≃ Fin d`, the simplex image `probToSimplex e '' H` of any tightly
constrained hypothesis `H` (`IsConstraint X H Φ`) is a finite-index polyhedron in `ℝᵈ`. -/
theorem exists_polyhedron_of_isConstraint {n d m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ) :
    ∃ (κ : ℕ) (f : Fin κ → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin κ → ℝ),
      probToSimplex e '' H = TauCeti.polyhedron f c := by
  have _ : Finite X := Finite.of_equiv (Fin d) e.symm
  obtain ⟨_, _, hH_eq⟩ := isConstraint_iff.mp hΦ
  rw [probPhi_eq_probSpace_of_finite hX Φ] at hH_eq
  refine exists_polyhedron_of_simplex_constraints (Φ' := Φ)
    (Φ'' := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0))) e ?_
  rw [hH_eq]
  ext P; simp

/-- Under a proper loose constraint pair `(Φ', Φ'')` on a closed finite domain `X`, every point
`x ∈ X` satisfies `0 < atomSup H x` (`main.tex:855`). -/
theorem atomSup_pos_of_isProperLooseConstraintPair {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') (x₀ : X) :
    0 < atomSup H (x₀ : EuclideanSpace ℝ (Fin n)) := by
  classical
  cases nonempty_fintype X
  obtain ⟨hHyp, _, _, h0_relint, hH_eq⟩ := isProperLooseConstraintPair_iff.mp hΦ
  let m := m' + m''
  let Φ : X → EuclideanSpace ℝ (Fin m) := pairConstraint Φ' Φ''
  obtain ⟨Qy, hQy_prob, hQy_fin, hx₀_supp, hx₀_pos, _, hQy_mean⟩ :=
    cor_Yfinsupp (range Φ) h0_relint (mem_range_self x₀)
  let F : Finset (EuclideanSpace ℝ (Fin m)) := hQy_fin.toFinset
  have hy_mem_range : ∀ y : F, (y : EuclideanSpace ℝ (Fin m)) ∈ range Φ := fun y ↦
    mem_probSpace_iff.mp hQy_prob (hQy_fin.mem_toFinset.mp y.2)
  let pick : F → X := fun y ↦
    if (y : EuclideanSpace ℝ (Fin m)) = Φ x₀ then x₀ else (hy_mem_range y).choose
  have hpick_spec : ∀ y : F, Φ (pick y) = (y : EuclideanSpace ℝ (Fin m)) := fun y ↦ by
    dsimp [pick]
    split_ifs with h
    · exact h.symm
    · exact (hy_mem_range y).choose_spec
  let d := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  let w : F → ℝ := fun y ↦
    ((Qy : Measure (EuclideanSpace ℝ (Fin m))) {(y : EuclideanSpace ℝ (Fin m))}).toReal
  have hw_nn : ∀ y : F, 0 ≤ w y := fun _ ↦ ENNReal.toReal_nonneg
  have hQy_decomp : (Qy : Measure (EuclideanSpace ℝ (Fin m))) =
      ∑ z ∈ F, ((Qy : Measure (EuclideanSpace ℝ (Fin m))) {z}) • Measure.dirac z := by
    have hae : ∀ᵐ z ∂(Qy : Measure (EuclideanSpace ℝ (Fin m))), z ∈ F := by
      rw [ae_iff, show {z | z ∉ F} = (Qy : Measure (EuclideanSpace ℝ (Fin m))).supportᶜ by
        ext z; simp [F, hQy_fin.mem_toFinset]]
      exact Measure.measure_compl_support
    exact Measure.ae_mem_finset_iff.mp hae
  have hw_sum : ∑ y : F, w y = 1 := by
    have huniv : (Qy : Measure (EuclideanSpace ℝ (Fin m))) Set.univ = 1 := measure_univ
    conv_lhs at huniv => rw [hQy_decomp]
    rw [finset_sum_measure_apply'] at huniv
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one] at huniv
    have htr := congr_arg ENNReal.toReal huniv
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at htr
    rw [← htr]
    exact Finset.sum_attach F fun z ↦ ((Qy : Measure (EuclideanSpace ℝ (Fin m))) {z}).toReal
  have hw_mean : ∑ y : F, w y • (y : EuclideanSpace ℝ (Fin m)) = 0 := by
    have hint_each : ∀ z ∈ F,
        Integrable (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
          (((Qy : Measure (EuclideanSpace ℝ (Fin m))) {z}) • Measure.dirac z) := fun z _ ↦
      ((integrable_const z).congr (ae_eq_dirac id).symm).smul_measure (measure_ne_top _ _)
    have hmean : ∫ z, id z ∂(Qy : Measure (EuclideanSpace ℝ (Fin m))) = 0 := hQy_mean
    conv_lhs at hmean => rw [hQy_decomp]
    rw [integral_finsetSum_measure hint_each] at hmean
    simp only [integral_smul_measure, id_eq, integral_dirac] at hmean
    rw [← hmean]
    exact Finset.sum_attach F fun z ↦ ((Qy : Measure (EuclideanSpace ℝ (Fin m))) {z}).toReal • z
  let v : EuclideanSpace ℝ (Fin d) :=
    ∑ y : F, w y • PiLp.single 2 (e (pick y)) (1 : ℝ)
  have hv_simp : v ∈ stdSimplexEuc d := by
    rw [mem_stdSimplexEuc_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [euc_sum_apply]
      refine Finset.sum_nonneg fun y _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      exact mul_nonneg (hw_nn y) (by split_ifs <;> norm_num)
    · have hv_eq : (∑ i : Fin d, v i) =
          ∑ i : Fin d, ∑ y : F,
            w y * (PiLp.single 2 (e (pick y)) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [euc_sum_apply]; rfl
      rw [hv_eq, Finset.sum_comm]
      have h1 : ∀ y : F,
          (∑ i : Fin d, w y * (PiLp.single 2 (e (pick y)) (1 : ℝ) :
            EuclideanSpace ℝ (Fin d)) i) = w y := fun y ↦ by
        rw [← Finset.mul_sum]
        have hs : (∑ i : Fin d, (PiLp.single 2 (e (pick y)) (1 : ℝ) :
            EuclideanSpace ℝ (Fin d)) i) = 1 := by
          rw [Finset.sum_eq_single (e (pick y))]
          · simp
          · intro i _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hs, mul_one]
      rw [Finset.sum_congr rfl fun y _ ↦ h1 y, hw_sum]
  let Px := simplexToProb e ⟨v, hv_simp⟩
  have hPx_Φ : expectVec X Px Φ = 0 := by
    rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb]
    have hrew : (∑ i : Fin d, v i • Φ (e.symm i)) =
        ∑ i : Fin d, ∑ y : F,
          (w y * (PiLp.single 2 (e (pick y)) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i) •
            Φ (e.symm i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [euc_sum_apply, Finset.sum_smul]
      rfl
    rw [hrew, Finset.sum_comm]
    have hinner : ∀ y : F,
        (∑ i : Fin d,
          (w y * (PiLp.single 2 (e (pick y)) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i) •
            Φ (e.symm i)) = w y • (y : EuclideanSpace ℝ (Fin m)) := fun y ↦ by
      have hterm : ∀ i : Fin d,
          (w y * (PiLp.single 2 (e (pick y)) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i) •
            Φ (e.symm i) = if i = e (pick y) then w y • Φ (pick y) else 0 := fun i ↦ by
        rw [PiLp.single_apply]
        split_ifs with hi
        · subst hi; simp
        · simp
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp [hpick_spec y]
    rw [Finset.sum_congr rfl fun y _ ↦ hinner y, hw_mean]
  have hPx_H : Px ∈ H := by
    rw [hH_eq, probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'',
      inter_self]
    refine ⟨simplexToProb_mem_probSpace e ⟨v, hv_simp⟩, ?_, ?_⟩
    · ext k
      have hk := congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u (Fin.castAdd m'' k)) hPx_Φ
      rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hk ⊢
      simpa [PiLp.smul_apply, PiLp.zero_apply, Φ, pairConstraint_castAdd] using hk
    · intro j
      have hj := congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u (Fin.natAdd m' j)) hPx_Φ
      rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hj ⊢
      have hj0 : (∑ i : Fin d, probToSimplex e Px i * Φ'' (e.symm i) j) = 0 := by
        simpa [PiLp.smul_apply, PiLp.zero_apply, Φ, pairConstraint_natAdd] using hj
      simpa [PiLp.smul_apply] using hj0.ge
  let y₀ : F := ⟨Φ x₀, hQy_fin.mem_toFinset.mpr hx₀_supp⟩
  have hy₀_pick : pick y₀ = x₀ := by simp [pick, y₀]
  have hwy₀_pos : 0 < w y₀ := ENNReal.toReal_pos hx₀_pos.ne' (measure_ne_top _ _)
  have hv_x₀_pos : 0 < v (e x₀) := by
    rw [euc_sum_apply]
    refine lt_of_lt_of_le (b := (w y₀ • PiLp.single 2 (e (pick y₀)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) (e x₀)) ?_ ?_
    · simp [hy₀_pick, hwy₀_pos]
    · refine Finset.single_le_sum (f := fun y : F ↦
        (w y • PiLp.single 2 (e (pick y)) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) (e x₀))
        (fun y _ ↦ ?_) (Finset.mem_univ y₀)
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      exact mul_nonneg (hw_nn y) (by split_ifs <;> norm_num)
  have hPx_pos : 0 < (Px : Measure (EuclideanSpace ℝ (Fin n)))
      {(x₀ : EuclideanSpace ℝ (Fin n))} := by
    have htr : ((Px : Measure (EuclideanSpace ℝ (Fin n)))
        {(x₀ : EuclideanSpace ℝ (Fin n))}).toReal = v (e x₀) := by
      have hi := congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u (e x₀))
        (probToSimplex_simplexToProb e ⟨v, hv_simp⟩)
      rw [probToSimplex_apply, Equiv.symm_apply_apply] at hi
      exact hi
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at htr; linarith
  exact (atomSup_pos_iff (isHypothesis_iff.mp hHyp).1 _).mpr ⟨Px, hPx_H, hPx_pos⟩

/-- Every properly loosely constrained hypothesis on a closed finite domain `X` admits a fully
supported measure `P₀ ∈ H` (`supp P₀ = X`). -/
theorem exists_fullSupport_of_isProperLooseConstraintPair {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    ∃ P₀ ∈ H, (P₀ : Measure (EuclideanSpace ℝ (Fin n))).support = X := by
  classical
  cases nonempty_fintype X
  let d := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  obtain ⟨hHyp, -⟩ := isProperLooseConstraintPair_iff.mp hΦ
  obtain ⟨hH_ne, hH_sub⟩ := isHypothesis_iff.mp hHyp
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr hHyp.nonempty_domain.to_subtype
  obtain ⟨κ, f, c, hpoly⟩ := exists_polyhedron_of_isLooseConstraintPair hX e
    hΦ.isLooseConstraintPair
  have hex : ∀ i : Fin d, ∃ P ∈ H, 0 < probToSimplex e P i := fun i ↦ by
    have hpos := atomSup_pos_of_isProperLooseConstraintPair hX hΦ (e.symm i)
    obtain ⟨P, hPH, hP_pos⟩ := (atomSup_pos_iff hH_ne _).mp hpos
    refine ⟨P, hPH, ?_⟩
    rw [probToSimplex_apply]
    exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top _ _)
  choose P_i hP_iH hP_i_pos using hex
  let v₀ : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d, (d : ℝ)⁻¹ • probToSimplex e (P_i j)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_w : (∑ _j : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [mul_inv_cancel₀ hd_ne]
  have hv₀_poly : v₀ ∈ TauCeti.polyhedron f c := by
    have hcm : v₀ = (Finset.univ : Finset (Fin d)).centerMass
        (fun _ ↦ (d : ℝ)⁻¹) (fun j ↦ probToSimplex e (P_i j)) := by
      rw [Finset.centerMass, hsum_w, inv_one, one_smul]
    rw [hcm]
    exact TauCeti.convex_polyhedron.centerMass_mem
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))
      (hsum_w.symm ▸ zero_lt_one)
      (fun j _ ↦ hpoly ▸ mem_image_of_mem _ (hP_iH j))
  obtain ⟨P₀, hP₀H, hP₀_eq⟩ := hpoly ▸ hv₀_poly
  refine ⟨P₀, hP₀H, ?_⟩
  have hv₀_pos : ∀ i : Fin d, 0 < probToSimplex e P₀ i := by
    intro i
    rw [hP₀_eq, euc_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hd_pos)) (hP_i_pos i)) ?_
    refine Finset.single_le_sum (f := fun j ↦ (d : ℝ)⁻¹ * probToSimplex e (P_i j) i)
      (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) ?_) (Finset.mem_univ i)
    rw [probToSimplex_apply]; exact ENNReal.toReal_nonneg
  have hint : probToSimplex e P₀ ∈ intrinsicInterior ℝ (stdSimplexEuc d) := by
    rw [lemma_relintsupp]
    exact ⟨(probToSimplex_mem_intrinsicInterior_iff e (hH_sub hP₀H)).1, hv₀_pos⟩
  exact ((probToSimplex_mem_intrinsicInterior_iff e (hH_sub hP₀H)).2.mp hint).2

end Papers.arxiv_2412_21125
