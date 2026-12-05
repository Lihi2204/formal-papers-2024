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

public import Papers.arxiv_2412_21125.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Papers.arxiv_2412_21125.ConvexGeometry
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.TestingGame
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Finite-Cardinality Domains, Polyhedral Optimality, and Span Invariance

This module formalizes Section 6 (`sec:finite`) together with Proposition 3 (`prop:genspan`,
Section 5 / Section 7) and the constraint-independence of the dual e-class from Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`), under
standard Lean axioms:

- Finite-domain integrability (`probPhi_eq_probSpace_of_finite`) and the orthogonal subspace
  `hypOrth X H` (`H^⊥ ⊆ ℝ^X`) of zero-mean scalar functions on finite `X`.
- Identification `spanPhi Φ = hypOrth X H` for properly constrained hypotheses on finite
  domains (`lemma_finspan`, `lemma:finspan`).
- Optimality of the dual e-class `dualEClass X H` for properly constrained hypotheses on finite
  domains (`prop_findualopt`, `prop:findualopt`) via polyhedral vertex representation and
  relative-interior rigid equality.
- Invariance `spanPhi Φ = spanPhi Φ'` across all constraints of a properly constrained
  hypothesis on any closed `X ⊆ ℝⁿ` (`prop_genspan`, `prop:genspan`), yielding
  `dualEClass X H = dualEClassOf Φ` (`dualEClass_eq_dualEClassOf`,
  `dualEClass_eq_setOf_mem_spanPhi`).

## Main declarations

- `Papers.«arxiv-2412.21125».probPhi_eq_probSpace_of_finite`
- `Papers.«arxiv-2412.21125».hypOrth`
- `Papers.«arxiv-2412.21125».lemma_finspan`
- `Papers.«arxiv-2412.21125».prop_findualopt`
- `Papers.«arxiv-2412.21125».prop_genspan`
- `Papers.«arxiv-2412.21125».dualEClassOf_eq_setOf_mem_spanPhi`,
  `Papers.«arxiv-2412.21125».dualEClass_eq_dualEClassOf`,
  `Papers.«arxiv-2412.21125».dualEClass_eq_setOf_mem_spanPhi`

## Source correspondence

- Section 5 (`sec:dual`, `main.tex:332–336`): `prop_genspan` (`prop:genspan`),
  `dualEClass_eq_dualEClassOf`, `dualEClass_eq_setOf_mem_spanPhi`.
- Section 6 (`sec:finite`, `main.tex:364–394`): `probPhi_eq_probSpace_of_finite`, `hypOrth`,
  `lemma_finspan` (`lemma:finspan`), `prop_findualopt` (`prop:findualopt`).
- Section 7 (`sec:matching`, `main.tex:435–442`): proof of `prop_genspan`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Finite-domain integrability and orthogonal subspace `H^⊥` -/

private lemma isFiniteMeasure_subMeasure_of_isClosed {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (subMeasure X P) :=
  ⟨by rw [subMeasure_apply hX P MeasurableSet.univ]; exact measure_lt_top _ _⟩

/-- On any finite closed domain `X ⊆ ℝⁿ`, every `P ∈ 𝒫_X` integrates `‖Φ‖₁`, so `𝒫_Φ = 𝒫_X`. -/
theorem probPhi_eq_probSpace_of_finite {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    probPhi X Φ = probSpace X := by
  ext P
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure_of_isClosed hX P
  rw [mem_probPhi_iff_integrable Measurable.of_discrete]
  exact and_iff_left Integrable.of_finite

/-- The linear subspace `H^⊥ = {f : X → ℝ | ∀ P ∈ H, ⟨P, f⟩ = 0}` on a finite domain `X ⊆ ℝⁿ`. -/
noncomputable def hypOrth {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) [Finite X]
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | ∀ P ∈ H, expectReal X P f = 0}
  zero_mem' P _ := by simp [expectReal_apply]
  add_mem' {f g} hf hg P hPH := by
    have _ : IsFiniteMeasure (subMeasure X P) :=
      isFiniteMeasure_subMeasure_of_isClosed (Set.toFinite X).isClosed P
    rw [expectReal_apply, Pi.add_def, integral_add Integrable.of_finite Integrable.of_finite,
      ← expectReal_apply, ← expectReal_apply, hf P hPH, hg P hPH, add_zero]
  smul_mem' c {f} hf P hPH := by
    rw [expectReal_apply, Pi.smul_def]
    simp_rw [smul_eq_mul]
    rw [integral_const_mul, ← expectReal_apply, hf P hPH, mul_zero]

/-- Carrier set of `hypOrth X H`. -/
theorem hypOrth_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) [Finite X]
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    (hypOrth X H : Set (X → ℝ)) = {f : X → ℝ | ∀ P ∈ H, expectReal X P f = 0} := by rfl

/-- Membership in `hypOrth X H` means zero expectation under every `P ∈ H`. -/
@[simp, grind =]
theorem mem_hypOrth_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {f : X → ℝ} :
    f ∈ hypOrth X H ↔ ∀ P ∈ H, expectReal X P f = 0 := by rfl

/-! ### Finite-domain Euclidean coordinate bridges -/

private noncomputable def funToEuc {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) : (X → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun f := WithLp.toLp 2 fun i : Fin d ↦ f (e.symm i)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun v x := v (e x)
  left_inv f := by ext x; simp
  right_inv v := by ext i; simp

private lemma funToEuc_apply {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (f : X → ℝ) (i : Fin d) :
    funToEuc e f i = f (e.symm i) := rfl

private lemma inner_probToSimplex_funToEuc {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    inner ℝ (probToSimplex e P) (funToEuc e f) = expectReal X P f := by
  let _ : Fintype X := Fintype.ofEquiv (Fin d) e.symm
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure_of_isClosed hX P
  rw [expectReal_apply, integral_fintype Integrable.of_finite, ← e.symm.sum_comp,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [funToEuc_apply, probToSimplex_apply, measureReal_def,
    subMeasure_singleton hX P (e.symm i), mul_comm]

private lemma expectENN_eq_ofReal_expectReal_of_finite {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    expectENN X P f = ENNReal.ofReal (expectReal X P f) := by
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure_of_isClosed hX P
  rw [expectENN_apply, expectReal_apply,
    ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Eventually.of_forall hf)]

private lemma mem_eVars_iff_expectReal_le_one_of_finite {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    E ∈ eVars X H ↔ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ H, expectReal X P E ≤ 1 := by
  rw [mem_eVars_iff, isEVariable_iff]
  refine ⟨fun ⟨_, hnn, hexp⟩ ↦ ⟨hnn, fun P hPH ↦ ?_⟩,
    fun ⟨hnn, hexp⟩ ↦ ⟨Measurable.of_discrete, hnn, fun P hPH ↦ ?_⟩⟩
  · have hle := hexp P hPH
    rw [expectENN_eq_ofReal_expectReal_of_finite hX P hnn, ← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  · rw [expectENN_eq_ofReal_expectReal_of_finite hX P hnn, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hexp P hPH)

private lemma finset_sum_measure_apply' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) : (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private noncomputable def simplexToProb {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ stdSimplexEuc d) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨∑ i : Fin d, ENNReal.ofReal (v i) • (diracProb (e.symm i).1 : Measure _),
    ⟨by
      obtain ⟨hv_nn, hv_sum⟩ := mem_stdSimplexEuc_iff.mp hv
      rw [finset_sum_measure_apply']
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hv_nn i, hv_sum, ENNReal.ofReal_one]⟩⟩

private lemma simplexToProb_mem_probSpace {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (e : X ≃ Fin d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ stdSimplexEuc d) :
    simplexToProb e v hv ∈ probSpace X := by
  rw [mem_probSpace_iff]
  apply Measure.support_subset_of_isClosed hX
  rw [mem_ae_iff]
  change (∑ i : Fin d, ENNReal.ofReal (v i) • (diracProb (e.symm i).1 : Measure _)) Xᶜ = 0
  rw [finset_sum_measure_apply']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, coe_diracProb, Measure.dirac_apply' _ hX.isOpen_compl.measurableSet]
  have hnot : (e.symm i).1 ∉ Xᶜ := fun h ↦ h (e.symm i).2
  simp [hnot]

private lemma probToSimplex_simplexToProb {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (e : X ≃ Fin d) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ stdSimplexEuc d) :
    probToSimplex e (simplexToProb e v hv) = v := by
  obtain ⟨hv_nn, _⟩ := mem_stdSimplexEuc_iff.mp hv
  have hinj : Function.Injective fun i : Fin d ↦ (e.symm i).1 :=
    Subtype.val_injective.comp e.symm.injective
  ext j
  rw [probToSimplex_apply]
  have hval : ((simplexToProb e v hv : ProbabilityMeasure _) : Measure _) {(e.symm j).1} =
      ENNReal.ofReal (v j) := by
    change (∑ i : Fin d, ENNReal.ofReal (v i) • (diracProb (e.symm i).1 : Measure _))
        {(e.symm j).1} = ENNReal.ofReal (v j)
    rw [finset_sum_measure_apply']
    have hterm : ∀ i : Fin d,
        (ENNReal.ofReal (v i) • (diracProb (e.symm i).1 : Measure _)) {(e.symm j).1} =
          if i = j then ENNReal.ofReal (v i) else 0 := fun i ↦ by
      rw [smul_apply, coe_diracProb,
        Measure.dirac_apply' _ (measurableSet_singleton (e.symm j).1)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦ hij (hinj h)
        simp [hij, hne]
    simp_rw [hterm]
    simp
  rw [hval, ENNReal.toReal_ofReal (hv_nn j)]

private lemma mem_constraint_iff_probToSimplex_mem_orthogonal {n d m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    P ∈ H ↔ P ∈ probSpace X ∧
      probToSimplex e P ∈ (Submodule.map (funToEuc e).toLinearMap (spanPhi Φ))ᗮ := by
  let _ : Finite X := Finite.of_equiv (Fin d) e.symm
  obtain ⟨_, _, hH_eq⟩ := isConstraint_iff.mp hΦ
  have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure_of_isClosed hX P
  rw [hH_eq, probPhi_eq_probSpace_of_finite hX Φ]
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_orthogonal]
  have hexp_zero_iff : expectVec X P Φ = 0 ↔
      ∀ u : EuclideanSpace ℝ (Fin m), expectReal X P (evalPhiLin Φ u) = 0 := by
    have hcomm : ∀ u : EuclideanSpace ℝ (Fin m),
        inner ℝ u (expectVec X P Φ) = expectReal X P (evalPhiLin Φ u) := fun u ↦ by
      rw [expectVec_apply, expectReal_apply]
      simp_rw [evalPhiLin_apply]
      exact ((innerSL ℝ u).integral_comp_comm
        (Integrable.of_finite (f := Φ) (μ := subMeasure X P))).symm
    refine ⟨fun h0 u ↦ by rw [← hcomm u, h0, inner_zero_right], fun hall ↦ ?_⟩
    exact inner_self_eq_zero.mp (by rw [hcomm]; exact hall _)
  rw [hexp_zero_iff]
  refine ⟨fun hall w hw ↦ ?_, fun horth u ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨u, hu⟩ := mem_spanPhi_iff.mp hf
    have hf_eq : f = evalPhiLin Φ u :=
      funext fun x ↦ (hu x).symm.trans (evalPhiLin_apply Φ u x).symm
    change inner ℝ (funToEuc e f) (probToSimplex e P) = 0
    rw [real_inner_comm, inner_probToSimplex_funToEuc hX e P, hf_eq]
    exact hall u
  · rw [← inner_probToSimplex_funToEuc hX e P, real_inner_comm]
    exact horth _ (Submodule.mem_map_of_mem
      (mem_spanPhi_iff.mpr ⟨u, fun x ↦ (evalPhiLin_apply Φ u x).symm⟩))

private lemma image_probToSimplex_eq {n d m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ) :
    probToSimplex e '' H =
      ((Submodule.map (funToEuc e).toLinearMap (spanPhi Φ))ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
        stdSimplexEuc d := by
  ext v
  simp only [mem_image, mem_inter_iff, SetLike.mem_coe]
  refine ⟨?_, fun ⟨hvW, hvS⟩ ↦ ?_⟩
  · rintro ⟨P, hPH, hPv⟩
    subst hPv
    obtain ⟨hPX, hvW⟩ := (mem_constraint_iff_probToSimplex_mem_orthogonal hX e hΦ P).mp hPH
    exact ⟨hvW, (probToSimplex_mem_intrinsicInterior_iff e hPX).1⟩
  · let P := simplexToProb e v hvS
    have hPX : P ∈ probSpace X := simplexToProb_mem_probSpace hX e hvS
    have hPv : probToSimplex e P = v := probToSimplex_simplexToProb e hvS
    exact ⟨P, (mem_constraint_iff_probToSimplex_mem_orthogonal hX e hΦ P).mpr
      ⟨hPX, hPv.symm ▸ hvW⟩, hPv⟩

/-! ### Section 6: Finite-domain span identity and optimality (`sec:finite`) -/

/-- **Lemma 10** (`lemma:finspan`): If `X ⊆ ℝⁿ` has finite cardinality, `H` is a properly
constrained hypothesis on `X`, and `Φ` is any constraint for `H`, then `spanPhi Φ = hypOrth X H`.
-/
theorem lemma_finspan {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    [Finite X] {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyConstrained X H) {Φ : X → EuclideanSpace ℝ (Fin m)}
    (hΦ : IsConstraint X H Φ) :
    spanPhi Φ = hypOrth X H := by
  cases nonempty_fintype X
  let d : ℕ := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.map (funToEuc e).toLinearMap (spanPhi Φ)
  obtain ⟨P₀, hP₀H, hP₀_supp⟩ := (lemma_profull hX hH.isFinitelyConstrained).mp hH
  obtain ⟨hP₀X, hp₀W⟩ := (mem_constraint_iff_probToSimplex_mem_orthogonal hX e hΦ P₀).mp hP₀H
  have hd : 1 ≤ d := by
    have _ : Nonempty X := hH.isHypothesis.nonempty_domain.to_subtype
    exact Fintype.card_pos
  have hp₀_int : probToSimplex e P₀ ∈ intrinsicInterior ℝ (stdSimplexEuc d) :=
    (probToSimplex_mem_intrinsicInterior_iff e hP₀X).2.mpr ⟨hd, hP₀_supp⟩
  have hspan_W : Submodule.span ℝ (probToSimplex e '' H) = Wᗮ := by
    rw [image_probToSimplex_eq hX e hΦ]
    exact lemma_span Wᗮ ⟨probToSimplex e P₀, hp₀W, hp₀_int⟩
  have hW_eq : W = (Submodule.span ℝ (probToSimplex e '' H))ᗮ := by
    rw [hspan_W, W.orthogonal_orthogonal]
  ext f
  have hfW : f ∈ spanPhi Φ ↔ funToEuc e f ∈ W := by
    simp only [W, Submodule.mem_map]
    exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, heq⟩ ↦ (funToEuc e).injective heq ▸ hg⟩
  rw [hfW, hW_eq, Submodule.mem_orthogonal, mem_hypOrth_iff]
  refine ⟨fun horth P hPH ↦ ?_, fun hall u hu ↦ ?_⟩
  · rw [← inner_probToSimplex_funToEuc hX e P]
    exact horth _ (Submodule.subset_span ⟨P, hPH, rfl⟩)
  · refine Submodule.span_induction (p := fun u _ ↦ inner ℝ u (funToEuc e f) = 0)
      (fun v hv ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    obtain ⟨P, hPH, rfl⟩ := hv
    rw [inner_probToSimplex_funToEuc hX e P]
    exact hall P hPH

private lemma extremePoints_polyhedron_finite {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (c : ι → ℝ) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f c)).Finite := by
  let S := Set.extremePoints ℝ (TauCeti.polyhedron f c)
  have hinj : Function.Injective (fun x : S ↦ TauCeti.activeSet f c x.1) := by
    intro x₁ x₂ hact
    apply Subtype.ext
    have hx₁ := (TauCeti.mem_extremePoints_polyhedron_iff.mp x₁.2).2
    have hw0 := hx₁ (x₁.1 - x₂.1) fun j hj ↦ by
      have hj₁ : f j x₁.1 = c j := TauCeti.mem_activeSet.mp hj
      have hj₂ : f j x₂.1 = c j := TauCeti.mem_activeSet.mp (by dsimp at hact; rwa [← hact])
      rw [map_sub, hj₁, hj₂, sub_self]
    exact sub_eq_zero.mp hw0
  have _ : Finite S := Finite.of_injective _ hinj
  exact Set.toFinite S

private lemma exists_finite_vertices_of_constraint {n d m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) (e : X ≃ Fin d)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ) :
    let H_vec := probToSimplex e '' H
    ∃ V_vec ⊆ H_vec, V_vec.Finite ∧ V_vec.Nonempty ∧ H_vec = convexHull ℝ V_vec := by
  intro H_vec
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.map (funToEuc e).toLinearMap (spanPhi Φ)
  have hH_vec_eq : H_vec = (Wᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩ stdSimplexEuc d :=
    image_probToSimplex_eq hX e hΦ
  let bW := Module.finBasis ℝ W
  let r : ℕ := Module.finrank ℝ W
  let proj : Fin d → Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ (EuclideanSpace.proj i).toLinearMap
  let sumLin : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) := ∑ i : Fin d, proj i
  let ι := Fin d ⊕ Bool ⊕ (Fin r × Bool)
  let f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin d))
    | Sum.inl i => proj i
    | Sum.inr (Sum.inl true) => sumLin
    | Sum.inr (Sum.inl false) => -sumLin
    | Sum.inr (Sum.inr (k, true)) => (innerSL ℝ (bW k : EuclideanSpace ℝ (Fin d))).toLinearMap
    | Sum.inr (Sum.inr (k, false)) => -(innerSL ℝ (bW k : EuclideanSpace ℝ (Fin d))).toLinearMap
  let c : ι → ℝ
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl true) => 1
    | Sum.inr (Sum.inl false) => -1
    | Sum.inr (Sum.inr _) => 0
  have hpoly : H_vec = TauCeti.polyhedron f c := by
    rw [hH_vec_eq]
    ext v
    rw [mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal, mem_stdSimplexEuc_iff,
      TauCeti.mem_polyhedron]
    have hsum_apply : sumLin v = ∑ i : Fin d, v i := by simp [sumLin, proj]
    have horth_iff : (∀ u ∈ W, inner ℝ u v = 0) ↔
        ∀ k : Fin r, inner ℝ (bW k : EuclideanSpace ℝ (Fin d)) v = 0 := by
      refine ⟨fun h k ↦ h (bW k) (bW k).2, fun hk u hu ↦ ?_⟩
      have hu_eq : u = ∑ k : Fin r, (bW.repr ⟨u, hu⟩ k) • (bW k : EuclideanSpace ℝ (Fin d)) := by
        have hval := congr_arg Subtype.val (bW.sum_repr ⟨u, hu⟩).symm
        push_cast at hval
        exact hval
      rw [hu_eq, sum_inner]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_left, hk k, mul_zero]
    rw [horth_iff]
    refine ⟨fun ⟨horth, hv_nn, hv_sum⟩ j ↦ ?_, fun hall ↦ ?_⟩
    · rcases j with i | (b | ⟨k, b⟩)
      · exact hv_nn i
      · cases b <;> simp [f, c, hsum_apply, hv_sum]
      · cases b <;> simp [f, c, horth k]
    · refine ⟨fun k ↦ le_antisymm ?_ (hall (Sum.inr (Sum.inr (k, true)))),
        fun i ↦ hall (Sum.inl i),
        le_antisymm ?_ (by simpa [f, c, hsum_apply] using hall (Sum.inr (Sum.inl true)))⟩
      · have hneg := hall (Sum.inr (Sum.inr (k, false)))
        simp only [f, c, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
          at hneg
        linarith
      · have hneg := hall (Sum.inr (Sum.inl false))
        simp only [f, c, LinearMap.neg_apply, hsum_apply] at hneg
        linarith
  let V_vec := Set.extremePoints ℝ H_vec
  have hV_sub : V_vec ⊆ H_vec := extremePoints_subset
  have hV_fin : V_vec.Finite := by
    dsimp only [V_vec]
    rw [hpoly]
    exact extremePoints_polyhedron_finite f c
  have hsimp_closed : IsClosed (stdSimplexEuc d) := by
    rw [show stdSimplexEuc d =
      (⋂ i : Fin d, {v | 0 ≤ v i}) ∩ {v | ∑ i : Fin d, v i = 1} by
      ext v; simp [mem_stdSimplexEuc_iff]]
    exact (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hH_closed : IsClosed H_vec := by
    rw [hH_vec_eq]
    exact Wᗮ.isClosed_of_finiteDimensional.inter hsimp_closed
  have hH_compact : IsCompact H_vec := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      hH_closed fun v hv ↦ ?_
    have hv_mem : v ∈ H_vec := hv
    rw [hH_vec_eq] at hv_mem
    obtain ⟨hv_nn, hv_sum⟩ := mem_stdSimplexEuc_iff.mp hv_mem.2
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_l1Norm v).trans ?_
    rw [l1Norm_apply, Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv_nn i), hv_sum]
  have hH_conv : Convex ℝ H_vec := by rw [hpoly]; exact TauCeti.convex_polyhedron
  have hH_hull : H_vec = convexHull ℝ V_vec := by
    rw [← closure_convexHull_extremePoints hH_compact hH_conv,
      (hV_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
  have hH_ne : H_vec.Nonempty := ((isHypothesis_iff.mp (isConstraint_iff.mp hΦ).1).1).image _
  have hV_ne : V_vec.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
    rw [he, convexHull_empty] at hH_hull
    exact hH_ne.ne_empty hH_hull
  exact ⟨V_vec, hV_sub, hV_fin, hV_ne, hH_hull⟩

private lemma intrinsicInterior_submodule {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    intrinsicInterior ℝ (K : Set (EuclideanSpace ℝ (Fin d))) =
      (K : Set (EuclideanSpace ℝ (Fin d))) := by
  have haff : affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin d))) = K.toAffineSubspace :=
    le_antisymm (affineSpan_le.mpr Subset.rfl) (subset_affineSpan ℝ _)
  ext v
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, haff]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, Eventually.of_forall fun _ hy ↦ hy⟩⟩

/-- **Proposition 4** (`prop:findualopt`): If `H` is a properly constrained hypothesis on a
finite closed set `X ⊆ ℝⁿ`, then `dualEClass X H` is the optimal e-class for `H`. -/
theorem prop_findualopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    [Finite X] {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyConstrained X H) :
    IsOptimalEClass X H (dualEClass X H) := by
  classical
  cases nonempty_fintype X
  let d : ℕ := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  have hH_hyp : IsHypothesis X H := hH.isHypothesis
  have hH_sub : H ⊆ probSpace X := (isHypothesis_iff.mp hH_hyp).2
  have _ : Nonempty X := hH_hyp.nonempty_domain.to_subtype
  have hd : 1 ≤ d := Fintype.card_pos
  have hpos : ∀ x : X, 0 < atomSup H x.1 :=
    (lemma_finicovpro hX hH.isFinitelyConstrained).1.mp hH
  obtain ⟨Ee_opt, hEe_opt⟩ := lemma_finopt hX hH_hyp hpos
  have hmax_opt : IsOptimalEClass X H (maxEVars X H) :=
    lemma_maxopt_unique hEe_opt ▸ hEe_opt
  suffices hsub : maxEVars X H ⊆ dualEClass X H by
    exact Subset.antisymm (dualEClass_subset_maxEVars hX hH) hsub ▸ hmax_opt
  obtain ⟨m, Φ, hΦ_prop⟩ := isProperlyConstrained_iff.mp hH
  have hΦ : IsConstraint X H Φ := (isProperConstraint_iff.mp hΦ_prop).1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.map (funToEuc e).toLinearMap (spanPhi Φ)
  let H_vec : Set (EuclideanSpace ℝ (Fin d)) := probToSimplex e '' H
  have hH_vec_eq : H_vec = (Wᗮ : Set _) ∩ stdSimplexEuc d := image_probToSimplex_eq hX e hΦ
  obtain ⟨V_vec, hV_sub, hV_fin, hV_ne, hH_hull⟩ := exists_finite_vertices_of_constraint hX e hΦ
  let sV : Finset (EuclideanSpace ℝ (Fin d)) := hV_fin.toFinset
  have hsV_ne : sV.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
  have _ : Nonempty sV := hsV_ne.to_subtype
  have hv_simp : ∀ u : sV, u.1 ∈ stdSimplexEuc d := fun u ↦ by
    have huH : u.1 ∈ H_vec := hV_sub (hV_fin.mem_toFinset.mp u.2)
    rw [hH_vec_eq] at huH
    exact huH.2
  let Pv : sV → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    fun u ↦ simplexToProb e u.1 (hv_simp u)
  have hPv_prob : ∀ u : sV, probToSimplex e (Pv u) = u.1 := fun u ↦
    probToSimplex_simplexToProb e (hv_simp u)
  have hPv_H : ∀ u : sV, Pv u ∈ H := fun u ↦ by
    have huH : u.1 ∈ H_vec := hV_sub (hV_fin.mem_toFinset.mp u.2)
    rw [hH_vec_eq] at huH
    exact (mem_constraint_iff_probToSimplex_mem_orthogonal hX e hΦ (Pv u)).mpr
      ⟨simplexToProb_mem_probSpace hX e (hv_simp u), (hPv_prob u).symm ▸ huH.1⟩
  have hle_of_vert : ∀ (g : X → ℝ) (c : ℝ),
      (∀ u : sV, expectReal X (Pv u) g ≤ c) → ∀ P ∈ H, expectReal X P g ≤ c := by
    intro g c hvert P hPH
    rw [← inner_probToSimplex_funToEuc hX e P]
    have hp_hull : probToSimplex e P ∈ convexHull ℝ V_vec := hH_hull ▸ ⟨P, hPH, rfl⟩
    refine convexHull_min (t := {p : EuclideanSpace ℝ (Fin d) | inner ℝ p (funToEuc e g) ≤ c})
      (fun p hp ↦ ?_)
      (fun a ha b hb α β hα hβ hab ↦ ?_) hp_hull
    · let u : sV := ⟨p, hV_fin.mem_toFinset.mpr hp⟩
      change inner ℝ u.1 (funToEuc e g) ≤ c
      rw [← hPv_prob u, inner_probToSimplex_funToEuc hX e (Pv u)]
      exact hvert u
    · simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      calc
        α * inner ℝ a (funToEuc e g) + β * inner ℝ b (funToEuc e g)
          ≤ α * c + β * c :=
            add_le_add (mul_le_mul_of_nonneg_left ha hα) (mul_le_mul_of_nonneg_left hb hβ)
        _ = (α + β) * c := (add_mul α β c).symm
        _ = c := by rw [hab, one_mul]
  obtain ⟨P_full, hP_full_H, hP_full_supp⟩ :=
    (lemma_profull hX hH.isFinitelyConstrained).mp hH
  have hP_full_pos : ∀ x : X, 0 < (subMeasure X P_full).real {x} := fun x ↦ by
    have hint := (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hP_full_H)).2.mpr
      ⟨hd, hP_full_supp⟩
    rw [lemma_relintsupp] at hint
    have hi := hint.2 (e x)
    rw [probToSimplex_apply, Equiv.symm_apply_apply] at hi
    rwa [measureReal_def, subMeasure_singleton hX P_full x]
  intro E hE
  obtain ⟨hE_mem, hE_max⟩ := isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)
  obtain ⟨hE_nn, hE_le⟩ := (mem_eVars_iff_expectReal_le_one_of_finite hX).mp hE_mem
  have hE_ne_zero : ∃ x₁ : X, 0 < E x₁ := by
    by_contra! hall
    have hE0 : E = 0 := funext fun x ↦ le_antisymm (hall x) (hE_nn x)
    let E1 : X → ℝ := fun _ ↦ 1
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact hE_max ⟨E1, const_one_mem_eVars hX hH_sub,
      lt_of_le_of_ne (fun x ↦ by simp [hE0, E1]) fun h ↦ by
        have hx₀ := congr_fun h x₀; simp [hE0, E1] at hx₀⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : sV ↦ expectReal X (Pv u) E)
  have hM_le_1 : M ≤ 1 := Finset.sup'_le _ _ fun u _ ↦ hE_le (Pv u) (hPv_H u)
  have hP_le_M : ∀ P ∈ H, expectReal X P E ≤ M :=
    hle_of_vert E M fun u ↦
      Finset.le_sup' (fun u : sV ↦ expectReal X (Pv u) E) (Finset.mem_univ u)
  have hM_pos : 0 < M := by
    obtain ⟨x₁, hx₁⟩ := hE_ne_zero
    have _ : IsFiniteMeasure (subMeasure X P_full) :=
      isFiniteMeasure_subMeasure_of_isClosed hX P_full
    have hpos_full : 0 < expectReal X P_full E := by
      rw [expectReal_apply, integral_fintype Integrable.of_finite]
      have hterm_pos : 0 < (subMeasure X P_full).real {x₁} • E x₁ :=
        mul_pos (hP_full_pos x₁) hx₁
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (fun x _ ↦ mul_nonneg measureReal_nonneg (hE_nn x)) (Finset.mem_univ x₁))
    exact hpos_full.trans_le (hP_le_M P_full hP_full_H)
  have hM_eq_1 : M = 1 := by
    by_contra hne
    have hM_lt : M < 1 := lt_of_le_of_ne hM_le_1 hne
    obtain ⟨x₁, hx₁⟩ := hE_ne_zero
    let E' : X → ℝ := fun x ↦ E x / M
    have hE'_mem : E' ∈ eVars X H := by
      rw [mem_eVars_iff_expectReal_le_one_of_finite hX]
      refine ⟨fun x ↦ div_nonneg (hE_nn x) hM_pos.le, fun P hPH ↦ ?_⟩
      have hdiv : expectReal X P E' = expectReal X P E / M := by
        rw [expectReal_apply, expectReal_apply]
        simpa [E', div_eq_inv_mul] using integral_const_mul M⁻¹ E
      rw [hdiv]
      exact (div_le_one hM_pos).mpr (hP_le_M P hPH)
    have hle : E ≤ E' := fun x ↦
      (le_div_iff₀ hM_pos).mpr (mul_le_of_le_one_right (hE_nn x) hM_lt.le)
    have hlt_x₁ : E x₁ < E' x₁ := (lt_div_iff₀ hM_pos).mpr (mul_lt_of_lt_one_right hx₁ hM_lt)
    exact hE_max ⟨E', hE'_mem, lt_of_le_of_ne hle fun h ↦ hlt_x₁.ne (congr_fun h x₁)⟩
  obtain ⟨u₀, _, hu₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : sV ↦ expectReal X (Pv u) E)
  have hu₀_eq1 : expectReal X (Pv u₀) E = 1 := hu₀_eq.symm.trans hM_eq_1
  let sV₀ : Finset sV := Finset.univ.filter fun u : sV ↦ expectReal X (Pv u) E = 1
  have hsV₀_ne : sV₀.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_eq1⟩⟩
  have hS₀_eq : (⋃ u ∈ sV₀, (Pv u : Measure (EuclideanSpace ℝ (Fin n))).support) = X := by
    apply Subset.antisymm
      (iUnion₂_subset fun u _ ↦ mem_probSpace_iff.mp (hH_sub (hPv_H u)))
    by_contra hnot_sub
    obtain ⟨z, hzX, hz_not⟩ := not_subset.mp hnot_sub
    let x : X := ⟨z, hzX⟩
    have hx_zero_V₀ : ∀ u ∈ sV₀, (subMeasure X (Pv u)).real {x} = 0 := by
      intro u hu
      have hx_nsupp : x.1 ∉ (Pv u : Measure _).support := fun hx_in ↦
        hz_not (mem_iUnion₂.mpr ⟨u, hu, hx_in⟩)
      have hmeas0 : (Pv u : Measure _) {x.1} = 0 := by
        by_contra hne0
        exact hx_nsupp ((Measure.mem_support_iff_forall _).mpr fun U hU ↦
          (pos_iff_ne_zero.mpr hne0).trans_le
            (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU))))
      rw [measureReal_def, subMeasure_singleton hX (Pv u) x, hmeas0, ENNReal.toReal_zero]
    let ind_x : X → ℝ := ({x} : Set X).indicator fun _ ↦ 1
    have hexp_ind : ∀ Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        expectReal X Q ind_x = (subMeasure X Q).real {x} := fun Q ↦ by
      have _ : IsFiniteMeasure (subMeasure X Q) := isFiniteMeasure_subMeasure_of_isClosed hX Q
      rw [expectReal_apply]
      exact integral_indicator_one (measurableSet_singleton x)
    let sV₁ : Finset sV := Finset.univ.filter fun u : sV ↦ expectReal X (Pv u) E ≠ 1
    have hexists_u₁ : ∃ u₁ ∈ sV₁, 0 < (subMeasure X (Pv u₁)).real {x} := by
      by_contra! hall
      have hzero_all : ∀ u : sV, expectReal X (Pv u) ind_x ≤ 0 := fun u ↦ by
        rw [hexp_ind]
        by_cases hu₀ : expectReal X (Pv u) E = 1
        · rw [hx_zero_V₀ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu₀⟩)]
        · exact hall u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu₀⟩)
      have hle0 := hle_of_vert ind_x 0 hzero_all P_full hP_full_H
      rw [hexp_ind] at hle0
      exact (hP_full_pos x).not_ge hle0
    obtain ⟨u₁, hu₁_mem, hu₁_pos⟩ := hexists_u₁
    have hsV₁_ne : sV₁.Nonempty := ⟨u₁, hu₁_mem⟩
    let φ : ℝ → ℝ := fun ε ↦
      sV₁.sup' hsV₁_ne fun u ↦ expectReal X (Pv u) E + ε * (subMeasure X (Pv u)).real {x}
    have hφ_cont : Continuous φ := by
      rw [show φ = sV₁.sup' hsV₁_ne
        (fun u (ε : ℝ) ↦ expectReal X (Pv u) E + ε * (subMeasure X (Pv u)).real {x}) by
        ext ε; simp [φ, Finset.sup'_apply]]
      exact Continuous.finset_sup' hsV₁_ne fun _ _ ↦ by fun_prop
    have hφ0_lt : φ 0 < 1 := by
      rw [Finset.sup'_lt_iff]
      intro u hu
      have hne1 : expectReal X (Pv u) E ≠ 1 := (Finset.mem_filter.mp hu).2
      simpa using lt_of_le_of_ne (hE_le (Pv u) (hPv_H u)) hne1
    let B : ℝ := 2 / (subMeasure X (Pv u₁)).real {x}
    have hB_pos : 0 < B := div_pos zero_lt_two hu₁_pos
    have hφB_ge : 1 ≤ φ B := by
      have hEnn_u₁ : 0 ≤ expectReal X (Pv u₁) E := by
        rw [expectReal_apply]
        exact integral_nonneg hE_nn
      have hval : 2 ≤ expectReal X (Pv u₁) E + B * (subMeasure X (Pv u₁)).real {x} := by
        have hmul : B * (subMeasure X (Pv u₁)).real {x} = 2 := div_mul_cancel₀ 2 hu₁_pos.ne'
        linarith
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (hval.trans (Finset.le_sup'
          (fun u ↦ expectReal X (Pv u) E + B * (subMeasure X (Pv u)).real {x}) hu₁_mem))
    obtain ⟨ε, hε_Icc, hφε⟩ := intermediate_value_Icc hB_pos.le hφ_cont.continuousOn
      ⟨hφ0_lt.le, hφB_ge⟩
    have hε_pos : 0 < ε := lt_of_le_of_ne hε_Icc.1 fun h0 ↦ by subst h0; linarith
    let E_tilde : X → ℝ := fun y ↦ E y + ε * ind_x y
    have hEt_mem : E_tilde ∈ eVars X H := by
      rw [mem_eVars_iff_expectReal_le_one_of_finite hX]
      refine ⟨fun y ↦ add_nonneg (hE_nn y)
        (mul_nonneg hε_pos.le (indicator_nonneg (fun _ _ ↦ zero_le_one) y)),
        hle_of_vert E_tilde 1 fun u ↦ ?_⟩
      have _ : IsFiniteMeasure (subMeasure X (Pv u)) :=
        isFiniteMeasure_subMeasure_of_isClosed hX (Pv u)
      have hlin : expectReal X (Pv u) E_tilde =
          expectReal X (Pv u) E + ε * (subMeasure X (Pv u)).real {x} := by
        rw [expectReal_apply, show E_tilde = fun y ↦ E y + ε * ind_x y from rfl,
          integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          ← expectReal_apply, ← expectReal_apply, hexp_ind]
      rw [hlin]
      by_cases hu₀ : expectReal X (Pv u) E = 1
      · rw [hu₀, hx_zero_V₀ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu₀⟩),
          mul_zero, add_zero]
      · have hu₁' : u ∈ sV₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu₀⟩
        exact (Finset.le_sup'
          (fun u ↦ expectReal X (Pv u) E + ε * (subMeasure X (Pv u)).real {x}) hu₁').trans
          hφε.le
    have hle_Et : E ≤ E_tilde := fun y ↦
      le_add_of_nonneg_right (mul_nonneg hε_pos.le (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
    have hlt_x : E x < E_tilde x := by simp [E_tilde, ind_x, hε_pos]
    exact hE_max ⟨E_tilde, hEt_mem, lt_of_le_of_ne hle_Et fun h ↦ hlt_x.ne (congr_fun h x)⟩
  have hcard_pos : (0 : ℝ) < sV₀.card := Nat.cast_pos.mpr hsV₀_ne.card_pos
  let w : sV → ℝ := fun _ ↦ (sV₀.card : ℝ)⁻¹
  have hw_pos : ∀ u ∈ sV₀, 0 < w u := fun _ _ ↦ inv_pos.mpr hcard_pos
  have hw_sum : ∑ u ∈ sV₀, w u = 1 := by simp [w, hcard_pos.ne']
  obtain ⟨Pstar, hPstar_H, hPstar_coe, hPstar_supp⟩ :=
    finset_convex_comb_mem_constraint hX hΦ sV₀ Pv (fun u _ ↦ hPv_H u) w hw_pos hw_sum
  rw [hS₀_eq] at hPstar_supp
  have hPstar_exp : expectReal X Pstar E = 1 := by
    have hsub_eq : subMeasure X Pstar =
        ∑ u ∈ sV₀, ENNReal.ofReal (w u) • subMeasure X (Pv u) := by
      ext t ht
      rw [subMeasure_apply hX Pstar ht, hPstar_coe, finset_sum_measure_apply',
        finset_sum_measure_apply']
      exact Finset.sum_congr rfl fun u _ ↦ by
        simp only [smul_apply, smul_eq_mul, subMeasure_apply hX (Pv u) ht]
    have hint_each : ∀ u ∈ sV₀,
        Integrable E (ENNReal.ofReal (w u) • subMeasure X (Pv u)) := fun u _ ↦ by
      have _ : IsFiniteMeasure (subMeasure X (Pv u)) :=
        isFiniteMeasure_subMeasure_of_isClosed hX (Pv u)
      exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
    rw [expectReal_apply, hsub_eq, integral_finsetSum_measure hint_each]
    have hterms : ∑ u ∈ sV₀, ∫ x, E x ∂(ENNReal.ofReal (w u) • subMeasure X (Pv u)) =
        ∑ u ∈ sV₀, w u := Finset.sum_congr rfl fun u hu ↦ by
      rw [integral_smul_measure, ← expectReal_apply, (Finset.mem_filter.mp hu).2,
        ENNReal.toReal_ofReal (hw_pos u hu).le, smul_eq_mul, mul_one]
    rw [hterms, hw_sum]
  let pstar : EuclideanSpace ℝ (Fin d) := probToSimplex e Pstar
  have hpstar_W : pstar ∈ (Wᗮ : Set _) :=
    ((mem_constraint_iff_probToSimplex_mem_orthogonal hX e hΦ Pstar).mp hPstar_H).2
  have hpstar_simp : pstar ∈ intrinsicInterior ℝ (stdSimplexEuc d) :=
    (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPstar_H)).2.mpr ⟨hd, hPstar_supp⟩
  have hsimp_conv : Convex ℝ (stdSimplexEuc d) := fun a ha b hb α β hα hβ hab ↦ by
    obtain ⟨ha_nn, ha_sum⟩ := mem_stdSimplexEuc_iff.mp ha
    obtain ⟨hb_nn, hb_sum⟩ := mem_stdSimplexEuc_iff.mp hb
    refine mem_stdSimplexEuc_iff.mpr ⟨fun i ↦ add_nonneg (mul_nonneg hα (ha_nn i))
      (mul_nonneg hβ (hb_nn i)), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha_sum, hb_sum, mul_one, hab]
  have hpstar_int : pstar ∈ intrinsicInterior ℝ H_vec := by
    rw [hH_vec_eq, TauCeti.intrinsicInterior_inter Wᗮ.convex hsimp_conv
      ⟨pstar, (intrinsicInterior_submodule Wᗮ).symm ▸ hpstar_W, hpstar_simp⟩,
      intrinsicInterior_submodule]
    exact ⟨hpstar_W, hpstar_simp⟩
  let g_aff : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) 1 -
      (innerSL ℝ (funToEuc e E)).toLinearMap.toAffineMap
  have hg_nn : ∀ p ∈ H_vec, 0 ≤ g_aff p := by
    rintro _ ⟨P, hPH, rfl⟩
    change 0 ≤ 1 - inner ℝ (funToEuc e E) (probToSimplex e P)
    rw [real_inner_comm, inner_probToSimplex_funToEuc hX e P]
    exact sub_nonneg.mpr (hE_le P hPH)
  have hg_pstar : g_aff pstar = 0 := by
    change 1 - inner ℝ (funToEuc e E) pstar = 0
    rw [real_inner_comm, inner_probToSimplex_funToEuc hX e Pstar, hPstar_exp, sub_self]
  have hall_one : ∀ P ∈ H, expectReal X P E = 1 := by
    intro P hPH
    have hgP := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hpstar_int hg_pstar
      ⟨P, hPH, rfl⟩
    change 1 - inner ℝ (funToEuc e E) (probToSimplex e P) = 0 at hgP
    rw [real_inner_comm, inner_probToSimplex_funToEuc hX e P] at hgP
    linarith
  have h1_sub_orth : (fun x : X ↦ 1 - E x) ∈ hypOrth X H := by
    rw [mem_hypOrth_iff]
    intro P hPH
    have _ : IsProbabilityMeasure (subMeasure X P) :=
      isProbabilityMeasure_subMeasure hX (hH_sub hPH)
    rw [expectReal_apply, integral_sub (integrable_const 1) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, ← expectReal_apply, hall_one P hPH, sub_self]
  rw [← lemma_finspan hX hH hΦ, mem_spanPhi_iff] at h1_sub_orth
  obtain ⟨v, hv⟩ := h1_sub_orth
  have hv_lam : v ∈ lambdaFull Φ := mem_lambdaFull_iff.mpr fun x ↦ by linarith [hv x, hE_nn x]
  have hdual_eq : dualEVar Φ v = E := funext fun x ↦ by rw [dualEVar_apply, hv x]; ring
  exact mem_dualEClass_iff.mpr ⟨m, Φ, hΦ, mem_dualEClassOf_iff.mpr ⟨v, hv_lam, hdual_eq⟩⟩

/-! ### Section 5 / Section 7: Span invariance and constraint-independent dual e-class -/

private lemma spanPhi_le_of_properlyConstrained {n m m' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    {Φ' : X → EuclideanSpace ℝ (Fin m')} (hΦ' : IsConstraint X H Φ') :
    spanPhi Φ' ≤ spanPhi Φ := by
  classical
  have _ : FiniteDimensional ℝ (spanPhi Φ) := finiteDimensional_spanPhi Φ
  let d : ℕ := Module.finrank ℝ (spanPhi Φ)
  let b := Module.finBasis ℝ (spanPhi Φ)
  intro φ hφ'
  by_contra hφ_not
  let f : Fin (d + 1) → X → ℝ := Fin.lastCases φ fun i ↦ (b i : X → ℝ)
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : ∑ i : Fin d, α (Fin.castSucc i) • (b i : X → ℝ) + α (Fin.last d) • φ = 0 := by
      simpa [f, Fin.sum_univ_castSucc, add_comm] using hα
    have hlast : α (Fin.last d) = 0 := by
      by_contra hne
      have hφ_eq : φ = -(α (Fin.last d))⁻¹ • ∑ i : Fin d, α (Fin.castSucc i) • (b i : X → ℝ) := by
        ext x
        have hx := congr_fun hsum x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hx ⊢
        field_simp [hne]
        linarith
      have hmem : φ ∈ spanPhi Φ := by
        rw [hφ_eq]
        exact (spanPhi Φ).smul_mem _ (Submodule.sum_mem _ fun i _ ↦
          (spanPhi Φ).smul_mem _ (b i).2)
      exact hφ_not hmem
    have hsum_b : ∑ i : Fin d, α (Fin.castSucc i) • b i = 0 := by
      apply Subtype.ext
      simpa [hlast] using hsum
    have hα_cast := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum_b
    exact Fin.lastCases hlast hα_cast
  obtain ⟨S₀, hS₀_fin, _, hli_S₀⟩ := (lemma_ludovic (Nat.succ_pos d) f).mp hf_li
  let S : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' S₀
  obtain ⟨S', hS'_fin, hSS', hS'_match⟩ :=
    (lemma_finprocont.{0} hX hH).2 S (hS₀_fin.image _) (Subtype.coe_image_subset X S₀)
  obtain ⟨hS'_closed, hS'X, _⟩ := isMatchingSet_iff.mp hS'_match
  have _ : Finite S' := hS'_fin.to_subtype
  have hHS'_prop : IsProperlyConstrained S' (restrictHyp H S') :=
    (lemma_comsupp hX hH hS'_match.isCompatibleSet).mp hS'_match
  have hconΦ : IsConstraint S' (restrictHyp H S') (restrictFun hS'X Φ) :=
    ((lemma_Hsfic hX hΦ hS'_closed hS'X).2 hS'_match.isCompatibleSet).2.1
  have hconΦ' : IsConstraint S' (restrictHyp H S') (restrictFun hS'X Φ') :=
    ((lemma_Hsfic hX hΦ' hS'_closed hS'X).2 hS'_match.isCompatibleSet).2.1
  have hspan_S' : spanPhi (restrictFun hS'X Φ) = spanPhi (restrictFun hS'X Φ') :=
    (lemma_finspan hS'_closed hHS'_prop hconΦ).trans
      (lemma_finspan hS'_closed hHS'_prop hconΦ').symm
  obtain ⟨v', hv'⟩ := mem_spanPhi_iff.mp hφ'
  have hres_mem : restrictFun hS'X φ ∈ spanPhi (restrictFun hS'X Φ') :=
    mem_spanPhi_iff.mpr ⟨v', fun s ↦ by simp [restrictFun_apply, hv']⟩
  rw [← hspan_S', mem_spanPhi_iff] at hres_mem
  obtain ⟨v, hv⟩ := hres_mem
  let g : spanPhi Φ :=
    ⟨evalPhiLin Φ v, mem_spanPhi_iff.mpr ⟨v, fun x ↦ (evalPhiLin_apply Φ v x).symm⟩⟩
  have hg_repr : (g : X → ℝ) = ∑ i : Fin d, (b.repr g i) • (b i : X → ℝ) := by
    have hval := congr_arg Subtype.val (b.sum_repr g).symm
    push_cast at hval
    exact hval
  let c : Fin (d + 1) → ℝ := Fin.lastCases (1 : ℝ) fun i ↦ -(b.repr g i)
  have hdep : ∑ j : Fin (d + 1), c j • (fun x : S₀ ↦ f j x.1) = 0 := by
    ext x
    have hxS' : (x.1 : EuclideanSpace ℝ (Fin n)) ∈ S' := hSS' ⟨x.1, x.2, rfl⟩
    have hvx := hv ⟨x.1.1, hxS'⟩
    simp only [restrictFun_apply, show (⟨x.1.1, hS'X hxS'⟩ : X) = x.1 from Subtype.ext rfl] at hvx
    have hgx := congr_fun hg_repr x.1
    simp only [g, evalPhiLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgx
    rw [Finset.sum_apply, Fin.sum_univ_castSucc]
    simp only [c, f, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.smul_apply, smul_eq_mul,
      neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
    linarith
  have hc_last := Fintype.linearIndependent_iff.mp hli_S₀ c hdep (Fin.last d)
  simp [c] at hc_last

/-- **Proposition 3** (`prop:genspan`): For any properly constrained hypothesis `H` on a closed
set `X ⊆ ℝⁿ` and any two constraints `Φ : X → ℝᵐ` and `Φ' : X → ℝ^{m'}` for `H`,
`spanPhi Φ = spanPhi Φ'`. -/
theorem prop_genspan {n m m' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    {Φ' : X → EuclideanSpace ℝ (Fin m')} (hΦ' : IsConstraint X H Φ') :
    spanPhi Φ = spanPhi Φ' :=
  le_antisymm (spanPhi_le_of_properlyConstrained hX hH hΦ' hΦ)
    (spanPhi_le_of_properlyConstrained hX hH hΦ hΦ')

/-- For any map `Φ : X → ℝᵐ`, `dualEClassOf Φ` consists of all non-negative scalar functions
`E : X → ℝ` such that `1 - E ∈ spanPhi Φ`. -/
theorem dualEClassOf_eq_setOf_mem_spanPhi {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (Φ : X → EuclideanSpace ℝ (Fin m)) :
    dualEClassOf Φ = {E : X → ℝ | (∀ x, 0 ≤ E x) ∧ (fun x ↦ 1 - E x) ∈ spanPhi Φ} := by
  ext E
  rw [mem_dualEClassOf_iff, mem_ofPred_eq, mem_spanPhi_iff]
  refine ⟨fun ⟨v, hv, hE⟩ ↦ ?_, fun ⟨hnn, ⟨v, hv⟩⟩ ↦ ?_⟩
  · subst hE
    exact ⟨fun x ↦ by rw [dualEVar_apply]; exact sub_nonneg.mpr (mem_lambdaFull_iff.mp hv x),
      ⟨v, fun x ↦ by rw [dualEVar_apply]; ring⟩⟩
  · refine ⟨v, mem_lambdaFull_iff.mpr fun x ↦ by linarith [hv x, hnn x],
      funext fun x ↦ by rw [dualEVar_apply, hv x]; ring⟩

/-- For any properly constrained hypothesis `H` on a closed set `X ⊆ ℝⁿ` and any constraint `Φ`
for `H`, the constraint-independent `dualEClass X H` coincides with `dualEClassOf Φ`. -/
theorem dualEClass_eq_dualEClassOf {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyConstrained X H) {Φ : X → EuclideanSpace ℝ (Fin m)}
    (hΦ : IsConstraint X H Φ) :
    dualEClass X H = dualEClassOf Φ := by
  apply Subset.antisymm _ (fun E hE ↦ mem_dualEClass_iff.mpr ⟨m, Φ, hΦ, hE⟩)
  intro E hE
  obtain ⟨_, Φ', hΦ', hE'⟩ := mem_dualEClass_iff.mp hE
  rwa [dualEClassOf_eq_setOf_mem_spanPhi, ← prop_genspan hX hH hΦ hΦ',
    ← dualEClassOf_eq_setOf_mem_spanPhi] at hE'

/-- For any properly constrained hypothesis `H` on a closed set `X ⊆ ℝⁿ` with constraint `Φ`,
`dualEClass X H = {E : X → ℝ | (∀ x, 0 ≤ E x) ∧ (fun x ↦ 1 - E x) ∈ spanPhi Φ}`. -/
theorem dualEClass_eq_setOf_mem_spanPhi {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyConstrained X H) {Φ : X → EuclideanSpace ℝ (Fin m)}
    (hΦ : IsConstraint X H Φ) :
    dualEClass X H = {E : X → ℝ | (∀ x, 0 ≤ E x) ∧ (fun x ↦ 1 - E x) ∈ spanPhi Φ} := by
  rw [dualEClass_eq_dualEClassOf hX hH hΦ, dualEClassOf_eq_setOf_mem_spanPhi]

end Papers.arxiv_2412_21125
