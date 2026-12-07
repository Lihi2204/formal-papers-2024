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

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2412_21125.InformationProjection
import Papers.arxiv_2412_21125.OptimalDual
import Papers.arxiv_2412_21125.ProperlyConstrained
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Loose Constraint Reductions, Projected Dual Cones, and Farkas Closedness

This module establishes the finite-dimensional conic and reduction infrastructure used in
Subsection 9.2 (`sec:extensions`) and Appendix C (`app:loose`, `prop:loosely`) of Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v3`), under
standard Lean axioms:

- Concatenated dual parameter vectors `pairVec` and compatibility with `pairConstraint`,
  `dualEVar`, continuity, `probPhi`, and `expectVec`.
- Tight-constraint reduction `exists_tightConstraint_from_properLoose` associating to any proper
  loose constraint pair `(Φ', Φ'')` the proper tight sub-hypothesis
  `H' = {P ∈ probPhi X Φ | expectVec X P Φ = 0}`, yielding `looseDualEClass_subset_maxEVars` and
  hereditary inheritance `isProperLooseConstraintPair_restrict_of_isMatchingSet` onto matching
  sets.
- Closedness of linearly projected nonnegative-orthant cones `isClosed_proj_pairCone` via
  homogeneous Farkas duality (`Matrix.farkas_homogeneous`), resolving the non-minimality of
  `pairConstraint Φ' Φ''` when `looseLambda Φ' Φ''` is unbounded.
- Sequential compactness limit extraction `exists_limit_proj_lambdaSet` along monotone domain
  exhaustions inside `KCone ∩ lambdaSet Ψ S`.

## Main declarations

- `Papers.«arxiv-2412.21125».pairVec`,
  `Papers.«arxiv-2412.21125».inner_pairVec_pairConstraint`,
  `Papers.«arxiv-2412.21125».dualEVar_pairConstraint`
- `Papers.«arxiv-2412.21125».continuous_pairConstraint`,
  `Papers.«arxiv-2412.21125».probPhi_pairConstraint`,
  `Papers.«arxiv-2412.21125».expectVec_pairConstraint_eq_zero`
- `Papers.«arxiv-2412.21125».exists_tightConstraint_from_properLoose`,
  `Papers.«arxiv-2412.21125».looseDualEClass_subset_maxEVars`,
  `Papers.«arxiv-2412.21125».isProperLooseConstraintPair_restrict_of_isMatchingSet`
- `Papers.«arxiv-2412.21125».isClosed_proj_pairCone`,
  `Papers.«arxiv-2412.21125».exists_limit_proj_lambdaSet`

## Source correspondence

- Subsection 9.2 & Appendix C (`sec:extensions`, `app:loose`, `main.tex:568–571, 885–889`):
  `exists_tightConstraint_from_properLoose`, `looseDualEClass_subset_maxEVars`,
  `isProperLooseConstraintPair_restrict_of_isMatchingSet`, `isClosed_proj_pairCone`,
  `exists_limit_proj_lambdaSet`.

## Formalization Notes

None in this module; the Farkas-closedness projection lemma `isClosed_proj_pairCone` supplies the
finite-dimensional cone closedness needed in place of the non-minimal compactness claim at
`main.tex:889` (`arXiv:2412.21125v3`).
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

private lemma euc_sum_apply_ext {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → Euc d) (i : Fin d) : (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum ((LinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap) g s

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) : (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-! ### Concatenated dual parameters and tight-slack constraint properties -/

/-- Block concatenation `(p₁, p₂) ∈ ℝ^{m' + m''}` of tight and slack dual parameters. -/
def pairVec {m' m'' : ℕ} (p₁ : EuclideanSpace ℝ (Fin m'))
    (p₂ : EuclideanSpace ℝ (Fin m'')) : EuclideanSpace ℝ (Fin (m' + m'')) :=
  WithLp.toLp 2 (Fin.addCases p₁ p₂)

/-- Definitional equality for `pairVec`. -/
theorem pairVec_def {m' m'' : ℕ} (p₁ : EuclideanSpace ℝ (Fin m'))
    (p₂ : EuclideanSpace ℝ (Fin m'')) :
    pairVec p₁ p₂ = WithLp.toLp 2 (Fin.addCases p₁ p₂) := by rfl

/-- First block coordinates of `pairVec p₁ p₂` recover `p₁`. -/
@[simp, grind =]
theorem pairVec_castAdd {m' m'' : ℕ} (p₁ : EuclideanSpace ℝ (Fin m'))
    (p₂ : EuclideanSpace ℝ (Fin m'')) (i : Fin m') :
    pairVec p₁ p₂ (Fin.castAdd m'' i) = p₁ i := by
  simp [pairVec]

/-- Second block coordinates of `pairVec p₁ p₂` recover `p₂`. -/
@[simp, grind =]
theorem pairVec_natAdd {m' m'' : ℕ} (p₁ : EuclideanSpace ℝ (Fin m'))
    (p₂ : EuclideanSpace ℝ (Fin m'')) (j : Fin m'') :
    pairVec p₁ p₂ (Fin.natAdd m' j) = p₂ j := by
  simp [pairVec]

/-- Concatenating zero vectors yields the zero vector. -/
@[simp]
theorem pairVec_zero {m' m'' : ℕ} :
    pairVec (0 : EuclideanSpace ℝ (Fin m')) (0 : EuclideanSpace ℝ (Fin m'')) = 0 := by
  ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-- Block concatenation distributes over vector addition. -/
theorem pairVec_add {m' m'' : ℕ} (a₁ b₁ : EuclideanSpace ℝ (Fin m'))
    (a₂ b₂ : EuclideanSpace ℝ (Fin m'')) :
    pairVec (a₁ + b₁) (a₂ + b₂) = pairVec a₁ a₂ + pairVec b₁ b₂ := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

/-- Block concatenation commutes with scalar multiplication. -/
theorem pairVec_smul {m' m'' : ℕ} (c : ℝ) (p₁ : EuclideanSpace ℝ (Fin m'))
    (p₂ : EuclideanSpace ℝ (Fin m'')) :
    pairVec (c • p₁) (c • p₂) = c • pairVec p₁ p₂ := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

/-- Inner product of concatenated dual parameters with `pairConstraint Φ' Φ'' x` splits as the
sum of the tight and slack inner products. -/
theorem inner_pairVec_pairConstraint {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (p₁ : EuclideanSpace ℝ (Fin m')) (p₂ : EuclideanSpace ℝ (Fin m'')) (x : X) :
    inner ℝ (pairVec p₁ p₂) (pairConstraint Φ' Φ'' x) =
      inner ℝ p₁ (Φ' x) + inner ℝ p₂ (Φ'' x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp [pairVec]

/-- `dualEVar` of `pairConstraint Φ' Φ''` at `pairVec p₁ p₂` equals `looseDualEVar`. -/
theorem dualEVar_pairConstraint {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (p₁ : EuclideanSpace ℝ (Fin m')) (p₂ : EuclideanSpace ℝ (Fin m'')) :
    dualEVar (pairConstraint Φ' Φ'') (pairVec p₁ p₂) = looseDualEVar Φ' Φ'' (p₁, p₂) := by
  ext x
  rw [dualEVar_apply, looseDualEVar_apply, inner_pairVec_pairConstraint]
  ring

/-- `pairConstraint Φ' Φ''` is continuous whenever `Φ'` and `Φ''` are continuous. -/
theorem continuous_pairConstraint {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ' : Continuous Φ') (hΦ'' : Continuous Φ'') :
    Continuous (pairConstraint Φ' Φ'') := by
  rw [pairConstraint_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [show (fun a ↦ Fin.addCases (fun r ↦ Φ' a r) (fun r ↦ Φ'' a r) (Fin.castAdd m'' i)) =
        fun a ↦ Φ' a i from funext fun a ↦ by simp]
    exact (PiLp.continuous_apply 2 _ i).comp hΦ'
  · rw [show (fun a ↦ Fin.addCases (fun r ↦ Φ' a r) (fun r ↦ Φ'' a r) (Fin.natAdd m' j)) =
        fun a ↦ Φ'' a j from funext fun a ↦ by simp]
    exact (PiLp.continuous_apply 2 _ j).comp hΦ''

/-- Integrable probability domain of `pairConstraint Φ' Φ''` equals
`probPhi X Φ' ∩ probPhi X Φ''`. -/
theorem probPhi_pairConstraint {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ' : Measurable Φ') :
    probPhi X (pairConstraint Φ' Φ'') = probPhi X Φ' ∩ probPhi X Φ'' := by
  ext P
  simp only [mem_probPhi_iff, mem_inter_iff, expectENN_apply]
  have hl1 : ∀ x : X, l1Norm (pairConstraint Φ' Φ'' x) = l1Norm (Φ' x) + l1Norm (Φ'' x) := by
    intro x; simp only [l1Norm_apply, Fin.sum_univ_add, pairConstraint_castAdd,
      pairConstraint_natAdd]
  have hof : (fun x : X ↦ ENNReal.ofReal (l1Norm (pairConstraint Φ' Φ'' x))) =
      fun x : X ↦ ENNReal.ofReal (l1Norm (Φ' x)) + ENNReal.ofReal (l1Norm (Φ'' x)) := by
    ext x; rw [hl1, ENNReal.ofReal_add (l1Norm_nonneg _) (l1Norm_nonneg _)]
  have hm' : Measurable fun x : X ↦ ENNReal.ofReal (l1Norm (Φ' x)) :=
    ENNReal.measurable_ofReal.comp (continuous_l1Norm.measurable.comp hΦ')
  have hadd :
      (∫⁻ x : X, ENNReal.ofReal (l1Norm (pairConstraint Φ' Φ'' x)) ∂(subMeasure X P)) =
        (∫⁻ x : X, ENNReal.ofReal (l1Norm (Φ' x)) ∂(subMeasure X P)) +
          (∫⁻ x : X, ENNReal.ofReal (l1Norm (Φ'' x)) ∂(subMeasure X P)) := by
    rw [hof, lintegral_add_left hm']
  rw [hadd, ENNReal.add_lt_top]
  tauto

/-- Vanishing expectation of `pairConstraint Φ' Φ''` is equivalent to vanishing expectations of both
`Φ'` and `Φ''`. -/
theorem expectVec_pairConstraint_eq_zero {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ' : Continuous Φ') (hΦ'' : Continuous Φ'')
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ probPhi X (pairConstraint Φ' Φ'')) :
    expectVec X P (pairConstraint Φ' Φ'') = 0 ↔
      expectVec X P Φ' = 0 ∧ expectVec X P Φ'' = 0 := by
  have hΦ : Continuous (pairConstraint Φ' Φ'') := continuous_pairConstraint hΦ' hΦ''
  have hint : Integrable (pairConstraint Φ' Φ'') (subMeasure X P) :=
    ((mem_probPhi_iff_integrable hΦ.measurable).mp hP).2
  let π₁ : Euc (m' + m'') →L[ℝ] Euc m' :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (Fin.castAdd m'' i)
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun c v ↦ by ext i; simp }
      1 fun v ↦ by
        rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        have hsq : ∑ i : Fin m', ‖v (Fin.castAdd m'' i)‖ ^ 2 ≤
            ∑ k : Fin (m' + m''), ‖v k‖ ^ 2 := by
          rw [Fin.sum_univ_add]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        simpa using hsq
  let π₂ : Euc (m' + m'') →L[ℝ] Euc m'' :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ v (Fin.natAdd m' j)
        map_add' := fun u v ↦ by ext j; simp
        map_smul' := fun c v ↦ by ext j; simp }
      1 fun v ↦ by
        rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        have hsq : ∑ j : Fin m'', ‖v (Fin.natAdd m' j)‖ ^ 2 ≤
            ∑ k : Fin (m' + m''), ‖v k‖ ^ 2 := by
          rw [Fin.sum_univ_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        simpa using hsq
  have h1 : π₁ (expectVec X P (pairConstraint Φ' Φ'')) = expectVec X P Φ' := by
    rw [expectVec_apply, expectVec_apply]
    simpa [π₁] using (π₁.integral_comp_comm hint).symm
  have h2 : π₂ (expectVec X P (pairConstraint Φ' Φ'')) = expectVec X P Φ'' := by
    rw [expectVec_apply, expectVec_apply]
    simpa [π₂] using (π₂.integral_comp_comm hint).symm
  refine ⟨fun h0 ↦ ⟨by rw [← h1, h0, map_zero], by rw [← h2, h0, map_zero]⟩, fun ⟨h0', h0''⟩ ↦ ?_⟩
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hi := congr_arg (fun v : Euc m' ↦ v i) h0'
    rw [← h1] at hi; simpa [π₁] using hi
  · have hj := congr_arg (fun v : Euc m'' ↦ v j) h0''
    rw [← h2] at hj; simpa [π₂] using hj

/-! ### Tight-constraint reduction and maximality (`main.tex:886–887`) -/

/-- Any proper loose constraint pair `(Φ', Φ'')` for `H` on a closed domain `X` contains a
non-empty properly constrained tight sub-hypothesis `H' = {P ∈ 𝒫_Φ | ⟨P, Φ⟩ = 0}` with proper
constraint `Φ = pairConstraint Φ' Φ''`. -/
theorem exists_tightConstraint_from_properLoose {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    let Φ := pairConstraint Φ' Φ''
    let H' : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
      {P ∈ probPhi X Φ | expectVec X P Φ = 0}
    H' ⊆ H ∧ IsProperConstraint X H' Φ ∧ IsProperlyConstrained X H' := by
  classical
  obtain ⟨-, hΦ'_cont, hΦ''_cont, h0_relint, hH_eq⟩ := isProperLooseConstraintPair_iff.mp hΦ
  let Φ := pairConstraint Φ' Φ''
  let H' : Set (Prob n) := {P ∈ probPhi X Φ | expectVec X P Φ = 0}
  have hΦ_cont : Continuous Φ := continuous_pairConstraint hΦ'_cont hΦ''_cont
  have hprob_eq := probPhi_pairConstraint (Φ'' := Φ'') hΦ'_cont.measurable
  have hH'_sub : H' ⊆ H := by
    intro P ⟨hPΦ, hPexp⟩
    rw [hH_eq]
    have hPpair : P ∈ probPhi X Φ' ∩ probPhi X Φ'' := hprob_eq ▸ hPΦ
    obtain ⟨hP', hP''⟩ := (expectVec_pairConstraint_eq_zero hΦ'_cont hΦ''_cont hPΦ).mp hPexp
    exact ⟨hPpair, hP', fun j ↦ by rw [hP'']; simp⟩
  have hH'_ne : H'.Nonempty := by
    obtain ⟨ι, _, z, w, hz_ran, _, hw_pos, hw_sum, hw_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull (intrinsicInterior_subset h0_relint)
    choose pt hpt using fun i : ι ↦ hz_ran (mem_range_self i)
    let μ : Measure (Euc n) :=
      ∑ i : ι, ENNReal.ofReal (w i) • (diracProb (pt i : Euc n) : Measure _)
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [show μ = ∑ i : ι, ENNReal.ofReal (w i) • (diracProb (pt i : Euc n) : Measure _)
        from rfl, finset_sum_measure_apply]
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw_pos i).le, hw_sum, ENNReal.ofReal_one]⟩
    let P₀ : Prob n := ⟨μ, hμ_prob⟩
    have hP₀_supp : (P₀ : Measure (Euc n)).support ⊆ X := by
      refine Measure.support_subset_of_isClosed hX ?_
      rw [mem_ae_iff]
      change μ Xᶜ = 0
      rw [show μ = ∑ i : ι, ENNReal.ofReal (w i) • (diracProb (pt i : Euc n) : Measure _)
        from rfl, finset_sum_measure_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [coe_diracProb, Measure.dirac_apply' _ hX.isOpen_compl.measurableSet, (pt i).2]
    have hsubP₀ : subMeasure X P₀ = ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (pt i) := by
      ext t ht
      rw [subMeasure_apply hX P₀ ht, show (P₀ : Measure (Euc n)) = μ from rfl,
        show μ = ∑ i : ι, ENNReal.ofReal (w i) • (diracProb (pt i : Euc n) : Measure _)
          from rfl, finset_sum_measure_apply, finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, smul_eq_mul, ← subMeasure_diracProb hX (pt i),
        subMeasure_apply hX _ ht]
    have hint_P₀ : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable Φ (ENNReal.ofReal (w i) • Measure.dirac (pt i)) := fun i _ ↦
      ((integrable_const (Φ (pt i))).congr (ae_eq_dirac Φ).symm).smul_measure
        ENNReal.ofReal_ne_top
    have hP₀_phi : P₀ ∈ probPhi X Φ := (mem_probPhi_iff_integrable hΦ_cont.measurable).mpr
      ⟨mem_probSpace_iff.mpr hP₀_supp, hsubP₀ ▸ integrable_finsetSum_measure.mpr hint_P₀⟩
    have hP₀_exp : expectVec X P₀ Φ = 0 := by
      rw [expectVec_apply, hsubP₀, integral_finsetSum_measure hint_P₀]
      simp only [integral_smul_measure, integral_dirac]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        dsimp [Φ]; rw [ENNReal.toReal_ofReal (hw_pos i).le, hpt i]).trans hw_eq
    exact ⟨P₀, ⟨hP₀_phi, hP₀_exp⟩⟩
  have hHyp' : IsHypothesis X H' :=
    isHypothesis_iff.mpr ⟨hH'_ne, fun P hP ↦ probPhi_subset_probSpace X Φ hP.1⟩
  have hCon' : IsConstraint X H' Φ := isConstraint_iff.mpr ⟨hHyp', hΦ_cont, rfl⟩
  have hProp' : IsProperConstraint X H' Φ := isProperConstraint_iff.mpr ⟨hCon', h0_relint⟩
  exact ⟨hH'_sub, hProp', isProperlyConstrained_iff.mpr ⟨m' + m'', Φ, hProp'⟩⟩

/-- For a proper loose constraint pair `(Φ', Φ'')` on a closed set `X`, every element of
`looseDualEClass Φ' Φ''` is a maximal e-variable for `H` (`main.tex:887`). -/
theorem looseDualEClass_subset_maxEVars {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    looseDualEClass Φ' Φ'' ⊆ maxEVars X H := by
  let H' : Set (Prob n) :=
    {P ∈ probPhi X (pairConstraint Φ' Φ'') | expectVec X P (pairConstraint Φ' Φ'') = 0}
  obtain ⟨hH'_sub, hProp', hH'_prop⟩ := exists_tightConstraint_from_properLoose hX hΦ
  have hCon' : IsConstraint X H' (pairConstraint Φ' Φ'') := (isProperConstraint_iff.mp hProp').1
  intro E hE
  have hE_eVar : E ∈ eVars X H := looseDualEClass_subset_eVars hX hΦ.isLooseConstraintPair hE
  obtain ⟨p, hp, rfl⟩ := mem_looseDualEClass_iff.mp hE
  obtain ⟨-, hnn⟩ := mem_looseLambda_iff.mp hp
  let v := pairVec p.1 p.2
  have hv_lam : v ∈ lambdaFull (pairConstraint Φ' Φ'') := mem_lambdaFull_iff.mpr fun x ↦ by
    have hx := hnn x
    rw [← dualEVar_pairConstraint, dualEVar_apply] at hx
    linarith
  have hdual_mem : looseDualEVar Φ' Φ'' p ∈ dualEClass X H' := by
    rw [← dualEVar_pairConstraint]
    exact mem_dualEClass_iff.mpr
      ⟨m' + m'', pairConstraint Φ' Φ'', hCon', mem_dualEClassOf_iff.mpr ⟨v, hv_lam, rfl⟩⟩
  have hmax' := isMaximalEVar_iff.mp (lemma_dualmax hX hH'_prop _ hdual_mem)
  refine mem_maxEVars_iff.mpr (isMaximalEVar_iff.mpr ⟨hE_eVar, ?_⟩)
  rintro ⟨E', hE', hlt⟩
  obtain ⟨hEm, hEnn, hEexp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE')
  exact hmax'.2 ⟨E', mem_eVars_iff.mpr (isEVariable_iff.mpr
    ⟨hEm, hEnn, fun P hPH' ↦ hEexp P (hH'_sub hPH')⟩), hlt⟩

/-- Inheritance of `IsProperLooseConstraintPair` along a matching set `S` of the auxiliary tight
hypothesis `H'` via a finite-dimensional linear-isometry representation `j ∘ Ψ = pairConstraint`. -/
theorem isProperLooseConstraintPair_restrict_of_isMatchingSet {n m' m'' d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'')
    {j : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m' + m''))}
    {Ψ : X → EuclideanSpace ℝ (Fin d)}
    (hjΨ : ∀ x : X, j (Ψ x) = pairConstraint Φ' Φ'' x)
    (hΨ_con : IsConstraint X
      {P ∈ probPhi X (pairConstraint Φ' Φ'') |
        expectVec X P (pairConstraint Φ' Φ'') = 0} Ψ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S) (hSX : S ⊆ X)
    (hSm : IsMatchingSet X
      {P ∈ probPhi X (pairConstraint Φ' Φ'') |
        expectVec X P (pairConstraint Φ' Φ'') = 0} S) :
    IsProperLooseConstraintPair S (restrictHyp H S)
      (restrictFun hSX Φ') (restrictFun hSX Φ'') := by
  let H' : Set (Prob n) :=
    {P ∈ probPhi X (pairConstraint Φ' Φ'') | expectVec X P (pairConstraint Φ' Φ'') = 0}
  obtain ⟨hH'_sub, -, hH'_prop⟩ := exists_tightConstraint_from_properLoose hX hΦ
  obtain ⟨-, hΦ'_cont, hΦ''_cont, -, hH_eq⟩ := isProperLooseConstraintPair_iff.mp hΦ
  have hH'S_prop : IsProperlyConstrained S (restrictHyp H' S) :=
    (lemma_comsupp hX hH'_prop hSm.isCompatibleSet).mp hSm
  have hΨS_con : IsConstraint S (restrictHyp H' S) (restrictFun hSX Ψ) :=
    ((lemma_Hsfic hX hΨ_con hS hSX).2 hSm.isCompatibleSet).2.1
  have hΨS_prop : IsProperConstraint S (restrictHyp H' S) (restrictFun hSX Ψ) :=
    ((lemma_finicovpro hS hH'S_prop.isFinitelyConstrained).2 hH'S_prop).1 _ hΨS_con
  have h0_PsiS : (0 : Euc d) ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range (restrictFun hSX Ψ))) :=
    (isProperConstraint_iff.mp hΨS_prop).2
  have hj_ran : j '' Set.range (restrictFun hSX Ψ) =
      Set.range (pairConstraint (restrictFun hSX Φ') (restrictFun hSX Φ'')) := by
    ext y; simp only [mem_image, mem_range]
    refine ⟨fun ⟨_, ⟨s, rfl⟩, hy⟩ ↦ ⟨s, ?_⟩,
      fun ⟨s, hy⟩ ↦ ⟨restrictFun hSX Ψ s, ⟨s, rfl⟩, ?_⟩⟩
    · rw [← hy, restrictFun_apply, hjΨ]; ext k
      refine Fin.addCases (fun i ↦ by simp) (fun l ↦ by simp) k
    · rw [← hy, restrictFun_apply, hjΨ]; ext k
      refine Fin.addCases (fun i ↦ by simp) (fun l ↦ by simp) k
  have hj_conv : j '' convexHull ℝ (Set.range (restrictFun hSX Ψ)) =
      convexHull ℝ (Set.range (pairConstraint (restrictFun hSX Φ')
        (restrictFun hSX Φ''))) := by
    have himg := j.toLinearMap.image_convexHull (Set.range (restrictFun hSX Ψ))
    rwa [LinearIsometry.coe_toLinearMap, hj_ran] at himg
  have h0_PhiS : (0 : Euc (m' + m'')) ∈ intrinsicInterior ℝ
      (convexHull ℝ (Set.range (pairConstraint (restrictFun hSX Φ')
        (restrictFun hSX Φ'')))) := by
    have himg_int :=
      j.toAffineIsometry.intrinsicInterior_image (convexHull ℝ (Set.range (restrictFun hSX Ψ)))
    rw [show (j.toAffineIsometry : Euc d → Euc (m' + m'')) = j from rfl, hj_conv] at himg_int
    rw [himg_int]
    exact ⟨0, h0_PsiS, map_zero j⟩
  have hHS_ne : (restrictHyp H S).Nonempty := by
    obtain ⟨P, hPH'⟩ := (isHypothesis_iff.mp hH'S_prop.isHypothesis).1
    obtain ⟨hPH'_, hPS⟩ := mem_restrictHyp_iff.mp hPH'
    exact ⟨P, mem_restrictHyp_iff.mpr ⟨hH'_sub hPH'_, hPS⟩⟩
  have hHS_hyp : IsHypothesis S (restrictHyp H S) :=
    isHypothesis_iff.mpr ⟨hHS_ne, fun _ hP ↦ mem_probSpace_iff.mpr (mem_restrictHyp_iff.mp hP).2⟩
  have hHS_eq : restrictHyp H S =
      {P ∈ probPhi S (restrictFun hSX Φ') ∩ probPhi S (restrictFun hSX Φ'') |
        expectVec S P (restrictFun hSX Φ') = 0 ∧
        ∀ l : Fin m'', 0 ≤ expectVec S P (restrictFun hSX Φ'') l} := by
    ext P
    rw [mem_restrictHyp_iff, ← mem_probSpace_iff, hH_eq]
    simp only [mem_ofPred_eq, mem_inter_iff]
    have hp1 := Set.ext_iff.mp (probPhi_inter_probSpace_eq hX hS hSX hΦ'_cont.measurable) P
    have hp2 := Set.ext_iff.mp (probPhi_inter_probSpace_eq hX hS hSX hΦ''_cont.measurable) P
    simp only [mem_inter_iff] at hp1 hp2
    refine ⟨fun ⟨⟨⟨hP1, hP2⟩, hE1, hE2⟩, hPS⟩ ↦ ?_,
      fun ⟨⟨hP1S, hP2S⟩, hE1, hE2⟩ ↦ ?_⟩
    · refine ⟨⟨hp1.mp ⟨hP1, hPS⟩, hp2.mp ⟨hP2, hPS⟩⟩, ?_, fun l ↦ ?_⟩
      · rwa [expectVec_restrictFun hX hS hSX hPS hΦ'_cont.measurable]
      · rw [expectVec_restrictFun hX hS hSX hPS hΦ''_cont.measurable]; exact hE2 l
    · obtain ⟨hP1, hPS⟩ := hp1.mpr hP1S
      obtain ⟨hP2, _⟩ := hp2.mpr hP2S
      refine ⟨⟨⟨hP1, hP2⟩, ?_, fun l ↦ ?_⟩, hPS⟩
      · rwa [← expectVec_restrictFun hX hS hSX hPS hΦ'_cont.measurable]
      · rw [← expectVec_restrictFun hX hS hSX hPS hΦ''_cont.measurable]; exact hE2 l
  exact isProperLooseConstraintPair_iff.mpr ⟨hHS_hyp,
    by rw [restrictFun_def]; exact hΦ'_cont.comp (continuous_subtype_val.subtype_mk _),
    by rw [restrictFun_def]; exact hΦ''_cont.comp (continuous_subtype_val.subtype_mk _),
    h0_PhiS, hHS_eq⟩

/-! ### Farkas closedness of projected dual cones and monotone exhaustion limits -/

private lemma sum_gen_proj_pairVec {m' m'' d : ℕ}
    (L : Euc (m' + m'') →ₗ[ℝ] Euc d) (c : (Fin m' × Bool) ⊕ Fin m'' → ℝ) :
    ∑ r : (Fin m' × Bool) ⊕ Fin m'', c r •
        (match r with
        | Sum.inl (i, true) => L (pairVec (EuclideanSpace.single i 1) 0)
        | Sum.inl (i, false) => L (pairVec (-(EuclideanSpace.single i 1)) 0)
        | Sum.inr j => L (pairVec 0 (EuclideanSpace.single j 1))) =
      L (pairVec
        (∑ i : Fin m', (c (Sum.inl (i, true)) - c (Sum.inl (i, false))) •
          EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin m'', c (Sum.inr j) • EuclideanSpace.single j (1 : ℝ))) := by
  let pairLM : Euc m' × Euc m'' →ₗ[ℝ] Euc (m' + m'') :=
    { toFun := fun p ↦ pairVec p.1 p.2
      map_add' := fun a b ↦ pairVec_add a.1 b.1 a.2 b.2
      map_smul' := fun r p ↦ pairVec_smul r p.1 p.2 }
  let F : Euc m' × Euc m'' →ₗ[ℝ] Euc d := L.comp pairLM
  have h1 : ∀ i : Fin m',
      c (Sum.inl (i, true)) • F (EuclideanSpace.single i 1, 0) +
        c (Sum.inl (i, false)) • F (-(EuclideanSpace.single i 1), 0) =
      F ((c (Sum.inl (i, true)) - c (Sum.inl (i, false))) •
        EuclideanSpace.single i (1 : ℝ), 0) := fun i ↦ by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext k <;> [simp [sub_eq_add_neg]; simp]; split_ifs <;> ring
  have h2 : ∀ j : Fin m'',
      c (Sum.inr j) • F (0, EuclideanSpace.single j (1 : ℝ)) =
      F (0, c (Sum.inr j) • EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    rw [← map_smul]; congr 1; simp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (∑ i : Fin m', (c (Sum.inl (i, true)) • F (EuclideanSpace.single i 1, 0) +
      c (Sum.inl (i, false)) • F (-(EuclideanSpace.single i 1), 0))) +
    ∑ j : Fin m'', c (Sum.inr j) • F (0, EuclideanSpace.single j (1 : ℝ)) = _
  simp_rw [h1, h2, ← map_sum]
  rw [← map_add]
  dsimp only [F, LinearMap.comp_apply, pairLM]
  congr 1; simp [Prod.fst_sum, Prod.snd_sum]

/-- The image under any linear map `L : ℝ^{m' + m''} →ₗ[ℝ] ℝ^d` of the half-space cone
`{(p₁, p₂) | ∀ j, 0 ≤ p₂ j}` is closed in `ℝ^d`, proved via `Matrix.farkas_homogeneous`. -/
theorem isClosed_proj_pairCone {m' m'' d : ℕ}
    (L : EuclideanSpace ℝ (Fin (m' + m'')) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsClosed {u : EuclideanSpace ℝ (Fin d) |
      ∃ (p₁ : EuclideanSpace ℝ (Fin m')) (p₂ : EuclideanSpace ℝ (Fin m'')),
        (∀ j : Fin m'', 0 ≤ p₂ j) ∧ L (pairVec p₁ p₂) = u} := by
  let KCone : Set (Euc d) :=
    {u | ∃ (p₁ : Euc m') (p₂ : Euc m''), (∀ j : Fin m'', 0 ≤ p₂ j) ∧ L (pairVec p₁ p₂) = u}
  let ι := (Fin m' × Bool) ⊕ Fin m''
  let gen : ι → Euc d := fun r ↦
    match r with
    | Sum.inl (i, true) => L (pairVec (EuclideanSpace.single i 1) 0)
    | Sum.inl (i, false) => L (pairVec (-(EuclideanSpace.single i 1)) 0)
    | Sum.inr j => L (pairVec 0 (EuclideanSpace.single j 1))
  let A : Matrix ι (Fin d) ℝ := Matrix.of fun r k ↦ gen r k
  have hKCone_iff : ∀ u : Euc d, u ∈ KCone ↔ ∃ c : ι → ℝ, 0 ≤ c ∧ Aᵀ *ᵥ c = fun k ↦ u k := by
    intro u
    refine ⟨?_, ?_⟩
    · rintro ⟨p₁, p₂, hp₂, rfl⟩
      let c : ι → ℝ := fun r ↦
        match r with
        | Sum.inl (i, true) => max (p₁ i) 0
        | Sum.inl (i, false) => max (-p₁ i) 0
        | Sum.inr j => p₂ j
      refine ⟨c, fun r ↦ ?_, ?_⟩
      · rcases r with ⟨i, b⟩ | j
        · cases b <;> exact le_max_right _ _
        · exact hp₂ j
      · have hp₁_rep : p₁ = ∑ i : Fin m',
            (c (Sum.inl (i, true)) - c (Sum.inl (i, false))) •
              EuclideanSpace.single i (1 : ℝ) := by
          ext k; rw [euc_sum_apply_ext]; simp [c]
        have hp₂_rep : p₂ = ∑ j : Fin m'', c (Sum.inr j) • EuclideanSpace.single j (1 : ℝ) := by
          ext k; rw [euc_sum_apply_ext]; simp [c]
        have hsum_gen : ∑ r : ι, c r • gen r = L (pairVec p₁ p₂) := by
          have hs := sum_gen_proj_pairVec L c
          rwa [← hp₁_rep, ← hp₂_rep] at hs
        ext k
        rw [← hsum_gen, euc_sum_apply_ext, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [A, mul_comm]
    · rintro ⟨c, hc_nn, hc_eq⟩
      let p₁ : Euc m' := ∑ i : Fin m',
        (c (Sum.inl (i, true)) - c (Sum.inl (i, false))) • EuclideanSpace.single i (1 : ℝ)
      let p₂ : Euc m'' := ∑ j : Fin m'', c (Sum.inr j) • EuclideanSpace.single j (1 : ℝ)
      refine ⟨p₁, p₂, fun j ↦ ?_, ?_⟩
      · rw [euc_sum_apply_ext]
        refine Finset.sum_nonneg fun r _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        refine mul_nonneg (hc_nn (Sum.inr r)) ?_
        simp only [PiLp.single_apply]
        split_ifs <;> norm_num
      · ext k
        have hk := congr_fun hc_eq k
        rw [Matrix.mulVec, dotProduct] at hk
        have hsum_k : (∑ r : ι, c r • gen r) k = u k := by
          rw [euc_sum_apply_ext]
          simpa [A, mul_comm] using hk
        rw [← hsum_k]
        dsimp only [gen, p₁, p₂]
        exact congr_arg (fun v : Euc d ↦ v k) (sum_gen_proj_pairVec L c).symm
  have heq : KCone = ⋂ (y : Fin d → ℝ) (_ : A *ᵥ y ≤ 0),
      {u : Euc d | (fun k ↦ u k) ⬝ᵥ y ≤ 0} := by
    ext u
    rw [hKCone_iff, Matrix.farkas_homogeneous]
    simp [mem_iInter]
  change IsClosed KCone
  rw [heq]
  refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
  have hset : {u : Euc d | (fun k ↦ u k) ⬝ᵥ y ≤ 0} =
      {u : Euc d | inner ℝ u (WithLp.toLp 2 y) ≤ 0} := by
    ext u; simp only [mem_ofPred_eq]; rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rw [hset]
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Sequential compactness limit extraction along a monotone exhaustion `A : ℕ → Set (Euc n)`
within a closed projected dual cone `KCone ∩ lambdaSet Ψ (A i)`. -/
theorem exists_limit_proj_lambdaSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Ψ : X → EuclideanSpace ℝ (Fin d))
    {KCone : Set (EuclideanSpace ℝ (Fin d))} (hKCone : IsClosed KCone)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hA_mono : Monotone A)
    (hA0_comp : IsCompact (KCone ∩ lambdaSet Ψ (A 0)))
    (E : X → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu_tp : ∀ i : ℕ, u i ∈ KCone ∩ lambdaSet Ψ (A i))
    (hu_maj : ∀ (i : ℕ) (x : X), (x : EuclideanSpace ℝ (Fin n)) ∈ A i →
      E x ≤ 1 - inner ℝ (u i) (Ψ x)) :
    ∃ u_star ∈ KCone ∩ lambdaSet Ψ (⋃ i : ℕ, A i),
      ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ ⋃ i : ℕ, A i →
        E x ≤ 1 - inner ℝ u_star (Ψ x) := by
  have htp_anti : ∀ {S₁ S₂ : Set (Euc n)}, S₁ ⊆ S₂ →
      KCone ∩ lambdaSet Ψ S₂ ⊆ KCone ∩ lambdaSet Ψ S₁ :=
    fun hS _ ⟨hk, hl⟩ ↦ ⟨hk, lambdaSet_anti Ψ hS hl⟩
  have htp_closed : ∀ S : Set (Euc n), IsClosed (KCone ∩ lambdaSet Ψ S) := fun S ↦
    hKCone.inter (lemma_LFclo Ψ S)
  have htp_intl : ∀ S : ℕ → Set (Euc n),
      (⋂ i : ℕ, KCone ∩ lambdaSet Ψ (S i)) = KCone ∩ lambdaSet Ψ (⋃ i : ℕ, S i) := fun S ↦ by
    ext w
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro hw; exact ⟨(hw 0).1, (lemma_intlbd Ψ S) ▸ mem_iInter.mpr fun i ↦ (hw i).2⟩
    · intro hw i; exact ⟨hw.1, (lemma_intlbd Ψ S ▸ hw.2 |> mem_iInter.mp) i⟩
  have hu_A0 : ∀ i, u i ∈ KCone ∩ lambdaSet Ψ (A 0) :=
    fun i ↦ htp_anti (hA_mono (Nat.zero_le i)) (hu_tp i)
  obtain ⟨u_star, _, φ, hφ_mono, hφ_tend⟩ := hA0_comp.tendsto_subseq hu_A0
  have hunion_eq : (⋃ j : ℕ, A (φ j)) = ⋃ i : ℕ, A i :=
    Subset.antisymm (iUnion_subset fun j ↦ subset_iUnion A (φ j))
      (iUnion_subset fun i ↦ Subset.trans (hA_mono (hφ_mono.id_le i))
        (subset_iUnion (fun j ↦ A (φ j)) i))
  have hu_inter : u_star ∈ ⋂ j : ℕ, KCone ∩ lambdaSet Ψ (A (φ j)) := by
    rw [mem_iInter]; intro j
    refine (htp_closed (A (φ j))).mem_of_tendsto hφ_tend ?_
    rw [eventually_atTop]
    exact ⟨j, fun k hjk ↦ htp_anti (hA_mono (hφ_mono.monotone hjk)) (hu_tp (φ k))⟩
  rw [htp_intl, hunion_eq] at hu_inter
  refine ⟨u_star, hu_inter, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  have htend_x : Tendsto (fun k ↦ 1 - inner ℝ (u (φ k)) (Ψ x)) atTop
      (𝓝 (1 - inner ℝ u_star (Ψ x))) :=
    tendsto_const_nhds.sub (hφ_tend.inner tendsto_const_nhds)
  refine (isClosed_Ici (a := E x)).mem_of_tendsto htend_x ?_
  rw [eventually_atTop]
  exact ⟨i, fun k hik ↦ hu_maj (φ k) x (hA_mono (le_trans hik (hφ_mono.id_le k)) hxi)⟩

end Papers.arxiv_2412_21125
