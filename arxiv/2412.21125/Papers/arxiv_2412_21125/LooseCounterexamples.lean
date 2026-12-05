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
public import Papers.arxiv_2412_21125.RestrictedTesting

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2412_21125.FiniteDomain
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.TestingGame
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Counterexamples and Boundary Remarks for Loosely Constrained Hypotheses

This module formalizes all four Section 9.2 remarks and errata theorems from Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`,
`main.tex:568–573, 887–889`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.21125».prop_loosely_nonproper_counterexample` (`main.tex:568–571, 887`)
- `Papers.«arxiv-2412.21125».looseLambda_unbounded_of_isProperLooseConstraintPair` (`main.tex:889`)
- `Papers.«arxiv-2412.21125».looseConstraint_nonempty_zero_not_mem_convexHull` (`main.tex:573`)
- `Papers.«arxiv-2412.21125».looseConstraint_nonrestrictable_example` (`main.tex:573`)

## Formalization Notes

- In `prop:loosely` (`main.tex:568–571, 887`), optimality of `looseDualEClass Φ' Φ''` requires
  `IsProperLooseConstraintPair X H Φ' Φ''`, not merely `IsProperlyLooselyConstrained X H` with
  an arbitrary loose constraint pair (`prop_loosely_nonproper_counterexample`).
- In the compactness step of `prop:loosely` (`main.tex:889`), `looseLambda Φ' Φ''` and
  `lambdaSet (pairConstraint Φ' Φ'') X` can remain unbounded and non-compact on a finite matching
  set when `pairConstraint Φ' Φ''` is non-minimal
  (`looseLambda_unbounded_of_isProperLooseConstraintPair`).
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

private def toEuc1 (r : ℝ) : Euc 1 := WithLp.toLp 2 fun _ ↦ r
private lemma toEuc1_apply (r : ℝ) : toEuc1 r 0 = r := rfl

private lemma continuous_toEuc1 : Continuous toEuc1 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

private lemma continuous_pairConstraint {n m' m'' : ℕ} {X : Set (Euc n)}
    {Φ' : X → Euc m'} {Φ'' : X → Euc m''} (hΦ' : Continuous Φ') (hΦ'' : Continuous Φ'') :
    Continuous (pairConstraint Φ' Φ'') := by
  rw [pairConstraint_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.addCases_left]; exact (PiLp.continuous_apply 2 _ i).comp hΦ'
  · simp only [Fin.addCases_right]; exact (PiLp.continuous_apply 2 _ j).comp hΦ''

private lemma expectVec_coord_eq_expectReal {n m : ℕ} {X : Set (Euc n)}
    {P : Prob n} {f : X → Euc m} (hf : Integrable f (subMeasure X P)) (k : Fin m) :
    expectVec X P f k = expectReal X P (fun x ↦ f x k) := by
  rw [expectVec_apply, expectReal_apply]
  have heq : (fun x : X ↦ f x k) =
      fun x : X ↦ (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) (f x) := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [heq, (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).integral_comp_comm hf]
  simp [EuclideanSpace.inner_single_left]

private lemma integrable_coord {n m : ℕ} {X : Set (Euc n)} {μ : Measure X} {f : X → Euc m}
    (hf : Integrable f μ) (k : Fin m) : Integrable (fun x : X ↦ f x k) μ :=
  ((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).integrable_comp hf).congr
    (ae_of_all _ fun x ↦ by simp [EuclideanSpace.inner_single_left])

private lemma diracProb_mem_probPhi {n m : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    (x : X) (f : X → Euc m) : diracProb x.1 ∈ probPhi X f := by
  refine mem_probPhi_iff.mpr ⟨diracProb_mem_probSpace x.2, ?_⟩
  rw [expectENN_apply, subMeasure_diracProb hX x, lintegral_dirac]
  exact ENNReal.ofReal_lt_top

private lemma expectVec_diracProb {n m : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    (x : X) (f : X → Euc m) : expectVec X (diracProb x.1) f = f x := by
  rw [expectVec_apply, subMeasure_diracProb hX x, integral_dirac]

private noncomputable def sumDiracMeasureX {ι : Type*} {n : ℕ} {X : Set (Euc n)}
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i, w i = 1) : ProbabilityMeasure X :=
  ⟨Measure.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (x i), ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum, hw_tsum, ENNReal.ofReal_one]⟩⟩

private noncomputable def sumDiracProb {ι : Type*} {n : ℕ} {X : Set (Euc n)}
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i, w i = 1) : Prob n :=
  liftProbMeasure (sumDiracMeasureX x w hw_nn hw_sum hw_tsum)

private lemma subMeasure_sumDiracProb {ι : Type*} {n : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i, w i = 1) :
    subMeasure X (sumDiracProb x w hw_nn hw_sum hw_tsum) =
      Measure.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (x i) :=
  subMeasure_liftProbMeasure hX _

private lemma sumDiracProb_mem_probPhi {ι : Type*} {n m : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i, w i = 1) (f : X → Euc m)
    (hfin : Summable fun i ↦ w i * l1Norm (f (x i))) :
    sumDiracProb x w hw_nn hw_sum hw_tsum ∈ probPhi X f := by
  refine mem_probPhi_iff.mpr ⟨liftProbMeasure_mem_probSpace hX _, ?_⟩
  rw [expectENN_apply, subMeasure_sumDiracProb hX, lintegral_sum_measure]
  have hterm : (fun i ↦ ∫⁻ z, ENNReal.ofReal (l1Norm (f z)) ∂
      (ENNReal.ofReal (w i) • Measure.dirac (x i))) =
      fun i ↦ ENNReal.ofReal (w i * l1Norm (f (x i))) := funext fun i ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (hw_nn i)]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw_nn i) (l1Norm_nonneg _)) hfin]
  exact ENNReal.ofReal_lt_top

private lemma expectVec_sumDiracProb {ι : Type*} {n m : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i, w i = 1) {f : X → Euc m} (hf : Measurable f)
    (hfin : Summable fun i ↦ w i * l1Norm (f (x i))) :
    expectVec X (sumDiracProb x w hw_nn hw_sum hw_tsum) f = ∑' i, w i • f (x i) := by
  have hint := ((mem_probPhi_iff_integrable hf).mp
    (sumDiracProb_mem_probPhi hX x w hw_nn hw_sum hw_tsum f hfin)).2
  rw [expectVec_apply, subMeasure_sumDiracProb hX,
    integral_sum_measure (subMeasure_sumDiracProb hX x w hw_nn hw_sum hw_tsum ▸ hint)]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn _)]

private lemma mem_support_sumDiracProb {ι : Type*} {n : ℕ} {X : Set (Euc n)}
    (x : ι → X) (w : ι → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (hw_tsum : ∑' j, w j = 1) {i : ι} (hi : 0 < w i) :
    (x i).1 ∈ ((sumDiracProb x w hw_nn hw_sum hw_tsum : Prob n) : Measure (Euc n)).support := by
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
  refine (ENNReal.ofReal_pos.mpr hi).trans_le (le_trans ?_ (measure_mono hOU))
  dsimp only [sumDiracProb]
  rw [coe_liftProbMeasure, Measure.map_apply measurable_subtype_coe hOo.measurableSet]
  change _ ≤ (Measure.sum fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j)) (Subtype.val ⁻¹' O)
  rw [Measure.sum_apply _ (hOo.measurableSet.preimage measurable_subtype_coe)]
  simpa [Measure.dirac_apply_of_mem (mem_preimage.mpr hxO)] using
    le_tsum (fun j ↦ (ENNReal.ofReal (w j) • Measure.dirac (x j)) (Subtype.val ⁻¹' O)) i

private lemma not_isBounded_of_norm_ge {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (f : ℝ → E) (hf : ∀ t, f t ∈ S) (hnorm : ∀ t, |t| ≤ ‖f t‖) : ¬ Bornology.IsBounded S := by
  intro hb; obtain ⟨R, hR⟩ := hb.exists_norm_le
  have := hR _ (hf (max R 0 + 1)); have := hnorm (max R 0 + 1)
  linarith [le_abs_self (max R 0 + 1), le_max_left R 0, le_max_right R 0]

private def threePtSet : Set (Euc 1) := {toEuc1 (-1), toEuc1 0, toEuc1 1}
private def threePtMap : Fin 3 → threePtSet :=
  ![⟨toEuc1 (-1), by simp [threePtSet]⟩, ⟨toEuc1 0, by simp [threePtSet]⟩,
    ⟨toEuc1 1, by simp [threePtSet]⟩]
private lemma finite_threePtSet : threePtSet.Finite := ((Set.finite_singleton _).insert _).insert _

private lemma not_mem_relint_of_inner_nonneg_pos {n d : ℕ} {X : Set (Euc n)} {Ψ : X → Euc d}
    (h0 : (0 : Euc d) ∈ intrinsicInterior ℝ (convexHull ℝ (range Ψ)))
    (v : Euc d) (hnn : ∀ x, 0 ≤ inner ℝ v (Ψ x)) {x₀ : X} (hne : inner ℝ v (Ψ x₀) ≠ 0) :
    False := by
  let g : Euc d →ᵃ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.toAffineMap
  have hg_nn : ∀ y ∈ convexHull ℝ (range Ψ), 0 ≤ g y :=
    convexHull_min (t := g ⁻¹' Ici 0)
      (by rintro _ ⟨x, rfl⟩; exact hnn x) ((convex_Ici 0).affine_preimage g)
  exact hne <| TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn h0
    (by change inner ℝ v (0 : Euc d) = 0; simp) (subset_convexHull ℝ _ (mem_range_self x₀))

/-! ### Theorem 1: Non-proper loose constraint pair counterexample to `prop:loosely` -/

/-- Counterexample showing that `IsProperlyLooselyConstrained X H` together with an arbitrary
loose constraint pair `IsLooseConstraintPair X H Φ' Φ''` (the literal phrasing of `prop:loosely`
in `main.tex:568–571`) implies neither `IsProperLooseConstraintPair X H Φ' Φ''` nor
`IsOptimalEClass X H (looseDualEClass Φ' Φ'')` (`main.tex:887`). -/
theorem prop_loosely_nonproper_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))))
      (Φ' Φ'' : X → EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ Finite X ∧ IsProperlyLooselyConstrained X H ∧
      IsLooseConstraintPair X H Φ' Φ'' ∧ ¬ IsProperLooseConstraintPair X H Φ' Φ'' ∧
      ¬ IsOptimalEClass X H (looseDualEClass Φ' Φ'') := by
  classical
  let X := threePtSet
  have hX : IsClosed X := finite_threePtSet.isClosed
  have _ : Finite X := finite_threePtSet.to_subtype
  let Φ' : X → Euc 1 := fun x ↦ toEuc1 (x.1 0)
  let Φ'' : X → Euc 1 := fun x ↦ toEuc1 ((x.1 0) ^ 2)
  let H : Set (Prob 1) := {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
    expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j}
  have hH_eq : H = {P ∈ probSpace X | expectVec X P Φ' = 0} := by
    ext P; simp only [H, mem_ofPred_eq]
    rw [probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'', inter_self]
    refine ⟨fun ⟨hPX, hP', _⟩ ↦ ⟨hPX, hP'⟩, fun ⟨hPX, hP'⟩ ↦ ⟨hPX, hP', fun j ↦ ?_⟩⟩
    fin_cases j
    have _ : IsFiniteMeasure (subMeasure X P) :=
      ⟨by rw [subMeasure_apply hX P MeasurableSet.univ]; exact measure_lt_top _ _⟩
    rw [expectVec_coord_eq_expectReal Integrable.of_finite, expectReal_apply]
    exact integral_nonneg fun x ↦ sq_nonneg (x.1 0)
  let P₀ : Prob 1 := diracProb (threePtMap 1).1
  have hP₀H : P₀ ∈ H := by
    rw [hH_eq]; refine ⟨diracProb_mem_probSpace (threePtMap 1).2, ?_⟩
    rw [expectVec_diracProb hX (threePtMap 1) Φ']; ext i; fin_cases i; simp [Φ', threePtMap, toEuc1]
  have hHyp : IsHypothesis X H := isHypothesis_iff.mpr ⟨⟨P₀, hP₀H⟩, fun _ hPH ↦ (hH_eq ▸ hPH).1⟩
  let Φ₁' : X → Euc 1 := Φ'
  let Φ₁'' : X → Euc 0 := fun _ ↦ 0
  have hH_eq₁ : H = {P ∈ probPhi X Φ₁' ∩ probPhi X Φ₁'' |
      expectVec X P Φ₁' = 0 ∧ ∀ j : Fin 0, 0 ≤ expectVec X P Φ₁'' j} := by
    rw [hH_eq]; ext P
    simp [probPhi_eq_probSpace_of_finite hX Φ₁', probPhi_eq_probSpace_of_finite hX Φ₁'', Φ₁']
  have h0_int₁ : (0 : Euc (1 + 0)) ∈
      interior (convexHull ℝ (range (pairConstraint Φ₁' Φ₁''))) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu0 : |u (Fin.castAdd 0 0)| < 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (Fin.castAdd 0 0)).trans_lt hu
    rw [abs_lt] at hu0
    let u₀ := u (Fin.castAdd 0 0); let α := (1 - u₀) / 2; let β := (1 + u₀) / 2
    have hcomb : α • pairConstraint Φ₁' Φ₁'' (threePtMap 0) +
        β • pairConstraint Φ₁' Φ₁'' (threePtMap 2) = u := by
      ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairConstraint_castAdd]
      fin_cases i; simp only [Φ₁', Φ', threePtMap, toEuc1]; dsimp [α, β, u₀]; ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self _))
      (subset_convexHull ℝ _ (mem_range_self _))
      (by dsimp [α]; linarith) (by dsimp [β]; linarith) (by dsimp [α, β]; ring)
  have hPropLoosely : IsProperlyLooselyConstrained X H :=
    isProperlyLooselyConstrained_iff.mpr ⟨1, 0, Φ₁', Φ₁'',
      isProperLooseConstraintPair_iff.mpr ⟨hHyp, continuous_of_discreteTopology,
        continuous_const, interior_subset_intrinsicInterior h0_int₁, hH_eq₁⟩⟩
  have h0_hull : (0 : Euc (1 + 1)) ∈ convexHull ℝ (range (pairConstraint Φ' Φ'')) := by
    refine subset_convexHull ℝ _ ⟨threePtMap 1, ?_⟩
    ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;>
      [rw [pairConstraint_castAdd]; rw [pairConstraint_natAdd]] <;>
      simp [Φ', Φ'', threePtMap, toEuc1]
  have hLoosePair : IsLooseConstraintPair X H Φ' Φ'' :=
    isLooseConstraintPair_iff.mpr ⟨hHyp, continuous_of_discreteTopology,
      continuous_of_discreteTopology, h0_hull, rfl⟩
  have hNotProper : ¬ IsProperLooseConstraintPair X H Φ' Φ'' := fun hprop ↦ by
    obtain ⟨_, _, _, h0_relint, _⟩ := isProperLooseConstraintPair_iff.mp hprop
    refine not_mem_relint_of_inner_nonneg_pos h0_relint
      (EuclideanSpace.single (Fin.natAdd 1 0) (1 : ℝ)) (fun x ↦ ?_) (x₀ := threePtMap 2) ?_
    · rw [EuclideanSpace.inner_single_left, pairConstraint_natAdd]
      simpa [Φ'', toEuc1] using sq_nonneg (x.1 0)
    · rw [EuclideanSpace.inner_single_left, pairConstraint_natAdd]
      norm_num [Φ'', threePtMap, toEuc1]
  have hNotOpt : ¬ IsOptimalEClass X H (looseDualEClass Φ' Φ'') := fun hopt ↦ by
    let p : Euc 1 × Euc 1 := (0, toEuc1 1)
    have hp_mem : p ∈ looseLambda Φ' Φ'' :=
      mem_looseLambda_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [p, toEuc1], fun x ↦ by
        rw [looseDualEVar_apply]
        have hsq : (x.1 0) ^ 2 ≤ 1 := by rcases x.2 with h | h | h <;> rw [h] <;> simp [toEuc1]
        simp only [p, inner_zero_left, sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
          RCLike.inner_apply, starRingEnd_apply, star_trivial, Φ'', toEuc1_apply]; linarith⟩
    have hle : looseDualEVar Φ' Φ'' p ≤ fun _ : X ↦ 1 := fun x ↦ by
      simp [looseDualEVar_apply, p, PiLp.inner_apply, Φ'', toEuc1_apply, sq_nonneg]
    have hlt_pt : looseDualEVar Φ' Φ'' p (threePtMap 2) < 1 := by
      simp only [looseDualEVar_apply, p, inner_zero_left, sub_zero, PiLp.inner_apply,
        Fin.sum_univ_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      norm_num [Φ'', threePtMap, toEuc1]
    exact (isMaximalEVar_iff.mp (mem_maxEVars_iff.mp
      (lemma_maxopt_unique hopt ▸ mem_looseDualEClass_iff.mpr ⟨p, hp_mem, rfl⟩))).2
      ⟨fun _ ↦ 1, const_one_mem_eVars hX (isHypothesis_iff.mp hHyp).2,
        lt_of_le_of_ne hle fun h ↦ hlt_pt.ne (congr_fun h (threePtMap 2))⟩
  exact ⟨X, H, Φ', Φ'', hX, inferInstance, hPropLoosely, hLoosePair, hNotProper, hNotOpt⟩

/-! ### Theorem 2: Unboundedness of `looseLambda` under non-minimal pairs -/

/-- When `pairConstraint Φ' Φ''` is non-minimal, `IsProperLooseConstraintPair X H Φ' Φ''` can
hold on a finite closed matching set `X` while `looseLambda Φ' Φ''` and
`lambdaSet (pairConstraint Φ' Φ'') X` remain unbounded and non-compact (`main.tex:889`). -/
theorem looseLambda_unbounded_of_isProperLooseConstraintPair :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))))
      (Φ' : X → EuclideanSpace ℝ (Fin 2)) (Φ'' : X → EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ Finite X ∧ IsMatchingSet X H X ∧
      IsProperLooseConstraintPair X H Φ' Φ'' ∧
      (0 : EuclideanSpace ℝ (Fin (2 + 1))) ∉
        interior (convexHull ℝ (Set.range (pairConstraint Φ' Φ''))) ∧
      ¬ Bornology.IsBounded (looseLambda Φ' Φ'') ∧ ¬ IsCompact (looseLambda Φ' Φ'') ∧
      ¬ Bornology.IsBounded (lambdaSet (pairConstraint Φ' Φ'') X) ∧
      ¬ IsCompact (lambdaSet (pairConstraint Φ' Φ'') X) := by
  classical
  let X := threePtSet
  have hX : IsClosed X := finite_threePtSet.isClosed
  have _ : Finite X := finite_threePtSet.to_subtype
  let Φ' : X → Euc 2 := fun x ↦ WithLp.toLp 2 ![x.1 0, x.1 0]
  let Φ'' : X → Euc 1 := fun x ↦ toEuc1 ((x.1 0) ^ 2 - 1 / 2)
  let H : Set (Prob 1) := {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
    expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j}
  have hH_eq : H = {P ∈ probSpace X |
      expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j} := by
    dsimp only [H]
    rw [probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'', inter_self]
  let w₀ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hw₀_nn : ∀ i : Fin 3, 0 ≤ w₀ i := fun i ↦ by fin_cases i <;> norm_num [w₀]
  have hw₀_tsum : ∑' i : Fin 3, w₀ i = 1 := by
    rw [tsum_fintype, Fin.sum_univ_three]; norm_num [w₀]
  let P₀ : Prob 1 := sumDiracProb threePtMap w₀ hw₀_nn Summable.of_finite hw₀_tsum
  have hP₀_X : P₀ ∈ probSpace X := liftProbMeasure_mem_probSpace hX _
  have hP₀H : P₀ ∈ H := by
    rw [hH_eq]; refine ⟨hP₀_X, ?_, fun j ↦ ?_⟩
    · rw [expectVec_sumDiracProb hX _ _ _ _ _ Measurable.of_discrete Summable.of_finite,
        tsum_fintype, Fin.sum_univ_three]
      ext k; fin_cases k <;> simp [w₀, threePtMap, Φ', toEuc1]
    · fin_cases j
      rw [expectVec_sumDiracProb hX _ _ _ _ _ Measurable.of_discrete Summable.of_finite,
        tsum_fintype, Fin.sum_univ_three]
      simp [w₀, threePtMap, Φ'', toEuc1]; norm_num
  have hP₀_supp : (P₀ : Measure (Euc 1)).support = X :=
    Subset.antisymm (mem_probSpace_iff.mp hP₀_X) fun z hz ↦ by
      have hs : ∀ i : Fin 3, (threePtMap i).1 ∈ (P₀ : Measure (Euc 1)).support := fun i ↦
        mem_support_sumDiracProb _ _ hw₀_nn Summable.of_finite hw₀_tsum
          (by fin_cases i <;> norm_num [w₀])
      rcases hz with rfl | rfl | rfl <;> [exact hs 0; exact hs 1; exact hs 2]
  have hMatch : IsMatchingSet X H X := isMatchingSet_iff.mpr ⟨hX, Subset.rfl, P₀, hP₀H, hP₀_supp⟩
  have hHyp : IsHypothesis X H := isHypothesis_iff.mpr ⟨⟨P₀, hP₀H⟩, fun _ hPH ↦ (hH_eq ▸ hPH).1⟩
  let Ψ := pairConstraint Φ' Φ''
  let C : Set (Euc (2 + 1)) := convexHull ℝ (range Ψ)
  have haff_sub : ∀ y ∈ affineSpan ℝ C, y (Fin.castAdd 1 0) = y (Fin.castAdd 1 1) := by
    let K : Submodule ℝ (Euc (2 + 1)) :=
      { carrier := {y | y (Fin.castAdd 1 0) = y (Fin.castAdd 1 1)}
        zero_mem' := rfl
        add_mem' := fun ha hb ↦ by simp only [mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; linarith
        smul_mem' := fun c _ ha ↦ by
          simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; rw [ha] }
    have hle : affineSpan ℝ C ≤ K.toAffineSubspace := by
      rw [affineSpan_convexHull, affineSpan_le]; rintro _ ⟨x, rfl⟩
      change Ψ x (Fin.castAdd 1 0) = Ψ x (Fin.castAdd 1 1)
      dsimp only [Ψ]; rw [pairConstraint_castAdd, pairConstraint_castAdd]; simp [Φ']
    exact fun y hy ↦ hle hy
  have hball_C : ∀ u : Euc (2 + 1), ‖u‖ < 1 / 4 → u (Fin.castAdd 1 0) = u (Fin.castAdd 1 1) →
      u ∈ C := fun u hu hu_eq ↦ by
    have hu0 : |u (Fin.castAdd 1 0)| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (Fin.castAdd 1 0)).trans_lt hu
    have hu2 : |u (Fin.natAdd 2 0)| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (Fin.natAdd 2 0)).trans_lt hu
    rw [abs_lt] at hu0 hu2
    let u₀ := u (Fin.castAdd 1 0); let u₂ := u (Fin.natAdd 2 0)
    let w : Fin 3 → ℝ := ![1 / 4 - u₀ / 2 + u₂ / 2, 1 / 2 - u₂, 1 / 4 + u₀ / 2 + u₂ / 2]
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> linarith [hu0.1, hu0.2, hu2.1, hu2.2]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; dsimp [w]; ring
    have hcm : (Finset.univ : Finset (Fin 3)).centerMass w (fun i ↦ Ψ (threePtMap i)) = u := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul, Fin.sum_univ_three]
      ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Ψ, pairConstraint_castAdd]
        fin_cases i
        · simp [Φ', threePtMap, toEuc1, w, u₀]; ring
        · change _ = u (Fin.castAdd 1 1); rw [← hu_eq]; simp [Φ', threePtMap, toEuc1, w, u₀]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Ψ, pairConstraint_natAdd]
        fin_cases j; simp [Φ'', threePtMap, toEuc1, w, u₂]; ring
    rw [← hcm]
    exact (convex_convexHull ℝ _).centerMass_mem (fun i _ ↦ hw_nn i) (hw_sum.symm ▸ zero_lt_one)
      fun i _ ↦ subset_convexHull ℝ _ (mem_range_self _)
  have h0_relint : (0 : Euc (2 + 1)) ∈ intrinsicInterior ℝ C := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ C (hball_C 0 (by norm_num) rfl),
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
        fun u hu hu_aff ↦ hball_C u (by simpa [Metric.mem_ball, dist_zero_right] using hu)
          (haff_sub u hu_aff)⟩
  have hPropPair : IsProperLooseConstraintPair X H Φ' Φ'' :=
    isProperLooseConstraintPair_iff.mpr
      ⟨hHyp, continuous_of_discreteTopology, continuous_of_discreteTopology, h0_relint, rfl⟩
  have hNotInt : (0 : Euc (2 + 1)) ∉ interior C := fun h0_int ↦ by
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    let u : Euc (2 + 1) := (ε / 2) • EuclideanSpace.single (Fin.castAdd 1 0) (1 : ℝ)
    have hu_norm : ‖u‖ = ε / 2 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
        abs_of_pos (half_pos hε_pos)]
    have heq := haff_sub u (subset_affineSpan ℝ C
      (hball <| by rw [Metric.mem_ball, dist_zero_right, hu_norm]; linarith))
    simp [u] at heq; linarith
  let p_ray : ℝ → Euc 2 × Euc 1 := fun t ↦ (WithLp.toLp 2 ![t, -t], 0)
  have hNotBdd_loose : ¬ Bornology.IsBounded (looseLambda Φ' Φ'') :=
    not_isBounded_of_norm_ge p_ray (fun t ↦ mem_looseLambda_iff.mpr
      ⟨fun j ↦ by fin_cases j; simp [p_ray], fun x ↦ by
        rw [looseDualEVar_apply, PiLp.inner_apply, inner_zero_left, sub_zero]
        simp [p_ray, Φ', Fin.sum_univ_two]⟩)
      fun t ↦ le_trans
        (by simpa [Real.norm_eq_abs, p_ray] using PiLp.norm_apply_le (p_ray t).1 0)
        (le_max_left _ _)
  let q_ray : ℝ → Euc (2 + 1) := fun t ↦
    t • (EuclideanSpace.single (Fin.castAdd 1 0) 1 - EuclideanSpace.single (Fin.castAdd 1 1) 1)
  have hNotBdd_lam : ¬ Bornology.IsBounded (lambdaSet Ψ X) :=
    not_isBounded_of_norm_ge q_ray (fun t ↦ mem_lambdaSet_iff.mpr fun x _ ↦ by
        rw [show inner ℝ (q_ray t) (Ψ x) = t * (Ψ x (Fin.castAdd 1 0) - Ψ x (Fin.castAdd 1 1)) by
          simp [q_ray, inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left]]
        dsimp only [Ψ]; rw [pairConstraint_castAdd, pairConstraint_castAdd]; simp [Φ'])
      fun t ↦ by
        simpa [Real.norm_eq_abs, q_ray] using PiLp.norm_apply_le (q_ray t) (Fin.castAdd 1 0)
  exact ⟨X, H, Φ', Φ'', hX, inferInstance, hMatch, hPropPair, hNotInt, hNotBdd_loose,
    fun hc ↦ hNotBdd_loose hc.isBounded, hNotBdd_lam, fun hc ↦ hNotBdd_lam hc.isBounded⟩

/-! ### Theorem 3: Non-empty loose-constraint set with `0 ∉ conv((Φ', Φ'')(X))` -/

/-- The inequality-constraint set `{P ∈ 𝒫_{Φ'} ∩ 𝒫_{Φ''} | ⟨P, Φ'⟩ = 0 ∧ ⟨P, Φ''⟩ ≥ 0}` can
be non-empty (hence a valid hypothesis) even when `0 ∉ conv((Φ', Φ'')(X))` (`main.tex:573`). -/
theorem looseConstraint_nonempty_zero_not_mem_convexHull :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))))
      (Φ' : X → EuclideanSpace ℝ (Fin 0)) (Φ'' : X → EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ Continuous Φ' ∧ Continuous Φ'' ∧
      H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
        expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j} ∧
      IsHypothesis X H ∧
      (0 : EuclideanSpace ℝ (Fin (0 + 1))) ∉
        convexHull ℝ (Set.range (pairConstraint Φ' Φ'')) := by
  let X : Set (Euc 1) := {(0 : Euc 1)}
  have hX : IsClosed X := isClosed_singleton
  let Φ' : X → Euc 0 := fun _ ↦ 0
  let Φ'' : X → Euc 1 := fun _ ↦ toEuc1 1
  let H : Set (Prob 1) := {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
    expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j}
  let x₀ : X := ⟨0, mem_singleton 0⟩
  have hP₀H : diracProb x₀.1 ∈ H := by
    refine ⟨⟨diracProb_mem_probPhi hX x₀ Φ', diracProb_mem_probPhi hX x₀ Φ''⟩,
      Subsingleton.elim _ _, fun j ↦ ?_⟩
    fin_cases j; rw [expectVec_diracProb hX x₀ Φ'']; simp [Φ'', toEuc1]
  have hHyp : IsHypothesis X H := isHypothesis_iff.mpr
    ⟨⟨diracProb x₀.1, hP₀H⟩, fun _ hPH ↦ probPhi_subset_probSpace X Φ' hPH.1.1⟩
  have h0_not : (0 : Euc (0 + 1)) ∉ convexHull ℝ (range (pairConstraint Φ' Φ'')) := by
    intro hmem
    have hsub : convexHull ℝ (range (pairConstraint Φ' Φ'')) ⊆
        {y : Euc (0 + 1) | y (Fin.natAdd 0 0) = 1} := by
      refine convexHull_min ?_ fun a ha b hb α β _ _ hab ↦ ?_
      · rintro _ ⟨x, rfl⟩; rw [mem_ofPred_eq, pairConstraint_natAdd]; simp [Φ'', toEuc1]
      · change α * a (Fin.natAdd 0 0) + β * b (Fin.natAdd 0 0) = 1; rw [ha, hb]; linarith
    have h0_eq := hsub hmem; simp at h0_eq
  exact ⟨X, H, Φ', Φ'', hX, continuous_const, continuous_const, rfl, hHyp, h0_not⟩

/-! ### Theorem 4: Non-restrictable loosely constrained hypothesis on `ℝ¹` -/

private lemma mem_probPhi_pairConstraint_iff {n m' m'' : ℕ} {X : Set (Euc n)}
    {Ψ' : X → Euc m'} {Ψ'' : X → Euc m''} (hΨ' : Continuous Ψ') {P : Prob n} :
    P ∈ probPhi X (pairConstraint Ψ' Ψ'') ↔ P ∈ probPhi X Ψ' ∧ P ∈ probPhi X Ψ'' := by
  simp only [mem_probPhi_iff]
  have h1_eq : (fun x : X ↦ ENNReal.ofReal (∑ i : Fin m', |Ψ' x i|)) =
      fun x : X ↦ ENNReal.ofReal (l1Norm (Ψ' x)) := by ext x; rw [l1Norm_apply]
  have h1 : Measurable (fun x : X ↦ ENNReal.ofReal (∑ i : Fin m', |Ψ' x i|)) :=
    h1_eq ▸ (ENNReal.continuous_ofReal.comp ((continuous_l1Norm (m := m')).comp hΨ')).measurable
  have heq : expectENN X P (fun x ↦ l1Norm (pairConstraint Ψ' Ψ'' x)) =
      expectENN X P (fun x ↦ l1Norm (Ψ' x)) + expectENN X P (fun x ↦ l1Norm (Ψ'' x)) := by
    simp only [expectENN_apply, l1Norm_apply, Fin.sum_univ_add, pairConstraint_castAdd,
      pairConstraint_natAdd]
    rw [show (fun x : X ↦ ENNReal.ofReal (∑ i, |Ψ' x i| + ∑ j, |Ψ'' x j|)) =
        (fun x ↦ ENNReal.ofReal (∑ i, |Ψ' x i|) + ENNReal.ofReal (∑ j, |Ψ'' x j|)) by
      ext x; exact ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact lintegral_add_left h1 _
  rw [heq, ENNReal.add_lt_top]; tauto

private lemma expectVec_pairConstraint_eq_zero_iff {n m' m'' : ℕ} {X : Set (Euc n)}
    {Ψ' : X → Euc m'} {Ψ'' : X → Euc m''} (hΨ' : Continuous Ψ') (hΨ'' : Continuous Ψ'')
    {P : Prob n} (hP : P ∈ probPhi X (pairConstraint Ψ' Ψ'')) :
    expectVec X P (pairConstraint Ψ' Ψ'') = 0 ↔
      expectVec X P Ψ' = 0 ∧ expectVec X P Ψ'' = 0 := by
  have hP12 := (mem_probPhi_pairConstraint_iff hΨ').mp hP
  have hintΨ := ((mem_probPhi_iff_integrable
    (continuous_pairConstraint hΨ' hΨ'').measurable).mp hP).2
  have hint' := ((mem_probPhi_iff_integrable hΨ'.measurable).mp hP12.1).2
  have hint'' := ((mem_probPhi_iff_integrable hΨ''.measurable).mp hP12.2).2
  have hcast : ∀ i : Fin m',
      expectVec X P (pairConstraint Ψ' Ψ'') (Fin.castAdd m'' i) = expectVec X P Ψ' i := fun i ↦ by
    rw [expectVec_coord_eq_expectReal hintΨ, expectVec_coord_eq_expectReal hint']
    simp only [pairConstraint_castAdd]
  have hnat : ∀ j : Fin m'',
      expectVec X P (pairConstraint Ψ' Ψ'') (Fin.natAdd m' j) = expectVec X P Ψ'' j := fun j ↦ by
    rw [expectVec_coord_eq_expectReal hintΨ, expectVec_coord_eq_expectReal hint'']
    simp only [pairConstraint_natAdd]
  refine ⟨fun h0 ↦ ⟨PiLp.ext fun i ↦ by rw [← hcast i, h0]; rfl,
    PiLp.ext fun j ↦ by rw [← hnat j, h0]; rfl⟩,
    fun ⟨h1, h2⟩ ↦ PiLp.ext fun k ↦ ?_⟩
  cases k using Fin.addCases with
  | left i => rw [hcast i, h1]; rfl
  | right j => rw [hnat j, h2]; rfl

/-- Counterexample from Section 9.2 (`main.tex:573`) showing that `lemma:X0` does not extend to
loosely constrained hypotheses: on `X = ℝ¹` with tight constraint `Φ'(x) = 1 - x` and slack
constraint `Φ''(x) = x² - 1`, `H` is loosely constrained and satisfies `supportUnion H = X` (so
no proper closed subset of `X` supports `H`), yet `H` is not properly loosely constrained. -/
theorem looseConstraint_nonrestrictable_example :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))))
      (Φ' Φ'' : X → EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ IsLooseConstraintPair X H Φ' Φ'' ∧ IsLooselyConstrained X H ∧
      supportUnion H = X ∧ (∀ S ⊆ X, H ⊆ probSpace S → S = X) ∧
      ¬ IsProperLooseConstraintPair X H Φ' Φ'' ∧ ¬ IsProperlyLooselyConstrained X H := by
  classical
  let X : Set (Euc 1) := Set.univ
  have hX : IsClosed X := isClosed_univ
  let pt : ℝ → X := fun r ↦ ⟨toEuc1 r, mem_univ _⟩
  have hpt_val : ∀ x : X, pt (x.1 0) = x := fun x ↦
    Subtype.ext (PiLp.ext fun i ↦ by fin_cases i; rfl)
  let Φ' : X → Euc 1 := fun x ↦ toEuc1 (1 - x.1 0)
  let Φ'' : X → Euc 1 := fun x ↦ toEuc1 ((x.1 0) ^ 2 - 1)
  let H : Set (Prob 1) := {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
    expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j}
  have hΦ'_cont : Continuous Φ' := continuous_toEuc1.comp
    (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
  have hΦ''_cont : Continuous Φ'' := continuous_toEuc1.comp
    ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2).sub continuous_const)
  have hDirac1_H : diracProb (pt 1).1 ∈ H := by
    refine ⟨⟨diracProb_mem_probPhi hX (pt 1) Φ', diracProb_mem_probPhi hX (pt 1) Φ''⟩, ?_,
      fun j ↦ ?_⟩
    · rw [expectVec_diracProb hX (pt 1) Φ']; ext i; fin_cases i; simp [Φ', pt, toEuc1]
    · fin_cases j; rw [expectVec_diracProb hX (pt 1) Φ'']; simp [Φ'', pt, toEuc1]
  have hHyp : IsHypothesis X H := isHypothesis_iff.mpr
    ⟨⟨diracProb (pt 1).1, hDirac1_H⟩, fun _ hPH ↦ probPhi_subset_probSpace X Φ' hPH.1.1⟩
  have h0_hull : (0 : Euc (1 + 1)) ∈ convexHull ℝ (range (pairConstraint Φ' Φ'')) := by
    refine subset_convexHull ℝ _ ⟨pt 1, ?_⟩
    ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;>
      [rw [pairConstraint_castAdd]; rw [pairConstraint_natAdd]] <;>
      simp [Φ', Φ'', pt, toEuc1]
  have hLoose : IsLooseConstraintPair X H Φ' Φ'' :=
    isLooseConstraintPair_iff.mpr ⟨hHyp, hΦ'_cont, hΦ''_cont, h0_hull, rfl⟩
  have twoPtH : ∀ x y : ℝ, x < 1 → 1 < y →
      ∃ P ∈ H, (pt x).1 ∈ (P : Measure (Euc 1)).support ∧
        (pt y).1 ∈ (P : Measure (Euc 1)).support ∧
        ∀ {d : ℕ} (f : X → Euc d), Continuous f →
          expectVec X P f = ((y - 1) / (y - x)) • f (pt x) + ((1 - x) / (y - x)) • f (pt y) := by
    intro x y hx hy
    have hden : 0 < y - x := by linarith
    let w : Fin 2 → ℝ := ![(y - 1) / (y - x), (1 - x) / (y - x)]
    have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by
      fin_cases i <;> exact div_pos (by linarith) hden
    have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ (hw_pos i).le
    have hw_tsum : ∑' i : Fin 2, w i = 1 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
    let P := sumDiracProb ![pt x, pt y] w hw_nn Summable.of_finite hw_tsum
    have hexp : ∀ {d : ℕ} (f : X → Euc d), Continuous f →
        expectVec X P f = ((y - 1) / (y - x)) • f (pt x) + ((1 - x) / (y - x)) • f (pt y) :=
      fun f hf ↦ by
        rw [expectVec_sumDiracProb hX _ _ _ _ _ hf.measurable Summable.of_finite,
          tsum_fintype, Fin.sum_univ_two]; rfl
    have hP_phi : ∀ {d : ℕ} (f : X → Euc d), P ∈ probPhi X f := fun f ↦
      sumDiracProb_mem_probPhi hX _ _ hw_nn Summable.of_finite hw_tsum f Summable.of_finite
    have hPH : P ∈ H := by
      refine ⟨⟨hP_phi Φ', hP_phi Φ''⟩, ?_, fun j ↦ ?_⟩
      · rw [hexp Φ' hΦ'_cont]; ext i; fin_cases i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Φ', pt, toEuc1]
        field_simp; ring
      · fin_cases j; rw [hexp Φ'' hΦ''_cont]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Φ'', pt, toEuc1]
        have hnn : 0 ≤ (1 - x) * (y - 1) := mul_nonneg (by linarith) (by linarith)
        linarith [show (y - 1) / (y - x) * (x ^ 2 - 1) + (1 - x) / (y - x) * (y ^ 2 - 1) =
          (1 - x) * (y - 1) by field_simp; ring]
    exact ⟨P, hPH,
      mem_support_sumDiracProb _ _ hw_nn Summable.of_finite hw_tsum (i := 0) (hw_pos 0),
      mem_support_sumDiracProb _ _ hw_nn Summable.of_finite hw_tsum (i := 1) (hw_pos 1), hexp⟩
  have hSuppUnion : supportUnion H = X := by
    refine Subset.antisymm (fun z _ ↦ mem_univ z) fun z _ ↦ ?_
    rw [show z = (pt (z 0)).1 from PiLp.ext fun i ↦ by fin_cases i; rfl]
    rcases lt_trichotomy (z 0) 1 with hr | hr | hr
    · obtain ⟨P, hPH, hx, _, _⟩ := twoPtH (z 0) 2 hr (by norm_num)
      exact mem_supportUnion_iff.mpr ⟨P, hPH, hx⟩
    · refine mem_supportUnion_iff.mpr ⟨diracProb (pt 1).1, hDirac1_H, ?_⟩
      rw [hr, support_diracProb, mem_singleton_iff]
    · obtain ⟨P, hPH, _, hy, _⟩ := twoPtH 0 (z 0) (by norm_num) hr
      exact mem_supportUnion_iff.mpr ⟨P, hPH, hy⟩
  have hNoShrink : ∀ S ⊆ X, H ⊆ probSpace S → S = X := fun S hSX hHS ↦
    Subset.antisymm hSX fun z hz ↦ by
      obtain ⟨P, hPH, hz_supp⟩ := mem_supportUnion_iff.mp (hSuppUnion.symm ▸ hz)
      exact mem_probSpace_iff.mp (hHS hPH) hz_supp
  have hNotProperPair : ¬ IsProperLooseConstraintPair X H Φ' Φ'' := fun hprop ↦ by
    obtain ⟨_, _, _, h0_relint, _⟩ := isProperLooseConstraintPair_iff.mp hprop
    let v : Euc (1 + 1) := WithLp.toLp 2 ![2, 1]
    have hinner : ∀ x : X, inner ℝ v (pairConstraint Φ' Φ'' x) = (x.1 0 - 1) ^ 2 := fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two,
        show pairConstraint Φ' Φ'' x 0 = 1 - x.1 0 from
          by simpa [Φ', toEuc1] using pairConstraint_castAdd Φ' Φ'' x 0,
        show pairConstraint Φ' Φ'' x 1 = (x.1 0) ^ 2 - 1 from
          by simpa [Φ'', toEuc1] using pairConstraint_natAdd Φ' Φ'' x 0]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    exact not_mem_relint_of_inner_nonneg_pos h0_relint v
      (fun x ↦ (hinner x).symm ▸ sq_nonneg _) (x₀ := pt 0) (by rw [hinner]; norm_num [pt, toEuc1])
  have hNotPropLoosely : ¬ IsProperlyLooselyConstrained X H := fun hProp ↦ by
    obtain ⟨m', m'', Ψ', Ψ'', hΨ_prop⟩ := isProperlyLooselyConstrained_iff.mp hProp
    obtain ⟨_, hΨ'_cont, hΨ''_cont, h0_relint, hH_eq⟩ :=
      isProperLooseConstraintPair_iff.mp hΨ_prop
    let Ψ := pairConstraint Ψ' Ψ''
    let H' : Set (Prob 1) := {P ∈ probPhi X Ψ | expectVec X P Ψ = 0}
    have hH'_sub : H' ⊆ H := fun P ⟨hPΨ, hexp⟩ ↦ by
      have hP12 := (mem_probPhi_pairConstraint_iff hΨ'_cont).mp hPΨ
      have h0s := (expectVec_pairConstraint_eq_zero_iff hΨ'_cont hΨ''_cont hPΨ).mp hexp
      exact hH_eq ▸ ⟨hP12, h0s.1, fun j ↦ by rw [h0s.2]; rfl⟩
    have hH'_ne : H'.Nonempty := by
      obtain ⟨ι, hι, z, w, hz_ran, -, hw_pos, hw_sum, hw_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull (intrinsicInterior_subset h0_relint)
      let _ := hι
      choose x hx using fun i : ι ↦ hz_ran (mem_range_self i)
      let P₀ := sumDiracProb x w (fun i ↦ (hw_pos i).le) Summable.of_finite
        (by rw [tsum_fintype, hw_sum])
      refine ⟨P₀, sumDiracProb_mem_probPhi hX _ _ _ _ _ Ψ Summable.of_finite, ?_⟩
      have hΨ_m : Measurable Ψ := (continuous_pairConstraint hΨ'_cont hΨ''_cont).measurable
      rw [expectVec_sumDiracProb hX _ _ _ _ _ hΨ_m Summable.of_finite, tsum_fintype]
      exact (Finset.sum_congr rfl fun i _ ↦ congr_arg (w i • ·) (hx i)).trans hw_eq
    have hH'_prop : IsProperlyConstrained X H' :=
      isProperlyConstrained_iff.mpr ⟨m' + m'', Ψ, isProperConstraint_iff.mpr
        ⟨isConstraint_iff.mpr ⟨isHypothesis_iff.mpr
          ⟨hH'_ne, fun _ hP ↦ probPhi_subset_probSpace X Ψ hP.1⟩,
          continuous_pairConstraint hΨ'_cont hΨ''_cont, rfl⟩, h0_relint⟩⟩
    let a : Fin m' → ℝ := fun i ↦ Ψ' (pt 0) i
    have hΨ'_pt : ∀ (r : ℝ) (i : Fin m'), Ψ' (pt r) i = a i * (1 - r) := by
      have hrel : ∀ (x y : ℝ), x < 1 → 1 < y → ∀ i : Fin m',
          (y - 1) * Ψ' (pt x) i + (1 - x) * Ψ' (pt y) i = 0 := fun x y hx hy i ↦ by
        obtain ⟨P, hPH, _, _, hexp⟩ := twoPtH x y hx hy
        rw [hH_eq] at hPH
        have hi := congr_arg (fun v : Euc m' ↦ v i) hPH.2.1
        rw [hexp Ψ' hΨ'_cont] at hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
        have hden : y - x ≠ 0 := by linarith
        have hmul := congr_arg (· * (y - x)) hi; field_simp at hmul; linarith
      intro r i
      rcases lt_trichotomy r 1 with hr | hr | hr
      · have h2 := hrel 0 2 zero_lt_one (by norm_num) i
        have h2' : Ψ' (pt 2) i = -a i := by dsimp only [a]; linarith
        have hr2 := hrel r 2 hr (by norm_num) i; rw [h2'] at hr2; linarith
      · have h1H := hDirac1_H; rw [hH_eq] at h1H
        have hexp1 := congr_arg (fun v : Euc m' ↦ v i) h1H.2.1
        rw [expectVec_diracProb hX (pt 1) Ψ', PiLp.zero_apply] at hexp1; rw [hr, hexp1]; ring
      · have h0r := hrel 0 r zero_lt_one hr i; dsimp only [a]; linarith
    have hΨ'_eq : ∀ x : X, ∀ i : Fin m', Ψ' x i = a i * (1 - x.1 0) := fun x i ↦ by
      simpa [hpt_val x] using hΨ'_pt (x.1 0) i
    let S_sl : Fin m'' → Set ℝ := fun j ↦ {v : ℝ | ∃ x < 1, v = Ψ'' (pt x) j / (1 - x)}
    let c : Fin m'' → ℝ := fun j ↦ sInf (S_sl j)
    have hΨ''_pt : ∀ (r : ℝ) (j : Fin m''), c j * (1 - r) ≤ Ψ'' (pt r) j := by
      have hrel : ∀ (x y : ℝ), x < 1 → 1 < y → ∀ j : Fin m'',
          -(Ψ'' (pt y) j / (y - 1)) ≤ Ψ'' (pt x) j / (1 - x) := fun x y hx hy j ↦ by
        obtain ⟨P, hPH, _, _, hexp⟩ := twoPtH x y hx hy
        rw [hH_eq] at hPH
        have hj := hPH.2.2 j; rw [hexp Ψ'' hΨ''_cont] at hj
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj
        have hfac : 0 < (y - 1) * (1 - x) / (y - x) :=
          div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        have heq : (y - 1) / (y - x) * Ψ'' (pt x) j + (1 - x) / (y - x) * Ψ'' (pt y) j =
            ((y - 1) * (1 - x) / (y - x)) *
              (Ψ'' (pt x) j / (1 - x) + Ψ'' (pt y) j / (y - 1)) := by
          have h1 : y - x ≠ 0 := by linarith
          have h2 : 1 - x ≠ 0 := by linarith
          have h3 : y - 1 ≠ 0 := by linarith
          field_simp
        linarith [nonneg_of_mul_nonneg_right (heq ▸ hj) hfac]
      intro r j
      have hS_ne : (S_sl j).Nonempty := ⟨Ψ'' (pt 0) j / (1 - 0), 0, zero_lt_one, rfl⟩
      have hS_bdd : BddBelow (S_sl j) :=
        ⟨-(Ψ'' (pt 2) j / (2 - 1)), fun v ⟨s, hs, hsv⟩ ↦ hsv ▸ hrel s 2 hs (by norm_num) j⟩
      rcases lt_trichotomy r 1 with hr | hr | hr
      · exact (le_div_iff₀ (by linarith : 0 < 1 - r)).mp (csInf_le hS_bdd ⟨r, hr, rfl⟩)
      · have h1H := hDirac1_H; rw [hH_eq] at h1H
        have hexp1 := h1H.2.2 j
        rw [expectVec_diracProb hX (pt 1) Ψ''] at hexp1; rw [hr, sub_self, mul_zero]; exact hexp1
      · have hle_c : -(Ψ'' (pt r) j / (r - 1)) ≤ c j :=
          le_csInf hS_ne fun v ⟨s, hs1, hsv⟩ ↦ hsv ▸ hrel s r hs1 hr j
        have hr1 : 0 < r - 1 := by linarith
        have hmul := (mul_le_mul_iff_left₀ hr1).mpr hle_c
        rw [neg_mul, div_mul_cancel₀ _ hr1.ne'] at hmul; linarith
    have hΨ''_ge : ∀ x : X, ∀ j : Fin m'', c j * (1 - x.1 0) ≤ Ψ'' x j := fun x j ↦ by
      simpa [hpt_val x] using hΨ''_pt (x.1 0) j
    have hΨ''_eq : ∀ x₀ : X, ∀ j : Fin m'', Ψ'' x₀ j = c j * (1 - x₀.1 0) := by
      intro x₀ j
      obtain ⟨P, hPH', _, hx₀_pos⟩ := lemma_prored hX hH'_prop x₀
      have hPH : P ∈ H := hH'_sub hPH'
      have hintΨ'' : Integrable Ψ'' (subMeasure X P) := ((mem_probPhi_iff_integrable
        hΨ''_cont.measurable).mp ((mem_probPhi_pairConstraint_iff hΨ'_cont).mp hPH'.1).2).2
      have hintΦ' : Integrable Φ' (subMeasure X P) :=
        ((mem_probPhi_iff_integrable hΦ'_cont.measurable).mp hPH.1.1).2
      have hintΨ''j : Integrable (fun x : X ↦ Ψ'' x j) (subMeasure X P) :=
        integrable_coord hintΨ'' j
      have hintΦ'0 : Integrable (fun x : X ↦ 1 - x.1 0) (subMeasure X P) :=
        integrable_coord hintΦ' 0
      let g : X → ℝ := fun x ↦ Ψ'' x j - c j * (1 - x.1 0)
      have hg_nn : ∀ x : X, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (hΨ''_ge x j)
      have hg_zero : ∫ x : X, g x ∂(subMeasure X P) = 0 := by
        rw [integral_sub hintΨ''j (hintΦ'0.const_mul (c j)), integral_const_mul,
          ← expectReal_apply, ← expectVec_coord_eq_expectReal hintΨ'',
          ((expectVec_pairConstraint_eq_zero_iff hΨ'_cont hΨ''_cont hPH'.1).mp hPH'.2).2,
          show (fun x : X ↦ 1 - x.1 0) = fun x : X ↦ Φ' x 0 from rfl,
          ← expectReal_apply, ← expectVec_coord_eq_expectReal hintΦ', hPH.2.1]; simp
      have hae : g =ᵐ[subMeasure X P] 0 :=
        (integral_eq_zero_iff_of_nonneg hg_nn (hintΨ''j.sub (hintΦ'0.const_mul (c j)))).mp hg_zero
      by_contra hne
      have hnull :=
        measure_mono_null (singleton_subset_iff.mpr (sub_ne_zero.mpr hne)) (ae_iff.mp hae)
      rw [subMeasure_singleton hX P x₀] at hnull; exact hx₀_pos.2.ne' hnull
    let pt_seq : ℕ → X := fun | 0 => pt 0 | k + 1 => pt ((2 : ℝ) ^ k)
    let w_seq : ℕ → ℝ := fun | 0 => 1 / 3 | k + 1 => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
    have hw_nn : ∀ k, 0 ≤ w_seq k := by rintro (_ | k) <;> simp [w_seq]
    have hw_sum : Summable w_seq := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    have hw_tsum : ∑' k : ℕ, w_seq k = 1 := by
      rw [hw_sum.tsum_eq_zero_add]; simp only [w_seq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    let P_inf : Prob 1 := sumDiracProb pt_seq w_seq hw_nn hw_sum hw_tsum
    have htail : (fun k : ℕ ↦ w_seq (k + 1) * |(pt_seq (k + 1)).1 0|) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; simp only [w_seq, pt_seq, pt, toEuc1_apply]
      rw [abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]; norm_num
    have hwx_sum : Summable (fun k : ℕ ↦ w_seq k * |(pt_seq k).1 0|) := by
      rw [← summable_nat_add_iff 1, htail]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    have hwx_tsum : ∑' k : ℕ, w_seq k * (pt_seq k).1 0 = 1 := by
      have heq_abs : (fun k : ℕ ↦ w_seq k * (pt_seq k).1 0) =
          fun k : ℕ ↦ w_seq k * |(pt_seq k).1 0| := funext fun k ↦ by
        rcases k with _ | k <;> simp [pt_seq, pt, toEuc1, abs_of_nonneg]
      rw [heq_abs, hwx_sum.tsum_eq_zero_add,
        show w_seq 0 * |(pt_seq 0).1 0| = 0 by simp [pt_seq, pt, toEuc1], zero_add, htail,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have h1_sub_sum : Summable (fun k : ℕ ↦ w_seq k * |1 - (pt_seq k).1 0|) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (abs_nonneg _)) (fun k ↦ by
        have hle : |1 - (pt_seq k).1 0| ≤ 1 + |(pt_seq k).1 0| := by
          simpa using abs_sub_le (1 : ℝ) 0 ((pt_seq k).1 0)
        linarith [mul_le_mul_of_nonneg_left hle (hw_nn k)]) (hw_sum.add hwx_sum)
    have hlin_P_inf : ∀ {d : ℕ} (f : X → Euc d) (hf_cont : Continuous f) (k : Fin d → ℝ),
        (∀ x : X, ∀ i : Fin d, f x i = k i * (1 - x.1 0)) →
        P_inf ∈ probPhi X f ∧ expectVec X P_inf f = 0 := by
      intro d f hf_cont k hfk
      have hfin_f : Summable (fun m : ℕ ↦ w_seq m * l1Norm (f (pt_seq m))) := by
        simpa [l1Norm_apply, hfk, abs_mul, ← Finset.sum_mul, mul_left_comm, mul_assoc] using
          h1_sub_sum.mul_left (∑ i : Fin d, |k i|)
      have hPf := sumDiracProb_mem_probPhi hX pt_seq w_seq hw_nn hw_sum hw_tsum f hfin_f
      have hintf := ((mem_probPhi_iff_integrable hf_cont.measurable).mp hPf).2
      refine ⟨hPf, PiLp.ext fun i ↦ ?_⟩
      have hint_coord : Integrable (fun x : X ↦ f x i)
          (Measure.sum fun m : ℕ ↦ ENNReal.ofReal (w_seq m) • Measure.dirac (pt_seq m)) :=
        subMeasure_sumDiracProb hX _ _ _ _ _ ▸ integrable_coord hintf i
      rw [expectVec_coord_eq_expectReal hintf, PiLp.zero_apply, expectReal_apply,
        subMeasure_sumDiracProb hX, integral_sum_measure hint_coord]
      simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul,
        hfk (pt_seq _), ← mul_assoc, mul_comm (w_seq _) (k i), mul_assoc, tsum_mul_left, mul_sub,
        mul_one]
      have hwx_signed : Summable (fun m : ℕ ↦ w_seq m * (pt_seq m).1 0) :=
        Summable.of_norm_bounded hwx_sum fun m ↦ by
          simp [Real.norm_eq_abs, abs_of_nonneg (hw_nn m)]
      rw [hw_sum.tsum_sub hwx_signed, hw_tsum, hwx_tsum, sub_self, mul_zero]
    have hP1 := hlin_P_inf Ψ' hΨ'_cont a hΨ'_eq
    have hP2 := hlin_P_inf Ψ'' hΨ''_cont c hΨ''_eq
    have hP_inf_H : P_inf ∈ H := hH_eq ▸ ⟨⟨hP1.1, hP2.1⟩, hP1.2, fun j ↦ by rw [hP2.2]; rfl⟩
    have hP_inf_Φ'' : expectENN X P_inf (fun x ↦ l1Norm (Φ'' x)) < ⊤ :=
      (mem_probPhi_iff.mp hP_inf_H.1.2).2
    let term : ℕ → ℝ≥0∞ :=
      fun k ↦ ENNReal.ofReal (w_seq k) * ENNReal.ofReal (l1Norm (Φ'' (pt_seq k)))
    have htsum_eq : expectENN X P_inf (fun x ↦ l1Norm (Φ'' x)) = ∑' k : ℕ, term k := by
      rw [expectENN_apply, subMeasure_sumDiracProb hX, lintegral_sum_measure]
      exact tsum_congr fun k ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hterm_lb : ∀ m : ℕ, ENNReal.ofReal (3 / 8) ≤ term (m + 2) := fun m ↦ by
      have ha : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 / 4 := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hsq : ((2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hl1 : l1Norm (Φ'' (pt_seq (m + 2))) = (4 : ℝ) ^ (m + 1) - 1 := by
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) :=
          le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_ne_zero m)
        simp only [l1Norm_apply, Fin.sum_univ_one, Φ'', pt_seq, pt, toEuc1_apply, hsq]
        exact abs_of_nonneg (by linarith)
      dsimp only [term]; rw [← ENNReal.ofReal_mul (hw_nn (m + 2))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show w_seq (m + 2) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) from rfl, hl1]
      have hinv : (1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [mul_assoc, mul_sub, hinv, mul_one]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((expectENN X P_inf (fun x ↦ l1Norm (Φ'' x))).toReal * (8 / 3))
    have hsum_le : ENNReal.ofReal ((N : ℝ) * (3 / 8)) ≤
        expectENN X P_inf (fun x ↦ l1Norm (Φ'' x)) := by
      rw [htsum_eq]
      refine le_trans ?_ (sum_le_tsum (Finset.range (N + 2)))
      rw [Nat.add_comm N 2, Finset.sum_range_add]; simp_rw [Nat.add_comm 2]
      refine le_trans ?_ le_add_self
      rw [show ENNReal.ofReal ((N : ℝ) * (3 / 8)) =
          ∑ _m ∈ Finset.range N, ENNReal.ofReal (3 / 8) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]]
      exact Finset.sum_le_sum fun m _ ↦ hterm_lb m
    have h0 : (0 : ℝ) ≤ (expectENN X P_inf (fun x ↦ l1Norm (Φ'' x))).toReal :=
      ENNReal.toReal_nonneg
    exact (not_le_of_gt <| by
      rw [← ENNReal.ofReal_toReal hP_inf_Φ''.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hsum_le
  exact ⟨X, H, Φ', Φ'', hX, hLoose, isLooselyConstrained_iff.mpr ⟨1, 1, Φ', Φ'', hLoose⟩,
    hSuppUnion, hNoShrink, hNotProperPair, hNotPropLoosely⟩

end Papers.arxiv_2412_21125
