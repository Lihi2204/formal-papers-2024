module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13317.EinsteinBianchi
public import Papers.arxiv_2407_13317.LightConeGeometry
public import Papers.arxiv_2407_13317.LightConeProbability

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Padmanabhan Pure-State Limit, Cosmological-Constant Contraction, and Tetrahedron Counterexample

Formalization of Section 3 (Padmanabhan's pure-state Dirac limit vs mixed states), Section 5
(`\label{sec:physics}`, entropy variation, constrained expectation variation, trace-eliminated
Einstein equations, and variance-contraction identities for the cosmological constant), and the
explicit four-point regular-tetrahedron Minkowski counterexample for Theorem 4.7 of Isidro,
Paganini, and Pesci, *Gravitation as a Statistical Theory on the Light Cone*
(`arXiv:2407.13317v1`), under standard Lean axioms.

## Main declarations

* `contractSecondMoment`, `contractDissipation`, `contractDissipation_eq_sum_basis`,
  `contractDissipation_eq_integral_sub`, `contractDissipation_eq_sum_frame`,
  `contractSecondMoment_eq_add_contractDissipation`
* `lightConeExpectation_dirac`, `gravitationalDissipation_dirac`,
  `contractSecondMoment_dirac`, `contractDissipation_dirac`,
  `pureState_secondMoment_eq_expectation`, `deriv_pureState_radialVariation_eq_zero_iff`,
  `pureState_jacobson_iff`, `exists_cosmologicalConstant_of_pureState_extremization`,
  `mixedState_expectation_not_null_and_dissipation_pos`
* `deriv_contractSecondMoment_eq_zero_iff`, `deriv_expectationQuadratic_eq_two_mul_apply`,
  `contractDissipation_eq_neg_sq_add_invariant`, `scalarCurvature_of_einsteinFieldEquation`,
  `einsteinFieldEquation_trace_eliminated_matter`,
  `einsteinFieldEquation_trace_eliminated_geom`,
  `isEinsteinFieldEquation_iff_trace_eliminated`,
  `contractDissipation_div_lamAvg_sq_eq_cosmological`,
  `contractDissipation_normalizedState_eq_cosmological`,
  `contractDissipation_normalizedState_eq_of_two_states`
* `exists_nonDegenerate_not_posDef_minkowski`, `minkowski_cosmological_dissipation_witness`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`):
  - Section 3 (`\label{sec:paddy}`, Eqs. `(3.4)`, `(3.8)`–`(3.9)`): Padmanabhan's pure-state Dirac
    limit vs mixed states.
  - Section 5 (`\label{sec:physics}`, Eqs. `(5.1)`–`(5.9)`): state-variation identity,
    constrained norm-`-C` variation, formal state-integration constant `G`, trace-eliminated
    Einstein equations, and cosmological-constant variance contraction identities.
  - Section 4 (`Theorem 4.7` counterexample): `exists_nonDegenerate_not_posDef_minkowski`.

## Formalization Notes

* In `Theorem 4.7` (`main.tex` lines 384–407), a discrete Borel probability measure on
  `PastLightConeFiber (minkowskiTimeOrientation 3) 0` supported on four regular-tetrahedron
  directions with non-constant radial coordinates can be non-degenerate of every order `n ≥ 1`
  (`¬ IsDegenerateOfOrder ... n`) while concentrating on a tilted affine hyperplane so that
  `gravitationalDissipation` vanishes on a nonzero covector
  (`exists_nonDegenerate_not_posDef_minkowski`).
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle CovariantDerivative Filter LorentzianGeometry MeasureTheory Metric
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Matrix RealInnerProductSpace Topology

/-! ### 1. Tensor Contractions and Padmanabhan's Pure-State Limit -/

section ContractionsAndPureStates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Contraction `B_{μν} ⟨n^μ n^ν⟩_μ = ∫ B(v, v) dμ` of a bilinear form `B` against the second
moment tensor of a measure `μ` on `PastLightConeFiber τ x`. -/
def contractSecondMoment {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : Measure (PastLightConeFiber τ x)) : ℝ :=
  ∫ v, B v.val v.val ∂μ

omit [FiniteDimensional ℝ E] in
theorem contractSecondMoment_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : Measure (PastLightConeFiber τ x)) :
    contractSecondMoment B μ = ∫ v, B v.val v.val ∂μ := by rfl

/-- Contraction `B_{μν} σ(μ)^{μν}` of a bilinear form `B` against `gravitationalDissipation μ`,
expanded in `Module.finBasis ℝ (TangentSpace I x)`. -/
def contractDissipation {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : Measure (PastLightConeFiber τ x)) : ℝ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  ∑ i, ∑ j, B (b i) (b j) *
    gravitationalDissipation μ (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap

theorem contractDissipation_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : Measure (PastLightConeFiber τ x)) :
    contractDissipation B μ =
      let b := Module.finBasis ℝ (TangentSpace I x)
      ∑ i, ∑ j, B (b i) (b j) * gravitationalDissipation μ
        (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap := by rfl

omit [FiniteDimensional ℝ E] in
/-- The metric contracts to zero against any light-cone second moment (`g_{μν} ⟨n^μ n^ν⟩ = 0`). -/
@[simp] theorem contractSecondMoment_metric_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (μ : Measure (PastLightConeFiber τ x)) :
    contractSecondMoment (g x).toBilinForm μ = 0 := by
  rw [contractSecondMoment_def]
  have h0 : (fun v : PastLightConeFiber τ x ↦ (g x).toBilinForm v.val v.val) = fun _ ↦ 0 :=
    funext fun v ↦ ((isPastLightlikeVector_iff τ x v.val).1 v.property).1
  rw [h0, integral_zero]

private theorem contract_sum_basis_eq_integral_sub
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    ∑ i, ∑ j, B (b i) (b j) *
        gravitationalDissipation μ (b.coord i).toContinuousLinearMap
          (b.coord j).toContinuousLinearMap =
      (∫ v, B v.val v.val ∂μ) - B (lightConeExpectation μ) (lightConeExpectation μ) := by
  have hexp (u : TangentSpace I x) :
      B u u = ∑ i, ∑ j, B (b i) (b j) * (b.coord i u * b.coord j u) := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : ι) : Integrable (fun v : PastLightConeFiber τ x ↦
      B (b i) (b j) * ((b.coord i).toContinuousLinearMap v.val *
        (b.coord j).toContinuousLinearMap v.val)) μ :=
    (integrable_mul_of_sq μ hsq (b.coord i).toContinuousLinearMap
      (b.coord j).toContinuousLinearMap).const_mul _
  simp only [gravitationalDissipation_def, lightConeSecondMoment_def, mul_sub,
    Finset.sum_sub_distrib]
  have hint1 (i : ι) : Integrable (fun v ↦ ∑ j, B (b i) (b j) *
      ((b.coord i).toContinuousLinearMap v.val * (b.coord j).toContinuousLinearMap v.val)) μ :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint i j
  congr 1
  · simp_rw [← integral_const_mul]
    calc ∑ i, ∑ j, ∫ v, B (b i) (b j) *
            ((b.coord i).toContinuousLinearMap v.val *
              (b.coord j).toContinuousLinearMap v.val) ∂μ
        = ∑ i, ∫ v, ∑ j, B (b i) (b j) *
            ((b.coord i).toContinuousLinearMap v.val *
              (b.coord j).toContinuousLinearMap v.val) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦
            (MeasureTheory.integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ v, ∑ i, ∑ j, B (b i) (b j) *
            ((b.coord i).toContinuousLinearMap v.val *
              (b.coord j).toContinuousLinearMap v.val) ∂μ :=
          (MeasureTheory.integral_finsetSum _ fun i _ ↦ hint1 i).symm
      _ = ∫ v, B v.val v.val ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hexp v.val).symm)
  · exact (hexp (lightConeExpectation μ)).symm

/-- Integral-minus-expectation formula for `contractDissipation`. -/
theorem contractDissipation_eq_integral_sub
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    contractDissipation B μ =
      (∫ v, B v.val v.val ∂μ) - B (lightConeExpectation μ) (lightConeExpectation μ) :=
  contract_sum_basis_eq_integral_sub (Module.finBasis ℝ (TangentSpace I x)) B μ hsq

/-- Basis independence of `contractDissipation` across every finite basis `b`. -/
theorem contractDissipation_eq_sum_basis
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    contractDissipation B μ = ∑ i, ∑ j, B (b i) (b j) *
      gravitationalDissipation μ (b.coord i).toContinuousLinearMap
        (b.coord j).toContinuousLinearMap :=
  (contractDissipation_eq_integral_sub B μ hsq).trans
    (contract_sum_basis_eq_integral_sub b B μ hsq).symm

/-- Explicit Lorentzian-tetrad expansion of `contractDissipation B μ` (`B_{μν} σ(μ)^{μν}`). -/
theorem contractDissipation_eq_sum_frame {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x n)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    contractDissipation B μ =
      B F.timelike F.timelike * gravitationalDissipation μ F.dualTimelike F.dualTimelike +
      ∑ j, B F.timelike (F.spacelike j) *
        gravitationalDissipation μ F.dualTimelike (F.dualSpacelike j) +
      ∑ i, B (F.spacelike i) F.timelike *
        gravitationalDissipation μ (F.dualSpacelike i) F.dualTimelike +
      ∑ i, ∑ j, B (F.spacelike i) (F.spacelike j) *
        gravitationalDissipation μ (F.dualSpacelike i) (F.dualSpacelike j) := by
  let b := F.basis hg
  have hc0 : (b.coord none).toContinuousLinearMap = F.dualTimelike := by
    ext v; change (b.coord none) v = F.dualTimelike v
    rw [Module.Basis.coord_apply, F.dualTimelike_apply]
    have h := congrArg (g x F.timelike) (b.sum_repr v).symm
    rw [map_sum, Fintype.sum_option] at h
    simp only [b, F.basis_apply, F.vec_none, F.vec_some, map_smul, smul_eq_mul, F.timelike_sq,
      F.timelike_ortho, mul_zero, Finset.sum_const_zero, add_zero] at h; linarith
  have hci (i : Fin n) : (b.coord (some i)).toContinuousLinearMap = F.dualSpacelike i := by
    ext v; change (b.coord (some i)) v = F.dualSpacelike i v
    rw [Module.Basis.coord_apply, F.dualSpacelike_apply]
    have h := congrArg (g x (F.spacelike i)) (b.sum_repr v).symm
    rw [map_sum, Fintype.sum_option] at h
    simp only [b, F.basis_apply, F.vec_none, F.vec_some, map_smul, smul_eq_mul,
      g.apply_comm x (F.spacelike i) F.timelike, F.timelike_ortho, mul_zero, zero_add,
      F.spacelike_ortho, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h.symm
  rw [contractDissipation_eq_sum_basis b B μ hsq, Fintype.sum_option]
  simp_rw [Fintype.sum_option]
  simp only [b, F.basis_apply, F.vec_none, F.vec_some, hc0, hci, Finset.sum_add_distrib]
  ring

/-- Moment-variance contraction decomposition (`\eqref{eq:variationP}`):
`B_{μν} ⟨n^μ n^ν⟩_μ = B_{μν} ⟨n^μ⟩_μ ⟨n^ν⟩_μ + B_{μν} σ(μ)^{μν}`. -/
theorem contractSecondMoment_eq_add_contractDissipation
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ) :
    contractSecondMoment B μ =
      B (lightConeExpectation μ) (lightConeExpectation μ) + contractDissipation B μ := by
  rw [contractSecondMoment_def, contractDissipation_eq_integral_sub B μ hsq]; ring

omit [FiniteDimensional ℝ E] in
private theorem t2Space_pastLightConeFiber
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (x : M) :
    T2Space (PastLightConeFiber τ x) :=
  let _ : T2Space (TangentSpace I x) := (tangentSpaceCastModel I x).toHomeomorph.t2Space
  ⟨fun a b hab ↦ by
    obtain ⟨u, v, hu, hv, hau, hbv, hdisj⟩ := t2_separation fun h ↦ hab (PastLightConeFiber.ext h)
    exact ⟨PastLightConeFiber.val ⁻¹' u, PastLightConeFiber.val ⁻¹' v,
      hu.preimage continuous_induced_dom, hv.preimage continuous_induced_dom, hau, hbv,
      hdisj.preimage _⟩⟩

/-- **Padmanabhan pure-state expectation** (Section 3, Eq. `(3.4)` `\eqref{eq:avg}`):
for a Dirac state `δ_l` on `PastLightConeFiber τ x`, `⟨n⟩_{δ_l} = l`. -/
@[simp] theorem lightConeExpectation_dirac
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (l : PastLightConeFiber τ x) :
    lightConeExpectation (Measure.dirac l) = l.val := by
  let _ : T2Space (PastLightConeFiber τ x) := t2Space_pastLightConeFiber τ x
  rw [lightConeExpectation_def, integral_dirac, ContinuousLinearEquiv.symm_apply_apply]

/-- Pure Dirac states have identically vanishing gravitational dissipation (`σ(δ_l) = 0`). -/
@[simp] theorem gravitationalDissipation_dirac
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (l : PastLightConeFiber τ x) (ω₁ ω₂ : TangentSpace I x →L[ℝ] ℝ) :
    gravitationalDissipation (Measure.dirac l) ω₁ ω₂ = 0 := by
  let _ : T2Space (PastLightConeFiber τ x) := t2Space_pastLightConeFiber τ x
  rw [gravitationalDissipation_def, lightConeSecondMoment_def, integral_dirac,
    lightConeExpectation_dirac, sub_self]

omit [FiniteDimensional ℝ E] in
/-- Second-moment contraction on a pure Dirac state evaluates to `B l l`. -/
@[simp] theorem contractSecondMoment_dirac
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (l : PastLightConeFiber τ x) :
    contractSecondMoment B (Measure.dirac l) = B l.val l.val := by
  let _ : T2Space (PastLightConeFiber τ x) := t2Space_pastLightConeFiber τ x
  rw [contractSecondMoment_def, integral_dirac]

/-- Dissipation contraction vanishes on every pure Dirac state (`B_{μν} σ(δ_l)^{μν} = 0`). -/
@[simp] theorem contractDissipation_dirac
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (l : PastLightConeFiber τ x) :
    contractDissipation B (Measure.dirac l) = 0 := by
  simp [contractDissipation_def]

/-- **Padmanabhan pure-state factorization** (Section 3, Eq. `(3.9)` `\eqref{eq:paddysmistake}`):
for a Dirac state `δ_l`, `B_{μν} ⟨n^μ n^ν⟩_{δ_l} = B_{μν} ⟨n^μ⟩_{δ_l} ⟨n^ν⟩_{δ_l} = B l l`. -/
theorem pureState_secondMoment_eq_expectation
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (l : PastLightConeFiber τ x) :
    contractSecondMoment B (Measure.dirac l) =
        B (lightConeExpectation (Measure.dirac l)) (lightConeExpectation (Measure.dirac l)) ∧
      B (lightConeExpectation (Measure.dirac l)) (lightConeExpectation (Measure.dirac l)) =
        B l.val l.val := by
  simp

omit [FiniteDimensional ℝ E] in
/-- **Padmanabhan radial pure-state extremization** (Section 3, Eqs. `(3.8)` → `(3.9)`,
`\eqref{eq:paddysdream}` → `\eqref{eq:paddysmistake}`): stationarity of
`t ↦ B_{μν} ⟨n^μ n^ν⟩_{δ_{t l}}` at `t = 1` holds iff `B l l = 0`. -/
theorem deriv_pureState_radialVariation_eq_zero_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) (l : PastLightConeFiber τ x) :
    deriv (fun t : ℝ ↦ if h : 0 < t then
        contractSecondMoment B (Measure.dirac ⟨t • l.val, l.property.smul h⟩) else 0) 1 = 0 ↔
      B l.val l.val = 0 := by
  have hev : (fun t : ℝ ↦ if h : 0 < t then
        contractSecondMoment B (Measure.dirac ⟨t • l.val, l.property.smul h⟩) else 0) =ᶠ[𝓝 1]
      fun t : ℝ ↦ t ^ 2 * B l.val l.val := by
    filter_upwards [isOpen_Ioi.mem_nhds (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)] with t ht
    rw [dite_eq_left (Set.mem_Ioi.1 ht), contractSecondMoment_dirac]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 * B l.val l.val) (2 * B l.val l.val) 1 := by
    simpa [one_pow] using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (B l.val l.val))
  rw [hev.deriv_eq, hd.deriv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h, mul_zero]⟩

/-- Equivalence between pure-state entropy stationarity and Jacobson's light-cone equation. -/
theorem pureState_jacobson_iff [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∀ l : PastLightConeFiber τ x,
      contractSecondMoment (cov.ricciTensor x - κ • (T x).toBilinForm) (Measure.dirac l) = 0) ↔
    (∀ l : PastLightConeFiber τ x, cov.ricciTensor x l.val l.val - κ * T x l.val l.val = 0) := by
  simp [contractSecondMoment_dirac]

/-- **Padmanabhan pure-state bulk Einstein recovery** (Section 3, Eqs. `(3.8)`–`(3.9)` →
`(3.2)`). -/
theorem exists_cosmologicalConstant_of_pureState_extremization [T2Space M] [PreconnectedSpace M]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT_symm : ∀ (x : M) (u v : TangentSpace I x), T x u v = T x v u)
    (hT_diff : ∀ x ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
      MDiffAt (fun y ↦ T y (σ y) (τ' y)) x)
    (hT_div : ∀ x : M, g.divBilin cov T x = 0)
    (hpure : ∀ (x : M) (l : PastLightConeFiber τ x),
      deriv (fun t : ℝ ↦ if h : 0 < t then
        contractSecondMoment (cov.ricciTensor x - κ • (T x).toBilinForm)
          (Measure.dirac ⟨t • l.val, l.property.smul h⟩) else 0) 1 = 0) :
    ∃ Λ : ℝ, IsEinsteinFieldEquation g cov κ Λ T :=
  exists_cosmologicalConstant_of_jacobson_pastLightCone hg τ hcov κ hT_symm hT_diff hT_div
    fun x l ↦ by
      have h := (deriv_pureState_radialVariation_eq_zero_iff
        (cov.ricciTensor x - κ • (T x).toBilinForm) l).1 (hpure x l)
      simpa using h

/-- **Mixed-state obstruction to Padmanabhan's pure-state identification** (Section 3, `main.tex`
L284): any probability state `μ` not concentrated on a single spatial ray has strictly timelike
expectation `g_x(⟨n⟩, ⟨n⟩) < 0` and strictly positive metric-contracted dissipation
`g_{μν} σ(μ)^{μν} > 0`. -/
theorem mixedState_expectation_not_null_and_dissipation_pos
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (μ : Measure (PastLightConeFiber τ x)) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ)
    (hnot : ¬ ∃ k₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ᵐ v ∂μ, ((F.tetradHomeomorph hg).symm v).2 = k₀) :
    g x (lightConeExpectation μ) (lightConeExpectation μ) < 0 ∧
      0 < contractDissipation (g x).toBilinForm μ := by
  have htl := (lightConeExpectation_isTimelike_of_not_concentrated F hg μ
    (integrable_val_of_sq μ hsq) hnot).1
  refine ⟨htl, ?_⟩
  rw [contractDissipation_eq_integral_sub (g x).toBilinForm μ hsq, ← contractSecondMoment_def,
    contractSecondMoment_metric_eq_zero, zero_sub]
  exact neg_pos.2 htl

end ContractionsAndPureStates

/-! ### 4. Section 5 Observations: Variation, Trace Elimination, and Cosmological Constant -/

section PhysicsObservations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Equilibrium state-variation equivalence** (Section 5, Eqs. `(5.1)` ↔ `(5.2)`,
`\eqref{eq:variationP}` ↔ `\eqref{eq:interesting}`). -/
theorem deriv_contractSecondMoment_eq_zero_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : ℝ → Measure (PastLightConeFiber τ x)) (t₀ : ℝ)
    (hsq : ∀ᶠ t in 𝓝 t₀, Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) (μ t))
    (hdiffE : DifferentiableAt ℝ (fun t ↦
      B (lightConeExpectation (μ t)) (lightConeExpectation (μ t))) t₀)
    (hdiffD : DifferentiableAt ℝ (fun t ↦ contractDissipation B (μ t)) t₀) :
    deriv (fun t ↦ contractSecondMoment B (μ t)) t₀ = 0 ↔
      deriv (fun t ↦ contractDissipation B (μ t)) t₀ =
        -deriv (fun t ↦ B (lightConeExpectation (μ t)) (lightConeExpectation (μ t))) t₀ := by
  have hev : (fun t ↦ contractSecondMoment B (μ t)) =ᶠ[𝓝 t₀]
      fun t ↦ B (lightConeExpectation (μ t)) (lightConeExpectation (μ t)) +
        contractDissipation B (μ t) :=
    hsq.mono fun t ht ↦ contractSecondMoment_eq_add_contractDissipation B (μ t) ht
  rw [hev.deriv_eq, deriv_fun_add hdiffE hdiffD]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Constrained norm-`-C` expectation variation** (Section 5, Eq. `(5.3)`): along a differentiable
curve `γ : ℝ → TangentSpace I x` on the hyperboloid `g_x(γ(t), γ(t)) = -C`, the velocity `γ'(t₀)`
is metric-orthogonal to `γ(t₀)` and `d/dt B(γ(t), γ(t))|_{t₀} = 2 B(γ(t₀), γ'(t₀))`. -/
theorem deriv_expectationQuadratic_eq_two_mul_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {B : LinearMap.BilinForm ℝ (TangentSpace I x)} (hB : B.IsSymm)
    (γ : ℝ → TangentSpace I x) (t₀ C : ℝ)
    (hγ : DifferentiableAt ℝ (fun t ↦ tangentSpaceCastModel I x (γ t)) t₀)
    (hconst : ∀ᶠ t in 𝓝 t₀, g x (γ t) (γ t) = -C) :
    let v₀ : TangentSpace I x :=
      (tangentSpaceCastModel I x).symm (deriv (fun t ↦ tangentSpaceCastModel I x (γ t)) t₀)
    g x (γ t₀) v₀ = 0 ∧ deriv (fun t ↦ B (γ t) (γ t)) t₀ = 2 * B (γ t₀) v₀ := by
  intro v₀
  have hquad : ∀ (S : LinearMap.BilinForm ℝ (TangentSpace I x)), S.IsSymm →
      deriv (fun t ↦ S (γ t) (γ t)) t₀ = 2 * S (γ t₀) v₀ := fun S hS ↦ by
    let e := tangentSpaceCastModel I x
    let SE : E →L[ℝ] E →L[ℝ] ℝ :=
      (S.comp e.symm.toLinearMap e.symm.toLinearMap).toContinuousBilinearMap
    have hbb : IsBoundedBilinearMap ℝ (fun p : E × E ↦ SE p.1 p.2) := SE.isBoundedBilinearMap
    have hpair : HasDerivAt (fun t ↦ (e (γ t), e (γ t)))
        (deriv (fun t ↦ e (γ t)) t₀, deriv (fun t ↦ e (γ t)) t₀) t₀ :=
      hγ.hasDerivAt.prodMk hγ.hasDerivAt
    have hcomp := (hbb.hasFDerivAt (e (γ t₀), e (γ t₀))).comp_hasDerivAt t₀ hpair
    have hfn : ((fun p : E × E ↦ SE p.1 p.2) ∘ fun t ↦ (e (γ t), e (γ t))) =
        fun t ↦ S (γ t) (γ t) := funext fun t ↦ by simp [SE, e]
    rw [hfn] at hcomp
    rw [hcomp.deriv, IsBoundedBilinearMap.deriv_apply]
    have h1 : SE (e (γ t₀)) (deriv (fun t ↦ e (γ t)) t₀) = S (γ t₀) v₀ := by
      simp [SE, e, v₀]
    have h2 : SE (deriv (fun t ↦ e (γ t)) t₀) (e (γ t₀)) = S v₀ (γ t₀) := by
      simp [SE, e, v₀]
    rw [h1, h2, hS.eq v₀ (γ t₀)]; ring
  refine ⟨?_, hquad B hB⟩
  have hconst' : (fun t ↦ (g x).toBilinForm (γ t) (γ t)) =ᶠ[𝓝 t₀] fun _ ↦ -C := hconst
  have hg0 : deriv (fun t ↦ (g x).toBilinForm (γ t) (γ t)) t₀ = 0 := by
    rw [hconst'.deriv_eq, deriv_const']
  have h2 := hquad (g x).toBilinForm (g.symm x)
  rw [hg0] at h2
  change (g x).toBilinForm (γ t₀) v₀ = 0; linarith

/-- **Formal state-integration identity** (Section 5, Eq. `(5.5)`): in an adapted frame `F` with
`⟨n⟩_μ = λ_avg e₀`, `B_{μν} σ(μ)^{μν} = -λ_avg² B(e₀, e₀) + G` with `G = B_{μν} ⟨n^μ n^ν⟩_μ`. -/
theorem contractDissipation_eq_neg_sq_add_invariant {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x n) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ)
    (lamAvg : ℝ) (halign : lightConeExpectation μ = lamAvg • F.timelike) :
    contractDissipation B μ =
      -lamAvg ^ 2 * B F.timelike F.timelike + contractSecondMoment B μ := by
  rw [contractDissipation_eq_integral_sub B μ hsq, ← contractSecondMoment_def, halign]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- **Trace of the 4D Einstein field equation**: `R - 4 Λ = -κ T`, equivalently
`Λ - (κ / 2) T = (1 / 2) R - Λ`. -/
theorem scalarCurvature_of_einsteinFieldEquation [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M) :
    g.scalarCurvature cov x - 4 * Λ = -κ * stressEnergyTrace g T x ∧
      Λ - (κ / 2) * stressEnergyTrace g T x = (1 / 2 : ℝ) * g.scalarCurvature cov x - Λ := by
  have heq :
      (einsteinTensor g cov x).toBilinForm + Λ • (g x).toBilinForm = κ • (T x).toBilinForm := by
    ext u v; simpa using (isEinsteinFieldEquation_iff g cov κ Λ T).1 hEFE x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) heq
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 4 := by
    have h := (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
      (finrank_eq_of_isLorentzianMetric hg x)
    exact_mod_cast h
  have hET : (einsteinTensor g cov x).toBilinForm =
      cov.ricciTensor x - ((1 / 2 : ℝ) * g.scalarCurvature cov x) • (g x).toBilinForm := by
    ext u v; simp [einsteinTensor_apply]
  simp only [hET, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def cov x,
    ← stressEnergyTrace_def g T x, hdim] at htr
  exact ⟨by linarith, by linarith⟩

/-- **Trace-eliminated Einstein equation (matter form)** (Section 5, Eq. `(5.6)`
`\eqref{eq:einstein2}`): `R_{μν} - κ T_{μν} = (Λ - (κ/2) T) g_{μν}`. -/
theorem einsteinFieldEquation_trace_eliminated_matter [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v - κ * T x u v = (Λ - (κ / 2) * stressEnergyTrace g T x) * g x u v := by
  have h := (isEinsteinFieldEquation_iff g cov κ Λ T).1 hEFE x u v
  rw [einsteinTensor_apply] at h
  have htr := (scalarCurvature_of_einsteinFieldEquation hg hEFE x).2
  rw [htr]; linarith

/-- **Trace-eliminated Einstein equation (geometric form)** (Section 5, Eq. `(5.7)`):
`R_{μν} - κ T_{μν} = ((1/2) R - Λ) g_{μν}`. -/
theorem einsteinFieldEquation_trace_eliminated_geom [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v - κ * T x u v =
      ((1 / 2 : ℝ) * g.scalarCurvature cov x - Λ) * g x u v := by
  have h := (isEinsteinFieldEquation_iff g cov κ Λ T).1 hEFE x u v
  rw [einsteinTensor_apply] at h; linarith

/-- Equivalence between `IsEinsteinFieldEquation` and its trace-eliminated form in 4D. -/
theorem isEinsteinFieldEquation_iff_trace_eliminated [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (κ Λ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsEinsteinFieldEquation g cov κ Λ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v - κ * T x u v =
          (Λ - (κ / 2) * stressEnergyTrace g T x) * g x u v := by
  refine ⟨einsteinFieldEquation_trace_eliminated_matter hg, fun h ↦
    (isEinsteinFieldEquation_iff g cov κ Λ T).2 fun x u v ↦ ?_⟩
  have heq : cov.ricciTensor x - κ • (T x).toBilinForm =
      (Λ - (κ / 2) * stressEnergyTrace g T x) • (g x).toBilinForm := by
    ext a b; simpa using h x a b
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) heq
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 4 := by
    exact_mod_cast (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
      (finrank_eq_of_isLorentzianMetric hg x)
  simp only [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def cov x,
    ← stressEnergyTrace_def g T x, hdim] at htr
  have hR : (1 / 2 : ℝ) * g.scalarCurvature cov x - Λ = Λ - (κ / 2) * stressEnergyTrace g T x := by
    linarith
  have hx := h x u v
  rw [← hR] at hx
  rw [einsteinTensor_apply]; linarith

/-- **Cosmological-constant variance contraction identity** (Section 5, Eq. `(5.8)`
`\eqref{eq:money}`): for any finite-second-moment state `μ` aligned with `F.timelike` at scale
`λ_avg ≠ 0`, `(R_{μν} - κ T_{μν}) σ(μ)^{μν} / λ_avg² = Λ - (κ/2) T = (1/2) R - Λ`. -/
theorem contractDissipation_div_lamAvg_sq_eq_cosmological [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M)
    (F : LorentzOrthonormalFrame g τ x 3) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ)
    {lamAvg : ℝ} (hlam : lamAvg ≠ 0) (halign : lightConeExpectation μ = lamAvg • F.timelike) :
    contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ / lamAvg ^ 2 =
        Λ - (κ / 2) * stressEnergyTrace g T x ∧
      contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ / lamAvg ^ 2 =
        (1 / 2 : ℝ) * g.scalarCurvature cov x - Λ := by
  have hB : cov.ricciTensor x - κ • (T x).toBilinForm =
      (Λ - (κ / 2) * stressEnergyTrace g T x) • (g x).toBilinForm := by
    ext u v; simpa using einsteinFieldEquation_trace_eliminated_matter hg hEFE x u v
  have hsec : contractSecondMoment (cov.ricciTensor x - κ • (T x).toBilinForm) μ = 0 := by
    rw [hB, contractSecondMoment_def]
    simp only [LinearMap.smul_apply, smul_eq_mul, integral_const_mul, ← contractSecondMoment_def,
      contractSecondMoment_metric_eq_zero, mul_zero]
  have hcd := contractDissipation_eq_neg_sq_add_invariant F
    (cov.ricciTensor x - κ • (T x).toBilinForm) μ hsq lamAvg halign
  rw [hsec, add_zero] at hcd
  have hval : (cov.ricciTensor x - κ • (T x).toBilinForm) F.timelike F.timelike =
      -(Λ - (κ / 2) * stressEnergyTrace g T x) := by
    rw [hB]; simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
      F.timelike_sq]; ring
  rw [hval] at hcd
  have hdiv : contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ / lamAvg ^ 2 =
      Λ - (κ / 2) * stressEnergyTrace g T x := by
    rw [hcd]; field_simp [hlam]
  exact ⟨hdiv, hdiv.trans (scalarCurvature_of_einsteinFieldEquation hg hEFE x).2⟩

/-- **Normalized-state cosmological-constant contraction** (Section 5, Eq. `(5.9)`
`\eqref{eq:moneynormalized}`): for any normalized state `IsNormalizedState F μ`,
`(R_{μν} - κ T_{μν}) σ(μ)^{μν} = Λ - (κ/2) T = (1/2) R - Λ`. -/
theorem contractDissipation_normalizedState_eq_cosmological [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M)
    (F : LorentzOrthonormalFrame g τ x 3) (μ : Measure (PastLightConeFiber τ x))
    (hsq : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ)
    (hnorm : IsNormalizedState F μ) :
    contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ =
        Λ - (κ / 2) * stressEnergyTrace g T x ∧
      contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ =
        (1 / 2 : ℝ) * g.scalarCurvature cov x - Λ := by
  have h := contractDissipation_div_lamAvg_sq_eq_cosmological hg hEFE x F μ hsq one_ne_zero
    (by rw [one_smul]; exact (isNormalizedState_iff F μ).1 hnorm)
  simpa only [one_pow, div_one] using h

/-- **State independence ("plethora of states") remark** (Section 5, `main.tex` L457): any two
normalized states `(F₁, μ₁)` and `(F₂, μ₂)` at `x` yield the identical dissipation contraction. -/
theorem contractDissipation_normalizedState_eq_of_two_states [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric 3 g)
    {τ : TimeOrientation g} {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ Λ : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hEFE : IsEinsteinFieldEquation g cov κ Λ T) (x : M)
    (F₁ F₂ : LorentzOrthonormalFrame g τ x 3)
    (μ₁ μ₂ : Measure (PastLightConeFiber τ x))
    (hsq₁ : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ₁)
    (hsq₂ : Integrable (fun v : PastLightConeFiber τ x ↦
      ‖tangentSpaceCastModel I x v.val‖ ^ 2) μ₂)
    (hnorm₁ : IsNormalizedState F₁ μ₁) (hnorm₂ : IsNormalizedState F₂ μ₂) :
    contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ₁ =
      contractDissipation (cov.ricciTensor x - κ • (T x).toBilinForm) μ₂ :=
  ((contractDissipation_normalizedState_eq_cosmological hg hEFE x F₁ μ₁ hsq₁ hnorm₁).1).trans
    ((contractDissipation_normalizedState_eq_cosmological hg hEFE x F₂ μ₂ hsq₂ hnorm₂).1).symm

end PhysicsObservations

/-! ### 5. Explicit Counterexample for Theorem 4.7 and Minkowski Non-Vacuity Witness -/

section CounterexampleAndWitness

private def tetraSign (m : Fin 4) (i : Fin 3) : ℝ :=
  if m = 0 then 1
  else if m = 1 then (if i = 0 then 1 else -1)
  else if m = 2 then (if i = 1 then 1 else -1)
  else (if i = 2 then 1 else -1)

private def tetraDirVec (m : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ tetraSign m i / Real.sqrt 3

private theorem tetraDirVec_mem_sphere (m : Fin 4) :
    tetraDirVec m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖tetraDirVec m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, tetraDirVec, WithLp.equiv_symm_apply,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    fin_cases m <;> simp [tetraSign] <;> norm_num
  nlinarith [norm_nonneg (tetraDirVec m)]

private def tetraWeight (m : Fin 4) : ℝ := (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * tetraDirVec m 0)

private def tetraLam (m : Fin 4) : ℝ := (1 + (1 / 2 : ℝ) * tetraDirVec m 0)⁻¹

private theorem tetraFactor_pos (m : Fin 4) : 0 < 1 + (1 / 2 : ℝ) * tetraDirVec m 0 := by
  have hs : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hinv : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hinv0 : 0 < (Real.sqrt 3)⁻¹ := inv_pos.2 (zero_lt_one.trans hs)
  have hdiv : -1 / Real.sqrt 3 = -((Real.sqrt 3)⁻¹) := by rw [neg_div, one_div]
  fin_cases m <;> simp only [tetraDirVec, WithLp.equiv_symm_apply, tetraSign] <;> norm_num <;>
    nlinarith [hdiv]

private theorem tetraWeight_pos (m : Fin 4) : 0 < tetraWeight m :=
  mul_pos (by norm_num) (tetraFactor_pos m)

private theorem tetraLam_pos (m : Fin 4) : 0 < tetraLam m := inv_pos.2 (tetraFactor_pos m)

private theorem tetraWeight_mul_lam (m : Fin 4) : tetraWeight m * tetraLam m = 1 / 4 := by
  dsimp only [tetraWeight, tetraLam]
  rw [mul_assoc, mul_inv_cancel₀ (tetraFactor_pos m).ne', mul_one]

private theorem sum_tetraDirVec : ∑ m : Fin 4, tetraDirVec m = 0 := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  rw [map_sum, map_zero]
  ext i
  rw [Finset.sum_apply, Fin.sum_univ_four]
  fin_cases i <;> simp [tetraDirVec, tetraSign] <;> ring

private theorem sum_tetraWeight : ∑ m : Fin 4, tetraWeight m = 1 := by
  simp only [tetraWeight, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h0 : ∑ m : Fin 4, tetraDirVec m 0 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ) v) 0) sum_tetraDirVec
    rw [map_sum, Finset.sum_apply, map_zero] at h; exact h
  rw [h0]; norm_num

private def tetraPoint (m : Fin 4) : PastLightConeFiber (minkowskiTimeOrientation 3) 0 :=
  (minkowskiFrame 3 0).tetradHomeomorph (isLorentzianMetric_minkowskiMetric 3)
    (⟨tetraLam m, tetraLam_pos m⟩, ⟨tetraDirVec m, tetraDirVec_mem_sphere m⟩)

private def tetraMeasure : Measure (PastLightConeFiber (minkowskiTimeOrientation 3) 0) :=
  ∑ m : Fin 4, ENNReal.ofReal (tetraWeight m) • Measure.dirac (tetraPoint m)

private theorem isProbabilityMeasure_tetraMeasure : IsProbabilityMeasure tetraMeasure := by
  refine ⟨?_⟩
  have hw (m : Fin 4) : 0 ≤ tetraWeight m := (tetraWeight_pos m).le
  have hsum := sum_tetraWeight
  rw [Fin.sum_univ_four] at hsum
  rw [tetraMeasure, Fin.sum_univ_four]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (hw 0) (hw 1),
    ← ENNReal.ofReal_add (add_nonneg (hw 0) (hw 1)) (hw 2),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hw 0) (hw 1)) (hw 2)) (hw 3), hsum,
    ENNReal.ofReal_one]

private theorem integrable_tetraMeasure {V : Type*} [NormedAddCommGroup V]
    (f : PastLightConeFiber (minkowskiTimeOrientation 3) 0 → V) :
    Integrable f tetraMeasure := by
  let _ : T2Space (PastLightConeFiber (minkowskiTimeOrientation 3) 0) :=
    t2Space_pastLightConeFiber (minkowskiTimeOrientation 3) 0
  have hsum : ∀ s : Finset (Fin 4),
      Integrable f (∑ m ∈ s, ENNReal.ofReal (tetraWeight m) • Measure.dirac (tetraPoint m)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, integrable_add_measure]
      exact ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, ih⟩
  exact hsum Finset.univ

private theorem integral_tetraMeasure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : PastLightConeFiber (minkowskiTimeOrientation 3) 0 → V) :
    ∫ v, f v ∂tetraMeasure = ∑ m : Fin 4, tetraWeight m • f (tetraPoint m) := by
  let _ : T2Space (PastLightConeFiber (minkowskiTimeOrientation 3) 0) :=
    t2Space_pastLightConeFiber (minkowskiTimeOrientation 3) 0
  have hsum : ∀ s : Finset (Fin 4),
      Integrable f (∑ m ∈ s, ENNReal.ofReal (tetraWeight m) • Measure.dirac (tetraPoint m)) ∧
      ∫ v, f v ∂(∑ m ∈ s, ENNReal.ofReal (tetraWeight m) • Measure.dirac (tetraPoint m)) =
        ∑ m ∈ s, tetraWeight m • f (tetraPoint m) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hia : Integrable f (ENNReal.ofReal (tetraWeight a) • Measure.dirac (tetraPoint a)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha]
      refine ⟨integrable_add_measure.2 ⟨hia, ih.1⟩, ?_⟩
      rw [integral_add_measure hia ih.1, ih.2, Finset.sum_insert ha,
        integral_smul_measure, ENNReal.toReal_ofReal (tetraWeight_pos a).le, integral_dirac]
  exact (hsum Finset.univ).2

private theorem mem_support_tetraMeasure (m : Fin 4) : tetraPoint m ∈ tetraMeasure.support := by
  have hle : ENNReal.ofReal (tetraWeight m) • Measure.dirac (tetraPoint m) ≤ tetraMeasure :=
    Finset.single_le_sum (f := fun j : Fin 4 ↦
      ENNReal.ofReal (tetraWeight j) • Measure.dirac (tetraPoint j))
      (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ m)
  rw [Measure.mem_support_iff_forall]
  intro U hU
  refine lt_of_lt_of_le ?_ (hle U)
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), mul_one]
  exact ENNReal.ofReal_pos.2 (tetraWeight_pos m)

private theorem isNormalizedState_tetraMeasure :
    IsNormalizedState (minkowskiFrame 3 0) tetraMeasure := by
  rw [isNormalizedState_iff, lightConeExpectation_def, integral_tetraMeasure]
  apply (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, minkowskiFrame_timelike_cast]
  have hterm (m : Fin 4) :
      tetraWeight m • tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0 (tetraPoint m).val =
        (-(1 / 4 : ℝ), (1 / 4 : ℝ) • tetraDirVec m) := by
    change tetraWeight m • tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0
      ((minkowskiFrame 3 0).nullVector (tetraLam m) (tetraDirVec m)) = _
    rw [minkowskiFrame_nullVector_cast]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul, mul_neg, tetraWeight_mul_lam]
    · simp only [Prod.smul_snd, smul_smul, tetraWeight_mul_lam]
  simp_rw [hterm]
  refine Prod.ext ?_ ?_
  · rw [Fin.sum_univ_four]; simp only [Prod.fst_add]; norm_num
  · have hs := sum_tetraDirVec
    rw [Fin.sum_univ_four] at hs ⊢
    simp only [Prod.snd_add, ← smul_add, hs, smul_zero]

/-- **Explicit 4-point regular-tetrahedron Minkowski counterexample to Theorem 4.7**
(`README.md#formalization-notes`
Item 2): there exists a finite-second-moment normalized Borel probability measure `μ` on
`PastLightConeFiber (minkowskiTimeOrientation 3) 0` that is non-degenerate of every order `n ≥ 1`,
yet whose gravitational dissipation tensor vanishes on a nonzero covector `η` (so `σ(μ)` is not
strictly positive definite). -/
theorem exists_nonDegenerate_not_posDef_minkowski :
    ∃ μ : Measure (PastLightConeFiber (minkowskiTimeOrientation 3) 0),
      IsProbabilityMeasure μ ∧
      Integrable (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0 v.val‖ ^ 2) μ ∧
      IsNormalizedState (minkowskiFrame 3 0) μ ∧
      (∀ n : ℕ, 1 ≤ n →
        ¬ IsDegenerateOfOrder (minkowskiFrame 3 0) (isLorentzianMetric_minkowskiMetric 3) μ n) ∧
      (∃ η : TangentSpace 𝓘(ℝ, MinkowskiSpace 3) 0 →L[ℝ] ℝ,
        η ≠ 0 ∧ gravitationalDissipation μ η η = 0) ∧
      ¬ (∀ φ : TangentSpace 𝓘(ℝ, MinkowskiSpace 3) 0 →L[ℝ] ℝ,
        φ ≠ 0 → 0 < gravitationalDissipation μ φ φ) := by
  let _ : IsProbabilityMeasure tetraMeasure := isProbabilityMeasure_tetraMeasure
  let F₀ := minkowskiFrame 3 0
  let hg := isLorentzianMetric_minkowskiMetric 3
  have hη_ne : F₀.dualTimelike + (1 / 2 : ℝ) • F₀.dualSpacelike 0 ≠ 0 := fun hzero ↦ by
    have h1 := DFunLike.congr_fun hzero F₀.timelike
    simp [F₀] at h1
  have hη_val (m : Fin 4) :
      (F₀.dualTimelike + (1 / 2 : ℝ) • F₀.dualSpacelike 0) (tetraPoint m).val = 1 := by
    change (F₀.dualTimelike + (1 / 2 : ℝ) • F₀.dualSpacelike 0)
      (F₀.nullVector (tetraLam m) (tetraDirVec m)) = 1
    simp only [add_apply, smul_apply, smul_eq_mul, F₀.dualTimelike_nullVector,
      F₀.dualSpacelike_nullVector, tetraLam]
    calc (1 + (1 / 2 : ℝ) * tetraDirVec m 0)⁻¹ +
          (1 / 2 : ℝ) * ((1 + (1 / 2 : ℝ) * tetraDirVec m 0)⁻¹ * tetraDirVec m 0)
        = (1 + (1 / 2 : ℝ) * tetraDirVec m 0)⁻¹ * (1 + (1 / 2 : ℝ) * tetraDirVec m 0) := by ring
      _ = 1 := inv_mul_cancel₀ (tetraFactor_pos m).ne'
  have hη_diss : gravitationalDissipation tetraMeasure
      (F₀.dualTimelike + (1 / 2 : ℝ) • F₀.dualSpacelike 0)
      (F₀.dualTimelike + (1 / 2 : ℝ) • F₀.dualSpacelike 0) = 0 := by
    rw [gravitationalDissipation_def, lightConeSecondMoment_def, integral_tetraMeasure,
      (isNormalizedState_iff F₀ tetraMeasure).1 isNormalizedState_tetraMeasure]
    simp only [hη_val, mul_one, smul_eq_mul, sum_tetraWeight, add_apply, smul_apply,
      F₀.dualTimelike_timelike, F₀.dualSpacelike_timelike, mul_zero, add_zero, sub_self]
  refine ⟨tetraMeasure, isProbabilityMeasure_tetraMeasure, integrable_tetraMeasure _,
    isNormalizedState_tetraMeasure, ?_, ⟨_, hη_ne, hη_diss⟩, fun hpos ↦ ?_⟩
  · intro n hn hdeg
    have hspan_zero : ∀ u : EuclideanSpace ℝ (Fin 3),
        (∀ m : Fin 4, ⟪u, tetraDirVec m⟫ = 0) → u = 0 := fun u hu ↦ by
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fin.sum_univ_three, tetraDirVec, WithLp.equiv_symm_apply, tetraSign] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      have hinv : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
      have hdiv : -1 / Real.sqrt 3 = -((Real.sqrt 3)⁻¹) := by rw [neg_div, one_div]
      rw [hdiv] at h1 h2 h3
      have hx0 : (Real.sqrt 3)⁻¹ * u 0 = 0 := by linarith
      have hx1 : (Real.sqrt 3)⁻¹ * u 1 = 0 := by linarith
      have hx2 : (Real.sqrt 3)⁻¹ * u 2 = 0 := by linarith
      ext j
      fin_cases j
      · exact (mul_eq_zero.1 hx0).resolve_left hinv
      · exact (mul_eq_zero.1 hx1).resolve_left hinv
      · exact (mul_eq_zero.1 hx2).resolve_left hinv
    rcases (isDegenerateOfOrder_def F₀ hg tetraMeasure n).1 hdeg with
      ⟨_, ⟨k, hk_sphere, _, hsupp⟩ | ⟨_, _, _, _, ⟨lam₀, hsupp⟩⟩⟩
    · let i₀ : Fin n := ⟨0, by omega⟩
      have hu : k i₀ = 0 := hspan_zero (k i₀) fun m ↦ by
        have hm := hsupp (tetraPoint m) (mem_support_tetraMeasure m)
        have hsym : ((F₀.tetradHomeomorph hg).symm (tetraPoint m)).2.1 = tetraDirVec m := by
          simp [tetraPoint, F₀]
        rw [hsym] at hm
        exact (Submodule.mem_orthogonal _ _).1 hm (k i₀) (Submodule.subset_span ⟨i₀, rfl⟩)
      have h1 : ‖k i₀‖ = 1 := mem_sphere_zero_iff_norm.1 (hk_sphere i₀)
      rw [hu, norm_zero] at h1; exact zero_ne_one h1
    · have hl0 := hsupp (tetraPoint 0) (mem_support_tetraMeasure 0)
      have hl2 := hsupp (tetraPoint 2) (mem_support_tetraMeasure 2)
      have hsym (m : Fin 4) : ((F₀.tetradHomeomorph hg).symm (tetraPoint m)).1.1 = tetraLam m := by
        simp [tetraPoint, F₀]
      rw [hsym 0] at hl0; rw [hsym 2] at hl2
      have heq : tetraLam 0 = tetraLam 2 := hl0.trans hl2.symm
      have hf : 1 + (1 / 2 : ℝ) * tetraDirVec 0 0 = 1 + (1 / 2 : ℝ) * tetraDirVec 2 0 :=
        inv_injective heq
      simp only [tetraDirVec, WithLp.equiv_symm_apply, tetraSign] at hf
      norm_num [neg_div] at hf
      have hne : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
      have hz : (Real.sqrt 3)⁻¹ = 0 := by linarith
      exact hne hz
  · linarith [hpos _ hη_ne]

/-- **Non-vacuity witness for Section 5's cosmological-constant contraction**: on 4D flat Minkowski
spacetime with `T_x = (Λ / κ) g_x` (`κ ≠ 0`), the vacuum+cosmological Einstein equation holds with
vanishing curvature and admits a normalized probability state satisfying Eq. `(5.9)` with
`contractDissipation = -Λ`. -/
theorem minkowski_cosmological_dissipation_witness (κ Λ : ℝ) (hκ : κ ≠ 0) :
    let g := minkowskiMetric 3
    let cov := g.leviCivitaConnection
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    let T : (x : MinkowskiSpace 3) →
        TangentSpace 𝓘(ℝ, MinkowskiSpace 3) x →L[ℝ]
          TangentSpace 𝓘(ℝ, MinkowskiSpace 3) x →L[ℝ] ℝ :=
      fun x ↦ (Λ / κ) • g x
    (∀ x : MinkowskiSpace 3, cov.curvatureTensor x = 0) ∧
      IsEinsteinFieldEquation g cov κ Λ T ∧
      ∃ μ : Measure (PastLightConeFiber (minkowskiTimeOrientation 3) 0),
        IsProbabilityMeasure μ ∧ IsNormalizedState (minkowskiFrame 3 0) μ ∧
        contractDissipation (cov.ricciTensor 0 - κ • (T 0).toBilinForm) μ =
          Λ - (κ / 2) * stressEnergyTrace g T 0 ∧
        contractDissipation (cov.ricciTensor 0 - κ • (T 0).toBilinForm) μ = -Λ := by
  intro g cov _ T
  have hcurv : ∀ x : MinkowskiSpace 3, cov.curvatureTensor x = 0 :=
    minkowski3_leviCivita_curvatureTensor_eq_zero
  have hEFE : IsEinsteinFieldEquation g cov κ Λ T :=
    (isEinsteinFieldEquation_iff g cov κ Λ T).2 fun x u v ↦ by
      rw [einsteinTensor_apply, cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x (hcurv x),
        g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x (hcurv x)]
      simp only [LinearMap.zero_apply, T, smul_apply, smul_eq_mul]
      field_simp [hκ]; ring
  have hcd := contractDissipation_normalizedState_eq_cosmological
    (isLorentzianMetric_minkowskiMetric 3) hEFE 0 (minkowskiFrame 3 0) tetraMeasure
    (integrable_tetraMeasure _) isNormalizedState_tetraMeasure
  refine ⟨hcurv, hEFE, tetraMeasure, isProbabilityMeasure_tetraMeasure,
    isNormalizedState_tetraMeasure, hcd.1, ?_⟩
  rw [hcd.2, g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov 0 (hcurv 0)]; ring

end CounterexampleAndWitness

end Papers.arxiv_2407_13317
end
