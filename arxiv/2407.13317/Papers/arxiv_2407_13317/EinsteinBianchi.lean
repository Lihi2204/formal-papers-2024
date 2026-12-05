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

public import Papers.arxiv_2407_13317.LightConeGeometry
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Lorentzian Polarization, Contracted Second Bianchi Identity, and Jacobson Bulk Recovery

Formalization of the Lorentzian null-cone and fixed-norm timelike polarization lemmas, the
Einstein tensor `G_{μν}`, pseudo-Riemannian twice-contracted second Bianchi identity
`2 div_g Ric = d R` and `div_g G = 0`, bilinear divergence calculus helpers, flat 4D Minkowski
curvature vanishing, and bulk Einstein recovery (`\eqref{eq:jacobson}` → `\eqref{eq:einstein}`)
from Sections 3 and 5 of Isidro, Paganini, and Pesci, *Gravitation as a Statistical Theory on
the Light Cone* (`arXiv:2407.13317v1`), under standard Lean axioms.

## Main declarations

* `eq_smul_metric_of_apply_pastLightlike_eq_zero`, `eq_smul_metric_of_apply_null_eq_zero`,
  `eq_smul_metric_of_ortho_timelike_sphere`
* `einsteinTensor`, `IsEinsteinFieldEquation`, `stressEnergyTrace`
* `mdifferentiableAt_trace_clm`, `divBilin_add_of_mdiffAt`, `divBilin_fun_smul`,
  `divBilin_sub_of_mdiffAt`, `divBilin_smul_metric`
* `contMDiff_scalarCurvature_of_smooth`,
  `two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`,
  `divBilin_einsteinTensor_eq_zero`, `divBilin_einsteinTensor_eq_zero_apply`
* `exists_cosmologicalConstant_of_jacobson_pastLightCone`,
  `exists_cosmologicalConstant_of_jacobson_null`,
  `exists_cosmologicalConstant_of_ortho_timelike`
* `minkowski3_leviCivita_parallel`, `minkowski3_leviCivita_curvatureTensor_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`):
  - Section 3 (`\label{sec:paddy}`, Eqs. `(3.1)`–`(3.2)`, `\eqref{eq:jacobson}` →
    `\eqref{eq:einstein}`): null polarization, Bianchi identity, bulk Einstein recovery with
    cosmological integration constant `Λ`.
  - Section 5 (`\label{sec:physics}`, Eqs. `(5.3)`–`(5.4)`): constrained norm-`-C` orthogonal
    variation and cosmological constant recovery.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle CovariantDerivative FiberBundle Filter LorentzianGeometry Metric
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Lorentzian Null Polarization and Fixed-Norm Timelike Lagrange Multiplier -/

section LorentzianPolarization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem sum_single_spacelike {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x n) (i : Fin n) (r : ℝ) :
    ∑ j : Fin n, (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin n)) j • F.spacelike j =
      r • F.spacelike i := by
  have h : ∀ j : Fin n,
      (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin n)) j • F.spacelike j =
        if j = i then r • F.spacelike i else 0 := fun j ↦ by
    by_cases hji : j = i <;> simp [PiLp.single_apply, hji]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ E] in
private theorem eq_smul_metric_of_frame_entries {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x n)
    {S : LinearMap.BilinForm ℝ (TangentSpace I x)} (hS : S.IsSymm) (c : ℝ)
    (h00 : S F.timelike F.timelike = -c)
    (h0i : ∀ i : Fin n, S F.timelike (F.spacelike i) = 0)
    (hij : ∀ i j : Fin n, S (F.spacelike i) (F.spacelike j) = if i = j then c else 0)
    (u w : TangentSpace I x) : S u w = c * g x u w := by
  have hi0 : ∀ i : Fin n, S (F.spacelike i) F.timelike = 0 :=
    fun i ↦ (hS.eq (F.spacelike i) F.timelike).trans (h0i i)
  conv_lhs => rw [F.eq_sum_frame hg u, F.eq_sum_frame hg w]
  conv_rhs => rw [F.eq_sum_frame hg u, F.eq_sum_frame hg w]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, add_apply, smul_apply, sum_apply, smul_eq_mul, h00, h0i, hi0, hij,
    F.timelike_sq, F.timelike_ortho, g.apply_comm x (F.spacelike _) F.timelike, F.spacelike_ortho,
    mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Past-light-cone polarization lemma**: on a Lorentzian spacetime of signature `(n, 1)`, a
symmetric bilinear form `S` at `x` vanishes along every past-pointing lightlike vector if and only
if `S` is a scalar multiple of the metric `g_x`. -/
theorem eq_smul_metric_of_apply_pastLightlike_eq_zero {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : M) {S : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hS : S.IsSymm) :
    (∀ v : PastLightConeFiber τ x, S v.val v.val = 0) ↔
      ∃ c : ℝ, ∀ u w : TangentSpace I x, S u w = c * g x u w := by
  refine ⟨fun hnull ↦ ?_, fun ⟨c, hc⟩ v ↦ by
    rw [hc, ((isPastLightlikeVector_iff τ x v.val).1 v.property).1, mul_zero]⟩
  obtain ⟨F⟩ := exists_lorentzOrthonormalFrame hg τ x
  let c : ℝ := -S F.timelike F.timelike
  have hpair (l : Fin n) : S F.timelike (F.spacelike l) = 0 ∧
      S (F.spacelike l) (F.spacelike l) = c := by
    have hk_pos : EuclideanSpace.single l (1 : ℝ) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
    have hk_neg : EuclideanSpace.single l (-1 : ℝ) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_neg, norm_one]
    have hp : S (F.nullVector 1 (EuclideanSpace.single l 1))
        (F.nullVector 1 (EuclideanSpace.single l 1)) = 0 :=
      hnull ⟨_, F.isPastLightlikeVector_nullVector hg zero_lt_one hk_pos⟩
    have hm : S (F.nullVector 1 (EuclideanSpace.single l (-1)))
        (F.nullVector 1 (EuclideanSpace.single l (-1))) = 0 :=
      hnull ⟨_, F.isPastLightlikeVector_nullVector hg zero_lt_one hk_neg⟩
    simp only [F.nullVector_def, sum_single_spacelike, one_smul, neg_one_smul, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, hS.eq (F.spacelike l) F.timelike] at hp hm
    exact ⟨by linarith, by dsimp only [c]; linarith⟩
  refine ⟨c, eq_smul_metric_of_frame_entries hg F hS c (by ring) (fun i ↦ (hpair i).1) ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij; simp [(hpair i).2]
  · simp only [hij, ite_false]
    let r : ℝ := (Real.sqrt 2)⁻¹
    have hr2 : r ^ 2 = 1 / 2 := by
      dsimp only [r]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    let k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i r + EuclideanSpace.single j r
    have hk_sphere : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖k‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        simp only [hij, ite_false, mul_zero, add_zero, hr2]; norm_num
      nlinarith [norm_nonneg k]
    have hv : S (F.nullVector 1 k) (F.nullVector 1 k) = 0 :=
      hnull ⟨_, F.isPastLightlikeVector_nullVector hg zero_lt_one hk_sphere⟩
    have hsum_k : ∑ m : Fin n, k m • F.spacelike m = r • F.spacelike i + r • F.spacelike j := by
      simp only [k, PiLp.add_apply, add_smul, Finset.sum_add_distrib, sum_single_spacelike]
    rw [F.nullVector_def, hsum_k, one_smul] at hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (hpair i).1, (hpair j).1, hS.eq (F.spacelike i) F.timelike, hS.eq (F.spacelike j) F.timelike,
      hS.eq (F.spacelike j) (F.spacelike i), (hpair i).2, (hpair j).2, mul_zero, zero_add,
      add_zero] at hv
    dsimp only [c] at hv
    ring_nf at hv; rw [hr2] at hv; linarith

/-- **Full-null-cone polarization lemma** (`\eqref{eq:jacobson}` algebraic core): a symmetric
bilinear form `S` at `x` vanishes on all null vectors `g_x(v, v) = 0` iff `S = c • g_x`. -/
theorem eq_smul_metric_of_apply_null_eq_zero {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : M) {S : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hS : S.IsSymm) :
    (∀ v : TangentSpace I x, g x v v = 0 → S v v = 0) ↔
      ∃ c : ℝ, ∀ u w : TangentSpace I x, S u w = c * g x u w :=
  ⟨fun h ↦ (eq_smul_metric_of_apply_pastLightlike_eq_zero hg τ x hS).1
    fun v ↦ h v.val ((isPastLightlikeVector_iff τ x v.val).1 v.property).1,
   fun ⟨c, hc⟩ v hv ↦ by rw [hc, hv, mul_zero]⟩

/-- **Lorentzian fixed-norm timelike Lagrange multiplier lemma** (Section 5, Eqs. `(5.3)`–`(5.4)`):
for `C > 0`, a symmetric bilinear form `S` vanishes on every perturbation `w` metric-orthogonal to
`u` along `{u | g_x(u, u) = -C}` iff `S` is a scalar multiple of `g_x`. -/
theorem eq_smul_metric_of_ortho_timelike_sphere {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (x : M) {C : ℝ} (hC : 0 < C)
    {S : LinearMap.BilinForm ℝ (TangentSpace I x)} (hS : S.IsSymm) :
    (∀ u w : TangentSpace I x, g x u u = -C → g x u w = 0 → S u w = 0) ↔
      ∃ c : ℝ, ∀ v₁ v₂ : TangentSpace I x, S v₁ v₂ = c * g x v₁ v₂ := by
  refine ⟨fun hortho ↦ ?_, fun ⟨c, hc⟩ u w _ huw ↦ by rw [hc, huw, mul_zero]⟩
  obtain ⟨F⟩ := exists_lorentzOrthonormalFrame hg τ x
  let c : ℝ := -S F.timelike F.timelike
  have hsC_pos : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hs2C_pos : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.2 (by positivity)
  have hsC_sq : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt hC.le
  have hs2C_sq : Real.sqrt (2 * C) * Real.sqrt (2 * C) = 2 * C :=
    Real.mul_self_sqrt (by positivity)
  have h0i (i : Fin n) : S F.timelike (F.spacelike i) = 0 := by
    have h0 := hortho (Real.sqrt C • F.timelike) (F.spacelike i)
      (by simp only [map_smul, smul_apply, smul_eq_mul, F.timelike_sq]; nlinarith)
      (by simp [F.timelike_ortho i])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hsC_pos.ne'
  refine ⟨c, eq_smul_metric_of_frame_entries hg F hS c (by ring) h0i fun i j ↦ ?_⟩
  let u : TangentSpace I x := Real.sqrt (2 * C) • F.timelike + Real.sqrt C • F.spacelike i
  have hu_norm : g x u u = -C := by
    simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, F.timelike_sq,
      F.timelike_ortho i, g.apply_comm x (F.spacelike i) F.timelike, F.spacelike_ortho i i,
      ite_true]; nlinarith
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    let w : TangentSpace I x := Real.sqrt C • F.timelike + Real.sqrt (2 * C) • F.spacelike i
    have h0 := hortho u w hu_norm (by
      simp only [u, w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, F.timelike_sq,
        F.timelike_ortho i, g.apply_comm x (F.spacelike i) F.timelike, F.spacelike_ortho i i,
        ite_true]; ring)
    simp only [u, w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h0i i, hS.eq (F.spacelike i) F.timelike, mul_zero, add_zero, zero_add] at h0
    have hprod_pos : 0 < Real.sqrt (2 * C) * Real.sqrt C := mul_pos hs2C_pos hsC_pos
    dsimp only [c]; nlinarith
  · simp only [hij, ite_false]
    have h0 := hortho u (F.spacelike j) hu_norm (by
      simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, F.timelike_ortho j,
        F.spacelike_ortho i j, hij, ite_false, mul_zero, add_zero])
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h0i j, mul_zero, zero_add] at h0
    exact (mul_eq_zero.1 h0).resolve_left hsC_pos.ne'

end LorentzianPolarization

/-! ### 2. Einstein Tensor, Shared Divergence Calculus, Bianchi Identity & Jacobson Recovery -/

section BianchiAndJacobson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **Einstein tensor** `G_{μν} = R_{μν} - (1/2) R g_{μν}` of a smooth connection `cov` and
nondegenerate metric `g` at `x : M`, as a continuous bilinear form. -/
def einsteinTensor [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (cov.ricciTensor x).toContinuousBilinearMap - ((1 / 2 : ℝ) * g.scalarCurvature cov x) • g x

theorem einsteinTensor_def [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    einsteinTensor g cov x =
      (cov.ricciTensor x).toContinuousBilinearMap -
        ((1 / 2 : ℝ) * g.scalarCurvature cov x) • g x := by rfl

@[simp, grind =]
theorem einsteinTensor_apply [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    einsteinTensor g cov x u v =
      cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v := by
  simp [einsteinTensor_def]

/-- For a Levi-Civita connection of `g`, the Einstein tensor is symmetric. -/
theorem einsteinTensor_comm [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (u v : TangentSpace I x) :
    einsteinTensor g cov x u v = einsteinTensor g cov x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hcov.ricciTensor_comm x u v, g.apply_comm x u v]

/-- `IsSymm` wrapper for `einsteinTensor` of a Levi-Civita connection. -/
theorem einsteinTensor_isSymm [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    (einsteinTensor g cov x).toBilinForm.IsSymm := ⟨einsteinTensor_comm hcov x⟩

/-- The **Einstein field equation** `G_{μν} + Λ g_{μν} = κ T_{μν}` (`\eqref{eq:einstein}`). -/
def IsEinsteinFieldEquation [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (κ Λ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), einsteinTensor g cov x u v + Λ * g x u v = κ * T x u v

theorem isEinsteinFieldEquation_def [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (κ Λ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsEinsteinFieldEquation g cov κ Λ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        einsteinTensor g cov x u v + Λ * g x u v = κ * T x u v := by rfl

@[simp, grind =]
theorem isEinsteinFieldEquation_iff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (κ Λ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsEinsteinFieldEquation g cov κ Λ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        einsteinTensor g cov x u v + Λ * g x u v = κ * T x u v := by rfl

/-- The metric trace `T = g^{μν} T_{μν}` of a bilinear tensor field `T` with respect to `g`. -/
def stressEnergyTrace (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm

theorem stressEnergyTrace_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    stressEnergyTrace g T x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm := by rfl

/-- Differentiability of the trace of a section of the tangent endomorphism bundle at `x`. -/
theorem mdifferentiableAt_trace_clm
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x) :
    MDiffAt (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x
  have hnear : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y)) :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
      TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy _
  have hcoeff (i) : MDiffAt (fun y ↦ e.localFrameCoeff I b i y (A y (e.localFrame b i y))) x :=
    mdifferentiableAt_localFrameCoeff b hx (hA.clm_bundle_apply
      ((contMDiffAt_localFrame_of_mem (n := 1) e b i hx).mdifferentiableAt one_ne_zero)) i
  have hsum : MDiffAt (fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y))) x := by
    rw [show (fun y ↦ ∑ i, e.localFrameCoeff I b i y (A y (e.localFrame b i y))) =
        ∑ i, fun y ↦ e.localFrameCoeff I b i y (A y (e.localFrame b i y)) by ext y; simp]
    exact MDifferentiableAt.sum fun i _ ↦ hcoeff i
  exact hsum.congr_of_eventuallyEq hnear

/-- Additivity of `g.divBilin cov` for pointwise-differentiable bilinear form fields. -/
theorem divBilin_add_of_mdiffAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y + B₂ y) x z =
      g.divBilin cov B₁ x z + g.divBilin cov B₂ x z := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis cov _ x b z, g.divBilin_eq_sum_dualBasis cov B₁ x b z,
    g.divBilin_eq_sum_dualBasis cov B₂ x b z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB₁₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B₁ y + B₂ y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ (hB₁ hσ hτ).add (hB₂ hσ hτ)
  rw [cov.derivBilinearTensor_apply_eq_extend hB₁₂, cov.derivBilinearTensor_apply_eq_extend hB₁,
    cov.derivBilinearTensor_apply_eq_extend hB₂]
  have h1 := hB₁ (FiberBundle.mdifferentiableAt_extend I E (b i))
    (FiberBundle.mdifferentiableAt_extend I E z)
  have h2 := hB₂ (FiberBundle.mdifferentiableAt_extend I E (b i))
    (FiberBundle.mdifferentiableAt_extend I E z)
  have hfun : (fun y ↦ (B₁ y + B₂ y) (FiberBundle.extend E (b i) y)
      (FiberBundle.extend E z y)) =
      (fun y ↦ B₁ y (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y)) +
      (fun y ↦ B₂ y (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y)) := rfl
  rw [hfun, mvfderiv_add h1 h2]
  simp only [add_apply]; ring

/-- Leibniz rule for `g.divBilin cov` under scalar multiplication `y ↦ φ y • B y`. -/
theorem divBilin_fun_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {φ : M → ℝ} {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hφ : MDiffAt φ x)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ φ y • B y) x z =
      B x (g.sharp x (mvfderiv I φ x)) z + φ x * g.divBilin cov B x z := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hφB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (φ y • B y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ hφ.mul (hB hσ hτ)
  have hterm (i) : cov.derivBilinearTensor (fun y ↦ φ y • B y) x (b i) z (d i) =
      mvfderiv I φ x (d i) * B x (b i) z + φ x * cov.derivBilinearTensor B x (b i) z (d i) := by
    have hBi := hB (FiberBundle.mdifferentiableAt_extend I E (b i))
      (FiberBundle.mdifferentiableAt_extend I E z)
    have hprod : (fun y ↦ (φ y • B y) (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y)) =
        φ * fun y ↦ B y (FiberBundle.extend E (b i) y) (FiberBundle.extend E z y) := rfl
    rw [cov.derivBilinearTensor_apply_eq_extend hφB, cov.derivBilinearTensor_apply_eq_extend hB,
      hprod, mvfderiv_mul hφ hBi]
    simp only [add_apply, smul_apply, smul_eq_mul, FiberBundle.extend_apply_self]; ring
  have hgrad_sum : ∑ i, mvfderiv I φ x (d i) • b i = g.sharp x (mvfderiv I φ x) := by
    rw [g.eq_sharp_iff]
    intro w
    rw [← d.sum_repr w]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hbd (j i) : g x (b i) (d j) = if j = i then 1 else 0 := by
      rw [g.apply_comm]
      simpa [eq_comm] using
        LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b j i
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      change mvfderiv I φ x (d i) * g x (b i) (d j) = 0
      rw [hbd j i, ite_eq_right (fun h ↦ absurd h.symm hij), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    change mvfderiv I φ x (d j) * g x (b j) (d j) = mvfderiv I φ x (d j)
    rw [hbd j j]
    split_ifs with h
    · exact mul_one _
    · exact absurd rfl h
  rw [g.divBilin_eq_sum_dualBasis cov _ x b z, g.divBilin_eq_sum_dualBasis cov B x b z]
  change ∑ i, cov.derivBilinearTensor (fun y ↦ φ y • B y) x (b i) z (d i) =
    B x (g.sharp x (mvfderiv I φ x)) z + φ x * ∑ i, cov.derivBilinearTensor B x (b i) z (d i)
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← hgrad_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]

/-- Subtractivity of `g.divBilin cov` for pointwise-differentiable bilinear form fields. -/
theorem divBilin_sub_of_mdiffAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y - B₂ y) x z =
      g.divBilin cov B₁ x z - g.divBilin cov B₂ x z := by
  have heq : (fun y ↦ B₁ y - B₂ y) = fun y ↦ B₁ y + (-1 : ℝ) • B₂ y := by
    ext y u v; simp [sub_eq_add_neg]
  have hneg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ ((-1 : ℝ) • B₂ y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    mdifferentiableAt_const.mul (hB₂ hσ hτ)
  rw [heq, divBilin_add_of_mdiffAt g cov hB₁ hneg,
    divBilin_fun_smul g cov mdifferentiableAt_const hB₂]
  simp [mvfderiv_const, sub_eq_add_neg]

/-- Metric divergence of a scalar multiple of the metric: `div_g(φ g) = dφ`. -/
theorem divBilin_smul_metric {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) {φ : M → ℝ} {x : M} (hφ : MDiffAt φ x)
    (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ φ y • g y) x z = mvfderiv I φ x z := by
  have hg_zero : g.divBilin cov g x z = 0 := by
    let b := Module.finBasis ℝ (TangentSpace I x)
    rw [g.divBilin_eq_sum_dualBasis cov g x b z,
      (g.isMetricCompatible_iff_derivBilinearTensor_eq_zero.1 hcov) x]
    simp
  rw [divBilin_fun_smul g cov hφ (fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_apply h₁ h₂),
    hg_zero, mul_zero, add_zero, g.apply_sharp_apply]; rfl

private def ricCLM [T2Space M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  (cov.ricciTensor y).toContinuousBilinearMap

private def ricOpCLM [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y :=
  (g y).inverse.comp (ricCLM cov y)

private theorem contMDiff_ricOpCLM [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (ricOpCLM g cov y)) := by
  have hRic : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w →L[ℝ] Trivial M ℝ w)
        y (ricCLM cov y)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun Y hY w ↦ contMDiffAt_totalSpace_iff.2
      ⟨contMDiffAt_id, ?_⟩
    simpa [Trivial.eq_trivialization, ricCLM, LinearMap.toContinuousBilinearMap_apply] using
      cov.contMDiffAt_ricciTensor_apply (hX w) (hY w)
  exact g.contMDiff_inverse.clm_bundle_comp hRic

private theorem ricOpCLM_apply_eq_ricciOp [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (y : M) (u : TangentSpace I y) :
    ricOpCLM g cov y u = g.ricciOp cov y u := by
  rw [ricOpCLM, ContinuousLinearMap.comp_apply, g.inverse_apply, eq_comm, g.eq_sharp_iff]
  intro v; exact g.apply_ricciOp_apply cov y u v

private theorem scalarCurvature_eq_trace_ricOpCLM [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    g.scalarCurvature cov =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (ricOpCLM g cov y).toLinearMap := by
  funext y; rw [g.scalarCurvature_eq_trace_ricciOp]; congr 1; ext u
  exact (ricOpCLM_apply_eq_ricciOp g cov y u).symm

/-- Smoothness of `g.scalarCurvature cov` for any smooth connection `cov` on `[T2Space M]`. -/
theorem contMDiff_scalarCurvature_of_smooth [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  have hnear : g.scalarCurvature cov =ᶠ[𝓝 x₀]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (ricOpCLM g cov y (e.localFrame b i y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    rw [scalarCurvature_eq_trace_ricOpCLM]; dsimp only
    exact TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (ricOpCLM g cov y).toLinearMap
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, e.localFrameCoeff I b i y (ricOpCLM g cov y (e.localFrame b i y))) x₀ :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_localFrameCoeff b hx₀
      ((contMDiff_ricOpCLM g cov x₀).clm_bundle_apply
        (contMDiffAt_localFrame_of_mem (n := ∞) e b i hx₀)) i
  exact hsum.congr_of_eventuallyEq hnear

private theorem apply_derivCurvatureTensor_eq_neg [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (x : M) (d₀ u v s t : TangentSpace I x) :
    g x (cov.derivCurvatureTensor cov x d₀ u v s) t =
      -g x s (cov.derivCurvatureTensor cov x d₀ u v t) := by
  obtain ⟨D, _, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ d₀
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ s
  obtain ⟨τ, hτ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ t
  have hfun : (fun y ↦ g y (cov.curvatureOperator U W σ y) (τ y)) =
      -(fun y ↦ g y (σ y) (cov.curvatureOperator U W τ y)) := funext fun y ↦ by
    rw [Pi.neg_apply, ← cov.curvatureTensor_apply y hU hW hσ,
      ← cov.curvatureTensor_apply y hU hW hτ]
    exact hcov.apply_curvatureTensor_eq_neg y _ _ _ _
  have hd := congrArg (fun f ↦ mvfderiv I f x (D x)) hfun
  rw [hcov.mvfderiv_eq ((cov.contMDiff_curvatureOperator hU hW hσ).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp)) (D x),
    mvfderiv_neg, neg_apply,
    hcov.mvfderiv_eq (hσ.mdifferentiableAt (by simp))
      ((cov.contMDiff_curvatureOperator hU hW hτ).mdifferentiableAt (by simp)) (D x)] at hd
  rw [← cov.curvatureTensor_apply x hU hW hσ, ← cov.curvatureTensor_apply x hU hW hτ] at hd
  rw [cov.derivCurvatureTensor_apply cov x (D x) hU hW hσ,
    cov.derivCurvatureTensor_apply cov x (D x) hU hW hτ]
  simp only [map_sub, sub_apply, hcov.apply_curvatureTensor_eq_neg] at hd ⊢
  linarith

private theorem apply_derivCurvatureTensor_swap_pairs [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (d₀ u v w z : TangentSpace I x) :
    g x (cov.derivCurvatureTensor cov x d₀ u v w) z =
      g x (cov.derivCurvatureTensor cov x d₀ w z u) v := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hexp (A B C S : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) (hS : CMDiff ∞ (T% S)) :
      g x (cov.derivCurvatureTensor cov x d₀ (A x) (B x) (C x)) (S x) =
        mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (S y)) x d₀ -
          g x (cov.curvatureTensor x (cov A x d₀) (B x) (C x)) (S x) -
          g x (cov.curvatureTensor x (A x) (cov B x d₀) (C x)) (S x) -
          g x (cov.curvatureTensor x (A x) (B x) (cov C x d₀)) (S x) -
          g x (cov.curvatureTensor x (A x) (B x) (C x)) (cov S x d₀) := by
    have hfun : (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (S y)) =
        fun y ↦ g y (cov.curvatureOperator A B C y) (S y) :=
      funext fun y ↦ by rw [cov.curvatureTensor_apply y hA hB hC]
    have hd := hcov.mvfderiv_eq
      ((cov.contMDiff_curvatureOperator hA hB hC).mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp)) d₀
    rw [cov.derivCurvatureTensor_apply cov x d₀ hA hB hC, hfun, hd,
      ← cov.curvatureTensor_apply x hA hB hC]
    simp only [map_sub, sub_apply]; ring
  have hs (y) (a b c q : TangentSpace I y) := hcov.apply_curvatureTensor_swap_pairs ht y a b c q
  have hpair : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (Z y)) =
      fun y ↦ g y (cov.curvatureTensor y (W y) (Z y) (U y)) (V y) :=
    funext fun y ↦ hs y _ _ _ _
  rw [hexp U V W Z hU hV hW hZ, hexp W Z U V hW hZ hU hV, hpair,
    hs x (cov U x d₀), hs x (U x) (cov V x d₀),
    hs x (U x) (V x) (cov W x d₀), hs x (U x) (V x) (W x) (cov Z x d₀)]
  ring

/-- **Pseudo-Riemannian twice-contracted second Bianchi identity**: for any smooth torsion-free
connection `cov` compatible with `g`, `2 div_g Ric = d Scal`. -/
theorem two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    2 * g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature cov) x v := by
  have hRicOp_md : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (ricOpCLM g cov y)) x :=
    (contMDiff_ricOpCLM g cov x).mdifferentiableAt (by simp)
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have htr_b (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) L = ∑ i, g x (L (b i)) (d i) := by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
    rfl
  have htr_d (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
      LinearMap.trace ℝ (TangentSpace I x) L = ∑ i, g x (L (d i)) (b i) := by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    rfl
  have hRic_comm (u w : TangentSpace I x) :
      cov.derivRicciTensor x u w = cov.derivRicciTensor x w u := by
    rw [cov.derivRicciTensor_def]
    exact cov.derivBilinearTensor_apply_comm
      (fun y a c ↦ hcov.ricciTensor_comm ht y a c) u w
  have hsub1 (u w : TangentSpace I x) :
      ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) u w) v =
        cov.derivRicciTensor x u w v - cov.derivRicciTensor x u v w := by
    have hterm (i) : g x (cov.derivCurvatureTensor cov x (b i) (d i) u w) v =
        -g x (cov.derivCurvatureTensor cov x (b i) w v u) (d i) := by
      rw [apply_derivCurvatureTensor_swap_pairs hcov ht x (b i) (d i) u w v,
        apply_derivCurvatureTensor_eq_neg hcov x (b i) w v (d i) u, g.apply_comm]
    simp_rw [hterm, Finset.sum_neg_distrib]
    have htr := cov.trace_derivCurvatureTensor_eq_sub ht x w v u
    rw [htr_b] at htr
    simp only [LinearMap.flip_apply] at htr
    rw [htr, hRic_comm v u, hRic_comm w u]; ring
  have hd_scal : mvfderiv I (g.scalarCurvature cov) x v =
      ∑ j, cov.derivRicciTensor x (b j) (d j) v := by
    rw [scalarCurvature_eq_trace_ricOpCLM, cov.mvfderiv_trace_eq_trace_hom hRicOp_md v, htr_b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBQ : ∀ y p q, ricCLM cov y p q = g y (ricOpCLM g cov y p) q := fun y p q ↦ by
      rw [ricOpCLM_apply_eq_ricciOp, g.apply_ricciOp_apply]; rfl
    change g x ((cov.hom cov (ricOpCLM g cov) x v) (b j)) (d j) = _
    rw [← hcov.derivBilinearTensor_eq_apply_hom hRicOp_md hBQ v (b j) (d j)]
    change cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x
        (b j) (d j) v = _
    rw [← cov.derivRicciTensor_def]
  have hdiv_ric : g.divBilin cov (ricCLM cov) x v =
      ∑ j, cov.derivRicciTensor x (b j) v (d j) := by
    rw [g.divBilin_eq_sum_dualBasis cov (ricCLM cov) x b v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cov.derivRicciTensor_def]; rfl
  have hdiv_ric_symm : ∑ i, cov.derivRicciTensor x (d i) v (b i) =
      g.divBilin cov (ricCLM cov) x v := by
    let β : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun p q ↦ cov.derivRicciTensor x p v q) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have h1 := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (g x).toBilinForm
      (g.nondegenerate x) β b
    have h2 := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x)
      (g.nondegenerate x) β b
    rw [hdiv_ric]; exact h1.symm.trans h2
  have hA : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) (b j) (d j)) v =
      mvfderiv I (g.scalarCurvature cov) x v - g.divBilin cov (ricCLM cov) x v := by
    simp_rw [hsub1, Finset.sum_sub_distrib, ← hd_scal, ← hdiv_ric]
  have hB : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) (b j) (d j)) v =
      g.divBilin cov (ricCLM cov) x v := by
    simp_rw [apply_derivCurvatureTensor_swap_pairs hcov ht x (b _) (d _) (b _) (d _) v]
    rw [Finset.sum_comm]
    have hinner (i) : ∑ j, g x (cov.derivCurvatureTensor cov x (b i) (d j) v (d i)) (b j) =
        cov.derivRicciTensor x (d i) v (b i) := by
      rw [hRic_comm (d i) v, cov.derivRicciTensor_eq_trace, htr_d]; rfl
    simp_rw [hinner, hdiv_ric_symm]
  change 2 * g.divBilin cov (ricCLM cov) x v = _
  linarith

/-- **Divergence-freeness of the Einstein tensor** (`∇^μ G_{μν} = 0`). -/
theorem divBilin_einsteinTensor_eq_zero [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    g.divBilin cov (einsteinTensor g cov) x = 0 := by
  ext z
  simp only [LinearMap.zero_apply]
  have hE_eq : einsteinTensor g cov =
      fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap -
        ((1 / 2 : ℝ) * g.scalarCurvature cov y) • g y := rfl
  have hScal_mdiff : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) x :=
    mdifferentiableAt_const.mul
      ((contMDiff_scalarCurvature_of_smooth g cov x).mdifferentiableAt (by simp))
  rw [hE_eq, divBilin_sub_of_mdiffAt g cov
      (fun _ _ h₁ h₂ ↦ by
        simpa only [LinearMap.toContinuousBilinearMap_apply] using
          cov.mdifferentiableAt_ricciTensor_apply h₁ h₂)
      (fun _ _ h₁ h₂ ↦ hScal_mdiff.mul (g.mdifferentiableAt_apply h₁ h₂)) z,
    divBilin_smul_metric hcov.isMetricCompatible hScal_mdiff z]
  have hmv : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) x z =
      (1 / 2 : ℝ) * mvfderiv I (g.scalarCurvature cov) x z := by
    change mvfderiv I ((1 / 2 : ℝ) • g.scalarCurvature cov) x z = _
    rw [TauCeti.mvfderiv_const_smul_field]; rfl
  have hb := two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature hcov.isMetricCompatible
    hcov.torsion x z
  rw [hmv]; linarith

/-- Pointwise evaluation form of `divBilin_einsteinTensor_eq_zero`. -/
theorem divBilin_einsteinTensor_eq_zero_apply [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (z : TangentSpace I x) :
    g.divBilin cov (einsteinTensor g cov) x z = 0 :=
  congrArg (· z) (divBilin_einsteinTensor_eq_zero hcov x)

private theorem exists_cosmologicalConstant_of_pointwise_smul [T2Space M] [PreconnectedSpace M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT_diff : ∀ x ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
      MDiffAt (fun y ↦ T y (σ y) (τ' y)) x)
    (hT_div : ∀ x : M, g.divBilin cov T x = 0)
    (hsmul : ∀ x : M, ∃ c : ℝ, ∀ u w : TangentSpace I x,
      cov.ricciTensor x u w - κ * T x u w = c * g x u w) :
    ∃ Λ : ℝ, IsEinsteinFieldEquation g cov κ Λ T := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    let f : M → ℝ := fun x ↦
      (cov.ricciTensor x (τ x) (τ x) - κ * T x (τ x) (τ x)) / g x (τ x) (τ x)
    have hf_eq (x : M) (u w : TangentSpace I x) :
        cov.ricciTensor x u w - κ * T x u w = f x * g x u w := by
      obtain ⟨c, hc⟩ := hsmul x
      have hc_val : f x = c := by
        dsimp only [f]; rw [hc (τ x) (τ x), mul_div_cancel_right₀ c (τ.timelike x).ne]
      rw [hc_val, hc u w]
    have hτ_mdiff (x : M) : MDiffAt (T% (fun y ↦ τ y)) x :=
      (τ.timeField.contMDiff x).mdifferentiableAt (by simp)
    have hf_mdiff : MDifferentiable I 𝓘(ℝ) f := fun x ↦
      ((cov.mdifferentiableAt_ricciTensor_apply (hτ_mdiff x) (hτ_mdiff x)).sub
        (mdifferentiableAt_const.mul (hT_diff x (hτ_mdiff x) (hτ_mdiff x)))).div
        (g.mdifferentiableAt_apply (hτ_mdiff x) (hτ_mdiff x)) (τ.timelike x).ne
    let Λfn : M → ℝ := fun x ↦ (1 / 2 : ℝ) * g.scalarCurvature cov x - f x
    have hΛ_mdiff : MDifferentiable I 𝓘(ℝ) Λfn := fun x ↦
      (mdifferentiableAt_const.mul
        ((contMDiff_scalarCurvature_of_smooth g cov x).mdifferentiableAt (by simp))).sub
        (hf_mdiff x)
    have hΛg : (fun y ↦ Λfn y • g y) = fun y ↦ κ • T y - einsteinTensor g cov y := by
      funext y; ext u w
      simp only [smul_apply, sub_apply, einsteinTensor_apply, smul_eq_mul, Λfn]
      linarith [hf_eq y u w]
    have hmf_zero (x : M) : mfderiv I 𝓘(ℝ) Λfn x = 0 := by
      rw [← TauCeti.mvfderiv_eq_zero_iff]; ext z
      rw [zero_apply, ← divBilin_smul_metric hcov.isMetricCompatible (hΛ_mdiff x) z, hΛg]
      have hκT : ∀ ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
          MDiffAt (fun y ↦ (κ • T y) (σ y) (τ' y)) x := fun σ τ' hσ hτ' ↦
        mdifferentiableAt_const.mul (hT_diff x hσ hτ')
      have hEin : ∀ ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
          MDiffAt (fun y ↦ einsteinTensor g cov y (σ y) (τ' y)) x := fun σ τ' hσ hτ' ↦ by
        have hfn : (fun y ↦ einsteinTensor g cov y (σ y) (τ' y)) =
            fun y ↦ cov.ricciTensor y (σ y) (τ' y) -
              (1 / 2 : ℝ) * g.scalarCurvature cov y * g y (σ y) (τ' y) :=
          funext fun y ↦ by simp [einsteinTensor_apply]
        rw [hfn]
        exact (cov.mdifferentiableAt_ricciTensor_apply hσ hτ').sub
          ((mdifferentiableAt_const.mul
            ((contMDiff_scalarCurvature_of_smooth g cov x).mdifferentiableAt (by simp))).mul
            (g.mdifferentiableAt_apply hσ hτ'))
      rw [divBilin_sub_of_mdiffAt g cov hκT hEin z, divBilin_einsteinTensor_eq_zero_apply hcov x z,
        sub_zero]
      let b := Module.finBasis ℝ (TangentSpace I x)
      have hκ_div : g.divBilin cov (fun y ↦ κ • T y) x z = κ * g.divBilin cov T x z := by
        rw [g.divBilin_eq_sum_dualBasis _ _ x b z, g.divBilin_eq_sum_dualBasis _ _ x b z,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [cov.derivBilinearTensor_apply_eq_extend hκT,
          cov.derivBilinearTensor_apply_eq_extend (hT_diff x)]
        have hfn : (fun y ↦ (κ • T y) (extend E (b i) y) (extend E z y)) =
            κ • fun y ↦ T y (extend E (b i) y) (extend E z y) := rfl
        rw [hfn, TauCeti.mvfderiv_const_smul_field]
        simp only [smul_apply, smul_eq_mul]; ring
      rw [hκ_div, hT_div x, LinearMap.zero_apply, mul_zero]
    refine ⟨Λfn x₀, fun x u v ↦ ?_⟩
    rw [← hΛ_mdiff.apply_eq_of_mfderiv_eq_zero hmf_zero x x₀, einsteinTensor_apply]
    dsimp only [Λfn]; linarith [hf_eq x u v]
  · exact ⟨0, fun x ↦ False.elim (hM ⟨x⟩)⟩

/-- **Jacobson's Bulk Recovery Theorem on the Past Light Cone** (Section 3, Eqs. `(3.1)` → `(3.2)`,
`\eqref{eq:jacobson}` → `\eqref{eq:einstein}`). -/
theorem exists_cosmologicalConstant_of_jacobson_pastLightCone [T2Space M] [PreconnectedSpace M]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT_symm : ∀ (x : M) (u v : TangentSpace I x), T x u v = T x v u)
    (hT_diff : ∀ x ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
      MDiffAt (fun y ↦ T y (σ y) (τ' y)) x)
    (hT_div : ∀ x : M, g.divBilin cov T x = 0)
    (hnull : ∀ (x : M) (v : PastLightConeFiber τ x),
      cov.ricciTensor x v.val v.val - κ * T x v.val v.val = 0) :
    ∃ Λ : ℝ, IsEinsteinFieldEquation g cov κ Λ T :=
  exists_cosmologicalConstant_of_pointwise_smul τ hcov κ hT_diff hT_div fun x ↦
    (eq_smul_metric_of_apply_pastLightlike_eq_zero hg τ x
      (S := cov.ricciTensor x - κ • (T x).toBilinForm)
      ⟨fun u w ↦ by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
          smul_eq_mul, hcov.ricciTensor_comm x u w, hT_symm x u w]⟩).1 (hnull x)

/-- **Jacobson's Bulk Recovery Theorem** (`\eqref{eq:jacobson}` → `\eqref{eq:einstein}`): full
null-cone version (`∀ n, g_x(n, n) = 0 → (R_{μν} - κ T_{μν}) n^μ n^ν = 0`). -/
theorem exists_cosmologicalConstant_of_jacobson_null [T2Space M] [PreconnectedSpace M]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT_symm : ∀ (x : M) (u v : TangentSpace I x), T x u v = T x v u)
    (hT_diff : ∀ x ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
      MDiffAt (fun y ↦ T y (σ y) (τ' y)) x)
    (hT_div : ∀ x : M, g.divBilin cov T x = 0)
    (hnull : ∀ (x : M) (v : TangentSpace I x), g x v v = 0 →
      cov.ricciTensor x v v - κ * T x v v = 0) :
    ∃ Λ : ℝ, IsEinsteinFieldEquation g cov κ Λ T :=
  exists_cosmologicalConstant_of_jacobson_pastLightCone hg τ hcov κ hT_symm hT_diff hT_div
    fun x v ↦ hnull x v.val ((isPastLightlikeVector_iff τ x v.val).1 v.property).1

/-- **Constrained Timelike Variation Recovery Theorem** (Section 5, Eqs. `(5.3)` → `(5.4)`). -/
theorem exists_cosmologicalConstant_of_ortho_timelike [T2Space M] [PreconnectedSpace M]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (κ : ℝ)
    {C : ℝ} (hC : 0 < C)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT_symm : ∀ (x : M) (u v : TangentSpace I x), T x u v = T x v u)
    (hT_diff : ∀ x ⦃σ τ' : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ') x →
      MDiffAt (fun y ↦ T y (σ y) (τ' y)) x)
    (hT_div : ∀ x : M, g.divBilin cov T x = 0)
    (hortho : ∀ (x : M) (u w : TangentSpace I x), g x u u = -C → g x u w = 0 →
      cov.ricciTensor x u w - κ * T x u w = 0) :
    ∃ Λ : ℝ, IsEinsteinFieldEquation g cov κ Λ T :=
  exists_cosmologicalConstant_of_pointwise_smul τ hcov κ hT_diff hT_div fun x ↦
    (eq_smul_metric_of_ortho_timelike_sphere hg τ x hC
      (S := cov.ricciTensor x - κ • (T x).toBilinForm)
      ⟨fun u w ↦ by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
          smul_eq_mul, hcov.ricciTensor_comm x u w, hT_symm x u w]⟩).1 (hortho x)

/-! ### 3. Flatness of 4D Minkowski Levi-Civita Connection -/

private theorem contMDiff_constSection_minkowski3 (w : MinkowskiSpace 3) :
    ContMDiff 𝓘(ℝ, MinkowskiSpace 3) (𝓘(ℝ, MinkowskiSpace 3).prod 𝓘(ℝ, MinkowskiSpace 3)) ∞
      (fun y : MinkowskiSpace 3 ↦
        TotalSpace.mk' (MinkowskiSpace 3) y
          ((tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) y).symm w)) := fun x₀ ↦
  (contMDiffAt_section_iff x₀).2 <|
    (contMDiffAt_const (c := w)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change ((trivializationAt (MinkowskiSpace 3)
          (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀)
          ⟨y, (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) y).symm w⟩).2 = w
        rw [trivializationAt_model_space_apply]; rfl)

local instance instContMDiffMinkowski3LeviCivita :
    ContMDiffCovariantDerivative (minkowskiMetric 3).leviCivitaConnection ∞ :=
  (minkowskiMetric 3).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

/-- Constant vector fields on 4D Minkowski space have vanishing Levi-Civita derivative. -/
theorem minkowski3_leviCivita_parallel (w x : MinkowskiSpace 3) :
    (minkowskiMetric 3).leviCivitaConnection (I := 𝓘(ℝ, MinkowskiSpace 3))
      (fun y : MinkowskiSpace 3 ↦ (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) y).symm w) x =
      0 := by
  let g := minkowskiMetric 3
  let I₀ := 𝓘(ℝ, MinkowskiSpace 3)
  let cov := g.leviCivitaConnection
  have hcov : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  let constSec : MinkowskiSpace 3 → Π y : MinkowskiSpace 3, TangentSpace I₀ y :=
    fun a y ↦ (tangentSpaceCastModel I₀ y).symm a
  have hmd (a : MinkowskiSpace 3) :
      MDifferentiableAt I₀ I₀.tangent (T% (constSec a)) x :=
    (contMDiff_constSection_minkowski3 a).mdifferentiableAt (by simp)
  have hpair (a b : MinkowskiSpace 3) :
      (fun y ↦ g y (constSec a y) (constSec b y)) = fun _ ↦ minkowskiBilin 3 a b :=
    funext fun _ ↦ rfl
  have hbr (a b : MinkowskiSpace 3) : VectorField.mlieBracket I₀ (constSec a) (constSec b) x = 0 :=
    VectorField.mlieBracket_const_model_space a b x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  apply (g.nondegenerate x).1
  intro z
  let v' : MinkowskiSpace 3 := tangentSpaceCastModel I₀ x v
  let z' : MinkowskiSpace 3 := tangentSpaceCastModel I₀ x z
  have hvx : constSec v' x = v := (tangentSpaceCastModel I₀ x).symm_apply_apply v
  have hzx : constSec z' x = z := (tangentSpaceCastModel I₀ x).symm_apply_apply z
  have h2 := hcov.two_apply_eq_koszul (hmd v') (hmd w) (hmd z')
  rw [hvx, hzx, g.koszul_apply, hpair, hpair, hpair,
    mvfderiv_const, mvfderiv_const, mvfderiv_const,
    hbr v' w, hbr v' z', hbr w z'] at h2
  simp only [zero_apply, map_zero, sub_zero, add_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h2
  exact h2

/-- The 4D Minkowski Levi-Civita connection has identically zero curvature tensor. -/
theorem minkowski3_leviCivita_curvatureTensor_eq_zero (x : MinkowskiSpace 3) :
    (minkowskiMetric 3).leviCivitaConnection.curvatureTensor x = 0 := by
  let g := minkowskiMetric 3
  let I₀ := 𝓘(ℝ, MinkowskiSpace 3)
  let cov := g.leviCivitaConnection
  have hcov : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  have hpar (a x' : MinkowskiSpace 3) :
      cov (fun y : MinkowskiSpace 3 ↦ (tangentSpaceCastModel I₀ y).symm a) x' = 0 :=
    minkowski3_leviCivita_parallel a x'
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  let u' : MinkowskiSpace 3 := tangentSpaceCastModel I₀ x u
  let v' : MinkowskiSpace 3 := tangentSpaceCastModel I₀ x v
  let w' : MinkowskiSpace 3 := tangentSpaceCastModel I₀ x w
  let U : Π y : MinkowskiSpace 3, TangentSpace I₀ y :=
    fun y ↦ (tangentSpaceCastModel I₀ y).symm u'
  let V : Π y : MinkowskiSpace 3, TangentSpace I₀ y :=
    fun y ↦ (tangentSpaceCastModel I₀ y).symm v'
  let W : Π y : MinkowskiSpace 3, TangentSpace I₀ y :=
    fun y ↦ (tangentSpaceCastModel I₀ y).symm w'
  have hU := contMDiff_constSection_minkowski3 u'
  have hV := contMDiff_constSection_minkowski3 v'
  have hW := contMDiff_constSection_minkowski3 w'
  have hbr : VectorField.mlieBracket I₀ U V x = 0 := by
    have ht := (cov.torsion_eq_zero_iff.1 hcov.torsion)
      (hU.mdifferentiable (by simp) x) (hV.mdifferentiable (by simp) x)
    rw [← ht, show cov V x = 0 from hpar v' x, show cov U x = 0 from hpar u' x]; simp
  have hUx : U x = u := (tangentSpaceCastModel I₀ x).symm_apply_apply u
  have hVx : V x = v := (tangentSpaceCastModel I₀ x).symm_apply_apply v
  have hWx : W x = w := (tangentSpaceCastModel I₀ x).symm_apply_apply w
  rw [← hUx, ← hVx, ← hWx, cov.curvatureTensor_apply x hU hV hW, curvatureOperator_apply]
  have h0U : (fun y ↦ cov W y (U y)) = fun _ ↦ (0 : TangentSpace I₀ _) :=
    funext fun y ↦ by rw [show cov W y = 0 from hpar w' y]; simp
  have h0V : (fun y ↦ cov W y (V y)) = fun _ ↦ (0 : TangentSpace I₀ _) :=
    funext fun y ↦ by rw [show cov W y = 0 from hpar w' y]; simp
  rw [h0U, h0V, hbr, map_zero, show (fun _ : MinkowskiSpace 3 ↦ (0 : TangentSpace I₀ _)) = 0
      from rfl, cov.zero]
  simp

end BianchiAndJacobson

end Papers.arxiv_2407_13317
end
