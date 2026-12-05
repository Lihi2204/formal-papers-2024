module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import Papers.arxiv_2403_05733.HyperinterpolationBounds
public import Papers.arxiv_2403_05733.HyperinterpolationVariants
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radius-$r$ Sphere Scaling, Numerical Test Integrands, Eq. `(H1)` Witness, and Domain Realization

Formalization of the radius-$r$ surface-measure scaling, benchmark test integrands, Eq. `(H1)`
outer-sum discrepancy witness, positive exact cubature existence on compact domains with nonempty
interior, and joint intended-domain realization over a simple spherical polygon from Sections 2–3 of
Alvise Sommariva, *"Numerical cubature and hyperinterpolation over Spherical Polygons"*
(`arXiv:2403.05733`, `sphpoly.tex`):

1. **Radius-$r$ sphere scaling**: rescaling of $2$-dimensional Hausdorff measure and surface
   integrals from a sphere of radius $r > 0$ (and scaled domain `scaledSphereSet r Ω`) to the
   unit sphere `S²`, plus cubature rule transport.
2. **Test integrands**: the six numerical test integrands `testF1`–`testF6` and the noisy-data
   integrand `testNoisyIntegrand`, certifying degree-`6` polynomial exactness and reproduction for
   `testF1`, real-analyticity (`ContDiff ℝ ⊤`) for `testF2`, `testF3`, `testF4`, and
   `testNoisyIntegrand`, `ContDiff ℝ 1` for `testF5`, and `ContDiff ℝ 2` for `testF6`.
3. **Eq. `(H1)` counterexample & joint intended-domain witness**: `eq_H1_counterexample` on
   `lebedevAxialRule6`, positive internal-node exact cubature existence on compact domains with
   nonempty interior, and `joint_intended_domain_realization` instantiating all main cubature, QR,
   hyperinterpolation, and variant theorems jointly on the lifted simple spherical polygon
   `witnessPlanarTriangle`.

## Main declarations

* `Papers.arxiv_2403_05733.scaledSphereSet`,
  `Papers.arxiv_2403_05733.euclideanHausdorffMeasure_restrict_scaledSphereSet`,
  `Papers.arxiv_2403_05733.integrableOn_scaledSphereSet_iff`,
  `Papers.arxiv_2403_05733.setIntegral_scaledSphereSet_eq`,
  `Papers.arxiv_2403_05733.setIntegral_sphere_finThree_eq`,
  `Papers.arxiv_2403_05733.isExactOfDegree_scaledSphereSet_of_isExactOfDegreeOn`.
* `Papers.arxiv_2403_05733.testF1`, `Papers.arxiv_2403_05733.testF2`,
  `Papers.arxiv_2403_05733.testF3`, `Papers.arxiv_2403_05733.testF4`,
  `Papers.arxiv_2403_05733.testF5`, `Papers.arxiv_2403_05733.testF6`,
  `Papers.arxiv_2403_05733.testNoisyIntegrand`.
* `Papers.arxiv_2403_05733.eq_H1_counterexample`,
  `Papers.arxiv_2403_05733.exists_pos_exactQuadrature_on_compact_nonempty_interior`,
  `Papers.arxiv_2403_05733.joint_intended_domain_realization`.

## Source correspondence

* `sphpoly.tex` (`Section 2.1`, radius-`r` scaling & test
  integrands `f_1`–`f_6`; `Section 3`, Eq. `(H1)` and noisy integrand).

## Formalization Notes

* `sphpoly.tex` (`Section 3`, Eq. `(H1)`): the outer summation
  upper limit of the kernel form is printed as `N_n` rather than `M`; `eq_H1_counterexample` gives
  an explicit counterexample on `lebedevAxialRule6` (`M = 6 > N_1 = 4`) where the truncated sum
  vanishes identically while the exact hyperinterpolant equals `1 / 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Radius-$r$ Sphere Scaling -/

section RadiusRSphereScaling

/-- Image of a unit-sphere subset `Ω ⊆ S²` on the radius-`r` sphere `r • u` in `E3`. -/
def scaledSphereSet (r : ℝ) (Ω : Set (Metric.sphere (0 : E3) 1)) : Set E3 :=
  (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) '' Ω

/-- Definitional unfolding of `scaledSphereSet`. -/
theorem scaledSphereSet_def (r : ℝ) (Ω : Set (Metric.sphere (0 : E3) 1)) :
    scaledSphereSet r Ω = (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) '' Ω := rfl

/-- Membership characterization for `scaledSphereSet`. -/
@[simp, grind =]
theorem mem_scaledSphereSet_iff {r : ℝ} {Ω : Set (Metric.sphere (0 : E3) 1)} {y : E3} :
    y ∈ scaledSphereSet r Ω ↔ ∃ u ∈ Ω, r • (u : E3) = y := Iff.rfl

/-- Every point in `scaledSphereSet r Ω` lies on `Metric.sphere (0 : E3) r` when `0 ≤ r`. -/
theorem scaledSphereSet_subset_sphere {r : ℝ} (hr : 0 ≤ r)
    (Ω : Set (Metric.sphere (0 : E3) 1)) :
    scaledSphereSet r Ω ⊆ Metric.sphere (0 : E3) r := by
  rintro _ ⟨u, _, rfl⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere u, mul_one]

/-- When `0 < r`, `scaledSphereSet r Set.univ = Metric.sphere (0 : E3) r`. -/
theorem scaledSphereSet_univ {r : ℝ} (hr : 0 < r) :
    scaledSphereSet r Set.univ = Metric.sphere (0 : E3) r := by
  refine subset_antisymm (scaledSphereSet_subset_sphere hr.le Set.univ) fun y hy ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hy
  let u : Metric.sphere (0 : E3) 1 :=
    ⟨r⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hy,
        inv_mul_cancel₀ hr.ne']⟩
  exact ⟨u, Set.mem_univ u, smul_inv_smul₀ hr.ne' y⟩

private lemma measurableEmbedding_scaleSphere {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) :=
  (Homeomorph.smulOfNeZero r hr).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)

/-- **Hausdorff measure pushforward on `scaledSphereSet r Ω`**: for `0 < r` and `Ω ⊆ S²`, the
`2`-dimensional Hausdorff measure restricted to `scaledSphereSet r Ω` is `ENNReal.ofReal r ^ 2`
times the pushforward of `volume.toSphere.restrict Ω` under `u ↦ r • u.1`. -/
theorem euclideanHausdorffMeasure_restrict_scaledSphereSet {r : ℝ} (hr : 0 < r)
    (Ω : Set (Metric.sphere (0 : E3) 1)) :
    (μHE[2] : Measure E3).restrict (scaledSphereSet r Ω) =
      ENNReal.ofReal r ^ 2 •
        ((volume : Measure E3).toSphere.restrict Ω).map
          (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) := by
  let φ : Metric.sphere (0 : E3) 1 → E3 := fun u ↦ r • (u : E3)
  have hφ_emb : MeasurableEmbedding φ := measurableEmbedding_scaleSphere hr.ne'
  have hsph_res :
      (μHE[2] : Measure E3).restrict (Metric.sphere (0 : E3) r) =
        ENNReal.ofReal r ^ 2 • (volume : Measure E3).toSphere.map φ := by
    have h1 := TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (E := E3) 2 0 hr
    have h2 : (μHE[2] : Measure E3).restrict (Metric.sphere (0 : E3) 1) =
        (volume : Measure E3).toSphere.map Subtype.val := by
      simpa [finrank_euclideanSpace_fin] using
        TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E3)
    have hcomp : ((fun u : E3 ↦ (0 : E3) + r • u) ∘ Subtype.val) = φ := by
      ext1 u; simp [φ]
    rw [h1, h2, Measure.map_map (by fun_prop) measurable_subtype_coe, hcomp]
  have hsub : scaledSphereSet r Ω ⊆ Metric.sphere (0 : E3) r :=
    scaledSphereSet_subset_sphere hr.le Ω
  calc (μHE[2] : Measure E3).restrict (scaledSphereSet r Ω)
      = ((μHE[2] : Measure E3).restrict (Metric.sphere (0 : E3) r)).restrict
          (scaledSphereSet r Ω) := (Measure.restrict_restrict_of_subset hsub).symm
    _ = (ENNReal.ofReal r ^ 2 • (volume : Measure E3).toSphere.map φ).restrict
          (scaledSphereSet r Ω) := by rw [hsph_res]
    _ = ENNReal.ofReal r ^ 2 • ((volume : Measure E3).toSphere.map φ).restrict (φ '' Ω) := by
          rw [Measure.restrict_smul, scaledSphereSet_def]
    _ = ENNReal.ofReal r ^ 2 • ((volume : Measure E3).toSphere.restrict Ω).map φ := by
          congr 1
          ext s hs
          rw [Measure.restrict_apply hs, hφ_emb.map_apply, Measure.map_apply hφ_emb.measurable hs,
            Measure.restrict_apply (hφ_emb.measurable hs), Set.preimage_inter,
            Set.preimage_image_eq _ hφ_emb.injective]

/-- **Integrability scaling on `scaledSphereSet r Ω`**: for `0 < r` and `Ω ⊆ S²`, `f` is
`μHE[2]`-integrable on `scaledSphereSet r Ω` iff `u ↦ f (r • u.1)` is
`volume.toSphere`-integrable on `Ω`. -/
theorem integrableOn_scaledSphereSet_iff {r : ℝ} (hr : 0 < r)
    (Ω : Set (Metric.sphere (0 : E3) 1)) (f : E3 → ℝ) :
    IntegrableOn f (scaledSphereSet r Ω) μHE[2] ↔
      IntegrableOn (fun u : Metric.sphere (0 : E3) 1 ↦ f (r • u.1)) Ω
        (volume : Measure E3).toSphere := by
  have hφ_emb : MeasurableEmbedding (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) :=
    measurableEmbedding_scaleSphere hr.ne'
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_scaledSphereSet hr Ω,
    integrable_smul_measure (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    hφ_emb.integrable_map_iff]
  rfl

/-- **Integral scaling on `scaledSphereSet r Ω`**: for `0 < r` and `Ω ⊆ S²`,
`∫ y in scaledSphereSet r Ω, f y ∂μHE[2] = r ^ 2 * ∫ u in Ω, f (r • u.1) ∂volume.toSphere`. -/
theorem setIntegral_scaledSphereSet_eq {r : ℝ} (hr : 0 < r)
    (Ω : Set (Metric.sphere (0 : E3) 1)) (f : E3 → ℝ) :
    ∫ y in scaledSphereSet r Ω, f y ∂μHE[2] =
      r ^ 2 * ∫ u in Ω, f (r • u.1) ∂(volume : Measure E3).toSphere := by
  have hφ_emb : MeasurableEmbedding (fun u : Metric.sphere (0 : E3) 1 ↦ r • (u : E3)) :=
    measurableEmbedding_scaleSphere hr.ne'
  rw [euclideanHausdorffMeasure_restrict_scaledSphereSet hr Ω, integral_smul_measure,
    hφ_emb.integral_map, ← ENNReal.ofReal_pow hr.le, ENNReal.toReal_ofReal (pow_nonneg hr.le 2),
    smul_eq_mul]

/-- **Full radius-`r` sphere surface integral scaling (`sphpoly.tex` line 271)**: for `0 < r`,
integrating `f : E3 → ℝ` against `μHE[2]` on `Metric.sphere (0 : E3) r` equals `r ^ 2` times
integrating `u ↦ f (r • u.1)` over the unit sphere `S²` against `volume.toSphere`. -/
theorem setIntegral_sphere_finThree_eq {r : ℝ} (hr : 0 < r) (f : E3 → ℝ) :
    ∫ y in Metric.sphere (0 : E3) r, f y ∂μHE[2] =
      r ^ 2 * ∫ u : Metric.sphere (0 : E3) 1, f (r • u.1) ∂(volume : Measure E3).toSphere := by
  have h := setIntegral_scaledSphereSet_eq hr Set.univ f
  rwa [scaledSphereSet_univ hr, Measure.restrict_univ] at h

private lemma totalDegree_sum_finset_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Radius-`r` cubature exactness transport**: if `Q` is exact of degree `L` on `Ω ⊆ S²`, then
the scaled rule `(r • (Q.nodes k).1, r ^ 2 * Q.weights k)` integrates every trivariate polynomial
of total degree `≤ L` over `scaledSphereSet r Ω` with respect to `μHE[2]`. -/
theorem isExactOfDegree_scaledSphereSet_of_isExactOfDegreeOn {κ : Type*} [Fintype κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (Metric.sphere (0 : E3) 1)}
    {L : ℕ} (hQ : IsExactOfDegreeOn Q Ω L) {r : ℝ} (hr : 0 < r)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ L) :
    ∑ k : κ, (r ^ 2 * Q.weights k) * MvPolynomial.eval (r • (Q.nodes k).1) p =
      ∫ y in scaledSphereSet r Ω, MvPolynomial.eval y p ∂μHE[2] := by
  let q : MvPolynomial (Fin 3) ℝ :=
    ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m * r ^ (∑ i : Fin 3, m i))
  have hq_eval (y : E3) : MvPolynomial.eval (r • y) p = MvPolynomial.eval y q := by
    rw [MvPolynomial.eval_eq']
    dsimp only [q]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    have hprod :
        (∏ i : Fin 3, (r • y) i ^ m i) = r ^ (∑ i : Fin 3, m i) * ∏ i : Fin 3, y i ^ m i := by
      calc (∏ i : Fin 3, (r • y) i ^ m i)
          = ∏ i : Fin 3, (r ^ m i * y i ^ m i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
        _ = (∏ i : Fin 3, r ^ m i) * ∏ i : Fin 3, y i ^ m i := Finset.prod_mul_distrib
        _ = r ^ (∑ i : Fin 3, m i) * ∏ i : Fin 3, y i ^ m i := by
            rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod, mul_assoc]
  have hq_deg : q.totalDegree ≤ L := by
    have hle : q.totalDegree ≤ p.totalDegree := by
      refine totalDegree_sum_finset_le p.support _ fun m hm ↦ ?_
      refine (MvPolynomial.totalDegree_monomial_le m _).trans ?_
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hm
    exact hle.trans hp
  have hex := hQ q hq_deg
  rw [setIntegral_scaledSphereSet_eq hr Ω]
  simp_rw [hq_eval, ← hex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end RadiusRSphereScaling

/-! ### Section 2: Numerical Benchmark Test Integrands -/

section TestIntegrands

/-- First test integrand ambient polynomial `1 + x + y² + x² y + x⁴ + y⁵ + x² y² z²` of total
degree `6`. -/
def testF1Ambient (x : E3) : ℝ :=
  1 + x 0 + x 1 ^ 2 + x 0 ^ 2 * x 1 + x 0 ^ 4 + x 1 ^ 5 + x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2

/-- First test integrand restricted to `S²`. -/
def testF1 (u : Metric.sphere (0 : E3) 1) : ℝ := testF1Ambient u.1

/-- Evaluation equation for `testF1`. -/
@[simp, grind =]
theorem testF1_apply (u : Metric.sphere (0 : E3) 1) :
    testF1 u =
      1 + u.1 0 + u.1 1 ^ 2 + u.1 0 ^ 2 * u.1 1 + u.1 0 ^ 4 + u.1 1 ^ 5 +
        u.1 0 ^ 2 * u.1 1 ^ 2 * u.1 2 ^ 2 := rfl

private noncomputable def testF1MvPoly : MvPolynomial (Fin 3) ℝ :=
  1 + MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 5 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2

private lemma totalDegree_testF1MvPoly_le : testF1MvPoly.totalDegree ≤ 6 := by
  have h1 : (1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 := by simp
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hx2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  have hp1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hp0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hp2 : ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hp04 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 4).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hp15 : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 5).totalDegree ≤ 5 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hm1 : ((MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ)).totalDegree ≤
      3 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hm2 :
      ((MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hm3 : ((MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 :
      MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 6 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  dsimp only [testF1MvPoly]
  repeat refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals omega

/-- `testF1` lies in `Quadrature.spherePolySubmodule 6`. -/
theorem testF1_mem_spherePolySubmodule : testF1 ∈ Quadrature.spherePolySubmodule 6 :=
  Quadrature.mem_spherePolySubmodule_iff.mpr
    ⟨testF1MvPoly, totalDegree_testF1MvPoly_le, fun u ↦ by simp [testF1MvPoly]⟩

/-- Any cubature rule exact of degree `d ≥ 6` on `Ω` integrates `testF1` identically. -/
theorem testF1_cubature_exact {κ : Type*} [Fintype κ]
    {Q : Quadrature.SphericalQuadratureRule κ} {Ω : Set (Metric.sphere (0 : E3) 1)}
    {d : ℕ} (hd : 6 ≤ d) (hQ : IsExactOfDegreeOn Q Ω d) :
    ∑ k : κ, Q.weights k * testF1 (Q.nodes k) =
      ∫ u in Ω, testF1 u ∂(volume : Measure E3).toSphere := by
  have hex := hQ testF1MvPoly (totalDegree_testF1MvPoly_le.trans hd)
  have hev (u : Metric.sphere (0 : E3) 1) : MvPolynomial.eval u.1 testF1MvPoly = testF1 u := by
    simp [testF1MvPoly]
  simpa only [hev] using hex

/-- For `6 ≤ n`, discrete hyperinterpolation reproduces `testF1` identically. -/
theorem hyperinterp_testF1_eq_self {M N n : ℕ} (hn : 6 ≤ n)
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin N → (Metric.sphere (0 : E3) 1 → ℝ)}
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n) :
    Quadrature.hyperinterp Q.weights Q.nodes p testF1 = testF1 :=
  hyperinterp_eq_self_of_mem_spherePolySubmodule hp_orth hp_span
    (Quadrature.spherePolySubmodule_mono hn testF1_mem_spherePolySubmodule)

/-- Second test integrand ambient function `cos (10 * (x + y + z))`. -/
def testF2Ambient (x : E3) : ℝ := Real.cos (10 * (x 0 + x 1 + x 2))

/-- Second test integrand restricted to `S²`. -/
def testF2 (u : Metric.sphere (0 : E3) 1) : ℝ := testF2Ambient u.1

/-- Evaluation equation for `testF2`. -/
@[simp, grind =]
theorem testF2_apply (u : Metric.sphere (0 : E3) 1) :
    testF2 u = Real.cos (10 * (u.1 0 + u.1 1 + u.1 2)) := rfl

private lemma contDiff_coord_e3 (i : Fin 3) :
    ContDiff ℝ ⊤ (fun x : E3 ↦ x i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

/-- `testF2Ambient` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_testF2Ambient : ContDiff ℝ ⊤ testF2Ambient := by
  refine Real.contDiff_cos.comp (contDiff_const.mul ?_)
  exact ((contDiff_coord_e3 0).add (contDiff_coord_e3 1)).add (contDiff_coord_e3 2)

/-- Continuity of `testF2` on `S²`. -/
theorem continuous_testF2 : Continuous testF2 :=
  contDiff_testF2Ambient.continuous.comp continuous_subtype_val

/-- Third test integrand ambient function `sin (-‖x - x₀‖²)`. -/
def testF3Ambient (x₀ x : E3) : ℝ := Real.sin (-‖x - x₀‖ ^ 2)

/-- Third test integrand restricted to `S²`. -/
def testF3 (x₀ : E3) (u : Metric.sphere (0 : E3) 1) : ℝ := testF3Ambient x₀ u.1

/-- Evaluation equation for `testF3`. -/
@[simp, grind =]
theorem testF3_apply (x₀ : E3) (u : Metric.sphere (0 : E3) 1) :
    testF3 x₀ u = Real.sin (-‖u.1 - x₀‖ ^ 2) := rfl

/-- `testF3Ambient x₀` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_testF3Ambient (x₀ : E3) : ContDiff ℝ ⊤ (testF3Ambient x₀) :=
  Real.contDiff_sin.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg

/-- Continuity of `testF3 x₀` on `S²`. -/
theorem continuous_testF3 (x₀ : E3) : Continuous (testF3 x₀) :=
  (contDiff_testF3Ambient x₀).continuous.comp continuous_subtype_val

/-- Fourth test integrand ambient function `exp (-‖x - x₀‖²)`. -/
def testF4Ambient (x₀ x : E3) : ℝ := Real.exp (-‖x - x₀‖ ^ 2)

/-- Fourth test integrand restricted to `S²`. -/
def testF4 (x₀ : E3) (u : Metric.sphere (0 : E3) 1) : ℝ := testF4Ambient x₀ u.1

/-- Evaluation equation for `testF4`. -/
@[simp, grind =]
theorem testF4_apply (x₀ : E3) (u : Metric.sphere (0 : E3) 1) :
    testF4 x₀ u = Real.exp (-‖u.1 - x₀‖ ^ 2) := rfl

/-- `testF4Ambient x₀` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_testF4Ambient (x₀ : E3) : ContDiff ℝ ⊤ (testF4Ambient x₀) :=
  Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg

/-- Continuity of `testF4 x₀` on `S²`. -/
theorem continuous_testF4 (x₀ : E3) : Continuous (testF4 x₀) :=
  (contDiff_testF4Ambient x₀).continuous.comp continuous_subtype_val

/-- Fifth test integrand ambient function `((x - x₀)² + (y - y₀)² + (z - z₀)²)^{3/2} = ‖x - x₀‖³`.
-/
def testF5Ambient (x₀ x : E3) : ℝ := ‖x - x₀‖ ^ 3

/-- Fifth test integrand restricted to `S²`. -/
def testF5 (x₀ : E3) (u : Metric.sphere (0 : E3) 1) : ℝ := testF5Ambient x₀ u.1

/-- Evaluation equation for `testF5`. -/
@[simp, grind =]
theorem testF5_apply (x₀ : E3) (u : Metric.sphere (0 : E3) 1) :
    testF5 x₀ u = ‖u.1 - x₀‖ ^ 3 := rfl

private lemma norm_sub_sq_eq_coord_sum (x₀ x : E3) :
    ‖x - x₀‖ ^ 2 = (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 + (x 2 - x₀ 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- Equivalence between `testF5Ambient x₀ x` and the coordinate `rpow (3 / 2)` expression. -/
theorem testF5Ambient_eq_coord_rpow (x₀ x : E3) :
    ((x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 + (x 2 - x₀ 2) ^ 2) ^ (3 / 2 : ℝ) =
      testF5Ambient x₀ x := by
  rw [← norm_sub_sq_eq_coord_sum, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [testF5Ambient]

/-- `testF5Ambient x₀` is `C¹` on `E3` (`ContDiff ℝ 1`). -/
theorem contDiff_testF5Ambient (x₀ : E3) : ContDiff ℝ 1 (testF5Ambient x₀) := by
  have hfun : testF5Ambient x₀ = fun x : E3 ↦ ‖x - x₀‖ ^ (3 : ℝ) := by
    ext x; simp [testF5Ambient]
  rw [hfun]
  exact (contDiff_norm_rpow (by norm_num : (1 : ℝ) < 3)).comp (contDiff_id.sub contDiff_const)

/-- Continuity of `testF5 x₀` on `S²`. -/
theorem continuous_testF5 (x₀ : E3) : Continuous (testF5 x₀) :=
  (contDiff_testF5Ambient x₀).continuous.comp continuous_subtype_val

/-- Sixth test integrand ambient function `((x - x₀)² + (y - y₀)² + (z - z₀)²)^{5/2} = ‖x - x₀‖⁵`.
-/
def testF6Ambient (x₀ x : E3) : ℝ := ‖x - x₀‖ ^ 5

/-- Sixth test integrand restricted to `S²`. -/
def testF6 (x₀ : E3) (u : Metric.sphere (0 : E3) 1) : ℝ := testF6Ambient x₀ u.1

/-- Evaluation equation for `testF6`. -/
@[simp, grind =]
theorem testF6_apply (x₀ : E3) (u : Metric.sphere (0 : E3) 1) :
    testF6 x₀ u = ‖u.1 - x₀‖ ^ 5 := rfl

/-- Equivalence between `testF6Ambient x₀ x` and the coordinate `rpow (5 / 2)` expression. -/
theorem testF6Ambient_eq_coord_rpow (x₀ x : E3) :
    ((x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 + (x 2 - x₀ 2) ^ 2) ^ (5 / 2 : ℝ) =
      testF6Ambient x₀ x := by
  rw [← norm_sub_sq_eq_coord_sum, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [testF6Ambient]

/-- `testF6Ambient x₀` is `C²` on `E3` (`ContDiff ℝ 2`). -/
theorem contDiff_testF6Ambient (x₀ : E3) : ContDiff ℝ 2 (testF6Ambient x₀) := by
  have h5_origin : ContDiff ℝ 2 (fun x : E3 ↦ ‖x‖ ^ (5 : ℝ)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_norm_rpow (by norm_num : (1 : ℝ) < 5), by simp, ?_⟩
    have hfderiv : fderiv ℝ (fun x : E3 ↦ ‖x‖ ^ (5 : ℝ)) =
        fun x : E3 ↦ (5 * ‖x‖ ^ (3 : ℝ)) • innerSL ℝ x := by
      ext x v
      rw [fderiv_norm_rpow x (by norm_num : (1 : ℝ) < 5)]
      norm_num
    rw [hfderiv]
    have h3 : ContDiff ℝ 1 (fun x : E3 ↦ (5 : ℝ) * ‖x‖ ^ (3 : ℝ)) :=
      contDiff_const.mul (contDiff_norm_rpow (by norm_num : (1 : ℝ) < 3))
    exact h3.smul (innerSL ℝ (E := E3)).contDiff
  have hfun : testF6Ambient x₀ = fun x : E3 ↦ ‖x - x₀‖ ^ (5 : ℝ) := by
    ext x; simp [testF6Ambient]
  rw [hfun]
  exact h5_origin.comp (contDiff_id.sub contDiff_const)

/-- Continuity of `testF6 x₀` on `S²`. -/
theorem continuous_testF6 (x₀ : E3) : Continuous (testF6 x₀) :=
  (contDiff_testF6Ambient x₀).continuous.comp continuous_subtype_val

/-- Noisy hyperinterpolation test integrand ambient function `exp (x⁶ cos (y + 2z))`. -/
def testNoisyIntegrandAmbient (x : E3) : ℝ :=
  Real.exp (x 0 ^ 6 * Real.cos (x 1 + 2 * x 2))

/-- Noisy hyperinterpolation test integrand restricted to `S²`. -/
def testNoisyIntegrand (u : Metric.sphere (0 : E3) 1) : ℝ := testNoisyIntegrandAmbient u.1

/-- Evaluation equation for `testNoisyIntegrand`. -/
@[simp, grind =]
theorem testNoisyIntegrand_apply (u : Metric.sphere (0 : E3) 1) :
    testNoisyIntegrand u = Real.exp (u.1 0 ^ 6 * Real.cos (u.1 1 + 2 * u.1 2)) := rfl

/-- `testNoisyIntegrandAmbient` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_testNoisyIntegrandAmbient : ContDiff ℝ ⊤ testNoisyIntegrandAmbient := by
  refine Real.contDiff_exp.comp (((contDiff_coord_e3 0).pow 6).mul ?_)
  exact Real.contDiff_cos.comp
    ((contDiff_coord_e3 1).add (contDiff_const.mul (contDiff_coord_e3 2)))

/-- Continuity of `testNoisyIntegrand` on `S²`. -/
theorem continuous_testNoisyIntegrand : Continuous testNoisyIntegrand :=
  contDiff_testNoisyIntegrandAmbient.continuous.comp continuous_subtype_val

end TestIntegrands

/-! ### Section 3: Eq. `(H1)` Counterexample and Joint Intended-Domain Realization -/

section CounterexampleAndWitnesses

/-- **Counterexample to the truncated outer sum printed in Eq. `(H1)` (`sphpoly.tex` line 349)**:
on `Ω = Set.univ`, `Q = Quadrature.lebedevAxialRule6` (`M = 6 ≥ N₁ = 4`) is positive and exact of
degree `2 = 2 * 1`, `B = Quadrature.sphereLinearOrthonormalBasis` is a `Q`-orthonormal basis of
`Quadrature.spherePolySubmodule 1`, and `f u = u.1 2 ^ 2` is continuous; yet truncating the outer
node sum of the kernel expansion at `N₁ = 4` yields `0` identically while
`Quadrature.hyperinterp Q.weights Q.nodes B f northPole = 1 / 3 ≠ 0`. -/
theorem eq_H1_counterexample :
    let Q := Quadrature.lebedevAxialRule6
    let B := Quadrature.sphereLinearOrthonormalBasis
    let f : Metric.sphere (0 : E3) 1 → ℝ := fun u ↦ u.1 2 ^ 2
    Q.IsPositive ∧ HasNodesIn Q Set.univ ∧ IsExactOfDegreeOn Q Set.univ (2 * 1) ∧
      Quadrature.IsQuadOrthonormal Q.weights Q.nodes B ∧
      Submodule.span ℝ (Set.range B) = Quadrature.spherePolySubmodule 1 ∧
      Continuous f ∧
      (fun u : Metric.sphere (0 : E3) 1 ↦
          ∑ i : Fin ((1 + 1) ^ 2),
            Q.weights ⟨i.1, by omega⟩ * f (Q.nodes ⟨i.1, by omega⟩) *
              reproducingKernel B (Q.nodes ⟨i.1, by omega⟩) u) = 0 ∧
      Quadrature.hyperinterp Q.weights Q.nodes B f northPole = 1 / 3 ∧
      (fun u : Metric.sphere (0 : E3) 1 ↦
          ∑ i : Fin ((1 + 1) ^ 2),
            Q.weights ⟨i.1, by omega⟩ * f (Q.nodes ⟨i.1, by omega⟩) *
              reproducingKernel B (Q.nodes ⟨i.1, by omega⟩) u) ≠
        Quadrature.hyperinterp Q.weights Q.nodes B f := by
  intro Q B f
  have hpos : Q.IsPositive := Quadrature.lebedevAxialRule6_isPositive
  have hex : IsExactOfDegreeOn Q Set.univ (2 * 1) :=
    isExactOfDegreeOn_univ_iff.mpr
      (Quadrature.lebedevAxialRule6_isExactOfDegree_three.mono (by norm_num))
  have hB : Quadrature.IsQuadOrthonormal Q.weights Q.nodes B :=
    Quadrature.isQuadOrthonormal_lebedevAxialRule6_linearBasis
  have hcont : Continuous f := ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).pow 2
  have hidx0 : EuclideanGeometry.lebedevAxialIndexEquiv 0 = (0, false) := by decide
  have hidx1 : EuclideanGeometry.lebedevAxialIndexEquiv 1 = (0, true) := by decide
  have hidx2 : EuclideanGeometry.lebedevAxialIndexEquiv 2 = (1, false) := by decide
  have hidx3 : EuclideanGeometry.lebedevAxialIndexEquiv 3 = (1, true) := by decide
  have hidx4 : EuclideanGeometry.lebedevAxialIndexEquiv 4 = (2, false) := by decide
  have hidx5 : EuclideanGeometry.lebedevAxialIndexEquiv 5 = (2, true) := by decide
  have htrunc :
      (fun u : Metric.sphere (0 : E3) 1 ↦
          ∑ i : Fin ((1 + 1) ^ 2),
            Q.weights ⟨i.1, by omega⟩ * f (Q.nodes ⟨i.1, by omega⟩) *
              reproducingKernel B (Q.nodes ⟨i.1, by omega⟩) u) = 0 := by
    ext u
    rw [Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : f (Q.nodes ⟨i.1, by omega⟩) = 0 := by
      dsimp only [f, Q]
      rw [Quadrature.lebedevAxialRule6_nodes]
      fin_cases i <;>
        simp [EuclideanGeometry.coe_lebedevAxialNodes_apply, hidx0, hidx1, hidx2, hidx3]
    rw [hz, mul_zero, zero_mul]
  have hhyp : Quadrature.hyperinterp Q.weights Q.nodes B f northPole = 1 / 3 := by
    have h4pi : 0 < 4 * Real.pi := by positivity [Real.pi_pos]
    have hw_sum : ∑ k : Fin 6, Q.weights k = 4 * Real.pi :=
      Quadrature.lebedevAxialRule6_isExactOfDegree_three.sum_weights
    have hw_val : EuclideanGeometry.lebedevAxialWeight = 2 * Real.pi / 3 := by
      simp_rw [Q, Quadrature.lebedevAxialRule6_weights, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hw_sum
      norm_num at hw_sum
      linarith
    have hc_node : ∀ k : Fin 6, f (EuclideanGeometry.lebedevAxialNodes k) =
        if k = 4 ∨ k = 5 then 1 else 0 := fun k ↦ by
      dsimp only [f]
      fin_cases k <;>
        simp [EuclideanGeometry.coe_lebedevAxialNodes_apply, hidx0, hidx1, hidx2, hidx3,
          hidx4, hidx5]
    have hc4 : ∀ k : Fin 6, f (Q.nodes k) = if k = 4 ∨ k = 5 then 1 else 0 := fun k ↦ by
      simpa only [Q, Quadrature.lebedevAxialRule6_nodes] using hc_node k
    have hc0 : Quadrature.quadInner Q.weights Q.nodes f (B 0) =
        2 * (2 * Real.pi / 3) * (1 / Real.sqrt (4 * Real.pi)) := by
      rw [Quadrature.quadInner_apply, Fin.sum_univ_six]
      simp only [Q, B, Quadrature.lebedevAxialRule6_weights, hw_val,
        Quadrature.sphereLinearOrthonormalBasis_zero, hc4]
      norm_num
      ring
    have hc1 : Quadrature.quadInner Q.weights Q.nodes f (B 1) = 0 := by
      rw [Quadrature.quadInner_apply, Fin.sum_univ_six]
      simp [Q, B, Quadrature.lebedevAxialRule6_weights, Quadrature.lebedevAxialRule6_nodes,
        Quadrature.sphereLinearOrthonormalBasis_one, hc_node, hidx0, hidx1, hidx2, hidx3,
        hidx4, hidx5]
    have hc2 : Quadrature.quadInner Q.weights Q.nodes f (B 2) = 0 := by
      rw [Quadrature.quadInner_apply, Fin.sum_univ_six]
      simp [Q, B, Quadrature.lebedevAxialRule6_weights, Quadrature.lebedevAxialRule6_nodes,
        Quadrature.sphereLinearOrthonormalBasis_two, hc_node, hidx0, hidx1, hidx2, hidx3,
        hidx4, hidx5]
    have hc3 : Quadrature.quadInner Q.weights Q.nodes f (B 3) = 0 := by
      rw [Quadrature.quadInner_apply, Fin.sum_univ_six]
      simp [Q, B, Quadrature.lebedevAxialRule6_weights, Quadrature.lebedevAxialRule6_nodes,
        Quadrature.sphereLinearOrthonormalBasis_three, hc_node, hidx0, hidx1, hidx2, hidx3,
        hidx4, hidx5]
    rw [Quadrature.hyperinterp_apply, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    simp only [zero_mul, add_zero]
    have hB0N : B 0 northPole = 1 / Real.sqrt (4 * Real.pi) :=
      Quadrature.sphereLinearOrthonormalBasis_zero northPole
    rw [hB0N, mul_assoc, mul_assoc, div_mul_div_comm, one_mul, Real.mul_self_sqrt h4pi.le]
    field_simp [h4pi.ne']
    norm_num
  have hne :
      (fun u : Metric.sphere (0 : E3) 1 ↦
          ∑ i : Fin ((1 + 1) ^ 2),
            Q.weights ⟨i.1, by omega⟩ * f (Q.nodes ⟨i.1, by omega⟩) *
              reproducingKernel B (Q.nodes ⟨i.1, by omega⟩) u) ≠
        Quadrature.hyperinterp Q.weights Q.nodes B f := by
    intro h
    have h0 := congrFun htrunc northPole
    have hpt := congrFun h northPole
    rw [h0, hhyp] at hpt
    norm_num at hpt
  exact ⟨hpos, fun _ ↦ trivial, hex, hB, Quadrature.span_sphereLinearOrthonormalBasis,
    hcont, htrunc, hhyp, hne⟩

/-- **Existence of positive internal-node exact cubature on compact domains with nonempty
interior**: any compact domain `Ω ⊆ S²` with `(interior Ω).Nonempty` admits a positive cubature rule
`Q : SphericalQuadratureRule (Fin M)` with `1 ≤ M ≤ (L + 1) ^ 2`, internal nodes in `Ω`, and exact
degree `L` integration on `Ω`. -/
theorem exists_pos_exactQuadrature_on_compact_nonempty_interior
    {Ω : Set (Metric.sphere (0 : E3) 1)} (hΩ_comp : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) (L : ℕ) :
    ∃ (M : ℕ) (Q : Quadrature.SphericalQuadratureRule (Fin M)),
      1 ≤ M ∧ M ≤ (L + 1) ^ 2 ∧ Q.IsPositive ∧ HasNodesIn Q Ω ∧ IsExactOfDegreeOn Q Ω L := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  let μsph : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have hpos_meas : μsph.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
  have harea_pos : 0 < μsph Ω :=
    (isOpen_interior.measure_pos μsph hΩ_int).trans_le (measure_mono interior_subset)
  have harea_lt : μsph Ω < ⊤ := measure_lt_top μsph Ω
  let area : ℝ := μsph.real Ω
  have harea_real_pos : 0 < area := ENNReal.toReal_pos harea_pos.ne' harea_lt.ne
  let μΩ : Measure Ω := (ENNReal.ofReal area⁻¹) • μsph.comap (Subtype.val : Ω → _)
  have hprob : IsProbabilityMeasure μΩ := by
    refine ⟨?_⟩
    have hemb : MeasurableEmbedding (Subtype.val : Ω → Metric.sphere (0 : E3) 1) :=
      MeasurableEmbedding.subtype_coe hΩ_meas
    change (ENNReal.ofReal area⁻¹ • μsph.comap Subtype.val) Set.univ = 1
    rw [_root_.smul_apply, smul_eq_mul, hemb.comap_apply, Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      show μsph Ω = ENNReal.ofReal area by exact (ENNReal.ofReal_toReal harea_lt.ne).symm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_real_pos.le),
      inv_mul_cancel₀ harea_real_pos.ne', ENNReal.ofReal_one]
  let res : Quadrature.spherePolySubmodule L →ₗ[ℝ] C(Ω, ℝ) :=
    { toFun := fun f ↦
        ⟨fun x ↦ f.1 x.1,
          (Quadrature.continuous_of_mem_spherePolySubmodule f.2).comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  let V : Submodule ℝ C(Ω, ℝ) := LinearMap.range res
  have : FiniteDimensional ℝ (Quadrature.spherePolySubmodule L) :=
    finiteDimensional_spherePolySubmodule L
  have : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range res
  have hdim_le : Module.finrank ℝ V ≤ (L + 1) ^ 2 :=
    (LinearMap.finrank_range_le res).trans (finrank_spherePolySubmodule L).le
  have h1_mem : (1 : C(Ω, ℝ)) ∈ V := by
    refine ⟨⟨fun _ ↦ 1, Quadrature.one_mem_spherePolySubmodule L⟩, ?_⟩
    ext x; rfl
  obtain ⟨M, nodes, weights, hM1, hM_le, hw_pos, _, hexact⟩ :=
    Quadrature.exists_pos_exactQuadrature_of_one_mem (μ := μΩ) V h1_mem
  let Q : Quadrature.SphericalQuadratureRule (Fin M) :=
    ⟨fun i ↦ (nodes i).1, fun i ↦ area * weights i⟩
  refine ⟨M, Q, hM1, hM_le.trans hdim_le, fun i ↦ mul_pos harea_real_pos (hw_pos i),
    fun i ↦ (nodes i).2, fun p hp ↦ ?_⟩
  have hp_mem : (fun u : Metric.sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p) ∈
      Quadrature.spherePolySubmodule L :=
    Quadrature.mem_spherePolySubmodule_iff.mpr ⟨p, hp, fun _ ↦ rfl⟩
  let g : C(Ω, ℝ) := res ⟨_, hp_mem⟩
  have hg_mem : g ∈ V := ⟨⟨_, hp_mem⟩, rfl⟩
  have hq := hexact.apply hg_mem
  have hint_g : ∫ x : Ω, g x ∂μΩ =
      area⁻¹ * ∫ u in Ω, MvPolynomial.eval u.1 p ∂μsph := by
    dsimp only [μΩ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr harea_real_pos.le),
      smul_eq_mul]
    congr 1
    exact integral_subtype_comap hΩ_meas
      (fun u : Metric.sphere (0 : E3) 1 ↦ MvPolynomial.eval u.1 p)
  have hq' : ∑ i : Fin M, weights i * MvPolynomial.eval (Q.nodes i).1 p =
      area⁻¹ * ∫ u in Ω, MvPolynomial.eval u.1 p ∂μsph := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, g, res, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousMap.coe_mk] using hq.trans hint_g
  have hscaled := congrArg (fun t : ℝ ↦ area * t) hq'
  rw [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ harea_real_pos.ne', one_mul] at hscaled
  calc ∑ i : Fin M, Q.weights i * MvPolynomial.eval (Q.nodes i).1 p
      = ∑ i : Fin M, area * (weights i * MvPolynomial.eval (Q.nodes i).1 p) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [Q]; ring
    _ = ∫ u in Ω, MvPolynomial.eval u.1 p ∂μsph := hscaled

/-- **Joint intended-domain realization over the simple spherical polygon `witnessPlanarTriangle`**:
for any `n ≥ 1`, `P := liftedPolygonRegion northPole (complexLinearIsometryOrth northPole)
witnessPlanarTriangle` jointly realizes positive degree-`2 * n` cubature exactness,
`P_n(P)`-determination, domain QR orthonormalization, classical reproduction (including `testF1`
when `6 ≤ n`), Sloan's $L^2(P)$ bound (`hi1`), the $L^\infty(P)$ Lebesgue bound (`hi2`),
`arsFilter` filtered reproduction on `ℙ_{⌊n/2⌋}(P)`, Lasso $\ell_1$-LS optimality, and hybrid
(`arsFilter`) constrained $\ell^2_2$-$\ell_1$ optimality with sparsity `≤ n ^ 2 < (n + 1) ^ 2`. -/
theorem joint_intended_domain_realization {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} {mu : Fin ((n + 1) ^ 2) → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j)
    {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : ContinuousOn f
      (liftedPolygonRegion northPole (complexLinearIsometryOrth northPole) witnessPlanarTriangle)) :
    let e := complexLinearIsometryOrth northPole
    let P := liftedPolygonRegion northPole e witnessPlanarTriangle
    ∃ (M : ℕ) (Q : Quadrature.SphericalQuadratureRule (Fin M)),
      1 ≤ M ∧ M ≤ (2 * n + 1) ^ 2 ∧ Q.IsPositive ∧ HasNodesIn Q P ∧
      IsExactOfDegreeOn Q P (2 * n) ∧
      IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) ∧
      let p := qrTransformedBasis (sphericalHarmonicTriangularBasis n)
        (qrFactorR Q.weights Q.nodes (sphericalHarmonicTriangularBasis n))
      (Quadrature.IsQuadOrthonormal Q.weights Q.nodes p ∧
        (∀ i j, ∫ u in P, p i u * p j u ∂(volume : Measure E3).toSphere =
          if i = j then 1 else 0) ∧
        Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n) ∧
      (Real.sqrt (∫ u in P, (f u - Quadrature.hyperinterp Q.weights Q.nodes p f u) ^ 2
          ∂(volume : Measure E3).toSphere) ≤
        2 * Real.sqrt ((volume : Measure E3).toSphere.real P) * bestApproxError P n f) ∧
      (domainSupNorm P (f - Quadrature.hyperinterp Q.weights Q.nodes p f) ≤
        (1 + lebesgueConstant Q p P) * bestApproxError P n f) ∧
      (6 ≤ n → Quadrature.hyperinterp Q.weights Q.nodes p testF1 = testF1) ∧
      (∀ q ∈ Quadrature.spherePolySubmodule (n / 2),
        filteredHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter n q = q) ∧
      (lassoHyperinterp Q.weights Q.nodes p lam mu f ∈ Submodule.span ℝ (Set.range p) ∧
        ∀ q' ∈ Submodule.span ℝ (Set.range p),
          (1 / 2 : ℝ) * Quadrature.quadInner Q.weights Q.nodes
              (lassoHyperinterp Q.weights Q.nodes p lam mu f - f)
              (lassoHyperinterp Q.weights Q.nodes p lam mu f - f) +
            ∑ j, lam * mu j *
              |Quadrature.quadInner Q.weights Q.nodes
                (lassoHyperinterp Q.weights Q.nodes p lam mu f) (p j)| ≤
          (1 / 2 : ℝ) * Quadrature.quadInner Q.weights Q.nodes (q' - f) (q' - f) +
            ∑ j, lam * mu j * |Quadrature.quadInner Q.weights Q.nodes q' (p j)|) ∧
      (let b : Fin ((n + 1) ^ 2) → ℝ := fun j ↦
          if triangularDeg j.1 < n then Real.sqrt (1 / arsFilter ((triangularDeg j.1 : ℝ) / n) - 1)
          else 0;
        hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter lam mu n f ∈
          Submodule.span ℝ (Set.range fun j :
            {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 < n} ↦ p j.1) ∧
        (∀ q' ∈ Submodule.span ℝ (Set.range fun j :
            {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 < n} ↦ p j.1),
          (1 / 2 : ℝ) * Quadrature.quadInner Q.weights Q.nodes
              (hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter
                lam mu n f - f)
              (hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter
                lam mu n f - f) +
            (1 / 2 : ℝ) * (∑ j, b j ^ 2 * Quadrature.quadInner Q.weights Q.nodes
              (hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter
                lam mu n f) (p j) ^ 2) +
            lam * (∑ j, mu j * |Quadrature.quadInner Q.weights Q.nodes
              (hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter
                lam mu n f) (p j)|) ≤
          (1 / 2 : ℝ) * Quadrature.quadInner Q.weights Q.nodes (q' - f) (q' - f) +
            (1 / 2 : ℝ) * (∑ j, b j ^ 2 * Quadrature.quadInner Q.weights Q.nodes q' (p j) ^ 2) +
            lam * (∑ j, mu j * |Quadrature.quadInner Q.weights Q.nodes q' (p j)|)) ∧
        (hybridSupport Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter lam mu n f).card ≤
          n ^ 2 ∧
        n ^ 2 < (n + 1) ^ 2) := by
  intro e P
  have hP_comp : IsCompact P := isCompact_liftedPolygonRegion northPole e witnessPlanarTriangle
  have hP_int : (interior P).Nonempty :=
    nonempty_interior_liftedPolygonRegion northPole e witnessPlanarTriangle_isSimple
  have hP_ne : P.Nonempty := hP_int.mono interior_subset
  obtain ⟨M, Q, hM1, hM_le, hQ_pos, hQ_nodes, hQ_ex⟩ :=
    exists_pos_exactQuadrature_on_compact_nonempty_interior hP_comp hP_int (2 * n)
  have hdet : IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) :=
    isNodeDetermining_liftedPolygonRegion northPole e witnessPlanarTriangle_isSimple hQ_ex
  have hqr := sphericalQRBasis_domain_orthonormal_and_degree hQ_pos hP_int hQ_ex
  have hflt := filteredHyperinterp_qrBasis_eq_self hn hQ_pos hP_int hQ_ex isFilterFunction_arsFilter
  refine ⟨M, Q, hM1, hM_le, hQ_pos, hQ_nodes, hQ_ex, hdet, ?_⟩
  let R := qrFactorR Q.weights Q.nodes (sphericalHarmonicTriangularBasis n)
  let p := qrTransformedBasis (sphericalHarmonicTriangularBasis n) R
  have hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p := hqr.2.1
  have hp_l2 : ∀ i j, ∫ u in P, p i u * p j u ∂(volume : Measure E3).toSphere =
      if i = j then 1 else 0 := hqr.2.2.1
  have hp_span : Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n := hqr.2.2.2.1
  have hlasso_mem :
      lassoHyperinterp Q.weights Q.nodes p lam mu f ∈ Submodule.span ℝ (Set.range p) :=
    lassoHyperinterp_mem_span Q.weights Q.nodes p lam mu f
  have hhyb_mem :
      hybridHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) arsFilter lam mu n f ∈
        Submodule.span ℝ (Set.range fun j :
          {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 < n} ↦ p j.1) :=
    hybridHyperinterp_mem_filtered_span Q.weights Q.nodes p (fun j ↦ triangularDeg j.1)
      hn arsFilter_one (fun j ↦ triangularDeg_le j) lam mu f
  refine ⟨⟨hp_orth, hp_l2, hp_span⟩,
    hyperinterp_l2_error_le hP_comp hP_ne hQ_pos.weights_nonneg hQ_nodes hp_orth hp_span hQ_ex hf,
    hyperinterp_sup_error_le hP_comp hP_ne hQ_nodes hp_orth hp_span hf,
    fun hn6 ↦ hyperinterp_testF1_eq_self hn6 hp_orth hp_span,
    hflt.2,
    ⟨hlasso_mem,
      (lassoHyperinterp_variational_optimality hp_orth hlam hmu f hlasso_mem).mpr rfl⟩,
    ⟨hhyb_mem,
      (hybridHyperinterp_variational_optimality hp_orth (fun j ↦ triangularDeg j.1) hn
        arsFilter_one (fun j ↦ triangularDeg_le j)
        (fun _ hlt ↦ arsFilter_pos_and_le_one_of_lt hn hlt) hlam hmu f hhyb_mem).mpr rfl,
      hybridSupport_card_le_sq Q.weights Q.nodes p hn arsFilter_one lam mu f⟩⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2403_05733

end
