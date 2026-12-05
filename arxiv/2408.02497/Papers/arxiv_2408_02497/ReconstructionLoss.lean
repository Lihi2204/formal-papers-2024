module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2408_02497.DistributionalDerivative
public import Papers.arxiv_2408_02497.SobolevCubatures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hybrid Surrogate Models: Reconstruction Problem, Discretized Loss, and Experiment 1

This module formalizes the continuous $L^2(\mathcal{B})$ reconstruction variational problem, the
single-shock segmented integral equivalence across $\mathcal{B} = U_-(s) \sqcup U_+(s)$, the
subdomain Sobolev-cubature discretized reconstruction loss $\mathcal{L}^n_0[\theta]$ for all
Sobolev orders $k \in \mathbb{N}$ (including the $k = 0$ Gauss-Legendre setting used in the
numerical implementation), positive definiteness of the left and right Sobolev weight principal
submatrices, nodal interpolation characterization of zero discrete loss, exact polynomial recovery
under matched jumps, and the discontinuous target benchmark of Experiment 1 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2408_02497.reconLoss`, `reconVariationalInf`, `integrableOn_hsmEval_sub_sq`,
  `reconLoss_hsmEval_eq_segmented`, `reconLoss_hsmEval_eq_segmented_of_memLp`: continuous
  $L^2(\mathcal{B})$ reconstruction loss $\mathcal{L}_0[\psi]$, variational infimum over
  $\Psi_\theta(\mathcal{B})$, and segmented integral decomposition over $U_-(s)$ and $U_+(s)$.
* `Papers.arxiv_2408_02497.leftGridFinset`, `rightGridFinset`, `LeftGridIndex`,
  `RightGridIndex`, `leftTrainingSet`, `rightTrainingSet`: subdomain multi-index partitions
  $A^\pm_{n, d+1}(s)$ and Gauss-Legendre training sets $\mathfrak{u}_\pm(s)$.
* `Papers.arxiv_2408_02497.leftChebyshevVandermonde`, `rightChebyshevVandermonde`,
  `leftSobolevWeightMatrix`, `rightSobolevWeightMatrix`, `leftResidualVec`, `rightResidualVec`,
  `discretizedReconLoss`: subdomain Chebyshev Vandermonde matrices $\mathbb{T}^\pm_{n, d+1}(s)$,
  principal Sobolev weight submatrices $\mathbb{W}^{k\pm}_{n, d+1}(s)$, residual vectors
  $\mathfrak{r}^\pm_{n, d+1}$, and discretized reconstruction loss $\mathcal{L}^n_0[\theta]$.
* `Papers.arxiv_2408_02497.posDef_leftSobolevWeightMatrix`, `posDef_rightSobolevWeightMatrix`,
  `discretizedReconLoss_nonneg`, `discretizedReconLoss_eq_zero_iff`,
  `discretizedReconLoss_zero_eq_quadrature`,
  `discretizedReconLoss_zero_eq_reconLoss_of_matchedJump`,
  `exists_hsmCoefficients_exact_recovery`: positive definiteness, nonnegativity, exact nodal
  interpolation characterization, $k = 0$ Gauss-Legendre quadrature identity, and zero-error
  recovery of piecewise polynomial jump targets.
* `Papers.arxiv_2408_02497.exp1TimeModulation`, `exp1SmoothPart`, `exp1Target`,
  `contDiff_exp1SmoothPart`, `stitchMap_exp1Target`, `exp1Target_memJumpSpace`,
  `not_continuousOn_exp1Target`, `exp1NonlinearShock`: Experiment 1 benchmark target, $C^\infty$
  regularity of its stitched component, $M_1(\mathcal{B})$ membership, genuine interior jump
  discontinuity, and concrete nonlinear shock instantiation.

## Source correspondence

* `Main.tex`, lines 305–320 (`\label{eq:rec_var}`, continuous reconstruction problem and
  segmented loss).
* `Main.tex`, lines 321–334 and line 408 (`\label{def1}`, discretized reconstruction loss for $k
  \in \mathbb{N}$ including
  $k = 0$).
* `Main.tex`, lines 430–432 (`\label{Ex:1}`, Experiment 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02497

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix Topology

/-! ### 1. Continuous Reconstruction Loss and Segmented Integral Decomposition -/

/-- Continuous $L^2(\mathcal{B})$ squared-error reconstruction loss functional
$\mathcal{L}_0[\psi] = \int_{\mathcal{B}} (\psi(z) - g(z))^2 \, dz$ against target $g$. -/
noncomputable def reconLoss (d : ℕ) (T : ℝ)
    (g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∫ z in spaceTimeBox d T, (ψ z - g z) ^ 2

/-- Explicit integral formula for `reconLoss`. -/
theorem reconLoss_def (d : ℕ) (T : ℝ) (g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    reconLoss d T g ψ = ∫ z in spaceTimeBox d T, (ψ z - g z) ^ 2 := by
  rfl

/-- Nonnegativity of the continuous $L^2(\mathcal{B})$ reconstruction loss. -/
theorem reconLoss_nonneg (d : ℕ) (T : ℝ) (g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    0 ≤ reconLoss d T g ψ := by
  rw [reconLoss_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The continuous reconstruction loss vanishes when $\psi$ equals the target $g$. -/
@[simp]
theorem reconLoss_self (d : ℕ) (T : ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    reconLoss d T g g = 0 := by
  simp [reconLoss_def]

/-- The continuous reconstruction loss vanishes whenever $\psi$ agrees with $g$ on
$\mathcal{B}$. -/
theorem reconLoss_eq_zero_of_eqOn {d : ℕ} {T : ℝ}
    {g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (h : EqOn ψ g (spaceTimeBox d T)) :
    reconLoss d T g ψ = 0 := by
  rw [reconLoss_def]
  have hcongr : EqOn (fun z ↦ (ψ z - g z) ^ 2) (fun _ ↦ (0 : ℝ)) (spaceTimeBox d T) := by
    intro z hz
    simp [h hz]
  rw [setIntegral_congr_fun (spaceTimeBox d T).isOpen.measurableSet hcongr]
  simp

/-- The Hybrid Surrogate Model function class $\Psi(\mathcal{B})$ with prescribed shocks and
heights is always nonempty. -/
theorem nonempty_hsmSpace (n d : ℕ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ) :
    (hsmSpace n d S h).Nonempty := by
  exact ⟨evalPoly 0 + heavisideSum S h,
    mem_hsmSpace_iff.mpr ⟨0, Submodule.zero_mem _, rfl⟩⟩

/-- Variational reconstruction infimum $\inf_{\psi \in \Psi(\mathcal{B})} \mathcal{L}_0[\psi]$
over the Hybrid Surrogate Model class with shock surfaces $S$ and jump heights $h$. -/
noncomputable def reconVariationalInf (n d : ℕ) (T : ℝ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  sInf (reconLoss d T g '' hsmSpace n d S h)

/-- Explicit `sInf` formula for `reconVariationalInf`. -/
theorem reconVariationalInf_def (n d : ℕ) (T : ℝ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    reconVariationalInf n d T S h g = sInf (reconLoss d T g '' hsmSpace n d S h) := by
  rfl

private lemma bddBelow_image_reconLoss (n d : ℕ) (T : ℝ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    BddBelow (reconLoss d T g '' hsmSpace n d S h) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact reconLoss_nonneg d T g ψ

/-- Nonnegativity of the variational reconstruction infimum. -/
theorem reconVariationalInf_nonneg (n d : ℕ) (T : ℝ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    0 ≤ reconVariationalInf n d T S h g := by
  rw [reconVariationalInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ψ, _, rfl⟩
  exact reconLoss_nonneg d T g ψ

/-- Every surrogate $\psi \in \Psi(\mathcal{B})$ upper-bounds `reconVariationalInf`. -/
theorem reconVariationalInf_le_reconLoss {n d l : ℕ} (T : ℝ)
    {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ} {h : Fin l → ℝ}
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hψ : ψ ∈ hsmSpace n d S h) :
    reconVariationalInf n d T S h g ≤ reconLoss d T g ψ := by
  rw [reconVariationalInf_def]
  exact csInf_le (bddBelow_image_reconLoss n d T S h g) ⟨ψ, hψ, rfl⟩

/-- Every parameterized Hybrid Surrogate Model $\psi_\theta$ upper-bounds the variational
reconstruction infimum for its induced shock surfaces and jump heights. -/
theorem reconVariationalInf_le_reconLoss_hsmEval {n m d l : ℕ} (T : ℝ)
    (θ : HSMCoefficients n m d l) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    reconVariationalInf n d T (hsmShocks θ) θ.heights g ≤ reconLoss d T g (hsmEval θ) := by
  exact reconVariationalInf_le_reconLoss T g (hsmEval_mem_hsmSpace θ)

private lemma volume_spaceTimeBox_lt_top_of_nonneg (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (spaceTimeBox d T : Set (EuclideanSpace ℝ (Fin (d + 1)))) < ⊤ :=
  lt_of_le_of_lt (measure_mono (spaceTimeBox_subset_closedSpaceTimeBox d T))
    (isCompact_closedSpaceTimeBox d hT).measure_lt_top

private lemma memLp_two_hsmEval {n m d l : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (θ : HSMCoefficients n m d l) :
    MemLp (hsmEval θ) 2 (volume.restrict (spaceTimeBox d T : Set _)) := by
  let μ := volume.restrict (spaceTimeBox d T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_spaceTimeBox_lt_top_of_nonneg d hT⟩
  have hQ_cont : Continuous (smoothSurrogate θ.xi) :=
    (contDiff_smoothSurrogate θ.xi (k := (⊤ : ℕ∞))).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedSpaceTimeBox d hT).exists_bound_of_continuousOn
    hQ_cont.continuousOn
  have hQ_top : MemLp (smoothSurrogate θ.xi) ∞ μ := by
    refine memLp_top_of_bound hQ_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem (spaceTimeBox d T).isOpen.measurableSet] with z hz
    exact hC z (spaceTimeBox_subset_closedSpaceTimeBox d T hz)
  have hQ_two : MemLp (smoothSurrogate θ.xi) 2 μ := hQ_top.mono_exponent le_top
  have hH_two : ∀ i : Fin l,
      MemLp (fun z ↦ θ.heights i * heavisideShock (hsmShocks θ i) z) 2 μ := by
    intro i
    have hs_eq : hsmShocks θ i = polyShock (θ.shockCoeffs i) := by
      ext x
      exact hsmShocks_apply θ i x
    have hs_meas : Measurable (hsmShocks θ i) := by
      rw [hs_eq]
      exact (contDiff_polyShock (θ.shockCoeffs i) (k := (⊤ : ℕ∞))).continuous.measurable
    have hmeas : Measurable (fun z ↦ θ.heights i * heavisideShock (hsmShocks θ i) z) :=
      measurable_const.mul (measurable_heavisideShock hs_meas)
    have htop : MemLp (fun z ↦ θ.heights i * heavisideShock (hsmShocks θ i) z) ∞ μ := by
      refine memLp_top_of_bound hmeas.aestronglyMeasurable |θ.heights i|
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_heavisideShock_le_one _ z)
    exact htop.mono_exponent le_top
  have hsum_two : MemLp (heavisideSum (hsmShocks θ) θ.heights) 2 μ := by
    have hind : ∀ s : Finset (Fin l),
        MemLp (fun z ↦ ∑ i ∈ s, θ.heights i * heavisideShock (hsmShocks θ i) z) 2 μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        have hcons : (fun z ↦ ∑ j ∈ Finset.cons i s hi,
            θ.heights j * heavisideShock (hsmShocks θ j) z) =
            (fun z ↦ θ.heights i * heavisideShock (hsmShocks θ i) z) +
              fun z ↦ ∑ j ∈ s, θ.heights j * heavisideShock (hsmShocks θ j) z := by
          ext z
          rw [Finset.sum_cons, Pi.add_apply]
        rw [hcons]
        exact (hH_two i).add ih
    rw [heavisideSum_def]
    exact hind Finset.univ
  rw [hsmEval_def]
  exact hQ_two.add hsum_two

/-- For $T \ge 0$ and any target $g \in L^2(\mathcal{B})$, the squared residual
$(\psi_\theta - g)^2$ is Lebesgue integrable on $\mathcal{B}$. -/
theorem integrableOn_hsmEval_sub_sq {n m d l : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (θ : HSMCoefficients n m d l) {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : MemLp g 2 (volume.restrict (spaceTimeBox d T))) :
    IntegrableOn (fun z ↦ (hsmEval θ z - g z) ^ 2) (spaceTimeBox d T) volume := by
  exact ((memLp_two_hsmEval hT θ).sub hg).integrable_sq

private lemma hsmEval_single_of_mem_subDomainMinus {n m d : ℕ} {T : ℝ}
    (θ : HSMCoefficients n m d 1) {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ subDomainMinus d T (hsmShocks θ 0)) :
    hsmEval θ z = smoothSurrogate θ.xi z + θ.heights 0 := by
  rw [hsmEval_apply, heavisideSum_apply, Fin.sum_univ_one,
    heavisideShock_of_le (mem_subDomainMinus_iff.mp hz).2, mul_one]

private lemma hsmEval_single_of_mem_subDomainPlus {n m d : ℕ} {T : ℝ}
    (θ : HSMCoefficients n m d 1) {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ subDomainPlus d T (hsmShocks θ 0)) :
    hsmEval θ z = smoothSurrogate θ.xi z := by
  rw [hsmEval_apply, heavisideSum_apply, Fin.sum_univ_one,
    heavisideShock_of_gt (mem_subDomainPlus_iff.mp hz).2, mul_zero, add_zero]

/-- Single-shock segmented integral equivalence: for a single-shock Hybrid Surrogate Model
$\psi_\theta$ ($l = 1$) with integrable squared residual on $\mathcal{B}$, the reconstruction
loss splits into smooth polynomial integrals over $U_-(s)$ and $U_+(s)$. -/
theorem reconLoss_hsmEval_eq_segmented {n m d : ℕ} {T : ℝ}
    (θ : HSMCoefficients n m d 1) {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : IntegrableOn (fun z ↦ (hsmEval θ z - g z) ^ 2) (spaceTimeBox d T) volume) :
    reconLoss d T g (hsmEval θ) =
      (∫ z in subDomainMinus d T (hsmShocks θ 0),
        (smoothSurrogate θ.xi z + θ.heights 0 - g z) ^ 2) +
      ∫ z in subDomainPlus d T (hsmShocks θ 0),
        (smoothSurrogate θ.xi z - g z) ^ 2 := by
  let s := hsmShocks θ 0
  have hs_eq : s = polyShock (θ.shockCoeffs 0) := by
    ext x
    exact hsmShocks_apply θ 0 x
  have hs_meas : Measurable s := by
    rw [hs_eq]
    exact (contDiff_polyShock (θ.shockCoeffs 0) (k := (⊤ : ℕ∞))).continuous.measurable
  have hminus_meas : MeasurableSet (subDomainMinus d T s) :=
    measurableSet_subDomainMinus T hs_meas
  have hplus_meas : MeasurableSet (subDomainPlus d T s) :=
    measurableSet_subDomainPlus T hs_meas
  have hunion := subDomainMinus_union_subDomainPlus d T s
  have hminus_sub : subDomainMinus d T s ⊆ (spaceTimeBox d T : Set _) := by
    rw [← hunion]
    exact subset_union_left
  have hplus_sub : subDomainPlus d T s ⊆ (spaceTimeBox d T : Set _) := by
    rw [← hunion]
    exact subset_union_right
  rw [reconLoss_def, ← hunion,
    setIntegral_union (disjoint_subDomainMinus_subDomainPlus d T s) hplus_meas
      (hg.mono_set hminus_sub) (hg.mono_set hplus_sub)]
  congr 1
  · refine setIntegral_congr_fun hminus_meas fun z hz ↦ ?_
    simp only [hsmEval_single_of_mem_subDomainMinus θ hz]
  · refine setIntegral_congr_fun hplus_meas fun z hz ↦ ?_
    simp only [hsmEval_single_of_mem_subDomainPlus θ hz]

/-- Single-shock segmented integral equivalence for any $L^2(\mathcal{B})$ target $g$ and
$T \ge 0$. -/
theorem reconLoss_hsmEval_eq_segmented_of_memLp {n m d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (θ : HSMCoefficients n m d 1) {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : MemLp g 2 (volume.restrict (spaceTimeBox d T))) :
    reconLoss d T g (hsmEval θ) =
      (∫ z in subDomainMinus d T (hsmShocks θ 0),
        (smoothSurrogate θ.xi z + θ.heights 0 - g z) ^ 2) +
      ∫ z in subDomainPlus d T (hsmShocks θ 0),
        (smoothSurrogate θ.xi z - g z) ^ 2 := by
  exact reconLoss_hsmEval_eq_segmented θ (integrableOn_hsmEval_sub_sq hT θ hg)

/-! ### 2. Subdomain Quadrature Partitions and Discretized Reconstruction Loss -/

/-- Left multi-index subset $A^-_{n, d+1}(s) = \{\alpha \in A_{n, d+1} : p_\alpha \in U_-(s)\}$
of space-time Gauss-Legendre indices lying in the lower subdomain $U_-(s)$. -/
noncomputable def leftGridFinset (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) : Finset (MultiIndex n (d + 1)) :=
  @Finset.filter (MultiIndex n (d + 1))
    (fun α ↦ spaceTimeLegendreGrid n d T α ∈ subDomainMinus d T s)
    (Classical.decPred _) Finset.univ

/-- Membership in `leftGridFinset` holds iff the corresponding Gauss-Legendre node belongs to
`subDomainMinus`. -/
@[simp]
theorem mem_leftGridFinset_iff {n d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : MultiIndex n (d + 1)} :
    α ∈ leftGridFinset n d T s ↔ spaceTimeLegendreGrid n d T α ∈ subDomainMinus d T s := by
  simp [leftGridFinset]

/-- Right multi-index subset $A^+_{n, d+1}(s) = \{\alpha \in A_{n, d+1} : p_\alpha \in U_+(s)\}$
of space-time Gauss-Legendre indices lying in the upper subdomain $U_+(s)$. -/
noncomputable def rightGridFinset (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) : Finset (MultiIndex n (d + 1)) :=
  @Finset.filter (MultiIndex n (d + 1))
    (fun α ↦ spaceTimeLegendreGrid n d T α ∈ subDomainPlus d T s)
    (Classical.decPred _) Finset.univ

/-- Membership in `rightGridFinset` holds iff the corresponding Gauss-Legendre node belongs to
`subDomainPlus`. -/
@[simp]
theorem mem_rightGridFinset_iff {n d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : MultiIndex n (d + 1)} :
    α ∈ rightGridFinset n d T s ↔ spaceTimeLegendreGrid n d T α ∈ subDomainPlus d T s := by
  simp [rightGridFinset]

/-- Subtype of left Gauss-Legendre multi-indices $A^-_{n, d+1}(s)$, carrying canonical `Fintype`
and `DecidableEq` instances. -/
abbrev LeftGridIndex (n d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) : Type :=
  {α : MultiIndex n (d + 1) // α ∈ leftGridFinset n d T s}

/-- Subtype of right Gauss-Legendre multi-indices $A^+_{n, d+1}(s)$, carrying canonical `Fintype`
and `DecidableEq` instances. -/
abbrev RightGridIndex (n d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) : Type :=
  {α : MultiIndex n (d + 1) // α ∈ rightGridFinset n d T s}

/-- Disjointness of the left and right Gauss-Legendre multi-index subsets $A^-_{n, d+1}(s)$ and
$A^+_{n, d+1}(s)$. -/
theorem disjoint_leftGridFinset_rightGridFinset (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Disjoint (leftGridFinset n d T s) (rightGridFinset n d T s) := by
  refine Finset.disjoint_left.mpr fun α hL hR ↦ ?_
  exact Set.disjoint_left.mp (disjoint_subDomainMinus_subDomainPlus d T s)
    (mem_leftGridFinset_iff.mp hL) (mem_rightGridFinset_iff.mp hR)

/-- For $T > 0$, the left and right Gauss-Legendre multi-index subsets exhaust the entire tensor
multi-index set $A_{n, d+1}$. -/
theorem leftGridFinset_union_rightGridFinset {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    leftGridFinset n d T s ∪ rightGridFinset n d T s = Finset.univ := by
  ext α
  simp only [Finset.mem_union, mem_leftGridFinset_iff, mem_rightGridFinset_iff, Finset.mem_univ,
    iff_true]
  rw [← Set.mem_union, subDomainMinus_union_subDomainPlus]
  exact spaceTimeLegendreGrid_mem_spaceTimeBox hT α

/-- Left Gauss-Legendre training node set
$\mathfrak{u}_-(s) = \{p_\alpha \in P_{n, d+1} : p_\alpha \in U_-(s)\}$. -/
noncomputable def leftTrainingSet (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  spaceTimeLegendreGrid n d T '' (leftGridFinset n d T s : Set (MultiIndex n (d + 1)))

/-- Explicit image formula for `leftTrainingSet`. -/
theorem leftTrainingSet_def (n d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    leftTrainingSet n d T s =
      spaceTimeLegendreGrid n d T '' (leftGridFinset n d T s : Set (MultiIndex n (d + 1))) := by
  rfl

/-- Characterization of `leftTrainingSet` as the intersection of the full Gauss-Legendre grid
with `subDomainMinus`. -/
theorem leftTrainingSet_eq_range_inter (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    leftTrainingSet n d T s =
      Set.range (spaceTimeLegendreGrid n d T) ∩ subDomainMinus d T s := by
  rw [leftTrainingSet_def]
  ext z
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨⟨α, rfl⟩, mem_leftGridFinset_iff.mp hα⟩
  · rintro ⟨⟨α, rfl⟩, hα⟩
    exact ⟨α, mem_leftGridFinset_iff.mpr hα, rfl⟩

/-- Right Gauss-Legendre training node set
$\mathfrak{u}_+(s) = \{p_\alpha \in P_{n, d+1} : p_\alpha \in U_+(s)\}$. -/
noncomputable def rightTrainingSet (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  spaceTimeLegendreGrid n d T '' (rightGridFinset n d T s : Set (MultiIndex n (d + 1)))

/-- Explicit image formula for `rightTrainingSet`. -/
theorem rightTrainingSet_def (n d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    rightTrainingSet n d T s =
      spaceTimeLegendreGrid n d T '' (rightGridFinset n d T s : Set (MultiIndex n (d + 1))) := by
  rfl

/-- Characterization of `rightTrainingSet` as the intersection of the full Gauss-Legendre grid
with `subDomainPlus`. -/
theorem rightTrainingSet_eq_range_inter (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    rightTrainingSet n d T s =
      Set.range (spaceTimeLegendreGrid n d T) ∩ subDomainPlus d T s := by
  rw [rightTrainingSet_def]
  ext z
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨⟨α, rfl⟩, mem_rightGridFinset_iff.mp hα⟩
  · rintro ⟨⟨α, rfl⟩, hα⟩
    exact ⟨α, mem_rightGridFinset_iff.mpr hα, rfl⟩

/-- Left Chebyshev Vandermonde matrix $\mathbb{T}^-_{n, d+1}(s)$ evaluating the space-time
Chebyshev polynomial basis at the left training nodes $A^-_{n, d+1}(s)$. -/
noncomputable def leftChebyshevVandermonde (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (LeftGridIndex n d T s) (MultiIndex n (d + 1)) ℝ :=
  Matrix.of fun α β ↦
    evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1)

/-- Explicit matrix formula for `leftChebyshevVandermonde`. -/
theorem leftChebyshevVandermonde_def (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    leftChebyshevVandermonde n d T s =
      Matrix.of fun α β ↦
        evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Entrywise evaluation of `leftChebyshevVandermonde`. -/
@[simp]
theorem leftChebyshevVandermonde_apply (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (α : LeftGridIndex n d T s)
    (β : MultiIndex n (d + 1)) :
    leftChebyshevVandermonde n d T s α β =
      evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Multiplying `leftChebyshevVandermonde` by $\xi$ evaluates the Chebyshev polynomial surrogate
$Q_\xi$ at each left training node. -/
@[simp]
theorem leftChebyshevVandermonde_mulVec (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : MultiIndex n (d + 1) → ℝ)
    (α : LeftGridIndex n d T s) :
    (leftChebyshevVandermonde n d T s *ᵥ ξ) α =
      smoothSurrogate ξ (spaceTimeLegendreGrid n d T α.1) := by
  simp only [Matrix.mulVec, dotProduct, leftChebyshevVandermonde_apply, smoothSurrogate_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Right Chebyshev Vandermonde matrix $\mathbb{T}^+_{n, d+1}(s)$ evaluating the space-time
Chebyshev polynomial basis at the right training nodes $A^+_{n, d+1}(s)$. -/
noncomputable def rightChebyshevVandermonde (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (RightGridIndex n d T s) (MultiIndex n (d + 1)) ℝ :=
  Matrix.of fun α β ↦
    evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1)

/-- Explicit matrix formula for `rightChebyshevVandermonde`. -/
theorem rightChebyshevVandermonde_def (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    rightChebyshevVandermonde n d T s =
      Matrix.of fun α β ↦
        evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Entrywise evaluation of `rightChebyshevVandermonde`. -/
@[simp]
theorem rightChebyshevVandermonde_apply (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (α : RightGridIndex n d T s)
    (β : MultiIndex n (d + 1)) :
    rightChebyshevVandermonde n d T s α β =
      evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Multiplying `rightChebyshevVandermonde` by $\xi$ evaluates the Chebyshev polynomial surrogate
$Q_\xi$ at each right training node. -/
@[simp]
theorem rightChebyshevVandermonde_mulVec (n d : ℕ) (T : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : MultiIndex n (d + 1) → ℝ)
    (α : RightGridIndex n d T s) :
    (rightChebyshevVandermonde n d T s *ᵥ ξ) α =
      smoothSurrogate ξ (spaceTimeLegendreGrid n d T α.1) := by
  simp only [Matrix.mulVec, dotProduct, rightChebyshevVandermonde_apply, smoothSurrogate_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left Sobolev weight principal submatrix
$\mathbb{W}^{k-}_{n, d+1}(s) = (\mathbb{W}^k_{n, d+1})_{\alpha, \beta \in A^-_{n, d+1}(s)}$. -/
noncomputable def leftSobolevWeightMatrix (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (LeftGridIndex n d T s) (LeftGridIndex n d T s) ℝ :=
  (sobolevWeightMatrix n d T k).submatrix Subtype.val Subtype.val

/-- Explicit submatrix formula for `leftSobolevWeightMatrix`. -/
theorem leftSobolevWeightMatrix_def (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    leftSobolevWeightMatrix n d T k s =
      (sobolevWeightMatrix n d T k).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `leftSobolevWeightMatrix`. -/
@[simp]
theorem leftSobolevWeightMatrix_apply (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (α β : LeftGridIndex n d T s) :
    leftSobolevWeightMatrix n d T k s α β = sobolevWeightMatrix n d T k α.1 β.1 := by
  rfl

/-- Right Sobolev weight principal submatrix
$\mathbb{W}^{k+}_{n, d+1}(s) = (\mathbb{W}^k_{n, d+1})_{\alpha, \beta \in A^+_{n, d+1}(s)}$. -/
noncomputable def rightSobolevWeightMatrix (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (RightGridIndex n d T s) (RightGridIndex n d T s) ℝ :=
  (sobolevWeightMatrix n d T k).submatrix Subtype.val Subtype.val

/-- Explicit submatrix formula for `rightSobolevWeightMatrix`. -/
theorem rightSobolevWeightMatrix_def (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    rightSobolevWeightMatrix n d T k s =
      (sobolevWeightMatrix n d T k).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `rightSobolevWeightMatrix`. -/
@[simp]
theorem rightSobolevWeightMatrix_apply (n d : ℕ) (T : ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (α β : RightGridIndex n d T s) :
    rightSobolevWeightMatrix n d T k s α β = sobolevWeightMatrix n d T k α.1 β.1 := by
  rfl

/-- For $T > 0$, the left Sobolev weight principal submatrix $\mathbb{W}^{k-}_{n, d+1}(s)$ is
symmetric positive definite. -/
theorem posDef_leftSobolevWeightMatrix {n d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    (leftSobolevWeightMatrix n d T k s).PosDef := by
  rw [leftSobolevWeightMatrix_def]
  exact (posDef_sobolevWeightMatrix hT k).submatrix Subtype.val_injective

/-- For $T > 0$, the right Sobolev weight principal submatrix $\mathbb{W}^{k+}_{n, d+1}(s)$ is
symmetric positive definite. -/
theorem posDef_rightSobolevWeightMatrix {n d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    (rightSobolevWeightMatrix n d T k s).PosDef := by
  rw [rightSobolevWeightMatrix_def]
  exact (posDef_sobolevWeightMatrix hT k).submatrix Subtype.val_injective

/-- Left nodal residual vector
$\mathfrak{r}^-_{n, d+1} = \mathbb{T}^-_{n, d+1}(s)\,\xi + h - g(P^-_{n, d+1})$ on $U_-(s)$. -/
noncomputable def leftResidualVec {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    LeftGridIndex n d T (hsmShocks θ 0) → ℝ :=
  fun α ↦
    (leftChebyshevVandermonde n d T (hsmShocks θ 0) *ᵥ θ.xi) α + θ.heights 0 -
      g (spaceTimeLegendreGrid n d T α.1)

/-- Explicit function formula for `leftResidualVec`. -/
theorem leftResidualVec_def {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    leftResidualVec T g θ =
      fun α ↦
        (leftChebyshevVandermonde n d T (hsmShocks θ 0) *ᵥ θ.xi) α + θ.heights 0 -
          g (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Pointwise formula for `leftResidualVec`. -/
@[simp]
theorem leftResidualVec_apply {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1)
    (α : LeftGridIndex n d T (hsmShocks θ 0)) :
    leftResidualVec T g θ α =
      smoothSurrogate θ.xi (spaceTimeLegendreGrid n d T α.1) + θ.heights 0 -
        g (spaceTimeLegendreGrid n d T α.1) := by
  simp [leftResidualVec_def]

/-- Right nodal residual vector
$\mathfrak{r}^+_{n, d+1} = \mathbb{T}^+_{n, d+1}(s)\,\xi - g(P^+_{n, d+1})$ on $U_+(s)$. -/
noncomputable def rightResidualVec {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    RightGridIndex n d T (hsmShocks θ 0) → ℝ :=
  fun α ↦
    (rightChebyshevVandermonde n d T (hsmShocks θ 0) *ᵥ θ.xi) α -
      g (spaceTimeLegendreGrid n d T α.1)

/-- Explicit function formula for `rightResidualVec`. -/
theorem rightResidualVec_def {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    rightResidualVec T g θ =
      fun α ↦
        (rightChebyshevVandermonde n d T (hsmShocks θ 0) *ᵥ θ.xi) α -
          g (spaceTimeLegendreGrid n d T α.1) := by
  rfl

/-- Pointwise formula for `rightResidualVec`. -/
@[simp]
theorem rightResidualVec_apply {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1)
    (α : RightGridIndex n d T (hsmShocks θ 0)) :
    rightResidualVec T g θ α =
      smoothSurrogate θ.xi (spaceTimeLegendreGrid n d T α.1) -
        g (spaceTimeLegendreGrid n d T α.1) := by
  simp [rightResidualVec_def]

/-- Each entry of `leftResidualVec` equals the pointwise error
$\psi_\theta(p_\alpha) - g(p_\alpha)$ at the left Gauss-Legendre node $p_\alpha \in U_-(s)$. -/
theorem leftResidualVec_eq_hsmEval_sub {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1)
    (α : LeftGridIndex n d T (hsmShocks θ 0)) :
    leftResidualVec T g θ α =
      hsmEval θ (spaceTimeLegendreGrid n d T α.1) - g (spaceTimeLegendreGrid n d T α.1) := by
  rw [leftResidualVec_apply,
    hsmEval_single_of_mem_subDomainMinus θ (mem_leftGridFinset_iff.mp α.2)]

/-- Each entry of `rightResidualVec` equals the pointwise error
$\psi_\theta(p_\alpha) - g(p_\alpha)$ at the right Gauss-Legendre node $p_\alpha \in U_+(s)$. -/
theorem rightResidualVec_eq_hsmEval_sub {n m d : ℕ} (T : ℝ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1)
    (α : RightGridIndex n d T (hsmShocks θ 0)) :
    rightResidualVec T g θ α =
      hsmEval θ (spaceTimeLegendreGrid n d T α.1) - g (spaceTimeLegendreGrid n d T α.1) := by
  rw [rightResidualVec_apply,
    hsmEval_single_of_mem_subDomainPlus θ (mem_rightGridFinset_iff.mp α.2)]

/-- Discretized reconstruction loss
$\mathcal{L}^n_0[\theta] = (\mathfrak{r}^-)^T \mathbb{W}^{k-}_{n, d+1} \mathfrak{r}^- +
(\mathfrak{r}^+)^T \mathbb{W}^{k+}_{n, d+1} \mathfrak{r}^+$ of Sobolev cubature order $k \in
\mathbb{N}$. -/
noncomputable def discretizedReconLoss {n m d : ℕ} (T : ℝ) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) : ℝ :=
  dotProduct (leftResidualVec T g θ)
    (leftSobolevWeightMatrix n d T k (hsmShocks θ 0) *ᵥ leftResidualVec T g θ) +
  dotProduct (rightResidualVec T g θ)
    (rightSobolevWeightMatrix n d T k (hsmShocks θ 0) *ᵥ rightResidualVec T g θ)

/-- Explicit quadratic-form sum for `discretizedReconLoss`. -/
theorem discretizedReconLoss_def {n m d : ℕ} (T : ℝ) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    discretizedReconLoss T k g θ =
      dotProduct (leftResidualVec T g θ)
        (leftSobolevWeightMatrix n d T k (hsmShocks θ 0) *ᵥ leftResidualVec T g θ) +
      dotProduct (rightResidualVec T g θ)
        (rightSobolevWeightMatrix n d T k (hsmShocks θ 0) *ᵥ rightResidualVec T g θ) := by
  rfl

private lemma dotProduct_mulVec_nonneg_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    0 ≤ dotProduct x (M *ᵥ x) := by
  simpa using hM.posSemidef.dotProduct_mulVec_nonneg x

private lemma dotProduct_mulVec_eq_zero_iff_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    dotProduct x (M *ᵥ x) = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hx
    have hpos : 0 < dotProduct x (M *ᵥ x) := by
      simpa using hM.dotProduct_mulVec_pos hx
    exact hpos.ne' h0
  · rintro rfl
    simp

/-- For $T > 0$, the discretized reconstruction loss $\mathcal{L}^n_0[\theta]$ is nonnegative for
every Sobolev order $k \in \mathbb{N}$. -/
theorem discretizedReconLoss_nonneg {n m d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    0 ≤ discretizedReconLoss T k g θ := by
  rw [discretizedReconLoss_def]
  exact add_nonneg
    (dotProduct_mulVec_nonneg_of_posDef
      (posDef_leftSobolevWeightMatrix hT k (hsmShocks θ 0)) _)
    (dotProduct_mulVec_nonneg_of_posDef
      (posDef_rightSobolevWeightMatrix hT k (hsmShocks θ 0)) _)

/-- Exact nodal interpolation characterization: for $T > 0$ and any Sobolev order $k \in
\mathbb{N}$, the discretized reconstruction loss $\mathcal{L}^n_0[\theta]$ vanishes if and only if
$\psi_\theta$ agrees with $g$ at every node of the space-time Gauss-Legendre grid $P_{n, d+1}$. -/
theorem discretizedReconLoss_eq_zero_iff {n m d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    discretizedReconLoss T k g θ = 0 ↔
      ∀ α : MultiIndex n (d + 1),
        hsmEval θ (spaceTimeLegendreGrid n d T α) = g (spaceTimeLegendreGrid n d T α) := by
  have hL_pd : (leftSobolevWeightMatrix n d T k (hsmShocks θ 0)).PosDef :=
    posDef_leftSobolevWeightMatrix hT k (hsmShocks θ 0)
  have hR_pd : (rightSobolevWeightMatrix n d T k (hsmShocks θ 0)).PosDef :=
    posDef_rightSobolevWeightMatrix hT k (hsmShocks θ 0)
  rw [discretizedReconLoss_def,
    add_eq_zero_iff_of_nonneg (dotProduct_mulVec_nonneg_of_posDef hL_pd _)
      (dotProduct_mulVec_nonneg_of_posDef hR_pd _),
    dotProduct_mulVec_eq_zero_iff_of_posDef hL_pd,
    dotProduct_mulVec_eq_zero_iff_of_posDef hR_pd]
  constructor
  · rintro ⟨hL, hR⟩ α
    have hmem : α ∈ leftGridFinset n d T (hsmShocks θ 0) ∪
        rightGridFinset n d T (hsmShocks θ 0) := by
      rw [leftGridFinset_union_rightGridFinset hT]
      exact Finset.mem_univ α
    rcases Finset.mem_union.mp hmem with hαL | hαR
    · have h0 : leftResidualVec T g θ ⟨α, hαL⟩ = 0 := congrFun hL ⟨α, hαL⟩
      rw [leftResidualVec_eq_hsmEval_sub] at h0
      exact sub_eq_zero.mp h0
    · have h0 : rightResidualVec T g θ ⟨α, hαR⟩ = 0 := congrFun hR ⟨α, hαR⟩
      rw [rightResidualVec_eq_hsmEval_sub] at h0
      exact sub_eq_zero.mp h0
  · intro hall
    refine ⟨funext fun α ↦ ?_, funext fun α ↦ ?_⟩
    · rw [leftResidualVec_eq_hsmEval_sub, hall α.1, sub_self]
      rfl
    · rw [rightResidualVec_eq_hsmEval_sub, hall α.1, sub_self]
      rfl

/-- At Sobolev order $k = 0$ and $T > 0$, the subdomain discretized reconstruction loss reduces
identically to the full space-time Gauss-Legendre quadrature sum
$\sum_{\alpha \in A_{n, d+1}} \omega_\alpha (\psi_\theta(p_\alpha) - g(p_\alpha))^2$. -/
theorem discretizedReconLoss_zero_eq_quadrature {n m d : ℕ} {T : ℝ} (hT : 0 < T)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (θ : HSMCoefficients n m d 1) :
    discretizedReconLoss T 0 g θ =
      ∑ α : MultiIndex n (d + 1),
        spaceTimeLegendreWeight n d T α *
          (hsmEval θ (spaceTimeLegendreGrid n d T α) -
            g (spaceTimeLegendreGrid n d T α)) ^ 2 := by
  let s := hsmShocks θ 0
  let f : MultiIndex n (d + 1) → ℝ := fun α ↦
    spaceTimeLegendreWeight n d T α *
      (hsmEval θ (spaceTimeLegendreGrid n d T α) - g (spaceTimeLegendreGrid n d T α)) ^ 2
  have hL_diag : leftSobolevWeightMatrix n d T 0 s =
      Matrix.diagonal (fun α : LeftGridIndex n d T s ↦ spaceTimeLegendreWeight n d T α.1) := by
    ext α β
    by_cases hαβ : α = β
    · subst hαβ
      simp [sobolevWeightMatrix_zero, weightMatrix_def]
    · have hval : α.1 ≠ β.1 := fun h ↦ hαβ (Subtype.ext h)
      simp [sobolevWeightMatrix_zero, weightMatrix_def, hαβ, hval]
  have hR_diag : rightSobolevWeightMatrix n d T 0 s =
      Matrix.diagonal (fun α : RightGridIndex n d T s ↦ spaceTimeLegendreWeight n d T α.1) := by
    ext α β
    by_cases hαβ : α = β
    · subst hαβ
      simp [sobolevWeightMatrix_zero, weightMatrix_def]
    · have hval : α.1 ≠ β.1 := fun h ↦ hαβ (Subtype.ext h)
      simp [sobolevWeightMatrix_zero, weightMatrix_def, hαβ, hval]
  have hL_sum :
      dotProduct (leftResidualVec T g θ)
        (leftSobolevWeightMatrix n d T 0 s *ᵥ leftResidualVec T g θ) =
      ∑ α ∈ leftGridFinset n d T s, f α := by
    rw [hL_diag]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hcongr : ∀ α : LeftGridIndex n d T s,
        leftResidualVec T g θ α * (spaceTimeLegendreWeight n d T α.1 * leftResidualVec T g θ α) =
          f α.1 := by
      intro α
      rw [leftResidualVec_eq_hsmEval_sub]
      dsimp only [f]
      ring
    simp_rw [hcongr]
    exact Finset.sum_coe_sort (leftGridFinset n d T s) f
  have hR_sum :
      dotProduct (rightResidualVec T g θ)
        (rightSobolevWeightMatrix n d T 0 s *ᵥ rightResidualVec T g θ) =
      ∑ α ∈ rightGridFinset n d T s, f α := by
    rw [hR_diag]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hcongr : ∀ α : RightGridIndex n d T s,
        rightResidualVec T g θ α *
          (spaceTimeLegendreWeight n d T α.1 * rightResidualVec T g θ α) = f α.1 := by
      intro α
      rw [rightResidualVec_eq_hsmEval_sub]
      dsimp only [f]
      ring
    simp_rw [hcongr]
    exact Finset.sum_coe_sort (rightGridFinset n d T s) f
  rw [discretizedReconLoss_def, hL_sum, hR_sum,
    ← Finset.sum_union (disjoint_leftGridFinset_rightGridFinset n d T s),
    leftGridFinset_union_rightGridFinset hT s]

private lemma mul_mem_restrictDegree_two_mul_add_one {σ : Type*} {n : ℕ}
    {Q : MvPolynomial σ ℝ} (hQ : Q ∈ MvPolynomial.restrictDegree σ ℝ n) :
    Q * Q ∈ MvPolynomial.restrictDegree σ ℝ (2 * n + 1) := by
  classical
  rw [MvPolynomial.mem_restrictDegree] at hQ ⊢
  intro s hs i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Q Q hs)
  rw [Finsupp.add_apply]
  have ha' := hQ a ha i
  have hb' := hQ b hb i
  omega

/-- Zero quadrature error under a matched jump: when $T > 0$,
$g = \mathrm{evalPoly}\,P + h^* H_{s^*}$ on $\mathcal{B}$ for $P \in \Pi_{n, d+1}$,
$s_\theta = s^*$ on $\Omega$, and $h_\theta = h^*$, the order-$0$ discretized reconstruction loss
equals the exact continuous $L^2(\mathcal{B})$ loss $\mathcal{L}_0[\psi_\theta]$. -/
theorem discretizedReconLoss_zero_eq_reconLoss_of_matchedJump {n m d : ℕ} {T : ℝ} (hT : 0 < T)
    (θ : HSMCoefficients n m d 1) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n)
    {sStar : EuclideanSpace ℝ (Fin d) → ℝ} {hStar : ℝ}
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : EqOn g (fun z ↦ evalPoly P z + hStar * heavisideShock sStar z) (spaceTimeBox d T))
    (hs : EqOn (hsmShocks θ 0) sStar (openCube d))
    (hh : θ.heights 0 = hStar) :
    discretizedReconLoss T 0 g θ = reconLoss d T g (hsmEval θ) := by
  let Q : MvPolynomial (Fin (d + 1)) ℝ := smoothSurrogatePoly θ.xi - P
  have hQ : Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n :=
    Submodule.sub_mem _ (smoothSurrogatePoly_mem_restrictDegree θ.xi) hP
  have herr : ∀ z ∈ (spaceTimeBox d T : Set _),
      hsmEval θ z - g z = evalPoly Q z := by
    intro z hz
    have hshock : heavisideShock (hsmShocks θ 0) z = heavisideShock sStar z := by
      simp only [heavisideShock_apply, hs (mem_spaceTimeBox_iff.mp hz).1]
    have hgz : g z = evalPoly P z + hStar * heavisideShock sStar z := hg hz
    have hsm : smoothSurrogate θ.xi z = evalPoly (smoothSurrogatePoly θ.xi) z :=
      congrFun (smoothSurrogate_def θ.xi) z
    rw [hgz, hsmEval_apply, heavisideSum_apply, Fin.sum_univ_one, hh, hshock, hsm]
    simp only [Q, evalPoly_sub]
    ring
  rw [discretizedReconLoss_zero_eq_quadrature hT]
  have hsum :
      (∑ α : MultiIndex n (d + 1),
        spaceTimeLegendreWeight n d T α *
          (hsmEval θ (spaceTimeLegendreGrid n d T α) -
            g (spaceTimeLegendreGrid n d T α)) ^ 2) =
      ∑ α : MultiIndex n (d + 1),
        spaceTimeLegendreWeight n d T α *
          evalPoly (Q * Q) (spaceTimeLegendreGrid n d T α) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [herr _ (spaceTimeLegendreGrid_mem_spaceTimeBox hT α), evalPoly_mul, sq]
  rw [hsum, spaceTimeQuadrature_exact hT (mul_mem_restrictDegree_two_mul_add_one hQ),
    reconLoss_def]
  refine setIntegral_congr_fun (spaceTimeBox d T).isOpen.measurableSet fun z hz ↦ ?_
  simp only [herr z hz, evalPoly_mul, sq]

/-- Exact polynomial-jump recovery: if $g = \mathrm{evalPoly}\,P + h^* H_{s^*}$ on $\mathcal{B}$
with $P \in \Pi_{n, d+1}$ and $s^*$ realized on $\Omega$ by a polynomial shock parameter $c^*$,
there exist Hybrid Surrogate Model parameters $\theta$ achieving exact agreement on $\mathcal{B}$
and simultaneously zero discrete loss (for every Sobolev order $k \in \mathbb{N}$), zero
continuous $L^2(\mathcal{B})$ loss, and zero variational reconstruction infimum. -/
theorem exists_hsmCoefficients_exact_recovery {n m d : ℕ} {T : ℝ} (hT : 0 < T)
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n)
    {sStar : EuclideanSpace ℝ (Fin d) → ℝ} (cStar : MultiIndex m d → ℝ) (hStar : ℝ)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : EqOn g (fun z ↦ evalPoly P z + hStar * heavisideShock sStar z) (spaceTimeBox d T))
    (hs : EqOn (polyShock cStar) sStar (openCube d)) :
    ∃ θ : HSMCoefficients n m d 1,
      EqOn (hsmEval θ) g (spaceTimeBox d T) ∧
      (∀ k : ℕ, discretizedReconLoss T k g θ = 0) ∧
      reconLoss d T g (hsmEval θ) = 0 ∧
      reconVariationalInf n d T (hsmShocks θ) θ.heights g = 0 := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_smoothSurrogatePoly hP
  let θ : HSMCoefficients n m d 1 :=
    { xi := ξ
      heights := fun _ ↦ hStar
      shockCoeffs := fun _ ↦ cStar }
  have heq : EqOn (hsmEval θ) g (spaceTimeBox d T) := by
    intro z hz
    have hshock : heavisideShock (hsmShocks θ 0) z = heavisideShock sStar z := by
      simp only [θ, hsmShocks_apply, heavisideShock_apply, hs (mem_spaceTimeBox_iff.mp hz).1]
    have hgz : g z = evalPoly P z + hStar * heavisideShock sStar z := hg hz
    have hsm : smoothSurrogate θ.xi z = evalPoly P z := by
      have h1 : smoothSurrogate ξ z = evalPoly (smoothSurrogatePoly ξ) z :=
        congrFun (smoothSurrogate_def ξ) z
      simpa [θ, hξ] using h1
    rw [hgz, hsmEval_apply, heavisideSum_apply, Fin.sum_univ_one, hshock, hsm]
  have hloss : reconLoss d T g (hsmEval θ) = 0 := reconLoss_eq_zero_of_eqOn heq
  refine ⟨θ, heq, ?_, hloss, ?_⟩
  · intro k
    exact (discretizedReconLoss_eq_zero_iff hT k g θ).mpr fun α ↦
      heq (spaceTimeLegendreGrid_mem_spaceTimeBox hT α)
  · exact le_antisymm
      (hloss ▸ reconVariationalInf_le_reconLoss_hsmEval T θ g)
      (reconVariationalInf_nonneg n d T (hsmShocks θ) θ.heights g)

/-! ### 3. Discontinuous Benchmark Target (Experiment 1) -/

/-- Quadratic temporal phase modulation $f(t) = \frac{3}{10} t^2 - \frac{3}{10}$. -/
noncomputable def exp1TimeModulation (t : ℝ) : ℝ :=
  (3 / 10 : ℝ) * t ^ 2 - 3 / 10

/-- Unapplied function definition for `exp1TimeModulation`. -/
theorem exp1TimeModulation_def :
    exp1TimeModulation = fun t : ℝ ↦ (3 / 10 : ℝ) * t ^ 2 - 3 / 10 := by
  rfl

/-- Pointwise evaluation of `exp1TimeModulation`. -/
@[simp]
theorem exp1TimeModulation_apply (t : ℝ) :
    exp1TimeModulation t = (3 / 10 : ℝ) * t ^ 2 - 3 / 10 := by
  rfl

/-- Analytical smooth profile $\Phi(g)(x, t) = \sin(5 x - f(t))$ on $\mathbb{R}^2$. -/
noncomputable def exp1SmoothPart (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (5 * z 0 - exp1TimeModulation (z 1))

/-- Unapplied function definition for `exp1SmoothPart`. -/
theorem exp1SmoothPart_def :
    exp1SmoothPart =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (5 * z 0 - exp1TimeModulation (z 1)) := by
  rfl

/-- Pointwise evaluation of `exp1SmoothPart`. -/
@[simp]
theorem exp1SmoothPart_apply (z : EuclideanSpace ℝ (Fin 2)) :
    exp1SmoothPart z = Real.sin (5 * z 0 - exp1TimeModulation (z 1)) := by
  rfl

/-- The smooth component `exp1SmoothPart` is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_exp1SmoothPart : ContDiff ℝ (⊤ : ℕ∞) exp1SmoothPart := by
  have hproj0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hproj1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hmod : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 2) ↦ exp1TimeModulation (z 1)) :=
    (contDiff_const.mul (hproj1.pow 2)).sub contDiff_const
  rw [exp1SmoothPart_def]
  exact Real.contDiff_sin.comp ((contDiff_const.mul hproj0).sub hmod)

/-- Discontinuous benchmark target $g(x, t) = \sin(5 x - f(t)) + 5 H_{s^*}(x, t)$ with jump
height $h^* = 5$ along $s^*$. -/
noncomputable def exp1Target (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  exp1SmoothPart z + 5 * heavisideShock sStar z

/-- Unapplied function definition for `exp1Target`. -/
theorem exp1Target_def (sStar : EuclideanSpace ℝ (Fin 1) → ℝ) :
    exp1Target sStar =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ exp1SmoothPart z + 5 * heavisideShock sStar z := by
  rfl

/-- Pointwise evaluation of `exp1Target`. -/
@[simp]
theorem exp1Target_apply (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    exp1Target sStar z = exp1SmoothPart z + 5 * heavisideShock sStar z := by
  rfl

/-- Applying the stitching map $\Phi$ with shock $s^*$ and height $5$ to `exp1Target sStar`
recovers the $C^\infty$ profile `exp1SmoothPart` exactly. -/
@[simp]
theorem stitchMap_exp1Target (sStar : EuclideanSpace ℝ (Fin 1) → ℝ) :
    stitchMap (fun _ : Fin 1 ↦ sStar) (fun _ : Fin 1 ↦ (5 : ℝ)) (exp1Target sStar) =
      exp1SmoothPart := by
  ext z
  rw [stitchMap_apply, exp1Target_apply, heavisideSum_single]
  ring

/-- For $T > 0$ and any $C^1$ shock surface $s^* : [-1, 1] \to [0, T]$, the benchmark target
`exp1Target sStar` belongs to the single-jump bounded-variation space $M_1(\mathcal{B})$. -/
theorem exp1Target_memJumpSpace {T : ℝ} (hT : 0 < T)
    {sStar : EuclideanSpace ℝ (Fin 1) → ℝ} (hs : IsShockSurface 1 T sStar) :
    MemJumpSpace 1 T 1 (exp1Target sStar) := by
  let S : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ sStar
  let h : Fin 1 → ℝ := fun _ ↦ 5
  have heq : exp1Target sStar = exp1SmoothPart + heavisideSum S h := by
    ext z
    simp [S, h, exp1Target_apply]
  refine memJumpSpace_iff.mpr ⟨S, fun _ ↦ hs, ?_⟩
  refine memJumpSpaceWith_iff.mpr ⟨?_, exp1SmoothPart, h,
    contDiff_exp1SmoothPart.continuous.continuousOn, fun z _ ↦ congrFun heq z⟩
  rw [heq]
  exact (contDiff_memBV hT (contDiff_exp1SmoothPart.of_le (by simp))).add
    (heavisideSum_memBV hT (fun _ ↦ hs) h)

/-- Whenever the shock profile $s^*$ crosses the open time interval $(0, T)$ at an interior
spatial point $x_0 \in (-1, 1)$, `exp1Target sStar` has a genuine jump discontinuity of height $5$
and is not continuous on $\mathcal{B}$. -/
theorem not_continuousOn_exp1Target {T : ℝ} {sStar : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hs₀ : sStar (point1D x₀) ∈ Set.Ioo 0 T) :
    ¬ ContinuousOn (exp1Target sStar) (spaceTimeBox 1 T) := by
  intro hcont
  let t₀ : ℝ := sStar (point1D x₀)
  let slice : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ spaceTime1D x₀ t
  have hslice_cont : Continuous slice := by
    have heq : slice = fun t ↦ spaceTimePoint (point1D x₀) t :=
      funext fun t ↦ spaceTime1D_def x₀ t
    rw [heq]
    exact continuous_spaceTimePoint.comp (continuous_const.prodMk continuous_id)
  have hx₀_mem : point1D x₀ ∈ openCube 1 := by
    rw [mem_openCube_iff]
    intro i
    fin_cases i
    simpa using hx₀
  have hmaps : MapsTo slice (Set.Ioo 0 T) (spaceTimeBox 1 T) := by
    intro t ht
    change spaceTime1D x₀ t ∈ spaceTimeBox 1 T
    rw [spaceTime1D_def, spaceTimePoint_mem_spaceTimeBox_iff]
    exact ⟨hx₀_mem, ht⟩
  have hf_contAt : ContinuousAt (fun t ↦ exp1Target sStar (slice t)) t₀ :=
    (hcont.comp hslice_cont.continuousOn hmaps).continuousAt (isOpen_Ioo.mem_nhds hs₀)
  have hsm_contAt : ContinuousAt (fun t ↦ exp1SmoothPart (slice t)) t₀ :=
    (contDiff_exp1SmoothPart.continuous.comp hslice_cont).continuousAt
  let jumpSlice : ℝ → ℝ := fun t ↦ exp1Target sStar (slice t) - exp1SmoothPart (slice t)
  have hj_contAt : ContinuousAt jumpSlice t₀ := hf_contAt.sub hsm_contAt
  have hj_t₀ : jumpSlice t₀ = 5 := by
    have hle : timeProj 1 (slice t₀) ≤ sStar (spaceProj 1 (slice t₀)) := by
      simp [slice, t₀]
    simp [jumpSlice, exp1Target_apply, heavisideShock_of_le hle]
  have hj_Ioi : EqOn jumpSlice (fun _ ↦ (0 : ℝ)) (Set.Ioi t₀) := by
    intro t ht
    have hgt : sStar (spaceProj 1 (slice t)) < timeProj 1 (slice t) := by
      simpa [slice, t₀] using ht
    simp [jumpSlice, exp1Target_apply, heavisideShock_of_gt hgt]
  have htend_five : Tendsto jumpSlice (𝓝[Set.Ioi t₀] t₀) (𝓝 5) :=
    hj_t₀ ▸ hj_contAt.continuousWithinAt
  have htend_zero : Tendsto jumpSlice (𝓝[Set.Ioi t₀] t₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall hj_Ioi)).symm
  have hneBot : (𝓝[Set.Ioi t₀] t₀).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h50 : (5 : ℝ) = 0 := tendsto_nhds_unique' hneBot htend_five htend_zero
  norm_num at h50

/-- Concrete nonlinear $C^\infty$ shock surface $s^*(x) = \frac{1}{2} + \frac{1}{4} x_0^2$ on
$[-1, 1]$ with values in $[\frac{1}{2}, \frac{3}{4}] \subseteq (0, 1)$, simultaneously witnessing
the benchmark hypotheses on $T = 1$. -/
noncomputable def exp1NonlinearShock (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 2 + (1 / 4 : ℝ) * (x 0) ^ 2

/-- Unapplied function definition for `exp1NonlinearShock`. -/
theorem exp1NonlinearShock_def :
    exp1NonlinearShock = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / 2 + (1 / 4 : ℝ) * (x 0) ^ 2 := by
  rfl

/-- Pointwise evaluation of `exp1NonlinearShock`. -/
@[simp]
theorem exp1NonlinearShock_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exp1NonlinearShock x = 1 / 2 + (1 / 4 : ℝ) * (x 0) ^ 2 := by
  rfl

/-- `exp1NonlinearShock` is a valid $C^1$ shock surface on $[-1, 1]$ for $T = 1$, and its
associated benchmark target `exp1Target exp1NonlinearShock` lies in $M_1(\mathcal{B})$ while
failing to be continuous on $\mathcal{B}$. -/
theorem exp1NonlinearShock_instantiation :
    IsShockSurface 1 1 exp1NonlinearShock ∧
    MemJumpSpace 1 1 1 (exp1Target exp1NonlinearShock) ∧
    ¬ ContinuousOn (exp1Target exp1NonlinearShock) (spaceTimeBox 1 1) := by
  have hs_smooth : ContDiff ℝ 1 exp1NonlinearShock := by
    rw [exp1NonlinearShock_def]
    have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    exact contDiff_const.add (contDiff_const.mul (hproj.pow 2))
  have hs_maps : MapsTo exp1NonlinearShock (closedCube 1) (Set.Icc 0 1) := by
    intro x hx
    rw [exp1NonlinearShock_apply]
    have hx0 := mem_closedCube_iff.mp hx 0
    have hsq0 : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    have hsq1 : (x 0) ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2]
    exact ⟨by linarith, by linarith⟩
  have hs : IsShockSurface 1 1 exp1NonlinearShock :=
    isShockSurface_iff.mpr ⟨hs_smooth.contDiffOn, hs_maps⟩
  refine ⟨hs, exp1Target_memJumpSpace zero_lt_one hs,
    not_continuousOn_exp1Target (x₀ := 0) (by norm_num) ?_⟩
  simp only [exp1NonlinearShock_apply, point1D_apply_zero, Set.mem_Ioo]
  norm_num

end Papers.arxiv_2408_02497

end
