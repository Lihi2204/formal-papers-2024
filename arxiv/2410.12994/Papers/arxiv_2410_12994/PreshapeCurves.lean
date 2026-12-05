module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2410_12994.SeparableShapeTensors

/-!
# Regularized Lipschitz Preshape Curves and Arc-Length Reparametrization

This module formalizes Section 1.6 (`Preshapes as Boundary Curves`)
of Zachary Grey, Nicholas Fisher, and Andrew Glaws,
*Explainable Binary Classification of Separable Shape Ensembles* (`arXiv:2410.12994v1`).

## Main declarations

* `Papers.arxiv_2410_12994.lipschitzCurveSpace`,
  `Papers.arxiv_2410_12994.ae_differentiableWithinAt_of_mem_lipschitzCurveSpace`,
  `Papers.arxiv_2410_12994.integrableOn_of_mem_lipschitzCurveSpace_Icc`,
  `Papers.arxiv_2410_12994.memLp_of_mem_lipschitzCurveSpace_Icc`,
  `Papers.arxiv_2410_12994.integrableOn_norm_deriv_of_mem_lipschitzCurveSpace_Icc`:
  regularized Lipschitz curve spaces $\mathcal{C}_d(\lambda_r)$, nesting, componentwise bounds,
  Rademacher a.e. differentiability, $L^2$ membership, and integrable speed
  $\|\dot{\boldsymbol{c}}\|$ on compact intervals.
* `Papers.arxiv_2410_12994.arcLength`,
  `Papers.arxiv_2410_12994.arcLength_comp_eq_integral_mul_abs_deriv`,
  `Papers.arxiv_2410_12994.arcLength_reparam_invariance_on`,
  `Papers.arxiv_2410_12994.arcLength_reparam_invariance`,
  `Papers.arxiv_2410_12994.arcLength_rigid_invariance`:
  arc-length functional $\xi^{-1}(t) = \int_0^t \|\dot{\boldsymbol{c}}(s)\| \, ds$, pushforward
  speed Jacobian, monotone reparametrization invariance, inverse-speed unit-length normalization,
  and rigid-motion invariance.

## Source correspondence

* Section 1.6 (`\label{subsec:preshapes}`, Eqs. 5–10, lines 262–310):
  `\label{eq:reg_Hilbert_space}`, Rademacher integrable speed (line 269), arc-length
  reparametrization and rigid-motion invariance.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2410_12994

open MeasureTheory
open scoped RealInnerProductSpace Topology NNReal ENNReal

attribute [local instance] Classical.propDecidable

/-! ### Section 1.6: Regularized Lipschitz Preshape Curves and Arc-Length Reparametrization -/

/-- The regularized Lipschitz curve space
$\mathcal{C}_d(\lambda_r) = \{\boldsymbol{c} : \mathbb{R} \to \mathbb{R}^d \mid \forall u, s \in
\mathcal{I}, \|\boldsymbol{c}(u) - \boldsymbol{c}(s)\| \le \lambda_r |u - s|\}$. -/
def lipschitzCurveSpace (I : Set ℝ) (d : ℕ) (lam_r : ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin d)) :=
  {c | ∀ u ∈ I, ∀ s ∈ I, ‖c u - c s‖ ≤ lam_r * |u - s|}

theorem lipschitzCurveSpace_def (I : Set ℝ) (d : ℕ) (lam_r : ℝ) :
    lipschitzCurveSpace I d lam_r =
      {c : ℝ → EuclideanSpace ℝ (Fin d) | ∀ u ∈ I, ∀ s ∈ I, ‖c u - c s‖ ≤ lam_r * |u - s|} :=
  rfl

@[simp, grind =]
theorem mem_lipschitzCurveSpace_iff {I : Set ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} :
    c ∈ lipschitzCurveSpace I d lam_r ↔
      ∀ u ∈ I, ∀ s ∈ I, ‖c u - c s‖ ≤ lam_r * |u - s| :=
  Iff.rfl

/-- Nesting of regularized Lipschitz curve spaces: if $\lambda_r \le \lambda_{r+1}$, then
$\mathcal{C}_d(\lambda_r) \subseteq \mathcal{C}_d(\lambda_{r+1})$. -/
theorem lipschitzCurveSpace_mono {I : Set ℝ} {d : ℕ} {lam_r lam_next : ℝ}
    (hlam : lam_r ≤ lam_next) :
    lipschitzCurveSpace I d lam_r ⊆ lipschitzCurveSpace I d lam_next := by
  intro c hc u hu s hs
  exact (hc u hu s hs).trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg (u - s)))

/-- Componentwise Lipschitz bound criterion: if each coordinate $c_i$ is $\lambda_{i,r}$-Lipschitz
on $\mathcal{I}$ and $\|(\lambda_{1,r}, \dots, \lambda_{d,r})\|_2 \le \lambda_r$, then
$\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$. -/
theorem mem_lipschitzCurveSpace_of_componentwise {I : Set ℝ} {d : ℕ} {lam_r : ℝ}
    {lam_vec : Fin d → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcomp : ∀ i : Fin d, ∀ u ∈ I, ∀ s ∈ I, |c u i - c s i| ≤ lam_vec i * |u - s|)
    (hlam : ‖WithLp.toLp 2 lam_vec‖ ≤ lam_r) :
    c ∈ lipschitzCurveSpace I d lam_r := by
  intro u hu s hs
  have hsq : ‖c u - c s‖ ^ 2 ≤ (‖WithLp.toLp 2 lam_vec‖ * |u - s|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hcomp i u hu s hs
    have h1 : ‖(c u - c s) i‖ = |c u i - c s i| := Real.norm_eq_abs _
    have h2 : ‖(WithLp.toLp 2 lam_vec) i‖ ^ 2 = (lam_vec i) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hnorm_le : ‖c u - c s‖ ≤ ‖WithLp.toLp 2 lam_vec‖ * |u - s| :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))).mp hsq
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg (u - s)))

/-- Bridge from `lipschitzCurveSpace` to Mathlib's `LipschitzOnWith`. -/
theorem lipschitzOnWith_of_mem_lipschitzCurveSpace {I : Set ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : c ∈ lipschitzCurveSpace I d lam_r) :
    LipschitzOnWith (Real.toNNReal (max lam_r 0)) c I := by
  intro u hu s hs
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (le_max_right lam_r 0),
    ← ENNReal.ofReal_mul (le_max_right lam_r 0)]
  exact ENNReal.ofReal_le_ofReal
    ((hc u hu s hs).trans (mul_le_mul_of_nonneg_right (le_max_left lam_r 0) (abs_nonneg _)))

theorem continuousOn_of_mem_lipschitzCurveSpace {I : Set ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : c ∈ lipschitzCurveSpace I d lam_r) :
    ContinuousOn c I :=
  (lipschitzOnWith_of_mem_lipschitzCurveSpace hc).continuousOn

/-- Rademacher's theorem for $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$: every regularized
Lipschitz curve is differentiable within $\mathcal{I}$ almost everywhere with respect to Lebesgue
measure. -/
theorem ae_differentiableWithinAt_of_mem_lipschitzCurveSpace {I : Set ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : c ∈ lipschitzCurveSpace I d lam_r) :
    ∀ᵐ s ∂volume, s ∈ I → DifferentiableWithinAt ℝ c I s :=
  (lipschitzOnWith_of_mem_lipschitzCurveSpace hc).ae_differentiableWithinAt_of_mem

theorem norm_sub_le_of_mem_lipschitzCurveSpace_Icc {a b : ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hlam : 0 ≤ lam_r)
    (hc : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r)
    {u s : ℝ} (hu : u ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    ‖c u - c s‖ ≤ lam_r * (b - a) := by
  have habs : |u - s| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hu.2, hs.1],
    by linarith [hs.2, hu.1]⟩
  exact (hc u hu s hs).trans (mul_le_mul_of_nonneg_left habs hlam)

theorem norm_le_of_mem_lipschitzCurveSpace_Icc {a b : ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a ≤ b) (hlam : 0 ≤ lam_r)
    (hc : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ‖c u‖ ≤ ‖c a‖ + lam_r * (b - a) := by
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  calc
    ‖c u‖ = ‖c a + (c u - c a)‖ := by abel_nf
    _ ≤ ‖c a‖ + ‖c u - c a‖ := norm_add_le _ _
    _ ≤ ‖c a‖ + lam_r * (b - a) := add_le_add_right
      (norm_sub_le_of_mem_lipschitzCurveSpace_Icc hlam hc hu ha) _

/-- Every $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$ on a compact interval $[a, b]$ is Bochner
integrable with respect to any measure finite on compacts. -/
theorem integrableOn_of_mem_lipschitzCurveSpace_Icc {a b : ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn c (Set.Icc a b) μ :=
  (continuousOn_of_mem_lipschitzCurveSpace hc).integrableOn_Icc

/-- Every $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$ on $[a, b]$ belongs to $L^2([a, b], \mu)$
for any measure $\mu$ whose restriction to $[a, b]$ is finite. -/
theorem memLp_of_mem_lipschitzCurveSpace_Icc {a b : ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a ≤ b)
    (hc : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r)
    (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Set.Icc a b))] :
    MemLp c 2 (μ.restrict (Set.Icc a b)) := by
  have hcont : ContinuousOn c (Set.Icc a b) := continuousOn_of_mem_lipschitzCurveSpace hc
  have hmeas : AEStronglyMeasurable c (μ.restrict (Set.Icc a b)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  let L := max lam_r 0
  have hcL : c ∈ lipschitzCurveSpace (Set.Icc a b) d L :=
    lipschitzCurveSpace_mono (le_max_left lam_r 0) hc
  refine MemLp.of_bound hmeas (‖c a‖ + L * (b - a)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact norm_le_of_mem_lipschitzCurveSpace_Icc hab (le_max_right lam_r 0) hcL hs

/-- Every $\boldsymbol{c} \in \mathcal{C}_d(\lambda_r)$ on $[a, b]$ has Lebesgue-integrable speed
$\int_{[a, b]} \|\dot{\boldsymbol{c}}(s)\| \, ds < \infty$. -/
theorem integrableOn_norm_deriv_of_mem_lipschitzCurveSpace_Icc {a b : ℝ} {d : ℕ} {lam_r : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ lipschitzCurveSpace (Set.Icc a b) d lam_r) :
    IntegrableOn (fun s ↦ ‖deriv c s‖) (Set.Icc a b) volume := by
  borelize (EuclideanSpace ℝ (Fin d))
  rw [IntegrableOn, ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖deriv c s‖) (volume.restrict (Set.Ioo a b)) :=
    (measurable_deriv c).norm.aestronglyMeasurable
  let C : ℝ≥0 := Real.toNNReal (max lam_r 0)
  have hlip : LipschitzOnWith C c (Set.Icc a b) := lipschitzOnWith_of_mem_lipschitzCurveSpace hc
  refine Integrable.of_bound hmeas (C : ℝ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) hlip

/-- Arc-length integral with respect to a general measure $\mu$ on $[0, t]$, given a curve velocity
field $\boldsymbol{v}(s) = \dot{\boldsymbol{c}}(s)$. -/
def arcLengthWithMeasure {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Icc 0 t, ‖v s‖ ∂μ

theorem arcLengthWithMeasure_def {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) (t : ℝ) :
    arcLengthWithMeasure v μ t = ∫ s in Set.Icc 0 t, ‖v s‖ ∂μ :=
  rfl

/-- Indicator density $\rho(s) = \mathbf{1}_{\mathcal{I}}(s)$ of the curve parameter domain
$\mathcal{I} \subset \mathbb{R}$. -/
def uniformCurveDensity (I : Set ℝ) (s : ℝ) : ℝ :=
  if s ∈ I then 1 else 0

theorem uniformCurveDensity_def (I : Set ℝ) (s : ℝ) :
    uniformCurveDensity I s = if s ∈ I then 1 else 0 :=
  rfl

@[simp]
theorem uniformCurveDensity_of_mem {I : Set ℝ} {s : ℝ} (hs : s ∈ I) :
    uniformCurveDensity I s = 1 := by
  simp [uniformCurveDensity, hs]

@[simp]
theorem uniformCurveDensity_of_notMem {I : Set ℝ} {s : ℝ} (hs : s ∉ I) :
    uniformCurveDensity I s = 0 := by
  simp [uniformCurveDensity, hs]

/-- The arc-length function $\xi^{-1}(t) = \int_0^t \|\dot{\boldsymbol{c}}(s)\| \, ds$ of a curve
$\boldsymbol{c} : \mathbb{R} \to \mathbb{R}^d$. -/
def arcLength {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ‖deriv c s‖

theorem arcLength_def {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    arcLength c t = ∫ s in (0 : ℝ)..t, ‖deriv c s‖ :=
  rfl

@[simp]
theorem arcLength_zero {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    arcLength c 0 = 0 :=
  intervalIntegral.integral_same

private theorem norm_deriv_comp_eq {d : ℕ} (c : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) (s : ℝ)
    (hc : DifferentiableAt ℝ c (γ s)) (hγ : DifferentiableAt ℝ γ s) :
    ‖deriv (c ∘ γ) s‖ = ‖deriv c (γ s)‖ * |deriv γ s| := by
  rw [deriv.scomp s hc hγ, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Pushforward speed identity: reparametrizing $\tilde{\boldsymbol{c}} = \boldsymbol{c} \circ
\gamma$ transforms the arc-length integral by the speed Jacobian $|\dot{\gamma}(s)|$. -/
theorem arcLength_comp_eq_integral_mul_abs_deriv {d : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) (t : ℝ)
    (hc : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ c (γ s))
    (hγ : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ γ s) :
    arcLength (c ∘ γ) t = ∫ s in (0 : ℝ)..t, ‖deriv c (γ s)‖ * |deriv γ s| := by
  unfold arcLength
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  exact norm_deriv_comp_eq c γ s (hc s hs) (hγ s hs)

/-- Localized reparametrization invariance of arc-length on $[0, t]$: requires differentiability
and nonnegativity of $\dot{\gamma}$ only on the compact parameter interval rather than all of
$\mathbb{R}$. -/
theorem arcLength_reparam_invariance_on {d : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) (t : ℝ)
    (hc : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ c (γ s))
    (hγ : ∀ s ∈ Set.uIcc 0 t, DifferentiableAt ℝ γ s)
    (hγ0 : γ 0 = 0)
    (hγ_nonneg : ∀ s ∈ Set.uIcc 0 t, 0 ≤ deriv γ s) :
    arcLength (c ∘ γ) t = arcLength c (γ t) := by
  rw [arcLength_comp_eq_integral_mul_abs_deriv c γ t hc hγ]
  have hcongr :
      (∫ s in (0 : ℝ)..t, ‖deriv c (γ s)‖ * |deriv γ s|) =
        ∫ s in (0 : ℝ)..t, deriv γ s • ((fun u ↦ ‖deriv c u‖) ∘ γ) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [abs_of_nonneg (hγ_nonneg s hs), Function.comp_apply, smul_eq_mul, mul_comm]
  rw [hcongr]
  have hγ_cont_pt : ContinuousOn γ (Set.uIcc 0 t) :=
    fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun u ↦ ‖deriv c u‖) hγ_cont_pt
    (fun s hs ↦ (hγ s (Set.Ioo_subset_Icc_self hs)).hasDerivAt)
    (fun s hs ↦ hγ_nonneg s (Set.Ioo_subset_Icc_self hs))
  rw [hsub, hγ0, ← arcLength]

/-- Global reparametrization invariance of arc-length for globally differentiable curves. -/
theorem arcLength_reparam_invariance {d : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) (t : ℝ)
    (hc : Differentiable ℝ c) (hγ : Differentiable ℝ γ)
    (hγ0 : γ 0 = 0)
    (hγ_nonneg : ∀ s ∈ Set.uIcc 0 t, 0 ≤ deriv γ s) :
    arcLength (c ∘ γ) t = arcLength c (γ t) :=
  arcLength_reparam_invariance_on c γ t (fun s _ ↦ hc (γ s)) (fun s _ ↦ hγ s) hγ0 hγ_nonneg

/-- Inverse-speed unit-length normalization: weighting the curve speed $\|\dot{\boldsymbol{c}}(s)\|$
by the inverse-speed density $1 / \|\dot{\boldsymbol{c}}(s)\|$ on any regular curve segment yields
$\xi^{-1}(t) = t$. -/
theorem integral_norm_deriv_mul_inv_eq {d : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hreg : ∀ s ∈ Set.uIcc 0 t, ‖deriv c s‖ ≠ 0) :
    (∫ s in (0 : ℝ)..t, ‖deriv c s‖ * (1 / ‖deriv c s‖)) = t := by
  have hcongr :
      (∫ s in (0 : ℝ)..t, ‖deriv c s‖ * (1 / ‖deriv c s‖)) =
        ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact mul_one_div_cancel (hreg s hs)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private theorem adjoint_comp_self_of_linearIsometry {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (ContinuousLinearMap.adjoint R.toContinuousLinearMap) (R x) = x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact R.inner_map_map x y

private theorem deriv_linearIsometry_comp {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (fun u ↦ R (c u)) s = R (deriv c s) := by
  by_cases hdiff : DifferentiableAt ℝ c s
  · exact (R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ R (c u)) s := by
      intro hRdiff
      apply hdiff
      have hcomp := (ContinuousLinearMap.adjoint R.toContinuousLinearMap).differentiableAt.comp s
        hRdiff
      have heq : (ContinuousLinearMap.adjoint R.toContinuousLinearMap) ∘ (fun u ↦ R (c u)) = c :=
        funext fun u ↦ adjoint_comp_self_of_linearIsometry R (c u)
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hdiff,
      map_zero]

private theorem deriv_rigid_transform {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    deriv (fun u ↦ R (c u) + b) s = R (deriv c s) := by
  rw [deriv_add_const, deriv_linearIsometry_comp]

@[simp]
private theorem norm_deriv_linearIsometry_comp {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖deriv (fun u ↦ R (c u)) s‖ = ‖deriv c s‖ := by
  rw [deriv_linearIsometry_comp, R.norm_map]

/-- Rigid-motion invariance of arc-length: applying any linear isometry $R$ on $\mathbb{R}^d$
(rotations, reflections, coordinate permutations) and constant translation $\boldsymbol{b} \in
\mathbb{R}^d$ leaves the arc-length function unchanged. -/
theorem arcLength_rigid_invariance {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    arcLength (fun u ↦ R (c u) + b) t = arcLength c t := by
  simp [arcLength]

end Papers.arxiv_2410_12994
