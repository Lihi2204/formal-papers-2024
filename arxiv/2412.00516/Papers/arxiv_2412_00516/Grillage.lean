module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00516.GrillageMeasure

import PaperLib.Analysis.BoundedDeformation.Operations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Hausdorff
import Papers.arxiv_2412_00516.BeckmannDuality
import Papers.arxiv_2412_00516.GrillageSupport
import Papers.arxiv_2412_00516.MainTheorems
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Optimal Grillages, Discrete Graph Concentration, and Domain Confinement

Mechanical optimal grillage theory, necessity of global balance, finite-support graph
concentration, and non-binding domain confinement for *Kantorovich-Rubinstein duality theory for
the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard
Lean axioms (building on `GrillageSupport`):

1. **Optimal grillage problem and global balance**: `IsAdmissibleGrillagePlan`,
   `optimalGrillageValue`, relaxation bound `beckmannValue_le_optimalGrillageValue` (Eq. (5.6)), and
   necessity of global balance `isBalanced_of_exists_hasDiv2` for $\mathrm{div}^2 \sigma = f_0$.
2. **Zero-gap grillage theorem (Theorem 5.1)**: `optimalGrillageValue_eq_beckmannValue`, attainment
   and diameter-ball support bounds `optimal_grillage_part1`, and discrete $2 m n$-bar graph
   concentration `optimal_grillage_part2` ($\sigma_{\bar{\pi}} \ll \mathcal{H}^1 \mres G$).
3. **Domain confinement (Eq. (5.9))**: `confinedBeckmannValue` and non-binding domain confinement
   `confinedBeckmannValue_eq_beckmannValue_of_diameterBallUnion_subset`.

## Source correspondence (`grillage_arxivV3.tex`)

* Section 5 `\label{meca}`, Eq. (5.6) `\label{eq:grillage>Beckmann}`, Theorem 5.1
  `\label{cor:grillage}`, and Eq. (5.9) `\label{eq:Omega}` (lines 1746–1808, 1868–1880):
  `IsAdmissibleGrillagePlan`, `optimalGrillageValue`,
  `beckmannValue_le_beckmannEnergy_and_le_integral_cost3`, `beckmannValue_le_optimalGrillageValue`,
  `isBalanced_of_exists_hasDiv2`, `optimalGrillageValue_eq_beckmannValue`,
  `optimal_grillage_part1`, `optimal_grillage_part2`, `confinedBeckmannValue`,
  `confinedBeckmannValue_eq_beckmannValue_of_diameterBallUnion_subset`.

## Formalization Notes

* In `arXiv:2412.00516v3`, Theorem 5.1(i) (`\label{cor:grillage}`, lines 1783–1787, Eq. `(5.7)`),
  the set $\mathcal{B}(\mathrm{spt}\,f_{0,+}, \mathrm{spt}\,f_{0,-})$ is described as containing
  $\mathrm{spt}\,\sigma_{\bar{\pi}}$ without a closure. Unconditionally,
  `optimal_grillage_part1` establishes zero mass on the complement and topological support inside
  `closure (diameterBallUnion f₀.posPart.support f₀.negPart.support)`, with literal containment
  under compact supports; see `erratum_coro1_2_diameterBallUnion_not_isClosed` in
  `GrillageSupport`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Section 5: Optimal Grillage Problem, Theorem 5.1, and Domain Confinement -/

section OptimalGrillage

/-- Admissibility predicate for a three-marginal grillage plan
$\pi \in \mathcal{M}_+((\mathbb{R}^d)^3)$ against a first-order load $f$: $\pi$ is
$\sigma$-finite (`SFinite`), has integrable three-point cost `cost3`, and its grillage superposition
measure `grillageMeasure π` solves $\mathrm{div}^2 \sigma_\pi = f$. -/
def IsAdmissibleGrillagePlan {d : ℕ} (f : FirstOrderLoad d)
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) : Prop :=
  SFinite π ∧ Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π ∧ HasDiv2 (grillageMeasure π) f

/-- Definitional unfolding of `IsAdmissibleGrillagePlan`. -/
lemma isAdmissibleGrillagePlan_def {d : ℕ} (f : FirstOrderLoad d)
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleGrillagePlan f π =
      (SFinite π ∧ Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π ∧
        HasDiv2 (grillageMeasure π) f) := by rfl

/-- Logical characterization of `IsAdmissibleGrillagePlan`. -/
@[simp, grind =] lemma isAdmissibleGrillagePlan_iff {d : ℕ} {f : FirstOrderLoad d}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} :
    IsAdmissibleGrillagePlan f π ↔
      SFinite π ∧ Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π ∧
        HasDiv2 (grillageMeasure π) f := by rfl

/-- Optimal grillage infimum $\mathcal{I}_{\mathrm{OG}}(f) = \inf \{ \iiint c(x,y,z)\,
\mathrm{d}\pi : \pi \in \mathcal{M}_+((\mathbb{R}^d)^3),\; \mathrm{div}^2 \sigma_\pi = f \}$. -/
noncomputable def optimalGrillageValue {d : ℕ} (f : FirstOrderLoad d) : ℝ :=
  sInf { r : ℝ | ∃ π, IsAdmissibleGrillagePlan f π ∧ r = ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π }

/-- Definitional unfolding of `optimalGrillageValue`. -/
lemma optimalGrillageValue_def {d : ℕ} (f : FirstOrderLoad d) :
    optimalGrillageValue f =
      sInf { r : ℝ | ∃ π, IsAdmissibleGrillagePlan f π ∧
        r = ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π } := by rfl

/-- Pointwise Beckmann relaxation bound for any admissible grillage plan:
`beckmannValue f ≤ beckmannEnergy (grillageMeasure π) ≤ ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π`. -/
theorem beckmannValue_le_beckmannEnergy_and_le_integral_cost3 {d : ℕ} {f : FirstOrderLoad d}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : IsAdmissibleGrillagePlan f π) :
    beckmannValue f ≤ beckmannEnergy (grillageMeasure π) ∧
      beckmannEnergy (grillageMeasure π) ≤ ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π := by
  obtain ⟨hS, hcost, hdiv⟩ := isAdmissibleGrillagePlan_iff.mp hπ
  have hlow : beckmannValue f ≤ beckmannEnergy (grillageMeasure π) := by
    rw [beckmannValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact beckmannEnergy_nonneg σ⟩
      ⟨grillageMeasure π, hdiv, rfl⟩
  exact ⟨hlow, beckmannEnergy_grillageMeasure_le hcost⟩

/-- **Eq. (5.6)**: whenever at least one admissible grillage plan exists for $f$, the Beckmann
problem relaxes the optimal grillage problem: `beckmannValue f ≤ optimalGrillageValue f`. -/
theorem beckmannValue_le_optimalGrillageValue {d : ℕ} {f : FirstOrderLoad d}
    (hne : ∃ π, IsAdmissibleGrillagePlan f π) :
    beckmannValue f ≤ optimalGrillageValue f := by
  obtain ⟨π₀, hπ₀⟩ := hne
  rw [optimalGrillageValue_def]
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact (beckmannValue_le_beckmannEnergy_and_le_integral_cost3 hπ).1.trans
    (beckmannValue_le_beckmannEnergy_and_le_integral_cost3 hπ).2

private noncomputable def stdCutoffBump (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private noncomputable def scaledCutoff {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdCutoffBump d (((k : ℝ) + 1)⁻¹ • x)

private lemma scaledCutoff_contDiff {d : ℕ} (k : ℕ) :
    ContDiff ℝ 2 (scaledCutoff (d := d) k) := by
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  exact (stdCutoffBump d).contDiff.comp S.contDiff

private lemma scaledCutoff_eq_zero_of_norm_gt {d : ℕ} (k : ℕ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 2 * ((k : ℝ) + 1) < ‖y‖) :
    scaledCutoff k y = 0 := by
  have hR : 0 < (k : ℝ) + 1 := by positivity
  change stdCutoffBump d (((k : ℝ) + 1)⁻¹ • y) = 0
  refine Function.notMem_support.mp ?_
  rw [(stdCutoffBump d).support_eq, mem_ball_zero_iff]
  simp only [stdCutoffBump, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), not_lt]
  exact (le_inv_mul_iff₀ hR).mpr (by linarith)

private lemma scaledCutoff_hasCompactSupport {d : ℕ} (k : ℕ) :
    HasCompactSupport (scaledCutoff (d := d) k) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((k : ℝ) + 1)))
    fun x hx ↦ scaledCutoff_eq_zero_of_norm_gt k (by simpa [mem_closedBall_zero_iff] using hx)

private lemma scaledCutoff_grad_hess_zero_out {d : ℕ} (k : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * ((k : ℝ) + 1) < ‖x‖) :
    gradient (scaledCutoff (d := d) k) x = 0 ∧ hessianMatrix (scaledCutoff (d := d) k) x = 0 := by
  have hev : scaledCutoff (d := d) k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      fun _ hy ↦ scaledCutoff_eq_zero_of_norm_gt k hy
  have hfd0 : fderiv ℝ (scaledCutoff (d := d) k) =ᶠ[𝓝 x]
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (hev.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy]; simp
  refine ⟨by rw [gradient, hfd0.eq_of_nhds]; simp, ?_⟩
  ext i j
  have hfd_i : (fun y ↦ fderiv ℝ (scaledCutoff (d := d) k) y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) :=
    hfd0.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy]; simp
  rw [hessianMatrix_apply, (hfd_i.fderiv (𝕜 := ℝ)).eq_of_nhds]; simp

private lemma scaledCutoff_ev_eq_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ k in atTop, scaledCutoff (d := d) k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  filter_upwards [Filter.eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
  have hR : 0 < (k : ℝ) + 1 := by positivity
  have hxR : ‖x‖ < (k : ℝ) + 1 :=
    (Nat.le_ceil ‖x‖).trans_lt (by exact_mod_cast Nat.lt_succ_of_lt hk)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxR] with y hy
  exact (stdCutoffBump d).one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff]
    simp only [stdCutoffBump, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)

private lemma scaledCutoff_hasFDerivAt {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (scaledCutoff (d := d) k)
      ((fderiv ℝ (stdCutoffBump d) (((k : ℝ) + 1)⁻¹ • x)).comp
        (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x := by
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  change HasFDerivAt (fun y ↦ (stdCutoffBump d) (S y)) _ x
  exact ((((stdCutoffBump d).contDiff (n := 1)).differentiable one_ne_zero)
    (S x)).hasFDerivAt.comp x S.hasFDerivAt

private lemma scaledCutoff_grad_hess_bounds (d : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ k (x : EuclideanSpace ℝ (Fin d)),
        ‖gradient (scaledCutoff (d := d) k) x‖ ≤ M₁ * ((k : ℝ) + 1)⁻¹) ∧
      (∀ k (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
        |hessianMatrix (scaledCutoff (d := d) k) x i j| ≤ M₂ * ((k : ℝ) + 1)⁻¹ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let χ : ContDiffBump (0 : E) := stdCutoffBump d
  have hχ_c2 : ContDiff ℝ 2 χ := χ.contDiff
  have hχ_d1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ_c2.fderiv_right (by norm_num)
  have hχ_d1_cs : HasCompactSupport (fderiv ℝ χ) := χ.hasCompactSupport.fderiv ℝ
  obtain ⟨M₁, hM₁⟩ := hχ_d1_cs.exists_bound_of_continuous hχ_d1.continuous
  obtain ⟨M₂, hM₂⟩ :=
    (hχ_d1_cs.fderiv ℝ).exists_bound_of_continuous (hχ_d1.continuous_fderiv one_ne_zero)
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, fun k x ↦ ?_, fun k x i j ↦ ?_⟩
  · have hR : 0 < (k : ℝ) + 1 := by positivity
    let S : E →L[ℝ] E := ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
    have hgn : ‖gradient (scaledCutoff (d := d) k) x‖ = ‖fderiv ℝ (scaledCutoff (d := d) k) x‖ := by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    rw [hgn, (scaledCutoff_hasFDerivAt k x).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hM₁ _).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    change ‖S‖ ≤ _
    dsimp [S]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) ContinuousLinearMap.norm_id_le
  · have hR : 0 < (k : ℝ) + 1 := by positivity
    let S : E →L[ℝ] E := ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
    let ei : E := EuclideanSpace.single i 1
    let ej : E := EuclideanSpace.single j 1
    have hfd1_eq : fderiv ℝ (scaledCutoff (d := d) k) =
        fun y ↦ ((k : ℝ) + 1)⁻¹ • fderiv ℝ χ (S y) := funext fun y ↦ by
      rw [(scaledCutoff_hasFDerivAt k y).fderiv]
      ext v
      simp [S, χ]
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (scaledCutoff (d := d) k)) x :=
      ((scaledCutoff_contDiff k).fderiv_right (by norm_num)).differentiable one_ne_zero x
    have hfd2 : HasFDerivAt (fun y ↦ ((k : ℝ) + 1)⁻¹ • fderiv ℝ χ (S y))
        (((k : ℝ) + 1)⁻¹ • ((fderiv ℝ (fderiv ℝ χ) (S x)).comp S)) x :=
      (((hχ_d1.differentiable one_ne_zero) (S x)).hasFDerivAt.comp x S.hasFDerivAt).const_smul
        ((k : ℝ) + 1)⁻¹
    rw [hessianMatrix_apply_eq_sndFDeriv hd_fderiv, hfd1_eq, hfd2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      S, ContinuousLinearMap.id_apply, map_smul]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have hei : ‖ei‖ = 1 := EuclideanSpace.orthonormal_single.1 i
    have hej : ‖ej‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    have h1 : |fderiv ℝ (fderiv ℝ χ) (S x) ej ei| ≤ max M₂ 0 := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ χ) (S x) ej ei‖
          ≤ ‖fderiv ℝ (fderiv ℝ χ) (S x) ej‖ * ‖ei‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ χ) (S x)‖ * ‖ej‖ * ‖ei‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ χ) (S x)‖ := by rw [hei, hej, mul_one, mul_one]
        _ ≤ max M₂ 0 := (hM₂ _).trans (le_max_left _ _)
    calc ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1)⁻¹ * |fderiv ℝ (fderiv ℝ χ) (S x) ej ei|)
        = |fderiv ℝ (fderiv ℝ χ) (S x) ej ei| * ((k : ℝ) + 1)⁻¹ ^ 2 := by ring
      _ ≤ max M₂ 0 * ((k : ℝ) + 1)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private lemma tendsto_eval_affine_cutoff {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₁ : MemSignedMeasureP 1 f₀)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Tendsto (fun k ↦ (⟨f₀, 0⟩ : FirstOrderLoad d).eval
        (fun x ↦ scaledCutoff k x * (⟪a, x⟫ + b))) atTop
      (𝓝 ((⟨f₀, 0⟩ : FirstOrderLoad d).eval (fun x ↦ ⟪a, x⟫ + b))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E → ℝ := fun x ↦ ⟪a, x⟫ + b
  let uk : ℕ → E → ℝ := fun k x ↦ scaledCutoff k x * u x
  have hu_cont : Continuous u := (toDual ℝ E a).continuous.add continuous_const
  have huk_cont : ∀ k, Continuous (uk k) := fun k ↦
    (scaledCutoff_contDiff k).continuous.mul hu_cont
  have heval : ∀ g : E → ℝ, (⟨f₀, 0⟩ : FirstOrderLoad d).eval g = pairSigned g f₀ := fun g ↦ by
    simp [FirstOrderLoad.eval_apply, pairVector_def, pairSigned_zero_right]
  simp_rw [heval]
  let C₀ : ℝ := ‖a‖ + |b|
  have hu_bd : ∀ x : E, |u x| ≤ C₀ * (1 + ‖x‖ ^ (1 : ℝ)) := fun x ↦ by
    rw [Real.rpow_one]
    have h1 : |u x| ≤ ‖a‖ * ‖x‖ + |b| :=
      (abs_add_le ⟪a, x⟫ b).trans (add_le_add (abs_real_inner_le_norm a x) le_rfl)
    dsimp [C₀]; nlinarith [norm_nonneg a, abs_nonneg b, norm_nonneg x]
  have hd_bd : ∀ (k : ℕ) (x : E), ‖uk k x - u x‖ ≤ C₀ * (1 + ‖x‖ ^ (1 : ℝ)) := fun k x ↦ by
    rw [Real.norm_eq_abs, show uk k x - u x = (scaledCutoff k x - 1) * u x by dsimp [uk]; ring,
      abs_mul]
    have hη0 : 0 ≤ scaledCutoff k x := (stdCutoffBump d).nonneg (x := ((k : ℝ) + 1)⁻¹ • x)
    have hη1_le : scaledCutoff k x ≤ 1 := (stdCutoffBump d).le_one (x := ((k : ℝ) + 1)⁻¹ • x)
    have hη1 : |scaledCutoff k x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul hη1 (hu_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have huk_ev : ∀ x : E, ∀ᶠ k in atTop, uk k x = u x := fun x ↦
    (scaledCutoff_ev_eq_one x).mono fun k hk ↦ by
      dsimp only [uk]; rw [hk.eq_of_nhds, one_mul]
  have hlim : ∀ x : E, Tendsto (fun k ↦ uk k x - u x) atTop (𝓝 0) := fun x ↦ by
    have h1 : Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) :=
      tendsto_const_nhds.congr' ((huk_ev x).mono fun _ h ↦ h.symm)
    simpa using h1.sub_const (u x)
  have ht0 := tendsto_pairSigned_zero_of_bddAbove_xpNorm
    (fun k ↦ memXp_iff.mpr ⟨(huk_cont k).sub hu_cont, C₀, hd_bd k⟩)
    ⟨C₀, by rintro _ ⟨k, rfl⟩; exact xpNorm_le_of_forall_le (by dsimp [C₀]; positivity) (hd_bd k)⟩
    hlim hf₁
  have huk_xp : ∀ k, MemXp 1 (uk k) := fun k ↦
    memXp_iff.mpr ⟨huk_cont k, C₀, fun x ↦ by
      have hη0 : 0 ≤ scaledCutoff k x := (stdCutoffBump d).nonneg (x := ((k : ℝ) + 1)⁻¹ • x)
      have hη1 : scaledCutoff k x ≤ 1 := (stdCutoffBump d).le_one (x := ((k : ℝ) + 1)⁻¹ • x)
      rw [Real.norm_eq_abs]; dsimp only [uk]
      rw [abs_mul, abs_of_nonneg hη0]
      exact (mul_le_mul hη1 (hu_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hu_xp : MemXp 1 u :=
    memXp_iff.mpr ⟨hu_cont, C₀, fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd x⟩
  have hps : ∀ k, pairSigned (uk k) f₀ = pairSigned (uk k - u) f₀ + pairSigned u f₀ :=
    fun k ↦ by
      rw [show uk k - u = fun x ↦ uk k x - u x from rfl,
        pairSigned_sub_left ((huk_xp k).integrable_totalVariation hf₁)
          (hu_xp.integrable_totalVariation hf₁), sub_add_cancel]
  have hps_eq : (fun k ↦ pairSigned (fun x ↦ scaledCutoff k x * (⟪a, x⟫ + b)) f₀) =
      fun k ↦ pairSigned (uk k - u) f₀ + pairSigned u f₀ := funext hps
  rw [hps_eq]
  simpa only [zero_add] using ht0.add_const (pairSigned u f₀)

private lemma hessianMatrix_affine_cutoff_bound {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |hessianMatrix (fun y ↦ scaledCutoff k y * (⟪a, y⟫ + b)) x i j| ≤ B := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E → ℝ := fun x ↦ ⟪a, x⟫ + b
  have hu_c2 : ContDiff ℝ 2 u := ((toDual ℝ E a).contDiff).add contDiff_const
  have hu_grad : ∀ x : E, gradient u x = a := fun x ↦ HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAt u (toDual ℝ E a) x
    simpa [u] using ((toDual ℝ E a).hasFDerivAt (x := x)).add_const b
  have hhess_u0 : ∀ x (i j : Fin d), hessianMatrix u x i j = 0 := fun x i j ↦ by
    have hfd1 : (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) = fun _ ↦ a i :=
      funext fun y ↦ by rw [← inner_gradient_left, EuclideanSpace.inner_single_right, hu_grad]; simp
    have hc : fderiv ℝ (fun _ : E ↦ a i) x = 0 := (hasFDerivAt_const (a i) x).fderiv
    rw [hessianMatrix_apply, hfd1, hc]; simp
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hgrad_η_le, hhess_η_le⟩ := scaledCutoff_grad_hess_bounds d
  refine ⟨2 * (M₁ * ‖a‖) + (2 * ‖a‖ + |b|) * M₂ + 1, by positivity, fun k x i j ↦ ?_⟩
  have hη_c2 := scaledCutoff_contDiff (d := d) k
  have hη_d : Differentiable ℝ (scaledCutoff (d := d) k) := hη_c2.differentiable (by norm_num)
  have hu_d : Differentiable ℝ u := hu_c2.differentiable (by norm_num)
  have hfirst : ∀ y, fderiv ℝ (fun z ↦ scaledCutoff k z * u z) y (EuclideanSpace.single i 1) =
      scaledCutoff k y * fderiv ℝ u y (EuclideanSpace.single i 1) +
        u y * fderiv ℝ (scaledCutoff (d := d) k) y (EuclideanSpace.single i 1) := fun y ↦ by
    have hfd : HasFDerivAt (fun z ↦ scaledCutoff k z * u z)
        (scaledCutoff k y • fderiv ℝ u y + u y • fderiv ℝ (scaledCutoff (d := d) k) y) y :=
      (hη_d y).hasFDerivAt.mul (hu_d y).hasFDerivAt
    rw [hfd.fderiv]; simp
  let evi : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hd_ηi : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (scaledCutoff (d := d) k) y (EuclideanSpace.single i 1)) x :=
    evi.differentiableAt.comp x ((hη_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  have hd_ui : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x :=
    evi.differentiableAt.comp x ((hu_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  have hfd2 : HasFDerivAt
      (fun y ↦ scaledCutoff k y * fderiv ℝ u y (EuclideanSpace.single i 1) +
        u y * fderiv ℝ (scaledCutoff (d := d) k) y (EuclideanSpace.single i 1))
      ((scaledCutoff k x • fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x +
          fderiv ℝ u x (EuclideanSpace.single i 1) • fderiv ℝ (scaledCutoff (d := d) k) x) +
        (u x •
            fderiv ℝ (fun y ↦ fderiv ℝ (scaledCutoff (d := d) k) y (EuclideanSpace.single i 1)) x +
          fderiv ℝ (scaledCutoff (d := d) k) x (EuclideanSpace.single i 1) • fderiv ℝ u x)) x :=
    ((hη_d x).hasFDerivAt.mul hd_ui.hasFDerivAt).add ((hu_d x).hasFDerivAt.mul hd_ηi.hasFDerivAt)
  have hfg : ∀ {g : E → ℝ} {y : E} {m : Fin d},
      fderiv ℝ g y (EuclideanSpace.single m 1) = gradient g y m := fun {g y m} ↦ by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
  have hprod : hessianMatrix (fun z ↦ scaledCutoff k z * u z) x i j =
      scaledCutoff k x * hessianMatrix u x i j +
        gradient (scaledCutoff (d := d) k) x i * gradient u x j +
        gradient u x i * gradient (scaledCutoff (d := d) k) x j +
        u x * hessianMatrix (scaledCutoff (d := d) k) x i j := by
    rw [hessianMatrix_apply, funext hfirst, hfd2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← hessianMatrix_apply u x i j, ← hessianMatrix_apply (scaledCutoff (d := d) k) x i j]
    simp_rw [hfg]
    ring
  rw [hprod, hhess_u0 x i j, mul_zero, zero_add]
  by_cases hout : 2 * ((k : ℝ) + 1) < ‖x‖
  · obtain ⟨hg0, hh0⟩ := scaledCutoff_grad_hess_zero_out k hout
    simp only [hg0, hh0, PiLp.zero_apply, Matrix.zero_apply, zero_mul, mul_zero, add_zero,
      abs_zero]
    positivity
  · push Not at hout
    have hR : 0 < (k : ℝ) + 1 := by positivity
    have hR1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hRk_inv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hg_bd : ∀ m n : Fin d,
        |gradient (scaledCutoff (d := d) k) x m * gradient u x n| ≤ M₁ * ‖a‖ := fun m n ↦ by
      rw [abs_mul, hu_grad]
      calc |gradient (scaledCutoff (d := d) k) x m| * |a n|
          ≤ (M₁ * ((k : ℝ) + 1)⁻¹) * ‖a‖ :=
            mul_le_mul ((PiLp.norm_apply_le _ m).trans (hgrad_η_le k x))
              (PiLp.norm_apply_le a n) (abs_nonneg _) (by positivity)
        _ ≤ (M₁ * 1) * ‖a‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRk_inv hM₁_nn) (norm_nonneg a)
        _ = M₁ * ‖a‖ := by rw [mul_one]
    have hh_bd : |u x * hessianMatrix (scaledCutoff (d := d) k) x i j| ≤ (2 * ‖a‖ + |b|) * M₂ := by
      rw [abs_mul]
      have hu_r : |u x| ≤ (2 * ‖a‖ + |b|) * ((k : ℝ) + 1) := by
        have h1 : |u x| ≤ ‖a‖ * ‖x‖ + |b| :=
          (abs_add_le ⟪a, x⟫ b).trans (add_le_add (abs_real_inner_le_norm a x) le_rfl)
        have h2 : ‖a‖ * ‖x‖ ≤ ‖a‖ * (2 * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hout (norm_nonneg a)
        nlinarith [hR1, abs_nonneg b]
      calc |u x| * |hessianMatrix (scaledCutoff (d := d) k) x i j|
          ≤ ((2 * ‖a‖ + |b|) * ((k : ℝ) + 1)) * (M₂ * ((k : ℝ) + 1)⁻¹ ^ 2) :=
            mul_le_mul hu_r (hhess_η_le k x i j) (abs_nonneg _) (by positivity)
        _ = (2 * ‖a‖ + |b|) * M₂ * ((k : ℝ) + 1)⁻¹ := by field_simp [hR.ne']
        _ ≤ (2 * ‖a‖ + |b|) * M₂ * 1 := mul_le_mul_of_nonneg_left hRk_inv (by positivity)
        _ = (2 * ‖a‖ + |b|) * M₂ := mul_one _
    have h3 : ∀ x₁ x₂ x₃ : ℝ, |x₁ + x₂ + x₃| ≤ |x₁| + |x₂| + |x₃| := fun x₁ x₂ x₃ ↦
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hgc2 : |gradient u x i * gradient (scaledCutoff (d := d) k) x j| ≤ M₁ * ‖a‖ :=
      mul_comm (gradient u x i) _ ▸ hg_bd j i
    linarith [h3 (gradient (scaledCutoff (d := d) k) x i * gradient u x j)
      (gradient u x i * gradient (scaledCutoff (d := d) k) x j)
      (u x * hessianMatrix (scaledCutoff (d := d) k) x i j), hg_bd i j, hgc2, hh_bd]

private lemma tendsto_pairMatrix_affine_cutoff_zero {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Tendsto (fun k ↦ pairMatrix
        (hessianMatrix (fun x ↦ scaledCutoff k x * (⟪a, x⟫ + b))) σ) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E → ℝ := fun x ↦ ⟪a, x⟫ + b
  have hu_c2 : ContDiff ℝ 2 u := ((toDual ℝ E a).contDiff).add contDiff_const
  have hu_grad : ∀ x : E, gradient u x = a := fun x ↦ HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAt u (toDual ℝ E a) x
    simpa [u] using ((toDual ℝ E a).hasFDerivAt (x := x)).add_const b
  have hhess_u0 : ∀ x (i j : Fin d), hessianMatrix u x i j = 0 := fun x i j ↦ by
    have hfd1 : (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) = fun _ ↦ a i :=
      funext fun y ↦ by rw [← inner_gradient_left, EuclideanSpace.inner_single_right, hu_grad]; simp
    have hc : fderiv ℝ (fun _ : E ↦ a i) x = 0 := (hasFDerivAt_const (a i) x).fderiv
    rw [hessianMatrix_apply, hfd1, hc]; simp
  obtain ⟨B_h, hB_nn, hhess_bd⟩ := hessianMatrix_affine_cutoff_bound a b
  simp_rw [pairMatrix_def]
  rw [show (0 : ℝ) = ∑ _ : Fin d, ∑ _ : Fin d, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  let v : ℕ → E → ℝ := fun k x ↦ hessianMatrix (fun y ↦ scaledCutoff k y * u y) x i j
  have hv_bd : ∀ (k : ℕ) (x : E), ‖v k x‖ ≤ B_h * (1 + ‖x‖ ^ (0 : ℝ)) := fun k x ↦ by
    rw [Real.norm_eq_abs, Real.rpow_zero]
    linarith [hhess_bd k x i j]
  refine tendsto_pairSigned_zero_of_bddAbove_xpNorm
    (fun k ↦ memXp_iff.mpr
      ⟨continuous_hessianMatrix_apply ((scaledCutoff_contDiff k).mul hu_c2) i j, B_h, hv_bd k⟩)
    ⟨B_h, by rintro _ ⟨k, rfl⟩; exact xpNorm_le_of_forall_le hB_nn (hv_bd k)⟩
    (fun x ↦ tendsto_const_nhds.congr' ((scaledCutoff_ev_eq_one x).mono fun k hk ↦ by
      have huk_nhds : (fun y ↦ scaledCutoff k y * u y) =ᶠ[𝓝 x] u :=
        hk.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy, one_mul]
      have hi : (fun y ↦ fderiv ℝ (fun z ↦ scaledCutoff k z * u z) y
            (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) :=
        (huk_nhds.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by dsimp only; rw [hy]
      dsimp only [v]
      rw [hessianMatrix_apply, (hi.fderiv (𝕜 := ℝ)).eq_of_nhds, ← hessianMatrix_apply,
        hhess_u0 x i j]))
    (memSignedMeasureP_zero_exp _)

/-- Necessity of global balance: if $f_0 \in \mathcal{M}_2(\mathbb{R}^d)$ and there exists a matrix
measure $\sigma$ satisfying $\mathrm{div}^2 \sigma = f_0$, then $\langle f_0, 0 \rangle$ is balanced
($\int f_0 = 0$ and $\int x\,\mathrm{d}f_0 = 0$). -/
theorem isBalanced_of_exists_hasDiv2 {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP 2 f₀)
    (hσ : ∃ σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ),
      HasDiv2 σ ⟨f₀, 0⟩) :
    (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced := by
  obtain ⟨σ, hdiv⟩ := hσ
  have hf₁ : MemSignedMeasureP 1 f₀ := hf₀.mono zero_le_one one_le_two
  rw [(⟨f₀, 0⟩ : FirstOrderLoad d).isBalanced_iff_forall_affine hf₁]
  intro a b
  have hu_c2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫ + b) :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin d)) a).contDiff).add contDiff_const
  have huk_ibp : ∀ k : ℕ,
      pairMatrix (hessianMatrix (fun x ↦ scaledCutoff k x * (⟪a, x⟫ + b))) σ =
        (⟨f₀, 0⟩ : FirstOrderLoad d).eval (fun x ↦ scaledCutoff k x * (⟪a, x⟫ + b)) :=
    fun k ↦ hasDiv2_apply_of_contDiff_two hdiv ((scaledCutoff_contDiff k).mul hu_c2)
      (scaledCutoff_hasCompactSupport k).mul_right
  exact tendsto_nhds_unique
    ((tendsto_eval_affine_cutoff hf₁ a b).congr fun k ↦ (huk_ibp k).symm)
    (tendsto_pairMatrix_affine_cutoff_zero σ a b)

private lemma integrable_hessianMatrix_entry_totalVariation {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cs : HasCompactSupport φ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    Integrable (fun x ↦ hessianMatrix φ x i j) (σ.matrixEntry i j).totalVariation := by
  have hHcs : HasCompactSupport (fun x ↦ hessianMatrix φ x i j) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ ?_
    by_contra hnt
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnt)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hfd1 : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (hev.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by dsimp only; rw [hy]; simp
    exact hx (by dsimp only; rw [hessianMatrix_apply, (hfd1.fderiv (𝕜 := ℝ)).eq_of_nhds]; simp)
  obtain ⟨B, hB⟩ := hHcs.exists_bound_of_continuous (continuous_hessianMatrix_apply hφ i j)
  exact (integrable_const (max B 0)).mono'
    (continuous_hessianMatrix_apply hφ i j).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (hB x).trans (le_max_left _ _))

private lemma pairMatrix_smul_right {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ))
    (hζ : ∀ i j : Fin d, Integrable (fun x ↦ ζ x i j) (σ.matrixEntry i j).totalVariation) :
    pairMatrix ζ (c • σ) = c * pairMatrix ζ σ := by
  rw [pairMatrix_def, pairMatrix_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (c • σ).matrixEntry i j = c • σ.matrixEntry i j :=
    VectorMeasure.matrixEntry_smul c σ i j
  have htv_c : Integrable (fun x ↦ ζ x i j) (c • σ.matrixEntry i j).totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
      ENNReal.smul_def, ← SignedMeasure.totalVariation_eq_variation]
    exact (hζ i j).smul_measure ENNReal.coe_ne_top
  rw [h1, pairSigned_eq_vectorMeasure_integral htv_c, pairSigned_eq_vectorMeasure_integral (hζ i j),
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

private lemma hasDiv2_smul_of_pos_scale {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} {m : ℝ} (hm : 0 < m)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.negPart)
    (hν : ν = ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.posPart) :
    (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous φ → HasCompactSupport φ →
        (FirstOrderLoad.ofMeasure μ ν).eval φ = m⁻¹ * (⟨f₀, 0⟩ : FirstOrderLoad d).eval φ) ∧
      (∀ σ, HasDiv2 σ (FirstOrderLoad.ofMeasure μ ν) → HasDiv2 (m • σ) ⟨f₀, 0⟩) ∧
      (∀ σ, HasDiv2 σ ⟨f₀, 0⟩ → HasDiv2 (m⁻¹ • σ) (FirstOrderLoad.ofMeasure μ ν)) := by
  have heval_sc : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable u f₀.totalVariation →
      (FirstOrderLoad.ofMeasure μ ν).eval u = m⁻¹ * (⟨f₀, 0⟩ : FirstOrderLoad d).eval u :=
    fun {u} hu ↦ by
      have hp_int : Integrable u f₀.toJordanDecomposition.posPart :=
        hu.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)
      have hn_int : Integrable u f₀.toJordanDecomposition.negPart :=
        hu.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)
      have hμ_int : Integrable u μ := by rw [hμ]; exact hn_int.smul_measure ENNReal.ofReal_ne_top
      have hν_int : Integrable u ν := by rw [hν]; exact hp_int.smul_measure ENNReal.ofReal_ne_top
      rw [FirstOrderLoad.eval_ofMeasure hμ_int hν_int, hμ, hν,
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le),
        FirstOrderLoad.eval_apply, pairVector_def]
      simp only [smul_eq_mul, vectorEntry_zero, pairSigned_zero_right, Finset.sum_const_zero,
        add_zero]
      rw [pairSigned_def]
      ring
  have hcs_eval : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous φ → HasCompactSupport φ →
      (FirstOrderLoad.ofMeasure μ ν).eval φ = m⁻¹ * (⟨f₀, 0⟩ : FirstOrderLoad d).eval φ :=
    fun φ hφc hφcs ↦ by
      obtain ⟨B, hB⟩ := hφcs.exists_bound_of_continuous hφc
      exact heval_sc ((integrable_const (max B 0)).mono' hφc.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hB x).trans (le_max_left _ _)))
  refine ⟨hcs_eval, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · refine hasDiv2_iff.mpr ⟨(hasDiv2_iff.mp hσ).1.smul m, fun φ hφs hφcs ↦ ?_⟩
    rw [pairMatrix_smul_right _ m σ
        (integrable_hessianMatrix_entry_totalVariation (hφs.of_le (by simp)) hφcs σ),
      (hasDiv2_iff.mp hσ).2 φ hφs hφcs, hcs_eval φ hφs.continuous hφcs,
      ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  · refine hasDiv2_iff.mpr ⟨(hasDiv2_iff.mp hσ).1.smul m⁻¹, fun φ hφs hφcs ↦ ?_⟩
    rw [pairMatrix_smul_right _ m⁻¹ σ
        (integrable_hessianMatrix_entry_totalVariation (hφs.of_le (by simp)) hφcs σ),
      (hasDiv2_iff.mp hσ).2 φ hφs hφcs, hcs_eval φ hφs.continuous hφcs]

private lemma jordan_mass_eq_of_isBalanced {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced) :
    f₀.toJordanDecomposition.posPart Set.univ = f₀.toJordanDecomposition.negPart Set.univ := by
  have h0 := (FirstOrderLoad.isBalanced_iff.mp hbal).1
  rw [f₀.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, sub_eq_zero] at h0
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h0

private lemma optimal_grillage_zero_case {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced)
    (hm0 : (f₀.toJordanDecomposition.posPart Set.univ).toReal = 0) :
    let f : FirstOrderLoad d := ⟨f₀, 0⟩
    IsAdmissibleGrillagePlan f 0 ∧ beckmannValue f = 0 ∧ optimalGrillageValue f = 0 ∧
      matrixControlMeasure (grillageMeasure
        (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)))) = 0 := by
  intro f
  have hmass_eq := jordan_mass_eq_of_isBalanced hbal
  have hfpos0 : f₀.toJordanDecomposition.posPart = 0 := Measure.measure_univ_eq_zero.mp
    (((ENNReal.toReal_eq_zero_iff _).mp hm0).resolve_right (measure_ne_top _ _))
  have hfneg0 : f₀.toJordanDecomposition.negPart = 0 := Measure.measure_univ_eq_zero.mp
    (hmass_eq ▸ (((ENNReal.toReal_eq_zero_iff _).mp hm0).resolve_right (measure_ne_top _ _)))
  have hf₀_zero : f₀ = 0 := by
    ext s hs
    rw [f₀.apply_eq_posPart_real_sub_negPart_real hs, zero_apply]
    simp [Measure.real, hfpos0, hfneg0]
  have hπ0 : IsAdmissibleGrillagePlan f 0 := by
    refine ⟨inferInstance, integrable_zero_measure, ?_⟩
    rw [grillageMeasure_zero, hasDiv2_iff]
    refine ⟨isSymmMatrixMeasure_zero d, fun φ _ _ ↦ ?_⟩
    simp [f, hf₀_zero, pairMatrix_def, FirstOrderLoad.eval_apply, pairVector_def]
  have hdiv0 : HasDiv2 0 f := by
    rw [← grillageMeasure_zero d]; exact hπ0.2.2
  have hb0 : beckmannValue f = 0 := by
    have hmem_b : (0 : ℝ) ∈ { r : ℝ | ∃ σ, HasDiv2 σ f ∧ r = beckmannEnergy σ } :=
      ⟨0, hdiv0, (beckmannEnergy_zero d).symm⟩
    refine le_antisymm ?_ (by
      rw [beckmannValue_def]
      exact le_csInf ⟨0, hmem_b⟩ fun _ ⟨σ, _, hr⟩ ↦ hr ▸ beckmannEnergy_nonneg σ)
    rw [beckmannValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact beckmannEnergy_nonneg σ⟩ hmem_b
  have hog0 : optimalGrillageValue f = 0 := by
    have hmem_og : (0 : ℝ) ∈ { r : ℝ | ∃ π, IsAdmissibleGrillagePlan f π ∧
        r = ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π } :=
      ⟨0, hπ0, by simp⟩
    refine le_antisymm ?_ (hb0 ▸ beckmannValue_le_optimalGrillageValue ⟨0, hπ0⟩)
    rw [optimalGrillageValue_def]
    exact csInf_le ⟨0, by
      rintro _ ⟨π, _, rfl⟩; exact integral_nonneg fun _ ↦ cost3_nonneg _ _ _⟩ hmem_og
  have hctrl0 : matrixControlMeasure (grillageMeasure
      (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [grillageMeasure_zero, matrixControlMeasure_def]; simp [SignedMeasure.totalVariation_zero]
  exact ⟨hπ0, hb0, hog0, hctrl0⟩

private lemma signedMeasure_posPart_negPart_rescaled {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₀ : MemSignedMeasureP 2 f₀) (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced)
    (hm_ne : (f₀.toJordanDecomposition.posPart Set.univ).toReal ≠ 0) :
    let m := (f₀.toJordanDecomposition.posPart Set.univ).toReal
    let μ := ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.negPart
    let ν := ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.posPart
    0 < m ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ ∧
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν ∧
      measureMean μ = measureMean ν ∧
      μ.support = f₀.toJordanDecomposition.negPart.support ∧
      ν.support = f₀.toJordanDecomposition.posPart.support := by
  let E := EuclideanSpace ℝ (Fin d)
  let fpos : Measure E := f₀.toJordanDecomposition.posPart
  let fneg : Measure E := f₀.toJordanDecomposition.negPart
  have hmass_eq := jordan_mass_eq_of_isBalanced hbal
  have hm_pos : 0 < (fpos Set.univ).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm_ne)
  let m : ℝ := (fpos Set.univ).toReal
  let μ : Measure E := ENNReal.ofReal m⁻¹ • fneg
  let ν : Measure E := ENNReal.ofReal m⁻¹ • fpos
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top fpos Set.univ),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
      ENNReal.ofReal_one]⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, ← hmass_eq,
      ← ENNReal.ofReal_toReal (measure_ne_top fpos Set.univ),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
      ENNReal.ofReal_one]⟩
  have hmem2_fn : ∀ {η : Measure E}, η ≤ f₀.totalVariation →
      MemLp (id : E → E) 2 (ENNReal.ofReal m⁻¹ • η) := fun {η} hle ↦ by
    refine (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr ?_
    have hsq : Integrable (fun x : E ↦ ‖id x‖ ^ 2) f₀.totalVariation := by
      refine (memSignedMeasureP_iff.mp hf₀).mono'
        (measurable_id.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; simp only [id_eq]; linarith
    exact (hsq.mono_measure hle).smul_measure ENNReal.ofReal_ne_top
  have hμ_lp : MemLp (id : E → E) 2 μ :=
    hmem2_fn (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)
  have hν_lp : MemLp (id : E → E) 2 ν :=
    hmem2_fn (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)
  have hmean : measureMean μ = measureMean ν := by
    rw [← FirstOrderLoad.isBalanced_ofMeasure_iff hμ_lp hν_lp, FirstOrderLoad.isBalanced_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [FirstOrderLoad.ofMeasure_f₀,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def]
    · have hf₁ : MemSignedMeasureP 1 f₀ := hf₀.mono zero_le_one one_le_two
      have hxi_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) f₀.totalVariation :=
        MemXp.integrable_totalVariation (memXp_iff.mpr ⟨by fun_prop, 1,
          fun x : EuclideanSpace ℝ (Fin d) ↦ by
            rw [one_mul, Real.rpow_one]
            exact (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])⟩) hf₁
      have hp_int : Integrable (fun x : E ↦ x i) fpos := hxi_int.mono_measure
        (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)
      have hn_int : Integrable (fun x : E ↦ x i) fneg := hxi_int.mono_measure
        (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)
      have hμi : Integrable (fun x : E ↦ x i) μ :=
        by dsimp [μ]; exact hn_int.smul_measure ENNReal.ofReal_ne_top
      have hνi : Integrable (fun x : E ↦ x i) ν :=
        by dsimp [ν]; exact hp_int.smul_measure ENNReal.ofReal_ne_top
      have hbi := (FirstOrderLoad.isBalanced_iff.mp hbal).2 i
      rw [vectorEntry_zero, zero_apply, add_zero, pairSigned_def] at hbi
      rw [FirstOrderLoad.ofMeasure_f₀, FirstOrderLoad.ofMeasure_F, vectorEntry_zero, zero_apply,
        add_zero, pairSigned_toSignedMeasure_sub hμi hνi]
      dsimp [μ, ν]
      rw [integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le)]
      simp only [smul_eq_mul]
      change (fpos Set.univ).toReal⁻¹ * ∫ x, x i ∂fpos -
          (fpos Set.univ).toReal⁻¹ * ∫ x, x i ∂fneg = 0
      rw [← mul_sub, sub_eq_zero.mpr (sub_eq_zero.mp hbi), mul_zero]
  have hof_ne0 : ENNReal.ofReal m⁻¹ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hm_pos)
  exact ⟨hm_pos, hμ_prob, hν_prob, hμ_lp, hν_lp, hmean,
    Measure.support_smul_measure _ _ hof_ne0, Measure.support_smul_measure _ _ hof_ne0⟩

private lemma rescaled_optimal_grillage_plan {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₀ : MemSignedMeasureP 2 f₀) (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced)
    {m : ℝ} (hm_pos : 0 < m)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_eq : μ = ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.negPart)
    (hν_eq : ν = ENNReal.ofReal m⁻¹ • f₀.toJordanDecomposition.posPart)
    (hμ_lp : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν_lp : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {π₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ₀ : MeasureTheory.IsEquilibriumThreePlan π₀ μ ν)
    (hπ₀_opt : MeasureTheory.threePointCost π₀ = ot3Value μ ν) :
    let f : FirstOrderLoad d := ⟨f₀, 0⟩
    let πbar := ENNReal.ofReal m • π₀
    IsAdmissibleGrillagePlan f πbar ∧ IsFiniteMeasure πbar ∧
      beckmannValue f = m * ot3Value μ ν ∧
      ∫ p, cost3 p.1 p.2.1 p.2.2 ∂πbar = beckmannValue f := by
  intro f πbar
  have hadm : f.IsAdmissible := FirstOrderLoad.isAdmissible_iff.mpr
    ⟨hf₀, memVectorMeasureP_iff.mpr fun _ ↦ by
      rw [vectorEntry_zero, SignedMeasure.totalVariation_zero]; exact integrable_zero_measure⟩
  obtain ⟨_, hdiv_sc, hdiv_inv⟩ := hasDiv2_smul_of_pos_scale hm_pos μ ν hμ_eq hν_eq
  have hadm_mn : (FirstOrderLoad.ofMeasure μ ν).IsAdmissible :=
    FirstOrderLoad.isAdmissible_ofMeasure hμ_lp hν_lp
  have hbal_mn : (FirstOrderLoad.ofMeasure μ ν).IsBalanced :=
    (FirstOrderLoad.isBalanced_ofMeasure_iff hμ_lp hν_lp).mpr hmean
  have := hπ₀.isProbabilityMeasure
  have hπbar_fin : IsFiniteMeasure πbar := ⟨by
    dsimp [πbar]; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hcost₀ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ cost3 p.1 p.2.1 p.2.2) π₀ :=
    integrable_cost3_of_isEquilibriumThreePlan hπ₀
  have hπbar_adm : IsAdmissibleGrillagePlan f πbar := by
    refine ⟨inferInstance, hcost₀.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [grillageMeasure_smul_ofReal hcost₀ hm_pos.le]
    exact hdiv_sc (grillageMeasure π₀) (hasDiv2_grillageMeasure_of_isEquilibriumThreePlan hπ₀)
  have hπbar_cost : ∫ p, cost3 p.1 p.2.1 p.2.2 ∂πbar = m * ot3Value μ ν := by
    dsimp [πbar]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hm_pos.le, smul_eq_mul,
      integral_cost3_eq_threePointCost π₀, hπ₀_opt]
  have hbeck_eq : beckmannValue f = m * beckmannValue (FirstOrderLoad.ofMeasure μ ν) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨σ', hσ'_div, hσ'_eq⟩ := exists_minimizer_beckmannValue hadm_mn hbal_mn
      have hle : beckmannValue f ≤ beckmannEnergy (m • σ') := by
        rw [beckmannValue_def]
        exact csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact beckmannEnergy_nonneg σ⟩
          ⟨m • σ', hdiv_sc σ' hσ'_div, rfl⟩
      rw [beckmannEnergy_smul, abs_of_pos hm_pos, hσ'_eq] at hle
      exact hle
    · obtain ⟨σ, hσ_div, hσ_eq⟩ := exists_minimizer_beckmannValue hadm hbal
      have hle : beckmannValue (FirstOrderLoad.ofMeasure μ ν) ≤ beckmannEnergy (m⁻¹ • σ) := by
        rw [beckmannValue_def]
        exact csInf_le ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact beckmannEnergy_nonneg τ⟩
          ⟨m⁻¹ • σ, hdiv_inv σ hσ_div, rfl⟩
      rw [beckmannEnergy_smul, abs_of_pos (inv_pos.mpr hm_pos), hσ_eq] at hle
      exact (le_inv_mul_iff₀ hm_pos).mp hle
  have hkr_eq : beckmannValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν :=
    (hessianKRValue_eq_beckmannValue hadm_mn hbal_mn).symm.trans
      (hessianKRValue_ofMeasure_eq_ot3Value hμ_lp hν_lp hmean)
  have hbm : beckmannValue f = m * ot3Value μ ν := hbeck_eq.trans (by rw [hkr_eq])
  exact ⟨hπbar_adm, hπbar_fin, hbm, hπbar_cost.trans hbm.symm⟩

/-- **Theorem 5.1 value identity**: for any balanced signed Borel measure
$f_0 \in \mathcal{M}_2(\mathbb{R}^d)$, $\mathcal{I}_{\mathrm{OG}}(f_0) = \mathcal{I}'(f_0) =
\mathcal{I}(f_0)$. -/
theorem optimalGrillageValue_eq_beckmannValue {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP 2 f₀)
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced) :
    optimalGrillageValue ⟨f₀, 0⟩ = beckmannValue ⟨f₀, 0⟩ ∧
      optimalGrillageValue ⟨f₀, 0⟩ = hessianKRValue ⟨f₀, 0⟩ := by
  let f : FirstOrderLoad d := ⟨f₀, 0⟩
  have hadm : f.IsAdmissible := FirstOrderLoad.isAdmissible_iff.mpr
    ⟨hf₀, memVectorMeasureP_iff.mpr fun _ ↦ by
      rw [vectorEntry_zero, SignedMeasure.totalVariation_zero]; exact integrable_zero_measure⟩
  by_cases hm0 : (f₀.toJordanDecomposition.posPart Set.univ).toReal = 0
  · obtain ⟨_, hb0, hog0, _⟩ := optimal_grillage_zero_case hbal hm0
    exact ⟨hog0.trans hb0.symm,
      hog0.trans ((hessianKRValue_eq_beckmannValue hadm hbal).trans hb0).symm⟩
  · obtain ⟨hm_pos, _, _, hμ_lp, hν_lp, hmean, _, _⟩ :=
      signedMeasure_posPart_negPart_rescaled hf₀ hbal hm0
    obtain ⟨_, π₀, _, hπ₀, _, hπ₀_opt⟩ :=
      exists_optimal_hasOneLipGrad_and_threePlan hμ_lp hν_lp hmean
    obtain ⟨hπbar_adm, _, _, hπbar_cost⟩ :=
      rescaled_optimal_grillage_plan hf₀ hbal hm_pos rfl rfl hμ_lp hν_lp hmean hπ₀ hπ₀_opt
    have hlow : beckmannValue f ≤ optimalGrillageValue f :=
      beckmannValue_le_optimalGrillageValue ⟨_, hπbar_adm⟩
    have hhigh : optimalGrillageValue f ≤ beckmannValue f := by
      rw [← hπbar_cost, optimalGrillageValue_def]
      exact csInf_le ⟨0, by
        rintro _ ⟨π, _, rfl⟩; exact integral_nonneg fun p ↦ cost3_nonneg _ _ _⟩
        ⟨_, hπbar_adm, rfl⟩
    have hog_eq : optimalGrillageValue f = beckmannValue f := le_antisymm hhigh hlow
    exact ⟨hog_eq, hog_eq.trans (hessianKRValue_eq_beckmannValue hadm hbal).symm⟩

private lemma absolutelyContinuous_finsetSum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : ι → Measure α} {ν : Measure α} (h : ∀ i ∈ s, μ i ≪ ν) :
    (∑ i ∈ s, μ i) ≪ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Measure.AbsolutelyContinuous.add_left (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private noncomputable def twoBarArmEntrySigned {d : ℕ}
    (z w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  if z = w then 0
  else ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w)).withDensityᵥ
    (fun ξ ↦ ‖ξ - z‖ * rankOneSymm (‖w - z‖⁻¹ • (w - z)) i j)

private lemma twoBarArmEntrySigned_variation_ac {d : ℕ}
    (z w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (twoBarArmEntrySigned z w i j).totalVariation ≪
      (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w) := by
  dsimp [twoBarArmEntrySigned]
  by_cases hzw : z = w
  · simp [hzw, SignedMeasure.totalVariation_zero]
  · simp only [hzw, ↓reduceIte, SignedMeasure.totalVariation_eq_variation]
    exact Measure.variation_withDensityᵥ_absolutelyContinuous _ _

private lemma twoBarMeasure_matrixEntry_eq {d : ℕ}
    (x y z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (twoBarMeasure x y z).matrixEntry i j =
      twoBarArmEntrySigned z x i j - twoBarArmEntrySigned z y i j := by
  ext s hs
  rw [VectorMeasure.matrixEntry_apply, twoBarMeasure_apply x y z hs,
    Matrix.sub_apply, sub_apply]
  have harm : ∀ w : EuclideanSpace ℝ (Fin d),
      (if z = w then (0 : Matrix (Fin d) (Fin d) ℝ)
        else (∫ ξ in s ∩ segment ℝ z w, ‖ξ - z‖ ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d)))) •
          rankOneSymm (‖w - z‖⁻¹ • (w - z))) i j =
        twoBarArmEntrySigned z w i j s := fun w ↦ by
    dsimp [twoBarArmEntrySigned]
    by_cases hzw : z = w
    · simp [hzw]
    · simp only [hzw, ↓reduceIte]
      have hK := TauCeti.isCompact_segment ℝ z w
      have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - z‖) := by fun_prop
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      have := isFiniteMeasure_hausdorffMeasure_restrict_segment z w
      have hnorm_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - z‖)
          ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w)) :=
        (integrable_const (max C 0)).mono' hc.aestronglyMeasurable
          ((ae_restrict_mem hK.measurableSet).mono fun ξ hξ ↦
            (hC ξ hξ).trans (le_max_left _ _))
      have hint_w : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ‖ξ - z‖ * rankOneSymm (‖w - z‖⁻¹ • (w - z)) i j)
          ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ z w)) :=
        hnorm_int.mul_const _
      rw [withDensityᵥ_apply hint_w hs, Matrix.smul_apply, smul_eq_mul,
        integral_mul_const, Measure.restrict_restrict hs]
  rw [harm x, harm y]

private lemma twoBarMeasure_matrixEntry_variation_ac {d : ℕ}
    (x y z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ((twoBarMeasure x y z).matrixEntry i j).totalVariation ≪
      (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (segment ℝ z x ∪ segment ℝ z y) := by
  rw [twoBarMeasure_matrixEntry_eq x y z i j, SignedMeasure.totalVariation_eq_variation,
    sub_eq_add_neg]
  refine (Measure.absolutelyContinuous_of_le (VectorMeasure.variation_add_le.trans
    (by rw [VectorMeasure.variation_neg]))).trans ?_
  rw [← SignedMeasure.totalVariation_eq_variation, ← SignedMeasure.totalVariation_eq_variation]
  exact Measure.AbsolutelyContinuous.add_left
    ((twoBarArmEntrySigned_variation_ac z x i j).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ Set.subset_union_left)))
    ((twoBarArmEntrySigned_variation_ac z y i j).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ Set.subset_union_right)))

open scoped Matrix.Norms.Frobenius in
private lemma grillageMeasure_apply_entry {d : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))} [SFinite π]
    (hcost : Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (i j : Fin d) :
    Integrable (fun p ↦ (twoBarMeasure p.1 p.2.1 p.2.2 s) i j) π ∧
      (grillageMeasure π s) i j = ∫ p, (twoBarMeasure p.1 p.2.1 p.2.2 s) i j ∂π := by
  obtain ⟨hint, heq⟩ := grillageMeasure_apply hcost hs
  refine ⟨VectorMeasure.integrable_matrixEntry hint i j, ?_⟩
  calc (grillageMeasure π s) i j
      = VectorMeasure.matrixEntryCLM i j (grillageMeasure π s) :=
        (VectorMeasure.matrixEntryCLM_apply i j _).symm
    _ = VectorMeasure.matrixEntryCLM i j (∫ p, twoBarMeasure p.1 p.2.1 p.2.2 s ∂π) :=
        congrArg _ heq
    _ = ∫ p, VectorMeasure.matrixEntryCLM i j (twoBarMeasure p.1 p.2.1 p.2.2 s) ∂π :=
        ((VectorMeasure.matrixEntryCLM i j).integral_comp_comm hint).symm
    _ = ∫ p, (twoBarMeasure p.1 p.2.1 p.2.2 s) i j ∂π :=
        integral_congr_ae (ae_of_all π fun p ↦ VectorMeasure.matrixEntryCLM_apply i j _)

private lemma grillageMeasure_finset_sum_smul_dirac {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k)
    (p : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    grillageMeasure (∑ k ∈ s, ENNReal.ofReal (c k) • Measure.dirac (p k)) =
      ∑ k ∈ s, c k • twoBarMeasure (p k).1 (p k).2.1 (p k).2.2 := by
  classical
  have hsfinite_finset : ∀ (t : Finset ι),
      SFinite (∑ k ∈ t, ENNReal.ofReal (c k) • Measure.dirac (p k)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; infer_instance
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have : SFinite (ENNReal.ofReal (c a) • Measure.dirac (p a)) := inferInstance
      have := ih; infer_instance
  have hcost_fn : ∀ (t : Finset ι),
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ cost3 q.1 q.2.1 q.2.2)
        (∑ k ∈ t, ENNReal.ofReal (c k) • Measure.dirac (p k)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  apply VectorMeasure.ext
  intro A hA
  ext i j
  rw [(grillageMeasure_apply_entry (hcost_fn s) hA i j).2]
  have hsum_apply : ∀ (t : Finset ι),
      ((∑ k ∈ t, c k • twoBarMeasure (p k).1 (p k).2.1 (p k).2.2) A) i j =
        ∑ k ∈ t, c k * (twoBarMeasure (p k).1 (p k).2.1 (p k).2.2 A) i j := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, ih, Finset.sum_insert ha]
  rw [hsum_apply s]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hc_a : 0 ≤ c a := hc a (Finset.mem_insert_self a s)
    have hc_s : ∀ k ∈ s, 0 ≤ c k := fun k hk ↦ hc k (Finset.mem_insert_of_mem hk)
    have := hsfinite_finset s
    have hi_a : Integrable (fun q ↦ (twoBarMeasure q.1 q.2.1 q.2.2 A) i j)
        (ENNReal.ofReal (c a) • Measure.dirac (p a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi_s : Integrable (fun q ↦ (twoBarMeasure q.1 q.2.1 q.2.2 A) i j)
        (∑ k ∈ s, ENNReal.ofReal (c k) • Measure.dirac (p k)) :=
      (grillageMeasure_apply_entry (hcost_fn s) hA i j).1
    rw [Finset.sum_insert ha, integral_add_measure hi_a hi_s, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hc_a, smul_eq_mul, ih hc_s,
      Finset.sum_insert ha]

/-- **Theorem 5.1(i)**: for any balanced signed Borel measure
$f_0 \in \mathcal{M}_2(\mathbb{R}^d)$, the optimal grillage problem admits a finite-mass solution
$\bar{\pi}$ with $\mathrm{spt}\,\sigma_{\bar{\pi}}$ concentrated on the diameter-ball union
$\mathcal{B}(\mathrm{spt}\,f_{0,+}, \mathrm{spt}\,f_{0,-})$ (and literally contained in it when
both supports are compact), and every optimal grillage plan $\pi$ induces a Beckmann minimizer
$\sigma_\pi$. -/
theorem optimal_grillage_part1 {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP 2 f₀)
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced) :
    let f : FirstOrderLoad d := ⟨f₀, 0⟩
    let S := diameterBallUnion f₀.toJordanDecomposition.posPart.support
      f₀.toJordanDecomposition.negPart.support
    (∃ πbar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)),
      IsAdmissibleGrillagePlan f πbar ∧ IsFiniteMeasure πbar ∧
      ∫ p, cost3 p.1 p.2.1 p.2.2 ∂πbar = optimalGrillageValue f ∧
      matrixControlMeasure (grillageMeasure πbar) Sᶜ = 0 ∧
      (matrixControlMeasure (grillageMeasure πbar)).support ⊆ closure S ∧
      (IsCompact f₀.toJordanDecomposition.posPart.support →
        IsCompact f₀.toJordanDecomposition.negPart.support →
        (matrixControlMeasure (grillageMeasure πbar)).support ⊆ S)) ∧
    (∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)),
      IsAdmissibleGrillagePlan f π →
      ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π = optimalGrillageValue f →
      HasDiv2 (grillageMeasure π) f ∧ beckmannEnergy (grillageMeasure π) = beckmannValue f) := by
  intro f S
  let E := EuclideanSpace ℝ (Fin d)
  let fpos : Measure E := f₀.toJordanDecomposition.posPart
  let fneg : Measure E := f₀.toJordanDecomposition.negPart
  have hval := (optimalGrillageValue_eq_beckmannValue hf₀ hbal).1
  have hall_opt : ∀ π, IsAdmissibleGrillagePlan f π →
      ∫ p, cost3 p.1 p.2.1 p.2.2 ∂π = optimalGrillageValue f →
      HasDiv2 (grillageMeasure π) f ∧ beckmannEnergy (grillageMeasure π) = beckmannValue f := by
    intro π hπ hcost
    have hbd := beckmannValue_le_beckmannEnergy_and_le_integral_cost3 hπ
    exact ⟨hπ.2.2, le_antisymm (hbd.2.trans (hcost.trans hval).le) hbd.1⟩
  refine ⟨?_, hall_opt⟩
  by_cases hm0 : (fpos Set.univ).toReal = 0
  · obtain ⟨hπ0, _, hog0, hctrl0⟩ := optimal_grillage_zero_case hbal hm0
    refine ⟨0, hπ0, inferInstance, by rw [integral_zero_measure, hog0],
      by rw [hctrl0]; simp, by rw [hctrl0]; simp, fun _ _ ↦ by rw [hctrl0]; simp⟩
  · obtain ⟨hm_pos, hμ_prob, hν_prob, hμ_lp, hν_lp, hmean, hμ_supp, hν_supp⟩ :=
      signedMeasure_posPart_negPart_rescaled hf₀ hbal hm0
    let m : ℝ := (fpos Set.univ).toReal
    let ν : Measure E := ENNReal.ofReal m⁻¹ • fpos
    let μ : Measure E := ENNReal.ofReal m⁻¹ • fneg
    obtain ⟨u₀, π₀, hu₀, hπ₀, hu₀_opt, hπ₀_opt⟩ :=
      exists_optimal_hasOneLipGrad_and_threePlan hμ_lp hν_lp hmean
    obtain ⟨hπbar_adm, hπbar_fin, _, hπbar_cost⟩ :=
      rescaled_optimal_grillage_plan hf₀ hbal hm_pos rfl rfl hμ_lp hν_lp hmean hπ₀ hπ₀_opt
    let πbar := ENNReal.ofReal m • π₀
    have hcor2 := coro1_intro_part2 hπ₀ hu₀ hπ₀_opt hu₀_opt
    have hae_z : ∀ᵐ p ∂π₀, p.2.2 = MeasureTheory.midpointGradTarget u₀ p.1 p.2.1 := by
      let A : Set (E × E × E) := {p | p.2.2 = MeasureTheory.midpointGradTarget u₀ p.1 p.2.1}
      have hA_closed : IsClosed A :=
        isClosed_eq (continuous_snd.comp continuous_snd)
          ((MeasureTheory.continuous_midpointGradTarget hu₀).comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      have hT_cont : Continuous (fun q : E × E ↦
          (q.1, q.2, MeasureTheory.midpointGradTarget u₀ q.1 q.2)) :=
        continuous_fst.prodMk (continuous_snd.prodMk
          (MeasureTheory.continuous_midpointGradTarget hu₀))
      have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
      have := hπ₀.isProbabilityMeasure
      have hA1 : π₀ A = 1 := by
        conv_lhs => rw [hcor2.1]
        rw [Measure.map_apply hT_cont.measurable hA_closed.measurableSet,
          show (fun q : E × E ↦ (q.1, q.2, MeasureTheory.midpointGradTarget u₀ q.1 q.2)) ⁻¹' A =
            Set.univ by ext q; simp only [Set.mem_preimage, Set.mem_univ, iff_true, A]; rfl,
          Measure.map_apply hproj12_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
      change π₀ Aᶜ = 0
      rw [measure_compl hA_closed.measurableSet (measure_ne_top π₀ _), hA1, measure_univ, tsub_self]
    have hae_x : ∀ᵐ p ∂π₀, p.1 ∈ fneg.support := by
      rw [← hμ_supp]
      exact (ae_map_iff measurable_fst.aemeasurable Measure.isClosed_support.measurableSet).mp
        (by rw [hπ₀.map_fst]; exact Measure.support_mem_ae)
    have hae_y : ∀ᵐ p ∂π₀, p.2.1 ∈ fpos.support := by
      rw [← hν_supp]
      have h21 : Measurable (fun p : E × E × E ↦ p.2.1) := by fun_prop
      exact (ae_map_iff h21.aemeasurable Measure.isClosed_support.measurableSet).mp
        (by rw [hπ₀.map_snd_fst]; exact Measure.support_mem_ae)
    have hae_ball_π₀ : ∀ᵐ p ∂π₀, p.1 ∈ fneg.support ∧ p.2.1 ∈ fpos.support ∧
        p.2.2 ∈ diameterBall p.1 p.2.1 := by
      filter_upwards [hae_x, hae_y, hae_z] with p hx hy hz
      exact ⟨hx, hy, hz ▸ midpointGradTarget_mem_diameterBall hu₀ p.1 p.2.1⟩
    have hae_ball_πbar : ∀ᵐ p ∂πbar, p.1 ∈ fneg.support ∧ p.2.1 ∈ fpos.support ∧
        p.2.2 ∈ diameterBall p.1 p.2.1 := by
      rw [ae_iff] at hae_ball_π₀ ⊢
      dsimp [πbar]
      rw [smul_apply, hae_ball_π₀, smul_zero]
    have hconc := matrixControlMeasure_grillageMeasure_compl_diameterBallUnion_eq_zero
      Measure.isClosed_support Measure.isClosed_support hae_ball_πbar
    rw [diameterBallUnion_comm fneg.support fpos.support] at hconc
    refine ⟨πbar, hπbar_adm, hπbar_fin, hπbar_cost.trans hval.symm, hconc.1, hconc.2.2.2,
      fun hcp hcn ↦ ?_⟩
    dsimp [S]
    rw [← (isCompact_diameterBallUnion hcp hcn).isClosed.closure_eq]
    exact hconc.2.2.2

/-- **Theorem 5.1(ii)**: when $f_0 \in \mathcal{M}_2(\mathbb{R}^d)$ is balanced and finitely
supported ($f_{0,+}, f_{0,-}$ supported in finite sets $S_+, S_-$), there exists a finitely
supported optimal grillage plan $\bar{\pi}$ whose bending moment $\sigma_{\bar{\pi}}$ is
absolutely continuous with respect to $\mathcal{H}^1$ restricted to a graph $G$ of at most
$2 |S_+| |S_-|$ line segments. -/
theorem optimal_grillage_part2 {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP 2 f₀)
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced)
    {Spos Sneg : Finset (EuclideanSpace ℝ (Fin d))}
    (hSpos : f₀.toJordanDecomposition.posPart.support ⊆ Spos)
    (hSneg : f₀.toJordanDecomposition.negPart.support ⊆ Sneg) :
    let f : FirstOrderLoad d := ⟨f₀, 0⟩
    ∃ (πbar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)))
      (segs : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      IsAdmissibleGrillagePlan f πbar ∧ IsFiniteMeasure πbar ∧ πbar.support.Finite ∧
      ∫ p, cost3 p.1 p.2.1 p.2.2 ∂πbar = optimalGrillageValue f ∧
      segs.card ≤ 2 * Spos.card * Sneg.card ∧
      matrixControlMeasure (grillageMeasure πbar) ≪
        (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (⋃ e ∈ segs, segment ℝ e.1 e.2) := by
  intro f
  let E := EuclideanSpace ℝ (Fin d)
  let fpos : Measure E := f₀.toJordanDecomposition.posPart
  let fneg : Measure E := f₀.toJordanDecomposition.negPart
  have hval := (optimalGrillageValue_eq_beckmannValue hf₀ hbal).1
  by_cases hm0 : (fpos Set.univ).toReal = 0
  · obtain ⟨hπ0, _, hog0, hctrl0⟩ := optimal_grillage_zero_case hbal hm0
    refine ⟨0, ∅, hπ0, inferInstance, by simp, by rw [integral_zero_measure, hog0], by simp, ?_⟩
    rw [hctrl0]; exact Measure.AbsolutelyContinuous.zero _
  · obtain ⟨hm_pos, hμ_prob, hν_prob, hμ_lp, hν_lp, hmean, hμ_supp, hν_supp⟩ :=
      signedMeasure_posPart_negPart_rescaled hf₀ hbal hm0
    let m : ℝ := (fpos Set.univ).toReal
    let ν : Measure E := ENNReal.ofReal m⁻¹ • fpos
    let μ : Measure E := ENNReal.ofReal m⁻¹ • fneg
    obtain ⟨u₀, π₀, hu₀, hπ₀, hu₀_opt, hπ₀_opt⟩ :=
      exists_optimal_hasOneLipGrad_and_threePlan hμ_lp hν_lp hmean
    obtain ⟨hπbar_adm, hπbar_fin, _, hπbar_cost⟩ :=
      rescaled_optimal_grillage_plan hf₀ hbal hm_pos rfl rfl hμ_lp hν_lp hmean hπ₀ hπ₀_opt
    let γ₀ := π₀.map fun p : E × E × E ↦ (p.1, p.2.1)
    have hπ₀_prob := hπ₀.isProbabilityMeasure
    have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
    have hγ₀_prob : IsProbabilityMeasure γ₀ :=
      (Measure.isProbabilityMeasure_map_iff hproj12_meas.aemeasurable).mpr hπ₀_prob
    have hae_γ₀ : ∀ᵐ q ∂γ₀, q ∈ Sneg ×ˢ Spos := by
      have hx : ∀ᵐ q ∂γ₀, q.1 ∈ Sneg := by
        have h1 : γ₀.map Prod.fst = μ := by
          dsimp [γ₀]; rw [Measure.map_map measurable_fst hproj12_meas]; exact hπ₀.map_fst
        have hae1 : ∀ᵐ x ∂(γ₀.map Prod.fst), x ∈ (Sneg : Set E) := by
          rw [h1]
          exact Filter.Eventually.mono (Measure.support_mem_ae (μ := μ))
            fun x hx ↦ hSneg (hμ_supp ▸ hx)
        exact (ae_map_iff measurable_fst.aemeasurable Sneg.measurableSet).mp hae1
      have hy : ∀ᵐ q ∂γ₀, q.2 ∈ Spos := by
        have h2 : γ₀.map Prod.snd = ν := by
          dsimp [γ₀]; rw [Measure.map_map measurable_snd hproj12_meas]; exact hπ₀.map_snd_fst
        have hae2 : ∀ᵐ y ∂(γ₀.map Prod.snd), y ∈ (Spos : Set E) := by
          rw [h2]
          exact Filter.Eventually.mono (Measure.support_mem_ae (μ := ν))
            fun y hy ↦ hSpos (hν_supp ▸ hy)
        exact (ae_map_iff measurable_snd.aemeasurable Spos.measurableSet).mp hae2
      filter_upwards [hx, hy] with q hq1 hq2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq1, hq2⟩)
    obtain ⟨w, _, hγ₀_sum⟩ := TauCeti.exists_eq_sum_smul_dirac_of_ae_mem_finset hae_γ₀
    let T : E × E → E × E × E := fun q ↦ (q.1, q.2, MeasureTheory.midpointGradTarget u₀ q.1 q.2)
    have hT_cont : Continuous T := continuous_fst.prodMk
      (continuous_snd.prodMk (MeasureTheory.continuous_midpointGradTarget hu₀))
    have hdis := (coro1_intro_part2 hπ₀ hu₀ hπ₀_opt hu₀_opt).1
    have hπ₀_sum : π₀ = ∑ q : (Sneg ×ˢ Spos), (w q : ℝ≥0∞) • Measure.dirac (T q.1) := by
      calc π₀ = γ₀.map T := hdis
        _ = (∑ q : (Sneg ×ˢ Spos), (w q : ℝ≥0∞) • Measure.dirac q.1).map T := by
            rw [hγ₀_sum]; simp only [ENNReal.smul_def]
        _ = ∑ q : (Sneg ×ˢ Spos), ((w q : ℝ≥0∞) • Measure.dirac q.1).map T :=
            Measure.map_finset_sum' hT_cont.measurable.aemeasurable
        _ = ∑ q : (Sneg ×ˢ Spos), (w q : ℝ≥0∞) • Measure.dirac (T q.1) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Measure.map_smul _ hT_cont.measurable.aemeasurable,
              Measure.map_dirac' hT_cont.measurable]
    let c : (Sneg ×ˢ Spos) → ℝ := fun q ↦ m * (w q : ℝ)
    have hc_nn : ∀ q ∈ (Finset.univ : Finset (Sneg ×ˢ Spos)), 0 ≤ c q := fun q _ ↦
      mul_nonneg hm_pos.le (w q).2
    let πbar := ENNReal.ofReal m • π₀
    have hπbar_sum : πbar = ∑ q : (Sneg ×ˢ Spos), ENNReal.ofReal (c q) • Measure.dirac (T q.1) := by
      dsimp [πbar, c]
      rw [hπ₀_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_smul, ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_coe_nnreal]
    have hπbar_supp_fin : πbar.support.Finite := by
      let Fpts : Finset (E × E × E) := Finset.univ.image fun q : (Sneg ×ˢ Spos) ↦ T q.1
      refine Set.Finite.subset Fpts.finite_toSet ?_
      refine Measure.support_subset_of_isClosed Fpts.finite_toSet.isClosed ?_
      rw [mem_ae_iff, hπbar_sum]
      have hmeasF : MeasurableSet (Fpts : Set (E × E × E))ᶜ := Fpts.measurableSet.compl
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hTq : T q.1 ∉ (Fpts : Set (E × E × E))ᶜ := Set.notMem_compl_iff.mpr
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
      rw [smul_apply, Measure.dirac_apply' _ hmeasF, Set.indicator_of_notMem hTq, smul_zero]
    let segs : Finset (E × E) := (Sneg ×ˢ Spos).biUnion fun q ↦
      {(MeasureTheory.midpointGradTarget u₀ q.1 q.2, q.1),
        (MeasureTheory.midpointGradTarget u₀ q.1 q.2, q.2)}
    have hsegs_card : segs.card ≤ 2 * Spos.card * Sneg.card := by
      calc segs.card ≤ ∑ _ ∈ Sneg ×ˢ Spos, (({(MeasureTheory.midpointGradTarget u₀ _ _, _),
            (MeasureTheory.midpointGradTarget u₀ _ _, _)} : Finset (E × E)).card) :=
          Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sneg ×ˢ Spos, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ = (Sneg ×ˢ Spos).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * Spos.card * Sneg.card := by rw [Finset.card_product]; ring
    have hG_ac : matrixControlMeasure (grillageMeasure πbar) ≪
        (μH[1] : Measure E).restrict (⋃ e ∈ segs, segment ℝ e.1 e.2) := by
      rw [hπbar_sum, grillageMeasure_finset_sum_smul_dirac Finset.univ c hc_nn fun q ↦ T q.1,
        matrixControlMeasure_def]
      refine absolutelyContinuous_finsetSum Finset.univ fun i _ ↦
        absolutelyContinuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hentry : (∑ q : (Sneg ×ˢ Spos), c q • twoBarMeasure (T q.1).1 (T q.1).2.1
          (T q.1).2.2).matrixEntry i j =
          ∑ q : (Sneg ×ˢ Spos), c q •
            ((twoBarMeasure (T q.1).1 (T q.1).2.1 (T q.1).2.2).matrixEntry i j) := by
        ext A _
        simp only [VectorMeasure.matrixEntry_apply, FunLike.coe_sum, Finset.sum_apply,
          Matrix.sum_apply, smul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hentry, SignedMeasure.totalVariation_eq_variation]
      refine (Measure.absolutelyContinuous_of_le (VectorMeasure.variation_finsetSum_le Finset.univ
        _)).trans (absolutelyContinuous_finsetSum Finset.univ fun q _ ↦ ?_)
      rw [VectorMeasure.variation_smul, ENNReal.smul_def,
        ← SignedMeasure.totalVariation_eq_variation]
      refine Measure.AbsolutelyContinuous.smul_left ?_ _
      refine (twoBarMeasure_matrixEntry_variation_ac (T q.1).1 (T q.1).2.1 (T q.1).2.2 i j).trans
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ ?_))
      refine Set.union_subset ?_ ?_
      · exact Set.subset_biUnion_of_mem (u := fun e : E × E ↦ segment ℝ e.1 e.2)
          (x := ((T q.1).2.2, (T q.1).1))
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_coe.mp q.2, by
            dsimp [T]; exact Finset.mem_insert.mpr (Or.inl rfl)⟩))
      · exact Set.subset_biUnion_of_mem (u := fun e : E × E ↦ segment ℝ e.1 e.2)
          (x := ((T q.1).2.2, (T q.1).2.1))
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_coe.mp q.2, by
            dsimp [T]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩))
    exact ⟨πbar, segs, hπbar_adm, hπbar_fin, hπbar_supp_fin, hπbar_cost.trans hval.symm,
      hsegs_card, hG_ac⟩

/-- Domain-confined second-order Beckmann infimum
$\mathcal{I}'(f, \Omega) = \inf \{ \int \varrho^0(\sigma) : \mathrm{div}^2 \sigma = f,\;
\mathrm{spt}\,\sigma \subseteq \overline{\Omega} \}$. -/
noncomputable def confinedBeckmannValue {d : ℕ} (f : FirstOrderLoad d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ (matrixControlMeasure σ).support ⊆ closure Ω ∧
    r = beckmannEnergy σ }

/-- Definitional unfolding of `confinedBeckmannValue`. -/
lemma confinedBeckmannValue_def {d : ℕ} (f : FirstOrderLoad d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    confinedBeckmannValue f Ω =
      sInf { r : ℝ | ∃ σ, HasDiv2 σ f ∧ (matrixControlMeasure σ).support ⊆ closure Ω ∧
        r = beckmannEnergy σ } := by rfl

/-- **Eq. (5.9) non-binding domain confinement**: when $f_0 \in \mathcal{M}_2(\mathbb{R}^d)$ is
balanced with compact supports satisfying $\mathcal{B}(\mathrm{spt}\,f_{0,+},
\mathrm{spt}\,f_{0,-}) \subseteq \overline{\Omega}$, the confined Beckmann value coincides with
`beckmannValue ⟨f₀, 0⟩` and is attained by an optimal grillage `grillageMeasure πbar`. -/
theorem confinedBeckmannValue_eq_beckmannValue_of_diameterBallUnion_subset {d : ℕ}
    {f₀ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hf₀ : MemSignedMeasureP 2 f₀)
    (hbal : (⟨f₀, 0⟩ : FirstOrderLoad d).IsBalanced)
    (hcpPos : IsCompact f₀.toJordanDecomposition.posPart.support)
    (hcpNeg : IsCompact f₀.toJordanDecomposition.negPart.support)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconf : diameterBallUnion f₀.toJordanDecomposition.posPart.support
      f₀.toJordanDecomposition.negPart.support ⊆ closure Ω) :
    confinedBeckmannValue ⟨f₀, 0⟩ Ω = beckmannValue ⟨f₀, 0⟩ ∧
      ∃ πbar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)),
        IsAdmissibleGrillagePlan ⟨f₀, 0⟩ πbar ∧ IsFiniteMeasure πbar ∧
        HasDiv2 (grillageMeasure πbar) ⟨f₀, 0⟩ ∧
        (matrixControlMeasure (grillageMeasure πbar)).support ⊆ closure Ω ∧
        beckmannEnergy (grillageMeasure πbar) = confinedBeckmannValue ⟨f₀, 0⟩ Ω := by
  let f : FirstOrderLoad d := ⟨f₀, 0⟩
  obtain ⟨⟨πbar, hπbar_adm, hπbar_fin, hπbar_cost, _, _, hπbar_supp_fn⟩, hall⟩ :=
    optimal_grillage_part1 hf₀ hbal
  obtain ⟨hdiv, henergy⟩ := hall πbar hπbar_adm hπbar_cost
  have hsupp_sub : (matrixControlMeasure (grillageMeasure πbar)).support ⊆ closure Ω :=
    (hπbar_supp_fn hcpPos hcpNeg).trans hconf
  have hlow : beckmannValue f ≤ confinedBeckmannValue f Ω := by
    rw [beckmannValue_def, confinedBeckmannValue_def]
    refine le_csInf
      ⟨beckmannEnergy (grillageMeasure πbar), grillageMeasure πbar, hdiv, hsupp_sub, rfl⟩ ?_
    rintro r ⟨σ, hσ, _, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact beckmannEnergy_nonneg τ⟩ ⟨σ, hσ, rfl⟩
  have hhigh : confinedBeckmannValue f Ω ≤ beckmannValue f := by
    rw [confinedBeckmannValue_def, ← henergy]
    exact csInf_le ⟨0, by rintro _ ⟨σ, _, _, rfl⟩; exact beckmannEnergy_nonneg σ⟩
      ⟨grillageMeasure πbar, hdiv, hsupp_sub, rfl⟩
  have heq : confinedBeckmannValue f Ω = beckmannValue f := le_antisymm hhigh hlow
  exact ⟨heq, πbar, hπbar_adm, hπbar_fin, hdiv, hsupp_sub, henergy.trans heq.symm⟩

end OptimalGrillage

end Papers.arxiv_2412_00516
