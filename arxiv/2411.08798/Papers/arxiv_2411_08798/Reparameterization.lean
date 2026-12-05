module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08798.Defs

import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reparameterization of the Correlation Loss and Low-Dimensional ODE

Formalizes Section 1.2, Appendix A, and the positive-quadrant
invariance preamble of Appendix B of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`).

## Main declarations

* `singleNeuronLoss_eq_dualSphereLoss`: on the unit sphere $\|w\| = 1$,
  $L(w) = L_{\mathrm{dual}}(w) = L_0(V^T w)$ (`eq:loss-exp`).
* `dualLoss_eq_tsum_corrCoeff`: Hermite series expansion
  $L_0(u) = C - \sum_{r=0}^{\infty} c_{r+p^*} \sum_{j=1}^k u_j^{r+p^*}$ (`eq:corr-loss`).
* `gradient_dualLoss_apply`, `gradient_dualSphereLoss_eq_indexMatrix_mulVec`: explicit Euclidean
  gradients $\nabla L_0(u)$ and $\nabla L_{\mathrm{dual}}(w) = V \nabla L_0(V^T w)$.
* `norm_eq_one_of_isSphericalGradientFlow`: unit-norm invariance $\|w(t)\| = 1$ along spherical
  gradient flow.
* `lem_projection`, `isProjectedCorrODE_of_isSphericalGradientFlow`: projection of spherical
  gradient flow to $\frac{d}{dt} u = -(A - u u^T) \nabla L_0(u)$ (`lem:projection`,
  `lem:projection-app`) and coordinatewise Hermite series ODE (`eq:ODE`).
* `projVec_mem_ellipsoidDomain`, `exists_unit_projVec_eq_of_mem_ellipsoidDomain`: characterization
  of the image $V^T(\mathbb{S}^{d-1}) = D = \{u : u^T A^{-1} u \le 1\}$.
* `equiangular_gram_mulVec_ones`, `equiangular_gram_mulVec_orth`,
  `equiangular_gram_posDef`, `lem_eigenvalue_equality`: spectral analysis of equiangular
  Gram matrices and nonzero eigenvalue/eigenvector correspondence between $V^T V$ and $V V^T$
  (`lem:eigenvalue-equality`).
* `pos_quadrant_invariant`: positive-quadrant invariance $u_j(0) > 0 \implies u_j(t) > 0$
  (`eq:dot-prods-nonnneg`).

## Source correspondence

`aistats.tex` (`arXiv:2411.08798v1`): Section 1.2, Appendix A, and
Appendix B preamble.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Loss Reparameterization and Hermite Expansion -/

section ReparamLoss

/-- On the unit sphere `‖w‖ = 1`, `singleNeuronLoss` equals `dualSphereLoss` (`eq:loss-exp`). -/
theorem singleNeuronLoss_eq_dualSphereLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {σ σ_star : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ_star : MemLp σ_star 2 (gaussianReal 0 1))
    {v : Fin k → E} (hv : ∀ j : Fin k, ‖v j‖ = 1) (C : ℝ) {w : E} (hw : ‖w‖ = 1) :
    singleNeuronLoss σ σ_star v C w = dualSphereLoss σ σ_star v C w := by
  rw [singleNeuronLoss_apply, dualSphereLoss_apply]
  have hsum_fn : (fun x : E ↦ σ ⟪w, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ) =
      fun x : E ↦ ∑ j : Fin k, (σ ⟪w, x⟫_ℝ * σ_star ⟪v j, x⟫_ℝ) := by
    ext x
    rw [Finset.mul_sum]
  have hint_j : ∀ j : Fin k,
      Integrable (fun x : E ↦ σ ⟪w, x⟫_ℝ * σ_star ⟪v j, x⟫_ℝ) (stdGaussian E) := by
    intro j
    have hlaw : HasLaw (fun x : E ↦ (⟪w, x⟫_ℝ, ⟪v j, x⟫_ℝ))
        (bivariateStdGaussian ⟪w, v j⟫_ℝ) (stdGaussian E) := by
      rw [bivariateStdGaussian_def]
      exact hasLaw_pair_inner_stdGaussian hw (hv j)
    have hρ : ⟪w, v j⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
      refine abs_le.mp ?_
      calc |⟪w, v j⟫_ℝ| ≤ ‖w‖ * ‖v j‖ := abs_real_inner_le_norm w (v j)
        _ = 1 := by rw [hw, hv j, mul_one]
    have hf1 := (hσ.comp_measurePreserving
      (measurePreserving_fst_bivariateStdGaussian ⟪w, v j⟫_ℝ)).aestronglyMeasurable
    have hg2 := (hσ_star.comp_measurePreserving
      (measurePreserving_snd_bivariateStdGaussian hρ)).aestronglyMeasurable
    have hint_biv : Integrable (fun p : ℝ × ℝ ↦ σ p.1 * σ_star p.2)
        (bivariateStdGaussian ⟪w, v j⟫_ℝ) :=
      (hσ.comp_measurePreserving
        (measurePreserving_fst_bivariateStdGaussian ⟪w, v j⟫_ℝ)).integrable_mul
        (hσ_star.comp_measurePreserving
          (measurePreserving_snd_bivariateStdGaussian hρ))
    rw [← hlaw.map_eq] at hf1 hg2 hint_biv
    exact (integrable_map_measure (hf1.mul hg2) hlaw.aemeasurable).mp hint_biv
  have hint_sum : ∀ s : Finset (Fin k),
      Integrable (fun x : E ↦ ∑ j ∈ s, (σ ⟪w, x⟫_ℝ * σ_star ⟪v j, x⟫_ℝ)) (stdGaussian E) ∧
      (∫ x, ∑ j ∈ s, (σ ⟪w, x⟫_ℝ * σ_star ⟪v j, x⟫_ℝ) ∂(stdGaussian E)) =
        ∑ j ∈ s, ∫ x, σ ⟪w, x⟫_ℝ * σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_j a).add ih.1, by rw [integral_add (hint_j a) ih.1, ih.2]⟩
  rw [hsum_fn, (hint_sum Finset.univ).2]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_comp_inner_stdGaussian_eq_dualActivation hσ hσ_star hw (hv j), real_inner_comm]

/-- Shifted Hermite series representation of `dualActivation` starting at `p_star`
when `normHermiteCoeff σ_star 0 = 0` and `HasInformationExponent σ_star p_star`. -/
theorem dualActivation_eq_tsum_shift {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hp : HasInformationExponent σ_star p_star) (h0 : normHermiteCoeff σ_star 0 = 0)
    {u : ℝ} (hsum : Summable fun p : ℕ ↦ corrCoeff σ σ_star p * u ^ p) :
    dualActivation σ σ_star u =
      ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * u ^ (r + p_star) := by
  rw [dualActivation_apply]
  have hzero : ∀ p < p_star, corrCoeff σ σ_star p * u ^ p = 0 := by
    intro p hplt
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · simp [corrCoeff_apply, h0]
    · simp [corrCoeff_apply, hp.2.1 p hp1 hplt]
  have hshift := hsum.sum_add_tsum_nat_add p_star
  rw [Finset.sum_eq_zero (fun p hp_mem ↦ hzero p (Finset.mem_range.mp hp_mem)), zero_add] at hshift
  exact hshift.symm

/-- Hermite series expansion of `dualLoss` (`eq:corr-loss`):
$L_0(u) = C - \sum_{r=0}^{\infty} c_{r+p^*} \sum_{j=1}^k u_j^{r+p^*}$. -/
theorem dualLoss_eq_tsum_corrCoeff {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    (hp : HasInformationExponent σ_star p_star) (h0 : normHermiteCoeff σ_star 0 = 0)
    (k : ℕ) (C : ℝ) {u : Fin k → ℝ}
    (hsum : ∀ j : Fin k, Summable fun p : ℕ ↦ corrCoeff σ σ_star p * u j ^ p) :
    dualLoss σ σ_star k C u =
      C - ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ∑ j : Fin k, u j ^ (r + p_star) := by
  rw [dualLoss_apply]
  congr 1
  have hterm : ∀ j : Fin k,
      dualActivation σ σ_star (u j) =
        ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * u j ^ (r + p_star) :=
    fun j ↦ dualActivation_eq_tsum_shift hp h0 (hsum j)
  simp_rw [hterm]
  have hsummable_shift : ∀ j : Fin k,
      Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) * u j ^ (r + p_star) :=
    fun j ↦ (hsum j).comp_injective (add_left_injective p_star)
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsummable_shift j)]
  refine tsum_congr fun r ↦ ?_
  rw [Finset.mul_sum]

end ReparamLoss

/-! ### Differentiability, Gradients, and Projection of the Spherical Flow -/

section GradientAndProjection

/-- Summability of the full derivative series from `AssumpSeriesConvergence` when `0 < lam_max`
and `HasInformationExponent σ_star p_star`. -/
lemma summable_deriv_of_assumpSeriesConvergence {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    {lam_max : ℝ} (hlam : 0 < lam_max) (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max) :
    Summable fun p : ℕ ↦
      ‖normHermiteCoeff σ p * normHermiteCoeff σ_star p * (p : ℝ)‖ *
        (Real.sqrt lam_max) ^ (p - 1) := by
  have hp1 : 1 ≤ p_star := hp.1
  have hsqrt : 0 < Real.sqrt lam_max := Real.sqrt_pos.mpr hlam
  rw [← summable_nat_add_iff p_star]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    (hconv.mul_left (Real.sqrt lam_max)⁻¹)
  have hpow : (Real.sqrt lam_max) ^ (r + p_star - 1) =
      (Real.sqrt lam_max)⁻¹ * lam_max ^ ((r + p_star : ℝ) / 2) := by
    have heq : (Real.sqrt lam_max) ^ (r + p_star) =
        Real.sqrt lam_max * (Real.sqrt lam_max) ^ (r + p_star - 1) := by
      have hsub : r + p_star - 1 + 1 = r + p_star := by omega
      conv_lhs => rw [← hsub, pow_succ']
    have hrpow : lam_max ^ ((r + p_star : ℝ) / 2) = (Real.sqrt lam_max) ^ (r + p_star) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      push_cast
      ring_nf
    rw [hrpow, heq]
    field_simp [hsqrt.ne']
  rw [hpow, corrCoeff_apply, Real.norm_eq_abs]
  have hcast : (((r + p_star : ℕ) : ℝ)) = (r : ℝ) + (p_star : ℝ) := by push_cast; ring
  rw [hcast]
  ring_nf
  exact le_rfl

/-- Derivative of `dualActivation` in shifted series form under `AssumpSeriesConvergence`. -/
theorem hasDerivAt_dualActivation_shifted {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    {lam_max : ℝ} (hlam : 0 < lam_max) (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
    {u : ℝ} (hu : |u| < Real.sqrt lam_max) :
    HasDerivAt (dualActivation σ σ_star)
      (∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        u ^ (r + p_star - 1)) u := by
  have hsum := summable_deriv_of_assumpSeriesConvergence hlam hp hconv
  have hd := hasDerivAt_dualActivation σ σ_star (Real.sqrt_pos.mpr hlam) hsum hu
  have hsum_full : Summable fun p : ℕ ↦
      normHermiteCoeff σ p * normHermiteCoeff σ_star p * (p : ℝ) * u ^ (p - 1) := by
    refine Summable.of_norm_bounded hsum fun p ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu.le (p - 1))
      (abs_nonneg _)
  have hshift := hsum_full.sum_add_tsum_nat_add p_star
  have hzero : ∀ p ∈ Finset.range p_star,
      normHermiteCoeff σ p * normHermiteCoeff σ_star p * (p : ℝ) * u ^ (p - 1) = 0 := by
    intro p hp_mem
    have hplt : p < p_star := Finset.mem_range.mp hp_mem
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · simp
    · simp [hp.2.1 p hp1 hplt]
  rw [Finset.sum_eq_zero hzero, zero_add] at hshift
  refine hd.congr_deriv ?_
  rw [← hshift]
  refine tsum_congr fun r ↦ ?_
  simp [corrCoeff_apply]

/-- Gradient of `dualLoss` on `EuclideanSpace ℝ (Fin k)` inside the cube
`∀ j, |u j| < Real.sqrt lam_max`. -/
theorem hasGradientAt_dualLoss {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    {lam_max : ℝ} (hlam : 0 < lam_max) (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
    (k : ℕ) (C : ℝ) {u : EuclideanSpace ℝ (Fin k)}
    (hu : ∀ j : Fin k, |u j| < Real.sqrt lam_max) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      (WithLp.toLp 2 fun j : Fin k ↦
        -(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          u j ^ (r + p_star - 1))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g' : Fin k → ℝ := fun j ↦
    ∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      u j ^ (r + p_star - 1)
  let coordCLM : Fin k → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    fun j ↦ innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
  have hcoord : ∀ j : Fin k,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualActivation σ σ_star (x.ofLp j))
        ((g' j) • coordCLM j) u := by
    intro j
    have h1 := hasDerivAt_dualActivation_shifted hlam hp hconv (hu j)
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp j) (coordCLM j) u := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp j) = ⇑(coordCLM j) := by
        ext x
        simp [coordCLM, PiLp.inner_apply]
      rw [hfun]
      exact (coordCLM j).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualActivation σ σ_star (x.ofLp j))
        ((ContinuousLinearMap.toSpanSingleton ℝ (g' j)).comp (coordCLM j)) u :=
      (h1.hasFDerivAt.comp u h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hcomp.congr_fderiv ?_
    ext dx
    simp [smul_eq_mul, mul_comm]
  have hsum_fderiv :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ j : Fin k, dualActivation σ σ_star (x.ofLp j))
        (∑ j : Fin k, (g' j) • coordCLM j) u :=
    (HasFDerivAt.sum fun j _ ↦ hcoord j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦
        (Finset.sum_apply x Finset.univ
          (fun j (y : EuclideanSpace ℝ (Fin k)) ↦ dualActivation σ σ_star (y.ofLp j))).symm)
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      (-(∑ j : Fin k, (g' j) • coordCLM j)) u := by
    have h1 := ((hasFDerivAt_const C u).sub hsum_fderiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h1.congr_fderiv (zero_sub _)
  refine hsub.congr_fderiv ?_
  ext dx
  simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordCLM, innerSL_apply_apply]
  have hcoord_eval : ∀ j : Fin k,
      (∑ i : Fin k, dx.ofLp i * (EuclideanSpace.single j (1 : ℝ)).ofLp i) = dx.ofLp j := by
    intro j
    simp
  simp_rw [hcoord_eval]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g']
  ring

/-- Explicit coordinate formula for `gradient (dualLoss σ σ_star k C)` (`eq:ODE` gradient). -/
theorem gradient_dualLoss_apply {σ σ_star : ℝ → ℝ} {p_star : ℕ}
    {lam_max : ℝ} (hlam : 0 < lam_max) (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
    (k : ℕ) (C : ℝ) {u : EuclideanSpace ℝ (Fin k)}
    (hu : ∀ j : Fin k, |u j| < Real.sqrt lam_max) (j : Fin k) :
    (gradient (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp) u).ofLp j =
      -(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        u j ^ (r + p_star - 1)) := by
  rw [(hasGradientAt_dualLoss hlam hp hconv k C hu).gradient]

/-- Chain rule for `dualSphereLoss`: $\nabla L_{\mathrm{dual}}(w) =
\sum_{j=1}^k (\nabla L_0(V^T w))_j v_j$ (Equation (13)). -/
theorem hasGradientAt_dualSphereLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {σ σ_star : ℝ → ℝ} {v : Fin k → E} {C : ℝ} {w : E}
    {g₀ : EuclideanSpace ℝ (Fin k)}
    (hg₀ : HasGradientAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      g₀ (WithLp.toLp 2 (projVec v w))) :
    HasGradientAt (dualSphereLoss σ σ_star v C) (∑ j : Fin k, g₀.ofLp j • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg₀ ⊢
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (projVec v x)
        map_add' := fun x y ↦ by ext j; simp [inner_add_right]
        map_smul' := fun r x ↦ by ext j; simp [inner_smul_right] }
  have hcomp : HasFDerivAt (dualSphereLoss σ σ_star v C)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) g₀).comp P) w :=
    (hg₀.comp w P.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [P, mul_comm]

/-- Explicit formula $\nabla L_{\mathrm{dual}}(w) = V \nabla L_0(V^T w)$ on
`EuclideanSpace ℝ (Fin d)` (Equation (13)). -/
theorem gradient_dualSphereLoss_eq_indexMatrix_mulVec {d k : ℕ} {σ σ_star : ℝ → ℝ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} {C : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      (WithLp.toLp 2 (projVec v w))) :
    gradient (dualSphereLoss σ σ_star v C) w =
      WithLp.toLp 2 ((indexMatrix v) *ᵥ
        (gradient (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
          (WithLp.toLp 2 (projVec v w))).ofLp) := by
  rw [(hasGradientAt_dualSphereLoss hdiff.hasGradientAt).gradient, indexMatrix_mulVec]

/-- Two functions agreeing identically on the unit sphere `‖x‖ = 1` have identical spherical
(tangential) gradients `sphereProj w (gradient · w)` at every unit vector `w` where both are
differentiable. -/
theorem sphereProj_gradient_eq_of_eq_on_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ}
    (heq : ∀ x : E, ‖x‖ = 1 → f x = g x) {w : E} (hw : ‖w‖ = 1)
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    sphereProj w (gradient f w) = sphereProj w (gradient g w) := by
  let z : E := sphereProj w (gradient f w) - sphereProj w (gradient g w)
  have hz_orth : ⟪w, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, sphereProj_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self]
  by_cases hz0 : z = 0
  · exact sub_eq_zero.mp hz0
  · exfalso
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let u : E := ‖z‖⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
        inv_mul_cancel₀ hz_pos.ne']
    have hu_orth : ⟪w, u⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hz_orth, mul_zero]
    let γ : ℝ → E := fun θ ↦ Real.cos θ • w + Real.sin θ • u
    have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
      have hsq : ‖γ θ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hw, hu_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, hu_orth, mul_zero, mul_zero, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (γ θ)]
    have hγ_zero : γ 0 = w := by simp [γ]
    have hγ_deriv : HasDerivAt γ u (0 : ℝ) := by
      have h1 := (Real.hasDerivAt_cos (0 : ℝ)).smul_const w
      have h2 := (Real.hasDerivAt_sin (0 : ℝ)).smul_const u
      simpa [γ, Pi.add_def] using h1.add h2
    have hfg_comp : f ∘ γ = g ∘ γ :=
      funext fun θ ↦ heq (γ θ) (hγ_norm θ)
    have hdf : HasDerivAt (f ∘ γ) ⟪gradient f w, u⟫_ℝ (0 : ℝ) := by
      have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f w)) (γ 0) := by
        rw [hγ_zero]; exact hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
      exact (hf'.comp_hasDerivAt (0 : ℝ) hγ_deriv).congr_deriv InnerProductSpace.toDual_apply_apply
    have hdg : HasDerivAt (g ∘ γ) ⟪gradient g w, u⟫_ℝ (0 : ℝ) := by
      have hg' : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g w)) (γ 0) := by
        rw [hγ_zero]; exact hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt
      exact (hg'.comp_hasDerivAt (0 : ℝ) hγ_deriv).congr_deriv InnerProductSpace.toDual_apply_apply
    have hinner_eq : ⟪gradient f w, u⟫_ℝ = ⟪gradient g w, u⟫_ℝ :=
      hdf.unique (hfg_comp.symm ▸ hdg)
    have hdiff_orth : ⟪gradient f w - gradient g w, z⟫_ℝ = 0 := by
      have h1 : ⟪gradient f w - gradient g w, u⟫_ℝ = 0 := by
        rw [inner_sub_left, hinner_eq, sub_self]
      rw [real_inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hz_pos.ne')
    have hz_sq : ‖z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪z, z⟫_ℝ
          = ⟪gradient f w - gradient g w, z⟫_ℝ -
              (⟪w, gradient f w⟫_ℝ - ⟪w, gradient g w⟫_ℝ) * ⟪w, z⟫_ℝ := by
              simp only [z, sphereProj_apply, inner_sub_left, real_inner_smul_left]
              ring
        _ = 0 := by rw [hdiff_orth, hz_orth, mul_zero, sub_zero]
    exact hz_pos.ne' (sq_eq_zero_iff.mp hz_sq)

/-- On the unit sphere `‖w‖ = 1`, the tangential spherical gradients of `singleNeuronLoss` and
`dualSphereLoss` coincide identically whenever both losses are differentiable at `w`. -/
theorem sphereProj_gradient_singleNeuronLoss_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {σ σ_star : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ_star : MemLp σ_star 2 (gaussianReal 0 1))
    {v : Fin k → E} (hv : ∀ j : Fin k, ‖v j‖ = 1) (C : ℝ) {w : E} (hw : ‖w‖ = 1)
    (hdiff₁ : DifferentiableAt ℝ (singleNeuronLoss σ σ_star v C) w)
    (hdiff₂ : DifferentiableAt ℝ (dualSphereLoss σ σ_star v C) w) :
    sphereProj w (gradient (singleNeuronLoss σ σ_star v C) w) =
      sphereProj w (gradient (dualSphereLoss σ σ_star v C) w) :=
  sphereProj_gradient_eq_of_eq_on_sphere
    (fun _ hx ↦ singleNeuronLoss_eq_dualSphereLoss hσ hσ_star hv C hx) hw hdiff₁ hdiff₂

/-- Equivalence of spherical fixed points for `singleNeuronLoss` and `dualSphereLoss` whenever
both losses are differentiable at `w`. -/
theorem isSphericalFixedPoint_singleNeuronLoss_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {σ σ_star : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ_star : MemLp σ_star 2 (gaussianReal 0 1))
    {v : Fin k → E} (hv : ∀ j : Fin k, ‖v j‖ = 1) (C : ℝ) {w : E}
    (hdiff₁ : ‖w‖ = 1 → DifferentiableAt ℝ (singleNeuronLoss σ σ_star v C) w)
    (hdiff₂ : ‖w‖ = 1 → DifferentiableAt ℝ (dualSphereLoss σ σ_star v C) w) :
    IsSphericalFixedPoint (singleNeuronLoss σ σ_star v C) w ↔
      IsSphericalFixedPoint (dualSphereLoss σ σ_star v C) w := by
  constructor <;> rintro ⟨hw, hgrad⟩ <;> refine ⟨hw, ?_⟩
  · rwa [← sphereProj_gradient_singleNeuronLoss_eq hσ hσ_star hv C hw (hdiff₁ hw) (hdiff₂ hw)]
  · rwa [sphereProj_gradient_singleNeuronLoss_eq hσ hσ_star hv C hw (hdiff₁ hw) (hdiff₂ hw)]

/-- Equivalence of spherical gradient flows for `singleNeuronLoss` and `dualSphereLoss` along
any unit-norm trajectory where both losses are differentiable. -/
theorem isSphericalGradientFlow_singleNeuronLoss_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {σ σ_star : ℝ → ℝ}
    (hσ : MemLp σ 2 (gaussianReal 0 1)) (hσ_star : MemLp σ_star 2 (gaussianReal 0 1))
    {v : Fin k → E} (hv : ∀ j : Fin k, ‖v j‖ = 1) (C : ℝ) {w₀ : E} {w : ℝ → E}
    (hnorm : ∀ t ≥ (0 : ℝ), ‖w t‖ = 1)
    (hdiff₁ : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ (singleNeuronLoss σ σ_star v C) (w t))
    (hdiff₂ : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ (dualSphereLoss σ σ_star v C) (w t)) :
    IsSphericalGradientFlow (singleNeuronLoss σ σ_star v C) w₀ w ↔
      IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w := by
  constructor <;> rintro ⟨h0, hode⟩ <;> refine ⟨h0, fun t ht ↦ ?_⟩
  · simpa only [sphereProj_gradient_singleNeuronLoss_eq hσ hσ_star hv C (hnorm t ht)
      (hdiff₁ t ht) (hdiff₂ t ht)] using hode t ht
  · simpa only [← sphereProj_gradient_singleNeuronLoss_eq hσ hσ_star hv C (hnorm t ht)
      (hdiff₁ t ht) (hdiff₂ t ht)] using hode t ht

/-- Unit-norm invariance along spherical gradient flow: if `‖w₀‖ = 1` and `t ↦ gradient L (w t)`
is continuous on `Set.Ici 0`, then `‖w t‖ = 1` for all `t ≥ 0`. -/
theorem norm_eq_one_of_isSphericalGradientFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {w₀ : E} {w : ℝ → E}
    (hflow : IsSphericalGradientFlow L w₀ w) (hw₀ : ‖w₀‖ = 1)
    (hcont_grad : ContinuousOn (fun t ↦ gradient L (w t)) (Set.Ici 0)) :
    ∀ t ≥ (0 : ℝ), ‖w t‖ = 1 := by
  have hcont_w : ContinuousOn w (Set.Ici 0) :=
    fun t ht ↦ (hflow.2 t ht).continuousWithinAt
  let f : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2 - 1
  have hf_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt f (2 * ⟪w t, gradient L (w t)⟫_ℝ * f t) (Set.Ici 0) t := by
    intro t ht
    have hw_deriv := hflow.2 t ht
    have hinner : HasDerivWithinAt (fun s ↦ ⟪w s, w s⟫_ℝ - 1)
        (⟪w t, -(sphereProj (w t) (gradient L (w t)))⟫_ℝ +
          ⟪-(sphereProj (w t) (gradient L (w t))), w t⟫_ℝ) (Set.Ici 0) t :=
      (hw_deriv.inner (𝕜 := ℝ) hw_deriv).sub_const 1
    have hfeq : f = fun s ↦ ⟪w s, w s⟫_ℝ - 1 := by
      ext s
      simp [f]
    rw [hfeq]
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (-(sphereProj (w t) (gradient L (w t)))) (w t),
      inner_neg_left, sphereProj_apply, inner_sub_left, real_inner_smul_left,
      real_inner_comm (gradient L (w t)) (w t)]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have hf_zero : ∀ t ≥ (0 : ℝ), f t = 0 := by
    intro T hT
    by_cases hT0 : T = 0
    · subst hT0; simp [f, hflow.1, hw₀]
    have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hcont_a : ContinuousOn (fun t ↦ 2 * ⟪w t, gradient L (w t)⟫_ℝ) (Set.Icc 0 T) :=
      continuousOn_const.mul ((hcont_w.mono Set.Icc_subset_Ici_self).inner
        (hcont_grad.mono Set.Icc_subset_Ici_self))
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_a
    let M : ℝ := max M₀ 0 + 1
    have hM_bound : ∀ t ∈ Set.Icc 0 T, |2 * ⟪w t, gradient L (w t)⟫_ℝ| ≤ M := by
      intro t ht
      have h1 := hM₀ t ht
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_trans (le_max_left M₀ 0) (by linarith))
    have hpos_part : ∀ t ∈ Set.Icc 0 T, f t ≤ 0 := by
      intro t₁ ht₁
      by_contra hgt0
      push Not at hgt0
      let zeroSet : Set ℝ := {t ∈ Set.Icc 0 t₁ | f t ≤ 0}
      have h0_mem : (0 : ℝ) ∈ zeroSet := ⟨⟨le_rfl, ht₁.1⟩, by simp [f, hflow.1, hw₀]⟩
      have hzero_ne : zeroSet.Nonempty := ⟨0, h0_mem⟩
      have hzero_bdd : BddAbove zeroSet := ⟨t₁, fun t ht ↦ ht.1.2⟩
      let t₀ : ℝ := sSup zeroSet
      have ht₀_mem : t₀ ∈ Set.Icc 0 t₁ :=
        ⟨le_csSup hzero_bdd h0_mem, csSup_le hzero_ne fun t ht ↦ ht.1.2⟩
      have hzero_closed : IsClosed zeroSet :=
        isClosed_Icc.isClosed_le ((hcont_w.mono Set.Icc_subset_Ici_self).norm.pow 2 |>.sub
          continuousOn_const) continuousOn_const
      have ht₀_le0 : f t₀ ≤ 0 := (hzero_closed.csSup_mem hzero_ne hzero_bdd).2
      have ht₀_lt : t₀ < t₁ := by
        rcases lt_or_eq_of_le ht₀_mem.2 with hlt | heq
        · exact hlt
        · rw [heq] at ht₀_le0
          linarith
      have hf_pos_on : ∀ t ∈ Set.Ioo t₀ t₁, 0 ≤ f t := by
        intro t ht
        by_contra hle
        have hmem : t ∈ zeroSet := ⟨⟨ht₀_mem.1.trans ht.1.le, ht.2.le⟩, (not_le.mp hle).le⟩
        exact not_lt.mpr (le_csSup hzero_bdd hmem) ht.1
      let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * f t
      have hsub_ici₁ : Set.Icc t₀ t₁ ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ ht₀_mem.1.trans hx.1
      have hf_cont₁ : ContinuousOn f (Set.Icc t₀ t₁) :=
        ((hcont_w.mono hsub_ici₁).norm.pow 2).sub continuousOn_const
      have hg₁_cont : ContinuousOn g₁ (Set.Icc t₀ t₁) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont₁
      have hg₁_anti : AntitoneOn g₁ (Set.Icc t₀ t₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hg₁_cont ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have ht_ici : t ∈ Set.Ici (0 : ℝ) := ht₀_mem.1.trans ht.1.le
          have hexp_d : HasDerivAt (fun s ↦ Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t :=
            (((hasDerivAt_const t (-M)).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
          have hfd := (hf_deriv t ht_ici).hasDerivAt
            (Filter.mem_of_superset (Icc_mem_nhds (ht₀_mem.1.trans_lt ht.1) (ht.2.trans_le ht₁.2))
              Set.Icc_subset_Ici_self)
          exact (hexp_d.mul hfd).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_ici : t ∈ Set.Ici (0 : ℝ) := ht₀_mem.1.trans ht.1.le
          have hexp_d : HasDerivAt (fun s ↦ Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t :=
            (((hasDerivAt_const t (-M)).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
          have hfd := (hf_deriv t ht_ici).hasDerivAt
            (Filter.mem_of_superset (Icc_mem_nhds (ht₀_mem.1.trans_lt ht.1) (ht.2.trans_le ht₁.2))
              Set.Icc_subset_Ici_self)
          rw [show g₁ = (fun s ↦ Real.exp (-M * s)) * f from rfl, (hexp_d.mul hfd).deriv]
          have habs := abs_le.mp (hM_bound t ⟨ht₀_mem.1.trans ht.1.le, ht.2.le.trans ht₁.2⟩)
          have hft : 0 ≤ f t := hf_pos_on t ht
          have hprod : (2 * ⟪w t, gradient L (w t)⟫_ℝ - M) * f t ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr habs.2) hft
          have hrew : Real.exp (-M * t) * (-M) * f t +
              Real.exp (-M * t) * (2 * ⟪w t, gradient L (w t)⟫_ℝ * f t) =
              Real.exp (-M * t) * ((2 * ⟪w t, gradient L (w t)⟫_ℝ - M) * f t) := by ring
          rw [hrew]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hprod
      have hle_end : g₁ t₁ ≤ g₁ t₀ :=
        hg₁_anti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
      have hg₁_t₀ : g₁ t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ht₀_le0
      have hg₁_t₁ : 0 < g₁ t₁ := mul_pos (Real.exp_pos _) hgt0
      linarith
    have hneg_part : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t := by
      intro t₁ ht₁
      by_contra hlt0
      push Not at hlt0
      let nonnegSet : Set ℝ := {t ∈ Set.Icc 0 t₁ | 0 ≤ f t}
      have h0_mem : (0 : ℝ) ∈ nonnegSet := ⟨⟨le_rfl, ht₁.1⟩, by simp [f, hflow.1, hw₀]⟩
      have hnn_ne : nonnegSet.Nonempty := ⟨0, h0_mem⟩
      have hnn_bdd : BddAbove nonnegSet := ⟨t₁, fun t ht ↦ ht.1.2⟩
      let t₀ : ℝ := sSup nonnegSet
      have ht₀_mem : t₀ ∈ Set.Icc 0 t₁ :=
        ⟨le_csSup hnn_bdd h0_mem, csSup_le hnn_ne fun t ht ↦ ht.1.2⟩
      have hnn_closed : IsClosed nonnegSet :=
        isClosed_Icc.isClosed_le continuousOn_const
          ((hcont_w.mono Set.Icc_subset_Ici_self).norm.pow 2 |>.sub continuousOn_const)
      have ht₀_ge0 : 0 ≤ f t₀ := (hnn_closed.csSup_mem hnn_ne hnn_bdd).2
      have ht₀_lt : t₀ < t₁ := by
        rcases lt_or_eq_of_le ht₀_mem.2 with hlt | heq
        · exact hlt
        · rw [heq] at ht₀_ge0
          linarith
      have hf_neg_on : ∀ t ∈ Set.Ioo t₀ t₁, f t ≤ 0 := by
        intro t ht
        by_contra hgt
        have hmem : t ∈ nonnegSet := ⟨⟨ht₀_mem.1.trans ht.1.le, ht.2.le⟩, (not_le.mp hgt).le⟩
        exact not_lt.mpr (le_csSup hnn_bdd hmem) ht.1
      let g₂ : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * f t
      have hsub_ici₂ : Set.Icc t₀ t₁ ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ ht₀_mem.1.trans hx.1
      have hf_cont₂ : ContinuousOn f (Set.Icc t₀ t₁) :=
        ((hcont_w.mono hsub_ici₂).norm.pow 2).sub continuousOn_const
      have hg₂_cont : ContinuousOn g₂ (Set.Icc t₀ t₁) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont₂
      have hg₂_mono : MonotoneOn g₂ (Set.Icc t₀ t₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) hg₂_cont ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have ht_ici : t ∈ Set.Ici (0 : ℝ) := ht₀_mem.1.trans ht.1.le
          have hexp_d : HasDerivAt (fun s ↦ Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t :=
            (((hasDerivAt_const t (-M)).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
          have hfd := (hf_deriv t ht_ici).hasDerivAt
            (Filter.mem_of_superset (Icc_mem_nhds (ht₀_mem.1.trans_lt ht.1) (ht.2.trans_le ht₁.2))
              Set.Icc_subset_Ici_self)
          exact (hexp_d.mul hfd).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_ici : t ∈ Set.Ici (0 : ℝ) := ht₀_mem.1.trans ht.1.le
          have hexp_d : HasDerivAt (fun s ↦ Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t :=
            (((hasDerivAt_const t (-M)).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
          have hfd := (hf_deriv t ht_ici).hasDerivAt
            (Filter.mem_of_superset (Icc_mem_nhds (ht₀_mem.1.trans_lt ht.1) (ht.2.trans_le ht₁.2))
              Set.Icc_subset_Ici_self)
          rw [show g₂ = (fun s ↦ Real.exp (-M * s)) * f from rfl, (hexp_d.mul hfd).deriv]
          have habs := abs_le.mp (hM_bound t ⟨ht₀_mem.1.trans ht.1.le, ht.2.le.trans ht₁.2⟩)
          have hft : f t ≤ 0 := hf_neg_on t ht
          have hprod : 0 ≤ (2 * ⟪w t, gradient L (w t)⟫_ℝ - M) * f t :=
            mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr habs.2) hft
          have hrew : Real.exp (-M * t) * (-M) * f t +
              Real.exp (-M * t) * (2 * ⟪w t, gradient L (w t)⟫_ℝ * f t) =
              Real.exp (-M * t) * ((2 * ⟪w t, gradient L (w t)⟫_ℝ - M) * f t) := by ring
          rw [hrew]
          exact mul_nonneg (Real.exp_pos _).le hprod
      have hge_end : g₂ t₀ ≤ g₂ t₁ :=
        hg₂_mono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
      have hg₂_t₀ : 0 ≤ g₂ t₀ := mul_nonneg (Real.exp_pos _).le ht₀_ge0
      have hg₂_t₁ : g₂ t₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hlt0
      linarith
    exact le_antisymm (hpos_part T ⟨hT, le_rfl⟩) (hneg_part T ⟨hT, le_rfl⟩)
  intro t ht
  have hsq : ‖w t‖ ^ 2 = 1 := sub_eq_zero.mp (hf_zero t ht)
  nlinarith [norm_nonneg (w t)]

/-- **Lemma (`lem:projection` / `lem:projection-app`)**: if $w(t)$ solves the spherical gradient
flow of $L_{\mathrm{dual}}(w) = L_0(V^T w)$, then $u(t) = V^T w(t)$ solves
$\frac{d}{dt} u = -(A - u u^T) \nabla L_0(u)$ with $u(0) = V^T w_0$. -/
theorem lem_projection {d k : ℕ} {σ σ_star : ℝ → ℝ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (C : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin d)} {w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w)
    (hdiff : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      (WithLp.toLp 2 (projVec v (w t)))) :
    IsProjectedLossODE (Matrix.gram ℝ v)
      (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      (projVec v w₀) (fun t ↦ projVec v (w t)) := by
  let L₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ dualLoss σ σ_star k C x.ofLp
  refine ⟨by simp [hflow.1], fun t ht ↦ ?_⟩
  have hw := hflow.2 t ht
  have hcoord : ∀ j : Fin k,
      HasDerivWithinAt (fun s ↦ projVec v (w s) j)
        ((-(Matrix.gram ℝ v *ᵥ
            (gradient L₀ (WithLp.toLp 2 (projVec v (w t)))).ofLp -
          (dotProduct (projVec v (w t))
            (gradient L₀ (WithLp.toLp 2 (projVec v (w t)))).ofLp) •
            projVec v (w t))) j)
        (Set.Ici 0) t := by
    intro j
    have hd : HasDerivWithinAt (fun s ↦ ⟪v j, w s⟫_ℝ)
        ⟪v j, -(sphereProj (w t) (gradient (dualSphereLoss σ σ_star v C) (w t)))⟫_ℝ
        (Set.Ici 0) t :=
      (innerSL ℝ (v j)).hasFDerivAt.comp_hasDerivWithinAt t hw
    refine hd.congr_deriv ?_
    rw [gradient_dualSphereLoss_eq_indexMatrix_mulVec (hdiff t ht),
      inner_neg_right, sphereProj_apply, inner_sub_right, real_inner_smul_right]
    let g := (gradient L₀ (WithLp.toLp 2 (projVec v (w t)))).ofLp
    have h1 : ⟪v j, WithLp.toLp 2 ((indexMatrix v) *ᵥ g)⟫_ℝ = ((Matrix.gram ℝ v) *ᵥ g) j := by
      rw [← indexMatrix_transpose_mul_self, ← Matrix.mulVec_mulVec,
        indexMatrix_transpose_mulVec, projVec_apply]
    have h2 : ⟪w t, WithLp.toLp 2 ((indexMatrix v) *ᵥ g)⟫_ℝ =
        dotProduct (projVec v (w t)) g := by
      rw [indexMatrix_mulVec, inner_sum]
      simp only [real_inner_smul_right, dotProduct, projVec_apply, real_inner_comm (w t), mul_comm]
    rw [h1, h2]
    simp [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g]
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    (hasFDerivWithinAt_pi.mpr fun j ↦ (hcoord j).hasFDerivWithinAt)

private lemma summable_finset_sum_nat {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Summable (f i)) :
    Summable fun r : ℕ ↦ ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma corrForce_eq_mulVec_sub {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ)
    (p_star : ℕ) (hp1 : 1 ≤ p_star) (hdiag : ∀ j : Fin k, A j j = 1) (u : Fin k → ℝ)
    (hsummable : ∀ j' : Fin k,
      Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1)) :
    corrForce A c p_star u =
      -(A *ᵥ (fun j' ↦ -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          u j' ^ (r + p_star - 1))) -
        (dotProduct u (fun j' ↦ -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          u j' ^ (r + p_star - 1)))) • u) := by
  ext j
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    corrForce_apply]
  have h_erase : Summable fun r : ℕ ↦
      ∑ j' ∈ Finset.univ.erase j,
        A j j' * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1)) :=
    summable_finset_sum_nat (Finset.univ.erase j) _ fun j' _ ↦ (hsummable j').mul_left (A j j')
  have hsum1_summable : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u j ^ (r + p_star - 1) +
          ∑ j' ∈ Finset.univ.erase j, A j j' * u j' ^ (r + p_star - 1)) := by
    refine ((hsummable j).add h_erase).congr fun r ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ by ring
  have h_univ : Summable fun r : ℕ ↦
      ∑ j' : Fin k,
        (u j * u j') * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1)) :=
    summable_finset_sum_nat Finset.univ _ fun j' _ ↦ (hsummable j').mul_left (u j * u j')
  have hsum2_summable : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u j * ∑ j' : Fin k, u j' ^ (r + p_star)) := by
    refine h_univ.congr fun r ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hpow_succ : u j' * u j' ^ (r + p_star - 1) = u j' ^ (r + p_star) := by
      have hsub : r + p_star - 1 + 1 = r + p_star := by omega
      conv_rhs => rw [← hsub, pow_succ']
    calc u j * u j' * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1))
        = c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
            (u j * (u j' * u j' ^ (r + p_star - 1))) := by ring
      _ = _ := by rw [hpow_succ]
  have hsum1 : ∑ j' : Fin k, A j j' *
      -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1)) =
      -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u j ^ (r + p_star - 1) +
          ∑ j' ∈ Finset.univ.erase j, A j j' * u j' ^ (r + p_star - 1))) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun j' _ ↦ (hsummable j').mul_left _)]
    congr 1
    refine tsum_congr fun r ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j' _ ↦ by ring
  have hsum2 : ∑ j' : Fin k, u j' *
      -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1)) =
      -(∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        ∑ j' : Fin k, u j' ^ (r + p_star)) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun j' _ ↦ (hsummable j').mul_left _)]
    congr 1
    refine tsum_congr fun r ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hpow_succ : u j' * u j' ^ (r + p_star - 1) = u j' ^ (r + p_star) := by
      have hsub : r + p_star - 1 + 1 = r + p_star := by omega
      conv_rhs => rw [← hsub, pow_succ']
    calc u j' * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j' ^ (r + p_star - 1))
        = c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (u j' * u j' ^ (r + p_star - 1)) := by ring
      _ = _ := by rw [hpow_succ]
  rw [hsum1, hsum2]
  have hneg_simp : ∀ a b d : ℝ, -(-a - (-b) * d) = a + -(d * b) := fun a b d ↦ by ring
  rw [hneg_simp, ← tsum_mul_left, ← tsum_neg]
  have hsum2_eq : (∑' r : ℕ, -(u j * (c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      ∑ j' : Fin k, u j' ^ (r + p_star)))) =
      ∑' r : ℕ, -(c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u j * ∑ j' : Fin k, u j' ^ (r + p_star))) :=
    tsum_congr fun r ↦ by ring
  rw [hsum2_eq, ← hsum1_summable.tsum_add hsum2_summable.neg]
  refine tsum_congr fun r ↦ ?_
  ring

/-- Coordinatewise Hermite series ODE (`eq:ODE`) for unit index vectors, deduced from
`lem_projection` and `gradient_dualLoss_apply`. -/
theorem isProjectedCorrODE_of_isSphericalGradientFlow {d k : ℕ} {σ σ_star : ℝ → ℝ}
    {p_star : ℕ} {lam_max : ℝ} (hlam : 0 < lam_max) (hp : HasInformationExponent σ_star p_star)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (hv : ∀ j : Fin k, ‖v j‖ = 1) (C : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin d)} {w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w)
    (hu_bound : ∀ t ≥ (0 : ℝ), ∀ j : Fin k, |projVec v (w t) j| < Real.sqrt lam_max) :
    IsProjectedCorrODE (Matrix.gram ℝ v) (corrCoeff σ σ_star) p_star
      (projVec v w₀) (fun t ↦ projVec v (w t)) := by
  let L₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ dualLoss σ σ_star k C x.ofLp
  have hdiff : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ L₀ (WithLp.toLp 2 (projVec v (w t))) :=
    fun t ht ↦ (hasGradientAt_dualLoss hlam hp hconv k C (hu_bound t ht)).differentiableAt
  have hproj := lem_projection C hflow hdiff
  refine ⟨hproj.1, fun t ht ↦ ?_⟩
  refine (hproj.2 t ht).congr_deriv ?_
  have hg : (gradient L₀ (WithLp.toLp 2 (projVec v (w t)))).ofLp =
      fun j' : Fin k ↦
        -(∑' r : ℕ, corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          projVec v (w t) j' ^ (r + p_star - 1)) := by
    ext j'
    exact gradient_dualLoss_apply hlam hp hconv k C (hu_bound t ht) j'
  have hsummable_j' : ∀ j' : Fin k,
      Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        projVec v (w t) j' ^ (r + p_star - 1) := by
    intro j'
    have hfull := summable_deriv_of_assumpSeriesConvergence hlam hp hconv
    have hfull_u : Summable fun p : ℕ ↦
        normHermiteCoeff σ p * normHermiteCoeff σ_star p * (p : ℝ) *
          projVec v (w t) j' ^ (p - 1) := by
      refine Summable.of_norm_bounded hfull fun p ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hu_bound t ht j').le (p - 1)) (abs_nonneg _)
    refine (hfull_u.comp_injective (add_left_injective p_star)).congr fun r ↦ ?_
    simp [corrCoeff_apply]
  have hdiag : ∀ j : Fin k, Matrix.gram ℝ v j j = 1 := fun j ↦ by
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hv j, one_pow]
  rw [hg, ← corrForce_eq_mulVec_sub (Matrix.gram ℝ v) (corrCoeff σ σ_star) p_star hp.1 hdiag
    (projVec v (w t)) hsummable_j']

end GradientAndProjection

/-! ### Ellipsoidal Domain Image $V^T(\mathbb{S}^{d-1}) = D$ -/

section EllipsoidalDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Appendix A ("Derivation of the Boundary")**: for any invertible Gram matrix $A = V^T V$
and any vector $w$ with $\|w\| \le 1$, the projection $u = V^T w$ lies in the ellipsoidal ball
$D = \{u : u^T A^{-1} u \le 1\}$. -/
theorem projVec_mem_ellipsoidDomain {k : ℕ} {v : Fin k → E}
    (hdet : IsUnit (Matrix.gram ℝ v).det) {w : E} (hw : ‖w‖ ≤ 1) :
    projVec v w ∈ ellipsoidDomain (Matrix.gram ℝ v) := by
  rw [mem_ellipsoidDomain_iff]
  let A := Matrix.gram ℝ v
  let u := projVec v w
  let a := A⁻¹ *ᵥ u
  let vSpan : E := ∑ j : Fin k, a j • v j
  let vPerp : E := w - vSpan
  have hAa : A *ᵥ a = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have horth : ∀ j : Fin k, ⟪v j, vPerp⟫_ℝ = 0 := by
    intro j
    have hinner_span : ⟪v j, vSpan⟫_ℝ = (A *ᵥ a) j := by
      simp only [vSpan, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, A,
        Matrix.gram_apply, mul_comm]
    rw [inner_sub_right, hinner_span, hAa, sub_eq_zero]
    rfl
  have hpyth : ‖w‖ ^ 2 = ‖vSpan‖ ^ 2 + ‖vPerp‖ ^ 2 := by
    have hw_eq : w = vSpan + vPerp := by simp [vPerp]
    have horth_sv : ⟪vSpan, vPerp⟫_ℝ = 0 := by
      simp only [vSpan, sum_inner, real_inner_smul_left, horth, mul_zero, Finset.sum_const_zero]
    rw [hw_eq, norm_add_sq_real, horth_sv]
    ring
  have hspan_sq : ‖vSpan‖ ^ 2 = dotProduct u (A⁻¹ *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have h1 : (∑ i : Fin k, ⟪a i • v i, ∑ j : Fin k, a j • v j⟫_ℝ) =
        dotProduct a (A *ᵥ a) := by
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
        Matrix.mulVec, A, Matrix.gram_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hAa, dotProduct_comm]
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  nlinarith [sq_nonneg ‖vPerp‖]

/-- **Appendix A ("Derivation of the Boundary", surjectivity onto $D$)**: when $\dim E > k$ and
$A = V^T V$ is invertible, every $u \in D$ is realized as $u = V^T w$ for some unit vector
$w \in E$ (`‖w‖ = 1`). -/
theorem exists_unit_projVec_eq_of_mem_ellipsoidDomain [FiniteDimensional ℝ E] {k : ℕ}
    {v : Fin k → E} (hdim : k < Module.finrank ℝ E) (hdet : IsUnit (Matrix.gram ℝ v).det)
    {u : Fin k → ℝ} (hu : u ∈ ellipsoidDomain (Matrix.gram ℝ v)) :
    ∃ w : E, ‖w‖ = 1 ∧ projVec v w = u := by
  let A := Matrix.gram ℝ v
  let a := A⁻¹ *ᵥ u
  let vSpan : E := ∑ j : Fin k, a j • v j
  have hAa : A *ᵥ a = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hspan_sq : ‖vSpan‖ ^ 2 = dotProduct u (A⁻¹ *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have h1 : (∑ i : Fin k, ⟪a i • v i, ∑ j : Fin k, a j • v j⟫_ℝ) =
        dotProduct a (A *ᵥ a) := by
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
        Matrix.mulVec, A, Matrix.gram_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hAa, dotProduct_comm]
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hS_dim : Module.finrank ℝ S ≤ k := by
    calc Module.finrank ℝ S ≤ Fintype.card (Fin k) := finrank_range_le_card v
      _ = k := Fintype.card_fin k
  have hOrth_pos : 0 < Module.finrank ℝ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    omega
  have : Nontrivial Sᗮ := Module.finrank_pos_iff.mp hOrth_pos
  obtain ⟨⟨e₀, he₀_mem⟩, he₀_ne_sub⟩ := exists_ne (0 : Sᗮ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ he₀_ne_sub (Subtype.ext h0)
  let e : E := ‖e₀‖⁻¹ • e₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr he₀_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
  have he_orth : ∀ j : Fin k, ⟪v j, e⟫_ℝ = 0 := by
    intro j
    have hmem : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have horth0 : ⟪v j, e₀⟫_ℝ = 0 := S.inner_right_of_mem_orthogonal hmem he₀_mem
    rw [real_inner_smul_right, horth0, mul_zero]
  have h1_sub : 0 ≤ 1 - ‖vSpan‖ ^ 2 := by
    rw [hspan_sq]
    linarith [mem_ellipsoidDomain_iff.mp hu]
  let w : E := vSpan + Real.sqrt (1 - ‖vSpan‖ ^ 2) • e
  refine ⟨w, ?_, ?_⟩
  · have horth_se : ⟪vSpan, Real.sqrt (1 - ‖vSpan‖ ^ 2) • e⟫_ℝ = 0 := by
      simp only [vSpan, sum_inner, real_inner_smul_left, real_inner_smul_right, he_orth,
        mul_zero, Finset.sum_const_zero]
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, horth_se, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one, Real.sq_sqrt h1_sub]
      ring
    nlinarith [norm_nonneg w]
  · ext j
    rw [projVec_apply, inner_add_right, real_inner_smul_right, he_orth j, mul_zero, add_zero]
    have hinner_span : ⟪v j, vSpan⟫_ℝ = (A *ᵥ a) j := by
      simp only [vSpan, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, A,
        Matrix.gram_apply, mul_comm]
    rw [hinner_span]
    exact congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mulVec]) j

end EllipsoidalDomain

/-! ### Equiangular Frame Gram Matrix and `lem:eigenvalue-equality` -/

section EquiangularAndEigenvalues

/-- **Appendix A ("Eigenvalue and Eigenvector analysis")**: decomposition
$A = \beta \mathbf{1}_k \mathbf{1}_k^T + (1 - \beta) I_k$ for an equiangular frame. -/
theorem equiangular_gram_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) :
    Matrix.gram ℝ v =
      β • Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)) + (1 - β) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, hequi.2.2.1 i, one_pow]
    simp only [↓reduceIte, mul_one]
    ring
  · simp [hij, hequi.2.2.2 i j hij]

/-- Action of an equiangular Gram matrix on the all-ones vector $\mathbf{1}_k$:
$A \mathbf{1}_k = (1 + \beta(k - 1)) \mathbf{1}_k$. -/
theorem equiangular_gram_mulVec_ones {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) :
    (Matrix.gram ℝ v) *ᵥ (fun _ : Fin k ↦ (1 : ℝ)) =
      (1 + β * ((k : ℝ) - 1)) • (fun _ : Fin k ↦ (1 : ℝ)) := by
  rw [equiangular_gram_eq hequi]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply]
  have h1 : (∑ j : Fin k, (1 - β) * if i = j then (1 : ℝ) else 0) = 1 - β := by
    have hrew : (fun j : Fin k ↦ (1 - β) * if i = j then (1 : ℝ) else 0) =
        fun j : Fin k ↦ if i = j then 1 - β else 0 := by
      ext j
      split_ifs <;> ring
    rw [hrew, Finset.sum_ite_eq]
    simp
  rw [h1]
  ring

/-- Action of an equiangular Gram matrix on $\mathrm{span}(\mathbf{1}_k)^\perp$:
if $\sum_{j=1}^k x_j = 0$, then $A x = (1 - \beta) x$. -/
theorem equiangular_gram_mulVec_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    {x : Fin k → ℝ} (hx : ∑ j : Fin k, x j = 0) :
    (Matrix.gram ℝ v) *ᵥ x = (1 - β) • x := by
  rw [equiangular_gram_eq hequi]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx,
    mul_zero, zero_add, Pi.smul_apply]
  have h1 : (∑ j : Fin k, (1 - β) * (if i = j then (1 : ℝ) else 0) * x j) = (1 - β) * x i := by
    have hrew : (fun j : Fin k ↦ (1 - β) * (if i = j then (1 : ℝ) else 0) * x j) =
        fun j : Fin k ↦ if i = j then (1 - β) * x j else 0 := by
      ext j
      split_ifs <;> ring
    rw [hrew, Finset.sum_ite_eq]
    simp
  rw [h1]

/-- Positive definiteness of the equiangular Gram matrix $A$ for $0 \le \beta < 1$. -/
theorem equiangular_gram_posDef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) (hβ1 : β < 1) :
    (Matrix.gram ℝ v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_gram ℝ v) fun x hx ↦ ?_
  rw [equiangular_gram_eq hequi]
  have hquad : dotProduct (star x)
      ((β • Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)) +
        (1 - β) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x) =
      β * (∑ j : Fin k, x j) ^ 2 + (1 - β) * ∑ j : Fin k, x j ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_one, add_mul, mul_add,
      Finset.sum_add_distrib]
    have hA : (∑ i : Fin k, x i * ∑ j : Fin k, β * x j) = β * (∑ j : Fin k, x j) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hB : (∑ i : Fin k, x i *
        ∑ j : Fin k, ((1 - β) * if i = j then (1 : ℝ) else 0) * x j) =
        (1 - β) * ∑ j : Fin k, x j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : (fun j : Fin k ↦ ((1 - β) * if i = j then (1 : ℝ) else 0) * x j) =
          fun j : Fin k ↦ if i = j then (1 - β) * x j else 0 := by
        ext j
        split_ifs <;> ring
      rw [hrew, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hA, hB]
  rw [hquad]
  have hsum_sq_pos : 0 < ∑ j : Fin k, x j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have h1 : 0 ≤ β * (∑ j : Fin k, x j) ^ 2 := mul_nonneg hequi.1 (sq_nonneg _)
  have h2 : 0 < (1 - β) * ∑ j : Fin k, x j ^ 2 := mul_pos (sub_pos.mpr hβ1) hsum_sq_pos
  linarith

/-- Invertibility (`IsUnit det`) of the equiangular Gram matrix $A$ for $0 \le \beta < 1$. -/
theorem equiangular_gram_isUnit_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hβ1 : β < 1) : IsUnit (Matrix.gram ℝ v).det :=
  isUnit_iff_ne_zero.mpr (equiangular_gram_posDef hequi hβ1).det_pos.ne'

/-- **Lemma (`lem:eigenvalue-equality`)**: for any $V \in \mathbb{R}^{d \times k}$, $V^T V$ and
$V V^T$ have the exact same nonzero eigenvalues, and every eigenvector $y$ of $V V^T$ with nonzero
eigenvalue $\mu$ has the form $y = V x$ where $x = \mu^{-1} V^T y$ is an eigenvector of $V^T V$
with eigenvalue $\mu$. -/
theorem lem_eigenvalue_equality {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    ((∃ x : Fin k → ℝ, x ≠ 0 ∧ (Vᵀ * V) *ᵥ x = μ • x) ↔
      (∃ y : Fin d → ℝ, y ≠ 0 ∧ (V * Vᵀ) *ᵥ y = μ • y)) ∧
    (∀ y : Fin d → ℝ, (V * Vᵀ) *ᵥ y = μ • y →
      ∃ x : Fin k → ℝ, y = V *ᵥ x ∧ (Vᵀ * V) *ᵥ x = μ • x) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx0, hxeig⟩
    refine ⟨V *ᵥ x, ?_, ?_⟩
    · intro hVx
      have h0 : (Vᵀ * V) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hVx, Matrix.mulVec_zero]
      rw [hxeig] at h0
      exact hx0 ((smul_eq_zero.mp h0).resolve_left hμ)
    · calc (V * Vᵀ) *ᵥ (V *ᵥ x) = ((V * Vᵀ) * V) *ᵥ x := Matrix.mulVec_mulVec _ _ _
        _ = (V * (Vᵀ * V)) *ᵥ x := by rw [Matrix.mul_assoc]
        _ = V *ᵥ ((Vᵀ * V) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = V *ᵥ (μ • x) := by rw [hxeig]
        _ = μ • (V *ᵥ x) := Matrix.mulVec_smul V μ x
  · rintro ⟨y, hy0, hyeig⟩
    refine ⟨Vᵀ *ᵥ y, ?_, ?_⟩
    · intro hVty
      have h0 : (V * Vᵀ) *ᵥ y = 0 := by rw [← Matrix.mulVec_mulVec, hVty, Matrix.mulVec_zero]
      rw [hyeig] at h0
      exact hy0 ((smul_eq_zero.mp h0).resolve_left hμ)
    · calc (Vᵀ * V) *ᵥ (Vᵀ *ᵥ y) = ((Vᵀ * V) * Vᵀ) *ᵥ y := Matrix.mulVec_mulVec _ _ _
        _ = (Vᵀ * (V * Vᵀ)) *ᵥ y := by rw [Matrix.mul_assoc]
        _ = Vᵀ *ᵥ ((V * Vᵀ) *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Vᵀ *ᵥ (μ • y) := by rw [hyeig]
        _ = μ • (Vᵀ *ᵥ y) := Matrix.mulVec_smul Vᵀ μ y
  · intro y hyeig
    refine ⟨μ⁻¹ • (Vᵀ *ᵥ y), ?_, ?_⟩
    · calc y = μ⁻¹ • (μ • y) := (inv_smul_smul₀ hμ y).symm
        _ = μ⁻¹ • ((V * Vᵀ) *ᵥ y) := by rw [hyeig]
        _ = μ⁻¹ • (V *ᵥ (Vᵀ *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
        _ = V *ᵥ (μ⁻¹ • (Vᵀ *ᵥ y)) := (Matrix.mulVec_smul V μ⁻¹ (Vᵀ *ᵥ y)).symm
    · calc (Vᵀ * V) *ᵥ (μ⁻¹ • (Vᵀ *ᵥ y)) = μ⁻¹ • ((Vᵀ * V) *ᵥ (Vᵀ *ᵥ y)) :=
            Matrix.mulVec_smul _ _ _
        _ = μ⁻¹ • (((Vᵀ * V) * Vᵀ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = μ⁻¹ • ((Vᵀ * (V * Vᵀ)) *ᵥ y) := by rw [Matrix.mul_assoc]
        _ = μ⁻¹ • (Vᵀ *ᵥ ((V * Vᵀ) *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
        _ = μ⁻¹ • (Vᵀ *ᵥ (μ • y)) := by rw [hyeig]
        _ = μ • (μ⁻¹ • (Vᵀ *ᵥ y)) := by
            rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm]

end EquiangularAndEigenvalues

/-! ### Positive Quadrant Invariance (`eq:dot-prods-nonnneg`) -/

section PositiveQuadrant

open scoped Topology

/-- **Appendix B preamble ("Trajectories remain in the positive quadrant",
`eq:dot-prods-nonnneg`)**: if $u_j(0) > 0$ for all $j$, $c_p \ge 0$ for $p \ge p^* \ge 1$, and
$A_{jj'} \ge 0$, then $u_j(t) > 0$ for all $j \in [k]$ and $t \in [0, T]$. -/
theorem pos_quadrant_invariant {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {c : ℕ → ℝ}
    {p_star : ℕ} (hp1 : 1 ≤ p_star) (hc : ∀ p ≥ p_star, 0 ≤ c p)
    (hA : ∀ j j' : Fin k, 0 ≤ A j j')
    {R : ℝ} (hR : 0 < R)
    (hconv : Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star))
    {u₀ : Fin k → ℝ} (hu₀ : ∀ j : Fin k, 0 < u₀ j)
    {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {T : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin k, |u t j| ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin k, 0 < u t j := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, j₁, hj₁_le⟩ := hnot
  have hcont_u : ContinuousOn u (Set.Icc 0 T) :=
    fun t ht ↦ (hode.2 t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  let badSet : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | ∃ j : Fin k, u t j ≤ 0}
  have hbad_ne : badSet.Nonempty := ⟨t₁, ht₁, j₁, hj₁_le⟩
  have hbad_bdd : BddBelow badSet := ⟨0, fun t ht ↦ ht.1.1⟩
  let t_star : ℝ := sInf badSet
  have ht_star_mem : t_star ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨le_csInf hbad_ne (fun t ht ↦ ht.1.1),
      (csInf_le hbad_bdd ⟨ht₁, j₁, hj₁_le⟩).trans ht₁.2⟩
  have hbad_closed : IsClosed badSet := by
    have heq : badSet = ⋃ j : Fin k, {t ∈ Set.Icc (0 : ℝ) T | u t j ≤ 0} := by
      ext t
      simp [badSet]
    rw [heq]
    refine isClosed_iUnion_of_finite fun j ↦ ?_
    exact isClosed_Icc.isClosed_le ((continuous_apply j).comp_continuousOn hcont_u)
      continuousOn_const
  have ht_star_bad : t_star ∈ badSet := hbad_closed.csInf_mem hbad_ne hbad_bdd
  obtain ⟨_, j₀, hj₀_le⟩ := ht_star_bad
  have ht_star_pos : 0 < t_star := by
    by_contra hle0
    have h0 : t_star = 0 := le_antisymm (not_lt.mp hle0) ht_star_mem.1
    rw [h0, hode.1] at hj₀_le
    linarith [hu₀ j₀]
  have hnonneg_lt : ∀ s ∈ Set.Ico (0 : ℝ) t_star, ∀ j : Fin k, 0 ≤ u s j := by
    intro s hs j
    by_contra hneg
    have hmem : s ∈ badSet := ⟨⟨hs.1, hs.2.le.trans ht_star_mem.2⟩, j, (not_le.mp hneg).le⟩
    exact not_lt.mpr (csInf_le hbad_bdd hmem) hs.2
  have hnonneg_before : ∀ t ∈ Set.Icc (0 : ℝ) t_star, ∀ j : Fin k, 0 ≤ u t j := by
    intro t ht j
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hnonneg_lt t ⟨ht.1, hlt⟩ j
    · let seq : ℕ → ℝ := fun n ↦ t_star - t_star / (n + 2 : ℝ)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ico (0 : ℝ) t_star := by
        intro n
        have hden : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
        have hdiv_pos : 0 < t_star / (n + 2 : ℝ) := div_pos ht_star_pos (by positivity)
        have hdiv_lt : t_star / (n + 2 : ℝ) < t_star :=
          div_lt_self ht_star_pos hden
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝[Set.Icc 0 T] t_star) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ ⟨(hseq_mem n).1,
            (hseq_mem n).2.le.trans ht_star_mem.2⟩)
        have hdiv_lim : Filter.Tendsto (fun n : ℕ ↦ t_star / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        simpa [seq] using tendsto_const_nhds.sub hdiv_lim
      have hcont_j := ((continuous_apply j).comp_continuousOn hcont_u).continuousWithinAt
        ht_star_mem
      exact ge_of_tendsto' (hcont_j.tendsto.comp hseq_tendsto) fun n ↦
        hnonneg_lt (seq n) (hseq_mem n) j
  let M : ℝ := (k : ℝ) * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) + 1
  have hM_pos : 0 < M := by
    have htsum_nn : 0 ≤ ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) :=
      tsum_nonneg fun r ↦ mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
        (pow_nonneg hR.le _)
    positivity
  let C_maj : ℝ := (1 + ∑ j' ∈ Finset.univ.erase j₀, A j₀ j') * R⁻¹ + (k : ℝ) * R
  have hlower_deriv : ∀ t ∈ Set.Icc (0 : ℝ) t_star,
      -M * u t j₀ ≤ corrForce A c p_star (u t) j₀ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans ht_star_mem.2⟩
    have hu_nn : ∀ j', 0 ≤ u t j' := hnonneg_before t ht
    have hu_le_R : ∀ j', u t j' ≤ R := fun j' ↦ (abs_le.mp (hbound t ht_icc j')).2
    rw [corrForce_apply]
    have hsumm_lhs : Summable fun r : ℕ ↦
        -(c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) * ((k : ℝ) * u t j₀)) :=
      (hconv.mul_right ((k : ℝ) * u t j₀)).neg
    have hsumm_rhs : Summable fun r : ℕ ↦
        c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (u t j₀ ^ (r + p_star - 1) +
            (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
            u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)) := by
      refine Summable.of_norm_bounded (hconv.mul_right C_maj) fun r ↦ ?_
      have hterm_bound : ‖u t j₀ ^ (r + p_star - 1) +
          (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
          u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)‖ ≤
          C_maj * R ^ (r + p_star) := by
        have hpow_le : ∀ j', u t j' ^ (r + p_star - 1) ≤ R ^ (r + p_star - 1) :=
          fun j' ↦ pow_le_pow_left₀ (hu_nn j') (hu_le_R j') _
        have hpow_le2 : ∀ j', u t j' ^ (r + p_star) ≤ R ^ (r + p_star) :=
          fun j' ↦ pow_le_pow_left₀ (hu_nn j') (hu_le_R j') _
        have hR_rel : R ^ (r + p_star - 1) = R⁻¹ * R ^ (r + p_star) := by
          have hsub : r + p_star - 1 + 1 = r + p_star := by omega
          conv_rhs => rw [← hsub, pow_succ']
          field_simp [hR.ne']
        rw [Real.norm_eq_abs, abs_le]
        have h1 : 0 ≤ u t j₀ ^ (r + p_star - 1) +
            ∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1) :=
          add_nonneg (pow_nonneg (hu_nn j₀) _)
            (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hA j₀ j') (pow_nonneg (hu_nn j') _))
        have h2 : u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star) ≤
            (k : ℝ) * R * R ^ (r + p_star) := by
          have hsum_le : ∑ j' : Fin k, u t j' ^ (r + p_star) ≤ (k : ℝ) * R ^ (r + p_star) := by
            calc ∑ j' : Fin k, u t j' ^ (r + p_star)
                ≤ ∑ _ : Fin k, R ^ (r + p_star) := Finset.sum_le_sum fun j' _ ↦ hpow_le2 j'
              _ = (k : ℝ) * R ^ (r + p_star) := by simp
          calc u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)
              ≤ R * ((k : ℝ) * R ^ (r + p_star)) :=
                mul_le_mul (hu_le_R j₀) hsum_le
                  (Finset.sum_nonneg fun j' _ ↦ pow_nonneg (hu_nn j') _) hR.le
            _ = (k : ℝ) * R * R ^ (r + p_star) := by ring
        have h3 : u t j₀ ^ (r + p_star - 1) +
            ∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1) ≤
            (1 + (∑ j' ∈ Finset.univ.erase j₀, A j₀ j')) * R⁻¹ * R ^ (r + p_star) := by
          have hs_le : ∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1) ≤
              (∑ j' ∈ Finset.univ.erase j₀, A j₀ j') * R ^ (r + p_star - 1) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (hpow_le j') (hA j₀ j')
          calc u t j₀ ^ (r + p_star - 1) +
                ∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)
              ≤ R ^ (r + p_star - 1) +
                  (∑ j' ∈ Finset.univ.erase j₀, A j₀ j') * R ^ (r + p_star - 1) :=
                add_le_add (hpow_le j₀) hs_le
            _ = (1 + ∑ j' ∈ Finset.univ.erase j₀, A j₀ j') * R⁻¹ * R ^ (r + p_star) := by
                rw [hR_rel]; ring
        have hsub_nn : 0 ≤ u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star) :=
          mul_nonneg (hu_nn j₀) (Finset.sum_nonneg fun j' _ ↦ pow_nonneg (hu_nn j') _)
        have hcoeff_nn : 0 ≤ (1 + ∑ j' ∈ Finset.univ.erase j₀, A j₀ j') * R⁻¹ :=
          mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j' _ ↦ hA j₀ j'))
            (inv_nonneg.mpr hR.le)
        refine ⟨?_, ?_⟩
        · dsimp only [C_maj]
          nlinarith [pow_nonneg hR.le (r + p_star)]
        · dsimp only [C_maj]
          nlinarith [pow_nonneg hR.le (r + p_star)]
      rw [norm_mul, norm_mul]
      have hc_nn : 0 ≤ c (r + p_star) := hc _ (by omega)
      rw [Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
            ‖u t j₀ ^ (r + p_star - 1) +
              (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
              u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)‖
          ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (C_maj * R ^ (r + p_star)) :=
            mul_le_mul_of_nonneg_left hterm_bound (by positivity)
        _ = c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) * C_maj := by ring
    have htsum_le : (∑' r : ℕ, -(c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) *
          ((k : ℝ) * u t j₀))) ≤
        ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          (u t j₀ ^ (r + p_star - 1) +
            (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
            u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)) := by
      refine Summable.tsum_le_tsum (fun r ↦ ?_) hsumm_lhs hsumm_rhs
      have h1 : 0 ≤ u t j₀ ^ (r + p_star - 1) +
          ∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1) :=
        add_nonneg (pow_nonneg (hu_nn j₀) _)
          (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hA j₀ j') (pow_nonneg (hu_nn j') _))
      have h2 : ∑ j' : Fin k, u t j' ^ (r + p_star) ≤ (k : ℝ) * R ^ (r + p_star) := by
        calc ∑ j' : Fin k, u t j' ^ (r + p_star)
            ≤ ∑ _ : Fin k, R ^ (r + p_star) :=
              Finset.sum_le_sum fun j' _ ↦ pow_le_pow_left₀ (hu_nn j') (hu_le_R j') _
          _ = (k : ℝ) * R ^ (r + p_star) := by simp
      have hc_nn : 0 ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) :=
        mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _)
      have h3 : -(R ^ (r + p_star) * ((k : ℝ) * u t j₀)) ≤
          u t j₀ ^ (r + p_star - 1) +
            (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
            u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star) := by
        have := mul_le_mul_of_nonneg_left h2 (hu_nn j₀)
        linarith
      calc -(c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star) * ((k : ℝ) * u t j₀))
          = (c (r + p_star) * ((r + p_star : ℕ) : ℝ)) *
              (-(R ^ (r + p_star) * ((k : ℝ) * u t j₀))) := by ring
        _ ≤ (c (r + p_star) * ((r + p_star : ℕ) : ℝ)) *
              (u t j₀ ^ (r + p_star - 1) +
                (∑ j' ∈ Finset.univ.erase j₀, A j₀ j' * u t j' ^ (r + p_star - 1)) -
                u t j₀ * ∑ j' : Fin k, u t j' ^ (r + p_star)) :=
            mul_le_mul_of_nonneg_left h3 hc_nn
    rw [tsum_neg, tsum_mul_right] at htsum_le
    have hu0_nn : 0 ≤ u t j₀ := hu_nn j₀
    have hM_le : -M * u t j₀ ≤
        -((∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * R ^ (r + p_star)) *
          ((k : ℝ) * u t j₀)) := by
      dsimp only [M]
      nlinarith
    exact hM_le.trans htsum_le
  let g : ℝ → ℝ := fun t ↦ Real.exp (M * t) * u t j₀
  have hg_cont : ContinuousOn g (Set.Icc 0 t_star) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((continuous_apply j₀).comp_continuousOn hcont_u).mono
        (Set.Icc_subset_Icc_right ht_star_mem.2))
  let projJ₀ : (Fin k → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j₀
  have hg_mono : MonotoneOn g (Set.Icc 0 t_star) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (M * s)) (Real.exp (M * t) * M) t :=
        (((hasDerivAt_const t M).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
      have hud : HasDerivAt (fun s ↦ u s j₀) (corrForce A c p_star (u t) j₀) t :=
        (projJ₀.hasFDerivAt.comp_hasDerivWithinAt t (hode.2 t ht.1.le)).hasDerivAt
          (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) Set.Icc_subset_Ici_self)
      exact (hexp_d.mul hud).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (M * s)) (Real.exp (M * t) * M) t :=
        (((hasDerivAt_const t M).mul (hasDerivAt_id t)).exp).congr_deriv (by simp [mul_comm])
      have hud : HasDerivAt (fun s ↦ u s j₀) (corrForce A c p_star (u t) j₀) t :=
        (projJ₀.hasFDerivAt.comp_hasDerivWithinAt t (hode.2 t ht.1.le)).hasDerivAt
          (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) Set.Icc_subset_Ici_self)
      rw [show g = (fun s ↦ Real.exp (M * s)) * (fun s ↦ u s j₀) from rfl,
        (hexp_d.mul hud).deriv]
      have hld := hlower_deriv t ⟨ht.1.le, ht.2.le⟩
      have hrew : Real.exp (M * t) * M * u t j₀ +
          Real.exp (M * t) * corrForce A c p_star (u t) j₀ =
          Real.exp (M * t) * (M * u t j₀ + corrForce A c p_star (u t) j₀) := by ring
      rw [hrew]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h0_le : g 0 ≤ g t_star :=
    hg_mono ⟨le_rfl, ht_star_pos.le⟩ ⟨ht_star_pos.le, le_rfl⟩ ht_star_pos.le
  simp only [g, mul_zero, Real.exp_zero, one_mul, hode.1] at h0_le
  have hgt_pos : 0 < Real.exp (M * t_star) * u t_star j₀ := lt_of_lt_of_le (hu₀ j₀) h0_le
  have hu_pos : 0 < u t_star j₀ := pos_of_mul_pos_right hgt_pos (Real.exp_pos _).le
  linarith

end PositiveQuadrant

end Papers.arxiv_2411_08798
