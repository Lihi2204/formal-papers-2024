module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2409_19197.Conjugacy
public import Papers.arxiv_2409_19197.Variational

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Smoothness and $C^1$-Diffeomorphism Regularity of Nonautonomous Conjugacy

Differentiability, global $C^1$ regularity, and time-interval $C^1$-diffeomorphism theorems for
the half-line topological conjugacy maps `conjG` and `conjH` between the linear nonautonomous
system $\dot{x} = A(t) x$ and the perturbed system $\dot{y} = A(t) y + f(t, y)$ on $[0, \infty)$
over an arbitrary real Banach space `E`.

1. **Jacobian remainder operator and smoothness time cutoff**: definition of the operator-valued
   integrand `lambdaIntegrand`, the Bochner integral operator `lambdaOp`, and the extended-real
   smoothness cutoff `smoothCutoff`.
2. **Differentiation under the Green integral and global $C^1$ regularity**: Fréchet
   differentiability of `conjW` and `conjG` for all $t \ge 0$ via dominated differentiation under
   the improper integral on $(0, \infty)$, exact Jacobian identity $D G_t(\eta) = I - \Lambda(t,
   \eta)$, and global operator-norm continuity of $\Lambda(t, \cdot)$ yielding
   `ContDiff ℝ 1 (conjG A f P t)` for all $t \ge 0$.
3. **Norm bounds, invertibility, and $C^1$-diffeomorphism regularity**: explicit exponential norm
   bound on $\Lambda(t, \eta)$, contraction estimate $\lVert \Lambda(t, \eta) \rVert < 1$ on
   $0 \le t < \tilde{t}_c$, Banach-space invertibility of $D G_t(\eta)$, $C^1$ regularity of the
   inverse `conjH` via the global topological inverse `isTopConjHalfLine_conjH_conjG` and the
   Banach-space inverse function theorem
   (`OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`)—generalizing the
   finite-dimensional Plastock inversion argument to arbitrary real Banach spaces `E`—and bundled
   `C^1`-diffeomorphism `diffeomorphConjG` on $[0, \tilde{t}_c)$.

## Main declarations

- `Papers.arxiv_2409_19197.smoothCutoff`, `Papers.arxiv_2409_19197.smoothCutoff_def`,
  `Papers.arxiv_2409_19197.smoothCutoff_of_pos`,
  `Papers.arxiv_2409_19197.smoothCutoff_of_nonpos`,
  `Papers.arxiv_2409_19197.smoothCutoff_pos`: smoothness time cutoff
  $\tilde{t}_c \in (0, \infty]$.
- `Papers.arxiv_2409_19197.lambdaIntegrand`, `Papers.arxiv_2409_19197.lambdaIntegrand_def`,
  `Papers.arxiv_2409_19197.lambdaIntegrand_apply`, `Papers.arxiv_2409_19197.lambdaOp`,
  `Papers.arxiv_2409_19197.lambdaOp_def`: Jacobian remainder integrand and integral operator
  $\Lambda(t, \eta)$.
- `Papers.arxiv_2409_19197.integrableOn_lambdaIntegrand`,
  `Papers.arxiv_2409_19197.hasFDerivAt_conjW`,
  `Papers.arxiv_2409_19197.hasFDerivAt_conjW_diag`,
  `Papers.arxiv_2409_19197.hasFDerivAt_conjG`, `Papers.arxiv_2409_19197.differentiable_conjG`,
  `Papers.arxiv_2409_19197.fderiv_conjG_eq`,
  `Papers.arxiv_2409_19197.exists_isTopConjHalfLine_differentiable_of_dichotomy_boundedGrowth`:
  differentiability of `conjW` and `conjG` on $[0, \infty)$ and exact Jacobian formula.
- `Papers.arxiv_2409_19197.continuous_lambdaOp`, `Papers.arxiv_2409_19197.contDiff_conjG`:
  operator-norm continuity of $\Lambda(t, \cdot)$ and global $C^1$ regularity of `conjG` for all
  $t \ge 0$.
- `Papers.arxiv_2409_19197.norm_lambdaOp_le_explicit`,
  `Papers.arxiv_2409_19197.norm_lambdaOp_le_inv_mul`,
  `Papers.arxiv_2409_19197.norm_lambdaOp_le_inv_mul_add_one`,
  `Papers.arxiv_2409_19197.norm_lambdaOp_lt_one`,
  `Papers.arxiv_2409_19197.isInvertible_fderiv_conjG`,
  `Papers.arxiv_2409_19197.contDiff_conjH_of_lt_smoothCutoff`: norm estimates on
  $\Lambda(t, \eta)$, invertibility of $D G_t(\eta)$, and $C^1$ regularity of `conjH` below the
  smoothness cutoff.
- `Papers.arxiv_2409_19197.diffeomorphConjG`, `Papers.arxiv_2409_19197.diffeomorphConjG_apply`,
  `Papers.arxiv_2409_19197.diffeomorphConjG_symm_apply`,
  `Papers.arxiv_2409_19197.exists_isTopConjHalfLine_diffeomorph_of_smoothCutoff`,
  `Papers.arxiv_2409_19197.exists_isTopConjHalfLine_diffeomorph_of_dichotomy_boundedGrowth`,
  `Papers.arxiv_2409_19197.nonneg_neg_dichotomy_add_growth_of_le`: bundled $C^1$-diffeomorphism,
  existential half-line smoothness theorems, and cutoff exponent sign bound when $\mu \le
  \varepsilon$.

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`),
Sections 4.1–5.1:
- Lemma 4 (`\label{Gdif}`, `\eqref{condition4}`, `\eqref{Dw*}`, `lines 1372–1522`):
  `hasFDerivAt_conjW`, `differentiable_conjG`,
  `exists_isTopConjHalfLine_differentiable_of_dichotomy_boundedGrowth`.
- Jacobian Remark (`\eqref{JacoG}`, `lines 1628–1636`): `lambdaIntegrand`, `lambdaOp`,
  `hasFDerivAt_conjG`, `fderiv_conjG_eq`.
- Theorem 2 (`\label{Teo2}`, `\eqref{thetacondition1}`–`\eqref{thetacondition3}`,
  `lines 1667–1727`): `norm_lambdaOp_le_explicit`, `norm_lambdaOp_le_inv_mul`,
  `norm_lambdaOp_le_inv_mul_add_one`, `norm_lambdaOp_lt_one`, `isInvertible_fderiv_conjG`,
  `contDiff_conjH_of_lt_smoothCutoff`, `diffeomorphConjG`,
  `exists_isTopConjHalfLine_diffeomorph_of_smoothCutoff`,
  `exists_isTopConjHalfLine_diffeomorph_of_dichotomy_boundedGrowth`.
- Concluding Remarks 1 and 3 (`lines 1773–1785`): global $C^1$ regularity `contDiff_conjG` for all
  $t \ge 0$, the finite/infinite cutoff dichotomy in `smoothCutoff` and `smoothCutoff_pos`, and
  `nonneg_neg_dichotomy_add_growth_of_le`.

## Formalization Notes

- **Concluding Remark 3 (`Section 5.1, line 1784`)**: From `\eqref{constraints-IH}`
  ($a + \max(\mu, \varepsilon) \ge \alpha$), the hypothesis $\varepsilon \ge \mu$ yields the
  non-strict inequality $-\alpha + a + \varepsilon \ge 0$ (`nonneg_neg_dichotomy_add_growth_of_le`)
  rather than strict positivity $-\alpha + a + \varepsilon > 0$; equality $-\alpha + a + \varepsilon
  = 0$ occurs, for instance, for an autonomous hyperbolic saddle with $\alpha = a = 4$ and
  $\mu = \varepsilon = 0$, where $\tilde{t}_c = +\infty$ (`smoothCutoff 4 4 0 c = ⊤`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Core Definitions -/

section CoreDefs

/-- Smoothness time-interval cutoff `t_c` in `(0, ∞]`, equal to `Real.log (c - 1) / (-α + a + ε)`
when `0 < -α + a + ε` and `⊤` (`+∞`) when `-α + a + ε ≤ 0`. -/
noncomputable def smoothCutoff (α a ε c : ℝ) : WithTop ℝ :=
  if 0 < -α + a + ε then ((Real.log (c - 1) / (-α + a + ε) : ℝ) : WithTop ℝ) else ⊤

/-- Definitional expansion of `smoothCutoff`. -/
lemma smoothCutoff_def (α a ε c : ℝ) :
    smoothCutoff α a ε c =
      if 0 < -α + a + ε then ((Real.log (c - 1) / (-α + a + ε) : ℝ) : WithTop ℝ) else ⊤ := rfl

/-- Evaluation of `smoothCutoff` in the positive-exponent regime `0 < -α + a + ε`. -/
@[simp, grind =]
lemma smoothCutoff_of_pos {α a ε : ℝ} (c : ℝ) (h : 0 < -α + a + ε) :
    smoothCutoff α a ε c = ((Real.log (c - 1) / (-α + a + ε) : ℝ) : WithTop ℝ) := by
  simp [smoothCutoff_def, h]

/-- Evaluation of `smoothCutoff` in the nonpositive-exponent regime `-α + a + ε ≤ 0`. -/
@[simp, grind =]
lemma smoothCutoff_of_nonpos {α a ε : ℝ} (c : ℝ) (h : -α + a + ε ≤ 0) :
    smoothCutoff α a ε c = ⊤ := by
  simp [smoothCutoff_def, not_lt.mpr h]

/-- Strict positivity of `smoothCutoff α a ε c` whenever `2 < c`. -/
theorem smoothCutoff_pos {α a ε c : ℝ} (hc : 2 < c) : (0 : WithTop ℝ) < smoothCutoff α a ε c := by
  by_cases hpos : 0 < -α + a + ε
  · rw [smoothCutoff_of_pos c hpos]
    have hlog : 0 < Real.log (c - 1) := Real.log_pos (by linarith)
    exact WithTop.coe_pos.mpr (div_pos hlog hpos)
  · rw [smoothCutoff_of_nonpos c (not_lt.mp hpos)]
    exact WithTop.coe_lt_top 0

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator-valued integrand `s ↦ greenOp A P t s ∘ fderiv ℝ (f s) (y(s, t, η)) ∘ ∂_η y(s, t, η)`
for the Jacobian remainder `lambdaOp`. -/
noncomputable def lambdaIntegrand (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E)
    (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) (s : ℝ) : E →L[ℝ] E :=
  (greenOp A P t s).comp
    ((fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
      (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η))

/-- Definitional expansion of `lambdaIntegrand`. -/
lemma lambdaIntegrand_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E)
    (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) (s : ℝ) :
    lambdaIntegrand A f P t η s =
      (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)) := rfl

/-- Pointwise evaluation of `lambdaIntegrand`. -/
@[simp, grind =]
lemma lambdaIntegrand_apply (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E)
    (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) (s : ℝ) (v : E) :
    lambdaIntegrand A f P t η s v =
      greenOp A P t s
        (fderiv ℝ (f s) (nonlinFlow A f s t η)
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η v)) := rfl

/-- Jacobian remainder operator `Λ(t, η) = ∫ s in Ioi 0, lambdaIntegrand A f P t η s` appearing
in `fderiv ℝ (conjG A f P t) η = id - Λ(t, η)`. -/
noncomputable def lambdaOp (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E)
    (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) : E →L[ℝ] E :=
  ∫ s in Ioi (0 : ℝ), lambdaIntegrand A f P t η s

/-- Definitional expansion of `lambdaOp`. -/
lemma lambdaOp_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E)
    (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) :
    lambdaOp A f P t η = ∫ s in Ioi (0 : ℝ), lambdaIntegrand A f P t η s := rfl

end Operators

end CoreDefs

/-! ### 2. Differentiability Under the Green Integral and Global $C^1$ Regularity -/

section DifferentiabilityAndC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma aestronglyMeasurable_varIntegrand {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) {t : ℝ} (ht : 0 ≤ t) (τ : ℝ) (η : E) :
    AEStronglyMeasurable
      (fun s ↦ (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s τ η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η)))
      (volume.restrict (Ioi 0)) := by
  let F' : ℝ → E →L[ℝ] E := fun s ↦ (greenOp A P t s).comp
    ((fderiv ℝ (f s) (nonlinFlow A f s τ η)).comp
      (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η))
  have hy : Continuous fun s : ℝ ↦ nonlinFlow A f s τ η :=
    continuous_nonlinFlow_fst hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
      (fun _ hr ↦ hP1.lip hr) τ η
  have hdf_ici : ContinuousOn (fun s ↦ fderiv ℝ (f s) (nonlinFlow A f s τ η)) (Ici 0) :=
    hP3.continuousOn_fderiv.comp (continuous_id.prodMk hy).continuousOn
      fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hY : Continuous fun s ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η :=
    continuous_fderiv_nonlinFlow_fst hA hP1 hP3 τ η
  have hmid_ici : ContinuousOn
      (fun s ↦ (fderiv ℝ (f s) (nonlinFlow A f s τ η)).comp
        (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η)) (Ici 0) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      (hdf_ici.prodMk hY.continuousOn) (fun _ _ ↦ mem_univ _)
  have hF'_ioc : ContinuousOn F' (Ioc 0 t) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      ((hd.continuousOn_greenOp_Ioc hA t).prodMk (hmid_ici.mono (fun _ hs ↦ hs.1.le)))
      (fun _ _ ↦ mem_univ _)
  have hF'_ioi : ContinuousOn F' (Ioi t) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      ((hd.continuousOn_greenOp_Ioi hA ht).prodMk (hmid_ici.mono (Ioi_subset_Ici ht)))
      (fun _ _ ↦ mem_univ _)
  have hm1 : AEStronglyMeasurable F' (volume.restrict (Ioc 0 t)) :=
    hF'_ioc.aestronglyMeasurable measurableSet_Ioc
  have hm2 : AEStronglyMeasurable F' (volume.restrict (Ioi t)) :=
    hF'_ioi.aestronglyMeasurable measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi ht]
  exact (hm1.add_measure hm2).mono_measure (Measure.restrict_union_le _ _)

private noncomputable def varDecayBound (K α μ K₀ a ε L_f θ t τ r : ℝ) : ℝ :=
  if r ≤ t then
    (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) * Real.exp (-α * t + (a + ε) * τ)) *
      Real.exp ((α + μ - θ + a) * r)
  else
    (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) * Real.exp (α * t + (a + ε) * τ)) *
      Real.exp (-(α - μ + θ - a) * r)

private lemma integrableOn_varDecayBound {K α μ K₀ a ε L_f θ t τ : ℝ} (ht : 0 ≤ t)
    (hcond4 : 0 < α - μ + θ - a) :
    Integrable (varDecayBound K α μ K₀ a ε L_f θ t τ) (volume.restrict (Ioi 0)) := by
  change IntegrableOn (varDecayBound K α μ K₀ a ε L_f θ t τ) (Ioi 0) volume
  rw [← Ioc_union_Ioi_eq_Ioi ht, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hc : IntegrableOn
        (fun r ↦ (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) *
          Real.exp (-α * t + (a + ε) * τ)) * Real.exp ((α + μ - θ + a) * r))
        (Ioc 0 t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    exact hc.congr_fun (fun r hr ↦ by simp only [varDecayBound, hr.2, ↓reduceIte])
      measurableSet_Ioc
  · have hneg : -(α - μ + θ - a) < 0 := neg_lt_zero.mpr hcond4
    have hi : IntegrableOn
        (fun r ↦ (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) *
          Real.exp (α * t + (a + ε) * τ)) * Real.exp (-(α - μ + θ - a) * r))
        (Ioi t) volume :=
      (integrableOn_exp_mul_Ioi hneg t).const_mul _
    exact hi.congr_fun (fun r (hr : t < r) ↦ by
      simp only [varDecayBound, not_le.mpr hr, ↓reduceIte]) measurableSet_Ioi

omit [CompleteSpace E] in
private lemma norm_greenOp_mul_decay_le {A P : ℝ → E →L[ℝ] E} {K α μ K₀ a ε L_f θ t τ r : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hL0 : 0 ≤ L_f) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hr : 0 < r) :
    ‖greenOp A P t r‖ * (L_f * Real.exp (-θ * r)) *
        (K₀ * Real.exp (a * |τ - r| + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))) ≤
      varDecayBound K α μ K₀ a ε L_f θ t τ r := by
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hK0' : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  have ha0 : 0 ≤ a := hNUBG.a_pos.le
  have habs_le : |τ - r| ≤ τ + r := by
    calc |τ - r| ≤ |τ| + |r| := abs_sub _ _
      _ = τ + r := by rw [abs_of_nonneg hτ, abs_of_nonneg hr.le]
  have hexp_abs : Real.exp (a * |τ - r| + ε * τ) ≤ Real.exp (a * (τ + r) + ε * τ) :=
    Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left habs_le ha0) le_rfl)
  have h_core : L_f * Real.exp (-θ * r) *
        (K₀ * Real.exp (a * |τ - r| + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))) ≤
      L_f * Real.exp (-θ * r) *
        (K₀ * Real.exp (a * (τ + r) + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_abs hK0') (Real.exp_nonneg _))
      (mul_nonneg hL0 (Real.exp_nonneg _))
  by_cases hrt : r ≤ t
  · simp only [varDecayBound, hrt, ↓reduceIte]
    have hmul := mul_le_mul (hd.norm_greenOp_le_of_le hr.le hrt) h_core (by positivity)
      (mul_nonneg hK0 (Real.exp_nonneg _))
    rw [← mul_assoc] at hmul
    refine hmul.trans_eq ?_
    calc (K * Real.exp (-α * (t - r) + μ * r)) * (L_f * Real.exp (-θ * r) *
          (K₀ * Real.exp (a * (τ + r) + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))))
        = (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε))) *
            (Real.exp (-α * (t - r) + μ * r) * Real.exp (-θ * r) *
              Real.exp (a * (τ + r) + ε * τ)) := by ring
      _ = (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) * Real.exp (-α * t + (a + ε) * τ)) *
            Real.exp ((α + μ - θ + a) * r) := by
          rw [← Real.exp_add, ← Real.exp_add, mul_assoc (_ * _ * _ * _), ← Real.exp_add]
          congr 2; ring
  · simp only [varDecayBound, hrt, ↓reduceIte]
    have hmul := mul_le_mul (hd.norm_greenOp_le_of_gt ht (lt_of_not_ge hrt)) h_core
      (by positivity) (mul_nonneg hK0 (Real.exp_nonneg _))
    rw [← mul_assoc] at hmul
    refine hmul.trans_eq ?_
    calc (K * Real.exp (α * (t - r) + μ * r)) * (L_f * Real.exp (-θ * r) *
          (K₀ * Real.exp (a * (τ + r) + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))))
        = (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε))) *
            (Real.exp (α * (t - r) + μ * r) * Real.exp (-θ * r) *
              Real.exp (a * (τ + r) + ε * τ)) := by ring
      _ = (K * L_f * K₀ * Real.exp (K₀ * L_f / (θ - ε)) * Real.exp (α * t + (a + ε) * τ)) *
            Real.exp (-(α - μ + θ - a) * r) := by
          rw [← Real.exp_add, ← Real.exp_add, mul_assoc (_ * _ * _ * _), ← Real.exp_add]
          congr 2; ring

private lemma hasFDerivAt_integral_greenOp_f_nonlinFlow
    {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ K₀ a ε L_f θ M δ t τ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η₀ : E) :
    IntegrableOn
      (fun s ↦ (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s τ η₀)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η₀)))
      (Ioi 0) volume ∧
      HasFDerivAt
        (fun η ↦ ∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (nonlinFlow A f s τ η)))
        (∫ s in Ioi (0 : ℝ), (greenOp A P t s).comp
          ((fderiv ℝ (f s) (nonlinFlow A f s τ η₀)).comp
            (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η₀))) η₀ := by
  let F : E → ℝ → E := fun η s ↦ greenOp A P t s (f s (nonlinFlow A f s τ η))
  let F' : ℝ → E →L[ℝ] E := fun s ↦ (greenOp A P t s).comp
    ((fderiv ℝ (f s) (nonlinFlow A f s τ η₀)).comp
      (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η₀))
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (F' := F') (s := univ) (x₀ := η₀)
    (bound := varDecayBound K α μ K₀ a ε L_f θ t τ)
    univ_mem
    (fun η _ ↦ (integrableOn_greenOp_f_nonlinFlow hA hP3.continuousOn hd hP1 hP2 hδμα ht τ
      η).aestronglyMeasurable)
    (integrableOn_greenOp_f_nonlinFlow hA hP3.continuousOn hd hP1 hP2 hδμα ht τ η₀)
    (aestronglyMeasurable_varIntegrand hA hd hP1 hP3 ht τ η₀) ?_
    (integrableOn_varDecayBound ht hcond4) ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r (hr : 0 < r) η _ ↦ ?_
    have h1 : ‖F η r - F η₀ r‖ ≤
        ‖greenOp A P t r‖ * (L_f * Real.exp (-θ * r)) *
          (K₀ * Real.exp (a * |τ - r| + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))) *
          ‖η - η₀‖ := by
      have hlip := hP1.lip hr.le (nonlinFlow A f r τ η) (nonlinFlow A f r τ η₀)
      have hflow := norm_nonlinFlow_sub_le hA hP3.continuousOn hNUBG hP1 hεθ hr.le hτ η η₀
      calc ‖F η r - F η₀ r‖
          = ‖greenOp A P t r (f r (nonlinFlow A f r τ η) - f r (nonlinFlow A f r τ η₀))‖ := by
              simp only [F, map_sub]
        _ ≤ ‖greenOp A P t r‖ *
              ‖f r (nonlinFlow A f r τ η) - f r (nonlinFlow A f r τ η₀)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖greenOp A P t r‖ * (L_f * Real.exp (-θ * r) *
              (K₀ * Real.exp (a * |τ - r| + ε * τ) * ‖η - η₀‖ * Real.exp (K₀ * L_f / (θ - ε)))) :=
            mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul_of_nonneg_left hflow
                (mul_nonneg hP1.L_f_pos.le (Real.exp_nonneg _)))) (norm_nonneg _)
        _ = ‖greenOp A P t r‖ * (L_f * Real.exp (-θ * r)) *
              (K₀ * Real.exp (a * |τ - r| + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))) *
              ‖η - η₀‖ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right
      (norm_greenOp_mul_decay_le hd hNUBG hP1.L_f_pos.le ht hτ hr) (norm_nonneg _))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r (hr : 0 < r) ↦ ?_
    have hdf := hP3.hasFDerivAt hr.le (nonlinFlow A f r τ η₀)
    have hflow := hasFDerivAt_nonlinFlow_state hA hP1 hP3 r τ η₀
    exact (greenOp A P t r).hasFDerivAt.comp η₀ (hdf.comp η₀ hflow)

private lemma norm_lambdaIntegrand_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K₀ a ε L_f θ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) {t s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (η : E) :
    ‖lambdaIntegrand A f P t η s‖ ≤
      ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s)) *
        (K₀ * Real.exp (a * |s - t| + ε * t) * Real.exp (L_f * K₀ / (θ - ε))) := by
  have hdf := norm_fderiv_le_of_hasExpDecayLip hP1 hs (nonlinFlow A f s t η)
  have hflow := norm_fderiv_nonlinFlow_le hA hNUBG hP1 hP3 hεθ hs ht η
  calc ‖lambdaIntegrand A f P t η s‖
      ≤ ‖greenOp A P t s‖ *
          ‖(fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
            (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖greenOp A P t s‖ *
          (‖fderiv ℝ (f s) (nonlinFlow A f s t η)‖ *
            ‖fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖greenOp A P t s‖ *
          ((L_f * Real.exp (-θ * s)) *
            (K₀ * Real.exp (a * |s - t| + ε * t) * Real.exp (L_f * K₀ / (θ - ε)))) := by
        have h1 : 0 ≤ L_f * Real.exp (-θ * s) := mul_nonneg hP1.L_f_pos.le (Real.exp_nonneg _)
        gcongr
    _ = _ := by ring

/-- Bochner integrability of `lambdaIntegrand A f P t η` on `(0, ∞)` for `0 ≤ t`. -/
theorem integrableOn_lambdaIntegrand {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (η : E) :
    IntegrableOn (lambdaIntegrand A f P t η) (Ioi 0) volume := by
  have hm : AEStronglyMeasurable (lambdaIntegrand A f P t η) (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable
      (fun s ↦ (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)))
      (volume.restrict (Ioi 0))
    exact aestronglyMeasurable_varIntegrand hA hd hP1 hP3 ht t η
  refine (integrableOn_varDecayBound (K := K) (α := α) (μ := μ) (K₀ := K₀) (a := a)
    (ε := ε) (L_f := L_f) (θ := θ) (τ := t) ht hcond4).mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun r (hr : 0 < r) ↦ ?_
  have h1 := norm_lambdaIntegrand_le hA hNUBG hP1 hP3 hεθ hr.le ht η (P := P)
  rw [abs_sub_comm r t, mul_comm L_f K₀] at h1
  exact h1.trans (norm_greenOp_mul_decay_le hd hNUBG hP1.L_f_pos.le ht ht hr)

/-- Fréchet differentiability of `η ↦ conjW A f P t τ η` at any `η : E` for `t, τ ≥ 0`. -/
theorem hasFDerivAt_conjW {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : E) :
    HasFDerivAt (fun u ↦ conjW A f P t τ u)
      (-∫ s in Ioi (0 : ℝ), (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s τ η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s τ u) η))) η := by
  have heq : (fun u ↦ conjW A f P t τ u) =
      fun u ↦ -∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (nonlinFlow A f s τ u)) :=
    funext fun u ↦ conjW_def A f P t τ u
  rw [heq]
  exact (hasFDerivAt_integral_greenOp_f_nonlinFlow hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht hτ
    η).2.neg

/-- Diagonal Fréchet differentiability
`HasFDerivAt (fun u ↦ conjW A f P t t u) (-lambdaOp A f P t η) η` for `0 ≤ t`. -/
theorem hasFDerivAt_conjW_diag {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (η : E) :
    HasFDerivAt (fun u ↦ conjW A f P t t u) (-lambdaOp A f P t η) η := by
  simpa only [lambdaOp_def, lambdaIntegrand_def] using
    hasFDerivAt_conjW hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht ht η

/-- Exact Fréchet derivative of `conjG A f P t`:
`HasFDerivAt (conjG A f P t) (ContinuousLinearMap.id ℝ E - lambdaOp A f P t η) η` for `0 ≤ t`. -/
theorem hasFDerivAt_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (η : E) :
    HasFDerivAt (conjG A f P t) (ContinuousLinearMap.id ℝ E - lambdaOp A f P t η) η := by
  have heq : conjG A f P t = fun u ↦ u + conjW A f P t t u := funext fun u ↦ conjG_def A f P t u
  rw [heq, sub_eq_add_neg]
  exact (hasFDerivAt_id η).add (hasFDerivAt_conjW_diag hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht η)

/-- Global Fréchet differentiability of `conjG A f P t` on `E` for any `t ≥ 0`. -/
theorem differentiable_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) :
    Differentiable ℝ (conjG A f P t) := fun η ↦
  (hasFDerivAt_conjG hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht η).differentiableAt

/-- Explicit formula `fderiv ℝ (conjG A f P t) η = ContinuousLinearMap.id ℝ E - lambdaOp A f P t η`
for `0 ≤ t`. -/
theorem fderiv_conjG_eq {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) (η : E) :
    fderiv ℝ (conjG A f P t) η = ContinuousLinearMap.id ℝ E - lambdaOp A f P t η :=
  (hasFDerivAt_conjG hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht η).fderiv

/-- Existence of a half-line topological conjugacy whose backward map `conjG A f P t` is
Fréchet differentiable on `E` for every `t ≥ 0`. -/
theorem exists_isTopConjHalfLine_differentiable_of_dichotomy_boundedGrowth
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {b K α μ K₀ a ε L_f θ M δ : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (hcond4 : 0 < α - μ + θ - a) :
    ∃ P : ℝ → E →L[ℝ] E,
      HasNonuniformExpDichotomyWith A P K α μ ∧
        IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) ∧
        ∀ t ≥ 0, Differentiable ℝ (conjG A f P t) := by
  obtain ⟨P, hd⟩ := hNUED
  have htop :=
    isTopConjHalfLine_conjH_conjG hA hP3.continuousOn hd hNUBG hP1 hP2 hcond1 hcond2 hcond3
  exact ⟨P, hd, htop, fun t ht ↦
    differentiable_conjG hA hd hNUBG hP1 hP2 hP3 (lt_min_iff.mp hcond1).2 hcond2.2.1 hcond4 ht⟩

/-- Operator-norm continuity of `η ↦ lambdaOp A f P t η` for every `t ≥ 0`. -/
theorem continuous_lambdaOp {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) :
    Continuous (lambdaOp A f P t) := by
  have hF_meas : ∀ η : E,
      AEStronglyMeasurable (lambdaIntegrand A f P t η) (volume.restrict (Ioi 0)) := fun η ↦ by
    change AEStronglyMeasurable
      (fun s ↦ (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)))
      (volume.restrict (Ioi 0))
    exact aestronglyMeasurable_varIntegrand hA hd hP1 hP3 ht t η
  have h_bound : ∀ η : E, ∀ᵐ s ∂volume.restrict (Ioi 0),
      ‖lambdaIntegrand A f P t η s‖ ≤ varDecayBound K α μ K₀ a ε L_f θ t t s := fun η ↦ by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r (hr : 0 < r) ↦ ?_
    have h1 := norm_lambdaIntegrand_le hA hNUBG hP1 hP3 hεθ hr.le ht η (P := P)
    rw [abs_sub_comm r t, mul_comm L_f K₀] at h1
    exact h1.trans (norm_greenOp_mul_decay_le hd hNUBG hP1.L_f_pos.le ht ht hr)
  have h_cont : ∀ᵐ s ∂volume.restrict (Ioi 0),
      Continuous fun η : E ↦ lambdaIntegrand A f P t η s := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
    have hflow : Continuous fun η : E ↦ nonlinFlow A f s t η :=
      (contDiff_nonlinFlow hA hP1 hP3 s t).continuous
    have hdf : Continuous fun η : E ↦ fderiv ℝ (f s) (nonlinFlow A f s t η) :=
      ((hP3.contDiff_state hs.le).continuous_fderiv one_ne_zero).comp hflow
    have hY : Continuous fun η : E ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η :=
      continuous_fderiv_nonlinFlow_state hA hP1 hP3 s t
    have hmid : Continuous fun η : E ↦
        (fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp (hdf.prodMk hY)
    have hcomp : Continuous fun η : E ↦ (greenOp A P t s).comp
        ((fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
          (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)) :=
      ((ContinuousLinearMap.compL ℝ E E E) (greenOp A P t s)).continuous.comp hmid
    exact hcomp
  have hcont_int := continuous_of_dominated hF_meas h_bound
    (integrableOn_varDecayBound ht hcond4) h_cont
  rw [show lambdaOp A f P t = fun η ↦ ∫ s in Ioi (0 : ℝ), lambdaIntegrand A f P t η s from
    funext fun η ↦ lambdaOp_def A f P t η]
  exact hcont_int

/-- Global $C^1$ regularity of `conjG A f P t` on `E` for every `t ≥ 0`. -/
theorem contDiff_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (hcond4 : 0 < α - μ + θ - a) (ht : 0 ≤ t) :
    ContDiff ℝ 1 (conjG A f P t) := by
  refine contDiff_one_iff_fderiv.mpr
    ⟨differentiable_conjG hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht, ?_⟩
  have heq : fderiv ℝ (conjG A f P t) =
      fun η ↦ ContinuousLinearMap.id ℝ E - lambdaOp A f P t η :=
    funext fun η ↦ fderiv_conjG_eq hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht η
  rw [heq]
  exact continuous_const.sub (continuous_lambdaOp hA hd hNUBG hP1 hP3 hεθ hcond4 ht)

end DifferentiabilityAndC1

/-! ### 3. Norm Estimates, Invertibility, and $C^1$-Diffeomorphism Theorem -/

section DiffeomorphismResult

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma intervalIntegral_exp_mul_local (c r a b : ℝ) (hr : r ≠ 0) :
    ∫ s in a..b, c * Real.exp (r * s) = (c / r) * (Real.exp (r * b) - Real.exp (r * a)) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (c / r) * Real.exp (r * u)) (c * Real.exp (r * s)) s :=
    fun s _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ r * u) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      refine ((Real.hasDerivAt_exp _).comp s hl |>.const_mul (c / r)).congr_deriv ?_
      field_simp [hr]
  have hint : IntervalIntegrable (fun s ↦ c * Real.exp (r * s)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  simpa only [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Explicit exponential upper bound on `‖lambdaOp A f P t η‖` for `t ≥ 0` under the dichotomy,
bounded-growth, and perturbation rate assumptions. -/
theorem norm_lambdaOp_le_explicit {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (htheta1 : max (μ + α - a) (μ - (α - a)) < θ)
    (ht : 0 ≤ t) (η : E) :
    ‖lambdaOp A f P t η‖ ≤
      (Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ / (θ + a - α - μ)) *
          Real.exp ((-α + a + ε) * t) +
        (Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ / (α - μ + θ - a)) *
          Real.exp (-(θ - (μ + ε)) * t) := by
  have h1_lt : μ + α - a < θ := (max_lt_iff.mp htheta1).1
  have h2_lt : μ - (α - a) < θ := (max_lt_iff.mp htheta1).2
  have hpos1 : 0 < θ + a - α - μ := by linarith
  have hpos2 : 0 < α - μ + θ - a := by linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hK0' : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  have hL0 : 0 ≤ L_f := hP1.L_f_pos.le
  set C_Λ : ℝ := Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀
  have hC_nn : 0 ≤ C_Λ := by positivity
  have hint : IntegrableOn (lambdaIntegrand A f P t η) (Ioi 0) volume :=
    integrableOn_lambdaIntegrand hA hd hNUBG hP1 hP3 hεθ hpos2 ht η
  have hsplit : lambdaOp A f P t η =
      (∫ s in Ioc 0 t, lambdaIntegrand A f P t η s) +
        ∫ s in Ioi t, lambdaIntegrand A f P t η s := by
    rw [lambdaOp_def, ← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))]
  have h_ioc : ‖∫ s in Ioc 0 t, lambdaIntegrand A f P t η s‖ ≤
      (C_Λ / (θ + a - α - μ)) * Real.exp ((-α + a + ε) * t) := by
    have hm_int : IntegrableOn
        (fun s ↦ (C_Λ * Real.exp ((-α + a + ε) * t)) * Real.exp (-(θ + a - α - μ) * s))
        (Ioc 0 t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hnorm : ‖∫ s in Ioc 0 t, lambdaIntegrand A f P t η s‖ ≤
        ∫ s in Ioc 0 t,
          (C_Λ * Real.exp ((-α + a + ε) * t)) * Real.exp (-(θ + a - α - μ) * s) := by
      refine norm_integral_le_of_norm_le hm_int ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s ⟨hs0, hst⟩ ↦ ?_
      have hG := hd.norm_greenOp_le_of_le hs0.le hst
      have hbd := norm_lambdaIntegrand_le hA hNUBG hP1 hP3 hεθ hs0.le ht η (P := P)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hbd
      calc ‖lambdaIntegrand A f P t η s‖
          ≤ ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s)) *
              (K₀ * Real.exp (a * (t - s) + ε * t) * Real.exp (L_f * K₀ / (θ - ε))) := hbd
        _ ≤ (K * Real.exp (-α * (t - s) + μ * s)) * (L_f * Real.exp (-θ * s)) *
              (K₀ * Real.exp (a * (t - s) + ε * t) * Real.exp (L_f * K₀ / (θ - ε))) := by
            gcongr
        _ = (C_Λ * Real.exp ((-α + a + ε) * t)) * Real.exp (-(θ + a - α - μ) * s) := by
            dsimp only [C_Λ]
            calc (K * Real.exp (-α * (t - s) + μ * s)) * (L_f * Real.exp (-θ * s)) *
                  (K₀ * Real.exp (a * (t - s) + ε * t) * Real.exp (L_f * K₀ / (θ - ε)))
                = Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ *
                    (Real.exp (-α * (t - s) + μ * s) * Real.exp (-θ * s) *
                      Real.exp (a * (t - s) + ε * t)) := by ring
              _ = (Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ *
                      Real.exp ((-α + a + ε) * t)) * Real.exp (-(θ + a - α - μ) * s) := by
                  rw [← Real.exp_add, ← Real.exp_add, mul_assoc (_ * _ * _ * _), ← Real.exp_add]
                  congr 2; ring
    have hint_val : ∫ s in Ioc 0 t,
          (C_Λ * Real.exp ((-α + a + ε) * t)) * Real.exp (-(θ + a - α - μ) * s) =
        (C_Λ / (θ + a - α - μ)) * Real.exp ((-α + a + ε) * t) *
          (1 - Real.exp (-(θ + a - α - μ) * t)) := by
      rw [← intervalIntegral.integral_of_le ht,
        intervalIntegral_exp_mul_local (C_Λ * Real.exp ((-α + a + ε) * t))
          (-(θ + a - α - μ)) 0 t (neg_ne_zero.mpr hpos1.ne'),
        mul_zero, Real.exp_zero, div_neg]
      ring
    refine hnorm.trans ?_
    rw [hint_val]
    exact mul_le_of_le_one_right (mul_nonneg (div_nonneg hC_nn hpos1.le) (Real.exp_nonneg _))
      (sub_le_self _ (Real.exp_nonneg _))
  have h_ioi : ‖∫ s in Ioi t, lambdaIntegrand A f P t η s‖ ≤
      (C_Λ / (α - μ + θ - a)) * Real.exp (-(θ - (μ + ε)) * t) := by
    have hneg : -(α - μ + θ - a) < 0 := neg_lt_zero.mpr hpos2
    have hm_int : IntegrableOn
        (fun s ↦ (C_Λ * Real.exp ((α - a + ε) * t)) * Real.exp (-(α - μ + θ - a) * s))
        (Ioi t) volume :=
      (integrableOn_exp_mul_Ioi hneg t).const_mul _
    have hnorm : ‖∫ s in Ioi t, lambdaIntegrand A f P t η s‖ ≤
        ∫ s in Ioi t,
          (C_Λ * Real.exp ((α - a + ε) * t)) * Real.exp (-(α - μ + θ - a) * s) := by
      refine norm_integral_le_of_norm_le hm_int ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hts : t < s) ↦ ?_
      have hs0 : 0 ≤ s := ht.trans hts.le
      have hG := hd.norm_greenOp_le_of_gt ht hts
      have hbd := norm_lambdaIntegrand_le hA hNUBG hP1 hP3 hεθ hs0 ht η (P := P)
      rw [abs_of_nonneg (sub_nonneg.mpr hts.le)] at hbd
      calc ‖lambdaIntegrand A f P t η s‖
          ≤ ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s)) *
              (K₀ * Real.exp (a * (s - t) + ε * t) * Real.exp (L_f * K₀ / (θ - ε))) := hbd
        _ ≤ (K * Real.exp (α * (t - s) + μ * s)) * (L_f * Real.exp (-θ * s)) *
              (K₀ * Real.exp (a * (s - t) + ε * t) * Real.exp (L_f * K₀ / (θ - ε))) := by
            gcongr
        _ = (C_Λ * Real.exp ((α - a + ε) * t)) * Real.exp (-(α - μ + θ - a) * s) := by
            dsimp only [C_Λ]
            calc (K * Real.exp (α * (t - s) + μ * s)) * (L_f * Real.exp (-θ * s)) *
                  (K₀ * Real.exp (a * (s - t) + ε * t) * Real.exp (L_f * K₀ / (θ - ε)))
                = Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ *
                    (Real.exp (α * (t - s) + μ * s) * Real.exp (-θ * s) *
                      Real.exp (a * (s - t) + ε * t)) := by ring
              _ = (Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀ *
                      Real.exp ((α - a + ε) * t)) * Real.exp (-(α - μ + θ - a) * s) := by
                  rw [← Real.exp_add, ← Real.exp_add, mul_assoc (_ * _ * _ * _), ← Real.exp_add]
                  congr 2; ring
    refine hnorm.trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi hneg t]
    have hdiv : -(Real.exp (-(α - μ + θ - a) * t)) / (-(α - μ + θ - a)) =
        Real.exp (-(α - μ + θ - a) * t) / (α - μ + θ - a) := neg_div_neg_eq _ _
    rw [hdiv]
    calc (C_Λ * Real.exp ((α - a + ε) * t)) *
          (Real.exp (-(α - μ + θ - a) * t) / (α - μ + θ - a))
        = (C_Λ / (α - μ + θ - a)) *
            (Real.exp ((α - a + ε) * t) * Real.exp (-(α - μ + θ - a) * t)) := by ring
      _ = (C_Λ / (α - μ + θ - a)) * Real.exp (-(θ - (μ + ε)) * t) := by
          rw [← Real.exp_add]
          congr 2; ring
  calc ‖lambdaOp A f P t η‖
      = ‖(∫ s in Ioc 0 t, lambdaIntegrand A f P t η s) +
          ∫ s in Ioi t, lambdaIntegrand A f P t η s‖ := by rw [hsplit]
    _ ≤ ‖∫ s in Ioc 0 t, lambdaIntegrand A f P t η s‖ +
          ‖∫ s in Ioi t, lambdaIntegrand A f P t η s‖ := norm_add_le _ _
    _ ≤ (C_Λ / (θ + a - α - μ)) * Real.exp ((-α + a + ε) * t) +
          (C_Λ / (α - μ + θ - a)) * Real.exp (-(θ - (μ + ε)) * t) := add_le_add h_ioc h_ioi

/-- Uniform `(1 / c)` factor estimate on `‖lambdaOp A f P t η‖` for `t ≥ 0`. -/
theorem norm_lambdaOp_le_inv_mul {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (htheta1 : max (μ + α - a) (μ - (α - a)) < θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (ht : 0 ≤ t) (η : E) :
    ‖lambdaOp A f P t η‖ ≤
      (1 / c) * (Real.exp ((-α + a + ε) * t) + Real.exp (-(θ - (μ + ε)) * t)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hK0' : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  have hL0 : 0 ≤ L_f := hP1.L_f_pos.le
  set C_Λ : ℝ := Real.exp (L_f * K₀ / (θ - ε)) * K * L_f * K₀
  have hC_nn : 0 ≤ C_Λ := by positivity
  have hC_eq : C_Λ = K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) := by dsimp only [C_Λ]; ring
  have h1 : C_Λ / (θ + a - α - μ) ≤ 1 / c := by
    rw [hC_eq, ← mul_one_div, show θ + a - α - μ = θ - (α - a) - μ by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hC_eq ▸ hC_nn)).trans htheta3
  have h2 : C_Λ / (α - μ + θ - a) ≤ 1 / c := by
    rw [hC_eq, ← mul_one_div, show α - μ + θ - a = θ + (α - a) - μ by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hC_eq ▸ hC_nn)).trans htheta3
  have hexp := norm_lambdaOp_le_explicit hA hd hNUBG hP1 hP3 hεθ htheta1 ht η
  calc ‖lambdaOp A f P t η‖
      ≤ (C_Λ / (θ + a - α - μ)) * Real.exp ((-α + a + ε) * t) +
          (C_Λ / (α - μ + θ - a)) * Real.exp (-(θ - (μ + ε)) * t) := hexp
    _ ≤ (1 / c) * Real.exp ((-α + a + ε) * t) + (1 / c) * Real.exp (-(θ - (μ + ε)) * t) := by
        gcongr
    _ = (1 / c) * (Real.exp ((-α + a + ε) * t) + Real.exp (-(θ - (μ + ε)) * t)) :=
        (mul_add _ _ _).symm

/-- Simplified `(1 / c) * (exp ((-α + a + ε) * t) + 1)` estimate on `‖lambdaOp A f P t η‖`
for `t ≥ 0` when `μ + ε ≤ θ` and `0 < c`. -/
theorem norm_lambdaOp_le_inv_mul_add_one {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (htheta1 : max (μ + α - a) (μ - (α - a)) < θ)
    (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 0 < c) (ht : 0 ≤ t) (η : E) :
    ‖lambdaOp A f P t η‖ ≤ (1 / c) * (Real.exp ((-α + a + ε) * t) + 1) := by
  have h1 := norm_lambdaOp_le_inv_mul hA hd hNUBG hP1 hP3 hεθ htheta1 htheta3 ht η
  have hexp_le : Real.exp (-(θ - (μ + ε)) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr htheta2)) ht)
  have hc_nn : 0 ≤ 1 / c := (div_pos one_pos hc).le
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_le) hc_nn)

/-- Strict operator-norm contraction `‖lambdaOp A f P t η‖ < 1` for all
`0 ≤ t < smoothCutoff α a ε c` when `2 < c`. -/
theorem norm_lambdaOp_lt_one {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) (htheta1 : max (μ + α - a) (μ - (α - a)) < θ)
    (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) (η : E) :
    ‖lambdaOp A f P t η‖ < 1 := by
  have hc0 : 0 < c := by linarith
  have hbd := norm_lambdaOp_le_inv_mul_add_one hA hd hNUBG hP1 hP3 hεθ htheta1 htheta2 htheta3 hc0
    ht η
  refine hbd.trans_lt ?_
  by_cases hpos : 0 < -α + a + ε
  · rw [smoothCutoff_of_pos c hpos, WithTop.coe_lt_coe, lt_div_iff₀' hpos] at ht_cut
    have hexp : Real.exp ((-α + a + ε) * t) < c - 1 := by
      calc Real.exp ((-α + a + ε) * t)
          < Real.exp (Real.log (c - 1)) := Real.exp_lt_exp.mpr ht_cut
        _ = c - 1 := Real.exp_log (by linarith)
    calc (1 / c) * (Real.exp ((-α + a + ε) * t) + 1)
        < (1 / c) * ((c - 1) + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos hc0)
      _ = 1 := by field_simp [hc0.ne']; ring
  · have hle : -α + a + ε ≤ 0 := not_lt.mp hpos
    have hexp : Real.exp ((-α + a + ε) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hle ht)
    calc (1 / c) * (Real.exp ((-α + a + ε) * t) + 1)
        ≤ (1 / c) * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_pos one_pos hc0).le
      _ = 2 / c := by ring
      _ < 1 := (div_lt_one hc0).mpr hc

/-- Invertibility of the Fréchet derivative `fderiv ℝ (conjG A f P t) η` in `E →L[ℝ] E` for all
`η : E` when `0 ≤ t < smoothCutoff α a ε c` and `2 < c`. -/
theorem isInvertible_fderiv_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hδμα : δ + μ < α) (hεθ : ε < θ)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) (η : E) :
    (fderiv ℝ (conjG A f P t) η).IsInvertible := by
  have hcond4 : 0 < α - μ + θ - a := by linarith [(max_lt_iff.mp htheta1).2]
  have hfderiv := fderiv_conjG_eq hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht η
  have hlt := norm_lambdaOp_lt_one hA hd hNUBG hP1 hP3 hεθ htheta1 htheta2 htheta3 hc ht ht_cut η
  refine ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt (L := ContinuousLinearMap.id ℝ E)
    (C := 1) Function.surjective_id (fun x ↦ by simp) ?_
  rw [hfderiv, sub_sub_cancel_left, one_mul, norm_neg]
  exact hlt

/-- Global $C^1$ regularity of the forward conjugacy inverse `conjH A f P b t` on `E` for
`0 ≤ t < smoothCutoff α a ε c`. -/
theorem contDiff_conjH_of_lt_smoothCutoff {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) :
    ContDiff ℝ 1 (conjH A f P b t) := by
  have hδμα : δ + μ < α := (lt_min_iff.mp hcond1).2
  have hεθ : ε < θ := hcond2.2.1
  have hcond4 : 0 < α - μ + θ - a := by linarith [(max_lt_iff.mp htheta1).2]
  have htop :=
    isTopConjHalfLine_conjH_conjG hA hP3.continuousOn hd hNUBG hP1 hP2 hcond1 hcond2 hcond3
  let ψ : OpenPartialHomeomorph E E := (htop.homeomorph ht).symm.toOpenPartialHomeomorph
  have hψ_fun : (ψ : E → E) = conjG A f P t := rfl
  have hψ_symm : (ψ.symm : E → E) = conjH A f P b t := rfl
  have hψ_c1 : ContDiffOn ℝ 1 (ψ : E → E) ψ.source := by
    rw [hψ_fun]
    exact (contDiff_conjG hA hd hNUBG hP1 hP2 hP3 hδμα hεθ hcond4 ht).contDiffOn
  have hψ_inv : ∀ x ∈ ψ.source, (fderiv ℝ (ψ : E → E) x).IsInvertible := fun x _ ↦ by
    rw [hψ_fun]
    exact isInvertible_fderiv_conjG hA hd hNUBG hP1 hP2 hP3 hδμα hεθ htheta1 htheta2 htheta3 hc ht
      ht_cut x
  have hsymm_on := ψ.contDiffOn_symm_of_isInvertible_fderiv (𝕜 := ℝ) (n := 1) hψ_c1 hψ_inv
  rw [hψ_symm, Homeomorph.toOpenPartialHomeomorph_target] at hsymm_on
  exact contDiffOn_univ.mp hsymm_on

/-- Bundled $C^1$-diffeomorphism `E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` with forward map `conjG A f P t`
and inverse map `conjH A f P b t` for `0 ≤ t < smoothCutoff α a ε c`. -/
noncomputable def diffeomorphConjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) :
    E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toEquiv :=
    ((isTopConjHalfLine_conjH_conjG hA hP3.continuousOn hd hNUBG hP1 hP2 hcond1 hcond2
      hcond3).homeomorph ht).symm.toEquiv
  contMDiff_toFun :=
    (contDiff_conjG hA hd hNUBG hP1 hP2 hP3 (lt_min_iff.mp hcond1).2 hcond2.2.1
      (by linarith [(max_lt_iff.mp htheta1).2]) ht).contMDiff
  contMDiff_invFun :=
    (contDiff_conjH_of_lt_smoothCutoff hA hd hNUBG hP1 hP2 hP3 hcond1 hcond2 hcond3 htheta1
      htheta2 htheta3 hc ht ht_cut).contMDiff

/-- Pointwise forward evaluation of `diffeomorphConjG`. -/
@[simp, grind =]
lemma diffeomorphConjG_apply {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) (η : E) :
    diffeomorphConjG hA hd hNUBG hP1 hP2 hP3 hcond1 hcond2 hcond3 htheta1 htheta2 htheta3 hc ht
      ht_cut η = conjG A f P t η := rfl

/-- Pointwise inverse evaluation of `diffeomorphConjG`. -/
@[simp, grind =]
lemma diffeomorphConjG_symm_apply {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ c t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) (ht : 0 ≤ t) (ht_cut : (t : WithTop ℝ) < smoothCutoff α a ε c) (ξ : E) :
    (diffeomorphConjG hA hd hNUBG hP1 hP2 hP3 hcond1 hcond2 hcond3 htheta1 htheta2 htheta3 hc ht
      ht_cut).symm ξ = conjH A f P b t ξ := rfl

/-- Existence of a half-line topological conjugacy whose time slices `conjG A f P t` are global
`C^1`-diffeomorphisms on `E` for all `0 ≤ t < smoothCutoff α a ε c`. -/
theorem exists_isTopConjHalfLine_diffeomorph_of_smoothCutoff
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {b K α μ K₀ a ε L_f θ M δ c : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) :
    ∃ P : ℝ → E →L[ℝ] E,
      HasNonuniformExpDichotomyWith A P K α μ ∧
        IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) ∧
        (0 : WithTop ℝ) < smoothCutoff α a ε c ∧
        ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < smoothCutoff α a ε c →
          ∃ Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
            (Φ : E → E) = conjG A f P t ∧ (Φ.symm : E → E) = conjH A f P b t := by
  obtain ⟨P, hd⟩ := hNUED
  have htop :=
    isTopConjHalfLine_conjH_conjG hA hP3.continuousOn hd hNUBG hP1 hP2 hcond1 hcond2 hcond3
  exact ⟨P, hd, htop, smoothCutoff_pos hc, fun t ht ht_cut ↦
    ⟨diffeomorphConjG hA hd hNUBG hP1 hP2 hP3 hcond1 hcond2 hcond3 htheta1 htheta2 htheta3 hc ht
      ht_cut, rfl, rfl⟩⟩

/-- Existence of a half-line topological conjugacy and an open-right time interval `[0, t_c)`
with `0 < t_c` on which `η ↦ conjG A f P t η` is a global `C^1`-diffeomorphism for every
`t ∈ [0, t_c)`. -/
theorem exists_isTopConjHalfLine_diffeomorph_of_dichotomy_boundedGrowth
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {b K α μ K₀ a ε L_f θ M δ c : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hP3 : HasContinuousStateFDeriv f) (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (htheta1 : max (μ + α - a) (μ - (α - a)) < θ) (htheta2 : μ + ε ≤ θ)
    (htheta3 : K * L_f * K₀ * Real.exp (L_f * K₀ / (θ - ε)) *
      max (1 / (θ - (α - a) - μ)) (1 / (θ + (α - a) - μ)) ≤ 1 / c)
    (hc : 2 < c) :
    ∃ P : ℝ → E →L[ℝ] E,
      HasNonuniformExpDichotomyWith A P K α μ ∧
        IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) ∧
        ∃ t_c : ℝ, 0 < t_c ∧ ∀ t ∈ Ico 0 t_c,
          ∃ Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
            (Φ : E → E) = conjG A f P t ∧ (Φ.symm : E → E) = conjH A f P b t := by
  obtain ⟨P, hd, htop, _, hdiff⟩ := exists_isTopConjHalfLine_diffeomorph_of_smoothCutoff hA
    hNUED hNUBG hP1 hP2 hP3 hcond1 hcond2 hcond3 htheta1 htheta2 htheta3 hc
  refine ⟨P, hd, htop, ?_⟩
  by_cases hpos : 0 < -α + a + ε
  · refine ⟨Real.log (c - 1) / (-α + a + ε), div_pos (Real.log_pos (by linarith)) hpos,
      fun t ⟨ht0, ht_lt⟩ ↦ hdiff t ht0 ?_⟩
    rw [smoothCutoff_of_pos c hpos, WithTop.coe_lt_coe]
    exact ht_lt
  · refine ⟨1, one_pos, fun t ⟨ht0, _⟩ ↦ hdiff t ht0 ?_⟩
    rw [smoothCutoff_of_nonpos c (not_lt.mp hpos)]
    exact WithTop.coe_lt_top t

/-- Nonnegativity `0 ≤ -α + a + ε` of the smoothness cutoff exponent when `x' = A(t) x` has
nonuniform exponential dichotomy `(K, α, μ)` and nonuniform bounded growth `(K₀, a, ε)` on `[0, ∞)`
over a nontrivial Banach space `E` with `μ ≤ ε`. -/
theorem nonneg_neg_dichotomy_add_growth_of_le [Nontrivial E] {A : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {K α μ K₀ a ε : ℝ}
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) (hμε : μ ≤ ε) :
    0 ≤ -α + a + ε := by
  have hrate := growth_add_max_ge_dichotomyRate hA hNUED hNUBG
  rw [max_eq_right hμε] at hrate
  linarith

end DiffeomorphismResult

end Papers.arxiv_2409_19197
