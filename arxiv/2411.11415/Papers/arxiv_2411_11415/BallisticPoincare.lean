module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.Normalizing
public import Papers.arxiv_2411_11415.Poincare

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ballistic Poincaré Constant of Polyak–Łojasiewicz Functions

This module formalizes `Lemma~\ref{lem:improved_asymptotic_poincaré_under_PL}`,
`Remark~\ref{rmk:poincare_quantitative}`, and `Theorem~\ref{thm:main_poincare}`
(`main.tex:172–182`, `655–735`, `777–850`) of Chewi and Stromme (2024, `arXiv:2411.11415`) under
standard Lean axioms:

* `poincareConstant_gibbsMeasure_le_of_pl`, `poincareConstant_gibbsMeasure_le_eight_mul`,
  `poincareConstant_gibbsMeasure_le_five_mul`, and `limsup_inv_mul_poincareConstant_le`
  (`Lemma~\ref{lem:improved_asymptotic_poincaré_under_PL}` and
  `Remark~\ref{rmk:poincare_quantitative}`): non-asymptotic and asymptotic upper bounds on
  $\cp(\mu_t)$ for $C^2$ PL functions.
* `inv_lambdaMinHessian_le_ballisticPoincareConstant`, `hasBallisticPoincareLimit_of_pl`, and
  `ballisticPoincareConstant_eq_of_pl` (`Theorem~\ref{thm:main_poincare}`): exact ballistic
  Poincaré constant $\cap(f) = \lim_{t \to 0^+} t^{-1} \cp(\mu_t) =
  \lambda_{\min}(\nabla^2 f(x_\star))^{-1}$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section NonAsymptoticAndAsymptoticUpperBounds

private lemma inner_hessianOperator_eq_fderiv2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪v, TauCeti.hessianOperator f x v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [real_inner_comm, TauCeti.inner_hessianOperator_left]

private lemma tendsto_one_sub_one_div_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h1 using 1; ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

private lemma contDiff_rpow_one_add_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {δ : ℝ} (hδ : 0 < δ)
    (hf_nn : ∀ x : E, 0 ≤ f x) (k : ℝ) :
    ContDiff ℝ 2 (fun x : E ↦ (1 + f x / δ) ^ k) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  change ContDiffAt ℝ 2 ((fun u : ℝ ↦ u ^ k) ∘ fun y : E ↦ 1 + f y / δ) x
  exact (contDiffAt_rpow_const_of_ne (n := (2 : ℕ∞ω)) (p := k) (x := 1 + f x / δ)
    (by have := hf_nn x; positivity)).comp x (contDiffAt_const.add (hf.contDiffAt.div_const δ))

private lemma gibbsGenerator_rpow_one_add_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hf_nn : ∀ x : E, 0 ≤ f x) (k : ℝ) (x : E) :
    -(Δ (fun y : E ↦ (1 + f y / δ) ^ k) x -
        t⁻¹ * ⟪gradient f x, gradient (fun y : E ↦ (1 + f y / δ) ^ k) x⟫_ℝ) =
      ((k / t - k * (k - 1) / (f x + δ)) * (‖gradient f x‖ ^ 2 / (f x + δ)) -
        k * Δ f x / (f x + δ)) * (1 + f x / δ) ^ k := by
  let F : ℝ → ℝ := fun s ↦ (1 + s / δ) ^ k
  have hlin (s : ℝ) : HasDerivAt (fun r : ℝ ↦ 1 + r / δ) (1 / δ) s := by
    simpa using ((hasDerivAt_id s).div_const δ).const_add 1
  have hF_d1 (s : ℝ) (hs : 0 < 1 + s / δ) :
      HasDerivAt F ((k / δ) * (1 + s / δ) ^ (k - 1)) s := by
    convert ((hlin s).rpow_const (Or.inl hs.ne')) using 1; ring
  have hF_d2 (s : ℝ) (hs : 0 < 1 + s / δ) :
      HasDerivAt (fun r : ℝ ↦ (k / δ) * (1 + r / δ) ^ (k - 1))
        ((k * (k - 1) / δ ^ 2) * (1 + s / δ) ^ (k - 2)) s := by
    convert (((hlin s).rpow_const (Or.inl hs.ne')).const_mul (k / δ)) using 1
    rw [show k - 1 - 1 = k - 2 by ring]; ring
  have hux : 0 < 1 + f x / δ := by have := hf_nn x; positivity
  have hev_pos : ∀ᶠ s in 𝓝 (f x), 0 < 1 + s / δ :=
    ((continuous_const.add (continuous_id.div_const δ)).tendsto (f x)).eventually
      (Ioi_mem_nhds hux)
  have hev_d1 : deriv F =ᶠ[𝓝 (f x)] fun r : ℝ ↦ (k / δ) * (1 + r / δ) ^ (k - 1) :=
    hev_pos.mono fun s hs ↦ (hF_d1 s hs).deriv
  have hF_c2 : ContDiffAt ℝ 2 F (f x) :=
    (contDiffAt_rpow_const_of_ne (n := (2 : ℕ∞ω)) (p := k) (x := 1 + f x / δ) hux.ne').comp
      (f x) (contDiffAt_const.add (contDiffAt_id.div_const δ))
  have hlap : Δ (F ∘ f) x =
      (k * (k - 1) / δ ^ 2) * (1 + f x / δ) ^ (k - 2) * ‖gradient f x‖ ^ 2 +
        (k / δ) * (1 + f x / δ) ^ (k - 1) * Δ f x := by
    rw [hF_c2.laplacian_comp hf.contDiffAt, (hF_d1 (f x) hux).deriv, hev_d1.deriv_eq,
      (hF_d2 (f x) hux).deriv]
  have hgrad : gradient (F ∘ f) x = ((k / δ) * (1 + f x / δ) ^ (k - 1)) • gradient f x := by
    apply ext_inner_right ℝ; intro v
    have hcomp := (hF_d1 (f x) hux).comp_hasFDerivAt x
      (hf.differentiable (by norm_num) x).hasFDerivAt
    rw [inner_gradient_left, inner_smul_left, inner_gradient_left, hcomp.fderiv]
    simp only [conj_trivial, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change -(Δ (F ∘ f) x - t⁻¹ * ⟪gradient f x, gradient (F ∘ f) x⟫_ℝ) = _
  rw [hlap, hgrad, inner_smul_right, real_inner_self_eq_norm_sq,
    show (1 + f x / δ) ^ k = (1 + f x / δ) ^ (k - 1) * (1 + f x / δ) by
      simpa [sub_add_cancel] using Real.rpow_add hux (k - 1) 1,
    show (1 + f x / δ) ^ (k - 1) = (1 + f x / δ) ^ (k - 2) * (1 + f x / δ) by
      simpa [show k - 2 + 1 = k - 1 by ring] using Real.rpow_add hux (k - 2) 1]
  have hpos_fδ : 0 < f x + δ := by have := hf_nn x; linarith
  have hpos_r2 : 0 < (1 + f x / δ) ^ (k - 2) := Real.rpow_pos_of_pos hux _
  field_simp [hδ.ne', ht.ne', hpos_fδ.ne', hux.ne', hpos_r2.ne']; ring

/-- **Non-asymptotic upper bound on $\cp(\mu_t)$ for $C^2$ PL functions**
(`Lemma~\ref{lem:improved_asymptotic_poincaré_under_PL}`,
`eqn:non_asymptotic_poincare_constant_bound`, `main.tex:656–675`). -/
theorem poincareConstant_gibbsMeasure_le_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀)
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    {k : ℝ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (ht₀ : t < 2 * (r₀ ^ 2 / (2 * (plConstant f).toReal)) /
      ((plConstant f).toReal * L₀ +
        2 * (r₀ ^ 2 / (2 * (plConstant f).toReal)) * L₁ + 2 * k - 2)) :
    Measure.poincareConstant (gibbsMeasure f t) ≤
      ENNReal.ofReal
        (((plConstant f).toReal * t / k) /
          (1 - L₁ * t - (k - 1) * t / (r₀ ^ 2 / (2 * (plConstant f).toReal)) -
            (plConstant f).toReal * L₀ * t / (2 * (r₀ ^ 2 / (2 * (plConstant f).toReal)))) +
        (1 + (plConstant f).toReal * L₀ * t /
          ((r₀ ^ 2 / (2 * (plConstant f).toReal)) -
            (r₀ ^ 2 / (2 * (plConstant f).toReal)) * L₁ * t - (k - 1) * t -
            (plConstant f).toReal * L₀ * t / 2)) * (t / α)) := by
  by_cases hnt : Nontrivial E
  · have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
      integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
    let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
    have hf₀ : ContDiff ℝ 2 f₀ := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
    have htr_pl : plConstant f₀ = plConstant f := plConstant_translate_sub hbdd xStar
    rw [← poincareConstant_gibbsMeasure_translate_sub xStar t hint]
    rw [← htr_pl] at ht₀ ⊢
    have hinf_f : f xStar = sInf (Set.range f) := (huniq xStar).mpr rfl
    have hf₀_nn (z : E) : 0 ≤ f₀ z := by
      dsimp [f₀]; rw [hinf_f]; exact sub_nonneg.mpr (csInf_le hbdd ⟨xStar + z, rfl⟩)
    have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
    have hbdd₀ : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hf₀_nn z⟩
    have hinf_f₀ : sInf (Set.range f₀) = 0 :=
      le_antisymm (csInf_le hbdd₀ ⟨0, hf₀_zero⟩)
        (le_csInf ⟨0, ⟨0, hf₀_zero⟩⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ hf₀_nn z)
    have huniq₀ (z : E) : f₀ z = sInf (Set.range f₀) ↔ z = 0 := by
      rw [hinf_f₀]; dsimp [f₀]; rw [sub_eq_zero, hinf_f, huniq]; simp
    have hfd₀ : fderiv ℝ f₀ = fun w ↦ fderiv ℝ f (w + xStar) := by
      ext w u
      rw [show f₀ = fun y ↦ f (y + xStar) - f xStar from
        funext fun y ↦ by dsimp [f₀]; rw [add_comm], fderiv_sub_const, fderiv_comp_add_right]
    have hfd2₀ (z : E) : fderiv ℝ (fderiv ℝ f₀) z = fderiv ℝ (fderiv ℝ f) (xStar + z) := by
      rw [hfd₀, fderiv_comp_add_right, add_comm]
    have hgrad₀ (z : E) : gradient f₀ z = gradient f (xStar + z) := by
      rw [gradient, gradient, hfd₀, add_comm]
    have hlap₀ (z : E) : Δ f₀ z ≤ L₀ + L₁ * ‖gradient f₀ z‖ ^ 2 := by
      have h1 := hlap (xStar + z)
      rw [TauCeti.laplacian_eq_traceL f₀ z, hfd2₀, hgrad₀ z]
      rwa [TauCeti.laplacian_eq_traceL f (xStar + z)] at h1
    have hconv₀ : ∀ z ∈ Metric.ball (0 : E) r₀, ∀ v : E,
        α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f₀ z v⟫_ℝ := fun z hz v ↦ by
      have hcx := hconv (xStar + z) (by simpa [Metric.mem_ball, dist_eq_norm] using hz) v
      rw [inner_hessianOperator_eq_fderiv2 f] at hcx
      rwa [inner_hessianOperator_eq_fderiv2 f₀, hfd2₀]
    let cpl := (plConstant f₀).toReal
    have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd₀ (htr_pl ▸ hpl) huniq₀
    let δ := r₀ ^ 2 / (2 * cpl)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hden_t₀ : 0 < cpl * L₀ + 2 * δ * L₁ + 2 * k - 2 := by dsimp [cpl]; nlinarith
    have hlt_prod : t * (cpl * L₀ + 2 * δ * L₁ + 2 * k - 2) < 2 * δ :=
      (lt_div_iff₀ hden_t₀).mp ht₀
    let A := 1 / t - L₁ - (k - 1) / δ
    have hA_gt : cpl * L₀ / (2 * δ) < A := by
      dsimp [A]; rw [div_lt_iff₀ (by positivity : 0 < 2 * δ)]
      have h1 : (1 / t - L₁ - (k - 1) / δ) * (2 * δ) =
          (2 * δ - (2 * δ * L₁ + 2 * k - 2) * t) / t := by field_simp [ht.ne', hδ.ne']; ring
      rw [h1, lt_div_iff₀ ht]; nlinarith
    have hA_pos : 0 < A := lt_trans (by positivity) hA_gt
    let lam := A * (k / cpl) - k * L₀ / (2 * δ)
    have hlam : 0 < lam := by
      dsimp [lam]; rw [sub_pos]
      calc k * L₀ / (2 * δ) = (cpl * L₀ / (2 * δ)) * (k / cpl) := by field_simp [hcpl.ne']
        _ < A * (k / cpl) := mul_lt_mul_of_pos_right hA_gt (by positivity)
    let b := 1 + k * L₀ / (δ * lam)
    have hb : 0 < b := by dsimp [b]; positivity
    let W : E → ℝ := fun z ↦ (1 + f₀ z / δ) ^ k
    have hW1 (z : E) : 1 ≤ W z :=
      Real.one_le_rpow (by have := hf₀_nn z; linarith [div_nonneg (hf₀_nn z) hδ.le]) (by linarith)
    have hlyap : ∀ z : E,
        -(Δ W z - t⁻¹ * ⟪gradient f₀ z, gradient W z⟫_ℝ) ≥
          lam * (1 - b * (Metric.ball (0 : E) r₀).indicator (fun _ ↦ (1 : ℝ)) z) * W z := by
      intro z
      have hW_pos : 0 < W z := lt_of_lt_of_le zero_lt_one (hW1 z)
      have hfδ_pos : 0 < f₀ z + δ := by have := hf₀_nn z; linarith
      rw [ge_iff_le, gibbsGenerator_rpow_one_add_div hf₀ hδ ht hf₀_nn k z]
      refine mul_le_mul_of_nonneg_right ?_ hW_pos.le
      have h1 : A * (k * ‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) - k * L₀ / (f₀ z + δ) ≤
          (k / t - k * (k - 1) / (f₀ z + δ)) * (‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) -
            k * Δ f₀ z / (f₀ z + δ) := by
        have hlap_z := hlap₀ z
        have hdiv_lap : k * Δ f₀ z / (f₀ z + δ) ≤
            (k * L₀ + k * L₁ * ‖gradient f₀ z‖ ^ 2) / (f₀ z + δ) :=
          div_le_div_of_nonneg_right (by nlinarith) hfδ_pos.le
        have hdiv_k1 : k * (k - 1) / (f₀ z + δ) ≤ k * (k - 1) / δ :=
          div_le_div_of_nonneg_left (by nlinarith) hδ (by linarith [hf₀_nn z])
        have hcoeff : A * k ≤ k / t - k * L₁ - k * (k - 1) / (f₀ z + δ) := by
          dsimp [A]
          have : (1 / t - L₁ - (k - 1) / δ) * k = k / t - k * L₁ - k * (k - 1) / δ := by ring
          linarith
        have hmul_g := mul_le_mul_of_nonneg_right hcoeff
          (div_nonneg (sq_nonneg ‖gradient f₀ z‖) hfδ_pos.le)
        have hid : (k / t - k * L₁ - k * (k - 1) / (f₀ z + δ)) *
            (‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) - k * L₀ / (f₀ z + δ) =
            (k / t - k * (k - 1) / (f₀ z + δ)) * (‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) -
              (k * L₀ + k * L₁ * ‖gradient f₀ z‖ ^ 2) / (f₀ z + δ) := by ring
        have hid2 : A * k * (‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) =
            A * (k * ‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) := by ring
        linarith
      have hpl_z : (2 / cpl) * f₀ z ≤ ‖gradient f₀ z‖ ^ 2 := by
        have hp := sub_sInf_le_half_plConstant_mul_norm_gradient_sq (htr_pl ▸ hpl).ne z
        rw [hinf_f₀, sub_zero] at hp; dsimp [cpl]
        have hmul := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 / (plConstant f₀).toReal)
        have heq : 2 / (plConstant f₀).toReal * ((plConstant f₀).toReal / 2 * ‖gradient f₀ z‖ ^ 2) =
            ‖gradient f₀ z‖ ^ 2 := by dsimp [cpl] at hcpl; field_simp [hcpl.ne']
        linarith
      have h2 : A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) - k * L₀ / (f₀ z + δ) ≤
          A * (k * ‖gradient f₀ z‖ ^ 2 / (f₀ z + δ)) - k * L₀ / (f₀ z + δ) := by
        have hm := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpl_z (by positivity : 0 ≤ k))
            hfδ_pos.le) hA_pos.le
        have hid : A * (k * (2 / cpl * f₀ z) / (f₀ z + δ)) =
            A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) := by ring
        linarith
      by_cases hzK : z ∈ Metric.ball (0 : E) r₀
      · simp only [Set.indicator_of_mem hzK, mul_one]
        have hsub_b : lam * (1 - b) = -k * L₀ / δ := by
          dsimp [b]; field_simp [hlam.ne', hδ.ne']; ring
        have h0_le : 0 ≤ A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) :=
          mul_nonneg (by positivity) (div_nonneg (hf₀_nn z) hfδ_pos.le)
        have hL₀_le : k * L₀ / (f₀ z + δ) ≤ k * L₀ / δ :=
          div_le_div_of_nonneg_left (by positivity) hδ (by linarith [hf₀_nn z])
        calc lam * (1 - b) = 0 - k * L₀ / δ := by rw [hsub_b]; ring
          _ ≤ A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) - k * L₀ / (f₀ z + δ) := by linarith
          _ ≤ _ := le_trans h2 h1
      · simp only [Set.indicator_of_notMem hzK, mul_zero, sub_zero, mul_one]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hzK
        have hqg_z : δ ≤ f₀ z := by
          have hq := quadratic_growth_unique_minimizer hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀ z
          rw [sub_zero, hf₀_zero, sub_zero] at hq
          calc δ = 1 / (2 * cpl) * r₀ ^ 2 := by dsimp [δ]; ring
            _ ≤ 1 / (2 * cpl) * ‖z‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hzK 2) (by positivity)
            _ ≤ f₀ z := hq
        have hratio_ge : (1 / 2 : ℝ) ≤ f₀ z / (f₀ z + δ) := by
          rw [div_le_div_iff₀ two_pos hfδ_pos]; linarith
        have hL₀_le : k * L₀ / (f₀ z + δ) ≤ k * L₀ / (2 * δ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have hA_term : lam + k * L₀ / (2 * δ) ≤ A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) := by
          calc lam + k * L₀ / (2 * δ) = A * (2 * k / cpl) * (1 / 2) := by dsimp [lam]; ring
            _ ≤ A * (2 * k / cpl) * (f₀ z / (f₀ z + δ)) :=
              mul_le_mul_of_nonneg_left hratio_ge (by positivity)
        linarith
    have hint₀ : Integrable (fun z ↦ Real.exp (-f₀ z / t)) (volume : Measure E) :=
      integrable_exp_neg_div_of_plConstant_lt_top hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀ ht
    have hpi := poincareInequality_of_lyapunov hf₀ hint₀
      (contDiff_rpow_one_add_div hf₀ hδ hf₀_nn k) hW1 measurableSet_ball
      (div_nonneg ht.le hα.le)
      (fun h hh _ ↦ poincare_on_ball_gibbsMeasure hf₀ 0 hr₀ hα ht hint₀ hconv₀ hh)
      hlam hb hlyap
    have hpc := hpi.poincareConstant_le (C := ⟨lam⁻¹ + b * (t / α), by positivity⟩)
    have hden1 : 1 - L₁ * t - (k - 1) * t / δ - cpl * L₀ * t / (2 * δ) ≠ 0 := by
      have : A * t = 1 - L₁ * t - (k - 1) * t / δ := by dsimp [A]; field_simp [ht.ne']
      have : 0 < A * t - cpl * L₀ * t / (2 * δ) := by
        have hmul := mul_lt_mul_of_pos_right hA_gt ht
        have : cpl * L₀ / (2 * δ) * t = cpl * L₀ * t / (2 * δ) := by ring
        linarith
      linarith
    have hden2 : δ - δ * L₁ * t - (k - 1) * t - cpl * L₀ * t / 2 ≠ 0 := by
      rw [← show δ * (1 - L₁ * t - (k - 1) * t / δ - cpl * L₀ * t / (2 * δ)) =
        δ - δ * L₁ * t - (k - 1) * t - cpl * L₀ * t / 2 by field_simp [hδ.ne']]
      exact mul_ne_zero hδ.ne' hden1
    have halg : lam⁻¹ + b * (t / α) =
        (cpl * t / k) / (1 - L₁ * t - (k - 1) * t / δ - cpl * L₀ * t / (2 * δ)) +
          (1 + cpl * L₀ * t / (δ - δ * L₁ * t - (k - 1) * t - cpl * L₀ * t / 2)) * (t / α) := by
      dsimp [b, lam, A]; field_simp [hlam.ne', hδ.ne', ht.ne', hcpl.ne', hden1, hden2]
    rw [ENNReal.ofReal_eq_coe_nnreal (by rw [← halg]; positivity)]
    exact hpc.trans_eq (by congr 1; ext; exact halg)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpl0 : plConstant f = 0 := le_antisymm
      (plConstant_le_of_forall (C := 0) fun x ↦ by
        rw [Subsingleton.elim x xStar, (huniq xStar).mpr rfl]; simp) bot_le
    simp [hpl0] at ht₀; linarith

private lemma laplacian_le_mul_finrank_of_hessian_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) {β : ℝ}
    (hupper : ∀ x v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ≤ β * ‖v‖ ^ 2) (x : E) :
    Δ f x ≤ β * (Module.finrank ℝ E : ℝ) + 0 * ‖gradient f x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_traceL f x, TauCeti.traceL_apply, zero_mul, add_zero]
  have hterm (i) : fderiv ℝ (fderiv ℝ f) x (b i) (b i) ≤ β := by
    rw [← inner_hessianOperator_eq_fderiv2]
    simpa [b.norm_eq_one i] using hupper x (b i)
  calc ∑ i : Fin (Module.finrank ℝ E), fderiv ℝ (fderiv ℝ f) x (b i) (b i)
      ≤ ∑ _i : Fin (Module.finrank ℝ E), β := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = β * (Module.finrank ℝ E : ℝ) := by simp [mul_comm]

private lemma poincareConstant_gibbsMeasure_le_of_hessian_upper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {β r₀ t c C : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (ht : 0 < t) (hc1 : 1 ≤ c)
    (hupper : ∀ x v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ≤ β * ‖v‖ ^ 2)
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      (1 / (2 * (plConstant f).toReal)) * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    (ht_le : t ≤ (r₀ ^ 2 / (2 * (plConstant f).toReal)) /
      (c * (plConstant f).toReal * β * (Module.finrank ℝ E : ℝ)))
    (hs_bound : ∀ s : ℝ, 0 < s → s ≤ 1 / c → (3 + s) / (1 - s / 2) ≤ C) :
    Measure.poincareConstant (gibbsMeasure f t) ≤
      ENNReal.ofReal (C * (plConstant f).toReal * t) := by
  let cpl := (plConstant f).toReal
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let δ := r₀ ^ 2 / (2 * cpl)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hprod_le : c * cpl * β * d * t ≤ δ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < c * cpl * β * d)).mp ht_le; linarith
  have ht_le_1 : t ≤ δ / (cpl * β * d) := by
    rw [le_div_iff₀ (by positivity : 0 < cpl * β * d)]
    nlinarith [show 0 < cpl * β * d * t by positivity]
  have ht₀ : t < 2 * δ / (cpl * (β * d) + 2 * δ * 0 + 2 * 1 - 2) := by
    rw [show 2 * δ / (cpl * (β * d) + 2 * δ * 0 + 2 * 1 - 2) = 2 * (δ / (cpl * β * d)) by
      rw [show cpl * (β * d) + 2 * δ * 0 + 2 * 1 - 2 = cpl * β * d by ring]; ring]
    linarith [show 0 < δ / (cpl * β * d) by positivity]
  have hbound := poincareConstant_gibbsMeasure_le_of_pl hf hbdd hpl huniq
    (mul_pos hβ hd) le_rfl (laplacian_le_mul_finrank_of_hessian_le f hupper)
    (by positivity : 0 < 1 / (2 * cpl)) hr₀ hconv le_rfl ht ht₀
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  set s := cpl * β * d * t / δ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le : s ≤ 1 / c := by dsimp [s]; rw [div_le_div_iff₀ hδ hc]; linarith
  have hden : 0 < 1 - s / 2 := by linarith [hs_le.trans ((div_le_one hc).mpr hc1)]
  have hden2 : δ * 2 - cpl * t * β * d ≠ 0 := by
    have : s < 2 := by linarith
    dsimp [s] at this; rw [div_lt_iff₀ hδ] at this; linarith
  have hrhs :
      (cpl * t / 1) / (1 - 0 * t - (1 - 1) * t / δ - cpl * (β * d) * t / (2 * δ)) +
        (1 + cpl * (β * d) * t / (δ - δ * 0 * t - (1 - 1) * t - cpl * (β * d) * t / 2)) *
          (t / (1 / (2 * cpl))) =
      ((3 + s) / (1 - s / 2)) * cpl * t := by
    simp only [zero_mul, sub_zero, sub_self]
    dsimp [s]; field_simp [hδ.ne', hcpl.ne', hden.ne', hden2]; ring
  rw [hrhs]
  nlinarith [hs_bound s hs_pos hs_le, mul_pos hcpl ht]

/-- **Quantitative $8 \cpl t$ upper bound on $\cp(\mu_t)$ for $L$-smooth PL functions**
(`Remark~\ref{rmk:poincare_quantitative}`, `main.tex:688–692`,
at $t \le \delta / (\cpl \beta d)$). -/
theorem poincareConstant_gibbsMeasure_le_eight_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {β r₀ t : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (ht : 0 < t)
    (hupper : ∀ x v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ≤ β * ‖v‖ ^ 2)
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      (1 / (2 * (plConstant f).toReal)) * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    (ht_le : t ≤ (r₀ ^ 2 / (2 * (plConstant f).toReal)) /
      ((plConstant f).toReal * β * (Module.finrank ℝ E : ℝ))) :
    Measure.poincareConstant (gibbsMeasure f t) ≤
      ENNReal.ofReal (8 * (plConstant f).toReal * t) :=
  poincareConstant_gibbsMeasure_le_of_hessian_upper hf hbdd hpl huniq hβ hr₀ ht le_rfl
    hupper hconv (by simpa using ht_le) fun s _ hs ↦ by
      rw [div_one] at hs; rw [div_le_iff₀ (by linarith)]; linarith

/-- **Quantitative $5 \cpl t$ upper bound on $\cp(\mu_t)$ for $L$-smooth PL functions**
(`Remark~\ref{rmk:poincare_quantitative}`, `main.tex:688–692`,
at $t \le \delta / (4 \cpl \beta d)$). -/
theorem poincareConstant_gibbsMeasure_le_five_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {β r₀ t : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (ht : 0 < t)
    (hupper : ∀ x v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ≤ β * ‖v‖ ^ 2)
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      (1 / (2 * (plConstant f).toReal)) * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    (ht_le : t ≤ (r₀ ^ 2 / (2 * (plConstant f).toReal)) /
      (4 * (plConstant f).toReal * β * (Module.finrank ℝ E : ℝ))) :
    Measure.poincareConstant (gibbsMeasure f t) ≤
      ENNReal.ofReal (5 * (plConstant f).toReal * t) :=
  poincareConstant_gibbsMeasure_le_of_hessian_upper hf hbdd hpl huniq hβ hr₀ ht (by norm_num)
    hupper hconv ht_le fun s _ hs ↦ by rw [div_le_iff₀ (by linarith)]; linarith

/-- **Asymptotic upper bound on $t^{-1} \cp(\mu_t)$ for $C^2$ PL functions**
(`Lemma~\ref{lem:improved_asymptotic_poincaré_under_PL}`, `eqn:asymptotic_poincare_constant_bound`,
`main.tex:677–679`). -/
theorem limsup_inv_mul_poincareConstant_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2)) :
    limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
      (𝓝[>] 0) ≤ ENNReal.ofReal (lambdaMinHessian f xStar)⁻¹ := by
  let lamMin := lambdaMinHessian f xStar
  have hlamMin : 0 < lamMin := lambdaMinHessian_pos_of_plConstant_lt_top hf hbdd hpl huniq
  let cpl := (plConstant f).toReal
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hlap' (x : E) : Δ f x ≤ L + L * ‖gradient f x‖ ^ 2 := by linarith [hlap x]
  have halpha {α : ℝ} (hα : 0 < α) (hα_lt : α < lamMin) :
      limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
        (𝓝[>] 0) ≤ ENNReal.ofReal α⁻¹ := by
    have hcont_H : Continuous (TauCeti.hessianOperator f) :=
      (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
    obtain ⟨r₀, hr₀, hball_H⟩ := Metric.continuousAt_iff.mp (hcont_H.continuousAt (x := xStar))
      (lamMin - α) (by linarith)
    have hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
        α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ := fun x hx v ↦ by
      have hdist := hball_H (Metric.mem_ball.mp hx)
      rw [dist_eq_norm] at hdist
      have habs : |⟪v, TauCeti.hessianOperator f x v⟫_ℝ -
          ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ| ≤ (lamMin - α) * ‖v‖ ^ 2 := by
        rw [← inner_sub_right]
        calc |⟪v, TauCeti.hessianOperator f x v - TauCeti.hessianOperator f xStar v⟫_ℝ|
            ≤ ‖v‖ * ‖(TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar) v‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
          _ ≤ ‖v‖ * ((lamMin - α) * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v)) (norm_nonneg v)
          _ = (lamMin - α) * ‖v‖ ^ 2 := by ring
      linarith [(abs_le.mp habs).1, lambdaMinHessian_mul_norm_sq_le f xStar v]
    let δ := r₀ ^ 2 / (2 * cpl)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hk_bound (n : ℕ) :
        limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
          (𝓝[>] 0) ≤ ENNReal.ofReal (cpl / ((n : ℝ) + 1) + α⁻¹) := by
      let k : ℝ := (n : ℝ) + 1
      have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) n]
      let t₀ := 2 * δ / (cpl * L + 2 * δ * L + 2 * k - 2)
      have ht₀ : 0 < t₀ := by
        dsimp [t₀]; have : 0 < cpl * L + 2 * δ * L + 2 * k - 2 := by nlinarith
        positivity
      let B : ℝ → ℝ := fun t ↦
        (cpl / k) / (1 - L * t - (k - 1) * t / δ - cpl * L * t / (2 * δ)) +
          (1 + cpl * L * t / (δ - δ * L * t - (k - 1) * t - cpl * L * t / 2)) * α⁻¹
      have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 (cpl / k + α⁻¹)) := by
        have hc : ContinuousAt B 0 := by unfold B; fun_prop (disch := norm_num [hδ.ne'])
        have hlim : Tendsto B (𝓝 0) (𝓝 (cpl / k + α⁻¹)) := by simpa [B] using hc.tendsto
        exact hlim.mono_left nhdsWithin_le_nhds
      have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t) ≤
            ENNReal.ofReal (B t) := by
        filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht_mem
        have hpc := poincareConstant_gibbsMeasure_le_of_pl hf hbdd hpl huniq hL hL.le hlap'
          hα hr₀ hconv hk ht_mem.1 ht_mem.2
        calc ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t)
            ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal
                ((cpl * t / k) / (1 - L * t - (k - 1) * t / δ - cpl * L * t / (2 * δ)) +
                  (1 + cpl * L * t / (δ - δ * L * t - (k - 1) * t - cpl * L * t / 2)) *
                    (t / α)) :=
              mul_le_mul_of_nonneg_left hpc bot_le
          _ = ENNReal.ofReal (B t) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht_mem.1.le)]
              congr 1; dsimp [B]; field_simp [ht_mem.1.ne']
      exact (limsup_le_limsup hev_le).trans_eq
        ((ENNReal.continuous_ofReal.tendsto _).comp hB_tend).limsup_eq
    have htend_k : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cpl / ((n : ℝ) + 1) + α⁻¹))
        atTop (𝓝 (ENNReal.ofReal α⁻¹)) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa using ((tendsto_const_nhds (x := cpl)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
        (tendsto_const_nhds (x := α⁻¹))
    exact ge_of_tendsto htend_k (.of_forall hk_bound)
  have htend_α : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (lamMin * (1 - 1 / ((n : ℝ) + 2)))⁻¹)
      atTop (𝓝 (ENNReal.ofReal lamMin⁻¹)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.inv₀ ?_ hlamMin.ne')
    simpa using (tendsto_const_nhds (x := lamMin)).mul tendsto_one_sub_one_div_add_two
  refine ge_of_tendsto htend_α (.of_forall fun n ↦ ?_)
  have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self _ (by positivity)
  exact halpha (mul_pos hlamMin h1) (by nlinarith)

end NonAsymptoticAndAsymptoticUpperBounds

section BallisticPoincareLowerBoundAndMain

private lemma isSymmetric_hessianOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (TauCeti.hessianOperator f x).toLinearMap.IsSymmetric := fun u v ↦ by
  have hsa := (hf.contDiffAt (x := x)).isSelfAdjoint_hessianOperator
  simpa [hsa.adjoint_eq] using
    (ContinuousLinearMap.adjoint_inner_right (TauCeti.hessianOperator f x) u v).symm

private lemma hessianOperator_apply_eq_lambdaMinHessian_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) :
    ∃ v : E, ‖v‖ = 1 ∧
      TauCeti.hessianOperator f xStar v = lambdaMinHessian f xStar • v := by
  let H := TauCeti.hessianOperator f xStar
  let lam := lambdaMinHessian f xStar
  have hsymm : H.toLinearMap.IsSymmetric := isSymmetric_hessianOperator hf xStar
  obtain ⟨v, hv_norm, hv_ray⟩ := exists_unit_rayleigh_eq_lambdaMinHessian f xStar
  refine ⟨v, hv_norm, ?_⟩
  let u : E := lam • v - H v
  have hquad (ε : ℝ) :
      2 * ε * ‖u‖ ^ 2 ≤ ε ^ 2 * (⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2) := by
    have hlb := lambdaMinHessian_mul_norm_sq_le f xStar (v + ε • u)
    have hnorm_exp : ‖v + ε • u‖ ^ 2 = 1 + 2 * ε * ⟪u, v⟫_ℝ + ε ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hv_norm,
        real_inner_comm v u, mul_pow, sq_abs]
      ring
    have hH_exp : ⟪v + ε • u, H (v + ε • u)⟫_ℝ =
        lam + 2 * ε * ⟪u, H v⟫_ℝ + ε ^ 2 * ⟪u, H u⟫_ℝ := by
      have hcross : ⟪v, H u⟫_ℝ = ⟪u, H v⟫_ℝ := by
        calc ⟪v, H u⟫_ℝ = ⟪(H : E →ₗ[ℝ] E) v, u⟫_ℝ := (hsymm v u).symm
          _ = ⟪u, H v⟫_ℝ := real_inner_comm _ _
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        conj_trivial, hv_ray, hcross]
      ring
    rw [hnorm_exp, hH_exp] at hlb
    have hu_inner : ‖u‖ ^ 2 = lam * ⟪u, v⟫_ℝ - ⟪u, H v⟫_ℝ := by
      have hu_inner' : ⟪u, lam • v - H v⟫_ℝ = lam * ⟪u, v⟫_ℝ - ⟪u, H v⟫_ℝ := by
        rw [inner_sub_right, inner_smul_right]
      have hu_sq : ⟪u, lam • v - H v⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      exact hu_sq.symm.trans hu_inner'
    have hexp :
        2 * ε * ‖u‖ ^ 2 - ε ^ 2 * (⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2) =
          lam * (1 + 2 * ε * ⟪u, v⟫_ℝ + ε ^ 2 * ‖u‖ ^ 2) -
            (lam + 2 * ε * ⟪u, H v⟫_ℝ + ε ^ 2 * ⟪u, H u⟫_ℝ) := by
      rw [hu_inner]
      ring
    dsimp [lam] at hlb hexp ⊢
    linarith
  have hu0 : u = 0 := by
    by_contra hu_ne
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let M : ℝ := |⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2| + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := ‖u‖ ^ 2 / M
    have hε : 0 < ε := div_pos hu_pos hM
    have hq := hquad ε
    have hdiff_le : ⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2 ≤ M := by
      dsimp [M]; linarith [le_abs_self (⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2)]
    have hmul_le : ε ^ 2 * (⟪u, H u⟫_ℝ - lam * ‖u‖ ^ 2) ≤ ε ^ 2 * M :=
      mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg ε)
    have hεM : ε ^ 2 * M = ε * ‖u‖ ^ 2 := by dsimp [ε]; field_simp [hM.ne']
    nlinarith [mul_pos hε hu_pos]
  exact (sub_eq_zero.mp hu0).symm

private lemma integrable_norm_pow_mul_exp_neg_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ k * Real.exp (-a * ‖z‖ ^ 2)) (volume : Measure E) := by
  have hint_half : Integrable (fun z : E ↦ Real.exp (-(a / 2) * ‖z‖ ^ 2)) (volume : Measure E) := by
    refine Integrable.of_integral_ne_zero (ne_of_gt ?_)
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos ha)]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (half_pos ha)) _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun s : ℝ ↦ s ^ k * Real.exp (-(a / 2) * s ^ 2)).continuousOn
  have hpt_bound (z : E) :
      ‖z‖ ^ k * Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤
        max M ((2 / a) ^ k * (Nat.factorial k : ℝ)) := by
    by_cases hz1 : ‖z‖ ≤ 1
    · have hmem : ‖z‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg z, hz1⟩
      have hb := hM ‖z‖ hmem
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) k) (Real.exp_pos _).le)]
        at hb
      exact hb.trans (le_max_left _ _)
    · push Not at hz1
      have hsq_ge : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
      have harg_nonneg : 0 ≤ (a / 2) * ‖z‖ := by positivity
      have hpow_le : ((a / 2) * ‖z‖) ^ k / (Nat.factorial k : ℝ) ≤
          Real.exp ((a / 2) * ‖z‖) :=
        Real.pow_div_factorial_le_exp _ harg_nonneg k
      have hexp_mul : Real.exp ((a / 2) * ‖z‖) * Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hzk : ‖z‖ ^ k ≤ (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp ((a / 2) * ‖z‖) := by
        have h1 : ((a / 2) * ‖z‖) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((a / 2) * ‖z‖) :=
          ((div_le_iff₀ hfact_pos).mp hpow_le).trans_eq (mul_comm _ _)
        rw [mul_pow] at h1
        have hinv : (2 / a) ^ k * ((a / 2) ^ k * ‖z‖ ^ k) = ‖z‖ ^ k := by
          rw [← mul_assoc, ← mul_pow]
          have : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
          rw [this, one_pow, one_mul]
        calc ‖z‖ ^ k = (2 / a) ^ k * ((a / 2) ^ k * ‖z‖ ^ k) := hinv.symm
          _ ≤ (2 / a) ^ k * ((Nat.factorial k : ℝ) * Real.exp ((a / 2) * ‖z‖)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp ((a / 2) * ‖z‖) := by ring
      have hmul2 := mul_le_mul_of_nonneg_right hzk (Real.exp_pos (-(a / 2) * ‖z‖ ^ 2)).le
      have hmul3 : (2 / a) ^ k * (Nat.factorial k : ℝ) * Real.exp ((a / 2) * ‖z‖) *
          Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤ (2 / a) ^ k * (Nat.factorial k : ℝ) * 1 := by
        rw [mul_assoc ((2 / a) ^ k * (Nat.factorial k : ℝ))]
        exact mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      exact (hmul2.trans (by linarith)).trans (le_max_right _ _)
  let C₀ := max M ((2 / a) ^ k * (Nat.factorial k : ℝ))
  refine (hint_half.const_mul C₀).mono'
    ((continuous_norm.pow k).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) k) (Real.exp_pos _).le)]
  have hexp_split : Real.exp (-a * ‖z‖ ^ 2) =
      Real.exp (-(a / 2) * ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖z‖ ^ k * Real.exp (-a * ‖z‖ ^ 2)
      = (‖z‖ ^ k * Real.exp (-(a / 2) * ‖z‖ ^ 2)) * Real.exp (-(a / 2) * ‖z‖ ^ 2) := by
        rw [hexp_split]; ring
    _ ≤ C₀ * Real.exp (-(a / 2) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hpt_bound z) (Real.exp_pos _).le

private lemma gaussian_eigenvector_moments
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} (hH_symm : H.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) (hH_pos : ∀ z : E, c * ‖z‖ ^ 2 ≤ ⟪z, H z⟫_ℝ)
    {v : E} (hv_norm : ‖v‖ = 1) {lam : ℝ} (hlam_pos : 0 < lam) (hHv : H v = lam • v) :
    (∫ z : E, ⟪v, z⟫_ℝ * Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ) ∂(volume : Measure E)) = 0 ∧
    (∫ z : E, ⟪v, z⟫_ℝ ^ 2 * Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ) ∂(volume : Measure E)) =
      lam⁻¹ * gaussianHessianPartition H 1 := by
  let φ : E → ℝ := fun z ↦ Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ)
  have hint_φ : Integrable φ (volume : Measure E) := by
    simpa [φ] using integrable_exp_neg_div_two_mul_inner hc hH_pos zero_lt_one
  have hdom_k (k : ℕ) : Integrable (fun z : E ↦ ⟪v, z⟫_ℝ ^ k * φ z) (volume : Measure E) := by
    refine ((integrable_norm_pow_mul_exp_neg_mul_norm_sq (half_pos hc) k)).mono'
      (((continuous_const.inner continuous_id).pow k).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.inner H.continuous)))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hcs : |⟪v, z⟫_ℝ| ≤ ‖z‖ := by
      calc |⟪v, z⟫_ℝ| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
        _ = ‖z‖ := by rw [hv_norm, one_mul]
    have hexp_le : φ z ≤ Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
      dsimp [φ]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 / 2 : ℝ) * (c * ‖z‖ ^ 2) ≤ (1 / 2 : ℝ) * ⟪z, H z⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hH_pos z) (by positivity)
      linarith [show (1 / 2 : ℝ) * (c * ‖z‖ ^ 2) = (c / 2) * ‖z‖ ^ 2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcs k) hexp_le (Real.exp_pos _).le
      (pow_nonneg (norm_nonneg z) k)
  refine ⟨?_, ?_⟩
  · have hmp : MeasurePreserving (Neg.neg : E → E) (volume : Measure E) (volume : Measure E) :=
      Measure.measurePreserving_neg (volume : Measure E)
    have hemb : MeasurableEmbedding (Neg.neg : E → E) :=
      (Homeomorph.neg E).measurableEmbedding
    have hcomp := hmp.integral_comp hemb (fun z : E ↦ ⟪v, z⟫_ℝ * φ z)
    have hneg_eq : (fun z : E ↦ ⟪v, -z⟫_ℝ * φ (-z)) = fun z : E ↦ -(⟪v, z⟫_ℝ * φ z) := by
      ext z
      simp [φ, inner_neg_right]
    rw [hneg_eq, integral_neg] at hcomp
    linarith
  · have hquad_fd (z : E) :
        HasFDerivAt (fun w : E ↦ ⟪w, H w⟫_ℝ) ((2 : ℝ) • innerSL ℝ (H z)) z := by
      have hid : HasFDerivAt (fun w : E ↦ w) (ContinuousLinearMap.id ℝ E) z := hasFDerivAt_id z
      have hH_at : HasFDerivAt (fun w : E ↦ H w) H z := H.hasFDerivAt
      refine (hid.inner ℝ hH_at).congr_fderiv ?_
      ext w
      have hsym1 : ⟪w, H z⟫_ℝ = ⟪H z, w⟫_ℝ := real_inner_comm _ _
      have hsym2 : ⟪z, H w⟫_ℝ = ⟪H z, w⟫_ℝ := (hH_symm z w).symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, hsym1, hsym2]
      ring
    have hφ_fd (z : E) :
        HasFDerivAt φ ((-φ z) • innerSL ℝ (H z)) z := by
      have h1 := ((hquad_fd z).const_mul (-(1 / 2 : ℝ))).exp
      refine h1.congr_fderiv ?_
      ext w
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hφ_fv (z : E) : fderiv ℝ φ z v = -lam * ⟪v, z⟫_ℝ * φ z := by
      rw [(hφ_fd z).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hsym : ⟪H z, v⟫_ℝ = ⟪z, H v⟫_ℝ := by simpa using hH_symm z v
      rw [hsym, hHv, inner_smul_right, real_inner_comm z v]
      ring
    have hu_fv (z : E) : fderiv ℝ (fun w : E ↦ ⟪v, w⟫_ℝ) z v = 1 := by
      have hd : HasFDerivAt (fun w : E ↦ ⟪v, w⟫_ℝ) (innerSL ℝ v) z := (innerSL ℝ v).hasFDerivAt
      rw [hd.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun w : E ↦ ⟪v, w⟫_ℝ) (g := φ) (v := v)
      (by simpa [hu_fv] using hint_φ)
      (by
        have heq : (fun z : E ↦ ⟪v, z⟫_ℝ * fderiv ℝ φ z v) =
            fun z : E ↦ (-lam) * (⟪v, z⟫_ℝ ^ 2 * φ z) := by
          ext z; rw [hφ_fv z]; ring
        rw [heq]; exact (hdom_k 2).const_mul (-lam))
      (by simpa [pow_one] using hdom_k 1)
      (fun x _ ↦ ((innerSL ℝ v).differentiableAt))
      (fun x _ ↦ (hφ_fd x).differentiableAt)
    simp_rw [hφ_fv, hu_fv, one_mul] at hibp
    have hlhs : (∫ z : E, ⟪v, z⟫_ℝ * (-lam * ⟪v, z⟫_ℝ * φ z) ∂(volume : Measure E)) =
        (-lam) * ∫ z : E, ⟪v, z⟫_ℝ ^ 2 * φ z ∂(volume : Measure E) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ by ring)
    rw [hlhs] at hibp
    have hZ1 : ∫ z : E, φ z ∂(volume : Measure E) = gaussianHessianPartition H 1 := by
      simp [φ, gaussianHessianPartition_def]
    rw [hZ1] at hibp
    have hmul := congrArg ((-lam)⁻¹ * ·) hibp
    have hlam_ne : (-lam) ≠ 0 := neg_ne_zero.mpr hlam_pos.ne'
    have hlhs2 : (-lam)⁻¹ * ((-lam) * ∫ z : E, ⟪v, z⟫_ℝ ^ 2 * φ z ∂(volume : Measure E)) =
        ∫ z : E, ⟪v, z⟫_ℝ ^ 2 * φ z ∂(volume : Measure E) := by
      rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
    rw [hlhs2] at hmul
    calc ∫ z : E, ⟪v, z⟫_ℝ ^ 2 * φ z ∂(volume : Measure E)
        = (-lam)⁻¹ * -gaussianHessianPartition H 1 := hmul
      _ = lam⁻¹ * gaussianHessianPartition H 1 := by ring

private lemma tendsto_inv_mul_variance_linear_gibbsMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ * variance (fun x : E ↦ ⟪(hessianOperator_apply_eq_lambdaMinHessian_smul hf 0).choose,
          x⟫_ℝ) (gibbsMeasure f t))
      (𝓝[>] 0) (𝓝 (lambdaMinHessian f 0)⁻¹) := by
  let v := (hessianOperator_apply_eq_lambdaMinHessian_smul hf 0).choose
  have hv_norm : ‖v‖ = 1 :=
    (hessianOperator_apply_eq_lambdaMinHessian_smul hf 0).choose_spec.1
  have hHv : TauCeti.hessianOperator f 0 v = lambdaMinHessian f 0 • v :=
    (hessianOperator_apply_eq_lambdaMinHessian_smul hf 0).choose_spec.2
  let H := TauCeti.hessianOperator f 0
  let lam := lambdaMinHessian f 0
  have hlam : 0 < lam := lambdaMinHessian_pos_of_plConstant_lt_top hf hbdd hpl huniq
  let cpl := (plConstant f).toReal
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hH_symm : H.toLinearMap.IsSymmetric := isSymmetric_hessianOperator hf 0
  have hH_lb : ∀ z : E, cpl⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, H z⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  have hZ1_pos : 0 < gaussianHessianPartition H 1 :=
    gaussianHessianPartition_pos (inv_pos.mpr hcpl) hH_lb zero_lt_one
  have hmin : IsMinOn f Set.univ (0 : E) := by
    intro y _; rw [(huniq 0).mpr rfl]; exact csInf_le hbdd ⟨y, rfl⟩
  have hgrad0 : gradient f 0 = 0 := by
    rw [gradient, (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  let a : ℝ → ℝ := fun t ↦ gaussianHessianPartition H t / gibbsPartition f t
  have ha_tend : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    have h1 := tendsto_gibbsPartition_div_gaussianHessianPartition hf hbdd hpl huniq hf0
    simpa [a] using h1.inv₀ one_ne_zero
  let I_k (k : ℕ) (t : ℝ) : ℝ :=
    ∫ z : E, ⟪v, z⟫_ℝ ^ k * Real.exp (-f (Real.sqrt t • z) / t) ∂(volume : Measure E)
  have hI_tend (k : ℕ) :
      Tendsto (I_k k) (𝓝[>] 0)
        (𝓝 (∫ z : E, ⟪v, z⟫_ℝ ^ k * Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ) ∂(volume : Measure E))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : E ↦ ‖z‖ ^ k * Real.exp (-(1 / (2 * cpl)) * ‖z‖ ^ 2))
      (eventually_of_mem self_mem_nhdsWithin fun t (_ht : 0 < t) ↦
        (((continuous_const.inner continuous_id).pow k).mul
          (Real.continuous_exp.comp
            (((hf.continuous.comp
              (continuous_const.smul continuous_id)).neg).div_const t))).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        .of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          have hcs : |⟪v, z⟫_ℝ| ≤ ‖z‖ := by
            calc |⟪v, z⟫_ℝ| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm v z
              _ = ‖z‖ := by rw [hv_norm, one_mul]
          have hqg := quadratic_growth_unique_minimizer hf hbdd hpl huniq (Real.sqrt t • z)
          rw [sub_zero, hf0, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr ht), mul_pow, Real.sq_sqrt ht.le] at hqg
          have hdiv : -f (Real.sqrt t • z) / t ≤ -(1 / (2 * cpl)) * ‖z‖ ^ 2 := by
            have h1 : (1 / (2 * cpl)) * ‖z‖ ^ 2 ≤ f (Real.sqrt t • z) / t :=
              (le_div_iff₀ ht).mpr (by
                calc (1 / (2 * cpl)) * ‖z‖ ^ 2 * t = (1 / (2 * cpl)) * (t * ‖z‖ ^ 2) := by ring
                  _ ≤ f (Real.sqrt t • z) := hqg)
            calc -f (Real.sqrt t • z) / t = -(f (Real.sqrt t • z) / t) := neg_div _ _
              _ ≤ -((1 / (2 * cpl)) * ‖z‖ ^ 2) := neg_le_neg h1
              _ = -(1 / (2 * cpl)) * ‖z‖ ^ 2 := by ring
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcs k) (Real.exp_le_exp.mpr hdiv)
            (Real.exp_pos _).le (pow_nonneg (norm_nonneg z) k))
      (integrable_norm_pow_mul_exp_neg_mul_norm_sq (by positivity) k)
      (.of_forall fun z ↦ ?_)
    refine tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp ?_)
    have hdiff_tend :
        Tendsto (fun t : ℝ ↦ (-f (Real.sqrt t • z) / t) - (-(1 / 2) * ⟪z, H z⟫_ℝ))
          (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hmod := tendsto_hessianModulus_zero hf 0
      rw [Metric.tendsto_nhdsWithin_nhds] at hmod
      by_cases hz0 : z = 0
      · refine ⟨1, zero_lt_one, fun {t} _ _ ↦ ?_⟩
        simp [hz0, hf0, hε]
      · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
        obtain ⟨δ₁, hδ₁, hmod_δ⟩ := hmod (ε / ‖z‖ ^ 2) (div_pos hε hz_pos)
        let δ := min 1 ((δ₁ / (‖z‖ + 1)) ^ 2)
        refine ⟨δ, lt_min zero_lt_one (sq_pos_of_pos (div_pos hδ₁ (by positivity))),
          fun {t} ht_pos ht_dist ↦ ?_⟩
        rw [mem_Ioi] at ht_pos
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
        have ht_lt : t < (δ₁ / (‖z‖ + 1)) ^ 2 := lt_of_lt_of_le ht_dist (min_le_right _ _)
        have hsqrt_lt : Real.sqrt t < δ₁ / (‖z‖ + 1) := by
          rw [← Real.sqrt_sq (div_nonneg hδ₁.le (by positivity))]
          exact Real.sqrt_lt_sqrt ht_pos.le ht_lt
        have hr_pos : 0 < Real.sqrt t * (‖z‖ + 1) := by positivity
        have hr_lt : Real.sqrt t * (‖z‖ + 1) < δ₁ := by
          calc Real.sqrt t * (‖z‖ + 1) < (δ₁ / (‖z‖ + 1)) * (‖z‖ + 1) :=
                mul_lt_mul_of_pos_right hsqrt_lt (by positivity)
            _ = δ₁ := div_mul_cancel₀ _ (by positivity)
        have hmem_ball : Real.sqrt t • z ∈ Metric.ball (0 : E) (Real.sqrt t * (‖z‖ + 1)) := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr ht_pos)]
          nlinarith [norm_nonneg z, Real.sqrt_pos.mpr ht_pos]
        have htay := abs_sub_half_inner_hessianOperator_le hf hgrad0 hmem_ball
        rw [sub_zero, hf0, sub_zero] at htay
        have hbil : ⟪Real.sqrt t • z, H (Real.sqrt t • z)⟫_ℝ = t * ⟪z, H z⟫_ℝ := by
          rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
          calc Real.sqrt t * (Real.sqrt t * ⟪z, H z⟫_ℝ) = Real.sqrt t ^ 2 * ⟪z, H z⟫_ℝ := by ring
            _ = t * ⟪z, H z⟫_ℝ := by rw [Real.sq_sqrt ht_pos.le]
        have hnorm_sq : ‖Real.sqrt t • z‖ ^ 2 = t * ‖z‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ht_pos), mul_pow,
            Real.sq_sqrt ht_pos.le]
        rw [hbil, hnorm_sq] at htay
        have hρ_lt : hessianModulus f 0 (Real.sqrt t * (‖z‖ + 1)) < ε / ‖z‖ ^ 2 := by
          have hb := hmod_δ hr_pos (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt)
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg (hessianModulus_nonneg hf 0 hr_pos)] at hb
        have heq_diff : (-f (Real.sqrt t • z) / t) - (-(1 / 2) * ⟪z, H z⟫_ℝ) =
            -(f (Real.sqrt t • z) - (1 / 2) * (t * ⟪z, H z⟫_ℝ)) / t := by
          field_simp [ht_pos.ne']; ring
        rw [Real.dist_eq, sub_zero, heq_diff, abs_div, abs_neg, abs_of_pos ht_pos,
          div_lt_iff₀ ht_pos]
        calc |f (Real.sqrt t • z) - (1 / 2) * (t * ⟪z, H z⟫_ℝ)|
            ≤ (hessianModulus f 0 (Real.sqrt t * (‖z‖ + 1)) / 2) * (t * ‖z‖ ^ 2) := htay
          _ < ((ε / ‖z‖ ^ 2) / 2) * (t * ‖z‖ ^ 2) := by
              nlinarith [mul_pos ht_pos hz_pos]
          _ = (ε / 2) * t := by field_simp [hz_pos.ne']
          _ < ε * t := by nlinarith
    simpa [sub_eq_add_neg] using hdiff_tend.add_const (-(1 / 2) * ⟪z, H z⟫_ℝ)
  have hvar_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * variance (fun x : E ↦ ⟪v, x⟫_ℝ) (gibbsMeasure f t) =
        (a t / gaussianHessianPartition H 1) * I_k 2 t -
          ((a t / gaussianHessianPartition H 1) * I_k 1 t) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint : Integrable (fun x : E ↦ Real.exp (-f x / t)) (volume : Measure E) :=
      integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
    have _ : IsProbabilityMeasure (gibbsMeasure f t) := isProbabilityMeasure_gibbsMeasure hint
    let r := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.mpr ht
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
    have hmap : Measure.map (r • ·) (volume : Measure E) =
        ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
      rw [Measure.map_addHaar_smul (volume : Measure E) hr.ne']
      congr 2; rw [abs_of_pos (inv_pos.mpr (pow_pos hr _))]
    have hemb : MeasurableEmbedding (r • · : E → E) :=
      (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
    have hscale (k : ℕ) :
        (∫ x : E, ⟪v, x⟫_ℝ ^ k * Real.exp (-f x / t) ∂(volume : Measure E)) =
          r ^ (Module.finrank ℝ E + k) * I_k k t := by
      have hint_map := hemb.integral_map (μ := (volume : Measure E))
        (fun x : E ↦ ⟪v, x⟫_ℝ ^ k * Real.exp (-f x / t))
      rw [hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _)), smul_eq_mul] at hint_map
      have hcomp :
          (fun z : E ↦ ⟪v, r • z⟫_ℝ ^ k * Real.exp (-f (r • z) / t)) =
            fun z : E ↦ r ^ k * (⟪v, z⟫_ℝ ^ k * Real.exp (-f (r • z) / t)) := by
        ext z; rw [inner_smul_right, mul_pow]; ring
      rw [hcomp, integral_const_mul] at hint_map
      have hmul := congrArg (r ^ Module.finrank ℝ E * ·) hint_map
      have hrd_ne : r ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hr.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hrd_ne, one_mul] at hmul
      rw [hmul, pow_add]; ring
    have hmom_int (k : ℕ) :
        Integrable (fun x : E ↦ ⟪v, x⟫_ℝ ^ k) (gibbsMeasure f t) := by
      rw [gibbsMeasure_def, integrable_tilted_iff hint]
      simp_rw [smul_eq_mul]
      refine ((integrable_norm_pow_mul_exp_neg_mul_norm_sq
        (by positivity : 0 < 1 / (2 * cpl * t)) k)).mono'
        ((Real.continuous_exp.comp (hf.continuous.neg.div_const t)).mul
          ((continuous_const.inner continuous_id).pow k)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_comm]
      have hcs : |⟪v, x⟫_ℝ| ≤ ‖x‖ := by
        calc |⟪v, x⟫_ℝ| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
          _ = ‖x‖ := by rw [hv_norm, one_mul]
      have hqg := quadratic_growth_unique_minimizer hf hbdd hpl huniq x
      rw [sub_zero, hf0, sub_zero] at hqg
      have hdiv : -f x / t ≤ -(1 / (2 * cpl * t)) * ‖x‖ ^ 2 := by
        have h1 : (1 / (2 * cpl * t)) * ‖x‖ ^ 2 ≤ f x / t :=
          (le_div_iff₀ ht).mpr (by
            calc (1 / (2 * cpl * t)) * ‖x‖ ^ 2 * t = (1 / (2 * cpl)) * ‖x‖ ^ 2 := by
                  field_simp [hcpl.ne', ht.ne']
              _ ≤ f x := hqg)
        calc -f x / t = -(f x / t) := neg_div _ _
          _ ≤ -((1 / (2 * cpl * t)) * ‖x‖ ^ 2) := neg_le_neg h1
          _ = -(1 / (2 * cpl * t)) * ‖x‖ ^ 2 := by ring
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcs k) (Real.exp_le_exp.mpr hdiv)
        (Real.exp_pos _).le (pow_nonneg (norm_nonneg x) k)
    have hmem2 : MemLp (fun x : E ↦ ⟪v, x⟫_ℝ) 2 (gibbsMeasure f t) := by
      have haes : AEStronglyMeasurable (fun x : E ↦ ⟪v, x⟫_ℝ) (gibbsMeasure f t) :=
        (continuous_const.inner continuous_id).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq haes]
      exact hmom_int 2
    have hgibbs_mom (k : ℕ) :
        (∫ x : E, ⟪v, x⟫_ℝ ^ k ∂(gibbsMeasure f t)) =
          (gibbsPartition f t)⁻¹ * (r ^ (Module.finrank ℝ E + k) * I_k k t) := by
      rw [gibbsMeasure_def, integral_tilted, ← hscale k, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, gibbsPartition_def, div_eq_mul_inv]; ring
    have hrpow : r ^ Module.finrank ℝ E = t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      dsimp [r]; rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; ring_nf
    have hZ_rel : (gibbsPartition f t)⁻¹ * r ^ Module.finrank ℝ E =
        a t / gaussianHessianPartition H 1 := by
      dsimp [a]
      rw [gaussianHessianPartition_eq_rpow_mul H ht, hrpow]
      have hZ_ne : gibbsPartition f t ≠ 0 := (gibbsPartition_pos hint).ne'
      field_simp [hZ_ne, hZ1_pos.ne']
    rw [variance_eq_sub hmem2]
    dsimp [Pi.pow_apply]
    have hm1 : (∫ x : E, ⟪v, x⟫_ℝ ∂(gibbsMeasure f t)) =
        ∫ x : E, ⟪v, x⟫_ℝ ^ 1 ∂(gibbsMeasure f t) := by simp only [pow_one]
    rw [hgibbs_mom 2, hm1, hgibbs_mom 1]
    have h1_simpl :
        (gibbsPartition f t)⁻¹ * (r ^ (Module.finrank ℝ E + 1) * I_k 1 t) =
          r * ((a t / gaussianHessianPartition H 1) * I_k 1 t) := by
      rw [pow_add, pow_one, ← hZ_rel]; ring
    have h2_simpl :
        (gibbsPartition f t)⁻¹ * (r ^ (Module.finrank ℝ E + 2) * I_k 2 t) =
          t * ((a t / gaussianHessianPartition H 1) * I_k 2 t) := by
      rw [pow_add, hr_sq, ← hZ_rel]; ring
    rw [h1_simpl, h2_simpl, mul_pow, hr_sq]
    field_simp [ht.ne']
  obtain ⟨hG1, hG2⟩ := gaussian_eigenvector_moments hH_symm (inv_pos.mpr hcpl) hH_lb
    hv_norm hlam hHv
  have hlim_rhs :
      Tendsto
        (fun t : ℝ ↦
          (a t / gaussianHessianPartition H 1) * I_k 2 t -
            ((a t / gaussianHessianPartition H 1) * I_k 1 t) ^ 2)
        (𝓝[>] 0)
        (𝓝 ((1 / gaussianHessianPartition H 1) *
            (∫ z : E, ⟪v, z⟫_ℝ ^ 2 * Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ) ∂(volume : Measure E)) -
          ((1 / gaussianHessianPartition H 1) *
            (∫ z : E, ⟪v, z⟫_ℝ ^ 1 *
              Real.exp (-(1 / 2) * ⟪z, H z⟫_ℝ) ∂(volume : Measure E))) ^ 2)) :=
    ((ha_tend.div_const (gaussianHessianPartition H 1)).mul (hI_tend 2)).sub
      (((ha_tend.div_const (gaussianHessianPartition H 1)).mul (hI_tend 1)).pow 2)
  have hlim_val :
      (1 / gaussianHessianPartition H 1) * (lam⁻¹ * gaussianHessianPartition H 1) -
        ((1 / gaussianHessianPartition H 1) * 0) ^ 2 = lam⁻¹ := by
    field_simp [hZ1_pos.ne']; ring
  simp only [pow_one] at hlim_rhs
  rw [hG1, hG2, hlim_val] at hlim_rhs
  exact hlim_rhs.congr' (hvar_eq.mono fun _ ht ↦ ht.symm)

/-- **Asymptotic lower bound on $t^{-1} \cp(\mu_t)$ for $C^2$ PL functions**
(`Theorem~\ref{thm:main_poincare}`, `main.tex:698–735`):
$\lambda_{\min}(\nabla^2 f(x_\star))^{-1} \le \liminf_{t \to 0^+} t^{-1} \cp(\mu_t)$. -/
theorem inv_lambdaMinHessian_le_ballisticPoincareConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar) :
    ENNReal.ofReal (lambdaMinHessian f xStar)⁻¹ ≤ ballisticPoincareConstant f := by
  let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
  have hf₀ : ContDiff ℝ 2 f₀ := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have htr_pl : plConstant f₀ = plConstant f := plConstant_translate_sub hbdd xStar
  have hinf_f : f xStar = sInf (Set.range f) := (huniq xStar).mpr rfl
  have hf₀_nn (z : E) : 0 ≤ f₀ z := by
    dsimp [f₀]; rw [hinf_f]; exact sub_nonneg.mpr (csInf_le hbdd ⟨xStar + z, rfl⟩)
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hbdd₀ : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hf₀_nn z⟩
  have hinf_f₀ : sInf (Set.range f₀) = 0 :=
    le_antisymm (csInf_le hbdd₀ ⟨0, hf₀_zero⟩)
      (le_csInf ⟨0, ⟨0, hf₀_zero⟩⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ hf₀_nn z)
  have huniq₀ (z : E) : f₀ z = sInf (Set.range f₀) ↔ z = 0 := by
    rw [hinf_f₀]; dsimp [f₀]; rw [sub_eq_zero, hinf_f, huniq]; simp
  have hH_eq : TauCeti.hessianOperator f₀ 0 = TauCeti.hessianOperator f xStar := by
    ext u; apply ext_inner_right ℝ; intro w
    rw [TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left]
    have hfd1 : fderiv ℝ f₀ = fun z ↦ fderiv ℝ f (z + xStar) := by
      ext z y
      rw [show f₀ = fun q ↦ f (q + xStar) - f xStar from
        funext fun q ↦ by dsimp [f₀]; rw [add_comm], fderiv_sub_const, fderiv_comp_add_right]
    rw [hfd1, fderiv_comp_add_right, zero_add]
  have hlam_eq : lambdaMinHessian f₀ 0 = lambdaMinHessian f xStar := by
    simp [lambdaMinHessian_def, hH_eq]
  have hball_eq : ballisticPoincareConstant f₀ = ballisticPoincareConstant f := by
    rw [ballisticPoincareConstant_def, ballisticPoincareConstant_def]
    refine liminf_congr (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    have hint := integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
    rw [poincareConstant_gibbsMeasure_translate_sub xStar t hint]
  rw [← hlam_eq, ← hball_eq, ballisticPoincareConstant_def]
  let v := (hessianOperator_apply_eq_lambdaMinHessian_smul hf₀ 0).choose
  have hv_norm : ‖v‖ = 1 :=
    (hessianOperator_apply_eq_lambdaMinHessian_smul hf₀ 0).choose_spec.1
  have hlim_var := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_inv_mul_variance_linear_gibbsMeasure hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀ hf₀_zero)
  rw [← hlim_var.liminf_eq]
  refine liminf_le_liminf (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  by_cases htop : Measure.poincareConstant (gibbsMeasure f₀ t) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ht))]
    exact le_top
  · lift Measure.poincareConstant (gibbsMeasure f₀ t) to ℝ≥0 using htop with CP hCP
    have hpi : Measure.PoincareInequality (gibbsMeasure f₀ t) CP :=
      Measure.poincareConstant_le_iff.mp hCP.symm.le
    have hint₀ := integrable_exp_neg_div_of_plConstant_lt_top hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀ ht
    have _ : IsProbabilityMeasure (gibbsMeasure f₀ t) := isProbabilityMeasure_gibbsMeasure hint₀
    let cpl := (plConstant f₀).toReal
    have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd₀ (htr_pl ▸ hpl) huniq₀
    have hmem2 : MemLp (fun x : E ↦ ⟪v, x⟫_ℝ) 2 (gibbsMeasure f₀ t) := by
      have haes : AEStronglyMeasurable (fun x : E ↦ ⟪v, x⟫_ℝ) (gibbsMeasure f₀ t) :=
        (continuous_const.inner continuous_id).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq haes, gibbsMeasure_def, integrable_tilted_iff hint₀]
      simp_rw [smul_eq_mul]
      refine ((integrable_norm_pow_mul_exp_neg_mul_norm_sq
        (by positivity : 0 < 1 / (2 * cpl * t)) 2)).mono'
        ((Real.continuous_exp.comp (hf₀.continuous.neg.div_const t)).mul
          ((continuous_const.inner continuous_id).pow 2)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_comm]
      have hcs : |⟪v, x⟫_ℝ| ≤ ‖x‖ := by
        calc |⟪v, x⟫_ℝ| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
          _ = ‖x‖ := by rw [hv_norm, one_mul]
      have hqg := quadratic_growth_unique_minimizer hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀ x
      rw [sub_zero, hf₀_zero, sub_zero] at hqg
      have hdiv : -f₀ x / t ≤ -(1 / (2 * cpl * t)) * ‖x‖ ^ 2 := by
        have h1 : (1 / (2 * cpl * t)) * ‖x‖ ^ 2 ≤ f₀ x / t :=
          (le_div_iff₀ ht).mpr (by
            calc (1 / (2 * cpl * t)) * ‖x‖ ^ 2 * t = (1 / (2 * cpl)) * ‖x‖ ^ 2 := by
                  field_simp [hcpl.ne', ht.ne']
              _ ≤ f₀ x := hqg)
        calc -f₀ x / t = -(f₀ x / t) := neg_div _ _
          _ ≤ -((1 / (2 * cpl * t)) * ‖x‖ ^ 2) := neg_le_neg h1
          _ = -(1 / (2 * cpl * t)) * ‖x‖ ^ 2 := by ring
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcs 2) (Real.exp_le_exp.mpr hdiv)
        (Real.exp_pos _).le (pow_nonneg (norm_nonneg x) 2)
    have hd_eq (x : E) : ‖fderiv ℝ (fun y : E ↦ ⟪v, y⟫_ℝ) x‖ = 1 := by
      change ‖fderiv ℝ (⇑(innerSL ℝ v)) x‖ = 1
      rw [((innerSL ℝ v).hasFDerivAt (x := x)).fderiv, innerSL_apply_norm, hv_norm]
    have hmem_d :
        MemLp (fun x : E ↦ ‖fderiv ℝ (fun y : E ↦ ⟪v, y⟫_ℝ) x‖) 2 (gibbsMeasure f₀ t) := by
      simp_rw [hd_eq]; exact memLp_const (1 : ℝ)
    have happ := hpi.apply (fun x : E ↦ ⟪v, x⟫_ℝ) (innerSL ℝ v).contDiff hmem2 hmem_d
    simp_rw [hd_eq] at happ
    simp only [one_pow, integral_const, probReal_univ, one_smul, mul_one] at happ
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left happ (inv_nonneg.mpr ht.le))

/-- **Ballistic Poincaré constant of Polyak–Łojasiewicz functions**
(`Theorem~\ref{thm:main_poincare}`, `main.tex:172–182`):
if $f \in C^2(E)$ has a unique global minimizer $x_\star$, $\cpl(f) < \infty$, and
$\Delta f \le L(1 + \|\nabla f\|^2)$, then
$\lim_{t \to 0^+} t^{-1} \cp(\mu_t) = \lambda_{\min}(\nabla^2 f(x_\star))^{-1}$. -/
theorem hasBallisticPoincareLimit_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2)) :
    HasBallisticPoincareLimit f (lambdaMinHessian f xStar)⁻¹ := by
  rw [hasBallisticPoincareLimit_def]
  exact tendsto_of_le_liminf_of_limsup_le
    (inv_lambdaMinHessian_le_ballisticPoincareConstant hf hbdd hpl huniq)
    (limsup_inv_mul_poincareConstant_le hf hbdd hpl huniq hL hlap)

/-- Exact formula $\cap(f) = \lambda_{\min}(\nabla^2 f(x_\star))^{-1}$ in `ℝ≥0∞`
(`Theorem~\ref{thm:main_poincare}`, `main.tex:179–180`). -/
theorem ballisticPoincareConstant_eq_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2)) :
    ballisticPoincareConstant f = ENNReal.ofReal (lambdaMinHessian f xStar)⁻¹ :=
  (hasBallisticPoincareLimit_of_pl hf hbdd hpl huniq hL hlap).liminf_eq

end BallisticPoincareLowerBoundAndMain

end Papers.arxiv_2411_11415
