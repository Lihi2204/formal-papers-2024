module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SmoothingBounds

/-!
# A Priori Joint Lipschitz Estimate for Smoothing KKT Roots

Uniform a priori joint Lipschitz estimate in $(x, \sqrt{r})$, independent of the penalty parameter
$\rho > 0$, for nearby roots $(y, s)$ of `sbalMapC` around a strongly regular lower-level KKT pair
$(\bar{x}, \bar{y}, \bar{u})$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.apriori_smoothing_root_lipschitz`: uniform a priori
  Lipschitz bound in $(x, \sqrt{r})$ for nearby roots of `sbalMapC`, independent of $\rho > 0$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 3.1 (`\label{implicit-c}`, lines 1454-1592).

## Formalization Notes

- The source Theorem 3.1 claims Lipschitz continuity in $(x, r, \rho)$; in fact a nearby smoothing
  root $(y_r^\rho(x), s_r^\rho(x))$ is jointly Lipschitz in $(x, \sqrt{r})$ and only
  $\frac{1}{2}$-Hölder continuous in $r$ at $r = 0^+$, proved via the `σ = √r` parameterization in
  `apriori_smoothing_root_lipschitz`. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma lpNormMax {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (u : WithLp 2 (A × B)) : ‖u.ofLp.1‖ ≤ ‖u‖ ∧ ‖u.ofLp.2‖ ≤ ‖u‖ := by
  have h1 : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 u]; exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 u]; exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2⟩

private lemma quadAbsorb {c A B t r : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : c * t ^ 2 ≤ A * r * t + B * r ^ 2) :
    t ≤ (max A 0 / c + Real.sqrt (max B 0 / c + 1)) * r := by
  set K := max A 0 / c + Real.sqrt (max B 0 / c + 1)
  have hA : A ≤ max A 0 := le_max_left _ _
  have hB : B ≤ max B 0 := le_max_left _ _
  have hAnn : 0 ≤ max A 0 / c := div_nonneg (le_max_right _ _) hc.le
  have hS_nn : 0 ≤ Real.sqrt (max B 0 / c + 1) := Real.sqrt_nonneg _
  have hS_sq : Real.sqrt (max B 0 / c + 1) ^ 2 = max B 0 / c + 1 := Real.sq_sqrt (by positivity)
  by_contra hlt; push Not at hlt
  have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (by positivity) hr) hlt
  have h1 : c * t ^ 2 ≤ max A 0 * r * t + max B 0 * r ^ 2 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hr) ht)
      (mul_le_mul_of_nonneg_right hB (sq_nonneg r)))
  have h2 : t ^ 2 ≤ (max A 0 / c) * r * t + (max B 0 / c) * r ^ 2 := by
    calc t ^ 2 = (c * t ^ 2) / c := by field_simp [hc.ne']
      _ ≤ (max A 0 * r * t + max B 0 * r ^ 2) / c := div_le_div_of_nonneg_right h1 hc.le
      _ = (max A 0 / c) * r * t + (max B 0 / c) * r ^ 2 := by ring
  have h3 : (max A 0 / c) * r + Real.sqrt (max B 0 / c + 1) * r < t := by
    simpa [K, add_mul] using hlt
  have ht1 : Real.sqrt (max B 0 / c + 1) * r ≤ t := by nlinarith [mul_nonneg hAnn hr]
  have h_sq_gt : (max B 0 / c + 1) * r ^ 2 ≤ Real.sqrt (max B 0 / c + 1) * r * t := by
    nlinarith [mul_nonneg hS_nn hr]
  have h4 : (max B 0 / c) * r ^ 2 ≤ (max B 0 / c + 1) * r ^ 2 := by nlinarith [sq_nonneg r]
  nlinarith [ht_pos]

private lemma quadCombine {cH η CN m M_H C_N0 K_sy L_gx C_s0 R_x R_mult A_q B_q dy r_err
    iH icomp iR : ℝ} (hdy_nn : 0 ≤ dy) (hr_nn : 0 ≤ r_err) (hL_nn : 0 ≤ L_gx) (hC_nn : 0 ≤ C_s0)
    (hcoerc : 2 * cH * (2 * CN * m * η) ^ 2 + 6 * M_H * CN * m * η +
      m * η * K_sy + η * R_mult * (1 + K_sy) ≤ cH / 2)
    (hA : A_q = 3 * M_H * C_N0 + K_sy * L_gx + L_gx * C_s0 + m * η * C_s0 + R_x + η * R_mult * C_s0)
    (hB : B_q = 2 * cH * C_N0 ^ 2 + m + L_gx * C_s0)
    (hH : cH * dy ^ 2 - (2 * cH * (2 * CN * m * η) ^ 2 + 6 * M_H * CN * m * η) * dy ^ 2 -
      (3 * M_H * C_N0) * r_err * dy - (2 * cH * C_N0 ^ 2) * r_err ^ 2 ≤ iH)
    (hcomp : -(m * η * K_sy) * dy ^ 2 - (K_sy * L_gx + m * η * C_s0) * r_err * dy -
      (m + L_gx * C_s0) * r_err ^ 2 ≤ icomp)
    (hR : -((η * R_mult * (1 + K_sy)) * dy ^ 2 + (R_x + η * R_mult * C_s0) * r_err * dy) ≤ iR)
    (heq : iH + icomp + iR = 0) :
    (cH / 2) * dy ^ 2 ≤ A_q * r_err * dy + B_q * r_err ^ 2 := by
  have h1 : 0 ≤ L_gx * C_s0 * r_err * dy :=
    mul_nonneg (mul_nonneg (mul_nonneg hL_nn hC_nn) hr_nn) hdy_nn
  have h2 := mul_le_mul_of_nonneg_right hcoerc (sq_nonneg dy)
  have hsum := (add_le_add (add_le_add hH hcomp) hR).trans_eq heq
  rw [hA, hB]
  linarith only [h1, h2, hsum, show
    (cH / 2 * dy ^ 2 - (3 * M_H * C_N0 + K_sy * L_gx + L_gx * C_s0 + m * η * C_s0 + R_x +
      η * R_mult * C_s0) * r_err * dy - (2 * cH * C_N0 ^ 2 + m + L_gx * C_s0) * r_err ^ 2) =
    (cH * dy ^ 2 - (2 * cH * (2 * CN * m * η) ^ 2 + 6 * M_H * CN * m * η) * dy ^ 2 -
      (3 * M_H * C_N0) * r_err * dy - (2 * cH * C_N0 ^ 2) * r_err ^ 2) +
    (-(m * η * K_sy) * dy ^ 2 - (K_sy * L_gx + m * η * C_s0) * r_err * dy -
      (m + L_gx * C_s0) * r_err ^ 2) +
    (-((η * R_mult * (1 + K_sy)) * dy ^ 2 + (R_x + η * R_mult * C_s0) * r_err * dy)) -
    ((cH / 2 * dy ^ 2 - (2 * cH * (2 * CN * m * η) ^ 2 + 6 * M_H * CN * m * η +
      m * η * K_sy + η * R_mult * (1 + K_sy)) * dy ^ 2) + L_gx * C_s0 * r_err * dy) by ring]

private lemma am_gm_complementarity {s₁ s₂ g₁ g₂ σ₁ σ₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hg₁ : g₁ ≤ 0) (hg₂ : g₂ ≤ 0)
    (h₁ : s₁ * g₁ = -(σ₁ ^ 2)) (h₂ : s₂ * g₂ = -(σ₂ ^ 2)) :
    -(σ₁ - σ₂) ^ 2 ≤ (s₁ - s₂) * (g₁ - g₂) := by
  have ha : 0 ≤ s₁ * (-g₂) := mul_nonneg hs₁ (neg_nonneg.mpr hg₂)
  have hb : 0 ≤ s₂ * (-g₁) := mul_nonneg hs₂ (neg_nonneg.mpr hg₁)
  have hab : (s₁ * (-g₂)) * (s₂ * (-g₁)) = (σ₁ * σ₂) ^ 2 := by
    calc (s₁ * (-g₂)) * (s₂ * (-g₁)) = (s₁ * g₁) * (s₂ * g₂) := by ring
      _ = (-(σ₁ ^ 2)) * (-(σ₂ ^ 2)) := by rw [h₁, h₂]
      _ = (σ₁ * σ₂) ^ 2 := by ring
  have hsum : 2 * (σ₁ * σ₂) ≤ s₁ * (-g₂) + s₂ * (-g₁) := by
    have hsq : (2 * (σ₁ * σ₂)) ^ 2 ≤ (s₁ * (-g₂) + s₂ * (-g₁)) ^ 2 := by
      have h0 : 0 ≤ (s₁ * (-g₂) - s₂ * (-g₁)) ^ 2 := sq_nonneg _
      nlinarith [hab]
    by_cases hsign : 0 ≤ 2 * (σ₁ * σ₂)
    · exact (sq_le_sq₀ hsign (by linarith)).mp hsq
    · linarith
  have heq : (s₁ - s₂) * (g₁ - g₂) = s₁ * (-g₂) + s₂ * (-g₁) - σ₁ ^ 2 - σ₂ ^ 2 := by
    nlinarith [h₁, h₂]
  linarith [heq, hsum, show -(σ₁ - σ₂) ^ 2 = 2 * (σ₁ * σ₂) - σ₁ ^ 2 - σ₂ ^ 2 by ring]

private lemma pos_fold_min {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    0 < s.fold min 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma fold_min_le_mem {α : Type*} (s : Finset α) (f : α → ℝ) {a : α} (ha : a ∈ s) :
    s.fold min 1 f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | @insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ht)

private lemma exists_nhd_fderiv_y_close {d l : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : WithLp 2 (Euc d × Euc l) → E} (hΦ : ContDiff ℝ 1 Φ)
    (xBar : Euc d) (yBar : Euc l) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball yBar δ,
      ‖fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (x, y'))) y -
        fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xBar, y'))) yBar‖ ≤ η := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  let dy_f : WithLp 2 (Euc d × Euc l) → (Euc l →L[ℝ] E) :=
    fun xy ↦ fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xy.ofLp.1, y'))) xy.ofLp.2
  have hdy_eq : dy_f = fun xy ↦ (fderiv ℝ Φ xy).comp inr := by
    ext xy v; dsimp [dy_f]
    have hline : HasFDerivAt (fun y' ↦ WithLp.toLp 2 (xy.ofLp.1, y')) inr xy.ofLp.2 := by
      have he : (fun y' ↦ (WithLp.toLp 2 (xy.ofLp.1, y') : WithLp 2 (Euc d × Euc l))) =
          fun y' ↦ e (xy.ofLp.1, 0) + inr y' := by
        ext y' : 1; apply WithLp.ofLp_injective 2; simp [e, inr]
      rw [he]; exact inr.hasFDerivAt.const_add _
    have hfd : HasFDerivAt (fun y' ↦ Φ (WithLp.toLp 2 (xy.ofLp.1, y')))
        ((fderiv ℝ Φ xy).comp inr) xy.ofLp.2 :=
      ((hΦ.differentiable one_ne_zero xy).hasFDerivAt.comp xy.ofLp.2
        hline).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact DFunLike.congr_fun hfd.fderiv v
  have hcont : ContinuousAt dy_f (WithLp.toLp 2 (xBar, yBar)) := by
    rw [hdy_eq]
    exact ((((ContinuousLinearMap.compL ℝ (Euc l) _ E).flip inr).continuous).comp
      (hΦ.continuous_fderiv one_ne_zero)).continuousAt
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨r / 2, half_pos hr, fun x hx y hy ↦ ?_⟩
  have hx_lt := Metric.mem_ball.mp hx
  have hy_lt := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at hx_lt hy_lt
  have hdist : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (xBar, yBar)) < r := by
    rw [dist_eq_norm, show WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xBar, yBar) =
      WithLp.toLp 2 (x - xBar, y - yBar) from lpInj rfl rfl]
    exact (lpNormLe _ _).trans_lt (by linarith)
  have hlt := hr_ball hdist; rw [dist_eq_norm] at hlt; exact hlt.le

private lemma exists_nhd_val_close {d l : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : WithLp 2 (Euc d × Euc l) → E} (hΦ : Continuous Φ)
    (xBar : Euc d) (yBar : Euc l) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball yBar δ,
      ‖Φ (WithLp.toLp 2 (x, y)) - Φ (WithLp.toLp 2 (xBar, yBar))‖ ≤ η := by
  obtain ⟨r, hr, hrb⟩ := Metric.continuousAt_iff.mp
    (hΦ.continuousAt (x := WithLp.toLp 2 (xBar, yBar))) η hη
  refine ⟨r / 2, half_pos hr, fun x hx y hy ↦ ?_⟩
  have hx_lt := Metric.mem_ball.mp hx
  have hy_lt := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at hx_lt hy_lt
  have hdist : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (xBar, yBar)) < r := by
    rw [dist_eq_norm, show WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xBar, yBar) =
      WithLp.toLp 2 (x - xBar, y - yBar) from lpInj rfl rfl]
    exact (lpNormLe _ _).trans_lt (by linarith)
  have hlt := hrb hdist; rw [dist_eq_norm] at hlt; exact hlt.le

private lemma compact_xy_bounds_fin {d l m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Fin m → WithLp 2 (Euc d × Euc l) → E} (hΦ : ∀ i, ContDiff ℝ 1 (Φ i))
    (xBar : Euc d) (yBar : Euc l) :
    ∃ (Mx My : Fin m → ℝ), (∀ i, 0 ≤ Mx i) ∧ (∀ i, 0 ≤ My i) ∧
      ∀ i, ∀ x ∈ Metric.closedBall xBar 1, ∀ y ∈ Metric.closedBall yBar 1,
        ‖fderiv ℝ (fun x' ↦ Φ i (WithLp.toLp 2 (x', y))) x‖ ≤ Mx i ∧
        ‖fderiv ℝ (fun y' ↦ Φ i (WithLp.toLp 2 (x, y'))) y‖ ≤ My i := by
  have h := fun i ↦ BilevelProblem.compact_xy_bounds (hΦ i) xBar yBar
  choose Mx My hMx hMy hb using h
  exact ⟨Mx, My, hMx, hMy, hb⟩

private lemma exists_nhd_fderiv_y_close_fin {d l m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : Fin m → WithLp 2 (Euc d × Euc l) → E} (hΦ : ∀ i, ContDiff ℝ 1 (Φ i))
    (xBar : Euc d) (yBar : Euc l) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ i : Fin m, ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball yBar δ,
      ‖fderiv ℝ (fun y' ↦ Φ i (WithLp.toLp 2 (x, y'))) y -
        fderiv ℝ (fun y' ↦ Φ i (WithLp.toLp 2 (xBar, y'))) yBar‖ ≤ η := by
  have h := fun i ↦ exists_nhd_fderiv_y_close (hΦ i) xBar yBar hη
  choose δ hδ hb using h
  refine ⟨(Finset.univ : Finset (Fin m)).fold min 1 δ, pos_fold_min _ _ fun i _ ↦ hδ i,
    fun i x hx y hy ↦ hb i x
      (Metric.ball_subset_ball (fold_min_le_mem _ _ (Finset.mem_univ i)) hx)
      y (Metric.ball_subset_ball (fold_min_le_mem _ _ (Finset.mem_univ i)) hy)⟩

private lemma exists_nhd_val_close_fin {d l m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : Fin m → WithLp 2 (Euc d × Euc l) → E} (hΦ : ∀ i, Continuous (Φ i))
    (xBar : Euc d) (yBar : Euc l) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ i : Fin m, ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball yBar δ,
      ‖Φ i (WithLp.toLp 2 (x, y)) - Φ i (WithLp.toLp 2 (xBar, yBar))‖ ≤ η := by
  have h := fun i ↦ exists_nhd_val_close (hΦ i) xBar yBar hη
  choose δ hδ hb using h
  refine ⟨(Finset.univ : Finset (Fin m)).fold min 1 δ, pos_fold_min _ _ fun i _ ↦ hδ i,
    fun i x hx y hy ↦ hb i x
      (Metric.ball_subset_ball (fold_min_le_mem _ _ (Finset.mem_univ i)) hx)
      y (Metric.ball_subset_ball (fold_min_le_mem _ _ (Finset.mem_univ i)) hy)⟩

private lemma exists_nhd_inact_neg_fin {d l m : ℕ} {Ψ : Fin m → WithLp 2 (Euc d × Euc l) → ℝ}
    (hΨ : ∀ i, Continuous (Ψ i)) (xBar : Euc d) (yBar : Euc l) {c_in : ℝ} (hc_in : 0 < c_in)
    (hc_le : ∀ i : Fin m, Ψ i (WithLp.toLp 2 (xBar, yBar)) < 0 →
      c_in ≤ -Ψ i (WithLp.toLp 2 (xBar, yBar))) :
    ∃ δ > (0 : ℝ), ∀ i : Fin m, Ψ i (WithLp.toLp 2 (xBar, yBar)) < 0 →
      ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball yBar δ,
        c_in / 2 ≤ -Ψ i (WithLp.toLp 2 (x, y)) := by
  obtain ⟨δ, hδ, hb⟩ := exists_nhd_val_close_fin hΨ xBar yBar (half_pos hc_in)
  refine ⟨δ, hδ, fun i hi x hx y hy ↦ ?_⟩
  have hlt := hb i x hx y hy
  rw [Real.norm_eq_abs, abs_sub_le_iff] at hlt
  linarith only [hc_le i hi, hlt.1]

namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma kkt_decomp_and_R_bound (P : BilevelProblem d l m p q)
    (xBar : Euc d) (yBar : Euc l) (uBar : Euc m)
    {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {s₁ s₂ : Euc m}
    {Mfx η M_u M_gx M_gy R_x R_mult : ℝ} {Mgx Mgy : Fin m → ℝ}
    (hMgx : ∀ i, 0 ≤ Mgx i) (hM_gx_eq : M_gx = Finset.univ.sum Mgx)
    (hM_gy_eq : M_gy = Finset.univ.sum Mgy) (hM_u_eq : M_u = ∑ i : Fin m, |uBar i|)
    (hM_gx_nn : 0 ≤ M_gx) (hM_gy_nn : 0 ≤ M_gy) (hM_u_nn : 0 ≤ M_u)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hR_x_eq : R_x = Mfx + M_u * M_gx + M_gx)
    (hR_mult_eq : R_mult = 1 + M_u + M_gy + (m : ℝ))
    (hgrad₁ : ∇ (P.lowerObj x₁) y₁ + ∑ i : Fin m, s₁ i • ∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ = 0)
    (hgrad₂ : ∇ (P.lowerObj x₂) y₂ + ∑ i : Fin m, s₂ i • ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ = 0)
    (hmvt_f : ‖∇ (P.lowerObj x₁) y₁ - ∇ (P.lowerObj x₂) y₂ -
        fderiv ℝ (fun y' ↦ ∇ (P.lowerObj xBar) y') yBar (y₁ - y₂)‖ ≤
      Mfx * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖)
    (hmvt_g : ∀ i : Fin m,
      ‖∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
          fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar (y₁ - y₂)‖ ≤
        Mgx i * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖)
    (hlip_g : ∀ i : Fin m,
      ‖∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂‖ ≤
        Mgx i * ‖x₁ - x₂‖ + Mgy i * ‖y₁ - y₂‖)
    (h_cg : ∀ i : Fin m,
      ‖∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ - ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ ≤ η)
    (hs₁_coord : ∀ i : Fin m, |s₁ i - uBar i| ≤ η)
    (hΔs_coord : ∀ i : Fin m, |s₁ i - s₂ i| ≤ ‖s₁ - s₂‖) :
    ∃ R : Euc l,
      (P.lowerLagrangianHessianYY xBar yBar uBar (y₁ - y₂) +
        ∑ i : Fin m, (s₁ i - s₂ i) • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar + R = 0) ∧
      ‖R‖ ≤ R_x * ‖x₁ - x₂‖ + η * R_mult * (‖y₁ - y₂‖ + ‖s₁ - s₂‖) := by
  let Δx := x₁ - x₂; let Δy := y₁ - y₂; let Δs := s₁ - s₂
  let R : Euc l :=
    (∇ (P.lowerObj x₁) y₁ - ∇ (P.lowerObj x₂) y₂ -
      fderiv ℝ (fun y' ↦ ∇ (P.lowerObj xBar) y') yBar Δy) +
    (∑ i : Fin m, uBar i • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
      ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
      fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy)) +
    (∑ i : Fin m, (s₁ i - uBar i) •
      (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂)) +
    (∑ i : Fin m, Δs i •
      (∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ - ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar))
  refine ⟨R, ?_, ?_⟩
  · have hdiff := congrArg₂ (· - ·) hgrad₁ hgrad₂; rw [sub_self] at hdiff
    have h_eq : (∇ (P.lowerObj x₁) y₁ + ∑ i : Fin m, s₁ i • ∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁) -
        (∇ (P.lowerObj x₂) y₂ + ∑ i : Fin m, s₂ i • ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂) =
        P.lowerLagrangianHessianYY xBar yBar uBar Δy +
          ∑ i : Fin m, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar + R := by
      have hterm (i : Fin m) : s₁ i • ∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
          s₂ i • ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ =
          uBar i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy +
            Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar +
            (uBar i • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
              fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy) +
              (s₁ i - uBar i) • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
                ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂) +
              Δs i • (∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
                ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)) := by
        simp only [Δs, PiLp.sub_apply, sub_smul, smul_sub]; abel
      have hsub : (∑ i : Fin m, s₁ i • ∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁) -
          (∑ i : Fin m, s₂ i • ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂) =
          (∑ i : Fin m, uBar i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy) +
            (∑ i : Fin m, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) +
            ((∑ i : Fin m, uBar i • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
              ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
              fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy)) +
              (∑ i : Fin m, (s₁ i - uBar i) • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
                ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂)) +
              (∑ i : Fin m, Δs i • (∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
                ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar))) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i]
        simp only [Finset.sum_add_distrib]
      rw [add_sub_add_comm, hsub, P.lowerLagrangianHessianYY_apply]; dsimp only [R]; abel
    exact h_eq.symm.trans hdiff
  · have h2 : ‖∑ i : Fin m, uBar i • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
        ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
        fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy)‖ ≤
        (∑ i : Fin m, |uBar i| * Mgx i) * ‖Δx‖ + M_u * η * ‖Δy‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖uBar i • (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ -
            ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
            fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar Δy)‖
          ≤ ∑ i : Fin m, |uBar i| * (Mgx i * ‖Δx‖ + η * ‖Δy‖) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hmvt_g i) (abs_nonneg _)
        _ = (∑ i : Fin m, |uBar i| * Mgx i) * ‖Δx‖ + M_u * η * ‖Δy‖ := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [show (∑ i, |uBar i| * (Mgx i * ‖Δx‖)) = (∑ i, |uBar i| * Mgx i) * ‖Δx‖ from by
                simp_rw [← mul_assoc, ← Finset.sum_mul],
              show (∑ i, |uBar i| * (η * ‖Δy‖)) = M_u * η * ‖Δy‖ from by
                simp_rw [← mul_assoc, ← Finset.sum_mul, ← hM_u_eq]]
    have h3 : ‖∑ i : Fin m, (s₁ i - uBar i) •
        (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂)‖ ≤
        η * M_gx * ‖Δx‖ + η * M_gy * ‖Δy‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖(s₁ i - uBar i) •
            (∇ (fun y' ↦ P.lowerIneq x₁ y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂)‖
          ≤ ∑ i : Fin m, η * (Mgx i * ‖Δx‖ + Mgy i * ‖Δy‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hs₁_coord i) (hlip_g i) (norm_nonneg _) hη_pos.le
        _ = η * M_gx * ‖Δx‖ + η * M_gy * ‖Δy‖ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              ← hM_gx_eq, ← hM_gy_eq]; ring
    have h4 : ‖∑ i : Fin m, Δs i •
        (∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ - ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)‖ ≤
        (m : ℝ) * η * ‖Δs‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖Δs i • (∇ (fun y' ↦ P.lowerIneq x₂ y' i) y₂ -
            ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)‖
          ≤ ∑ _i : Fin m, ‖Δs‖ * η := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hΔs_coord i) (h_cg i) (norm_nonneg _) (norm_nonneg _)
        _ = (m : ℝ) * η * ‖Δs‖ := by simp [nsmul_eq_mul]; ring
    have hRx : Mfx + (∑ i : Fin m, |uBar i| * Mgx i) + η * M_gx ≤ R_x := by
      have h1' : (∑ i : Fin m, |uBar i| * Mgx i) ≤ M_u * M_gx :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hM_u_eq ▸ Finset.single_le_sum (f := fun j ↦ |uBar j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)) (hMgx i)).trans_eq (by rw [← Finset.mul_sum, ← hM_gx_eq])
      have h2' : η * M_gx ≤ M_gx := mul_le_of_le_one_left hM_gx_nn hη_le1
      linarith only [hR_x_eq, h1', h2']
    have hsum_R : ‖R‖ ≤ (Mfx + (∑ i : Fin m, |uBar i| * Mgx i) + η * M_gx) * ‖Δx‖ +
        η * (1 + M_u + M_gy) * ‖Δy‖ + (m : ℝ) * η * ‖Δs‖ := by
      have h14 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hmvt_f h2)) h3)) h4)
      linarith only [h14]
    have hx_le := mul_le_mul_of_nonneg_right hRx (norm_nonneg Δx)
    have hm_le : (m : ℝ) * η * ‖Δs‖ ≤ η * R_mult * ‖Δs‖ := by
      have hle : (m : ℝ) ≤ R_mult := by linarith only [hR_mult_eq, hM_u_nn, hM_gy_nn]
      calc (m : ℝ) * η * ‖Δs‖ = (m : ℝ) * (η * ‖Δs‖) := by ring
        _ ≤ R_mult * (η * ‖Δs‖) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg hη_pos.le (norm_nonneg Δs))
        _ = η * R_mult * ‖Δs‖ := by ring
    have hy_le : η * (1 + M_u + M_gy) * ‖Δy‖ ≤ η * R_mult * ‖Δy‖ := by
      have hle : 1 + M_u + M_gy ≤ R_mult := by
        linarith only [hR_mult_eq, (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hη_pos.le) (norm_nonneg Δy)
    linarith only [hsum_R, hx_le, hm_le, hy_le]

private lemma delta_s_inact_bound (P : BilevelProblem d l m p q)
    {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {s₁ s₂ : Euc m}
    {σ₁ σ₂ c_in C_inσ η L_gy : ℝ} {LgX LgY : Fin m → ℝ}
    (hc_in_pos : 0 < c_in) (hC_inσ_eq : C_inσ = 4 / c_in)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₁_le1 : σ₁ ≤ 1) (hσ₂_le1 : σ₂ ≤ 1)
    (hLgX : ∀ i, 0 ≤ LgX i) (hLgY : ∀ i, 0 ≤ LgY i)
    (hL_gy_eq : L_gy = Finset.univ.sum LgY) (hL_gy_nn : 0 ≤ L_gy) (hη_pos : 0 < η)
    (hσ₂_sq : σ₂ ^ 2 ≤ η * c_in ^ 2 / (4 * (L_gy + 1)))
    (hs₁g : ∀ i : Fin m, s₁ i * P.lowerIneq x₁ y₁ i = -(σ₁ ^ 2))
    (hs₂g : ∀ i : Fin m, s₂ i * P.lowerIneq x₂ y₂ i = -(σ₂ ^ 2))
    (hlip_ψ : ∀ i : Fin m, |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| ≤
      LgX i * ‖x₁ - x₂‖ + LgY i * ‖y₁ - y₂‖)
    {i : Fin m} (ha₁ : c_in / 2 ≤ -P.lowerIneq x₁ y₁ i)
    (ha₂ : c_in / 2 ≤ -P.lowerIneq x₂ y₂ i) :
    |s₁ i - s₂ i| ≤ C_inσ * |σ₁ - σ₂| + (4 / c_in ^ 2 * LgX i) * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖ := by
  have ha₁_pos : 0 < -P.lowerIneq x₁ y₁ i := lt_of_lt_of_le (half_pos hc_in_pos) ha₁
  have ha₂_pos : 0 < -P.lowerIneq x₂ y₂ i := lt_of_lt_of_le (half_pos hc_in_pos) ha₂
  have hs₁_eq : s₁ i = σ₁ ^ 2 / (-P.lowerIneq x₁ y₁ i) :=
    (eq_div_iff ha₁_pos.ne').mpr (by linarith only [hs₁g i])
  have hs₂_eq : s₂ i = σ₂ ^ 2 / (-P.lowerIneq x₂ y₂ i) :=
    (eq_div_iff ha₂_pos.ne').mpr (by linarith only [hs₂g i])
  have hsplit : s₁ i - s₂ i = (σ₁ ^ 2 - σ₂ ^ 2) / (-P.lowerIneq x₁ y₁ i) +
      σ₂ ^ 2 * (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i) /
        ((-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i)) := by
    rw [hs₁_eq, hs₂_eq]; field_simp [neg_ne_zero.mp ha₁_pos.ne', neg_ne_zero.mp ha₂_pos.ne']; ring
  have h1 : |(σ₁ ^ 2 - σ₂ ^ 2) / (-P.lowerIneq x₁ y₁ i)| ≤ C_inσ * |σ₁ - σ₂| := by
    rw [abs_div, abs_of_pos ha₁_pos, show σ₁ ^ 2 - σ₂ ^ 2 = (σ₁ + σ₂) * (σ₁ - σ₂) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hσ₁ hσ₂)]
    have hdiv : (σ₁ + σ₂) / (-P.lowerIneq x₁ y₁ i) ≤ 4 / c_in := by
      rw [div_le_div_iff₀ ha₁_pos hc_in_pos]; nlinarith only [ha₁, hσ₁_le1, hσ₂_le1, hc_in_pos]
    calc (σ₁ + σ₂) * |σ₁ - σ₂| / (-P.lowerIneq x₁ y₁ i)
        = ((σ₁ + σ₂) / (-P.lowerIneq x₁ y₁ i)) * |σ₁ - σ₂| := by ring
      _ ≤ C_inσ * |σ₁ - σ₂| := by
          rw [hC_inσ_eq]; exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  have h2 : |σ₂ ^ 2 * (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i) /
      ((-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i))| ≤
      (4 / c_in ^ 2 * LgX i) * ‖x₁ - x₂‖ + (4 * σ₂ ^ 2 / c_in ^ 2 * LgY i) * ‖y₁ - y₂‖ := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg σ₂), abs_of_pos (mul_pos ha₁_pos ha₂_pos)]
    have hden : c_in ^ 2 / 4 ≤ (-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i) := by
      nlinarith only [ha₁, ha₂, hc_in_pos]
    have hdiv : σ₂ ^ 2 / ((-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i)) ≤
        4 * σ₂ ^ 2 / c_in ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos ha₁_pos ha₂_pos) (sq_pos_of_pos hc_in_pos)]
      nlinarith only [hden, sq_nonneg σ₂]
    have h4 : 4 * σ₂ ^ 2 / c_in ^ 2 ≤ 4 / c_in ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hσ₂, hσ₂_le1]) (sq_nonneg _)
    have hx_nn : 0 ≤ LgX i * ‖x₁ - x₂‖ := mul_nonneg (hLgX i) (norm_nonneg _)
    calc σ₂ ^ 2 * |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| /
            ((-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i))
        = (σ₂ ^ 2 / ((-P.lowerIneq x₁ y₁ i) * (-P.lowerIneq x₂ y₂ i))) *
            |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| := by ring
      _ ≤ (4 * σ₂ ^ 2 / c_in ^ 2) * (LgX i * ‖x₁ - x₂‖ + LgY i * ‖y₁ - y₂‖) :=
          mul_le_mul hdiv (hlip_ψ i) (abs_nonneg _) (by positivity)
      _ ≤ (4 / c_in ^ 2 * LgX i) * ‖x₁ - x₂‖ + (4 * σ₂ ^ 2 / c_in ^ 2 * LgY i) * ‖y₁ - y₂‖ := by
          nlinarith only [h4, hx_nn]
  have hσ₂_in : 4 * σ₂ ^ 2 / c_in ^ 2 * LgY i ≤ η := by
    have hL : LgY i ≤ L_gy :=
      hL_gy_eq ▸ Finset.single_le_sum (f := fun j ↦ LgY j) (fun _ _ ↦ hLgY _) (Finset.mem_univ i)
    have h1' : 4 * σ₂ ^ 2 / c_in ^ 2 ≤ η / (L_gy + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hc_in_pos) (by positivity)]
      have h2' := (le_div_iff₀ (by positivity : 0 < 4 * (L_gy + 1))).mp hσ₂_sq
      nlinarith only [h2', hc_in_pos, hL_gy_nn]
    calc 4 * σ₂ ^ 2 / c_in ^ 2 * LgY i ≤ (η / (L_gy + 1)) * L_gy :=
          mul_le_mul h1' hL (hLgY i) (by positivity)
      _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hL_gy_nn])]
          nlinarith only [hη_pos, hL_gy_nn]
  have h_le : |s₁ i - s₂ i| ≤ C_inσ * |σ₁ - σ₂| + (4 / c_in ^ 2 * LgX i) * ‖x₁ - x₂‖ +
      (4 * σ₂ ^ 2 / c_in ^ 2 * LgY i) * ‖y₁ - y₂‖ := by
    rw [hsplit]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (add_assoc _ _ _).symm
  exact h_le.trans (by gcongr)

private lemma delta_s_bound (P : BilevelProblem d l m p q)
    (xBar : Euc d) (yBar : Euc l) (uBar : Euc m)
    {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {s₁ s₂ : Euc m} {σ₁ σ₂ : ℝ}
    {F_act : Finset (Fin m)}
    (hF_eq : F_act = Finset.univ.filter fun i ↦ P.lowerIneq xBar yBar i = 0)
    (L_act : Euc l →L[ℝ] (F_act → ℝ))
    (hL_act : ∀ c : F_act → ℝ,
      L_act (∑ i : F_act, c i • ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar) = c)
    (R : Euc l)
    (hKKT_decomp : P.lowerLagrangianHessianYY xBar yBar uBar (y₁ - y₂) +
      ∑ i : Fin m, (s₁ i - s₂ i) • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar + R = 0)
    {c_in M_H c_L S_grad K_sy R_x R_mult η C_inσ C_inx C_s0 L_gx r_err : ℝ}
    {LgX : Fin m → ℝ}
    (hc_in_pos : 0 < c_in) (hc_L_eq : c_L = ‖L_act‖ + 1) (hc_L_pos : 0 < c_L)
    (hM_H_eq : M_H = ‖P.lowerLagrangianHessianYY xBar yBar uBar‖ + 1) (hM_H_pos : 0 < M_H)
    (hS_grad_eq : S_grad = ∑ i : Fin m, ‖∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖)
    (hK_sy_eq : K_sy = 2 * (m : ℝ) * c_L * M_H + 2)
    (_hR_x_eq : R_x = R_x) (hR_x_nn : 0 ≤ R_x) (hR_mult_pos : 0 < R_mult)
    (hη_pos : 0 < η) (hη_dual1 : (m : ℝ) * c_L * (η * R_mult) ≤ 1 / 2)
    (hη_dual2 : (m : ℝ) * (c_L * S_grad + 1) * η ≤ 1 / 2)
    (hC_inσ_nn : 0 ≤ C_inσ) (hC_inx_eq : C_inx = 4 / c_in ^ 2 * L_gx)
    (hC_s0_eq : C_s0 =
      2 * ((m : ℝ) * c_L * R_x + ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inx + C_inσ)))
    (hLgX : ∀ i, 0 ≤ LgX i) (hL_gx_eq : L_gx = Finset.univ.sum LgX) (hL_gx_nn : 0 ≤ L_gx)
    (hg_le : ∀ i : Fin m, P.lowerIneq xBar yBar i ≤ 0)
    (hr_eq : r_err = ‖x₁ - x₂‖ + |σ₁ - σ₂|)
    (hR_bound : ‖R‖ ≤ R_x * ‖x₁ - x₂‖ + η * R_mult * (‖y₁ - y₂‖ + ‖s₁ - s₂‖))
    (hΔs_inact_η : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 →
      |s₁ i - s₂ i| ≤ C_inσ * |σ₁ - σ₂| + (4 / c_in ^ 2 * LgX i) * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖) :
    ‖s₁ - s₂‖ ≤ K_sy * ‖y₁ - y₂‖ + C_s0 * r_err := by
  let Δx := x₁ - x₂; let Δy := y₁ - y₂; let Δs := s₁ - s₂; let Δσ := σ₁ - σ₂
  let H_bar := P.lowerLagrangianHessianYY xBar yBar uBar
  have hΔx_le : ‖Δx‖ ≤ r_err := hr_eq ▸ le_add_of_nonneg_right (abs_nonneg _)
  have hΔσ_le : |Δσ| ≤ r_err := hr_eq ▸ le_add_of_nonneg_left (norm_nonneg _)
  have hC_inx_nn : 0 ≤ C_inx :=
    hC_inx_eq ▸ mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) hL_gx_nn
  have hS_grad_nn : 0 ≤ S_grad := hS_grad_eq ▸ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hΔs_act : ∀ j ∈ F_act, |Δs j| ≤
      c_L * (M_H * ‖Δy‖ + ‖R‖ + S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖)) := by
    intro j hj
    let c : F_act → ℝ := fun k ↦ Δs k.1
    have hsum_act : ∑ i : F_act, c i • ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar =
        -H_bar Δy - R - ∑ i ∉ F_act, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar := by
      have hsplit : ∑ i : Fin m, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar =
          (∑ i : F_act, c i • ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar) +
            ∑ i ∉ F_act, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ F_act)
          (fun i ↦ Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl)
        exact (Finset.sum_coe_sort F_act
          (fun i ↦ Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)).symm
      rw [show (∑ i : Fin m, (s₁ i - s₂ i) • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) = _ from
        hsplit] at hKKT_decomp
      exact sub_eq_zero.mp (by rw [← hKKT_decomp]; abel)
    have hc_eq := congr_fun (hL_act c) ⟨j, hj⟩
    change (L_act (∑ i : F_act, c i • ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar)) ⟨j, hj⟩ =
      Δs j at hc_eq
    have hnorm_c : |Δs j| ≤ ‖L_act‖ *
        ‖-H_bar Δy - R - ∑ i ∉ F_act, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ := by
      rw [← hc_eq, ← hsum_act]
      exact (norm_le_pi_norm (L_act _) ⟨j, hj⟩).trans (ContinuousLinearMap.le_opNorm _ _)
    have hnorm_rhs : ‖-H_bar Δy - R - ∑ i ∉ F_act, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ ≤
        M_H * ‖Δy‖ + ‖R‖ + S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) := by
      have hH : ‖-H_bar Δy‖ ≤ M_H * ‖Δy‖ := by
        rw [norm_neg]; exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hM_H_eq]) (norm_nonneg _))
      have hin : ‖∑ i ∉ F_act, Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ ≤
          S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∉ F_act, ‖Δs i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖
            ≤ ∑ i ∉ F_act, ‖∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ *
                (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hlt : P.lowerIneq xBar yBar i < 0 := lt_of_le_of_ne (hg_le i)
                (by simpa [hF_eq] using hi)
              rw [norm_smul, Real.norm_eq_abs, mul_comm]
              refine mul_le_mul_of_nonneg_left ((hΔs_inact_η i hlt).trans ?_) (norm_nonneg _)
              rw [hC_inx_eq]; gcongr
              exact hL_gx_eq ▸ Finset.single_le_sum (f := fun j ↦ LgX j) (fun _ _ ↦ hLgX _)
                (Finset.mem_univ i)
          _ ≤ S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) := by
              rw [← Finset.sum_mul, hS_grad_eq]
              exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hH le_rfl))
        hin)
    exact hnorm_c.trans (mul_le_mul (by linarith only [hc_L_eq]) hnorm_rhs
      (norm_nonneg _) (by positivity))
  have hΔs_norm_le : ‖Δs‖ ≤ ∑ i : Fin m, |Δs i| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)).trans_eq (by
      simp [Real.norm_eq_abs])
  have hsum_Δs : ∑ i : Fin m, |Δs i| ≤
      (m : ℝ) * c_L * (M_H * ‖Δy‖ + R_x * ‖Δx‖ + η * R_mult * (‖Δy‖ + ‖Δs‖)) +
        ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) := by
    calc ∑ i : Fin m, |Δs i|
        ≤ ∑ _i : Fin m, (c_L * (M_H * ‖Δy‖ + (R_x * ‖Δx‖ + η * R_mult * (‖Δy‖ + ‖Δs‖)) +
            S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖)) +
            (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖)) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : i ∈ F_act
          · have h1 := (hΔs_act i hi).trans (mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add (le_refl (M_H * ‖Δy‖)) hR_bound) le_rfl) (by positivity))
            linarith only [h1, show 0 ≤ C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖ by positivity]
          · have hlt : P.lowerIneq xBar yBar i < 0 :=
              lt_of_le_of_ne (hg_le i) (by simpa [hF_eq] using hi)
            have hLg_le : LgX i ≤ L_gx := hL_gx_eq ▸ Finset.single_le_sum
              (f := fun j ↦ LgX j) (fun _ _ ↦ hLgX _) (Finset.mem_univ i)
            have h4_le : 4 / c_in ^ 2 * LgX i ≤ C_inx := by
              rw [hC_inx_eq]; exact mul_le_mul_of_nonneg_left hLg_le (by positivity)
            have h2 : |Δs i| ≤ C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖ :=
              (hΔs_inact_η i hlt).trans (by gcongr)
            have h3 : 0 ≤ c_L * (M_H * ‖Δy‖ + (R_x * ‖Δx‖ + η * R_mult * (‖Δy‖ + ‖Δs‖)) +
                S_grad * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖)) := by positivity
            linarith only [h2, h3]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hle := hΔs_norm_le.trans hsum_Δs
  have hcoeff_y : (m : ℝ) * c_L * M_H + (m : ℝ) * c_L * (η * R_mult) +
      ((m : ℝ) * c_L * S_grad + (m : ℝ)) * η ≤ (m : ℝ) * c_L * M_H + 1 := by
    calc _ = (m : ℝ) * c_L * M_H + (m : ℝ) * c_L * (η * R_mult) +
            (m : ℝ) * (c_L * S_grad + 1) * η := by ring
      _ ≤ _ := by linarith only [hη_dual1, hη_dual2]
  have h1 : (1 / 2 : ℝ) * ‖Δs‖ ≤ ((m : ℝ) * c_L * M_H + 1) * ‖Δy‖ + (C_s0 / 2) * r_err := by
    have h_sub := mul_le_mul_of_nonneg_right hη_dual1 (norm_nonneg Δs)
    have hx1 : (m : ℝ) * c_L * R_x * ‖Δx‖ ≤ (m : ℝ) * c_L * R_x * r_err :=
      mul_le_mul_of_nonneg_left hΔx_le (by positivity)
    have hx2 : ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inσ * |Δσ| + C_inx * ‖Δx‖) ≤
        ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inx + C_inσ) * r_err := by
      have ha : C_inσ * |Δσ| + C_inx * ‖Δx‖ ≤ (C_inx + C_inσ) * r_err := by
        linarith only [mul_le_mul_of_nonneg_left hΔx_le hC_inx_nn,
          mul_le_mul_of_nonneg_left hΔσ_le hC_inσ_nn]
      exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)
    have hy_coeff := mul_le_mul_of_nonneg_right hcoeff_y (norm_nonneg Δy)
    have hr_id : (m : ℝ) * c_L * (M_H * ‖Δy‖ + R_x * ‖Δx‖ + η * R_mult * (‖Δy‖ + ‖Δs‖)) +
        ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inσ * |Δσ| + C_inx * ‖Δx‖ + η * ‖Δy‖) =
        ((m : ℝ) * c_L * M_H + (m : ℝ) * c_L * (η * R_mult) +
          ((m : ℝ) * c_L * S_grad + (m : ℝ)) * η) * ‖Δy‖ +
        (m : ℝ) * c_L * (η * R_mult) * ‖Δs‖ + (m : ℝ) * c_L * R_x * ‖Δx‖ +
        ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inσ * |Δσ| + C_inx * ‖Δx‖) := by ring
    have hc_id : (C_s0 / 2) * r_err = (m : ℝ) * c_L * R_x * r_err +
        ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inx + C_inσ) * r_err := by
      rw [hC_s0_eq]; ring
    linarith only [hle, h_sub, hx1, hx2, hy_coeff, hr_id, hc_id]
  have hK_id : K_sy * ‖Δy‖ = 2 * (((m : ℝ) * c_L * M_H + 1) * ‖Δy‖) := by rw [hK_sy_eq]; ring
  change ‖Δs‖ ≤ K_sy * ‖Δy‖ + C_s0 * r_err
  linarith only [h1, hK_id]

private lemma strict_g_diff_bound (P : BilevelProblem d l m p q)
    (uBar : Euc m) {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {s₁ s₂ : Euc m}
    {σ₁ σ₂ u_min ε_a η K_sy C_s0 r_err : ℝ}
    (hu_min_pos : 0 < u_min) (hK_sy_pos : 0 < K_sy) (hC_s0_nn : 0 ≤ C_s0) (hr_nn : 0 ≤ r_err)
    (h2_ε : ε_a ≤ u_min / 2) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₁_le1 : σ₁ ≤ 1) (hσ₂_le1 : σ₂ ≤ 1)
    (hσ₂_sq1 : σ₂ ^ 2 ≤ u_min ^ 2 / 4) (hσ₂_sq2 : σ₂ ^ 2 ≤ η * u_min ^ 2 / (4 * K_sy))
    (hs₁_l : ‖s₁ - uBar‖ < ε_a) (hs₂_l : ‖s₂ - uBar‖ < ε_a)
    (hs₁g : ∀ i : Fin m, s₁ i * P.lowerIneq x₁ y₁ i = -(σ₁ ^ 2))
    (hs₂g : ∀ i : Fin m, s₂ i * P.lowerIneq x₂ y₂ i = -(σ₂ ^ 2))
    (hΔs_bound : ‖s₁ - s₂‖ ≤ K_sy * ‖y₁ - y₂‖ + C_s0 * r_err)
    {i : Fin m} (hu_le : u_min ≤ uBar i) :
    |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| ≤
      (4 / u_min) * |σ₁ - σ₂| + η * ‖y₁ - y₂‖ + C_s0 * r_err := by
  have hu1 : u_min / 2 ≤ s₁ i := by
    have h := (PiLp.norm_apply_le (s₁ - uBar) i).trans_lt hs₁_l
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    linarith only [(abs_lt.mp (h.trans_le h2_ε)).1, hu_le]
  have hu2 : u_min / 2 ≤ s₂ i := by
    have h := (PiLp.norm_apply_le (s₂ - uBar) i).trans_lt hs₂_l
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    linarith only [(abs_lt.mp (h.trans_le h2_ε)).1, hu_le]
  have hu1_pos : 0 < s₁ i := lt_of_lt_of_le (half_pos hu_min_pos) hu1
  have hu2_pos : 0 < s₂ i := lt_of_lt_of_le (half_pos hu_min_pos) hu2
  have hg1 : P.lowerIneq x₁ y₁ i = -(σ₁ ^ 2) / s₁ i :=
    (eq_div_iff hu1_pos.ne').mpr (by linarith only [hs₁g i])
  have hg2 : P.lowerIneq x₂ y₂ i = -(σ₂ ^ 2) / s₂ i :=
    (eq_div_iff hu2_pos.ne').mpr (by linarith only [hs₂g i])
  have hsplit : P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i =
      -(σ₁ ^ 2 - σ₂ ^ 2) / s₁ i + σ₂ ^ 2 * (s₁ i - s₂ i) / (s₁ i * s₂ i) := by
    rw [hg1, hg2]; field_simp [hu1_pos.ne', hu2_pos.ne']; ring
  have h1 : |-(σ₁ ^ 2 - σ₂ ^ 2) / s₁ i| ≤ (4 / u_min) * |σ₁ - σ₂| := by
    rw [abs_div, abs_neg, abs_of_pos hu1_pos, show σ₁ ^ 2 - σ₂ ^ 2 = (σ₁ + σ₂) * (σ₁ - σ₂) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hσ₁ hσ₂)]
    have hdiv : (σ₁ + σ₂) / s₁ i ≤ 4 / u_min := by
      rw [div_le_div_iff₀ hu1_pos hu_min_pos]; nlinarith only [hu1, hσ₁_le1, hσ₂_le1, hu_min_pos]
    calc (σ₁ + σ₂) * |σ₁ - σ₂| / s₁ i = ((σ₁ + σ₂) / s₁ i) * |σ₁ - σ₂| := by ring
      _ ≤ (4 / u_min) * |σ₁ - σ₂| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  have h2 : |σ₂ ^ 2 * (s₁ i - s₂ i) / (s₁ i * s₂ i)| ≤ η * ‖y₁ - y₂‖ + C_s0 * r_err := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg σ₂), abs_of_pos (mul_pos hu1_pos hu2_pos)]
    have hσ_sy : 4 * σ₂ ^ 2 / u_min ^ 2 * K_sy ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hu_min_pos)]
      have h' := (le_div_iff₀ (by positivity : 0 < 4 * K_sy)).mp hσ₂_sq2
      nlinarith only [h', hu_min_pos, hK_sy_pos]
    have hσ_1 : 4 * σ₂ ^ 2 / u_min ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hu_min_pos)]; linarith only [hσ₂_sq1]
    have hdiv : σ₂ ^ 2 / (s₁ i * s₂ i) ≤ 4 * σ₂ ^ 2 / u_min ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hu1_pos hu2_pos) (sq_pos_of_pos hu_min_pos)]
      have hden : u_min ^ 2 ≤ 4 * (s₁ i * s₂ i) := by nlinarith only [hu1, hu2, hu_min_pos]
      nlinarith only [hden, sq_nonneg σ₂]
    have hcoord : |s₁ i - s₂ i| ≤ ‖s₁ - s₂‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (s₁ - s₂) i
    calc σ₂ ^ 2 * |s₁ i - s₂ i| / (s₁ i * s₂ i) =
          (σ₂ ^ 2 / (s₁ i * s₂ i)) * |s₁ i - s₂ i| := by ring
      _ ≤ (4 * σ₂ ^ 2 / u_min ^ 2) * (K_sy * ‖y₁ - y₂‖ + C_s0 * r_err) :=
          mul_le_mul hdiv (hcoord.trans hΔs_bound) (abs_nonneg _) (by positivity)
      _ ≤ η * ‖y₁ - y₂‖ + C_s0 * r_err := by
          have hny := mul_le_mul_of_nonneg_right hσ_sy (norm_nonneg (y₁ - y₂))
          have hnr := mul_le_mul_of_nonneg_right hσ_1 (mul_nonneg hC_s0_nn hr_nn)
          linarith only [hny, hnr]
  rw [hsplit]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (add_assoc _ _ _).symm

private lemma hessian_coercive_lower (P : BilevelProblem d l m p q)
    (xBar : Euc d) (yBar : Euc l) (uBar : Euc m)
    {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {σ₁ σ₂ cH CN M_H u_min η L_gx C_s0 C_N0 r_err : ℝ}
    {LgX : Fin m → ℝ} (hcH : 0 < cH) (hCN : 0 ≤ CN)
    (hM_H_eq : M_H = ‖P.lowerLagrangianHessianYY xBar yBar uBar‖ + 1)
    (hM_H_pos : 0 < M_H) (hu_min_pos : 0 < u_min) (hη_pos : 0 < η)
    (hLgX : ∀ i, 0 ≤ LgX i) (hL_gx_eq : L_gx = Finset.univ.sum LgX) (hL_gx_nn : 0 ≤ L_gx)
    (hC_s0_nn : 0 ≤ C_s0) (hC_N0_eq : C_N0 = CN * (L_gx + (m : ℝ) * (4 / u_min + C_s0)))
    (hr_nn : 0 ≤ r_err) (hΔx_le : ‖x₁ - x₂‖ ≤ r_err) (hΔσ_le : |σ₁ - σ₂| ≤ r_err)
    (hssosc : ∀ dy : Euc l,
      (∀ i : Fin m, 0 < uBar i → inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy = 0) →
      cH * ‖dy‖ ^ 2 ≤ inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy) dy)
    (hmvt_ψ : ∀ i : Fin m,
      |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i -
        inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) (y₁ - y₂)| ≤
        LgX i * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖)
    (hstrict_g : ∀ i : Fin m, 0 < uBar i →
      |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| ≤
        (4 / u_min) * |σ₁ - σ₂| + η * ‖y₁ - y₂‖ + C_s0 * r_err)
    {dyT dyN : Euc l} (hdy_eq : y₁ - y₂ = dyT + dyN)
    (hdyT_orth : ∀ i : Fin m, 0 < uBar i →
      inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dyT = 0)
    (hdy_pyth : ‖y₁ - y₂‖ ^ 2 = ‖dyT‖ ^ 2 + ‖dyN‖ ^ 2)
    (hdyN_bound : ‖dyN‖ ≤ CN * ∑ i : Fin m,
      if 0 < uBar i then |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) (y₁ - y₂)| else 0) :
    cH * ‖y₁ - y₂‖ ^ 2 -
      (2 * cH * (2 * CN * (m : ℝ) * η) ^ 2 + 6 * M_H * CN * (m : ℝ) * η) * ‖y₁ - y₂‖ ^ 2 -
      (3 * M_H * C_N0) * r_err * ‖y₁ - y₂‖ - (2 * cH * C_N0 ^ 2) * r_err ^ 2 ≤
      inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar (y₁ - y₂)) (y₁ - y₂) := by
  let Δx := x₁ - x₂; let Δy := y₁ - y₂; let Δσ := σ₁ - σ₂
  let H_bar := P.lowerLagrangianHessianYY xBar yBar uBar
  have hdyT_le : ‖dyT‖ ≤ ‖Δy‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith only [hdy_pyth, sq_nonneg ‖dyN‖])
  have hdyN_le : ‖dyN‖ ≤ ‖Δy‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith only [hdy_pyth, sq_nonneg ‖dyT‖])
  have hdyN_est : ‖dyN‖ ≤ C_N0 * r_err + (2 * CN * (m : ℝ) * η) * ‖Δy‖ := by
    have hsum_st : ∑ i : Fin m, (if 0 < uBar i then
        |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy| else 0) ≤
        (L_gx + (m : ℝ) * (4 / u_min + C_s0)) * r_err + 2 * (m : ℝ) * η * ‖Δy‖ := by
      calc ∑ i : Fin m, (if 0 < uBar i then
            |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy| else 0)
          ≤ ∑ i : Fin m, ((LgX i * ‖Δx‖ + η * ‖Δy‖) +
              ((4 / u_min) * |Δσ| + η * ‖Δy‖ + C_s0 * r_err)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · have hm := hmvt_ψ i; rw [abs_sub_comm] at hm
              have htri : |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy| ≤
                  |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy -
                    (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i)| +
                  |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| :=
                (congr_arg abs (by ring :
                  inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy =
                    (inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy -
                      (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i)) +
                    (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i))).trans_le (abs_add_le _ _)
              have hst := hstrict_g i hi; linarith only [htri, hm, hst]
            · exact add_nonneg (add_nonneg (mul_nonneg (hLgX i) (norm_nonneg _))
                (mul_nonneg hη_pos.le (norm_nonneg _)))
                (add_nonneg (add_nonneg (mul_nonneg (div_nonneg (by norm_num) hu_min_pos.le)
                  (abs_nonneg _)) (mul_nonneg hη_pos.le (norm_nonneg _)))
                  (mul_nonneg hC_s0_nn hr_nn))
        _ = (L_gx * ‖Δx‖ + (m : ℝ) * (4 / u_min) * |Δσ| + (m : ℝ) * C_s0 * r_err) +
              2 * (m : ℝ) * η * ‖Δy‖ := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← hL_gx_eq]; ring
        _ ≤ (L_gx + (m : ℝ) * (4 / u_min + C_s0)) * r_err + 2 * (m : ℝ) * η * ‖Δy‖ := by
            have hσ_err : (m : ℝ) * (4 / u_min) * |Δσ| ≤ (m : ℝ) * (4 / u_min) * r_err :=
              mul_le_mul_of_nonneg_left hΔσ_le
                (mul_nonneg (Nat.cast_nonneg m) (div_nonneg (by norm_num) hu_min_pos.le))
            have hx_err : L_gx * ‖Δx‖ ≤ L_gx * r_err := mul_le_mul_of_nonneg_left hΔx_le hL_gx_nn
            linarith only [hσ_err, hx_err]
    calc ‖dyN‖ ≤ CN * _ := hdyN_bound
      _ ≤ CN * ((L_gx + (m : ℝ) * (4 / u_min + C_s0)) * r_err + 2 * (m : ℝ) * η * ‖Δy‖) :=
          mul_le_mul_of_nonneg_left hsum_st hCN
      _ = C_N0 * r_err + (2 * CN * (m : ℝ) * η) * ‖Δy‖ := by rw [hC_N0_eq]; ring
  have hsplit : inner ℝ (H_bar Δy) Δy = inner ℝ (H_bar dyT) dyT +
      inner ℝ (H_bar dyT) dyN + inner ℝ (H_bar dyN) dyT + inner ℝ (H_bar dyN) dyN := by
    dsimp only [Δy]; rw [hdy_eq, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  have hcH_T : cH * ‖dyT‖ ^ 2 ≤ inner ℝ (H_bar dyT) dyT := hssosc dyT hdyT_orth
  have hb1 : -‖H_bar‖ * ‖dyT‖ * ‖dyN‖ ≤ inner ℝ (H_bar dyT) dyN := by
    have h := (abs_real_inner_le_norm (H_bar dyT) dyN).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H_bar dyT) (norm_nonneg dyN))
    linarith only [(abs_le.mp h).1]
  have hb2 : -‖H_bar‖ * ‖dyN‖ * ‖dyT‖ ≤ inner ℝ (H_bar dyN) dyT := by
    have h := (abs_real_inner_le_norm (H_bar dyN) dyT).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H_bar dyN) (norm_nonneg dyT))
    linarith only [(abs_le.mp h).1]
  have hb3 : -‖H_bar‖ * ‖dyN‖ ^ 2 ≤ inner ℝ (H_bar dyN) dyN := by
    have h := (abs_real_inner_le_norm (H_bar dyN) dyN).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H_bar dyN) (norm_nonneg dyN))
    linarith only [(abs_le.mp h).1]
  have hsq_N : ‖dyN‖ ^ 2 ≤ 2 * (C_N0 * r_err) ^ 2 + 2 * ((2 * CN * (m : ℝ) * η) * ‖Δy‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdyN_est 2
    nlinarith only [h1, sq_nonneg (C_N0 * r_err - (2 * CN * (m : ℝ) * η) * ‖Δy‖)]
  have h_mul_N : 3 * M_H * ‖Δy‖ * ‖dyN‖ ≤
      3 * M_H * C_N0 * r_err * ‖Δy‖ + (6 * M_H * CN * (m : ℝ) * η) * ‖Δy‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdyN_est
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hM_H_pos.le) (norm_nonneg Δy))
    linarith only [h1, show 3 * M_H * ‖Δy‖ * (C_N0 * r_err + (2 * CN * (m : ℝ) * η) * ‖Δy‖) =
      3 * M_H * C_N0 * r_err * ‖Δy‖ + (6 * M_H * CN * (m : ℝ) * η) * ‖Δy‖ ^ 2 by ring]
  have hMH_norm : ‖H_bar‖ ≤ M_H := by linarith only [hM_H_eq]
  have h_3N : ‖H_bar‖ * ‖dyT‖ * ‖dyN‖ + ‖H_bar‖ * ‖dyN‖ * ‖dyT‖ + ‖H_bar‖ * ‖dyN‖ ^ 2 ≤
      3 * M_H * ‖Δy‖ * ‖dyN‖ := by
    have h1 : ‖H_bar‖ * ‖dyT‖ * ‖dyN‖ ≤ M_H * ‖Δy‖ * ‖dyN‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hMH_norm hdyT_le (norm_nonneg _) hM_H_pos.le)
        (norm_nonneg _)
    have h2 : ‖H_bar‖ * ‖dyN‖ * ‖dyT‖ ≤ M_H * ‖Δy‖ * ‖dyN‖ :=
      (by ring : ‖H_bar‖ * ‖dyN‖ * ‖dyT‖ = ‖H_bar‖ * ‖dyT‖ * ‖dyN‖).trans_le h1
    have h3 : ‖H_bar‖ * ‖dyN‖ ^ 2 ≤ M_H * ‖Δy‖ * ‖dyN‖ :=
      (by ring : ‖H_bar‖ * ‖dyN‖ ^ 2 = ‖H_bar‖ * ‖dyN‖ * ‖dyN‖).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul hMH_norm hdyN_le (norm_nonneg _) hM_H_pos.le)
          (norm_nonneg _))
    linarith only [h1, h2, h3]
  have hcH_T' : cH * ‖Δy‖ ^ 2 - cH * ‖dyN‖ ^ 2 ≤ inner ℝ (H_bar dyT) dyT := by
    have heq : cH * ‖Δy‖ ^ 2 - cH * ‖dyN‖ ^ 2 = cH * ‖dyT‖ ^ 2 := by rw [hdy_pyth]; ring
    rwa [heq]
  have hcH_N := mul_le_mul_of_nonneg_left hsq_N hcH.le
  rw [hsplit]; linarith only [hcH_T', hb1, hb2, hb3, h_3N, h_mul_N, hcH_N]

private lemma comp_sum_lower (P : BilevelProblem d l m p q)
    (xBar : Euc d) (yBar : Euc l) {x₁ x₂ : Euc d} {y₁ y₂ : Euc l} {s₁ s₂ : Euc m}
    {σ₁ σ₂ η K_sy C_s0 L_gx r_err : ℝ} {LgX : Fin m → ℝ}
    (hLgX : ∀ i, 0 ≤ LgX i) (hL_gx_eq : L_gx = Finset.univ.sum LgX)
    (hη_pos : 0 < η) (hK_sy_pos : 0 < K_sy) (hC_s0_nn : 0 ≤ C_s0)
    (hr_nn : 0 ≤ r_err) (hΔx_le : ‖x₁ - x₂‖ ≤ r_err) (hΔσ_le : |σ₁ - σ₂| ≤ r_err)
    (hcomp₁ : ∀ i : Fin m,
      P.lowerIneq x₁ y₁ i ≤ 0 ∧ 0 ≤ s₁ i ∧ s₁ i * P.lowerIneq x₁ y₁ i = -(σ₁ ^ 2))
    (hcomp₂ : ∀ i : Fin m,
      P.lowerIneq x₂ y₂ i ≤ 0 ∧ 0 ≤ s₂ i ∧ s₂ i * P.lowerIneq x₂ y₂ i = -(σ₂ ^ 2))
    (hmvt_ψ : ∀ i : Fin m, |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i -
        inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) (y₁ - y₂)| ≤
      LgX i * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖)
    (hΔs_coord : ∀ i : Fin m, |s₁ i - s₂ i| ≤ ‖s₁ - s₂‖)
    (hΔs_bound : ‖s₁ - s₂‖ ≤ K_sy * ‖y₁ - y₂‖ + C_s0 * r_err) :
    -((m : ℝ) * η * K_sy) * ‖y₁ - y₂‖ ^ 2 -
      (K_sy * L_gx + (m : ℝ) * η * C_s0) * r_err * ‖y₁ - y₂‖ -
      ((m : ℝ) + L_gx * C_s0) * r_err ^ 2 ≤
      ∑ i : Fin m, (s₁ i - s₂ i) * inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) (y₁ - y₂) := by
  let Δx := x₁ - x₂; let Δy := y₁ - y₂; let Δs := s₁ - s₂; let Δσ := σ₁ - σ₂
  have hterm (i : Fin m) : -(Δσ ^ 2) - |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖) ≤
      Δs i * inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy := by
    have ham := am_gm_complementarity (hcomp₁ i).2.1 (hcomp₂ i).2.1 (hcomp₁ i).1 (hcomp₂ i).1
      (hcomp₁ i).2.2 (hcomp₂ i).2.2
    have hm := hmvt_ψ i
    have hdiff : -(Δs i * (inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy -
        (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i))) ≤ |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖) := by
      have h1 : |Δs i * (inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy -
          (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i))| ≤ |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖) := by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      linarith only [(abs_le.mp h1).1]
    change -(σ₁ - σ₂) ^ 2 ≤ (s₁ i - s₂ i) * (P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i) at ham
    dsimp only [Δx, Δy, Δs, Δσ] at hdiff ⊢
    rw [PiLp.sub_apply, mul_sub] at hdiff; rw [PiLp.sub_apply]
    linarith only [ham, hdiff]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  have hsum_bound : -(m : ℝ) * r_err ^ 2 -
      (K_sy * ‖Δy‖ + C_s0 * r_err) * (L_gx * r_err + (m : ℝ) * η * ‖Δy‖) ≤
      ∑ i : Fin m, (-(Δσ ^ 2) - |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖)) := by
    have hΔσ_sq : Δσ ^ 2 ≤ r_err ^ 2 := by
      rw [← sq_abs Δσ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔσ_le 2
    have hm_sq := mul_le_mul_of_nonneg_left hΔσ_sq (Nat.cast_nonneg m)
    have hK_nn : 0 ≤ K_sy * ‖Δy‖ + C_s0 * r_err :=
      add_nonneg (mul_nonneg hK_sy_pos.le (norm_nonneg _)) (mul_nonneg hC_s0_nn hr_nn)
    have hΔs_sum : ∑ i : Fin m, |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖) ≤
        (K_sy * ‖Δy‖ + C_s0 * r_err) * (L_gx * r_err + (m : ℝ) * η * ‖Δy‖) := by
      calc ∑ i : Fin m, |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖)
          ≤ ∑ i : Fin m, (K_sy * ‖Δy‖ + C_s0 * r_err) * (LgX i * r_err + η * ‖Δy‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul ((hΔs_coord i).trans hΔs_bound)
              (add_le_add (mul_le_mul_of_nonneg_left hΔx_le (hLgX i)) (le_refl (η * ‖Δy‖)))
              (add_nonneg (mul_nonneg (hLgX i) (norm_nonneg _))
                (mul_nonneg hη_pos.le (norm_nonneg _)))
              hK_nn
        _ = (K_sy * ‖Δy‖ + C_s0 * r_err) * (L_gx * r_err + (m : ℝ) * η * ‖Δy‖) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hL_gx_eq]; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith only [hm_sq, hΔs_sum]
  calc -((m : ℝ) * η * K_sy) * ‖Δy‖ ^ 2 - (K_sy * L_gx + (m : ℝ) * η * C_s0) * r_err * ‖Δy‖ -
        ((m : ℝ) + L_gx * C_s0) * r_err ^ 2
      = -(m : ℝ) * r_err ^ 2 -
          (K_sy * ‖Δy‖ + C_s0 * r_err) * (L_gx * r_err + (m : ℝ) * η * ‖Δy‖) := by ring
    _ ≤ ∑ i : Fin m, (-(Δσ ^ 2) - |Δs i| * (LgX i * ‖Δx‖ + η * ‖Δy‖)) := hsum_bound
    _ ≤ ∑ i : Fin m, Δs i * inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy := hsum

/-- Uniform a priori Lipschitz bound in `(x, √r)` for nearby roots `(y, s)` of `sbalMapC`
under lower-level strong regularity, independent of `ρ > 0`. -/
theorem apriori_smoothing_root_lipschitz (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ δ_a > (0 : ℝ), ∃ ε_a > (0 : ℝ), ∃ K_a : ℝ≥0,
      ∀ {x₁ x₂ : EuclideanSpace ℝ (Fin d)},
        x₁ ∈ Metric.ball xBar δ_a → x₂ ∈ Metric.ball xBar δ_a →
      ∀ {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → σ₁ < δ_a → 0 ≤ σ₂ → σ₂ < δ_a →
      ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → 0 < ρ₂ →
      ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin l)}, ∀ {s₁ s₂ : EuclideanSpace ℝ (Fin m)},
        WithLp.toLp 2 (y₁, s₁) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε_a →
        WithLp.toLp 2 (y₂, s₂) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε_a →
        P.sbalMapC (σ₁ ^ 2) ρ₁ x₁ y₁ s₁ = 0 →
        P.sbalMapC (σ₂ ^ 2) ρ₂ x₂ y₂ s₂ = 0 →
        ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₂, s₂)‖ ≤
          (K_a : ℝ) * (‖x₁ - x₂‖ + |σ₁ - σ₂|) := by
  classical
  obtain ⟨cH, hcH, hssosc⟩ := P.ssoscCoercive hkkt hsr
  rcases P.hasLowerStrongRegularity_iff.mp hsr with ⟨hlicq, _⟩
  obtain ⟨CN, hCN, hgram⟩ := P.strictGramDecomp hkkt hlicq
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, _, _, _⟩
  obtain ⟨L_act, hL_act⟩ := P.activeLeftInvSM hlicq
  let F_act : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq xBar yBar i = 0
  let Φf := fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2
  let Φg : Fin m → WithLp 2 (Euc d × Euc l) → Euc l :=
    fun i xy ↦ ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2
  let Ψg : Fin m → WithLp 2 (Euc d × Euc l) → ℝ :=
    fun i xy ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2 i
  have hΦf_cd := P.contDiff_grad_lowerObj_sm hsmooth
  have hΦg_cd := P.contDiff_grad_lowerIneq_sm hsmooth
  have hΨg_cd (i : Fin m) : ContDiff ℝ 1 (Ψg i) :=
    ((ep i).contDiff.comp (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2).of_le (by norm_num)
  obtain ⟨Mfx, _, _, _, hΦf_b⟩ := compact_xy_bounds hΦf_cd xBar yBar
  obtain ⟨Mgx, Mgy, hMgx, _, hΦg_b⟩ := compact_xy_bounds_fin hΦg_cd xBar yBar
  obtain ⟨LgX, LgY, hLgX, hLgY, hΨg_b⟩ := compact_xy_bounds_fin hΨg_cd xBar yBar
  obtain ⟨M_gx, hM_gx_eq⟩ : ∃ v : ℝ, v = Finset.univ.sum Mgx := ⟨_, rfl⟩
  obtain ⟨M_gy, hM_gy_eq⟩ : ∃ v : ℝ, v = Finset.univ.sum Mgy := ⟨_, rfl⟩
  obtain ⟨L_gx, hL_gx_eq⟩ : ∃ v : ℝ, v = Finset.univ.sum LgX := ⟨_, rfl⟩
  obtain ⟨L_gy, hL_gy_eq⟩ : ∃ v : ℝ, v = Finset.univ.sum LgY := ⟨_, rfl⟩
  have hM_gx_nn : 0 ≤ M_gx := hM_gx_eq ▸ Finset.sum_nonneg fun i _ ↦ hMgx i
  have hM_gy_nn : 0 ≤ M_gy := hM_gy_eq ▸ Finset.sum_nonneg fun i _ ↦ (hΦg_b i xBar
    (Metric.mem_closedBall_self zero_le_one) yBar (Metric.mem_closedBall_self zero_le_one)).2.trans'
    (norm_nonneg _) |>.trans' (by rfl)
  have hL_gx_nn : 0 ≤ L_gx := hL_gx_eq ▸ Finset.sum_nonneg fun i _ ↦ hLgX i
  have hL_gy_nn : 0 ≤ L_gy := hL_gy_eq ▸ Finset.sum_nonneg fun i _ ↦ hLgY i
  obtain ⟨S_grad, hS_grad_eq⟩ : ∃ v : ℝ,
      v = ∑ i : Fin m, ‖∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar‖ := ⟨_, rfl⟩
  have hS_grad_nn : 0 ≤ S_grad := hS_grad_eq ▸ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  obtain ⟨M_u, hM_u_eq⟩ : ∃ v : ℝ, v = ∑ i : Fin m, |uBar i| := ⟨_, rfl⟩
  have hM_u_nn : 0 ≤ M_u := hM_u_eq ▸ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨u_min, hu_min_eq⟩ : ∃ v : ℝ,
      v = (Finset.univ : Finset {i : Fin m // 0 < uBar i}).fold min 1 fun i ↦ uBar i.1 :=
    ⟨_, rfl⟩
  have hu_min_pos : 0 < u_min := hu_min_eq ▸ pos_fold_min _ _ fun i _ ↦ i.2
  have hu_min_le (i : Fin m) (hi : 0 < uBar i) : u_min ≤ uBar i :=
    hu_min_eq ▸ fold_min_le_mem _ _ (Finset.mem_univ (⟨i, hi⟩ : {j : Fin m // 0 < uBar j}))
  obtain ⟨c_in, hc_in_eq⟩ : ∃ v : ℝ,
      v = (Finset.univ : Finset {i : Fin m // P.lowerIneq xBar yBar i < 0}).fold min 1
        fun i ↦ -P.lowerIneq xBar yBar i.1 := ⟨_, rfl⟩
  have hc_in_pos : 0 < c_in := hc_in_eq ▸ pos_fold_min _ _ fun i _ ↦ neg_pos.mpr i.2
  have hc_in_le (i : Fin m) (hi : P.lowerIneq xBar yBar i < 0) :
      c_in ≤ -P.lowerIneq xBar yBar i :=
    hc_in_eq ▸ fold_min_le_mem _ _
      (Finset.mem_univ (⟨i, hi⟩ : {j : Fin m // P.lowerIneq xBar yBar j < 0}))
  let H_bar := P.lowerLagrangianHessianYY xBar yBar uBar
  obtain ⟨M_H, hM_H_eq⟩ : ∃ v : ℝ, v = ‖H_bar‖ + 1 := ⟨_, rfl⟩
  have hM_H_pos : 0 < M_H := by linarith only [norm_nonneg H_bar, hM_H_eq]
  obtain ⟨c_L, hc_L_eq⟩ : ∃ v : ℝ, v = ‖L_act‖ + 1 := ⟨_, rfl⟩
  have hc_L_pos : 0 < c_L := by linarith only [norm_nonneg L_act, hc_L_eq]
  obtain ⟨K_sy, hK_sy_eq⟩ : ∃ v : ℝ, v = 2 * (m : ℝ) * c_L * M_H + 2 := ⟨_, rfl⟩
  have hK_sy_pos : 0 < K_sy := hK_sy_eq ▸ by
    have : 0 ≤ 2 * (m : ℝ) * c_L * M_H :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hc_L_pos.le)
        hM_H_pos.le
    linarith only [this]
  obtain ⟨R_mult, hR_mult_eq⟩ : ∃ v : ℝ, v = 1 + M_u + M_gy + (m : ℝ) := ⟨_, rfl⟩
  have hR_mult_pos : 0 < R_mult := hR_mult_eq ▸ by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith only [hM_u_nn, hM_gy_nn, this]
  obtain ⟨B_η1, hB1_eq⟩ : ∃ v : ℝ, v = (m : ℝ) * c_L * R_mult + 1 := ⟨_, rfl⟩
  have hB1_pos : 0 < B_η1 := hB1_eq ▸ by
    have : 0 ≤ (m : ℝ) * c_L * R_mult :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hc_L_pos.le) hR_mult_pos.le
    linarith only [this]
  obtain ⟨B_η2, hB2_eq⟩ : ∃ v : ℝ, v = (m : ℝ) * (c_L * S_grad + 1) + 1 := ⟨_, rfl⟩
  have hB2_pos : 0 < B_η2 := hB2_eq ▸ by
    have : 0 ≤ (m : ℝ) * (c_L * S_grad + 1) :=
      mul_nonneg (Nat.cast_nonneg m) (add_nonneg (mul_nonneg hc_L_pos.le hS_grad_nn) zero_le_one)
    linarith only [this]
  obtain ⟨B_η3, hB3_eq⟩ : ∃ v : ℝ, v = 8 * cH * CN ^ 2 * (m : ℝ) ^ 2 + 6 * M_H * CN * (m : ℝ) +
      (m : ℝ) * K_sy + R_mult * (1 + K_sy) + 1 := ⟨_, rfl⟩
  have hB3_pos : 0 < B_η3 := hB3_eq ▸ by
    have h1 : 0 ≤ 8 * cH * CN ^ 2 * (m : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcH.le) (sq_nonneg CN)) (sq_nonneg (m : ℝ))
    have h2 : 0 ≤ 6 * M_H * CN * (m : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_H_pos.le) hCN) (Nat.cast_nonneg m)
    have h3 : 0 ≤ (m : ℝ) * K_sy := mul_nonneg (Nat.cast_nonneg m) hK_sy_pos.le
    have h4 : 0 ≤ R_mult * (1 + K_sy) := mul_nonneg hR_mult_pos.le (by linarith only [hK_sy_pos])
    linarith only [h1, h2, h3, h4]
  obtain ⟨η, hη_eq⟩ : ∃ v : ℝ,
      v = min 1 (min (1 / (2 * B_η1)) (min (1 / (2 * B_η2)) (cH / (2 * B_η3)))) := ⟨_, rfl⟩
  have hη_pos : 0 < η := hη_eq ▸ lt_min zero_lt_one
    (lt_min (div_pos one_pos (by linarith only [hB1_pos]))
      (lt_min (div_pos one_pos (by linarith only [hB2_pos]))
        (div_pos hcH (by linarith only [hB3_pos]))))
  have hη_le1 : η ≤ 1 := hη_eq ▸ min_le_left _ _
  have hη_dual1 : (m : ℝ) * c_L * (η * R_mult) ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * B_η1) := by rw [hη_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
    calc (m : ℝ) * c_L * (η * R_mult) = ((m : ℝ) * c_L * R_mult) * η := by ring
      _ ≤ B_η1 * (1 / (2 * B_η1)) :=
          mul_le_mul (by linarith only [hB1_eq]) h1 hη_pos.le hB1_pos.le
      _ = 1 / 2 := by field_simp [hB1_pos.ne']
  have hη_dual2 : (m : ℝ) * (c_L * S_grad + 1) * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * B_η2) := by
      rw [hη_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc (m : ℝ) * (c_L * S_grad + 1) * η
        ≤ B_η2 * (1 / (2 * B_η2)) :=
          mul_le_mul (by linarith only [hB2_eq]) h1 hη_pos.le hB2_pos.le
      _ = 1 / 2 := by field_simp [hB2_pos.ne']
  have hη_coerc : 2 * cH * (2 * CN * (m : ℝ) * η) ^ 2 + 6 * M_H * CN * (m : ℝ) * η +
      (m : ℝ) * η * K_sy + η * R_mult * (1 + K_sy) ≤ cH / 2 := by
    have h1 : η ≤ cH / (2 * B_η3) := by
      rw [hη_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_le1]
    calc 2 * cH * (2 * CN * (m : ℝ) * η) ^ 2 + 6 * M_H * CN * (m : ℝ) * η +
            (m : ℝ) * η * K_sy + η * R_mult * (1 + K_sy)
        = (8 * cH * CN ^ 2 * (m : ℝ) ^ 2) * η ^ 2 +
            (6 * M_H * CN * (m : ℝ) + (m : ℝ) * K_sy + R_mult * (1 + K_sy)) * η := by ring
      _ ≤ (8 * cH * CN ^ 2 * (m : ℝ) ^ 2) * η +
            (6 * M_H * CN * (m : ℝ) + (m : ℝ) * K_sy + R_mult * (1 + K_sy)) * η := by gcongr
      _ ≤ B_η3 * η := by
          have : 8 * cH * CN ^ 2 * (m : ℝ) ^ 2 +
              (6 * M_H * CN * (m : ℝ) + (m : ℝ) * K_sy + R_mult * (1 + K_sy)) ≤ B_η3 := by
            linarith only [hB3_eq]
          nlinarith only [this, hη_pos]
      _ ≤ B_η3 * (cH / (2 * B_η3)) := mul_le_mul_of_nonneg_left h1 hB3_pos.le
      _ = cH / 2 := by field_simp [hB3_pos.ne']
  obtain ⟨δ_f, hδ_f, h_f_y⟩ := exists_nhd_fderiv_y_close hΦf_cd xBar yBar hη_pos
  obtain ⟨δ_g_min, hδ_g_min, h_g_y⟩ := exists_nhd_fderiv_y_close_fin hΦg_cd xBar yBar hη_pos
  obtain ⟨δ_ψ_min, hδ_ψ_min, h_ψ_y⟩ := exists_nhd_fderiv_y_close_fin hΨg_cd xBar yBar hη_pos
  obtain ⟨δ_cg_min, hδ_cg_min, h_cg⟩ :=
    exists_nhd_val_close_fin (fun i ↦ (hΦg_cd i).continuous) xBar yBar hη_pos
  obtain ⟨δ_in_min, hδ_in_min, h_in_pos₀⟩ :=
    exists_nhd_inact_neg_fin (fun i ↦ (hΨg_cd i).continuous) xBar yBar hc_in_pos
      (fun i hi ↦ hc_in_le i hi)
  obtain ⟨σ_in_sq, hσ_in_sq_eq⟩ : ∃ v : ℝ, v = min 1 (η * c_in ^ 2 / (4 * (L_gy + 1))) := ⟨_, rfl⟩
  obtain ⟨σ_st_sq, hσ_st_sq_eq⟩ : ∃ v : ℝ,
      v = min 1 (min (u_min ^ 2 / 4) (η * u_min ^ 2 / (4 * K_sy))) := ⟨_, rfl⟩
  obtain ⟨σ_max, hσ_max_eq⟩ : ∃ v : ℝ, v = Real.sqrt (min σ_in_sq σ_st_sq) := ⟨_, rfl⟩
  have hσ_in_pos : 0 < σ_in_sq := hσ_in_sq_eq ▸ lt_min zero_lt_one (div_pos
    (mul_pos hη_pos (sq_pos_of_pos hc_in_pos)) (by linarith only [hL_gy_nn]))
  have hσ_st_pos : 0 < σ_st_sq := hσ_st_sq_eq ▸ lt_min zero_lt_one (lt_min
    (div_pos (sq_pos_of_pos hu_min_pos) (by norm_num))
    (div_pos (mul_pos hη_pos (sq_pos_of_pos hu_min_pos)) (by linarith only [hK_sy_pos])))
  have hσ_max_pos : 0 < σ_max := hσ_max_eq ▸ Real.sqrt_pos.mpr (lt_min hσ_in_pos hσ_st_pos)
  obtain ⟨δ_base, hδ_base_eq⟩ : ∃ v : ℝ,
      v = min 1 (min δ_f (min δ_g_min (min δ_ψ_min (min δ_cg_min δ_in_min)))) := ⟨_, rfl⟩
  have hδ_base_pos : 0 < δ_base := hδ_base_eq ▸ lt_min zero_lt_one
    (lt_min hδ_f (lt_min hδ_g_min (lt_min hδ_ψ_min (lt_min hδ_cg_min hδ_in_min))))
  obtain ⟨δ_a, hδ_a_eq⟩ : ∃ v : ℝ, v = min δ_base σ_max := ⟨_, rfl⟩
  obtain ⟨ε_a, hε_a_eq⟩ : ∃ v : ℝ, v = min δ_base (min η (u_min / 2)) := ⟨_, rfl⟩
  have hδ_a_pos : 0 < δ_a := hδ_a_eq ▸ lt_min hδ_base_pos hσ_max_pos
  have hε_a_pos : 0 < ε_a := hε_a_eq ▸ lt_min hδ_base_pos (lt_min hη_pos (half_pos hu_min_pos))
  obtain ⟨C_inσ, hC_inσ_eq⟩ : ∃ v : ℝ, v = 4 / c_in := ⟨_, rfl⟩
  obtain ⟨C_inx, hC_inx_eq⟩ : ∃ v : ℝ, v = 4 / c_in ^ 2 * L_gx := ⟨_, rfl⟩
  obtain ⟨R_x, hR_x_eq⟩ : ∃ v : ℝ, v = Mfx + M_u * M_gx + M_gx := ⟨_, rfl⟩
  have hR_x_nn : 0 ≤ R_x := hR_x_eq ▸ by positivity
  obtain ⟨C_s0, hC_s0_eq⟩ : ∃ v : ℝ,
      v = 2 * ((m : ℝ) * c_L * R_x + ((m : ℝ) * c_L * S_grad + (m : ℝ)) * (C_inx + C_inσ)) :=
    ⟨_, rfl⟩
  have hC_inσ_nn : 0 ≤ C_inσ := hC_inσ_eq ▸ by positivity
  have hC_s0_nn : 0 ≤ C_s0 := hC_s0_eq ▸ by
    have h1 : 0 ≤ C_inx := hC_inx_eq ▸ by positivity
    positivity
  obtain ⟨C_N0, hC_N0_eq⟩ : ∃ v : ℝ, v = CN * (L_gx + (m : ℝ) * (4 / u_min + C_s0)) := ⟨_, rfl⟩
  obtain ⟨A_q, hA_q_eq⟩ : ∃ v : ℝ, v = 3 * M_H * C_N0 + K_sy * L_gx +
      L_gx * C_s0 + (m : ℝ) * η * C_s0 + R_x + η * R_mult * C_s0 := ⟨_, rfl⟩
  obtain ⟨B_q, hB_q_eq⟩ : ∃ v : ℝ, v = 2 * cH * C_N0 ^ 2 + (m : ℝ) + L_gx * C_s0 := ⟨_, rfl⟩
  obtain ⟨K_y, hK_y_eq⟩ : ∃ v : ℝ,
      v = max A_q 0 / (cH / 2) + Real.sqrt (max B_q 0 / (cH / 2) + 1) := ⟨_, rfl⟩
  have hK_y_nn : 0 ≤ K_y := hK_y_eq ▸ by positivity
  let K_a : ℝ≥0 := ⟨K_y + K_sy * K_y + C_s0 + 1,
    by linarith only [hK_y_nn, hC_s0_nn, mul_nonneg hK_sy_pos.le hK_y_nn]⟩
  refine ⟨δ_a, hδ_a_pos, ε_a, hε_a_pos, K_a, fun {x₁ x₂} hx₁ hx₂ {σ₁ σ₂} hσ₁ hσ₁_lt hσ₂ hσ₂_lt
      {ρ₁ ρ₂} hρ₁ hρ₂ {y₁ y₂ s₁ s₂} hy₁ hy₂ hC₁ hC₂ ↦ ?_⟩
  have hx₁_b : x₁ ∈ Metric.ball xBar δ_base :=
    Metric.ball_subset_ball (hδ_a_eq ▸ min_le_left _ _) hx₁
  have hx₂_b : x₂ ∈ Metric.ball xBar δ_base :=
    Metric.ball_subset_ball (hδ_a_eq ▸ min_le_left _ _) hx₂
  have hy₁_dist : ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (yBar, uBar)‖ < ε_a := by
    have h := Metric.mem_ball.mp hy₁; rwa [dist_eq_norm] at h
  have hy₂_dist : ‖WithLp.toLp 2 (y₂, s₂) - WithLp.toLp 2 (yBar, uBar)‖ < ε_a := by
    have h := Metric.mem_ball.mp hy₂; rwa [dist_eq_norm] at h
  have hy₁_l : ‖y₁ - yBar‖ < ε_a :=
    (lpNormMax (WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (yBar, uBar))).1.trans_lt hy₁_dist
  have hs₁_l : ‖s₁ - uBar‖ < ε_a :=
    (lpNormMax (WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (yBar, uBar))).2.trans_lt hy₁_dist
  have hy₂_l : ‖y₂ - yBar‖ < ε_a :=
    (lpNormMax (WithLp.toLp 2 (y₂, s₂) - WithLp.toLp 2 (yBar, uBar))).1.trans_lt hy₂_dist
  have hs₂_l : ‖s₂ - uBar‖ < ε_a :=
    (lpNormMax (WithLp.toLp 2 (y₂, s₂) - WithLp.toLp 2 (yBar, uBar))).2.trans_lt hy₂_dist
  have hy₁_b : y₁ ∈ Metric.ball yBar δ_base := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hy₁_l.trans_le (hε_a_eq ▸ min_le_left _ _)
  have hy₂_b : y₂ ∈ Metric.ball yBar δ_base := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hy₂_l.trans_le (hε_a_eq ▸ min_le_left _ _)
  have hx_sub_1 : ∀ x ∈ Metric.ball xBar δ_base, x ∈ Metric.closedBall xBar 1 := fun x hx ↦
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (hδ_base_eq ▸ min_le_left _ _) hx)
  have hy_sub_1 : ∀ y ∈ Metric.ball yBar δ_base, y ∈ Metric.closedBall yBar 1 := fun y hy ↦
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (hδ_base_eq ▸ min_le_left _ _) hy)
  have hσ₁_sq : σ₁ ^ 2 ≤ min σ_in_sq σ_st_sq := by
    have hlt := hσ₁_lt.trans_le (hδ_a_eq ▸ min_le_right _ _)
    rw [hσ_max_eq, ← Real.sqrt_sq hσ₁] at hlt
    exact ((Real.sqrt_lt_sqrt_iff (sq_nonneg σ₁)).mp hlt).le
  have hσ₂_sq : σ₂ ^ 2 ≤ min σ_in_sq σ_st_sq := by
    have hlt := hσ₂_lt.trans_le (hδ_a_eq ▸ min_le_right _ _)
    rw [hσ_max_eq, ← Real.sqrt_sq hσ₂] at hlt
    exact ((Real.sqrt_lt_sqrt_iff (sq_nonneg σ₂)).mp hlt).le
  have hσ₁_le1 : σ₁ ≤ 1 := by
    nlinarith only [hσ₁, hσ₁_sq.trans ((min_le_left _ _).trans (hσ_in_sq_eq ▸ min_le_left _ _))]
  have hσ₂_le1 : σ₂ ≤ 1 := by
    nlinarith only [hσ₂, hσ₂_sq.trans ((min_le_left _ _).trans (hσ_in_sq_eq ▸ min_le_left _ _))]
  obtain ⟨hgrad₁, hcomp₁⟩ := (P.sbalMapC_eq_zero_iff (sq_nonneg σ₁) hρ₁ x₁ y₁ s₁).mp hC₁
  obtain ⟨hgrad₂, hcomp₂⟩ := (P.sbalMapC_eq_zero_iff (sq_nonneg σ₂) hρ₂ x₂ y₂ s₂).mp hC₂
  let Δx := x₁ - x₂; let Δy := y₁ - y₂; let Δs := s₁ - s₂; let Δσ := σ₁ - σ₂
  let r_err : ℝ := ‖Δx‖ + |Δσ|
  have hr_nn : 0 ≤ r_err := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hΔx_le : ‖Δx‖ ≤ r_err := le_add_of_nonneg_right (abs_nonneg _)
  have hΔσ_le : |Δσ| ≤ r_err := le_add_of_nonneg_left (norm_nonneg _)
  have hδ_le_f : δ_base ≤ δ_f := by
    rw [hδ_base_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_g : δ_base ≤ δ_g_min := by
    rw [hδ_base_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_ψ : δ_base ≤ δ_ψ_min := by
    rw [hδ_base_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_cg : δ_base ≤ δ_cg_min := by
    rw [hδ_base_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_le_in : δ_base ≤ δ_in_min := by
    rw [hδ_base_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hδ_le1 : δ_base ≤ 1 := hδ_base_eq ▸ min_le_left _ _
  have hmvt_f := mvt_xy_approx hΦf_cd (fun x hx y hy ↦ (hΦf_b x hx y hy).1) hδ_le1
    (fun x hx y hy ↦ h_f_y x (Metric.ball_subset_ball hδ_le_f hx) y
      (Metric.ball_subset_ball hδ_le_f hy)) hx₁_b hx₂_b hy₁_b hy₂_b
  have hmvt_g (i : Fin m) := mvt_xy_approx (hΦg_cd i) (fun x hx y hy ↦ (hΦg_b i x hx y hy).1)
    hδ_le1 (fun x hx y hy ↦ h_g_y i x (Metric.ball_subset_ball hδ_le_g hx) y
      (Metric.ball_subset_ball hδ_le_g hy)) hx₁_b hx₂_b hy₁_b hy₂_b
  have hlip_g (i : Fin m) := mvt_xy_lip (hΦg_cd i) (fun x hx y hy ↦ (hΦg_b i x hx y hy).1)
    (fun x hx y hy ↦ (hΦg_b i x hx y hy).2) (hx_sub_1 x₁ hx₁_b) (hx_sub_1 x₂ hx₂_b)
    (hy_sub_1 y₁ hy₁_b) (hy_sub_1 y₂ hy₂_b)
  have hlip_ψ (i : Fin m) : |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| ≤
      LgX i * ‖Δx‖ + LgY i * ‖Δy‖ :=
    mvt_xy_lip (hΨg_cd i) (fun x hx y hy ↦ (hΨg_b i x hx y hy).1)
      (fun x hx y hy ↦ (hΨg_b i x hx y hy).2) (hx_sub_1 x₁ hx₁_b) (hx_sub_1 x₂ hx₂_b)
      (hy_sub_1 y₁ hy₁_b) (hy_sub_1 y₂ hy₂_b)
  have hmvt_ψ (i : Fin m) : |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i -
      inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy| ≤ LgX i * ‖Δx‖ + η * ‖Δy‖ := by
    have hder : fderiv ℝ (fun y' ↦ Ψg i (WithLp.toLp 2 (xBar, y'))) yBar Δy =
        inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) Δy := by rw [inner_gradient_left]
    simpa only [Real.norm_eq_abs, ← hder] using
      mvt_xy_approx (hΨg_cd i) (fun x hx y hy ↦ (hΨg_b i x hx y hy).1) hδ_le1
        (fun x hx y hy ↦ h_ψ_y i x (Metric.ball_subset_ball hδ_le_ψ hx) y
          (Metric.ball_subset_ball hδ_le_ψ hy)) hx₁_b hx₂_b hy₁_b hy₂_b
  have hs₁_coord (i : Fin m) : |s₁ i - uBar i| ≤ η := by
    have h1 := (PiLp.norm_apply_le (s₁ - uBar) i).trans_lt hs₁_l; rw [Real.norm_eq_abs] at h1
    exact h1.le.trans ((hε_a_eq ▸ min_le_right _ _).trans (min_le_left _ _))
  have hΔs_coord (i : Fin m) : |Δs i| ≤ ‖Δs‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le Δs i
  obtain ⟨R, hKKT_decomp, hR_bound⟩ := P.kkt_decomp_and_R_bound xBar yBar uBar hMgx hM_gx_eq
    hM_gy_eq hM_u_eq hM_gx_nn hM_gy_nn hM_u_nn hη_pos hη_le1 hR_x_eq hR_mult_eq hgrad₁ hgrad₂
    hmvt_f hmvt_g hlip_g (fun i ↦ h_cg i x₂ (Metric.ball_subset_ball hδ_le_cg hx₂_b) y₂
      (Metric.ball_subset_ball hδ_le_cg hy₂_b)) hs₁_coord hΔs_coord
  have hΔs_inact_η (i : Fin m) (hi : P.lowerIneq xBar yBar i < 0) :
      |Δs i| ≤ C_inσ * |Δσ| + (4 / c_in ^ 2 * LgX i) * ‖Δx‖ + η * ‖Δy‖ :=
    P.delta_s_inact_bound hc_in_pos hC_inσ_eq hσ₁ hσ₂ hσ₁_le1 hσ₂_le1 hLgX hLgY hL_gy_eq
      hL_gy_nn hη_pos (hσ₂_sq.trans ((min_le_left _ _).trans (hσ_in_sq_eq ▸ min_le_right _ _)))
      (fun j ↦ (hcomp₁ j).2.2) (fun j ↦ (hcomp₂ j).2.2) hlip_ψ
      (h_in_pos₀ i hi x₁ (Metric.ball_subset_ball hδ_le_in hx₁_b) y₁
        (Metric.ball_subset_ball hδ_le_in hy₁_b))
      (h_in_pos₀ i hi x₂ (Metric.ball_subset_ball hδ_le_in hx₂_b) y₂
        (Metric.ball_subset_ball hδ_le_in hy₂_b))
  have hΔs_bound : ‖Δs‖ ≤ K_sy * ‖Δy‖ + C_s0 * r_err :=
    P.delta_s_bound xBar yBar uBar rfl L_act hL_act R hKKT_decomp hc_in_pos hc_L_eq hc_L_pos
      hM_H_eq hM_H_pos hS_grad_eq hK_sy_eq rfl hR_x_nn hR_mult_pos hη_pos hη_dual1 hη_dual2
      hC_inσ_nn hC_inx_eq hC_s0_eq hLgX hL_gx_eq hL_gx_nn hg_le rfl hR_bound hΔs_inact_η
  have hstrict_g (i : Fin m) (hi : 0 < uBar i) :
      |P.lowerIneq x₁ y₁ i - P.lowerIneq x₂ y₂ i| ≤
        (4 / u_min) * |Δσ| + η * ‖Δy‖ + C_s0 * r_err :=
    P.strict_g_diff_bound uBar hu_min_pos hK_sy_pos hC_s0_nn hr_nn
      ((hε_a_eq ▸ min_le_right _ _).trans (min_le_right _ _)) hσ₁ hσ₂ hσ₁_le1 hσ₂_le1
      (hσ₂_sq.trans ((min_le_right _ _).trans (hσ_st_sq_eq ▸ (min_le_right _ _).trans
        (min_le_left _ _))))
      (hσ₂_sq.trans ((min_le_right _ _).trans (hσ_st_sq_eq ▸ (min_le_right _ _).trans
        (min_le_right _ _))))
      hs₁_l hs₂_l (fun j ↦ (hcomp₁ j).2.2) (fun j ↦ (hcomp₂ j).2.2) hΔs_bound (hu_min_le i hi)
  obtain ⟨dyT, dyN, hdy_eq, hdyT_orth, _, hdy_pyth, hdyN_bound⟩ := hgram Δy
  have hH_lower := P.hessian_coercive_lower xBar yBar uBar hcH hCN hM_H_eq hM_H_pos hu_min_pos
    hη_pos hLgX hL_gx_eq hL_gx_nn hC_s0_nn hC_N0_eq hr_nn hΔx_le hΔσ_le hssosc hmvt_ψ hstrict_g
    hdy_eq hdyT_orth hdy_pyth hdyN_bound
  have hcomp_lower := P.comp_sum_lower xBar yBar hLgX hL_gx_eq hη_pos hK_sy_pos hC_s0_nn hr_nn
    hΔx_le hΔσ_le hcomp₁ hcomp₂ hmvt_ψ hΔs_coord hΔs_bound
  have hinner_eq : inner ℝ (H_bar Δy) Δy +
      ∑ i : Fin m, Δs i * inner ℝ (Φg i (WithLp.toLp 2 (xBar, yBar))) Δy + inner ℝ R Δy = 0 := by
    have h0 : inner ℝ (H_bar Δy + ∑ i : Fin m, Δs i • Φg i (WithLp.toLp 2 (xBar, yBar)) + R) Δy =
        0 := by
      rw [show H_bar Δy + ∑ i : Fin m, Δs i • Φg i (WithLp.toLp 2 (xBar, yBar)) + R = 0 from
        hKKT_decomp, inner_zero_left]
    rw [inner_add_left, inner_add_left, sum_inner] at h0; simp_rw [real_inner_smul_left] at h0
    exact h0
  have hR_inner : -((η * R_mult * (1 + K_sy)) * ‖Δy‖ ^ 2 +
      (R_x + η * R_mult * C_s0) * r_err * ‖Δy‖) ≤ inner ℝ R Δy := by
    have h1 : -(‖R‖ * ‖Δy‖) ≤ inner ℝ R Δy := (abs_le.mp (abs_real_inner_le_norm R Δy)).1
    have h2 : ‖R‖ ≤ (η * R_mult * (1 + K_sy)) * ‖Δy‖ + (R_x + η * R_mult * C_s0) * r_err := by
      have hRx_le : R_x * ‖Δx‖ ≤ R_x * r_err := mul_le_mul_of_nonneg_left hΔx_le hR_x_nn
      have hRs : η * R_mult * (‖Δy‖ + ‖Δs‖) ≤
          η * R_mult * (‖Δy‖ + (K_sy * ‖Δy‖ + C_s0 * r_err)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hΔs_bound)
          (mul_nonneg hη_pos.le hR_mult_pos.le)
      linarith only [hR_bound, hRx_le, hRs]
    linarith only [h1, mul_le_mul_of_nonneg_right h2 (norm_nonneg Δy)]
  have hquad : (cH / 2) * ‖Δy‖ ^ 2 ≤ A_q * r_err * ‖Δy‖ + B_q * r_err ^ 2 :=
    quadCombine (norm_nonneg Δy) hr_nn hL_gx_nn hC_s0_nn hη_coerc hA_q_eq hB_q_eq
      hH_lower hcomp_lower hR_inner hinner_eq
  have hΔy_le : ‖Δy‖ ≤ K_y * r_err :=
    hK_y_eq ▸ quadAbsorb (half_pos hcH) (norm_nonneg Δy) hr_nn hquad
  have hΔs_le : ‖Δs‖ ≤ (K_sy * K_y + C_s0) * r_err := by
    have h1 := hΔs_bound.trans (add_le_add (mul_le_mul_of_nonneg_left hΔy_le hK_sy_pos.le)
      (le_refl (C_s0 * r_err)))
    linarith only [h1]
  have hΔys : ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₂, s₂)‖ ≤ ‖Δy‖ + ‖Δs‖ := by
    rw [show WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₂, s₂) = WithLp.toLp 2 (Δy, Δs) from
      lpInj rfl rfl]; exact lpNormLe Δy Δs
  calc ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₂, s₂)‖
      ≤ ‖Δy‖ + ‖Δs‖ := hΔys
    _ ≤ K_y * r_err + (K_sy * K_y + C_s0) * r_err := add_le_add hΔy_le hΔs_le
    _ ≤ (K_a : ℝ) * (‖x₁ - x₂‖ + |σ₁ - σ₂|) := by
        change _ ≤ (K_y + K_sy * K_y + C_s0 + 1) * r_err; linarith only [hr_nn]

end BilevelProblem

end Papers.arxiv_2408_09661
