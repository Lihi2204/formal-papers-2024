module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_00027.KernelAndMoments
public import Papers.arxiv_2402_00027.LimitCounterexamples
public import Papers.arxiv_2402_00027.MeanFieldLimit

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharpness of Second-Moment Regularity for Large-Bandwidth Second-Order Vanishing

Re-exports `LimitCounterexamples` and proves a constructive 1D heavy-tailed counterexample showing
that `MemLp A 2 ν` in `tendsto_meanFieldSecondApproxDeriv_atTop` (Lemma 6(2), third bullet) cannot
be omitted even when `ν = ρ dLeb` has a smooth strictly positive probability density with finite
second parameter moment (`MemLp id 2 ν`) and invertible unweighted covariance `C_0`, `A` is a
smooth polynomial, and all finite-bandwidth local Gaussian moments converge for every `r > 0`.

## Main declarations

* `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldSecondApproxDeriv`:
  for `ρ(z) = (3 / 2)(1 + |z 0|)^(-4)` and `A(z) = (z 0)^4`, `meanFieldSecondApproxDeriv` at `x = 0`
  is uniformly bounded below by `(1 / 98304) * exp(-5) > 0` for all `r ≥ 4` and hence does not
  converge to `0` as `r → ∞`.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`), Section 3.3
(Lemma `Properties of the mean field approximation`, item 2, line 504; lines 496–525).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

section AsymptoticCounterexamples

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private def e1Basis : E1 := EuclideanSpace.single 0 (1 : ℝ)

private lemma eq_coord_smul_e1Basis (z : E1) : z = z.ofLp 0 • e1Basis := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [e1Basis]

private lemma norm_e1Basis : ‖e1Basis‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]; simp [e1Basis]

private lemma inner_e1Basis_self : ⟪e1Basis, e1Basis⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e1Basis, one_pow]

private lemma norm_e1_eq_abs (z : E1) : ‖z‖ = |z.ofLp 0| := by
  conv_lhs => rw [eq_coord_smul_e1Basis z]
  rw [norm_smul, norm_e1Basis, mul_one, Real.norm_eq_abs]

private lemma inner_e1_eq_mul (u v : E1) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  conv_lhs => rw [eq_coord_smul_e1Basis u, eq_coord_smul_e1Basis v]
  rw [real_inner_smul_left, real_inner_smul_right, inner_e1Basis_self, mul_one]

private def toLp1Equiv : (Fin 1 → ℝ) ≃ᵐ E1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv

private lemma integrable_e1_of_real {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    Integrable (fun z : E1 ↦ φ (z.ofLp 0)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb toLp1Equiv.measurableEmbedding]
  have hfn : ((fun z : E1 ↦ φ (z.ofLp 0)) ∘ WithLp.toLp 2) = fun y : Fin 1 → ℝ ↦ ∏ i, φ (y i) := by
    ext y; simp
  rw [hfn]
  exact Integrable.fintype_prod (μ := fun _ : Fin 1 ↦ (volume : Measure ℝ)) fun _ ↦ hφ

private lemma integral_e1_eq_real (φ : ℝ → ℝ) : (∫ z : E1, φ (z.ofLp 0)) = ∫ t : ℝ, φ t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integral_comp toLp1Equiv.measurableEmbedding]
  have hfn : (fun y : Fin 1 → ℝ ↦ φ ((WithLp.toLp 2 y).ofLp 0)) = fun y ↦ ∏ i, φ (y i) := by
    ext y; simp
  rw [hfn]
  change (∫ y : Fin 1 → ℝ, (∏ i : Fin 1, φ (y i)) ∂(Measure.pi fun _ ↦ volume)) = ∫ t : ℝ, φ t
  rw [integral_fintype_prod_eq_prod]; simp

private lemma integral_withDensity_e1 {ρ : E1 → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E1 → G) :
    ∫ z, φ z ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) = ∫ z, ρ z • φ z := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn z)])

private lemma integrable_withDensity_e1_iff {ρ : E1 → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E1 → G) :
    Integrable φ (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) ↔
      Integrable (fun z ↦ ρ z • φ z) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn z)])

private lemma isProbMeasure_withDensity_of_integral_one {ρ : E1 → ℝ} (_hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume) (hρ_one : ∫ z, ρ z = 1) :
    IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
    hρ_one, ENNReal.ofReal_one]

private lemma meanFieldWeight_normalizedGaussian_eq_gaussian (d : ℕ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x z : EuclideanSpace ℝ (Fin d)) :
    meanFieldWeight (normalizedGaussianKernel d r) ν x z =
      meanFieldWeight (gaussianKernel r) ν x z := by
  simp only [meanFieldWeight_apply, normalizedGaussianKernel_apply, gaussianKernel_apply,
    integral_const_mul]
  exact mul_div_mul_left _ _ (by positivity)

private lemma ring_inverse_smul_one {R : Type*} [Ring R] [Algebra ℝ R] {c : ℝ} (hc : c ≠ 0) :
    Ring.inverse (c • (1 : R)) = c⁻¹ • (1 : R) := by
  let u : Rˣ := ⟨c • 1, c⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul]⟩
  exact Ring.inverse_unit u
/-! ### Counterexample 5: Sharpness of `MemLp A 2 ν` in Large-Bandwidth Second Derivative -/

private def rhoHeavy1D (t : ℝ) : ℝ := (3 / 2 : ℝ) * ((1 + |t|) ^ 4)⁻¹

private lemma rhoHeavy1D_even (t : ℝ) : rhoHeavy1D (-t) = rhoHeavy1D t := by simp [rhoHeavy1D]

private lemma rhoHeavy1D_pos (t : ℝ) : 0 < rhoHeavy1D t := by
  dsimp [rhoHeavy1D]; have : 0 < 1 + |t| := by positivity
  positivity

private lemma rhoHeavy1D_le (t : ℝ) : rhoHeavy1D t ≤ 3 / 2 := by
  dsimp [rhoHeavy1D]
  exact mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg t])))

@[fun_prop]
private lemma continuous_rhoHeavy1D : Continuous rhoHeavy1D := by
  unfold rhoHeavy1D
  exact continuous_const.mul ((Continuous.inv₀ (by fun_prop : Continuous fun t : ℝ ↦ (1 + |t|) ^ 4))
    fun t ↦ pow_ne_zero 4 (by linarith [abs_nonneg t]))

private lemma even_integrable_and_integral_eq_two_mul_Ioi {g : ℝ → ℝ}
    (heven : ∀ t, g (-t) = g t) (hIoi : IntegrableOn g (Set.Ioi 0) volume) :
    Integrable g volume ∧ (∫ t : ℝ, g t) = 2 * ∫ t in Set.Ioi 0, g t := by
  have hi_pos : Integrable ((Set.Ioi (0 : ℝ)).indicator g) volume :=
    hIoi.integrable_indicator measurableSet_Ioi
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hi_neg : Integrable (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (-t)) volume :=
    (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hi_pos
  have hae : g =ᵐ[volume] fun t : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator g t + (Set.Ioi (0 : ℝ)).indicator g (-t) := by
    have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton (0 : ℝ)
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) h0
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exfalso; apply ht
      have h1 : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : -t ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp [h1, h2, heven t]
    · rfl
    · exfalso; apply ht
      have h1 : t ∈ Set.Ioi (0 : ℝ) := hgt
      have h2 : -t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (by linarith)
      simp [h1, h2]
  have hint_g : Integrable g volume := (hi_pos.add hi_neg).congr hae.symm
  refine ⟨hint_g, ?_⟩
  rw [integral_congr_ae hae, integral_add hi_pos hi_neg]
  have hneg_eq : (∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator g (-t)) =
      ∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator g t :=
    hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      ((Set.Ioi (0 : ℝ)).indicator g)
  rw [hneg_eq, integral_indicator measurableSet_Ioi]
  ring

private lemma rhoHeavy1D_moments :
    Integrable rhoHeavy1D volume ∧ (∫ t : ℝ, rhoHeavy1D t = 1) ∧
    Integrable (fun t : ℝ ↦ t ^ 2 * rhoHeavy1D t) volume ∧
    (∫ t : ℝ, t ^ 2 * rhoHeavy1D t = 1) := by
  have h1pt_lim : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun t : ℝ ↦ ((1 + t) ^ k)⁻¹) atTop (𝓝 0) := fun k hk ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    exact tendsto_inv_atTop_zero.comp h1
  -- Zeroth moment on `(0, ∞)`: antiderivative `-(1 / 2) * ((1 + t) ^ 3)⁻¹`
  have hderiv0 : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * ((1 + s) ^ 3)⁻¹) (rhoHeavy1D t) t := by
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd_pow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3) (3 * (1 + t) ^ (3 - 1) * 1) t :=
      ((hasDerivAt_id t).const_add 1).pow 3
    have hd_inv := (hd_pow.inv (pow_ne_zero 3 ht_pos.ne')).const_mul (-(1 / 2 : ℝ))
    convert hd_inv using 1
    dsimp [rhoHeavy1D]
    rw [abs_of_nonneg ht]
    field_simp [ht_pos.ne']
  have hlim0 : Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * ((1 + s) ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa using (h1pt_lim 3 (by omega)).const_mul (-(1 / 2 : ℝ))
  have hint0_Ioi := integrableOn_Ioi_deriv_of_nonneg' hderiv0
    (fun t _ ↦ (rhoHeavy1D_pos t).le) hlim0
  have hval0_Ioi := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv0
    (fun t _ ↦ (rhoHeavy1D_pos t).le) hlim0
  obtain ⟨hint0, hval0⟩ := even_integrable_and_integral_eq_two_mul_Ioi rhoHeavy1D_even hint0_Ioi
  have hval0' : ∫ t : ℝ, rhoHeavy1D t = 1 := by rw [hval0, hval0_Ioi]; norm_num
  -- Second moment on `(0, ∞)`: antiderivative `-(3/2)(1+t)⁻¹ + (3/2)(1+t)⁻² - (1/2)(1+t)⁻³`
  let F2 : ℝ → ℝ := fun s ↦
    -(3 / 2 : ℝ) * ((1 + s) ^ 1)⁻¹ + (3 / 2 : ℝ) * ((1 + s) ^ 2)⁻¹ -
      (1 / 2 : ℝ) * ((1 + s) ^ 3)⁻¹
  have hderiv2 : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F2 (t ^ 2 * rhoHeavy1D t) t := by
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd1 := ((hasDerivAt_id' t).const_add (1 : ℝ)).pow 1
    have hd2 := ((hasDerivAt_id' t).const_add (1 : ℝ)).pow 2
    have hd3 := ((hasDerivAt_id' t).const_add (1 : ℝ)).pow 3
    have hdF := (((hd1.inv (pow_ne_zero 1 ht_pos.ne')).const_mul (-(3 / 2 : ℝ))).add
      ((hd2.inv (pow_ne_zero 2 ht_pos.ne')).const_mul (3 / 2 : ℝ))).sub
      ((hd3.inv (pow_ne_zero 3 ht_pos.ne')).const_mul (1 / 2 : ℝ))
    convert hdF using 1
    dsimp [rhoHeavy1D]
    rw [abs_of_nonneg ht]
    push_cast
    field_simp [ht_pos.ne']
    ring
  have hlim2 : Tendsto F2 atTop (𝓝 0) := by
    have l1 := (h1pt_lim 1 (by omega)).const_mul (-(3 / 2 : ℝ))
    have l2 := (h1pt_lim 2 (by omega)).const_mul (3 / 2 : ℝ)
    have l3 := (h1pt_lim 3 (by omega)).const_mul (1 / 2 : ℝ)
    simpa [F2] using (l1.add l2).sub l3
  have hint2_Ioi := integrableOn_Ioi_deriv_of_nonneg' hderiv2
    (fun t _ ↦ mul_nonneg (sq_nonneg t) (rhoHeavy1D_pos t).le) hlim2
  have hval2_Ioi := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv2
    (fun t _ ↦ mul_nonneg (sq_nonneg t) (rhoHeavy1D_pos t).le) hlim2
  obtain ⟨hint2, hval2⟩ := even_integrable_and_integral_eq_two_mul_Ioi
    (fun t ↦ by simp [rhoHeavy1D_even]) hint2_Ioi
  have hval2' : ∫ t : ℝ, t ^ 2 * rhoHeavy1D t = 1 := by
    rw [hval2, hval2_Ioi]; dsimp [F2]; norm_num
  exact ⟨hint0, hval0', hint2, hval2'⟩

/-- Pointwise nonnegativity of the 4-flip symmetrized covariance kernel for `W` and `W^4` under
exponential tilt `a ≥ 0`. -/
private lemma four_flip_quartic_kernel_nonneg {a : ℝ} (ha : 0 ≤ a) (t u : ℝ) :
    0 ≤ (t ^ 4 - u ^ 4) *
      ((t - u) * (Real.exp (a * (t + u)) - Real.exp (-(a * (t + u)))) +
        (t + u) * (Real.exp (a * (t - u)) - Real.exp (-(a * (t - u))))) := by
  let K : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 4 - y ^ 4) *
    ((x - y) * (Real.exp (a * (x + y)) - Real.exp (-(a * (x + y)))) +
      (x + y) * (Real.exp (a * (x - y)) - Real.exp (-(a * (x - y)))))
  have hK_neg_left : ∀ x y, K (-x) y = K x y := fun x y ↦ by
    dsimp [K]
    have h1 : a * (-x + y) = -(a * (x - y)) := by ring
    have h3 : a * (-x - y) = -(a * (x + y)) := by ring
    rw [h1, h3, neg_neg, neg_neg]; ring
  have hK_neg_right : ∀ x y, K x (-y) = K x y := fun x y ↦ by
    dsimp [K]
    have h1 : a * (x + -y) = a * (x - y) := by ring
    have h2 : a * (x - -y) = a * (x + y) := by ring
    rw [h1, h2]; ring
  have hK_abs : K t u = K |t| |u| := by
    have ht : K t u = K |t| u := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hK_neg_left]
    have hu : K |t| u = K |t| |u| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hK_neg_right]
    exact ht.trans hu
  have hK_swap : ∀ x y, K y x = K x y := fun x y ↦ by
    dsimp [K]
    have h1 : a * (y + x) = a * (x + y) := by ring
    have h2 : a * (y - x) = -(a * (x - y)) := by ring
    rw [h1, h2, neg_neg]; ring
  have hK_pos_ord : ∀ x y, 0 ≤ y → y ≤ x → 0 ≤ K x y := fun x y hy hyx ↦ by
    dsimp [K]
    have hx4 : 0 ≤ x ^ 4 - y ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx 4)
    have he1 : 0 ≤ Real.exp (a * (x + y)) - Real.exp (-(a * (x + y))) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have he2 : 0 ≤ Real.exp (a * (x - y)) - Real.exp (-(a * (x - y))) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    exact mul_nonneg hx4 (add_nonneg (mul_nonneg (by linarith) he1)
      (mul_nonneg (by linarith) he2))
  change 0 ≤ K t u
  rw [hK_abs]
  rcases le_total |u| |t| with h | h
  · exact hK_pos_ord |t| |u| (abs_nonneg u) h
  · rw [← hK_swap]; exact hK_pos_ord |u| |t| (abs_nonneg t) h

private lemma integrable_abs_pow_mul_exp {r : ℝ} (hr : 0 < r) (m : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ m * Real.exp (-u ^ 2 / (2 * r))) volume := by
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have h1 := (integrable_rpow_mul_exp_neg_mul_sq (b := (2 * r)⁻¹) (by positivity) hm_gt).norm
  refine h1.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow]
  congr 2; ring

private lemma integrable_pow_mul_tilted_rhoHeavy {r : ℝ} (hr : 0 < r) (s : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t))
      volume := by
  have hcont : Continuous (fun t : ℝ ↦
      t ^ k * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)) := by fun_prop
  have hshift : Integrable (fun u : ℝ ↦
      (2 : ℝ) ^ k * (|u| ^ k + |s| ^ k) * Real.exp (-u ^ 2 / (2 * r))) volume := by
    have hsum := ((integrable_abs_pow_mul_exp hr k).add
      ((integrable_abs_pow_mul_exp hr 0).const_mul (|s| ^ k))).const_mul ((2 : ℝ) ^ k)
    refine hsum.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]; simp only [pow_zero, one_mul]; ring
  refine ((hshift.comp_sub_right s).const_mul (3 / 2 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (rhoHeavy1D_pos t), show -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) by ring]
  have htri : |t| ^ k ≤ (2 : ℝ) ^ k * (|t - s| ^ k + |s| ^ k) := by
    have h1 : |t| ≤ 2 * max |t - s| |s| := by
      have : |t| ≤ |t - s| + |s| := by
        calc |t| = |(t - s) + s| := by ring_nf
          _ ≤ |t - s| + |s| := abs_add_le _ _
      linarith [le_max_left |t - s| |s|, le_max_right |t - s| |s|]
    calc |t| ^ k ≤ (2 * max |t - s| |s|) ^ k := pow_le_pow_left₀ (abs_nonneg t) h1 k
      _ = (2 : ℝ) ^ k * (max |t - s| |s|) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (|t - s| ^ k + |s| ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases |t - s| |s| with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; linarith [pow_nonneg (abs_nonneg s) k]
          · rw [h]; linarith [pow_nonneg (abs_nonneg (t - s)) k]
  calc |t| ^ k * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)
      ≤ ((2 : ℝ) ^ k * (|t - s| ^ k + |s| ^ k)) *
          (Real.exp (-(s - t) ^ 2 / (2 * r)) * (3 / 2)) :=
        mul_le_mul htri (mul_le_mul_of_nonneg_left (rhoHeavy1D_le t) (Real.exp_nonneg _))
          (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le) (by positivity)
    _ = (3 / 2 : ℝ) * ((2 : ℝ) ^ k * (|t - s| ^ k + |s| ^ k) *
          Real.exp (-(s - t) ^ 2 / (2 * r))) := by ring

private def tiltedMoment (r : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ t : ℝ, t ^ k * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)

/-- 4-flip product-integral identity and lower bound for the tilted quartic covariance
`I₀ * I₅ - I₁ * I₄` under `q(t) = exp(-(s - t)^2 / (2 * r)) * rhoHeavy1D t`. -/
private lemma tilted_quartic_cov_bounds {r : ℝ} (hr : 4 ≤ r) (s : ℝ) :
    (0 ≤ s →
      0 ≤ tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) ∧
    (1 ≤ s → s ≤ 2 → (9 / 16384 : ℝ) * Real.exp (-4) ≤
      tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t
  let I0 := ∫ t, q t
  let I1 := ∫ t, t * q t
  let I4 := ∫ t, t ^ 4 * q t
  let I5 := ∫ t, t ^ 5 * q t
  have hI0_eq : tiltedMoment r 0 s = I0 := by simp [tiltedMoment, I0, q]
  have hI1_eq : tiltedMoment r 1 s = I1 := by simp [tiltedMoment, I1, q]
  have hI4_eq : tiltedMoment r 4 s = I4 := rfl
  have hI5_eq : tiltedMoment r 5 s = I5 := rfl
  rw [hI0_eq, hI1_eq, hI4_eq, hI5_eq]
  have hr_pos : 0 < r := by linarith
  have hq_int : ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k * q t) volume :=
    integrable_pow_mul_tilted_rhoHeavy hr_pos s
  have hq0 : Integrable q volume := by simpa using hq_int 0
  have hq1 : Integrable (fun t ↦ t * q t) volume := by simpa using hq_int 1
  have hq4 : Integrable (fun t ↦ t ^ 4 * q t) volume := hq_int 4
  have hq5 : Integrable (fun t ↦ t ^ 5 * q t) volume := hq_int 5
  let P : ℝ × ℝ → ℝ := fun p ↦ q p.1 * q p.2 * (p.1 - p.2) * (p.1 ^ 4 - p.2 ^ 4)
  have hP_decomp : P = fun p ↦
      ((q p.1 * (p.2 ^ 5 * q p.2) + (p.1 ^ 5 * q p.1) * q p.2) -
        (p.1 * q p.1) * (p.2 ^ 4 * q p.2)) -
        (p.1 ^ 4 * q p.1) * (p.2 * q p.2) := by
    funext p; dsimp [P]; ring
  have hp1 := hq0.mul_prod hq5
  have hp2 := hq5.mul_prod hq0
  have hp3 := hq1.mul_prod hq4
  have hp4 := hq4.mul_prod hq1
  have hP_int : Integrable P (volume.prod volume) := by
    rw [hP_decomp]; exact ((hp1.add hp2).sub hp3).sub hp4
  have h2cov_eq : 2 * (I0 * I5 - I1 * I4) = ∫ p, P p ∂(volume.prod volume) := by
    have hi1 : ∫ p : ℝ × ℝ, q p.1 * (p.2 ^ 5 * q p.2) ∂(volume.prod volume) = I0 * I5 :=
      integral_prod_mul q (fun t ↦ t ^ 5 * q t)
    have hi2 : ∫ p : ℝ × ℝ, (p.1 ^ 5 * q p.1) * q p.2 ∂(volume.prod volume) = I5 * I0 :=
      integral_prod_mul (fun t ↦ t ^ 5 * q t) q
    have hi3 : ∫ p : ℝ × ℝ, (p.1 * q p.1) * (p.2 ^ 4 * q p.2) ∂(volume.prod volume) = I1 * I4 :=
      integral_prod_mul (fun t ↦ t * q t) (fun t ↦ t ^ 4 * q t)
    have hi4 : ∫ p : ℝ × ℝ, (p.1 ^ 4 * q p.1) * (p.2 * q p.2) ∂(volume.prod volume) = I4 * I1 :=
      integral_prod_mul (fun t ↦ t ^ 4 * q t) (fun t ↦ t * q t)
    have hsub1 := integral_sub ((hp1.add hp2).sub hp3) hp4
    have hsub2 := integral_sub (hp1.add hp2) hp3
    have hadd1 := integral_add hp1 hp2
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd1
    rw [hP_decomp, hsub1, hsub2, hadd1, hi1, hi2, hi3, hi4]
    ring
  -- Average `P` over the 4 sign flips `(±t, ±u)` on `ℝ × ℝ`
  let e_pn : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let e_np : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  let e_nn : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hmp_id := MeasurePreserving.id (volume : Measure ℝ)
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hmp_pn : MeasurePreserving e_pn (volume.prod volume) (volume.prod volume) :=
    hmp_id.prod hmp_neg
  have hmp_np : MeasurePreserving e_np (volume.prod volume) (volume.prod volume) :=
    hmp_neg.prod hmp_id
  have hmp_nn : MeasurePreserving e_nn (volume.prod volume) (volume.prod volume) :=
    hmp_neg.prod hmp_neg
  let S : ℝ × ℝ → ℝ := fun p ↦ P p + P (e_pn p) + P (e_np p) + P (e_nn p)
  have hS_int : Integrable S (volume.prod volume) := by
    have h_pn : Integrable (fun p ↦ P (e_pn p)) (volume.prod volume) :=
      (hmp_pn.integrable_comp_emb e_pn.measurableEmbedding).mpr hP_int
    have h_np : Integrable (fun p ↦ P (e_np p)) (volume.prod volume) :=
      (hmp_np.integrable_comp_emb e_np.measurableEmbedding).mpr hP_int
    have h_nn : Integrable (fun p ↦ P (e_nn p)) (volume.prod volume) :=
      (hmp_nn.integrable_comp_emb e_nn.measurableEmbedding).mpr hP_int
    exact ((hP_int.add h_pn).add h_np).add h_nn
  have h8cov_eq : 8 * (I0 * I5 - I1 * I4) = ∫ p, S p ∂(volume.prod volume) := by
    have h_pn : Integrable (fun p ↦ P (e_pn p)) (volume.prod volume) :=
      (hmp_pn.integrable_comp_emb e_pn.measurableEmbedding).mpr hP_int
    have h_np : Integrable (fun p ↦ P (e_np p)) (volume.prod volume) :=
      (hmp_np.integrable_comp_emb e_np.measurableEmbedding).mpr hP_int
    have h_nn : Integrable (fun p ↦ P (e_nn p)) (volume.prod volume) :=
      (hmp_nn.integrable_comp_emb e_nn.measurableEmbedding).mpr hP_int
    have ha1 := integral_add ((hP_int.add h_pn).add h_np) h_nn
    have ha2 := integral_add (hP_int.add h_pn) h_np
    have ha3 := integral_add hP_int h_pn
    dsimp only [Pi.add_apply] at ha1 ha2
    change ∫ p, (P p + P (e_pn p)) ∂(volume.prod volume) = _ at ha3
    dsimp only [S]
    rw [ha1, ha2, ha3,
      hmp_pn.integral_comp e_pn.measurableEmbedding P,
      hmp_np.integral_comp e_np.measurableEmbedding P,
      hmp_nn.integral_comp e_nn.measurableEmbedding P, ← h2cov_eq]
    ring
  have hS_formula : ∀ p : ℝ × ℝ, S p =
      Real.exp (-s ^ 2 / r) *
        (Real.exp (-p.1 ^ 2 / (2 * r)) * rhoHeavy1D p.1) *
        (Real.exp (-p.2 ^ 2 / (2 * r)) * rhoHeavy1D p.2) *
        ((p.1 ^ 4 - p.2 ^ 4) *
          ((p.1 - p.2) * (Real.exp ((s / r) * (p.1 + p.2)) -
              Real.exp (-((s / r) * (p.1 + p.2)))) +
            (p.1 + p.2) * (Real.exp ((s / r) * (p.1 - p.2)) -
              Real.exp (-((s / r) * (p.1 - p.2)))))) := by
    intro ⟨t, u⟩
    have hq_exp : ∀ x : ℝ, q x = Real.exp (-s ^ 2 / (2 * r)) * Real.exp ((s / r) * x) *
          (Real.exp (-x ^ 2 / (2 * r)) * rhoHeavy1D x) := fun x ↦ by
      dsimp only [q]
      rw [show -(s - x) ^ 2 / (2 * r) =
          (-s ^ 2 / (2 * r) + (s / r) * x) + (-x ^ 2 / (2 * r)) by ring,
        Real.exp_add, Real.exp_add]; ring
    have hexp_s2 : Real.exp (-s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r)) =
        Real.exp (-s ^ 2 / r) := by rw [← Real.exp_add]; congr 1; ring
    have he_pn : e_pn (t, u) = (t, -u) := rfl
    have he_np : e_np (t, u) = (-t, u) := rfl
    have he_nn : e_nn (t, u) = (-t, -u) := rfl
    change P (t, u) + P (e_pn (t, u)) + P (e_np (t, u)) + P (e_nn (t, u)) = _
    rw [he_pn, he_np, he_nn]; dsimp only [P]
    rw [hq_exp t, hq_exp u, hq_exp (-t), hq_exp (-u), rhoHeavy1D_even t, rhoHeavy1D_even u]
    have he1 : Real.exp (s / r * t) * Real.exp (s / r * u) = Real.exp ((s / r) * (t + u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (s / r * t) * Real.exp (s / r * -u) = Real.exp ((s / r) * (t - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (s / r * -t) * Real.exp (s / r * u) = Real.exp (-((s / r) * (t - u))) := by
      rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (s / r * -t) * Real.exp (s / r * -u) = Real.exp (-((s / r) * (t + u))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show (-t) ^ 2 = t ^ 2 by ring, show (-u) ^ 2 = u ^ 2 by ring,
      show (-t) ^ 4 = t ^ 4 by ring, show (-u) ^ 4 = u ^ 4 by ring]
    calc _ = (Real.exp (-s ^ 2 / (2 * r)) * Real.exp (-s ^ 2 / (2 * r))) *
          (Real.exp (-t ^ 2 / (2 * r)) * rhoHeavy1D t) *
          (Real.exp (-u ^ 2 / (2 * r)) * rhoHeavy1D u) *
          ((t ^ 4 - u ^ 4) *
            ((t - u) * (Real.exp (s / r * t) * Real.exp (s / r * u) -
                Real.exp (s / r * -t) * Real.exp (s / r * -u)) +
              (t + u) * (Real.exp (s / r * t) * Real.exp (s / r * -u) -
                Real.exp (s / r * -t) * Real.exp (s / r * u)))) := by ring
      _ = _ := by rw [hexp_s2, he1, he2, he3, he4]
  have hS_nn_of_s : 0 ≤ s → ∀ p, 0 ≤ S p := fun hs p ↦ by
    rw [hS_formula p]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos p.1).le))
      (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos p.2).le))
      (four_flip_quartic_kernel_nonneg (div_nonneg hs hr_pos.le) p.1 p.2)
  refine ⟨fun hs ↦ ?_, fun hs1 hs2 ↦ ?_⟩
  · have h0 : 0 ≤ 8 * (I0 * I5 - I1 * I4) := by
      rw [h8cov_eq]; exact integral_nonneg (hS_nn_of_s hs)
    linarith
  · have hs0 : 0 ≤ s := by linarith
    let Qrect : Set (ℝ × ℝ) := Set.Icc (Real.sqrt r) (2 * Real.sqrt r) ×ˢ Set.Icc (0 : ℝ) 1
    have hsr_ge2 : 2 ≤ Real.sqrt r := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrect_le := setIntegral_le_integral (s := Qrect) hS_int
      (Eventually.of_forall (hS_nn_of_s hs0))
    let c_low : ℝ := (9 / 4096 : ℝ) * Real.exp (-4)
    have hQ_meas : MeasurableSet Qrect := measurableSet_Icc.prod measurableSet_Icc
    have hQ_fin : (volume.prod volume) Qrect ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hrect_lb : (∫ _ in Qrect, c_low ∂(volume.prod volume)) ≤
        ∫ p in Qrect, S p ∂(volume.prod volume) := by
      refine setIntegral_mono_on (integrableOn_const hQ_fin) hS_int.integrableOn hQ_meas
        fun ⟨t, u⟩ ⟨ht, hu⟩ ↦ ?_
      have ht_lo : Real.sqrt r ≤ t := ht.1
      have ht_hi : t ≤ 2 * Real.sqrt r := ht.2
      have ht_ge2 : 2 ≤ t := hsr_ge2.trans ht_lo
      have hu_lo : 0 ≤ u := hu.1
      have hu_hi : u ≤ 1 := hu.2
      rw [hS_formula (t, u)]
      have he_s : Real.exp (-1) ≤ Real.exp (-s ^ 2 / r) := by
        rw [Real.exp_le_exp]
        have hs_sq : s ^ 2 ≤ 4 := by nlinarith
        rw [le_div_iff₀ hr_pos]; linarith
      have he_t : Real.exp (-2) ≤ Real.exp (-t ^ 2 / (2 * r)) := by
        rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
        have ht_sq : t ^ 2 ≤ 4 * r := by
          calc t ^ 2 ≤ (2 * Real.sqrt r) ^ 2 := pow_le_pow_left₀ (by linarith) ht_hi 2
            _ = 4 * r := by rw [mul_pow, Real.sq_sqrt hr_pos.le]; ring
        linarith
      have hρ_t : (3 / 32 : ℝ) * (t ^ 4)⁻¹ ≤ rhoHeavy1D t := by
        dsimp [rhoHeavy1D]
        rw [abs_of_nonneg (by linarith)]
        have h1t : (1 + t) ^ 4 ≤ 16 * t ^ 4 := by
          calc (1 + t) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 16 * t ^ 4 := by ring
        have hinv : (16 * t ^ 4)⁻¹ ≤ ((1 + t) ^ 4)⁻¹ := inv_anti₀ (by positivity) h1t
        calc (3 / 32 : ℝ) * (t ^ 4)⁻¹ = (3 / 2 : ℝ) * (16 * t ^ 4)⁻¹ := by ring
          _ ≤ (3 / 2 : ℝ) * ((1 + t) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      have he_u : Real.exp (-1) ≤ Real.exp (-u ^ 2 / (2 * r)) := by
        rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
        have hu_sq : u ^ 2 ≤ 1 := pow_le_one₀ hu_lo hu_hi
        linarith
      have hρ_u : (3 / 32 : ℝ) ≤ rhoHeavy1D u := by
        dsimp [rhoHeavy1D]
        rw [abs_of_nonneg hu_lo]
        have h1u : (1 + u) ^ 4 ≤ 16 := by
          calc (1 + u) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 16 := by norm_num
        have hinv : (16 : ℝ)⁻¹ ≤ ((1 + u) ^ 4)⁻¹ := inv_anti₀ (by positivity) h1u
        linarith
      have ht4_u4 : (1 / 2 : ℝ) * t ^ 4 ≤ t ^ 4 - u ^ 4 := by
        have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ hu_lo hu_hi
        have ht4 : 16 ≤ t ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht_ge2 4
        linarith
      have hsinh_lb : (1 / 2 : ℝ) ≤
          (t - u) * (Real.exp ((s / r) * (t + u)) - Real.exp (-((s / r) * (t + u)))) +
            (t + u) * (Real.exp ((s / r) * (t - u)) - Real.exp (-((s / r) * (t - u)))) := by
        have h2_nn : 0 ≤ (t + u) * (Real.exp ((s / r) * (t - u)) -
            Real.exp (-((s / r) * (t - u)))) := by
          have ha_nn : 0 ≤ (s / r) * (t - u) :=
            mul_nonneg (div_nonneg hs0 hr_pos.le) (by linarith)
          exact mul_nonneg (by linarith)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        have hexp1 : (s / r) * (t + u) ≤ Real.exp ((s / r) * (t + u)) -
            Real.exp (-((s / r) * (t + u))) := by
          have h1 := Real.add_one_le_exp ((s / r) * (t + u))
          have h2 : Real.exp (-((s / r) * (t + u))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (div_nonneg hs0 hr_pos.le) (by linarith)))
          linarith
        have htu_ge : Real.sqrt r / 2 ≤ t - u := by
          have : t / 2 ≤ t - u := by linarith
          linarith
        have hsum_ge : Real.sqrt r ≤ t + u := by linarith
        have hprod : (1 / 2 : ℝ) ≤ (t - u) * ((s / r) * (t + u)) := by
          have hsr_mul : (Real.sqrt r / 2) * ((1 / r) * Real.sqrt r) = 1 / 2 := by
            have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
            calc (Real.sqrt r / 2) * ((1 / r) * Real.sqrt r)
                = (Real.sqrt r * Real.sqrt r) / (2 * r) := by ring
              _ = r / (2 * r) := by rw [hsq]
              _ = 1 / 2 := by field_simp [hr_pos.ne']
          rw [← hsr_mul]
          refine mul_le_mul htu_ge ?_ (by positivity) (by linarith)
          exact mul_le_mul (div_le_div_of_nonneg_right hs1 hr_pos.le) hsum_ge
            (by positivity) (by positivity)
        have hprod2 : (t - u) * ((s / r) * (t + u)) ≤
            (t - u) * (Real.exp ((s / r) * (t + u)) - Real.exp (-((s / r) * (t + u)))) :=
          mul_le_mul_of_nonneg_left hexp1 (by linarith)
        linarith
      have ft_lb : Real.exp (-2) * ((3 / 32 : ℝ) * (t ^ 4)⁻¹) ≤
          Real.exp (-t ^ 2 / (2 * r)) * rhoHeavy1D t :=
        mul_le_mul he_t hρ_t (by positivity) (Real.exp_nonneg _)
      have fu_lb : Real.exp (-1) * (3 / 32 : ℝ) ≤
          Real.exp (-u ^ 2 / (2 * r)) * rhoHeavy1D u :=
        mul_le_mul he_u hρ_u (by norm_num) (Real.exp_nonneg _)
      have ht4_u4_nn : 0 ≤ t ^ 4 - u ^ 4 :=
        le_trans (by positivity : (0 : ℝ) ≤ (1 / 2) * t ^ 4) ht4_u4
      have hsinh_nn : 0 ≤
          (t - u) * (Real.exp ((s / r) * (t + u)) - Real.exp (-((s / r) * (t + u)))) +
            (t + u) * (Real.exp ((s / r) * (t - u)) - Real.exp (-((s / r) * (t - u)))) :=
        le_trans (by norm_num) hsinh_lb
      have fk_lb : ((1 / 2 : ℝ) * t ^ 4) * (1 / 2 : ℝ) ≤ (t ^ 4 - u ^ 4) *
          ((t - u) * (Real.exp ((s / r) * (t + u)) - Real.exp (-((s / r) * (t + u)))) +
            (t + u) * (Real.exp ((s / r) * (t - u)) - Real.exp (-((s / r) * (t - u))))) :=
        mul_le_mul ht4_u4 hsinh_lb (by norm_num) ht4_u4_nn
      have hexp4 : Real.exp (-1) * Real.exp (-2) * Real.exp (-1) = Real.exp (-4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      have ht_ne : t ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
      calc c_low
          = Real.exp (-1) * (Real.exp (-2) * ((3 / 32 : ℝ) * (t ^ 4)⁻¹)) *
              (Real.exp (-1) * (3 / 32 : ℝ)) * (((1 / 2 : ℝ) * t ^ 4) * (1 / 2 : ℝ)) := by
            dsimp [c_low]; rw [← hexp4]; field_simp [ht_ne]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul he_s ft_lb (by positivity) (Real.exp_nonneg _))
              fu_lb (by positivity) (mul_nonneg (Real.exp_nonneg _)
                (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le)))
              fk_lb (by positivity) (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
                (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le))
                (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos u).le))
    have hrect_val : (∫ _ in Qrect, c_low ∂(volume.prod volume)) = Real.sqrt r * c_low := by
      have h1 : (∫ p : ℝ × ℝ in Qrect, (1 : ℝ) * c_low ∂(volume.prod volume)) =
          (∫ t in Set.Icc (Real.sqrt r) (2 * Real.sqrt r), (1 : ℝ)) *
            (∫ u in Set.Icc (0 : ℝ) 1, c_low) :=
        setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun _ ↦ c_low) _ _
      simp only [one_mul] at h1
      rw [h1, integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
      have hv1 : (volume.restrict (Set.Icc (Real.sqrt r) (2 * Real.sqrt r))).real Set.univ =
          Real.sqrt r := by
        simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
        rw [show 2 * Real.sqrt r - Real.sqrt r = Real.sqrt r by ring,
          ENNReal.toReal_ofReal (Real.sqrt_nonneg r)]
      have hv2 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
        simp [Measure.real, Real.volume_Icc]
      rw [hv1, hv2, one_mul]
    have h8_lb : 2 * c_low ≤ 8 * (I0 * I5 - I1 * I4) := by
      rw [h8cov_eq]
      have : 2 * c_low ≤ Real.sqrt r * c_low :=
        mul_le_mul_of_nonneg_right hsr_ge2 (by dsimp [c_low]; positivity)
      linarith [hrect_val ▸ hrect_lb, hrect_le]
    dsimp [c_low] at h8_lb
    linarith

private lemma continuous_tilted_rhoHeavy_moment {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Continuous (tiltedMoment r k) := by
  unfold tiltedMoment
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  refine continuousAt_of_dominated ?_ ?_
    ((integrable_pow_mul_tilted_rhoHeavy (by positivity : 0 < 2 * r) s₀ k).norm.const_mul
      (Real.exp (1 / (2 * r)))) ?_
  · refine Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    have hs1 : (s₀ - s) ^ 2 ≤ 1 := by
      have hlt : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hsq : |s - s₀| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hlt.le
      rw [sq_abs] at hsq; linarith [show (s₀ - s) ^ 2 = (s - s₀) ^ 2 by ring]
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (rhoHeavy1D_pos t)]
    have hexp_le : Real.exp (-(s - t) ^ 2 / (2 * r)) ≤
        Real.exp (1 / (2 * r)) * Real.exp (-(s₀ - t) ^ 2 / (2 * (2 * r))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsq : (s₀ - t) ^ 2 ≤ 2 + 2 * (s - t) ^ 2 := by
        nlinarith [sq_nonneg ((s₀ - s) - (s - t))]
      have hdiv : (s₀ - t) ^ 2 / (4 * r) ≤ (2 + 2 * (s - t) ^ 2) / (4 * r) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith [show (2 + 2 * (s - t) ^ 2) / (4 * r) =
          1 / (2 * r) + (s - t) ^ 2 / (2 * r) by field_simp [hr.ne']; ring,
        show -(s₀ - t) ^ 2 / (2 * (2 * r)) = -((s₀ - t) ^ 2 / (4 * r)) by ring,
        show -(s - t) ^ 2 / (2 * r) = -((s - t) ^ 2 / (2 * r)) by ring]
    calc |t ^ k| * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)
        ≤ |t ^ k| * ((Real.exp (1 / (2 * r)) *
            Real.exp (-(s₀ - t) ^ 2 / (2 * (2 * r)))) * rhoHeavy1D t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (rhoHeavy1D_pos t).le) (abs_nonneg _)
      _ = Real.exp (1 / (2 * r)) *
            (|t ^ k| * (Real.exp (-(s₀ - t) ^ 2 / (2 * (2 * r))) * rhoHeavy1D t)) := by ring
  · refine Eventually.of_forall fun t ↦ Continuous.continuousAt (by fun_prop)

private lemma tilted_rhoHeavy_var_and_num_bounds {r : ℝ} (hr : 0 < r) (s : ℝ) :
    let M0 := ∫ u : ℝ, |u| ^ 0 * Real.exp (-u ^ 2 / (2 * r))
    let M1 := ∫ u : ℝ, |u| ^ 1 * Real.exp (-u ^ 2 / (2 * r))
    0 < tiltedMoment r 0 s ∧ tiltedMoment r 0 s ≤ 1 ∧
    0 < tiltedMoment r 2 s ∧ tiltedMoment r 2 s ≤ 1 ∧
    (9 / 8 : ℝ) * Real.exp (-5 / r) * ((4 + |s|) ^ 8)⁻¹ ≤
      tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2 ∧
    tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2 ≤ 1 ∧
    |tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s| ≤
      (3 / 2 : ℝ) * (M1 + 2 * M0 + M0 * |s|) := by
  intro M0 M1
  let q : ℝ → ℝ := fun t ↦ Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t
  let I0 := ∫ t, q t
  let I1 := ∫ t, t * q t
  let I2 := ∫ t, t ^ 2 * q t
  let I4 := ∫ t, t ^ 4 * q t
  let I5 := ∫ t, t ^ 5 * q t
  have hI0_eq : tiltedMoment r 0 s = I0 := by simp [tiltedMoment, I0, q]
  have hI1_eq : tiltedMoment r 1 s = I1 := by simp [tiltedMoment, I1, q]
  have hI2_eq : tiltedMoment r 2 s = I2 := rfl
  have hI4_eq : tiltedMoment r 4 s = I4 := rfl
  have hI5_eq : tiltedMoment r 5 s = I5 := rfl
  rw [hI0_eq, hI1_eq, hI2_eq, hI4_eq, hI5_eq]
  obtain ⟨h0_int, h0_val, h2_int, h2_val⟩ := rhoHeavy1D_moments
  have hq0 : Integrable q volume := by simpa using integrable_pow_mul_tilted_rhoHeavy hr s 0
  have hq1 : Integrable (fun t ↦ t * q t) volume := by
    simpa using integrable_pow_mul_tilted_rhoHeavy hr s 1
  have hq2 : Integrable (fun t ↦ t ^ 2 * q t) volume :=
    integrable_pow_mul_tilted_rhoHeavy hr s 2
  have hq4 : Integrable (fun t ↦ t ^ 4 * q t) volume :=
    integrable_pow_mul_tilted_rhoHeavy hr s 4
  have hq5 : Integrable (fun t ↦ t ^ 5 * q t) volume :=
    integrable_pow_mul_tilted_rhoHeavy hr s 5
  have hq_le : ∀ t, q t ≤ rhoHeavy1D t := fun t ↦ by
    dsimp [q]
    have he1 : Real.exp (-(s - t) ^ 2 / (2 * r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact mul_le_of_le_one_left (rhoHeavy1D_pos t).le he1
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun t ↦ by
    dsimp [q]; exact mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun t ↦ by
    dsimp [q]; exact mul_nonneg (sq_nonneg t) (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le)
  have hI0_le1 : I0 ≤ 1 := (integral_mono hq0 h0_int hq_le).trans_eq h0_val
  have hI2_le1 : I2 ≤ 1 :=
    (integral_mono hq2 h2_int fun t ↦ mul_le_mul_of_nonneg_left (hq_le t) (sq_nonneg t)).trans_eq
      h2_val
  let Vp : ℝ × ℝ → ℝ := fun p ↦ q p.1 * q p.2 * (p.1 - p.2) ^ 2
  have hVp_decomp : Vp = fun p ↦
      (q p.1 * (p.2 ^ 2 * q p.2) + (p.1 ^ 2 * q p.1) * q p.2) -
        2 * ((p.1 * q p.1) * (p.2 * q p.2)) := by
    funext p; dsimp [Vp]; ring
  have hv1 := hq0.mul_prod hq2
  have hv2 := hq2.mul_prod hq0
  have hv3 := (hq1.mul_prod hq1).const_mul 2
  have hVp_int : Integrable Vp (volume.prod volume) := by
    rw [hVp_decomp]; exact (hv1.add hv2).sub hv3
  have h2var_eq : 2 * (I0 * I2 - I1 ^ 2) = ∫ p, Vp p ∂(volume.prod volume) := by
    have hsub : ∫ p, ((q p.1 * (p.2 ^ 2 * q p.2) + (p.1 ^ 2 * q p.1) * q p.2) -
      2 * ((p.1 * q p.1) * (p.2 * q p.2))) ∂(volume.prod volume) = _ :=
      integral_sub (hv1.add hv2) hv3
    have hadd : ∫ p, (q p.1 * (p.2 ^ 2 * q p.2) + (p.1 ^ 2 * q p.1) * q p.2)
      ∂(volume.prod volume) = _ := integral_add hv1 hv2
    rw [hVp_decomp, hsub, hadd, integral_const_mul,
      integral_prod_mul q (fun t ↦ t ^ 2 * q t),
      integral_prod_mul (fun t ↦ t ^ 2 * q t) q,
      integral_prod_mul (fun t ↦ t * q t) (fun t ↦ t * q t)]
    ring
  let Sq : Set (ℝ × ℝ) := Set.Icc s (s + 1) ×ˢ Set.Icc (s + 2) (s + 3)
  let cV : ℝ := (9 / 4 : ℝ) * Real.exp (-5 / r) * ((4 + |s|) ^ 8)⁻¹
  have hSq_fin : (volume.prod volume) Sq ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hSq_lb : (∫ _ in Sq, cV ∂(volume.prod volume)) ≤
      ∫ p in Sq, Vp p ∂(volume.prod volume) := by
    refine setIntegral_mono_on (integrableOn_const hSq_fin) hVp_int.integrableOn
      (measurableSet_Icc.prod measurableSet_Icc) fun ⟨t, u⟩ ⟨ht, hu⟩ ↦ ?_
    dsimp [Vp, q, cV]
    have htu_sq : 1 ≤ (t - u) ^ 2 := by nlinarith [ht.1, ht.2, hu.1, hu.2]
    have he_tu : Real.exp (-5 / r) ≤
        Real.exp (-(s - t) ^ 2 / (2 * r)) * Real.exp (-(s - u) ^ 2 / (2 * r)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : (s - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h2 : (s - u) ^ 2 ≤ 9 := by nlinarith [hu.1, hu.2]
      have h3 : ((s - t) ^ 2 + (s - u) ^ 2) / (2 * r) ≤ 10 / (2 * r) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h4 : (10 : ℝ) / (2 * r) = 5 / r := by field_simp [hr.ne']; ring
      have h5 : -(s - t) ^ 2 / (2 * r) + -(s - u) ^ 2 / (2 * r) =
          -(((s - t) ^ 2 + (s - u) ^ 2) / (2 * r)) := by ring
      rw [h5, show -5 / r = -(5 / r) by ring, neg_le_neg_iff, ← h4]
      exact h3
    have hρ_bd : ∀ w : ℝ, |w - s| ≤ 3 →
        (3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹ ≤ rhoHeavy1D w := fun w hw ↦ by
      dsimp [rhoHeavy1D]
      have habs : 1 + |w| ≤ 4 + |s| := by
        have : |w| ≤ |w - s| + |s| := by
          calc |w| = |(w - s) + s| := by ring_nf
            _ ≤ |w - s| + |s| := abs_add_le _ _
        linarith
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) habs 4)) (by norm_num)
    have hρt := hρ_bd t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hρu := hρ_bd u (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hq_prod : Real.exp (-5 / r) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹) *
        ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹) ≤
        (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t) *
          (Real.exp (-(s - u) ^ 2 / (2 * r)) * rhoHeavy1D u) := by
      calc Real.exp (-5 / r) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹) *
            ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹)
          ≤ (Real.exp (-(s - t) ^ 2 / (2 * r)) * Real.exp (-(s - u) ^ 2 / (2 * r))) *
              (((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right he_tu (by positivity)
        _ = (Real.exp (-(s - t) ^ 2 / (2 * r)) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹)) *
              (Real.exp (-(s - u) ^ 2 / (2 * r)) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hρt (Real.exp_nonneg _))
              (mul_le_mul_of_nonneg_left hρu (Real.exp_nonneg _)) (by positivity)
              (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le)
    have hpow8 : ((4 + |s|) ^ 4)⁻¹ * ((4 + |s|) ^ 4)⁻¹ = ((4 + |s|) ^ 8)⁻¹ := by
      rw [← mul_inv]; congr 1; ring
    calc (9 / 4 : ℝ) * Real.exp (-5 / r) * ((4 + |s|) ^ 8)⁻¹
        = (Real.exp (-5 / r) * ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹) *
            ((3 / 2 : ℝ) * ((4 + |s|) ^ 4)⁻¹)) * 1 := by rw [← hpow8]; ring
      _ ≤ _ := mul_le_mul hq_prod htu_sq zero_le_one
            (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos t).le)
              (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos u).le))
  have hSq_val : (∫ _ in Sq, cV ∂(volume.prod volume)) = cV := by
    have h1 : (∫ p : ℝ × ℝ in Sq, (1 : ℝ) * cV ∂(volume.prod volume)) =
        (∫ t in Set.Icc s (s + 1), (1 : ℝ)) * (∫ u in Set.Icc (s + 2) (s + 3), cV) :=
      setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun _ ↦ cV) _ _
    simp only [one_mul] at h1
    rw [h1, integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hv_a : (volume.restrict (Set.Icc s (s + 1))).real Set.univ = 1 := by
      simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [show s + 1 - s = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hv_b : (volume.restrict (Set.Icc (s + 2) (s + 3))).real Set.univ = 1 := by
      simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [show s + 3 - (s + 2) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
    rw [hv_a, hv_b, one_mul, one_mul]
  have hVp_le := setIntegral_le_integral (s := Sq) hVp_int (Eventually.of_forall fun p ↦ by
    dsimp [Vp, q]; exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (rhoHeavy1D_pos p.1).le) (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos p.2).le))
      (sq_nonneg _))
  have hvar_lb : (9 / 8 : ℝ) * Real.exp (-5 / r) * ((4 + |s|) ^ 8)⁻¹ ≤ I0 * I2 - I1 ^ 2 := by
    dsimp [cV] at hSq_val
    linarith [hSq_val ▸ hSq_lb, h2var_eq ▸ hVp_le]
  have hvar_pos : 0 < I0 * I2 - I1 ^ 2 :=
    lt_of_lt_of_le (by positivity) hvar_lb
  have hI0_pos : 0 < I0 := by
    rcases eq_or_lt_of_le hI0_nn with h0 | hpos
    · exfalso; rw [← h0] at hvar_pos; nlinarith [sq_nonneg I1]
    · exact hpos
  have hI2_pos : 0 < I2 := by
    rcases eq_or_lt_of_le hI2_nn with h0 | hpos
    · exfalso; rw [← h0] at hvar_pos; nlinarith [sq_nonneg I1]
    · exact hpos
  have hvar_le1 : I0 * I2 - I1 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg I1, mul_le_mul hI0_le1 hI2_le1 hI2_nn zero_le_one]
  -- Bounds on `|I1|`, `I4`, and `|I5|`
  have hq_pos : ∀ t, 0 < q t := fun t ↦ mul_pos (Real.exp_pos _) (rhoHeavy1D_pos t)
  have hI1_abs : |I1| ≤ 2 := by
    calc |I1| = ‖I1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖t * q t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, rhoHeavy1D t + t ^ 2 * rhoHeavy1D t := by
          refine integral_mono hq1.norm (h0_int.add h2_int) fun t ↦ ?_
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos t)]
          have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
          calc |t| * q t ≤ (1 + t ^ 2) * rhoHeavy1D t :=
                mul_le_mul ht1 (hq_le t) (hq_pos t).le (by positivity)
            _ = rhoHeavy1D t + t ^ 2 * rhoHeavy1D t := by ring
      _ = 2 := by rw [integral_add h0_int h2_int, h0_val, h2_val]; norm_num
  have ht4_ρ : ∀ t : ℝ, t ^ 4 * rhoHeavy1D t ≤ 3 / 2 := fun t ↦ by
    dsimp [rhoHeavy1D]
    have hle : t ^ 4 ≤ (1 + |t|) ^ 4 := by
      have h4eq : t ^ 4 = |t| ^ 4 := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |t| ^ 4 := by ring
      rw [h4eq]; exact pow_le_pow_left₀ (abs_nonneg t) (by linarith) 4
    have h1 : t ^ 4 * ((1 + |t|) ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr hle
    nlinarith
  have hM0_shift : ∫ t : ℝ, Real.exp (-(s - t) ^ 2 / (2 * r)) = M0 := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ |u| ^ 0 * Real.exp (-u ^ 2 / (2 * r))) s
    simpa [M0, show ∀ t : ℝ, -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) from fun t ↦ by ring]
      using h
  have hM1_shift : ∫ t : ℝ, |t - s| * Real.exp (-(s - t) ^ 2 / (2 * r)) = M1 := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ |u| ^ 1 * Real.exp (-u ^ 2 / (2 * r))) s
    simpa [M1, show ∀ t : ℝ, -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) from fun t ↦ by ring]
      using h
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun t ↦ mul_nonneg (by positivity) (hq_pos t).le
  have hI4_le : I4 ≤ (3 / 2 : ℝ) * M0 := by
    have hg0 : Integrable (fun t : ℝ ↦ Real.exp (-(s - t) ^ 2 / (2 * r))) volume := by
      simpa [show ∀ t : ℝ, -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) from fun t ↦ by ring]
        using (integrable_abs_pow_mul_exp hr 0).comp_sub_right s
    calc I4 ≤ ∫ t : ℝ, (3 / 2 : ℝ) * Real.exp (-(s - t) ^ 2 / (2 * r)) := by
          refine integral_mono hq4 (hg0.const_mul _) fun t ↦ ?_
          dsimp [q]
          calc t ^ 4 * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)
              = Real.exp (-(s - t) ^ 2 / (2 * r)) * (t ^ 4 * rhoHeavy1D t) := by ring
            _ ≤ Real.exp (-(s - t) ^ 2 / (2 * r)) * (3 / 2) :=
                mul_le_mul_of_nonneg_left (ht4_ρ t) (Real.exp_nonneg _)
            _ = (3 / 2 : ℝ) * Real.exp (-(s - t) ^ 2 / (2 * r)) := by ring
      _ = (3 / 2 : ℝ) * M0 := by rw [integral_const_mul, hM0_shift]
  have hI5_abs : |I5| ≤ (3 / 2 : ℝ) * (M1 + M0 * |s|) := by
    have hg0 : Integrable (fun t : ℝ ↦ Real.exp (-(s - t) ^ 2 / (2 * r))) volume := by
      simpa [show ∀ t : ℝ, -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) from fun t ↦ by ring]
        using (integrable_abs_pow_mul_exp hr 0).comp_sub_right s
    have hg1 : Integrable (fun t : ℝ ↦ |t - s| * Real.exp (-(s - t) ^ 2 / (2 * r))) volume := by
      simpa [show ∀ t : ℝ, -(t - s) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) from fun t ↦ by ring]
        using (integrable_abs_pow_mul_exp hr 1).comp_sub_right s
    calc |I5| = ‖I5‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖t ^ 5 * q t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (3 / 2 : ℝ) *
            (|t - s| * Real.exp (-(s - t) ^ 2 / (2 * r)) +
              |s| * Real.exp (-(s - t) ^ 2 / (2 * r))) := by
          refine integral_mono hq5.norm ((hg1.add (hg0.const_mul |s|)).const_mul _) fun t ↦ ?_
          dsimp only [Pi.add_apply, q]
          rw [Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_pos (mul_pos (Real.exp_pos _) (rhoHeavy1D_pos t))]
          have htri : |t| ≤ |t - s| + |s| := by
            calc |t| = |(t - s) + s| := by ring_nf
              _ ≤ |t - s| + |s| := abs_add_le _ _
          have ht4 : |t| ^ 4 * rhoHeavy1D t ≤ 3 / 2 := by
            have h4eq : |t| ^ 4 = t ^ 4 := by
              calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
                _ = (t ^ 2) ^ 2 := by rw [sq_abs]
                _ = t ^ 4 := by ring
            rw [h4eq]; exact ht4_ρ t
          calc |t| ^ 5 * (Real.exp (-(s - t) ^ 2 / (2 * r)) * rhoHeavy1D t)
              = (|t| * Real.exp (-(s - t) ^ 2 / (2 * r))) * (|t| ^ 4 * rhoHeavy1D t) := by ring
            _ ≤ ((|t - s| + |s|) * Real.exp (-(s - t) ^ 2 / (2 * r))) * (3 / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right htri (Real.exp_nonneg _)) ht4
                  (mul_nonneg (by positivity) (rhoHeavy1D_pos t).le) (by positivity)
            _ = _ := by ring
      _ = (3 / 2 : ℝ) * (M1 + M0 * |s|) := by
          rw [integral_const_mul, integral_add hg1 (hg0.const_mul |s|), integral_const_mul,
            hM1_shift, hM0_shift]
          ring
  have hnum_bd : |I0 * I5 - I1 * I4| ≤ (3 / 2 : ℝ) * (M1 + 2 * M0 + M0 * |s|) := by
    calc |I0 * I5 - I1 * I4| ≤ |I0 * I5| + |I1 * I4| := abs_sub _ _
      _ = I0 * |I5| + |I1| * I4 := by
          rw [abs_mul, abs_mul, abs_of_pos hI0_pos, abs_of_nonneg hI4_nn]
      _ ≤ 1 * ((3 / 2 : ℝ) * (M1 + M0 * |s|)) + 2 * ((3 / 2 : ℝ) * M0) :=
          add_le_add (mul_le_mul hI0_le1 hI5_abs (abs_nonneg _) zero_le_one)
            (mul_le_mul hI1_abs hI4_le hI4_nn (by norm_num))
      _ = (3 / 2 : ℝ) * (M1 + 2 * M0 + M0 * |s|) := by ring
  exact ⟨hI0_pos, hI0_le1, hI2_pos, hI2_le1, hvar_lb, hvar_le1, hnum_bd⟩

private def rhoHeavyE1 (z : E1) : ℝ := rhoHeavy1D (z.ofLp 0)
private def nuHeavyE1 : Measure E1 := volume.withDensity (fun z ↦ ENNReal.ofReal (rhoHeavyE1 z))
private def quarticE1 (z : E1) : ℝ := z.ofLp 0 ^ 4
private abbrev heavyWeight (r : ℝ) : E1 → E1 → ℝ :=
  meanFieldWeight (normalizedGaussianKernel 1 r) nuHeavyE1
private def heavySecIntegrand (r s : ℝ) : ℝ :=
  Real.exp (-s ^ 2 / (2 * r)) * rhoHeavy1D s *
    (s * ((tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) /
      (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)))

private lemma tiltedMoment_neg (r : ℝ) (k : ℕ) (s : ℝ) :
    tiltedMoment r k (-s) = (-1 : ℝ) ^ k * tiltedMoment r k s := by
  dsimp only [tiltedMoment]
  have hsym := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t : ℝ ↦ t ^ k * (Real.exp (-((-s) - t) ^ 2 / (2 * r)) * rhoHeavy1D t))
  rw [← hsym, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [rhoHeavy1D_even, show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow]; ring_nf,
    show -(-s - -t) ^ 2 / (2 * r) = -(s - t) ^ 2 / (2 * r) by ring]
  ring

private lemma tiltedMoment_one_zero (r : ℝ) : tiltedMoment r 1 0 = 0 := by
  have h := tiltedMoment_neg r 1 0; norm_num at h; linarith

private lemma tiltedMoment_five_zero (r : ℝ) : tiltedMoment r 5 0 = 0 := by
  have h := tiltedMoment_neg r 5 0; norm_num at h; linarith

private lemma nuHeavyE1_regularity :
    Continuous rhoHeavyE1 ∧ (∀ z, 0 < rhoHeavyE1 z) ∧ IsProbabilityMeasure nuHeavyE1 ∧
    MemLp id 2 nuHeavyE1 ∧ IsUnit (meanFieldCovOp (fun _ _ ↦ 1) nuHeavyE1 0) ∧
    ContDiff ℝ ⊤ quarticE1 ∧
    (∀ r > 0, ∀ z, Integrable (fun w ↦ normalizedGaussianKernel 1 r z w * quarticE1 w)
      nuHeavyE1) := by
  obtain ⟨h0_int, h0_val, h2_int, h2_val⟩ := rhoHeavy1D_moments
  have hρ_cont : Continuous rhoHeavyE1 :=
    continuous_rhoHeavy1D.comp (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous
  have hρ_pos : ∀ z, 0 < rhoHeavyE1 z := fun z ↦ rhoHeavy1D_pos (z.ofLp 0)
  have hρ_nn : ∀ z, 0 ≤ rhoHeavyE1 z := fun z ↦ (hρ_pos z).le
  have hρ_int : Integrable rhoHeavyE1 volume := integrable_e1_of_real h0_int
  have hρ_val : ∫ z, rhoHeavyE1 z = 1 := by
    rw [show rhoHeavyE1 = fun z : E1 ↦ rhoHeavy1D (z.ofLp 0) from rfl,
      integral_e1_eq_real rhoHeavy1D]
    exact h0_val
  have hprob : IsProbabilityMeasure nuHeavyE1 :=
    isProbMeasure_withDensity_of_integral_one hρ_cont.measurable hρ_nn hρ_int hρ_val
  have := hprob
  have hid2 : MemLp id 2 nuHeavyE1 := by
    refine (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr ?_
    rw [nuHeavyE1, integrable_withDensity_e1_iff hρ_cont.measurable hρ_nn]
    refine (integrable_e1_of_real h2_int).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [rhoHeavyE1, smul_eq_mul]; rw [norm_e1_eq_abs, sq_abs, mul_comm]
  have hμ_flat : meanFieldMean (fun _ _ ↦ 1) nuHeavyE1 0 = 0 := by
    rw [meanFieldMean_apply, nuHeavyE1, integral_withDensity_e1 hρ_cont.measurable hρ_nn]
    have hrew : (fun z : E1 ↦ rhoHeavyE1 z • ((1 : ℝ) • z)) =
        fun z ↦ (z.ofLp 0 * rhoHeavy1D (z.ofLp 0)) • e1Basis := by
      funext z; conv_lhs => arg 2; rw [one_smul, eq_coord_smul_e1Basis z]
      rw [smul_smul]; dsimp [rhoHeavyE1]; rw [mul_comm]
    rw [hrew, integral_smul_const, integral_e1_eq_real (fun t ↦ t * rhoHeavy1D t)]
    have hsym := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ ↦ t * rhoHeavy1D t)
    have hodd : (fun t : ℝ ↦ (-t) * rhoHeavy1D (-t)) = fun t ↦ -(t * rhoHeavy1D t) := by
      funext t; rw [rhoHeavy1D_even]; ring
    rw [hodd, integral_neg] at hsym
    have h0 : (∫ t : ℝ, t * rhoHeavy1D t) = 0 := by linarith
    rw [h0, zero_smul]
  have hC_flat : meanFieldCovOp (fun _ _ ↦ 1) nuHeavyE1 0 = 1 := by
    rw [meanFieldCovOp_apply, hμ_flat]
    rw [nuHeavyE1, integral_withDensity_e1 hρ_cont.measurable hρ_nn]
    have hrew : (fun z : E1 ↦ rhoHeavyE1 z • ((1 : ℝ) • (innerSL ℝ (z - 0)).smulRight (z - 0))) =
        fun z ↦ (z.ofLp 0 ^ 2 * rhoHeavy1D (z.ofLp 0)) • (1 : E1 →L[ℝ] E1) := by
      funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [rhoHeavyE1, one_smul, sub_zero, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, one_apply_eq_self, inner_e1_eq_mul]
      conv_lhs => arg 2; arg 2; rw [eq_coord_smul_e1Basis z]
      conv_rhs => arg 2; rw [eq_coord_smul_e1Basis u]
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [hrew, integral_smul_const, integral_e1_eq_real (fun t ↦ t ^ 2 * rhoHeavy1D t),
      h2_val, one_smul]
  have hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) nuHeavyE1 0) := by
    rw [hC_flat]; exact isUnit_one
  have hA_smooth : ContDiff ℝ ⊤ quarticE1 :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff.pow 4
  have hfin_int : ∀ r > 0, ∀ z,
      Integrable (fun w ↦ normalizedGaussianKernel 1 r z w * quarticE1 w) nuHeavyE1 := by
    intro r hr z
    rw [nuHeavyE1, integrable_withDensity_e1_iff hρ_cont.measurable hρ_nn]
    have h1d := integrable_pow_mul_tilted_rhoHeavy hr (z.ofLp 0) 4
    refine ((integrable_e1_of_real h1d).const_mul
      ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2))).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only [rhoHeavyE1, quarticE1]
    have hzw : ‖z - w‖ ^ 2 = (z.ofLp 0 - w.ofLp 0) ^ 2 := by
      rw [norm_e1_eq_abs, sq_abs]; congr 1
    simp only [normalizedGaussianKernel_apply, Nat.cast_one, hzw, smul_eq_mul]
    ring
  exact ⟨hρ_cont, hρ_pos, hprob, hid2, hunit, hA_smooth, hfin_int⟩

private lemma nuHeavyE1_tilted_moments {r : ℝ} (hr : 0 < r) :
    (∀ z w : E1, heavyWeight r z w =
      (tiltedMoment r 0 (z.ofLp 0))⁻¹ * Real.exp (-(z.ofLp 0 - w.ofLp 0) ^ 2 / (2 * r))) ∧
    (∀ (z : E1) (k : ℕ), Integrable (fun w : E1 ↦ heavyWeight r z w * w.ofLp 0 ^ k) nuHeavyE1) ∧
    (∀ (z : E1) (k : ℕ), ∫ w : E1, heavyWeight r z w * w.ofLp 0 ^ k ∂nuHeavyE1 =
      (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r k (z.ofLp 0)) := by
  have hρ_meas : Measurable rhoHeavyE1 :=
    (continuous_rhoHeavy1D.comp
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous).measurable
  have hρ_nn : ∀ z : E1, 0 ≤ rhoHeavyE1 z := fun z ↦ (rhoHeavy1D_pos (z.ofLp 0)).le
  have hZ_eq : ∀ z : E1, ∫ w, gaussianKernel r z w ∂nuHeavyE1 = tiltedMoment r 0 (z.ofLp 0) :=
    fun z ↦ by
      rw [nuHeavyE1, integral_withDensity_e1 hρ_meas hρ_nn]
      have hrew : (fun w : E1 ↦ rhoHeavyE1 w • gaussianKernel r z w) =
          fun w ↦ (fun t ↦ t ^ 0 * (Real.exp (-(z.ofLp 0 - t) ^ 2 / (2 * r)) *
            rhoHeavy1D t)) (w.ofLp 0) := by
        funext w; dsimp only [rhoHeavyE1]
        have hzw : ‖z - w‖ ^ 2 = (z.ofLp 0 - w.ofLp 0) ^ 2 := by rw [norm_e1_eq_abs, sq_abs]; rfl
        rw [gaussianKernel_apply, hzw, pow_zero, one_mul, smul_eq_mul, mul_comm]
      rw [hrew, integral_e1_eq_real (fun t ↦ t ^ 0 *
        (Real.exp (-(z.ofLp 0 - t) ^ 2 / (2 * r)) * rhoHeavy1D t))]
      rfl
  have hκ_eq : ∀ z w : E1, heavyWeight r z w =
      (tiltedMoment r 0 (z.ofLp 0))⁻¹ * Real.exp (-(z.ofLp 0 - w.ofLp 0) ^ 2 / (2 * r)) :=
    fun z w ↦ by
      dsimp only [heavyWeight]
      rw [meanFieldWeight_normalizedGaussian_eq_gaussian 1 hr, meanFieldWeight_apply, hZ_eq z,
        gaussianKernel_apply, div_eq_inv_mul]
      have hzw : ‖z - w‖ ^ 2 = (z.ofLp 0 - w.ofLp 0) ^ 2 := by rw [norm_e1_eq_abs, sq_abs]; rfl
      rw [hzw]
  have hmom_int : ∀ (z : E1) (k : ℕ),
      Integrable (fun w : E1 ↦ heavyWeight r z w * w.ofLp 0 ^ k) nuHeavyE1 := fun z k ↦ by
    rw [nuHeavyE1, integrable_withDensity_e1_iff hρ_meas hρ_nn]
    refine ((integrable_e1_of_real
      (integrable_pow_mul_tilted_rhoHeavy hr (z.ofLp 0) k)).const_mul
        (tiltedMoment r 0 (z.ofLp 0))⁻¹).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only [rhoHeavyE1]; rw [hκ_eq z w, smul_eq_mul]; ring
  have hmom_eq : ∀ (z : E1) (k : ℕ),
      ∫ w : E1, heavyWeight r z w * w.ofLp 0 ^ k ∂nuHeavyE1 =
        (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r k (z.ofLp 0) := fun z k ↦ by
    rw [nuHeavyE1, integral_withDensity_e1 hρ_meas hρ_nn]
    have hrew : (fun w : E1 ↦ rhoHeavyE1 w • (heavyWeight r z w * w.ofLp 0 ^ k)) = fun w ↦
        (tiltedMoment r 0 (z.ofLp 0))⁻¹ * (fun t ↦ t ^ k *
          (Real.exp (-(z.ofLp 0 - t) ^ 2 / (2 * r)) * rhoHeavy1D t)) (w.ofLp 0) := by
      funext w; dsimp only [rhoHeavyE1]; rw [hκ_eq z w, smul_eq_mul]; ring
    rw [hrew, integral_const_mul, integral_e1_eq_real (fun t ↦ t ^ k *
      (Real.exp (-(z.ofLp 0 - t) ^ 2 / (2 * r)) * rhoHeavy1D t))]
    rfl
  exact ⟨hκ_eq, hmom_int, hmom_eq⟩

private lemma nuHeavyE1_cov_and_approxDeriv {r : ℝ} (hr : 0 < r) :
    meanFieldMean (heavyWeight r) nuHeavyE1 0 = 0 ∧
    Ring.inverse (meanFieldCovOp (heavyWeight r) nuHeavyE1 0) e1Basis =
      (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis ∧
    (∀ z u : E1, meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 z u =
      u.ofLp 0 *
        ((tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 5 (z.ofLp 0) -
            tiltedMoment r 1 (z.ofLp 0) * tiltedMoment r 4 (z.ofLp 0)) /
          (tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 2 (z.ofLp 0) -
            tiltedMoment r 1 (z.ofLp 0) ^ 2))) ∧
    (∀ u : E1, meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 u = 0) := by
  obtain ⟨_, hmom_int, hmom_eq⟩ := nuHeavyE1_tilted_moments hr
  have hz00 : (0 : E1).ofLp 0 = 0 := by simp
  have hmean_z : ∀ z : E1, meanFieldMean (heavyWeight r) nuHeavyE1 z =
      ((tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r 1 (z.ofLp 0)) • e1Basis := fun z ↦ by
    rw [meanFieldMean_apply]
    have hrew : (fun w : E1 ↦ heavyWeight r z w • w) =
        fun w ↦ (heavyWeight r z w * w.ofLp 0 ^ 1) • e1Basis := by
      funext w; conv_lhs => arg 2; rw [eq_coord_smul_e1Basis w]
      rw [smul_smul, pow_one]
    rw [hrew, integral_smul_const, hmom_eq z 1]
  have hmean_0 : meanFieldMean (heavyWeight r) nuHeavyE1 0 = 0 := by
    rw [hmean_z 0, hz00, tiltedMoment_one_zero, mul_zero, zero_smul]
  have hfmean_z : ∀ z : E1, meanFieldFeatureMean (heavyWeight r) nuHeavyE1 quarticE1 z =
      (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r 4 (z.ofLp 0) := fun z ↦ by
    rw [meanFieldFeatureMean_apply]; simpa [quarticE1, smul_eq_mul] using hmom_eq z 4
  have hcov_z : ∀ z : E1, meanFieldCovOp (heavyWeight r) nuHeavyE1 z =
      ((tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 2 (z.ofLp 0) -
          tiltedMoment r 1 (z.ofLp 0) ^ 2) / tiltedMoment r 0 (z.ofLp 0) ^ 2) •
        (1 : E1 →L[ℝ] E1) := fun z ↦ by
    let μs := (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r 1 (z.ofLp 0)
    have hI0_ne : tiltedMoment r 0 (z.ofLp 0) ≠ 0 :=
      (tilted_rhoHeavy_var_and_num_bounds hr (z.ofLp 0)).1.ne'
    rw [meanFieldCovOp_apply, hmean_z z]
    have hrew : (fun w : E1 ↦ heavyWeight r z w •
        (innerSL ℝ (w - μs • e1Basis)).smulRight (w - μs • e1Basis)) =
        fun w ↦ (heavyWeight r z w * w.ofLp 0 ^ 2 - (2 * μs) * (heavyWeight r z w * w.ofLp 0 ^ 1) +
          μs ^ 2 * (heavyWeight r z w * w.ofLp 0 ^ 0)) • (1 : E1 →L[ℝ] E1) := by
      funext w; refine ContinuousLinearMap.ext fun u ↦ ?_
      have hw0 : (w - μs • e1Basis).ofLp 0 = w.ofLp 0 - μs := by simp [e1Basis]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        one_apply_eq_self, inner_e1_eq_mul, hw0]
      conv_lhs => arg 2; arg 2; rw [eq_coord_smul_e1Basis (w - μs • e1Basis)]
      conv_rhs => arg 2; rw [eq_coord_smul_e1Basis u]
      rw [hw0, smul_smul, smul_smul, smul_smul]; congr 1; ring
    have hi12 := (hmom_int z 2).sub ((hmom_int z 1).const_mul (2 * μs))
    have hi0 := (hmom_int z 0).const_mul (μs ^ 2)
    have ha := integral_add hi12 hi0
    have hs_sub := integral_sub (hmom_int z 2) ((hmom_int z 1).const_mul (2 * μs))
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs_sub
    rw [hrew, integral_smul_const, ha, hs_sub,
      integral_const_mul, integral_const_mul, hmom_eq z 2, hmom_eq z 1, hmom_eq z 0]
    congr 1; dsimp [μs]; field_simp [hI0_ne]; ring
  have hcross_z : ∀ z : E1,
      (meanFieldFeatureParamCovOp (heavyWeight r) nuHeavyE1 quarticE1 z) e1Basis =
        (tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 5 (z.ofLp 0) -
          tiltedMoment r 1 (z.ofLp 0) * tiltedMoment r 4 (z.ofLp 0)) /
          tiltedMoment r 0 (z.ofLp 0) ^ 2 := fun z ↦ by
    let μs := (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r 1 (z.ofLp 0)
    let μAs := (tiltedMoment r 0 (z.ofLp 0))⁻¹ * tiltedMoment r 4 (z.ofLp 0)
    have hI0_ne : tiltedMoment r 0 (z.ofLp 0) ≠ 0 :=
      (tilted_rhoHeavy_var_and_num_bounds hr (z.ofLp 0)).1.ne'
    have hint_op : Integrable (fun w : E1 ↦ heavyWeight r z w •
        (innerSL ℝ (w - μs • e1Basis)).smulRight (quarticE1 w - μAs)) nuHeavyE1 := by
      have h1 : Integrable (fun w : E1 ↦
          ((heavyWeight r z w * w.ofLp 0 ^ 5 - μAs * (heavyWeight r z w * w.ofLp 0 ^ 1)) -
            μs * (heavyWeight r z w * w.ofLp 0 ^ 4) +
            (μs * μAs) * (heavyWeight r z w * w.ofLp 0 ^ 0)) •
            (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ)) nuHeavyE1 :=
        ((((hmom_int z 5).sub ((hmom_int z 1).const_mul μAs)).sub
          ((hmom_int z 4).const_mul μs)).add
          ((hmom_int z 0).const_mul (μs * μAs))).smul_const _
      refine h1.congr (Eventually.of_forall fun w ↦ ?_)
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hw0 : (w - μs • e1Basis).ofLp 0 = w.ofLp 0 - μs := by simp [e1Basis]
      have hu0 : (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) u = u.ofLp 0 := rfl
      simp only [quarticE1, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hu0, smul_eq_mul, inner_e1_eq_mul, hw0]
      ring
    rw [meanFieldFeatureParamCovOp_apply, hmean_z z, hfmean_z z,
      ContinuousLinearMap.integral_apply hint_op e1Basis]
    have hrew : (fun w : E1 ↦
        (heavyWeight r z w •
          (innerSL ℝ (w - μs • e1Basis)).smulRight (quarticE1 w - μAs)) e1Basis) =
        fun w ↦ ((heavyWeight r z w * w.ofLp 0 ^ 5 - μAs * (heavyWeight r z w * w.ofLp 0 ^ 1)) -
          μs * (heavyWeight r z w * w.ofLp 0 ^ 4)) +
          (μs * μAs) * (heavyWeight r z w * w.ofLp 0 ^ 0) := by
      funext w
      have hw0 : (w - μs • e1Basis).ofLp 0 = w.ofLp 0 - μs := by simp [e1Basis]
      have he0 : e1Basis.ofLp 0 = 1 := by simp [e1Basis]
      simp only [quarticE1, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_eq_mul, inner_e1_eq_mul, hw0, he0]
      ring
    have hi51 := (hmom_int z 5).sub ((hmom_int z 1).const_mul μAs)
    have hi4 := (hmom_int z 4).const_mul μs
    have hi0 := (hmom_int z 0).const_mul (μs * μAs)
    have ha := integral_add (hi51.sub hi4) hi0
    have hs1 := integral_sub hi51 hi4
    have hs2 := integral_sub (hmom_int z 5) ((hmom_int z 1).const_mul μAs)
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs1 hs2
    rw [hrew, ha, hs1, hs2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hmom_eq z 5, hmom_eq z 1, hmom_eq z 4, hmom_eq z 0]
    dsimp [μs, μAs]; field_simp [hI0_ne]; ring
  have halg : ∀ (a b c d : ℝ), c ≠ 0 → b ≠ 0 → a * ((b / c)⁻¹ * (d / c)) = a * (d / b) :=
    fun a b c d hc hb ↦ by field_simp [hc, hb]
  have hD_z : ∀ (z u : E1),
      meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 z u =
        u.ofLp 0 *
          ((tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 5 (z.ofLp 0) -
              tiltedMoment r 1 (z.ofLp 0) * tiltedMoment r 4 (z.ofLp 0)) /
            (tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 2 (z.ofLp 0) -
              tiltedMoment r 1 (z.ofLp 0) ^ 2)) := fun z u ↦ by
    obtain ⟨hI0_pos, _, _, _, hvar_lb, _, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr (z.ofLp 0)
    have hvar_pos : 0 < tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 2 (z.ofLp 0) -
        tiltedMoment r 1 (z.ofLp 0) ^ 2 := lt_of_lt_of_le (by positivity) hvar_lb
    have hVs_ne : (tiltedMoment r 0 (z.ofLp 0) * tiltedMoment r 2 (z.ofLp 0) -
        tiltedMoment r 1 (z.ofLp 0) ^ 2) / tiltedMoment r 0 (z.ofLp 0) ^ 2 ≠ 0 :=
      div_ne_zero hvar_pos.ne' (pow_ne_zero 2 hI0_pos.ne')
    rw [meanFieldApproxDeriv_def, hcov_z z, ring_inverse_smul_one hVs_ne]
    conv_lhs => arg 2; rw [eq_coord_smul_e1Basis u]
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_apply,
      one_apply_eq_self, hcross_z z, smul_eq_mul]
    exact halg _ _ _ _ (pow_ne_zero 2 hI0_pos.ne') hvar_pos.ne'
  have hD_0 : ∀ u : E1, meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 u = 0 :=
    fun u ↦ by rw [hD_z 0 u, hz00, tiltedMoment_one_zero, tiltedMoment_five_zero]; ring
  obtain ⟨hI00_pos, _, hI20_pos, _, _, _, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr 0
  have hc_alg : ∀ (a b : ℝ), a ≠ 0 → (a * b - 0 ^ 2) / a ^ 2 = b / a :=
    fun a b ha ↦ by field_simp [ha]; ring
  have hcov_0 : Ring.inverse (meanFieldCovOp (heavyWeight r) nuHeavyE1 0) e1Basis =
      (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis := by
    have hc0 : (tiltedMoment r 0 0 * tiltedMoment r 2 0 - tiltedMoment r 1 0 ^ 2) /
        tiltedMoment r 0 0 ^ 2 = tiltedMoment r 2 0 / tiltedMoment r 0 0 := by
      rw [tiltedMoment_one_zero]; exact hc_alg _ _ hI00_pos.ne'
    rw [hcov_z 0, hz00, hc0, ring_inverse_smul_one (div_ne_zero hI20_pos.ne' hI00_pos.ne'),
      inv_div, smul_apply, one_apply_eq_self]
  exact ⟨hmean_0, hcov_0, hD_z, hD_0⟩

private lemma nuHeavyE1_secondApproxDeriv_eq {r : ℝ} (hr : 0 < r) :
    meanFieldSecondApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 e1Basis e1Basis =
      (tiltedMoment r 2 0)⁻¹ * ∫ s : ℝ, heavySecIntegrand r s := by
  obtain ⟨hκ_eq, _, hmom_eq⟩ := nuHeavyE1_tilted_moments hr
  obtain ⟨hmean_0, hcov_0, hD_z, hD_0⟩ := nuHeavyE1_cov_and_approxDeriv hr
  obtain ⟨hI00_pos, _, hI20_pos, _, _, _, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr 0
  have hz00 : (0 : E1).ofLp 0 = 0 := by simp
  have hρ_meas : Measurable rhoHeavyE1 :=
    (continuous_rhoHeavy1D.comp
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous).measurable
  have hρ_nn : ∀ z : E1, 0 ≤ rhoHeavyE1 z := fun z ↦ (rhoHeavy1D_pos (z.ofLp 0)).le
  have hw_alg : ∀ (a b e s Q : ℝ), a ≠ 0 → b ≠ 0 →
      (a⁻¹ * e * (a / b) ^ 2 * s * Q) * (a⁻¹ * b) = b⁻¹ * (e * (s * Q)) :=
    fun a b e s Q ha hb ↦ by field_simp [ha, hb]
  let Q : ℝ → ℝ := fun s ↦
    (tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) /
      (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)
  rw [meanFieldSecondApproxDeriv_apply, hmean_0, hcov_0]
  have hinner : ∀ z : E1,
      (∫ w : E1, (heavyWeight r 0 z * heavyWeight r 0 w *
          ⟪z - 0, (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis⟫_ℝ *
          ⟪w - 0, (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis⟫_ℝ) •
        (meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 z (w - 0) -
          meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 (w - 0)) ∂nuHeavyE1) =
      (tiltedMoment r 2 0)⁻¹ * (Real.exp (-z.ofLp 0 ^ 2 / (2 * r)) * (z.ofLp 0 * Q (z.ofLp 0))) :=
    fun z ↦ by
      have hw_rew : (fun w : E1 ↦ (heavyWeight r 0 z * heavyWeight r 0 w *
            ⟪z - 0, (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis⟫_ℝ *
            ⟪w - 0, (tiltedMoment r 0 0 / tiltedMoment r 2 0) • e1Basis⟫_ℝ) •
          (meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 z (w - 0) -
            meanFieldApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 (w - 0))) =
          fun w ↦ (heavyWeight r 0 z * (tiltedMoment r 0 0 / tiltedMoment r 2 0) ^ 2 * z.ofLp 0 *
            Q (z.ofLp 0)) * (heavyWeight r 0 w * w.ofLp 0 ^ 2) := by
        funext w; have he0 : e1Basis.ofLp 0 = 1 := by simp [e1Basis]
        simp only [sub_zero, hD_0, hD_z z w, real_inner_smul_right, inner_e1_eq_mul, he0,
          mul_one, smul_eq_mul]
        dsimp only [Q]; ring
      rw [hw_rew, integral_const_mul, hmom_eq 0 2, hκ_eq 0 z, hz00,
        show -(0 - z.ofLp 0) ^ 2 / (2 * r) = -z.ofLp 0 ^ 2 / (2 * r) by ring]
      exact hw_alg _ _ _ _ _ hI00_pos.ne' hI20_pos.ne'
  simp_rw [hinner]
  rw [nuHeavyE1, integral_withDensity_e1 hρ_meas hρ_nn]
  have hz_rew : (fun z : E1 ↦ rhoHeavyE1 z • ((tiltedMoment r 2 0)⁻¹ *
      (Real.exp (-z.ofLp 0 ^ 2 / (2 * r)) * (z.ofLp 0 * Q (z.ofLp 0))))) =
      fun z ↦ (tiltedMoment r 2 0)⁻¹ * heavySecIntegrand r (z.ofLp 0) := by
    funext z; dsimp only [rhoHeavyE1, heavySecIntegrand, Q, smul_eq_mul]; ring
  rw [hz_rew, integral_const_mul, integral_e1_eq_real (heavySecIntegrand r)]

private lemma integrable_heavySecIntegrand {r : ℝ} (hr : 0 < r) :
    Integrable (heavySecIntegrand r) volume := by
  have hc_I : ∀ k, Continuous (tiltedMoment r k) := continuous_tilted_rhoHeavy_moment hr
  have hc_den : Continuous (fun s ↦
      tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2) := by
    have h0 := hc_I 0; have h1 := hc_I 1; have h2 := hc_I 2; fun_prop
  have hc_num : Continuous (fun s ↦
      tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) := by
    have h0 := hc_I 0; have h1 := hc_I 1; have h4 := hc_I 4; have h5 := hc_I 5; fun_prop
  have hc_g1D : Continuous (heavySecIntegrand r) := by
    unfold heavySecIntegrand
    refine (Continuous.mul (by fun_prop) continuous_rhoHeavy1D).mul
      (continuous_id.mul (hc_num.div hc_den fun s ↦ ?_))
    exact (lt_of_lt_of_le (by positivity)
      (tilted_rhoHeavy_var_and_num_bounds hr s).2.2.2.2.1).ne'
  let M0 := ∫ u : ℝ, |u| ^ 0 * Real.exp (-u ^ 2 / (2 * r))
  let M1 := ∫ u : ℝ, |u| ^ 1 * Real.exp (-u ^ 2 / (2 * r))
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun u ↦ by positivity
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun u ↦ by positivity
  let C_tot : ℝ := (3 / 2 : ℝ) * ((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) *
    ((8 / 9 : ℝ) * Real.exp (5 / r)) * (8 : ℝ) ^ 10
  have hdom : Integrable (fun s : ℝ ↦
      C_tot * (|s| ^ 0 * Real.exp (-s ^ 2 / (2 * r)) +
        |s| ^ 10 * Real.exp (-s ^ 2 / (2 * r)))) volume :=
    ((integrable_abs_pow_mul_exp hr 0).add (integrable_abs_pow_mul_exp hr 10)).const_mul C_tot
  refine hdom.mono' hc_g1D.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  obtain ⟨_, _, _, _, hvar_lb, _, hnum_bd⟩ := tilted_rhoHeavy_var_and_num_bounds hr s
  have hvar_pos : 0 < tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2 :=
    lt_of_lt_of_le (by positivity) hvar_lb
  have hinv_den : (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)⁻¹ ≤
      ((8 / 9 : ℝ) * Real.exp (5 / r)) * (4 + |s|) ^ 8 := by
    have h1 := inv_anti₀ (by positivity) hvar_lb
    calc (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)⁻¹
        ≤ ((9 / 8 : ℝ) * Real.exp (-5 / r) * ((4 + |s|) ^ 8)⁻¹)⁻¹ := h1
      _ = ((8 / 9 : ℝ) * Real.exp (5 / r)) * (4 + |s|) ^ 8 := by
          rw [mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
          have : -(-5 / r) = 5 / r := by ring
          rw [this]; ring
  have hnum_4s : |tiltedMoment r 0 s * tiltedMoment r 5 s -
      tiltedMoment r 1 s * tiltedMoment r 4 s| ≤
      ((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * (4 + |s|) := by
    calc |tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s|
        ≤ (3 / 2 : ℝ) * (M1 + 2 * M0 + M0 * |s|) := hnum_bd
      _ ≤ ((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * (4 + |s|) := by
          nlinarith [hM0_nn, hM1_nn, abs_nonneg s]
  have h4s_pow : (4 + |s|) ^ 10 ≤ (8 : ℝ) ^ 10 * (1 + |s| ^ 10) := by
    have h1 : 4 + |s| ≤ 8 * max 1 |s| := by
      linarith [le_max_left 1 |s|, le_max_right 1 |s|]
    calc (4 + |s|) ^ 10 ≤ (8 * max 1 |s|) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
      _ = (8 : ℝ) ^ 10 * (max 1 |s|) ^ 10 := mul_pow _ _ _
      _ ≤ (8 : ℝ) ^ 10 * (1 + |s| ^ 10) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases 1 |s| with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h, one_pow]; linarith [pow_nonneg (abs_nonneg s) 10]
          · rw [h]; linarith
  dsimp only [heavySecIntegrand]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos (rhoHeavy1D_pos s), abs_of_pos hvar_pos,
    div_eq_mul_inv]
  have hs_le : |s| ≤ 4 + |s| := by linarith
  have hC1_nn : 0 ≤ (3 / 2 : ℝ) * (M1 + 2 * M0 + M0) := by linarith
  have hC2_nn : 0 ≤ ((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * ((8 / 9 : ℝ) * Real.exp (5 / r)) :=
    mul_nonneg hC1_nn (by positivity)
  have hfrac : |s| * (|tiltedMoment r 0 s * tiltedMoment r 5 s -
        tiltedMoment r 1 s * tiltedMoment r 4 s| *
      (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)⁻¹) ≤
      (((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * ((8 / 9 : ℝ) * Real.exp (5 / r))) *
        (4 + |s|) ^ 10 := by
    calc |s| * (|tiltedMoment r 0 s * tiltedMoment r 5 s -
            tiltedMoment r 1 s * tiltedMoment r 4 s| *
          (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)⁻¹)
        ≤ (4 + |s|) * ((((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * (4 + |s|)) *
            (((8 / 9 : ℝ) * Real.exp (5 / r)) * (4 + |s|) ^ 8)) :=
          mul_le_mul hs_le
            (mul_le_mul hnum_4s hinv_den (by positivity) (mul_nonneg hC1_nn (by positivity)))
            (by positivity) (by positivity)
      _ = (((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * ((8 / 9 : ℝ) * Real.exp (5 / r))) *
            (4 + |s|) ^ 10 := by ring
  calc Real.exp (-s ^ 2 / (2 * r)) * rhoHeavy1D s *
        (|s| * (|tiltedMoment r 0 s * tiltedMoment r 5 s -
            tiltedMoment r 1 s * tiltedMoment r 4 s| *
          (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)⁻¹))
      ≤ Real.exp (-s ^ 2 / (2 * r)) * (3 / 2) *
          ((((3 / 2 : ℝ) * (M1 + 2 * M0 + M0)) * ((8 / 9 : ℝ) * Real.exp (5 / r))) *
            ((8 : ℝ) ^ 10 * (1 + |s| ^ 10))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (rhoHeavy1D_le s) (Real.exp_nonneg _))
          (hfrac.trans (mul_le_mul_of_nonneg_left h4s_pow hC2_nn))
          (by positivity) (by positivity)
    _ = C_tot * (|s| ^ 0 * Real.exp (-s ^ 2 / (2 * r)) +
          |s| ^ 10 * Real.exp (-s ^ 2 / (2 * r))) := by
        dsimp [C_tot]; simp only [pow_zero]; ring

private lemma heavySecIntegrand_nonneg {r : ℝ} (hr4 : 4 ≤ r) (s : ℝ) :
    0 ≤ heavySecIntegrand r s := by
  have hr : 0 < r := by linarith
  dsimp only [heavySecIntegrand]
  obtain ⟨_, _, _, _, hvar_lb, _, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr s
  have hvar_pos : 0 < tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2 :=
    lt_of_lt_of_le (by positivity) hvar_lb
  have hs_num : 0 ≤ s *
      (tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) := by
    rcases le_or_gt 0 s with hs | hs
    · exact mul_nonneg hs ((tilted_quartic_cov_bounds hr4 s).1 hs)
    · have hs' : 0 ≤ -s := by linarith
      have hcov_neg := (tilted_quartic_cov_bounds hr4 (-s)).1 hs'
      have h0n : tiltedMoment r 0 s = tiltedMoment r 0 (-s) := by
        have h := tiltedMoment_neg r 0 (-s); rw [neg_neg, pow_zero, one_mul] at h; exact h
      have h1n : tiltedMoment r 1 s = -tiltedMoment r 1 (-s) := by
        have h := tiltedMoment_neg r 1 (-s); rw [neg_neg] at h; linarith
      have h4n : tiltedMoment r 4 s = tiltedMoment r 4 (-s) := by
        have h := tiltedMoment_neg r 4 (-s); rw [neg_neg] at h; linarith
      have h5n : tiltedMoment r 5 s = -tiltedMoment r 5 (-s) := by
        have h := tiltedMoment_neg r 5 (-s); rw [neg_neg] at h; linarith
      have hflip : s *
          (tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) =
          (-s) * (tiltedMoment r 0 (-s) * tiltedMoment r 5 (-s) -
            tiltedMoment r 1 (-s) * tiltedMoment r 4 (-s)) := by
        rw [h0n, h1n, h4n, h5n]; ring
      rw [hflip]; exact mul_nonneg hs' hcov_neg
  have hfrac_nn : 0 ≤ s *
      ((tiltedMoment r 0 s * tiltedMoment r 5 s - tiltedMoment r 1 s * tiltedMoment r 4 s) /
        (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)) := by
    rw [← mul_div_assoc]; exact div_nonneg hs_num hvar_pos.le
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos s).le) hfrac_nn

private lemma heavySecIntegrand_integral_ge {r : ℝ} (hr4 : 4 ≤ r) :
    (1 / 98304 : ℝ) * Real.exp (-5) ≤ ∫ s : ℝ, heavySecIntegrand r s := by
  have hr : 0 < r := by linarith
  let ε0 : ℝ := (1 / 98304 : ℝ) * Real.exp (-5)
  have hg1D_int := integrable_heavySecIntegrand hr
  have hfin : volume (Set.Icc (1 : ℝ) 2) ≠ ⊤ := measure_Icc_lt_top.ne
  have hmono := setIntegral_mono_on (integrableOn_const hfin) hg1D_int.integrableOn
    measurableSet_Icc fun s ⟨hs1, hs2⟩ ↦ (show ε0 ≤ heavySecIntegrand r s from by
      dsimp only [heavySecIntegrand, ε0]
      obtain ⟨_, _, _, _, hvar_lb, hvar_le1, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr s
      have hvar_pos : 0 < tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2 :=
        lt_of_lt_of_le (by positivity) hvar_lb
      have he_s : Real.exp (-1) ≤ Real.exp (-s ^ 2 / (2 * r)) := by
        rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
        have : s ^ 2 ≤ 4 := by nlinarith
        linarith
      have hρ_s : (1 / 54 : ℝ) ≤ rhoHeavy1D s := by
        dsimp [rhoHeavy1D]; rw [abs_of_nonneg (by linarith)]
        have h1 : (1 + s) ^ 4 ≤ 81 := by
          calc (1 + s) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 81 := by norm_num
        linarith [inv_anti₀ (by positivity) h1]
      have hcov_lb := (tilted_quartic_cov_bounds hr4 s).2 hs1 hs2
      have hcov_nn : 0 ≤ tiltedMoment r 0 s * tiltedMoment r 5 s -
          tiltedMoment r 1 s * tiltedMoment r 4 s :=
        le_trans (by positivity) hcov_lb
      have hquot_lb : (9 / 16384 : ℝ) * Real.exp (-4) ≤
          s * ((tiltedMoment r 0 s * tiltedMoment r 5 s -
              tiltedMoment r 1 s * tiltedMoment r 4 s) /
            (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)) := by
        have hd1 : tiltedMoment r 0 s * tiltedMoment r 5 s -
            tiltedMoment r 1 s * tiltedMoment r 4 s ≤
            (tiltedMoment r 0 s * tiltedMoment r 5 s -
              tiltedMoment r 1 s * tiltedMoment r 4 s) /
              (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2) :=
          (le_div_iff₀ hvar_pos).mpr (mul_le_of_le_one_right hcov_nn hvar_le1)
        calc (9 / 16384 : ℝ) * Real.exp (-4)
            ≤ 1 * ((tiltedMoment r 0 s * tiltedMoment r 5 s -
                tiltedMoment r 1 s * tiltedMoment r 4 s) /
                (tiltedMoment r 0 s * tiltedMoment r 2 s - tiltedMoment r 1 s ^ 2)) := by
              rw [one_mul]; exact hcov_lb.trans hd1
          _ ≤ _ := mul_le_mul_of_nonneg_right hs1 (hcov_nn.trans hd1)
      have hexp5 : Real.exp (-1) * Real.exp (-4) = Real.exp (-5) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc (1 / 98304 : ℝ) * Real.exp (-5)
          = Real.exp (-1) * (1 / 54 : ℝ) * ((9 / 16384 : ℝ) * Real.exp (-4)) := by
            rw [← hexp5]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul he_s hρ_s (by norm_num) (Real.exp_nonneg _))
              hquot_lb (by positivity)
              (mul_nonneg (Real.exp_nonneg _) (rhoHeavy1D_pos s).le))
  have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, ε0) = ε0 := by
    rw [integral_const, smul_eq_mul]
    have hv : (volume.restrict (Set.Icc (1 : ℝ) 2)).real Set.univ = 1 := by
      simp [Measure.real, Real.volume_Icc]; norm_num
    rw [hv, one_mul]
  have hIcc_lb : ε0 ≤ ∫ s in Set.Icc (1 : ℝ) 2, heavySecIntegrand r s := hconst ▸ hmono
  exact hIcc_lb.trans (setIntegral_le_integral hg1D_int
    (Eventually.of_forall (heavySecIntegrand_nonneg hr4)))

/-- Sharpness of `MemLp A 2 ν` in `tendsto_meanFieldSecondApproxDeriv_atTop` (Lemma 6(2)):
for the heavy-tailed probability density `ρ(z) = (3 / 2) * (1 + |z 0|)^{-4}` on
`EuclideanSpace ℝ (Fin 1)` (`Continuous ρ`, `0 < ρ`, `IsProbabilityMeasure ν`, `MemLp id 2 ν`,
`IsUnit C_0`) and smooth quartic polynomial `A(z) = (z 0)^4` (`A ∉ L^2(ν)`, `A ∈ L^p(ν)` only for
`p < 3 / 4`), every finite-bandwidth local Gaussian moment converges for all `r > 0`, yet
`meanFieldSecondApproxDeriv (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 e₀ e₀` stays
uniformly bounded away from `0` for all `r ≥ 4` and hence does not converge to `0` as `r → ∞`. -/
theorem exists_absCont_probMeasure_not_tendsto_meanFieldSecondApproxDeriv :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (A : EuclideanSpace ℝ (Fin 1) → ℝ)
      (v : EuclideanSpace ℝ (Fin 1)),
      let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      Continuous ρ ∧ (∀ z, 0 < ρ z) ∧ IsProbabilityMeasure ν ∧
      MemLp id 2 ν ∧ IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0) ∧ ContDiff ℝ ⊤ A ∧
      (∀ r > 0, ∀ z, Integrable (fun w ↦ normalizedGaussianKernel 1 r z w * A w) ν) ∧
      ¬ Tendsto (fun r ↦ meanFieldSecondApproxDeriv
          (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 v v) atTop (𝓝 0) := by
  obtain ⟨hρ_cont, hρ_pos, hprob, hid2, hunit, hA_smooth, hfin_int⟩ := nuHeavyE1_regularity
  refine ⟨rhoHeavyE1, quarticE1, e1Basis, hρ_cont, hρ_pos, hprob, hid2, hunit, hA_smooth,
    hfin_int, fun hlim ↦ ?_⟩
  let ε0 : ℝ := (1 / 98304 : ℝ) * Real.exp (-5)
  have hε0 : 0 < ε0 := by dsimp [ε0]; positivity
  obtain ⟨r, hr4, hr_dist⟩ := (Eventually.and (eventually_ge_atTop (4 : ℝ))
    (Metric.tendsto_nhds.mp hlim ε0 hε0)).exists
  have hr : 0 < r := by linarith
  obtain ⟨_, _, hI20_pos, hI20_le1, _, _, _⟩ := tilted_rhoHeavy_var_and_num_bounds hr 0
  have h1_inv : 1 ≤ (tiltedMoment r 2 0)⁻¹ := by
    rw [← inv_one]; exact inv_anti₀ hI20_pos hI20_le1
  have hsec_lb : ε0 ≤
      meanFieldSecondApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 e1Basis e1Basis := by
    rw [nuHeavyE1_secondApproxDeriv_eq hr]
    calc ε0 = 1 * ε0 := (one_mul _).symm
      _ ≤ (tiltedMoment r 2 0)⁻¹ * ∫ s : ℝ, heavySecIntegrand r s :=
          mul_le_mul h1_inv (heavySecIntegrand_integral_ge hr4) hε0.le
            (inv_nonneg.mpr hI20_pos.le)
  have hlt_ε :
      |meanFieldSecondApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 e1Basis e1Basis| < ε0 := by
    simpa [Real.dist_eq, heavyWeight, nuHeavyE1] using hr_dist
  linarith [le_abs_self
    (meanFieldSecondApproxDeriv (heavyWeight r) nuHeavyE1 quarticE1 0 e1Basis e1Basis)]

end AsymptoticCounterexamples

end Papers.arxiv_2402_00027
