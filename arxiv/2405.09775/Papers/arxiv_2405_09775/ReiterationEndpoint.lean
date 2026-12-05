module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import PaperLib.Analysis.Interpolation.ApproxReiteration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Endpoint Group Reiteration (`ϑ₀ = 0` and `ϑ₁ = 1`) for Corollary 2.2

Formalization of the endpoint cases `ϑ₀ = 0` and `ϑ₁ = 1` of Corollary `\ref{c2.2}`
(`oll2024.tex:419–436`) across all `0 < q ≤ ∞`, under the sharp norm-equivalence hypothesis
at the endpoint (`A'₀ ≃ A₀` for `ϑ₀ = 0`, `A'₁ ≃ A₁` for `ϑ₁ = 1`) required by the
counterexamples in `Papers/arxiv_2405_09775/Counterexamples.lean`:

* `reiteration_theta_q_zero_endpoint`: reiteration at `ϑ₀ = 0`, `0 < ϑ₁ < 1`, `0 < η < 1`,
  `0 < q ≤ ∞` (`ϑ = η * ϑ₁`).
* `reiteration_theta_q_one_endpoint`: reiteration at `ϑ₁ = 1`, `0 < ϑ₀ < 1`, `0 < η < 1`,
  `0 < q ≤ ∞` (`ϑ = (1 - η) * ϑ₀ + η`), derived from the `ϑ₀ = 0` theorem via couple-symmetry
  duality (`swapCouple` and `TauCeti.map_multHaar_inv`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter Function Interpolation MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_09775

private lemma ep_multHaar_singleton (c : ℝ) : TauCeti.multHaar {c} = 0 := by
  rcases le_or_gt c 0 with hc | hc
  · exact measure_mono_null (singleton_subset_iff.mpr hc) TauCeti.multHaar_Iic_zero
  · rw [← nonpos_iff_eq_zero]
    exact (measure_mono (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩ : {c} ⊆ Icc c c)).trans_eq
      (by rw [TauCeti.multHaar_Icc hc le_rfl, sub_self, ENNReal.ofReal_zero])

private lemma ep_lintegral_Iio_rpow {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iio a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ t in Iic (1 : ℝ), ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar = ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp,
      show Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 from by ext x; simp [Real.exp_le_one_iff]]
    simp_rw [fun x : ℝ ↦ show ENNReal.ofReal (Real.exp x ^ α) = ENNReal.ofReal (Real.exp (α * x))
      by rw [← Real.exp_mul, mul_comm]]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  rw [setLIntegral_congr (Iio_ae_eq_Iic' (ep_multHaar_singleton a))]
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a),
    show (a * ·) ⁻¹' Iic a = Iic 1 from by ext u; simp [mul_le_iff_le_one_right ha]]
  have hc : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hc, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma ep_lintegral_Ioi_rpow_neg {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  have h1 : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Ioi (by fun_prop) Real.measurable_exp,
      show Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi 0 from by ext x; simp [Real.one_lt_exp_iff]]
    simp_rw [fun x : ℝ ↦ show ENNReal.ofReal (Real.exp x ^ (-α)) =
      ENNReal.ofReal (Real.exp (-α * x)) by rw [← Real.exp_mul, mul_comm]]
    exact TauCeti.lintegral_Ioi_ofReal_exp_neg_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Ioi (by fun_prop) (measurable_const_mul a),
    show (a * ·) ⁻¹' Ioi a = Ioi 1 from by ext u; simp [lt_mul_iff_one_lt_right ha]]
  have hc : ∀ᵐ u ∂TauCeti.multHaar.restrict (Ioi 1),
      ENNReal.ofReal ((a * u) ^ (-α)) = ENNReal.ofReal (a ^ (-α)) * ENNReal.ofReal (u ^ (-α)) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hc, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma ep_lintegral_comp_rpow {lam : ℝ} (hlam : lam ≠ 0) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, f (t ^ lam) ∂TauCeti.multHaar =
      ENNReal.ofReal |lam|⁻¹ * ∫⁻ s, f s ∂TauCeti.multHaar := by
  have hmap : TauCeti.multHaar.map (fun t : ℝ ↦ t ^ lam) =
      ENNReal.ofReal |lam|⁻¹ • TauCeti.multHaar := by
    have hcomp : (fun t : ℝ ↦ t ^ lam) ∘ Real.exp = Real.exp ∘ (lam * ·) := by
      ext u; simp [← Real.exp_mul, mul_comm]
    rw [← TauCeti.map_volume_exp,
      Measure.map_map (measurable_id'.pow_const lam) Real.measurable_exp, hcomp,
      ← Measure.map_map Real.measurable_exp (measurable_const_mul lam),
      Real.map_volume_mul_left hlam, Measure.map_smul, abs_inv]
    exact Real.measurable_exp.aemeasurable
  rw [← lintegral_map hf (measurable_id'.pow_const lam), hmap, lintegral_smul_measure, smul_eq_mul]

private lemma ep_tonelli_Ioi {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, ENNReal.ofReal (s ^ α) * (∫⁻ t in Ioi s, g t ∂TauCeti.multHaar) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ * ∫⁻ t, ENNReal.ofReal (t ^ α) * g t ∂TauCeti.multHaar := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let hp : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ α)
  have hpm : Measurable hp := ENNReal.measurable_ofReal.comp (measurable_id'.pow_const α)
  let F : ℝ → ℝ → ℝ≥0∞ := fun s t ↦ S.indicator (fun p ↦ hp p.1 * g p.2) (s, t)
  have hF : Measurable (uncurry F) :=
    ((hpm.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hS
  have hL : ∀ s, ∫⁻ t, F s t ∂TauCeti.multHaar = hp s * ∫⁻ t in Ioi s, g t ∂TauCeti.multHaar :=
    fun s ↦ by
      rw [show (fun t ↦ F s t) = (Ioi s).indicator (fun t ↦ hp s * g t) from
          funext fun t ↦ by by_cases h : s < t <;> simp [F, S, h],
        lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hg]
  have hR : ∀ᵐ t ∂TauCeti.multHaar,
      ∫⁻ s, F s t ∂TauCeti.multHaar = ENNReal.ofReal α⁻¹ * (hp t * g t) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [show (fun s ↦ F s t) = (Iio t).indicator (fun s ↦ hp s * g t) from
        funext fun s ↦ by by_cases h : s < t <;> simp [F, S, h],
      lintegral_indicator measurableSet_Iio, lintegral_mul_const _ hpm,
      ep_lintegral_Iio_rpow ht hα, mul_comm (t ^ α) α⁻¹,
      ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), mul_assoc]
  calc ∫⁻ s, hp s * (∫⁻ t in Ioi s, g t ∂TauCeti.multHaar) ∂TauCeti.multHaar
      = ∫⁻ s, ∫⁻ t, F s t ∂TauCeti.multHaar ∂TauCeti.multHaar := by simp_rw [hL]
    _ = ∫⁻ t, ∫⁻ s, F s t ∂TauCeti.multHaar ∂TauCeti.multHaar :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ENNReal.ofReal α⁻¹ * ∫⁻ t, hp t * g t ∂TauCeti.multHaar := by
        rw [lintegral_congr_ae hR]; exact lintegral_const_mul _ (hpm.mul hg)

private lemma ep_add_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal (2 ^ p) * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  refine (ENNReal.rpow_le_rpow hmax hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr; exact (le_total a b).elim (fun h ↦ by rw [max_eq_right h]; exact le_add_self)
    (fun h ↦ by rw [max_eq_left h]; exact le_self_add)

private lemma ep_le_mul_iInf_decomp {A₀ A₁ : Type*} {P : A₀ → A₁ → Prop}
    {g : A₀ → A₁ → ℝ≥0∞} {c X : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (h : ∀ a₀ a₁, P a₀ a₁ → X ≤ c * g a₀ a₁) :
    X ≤ c * ⨅ (a₀ : A₀) (a₁ : A₁) (_ : P a₀ a₁), g a₀ a₁ := by
  rw [← ENNReal.div_le_iff' hc0 hctop]
  exact le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hp ↦
    (ENNReal.div_le_iff' hc0 hctop).mpr (h a₀ a₁ hp)

private lemma ep_rpow_inv_le {p : ℝ} (hp : 0 < p) {c I J : ℝ≥0∞} (h : I ≤ c ^ p * J) :
    I ^ p⁻¹ ≤ c * J ^ p⁻¹ := by
  refine (ENNReal.rpow_le_rpow h (inv_pos.mpr hp).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private lemma ep_lintegral_psi_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫⁻ s, ENNReal.ofReal (α * if s ≤ 1 then s else s⁻¹) ^ p ∂TauCeti.multHaar =
      ENNReal.ofReal (2 * α ^ p * p⁻¹) := by
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 1 then s else s⁻¹
  have h1 : ∫⁻ s in Iic (1 : ℝ), ENNReal.ofReal (α * ψ s) ^ p ∂TauCeti.multHaar =
      ENNReal.ofReal (α ^ p * p⁻¹) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα.le p),
      show ENNReal.ofReal (p⁻¹) = ∫⁻ s in Iic (1 : ℝ), ENNReal.ofReal (s ^ p)
        ∂TauCeti.multHaar by
          rw [setLIntegral_congr (Iio_ae_eq_Iic' (ep_multHaar_singleton 1)).symm,
            ep_lintegral_Iio_rpow one_pos hp, Real.one_rpow, one_mul],
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
      ae_restrict_mem measurableSet_Iic] with s hs (hs1 : s ≤ 1)
    dsimp [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs1 h, ENNReal.ofReal_mul hα.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hα,
      ENNReal.ofReal_rpow_of_pos hs]
  have h2 : ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (α * ψ s) ^ p ∂TauCeti.multHaar =
      ENNReal.ofReal (α ^ p * p⁻¹) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα.le p),
      show ENNReal.ofReal (p⁻¹) = ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-p))
        ∂TauCeti.multHaar by simpa using (ep_lintegral_Ioi_rpow_neg one_pos hp).symm,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar,
      ae_restrict_mem measurableSet_Ioi] with s hs (hs1 : 1 < s)
    dsimp [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs1),
      ENNReal.ofReal_mul hα.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_pos hα, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hs),
      Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  rw [← lintegral_add_compl _ measurableSet_Iic, compl_Iic, h1, h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma ep_ofReal_rpow_mul_eq {s a b : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ a) * ENNReal.ofReal (s ^ b) = ENNReal.ofReal (s ^ (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]

private lemma ep_kInfFunctional_le_kTwoMethodENorm_top {A₀ A₁ V : Type*} [AddCommGroup A₀]
    [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (θ : ℝ)
    {t : ℝ} (ht : 0 < t) (w : C.SumType) :
    C.kInfFunctional t w ≤ ENNReal.ofReal (t ^ θ) * C.kTwoMethodENorm θ ∞ w := by
  have h1 : ENNReal.ofReal (t ^ (-θ)) * C.kInfFunctional t w ≤ C.kTwoMethodENorm θ ∞ w := by
    rw [C.kTwoMethodENorm_def]; simp only [ENNReal.top_ne_zero, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (C.kInfFunctional_le_kTwoFunctional t w) zero_le).trans
      (le_iSup₂_of_le t ht le_rfl)
  simpa only [← mul_assoc, ep_ofReal_rpow_mul_eq ht, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] using
      mul_le_mul_of_nonneg_left h1 zero_le (a := ENNReal.ofReal (t ^ θ))

private lemma ep_sndToSum_kInf_decomp_le {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (t : ℝ) {u : C.SumType}
    {a₀ : A₀} {a₁ : A₁} (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kInfFunctional t (C.sndToSum a₁) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (C.kInfFunctional t u + ENNReal.ofReal ‖a₀‖) := by
  rw [show C.sndToSum a₁ = u + C.fstToSum (-a₀) by
    rw [← hu, map_neg, add_comm (C.fstToSum a₀), add_assoc, add_neg_cancel, add_zero]]
  refine (C.kInfFunctional_add_le t u (C.fstToSum (-a₀))).trans ?_
  gcongr; simpa only [C.quasi₀.norm_neg] using C.kInfFunctional_fstToSum_le t (-a₀)

private lemma ep_sndToSum_kInf_top_le {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) {θ θ₁ : ℝ}
    (hθ0 : 0 < θ) (hθ_lt : θ < θ₁) (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 < s) {u : C.SumType}
    {a₀ : A₀} {a₁ : A₁} (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ (θ₁ - θ)) * C.kInfMethodENorm θ₁ ∞ (C.sndToSum a₁) ≤
      ENNReal.ofReal (2 * max C.K₀ C.K₁) * (C.kInfMethodENorm θ ∞ u +
        max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) := by
  set K := max C.K₀ C.K₁; have hθ₁_pos : 0 < θ₁ := hθ0.trans hθ_lt
  have hK1 : 1 ≤ K := C.one_le_K₀.trans (le_max_left _ _)
  have hK2 : 1 ≤ ENNReal.ofReal (2 * K) := ENNReal.one_le_ofReal.mpr (by linarith)
  have hs0 : ENNReal.ofReal (s ^ (θ₁ - θ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
  rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top)]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  rcases le_or_gt t s with hts | hst
  · have hpow : s ^ (θ₁ - θ) * (t ^ (-θ₁) * t) ≤ s ^ (-θ) * s := by
      have ht1 : t ^ (-θ₁) * t = t ^ (1 - θ₁) := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht, neg_add_eq_sub]
      have hs1 : s ^ (-θ) * s = s ^ (θ₁ - θ) * s ^ (1 - θ₁) := by
        conv_lhs => rhs; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
      rw [ht1, hs1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hts (sub_pos.mpr hθ₁).le)
        (Real.rpow_nonneg hs.le _)
    have hbd : ENNReal.ofReal (s ^ (θ₁ - θ)) *
          (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ≤
        ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (C.kInfFunctional_sndToSum_le ht.le a₁) zero_le) zero_le).trans ?_
      rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul hs.le,
        ← mul_assoc (ENNReal.ofReal (s ^ (-θ))), ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        ← mul_assoc (ENNReal.ofReal (t ^ (-θ₁))), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← mul_assoc (ENNReal.ofReal (s ^ (θ₁ - θ))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
    exact (hbd.trans ((le_max_right _ _).trans le_add_self)).trans
      (le_mul_of_one_le_left zero_le hK2)
  · have hpow_u : s ^ (θ₁ - θ) * t ^ (-θ₁) ≤ t ^ (-θ) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hst.le (sub_pos.mpr hθ_lt).le)
        (Real.rpow_nonneg ht.le _)).trans_eq (by rw [← Real.rpow_add ht]; congr 1; ring)
    have hpow_0 : s ^ (θ₁ - θ) * t ^ (-θ₁) ≤ s ^ (-θ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hst.le
        (neg_nonpos.mpr hθ₁_pos.le)) (Real.rpow_nonneg hs.le _)).trans_eq
        (by rw [← Real.rpow_add hs]; congr 1; ring)
    have ht1 : ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * C.kInfFunctional t u ≤
        C.kInfMethodENorm θ ∞ u :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_u) zero_le).trans (by
        rw [C.kInfMethodENorm_def]; simp only [ENNReal.top_ne_zero, ↓reduceIte]
        exact le_iSup₂_of_le t ht le_rfl)
    have ht2 : ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * ENNReal.ofReal ‖a₀‖ ≤
        ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖ := by gcongr
    calc ENNReal.ofReal (s ^ (θ₁ - θ)) *
            (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁))
        ≤ ENNReal.ofReal (s ^ (θ₁ - θ)) * (ENNReal.ofReal (t ^ (-θ₁)) *
            (ENNReal.ofReal K * (C.kInfFunctional t u + ENNReal.ofReal ‖a₀‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ep_sndToSum_kInf_decomp_le C t hu) zero_le) zero_le
      _ = ENNReal.ofReal K * (ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * C.kInfFunctional t u +
            ENNReal.ofReal (s ^ (θ₁ - θ) * t ^ (-θ₁)) * ENNReal.ofReal ‖a₀‖) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]; ring
      _ ≤ ENNReal.ofReal (2 * K) * (C.kInfMethodENorm θ ∞ u +
            max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
              (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith))
            (add_le_add ht1 (ht2.trans (le_max_left _ _))) zero_le zero_le

private lemma ep_sndToSum_kInf_rpow_le {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) {θ θ₁ : ℝ}
    (hθ0 : 0 < θ) (hθ_lt : θ < θ₁) (hθ₁ : θ₁ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {s : ℝ} (hs : 0 < s) {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    ENNReal.ofReal (s ^ ((θ₁ - θ) * q.toReal)) *
        C.kInfMethodENorm θ₁ q (C.sndToSum a₁) ^ q.toReal ≤
      ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal) *
          (ENNReal.ofReal (s ^ ((θ₁ - θ) * q.toReal)) *
            ∫⁻ t in Ioi s, (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ q.toReal
              ∂TauCeti.multHaar) +
        ENNReal.ofReal (q.toReal * (1 - θ₁))⁻¹ *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ q.toReal +
        ENNReal.ofReal ((2 * max C.K₀ C.K₁) ^ q.toReal * (q.toReal * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ q.toReal := by
  set p := q.toReal; set K := max C.K₀ C.K₁
  have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
  have hK : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hθ₁_pos : 0 < θ₁ := hθ0.trans hθ_lt
  have hIic : ∫⁻ t in Iic s,
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal (s ^ (p * (1 - θ₁)) * (p * (1 - θ₁))⁻¹) * ENNReal.ofReal ‖a₁‖ ^ p := by
    have hmono : ∫⁻ t in Iic s,
          (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p
            ∂TauCeti.multHaar ≤
        ∫⁻ t in Iic s, ENNReal.ofReal (t ^ (p * (1 - θ₁))) * ENNReal.ofReal ‖a₁‖ ^ p
          ∂TauCeti.multHaar := by
      refine setLIntegral_mono_ae' measurableSet_Iic ?_
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
      have ht_pow : ENNReal.ofReal (t ^ (-θ₁)) * ENNReal.ofReal (t * ‖a₁‖) =
          ENNReal.ofReal (t ^ (1 - θ₁)) * ENNReal.ofReal ‖a₁‖ := by
        rw [ENNReal.ofReal_mul ht.le, ← mul_assoc]
        conv_lhs => congr; rhs; rw [← Real.rpow_one t]
        rw [ep_ofReal_rpow_mul_eq ht, show -θ₁ + 1 = 1 - θ₁ by ring]
      refine (ENNReal.rpow_le_rpow ((mul_le_mul_of_nonneg_left
        (C.kInfFunctional_sndToSum_le ht.le a₁) zero_le).trans_eq ht_pow) hp.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
        mul_comm (1 - θ₁) p]
    refine hmono.trans_eq ?_
    rw [lintegral_mul_const _ (by fun_prop),
      setLIntegral_congr (Iio_ae_eq_Iic' (ep_multHaar_singleton s)).symm,
      ep_lintegral_Iio_rpow hs (mul_pos hp (sub_pos.mpr hθ₁))]
  have hIoi : ∫⁻ t in Ioi s,
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((2 * K) ^ p) * (∫⁻ t in Ioi s,
          (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar) +
        ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-(p * θ₁))) * ENNReal.ofReal ‖a₀‖ ^ p) := by
    let g_u : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p
    let g_a : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-(p * θ₁)))
    have hgu : Measurable g_u := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ₁))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hga : Measurable g_a := ENNReal.measurable_ofReal.comp (measurable_id'.pow_const _)
    calc ∫⁻ t in Ioi s,
          (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p ∂TauCeti.multHaar
        ≤ ∫⁻ t in Ioi s, (ENNReal.ofReal ((2 * K) ^ p) * g_u t +
            ENNReal.ofReal ((2 * K) ^ p) * ENNReal.ofReal ‖a₀‖ ^ p * g_a t) ∂TauCeti.multHaar := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
          have hdecomp : ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁) ≤
              ENNReal.ofReal K * (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u +
                ENNReal.ofReal (t ^ (-θ₁)) * ENNReal.ofReal ‖a₀‖) := by
            refine (mul_le_mul_of_nonneg_left (ep_sndToSum_kInf_decomp_le C t hu) zero_le).trans_eq
              ?_
            rw [show max C.K₀ C.K₁ = K from rfl, mul_left_comm (ENNReal.ofReal (t ^ (-θ₁))),
              mul_add]
          refine (ENNReal.rpow_le_rpow hdecomp hp.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hK]
          refine (mul_le_mul_of_nonneg_left (ep_add_rpow_le hp.le) zero_le).trans_eq ?_
          dsimp [g_u, g_a]
          have hpowt : ENNReal.ofReal (t ^ (-θ₁)) ^ p = ENNReal.ofReal (t ^ (-(p * θ₁))) := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]
            congr 2; ring
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpowt]
          rw [← mul_assoc _ (ENNReal.ofReal (2 ^ p)), ← ENNReal.ofReal_mul (by positivity),
            ← Real.mul_rpow hK.le zero_le_two, mul_comm K 2, mul_add]
          ring
      _ = ENNReal.ofReal ((2 * K) ^ p) * (∫⁻ t in Ioi s, g_u t ∂TauCeti.multHaar) +
            ENNReal.ofReal ((2 * K) ^ p) * ENNReal.ofReal ‖a₀‖ ^ p *
              ∫⁻ t in Ioi s, g_a t ∂TauCeti.multHaar := by
          rw [lintegral_add_left (hgu.const_mul _) _, lintegral_const_mul _ hgu,
            lintegral_const_mul _ hga, mul_assoc]
      _ = _ := by
          rw [show ∫⁻ t in Ioi s, g_a t ∂TauCeti.multHaar = ENNReal.ofReal (s ^ (-(p * θ₁)) *
            (p * θ₁)⁻¹) from ep_lintegral_Ioi_rpow_neg hs (mul_pos hp hθ₁_pos),
            ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
            ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K) ^ p)]
          ring
  have hsplit : C.kInfMethodENorm θ₁ q (C.sndToSum a₁) ^ p =
      (∫⁻ t in Iic s, (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p
        ∂TauCeti.multHaar) +
      ∫⁻ t in Ioi s,
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t (C.sndToSum a₁)) ^ p
          ∂TauCeti.multHaar := by
    simp only [C.kInfMethodENorm_def, hq0, hqtop, ↓reduceIte]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ← lintegral_add_compl _ measurableSet_Iic, compl_Iic]
  refine (mul_le_mul_of_nonneg_left (hsplit.trans_le (add_le_add hIic hIoi)) zero_le).trans_eq ?_
  have hrhs1 : ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
        (ENNReal.ofReal (s ^ (p * (1 - θ₁)) * (p * (1 - θ₁))⁻¹) * ENNReal.ofReal ‖a₁‖ ^ p) =
      ENNReal.ofReal (p * (1 - θ₁))⁻¹ *
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ p := by
    have hs1 : ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖) =
        ENNReal.ofReal (s ^ (1 - θ)) * ENNReal.ofReal ‖a₁‖ := by
      rw [ENNReal.ofReal_mul hs.le, ← mul_assoc]
      conv_lhs => congr; rhs; rw [← Real.rpow_one s]
      rw [ep_ofReal_rpow_mul_eq hs, show -θ + 1 = 1 - θ by ring]
    rw [hs1, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    calc ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
          (ENNReal.ofReal (s ^ (p * (1 - θ₁))) * ENNReal.ofReal (p * (1 - θ₁))⁻¹ *
            ENNReal.ofReal ‖a₁‖ ^ p)
        = ENNReal.ofReal (p * (1 - θ₁))⁻¹ *
            ((ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) * ENNReal.ofReal (s ^ (p * (1 - θ₁)))) *
              ENNReal.ofReal ‖a₁‖ ^ p) := by ring
      _ = _ := by
          rw [ep_ofReal_rpow_mul_eq hs, show (θ₁ - θ) * p + p * (1 - θ₁) = (1 - θ) * p by ring]
  have hrhs2 : ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
        (ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
          (ENNReal.ofReal (s ^ (-(p * θ₁))) * ENNReal.ofReal ‖a₀‖ ^ p)) =
      ENNReal.ofReal ((2 * K) ^ p * (p * θ₁)⁻¹) *
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le,
      mul_left_comm (ENNReal.ofReal (s ^ _)), ← mul_assoc (ENNReal.ofReal (s ^ _)),
      ep_ofReal_rpow_mul_eq hs, show (θ₁ - θ) * p + -(p * θ₁) = -θ * p by ring]
  rw [mul_add, mul_add, hrhs1, hrhs2]; ring

/-- Direct `K_∞` reiteration bound at the endpoint `ϑ₀ = 0` (`\ref{c2.2}`,
`oll2024.tex:419–436`): for all `0 < q ≤ ∞`,
`C.kInfMethodENorm (η * θ₁) q (j v) ≤ ENNReal.ofReal c * D.kInfMethodENorm η q v`. -/
theorem ep_zero_direct {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {C : GroupCouple A₀ A₁ V}
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁)
    {q : ℝ≥0∞} (hq : q ≠ 0) {M₀ M₁ : ℝ} (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀, ∃ a₀ : A₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a₀‖ ≤ M₀ * ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : D.SumType,
      C.kInfMethodENorm (η * θ₁) q (j v) ≤ ENNReal.ofReal c * D.kInfMethodENorm η q v := by
  set M := max (max M₀ M₁) 1; set K := max C.K₀ C.K₁; set C₁ := 2 * K * M
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hC₁ : 0 < C₁ := by positivity
  have hpt : ∀ {t : ℝ}, 0 < t → ∀ v : D.SumType,
      ENNReal.ofReal (t ^ (-(η * θ₁))) * C.kInfFunctional t (j v) ≤
        ENNReal.ofReal C₁ *
          (ENNReal.ofReal ((t ^ θ₁) ^ (-η)) * D.kInfFunctional (t ^ θ₁) v) := by
    intro t ht v
    have hk : C.kInfFunctional t (j v) ≤ ENNReal.ofReal C₁ * D.kInfFunctional (t ^ θ₁) v := by
      rw [D.kInfFunctional_def]
      refine ep_le_mul_iInf_decomp (ENNReal.ofReal_pos.mpr hC₁).ne' ENNReal.ofReal_ne_top
        fun a'₀ a'₁ hv ↦ ?_
      obtain ⟨a₀, ha₀_eq, ha₀_bd⟩ := hsub₀ a'₀
      have h0 : C.kInfFunctional t (j (D.fstToSum a'₀)) ≤
          ENNReal.ofReal M * ENNReal.ofReal ‖a'₀‖ := by
        rw [ha₀_eq]; refine (C.kInfFunctional_fstToSum_le t a₀).trans ?_
        rw [← ENNReal.ofReal_mul hM.le]
        exact ENNReal.ofReal_le_ofReal (ha₀_bd.trans (mul_le_mul_of_nonneg_right
          ((le_max_left M₀ M₁).trans (le_max_left _ 1)) (D.quasi₀.norm_nonneg _)))
      have h1 : C.kInfFunctional t (j (D.sndToSum a'₁)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖) := by
        have hM₁' : ENNReal.ofReal M₁ ≤ ENNReal.ofReal M :=
          ENNReal.ofReal_le_ofReal ((le_max_right M₀ M₁).trans (le_max_left _ 1))
        calc C.kInfFunctional t (j (D.sndToSum a'₁))
            ≤ ENNReal.ofReal (t ^ θ₁) * C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) :=
              ep_kInfFunctional_le_kTwoMethodENorm_top C θ₁ ht _
          _ ≤ ENNReal.ofReal (t ^ θ₁) * (ENNReal.ofReal M * ENNReal.ofReal ‖a'₁‖) :=
              mul_le_mul_of_nonneg_left ((hsub₁ a'₁).trans (mul_le_mul_of_nonneg_right hM₁'
                zero_le)) zero_le
          _ = ENNReal.ofReal M * (ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖) := by ring
      have hsum : C.kInfFunctional t (j v) ≤ ENNReal.ofReal (K * M) *
          (ENNReal.ofReal ‖a'₀‖ + ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖) := by
        calc C.kInfFunctional t (j v) = C.kInfFunctional t (j (D.fstToSum a'₀) +
              j (D.sndToSum a'₁)) := by rw [← map_add, hv]
          _ ≤ ENNReal.ofReal K * (C.kInfFunctional t (j (D.fstToSum a'₀)) +
                C.kInfFunctional t (j (D.sndToSum a'₁))) := C.kInfFunctional_add_le t _ _
          _ ≤ ENNReal.ofReal K * (ENNReal.ofReal M * ENNReal.ofReal ‖a'₀‖ +
                ENNReal.ofReal M * (ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖)) :=
              mul_le_mul_of_nonneg_left (add_le_add h0 h1) zero_le
          _ = ENNReal.ofReal (K * M) * _ := by rw [← mul_add, ← mul_assoc, ENNReal.ofReal_mul hK.le]
      have h2max : ENNReal.ofReal ‖a'₀‖ + ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖ ≤
          2 * max (ENNReal.ofReal ‖a'₀‖) (ENNReal.ofReal (t ^ θ₁) * ENNReal.ofReal ‖a'₁‖) := by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (hsum.trans (mul_le_mul_of_nonneg_left h2max zero_le)).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    refine (mul_le_mul_of_nonneg_left hk zero_le).trans_eq ?_
    rw [← Real.rpow_mul ht.le, mul_comm θ₁ (-η), neg_mul, mul_left_comm]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · refine ⟨C₁, hC₁, fun v ↦ ?_⟩
    simp only [GroupCouple.kInfMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte]
    refine iSup₂_le fun t (ht : 0 < t) ↦ (hpt ht v).trans ?_
    gcongr; exact le_iSup₂_of_le (t ^ θ₁) (Real.rpow_pos_of_pos ht _) le_rfl
  · set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    refine ⟨C₁ * θ₁ ^ (-p⁻¹), mul_pos hC₁ (Real.rpow_pos_of_pos hθ₁₀ _), fun v ↦ ?_⟩
    simp only [GroupCouple.kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
    simp_rw [one_div]
    let f : ℝ → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v) ^ p
    have hf : Measurable f := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-η))).mul (D.measurable_kInfFunctional v)).pow_const p
    refine ep_rpow_inv_le hp ?_
    have hlint : ∫⁻ t, (ENNReal.ofReal (t ^ (-(η * θ₁))) * C.kInfFunctional t (j v)) ^ p
          ∂TauCeti.multHaar ≤ ∫⁻ t, ENNReal.ofReal (C₁ ^ p) * f (t ^ θ₁) ∂TauCeti.multHaar := by
      refine lintegral_mono_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      calc (ENNReal.ofReal (t ^ (-(η * θ₁))) * C.kInfFunctional t (j v)) ^ p
          ≤ (ENNReal.ofReal C₁ * (ENNReal.ofReal ((t ^ θ₁) ^ (-η)) *
              D.kInfFunctional (t ^ θ₁) v)) ^ p := ENNReal.rpow_le_rpow (hpt ht v) hp.le
        _ = ENNReal.ofReal (C₁ ^ p) * f (t ^ θ₁) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hC₁]
    refine hlint.trans_eq ?_
    have hfm : Measurable (fun t : ℝ ↦ f (t ^ θ₁)) := hf.comp (measurable_id'.pow_const _)
    rw [lintegral_const_mul _ hfm,
      ep_lintegral_comp_rpow hθ₁₀.ne' hf, abs_of_pos hθ₁₀, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 2; rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hθ₁₀.le _), ← Real.rpow_mul hθ₁₀.le,
      neg_mul, inv_mul_cancel₀ hp.ne', Real.rpow_neg hθ₁₀.le, Real.rpow_one]

private lemma ep_zero_snd_kTwo_lt_top {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) {θ₁ η : ℝ}
    (hθ₁₀ : 0 < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {u : C.SumType} (hu : C.kInfMethodENorm (η * θ₁) q u < ∞) {a₀ : A₀} {a₁ : A₁}
    (ha : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kTwoMethodENorm θ₁ q (C.sndToSum a₁) < ∞ := by
  set θ := η * θ₁
  have hθ0 : 0 < θ := mul_pos hη₀ hθ₁₀; have hθ_lt₁ : θ < θ₁ := mul_lt_of_lt_one_left hθ₁₀ hη₁
  have hfin : ∀ {w : C.SumType}, C.kInfMethodENorm θ₁ q w < ∞ → C.kTwoMethodENorm θ₁ q w < ∞ :=
    fun hw ↦ (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ₁ q _).trans_lt (by finiteness)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · have h1 := ep_sndToSum_kInf_top_le C hθ0 hθ_lt₁ hθ₁ one_pos ha
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    exact hfin (h1.trans_lt (by finiteness))
  · set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    have h1 := ep_sndToSum_kInf_rpow_le C hθ0 hθ_lt₁ hθ₁ hq hqtop one_pos ha
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    have hIoi_fin : ∫⁻ t in Ioi (1 : ℝ),
        (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p ∂TauCeti.multHaar < ∞ := by
      refine lt_of_le_of_lt ?_ (ENNReal.rpow_lt_top_of_nonneg hp.le hu.ne)
      simp only [C.kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      refine (setLIntegral_mono_ae' measurableSet_Ioi ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [TauCeti.ae_pos_multHaar] with t _ ht1
      exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (neg_le_neg hθ_lt₁.le))) zero_le) hp.le
    have hpow := h1.trans_lt (by finiteness)
    exact hfin <| by
      by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp] at hpow
      exact lt_irrefl ∞ hpow

private lemma ep_zero_near_opt_lift {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {C : GroupCouple A₀ A₁ V}
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ a₀ : A₀, ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a'₀‖ ≤ m₀ * ‖a₀‖)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ → ∃ a'₁ : A'₁,
      j (D.sndToSum a'₁) = u ∧ ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u)
    {u : C.SumType} (hu : C.kInfMethodENorm (η * θ₁) q u < ∞) {v : D.SumType} (hv : j v = u)
    {s δ : ℝ} (hδ : 0 < δ) :
    ∃ (a₀ : A₀) (a₁ : A₁) (b'₀ : A'₀) (b'₁ : A'₁),
      C.fstToSum a₀ + C.sndToSum a₁ = u ∧ D.fstToSum b'₀ + D.sndToSum b'₁ = v ∧
      max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal s * ENNReal.ofReal ‖a₁‖) <
        C.kInfFunctional s u + ENNReal.ofReal δ ∧
      ‖b'₀‖ ≤ m₀ * ‖a₀‖ ∧
      ENNReal.ofReal ‖b'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q (C.sndToSum a₁) := by
  have hlt : C.kInfFunctional s u < C.kInfFunctional s u + ENNReal.ofReal δ :=
    ENNReal.lt_add_right (C.kInfFunctional_lt_top s u).ne (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [C.kInfFunctional_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨a₀, a₁, ha, hmax⟩ := hlt; rw [← C.kInfFunctional_def] at hmax
  obtain ⟨b'₀, hb'₀_eq, hb'₀_bd⟩ := hlift₀ a₀
  obtain ⟨b'₁, hb'₁_eq, hb'₁_bd⟩ :=
    hlift₁ _ (ep_zero_snd_kTwo_lt_top C hθ₁₀ hθ₁ hη₀ hη₁ hq hu ha)
  exact ⟨a₀, a₁, b'₀, b'₁, ha, hj (by rw [map_add, hb'₀_eq, hb'₁_eq, ha, hv]), hmax, hb'₀_bd,
    hb'₁_bd⟩

private lemma ep_zero_choose_fix {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {C : GroupCouple A₀ A₁ V}
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁)
    (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ a₀ : A₀, ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a'₀‖ ≤ m₀ * ‖a₀‖)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ → ∃ a'₁ : A'₁,
      j (D.sndToSum a'₁) = u ∧ ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u)
    {u : C.SumType} (hu : C.kInfMethodENorm (η * θ₁) q u < ∞) : ∃ v : D.SumType, j v = u := by
  obtain ⟨a₀, a₁, ha⟩ := C.exists_eq_fstToSum_add_sndToSum u
  obtain ⟨b'₀, hb'₀, _⟩ := hlift₀ a₀
  obtain ⟨b'₁, hb'₁, _⟩ := hlift₁ _ (ep_zero_snd_kTwo_lt_top C hθ₁₀ hθ₁ hη₀ hη₁ hq hu ha)
  exact ⟨D.fstToSum b'₀ + D.sndToSum b'₁, by rw [map_add, hb'₀, hb'₁, ha]⟩

/-- Converse `K_∞` lifting bound at the endpoint `ϑ₀ = 0` for `q = ∞` (`\ref{c2.2}`,
`oll2024.tex:419–436`): every finite-norm `u : C.SumType` lifts to `v : D.SumType` with
`j v = u` and `D.kInfMethodENorm η ∞ v ≤ ENNReal.ofReal c * C.kInfMethodENorm (η * θ₁) ∞ u`. -/
theorem ep_zero_converse_top {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {C : GroupCouple A₀ A₁ V}
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ a₀ : A₀, ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a'₀‖ ≤ m₀ * ‖a₀‖)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ ∞ u < ∞ → ∃ a'₁ : A'₁,
      j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ ∞ u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : C.SumType, C.kInfMethodENorm (η * θ₁) ∞ u < ∞ →
      ∃ v : D.SumType, j v = u ∧
        D.kInfMethodENorm η ∞ v ≤ ENNReal.ofReal c * C.kInfMethodENorm (η * θ₁) ∞ u := by
  set θ := η * θ₁; have hθ0 : 0 < θ := mul_pos hη₀ hθ₁₀
  have hθ_lt₁ : θ < θ₁ := mul_lt_of_lt_one_left hθ₁₀ hη₁
  set K := max C.K₀ C.K₁; set M' := max (max m₀ m₁) 1
  have hK : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm₀ : m₀ ≤ M' := (le_max_left m₀ m₁).trans (le_max_left _ 1)
  have hm₁ : m₁ ≤ M' := (le_max_right m₀ m₁).trans (le_max_left _ 1)
  set c_top := M' * Real.sqrt 2 * (4 * K); have hc_top : 0 < c_top := by positivity
  refine ⟨c_top, hc_top, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_eq⟩ := ep_zero_choose_fix j hθ₁₀ hθ₁ hη₀ hη₁ ENNReal.top_ne_zero hlift₀ hlift₁ hu
  refine ⟨v, hv_eq, ?_⟩
  conv_lhs => rw [D.kInfMethodENorm_def]; simp only [↓reduceIte]
  refine iSup₂_le fun r (hr : 0 < r) ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set s := r ^ θ₁⁻¹; have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsr : s ^ θ₁ = r := by
    dsimp [s]; rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ hθ₁₀.ne', Real.rpow_one]
  set ε' := (ε : ℝ) / c_top; have hε' : 0 < ε' := div_pos (NNReal.coe_pos.mpr hε) hc_top
  obtain ⟨a₀, a₁, b'₀, b'₁, ha, hbv, hmax, hb'₀_bd, hb'₁_bd⟩ := ep_zero_near_opt_lift j hj hθ₁₀
    hθ₁ hη₀ hη₁ ENNReal.top_ne_zero hlift₀ hlift₁ hu hv_eq (mul_pos hε' (Real.rpow_pos_of_pos hs θ))
  have hs_c : ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (ε' * s ^ θ) = ENNReal.ofReal ε' := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), mul_comm ε' _, ← mul_assoc,
      ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
  have hK_sup : ENNReal.ofReal (s ^ (-θ)) * C.kInfFunctional s u ≤ C.kInfMethodENorm θ ∞ u := by
    rw [C.kInfMethodENorm_def]; simp only [↓reduceIte]; exact le_iSup₂_of_le s hs le_rfl
  have hmax_bd : max (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖)
        (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ≤
      C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε' :=
    max_le ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hmax.le) zero_le).trans
        (by rw [mul_add, hs_c]; gcongr))
      (by rw [ENNReal.ofReal_mul hs.le]; exact (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans hmax.le) zero_le).trans (by rw [mul_add, hs_c]; gcongr))
  have hK2 : 1 ≤ ENNReal.ofReal (Real.sqrt 2 * (2 * K)) :=
    ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr one_le_two)
      (by linarith [C.one_le_K₀, le_max_left C.K₀ C.K₁]))
  have hb0_bd : ENNReal.ofReal (r ^ (-η)) * ENNReal.ofReal ‖b'₀‖ ≤
      ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) *
        (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε')) := by
    have hrη : r ^ (-η) = s ^ (-θ) := by
      rw [← hsr, ← Real.rpow_mul hs.le]; congr 1; dsimp [θ]; ring
    rw [hrη]
    calc ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖b'₀‖
        ≤ ENNReal.ofReal (s ^ (-θ)) * (ENNReal.ofReal M' * ENNReal.ofReal ‖a₀‖) := by
          gcongr; rw [← ENNReal.ofReal_mul hM'.le]; exact ENNReal.ofReal_le_ofReal
            (hb'₀_bd.trans (mul_le_mul_of_nonneg_right hm₀ (C.quasi₀.norm_nonneg a₀)))
      _ = ENNReal.ofReal M' * (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) := by ring
      _ ≤ ENNReal.ofReal M' * (ENNReal.ofReal (Real.sqrt 2 * (2 * K)) *
            (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε'))) :=
          mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hmax_bd.trans (le_add_self.trans
            (le_mul_of_one_le_left zero_le hK2)))) zero_le
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hM'.le, mul_assoc M']
  have hb1_bd : ENNReal.ofReal (r ^ (-η)) * (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖) ≤
      ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) *
        (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε')) := by
    have hrr : r ^ (-η) * r = s ^ (θ₁ - θ) := by
      rw [← hsr]
      conv_lhs => rhs; rw [← Real.rpow_one (s ^ θ₁)]
      rw [← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
      congr 1; dsimp [θ]; ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hrr]
    calc ENNReal.ofReal (s ^ (θ₁ - θ)) * ENNReal.ofReal ‖b'₁‖
        ≤ ENNReal.ofReal (M' * Real.sqrt 2) *
            (ENNReal.ofReal (s ^ (θ₁ - θ)) * C.kInfMethodENorm θ₁ ∞ (C.sndToSum a₁)) := by
          rw [mul_left_comm (ENNReal.ofReal (M' * _))]
          refine (mul_le_mul_of_nonneg_left (hb'₁_bd.trans (mul_le_mul
            (ENNReal.ofReal_le_ofReal hm₁)
            (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ₁ ∞ _) zero_le zero_le))
            zero_le).trans_eq ?_
          rw [← mul_assoc (ENNReal.ofReal M'), ← ENNReal.ofReal_mul hM'.le]
      _ ≤ ENNReal.ofReal (M' * Real.sqrt 2) * (ENNReal.ofReal (2 * K) *
            (C.kInfMethodENorm θ ∞ u + (C.kInfMethodENorm θ ∞ u + ENNReal.ofReal ε'))) :=
          mul_le_mul_of_nonneg_left ((ep_sndToSum_kInf_top_le C hθ0 hθ_lt₁ hθ₁ hs ha).trans
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmax_bd) zero_le)) zero_le
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hK_le : ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v ≤ ENNReal.ofReal (r ^ (-η)) *
      max (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖) := by
    gcongr; exact D.kInfFunctional_le_of_decomp hbv
  refine ((le_total (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal r * ENNReal.ofReal ‖b'₁‖)).elim
    (fun h ↦ (hK_le.trans_eq (by rw [max_eq_right h])).trans hb1_bd)
    (fun h ↦ (hK_le.trans_eq (by rw [max_eq_left h])).trans hb0_bd)).trans ?_
  have hM2K : ENNReal.ofReal c_top = 2 * ENNReal.ofReal (M' * Real.sqrt 2 * (2 * K)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; dsimp [c_top]; ring
  rw [← add_assoc, ← two_mul (C.kInfMethodENorm θ ∞ u), mul_add, ← mul_assoc _ 2, mul_comm _ 2,
    mul_assoc 2, ← mul_assoc 2, ← hM2K,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ M' * Real.sqrt 2 * (2 * K))]
  gcongr; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show M' * Real.sqrt 2 * (2 * K) * ε' = (ε : ℝ) / 2 by
    dsimp [ε', c_top]; field_simp [hc_top.ne']; ring]
  linarith [NNReal.coe_nonneg ε]

/-- Converse `K_∞` lifting bound at the endpoint `ϑ₀ = 0` for `0 < q < ∞` (`\ref{c2.2}`,
`oll2024.tex:419–436`): every finite-norm `u : C.SumType` lifts to `v : D.SumType` with
`j v = u` and `D.kInfMethodENorm η q v ≤ ENNReal.ofReal c * C.kInfMethodENorm (η * θ₁) q u`. -/
theorem ep_zero_converse_finite {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {C : GroupCouple A₀ A₁ V}
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hqtop : q ≠ ∞) {m₀ m₁ : ℝ}
    (hlift₀ : ∀ a₀ : A₀, ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a'₀‖ ≤ m₀ * ‖a₀‖)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ → ∃ a'₁ : A'₁,
      j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : C.SumType, C.kInfMethodENorm (η * θ₁) q u < ∞ →
      ∃ v : D.SumType, j v = u ∧
        D.kInfMethodENorm η q v ≤ ENNReal.ofReal c * C.kInfMethodENorm (η * θ₁) q u := by
  set θ := η * θ₁; have hθ0 : 0 < θ := mul_pos hη₀ hθ₁₀
  have hθ_lt₁ : θ < θ₁ := mul_lt_of_lt_one_left hθ₁₀ hη₁
  set K := max C.K₀ C.K₁; set M' := max (max m₀ m₁) 1; set p := q.toReal
  have hp : 0 < p := ENNReal.toReal_pos hq hqtop
  have hK : 0 < K := C.K₀_pos.trans_le (le_max_left _ _)
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm₀ : m₀ ≤ M' := (le_max_left m₀ m₁).trans (le_max_left _ 1)
  have hm₁ : m₁ ≤ M' := (le_max_right m₀ m₁).trans (le_max_left _ 1)
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  set c_T := (M' * Real.sqrt 2) ^ p * (2 * K) ^ p
  set c_N0 := (M' * 2) ^ p
  set c_N1 := (M' * Real.sqrt 2) ^ p * ((p * (1 - θ₁))⁻¹ + (2 * K) ^ p * (p * θ₁)⁻¹) * 2 ^ p
  set c_N := c_N0 + c_N1; set c_tot := θ₁ * (c_N + c_T * ((θ₁ - θ) * p)⁻¹)
  have hc_T : 0 < c_T := by positivity
  have hc_N0 : 0 < c_N0 := by positivity
  have hc_N1 : 0 < c_N1 := by positivity
  have hc_N : 0 < c_N := add_pos hc_N0 hc_N1
  have hc_tot : 0 < c_tot := by have := sub_pos.mpr hθ_lt₁; positivity
  refine ⟨c_tot ^ p⁻¹, Real.rpow_pos_of_pos hc_tot _, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_eq⟩ := ep_zero_choose_fix j hθ₁₀ hθ₁ hη₀ hη₁ hq hlift₀ hlift₁ hu
  refine ⟨v, hv_eq, ?_⟩
  have hpow_tot : ENNReal.ofReal θ₁⁻¹ * D.kInfMethodENorm η q v ^ p ≤
      ENNReal.ofReal (θ₁⁻¹ * c_tot) * C.kInfMethodENorm θ q u ^ p := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set α := ((ε : ℝ) * p / (2 * c_N)) ^ p⁻¹
    have hα : 0 < α := Real.rpow_pos_of_pos (div_pos (mul_pos (NNReal.coe_pos.mpr hε) hp)
      (mul_pos two_pos hc_N)) _
    let ψ : ℝ → ℝ := fun s ↦ if s ≤ 1 then s else s⁻¹
    let B : ℝ → ℝ≥0∞ := fun s ↦ (ENNReal.ofReal (s ^ (-θ)) * C.kInfFunctional s u) ^ p
    let Dd : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (α * ψ s) ^ p
    let g₁ : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-θ₁)) * C.kInfFunctional t u) ^ p
    let T₂ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) * ∫⁻ t in Ioi s, g₁ t
      ∂TauCeti.multHaar
    have hg₁ : Measurable g₁ := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ₁))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hBm : Measurable B := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ))).mul (C.measurable_kInfFunctional u)).pow_const p
    have hDm : Measurable Dd := (ENNReal.measurable_ofReal.comp
      ((Measurable.ite measurableSet_Iic measurable_id measurable_inv).const_mul α)).pow_const p
    have hTm : Measurable T₂ := (ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const _)).mul (by
        have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have heq : (fun s : ℝ ↦ ∫⁻ t in Ioi s, g₁ t ∂TauCeti.multHaar) = fun s ↦
            ∫⁻ t, ({p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ g₁ p.2)) (s, t)
              ∂TauCeti.multHaar := by
          ext s; rw [← lintegral_indicator measurableSet_Ioi]; rfl
        rw [heq]; exact ((hg₁.comp measurable_snd).indicator hS).lintegral_prod_right')
    have hpt : ∀ s : ℝ, 0 < s →
        (ENNReal.ofReal ((s ^ θ₁) ^ (-η)) * D.kInfFunctional (s ^ θ₁) v) ^ p ≤
          ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s + ENNReal.ofReal c_T * T₂ s := by
      intro s hs; have hψ : 0 < ψ s := by dsimp [ψ]; split_ifs <;> positivity
      obtain ⟨a₀, a₁, b'₀, b'₁, ha, hbv, hmax, hb'₀_bd, hb'₁_bd⟩ := ep_zero_near_opt_lift j hj
        hθ₁₀ hθ₁ hη₀ hη₁ hq hlift₀ hlift₁ hu hv_eq
        (mul_pos (mul_pos hα (Real.rpow_pos_of_pos hs θ)) hψ)
      have hBD : ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (α * s ^ θ * ψ s) =
          ENNReal.ofReal (α * ψ s) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]; congr 1
        calc s ^ (-θ) * (α * s ^ θ * ψ s) = α * ((s ^ (-θ) * s ^ θ) * ψ s) := by ring
          _ = α * ψ s := by rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
      have hN₀ : (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p ≤
          ENNReal.ofReal (2 ^ p) * (B s + Dd s) :=
        (ENNReal.rpow_le_rpow ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hmax.le)
          zero_le).trans_eq (by rw [mul_add, hBD])) hp.le).trans (ep_add_rpow_le hp.le)
      have hN₁ : (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal (s * ‖a₁‖)) ^ p ≤
          ENNReal.ofReal (2 ^ p) * (B s + Dd s) := by
        refine (ENNReal.rpow_le_rpow ?_ hp.le).trans (ep_add_rpow_le hp.le)
        rw [ENNReal.ofReal_mul hs.le, ← hBD, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmax.le) zero_le
      have hb0_pow : (ENNReal.ofReal ((s ^ θ₁) ^ (-η)) * ENNReal.ofReal ‖b'₀‖) ^ p ≤
          ENNReal.ofReal c_N0 * (B s + Dd s) := by
        rw [← Real.rpow_mul hs.le, mul_comm θ₁ (-η), neg_mul]
        calc (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖b'₀‖) ^ p
            ≤ ENNReal.ofReal (M' ^ p) * (ENNReal.ofReal (s ^ (-θ)) * ENNReal.ofReal ‖a₀‖) ^ p := by
              rw [← ENNReal.ofReal_rpow_of_pos hM', ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
              refine ENNReal.rpow_le_rpow ?_ hp.le
              rw [mul_left_comm (ENNReal.ofReal M'), ← ENNReal.ofReal_mul hM'.le]
              gcongr; exact hb'₀_bd.trans (mul_le_mul_of_nonneg_right hm₀ (C.quasi₀.norm_nonneg a₀))
          _ ≤ ENNReal.ofReal (M' ^ p) * (ENNReal.ofReal (2 ^ p) * (B s + Dd s)) := by gcongr
          _ = ENNReal.ofReal c_N0 * (B s + Dd s) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← Real.mul_rpow hM'.le zero_le_two]
      have hb1_pow : (ENNReal.ofReal ((s ^ θ₁) ^ (-η)) *
            (ENNReal.ofReal (s ^ θ₁) * ENNReal.ofReal ‖b'₁‖)) ^ p ≤
          ENNReal.ofReal c_T * T₂ s + ENNReal.ofReal c_N1 * (B s + Dd s) := by
        have hs_pow : (s ^ θ₁) ^ (-η) * s ^ θ₁ = s ^ (θ₁ - θ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (s ^ θ₁)]
          rw [← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
          congr 1; dsimp [θ]; ring
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hs.le _) _),
          hs_pow]
        have hstep : (ENNReal.ofReal (s ^ (θ₁ - θ)) * ENNReal.ofReal ‖b'₁‖) ^ p ≤
            ENNReal.ofReal ((M' * Real.sqrt 2) ^ p) * (ENNReal.ofReal (s ^ ((θ₁ - θ) * p)) *
              C.kInfMethodENorm θ₁ q (C.sndToSum a₁) ^ p) := by
          have h0 : ENNReal.ofReal (s ^ (θ₁ - θ)) * ENNReal.ofReal ‖b'₁‖ ≤
              ENNReal.ofReal (M' * Real.sqrt 2) *
                (ENNReal.ofReal (s ^ (θ₁ - θ)) * C.kInfMethodENorm θ₁ q (C.sndToSum a₁)) := by
            rw [mul_left_comm (ENNReal.ofReal (M' * _))]
            refine (mul_le_mul_of_nonneg_left (hb'₁_bd.trans (mul_le_mul
              (ENNReal.ofReal_le_ofReal hm₁)
              (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ₁ q _) zero_le zero_le))
              zero_le).trans_eq ?_
            rw [← mul_assoc (ENNReal.ofReal M'), ← ENNReal.ofReal_mul hM'.le]
          refine (ENNReal.rpow_le_rpow h0 hp.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _),
            ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hs.le]
        have hrhs := (ep_sndToSum_kInf_rpow_le C hθ0 hθ_lt₁ hθ₁ hq hqtop hs ha).trans
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN₁ zero_le))
            (mul_le_mul_of_nonneg_left hN₀ zero_le))
        refine (hstep.trans (mul_le_mul_of_nonneg_left hrhs zero_le)).trans_eq ?_
        rw [mul_add, mul_add, ← mul_assoc _ _ (T₂ s), ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc (ENNReal.ofReal ((M' * _) ^ p)), ← mul_assoc (ENNReal.ofReal ((M' * _) ^ p)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc _ (ENNReal.ofReal (2 ^ p)), ← mul_assoc _ (ENNReal.ofReal (2 ^ p)),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          add_assoc (ENNReal.ofReal _ * T₂ s), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3; ring
      have hK_bd : ENNReal.ofReal ((s ^ θ₁) ^ (-η)) * D.kInfFunctional (s ^ θ₁) v ≤
          ENNReal.ofReal ((s ^ θ₁) ^ (-η)) *
            max (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal (s ^ θ₁) * ENNReal.ofReal ‖b'₁‖) := by
        gcongr; exact D.kInfFunctional_le_of_decomp hbv
      have hc0N : ENNReal.ofReal c_N0 ≤ ENNReal.ofReal c_N :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hc_N1.le)
      have hc1N : ENNReal.ofReal c_N1 ≤ ENNReal.ofReal c_N :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hc_N0.le)
      rcases le_total (ENNReal.ofReal ‖b'₀‖) (ENNReal.ofReal (s ^ θ₁) * ENNReal.ofReal ‖b'₁‖)
        with hle | hge
      · calc (ENNReal.ofReal ((s ^ θ₁) ^ (-η)) * D.kInfFunctional (s ^ θ₁) v) ^ p
            ≤ _ := (ENNReal.rpow_le_rpow (hK_bd.trans_eq (by rw [max_eq_right hle])) hp.le).trans
              hb1_pow
          _ ≤ ENNReal.ofReal c_T * T₂ s + ENNReal.ofReal c_N * (B s + Dd s) := by gcongr
          _ = _ := by rw [mul_add]; ring
      · calc (ENNReal.ofReal ((s ^ θ₁) ^ (-η)) * D.kInfFunctional (s ^ θ₁) v) ^ p
            ≤ _ := (ENNReal.rpow_le_rpow (hK_bd.trans_eq (by rw [max_eq_left hge])) hp.le).trans
              hb0_pow
          _ ≤ ENNReal.ofReal c_N * (B s + Dd s) + ENNReal.ofReal c_T * T₂ s :=
              le_self_add.trans' (by gcongr)
          _ = _ := by rw [mul_add]
    let f : ℝ → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (r ^ (-η)) * D.kInfFunctional r v) ^ p
    have hf : Measurable f := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-η))).mul (D.measurable_kInfFunctional v)).pow_const p
    have hB_int : ∫⁻ s, B s ∂TauCeti.multHaar = C.kInfMethodENorm θ q u ^ p := by
      simp only [B, C.kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hDd_int : ENNReal.ofReal c_N * ∫⁻ s, Dd s ∂TauCeti.multHaar = ε := by
      rw [show ∫⁻ s, Dd s ∂TauCeti.multHaar = ENNReal.ofReal (2 * α ^ p * p⁻¹) from
        ep_lintegral_psi_rpow hα hp, ← ENNReal.ofReal_mul hc_N.le, ← ENNReal.ofReal_coe_nnreal]
      congr 1; rw [show α ^ p = (ε : ℝ) * p / (2 * c_N) by
        dsimp [α]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one]]
      field_simp [hp.ne', hc_N.ne']
    have hT₂_int : ∫⁻ s, T₂ s ∂TauCeti.multHaar =
        ENNReal.ofReal ((θ₁ - θ) * p)⁻¹ * C.kInfMethodENorm θ q u ^ p := by
      rw [ep_tonelli_Ioi (mul_pos (sub_pos.mpr hθ_lt₁) hp) hg₁, ← hB_int]; congr 1
      refine lintegral_congr_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      dsimp [g₁, B]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, ← mul_assoc, ep_ofReal_rpow_mul_eq ht,
        show (θ₁ - θ) * p + -θ₁ * p = -θ * p by ring]
    have hmono := lintegral_mono_ae (by
      filter_upwards [TauCeti.ae_pos_multHaar] with s hs; exact hpt s hs)
    rw [ep_lintegral_comp_rpow hθ₁₀.ne' hf, abs_of_pos hθ₁₀,
      show ∫⁻ r, f r ∂TauCeti.multHaar = D.kInfMethodENorm η q v ^ p by
        simp only [f, D.kInfMethodENorm_def, hq, hqtop, ↓reduceIte]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one],
      lintegral_add_left (f := fun s ↦ ENNReal.ofReal c_N * B s + ENNReal.ofReal c_N * Dd s)
        ((hBm.const_mul _).add (hDm.const_mul _)) (fun s ↦ ENNReal.ofReal c_T * T₂ s),
      lintegral_add_left (f := fun s ↦ ENNReal.ofReal c_N * B s) (hBm.const_mul _)
        (fun s ↦ ENNReal.ofReal c_N * Dd s),
      lintegral_const_mul _ hBm, lintegral_const_mul _ hDm, lintegral_const_mul _ hTm,
      hB_int, hDd_int, hT₂_int] at hmono
    refine hmono.trans_eq ?_
    rw [← mul_assoc (ENNReal.ofReal c_T), ← ENNReal.ofReal_mul hc_T.le,
      show θ₁⁻¹ * c_tot = c_N + c_T * ((θ₁ - θ) * p)⁻¹ by dsimp [c_tot]; field_simp [hθ₁₀.ne'],
      ENNReal.ofReal_add hc_N.le (by positivity)]
    ring
  have hmul := mul_le_mul_of_nonneg_left hpow_tot zero_le (a := ENNReal.ofReal θ₁)
  have hc_eq : ENNReal.ofReal (c_tot ^ p⁻¹) ^ p = ENNReal.ofReal c_tot := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc_tot p⁻¹), ← Real.rpow_mul hc_tot.le,
      inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hθ₁₀.le, ← ENNReal.ofReal_mul hθ₁₀.le,
    mul_inv_cancel₀ hθ₁₀.ne', ENNReal.ofReal_one, one_mul,
    show θ₁ * (θ₁⁻¹ * c_tot) = c_tot by field_simp [hθ₁₀.ne'], ← hc_eq] at hmul
  have hres := ep_rpow_inv_le hp hmul
  simp_rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at hres
  exact hres

private lemma ep_norm_equiv_of_kTwoMethodENorm {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀]
    [Norm A₀] [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] (C : GroupCouple A₀ A₁ V)
    (D : GroupCouple A'₀ A'₁ W) (j : D.SumType →+ C.SumType) {θ η : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hη0 : 0 < η) (hη1 : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hk₁ : ∀ v : D.SumType,
      C.kTwoMethodENorm θ q (j v) ≤ ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v)
    (hk₂ : ∀ v : D.SumType,
      D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂ * C.kTwoMethodENorm θ q (j v)) :
    (∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
      (∀ v : D.SumType,
        C.kTwoMethodENorm θ q (j v) ≤ ENNReal.ofReal c₁' * D.kTwoMethodENorm η q v) ∧
      (∀ v : D.SumType,
        D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂' * C.kTwoMethodENorm θ q (j v)) ∧
      (∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace θ q),
        y.toSum = j x.toSum → ‖y‖ ≤ c₁' * ‖x‖ ∧ ‖x‖ ≤ c₂' * ‖y‖)) ∧
    (∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
      (∀ v : D.SumType,
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ ≤
          ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η) ∧
      (∀ v : D.SumType,
        D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
          ENNReal.ofReal k₂ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ) ∧
      (∀ (x : D.ApproxScaleSpace (sOfTheta η) (tauOfThetaQ η q))
          (y : C.ApproxScaleSpace (sOfTheta θ) (tauOfThetaQ θ q)),
        y.toSum = j x.toSum → ‖y‖ ^ θ ≤ k₁ * ‖x‖ ^ η ∧ ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ θ)) := by
  have hk_space : ∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace θ q),
      y.toSum = j x.toSum → ‖y‖ ≤ c₁ * ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖y‖ := by
    intro x y hxy
    have hx0 : 0 ≤ ‖x‖ := GroupCouple.KTwoSpace.norm_def x ▸ ENNReal.toReal_nonneg
    have hy0 : 0 ≤ ‖y‖ := GroupCouple.KTwoSpace.norm_def y ▸ ENNReal.toReal_nonneg
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₁.le hx0), ENNReal.ofReal_mul hc₁.le,
        GroupCouple.KTwoSpace.ofReal_norm, GroupCouple.KTwoSpace.ofReal_norm, hxy]
      exact hk₁ x.toSum
    · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂.le hy0), ENNReal.ofReal_mul hc₂.le,
        GroupCouple.KTwoSpace.ofReal_norm, GroupCouple.KTwoSpace.ofReal_norm, hxy]
      exact hk₂ x.toSum
  set aθ : ℝ := if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹
  set aη : ℝ := if q = ∞ then (1 : ℝ) else η ^ q.toReal⁻¹
  set bθ : ℝ := Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else θ ^ (-q.toReal⁻¹))
  set bη : ℝ := Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else η ^ (-q.toReal⁻¹))
  have haθ : 0 < aθ := by dsimp [aθ]; split_ifs <;> positivity
  have haη : 0 < aη := by dsimp [aη]; split_ifs <;> positivity
  have hbθ : 0 < bθ := by dsimp [bθ]; split_ifs <;> positivity
  have hbη : 0 < bη := by dsimp [bη]; split_ifs <;> positivity
  set k₁ : ℝ := aθ * c₁ * bη
  set k₂ : ℝ := aη * c₂ * bθ
  have hk₁pos : 0 < k₁ := by positivity
  have hk₂pos : 0 < k₂ := by positivity
  have ha_bd₁ : ∀ v : D.SumType,
      C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ ≤
        ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η := by
    intro v
    rw [sOfTheta_apply, tauOfThetaQ_apply, sOfTheta_apply, tauOfThetaQ_apply]
    refine (C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq (j v)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hk₁ v) zero_le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (D.kTwoMethodENorm_rpow_le_approxScaleENorm hη0 hη1 hq v) zero_le) zero_le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul haθ.le,
      ← ENNReal.ofReal_mul (mul_nonneg haθ.le hc₁.le)]
  have ha_bd₂ : ∀ v : D.SumType,
      D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
        ENNReal.ofReal k₂ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ := by
    intro v
    rw [sOfTheta_apply, tauOfThetaQ_apply, sOfTheta_apply, tauOfThetaQ_apply]
    refine (D.approxScaleENorm_rpow_le_kTwoMethodENorm hη0 hη1 hq v).trans ?_
    refine (mul_le_mul_of_nonneg_left (hk₂ v) zero_le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (C.kTwoMethodENorm_rpow_le_approxScaleENorm hθ0 hθ1 hq (j v)) zero_le) zero_le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul haη.le,
      ← ENNReal.ofReal_mul (mul_nonneg haη.le hc₂.le)]
  have ha_space : ∀ (x : D.ApproxScaleSpace (sOfTheta η) (tauOfThetaQ η q))
      (y : C.ApproxScaleSpace (sOfTheta θ) (tauOfThetaQ θ q)),
      y.toSum = j x.toSum → ‖y‖ ^ θ ≤ k₁ * ‖x‖ ^ η ∧ ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ θ := by
    intro x y hxy
    have hx0 : 0 ≤ ‖x‖ := GroupCouple.ApproxScaleSpace.norm_def x ▸ ENNReal.toReal_nonneg
    have hy0 : 0 ≤ ‖y‖ := GroupCouple.ApproxScaleSpace.norm_def y ▸ ENNReal.toReal_nonneg
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk₁pos.le (Real.rpow_nonneg hx0 η)),
        ENNReal.ofReal_mul hk₁pos.le, ← ENNReal.ofReal_rpow_of_nonneg hy0 hθ0.le,
        ← ENNReal.ofReal_rpow_of_nonneg hx0 hη0.le, GroupCouple.ApproxScaleSpace.ofReal_norm,
        GroupCouple.ApproxScaleSpace.ofReal_norm, hxy]
      exact ha_bd₁ x.toSum
    · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk₂pos.le (Real.rpow_nonneg hy0 θ)),
        ENNReal.ofReal_mul hk₂pos.le, ← ENNReal.ofReal_rpow_of_nonneg hx0 hη0.le,
        ← ENNReal.ofReal_rpow_of_nonneg hy0 hθ0.le, GroupCouple.ApproxScaleSpace.ofReal_norm,
        GroupCouple.ApproxScaleSpace.ofReal_norm, hxy]
      exact ha_bd₂ x.toSum
  exact ⟨⟨c₁, c₂, hc₁, hc₂, hk₁, hk₂, hk_space⟩,
    ⟨k₁, k₂, hk₁pos, hk₂pos, ha_bd₁, ha_bd₂, ha_space⟩⟩

/-- Group reiteration endpoint `ϑ₀ = 0` (`\ref{c2.2}`, `oll2024.tex:419–436`): valid across all
`0 < q ≤ ∞` when `A'₀` is norm-equivalent to `A₀`, with explicit `KTwoSpace` and
`ApproxScaleSpace` quasinorm equivalence constants. -/
theorem reiteration_theta_q_zero_endpoint {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] (C : GroupCouple A₀ A₁ V)
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₁ η : ℝ} (hθ₁₀ : 0 < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀, ∃ a₀ : A₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a₀‖ ≤ M₀ * ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖)
    {m₀ m₁ : ℝ} (_hm₀ : 0 ≤ m₀) (_hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ a₀ : A₀, ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = C.fstToSum a₀ ∧ ‖a'₀‖ ≤ m₀ * ‖a₀‖)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ → ∃ a'₁ : A'₁,
      j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
        C.approxScaleSubgroup (sOfTheta (η * θ₁)) (tauOfThetaQ (η * θ₁) q) ∧
      (D.kTwoSubgroup η q).map j = C.kTwoSubgroup (η * θ₁) q ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ v : D.SumType,
          C.kTwoMethodENorm (η * θ₁) q (j v) ≤ ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v) ∧
        (∀ v : D.SumType,
          D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂ * C.kTwoMethodENorm (η * θ₁) q (j v)) ∧
        (∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace (η * θ₁) q),
          y.toSum = j x.toSum → ‖y‖ ≤ c₁ * ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖y‖)) ∧
      (∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
        (∀ v : D.SumType,
          C.approxScaleENorm (sOfTheta (η * θ₁)) (tauOfThetaQ (η * θ₁) q) (j v) ^ (η * θ₁) ≤
            ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η) ∧
        (∀ v : D.SumType,
          D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
            ENNReal.ofReal k₂ *
              C.approxScaleENorm (sOfTheta (η * θ₁)) (tauOfThetaQ (η * θ₁) q) (j v) ^ (η * θ₁)) ∧
        (∀ (x : D.ApproxScaleSpace (sOfTheta η) (tauOfThetaQ η q))
            (y : C.ApproxScaleSpace (sOfTheta (η * θ₁)) (tauOfThetaQ (η * θ₁) q)),
          y.toSum = j x.toSum →
            ‖y‖ ^ (η * θ₁) ≤ k₁ * ‖x‖ ^ η ∧ ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ (η * θ₁))) := by
  have hθ0 : 0 < η * θ₁ := mul_pos hη₀ hθ₁₀
  have hθ1 : η * θ₁ < 1 := (mul_lt_of_lt_one_left hθ₁₀ hη₁).trans hθ₁
  obtain ⟨c₁, hc₁pos, hc₁⟩ := ep_zero_direct j hθ₁₀ hq hM₀ hM₁ hsub₀ hsub₁
  have hconv : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ u : C.SumType, C.kInfMethodENorm (η * θ₁) q u < ∞ →
      ∃ v : D.SumType, j v = u ∧
        D.kInfMethodENorm η q v ≤ ENNReal.ofReal c₂ * C.kInfMethodENorm (η * θ₁) q u := by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · exact ep_zero_converse_top j hj hθ₁₀ hθ₁ hη₀ hη₁ hlift₀ hlift₁
    · exact ep_zero_converse_finite j hj hθ₁₀ hθ₁ hη₀ hη₁ hq hqtop hlift₀ hlift₁
  obtain ⟨c₂, hc₂pos, hc₂⟩ := hconv
  set c₁' : ℝ := Real.sqrt 2 * c₁
  set c₂' : ℝ := Real.sqrt 2 * c₂
  have hc₁'pos : 0 < c₁' := by positivity
  have hc₂'pos : 0 < c₂' := by positivity
  have hk₁ : ∀ v : D.SumType,
      C.kTwoMethodENorm (η * θ₁) q (j v) ≤ ENNReal.ofReal c₁' * D.kTwoMethodENorm η q v := by
    intro v
    refine (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm (η * θ₁) q (j v)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hc₁ v) zero_le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (D.kInfMethodENorm_le_kTwoMethodENorm η q v) zero_le) zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  have hk₂ : ∀ v : D.SumType,
      D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂' * C.kTwoMethodENorm (η * θ₁) q (j v) := by
    intro v
    rcases eq_or_ne (C.kTwoMethodENorm (η * θ₁) q (j v)) ∞ with htop | hne
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₂'pos).ne']
      exact le_top
    · have hfin : C.kTwoMethodENorm (η * θ₁) q (j v) < ∞ := lt_top_iff_ne_top.mpr hne
      have hIfin : C.kInfMethodENorm (η * θ₁) q (j v) < ∞ :=
        (C.kInfMethodENorm_le_kTwoMethodENorm (η * θ₁) q (j v)).trans_lt hfin
      obtain ⟨v', hv'eq, hv'bd⟩ := hc₂ (j v) hIfin
      rw [hj hv'eq] at hv'bd
      refine (D.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm η q v).trans ?_
      refine (mul_le_mul_of_nonneg_left hv'bd zero_le).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (C.kInfMethodENorm_le_kTwoMethodENorm (η * θ₁) q (j v)) zero_le) zero_le).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  have hk2 : (D.kTwoSubgroup η q).map j = C.kTwoSubgroup (η * θ₁) q := by
    ext u; simp only [AddSubgroup.mem_map, GroupCouple.mem_kTwoSubgroup_iff]; constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hk₁ v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)
    · intro hu
      have huI := (C.kInfMethodENorm_le_kTwoMethodENorm (η * θ₁) q u).trans_lt hu
      obtain ⟨v, hv_eq, hv_bd⟩ := hc₂ u huI
      exact ⟨v, (D.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm η q v).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hv_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top huI))), hv_eq⟩
  have happrox : (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
      C.approxScaleSubgroup (sOfTheta (η * θ₁)) (tauOfThetaQ (η * θ₁) q) := by
    have hD := D.approxScaleSubgroup_eq_kTwoSubgroup hη₀ hη₁ hq
    have hC := C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq
    rw [← sOfTheta_apply, ← tauOfThetaQ_apply] at hD hC
    rw [hD, hC, hk2]
  exact ⟨happrox, hk2, ep_norm_equiv_of_kTwoMethodENorm C D j hθ0 hθ1 hη₀ hη₁ hq hc₁'pos hc₂'pos
    hk₁ hk₂⟩

private def swapCouple {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
    [AddCommGroup V] (C : GroupCouple A₀ A₁ V) : GroupCouple A₁ A₀ V where
  embed₀ := C.embed₁
  embed₁ := C.embed₀
  embed₀_injective := C.embed₁_injective
  embed₁_injective := C.embed₀_injective
  K₀ := C.K₁
  K₁ := C.K₀
  quasi₀ := C.quasi₁
  quasi₁ := C.quasi₀

private def swapSumEquiv {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
    [AddCommGroup V] (C : GroupCouple A₀ A₁ V) : C.SumType ≃+ (swapCouple C).SumType where
  toFun u := ⟨u.1, (swapCouple C).mem_sumSubgroup_iff.mpr
    (let ⟨a₀, a₁, h⟩ := C.mem_sumSubgroup_iff.mp u.2; ⟨a₁, a₀, (add_comm _ _).trans h⟩)⟩
  invFun w := ⟨w.1, C.mem_sumSubgroup_iff.mpr
    (let ⟨a₁, a₀, h⟩ := (swapCouple C).mem_sumSubgroup_iff.mp w.2
     ⟨a₀, a₁, (add_comm _ _).trans h⟩)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private lemma swapSumEquiv_fstToSum {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁]
    [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (a₀ : A₀) :
    swapSumEquiv C (C.fstToSum a₀) = (swapCouple C).sndToSum a₀ := by
  ext1; dsimp [swapSumEquiv]; rw [C.coe_fstToSum, (swapCouple C).coe_sndToSum]; rfl

private lemma swapSumEquiv_sndToSum {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁]
    [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (a₁ : A₁) :
    swapSumEquiv C (C.sndToSum a₁) = (swapCouple C).fstToSum a₁ := by
  ext1; dsimp [swapSumEquiv]; rw [C.coe_sndToSum, (swapCouple C).coe_fstToSum]; rfl

private lemma swapSumEquiv_symm_fstToSum {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (a₁ : A₁) :
    (swapSumEquiv C).symm ((swapCouple C).fstToSum a₁) = C.sndToSum a₁ :=
  (swapSumEquiv C).symm_apply_eq.mpr (swapSumEquiv_sndToSum C a₁).symm

private lemma swapSumEquiv_symm_sndToSum {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (a₀ : A₀) :
    (swapSumEquiv C).symm ((swapCouple C).sndToSum a₀) = C.fstToSum a₀ :=
  (swapSumEquiv C).symm_apply_eq.mpr (swapSumEquiv_fstToSum C a₀).symm

private lemma swapCouple_kTwoMethodENorm {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] (C : GroupCouple A₀ A₁ V) (θ : ℝ) (q : ℝ≥0∞)
    (u : C.SumType) :
    (swapCouple C).kTwoMethodENorm (1 - θ) q (swapSumEquiv C u) = C.kTwoMethodENorm θ q u := by
  have hk2_pt : ∀ {t : ℝ}, 0 < t →
      (swapCouple C).kTwoFunctional t (swapSumEquiv C u) =
        ENNReal.ofReal t * C.kTwoFunctional t⁻¹ u := by
    intro t ht
    have hsqrt : ∀ a₀ : A₀, ∀ a₁ : A₁,
        Real.sqrt (‖a₁‖ ^ 2 + (t * ‖a₀‖) ^ 2) =
          t * Real.sqrt (‖a₀‖ ^ 2 + (t⁻¹ * ‖a₁‖) ^ 2) := by
      intro a₀ a₁
      have hsq : ‖a₁‖ ^ 2 + (t * ‖a₀‖) ^ 2 = t ^ 2 * (‖a₀‖ ^ 2 + (t⁻¹ * ‖a₁‖) ^ 2) := by
        field_simp [ht.ne']; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    refine le_antisymm ?_ ?_
    · rw [C.kTwoFunctional_of_nonneg (inv_pos.mpr ht).le]
      refine ep_le_mul_iInf_decomp (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
        fun a₀ a₁ h ↦ ?_
      have h' : (swapCouple C).fstToSum a₁ + (swapCouple C).sndToSum a₀ = swapSumEquiv C u := by
        rw [← swapSumEquiv_sndToSum, ← swapSumEquiv_fstToSum, add_comm, ← map_add, h]
      refine ((swapCouple C).kTwoFunctional_le_of_decomp h').trans_eq ?_
      rw [max_eq_left ht.le, hsqrt a₀ a₁, ENNReal.ofReal_mul ht.le]
    · rw [(swapCouple C).kTwoFunctional_of_nonneg ht.le]
      refine le_iInf fun a₁ ↦ le_iInf fun a₀ ↦ le_iInf fun h ↦ ?_
      have h' : C.fstToSum a₀ + C.sndToSum a₁ = u :=
        (swapSumEquiv C).injective (by
          rw [map_add, swapSumEquiv_fstToSum, swapSumEquiv_sndToSum, add_comm, h])
      refine (mul_le_mul_of_nonneg_left (C.kTwoFunctional_le_of_decomp h') zero_le).trans_eq ?_
      rw [max_eq_left (inv_pos.mpr ht).le, ← ENNReal.ofReal_mul ht.le, ← hsqrt a₀ a₁]
  have hwt : ∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal (t ^ (-(1 - θ))) * (swapCouple C).kTwoFunctional t (swapSumEquiv C u) =
        ENNReal.ofReal ((t⁻¹) ^ (-θ)) * C.kTwoFunctional t⁻¹ u := by
    intro t ht
    rw [hk2_pt ht, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    conv_lhs => congr; congr; rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 3; ring
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [GroupCouple.kTwoMethodENorm_def]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [GroupCouple.kTwoMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte]
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup₂_le fun r hr ↦ ?_)
    · rw [hwt ht]; exact le_iSup₂_of_le t⁻¹ (inv_pos.mpr ht) le_rfl
    · rw [← inv_inv r, ← hwt (inv_pos.mpr hr)]
      exact le_iSup₂_of_le r⁻¹ (inv_pos.mpr hr) le_rfl
  · simp only [GroupCouple.kTwoMethodENorm_def, hq0, hqtop, ↓reduceIte]
    congr 1
    let F : ℝ → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (r ^ (-θ)) * C.kTwoFunctional r u) ^ q.toReal
    have hFm : Measurable F := ((ENNReal.measurable_ofReal.comp
      (measurable_id'.pow_const (-θ))).mul (C.measurable_kTwoFunctional u)).pow_const q.toReal
    have hae : (fun t : ℝ ↦ (ENNReal.ofReal (t ^ (-(1 - θ))) *
          (swapCouple C).kTwoFunctional t (swapSumEquiv C u)) ^ q.toReal) =ᵐ[TauCeti.multHaar]
        fun t ↦ F t⁻¹ := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      change _ = (ENNReal.ofReal ((t⁻¹) ^ (-θ)) * C.kTwoFunctional t⁻¹ u) ^ q.toReal
      rw [hwt ht]
    rw [lintegral_congr_ae hae, ← lintegral_map hFm measurable_inv, TauCeti.map_multHaar_inv]

/-- Group reiteration endpoint `ϑ₁ = 1` (`\ref{c2.2}`, `oll2024.tex:419–436`): valid across all
`0 < q ≤ ∞` when `A'₁` is norm-equivalent to `A₁`, with explicit `KTwoSpace` and
`ApproxScaleSpace` quasinorm equivalence constants. -/
theorem reiteration_theta_q_one_endpoint {A₀ A₁ V A'₀ A'₁ W : Type*} [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] (C : GroupCouple A₀ A₁ V)
    {D : GroupCouple A'₀ A'₁ W} (j : D.SumType →+ C.SumType) (hj : Function.Injective j)
    {θ₀ η : ℝ} (hθ₀₀ : 0 < θ₀) (hθ₀₁ : θ₀ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁, ∃ a₁ : A₁, j (D.sndToSum a'₁) = C.sndToSum a₁ ∧ ‖a₁‖ ≤ M₁ * ‖a'₁‖)
    {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ → ∃ a'₀ : A'₀,
      j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ a₁ : A₁, ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = C.sndToSum a₁ ∧ ‖a'₁‖ ≤ m₁ * ‖a₁‖) :
    (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
        C.approxScaleSubgroup (sOfTheta ((1 - η) * θ₀ + η)) (tauOfThetaQ ((1 - η) * θ₀ + η) q) ∧
      (D.kTwoSubgroup η q).map j = C.kTwoSubgroup ((1 - η) * θ₀ + η) q ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ v : D.SumType, C.kTwoMethodENorm ((1 - η) * θ₀ + η) q (j v) ≤
          ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v) ∧
        (∀ v : D.SumType, D.kTwoMethodENorm η q v ≤
          ENNReal.ofReal c₂ * C.kTwoMethodENorm ((1 - η) * θ₀ + η) q (j v)) ∧
        (∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace ((1 - η) * θ₀ + η) q),
          y.toSum = j x.toSum → ‖y‖ ≤ c₁ * ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖y‖)) ∧
      (∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
        (∀ v : D.SumType,
          C.approxScaleENorm (sOfTheta ((1 - η) * θ₀ + η)) (tauOfThetaQ ((1 - η) * θ₀ + η) q)
              (j v) ^ ((1 - η) * θ₀ + η) ≤
            ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η) ∧
        (∀ v : D.SumType,
          D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
            ENNReal.ofReal k₂ *
              C.approxScaleENorm (sOfTheta ((1 - η) * θ₀ + η))
                (tauOfThetaQ ((1 - η) * θ₀ + η) q) (j v) ^ ((1 - η) * θ₀ + η)) ∧
        (∀ (x : D.ApproxScaleSpace (sOfTheta η) (tauOfThetaQ η q))
            (y : C.ApproxScaleSpace (sOfTheta ((1 - η) * θ₀ + η))
              (tauOfThetaQ ((1 - η) * θ₀ + η) q)),
          y.toSum = j x.toSum →
            ‖y‖ ^ ((1 - η) * θ₀ + η) ≤ k₁ * ‖x‖ ^ η ∧
              ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ ((1 - η) * θ₀ + η))) := by
  let j' : (swapCouple D).SumType →+ (swapCouple C).SumType :=
    (swapSumEquiv C).toAddMonoidHom.comp (j.comp (swapSumEquiv D).symm.toAddMonoidHom)
  have hj' : Function.Injective j' :=
    (swapSumEquiv C).injective.comp (hj.comp (swapSumEquiv D).symm.injective)
  have hj'_fst : ∀ a'₁ : A'₁, j' ((swapCouple D).fstToSum a'₁) =
      swapSumEquiv C (j (D.sndToSum a'₁)) := fun a'₁ ↦ by
    dsimp [j']; rw [swapSumEquiv_symm_fstToSum]
  have hj'_snd : ∀ a'₀ : A'₀, j' ((swapCouple D).sndToSum a'₀) =
      swapSumEquiv C (j (D.fstToSum a'₀)) := fun a'₀ ↦ by
    dsimp [j']; rw [swapSumEquiv_symm_sndToSum]
  have hsub'₀ : ∀ a'₁ : A'₁, ∃ a₁ : A₁,
      j' ((swapCouple D).fstToSum a'₁) = (swapCouple C).fstToSum a₁ ∧ ‖a₁‖ ≤ M₁ * ‖a'₁‖ := by
    intro a'₁; obtain ⟨a₁, ha₁, hbd⟩ := hsub₁ a'₁
    exact ⟨a₁, (hj'_fst a'₁).trans (by rw [ha₁, swapSumEquiv_sndToSum]), hbd⟩
  have hsub'₁ : ∀ a'₀ : A'₀, (swapCouple C).kTwoMethodENorm (1 - θ₀) ∞
      (j' ((swapCouple D).sndToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖ := by
    intro a'₀; rw [hj'_snd, swapCouple_kTwoMethodENorm]; exact hsub₀ a'₀
  have hlift'₀ : ∀ a₁ : A₁, ∃ a'₁ : A'₁,
      j' ((swapCouple D).fstToSum a'₁) = (swapCouple C).fstToSum a₁ ∧ ‖a'₁‖ ≤ m₁ * ‖a₁‖ := by
    intro a₁; obtain ⟨a'₁, ha'₁, hbd⟩ := hlift₁ a₁
    exact ⟨a'₁, (hj'_fst a'₁).trans (by rw [ha'₁, swapSumEquiv_sndToSum]), hbd⟩
  have hlift'₁ : ∀ w : (swapCouple C).SumType, (swapCouple C).kTwoMethodENorm (1 - θ₀) q w < ∞ →
      ∃ a'₀ : A'₀, j' ((swapCouple D).sndToSum a'₀) = w ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * (swapCouple C).kTwoMethodENorm (1 - θ₀) q w := by
    intro w hw; let u := (swapSumEquiv C).symm w
    have hweq : w = swapSumEquiv C u := ((swapSumEquiv C).apply_symm_apply w).symm
    rw [hweq, swapCouple_kTwoMethodENorm] at hw ⊢
    obtain ⟨a'₀, ha'₀, hbd⟩ := hlift₀ u hw
    exact ⟨a'₀, (hj'_snd a'₀).trans (by rw [ha'₀]), hbd⟩
  have hreit := reiteration_theta_q_zero_endpoint (swapCouple C) j' hj' (sub_pos.mpr hθ₀₁)
    (sub_lt_self 1 hθ₀₀) (sub_pos.mpr hη₁) (sub_lt_self 1 hη₀) hq hM₁ hM₀ hsub'₀ hsub'₁ hm₁ hm₀
    hlift'₀ hlift'₁
  have hmul_eq : (1 - η) * (1 - θ₀) = 1 - ((1 - η) * θ₀ + η) := by ring
  have hk2 : (D.kTwoSubgroup η q).map j = C.kTwoSubgroup ((1 - η) * θ₀ + η) q := by
    ext u; simp only [AddSubgroup.mem_map, GroupCouple.mem_kTwoSubgroup_iff]
    have heqv := congrArg (swapSumEquiv C u ∈ ·) hreit.2.1
    simp only [AddSubgroup.mem_map, GroupCouple.mem_kTwoSubgroup_iff, hmul_eq,
      swapCouple_kTwoMethodENorm] at heqv
    rw [← heqv]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨swapSumEquiv D v, ?_, ?_⟩
      · rwa [swapCouple_kTwoMethodENorm]
      · simp [j']
    · rintro ⟨v', hv', hv'eq⟩
      refine ⟨(swapSumEquiv D).symm v', ?_, ?_⟩
      · have hveq : v' = swapSumEquiv D ((swapSumEquiv D).symm v') :=
          ((swapSumEquiv D).apply_symm_apply v').symm
        rwa [hveq, swapCouple_kTwoMethodENorm] at hv'
      · exact (swapSumEquiv C).injective hv'eq
  have hθ0 : 0 < (1 - η) * θ₀ + η := by nlinarith
  have hθ1 : (1 - η) * θ₀ + η < 1 := by nlinarith
  have happrox : (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
      C.approxScaleSubgroup (sOfTheta ((1 - η) * θ₀ + η))
        (tauOfThetaQ ((1 - η) * θ₀ + η) q) := by
    have hD := D.approxScaleSubgroup_eq_kTwoSubgroup hη₀ hη₁ hq
    have hC := C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq
    rw [← sOfTheta_apply, ← tauOfThetaQ_apply] at hD hC
    rw [hD, hC, hk2]
  obtain ⟨c₁, c₂, hc₁pos, hc₂pos, hk'₁, hk'₂, _⟩ := hreit.2.2.1
  have hj'swap : ∀ v : D.SumType, j' (swapSumEquiv D v) = swapSumEquiv C (j v) := fun v ↦ by
    simp [j']
  have hk₁ : ∀ v : D.SumType,
      C.kTwoMethodENorm ((1 - η) * θ₀ + η) q (j v) ≤
        ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v := by
    intro v
    have h := hk'₁ (swapSumEquiv D v)
    rwa [hj'swap, hmul_eq, swapCouple_kTwoMethodENorm, swapCouple_kTwoMethodENorm] at h
  have hk₂ : ∀ v : D.SumType,
      D.kTwoMethodENorm η q v ≤
        ENNReal.ofReal c₂ * C.kTwoMethodENorm ((1 - η) * θ₀ + η) q (j v) := by
    intro v
    have h := hk'₂ (swapSumEquiv D v)
    rwa [hj'swap, hmul_eq, swapCouple_kTwoMethodENorm, swapCouple_kTwoMethodENorm] at h
  exact ⟨happrox, hk2, ep_norm_equiv_of_kTwoMethodENorm C D j hθ0 hθ1 hη₀ hη₁ hq hc₁pos hc₂pos
    hk₁ hk₂⟩

end Papers.arxiv_2405_09775
