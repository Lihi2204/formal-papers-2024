module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.NonlinearFDeriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Dissipation and Virial Identities (Lemma 2.1)

This module proves the two fundamental energy identities along any weak solution $u$ of
$$|x|^{-s} u_t - \Delta u - \Delta u_t = |u|^{p-2}u \quad \text{in } \Omega \times (0, T)$$
with homogeneous Dirichlet boundary condition $u|_{\partial\Omega} = 0$ and initial datum
$u_0 \in H_0^1(\Omega)$:
1. Energy dissipation identity:
   $$J(u(t)) + \int_0^t \|\nabla u_\tau\|_2^2\,d\tau +
   \int_0^t \int_\Omega \frac{u_\tau^2}{|x|^s}\,dx\,d\tau = J(u_0), \quad t \in [0, T).$$
2. Differential virial identity:
   $$\frac{1}{2}\frac{d}{dt}\left(\int_\Omega \frac{u^2}{|x|^s}\,dx + \|\nabla u\|_2^2\right) =
   -I(u), \quad t \in (0, T).$$

## Main declarations

* `Papers.«arxiv-2405.11707».IsWeakSolution.continuousOn_Icc`: time continuity of $u$ on $[0, b]$
  for every $b \in (0, T)$.
* `Papers.«arxiv-2405.11707».IsWeakSolution.energy_identity`: energy dissipation identity on
  $[0, T)$ (Lemma 2.1, first identity).
* `Papers.«arxiv-2405.11707».IsWeakSolution.energyJ_le_initial`: monotonicity $J(u(t)) \le J(u_0)$
  on $[0, T)$.
* `Papers.«arxiv-2405.11707».IsWeakSolution.halfEnergyNorm_integral`: integral form of the
  virial identity on $[0, T)$.
* `Papers.«arxiv-2405.11707».IsWeakSolution.hasDerivAt_halfEnergyNorm`: pointwise derivative
  $\mathcal{H}'(t) = -I(u(t))$ on $(0, T)$ (Lemma 2.1, second identity).

## Source correspondence

* `main.tex`: Section 2, Lemma 2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter intervalIntegral
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section EnergyIdentities

variable {n : ℕ} {Ω : Opens (Space n)}

private lemma continuous_gradNorm : Continuous (gradNorm : H10 Ω → ℝ) := by
  refine (continuous_norm.comp
    (TauCeti.W1p.gradientL.continuous.comp continuous_subtype_val)).congr fun φ ↦ ?_
  simp [gradNorm, TauCeti.W1p.gradientL_apply]

private lemma gradNorm_le_norm (φ : H10 Ω) : gradNorm φ ≤ ‖φ‖ :=
  TauCeti.W1p.norm_gradient_le _

private lemma eLpNorm_value_ne_top (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (u : H10 Ω) :
    eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      (ENNReal.ofReal p) (volume.restrict Ω) ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hfin : (2 : ℝ≥0∞) < (Module.finrank ℝ (Space n) : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hn
  let q : ℝ≥0 := ⟨p, hp0.le⟩
  have hq : ((2 : ℝ≥0∞).toReal)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.2 hn; linarith
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
    have h1 : p * ((n : ℝ) - 2) ≤ 2 * (n : ℝ) := ((lt_div_iff₀ hn2).1 hp_lt).le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hq_eq : (q : ℝ) = p := rfl
    rw [inv_sub_inv two_ne_zero hn_pos.ne', hq_eq, ← one_div,
      div_le_div_iff₀ (by positivity) hp0]
    nlinarith
  have hest := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
    (mu := volume) (Omega := Ω) (p := 2) hfin hq hΩ_bdd u.property
  have hofReal : ENNReal.ofReal p = (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofReal]
  exact (lt_of_le_of_lt hest (by finiteness)).ne

private lemma lpNorm_add_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    (u v : H10 Ω) : lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  dsimp [lpNorm]
  have hae : (TauCeti.W1p.value ((u + v : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_add, map_add]
    exact Lp.coeFn_add _ _
  have h1 : eLpNorm ((TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) : Space n → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω) ≤
      eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω) +
      eLpNorm (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) : Space n → ℝ)
        (ENNReal.ofReal p) (volume.restrict Ω) :=
    eLpNorm_add_le (by simpa [ENNReal.one_le_ofReal] using (by linarith : (1 : ℝ) ≤ p))
  have h1' := (eLpNorm_congr_ae hae).trans_le h1
  have hne_u := eLpNorm_value_ne_top hn hΩ_bdd hp_gt hp_lt u
  have hne_v := eLpNorm_value_ne_top hn hΩ_bdd hp_gt hp_lt v
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne_u, hne_v⟩) h1').trans_eq
    (ENNReal.toReal_add hne_u hne_v)

/-- Continuity of the $L^p(\Omega)$ norm $\varphi \mapsto \|\varphi\|_p$ on $H_0^1(\Omega)$. -/
theorem continuous_lpNorm (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {p : ℝ} (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    Continuous (lpNorm p : H10 Ω → ℝ) := by
  have hC_star_nonneg : 0 ≤ sobolevConst Ω p :=
    Real.sInf_nonneg fun C hC ↦ hC.1
  have hlip : LipschitzWith ⟨sobolevConst Ω p, hC_star_nonneg⟩ (lpNorm p : H10 Ω → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have htri := lpNorm_add_le hn hΩ_bdd hp_gt hp_lt
    have hsub1 : lpNorm p φ - lpNorm p ψ ≤ lpNorm p (φ - ψ) := by
      have h := htri ψ (φ - ψ)
      rw [add_sub_cancel] at h
      linarith
    have hsub2 : lpNorm p ψ - lpNorm p φ ≤ lpNorm p (φ - ψ) := by
      have h := htri φ (ψ - φ)
      rw [add_sub_cancel, ← neg_sub φ ψ, ← neg_one_smul ℝ (φ - ψ), lpNorm_smul] at h
      norm_num at h
      linarith
    have habs : |lpNorm p φ - lpNorm p ψ| ≤ lpNorm p (φ - ψ) :=
      abs_sub_le_iff.2 ⟨hsub1, hsub2⟩
    have hsob := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt (φ - ψ)
    have hgrad := mul_le_mul_of_nonneg_left (gradNorm_le_norm (φ - ψ)) hC_star_nonneg
    exact habs.trans (hsob.trans hgrad)
  exact hlip.continuous

private lemma continuous_weightedL2Integral (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    Continuous (weightedL2Integral s : H10 Ω → ℝ) := by
  have heq : (weightedL2Integral s : H10 Ω → ℝ) = fun φ ↦
      2 * halfEnergyNorm s φ - gradNorm φ ^ 2 := by
    ext φ
    dsimp [halfEnergyNorm]
    ring
  rw [heq]
  exact (continuous_const.mul (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2)).sub
    (continuous_gradNorm.pow 2)

/-- Interval integrability of the time derivative $u_t$ on $[0, t]$ for every $t \in [0, T)$. -/
theorem IsWeakSolution.intervalIntegrable_deriv
    {s p T : ℝ} {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable u_t volume 0 t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact IntervalIntegrable.refl
  · let b : ℝ := (t + T) / 2
    have hb : b ∈ Ioo 0 T :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.1, ht.2]⟩
    have : IsFiniteMeasure (volume.restrict (Ioo 0 b)) := ⟨by simp [Real.volume_Ioo]⟩
    have hint : IntegrableOn u_t (Ioo 0 b) volume :=
      (hu.2.2.1 b hb).integrable one_le_two
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hint.mono_set (Ioc_subset_Ioo_right (by dsimp [b]; linarith [ht.2]))

/-- Interval integrability of $\|u_t(\tau)\|_{H_0^1}^2$ on $[0, t]$ for every $t \in [0, T)$. -/
theorem IsWeakSolution.intervalIntegrable_sq_norm_deriv
    {s p T : ℝ} {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun τ ↦ ‖u_t τ‖ ^ 2) volume 0 t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact IntervalIntegrable.refl
  · let b : ℝ := (t + T) / 2
    have hb : b ∈ Ioo 0 T :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.1, ht.2]⟩
    have hint : IntegrableOn (fun τ ↦ ‖u_t τ‖ ^ 2) (Ioo 0 b) volume := by
      have h := (hu.2.2.1 b hb).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hint.mono_set (Ioc_subset_Ioo_right (by dsimp [b]; linarith [ht.2]))

/-- Interval integrability of $\|\nabla u_t(\tau)\|_2^2$ on $[0, t]$ for every $t \in [0, T)$. -/
theorem IsWeakSolution.intervalIntegrable_gradNorm_sq_deriv
    {s p T : ℝ} {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun τ ↦ gradNorm (u_t τ) ^ 2) volume 0 t := by
  have haes : AEStronglyMeasurable (fun τ ↦ gradNorm (u_t τ) ^ 2) (volume.restrict (Ioc 0 t)) :=
    (continuous_gradNorm.pow 2).comp_aestronglyMeasurable
      (hu.intervalIntegrable_deriv ht).aestronglyMeasurable
  have hdom : IntegrableOn (fun τ ↦ ‖u_t τ‖ ^ 2) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 (hu.intervalIntegrable_sq_norm_deriv ht)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono' hdom haes (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2

/-- Interval integrability of $\int_\Omega \|x\|^{-s} u_t(\tau)^2\,dx$ on $[0, t]$ for every
$t \in [0, T)$. -/
theorem IsWeakSolution.intervalIntegrable_weightedL2_deriv
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun τ ↦ weightedL2Integral s (u_t τ)) volume 0 t := by
  obtain ⟨C_ss, hC_ss_pos, hC_ss⟩ := exists_hardySobolevConst hn hΩ_bdd hs0 hs2
  have haes : AEStronglyMeasurable (fun τ ↦ weightedL2Integral s (u_t τ))
      (volume.restrict (Ioc 0 t)) :=
    (continuous_weightedL2Integral hn hΩ_bdd hs0 hs2).comp_aestronglyMeasurable
      (hu.intervalIntegrable_deriv ht).aestronglyMeasurable
  have hdom : IntegrableOn (fun τ ↦ C_ss * ‖u_t τ‖ ^ 2) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1
      ((hu.intervalIntegrable_sq_norm_deriv ht).const_mul C_ss)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono' hdom haes (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (weightedL2Integral_nonneg s _)]
  exact (hC_ss (u_t τ)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2) hC_ss_pos.le)

/-- Time continuity $u \in C([0, b]; H_0^1(\Omega))$ for every $b \in (0, T)$. -/
theorem IsWeakSolution.continuousOn_Icc
    {s p T : ℝ} {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {b : ℝ} (hb : b ∈ Ioo 0 T) :
    ContinuousOn u (Icc 0 b) := by
  have hac : AbsolutelyContinuousOnInterval u 0 b :=
    absolutelyContinuousOnInterval_primitive hb.1.le
      (hu.intervalIntegrable_deriv ⟨hb.1.le, hb.2⟩)
      (fun τ hτ ↦ hu.2.2.2.1 τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hb.2⟩)
  simpa [uIcc_of_le hb.1.le] using hac.continuousOn

/-- Energy dissipation identity on $[0, T)$ (Lemma 2.1, first identity):
$$J(u(t)) + \int_0^t \|\nabla u_\tau\|_2^2\,d\tau +
\int_0^t \int_\Omega \frac{u_\tau^2}{|x|^s}\,dx\,d\tau = J(u_0).$$ -/
theorem IsWeakSolution.energy_identity
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    energyJ p (u t) +
      (∫ τ in (0 : ℝ)..t, gradNorm (u_t τ) ^ 2) +
      (∫ τ in (0 : ℝ)..t, weightedL2Integral s (u_t τ)) = energyJ p u₀ := by
  have hut := hu.intervalIntegrable_deriv ht
  have hprim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ :=
    fun τ hτ ↦ hu.2.2.2.1 τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  have hgrad := integral_gradPairing_primitive ht.1 hut hprim
  have hnonlin := integral_nonlinearPairing_primitive hn hΩ_bdd hp_gt hp_lt ht.1 hut hprim
  have hint_g := intervalIntegrable_gradPairing_primitive ht.1 hut hprim
  have hint_n := intervalIntegrable_nonlinearPairing_primitive hn hΩ_bdd hp_gt hp_lt ht.1 hut hprim
  have hint_df : IntervalIntegrable
      (fun τ ↦ gradPairing (u τ) (u_t τ) - nonlinearPairing p (u τ) (u_t τ)) volume 0 t :=
    hint_g.sub hint_n
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
      (gradPairing (u τ) (u_t τ) - nonlinearPairing p (u τ) (u_t τ)) +
        gradNorm (u_t τ) ^ 2 + weightedL2Integral s (u_t τ) = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hsub : Ioc 0 t ⊆ Ioo 0 T := Ioc_subset_Ioo_right ht.2
      have hweak := ae_restrict_iff' measurableSet_Ioo |>.1 hu.2.2.2.2
      filter_upwards [hweak] with τ hτ hmem
      rw [uIoc_of_le ht.1] at hmem
      have h1 := hτ (hsub hmem) (u_t τ)
      rw [weightedL2Pairing_self, gradPairing_self] at h1
      linarith
  have hint_sum :
      ∫ τ in (0 : ℝ)..t, ((gradPairing (u τ) (u_t τ) - nonlinearPairing p (u τ) (u_t τ)) +
        gradNorm (u_t τ) ^ 2 + weightedL2Integral s (u_t τ)) = 0 := by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_add
      (hint_df.add (hu.intervalIntegrable_gradNorm_sq_deriv ht))
      (hu.intervalIntegrable_weightedL2_deriv hn hΩ_bdd hs0 hs2 ht),
    intervalIntegral.integral_add hint_df (hu.intervalIntegrable_gradNorm_sq_deriv ht),
    intervalIntegral.integral_sub hint_g hint_n, hgrad, hnonlin] at hint_sum
  dsimp [energyJ]
  linarith

/-- Nonincreasing property of the energy functional $J(u(t)) \le J(u_0)$ for all $t \in [0, T)$. -/
theorem IsWeakSolution.energyJ_le_initial
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    energyJ p (u t) ≤ energyJ p u₀ := by
  have hid := hu.energy_identity hn hΩ_bdd hs0 hs2 hp_gt hp_lt ht
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..t, gradNorm (u_t τ) ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ τ in (0 : ℝ)..t, weightedL2Integral s (u_t τ) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ weightedL2Integral_nonneg s _
  linarith

/-- Integral form of the virial identity on $[0, T)$:
$$\mathcal{H}(u(t)) - \mathcal{H}(u_0) = \int_0^t (-I(u(\tau)))\,d\tau, \quad t \in [0, T).$$ -/
theorem IsWeakSolution.halfEnergyNorm_integral
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    halfEnergyNorm s (u t) - halfEnergyNorm s u₀ =
      ∫ τ in (0 : ℝ)..t, (- nehariI p (u τ)) := by
  have hut := hu.intervalIntegrable_deriv ht
  have hprim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ :=
    fun τ hτ ↦ hu.2.2.2.1 τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  have hw := integral_weightedL2Pairing_primitive hn hΩ_bdd hs0 hs2 ht.1 hut hprim
  have hg := integral_gradPairing_primitive ht.1 hut hprim
  have hint_w := intervalIntegrable_weightedL2Pairing_primitive hn hΩ_bdd hs0 hs2 ht.1 hut hprim
  have hint_g := intervalIntegrable_gradPairing_primitive ht.1 hut hprim
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
      weightedL2Pairing s (u τ) (u_t τ) + gradPairing (u τ) (u_t τ) = - nehariI p (u τ) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hsub : Ioc 0 t ⊆ Ioo 0 T := Ioc_subset_Ioo_right ht.2
      have hweak := ae_restrict_iff' measurableSet_Ioo |>.1 hu.2.2.2.2
      filter_upwards [hweak] with τ hτ hmem
      rw [uIoc_of_le ht.1] at hmem
      have h1 := hτ (hsub hmem) (u τ)
      rw [weightedL2Pairing_symm s (u_t τ) (u τ), gradPairing_symm (u_t τ) (u τ),
        gradPairing_self, nonlinearPairing_self hn hΩ_bdd hp_gt hp_lt] at h1
      rw [nehariI]
      linarith
  rw [← intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add hint_w hint_g, hw, hg]
  dsimp [halfEnergyNorm]
  ring

/-- Pointwise differential virial identity on $(0, T)$ (Lemma 2.1, second identity):
$$\frac{d}{dt}\mathcal{H}(u(t)) = -I(u(t)), \quad t \in (0, T).$$ -/
theorem IsWeakSolution.hasDerivAt_halfEnergyNorm
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsWeakSolution s p T u₀ u u_t) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ halfEnergyNorm s (u τ)) (- nehariI p (u t)) t := by
  let b : ℝ := (t + T) / 2
  have hb : b ∈ Ioo 0 T :=
    ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.1, ht.2]⟩
  have hu_cont : ContinuousOn u (Icc 0 b) := hu.continuousOn_Icc hb
  have hI_cont : Continuous (fun φ : H10 Ω ↦ - nehariI p φ) := by
    unfold nehariI
    exact ((continuous_gradNorm.pow 2).sub
      ((continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ p))).neg
  have hcomp_cont : ContinuousOn (fun τ ↦ - nehariI p (u τ)) (Icc 0 b) :=
    hI_cont.comp_continuousOn hu_cont
  have ht_nhds : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht.1 (by dsimp [b]; linarith [ht.2])
  have hcont_at : ContinuousAt (fun τ ↦ - nehariI p (u τ)) t :=
    hcomp_cont.continuousAt ht_nhds
  have hsm : StronglyMeasurableAtFilter (fun τ ↦ - nehariI p (u τ)) (𝓝 t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx ↦ hcomp_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
      t ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
  have hint_b : IntervalIntegrable (fun τ ↦ - nehariI p (u τ)) volume 0 b :=
    hcomp_cont.intervalIntegrable_of_Icc hb.1.le
  have hftc : HasDerivAt (fun τ ↦ halfEnergyNorm s u₀ + ∫ σ in (0 : ℝ)..τ, (- nehariI p (u σ)))
      (- nehariI p (u t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hint_b.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le hb.1.le]; exact ⟨ht.1.le, by dsimp [b]; linarith [ht.2]⟩)))
      hsm hcont_at).const_add (halfEnergyNorm s u₀)
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [ht_nhds] with τ hτ
  have hτ_ico : τ ∈ Ico 0 T := ⟨hτ.1, lt_of_le_of_lt hτ.2 hb.2⟩
  linarith [hu.halfEnergyNorm_integral hn hΩ_bdd hs0 hs2 hp_gt hp_lt hτ_ico]

end EnergyIdentities

end Papers.arxiv_2405_11707
