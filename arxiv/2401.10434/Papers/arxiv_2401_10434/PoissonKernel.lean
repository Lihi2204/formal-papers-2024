module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.Kernel

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Poisson Kernel Series Expansion and Remark 1 $L^1$ Estimate

This module formalizes the series expansion (1.5) and the Remark 1 $L^1$ bound (0.6) for the
rotated Olofsson--Wittsten Poisson-type kernel $\mathcal{P}_\alpha(z e^{-i\varphi})$ from
Section 1 of Boyong Long, *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic
mappings"* (`arXiv:2401.10434`):

- `poissonKernelAlpha_hasAlphaSeries` and `poissonKernelAlpha_hasSum`: convergent
  $\alpha$-harmonic series expansion of $\mathcal{P}_\alpha(z e^{-i\varphi})$ for $\alpha > -1$,
  $z \in \mathbb{D}$, and $\varphi \in \mathbb{R}$.
- `integral_norm_poissonKernelAlpha_le`: the Remark 1 estimate
  $\frac{1}{2\pi}\int_0^{2\pi} |\mathcal{P}_\alpha(ze^{-i\varphi})|\,d\varphi
  \le \frac{\Gamma(\alpha+1)}{\Gamma(\alpha/2+1)^2}$ for $\alpha > -1$ and $z \in \mathbb{D}$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Auxiliary Disk, Exponential, and Gamma Asymptotic Lemmas -/

private lemma one_sub_mul_norm_sq_pos {z : ℂ} (hz : z ∈ Complex.openUnitDisk)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t * ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hzsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hmul : t * ‖z‖ ^ 2 ≤ 1 * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
  linarith

private lemma one_sub_mul_re_pos {w : ℂ} (hw : ‖w‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - (t : ℂ) * w).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hre : t * w.re ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1
  have htw : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
  linarith

private lemma one_sub_mul_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_mul_re_pos hw ht))

private lemma mul_star_eq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  change w * (starRingEnd ℂ) w = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_exp_neg_I_mul (φ : ℝ) : ‖Complex.exp (-Complex.I * φ)‖ = 1 := by
  rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma tendsto_Gamma_add_div_Gamma_mul_rpow {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + u) / (Real.Gamma (m : ℝ) * (m : ℝ) ^ u))
      atTop (𝓝 1) := by
  have hshift : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun m : ℕ ↦
        Real.Gamma ((m : ℝ) + (s + k)) / (Real.Gamma (m : ℝ) * (m : ℝ) ^ (s + k)))
        atTop (𝓝 1) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hup : ∀ᶠ m : ℕ in atTop,
          Real.Gamma ((m : ℝ) + (s + (0 : ℕ))) / (Real.Gamma (m : ℝ) * (m : ℝ) ^ (s + (0 : ℕ))) ≤
            1 := by
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        simp only [Nat.cast_zero, add_zero]
        rw [← div_div]
        exact (div_le_one (Real.rpow_pos_of_pos hm s)).mpr
          (Real.Gamma_add_div_Gamma_le_rpow hm hs)
      have hlow : ∀ᶠ m : ℕ in atTop,
          ((m : ℝ) / ((m : ℝ) + s)) ^ (1 - s) ≤
            Real.Gamma ((m : ℝ) + (s + (0 : ℕ))) /
              (Real.Gamma (m : ℝ) * (m : ℝ) ^ (s + (0 : ℕ))) := by
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hms : 0 < (m : ℝ) + s := by linarith [hs.1]
        have hm1' : (m : ℝ) ^ (1 - s) = (m : ℝ) * ((m : ℝ) ^ s)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hm, Real.rpow_one, Real.rpow_neg hm.le]
        have hm2' : ((m : ℝ) + s) ^ (1 - s) = (((m : ℝ) + s) ^ (s - 1))⁻¹ := by
          rw [← Real.rpow_neg hms.le]; congr 1; ring
        have heq : ((m : ℝ) / ((m : ℝ) + s)) ^ (1 - s) =
            ((m : ℝ) * ((m : ℝ) + s) ^ (s - 1)) / (m : ℝ) ^ s := by
          rw [Real.div_rpow hm.le hms.le, hm1', hm2', div_inv_eq_mul]; ring
        simp only [Nat.cast_zero, add_zero]
        rw [heq, ← div_div]
        exact div_le_div_of_nonneg_right (Real.mul_rpow_le_Gamma_add_div_Gamma hm hs)
          (Real.rpow_nonneg hm.le s)
      have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + s)) ^ (1 - s)) atTop (𝓝 1) := by
        simpa using (tendsto_natCast_div_add_atTop s).rpow_const (p := 1 - s) (Or.inl one_ne_zero)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow hup
    | succ k ih =>
      intro s hs
      have hlim_fac : Tendsto (fun m : ℕ ↦ ((m : ℝ) + (s + k)) / (m : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (s + k) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm]
      have hprod := hlim_fac.mul (ih hs)
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm1
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hmv : (m : ℝ) + (s + k) ≠ 0 := by linarith [hs.1]
      have h1 : (m : ℝ) + (s + ((k : ℝ) + 1)) = ((m : ℝ) + (s + k)) + 1 := by ring
      have h2 : s + ((k : ℝ) + 1) = (s + k) + 1 := by ring
      rw [Nat.cast_succ, h1, h2, Real.Gamma_add_one hmv, Real.rpow_add hm (s + k) 1,
        Real.rpow_one]
      ring
  have hs : u - ⌊u⌋₊ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hu), by linarith [Nat.lt_floor_add_one u]⟩
  simpa [sub_add_cancel] using hshift ⌊u⌋₊ hs

/-! ### Poisson Kernel Series Expansion (1.5) -/

private def poissonCoeff (α φ : ℝ) (k : ℤ) : ℂ :=
  if 0 ≤ k then Complex.exp (-Complex.I * (k : ℂ) * φ)
  else Complex.exp (Complex.I * (k.natAbs : ℂ) * φ) /
    ((Real.Gamma (α + 1) * Real.Gamma (k.natAbs : ℝ) /
      Real.Gamma ((k.natAbs : ℝ) + α + 1) : ℝ) : ℂ)

private lemma norm_poissonCoeff_le {α : ℝ} (hα : -1 < α) (φ : ℝ) {R : ℝ} (hR : 1 < R) :
    ∃ M : ℕ, ∀ k : ℤ, M < k.natAbs → ‖poissonCoeff α φ k‖ ≤ R ^ k.natAbs := by
  have hα1 : 0 < α + 1 := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (Real.Gamma (α + 1))⁻¹ *
      (Real.Gamma ((n : ℝ) + (α + 1)) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ (α + 1))) *
      ((n : ℝ) ^ ⌈α + 1⌉₊ / R ^ n)) atTop (𝓝 ((Real.Gamma (α + 1))⁻¹ * 1 * 0)) :=
    ((tendsto_const_nhds.mul (tendsto_Gamma_add_div_Gamma_mul_rpow hα1.le)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt ⌈α + 1⌉₊ hR))
  rw [mul_one, mul_zero] at hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_le_const zero_lt_one)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by linarith
  by_cases hk0 : 0 ≤ k
  · simp only [poissonCoeff, hk0, ↓reduceIte,
      show -Complex.I * (k : ℂ) * (φ : ℂ) = ((-((k : ℝ) * φ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact one_le_pow₀ hR.le
  · simp only [poissonCoeff, hk0, ↓reduceIte]
    have hden_nn : 0 ≤ Real.Gamma (α + 1) * Real.Gamma (k.natAbs : ℝ) /
        Real.Gamma ((k.natAbs : ℝ) + α + 1) :=
      div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hα1).le (Real.Gamma_pos_of_pos hk_pos).le)
        (Real.Gamma_pos_of_pos (by linarith)).le
    rw [norm_div, Complex.norm_real,
      show Complex.I * (k.natAbs : ℂ) * (φ : ℂ) = (((k.natAbs : ℝ) * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hden_nn,
      one_div, inv_div]
    have hN' := hN k.natAbs (le_trans (le_max_left N 1) hk.le)
    have hn1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
    have hpow_le : (k.natAbs : ℝ) ^ (α + 1) ≤ (k.natAbs : ℝ) ^ ⌈α + 1⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
    have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
    have hGk_pos : 0 < Real.Gamma (k.natAbs : ℝ) := Real.Gamma_pos_of_pos hk_pos
    have hRpow : 0 < R ^ k.natAbs := pow_pos hR_pos _
    have hq_nn : 0 ≤ (Real.Gamma (α + 1))⁻¹ *
        (Real.Gamma ((k.natAbs : ℝ) + (α + 1)) /
          (Real.Gamma k.natAbs * (k.natAbs : ℝ) ^ (α + 1))) :=
      mul_nonneg (inv_nonneg.mpr hG_pos.le)
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (mul_nonneg hGk_pos.le (Real.rpow_nonneg hk_pos.le _)))
    calc Real.Gamma ((k.natAbs : ℝ) + α + 1) / (Real.Gamma (α + 1) * Real.Gamma k.natAbs)
        = ((Real.Gamma (α + 1))⁻¹ *
            (Real.Gamma ((k.natAbs : ℝ) + (α + 1)) /
              (Real.Gamma k.natAbs * (k.natAbs : ℝ) ^ (α + 1))) *
            ((k.natAbs : ℝ) ^ (α + 1) / R ^ k.natAbs)) * R ^ k.natAbs := by
          rw [add_assoc (k.natAbs : ℝ) α 1]
          field_simp [hG_pos.ne', hGk_pos.ne', (Real.rpow_pos_of_pos hk_pos _).ne', hRpow.ne']
      _ ≤ ((Real.Gamma (α + 1))⁻¹ *
            (Real.Gamma ((k.natAbs : ℝ) + (α + 1)) /
              (Real.Gamma k.natAbs * (k.natAbs : ℝ) ^ (α + 1))) *
            ((k.natAbs : ℝ) ^ ⌈α + 1⌉₊ / R ^ k.natAbs)) * R ^ k.natAbs := by gcongr
      _ ≤ 1 * R ^ k.natAbs := mul_le_mul_of_nonneg_right hN' hRpow.le
      _ = R ^ k.natAbs := one_mul _

private lemma hasUnitConvergenceRadius_poisson {α : ℝ} (hα : -1 < α) (φ : ℝ) :
    HasUnitConvergenceRadius (poissonCoeff α φ) := by
  rw [hasUnitConvergenceRadius_iff]
  intro R hR
  obtain ⟨M, hM⟩ := norm_poissonCoeff_le hα φ hR
  have hfin : {k : ℤ | k.natAbs ≤ M}.Finite :=
    (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢; omega
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
  by_contra hk_lt
  rw [not_le] at hk_lt
  have hle := hM k hk_lt
  have hk_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (by omega)
  have hroot : ‖poissonCoeff α φ k‖ ^ ((k.natAbs : ℝ)⁻¹) ≤ R := by
    calc _ ≤ (R ^ k.natAbs) ^ ((k.natAbs : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
      _ = R := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_inv_cancel₀ hk_pos.ne',
            Real.rpow_one]
  exact not_le_of_gt hk hroot

private lemma negBinom_beta_inv {α : ℝ} (hα : -1 < α) (m : ℕ) :
    (Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
      Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1))⁻¹ =
      (α + 1) * (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [inv_div, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
    show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne',
    show (m : ℝ) + 1 + α + 1 = (α + 1) + 1 + m by ring]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hα1.ne', (Real.Gamma_pos_of_pos hα1).ne', hm_ne]

private def poissonIntegrand (α : ℝ) (w : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ((Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ)) : ℝ) : ℂ) *
    (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * ((t : ℂ) * star w) ^ m

private lemma poissonIntegrand_integrable {α : ℝ} {w : ℂ} (hw : w ∈ Complex.openUnitDisk)
    (m : ℕ) : Integrable (poissonIntegrand α w m) (volume.restrict (Set.Ioc 0 1)) := by
  have hc : ContinuousOn (poissonIntegrand α w m) (Set.Icc 0 1) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) (by fun_prop)
    exact Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl (one_sub_mul_norm_sq_pos hw ht).ne')).continuousWithinAt
  exact (hc.intervalIntegrable_of_Icc zero_le_one).1

private lemma poissonIntegrand_norm_le {α : ℝ} (hα : -1 < α) {w : ℂ}
    (hw : w ∈ Complex.openUnitDisk) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ‖poissonIntegrand α w m t‖ ≤
      (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) *
        max ((1 - ‖w‖ ^ 2) ^ α) 1 * ‖w‖ ^ m := by
  have hα2 : 0 < α + 2 := by linarith
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have hpos_t := one_sub_mul_norm_sq_pos hw htIcc
  have hw2_pos : 0 < 1 - ‖w‖ ^ 2 := by
    simpa only [one_mul] using one_sub_mul_norm_sq_pos hw ⟨zero_le_one, le_rfl⟩
  have hc_nn : 0 ≤ Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (Real.Gamma_pos_of_pos hα2).le (Nat.cast_nonneg _))
  have hpow_M : (1 - t * ‖w‖ ^ 2) ^ α ≤ max ((1 - ‖w‖ ^ 2) ^ α) 1 := by
    have h1 : 1 - ‖w‖ ^ 2 ≤ 1 - t * ‖w‖ ^ 2 := by nlinarith [htIcc.2, sq_nonneg ‖w‖]
    have h2 : 1 - t * ‖w‖ ^ 2 ≤ 1 := by nlinarith [htIcc.1, sq_nonneg ‖w‖]
    rcases le_or_gt 0 α with hα0 | hα0
    · exact ((Real.rpow_le_rpow hpos_t.le h2 hα0).trans (by simp)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hw2_pos h1 hα0.le).trans (le_max_left _ _)
  dsimp only [poissonIntegrand]
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hc_nn,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos_t.le _), Real.norm_of_nonneg ht.1.le,
    norm_star, mul_pow]
  have hM0 : 0 ≤ max ((1 - ‖w‖ ^ 2) ^ α) 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) *
      (1 - t * ‖w‖ ^ 2) ^ α ≤
      (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) *
        max ((1 - ‖w‖ ^ 2) ^ α) 1 :=
    mul_le_mul_of_nonneg_left hpow_M hc_nn
  have h2 : t ^ m * ‖w‖ ^ m ≤ 1 * ‖w‖ ^ m :=
    mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) (pow_nonneg (norm_nonneg w) m)
  calc (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) *
        (1 - t * ‖w‖ ^ 2) ^ α * (t ^ m * ‖w‖ ^ m)
      ≤ (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) *
          max ((1 - ‖w‖ ^ 2) ^ α) 1 * (1 * ‖w‖ ^ m) :=
        mul_le_mul h1 h2 (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (norm_nonneg w) _))
          (mul_nonneg hc_nn hM0)
    _ = _ := by ring

private lemma poissonIntegrand_summable_norm {α : ℝ} (hα : -1 < α) {w : ℂ}
    (hw : w ∈ Complex.openUnitDisk) :
    Summable fun m : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖poissonIntegrand α w m t‖ := by
  have hw' : ‖w‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw
  have hα2 : 0 < α + 2 := by linarith
  let M : ℝ := max ((1 - ‖w‖ ^ 2) ^ α) 1
  have hsum_bd : Summable fun m : ℕ ↦
      (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) * M * ‖w‖ ^ m :=
    ((Real.hasSum_negBinom hα2 (norm_nonneg w) hw').summable.mul_left M).congr fun m ↦ by ring
  refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) hsum_bd
  have hint_c : IntegrableOn (fun _ : ℝ ↦
      (Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ))) * M * ‖w‖ ^ m)
      (Set.Ioc 0 1) := integrableOn_const (by simp)
  have hle := setIntegral_mono_on (poissonIntegrand_integrable hw m).norm hint_c
    measurableSet_Ioc fun t ht ↦ poissonIntegrand_norm_le hα hw m ht
  simpa [Real.volume_Ioc] using hle

private lemma poisson_ftc_identity {α : ℝ} {w : ℂ} (hw : w ∈ Complex.openUnitDisk) :
    ((α + 1 : ℝ) : ℂ) * star w *
        ∫ t in (0 : ℝ)..1,
          (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)) =
      (1 - w)⁻¹ *
        ((((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) * (1 - star w) ^ (-((α + 1 : ℝ) : ℂ)) - 1) := by
  have hw' : ‖w‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw
  let G : ℝ → ℂ := fun t ↦
    (((1 - t * ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 1 : ℝ) : ℂ))
  let G' : ℝ → ℂ := fun t ↦
    ((α + 1 : ℝ) : ℂ) * star w * (1 - w) *
      ((((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * ‖w‖ ^ 2 := one_sub_mul_norm_sq_pos hw ht
    have hlin_r : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖w‖ ^ 2) (-(‖w‖ ^ 2)) t := by
      simpa using ((hasDerivAt_id t).mul_const (‖w‖ ^ 2)).const_sub 1
    have h1 : HasDerivAt (fun s : ℝ ↦ (((1 - s * ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ))
        (((-(‖w‖ ^ 2) * (α + 1) * (1 - t * ‖w‖ ^ 2) ^ (α + 1 - 1) : ℝ) : ℂ)) t :=
      (hlin_r.rpow_const (Or.inl hpos.ne')).ofReal_comp
    have hslit : 1 - (t : ℂ) * star w ∈ Complex.slitPlane :=
      one_sub_mul_mem_slitPlane (by simpa [norm_star] using hw') ht
    have hne : (1 - (t : ℂ) * star w) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hlin_c : HasDerivAt (fun u : ℂ ↦ 1 - u * star w) (-star w) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (star w)).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) * star w) ^ (-((α + 1 : ℝ) : ℂ)))
        (-((α + 1 : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 1 : ℝ) : ℂ) - 1) * (-star w))
        t :=
      (hlin_c.cpow_const hslit).comp_ofReal
    convert h1.mul h2 using 1
    have hr1 : (1 - t * ‖w‖ ^ 2) ^ (α + 1) = (1 - t * ‖w‖ ^ 2) * (1 - t * ‖w‖ ^ 2) ^ α := by
      rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
    have hc1 : (1 - (t : ℂ) * star w) ^ (-((α + 1 : ℝ) : ℂ)) =
        (1 - (t : ℂ) * star w) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)) := by
      rw [show -((α + 1 : ℝ) : ℂ) = 1 + -((α + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hne, Complex.cpow_one]
    have hconj : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_star_eq]
    have hconj' : (‖w‖ : ℂ) ^ 2 = star w * w := by rw [← Complex.ofReal_pow, ← hconj]
    rw [show α + 1 - 1 = α by ring, show -((α + 1 : ℝ) : ℂ) - 1 = -((α + 2 : ℝ) : ℂ) by
      push_cast; ring, hr1, hc1]
    dsimp only [G']
    push_cast
    rw [hconj']
    ring
  have hG'_int : IntervalIntegrable G' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (ContinuousOn.mul continuousOn_const
      (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl (one_sub_mul_norm_sq_pos hw ht).ne')).continuousWithinAt)
        fun t ht ↦ (ContinuousAt.cpow
          (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
          continuousAt_const (one_sub_mul_mem_slitPlane
            (by simpa [norm_star] using hw') ht)).continuousWithinAt))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hG'_int
  have hG_sub : G 1 - G 0 =
      (((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) * (1 - star w) ^ (-((α + 1 : ℝ) : ℂ)) - 1 := by
    simp [G]
  have h1w : (1 - w) ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hw'; exact lt_irrefl _ hw'
  have hmul_int : ((α + 1 : ℝ) : ℂ) * star w * (1 - w) *
      ∫ t in (0 : ℝ)..1,
        (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)) =
      (((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) * (1 - star w) ^ (-((α + 1 : ℝ) : ℂ)) - 1 := by
    rw [← hG_sub, ← hftc]
    dsimp only [G']
    rw [intervalIntegral.integral_const_mul]
  apply mul_left_cancel₀ h1w
  calc (1 - w) * (((α + 1 : ℝ) : ℂ) * star w *
        ∫ t in (0 : ℝ)..1,
          (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)))
      = ((α + 1 : ℝ) : ℂ) * star w * (1 - w) *
          ∫ t in (0 : ℝ)..1,
            (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) *
              (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)) := by ring
    _ = (((1 - ‖w‖ ^ 2) ^ (α + 1) : ℝ) : ℂ) * (1 - star w) ^ (-((α + 1 : ℝ) : ℂ)) - 1 :=
        hmul_int
    _ = (1 - w) * ((1 - w)⁻¹ * _) := by rw [← mul_assoc, mul_inv_cancel₀ h1w, one_mul]

private lemma poissonKernelAlpha_eq_tsum {α : ℝ} (hα : -1 < α) {w : ℂ}
    (hw : w ∈ Complex.openUnitDisk) :
    Summable (fun k : ℕ ↦ w ^ k) ∧
    Summable (fun m : ℕ ↦
      ((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
        (kernelP α (m + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (m + 1)) ∧
    poissonKernelAlpha α w =
      (∑' k : ℕ, w ^ k) +
      ∑' m : ℕ, ((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
        (kernelP α (m + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (m + 1) := by
  have hw' : ‖w‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw
  have hgeom := hasSum_geometric_of_norm_lt_one hw'
  have hα2 : 0 < α + 2 := by linarith
  have hF_int : ∀ m : ℕ, Integrable (poissonIntegrand α w m) (volume.restrict (Set.Ioc 0 1)) :=
    poissonIntegrand_integrable hw
  have hF_norm := poissonIntegrand_summable_norm hα hw
  have hterm (m : ℕ) :
      ((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
        (kernelP α (m + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (m + 1) =
        ((α + 1 : ℝ) : ℂ) * star w * ∫ t in Set.Ioc (0 : ℝ) 1, poissonIntegrand α w m t := by
    have hB : (((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹) =
        ((α + 1 : ℝ) : ℂ) *
          ((Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, negBinom_beta_inv hα m]; push_cast; rfl
    rw [hB, kernelP_apply, Nat.add_sub_cancel, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le zero_le_one]
    have hreord : ((α + 1 : ℝ) : ℂ) *
        ((Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ)) : ℝ) : ℂ) *
        (∫ t in Set.Ioc (0 : ℝ) 1, ((t ^ m * (1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) *
        (star w) ^ (m + 1) =
        ((α + 1 : ℝ) : ℂ) * star w *
          (((Real.Gamma (α + 2 + m) / (Real.Gamma (α + 2) * (m.factorial : ℝ)) : ℝ) : ℂ) *
            (∫ t in Set.Ioc (0 : ℝ) 1, ((t ^ m * (1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) *
            (star w) ^ m) := by
      rw [pow_succ]; ring
    rw [hreord]; congr 1
    rw [← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [poissonIntegrand]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
    ring
  have hsum_F : Summable fun m : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, poissonIntegrand α w m t :=
    Summable.of_norm_bounded hF_norm fun m ↦
      norm_integral_le_integral_norm (poissonIntegrand α w m)
  have hsum2 : Summable fun m : ℕ ↦
      ((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
        (kernelP α (m + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (m + 1) := by
    simp_rw [hterm]
    exact hsum_F.mul_left (((α + 1 : ℝ) : ℂ) * star w)
  refine ⟨hgeom.summable, hsum2, ?_⟩
  simp_rw [hterm]
  rw [hgeom.tsum_eq, tsum_mul_left,
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm]
  have hinner : ∫ t in Set.Ioc (0 : ℝ) 1, ∑' m : ℕ, poissonIntegrand α w m t =
      ∫ t in (0 : ℝ)..1,
        (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ) * (1 - (t : ℂ) * star w) ^ (-((α + 2 : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htw_lt : ‖(t : ℂ) * star w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw'
    have hs := (Complex.hasSum_negBinom hα2 htw_lt).mul_left (((1 - t * ‖w‖ ^ 2) ^ α : ℝ) : ℂ)
    rw [← hs.tsum_eq]
    congr 1; ext m; dsimp only [poissonIntegrand]; ring
  rw [hinner, poisson_ftc_identity hw, poissonKernelAlpha_apply, Complex.cpow_neg,
    div_eq_mul_inv, mul_inv]
  ring

private lemma poissonKernelAlpha_hasAlphaSeries_aux {α : ℝ} (hα : -1 < α) (φ : ℝ) :
    HasAlphaSeries α (fun z ↦ poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)))
      (poissonCoeff α φ) := by
  refine hasAlphaSeries_iff.mpr ⟨hasUnitConvergenceRadius_poisson hα φ, fun z hz ↦ ?_⟩
  let w : ℂ := z * Complex.exp (-Complex.I * φ)
  have hw_norm : ‖w‖ = ‖z‖ := by rw [norm_mul, norm_exp_neg_I_mul, mul_one]
  have hw : w ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, hw_norm] using hz
  have hw_star : star w = star z * Complex.exp (Complex.I * φ) := by
    change (starRingEnd ℂ) (z * Complex.exp (-Complex.I * φ)) = _
    rw [map_mul, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]
  have hpos_eq (k : ℕ) : poissonCoeff α φ k * z ^ k = w ^ k := by
    simp only [poissonCoeff, Nat.cast_nonneg, ↓reduceIte, Int.cast_natCast, w, mul_pow,
      ← Complex.exp_nat_mul]
    rw [mul_comm (z ^ k)]; congr 1; congr 1; ring
  have hneg_eq (m : ℕ) :
      poissonCoeff α φ (-(m + 1 : ℤ)) * (kernelP α (m + 1) (‖z‖ ^ 2) : ℂ) *
          (star z) ^ (m + 1) =
        ((Real.Gamma (α + 1) * Real.Gamma ((m + 1 : ℕ) : ℝ) /
          Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)⁻¹ *
          (kernelP α (m + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (m + 1) := by
    have hnot : ¬ (0 : ℤ) ≤ -(m + 1 : ℤ) := by omega
    have hnat : (-(m + 1 : ℤ)).natAbs = m + 1 := by omega
    simp only [poissonCoeff, hnot, ↓reduceIte, hnat, hw_norm, hw_star, mul_pow,
      ← Complex.exp_nat_mul, div_eq_mul_inv]
    have hexp : Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * (φ : ℂ)) =
        Complex.exp (((m + 1 : ℕ) : ℂ) * (Complex.I * (φ : ℂ))) := by congr 1; ring
    rw [hexp]; ring
  simp_rw [hpos_eq, hneg_eq]
  exact poissonKernelAlpha_eq_tsum hα hw

/-- Series representation (1.5) for the rotated Poisson kernel
$\mathcal{P}_\alpha(z e^{-i\varphi})$ as an $\alpha$-harmonic series. -/
theorem poissonKernelAlpha_hasAlphaSeries {α : ℝ} (hα : -1 < α) (φ : ℝ) :
    HasAlphaSeries α (fun z ↦ poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)))
      (fun k : ℤ ↦ if 0 ≤ k then Complex.exp (-Complex.I * (k : ℂ) * φ)
        else Complex.exp (Complex.I * (k.natAbs : ℂ) * φ) /
          ((Real.Gamma (α + 1) * Real.Gamma (k.natAbs : ℝ) /
            Real.Gamma ((k.natAbs : ℝ) + α + 1) : ℝ) : ℂ)) :=
  poissonKernelAlpha_hasAlphaSeries_aux hα φ

/-- Explicit Poisson kernel expansion (1.5) (L329--332): for $\alpha > -1$,
$z \in \mathbb{D}$, and $\varphi \in \mathbb{R}$,
$\mathcal{P}_\alpha(z e^{-i\varphi}) = \sum_{k=0}^\infty e^{-ik\varphi} z^k +
\sum_{k=1}^\infty B(k, \alpha + 1)^{-1} P_{\alpha,k}(|z|^2) e^{ik\varphi} \bar z^k$. -/
theorem poissonKernelAlpha_hasSum {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) (φ : ℝ) :
    Summable (fun k : ℕ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) ∧
    Summable (fun k : ℕ ↦
      (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
        ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
        (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) ∧
    poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) =
      (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) +
      ∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
        ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ)) *
        (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
  have h := (hasAlphaSeries_iff.mp (poissonKernelAlpha_hasAlphaSeries_aux hα φ)).2 z hz
  have hc_pos (k : ℕ) : poissonCoeff α φ k = Complex.exp (-Complex.I * (k : ℂ) * φ) := by
    simp [poissonCoeff]
  have hc_neg (k : ℕ) :
      poissonCoeff α φ (-(k + 1 : ℤ)) =
        Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
          ((Real.Gamma (α + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) : ℝ) : ℂ) := by
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    simp only [poissonCoeff, hnot, ↓reduceIte, hnat]
  rcases h with ⟨h1, h2, h3⟩
  simp_rw [hc_pos] at h1 h3
  simp_rw [hc_neg] at h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Remark 1 $L^1$ Estimate (0.6) -/

private lemma norm_poissonKernelAlpha_eq_sq {α : ℝ} {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) (φ : ℝ) :
    ‖poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))‖ =
      (1 - ‖z‖ ^ 2) ^ (α + 1) *
        ‖(1 - z * Complex.exp (-Complex.I * φ)) ^ (-((α / 2 + 1 : ℝ) : ℂ))‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hw2_pos : 0 < 1 - ‖z‖ ^ 2 := by
    simpa only [one_mul] using one_sub_mul_norm_sq_pos hz ⟨zero_le_one, le_rfl⟩
  let w : ℂ := z * Complex.exp (-Complex.I * φ)
  have hw_norm : ‖w‖ = ‖z‖ := by rw [norm_mul, norm_exp_neg_I_mul, mul_one]
  have h1w_pos : 0 < ‖1 - w‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hw_norm] at hsub; linarith
  have hstar : ‖1 - star w‖ = ‖1 - w‖ := by
    rw [show (1 - star w : ℂ) = star (1 - w) by simp, norm_star]
  change ‖poissonKernelAlpha α w‖ =
    (1 - ‖z‖ ^ 2) ^ (α + 1) * ‖(1 - w) ^ (-((α / 2 + 1 : ℝ) : ℂ))‖ ^ 2
  rw [poissonKernelAlpha_apply, hw_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hw2_pos.le _), norm_mul, Complex.norm_cpow_real, hstar,
    show ‖1 - w‖ * ‖1 - w‖ ^ (α + 1) = ‖1 - w‖ ^ (2 * (α / 2 + 1)) by
      nth_rw 1 [← Real.rpow_one ‖1 - w‖]
      rw [← Real.rpow_add h1w_pos]; congr 1; ring,
    show -((α / 2 + 1 : ℝ) : ℂ) = ((-(α / 2 + 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, ← Real.rpow_natCast (‖1 - w‖ ^ (-(α / 2 + 1))) 2,
    ← Real.rpow_mul h1w_pos.le, div_eq_mul_inv, ← Real.rpow_neg h1w_pos.le]
  congr 2; ring

private lemma negBinom_parseval_identity {a : ℝ} (ha : 0 < a) {z : ℂ} (hz1 : ‖z‖ < 1) :
    HasSum
      (fun m : ℕ ↦ (Real.Gamma (a + m) / (Real.Gamma a * (m.factorial : ℝ))) ^ 2 * (‖z‖ ^ 2) ^ m)
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 - z * Complex.exp (-Complex.I * φ)) ^ (-(a : ℂ))‖ ^ 2) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (1 - z * fourier (-1) x) ^ (-(a : ℂ))
  let d : ℤ → ℂ := fun i ↦
    if i ≤ 0 then ((Real.Gamma (a + (-i).toNat) /
      (Real.Gamma a * ((-i).toNat.factorial : ℝ)) : ℝ) : ℂ) * z ^ (-i).toNat else 0
  have hfour_pow (m : ℕ) (x : AddCircle (2 * Real.pi)) :
      (fourier (-1) x) ^ m = fourier (-(m : ℤ)) x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, neg_add, ← fourier_add]
  have hg_sum (x : AddCircle (2 * Real.pi)) : HasSum (fun i : ℤ ↦ fourier i x • d i) (g x) := by
    have hfx : ‖z * fourier (-1) x‖ < 1 := by
      simpa [norm_mul, fourier_apply, Circle.norm_coe] using hz1
    have hs := (Complex.hasSum_negBinom ha hfx).congr_fun fun m ↦ by
      rw [mul_pow, hfour_pow]
    refine (Function.Injective.hasSum_iff (f := fun i : ℤ ↦ fourier i x • d i)
      (g := fun m : ℕ ↦ -(m : ℤ)) (fun m n hmn ↦ by simpa using hmn) fun i hi ↦ ?_).mp ?_
    · have hgt : 0 < i := by
        by_contra hle; exact hi ⟨(-i).toNat, by dsimp; omega⟩
      simp [d, not_le.mpr hgt]
    · refine hs.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, d, neg_nonpos, Nat.cast_nonneg, ↓reduceIte, neg_neg,
        Int.toNat_natCast, smul_eq_mul]
      ring
  have hcoeff : fourierCoeff g = d := fourierCoeff_eq_of_hasSum hg_sum
  have hcont : Continuous g := by
    refine Continuous.cpow (continuous_const.sub (continuous_const.mul (map_continuous _)))
      continuous_const fun x ↦ ?_
    simpa only [Complex.ofReal_one, one_mul] using
      one_sub_mul_mem_slitPlane (w := z * fourier (-1) x)
        (by simpa [norm_mul, fourier_apply, Circle.norm_coe] using hz1) ⟨zero_le_one, le_rfl⟩
  have hbd (x : AddCircle (2 * Real.pi)) : ‖g x‖ ≤ (1 - ‖z‖) ^ (-a) := by
    dsimp only [g]
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    have hlow : 1 - ‖z‖ ≤ ‖1 - z * fourier (-1) x‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z * fourier (-1) x)
      simp only [norm_one, norm_mul, fourier_apply, Circle.norm_coe, mul_one] at h
      exact h
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hz1) hlow (by linarith)
  have hL2 : MemLp g 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hcont.aestronglyMeasurable ((1 - ‖z‖) ^ (-a)) (ae_of_all _ hbd)
  have hp := hasSum_sq_fourierCoeff hL2.toLp
  have hcoe : fourierCoeff (hL2.toLp g) = d :=
    (fourierCoeff_congr_ae hL2.coeFn_toLp).trans hcoeff
  have h_ae : (fun t ↦ ‖hL2.toLp g t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] fun t ↦ ‖g t‖ ^ 2 :=
    hL2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  have hint : ∫ t : AddCircle (2 * Real.pi), ‖hL2.toLp g t‖ ^ 2 ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g ↑φ‖ ^ 2 := by
    rw [integral_congr_ae h_ae, AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun x ↦ ‖g x‖ ^ 2), zero_add]
  have hint_g : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g ↑φ‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 - z * Complex.exp (-Complex.I * φ)) ^ (-(a : ℂ))‖ ^ 2 := by
    congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hf1 : fourier (T := 2 * Real.pi) (-1) (φ : AddCircle (2 * Real.pi)) =
        Complex.exp (-Complex.I * φ) := by
      rw [fourier_coe_apply]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    dsimp only [g]; rw [hf1]
  rw [hcoe, hint, hint_g] at hp
  refine (Function.Injective.hasSum_iff (f := fun i : ℤ ↦ ‖d i‖ ^ 2)
    (g := fun m : ℕ ↦ -(m : ℤ)) (fun m n hmn ↦ by simpa using hmn) fun i hi ↦ ?_).mpr hp
    |>.congr_fun fun m ↦ ?_
  · have hgt : 0 < i := by
      by_contra hle; exact hi ⟨(-i).toNat, by dsimp; omega⟩
    simp [d, not_le.mpr hgt]
  · simp only [Function.comp_apply, d, neg_nonpos, Nat.cast_nonneg, ↓reduceIte, neg_neg,
      Int.toNat_natCast, norm_mul, Complex.norm_real, norm_pow, mul_pow]
    have hcr_nn : 0 ≤ Real.Gamma (a + m) / (Real.Gamma a * (m.factorial : ℝ)) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (mul_nonneg (Real.Gamma_pos_of_pos ha).le (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg hcr_nn, ← pow_mul, mul_comm 2 m, pow_mul]

private lemma gamma_sq_ratio_mono_le {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) :
    (Real.Gamma (a + m) / Real.Gamma a) ^ 2 /
        ((m.factorial : ℝ) * (Real.Gamma (2 * a - 1 + m) / Real.Gamma (2 * a - 1))) ≤
      Real.Gamma (2 * a - 1) / (Real.Gamma a) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 2 * a - 1 := by linarith
  let r : ℕ → ℝ := fun n ↦ (Real.Gamma (a + n) / Real.Gamma a) ^ 2 /
    ((n.factorial : ℝ) * (Real.Gamma (2 * a - 1 + n) / Real.Gamma (2 * a - 1)))
  have hr_mono : Monotone r := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
    have hGb : 0 < Real.Gamma (2 * a - 1) := Real.Gamma_pos_of_pos hb0
    have hGan : 0 < Real.Gamma (a + n) := Real.Gamma_pos_of_pos (by positivity)
    have hGbn : 0 < Real.Gamma (2 * a - 1 + n) := Real.Gamma_pos_of_pos (by positivity)
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hratio : r (n + 1) =
        r n * (((n : ℝ) + a) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + (2 * a - 1)))) := by
      dsimp only [r]
      rw [show a + ↑(n + 1) = (a + n) + 1 by push_cast; ring,
        show 2 * a - 1 + ↑(n + 1) = (2 * a - 1 + n) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hGa.ne', hGb.ne', hGan.ne', hGbn.ne', hn_ne,
        (by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + (2 * a - 1) ≠ 0)]
      ring
    have hr_nn : 0 ≤ r n := div_nonneg (sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hGbn.le hGb.le))
    have hge1 : 1 ≤ ((n : ℝ) + a) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + (2 * a - 1))) := by
      rw [one_le_div (by positivity)]
      have hsq : ((n : ℝ) + a) ^ 2 - ((n : ℝ) + 1) * ((n : ℝ) + (2 * a - 1)) = (a - 1) ^ 2 := by
        ring
      linarith [sq_nonneg (a - 1)]
    rw [hratio]
    exact le_mul_of_one_le_right hr_nn hge1
  have hr_lim : Tendsto r atTop (𝓝 (Real.Gamma (2 * a - 1) / (Real.Gamma a) ^ 2)) := by
    let Q : ℝ → ℕ → ℝ := fun u n ↦ Real.Gamma ((n : ℝ) + u) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ u)
    have hQ_lim : Tendsto (fun n : ℕ ↦ (Real.Gamma (2 * a - 1) / (Real.Gamma a) ^ 2) *
        ((Q a n) ^ 2 / Q (2 * a - 1) n))
        atTop (𝓝 (Real.Gamma (2 * a - 1) / (Real.Gamma a) ^ 2)) := by
      simpa using tendsto_const_nhds.mul
        (((tendsto_Gamma_add_div_Gamma_mul_rpow ha0.le).pow 2).div
          (tendsto_Gamma_add_div_Gamma_mul_rpow hb0.le) one_ne_zero)
    refine hQ_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
    have hGb : Real.Gamma (2 * a - 1) ≠ 0 := (Real.Gamma_pos_of_pos hb0).ne'
    have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
    have hn_fact : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn.ne']
    have hpow_eq : (n : ℝ) ^ (2 * a) = (n : ℝ) * (n : ℝ) ^ (2 * a - 1) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1; ring
    have hpow_mul : ((n : ℝ) ^ a) ^ 2 = (n : ℝ) ^ (2 * a) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn.le]; ring_nf
    dsimp only [r, Q]
    rw [hn_fact, add_comm a (n : ℝ), add_comm (2 * a - 1) (n : ℝ)]
    calc (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2) *
          ((Real.Gamma ((n : ℝ) + a) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ a)) ^ 2 /
            (Real.Gamma ((n : ℝ) + (2 * a - 1)) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ (2 * a - 1))))
        = (Real.Gamma ((n : ℝ) + a) / Real.Gamma a) ^ 2 /
            ((n : ℝ) * Real.Gamma (n : ℝ) *
              (Real.Gamma ((n : ℝ) + (2 * a - 1)) / Real.Gamma (2 * a - 1))) *
            (((n : ℝ) * (n : ℝ) ^ (2 * a - 1)) / ((n : ℝ) ^ a) ^ 2) := by
          field_simp [hGa, hGb, hGn, (Real.rpow_pos_of_pos hn a).ne',
            (Real.rpow_pos_of_pos hn (2 * a - 1)).ne']
      _ = _ := by rw [hpow_mul, hpow_eq, div_self (by positivity), mul_one]
  exact hr_mono.ge_of_tendsto hr_lim m

/-- Remark 1 estimate (0.6) (L363--365): for $\alpha > -1$ and $z \in \mathbb{D}$,
$\frac{1}{2\pi}\int_0^{2\pi} |\mathcal{P}_\alpha(ze^{-i\varphi})|\,d\varphi
\le \frac{\Gamma(\alpha+1)}{\Gamma(\alpha/2+1)^2}$. -/
theorem integral_norm_poissonKernelAlpha_le {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ‖poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))‖ ≤
      Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have ha : 1 / 2 < α / 2 + 1 := by linarith
  have ha0 : 0 < α / 2 + 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hw2_pos : 0 < 1 - ‖z‖ ^ 2 := by
    simpa only [one_mul] using one_sub_mul_norm_sq_pos hz ⟨zero_le_one, le_rfl⟩
  have hparseval := negBinom_parseval_identity ha0 hz1
  have hint_eq : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ‖poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))‖ =
      ∑' m : ℕ, (1 - ‖z‖ ^ 2) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 + m) / (Real.Gamma (α / 2 + 1) * (m.factorial : ℝ))) ^ 2 *
          (‖z‖ ^ 2) ^ m := by
    simp_rw [norm_poissonKernelAlpha_eq_sq hz, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * Real.pi)⁻¹ _, mul_assoc,
      ← (hparseval.mul_left ((1 - ‖z‖ ^ 2) ^ (α + 1))).tsum_eq]
    congr 1; ext m; ring
  have hnb := (Real.hasSum_negBinom hα1 (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z])).mul_left
    ((1 - ‖z‖ ^ 2) ^ (α + 1))
  have hnb_sum : ∑' m : ℕ, (1 - ‖z‖ ^ 2) ^ (α + 1) *
      (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) * (‖z‖ ^ 2) ^ m =
      1 := by
    have h1 := hnb.tsum_eq
    rw [← Real.rpow_add hw2_pos, add_neg_cancel, Real.rpow_zero] at h1
    simpa [mul_assoc] using h1
  have hsum_lhs : Summable fun m : ℕ ↦ (1 - ‖z‖ ^ 2) ^ (α + 1) *
      (Real.Gamma (α / 2 + 1 + m) / (Real.Gamma (α / 2 + 1) * (m.factorial : ℝ))) ^ 2 *
        (‖z‖ ^ 2) ^ m :=
    (hparseval.summable.mul_left ((1 - ‖z‖ ^ 2) ^ (α + 1))).congr fun m ↦ by ring
  have hsum_rhs : Summable fun m : ℕ ↦ (Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2) *
      ((1 - ‖z‖ ^ 2) ^ (α + 1) *
        (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) * (‖z‖ ^ 2) ^ m) :=
    (hnb.summable.congr fun m ↦ by ring).mul_left _
  have hle_sum : ∀ m : ℕ,
      (1 - ‖z‖ ^ 2) ^ (α + 1) *
          (Real.Gamma (α / 2 + 1 + m) / (Real.Gamma (α / 2 + 1) * (m.factorial : ℝ))) ^ 2 *
          (‖z‖ ^ 2) ^ m ≤
        (Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2) * ((1 - ‖z‖ ^ 2) ^ (α + 1) *
          (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) *
          (‖z‖ ^ 2) ^ m) := by
    intro m
    have hratio := gamma_sq_ratio_mono_le ha m
    rw [show 2 * (α / 2 + 1) - 1 = α + 1 by ring] at hratio
    have hGa : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
    have hGα1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    have hGαm : Real.Gamma (α + 1 + m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have heq : (1 - ‖z‖ ^ 2) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 + m) / (Real.Gamma (α / 2 + 1) * (m.factorial : ℝ))) ^ 2 *
          (‖z‖ ^ 2) ^ m =
        ((Real.Gamma (α / 2 + 1 + m) / Real.Gamma (α / 2 + 1)) ^ 2 /
          ((m.factorial : ℝ) * (Real.Gamma (α + 1 + m) / Real.Gamma (α + 1)))) *
          ((1 - ‖z‖ ^ 2) ^ (α + 1) *
            (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) *
            (‖z‖ ^ 2) ^ m) := by
      field_simp [hGa, hGα1, hGαm, hm_ne]
    rw [heq]
    have hwt_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (α + 1) *
        (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) * (‖z‖ ^ 2) ^ m :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hw2_pos.le _)
        (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
          (mul_nonneg (Real.Gamma_pos_of_pos hα1).le (Nat.cast_nonneg _))))
        (pow_nonneg (sq_nonneg _) _)
    exact mul_le_mul_of_nonneg_right hratio hwt_nn
  rw [hint_eq]
  calc ∑' m : ℕ, (1 - ‖z‖ ^ 2) ^ (α + 1) *
        (Real.Gamma (α / 2 + 1 + m) / (Real.Gamma (α / 2 + 1) * (m.factorial : ℝ))) ^ 2 *
          (‖z‖ ^ 2) ^ m
      ≤ ∑' m : ℕ, (Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2) *
          ((1 - ‖z‖ ^ 2) ^ (α + 1) *
            (Real.Gamma (α + 1 + m) / (Real.Gamma (α + 1) * (m.factorial : ℝ))) *
            (‖z‖ ^ 2) ^ m) :=
        hsum_lhs.tsum_le_tsum hle_sum hsum_rhs
    _ = (Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2) * _ := tsum_mul_left
    _ = Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 := by rw [hnb_sum, mul_one]

end Papers.arxiv_2401_10434
