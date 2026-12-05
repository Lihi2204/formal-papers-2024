module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.NonlocalTerm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Continuity and Lower Bounds for `Ψ`: Lemma 2.2(ii)–(iii)

This module completes the proof of Lemma 2.2 of Shen, Squassina, and Zeng
(`arXiv:2402.12006`, Section 2.1, lines 607–699):
- Weak sequential convergence `u_n ⇀ u₀` in `H^s(ℝ³)` implies `∫ K |u_n - u₀|⁴ → 0`,
  `‖φ_{u_n} - φ_{u₀}‖_{L^{t,2}(ℝ³)} → 0`, `Ψ(u_n) → Ψ(u₀)`, norm convergence
  `fderiv ℝ Ψ (u_n) → fderiv ℝ Ψ u₀`, and `Ψ'(u_n)[ψ] → Ψ'(u₀)[ψ]` for all `ψ ∈ H^s(ℝ³)`.
- For every `α ∈ (0, 1)` and finite-dimensional subspace `Z₀ ≤ Z`, there exists `C_α > 0` such
  that every `u ∈ Y ⊔ Z₀` with `‖u‖_X = 1` and `‖Q u‖_X ≥ sin(arctan α)` satisfies `Ψ(u) ≥ C_α`.

## Main declarations

* `Papers.arxiv_2402_12006.tendsto_nonlocalFunctional_of_weak`: Lemma 2.2(ii), part 1 (`Ψ`).
* `Papers.arxiv_2402_12006.tendsto_fderiv_nonlocalFunctional_of_weak`: norm continuity of `Ψ'`
  along weakly convergent sequences.
* `Papers.arxiv_2402_12006.tendsto_nonlocalDeriv_of_weak`: Lemma 2.2(ii), part 2 (`Ψ'`).
* `Papers.arxiv_2402_12006.exists_pos_lower_bound_nonlocalFunctional`: Lemma 2.2(iii).

## Source correspondence

* `LMX24.tex` (`\subsection{Formulation of problem}`, lines 607–699):
  * Lemma 2.2(ii) `\label{Psi}` (lines 613–616): `tendsto_nonlocalFunctional_of_weak`,
    `tendsto_nonlocalDeriv_of_weak`.
  * Lemma 2.2(iii) `\label{Psi}` (lines 617–624): `exists_pos_lower_bound_nonlocalFunctional`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BesselPotentialSpace ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2402_12006

/-! ### Weak Continuity and Lower Bounds: Lemma 2.2(ii)–(iii) -/

section WeakContinuityAndCoercivity

/-- Strong convergence `∫ K (u_n - u₀)⁴ → 0` when `u_n ⇀ u₀` in `H^s(ℝ³)`, using local Rellich
compactness in `L⁴(B_m)` and the `L^{3/(4s-3)}` tail decay of `K`. -/
theorem tendsto_integral_weight_mul_sub_rpow_four_of_weak {s : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ ∫ x : R3, K x * (u n - u₀).toLp x ^ 4) atTop (𝓝 0) := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C_crit, hC_pos, hC_crit⟩ := PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm (E := R3)
    hs_pos hN (by linarith [two_lt_critExp hs₀ hs₁] : (2 : ℝ) ≤ critExp s) le_rfl
  set B : ℝ := (C_crit * (M + ‖u₀‖)) ^ 4 + 1
  have hB_pos : 0 < B := by positivity
  have hB_bd : ∀ n : ℕ,
      (eLpNorm (u n - u₀).toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4 ≤ B := fun n ↦ by
    have hnorm : ‖u n - u₀‖ ≤ M + ‖u₀‖ :=
      (norm_sub_le (u n) u₀).trans (add_le_add_left (hM (u n) (mem_range_self n)) _)
    have h1 : (eLpNorm (u n - u₀).toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤
        C_crit * ‖u n - u₀‖ := by
      have h' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC_crit (u n - u₀))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
        ENNReal.toReal_ofReal (norm_nonneg _)] at h'
    calc (eLpNorm (u n - u₀).toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4
        ≤ (C_crit * (M + ‖u₀‖)) ^ 4 := pow_le_pow_left₀ ENNReal.toReal_nonneg
            (h1.trans (mul_le_mul_of_nonneg_left hnorm hC_pos.le)) 4
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  set p₀ : ℝ := weightExp s
  have hp₀_pos : 0 < p₀ := by linarith [three_lt_weightExp hs₀ hs₁]
  have htail_eLp : Tendsto (fun m : ℕ ↦
      (eLpNorm ((ball (0 : R3) (m : ℝ))ᶜ.indicator K) (ENNReal.ofReal p₀) volume).toReal)
      atTop (𝓝 0) := by
    let F : ℕ → R3 → ℝ := fun m x ↦ |(ball (0 : R3) (m : ℝ))ᶜ.indicator K x| ^ p₀
    have hp0' : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀_pos).ne'
    have hK_p0 : MemLp K (ENNReal.ofReal p₀) volume := hK.1
    have hint_K : Integrable (fun x : R3 ↦ |K x| ^ p₀) volume := by
      have h := hK_p0.integrable_norm_rpow hp0' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp₀_pos.le] at h
    have hKm : ∀ m : ℕ, MemLp ((ball (0 : R3) (m : ℝ))ᶜ.indicator K) (ENNReal.ofReal p₀) volume :=
      fun m ↦ hK_p0.indicator
        (MeasurableSet.nullMeasurableSet
          (isOpen_ball (x := (0 : R3)) (ε := (m : ℝ))).measurableSet.compl)
    have hFm_int : ∀ m : ℕ, Integrable (F m) volume := fun m ↦ by
      have h := (hKm m).integrable_norm_rpow hp0' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp₀_pos.le] at h
    have hF_int : Tendsto (fun m : ℕ ↦ ∫ x : R3, F m x) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x : R3 ↦ |K x| ^ p₀)
        (fun m ↦ (hFm_int m).aestronglyMeasurable)
        hint_K
        (fun m ↦ .of_forall fun x ↦ by
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp₀_pos.le
          by_cases hx : x ∈ (ball (0 : R3) (m : ℝ))ᶜ
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, abs_nonneg])
        (.of_forall fun x ↦ by
          dsimp only [F]
          obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
          have hball : x ∈ ball (0 : R3) (m : ℝ) := by
            rw [mem_ball, dist_zero_right]
            exact hN.trans_le (Nat.cast_le.mpr hm)
          simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hball),
            Real.zero_rpow hp₀_pos.ne'])
    have hpow : Tendsto (fun m : ℕ ↦ (∫ x : R3, F m x) ^ (1 / p₀)) atTop (𝓝 0) := by
      have h1p : 0 < 1 / p₀ := by positivity
      simpa only [Function.comp_def, Real.zero_rpow h1p.ne'] using
        (Real.continuous_rpow_const h1p.le).continuousAt.tendsto.comp hF_int
    refine hpow.congr fun m ↦ ?_
    have hF_norm : ∫ x : R3, F m x =
        ∫ x : R3, ‖(ball (0 : R3) (m : ℝ))ᶜ.indicator K x‖ ^ p₀ := by
      simp only [F, Real.norm_eq_abs]
    rw [hF_norm]
    exact (integral_rpow_inv_eq_eLpNorm_toReal hp₀_pos
      (.of_forall fun _ ↦ norm_nonneg _) (hKm m).norm).trans
      (by rw [eLpNorm_norm _ (hKm m).aestronglyMeasurable])
  have hK_inf : ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
    have hlt : eLpNorm K ⊤ volume < ⊤ := hK.2.1.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hK.2.1.aestronglyMeasurable
    · exact hK.2.1.aestronglyMeasurable
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (htail_eLp.mul_const B) (ε / 2) (half_pos hε)
  have hm_tail :
      (eLpNorm ((ball (0 : R3) (m : ℝ))ᶜ.indicator K) (ENNReal.ofReal p₀) volume).toReal * B <
        ε / 2 := by
    have hnn : 0 ≤
        (eLpNorm ((ball (0 : R3) (m : ℝ))ᶜ.indicator K) (ENNReal.ofReal p₀) volume).toReal * B :=
      mul_nonneg ENNReal.toReal_nonneg hB_pos.le
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn, zero_mul] using hm m le_rfl
  set M_inf := (eLpNorm K ⊤ volume).toReal
  have hloc_tend : Tendsto
      (fun n ↦ M_inf * ∫ x in ball (0 : R3) (m : ℝ), |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ))
      atTop (𝓝 0) := by
    have h4 : Tendsto
        (fun n ↦ ∫ x in ball (0 : R3) (m : ℝ), |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ))
        atTop (𝓝 0) :=
      PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs_pos hN
        (by norm_num) (four_lt_critExp hs₀ hs₁) (m : ℝ) hw
    simpa only [mul_zero] using h4.const_mul M_inf
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hloc_tend (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ∫ x : R3, K x * (u n - u₀).toLp x ^ 4 :=
    integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hint_full :=
    (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1 (hK.2.2.mono fun _ h ↦ h.le) (u n - u₀)).1
  have hball_meas : MeasurableSet (ball (0 : R3) (m : ℝ)) := isOpen_ball.measurableSet
  have hsplit : (∫ x : R3, K x * (u n - u₀).toLp x ^ 4) =
      (∫ x in ball (0 : R3) (m : ℝ), K x * (u n - u₀).toLp x ^ 4) +
        ∫ x in (ball (0 : R3) (m : ℝ))ᶜ, K x * (u n - u₀).toLp x ^ 4 :=
    (integral_add_compl hball_meas hint_full).symm
  have hball_bd : ∫ x in ball (0 : R3) (m : ℝ), K x * (u n - u₀).toLp x ^ 4 ≤
      M_inf * ∫ x in ball (0 : R3) (m : ℝ), |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_full.integrableOn ?_ ?_
    · have h4mem : MemLp (fun x : R3 ↦ |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ)) 1
          (volume.restrict (ball (0 : R3) (m : ℝ))) := by
        have hmem_crit :
            MemLp (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal 4) volume := by
          have := PaperLib.RealFracSobolev.memLp_of_le_critExp hs_pos hN (by norm_num)
            (four_lt_critExp hs₀ hs₁).le (u n - u₀)
          refine this.ae_eq ?_
          filter_upwards [Lp.coeFn_sub (u n).toLp u₀.toLp] with x hx
          rw [PaperLib.RealFracSobolev.toLp_sub, hx, Pi.sub_apply]
        have h4 : Integrable (fun x : R3 ↦ |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ)) volume := by
          simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, ENNReal.ofReal_ofNat] using
            hmem_crit.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
        exact memLp_one_iff_integrable.mpr h4.integrableOn
      exact (memLp_one_iff_integrable.mp h4mem).const_mul M_inf
    · filter_upwards [ae_restrict_of_ae hK_inf, ae_restrict_of_ae hK.2.2,
        ae_restrict_of_ae (Lp.coeFn_sub (u n).toLp u₀.toLp)] with x hinf hKp hsub
      have hpow4 : (u n - u₀).toLp x ^ 4 = |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ) := by
        rw [PaperLib.RealFracSobolev.toLp_sub, hsub, Pi.sub_apply,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [hpow4]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (K x)).trans hinf) (by positivity)
  have hcompl_bd : ∫ x in (ball (0 : R3) (m : ℝ))ᶜ, K x * (u n - u₀).toLp x ^ 4 ≤
      (eLpNorm ((ball (0 : R3) (m : ℝ))ᶜ.indicator K) (ENNReal.ofReal p₀) volume).toReal * B := by
    let Kc : R3 → ℝ := (ball (0 : R3) (m : ℝ))ᶜ.indicator K
    have hKc_mem : MemLp Kc (ENNReal.ofReal (weightExp s)) volume :=
      hK.1.indicator hball_meas.compl.nullMeasurableSet
    have hKc_nn : 0 ≤ᵐ[volume] Kc := by
      filter_upwards [hK.2.2] with x hKp
      by_cases hx : x ∈ (ball (0 : R3) (m : ℝ))ᶜ
      · simp [Kc, Set.indicator_of_mem hx, hKp.le]
      · simp [Kc, Set.indicator_of_notMem hx]
    have hc_eq : ∫ x in (ball (0 : R3) (m : ℝ))ᶜ, K x * (u n - u₀).toLp x ^ 4 =
        ∫ x : R3, Kc x * (u n - u₀).toLp x ^ 4 := by
      rw [← integral_indicator hball_meas.compl]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (ball (0 : R3) (m : ℝ))ᶜ
      · simp [Kc, Set.indicator_of_mem hx]
      · simp [Kc, Set.indicator_of_notMem hx]
    rw [hc_eq]
    calc ∫ x : R3, Kc x * (u n - u₀).toLp x ^ 4
        ≤ (eLpNorm Kc (ENNReal.ofReal p₀) volume).toReal *
            (eLpNorm (u n - u₀).toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4 :=
          (integral_weight_mul_pow_four_le hs₀ hs₁ hKc_mem hKc_nn (u n - u₀)).2
      _ ≤ (eLpNorm Kc (ENNReal.ofReal p₀) volume).toReal * B :=
          mul_le_mul_of_nonneg_left (hB_bd n) ENNReal.toReal_nonneg
  have hloc_lt : M_inf * ∫ x in ball (0 : R3) (m : ℝ), |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ) <
      ε / 2 := by
    have hnn_loc :
        0 ≤ M_inf * ∫ x in ball (0 : R3) (m : ℝ), |(u n).toLp x - u₀.toLp x| ^ (4 : ℝ) :=
      mul_nonneg ENNReal.toReal_nonneg (setIntegral_nonneg hball_meas fun _ _ ↦ by positivity)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn_loc] using hN₀ n hn
  linarith

private lemma tendsto_besselNorm_phiOf_sub_zero_of_weak {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C4, hC4_pos, hC4⟩ := exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK
  set M_inf := (eLpNorm K ⊤ volume).toReal
  set R4 : ℝ := C4 * (M + ‖u₀‖) ^ 4 + 1
  have hR4_pos : 0 < R4 := by positivity
  have hsub_tend := tendsto_integral_weight_mul_sub_rpow_four_of_weak hs₀ hs₁ hK hw
  have hbd_sq : ∀ n : ℕ,
      besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀) ≤
        Real.sqrt M_inf *
          ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * R4 ^ (1 / 4 : ℝ)) :=
      fun n ↦ by
    have hdiff_eq : phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀ =
        phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) (u n + u₀) := by
      rw [← phiOfBilin_self, ← phiOfBilin_self, map_sub, sub_apply,
        map_add, map_add, phiOfBilin_symm hs₀ hs₁ ht₀ hK (u n) u₀]
      abel
    rw [hdiff_eq]
    have h1 := besselNorm_phiOfBilin_le hs₀ hs₁ ht₀ hK (u n - u₀) (u n + u₀)
    have hsum_bd : ∫ x : R3, K x * (u n + u₀).toLp x ^ 4 ≤ R4 := by
      calc ∫ x : R3, K x * (u n + u₀).toLp x ^ 4 ≤ C4 * ‖u n + u₀‖ ^ 4 := hC4 (u n + u₀)
        _ ≤ C4 * (M + ‖u₀‖) ^ 4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (u n) u₀).trans
              (add_le_add_left (hM (u n) (mem_range_self n)) _)) 4) hC4_pos.le
        _ ≤ R4 := le_add_of_nonneg_right zero_le_one
    have h2 : (∫ x : R3, K x * (u n + u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) ≤ R4 ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow
        (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity)))
        hsum_bd (by norm_num)
    have hnn : 0 ≤ (∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_nonneg
      (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))) (1 / 4 : ℝ)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 hnn) (Real.sqrt_nonneg _))
  have hrhs_zero : Tendsto (fun n : ℕ ↦
      Real.sqrt M_inf *
        ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * R4 ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp
          hsub_tend
    simpa only [zero_mul, mul_zero] using (hsq.mul_const (R4 ^ (1 / 4 : ℝ))).const_mul _
  exact squeeze_zero (fun _ ↦ besselNorm_nonneg _) hbd_sq hrhs_zero

/-- Lemma 2.2(ii), part 1: `Ψ` is weakly sequentially continuous on `H^s(ℝ³)`. -/
theorem tendsto_nonlocalFunctional_of_weak {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ nonlocalFunctional hs₀ hs₁ ht₀ hK (u n)) atTop
      (𝓝 (nonlocalFunctional hs₀ hs₁ ht₀ hK u₀)) := by
  have hdiff := tendsto_besselNorm_phiOf_sub_zero_of_weak hs₀ hs₁ ht₀ hK hw
  have hbn_tend : Tendsto (fun n ↦ besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n))) atTop
      (𝓝 (besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff
    change |besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n)) - besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀)| ≤
      besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀)
    rw [besselNorm_def, besselNorm_def, besselNorm_def, PaperLib.RealFracSobolev.toBessel_sub]
    exact abs_norm_sub_norm_le _ _
  simpa only [nonlocalFunctional_eq_besselNorm_sq] using hbn_tend.pow 2

/-- Norm convergence of the Fréchet derivative `Ψ'(u_n) → Ψ'(u₀)` along weakly convergent
sequences in `H^s(ℝ³)`. -/
theorem tendsto_fderiv_nonlocalFunctional_of_weak {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) (u n)) atTop
      (𝓝 (fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) u₀)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C4, hC4_pos, hC4⟩ := exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK
  obtain ⟨C_lin, hC_lin_pos, hbilin_norm⟩ := exists_besselNorm_phiOfBilin_le_mul_norm hs₀ hs₁ ht₀ hK
  set M_inf := (eLpNorm K ⊤ volume).toReal
  have hzero_op : Tendsto (fun n : ℕ ↦
      4 * (besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀) * (C_lin * M) +
        besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀) *
          (Real.sqrt M_inf *
            ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) *
              C4 ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
    have h1 := (tendsto_besselNorm_phiOf_sub_zero_of_weak hs₀ hs₁ ht₀ hK hw).mul_const (C_lin * M)
    have h2' : Tendsto (fun n : ℕ ↦
        (∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have hsub := tendsto_integral_weight_mul_sub_rpow_four_of_weak hs₀ hs₁ hK hw
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hsub
    have h2 := ((h2'.mul_const (C4 ^ (1 / 4 : ℝ))).const_mul (Real.sqrt M_inf)).const_mul
      (besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀))
    simpa only [add_zero, mul_zero, zero_mul] using (h1.add h2).const_mul 4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero_op
  rw [(hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK (u n)).fderiv,
    (hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK u₀).fderiv]
  have hM_nn : 0 ≤ M := (norm_nonneg (u n)).trans (hM (u n) (mem_range_self n))
  have hpow_nn : 0 ≤ (∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_nonneg
    (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))) (1 / 4 : ℝ)
  have hbd_nn : 0 ≤ 4 *
      (besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀) * (C_lin * M) +
        besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀) * (Real.sqrt M_inf *
          ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)))) :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (besselNorm_nonneg _) (mul_nonneg hC_lin_pos.le hM_nn))
      (mul_nonneg (besselNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg hpow_nn (Real.rpow_nonneg hC4_pos.le _)))))
  refine ContinuousLinearMap.opNorm_le_bound _ hbd_nn fun w ↦ ?_
  rw [sub_apply, nonlocalDerivCLM_apply, nonlocalDerivCLM_apply,
    nonlocalDeriv_eq_four_besselInner, nonlocalDeriv_eq_four_besselInner]
  have hbsub : ∀ (a b c : Lt2 t),
      besselInner (a - b) c = besselInner a c - besselInner b c := fun a b c ↦ by
    rw [sub_eq_add_neg, besselInner_add_left, ← neg_one_smul ℝ b, besselInner_smul_left]
    ring
  have hbsubr : ∀ (a b c : Lt2 t),
      besselInner a (b - c) = besselInner a b - besselInner a c := fun a b c ↦ by
    rw [sub_eq_add_neg, besselInner_add_right, ← neg_one_smul ℝ c, besselInner_smul_right]
    ring
  have hde :
      4 * besselInner (phiOf hs₀ hs₁ ht₀ hK (u n)) (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w) -
        4 * besselInner (phiOf hs₀ hs₁ ht₀ hK u₀) (phiOfBilin hs₀ hs₁ ht₀ hK u₀ w) =
      4 * (besselInner (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀)
          (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w) +
        besselInner (phiOf hs₀ hs₁ ht₀ hK u₀) (phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) w)) := by
    rw [hbsub, map_sub, sub_apply, hbsubr]
    ring
  rw [hde, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hA : |besselInner (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀)
      (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w)| ≤
      besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀) * (C_lin * M) * ‖w‖ := by
    have hb := abs_besselInner_le (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀)
      (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w)
    have hbw := hbilin_norm (u n) w
    have hun : ‖u n‖ ≤ M := hM (u n) (mem_range_self n)
    have hbw' : besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w) ≤ C_lin * M * ‖w‖ :=
      hbw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hun hC_lin_pos.le) (norm_nonneg w))
    calc |besselInner _ _| ≤ besselNorm _ * besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK (u n) w) := hb
      _ ≤ besselNorm _ * (C_lin * M * ‖w‖) :=
          mul_le_mul_of_nonneg_left hbw' (besselNorm_nonneg _)
      _ = besselNorm _ * (C_lin * M) * ‖w‖ := by ring
  have hB : |besselInner (phiOf hs₀ hs₁ ht₀ hK u₀)
      (phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) w)| ≤
      besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀) *
        (Real.sqrt M_inf *
          ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ))) * ‖w‖ := by
    have hb := abs_besselInner_le (phiOf hs₀ hs₁ ht₀ hK u₀)
      (phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) w)
    have hbw := besselNorm_phiOfBilin_le hs₀ hs₁ ht₀ hK (u n - u₀) w
    have hw4 : (∫ x : R3, K x * w.toLp x ^ 4) ^ (1 / 4 : ℝ) ≤ C4 ^ (1 / 4 : ℝ) * ‖w‖ := by
      calc (∫ x : R3, K x * w.toLp x ^ 4) ^ (1 / 4 : ℝ)
          ≤ (C4 * ‖w‖ ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow
              (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity)))
              (hC4 w) (by norm_num)
        _ = C4 ^ (1 / 4 : ℝ) * ‖w‖ := by
            rw [Real.mul_rpow hC4_pos.le (pow_nonneg (norm_nonneg w) 4),
              show ‖w‖ ^ 4 = ‖w‖ ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (norm_nonneg w)]
            norm_num
    have hbw' : besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) w) ≤
        Real.sqrt M_inf *
          ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) * ‖w‖ := by
      refine hbw.trans ?_
      rw [mul_assoc (Real.sqrt M_inf), mul_assoc _ _ ‖w‖]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left hw4 (Real.rpow_nonneg
        (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))) _)
    calc |besselInner _ _| ≤ besselNorm _ * besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK (u n - u₀) w) :=
          hb
      _ ≤ besselNorm _ * (Real.sqrt M_inf *
          ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) * ‖w‖) :=
          mul_le_mul_of_nonneg_left hbw' (besselNorm_nonneg _)
      _ = _ := by ring
  calc 4 * |besselInner _ _ + besselInner _ _|
      ≤ 4 * (|besselInner _ _| + |besselInner _ _|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 4 * (besselNorm (phiOf hs₀ hs₁ ht₀ hK (u n) - phiOf hs₀ hs₁ ht₀ hK u₀) * (C_lin * M) * ‖w‖ +
          besselNorm (phiOf hs₀ hs₁ ht₀ hK u₀) * (Real.sqrt M_inf *
            ((∫ x : R3, K x * (u n - u₀).toLp x ^ 4) ^ (1 / 4 : ℝ) *
              C4 ^ (1 / 4 : ℝ))) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ = _ := by ring

/-- Lemma 2.2(ii), part 2: directional derivatives `Ψ'(u_n)[ψ] → Ψ'(u₀)[ψ]` along weakly
convergent sequences in `H^s(ℝ³)`. -/
theorem tendsto_nonlocalDeriv_of_weak {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) (ψ : Hs s) :
    Tendsto (fun n ↦ nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) ψ) atTop
      (𝓝 (nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ ψ)) := by
  have heval := (ContinuousLinearMap.apply ℝ ℝ ψ).continuous.tendsto
    (fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) u₀) |>.comp
      (tendsto_fderiv_nonlocalFunctional_of_weak hs₀ hs₁ ht₀ hK hw)
  have hfun : (fun n : ℕ ↦ nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) ψ) =
      fun n ↦ (ContinuousLinearMap.apply ℝ ℝ ψ)
        (fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) (u n)) := by
    ext n
    rw [ContinuousLinearMap.apply_apply,
      (hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK (u n)).fderiv, nonlocalDerivCLM_apply]
  have hlim : nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ ψ =
      (ContinuousLinearMap.apply ℝ ℝ ψ) (fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) u₀) := by
    rw [ContinuousLinearMap.apply_apply, (hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK u₀).fderiv,
      nonlocalDerivCLM_apply]
  rw [hfun, hlim]
  exact heval

/-- Lemma 2.2(iii): for any `α ∈ (0, 1)` and finite-dimensional subspace `Z₀ ≤ Z`, there exists
`C_α > 0` such that every `u ∈ Y ⊔ Z₀` with `‖u‖_X = 1` and `‖Q u‖_X ≥ sin(arctan α)` satisfies
`Ψ(u) ≥ C_α`. -/
theorem exists_pos_lower_bound_nonlocalFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (Z₀ : Submodule ℝ (Hs s)) [FiniteDimensional ℝ Z₀]
    (hZ₀ : Z₀ ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) :
    ∃ C_α : ℝ, 0 < C_α ∧
      ∀ u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀,
        specNorm s V u = 1 →
        Real.sin (Real.arctan α) ≤ specNorm s V (posProj s V u) →
        C_α ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
  let γ : ℝ := Real.sin (Real.arctan α)
  have hγ_pos : 0 < γ := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact Real.arctan_pos.mpr hα₀
    · calc Real.arctan α < Real.arctan 1 := Real.arctan_strictMono hα₁
        _ = Real.pi / 4 := Real.arctan_one
        _ < Real.pi := by linarith [Real.pi_pos]
  let Upsilon : Set (Hs s) :=
    {v : Hs s | v ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀ ∧
      specNorm s V v = 1 ∧ γ ≤ specNorm s V (posProj s V v)}
  by_cases hne : Upsilon.Nonempty
  · set C_α : ℝ := sInf (nonlocalFunctional hs₀ hs₁ ht₀ hK '' Upsilon)
    have hbdd : BddBelow (nonlocalFunctional hs₀ hs₁ ht₀ hK '' Upsilon) :=
      ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK v⟩
    have hC_nn : 0 ≤ C_α := Real.sInf_nonneg fun _ ⟨v, _, hv⟩ ↦
      hv ▸ nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK v
    have hC_pos : 0 < C_α := by
      by_contra hle
      have hC_zero : C_α = 0 := le_antisymm (not_lt.mp hle) hC_nn
      have hv_seq : ∀ n : ℕ, ∃ v ∈ Upsilon,
          nonlocalFunctional hs₀ hs₁ ht₀ hK v < 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨y, ⟨v, hv_mem, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (hne.image _)
          (by rw [hC_zero]; positivity : C_α < C_α + 1 / ((n : ℝ) + 1))
        exact ⟨v, hv_mem, by linarith⟩
      choose v hv_mem hv_lt using hv_seq
      obtain ⟨c₁, _, hc₁_pos, _, h_equiv⟩ := exists_specNorm_equiv hV
      have hv_bd : ∀ n : ℕ, ‖v n‖ ≤ 1 / c₁ := fun n ↦ by
        calc ‖v n‖ ≤ specNorm s V (v n) / c₁ := (le_div_iff₀' hc₁_pos).mpr (h_equiv (v n)).1
          _ = 1 / c₁ := by rw [(hv_mem n).2.1]
      obtain ⟨v₀, φ, hφ, hw⟩ :=
        PaperLib.RealFracSobolev.exists_weak_tendsto_subseq ⟨1 / c₁, hv_bd⟩
      have hQv_mem : ∀ n : ℕ, posProj s V (v n) ∈ Z₀ := fun n ↦ by
        have hmem := (hv_mem n).1
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨y, ⟨y₀, rfl⟩, z, hz, hyz⟩
        have hQz : posProj s V z = z := by
          obtain ⟨w, hw_eq⟩ := hZ₀ hz
          rw [← hw_eq]
          exact posProj_posProj hV w
        have hy0 : posProj s V ((negProj s V : Hs s →ₗ[ℝ] Hs s) y₀) = 0 := posProj_negProj hV y₀
        rw [← hyz, map_add, hy0, zero_add, hQz]
        exact hz
      let q : ℕ → Z₀ := fun n ↦ ⟨posProj s V (v (φ n)), hQv_mem (φ n)⟩
      have hq_bdd : ∀ n : ℕ,
          q n ∈ Metric.closedBall (0 : Z₀) (‖posProj s V‖ * (1 / c₁)) := fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖posProj s V (v (φ n))‖ ≤ ‖posProj s V‖ * (1 / c₁)
        exact ((posProj s V).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hv_bd (φ n)) (norm_nonneg _))
      have : ProperSpace Z₀ := FiniteDimensional.proper ℝ Z₀
      obtain ⟨z₀, -, ψ, hψ, hqz⟩ :=
        (isCompact_closedBall (0 : Z₀) (‖posProj s V‖ * (1 / c₁))).isSeqCompact hq_bdd
      have hQv_strong : Tendsto (fun n ↦ posProj s V (v (φ (ψ n)))) atTop (𝓝 (z₀ : Hs s)) :=
        continuous_subtype_val.tendsto z₀ |>.comp hqz
      have hw_sub : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (v (φ (ψ n)))) atTop
          (𝓝 (toWeakSpace ℝ (Hs s) v₀)) := hw.comp hψ.tendsto_atTop
      have hQv_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (posProj s V (v (φ (ψ n))))) atTop
          (𝓝 (toWeakSpace ℝ (Hs s) (posProj s V v₀))) := by
        rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw_sub ⊢
        intro f
        simpa only [ContinuousLinearMap.comp_apply] using hw_sub (f.comp (posProj s V))
      have hQv_weak' : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (posProj s V (v (φ (ψ n))))) atTop
          (𝓝 (toWeakSpace ℝ (Hs s) (z₀ : Hs s))) := by
        rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro f
        exact (f.continuous.tendsto (z₀ : Hs s)).comp hQv_strong
      have hQv_eq : posProj s V v₀ = (z₀ : Hs s) := by
        rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hQv_weak hQv_weak'
        have hdiff0 : ⟪posProj s V v₀ - (z₀ : Hs s), posProj s V v₀ - (z₀ : Hs s)⟫_ℝ = 0 := by
          let f := innerSL ℝ (posProj s V v₀ - (z₀ : Hs s))
          have h1 := hQv_weak f
          have h2 := hQv_weak' f
          have heq := tendsto_nhds_unique h1 h2
          simp only [f, innerSL_apply_apply] at heq
          rw [inner_sub_right, heq, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff0)
      have hspec_lim : Tendsto (fun n ↦ specNorm s V (posProj s V (v (φ (ψ n))))) atTop
          (𝓝 (specNorm s V (posProj s V v₀))) := by
        rw [hQv_eq]
        exact ((sqrtAbsFormOperator s V).continuous.norm.tendsto _).comp hQv_strong
      have hspec_ge : γ ≤ specNorm s V (posProj s V v₀) :=
        ge_of_tendsto hspec_lim (.of_forall fun n ↦ (hv_mem (φ (ψ n))).2.2)
      have hpsi_zero : nonlocalFunctional hs₀ hs₁ ht₀ hK v₀ = 0 := by
        have h1 := tendsto_nonlocalFunctional_of_weak hs₀ hs₁ ht₀ hK hw_sub
        have h2 : Tendsto (fun n : ℕ ↦ nonlocalFunctional hs₀ hs₁ ht₀ hK (v (φ (ψ n))))
            atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK _)
            (fun n ↦ (hv_lt (φ (ψ n))).le) ?_
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
        exact tendsto_nhds_unique h1 h2
      have hv0 : v₀ = 0 := eq_zero_of_nonlocalFunctional_eq_zero hs₀ hs₁ ht₀ hK hpsi_zero
      rw [hv0, map_zero, specNorm_zero] at hspec_ge
      linarith
    exact ⟨C_α, hC_pos, fun u hu hnorm hQ ↦
      csInf_le hbdd ⟨u, show u ∈ Upsilon from ⟨hu, hnorm, hQ⟩, rfl⟩⟩
  · refine ⟨1, zero_lt_one, fun u hu hnorm hQ ↦ ?_⟩
    exact False.elim (hne ⟨u, hu, hnorm, hQ⟩)

end WeakContinuityAndCoercivity

end Papers.arxiv_2402_12006
