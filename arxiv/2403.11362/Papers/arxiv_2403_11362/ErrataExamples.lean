module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v2), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11362.Admissibility

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Counterexamples for Admissibility and Cone Symmetry

This module provides a formal counterexample
(`erratum_admissibility_requires_hermitian_symmetry`) showing the necessity of the
Hermitian/reflection symmetry assumption $|\hat{\psi}(-\eta)| = |\hat{\psi}(\eta)|$ used in
Appendix D (`arXiv:2403.11362v2`, following Eq. 74, line 827 of `manuscript.tex`) to equate the
directional scale-boost integrals over $\mathcal{C}_+^{\mathrm{near}}$ and
$\mathcal{C}_-^{\mathrm{near}}$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362

private noncomputable def cexBump : ContDiffBump (mkST 2 0) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma cex_ball_pos :
    ∀ η ∈ Metric.ball (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
  intro η hη
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)] at hη
  have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
        (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [mkST_def, Real.dist_eq]
    linarith
  have h0sq : (η 0 - 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
  have h1sq : (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
  have h0_abs : |η 0 - 2| < 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
  have h1_abs : |η 1| < 1 / 2 := by
    have : |η 1 - 0| < 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
    simpa using this
  rw [abs_lt] at h0_abs h1_abs
  rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma cex_closedBall_pos :
    ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
  intro η hη
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
  have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
        (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [mkST_def, Real.dist_eq]
    linarith [hη.2]
  have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
  have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
  have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
  have h1_abs : |η 1| ≤ 1 / 2 := by
    have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
    simpa using this
  rw [abs_le] at h0_abs h1_abs
  rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma abs_lt_one_of_abs_sinh_le_half {x : ℝ} (hx : |Real.sinh x| ≤ 1 / 2) :
    |x| < 1 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · exact not_le.mp fun hle ↦ by
      have h1 : (2 : ℝ) ≤ Real.exp (-x) := le_trans hexp1 (Real.exp_le_exp.mpr (by linarith))
      have h2 : Real.exp x ≤ 1 / 2 := le_trans (Real.exp_le_exp.mpr hle) hexp_neg1
      have hs : Real.sinh x ≤ -(3 / 4) := by
        rw [Real.sinh_eq]
        linarith
      linarith [(abs_le.mp hx).1]
  · exact not_le.mp fun hle ↦ by
      have h1 : (2 : ℝ) ≤ Real.exp x := le_trans hexp1 (Real.exp_le_exp.mpr hle)
      have h2 : Real.exp (-x) ≤ 1 / 2 := le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_neg1
      have hs : 3 / 4 ≤ Real.sinh x := by
        rw [Real.sinh_eq]
        linarith
      linarith [(abs_le.mp hx).2]

private lemma cex_integrableOn_posNearFieldCone {ψ_fn : SpaceTime → ℂ}
    (h𝓕ψ : ∀ η : SpaceTime, 𝓕 ψ_fn η = (cexBump η : ℂ))
    {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
  let g_q : ℝ × ℝ → ℝ := fun q ↦
    ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1
  let a₀ := coneScale ξ
  let θ₀ := coneBoost ξ
  have ha₀ : 0 < a₀ := by
    rcases hξ with ⟨hk, hω⟩
    rw [abs_lt] at hω
    exact Real.sqrt_pos.mpr (by nlinarith)
  let K : Set (ℝ × ℝ) := Icc (1 / a₀) (3 / a₀) ×ˢ Icc (θ₀ - 1) (θ₀ + 1)
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    intro q hq
    exact ⟨lt_of_lt_of_le (one_div_pos.mpr ha₀) hq.1.1, mem_univ _⟩
  have hK_lt : (volume.prod volume) K < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hg_meas : Measurable g_q := by
    have hact_cont : Continuous
        (fun q : ℝ × ℝ ↦ matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
      have heq : (fun q : ℝ × ℝ ↦ matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) =
          fun q : ℝ × ℝ ↦
            mkST (q.1 * (Real.cosh q.2 * ξ 0 - Real.sinh q.2 * ξ 1))
              (q.1 * (-Real.sinh q.2 * ξ 0 + Real.cosh q.2 * ξ 1)) := by
        funext q
        apply spaceTime_ext
        · rw [dilationBoostMatrix_transpose, matAction_zero, dilationBoostMatrix_def]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mkST_zero]
          ring
        · rw [dilationBoostMatrix_transpose, matAction_one, dilationBoostMatrix_def]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mkST_one]
          ring
      rw [heq]
      refine Continuous.comp ?_ ?_
      · exact ContinuousLinearMap.continuous
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv :
            (Fin 2 → ℝ) →L[ℝ] SpaceTime)
      · refine continuous_pi fun i ↦ ?_
        fin_cases i <;> dsimp <;> fun_prop
    have hb_meas : Measurable (fun q : ℝ × ℝ ↦
        (cexBump (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)) ^ 2 / q.1) :=
      ((cexBump.continuous.comp hact_cont).measurable.pow_const 2).div measurable_fst
    have hg_eq : g_q = fun q : ℝ × ℝ ↦
        (cexBump (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)) ^ 2 / q.1 := by
      funext q
      dsimp only [g_q]
      rw [h𝓕ψ, Complex.norm_real, Real.norm_of_nonneg (cexBump.nonneg' _)]
    rw [hg_eq]
    exact hb_meas
  have hbound_K : ∀ q ∈ K, ‖g_q q‖ ≤ a₀ := by
    intro q hq
    have hq1_pos : 0 < q.1 := lt_of_lt_of_le (one_div_pos.mpr ha₀) hq.1.1
    have hq1_ge : 1 / a₀ ≤ q.1 := hq.1.1
    have hnum : ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 ≤ 1 := by
      rw [h𝓕ψ, Complex.norm_real, Real.norm_of_nonneg (cexBump.nonneg' _)]
      nlinarith [cexBump.nonneg' (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ),
        cexBump.le_one (x := matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)]
    have hg_nonneg : 0 ≤ g_q q := div_nonneg (sq_nonneg _) hq1_pos.le
    rw [Real.norm_of_nonneg hg_nonneg]
    calc g_q q ≤ 1 / q.1 := div_le_div_of_nonneg_right hnum hq1_pos.le
      _ ≤ 1 / (1 / a₀) := one_div_le_one_div_of_le (one_div_pos.mpr ha₀) hq1_ge
      _ = a₀ := one_div_one_div a₀
  have hint_K : IntegrableOn g_q K (volume.prod volume) :=
    IntegrableOn.of_bound hK_lt hg_meas.aestronglyMeasurable a₀
      (ae_restrict_of_forall_mem hK_meas hbound_K)
  have hind_eq : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator g_q = K.indicator g_q := by
    ext q
    by_cases hqK : q ∈ K
    · rw [Set.indicator_of_mem hqK, Set.indicator_of_mem (hK_sub hqK)]
    · rw [Set.indicator_of_notMem hqK]
      by_cases hqS : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
      · rw [Set.indicator_of_mem hqS]
        have hq1 : 0 < q.1 := hqS.1
        set η : SpaceTime := matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ
        have hnot_ball : η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
          intro hmem
          have hmem' := hmem
          rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)] at hmem'
          have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
              (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
            rw [Fin.sum_univ_two]
            simp [mkST_def, Real.dist_eq]
          have h0sq : (η 0 - 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (η 1 - 0)]
          have h1sq : (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (η 0 - 2)]
          have h0_abs : |η 0 - 2| < 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
          have h1_abs : |η 1| < 1 / 2 := by
            have : |η 1 - 0| < 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
            simpa using this
          rw [abs_lt] at h0_abs h1_abs
          have hmink_lo : (1 : ℝ) ≤ η 0 ^ 2 - η 1 ^ 2 := by nlinarith
          have hmink_hi : η 0 ^ 2 - η 1 ^ 2 ≤ 9 := by nlinarith
          have hscale_lo : 1 ≤ coneScale η := by
            change 1 ≤ Real.sqrt (η 0 ^ 2 - η 1 ^ 2)
            simpa using Real.sqrt_le_sqrt hmink_lo
          have hscale_hi : coneScale η ≤ 3 := by
            change Real.sqrt (η 0 ^ 2 - η 1 ^ 2) ≤ 3
            have : Real.sqrt (η 0 ^ 2 - η 1 ^ 2) ≤ Real.sqrt (3 ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
            simpa using this
          have hscale_eq : coneScale η = q.1 * a₀ := by
            dsimp [η, a₀]
            rw [dilationBoostMatrix_transpose, coneScale_dilationBoost hq1 q.2 ξ]
          have hq1_mem : q.1 ∈ Icc (1 / a₀) (3 / a₀) := by
            refine ⟨(div_le_iff₀ ha₀).mpr ?_, (le_div_iff₀ ha₀).mpr ?_⟩ <;> linarith
          have hboost_eq : coneBoost η = θ₀ - q.2 := by
            dsimp [η, θ₀]
            rw [dilationBoostMatrix_transpose, coneBoost_dilationBoost hq1 q.2 hξ]
          have hη_pos : η ∈ posNearFieldCone := cex_ball_pos η hmem
          have hinv1 : coneScale η * Real.sinh (coneBoost η) = η 1 := by
            have hci :=
              congrArg (fun v : SpaceTime ↦ v 1) (coneInverse_coneScale_coneBoost hη_pos)
            simpa [coneInverse_def] using hci
          have hsinh_le : |Real.sinh (coneBoost η)| ≤ 1 / 2 := by
            have hsinh_eq : |Real.sinh (coneBoost η)| = |η 1| / coneScale η := by
              have hsc_pos : 0 < coneScale η := by linarith
              rw [← abs_of_pos hsc_pos, ← abs_div, ← hinv1, mul_div_cancel_left₀ _ hsc_pos.ne']
            rw [hsinh_eq]
            calc |η 1| / coneScale η ≤ (1 / 2) / 1 := by
                  refine div_le_div₀ (by norm_num) ?_ zero_lt_one hscale_lo
                  rw [abs_le]
                  exact ⟨by linarith, by linarith⟩
              _ = 1 / 2 := div_one _
          have hboost_abs : |coneBoost η| < 1 := abs_lt_one_of_abs_sinh_le_half hsinh_le
          have hq2_mem : q.2 ∈ Icc (θ₀ - 1) (θ₀ + 1) := by
            rw [hboost_eq, abs_lt] at hboost_abs
            exact ⟨by linarith, by linarith⟩
          exact hqK ⟨hq1_mem, hq2_mem⟩
        have hb0 : cexBump η = 0 :=
          Function.notMem_support.mp (by rw [cexBump.support_eq]; exact hnot_ball)
        dsimp only [g_q]
        rw [show matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ = η from rfl, h𝓕ψ, hb0]
        simp
      · rw [Set.indicator_of_notMem hqS]
  rw [← integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ), hind_eq,
    integrable_indicator_iff hK_meas]
  exact hint_K

private lemma cex_neg_zero_integrand {ψ_fn : SpaceTime → ℂ}
    (hneg_cone : ∀ η ∈ negNearFieldCone, 𝓕 ψ_fn η = 0)
    {ξ : SpaceTime} (hξ : ξ ∈ negNearFieldCone)
    {q : ℝ × ℝ} (hq : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :
    ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 = 0 := by
  have hneg_pos : -ξ ∈ posNearFieldCone :=
    ⟨by simp only [PiLp.neg_apply, neg_pos]; exact hξ.1,
     by simp only [PiLp.neg_apply, abs_neg]; exact hξ.2⟩
  have hact_pos : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) ∈ posNearFieldCone := by
    rw [dilationBoostMatrix_transpose]
    exact dilationBoost_mem_posNearFieldCone hq.1 q.2 hneg_pos
  have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
      -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
    apply spaceTime_ext
    · simp only [matAction_zero, PiLp.neg_apply]; ring
    · simp only [matAction_one, PiLp.neg_apply]; ring
  have hact_neg : matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ ∈ negNearFieldCone := by
    rw [hlin] at hact_pos
    rcases hact_pos with ⟨hk, hω⟩
    exact ⟨by simpa only [PiLp.neg_apply, neg_pos] using hk,
      by simpa only [PiLp.neg_apply, abs_neg] using hω⟩
  have h0 : 𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) = 0 :=
    hneg_cone _ hact_neg
  rw [h0, norm_zero, sq, zero_mul, zero_div]

private lemma cex_flip_integrableOn {ψ_fn : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
  refine (integrableOn_zero (μ := volume.prod volume)
    (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).congr_fun (fun q hq ↦ ?_)
    (measurableSet_Ioi.prod MeasurableSet.univ)
  dsimp only
  rw [fourier_farFieldFlip, ← matAction_dilationBoostTranspose_swapST,
    dilationBoostMatrix_transpose]
  have hmem : matAction (dilationBoostMatrix q.1 q.2) (swapST ξ) ∈ farFieldCone :=
    dilationBoost_mem_farFieldCone hq.1.ne' q.2 (swapST_mem_farFieldCone_iff.mpr hξ)
  rw [hcone _ hmem, norm_zero, sq, zero_mul, zero_div]

/-- Counterexample for Appendix D (`arXiv:2403.11362v2`, following Eq. 74, line 827 of
`manuscript.tex`): without assuming $|\hat{\psi}(-\eta)| = |\hat{\psi}(\eta)|$, there exists a
smooth, compactly-Fourier-supported near-field mother boostlet
$\psi \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$ whose Fourier transform is supported in
$\mathcal{C}_+^{\mathrm{near}}$ (vanishing on both $\mathcal{C}^{\mathrm{far}}$ and
$\mathcal{C}_-^{\mathrm{near}}$), with integrable directional scale-boost densities on
$\mathcal{C}^{\mathrm{near}}$, such that $\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) > 0$ on
$\mathcal{C}_+^{\mathrm{near}}$ whereas $\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) = 0$ on
$\mathcal{C}_-^{\mathrm{near}}$. -/
theorem erratum_admissibility_requires_hermitian_symmetry :
    ∃ (ψ_fn : SpaceTime → ℂ) (_ : Integrable ψ_fn volume) (_ : MemLp ψ_fn 2 volume),
      ContDiff ℝ (⊤ : ℕ∞) ψ_fn ∧
      HasCompactSupport (𝓕 ψ_fn) ∧
      Function.support (𝓕 ψ_fn) ⊆ posNearFieldCone ∧
      (∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0) ∧
      (∀ η ∈ negNearFieldCone, 𝓕 ψ_fn η = 0) ∧
      (∀ ξ ∈ posNearFieldCone,
        IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
        IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
        0 < coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ) ∧
      (∀ ξ ∈ negNearFieldCone,
        IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
        IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
        coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ = 0) := by
  let g : SchwartzMap SpaceTime ℂ :=
    HasCompactSupport.toSchwartzMap
      (f := fun η : SpaceTime ↦ (cexBump η : ℂ))
      (cexBump.hasCompactSupport.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp cexBump.contDiff)
  let g_inv : SchwartzMap SpaceTime ℂ := 𝓕⁻ g
  let ψ_fn : SpaceTime → ℂ := ⇑g_inv
  have hψ_int : Integrable ψ_fn volume := g_inv.integrable
  have hψ_lp : MemLp ψ_fn 2 volume := g_inv.memLp 2 volume
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_fn := g_inv.smooth ⊤
  have h𝓕ψ : ∀ η : SpaceTime, 𝓕 ψ_fn η = (cexBump η : ℂ) := by
    intro η
    have hcoe : (g_inv : SpaceTime → ℂ) = 𝓕⁻ (g : SpaceTime → ℂ) :=
      SchwartzMap.fourierInv_coe g
    have hinv_int : Integrable (𝓕 (g : SpaceTime → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe g]
      exact (𝓕 g).integrable
    have hinv : 𝓕 (𝓕⁻ (g : SpaceTime → ℂ)) = (g : SpaceTime → ℂ) :=
      g.continuous.fourier_fourierInv_eq g.integrable hinv_int
    change 𝓕 (g_inv : SpaceTime → ℂ) η = (g : SpaceTime → ℂ) η
    rw [hcoe]
    exact congrFun hinv η
  have h𝓕ψ_eq : 𝓕 ψ_fn = fun η : SpaceTime ↦ (cexBump η : ℂ) := funext h𝓕ψ
  have h𝓕ψ_supp : HasCompactSupport (𝓕 ψ_fn) := by
    rw [h𝓕ψ_eq]
    exact cexBump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsupp_pos : Function.support (𝓕 ψ_fn) ⊆ posNearFieldCone := by
    intro η hη
    rw [Function.mem_support, h𝓕ψ, Complex.ofReal_ne_zero] at hη
    exact cex_ball_pos η (cexBump.support_eq ▸ Function.mem_support.mpr hη)
  have hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0 := by
    intro η hη
    rw [h𝓕ψ]
    have hnot : η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := cex_ball_pos η hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hpos
      rw [farFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hpos.1] at hη
      linarith [hpos.2]
    have hsupp : η ∉ Function.support cexBump := by
      rw [cexBump.support_eq]
      exact hnot
    rw [Function.notMem_support.mp hsupp, Complex.ofReal_zero]
  have hneg_zero : ∀ η ∈ posNearFieldCone, 𝓕 ψ_fn (-η) = 0 := by
    intro η hη
    rw [h𝓕ψ]
    have hnot : -η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := cex_ball_pos (-η) hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hη hpos
      simp only [PiLp.neg_apply] at hpos
      linarith [hη.1, hpos.1]
    have hsupp : -η ∉ Function.support cexBump := by
      rw [cexBump.support_eq]
      exact hnot
    rw [Function.notMem_support.mp hsupp, Complex.ofReal_zero]
  have hneg_cone : ∀ η ∈ negNearFieldCone, 𝓕 ψ_fn η = 0 := by
    intro η hη
    have hneg_pos : -η ∈ posNearFieldCone := ⟨by simp [hη.1], by simpa using hη.2⟩
    simpa using hneg_zero (-η) hneg_pos
  have hpos_meas : MeasurableSet posNearFieldCone := by
    rw [posNearFieldCone_def]
    exact (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  have hΔ_pos : 0 < boostletAdmissibilityConst ψ_fn := by
    rw [boostletAdmissibilityConst_def]
    let f_int : SpaceTime → ℝ := fun η ↦ ‖𝓕 ψ_fn η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2)
    have hmeas_int : Measurable f_int := by
      refine Measurable.div ?_
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2))
      exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hψ_int).measurable.norm.pow_const 2)
    have hnonneg_fn : ∀ η ∈ posNearFieldCone, 0 ≤ f_int η := by
      intro η hη
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hη
      have hden : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      exact div_nonneg (sq_nonneg _) hden.le
    have hbound_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), ‖f_int η‖ ≤ 1 := by
      intro η hη
      have hη_mem : η ∈ Metric.closedBall (mkST 2 0) (1 / 2) := hη
      have hpos := cex_closedBall_pos η hη_mem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
      have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 0 - 2)]
      have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
      have h1_abs : |η 1| ≤ 1 / 2 := by
        have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
        simpa using this
      rw [abs_le] at h0_abs h1_abs
      have hden : 2 ≤ (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      have hnum : ‖𝓕 ψ_fn η‖ ^ 2 ≤ 1 := by
        rw [h𝓕ψ, Complex.norm_real, Real.norm_of_nonneg (cexBump.nonneg' η)]
        nlinarith [cexBump.nonneg' η, cexBump.le_one (x := η)]
      rw [Real.norm_of_nonneg (hnonneg_fn η (cex_closedBall_pos η hη_mem)),
        div_le_one (by linarith)]
      linarith
    have hint_cball : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 2)) volume :=
      IntegrableOn.of_bound (measure_closedBall_lt_top (x := mkST 2 0) (r := 1 / 2))
        hmeas_int.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_closedBall hbound_cball)
    have hind_eq : posNearFieldCone.indicator f_int =
        (Metric.closedBall (mkST 2 0) (1 / 2)).indicator f_int := by
      ext η
      by_cases hmem : η ∈ Metric.closedBall (mkST 2 0) (1 / 2)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (cex_closedBall_pos η hmem)]
      · rw [Set.indicator_of_notMem hmem]
        have hnot_ball : η ∉ Metric.ball (mkST 2 0) (1 / 2) :=
          fun hb ↦ hmem (Metric.ball_subset_closedBall hb)
        have hb0 : cexBump η = 0 :=
          Function.notMem_support.mp (by rw [cexBump.support_eq]; exact hnot_ball)
        have hf0 : f_int η = 0 := by
          simp [f_int, h𝓕ψ, hb0]
        rw [Set.indicator_apply_eq_zero.mpr (fun _ ↦ hf0)]
    have hint_cone : IntegrableOn f_int posNearFieldCone volume := by
      rw [← integrable_indicator_iff hpos_meas, hind_eq,
        integrable_indicator_iff measurableSet_closedBall]
      exact hint_cball
    have hlow_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ) ≤ f_int η := by
      intro η hη
      have hη_mem : η ∈ Metric.closedBall (mkST 2 0) (1 / 4) := hη
      have hpos := cex_closedBall_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη_mem)
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
      have h0_abs : |η 0 - 2| ≤ 1 / 4 := by nlinarith [sq_abs (η 0 - 2)]
      rw [abs_le] at h0_abs
      have hden_pos : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      have hden_hi : (η 0) ^ 2 - (η 1) ^ 2 ≤ 81 / 16 := by nlinarith [sq_nonneg (η 1)]
      have hb1 : cexBump η = 1 := cexBump.one_of_mem_closedBall hη_mem
      have hnum : ‖𝓕 ψ_fn η‖ ^ 2 = 1 := by
        rw [h𝓕ψ, hb1, Complex.ofReal_one, norm_one, one_pow]
      dsimp only [f_int]
      rw [hnum, le_div_iff₀ hden_pos]
      nlinarith
    have hint_cball_small : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 4)) volume :=
      hint_cball.mono_set (Metric.closedBall_subset_closedBall (by norm_num))
    have hmono_int : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ)) ≤
        ∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        hint_cball_small measurableSet_closedBall hlow_cball
    have hmono_set : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η) ≤
        ∫ η in posNearFieldCone, f_int η := by
      refine setIntegral_mono_set hint_cone
        (ae_restrict_of_forall_mem hpos_meas hnonneg_fn)
        (Eventually.of_forall fun η hη ↦
          cex_closedBall_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη))
    have hmeas_pos : 0 < volume.real (Metric.closedBall (mkST 2 0) (1 / 4)) :=
      ENNReal.toReal_pos
        (Metric.measure_closedBall_pos volume (mkST 2 0) (by norm_num : (0 : ℝ) < 1 / 4)).ne'
        measure_closedBall_lt_top.ne
    rw [setIntegral_const, smul_eq_mul] at hmono_int
    linarith [mul_pos (by norm_num : (0 : ℝ) < 16 / 81) hmeas_pos]
  refine ⟨ψ_fn, hψ_int, hψ_lp, hψ_smooth, h𝓕ψ_supp, hsupp_pos, hcone, hneg_cone, ?_, ?_⟩
  · intro ξ hξ
    have hnear : ξ ∈ nearFieldCone := by
      rcases hξ with ⟨hk, hω⟩
      rw [nearFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hk]
      exact hω
    refine ⟨cex_integrableOn_posNearFieldCone h𝓕ψ hξ, cex_flip_integrableOn hcone hnear, ?_⟩
    rw [coneFreqIntegral_farFieldFlip,
      coneFreqIntegral_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
      add_zero, coneFreqIntegral_eq_of_posNearFieldCone ψ_fn hξ]
    exact hΔ_pos
  · intro ξ hξ
    have hnear : ξ ∈ nearFieldCone := by
      rcases hξ with ⟨hk, hω⟩
      rw [nearFieldCone_def, Set.mem_ofPred_eq, abs_of_neg hk]
      exact hω
    refine ⟨?_, cex_flip_integrableOn hcone hnear, ?_⟩
    · refine (integrableOn_zero (μ := volume.prod volume)
        (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).congr_fun
        (fun q hq ↦ (cex_neg_zero_integrand hneg_cone hξ hq).symm)
        (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [coneFreqIntegral_farFieldFlip,
        coneFreqIntegral_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
        add_zero, coneFreqIntegral_def]
      exact setIntegral_eq_zero_of_forall_eq_zero
        (fun q hq ↦ cex_neg_zero_integrand hneg_cone hξ hq)

end Papers.arxiv_2403_11362
