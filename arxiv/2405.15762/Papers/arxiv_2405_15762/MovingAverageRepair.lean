module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.MovingAverageExistence

/-!
# One-Period Moving-Average Sliding-Mode NES: Finite-Time Convergence

This module establishes the sharp unconditional finite-time convergence theorem for the
one-period moving-average sliding-mode Nash equilibrium seeking law (Erratum 3 repair for
Rodrigues–Oliveira–Krstić–Başar, `arXiv:2405.15762`), combining perturbed Filippov dissipation,
an `O(T)` moving-average approximation error bound, and the global existence theorem
`exists_isMovingAvgSol`.

## Main declarations

- `Papers.arxiv_2405_15762.inner_avgMatrixCLM_perturbed_le`: perturbed pointwise Filippov
  dissipation `⟪z, H K η⟫ ≤ -α₀ ‖z‖ + 2 (|H₁₁¹ K₁| + |H₂₂² K₂|) δ` under Assumption 1.
- `Papers.arxiv_2405_15762.movingAvgLipConst`, `movingAvgLipConst_nonneg`,
  `norm_movingAvgPseudoGrad_sub_hessianCLM_le`: explicit `O(T)` bound on `‖Ḡ(t) - H θ̃(t)‖` along
  bounded moving-average trajectories.
- `Papers.arxiv_2405_15762.movingAverage_nonaverage_finiteTime_bound`: unconditional existence
  and finite-time convergence to an `O(a + 1 / ω)` neighborhood of `θ*` with explicit constants
  `M_θ = ‖H⁻¹‖ ‖H‖`, `m = ‖H⁻¹‖ (α₀ / 2)`, and `t_s = 2 ‖H θ̃₀‖ / α₀`.
- `Papers.arxiv_2405_15762.duopolyBenchmark_movingAverage_witness`: non-degenerate instantiation
  on the Section IV duopoly benchmark game from `θ̃₀ = (1, -1) ≠ 0` with `t_s > 0`.

## Source correspondence

- `VSS_2024_SMC-NES_v10.tex`:
  - Erratum 3 sharp repair for Theorem 1:
    `movingAverage_nonaverage_finiteTime_bound`, `duopolyBenchmark_movingAverage_witness`.
-/

namespace Papers.arxiv_2405_15762

public section

open Filter MeasureTheory intervalIntegral Set
open scoped InnerProductSpace NNReal Topology

/-! ## 1. Perturbed Filippov Dissipation and `O(T)` Moving-Average Error Bound -/

/-- Perturbed pointwise Filippov dissipation inequality under Assumption 1: if `‖gBar - z‖ ≤ δ`
and `η ∈ Sgn(gBar)`, then `⟪z, H K η⟫ ≤ -α₀ ‖z‖ + 2 (|H₁₁¹ K₁| + |H₂₂² K₂|) δ`. -/
theorem inner_avgMatrixCLM_perturbed_le {g : DuopolyGame} {K₁ K₂ δ : ℝ}
    (hA1 : Assumption1 g K₁ K₂) {z gBar η : EuclideanSpace ℝ (Fin 2)}
    (herr : ‖gBar - z‖ ≤ δ) (hη : η ∈ ODE.euclideanSetValuedSgn gBar) :
    inner ℝ z (avgMatrixCLM g K₁ K₂ η) ≤
      -(alpha0 g K₁ K₂) * ‖z‖ + 2 * (|g.h11₁ * K₁| + |g.h22₂ * K₂|) * δ := by
  have h0 := ODE.mem_setValuedSgn_iff.mp (hη 0)
  have h1 := ODE.mem_setValuedSgn_iff.mp (hη 1)
  have ⟨hd1, hd2⟩ := hA1.diag_mul_neg
  have he0 : |gBar.ofLp 0 - z.ofLp 0| ≤ δ := by
    have := PiLp.norm_apply_le (gBar - z) 0
    simpa [Real.norm_eq_abs] using this.trans herr
  have he1 : |gBar.ofLp 1 - z.ofLp 1| ≤ δ := by
    have := PiLp.norm_apply_le (gBar - z) 1
    simpa [Real.norm_eq_abs] using this.trans herr
  have hdiag_lb : ∀ (a b u : ℝ), |u| ≤ 1 → b * u = |b| → |b - a| ≤ δ → |a| - 2 * δ ≤ a * u := by
    intro a b u hu hbu hba
    have h1' : |a| - |b| ≤ |b - a| := by
      have := abs_sub_abs_le_abs_sub b a
      linarith [abs_sub_comm b a, abs_sub_abs_le_abs_sub a b]
    have h2' : -(b - a) * u ≥ -|b - a| := by
      have hmul : |(b - a) * u| ≤ |b - a| := by
        rw [abs_mul]
        nlinarith [abs_nonneg (b - a)]
      linarith [(abs_le.mp hmul).2]
    have hsplit : a * u = b * u - (b - a) * u := by ring
    linarith
  have hz0 : |z.ofLp 0| - 2 * δ ≤ z.ofLp 0 * η.ofLp 0 := hdiag_lb _ _ _ h0.1 h0.2 he0
  have hz1 : |z.ofLp 1| - 2 * δ ≤ z.ofLp 1 * η.ofLp 1 := hdiag_lb _ _ _ h1.1 h1.2 he1
  have hinner : inner ℝ z (avgMatrixCLM g K₁ K₂ η) =
      g.h11₁ * K₁ * (z.ofLp 0 * η.ofLp 0) + g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0) +
      g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1) + g.h22₂ * K₂ * (z.ofLp 1 * η.ofLp 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, avgMatrixCLM_def]
    simp only [RCLike.inner_apply, conj_trivial, matToEuclidCLM_apply_zero,
      matToEuclidCLM_apply_one, hessian_mul_gainMatrix_00, hessian_mul_gainMatrix_01,
      hessian_mul_gainMatrix_10, hessian_mul_gainMatrix_11]
    ring
  have hab1 : g.h11₁ * K₁ = -|g.h11₁ * K₁| := by rw [abs_of_neg hd1, neg_neg]
  have hab2 : g.h22₂ * K₂ = -|g.h22₂ * K₂| := by rw [abs_of_neg hd2, neg_neg]
  have hc1 : g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0) ≤ |g.h12₁ * K₂| * |z.ofLp 0| := by
    calc g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0)
        ≤ |g.h12₁ * K₂ * (η.ofLp 1 * z.ofLp 0)| := le_abs_self _
      _ = |g.h12₁ * K₂| * (|η.ofLp 1| * |z.ofLp 0|) := by
          rw [abs_mul (g.h12₁ * K₂), abs_mul (η.ofLp 1)]
      _ ≤ |g.h12₁ * K₂| * (1 * |z.ofLp 0|) := by gcongr; exact h1.1
      _ = |g.h12₁ * K₂| * |z.ofLp 0| := by rw [one_mul]
  have hc2 : g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1) ≤ |g.h21₂ * K₁| * |z.ofLp 1| := by
    calc g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1)
        ≤ |g.h21₂ * K₁ * (η.ofLp 0 * z.ofLp 1)| := le_abs_self _
      _ = |g.h21₂ * K₁| * (|η.ofLp 0| * |z.ofLp 1|) := by
          rw [abs_mul (g.h21₂ * K₁), abs_mul (η.ofLp 0)]
      _ ≤ |g.h21₂ * K₁| * (1 * |z.ofLp 1|) := by gcongr; exact h0.1
      _ = |g.h21₂ * K₁| * |z.ofLp 1| := by rw [one_mul]
  have hd1_le : g.h11₁ * K₁ * (z.ofLp 0 * η.ofLp 0) ≤
      -|g.h11₁ * K₁| * |z.ofLp 0| + 2 * |g.h11₁ * K₁| * δ := by
    calc g.h11₁ * K₁ * (z.ofLp 0 * η.ofLp 0)
        = -|g.h11₁ * K₁| * (z.ofLp 0 * η.ofLp 0) := congrArg (· * (z.ofLp 0 * η.ofLp 0)) hab1
      _ ≤ -|g.h11₁ * K₁| * (|z.ofLp 0| - 2 * δ) := by nlinarith [abs_nonneg (g.h11₁ * K₁)]
      _ = -|g.h11₁ * K₁| * |z.ofLp 0| + 2 * |g.h11₁ * K₁| * δ := by ring
  have hd2_le : g.h22₂ * K₂ * (z.ofLp 1 * η.ofLp 1) ≤
      -|g.h22₂ * K₂| * |z.ofLp 1| + 2 * |g.h22₂ * K₂| * δ := by
    calc g.h22₂ * K₂ * (z.ofLp 1 * η.ofLp 1)
        = -|g.h22₂ * K₂| * (z.ofLp 1 * η.ofLp 1) := congrArg (· * (z.ofLp 1 * η.ofLp 1)) hab2
      _ ≤ -|g.h22₂ * K₂| * (|z.ofLp 1| - 2 * δ) := by nlinarith [abs_nonneg (g.h22₂ * K₂)]
      _ = -|g.h22₂ * K₂| * |z.ofLp 1| + 2 * |g.h22₂ * K₂| * δ := by ring
  have hle1 : alpha0 g K₁ K₂ ≤ alpha1 g K₁ K₂ := by rw [alpha0_def]; exact min_le_left _ _
  have hle2 : alpha0 g K₁ K₂ ≤ alpha2 g K₁ K₂ := by rw [alpha0_def]; exact min_le_right _ _
  have hnorm : ‖z‖ ≤ |z.ofLp 0| + |z.ofLp 1| := by
    simpa [Fin.sum_univ_two] using SlidingMode.norm_le_sum_abs z
  have hα0_pos : 0 < alpha0 g K₁ K₂ := hA1.alpha0_pos
  have hsum : alpha0 g K₁ K₂ * ‖z‖ ≤
      (|g.h11₁ * K₁| - |g.h12₁ * K₂|) * |z.ofLp 0| +
      (|g.h22₂ * K₂| - |g.h21₂ * K₁|) * |z.ofLp 1| := by
    rw [← alpha1_eq, ← alpha2_eq]
    nlinarith [abs_nonneg (z.ofLp 0), abs_nonneg (z.ofLp 1)]
  linarith

/-- Explicit frequency-independent Lipschitz constant for the one-period moving-average
approximation error on the ball `‖θ̃‖ ≤ B`. -/
noncomputable def movingAvgLipConst (g : DuopolyGame) (a₁ a₂ K₁ K₂ B : ℝ) : ℝ :=
  let M₀ := |g.nashEquilibrium 0| + B + |a₁|
  let M₁ := |g.nashEquilibrium 1| + B + |a₂|
  let L₁ := (2 / |a₁|) * (|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
    |g.lin1₁| + |g.lin2₁|)
  let L₂ := (2 / |a₂|) * (|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
    |g.lin1₂| + |g.lin2₂|)
  (L₁ + L₂) * (‖gainCLM K₁ K₂‖ * Real.sqrt 2)

/-- Definitional unfolding of `movingAvgLipConst`. -/
theorem movingAvgLipConst_def (g : DuopolyGame) (a₁ a₂ K₁ K₂ B : ℝ) :
    movingAvgLipConst g a₁ a₂ K₁ K₂ B =
      ((2 / |a₁|) * (|g.h11₁| * (|g.nashEquilibrium 0| + B + |a₁|) +
          |g.h22₁| * (|g.nashEquilibrium 1| + B + |a₂|) +
          |g.h12₁| * ((|g.nashEquilibrium 0| + B + |a₁|) + (|g.nashEquilibrium 1| + B + |a₂|)) +
          |g.lin1₁| + |g.lin2₁|) +
        (2 / |a₂|) * (|g.h11₂| * (|g.nashEquilibrium 0| + B + |a₁|) +
          |g.h22₂| * (|g.nashEquilibrium 1| + B + |a₂|) +
          |g.h21₂| * ((|g.nashEquilibrium 0| + B + |a₁|) + (|g.nashEquilibrium 1| + B + |a₂|)) +
          |g.lin1₂| + |g.lin2₂|)) *
        (‖gainCLM K₁ K₂‖ * Real.sqrt 2) := by rfl

/-- `movingAvgLipConst` is nonnegative whenever `0 ≤ B`. -/
theorem movingAvgLipConst_nonneg (g : DuopolyGame) (a₁ a₂ K₁ K₂ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ movingAvgLipConst g a₁ a₂ K₁ K₂ B := by
  rw [movingAvgLipConst_def]
  have hM0 : 0 ≤ |g.nashEquilibrium 0| + B + |a₁| := by positivity
  have hM1 : 0 ≤ |g.nashEquilibrium 1| + B + |a₂| := by positivity
  positivity

/-- One-period moving-average approximation error bound: if `θ̃` is a moving-average Filippov
solution with `‖θ̃(s)‖ ≤ B` on `[0, t]`, then `‖Ḡ(t) - H θ̃(t)‖ ≤ movingAvgLipConst * T`. -/
theorem norm_movingAvgPseudoGrad_sub_hessianCLM_le {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hA1 : Assumption1 g p.K₁ p.K₂) (ha₁ : 0 < p.a₁) (ha₂ : 0 < p.a₂)
    (hT : HasCommonPeriod p T) {θTilde : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsMovingAvgSol g p T θTilde) {t B : ℝ} (ht : 0 ≤ t)
    (hB : ∀ s ∈ Set.Icc 0 t, ‖θTilde s‖ ≤ B) :
    ‖movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t)‖ ≤
      movingAvgLipConst g p.a₁ p.a₂ p.K₁ p.K₂ B * T := by
  obtain ⟨hTpos, _, _, _, _, _, _, _⟩ := hasCommonPeriod_iff.mp hT
  obtain ⟨hac, hae_sol⟩ := isMovingAvgSol_iff.mp hsol
  set Kvel := ‖gainCLM p.K₁ p.K₂‖ * Real.sqrt 2
  have hθ_lip : ∀ s ∈ Set.Icc (t - T) t, ‖θTilde (max 0 s) - θTilde t‖ ≤ Kvel * T := by
    intro s hs
    have hms_ge : 0 ≤ max 0 s := le_max_left _ _
    have hms_le : max 0 s ≤ t := max_le ht hs.2
    have hsub_le : t - max 0 s ≤ T := by
      have : s ≤ max 0 s := le_max_right _ _
      linarith [hs.1]
    rcases hms_le.eq_or_lt with heq | hlt
    · rw [heq, sub_self, norm_zero]; positivity
    have hsub_ac : ODE.IsAbsolutelyContinuousOn θTilde (max 0 s) t :=
      (hac t ht).mono hms_ge hms_le le_rfl
    have hrep := hsub_ac.integral_deriv_eq_sub hms_le
    have hdiff_eq : θTilde (max 0 s) - θTilde t = -(∫ τ in (max 0 s)..t, deriv θTilde τ) := by
      rw [hrep]; abel
    rw [hdiff_eq, norm_neg]
    have hderiv_bdd : ∀ᵐ τ ∂(volume.restrict (Set.Icc (max 0 s) t)),
        ‖deriv θTilde τ‖ ≤ Kvel := by
      have ht_pos : 0 < t := lt_of_le_of_lt hms_ge hlt
      have hres := ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc_left hms_ge) (hae_sol t ht_pos)
      filter_upwards [hres] with τ hτ
      obtain ⟨η, hη, hηeq⟩ := hτ
      rw [← hηeq]
      have hηn : ‖η‖ ≤ Real.sqrt 2 := by
        simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
      exact ((gainCLM p.K₁ p.K₂).le_opNorm η).trans
        (mul_le_mul_of_nonneg_left hηn (norm_nonneg _))
    have hnorm_le : ‖∫ τ in (max 0 s)..t, deriv θTilde τ‖ ≤
        ∫ τ in (max 0 s)..t, ‖deriv θTilde τ‖ :=
      intervalIntegral.norm_integral_le_integral_norm hms_le
    have hint_le : ∫ τ in (max 0 s)..t, ‖deriv θTilde τ‖ ≤
        ∫ _ in (max 0 s)..t, Kvel :=
      intervalIntegral.integral_mono_ae_restrict hms_le
        (hsub_ac.intervalIntegrable_deriv hms_le).norm intervalIntegrable_const hderiv_bdd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hCnn : 0 ≤ Kvel := by positivity
    calc ‖∫ τ in (max 0 s)..t, deriv θTilde τ‖
        ≤ (t - max 0 s) * Kvel := hnorm_le.trans hint_le
      _ ≤ T * Kvel := mul_le_mul_of_nonneg_right hsub_le hCnn
      _ = Kvel * T := mul_comm _ _
  have hθ_cont : ContinuousOn (fun s ↦ θTilde (max 0 s)) (Set.Icc (t - T) t) := by
    refine (hac t ht).continuousOn ht |>.comp
      (continuous_const.max continuous_id).continuousOn ?_
    intro s hs
    exact ⟨le_max_left _ _, max_le ht hs.2⟩
  have hNE : g.pseudogradient g.nashEquilibrium = 0 :=
    pseudogradient_nashEquilibrium hA1.isUnit_hessian
  have havg_eq : ∀ i : Fin 2,
      (hessianCLM g (θTilde t)).ofLp i =
        (1 / T) * ∫ s in (t - T)..t,
          pseudoGradEst g p s (g.nashEquilibrium + (θTilde t).ofLp) i := by
    intro i
    have h := average_pseudoGradEst_eq (g := g) ha₁.ne' ha₂.ne' hT g.nashEquilibrium
      (θTilde t).ofLp i (t - T)
    have h0 : g.pseudogradient g.nashEquilibrium i = 0 := congrFun hNE i
    rw [sub_add_cancel, h0, zero_add] at h
    rw [h]
    simp [hessianCLM_def, matToEuclidCLM_apply_ofLp]
  set M₀ := |g.nashEquilibrium 0| + B + |p.a₁|
  set M₁ := |g.nashEquilibrium 1| + B + |p.a₂|
  set L₁ := (2 / |p.a₁|) * (|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
    |g.lin1₁| + |g.lin2₁|)
  set L₂ := (2 / |p.a₂|) * (|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
    |g.lin1₂| + |g.lin2₂|)
  have hcomp_bound : ∀ i : Fin 2,
      |(movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t)).ofLp i| ≤
        (if i = 0 then L₁ else L₂) * Kvel * T := by
    intro i
    simp only [PiLp.sub_apply, movingAvgPseudoGrad_def]
    have hint1 : IntervalIntegrable
        (fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i)
        volume (t - T) t :=
      (continuousOn_pseudoGradEst_comp g p hθ_cont i).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable
        (fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (θTilde t).ofLp) i)
        volume (t - T) t :=
      (continuousOn_pseudoGradEst_comp g p continuousOn_const i).intervalIntegrable_of_Icc
        (by linarith)
    rw [havg_eq i, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2,
      abs_mul, abs_of_pos (div_pos one_pos hTpos)]
    have hpt : ∀ s ∈ Set.Icc (t - T) t,
        |pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i -
          pseudoGradEst g p s (g.nashEquilibrium + (θTilde t).ofLp) i| ≤
          (if i = 0 then L₁ else L₂) * (Kvel * T) := fun s hs ↦
      abs_pseudoGradEst_sub_le g p (hB (max 0 s) ⟨le_max_left _ _, max_le ht hs.2⟩)
        (hB t ⟨ht, le_rfl⟩) (hθ_lip s hs) s i
    have hint_bdd : |∫ s in (t - T)..t,
        (pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i -
          pseudoGradEst g p s (g.nashEquilibrium + (θTilde t).ofLp) i)| ≤
        (if i = 0 then L₁ else L₂) * (Kvel * T) * T := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - T) (b := t)
        (C := (if i = 0 then L₁ else L₂) * (Kvel * T))
        (f := fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i -
          pseudoGradEst g p s (g.nashEquilibrium + (θTilde t).ofLp) i)
        fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs
          simpa [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩
      simpa [Real.norm_eq_abs, abs_of_pos hTpos] using h1
    have hmul := mul_le_mul_of_nonneg_left hint_bdd (div_nonneg zero_le_one hTpos.le)
    have hcancel : 1 / T * ((if i = 0 then L₁ else L₂) * (Kvel * T) * T) =
        (if i = 0 then L₁ else L₂) * Kvel * T := by
      field_simp [hTpos.ne']
    linarith
  have hnorm : ‖movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t)‖ ≤
      |(movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t)).ofLp 0| +
      |(movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t)).ofLp 1| := by
    simpa [Fin.sum_univ_two] using SlidingMode.norm_le_sum_abs
      (movingAvgPseudoGrad g p T θTilde t - hessianCLM g (θTilde t))
  have h0 := hcomp_bound 0
  have h1 := hcomp_bound 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)] at h1
  rw [movingAvgLipConst_def]
  have hcomb : L₁ * Kvel * T + L₂ * Kvel * T = (L₁ + L₂) * Kvel * T := by ring
  linarith

/-! ## 2. Sharp Unconditional Moving-Average Finite-Time Convergence -/

/-- **Sharp Unconditional Non-Average Repair (One-Period Moving-Average Sliding-Mode NES)**:
under Assumption 1 and distinct positive rational frequency multipliers `q₁ ≠ q₂`, with explicit
paper constants `M_θ = ‖H⁻¹‖ ‖H‖ > 0`, `m = ‖H⁻¹‖ (α₀ / 2) > 0`, and
`t_s = 2 ‖H θ̃₀‖ / α₀ ≥ 0` (`t_s > 0` whenever `θ̃₀ ≠ 0`), there exist `ω₀ > 0` and `C₁ ≥ 0`
such that for every `ω ≥ ω₀`:
1. a global Filippov solution `θ̃` of the one-period moving-average sliding-mode control law exists
   from `θ̃(0) = θ̃₀`, and
2. every such solution satisfies the exact piecewise bound matching `\label{eq:normTheta_thm2}`
   for all `t ≥ 0` and remains within `p.ditherAmp + C₁ / ω` of `θ*` for all `t ≥ t_s`. -/
theorem movingAverage_nonaverage_finiteTime_bound {g : DuopolyGame} {K₁ K₂ a₁ a₂ : ℝ}
    (hA1 : Assumption1 g K₁ K₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hne : q₁ ≠ q₂)
    (θTilde₀ : EuclideanSpace ℝ (Fin 2)) :
    let M_θ : ℝ := ‖hessianInvCLM g‖ * ‖hessianCLM g‖
    let m : ℝ := ‖hessianInvCLM g‖ * (alpha0 g K₁ K₂ / 2)
    let t_s : ℝ := 2 * ‖hessianCLM g θTilde₀‖ / alpha0 g K₁ K₂
    0 < M_θ ∧ 0 < m ∧ 0 ≤ t_s ∧ (θTilde₀ ≠ 0 → 0 < t_s) ∧
    ∃ (ω₀ C₁ : ℝ), 0 < ω₀ ∧ 0 ≤ C₁ ∧
      ∀ ω ≥ ω₀,
        let p : NESParams :=
          { a₁ := a₁, a₂ := a₂, ω := ω, ω₁' := (q₁ : ℝ), ω₂' := (q₂ : ℝ), K₁ := K₁, K₂ := K₂ }
        let T : ℝ := 2 * Real.pi * ((q₁.den * q₂.den : ℕ) : ℝ) / ω
        (∃ θTilde : ℝ → EuclideanSpace ℝ (Fin 2),
          θTilde 0 = θTilde₀ ∧ IsMovingAvgSol g p T θTilde) ∧
        ∀ θTilde : ℝ → EuclideanSpace ℝ (Fin 2),
          IsMovingAvgSol g p T θTilde → θTilde 0 = θTilde₀ →
          let θ : ℝ → EuclideanSpace ℝ (Fin 2) :=
            fun t ↦ WithLp.toLp 2 g.nashEquilibrium + θTilde t +
              WithLp.toLp 2 (p.probingSignal t)
          (∀ t ≥ 0, ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤
            p.ditherAmp + C₁ / ω +
              if t < t_s then M_θ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ - m * t else 0) ∧
          (∀ t ≥ t_s, ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤ p.ditherAmp + C₁ / ω) := by
  intro M_θ m t_s
  have hα0 : 0 < alpha0 g K₁ K₂ := hA1.alpha0_pos
  have hHinv_pos : 0 < ‖hessianInvCLM g‖ := hA1.hessianInvCLM_norm_pos
  have hH_pos : 0 < ‖hessianCLM g‖ := hA1.hessianCLM_norm_pos
  have hts_pos_ne : θTilde₀ ≠ 0 → 0 < t_s := fun hne0 ↦ by
    have hHz_ne : hessianCLM g θTilde₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun L ↦ L θTilde₀) hA1.hessianCLM_inv_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at h1
      exact hne0 h1.symm
    have hHz_pos : 0 < ‖hessianCLM g θTilde₀‖ := norm_pos_iff.mpr hHz_ne
    exact div_pos (by positivity) hα0
  set B : ℝ := ‖hessianInvCLM g‖ * (‖hessianCLM g θTilde₀‖ + 1)
  have hB_nn : 0 ≤ B := by positivity
  set C_mv : ℝ := movingAvgLipConst g a₁ a₂ K₁ K₂ B
  have hCmv_nn : 0 ≤ C_mv := movingAvgLipConst_nonneg g a₁ a₂ K₁ K₂ hB_nn
  set C_diss : ℝ := 2 * (|g.h11₁ * K₁| + |g.h22₂ * K₂|)
  have hCdiss_nn : 0 ≤ C_diss := by positivity
  set T_num : ℝ := 2 * Real.pi * ((q₁.den * q₂.den : ℕ) : ℝ)
  have hTnum_pos : 0 < T_num := by
    have hd : (0 : ℕ) < q₁.den * q₂.den := Nat.mul_pos q₁.pos q₂.pos
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hd)
  set K_per : ℝ := 2 * C_diss * C_mv * T_num / alpha0 g K₁ K₂
  have hKper_nn : 0 ≤ K_per := by positivity
  set ω₀ : ℝ := K_per + 1
  set C₁ : ℝ := ‖hessianInvCLM g‖ * K_per
  refine ⟨mul_pos hHinv_pos hH_pos, by positivity, by positivity, hts_pos_ne,
    ω₀, C₁, by linarith, by positivity, ?_⟩
  intro ω hω p T
  have hω_pos : 0 < ω := lt_of_lt_of_le (by linarith) hω
  have hT_per : HasCommonPeriod p T :=
    exists_commonPeriod_of_rat p hq₁ hq₂ hne hω_pos rfl rfl
  have hT_pos : 0 < T := (hasCommonPeriod_iff.mp hT_per).1
  refine ⟨exists_isMovingAvgSol g p hT_pos θTilde₀, ?_⟩
  intro θTilde hsol hinit θ
  obtain ⟨hac, hae_sol⟩ := isMovingAvgSol_iff.mp hsol
  set z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ hessianCLM g (θTilde t)
  have hz_init : z 0 = hessianCLM g θTilde₀ := by simp [z, hinit]
  have hH_comp_K : (hessianCLM g).comp (gainCLM K₁ K₂) = avgMatrixCLM g K₁ K₂ := by
    rw [hessianCLM_def, gainCLM_def, avgMatrixCLM_def, ← matToEuclidCLM_mul]
  have hz_ac : ∀ tEnd ≥ 0, ODE.IsAbsolutelyContinuousOn z 0 tEnd := fun tEnd htEnd ↦
    ODE.isAbsolutelyContinuousOn_comp_lipschitz htEnd
      (hessianCLM g).lipschitzWith.lipschitzOnWith (Set.mapsTo_univ _ _) (hac tEnd htEnd)
  have hV_ac : ∀ tEnd ≥ 0, ODE.IsAbsolutelyContinuousOn (fun t ↦ ‖z t‖ ^ 2) 0 tEnd :=
    fun tEnd htEnd ↦ ODE.isAbsolutelyContinuousOn_norm_sq htEnd (hz_ac tEnd htEnd)
  set β : ℝ := C_diss * C_mv * T
  have hβ_nn : 0 ≤ β := by positivity
  have hR_eq : 2 * β / alpha0 g K₁ K₂ = K_per / ω := by
    simp only [β, K_per, T, T_num]
    field_simp [hω_pos.ne', hα0.ne']
  have hR_lt_one : 2 * β / alpha0 g K₁ K₂ < 1 := by
    rw [hR_eq, div_lt_one hω_pos]
    linarith
  have hdiss_on : ∀ tEnd > 0, (∀ s ∈ Set.Icc 0 tEnd, ‖θTilde s‖ ≤ B) →
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 tEnd)),
        deriv (fun s ↦ ‖z s‖ ^ 2) t ≤ -2 * alpha0 g K₁ K₂ * Real.sqrt (‖z t‖ ^ 2) + 2 * β := by
    intro tEnd htEnd hball
    filter_upwards [ODE.ae_deriv_norm_sq htEnd.le (hz_ac tEnd htEnd.le),
      (hac tEnd htEnd.le).ae_hasDerivAt_deriv htEnd.le, hae_sol tEnd htEnd,
      ae_restrict_mem measurableSet_Icc] with t hdV hdθ hmem ht
    rw [hdV, Real.sqrt_sq (norm_nonneg _)]
    have hdz : HasDerivAt z (hessianCLM g (deriv θTilde t)) t :=
      (hessianCLM g).hasFDerivAt.comp_hasDerivAt t hdθ
    rw [hdz.deriv]
    obtain ⟨η, hη, hηeq⟩ := hmem
    rw [← hηeq]
    have hcomp_η : hessianCLM g (gainCLM K₁ K₂ η) = avgMatrixCLM g K₁ K₂ η :=
      congrArg (fun L ↦ L η) hH_comp_K
    rw [hcomp_η]
    have herr : ‖movingAvgPseudoGrad g p T θTilde t - z t‖ ≤ C_mv * T :=
      norm_movingAvgPseudoGrad_sub_hessianCLM_le hA1 ha₁ ha₂ hT_per hsol ht.1
        (fun s hs ↦ hball s ⟨hs.1, hs.2.trans ht.2⟩)
    have hinner := inner_avgMatrixCLM_perturbed_le hA1 herr hη
    linarith
  have hinv_norm : ∀ t, ‖θTilde t‖ ≤ ‖hessianInvCLM g‖ * ‖z t‖ := fun t ↦ by
    have h1 : θTilde t = hessianInvCLM g (z t) := by
      have h := congrArg (fun L ↦ L (θTilde t)) hA1.hessianCLM_inv_comp
      simpa [z] using h.symm
    rw [h1]
    exact (hessianInvCLM g).le_opNorm (z t)
  have hglobal_z : ∀ t ≥ 0, ‖z t‖ ≤ ‖z 0‖ + 1 := by
    intro t ht
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ≥ 0 | ‖z 0‖ + 1 ≤ ‖z s‖}
    have hS_ne : S.Nonempty := ⟨t, ht, hgt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
    set tExit : ℝ := sInf S
    have htExit_nn : 0 ≤ tExit := le_csInf hS_ne fun s hs ↦ hs.1
    have htExit_mem : tExit ∈ S := by
      set tMax : ℝ := tExit + 1
      have hcont : ContinuousOn (fun s ↦ ‖z s‖) (Set.Icc 0 tMax) :=
        continuous_norm.comp_continuousOn ((hz_ac tMax (by linarith)).continuousOn (by linarith))
      let S' : Set ℝ := {s ∈ Set.Icc 0 tMax | ‖z 0‖ + 1 ≤ ‖z s‖}
      have hS'_closed : IsClosed S' :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS'_ne : S'.Nonempty := by
        obtain ⟨s, hs, hslt⟩ := Real.lt_sInf_add_pos hS_ne zero_lt_one
        exact ⟨s, ⟨hs.1, hslt.le⟩, hs.2⟩
      have hS'_bdd : BddBelow S' := ⟨0, fun s hs ↦ hs.1.1⟩
      have hS'_eq : sInf S' = tExit := by
        apply le_antisymm
        · refine le_csInf hS_ne fun s hs ↦ ?_
          by_cases hle : s ≤ tMax
          · exact csInf_le hS'_bdd ⟨⟨hs.1, hle⟩, hs.2⟩
          · obtain ⟨s₀, hs₀⟩ := hS'_ne
            exact (csInf_le hS'_bdd hs₀).trans (hs₀.1.2.trans (le_of_not_ge hle))
        · refine le_csInf hS'_ne fun s hs ↦ csInf_le hS_bdd ⟨hs.1.1, hs.2⟩
      have hmem' : sInf S' ∈ S' := hS'_closed.csInf_mem hS'_ne hS'_bdd
      rw [hS'_eq] at hmem'
      exact ⟨hmem'.1.1, hmem'.2⟩
    have htExit_pos : 0 < tExit := by
      rcases htExit_nn.eq_or_lt with heq | hlt
      · exfalso
        have h := htExit_mem.2
        rw [← heq] at h
        linarith
      · exact hlt
    have hz_Icc : ∀ s ∈ Set.Icc 0 tExit, ‖z s‖ ≤ ‖z 0‖ + 1 := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hcont : ContinuousWithinAt (fun u ↦ ‖z u‖) (Set.Icc 0 tExit) tExit :=
          (continuous_norm.comp_continuousOn
            ((hz_ac tExit htExit_nn).continuousOn htExit_nn)) tExit (right_mem_Icc.mpr htExit_nn)
        by_contra hbad
        push Not at hbad
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont
          (‖z tExit‖ - (‖z 0‖ + 1)) (by linarith)
        set u : ℝ := tExit - min (tExit / 2) (δ / 2)
        have hu_ge : 0 ≤ u := by
          have : min (tExit / 2) (δ / 2) ≤ tExit / 2 := min_le_left _ _
          linarith
        have hu_lt : u < tExit := by
          have : 0 < min (tExit / 2) (δ / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hu_dist : dist u tExit < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : min (tExit / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
          linarith
        have hball := hδ ⟨hu_ge, hu_lt.le⟩ hu_dist
        rw [Real.dist_eq] at hball
        have hu_ge1 : ‖z 0‖ + 1 < ‖z u‖ := by linarith [(abs_lt.mp hball).1]
        have hu_mem : u ∈ S := ⟨hu_ge, hu_ge1.le⟩
        linarith [csInf_le hS_bdd hu_mem]
      · by_contra hbad
        push Not at hbad
        have hs_mem : s ∈ S := ⟨hs.1, hbad.le⟩
        linarith [csInf_le hS_bdd hs_mem]
    have hθ_Icc : ∀ s ∈ Set.Icc 0 tExit, ‖θTilde s‖ ≤ B := fun s hs ↦ by
      have := hinv_norm s
      have hzs := hz_Icc s hs
      rw [hz_init] at hzs
      exact this.trans (mul_le_mul_of_nonneg_left hzs (norm_nonneg _))
    have hbound := sqrt_le_perturbed_Icc_of_ac_deriv_le htExit_nn hα0 hβ_nn
      (hV_ac tExit htExit_nn) (hdiss_on tExit htExit_pos hθ_Icc) tExit
      (right_mem_Icc.mpr htExit_nn)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), sub_zero] at hbound
    have h1 : ‖z 0‖ - alpha0 g K₁ K₂ / 2 * tExit ≤ ‖z 0‖ := by
      have : 0 ≤ alpha0 g K₁ K₂ / 2 * tExit := by positivity
      linarith
    have hmax : max (2 * β / alpha0 g K₁ K₂) (‖z 0‖ - alpha0 g K₁ K₂ / 2 * tExit) < ‖z 0‖ + 1 :=
      max_lt (by linarith [norm_nonneg (z 0)]) (by linarith)
    linarith [htExit_mem.2]
  have hglobal_θ : ∀ s ≥ 0, ‖θTilde s‖ ≤ B := fun s hs ↦ by
    have hzs := hglobal_z s hs
    rw [hz_init] at hzs
    exact (hinv_norm s).trans (mul_le_mul_of_nonneg_left hzs (norm_nonneg _))
  have hglobal_deriv : ∀ tEnd > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 tEnd)),
      deriv (fun s ↦ ‖z s‖ ^ 2) t ≤ -2 * alpha0 g K₁ K₂ * Real.sqrt (‖z t‖ ^ 2) + 2 * β :=
    fun tEnd htEnd ↦ hdiss_on tEnd htEnd (fun s hs ↦ hglobal_θ s hs.1)
  have hz_bound : ∀ t ≥ 0,
      ‖z t‖ ≤ K_per / ω + max 0 (‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t) := by
    intro t ht
    have h := sqrt_le_perturbed_add_of_ac_deriv_le hα0 hβ_nn hV_ac hglobal_deriv t ht
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), sub_zero, hR_eq, hz_init] at h
    exact h
  have hθ0_eq : θ 0 - WithLp.toLp 2 g.nashEquilibrium = θTilde₀ := by
    simp [θ, hinit]
  have hHθ0 : ‖hessianCLM g θTilde₀‖ ≤
      ‖hessianCLM g‖ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ := by
    rw [hθ0_eq]
    exact (hessianCLM g).le_opNorm θTilde₀
  have hmain : ∀ t ≥ 0, ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤
      p.ditherAmp + C₁ / ω +
        if t < t_s then M_θ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ - m * t else 0 := by
    intro t ht
    have hdiff : θ t - WithLp.toLp 2 g.nashEquilibrium =
        θTilde t + WithLp.toLp 2 (p.probingSignal t) := by
      simp only [θ]; abel
    have htri : ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤
        ‖θTilde t‖ + p.ditherAmp := by
      rw [hdiff]
      linarith [norm_add_le (θTilde t) (WithLp.toLp 2 (p.probingSignal t)),
        norm_probingSignal_le p t]
    have hθt : ‖θTilde t‖ ≤ C₁ / ω +
        ‖hessianInvCLM g‖ * max 0 (‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t) := by
      calc ‖θTilde t‖ ≤ ‖hessianInvCLM g‖ * ‖z t‖ := hinv_norm t
        _ ≤ ‖hessianInvCLM g‖ * (K_per / ω +
              max 0 (‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t)) :=
            mul_le_mul_of_nonneg_left (hz_bound t ht) (norm_nonneg _)
        _ = C₁ / ω + ‖hessianInvCLM g‖ *
              max 0 (‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t) := by
            simp only [C₁]; ring
    split_ifs with hlt
    · have hpos : 0 ≤ ‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t := by
        have h1 : t * alpha0 g K₁ K₂ < 2 * ‖hessianCLM g θTilde₀‖ := (lt_div_iff₀ hα0).mp hlt
        linarith
      rw [max_eq_right hpos] at hθt
      have hlin : ‖hessianInvCLM g‖ * (‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t) ≤
          M_θ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ - m * t := by
        have h1 : ‖hessianInvCLM g‖ * ‖hessianCLM g θTilde₀‖ ≤
            M_θ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ := by
          have := mul_le_mul_of_nonneg_left hHθ0 (norm_nonneg (hessianInvCLM g))
          simpa only [M_θ, mul_assoc] using this
        have h2 : ‖hessianInvCLM g‖ * ((alpha0 g K₁ K₂ / 2) * t) = m * t := by
          simp only [m]; ring
        linarith
      linarith
    · push Not at hlt
      have hnp : ‖hessianCLM g θTilde₀‖ - (alpha0 g K₁ K₂ / 2) * t ≤ 0 := by
        have h1 : 2 * ‖hessianCLM g θTilde₀‖ ≤ t * alpha0 g K₁ K₂ := (div_le_iff₀ hα0).mp hlt
        linarith
      rw [max_eq_left hnp, mul_zero, add_zero] at hθt
      linarith
  refine ⟨hmain, fun t ht ↦ ?_⟩
  have h1 := hmain t (le_trans (by positivity) ht)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht)), add_zero] at h1
  exact h1

/-! ## 3. Non-Degenerate Benchmark Instantiation -/

/-- Non-degenerate instantiation of `movingAverage_nonaverage_finiteTime_bound` on the Section IV
duopoly benchmark (`duopolyBenchmarkGame`, `K₁ = K₂ = 3/5`, `a₁ = 1/5`, `a₂ = 3/10`, `q₁ = 7`,
`q₂ = 5`) from the non-zero initial error `θ̃₀ = (1, -1)`, witnessing strictly positive `t_s > 0`,
global Filippov existence, and finite-time convergence to the `O(a + 1/ω)` neighborhood of
`θ* = (130/3, 110/3)`. -/
theorem duopolyBenchmark_movingAverage_witness :
    let g := duopolyBenchmarkGame
    let θTilde₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let M_θ : ℝ := ‖hessianInvCLM g‖ * ‖hessianCLM g‖
    let m : ℝ := ‖hessianInvCLM g‖ * (alpha0 g (3 / 5) (3 / 5) / 2)
    let t_s : ℝ := 2 * ‖hessianCLM g θTilde₀‖ / alpha0 g (3 / 5) (3 / 5)
    0 < M_θ ∧ 0 < m ∧ 0 < t_s ∧
    ∃ (ω₀ C₁ : ℝ), 0 < ω₀ ∧ 0 ≤ C₁ ∧
      let p : NESParams :=
        { a₁ := 1 / 5, a₂ := 3 / 10, ω := ω₀, ω₁' := 7, ω₂' := 5, K₁ := 3 / 5, K₂ := 3 / 5 }
      let T : ℝ := 2 * Real.pi / ω₀
      ∃ θTilde : ℝ → EuclideanSpace ℝ (Fin 2),
        θTilde 0 = θTilde₀ ∧ IsMovingAvgSol g p T θTilde ∧
        ∀ t ≥ t_s,
          ‖WithLp.toLp 2 g.nashEquilibrium + θTilde t + WithLp.toLp 2 (p.probingSignal t) -
            WithLp.toLp 2 g.nashEquilibrium‖ ≤ p.ditherAmp + C₁ / ω₀ := by
  intro g θTilde₀ M_θ m t_s
  have hne0 : θTilde₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [θTilde₀] at hval
  obtain ⟨hM, hm, _, hts_imp, ω₀, C₁, hω₀, hC₁, hall⟩ :=
    movingAverage_nonaverage_finiteTime_bound duopolyBenchmarkGame_assumption1
      (a₁ := 1 / 5) (a₂ := 3 / 10) (by norm_num) (by norm_num)
      (q₁ := 7) (q₂ := 5) (by norm_num) (by norm_num) (by norm_num) θTilde₀
  obtain ⟨⟨θTilde, hinit, hsol⟩, hconv⟩ := hall ω₀ le_rfl
  refine ⟨hM, hm, hts_imp hne0, ω₀, C₁, hω₀, hC₁, θTilde, hinit, ?_, ?_⟩
  · simpa using hsol
  · have hbound := (hconv θTilde hsol hinit).2
    simpa using hbound

end

end Papers.arxiv_2405_15762
