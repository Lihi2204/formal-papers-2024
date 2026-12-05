module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.HarmonicOscillatorQuantized
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Horizon Limit for the Controlled Harmonic Oscillator

Proof of the infinite-horizon cost limit $\mu_\infty(x_0) = \|x_0\|$ and pointwise trajectory
convergence $x_k(t) \to R(-t) x_0$ as $k \to \infty$ in Theorem 6 and Appendix A
(`L1.tex:642-647, 985-995`) of Andrei Agrachev and Bettina Kazandjian, *Optimal Control for
Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».oscillator_quantized_cost_tendsto`: convergence of $c(k)$ to $\|x_0\|$.
- `Papers.«arxiv-2404.07913».oscillator_optCostInf_eq`: $\mu_\infty(x_0) = \|x_0\|$.
- `Papers.«arxiv-2404.07913».oscillator_quantized_trajectory_tendsto`: pointwise convergence of
  the $k$-pulse optimal trajectories to the free clockwise rotation $R(-t) x_0$.

## Source correspondence

Formalizes lines 645–647 and 985–995 of `L1.tex`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

section Helpers

private lemma norm_euclid1 (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private def euclid1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
private def euclid2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
@[simp] private lemma euclid2_apply0 (a b : ℝ) : (euclid2 a b).ofLp 0 = a := rfl
@[simp] private lemma euclid2_apply1 (a b : ℝ) : (euclid2 a b).ofLp 1 = b := rfl

private lemma euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

private lemma aestronglyMeasurable_euclid1_of_real {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ euclid1 (f t)) μ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).comp_aestronglyMeasurable hf

private lemma intervalIntegral_euclid2_apply {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ τ in a..b, f τ).ofLp i = ∫ τ in a..b, (f τ).ofLp i := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  exact (L.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_coord0 {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ (u τ).ofLp 0) volume 0 T := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine (IntegrableOn.of_bound measure_Icc_lt_top (hL.comp_aestronglyMeasurable hu.1) 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).mono_set Ioc_subset_Icc_self
  simpa [norm_euclid1] using hu.2 t ht

private lemma intervalIntegrable_continuous_mul_coord0 (T a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ g τ * (u τ).ofLp 0) volume a b := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  have haes : AEStronglyMeasurable (fun τ ↦ g τ * (u τ).ofLp 0) (volume.restrict (Icc a b)) :=
    hg.aestronglyMeasurable.mul ((hL.comp_aestronglyMeasurable hu.1).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).image (continuous_norm.comp hg)).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (IntegrableOn.of_bound measure_Icc_lt_top haes (max C 0)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)).mono_set Ioc_subset_Icc_self
  calc ‖g τ * (u τ).ofLp 0‖ = |g τ| * |(u τ).ofLp 0| := by simp [Real.norm_eq_abs]
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        · simpa [norm_euclid1] using hu.2 τ (Icc_subset_Icc ha hb hτ)
    _ = max C 0 := mul_one _

end Helpers

section HarmonicOscillatorLimit

private lemma oscillator_quantized_delta_tendsto (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ oscillatorQuantizedDelta x₀ k) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ ↦ ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have harc : Tendsto (fun k : ℕ ↦ Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)))
      atTop (𝓝 (Real.arccos (1 - 0))) :=
    Real.continuous_arccos.continuousAt.tendsto.comp (tendsto_const_nhds.sub hden)
  rw [sub_zero, Real.arccos_one] at harc
  simpa only [oscillatorQuantizedDelta_def] using harc

private lemma oscillator_quantized_cost_seq_tendsto (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)))
      atTop (𝓝 ‖x₀‖) := by
  by_cases hx0 : x₀ = 0
  · subst hx0; simp
  · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖x₀‖
    let K := max K₀ 1
    have hδ_tend : Tendsto (fun k : ℕ ↦ oscillatorQuantizedDelta x₀ k / 2) atTop (𝓝 0) := by
      simpa using (oscillator_quantized_delta_tendsto x₀).div_const 2
    have hsin_div : Tendsto (fun y : ℝ ↦ y / Real.sin y) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
        have hslope := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        simp only [Real.sin_zero, sub_zero, smul_eq_mul, Real.cos_zero] at hslope
        refine hslope.congr' (Eventually.of_forall fun y ↦ ?_)
        simp only [zero_add]; ring
      simpa using h1.inv₀ one_ne_zero
    have hδ_ne : ∀ᶠ k : ℕ in atTop, oscillatorQuantizedDelta x₀ k / 2 ≠ 0 := by
      filter_upwards [eventually_ge_atTop K] with k hk
      obtain ⟨_, _, hsin_half, _, _, _, _, _, _⟩ := oscillator_quantized_params
        (le_trans (le_max_right _ _) hk)
        (le_trans hK₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)))
      intro hz; rw [hz, Real.sin_zero, mul_zero] at hsin_half; linarith
    have hmul : Tendsto (fun k : ℕ ↦ ‖x₀‖ * ((oscillatorQuantizedDelta x₀ k / 2) /
        Real.sin (oscillatorQuantizedDelta x₀ k / 2))) atTop (𝓝 ‖x₀‖) := by
      simpa using (tendsto_const_nhds (x := ‖x₀‖)).mul
        (hsin_div.comp (tendsto_nhdsWithin_iff.mpr ⟨hδ_tend, hδ_ne⟩))
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨_, _, hsin_half, _, _, _, _, _, _⟩ := oscillator_quantized_params
      (le_trans (le_max_right _ _) hk)
      (le_trans hK₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)))
    have hsin_ne : Real.sin (oscillatorQuantizedDelta x₀ k / 2) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hsin_half; linarith
    have hk_eq : (k : ℝ) = ‖x₀‖ / (2 * Real.sin (oscillatorQuantizedDelta x₀ k / 2)) := by
      rw [← hsin_half]; field_simp [hsin_ne]
    calc ‖x₀‖ * ((oscillatorQuantizedDelta x₀ k / 2) /
            Real.sin (oscillatorQuantizedDelta x₀ k / 2))
        = (‖x₀‖ / (2 * Real.sin (oscillatorQuantizedDelta x₀ k / 2))) *
            oscillatorQuantizedDelta x₀ k := by field_simp [hsin_ne]
      _ = (k : ℝ) * Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)) := by
          rw [← hk_eq, oscillatorQuantizedDelta_def]

private lemma oscillator_costInf_ge_norm (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControlInf u)
    (hxu : Tendsto (stateTrajectory oscillatorA oscillatorB x₀ u) atTop (𝓝 0)) :
    ‖x₀‖ ≤ costInf u := by
  by_cases hx0 : x₀ = 0
  · subst hx0; simpa using costInf_nonneg u
  · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    let a : ℝ := x₀.ofLp 0 / ‖x₀‖
    let b : ℝ := x₀.ofLp 1 / ‖x₀‖
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← add_div, ← euclid2_norm_sq, div_self (pow_ne_zero 2 hnp.ne')]
    have hnorm_eq : ‖x₀‖ = a * x₀.ofLp 0 + b * x₀.ofLp 1 := by
      dsimp [a, b]
      calc ‖x₀‖ = ‖x₀‖ ^ 2 / ‖x₀‖ := by field_simp [hnp.ne']
        _ = ((x₀.ofLp 0) ^ 2 + (x₀.ofLp 1) ^ 2) / ‖x₀‖ := by rw [euclid2_norm_sq]
        _ = x₀.ofLp 0 / ‖x₀‖ * x₀.ofLp 0 + x₀.ofLp 1 / ‖x₀‖ * x₀.ofLp 1 := by ring
    have htend_lin : Tendsto (fun t : ℝ ↦
        |a * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
         b * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0)|) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (continuous_norm.tendsto _).comp hxu)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hut : IsAdmissibleControl t u :=
        ⟨(hu.1.mono_set Icc_subset_Ici_self).aestronglyMeasurable, fun s hs ↦ hu.2 s hs.1⟩
      have hc := oscillator_stateTrajectory_coord ht x₀ hut ht le_rfl
      set A_t := x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0
      set B_t := x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0
      have hsq : |a * A_t + b * B_t| ^ 2 ≤
          ‖stateTrajectory oscillatorA oscillatorB x₀ u t‖ ^ 2 := by
        rw [sq_abs]
        have hcs : (a * A_t + b * B_t) ^ 2 ≤ (a ^ 2 + b ^ 2) * (A_t ^ 2 + B_t ^ 2) := by
          nlinarith [sq_nonneg (a * B_t - b * A_t)]
        have hn2 : ‖stateTrajectory oscillatorA oscillatorB x₀ u t‖ ^ 2 = A_t ^ 2 + B_t ^ 2 := by
          rw [euclid2_norm_sq, hc.1, hc.2]
          linear_combination (A_t ^ 2 + B_t ^ 2) * Real.sin_sq_add_cos_sq t
        rwa [hab, one_mul, ← hn2] at hcs
      rw [Function.comp_apply, Real.norm_eq_abs, abs_abs]
      nlinarith [norm_nonneg (stateTrajectory oscillatorA oscillatorB x₀ u t),
        abs_nonneg (a * A_t + b * B_t)]
    have hle_ev : ∀ᶠ t : ℝ in atTop,
        ‖x₀‖ - |a * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
          b * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0)| ≤ costInf u := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hut : IsAdmissibleControl t u :=
        ⟨(hu.1.mono_set Icc_subset_Ici_self).aestronglyMeasurable, fun s hs ↦ hu.2 s hs.1⟩
      have hint_sin := intervalIntegrable_continuous_mul_coord0 t 0 t le_rfl ht le_rfl
        Real.continuous_sin hut
      have hint_cos := intervalIntegrable_continuous_mul_coord0 t 0 t le_rfl ht le_rfl
        Real.continuous_cos hut
      have hint_comb := intervalIntegrable_continuous_mul_coord0 t 0 t le_rfl ht le_rfl
        (g := fun τ ↦ a * Real.sin τ - b * Real.cos τ)
        ((continuous_const.mul Real.continuous_sin).sub
          (continuous_const.mul Real.continuous_cos)) hut
      have hlin_int : (∫ τ in (0 : ℝ)..t, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0) =
          a * (∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) -
            b * (∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) := by
        have heq : (fun τ ↦ (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0) =
            fun τ ↦ a * (Real.sin τ * (u τ).ofLp 0) - b * (Real.cos τ * (u τ).ofLp 0) := by
          ext τ; ring
        rw [heq, intervalIntegral.integral_sub (hint_sin.const_mul a) (hint_cos.const_mul b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hbound_t : |∫ τ in (0 : ℝ)..t, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0| ≤
          costInf u := by
        calc |∫ τ in (0 : ℝ)..t, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0|
            ≤ ∫ τ in (0 : ℝ)..t, |(a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ τ in (0 : ℝ)..t, |(u τ).ofLp 0| := by
              refine intervalIntegral.integral_mono_on ht hint_comb.abs
                (intervalIntegrable_coord0 ht hut).abs fun τ _ ↦ ?_
              rw [abs_mul]
              have hcs : |a * Real.sin τ - b * Real.cos τ| ≤ 1 := by
                rw [abs_le_one_iff_mul_self_le_one]
                have hsq : (a * Real.sin τ - b * Real.cos τ) ^ 2 ≤
                    (a ^ 2 + b ^ 2) * (Real.sin τ ^ 2 + Real.cos τ ^ 2) := by
                  nlinarith [sq_nonneg (a * Real.cos τ + b * Real.sin τ)]
                rw [hab, Real.sin_sq_add_cos_sq, mul_one] at hsq
                linarith [sq (a * Real.sin τ - b * Real.cos τ)]
              calc |a * Real.sin τ - b * Real.cos τ| * |(u τ).ofLp 0|
                  ≤ 1 * |(u τ).ofLp 0| := by gcongr
                _ = |(u τ).ofLp 0| := one_mul _
          _ = ∫ τ in Ioc 0 t, ‖u τ‖ := by
              rw [intervalIntegral.integral_of_le ht]; simp [norm_euclid1]
          _ ≤ ∫ τ in Ici 0, ‖u τ‖ :=
              setIntegral_mono_set hu.1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ h ↦ h.1.le)
          _ = costInf u := (costInf_def u).symm
      have htri := abs_sub_abs_le_abs_sub ‖x₀‖
        (∫ τ in (0 : ℝ)..t, (a * Real.sin τ - b * Real.cos τ) * (u τ).ofLp 0)
      rw [abs_of_nonneg (norm_nonneg _), hnorm_eq, hlin_int] at htri
      have hsub_eq : a * x₀.ofLp 0 + b * x₀.ofLp 1 -
          (a * (∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) -
            b * (∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0)) =
          a * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
            b * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) := by ring
      rw [hsub_eq] at htri
      rw [← hnorm_eq] at htri
      rw [hlin_int] at hbound_t
      linarith
    simpa using le_of_tendsto (tendsto_const_nhds.sub htend_lin) hle_ev

/-- **Theorem 6 and Appendix A (cost limit and infinite-horizon optimal cost for the harmonic
oscillator)** (`L1.tex:643-644, 985`):
$c(k) = k \arccos(1 - \|x_0\|^2 / (2 k^2)) \to \|x_0\|$ as $k \to \infty$, and
$\mu_\infty(x_0) = \|x_0\|$. -/
theorem oscillator_quantized_cost_tendsto (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)))
      atTop (𝓝 ‖x₀‖) ∧
      optCostInf oscillatorA oscillatorB x₀ = ‖x₀‖ := by
  have htend_c := oscillator_quantized_cost_seq_tendsto x₀
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖x₀‖
  let K := max K₀ 1
  have hTK_pos_of : ∀ {k : ℕ}, 1 ≤ k → ‖x₀‖ ≤ (k : ℝ) →
      stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k)
        (oscillatorQuantizedHorizon x₀ k) = 0 →
      0 < oscillatorQuantizedHorizon x₀ k := by
    intro k hk1 hxk hxTk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hmem := (oscillator_quantized_steer_and_cost hk1 hxk).1
    have hle0 : 0 ≤ oscillatorQuantizedHorizon x₀ k := le_trans (by nlinarith [Real.pi_pos]) hmem.1
    refine lt_of_le_of_ne hle0 fun h0 ↦ ?_
    have hx0 : x₀ = 0 := by rw [← h0, stateTrajectory_zero] at hxTk; exact hxTk
    subst hx0
    have h0' : (0 : ℝ) = oscillatorQuantizedHorizon 0 k := h0
    rw [oscillatorQuantizedHorizon_def, oscillatorQuantizedPhase_def,
      oscillatorQuantizedDelta_def] at h0'
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, Real.arccos_one, div_zero, WithLp.ofLp_zero, Pi.zero_apply, le_refl, ↓reduceIte,
      neg_zero, Real.arccos_zero] at h0'
    split_ifs at h0' <;> nlinarith [Real.pi_pos]
  obtain ⟨_, huK_adm, hxTK, _⟩ := oscillator_quantized_steer_and_cost (le_max_right K₀ 1)
    (le_trans hK₀ (Nat.cast_le.mpr (le_max_left K₀ 1)))
  obtain ⟨huK_inf, hxuK_inf, _⟩ := isAdmissibleControl_extend_zero_inf
    (hTK_pos_of (le_max_right K₀ 1) (le_trans hK₀ (Nat.cast_le.mpr (le_max_left K₀ 1))) hxTK).le
    oscillatorA oscillatorB x₀ huK_adm hxTK
  have hnonempty_inf : {costInf u | (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (_ : IsAdmissibleControlInf u ∧
        Tendsto (stateTrajectory oscillatorA oscillatorB x₀ u) atTop (𝓝 0))}.Nonempty :=
    ⟨costInf (extendControlByZero (oscillatorQuantizedHorizon x₀ K)
      (oscillatorQuantizedControl x₀ K)), _, ⟨huK_inf, hxuK_inf⟩, rfl⟩
  have hinf_ge : ‖x₀‖ ≤ optCostInf oscillatorA oscillatorB x₀ :=
    le_csInf hnonempty_inf
      (by rintro _ ⟨u, ⟨hu, hxu⟩, rfl⟩; exact oscillator_costInf_ge_norm x₀ hu hxu)
  have hinf_le : optCostInf oscillatorA oscillatorB x₀ ≤ ‖x₀‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend_c).2 (‖x₀‖ + ε) (by linarith))
    let k := max (max K K₁) 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hxk : ‖x₀‖ ≤ (k : ℝ) := le_trans hK₀ (Nat.cast_le.mpr
      (le_trans (le_max_left K₀ 1) (le_trans (le_max_left K K₁) (le_max_left (max K K₁) 1))))
    obtain ⟨_, huk_adm, hxTk, hcost_k⟩ := oscillator_quantized_steer_and_cost hk1 hxk
    obtain ⟨huk_inf, hxuk_inf, hcost_inf⟩ := isAdmissibleControl_extend_zero_inf
      (hTK_pos_of hk1 hxk hxTk).le oscillatorA oscillatorB x₀ huk_adm hxTk
    have hle1 := optCostInf_le_costInf huk_inf hxuk_inf
    have hle2 := hK₁ k (le_trans (le_max_right K K₁) (le_max_left (max K K₁) 1))
    rw [oscillatorQuantizedDelta_def] at hcost_k; linarith
  exact ⟨htend_c, le_antisymm hinf_le hinf_ge⟩

/-- **Theorem 6 (infinite-horizon optimal cost for the harmonic oscillator)** (`L1.tex:643`):
$\mu_\infty(x_0) = \|x_0\|$ for every $x_0 \in \mathbb{R}^2$. -/
theorem oscillator_optCostInf_eq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    optCostInf oscillatorA oscillatorB x₀ = ‖x₀‖ :=
  (oscillator_quantized_cost_tendsto x₀).2

private lemma uPer_abs_integral_le_of_interval (t₀ δ ε t : ℝ) (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (hε : |ε| ≤ 1) {N : ℕ} (hstep_le : |t| / (N : ℝ) ≤ Real.pi) (hN_pos : (0 : ℝ) < (N : ℝ)) :
    abs (∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ|) ≤ (N : ℝ) * δ := by
  let a := min 0 t
  let b := max 0 t
  have hab : a ≤ b := min_le_max
  have hba : b - a = |t| := by
    rcases le_total 0 t with ht | ht <;> simp [a, b, ht, abs_of_nonneg, abs_of_nonpos]
  have habs_eq : abs (∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ|) = ∫ τ in a..b, |uPer t₀ δ ε τ| := by
    rcases le_total 0 t with ht | ht
    · simp only [a, b, min_eq_left ht, max_eq_right ht]
      exact abs_of_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)
    · simp only [a, b, min_eq_right ht, max_eq_left ht]
      rw [intervalIntegral.integral_symm, abs_neg]
      exact abs_of_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)
  rw [habs_eq]
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep0 : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  have hstep_π : step ≤ Real.pi := by dsimp [step]; rw [hba]; exact hstep_le
  have hb_eq : a + (N : ℝ) * step = b := by
    dsimp [step]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  have hbound := uPer_abs_integral_le_of_step (t₀ := t₀) (δ := δ) (ε := ε)
    hδ0 hδπ hε a step hstep0 hstep_π N
  rwa [hb_eq] at hbound

private lemma oscillator_quantized_dist_le (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    {k N : ℕ} (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ))
    (hstep_le : |t| / (N : ℝ) ≤ Real.pi) (hN_pos : (0 : ℝ) < (N : ℝ)) :
    let x_lim : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos t * x₀.ofLp 0 + Real.sin t * x₀.ofLp 1,
        -Real.sin t * x₀.ofLp 0 + Real.cos t * x₀.ofLp 1]
    dist (stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t)
      x_lim ≤ 2 * ((N : ℝ) * oscillatorQuantizedDelta x₀ k) := by
  intro x_lim
  obtain ⟨hδ0, hδ_pi3, _, hε_mem, _, _, _, _, _⟩ := oscillator_quantized_params hk hxk
  have hδπ : oscillatorQuantizedDelta x₀ k ≤ Real.pi := by linarith [Real.pi_pos]
  have hε_abs : |oscillatorQuantizedSign x₀| ≤ 1 := by
    rcases hε_mem with h | h <;> rw [h] <;> norm_num
  set t₀ := oscillatorQuantizedPhase x₀ k
  set δ := oscillatorQuantizedDelta x₀ k
  set ε := oscillatorQuantizedSign x₀
  have h_abs_int := uPer_abs_integral_le_of_interval t₀ δ ε t hδ0 hδπ hε_abs hstep_le hN_pos
  have h_trig_bound : ∀ {g : ℝ → ℝ}, (∀ τ, |g τ| ≤ 1) →
      IntervalIntegrable (fun τ ↦ g τ * uPer t₀ δ ε τ) volume 0 t →
      |∫ τ in (0 : ℝ)..t, g τ * uPer t₀ δ ε τ| ≤ (N : ℝ) * δ := by
    intro g hg hg_int
    have hint_abs := (uPer_intervalIntegrable t₀ δ ε 0 t).2.2
    have hpt : ∀ τ : ℝ, |g τ * uPer t₀ δ ε τ| ≤ |uPer t₀ δ ε τ| := fun τ ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hg τ) (abs_nonneg _)).trans (le_of_eq (one_mul _))
    rcases le_total 0 t with ht | ht
    · calc |∫ τ in (0 : ℝ)..t, g τ * uPer t₀ δ ε τ|
          ≤ ∫ τ in (0 : ℝ)..t, |g τ * uPer t₀ δ ε τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ| :=
            intervalIntegral.integral_mono_on ht hg_int.abs hint_abs fun τ _ ↦ hpt τ
        _ ≤ abs (∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ|) := le_abs_self _
        _ ≤ (N : ℝ) * δ := h_abs_int
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ τ in t..(0 : ℝ), g τ * uPer t₀ δ ε τ|
          ≤ ∫ τ in t..(0 : ℝ), |g τ * uPer t₀ δ ε τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ τ in t..(0 : ℝ), |uPer t₀ δ ε τ| :=
            intervalIntegral.integral_mono_on ht hg_int.symm.abs hint_abs.symm fun τ _ ↦ hpt τ
        _ = -∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ| := intervalIntegral.integral_symm _ _
        _ ≤ abs (∫ τ in (0 : ℝ)..t, |uPer t₀ δ ε τ|) := neg_le_abs _
        _ ≤ (N : ℝ) * δ := h_abs_int
  have h_sin_bound := h_trig_bound Real.abs_sin_le_one (uPer_intervalIntegrable t₀ δ ε 0 t).1
  have h_cos_bound := h_trig_bound Real.abs_cos_le_one (uPer_intervalIntegrable t₀ δ ε 0 t).2.1
  rw [dist_eq_norm]
  have hu_per : ∀ τ : ℝ, (oscillatorQuantizedControl x₀ k τ).ofLp 0 = uPer t₀ δ ε τ :=
    oscillatorQuantizedControl_apply0 x₀ k
  have hfun_eq : (fun τ ↦ (matCLM (exp ((-τ) • oscillatorA) * oscillatorB))
      (oscillatorQuantizedControl x₀ k τ)) =
      (-fun τ ↦ (Real.sin τ * uPer t₀ δ ε τ) • euclid2 1 0) +
        fun τ ↦ (Real.cos τ * uPer t₀ δ ε τ) • euclid2 0 1 := by
    ext τ i; rw [oscillator_exp_mul_B, hu_per]; fin_cases i <;> simp [euclid2]
  have hint_t : IntervalIntegrable
      (fun τ ↦ (matCLM (exp ((-τ) • oscillatorA) * oscillatorB))
        (oscillatorQuantizedControl x₀ k τ)) volume 0 t := by
    rw [hfun_eq]
    have h1 := (uPer_intervalIntegrable t₀ δ ε 0 t).1
    have h2 := (uPer_intervalIntegrable t₀ δ ε 0 t).2.1
    exact IntervalIntegrable.add
      (IntervalIntegrable.neg ⟨h1.1.smul_const (euclid2 1 0), h1.2.smul_const (euclid2 1 0)⟩)
      ⟨h2.1.smul_const (euclid2 0 1), h2.2.smul_const (euclid2 0 1)⟩
  have hi0 := intervalIntegral_euclid2_apply hint_t 0
  have hi1 := intervalIntegral_euclid2_apply hint_t 1
  simp only [oscillator_exp_mul_B, hu_per, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hi0 hi1
  have hsin_neg : (∫ τ in (0 : ℝ)..t, -Real.sin τ * uPer t₀ δ ε τ) =
      -∫ τ in (0 : ℝ)..t, Real.sin τ * uPer t₀ δ ε τ := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  have hmat := oscillator_exp_smul_apply t
  have hd0 : (stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t -
      x_lim).ofLp 0 =
      -Real.cos t * (∫ τ in (0 : ℝ)..t, Real.sin τ * uPer t₀ δ ε τ) +
        Real.sin t * (∫ τ in (0 : ℝ)..t, Real.cos τ * uPer t₀ δ ε τ) := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, stateTrajectory_def, (hmat _).1, WithLp.ofLp_add,
      Pi.add_apply, Pi.add_apply]
    simp only [oscillator_exp_mul_B, hu_per]
    rw [hi0, hi1, hsin_neg]
    simp only [x_lim, Matrix.cons_val_zero]; ring
  have hd1 : (stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t -
      x_lim).ofLp 1 =
      Real.sin t * (∫ τ in (0 : ℝ)..t, Real.sin τ * uPer t₀ δ ε τ) +
        Real.cos t * (∫ τ in (0 : ℝ)..t, Real.cos τ * uPer t₀ δ ε τ) := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, stateTrajectory_def, (hmat _).2, WithLp.ofLp_add,
      Pi.add_apply, Pi.add_apply]
    simp only [oscillator_exp_mul_B, hu_per]
    rw [hi0, hi1, hsin_neg]
    simp only [x_lim, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  clear_value t₀ δ ε
  have hnorm_sq : ‖stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t -
      x_lim‖ ^ 2 ≤ (2 * ((N : ℝ) * δ)) ^ 2 := by
    rw [euclid2_norm_sq, hd0, hd1]
    set S := ∫ τ in (0 : ℝ)..t, Real.sin τ * uPer t₀ δ ε τ
    set C := ∫ τ in (0 : ℝ)..t, Real.cos τ * uPer t₀ δ ε τ
    have hsc : (-Real.cos t * S + Real.sin t * C) ^ 2 +
        (Real.sin t * S + Real.cos t * C) ^ 2 = S ^ 2 + C ^ 2 := by
      linear_combination (S ^ 2 + C ^ 2) * Real.sin_sq_add_cos_sq t
    rw [hsc]
    have hS2 : S ^ 2 ≤ ((N : ℝ) * δ) ^ 2 := by
      nlinarith [sq_abs S, abs_nonneg S, mul_nonneg hN_pos.le hδ0]
    have hC2 : C ^ 2 ≤ ((N : ℝ) * δ) ^ 2 := by
      nlinarith [sq_abs C, abs_nonneg C, mul_nonneg hN_pos.le hδ0]
    nlinarith [mul_nonneg hN_pos.le hδ0]
  have hnn := norm_nonneg
    (stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t - x_lim)
  nlinarith [mul_nonneg hN_pos.le hδ0]

/-- **Theorem 6 (pointwise limit trajectory for the harmonic oscillator)** (`L1.tex:644-646`):
for every $x_0 \in \mathbb{R}^2$ and every $t \in \mathbb{R}$, the $k$-pulse optimal trajectories
$x_k(t)$ converge as $k \to \infty$ to the clockwise circular orbit $R(-t) x_0$. -/
theorem oscillator_quantized_trajectory_tendsto (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Tendsto (fun k : ℕ ↦
      stateTrajectory oscillatorA oscillatorB x₀ (oscillatorQuantizedControl x₀ k) t)
      atTop
      (𝓝 (WithLp.toLp 2 ![Real.cos t * x₀.ofLp 0 + Real.sin t * x₀.ofLp 1,
        -Real.sin t * x₀.ofLp 0 + Real.cos t * x₀.ofLp 1])) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖x₀‖
  let N : ℕ := Nat.ceil (|t| / Real.pi) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hstep_le : |t| / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hN_pos]
    have h1 : (Nat.ceil (|t| / Real.pi) : ℝ) ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have := (div_le_iff₀ Real.pi_pos).mp (le_trans (Nat.le_ceil (|t| / Real.pi)) h1); linarith
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (oscillator_quantized_delta_tendsto x₀)
    (η / (2 * (N : ℝ))) (by positivity)
  refine ⟨max (max K₀ K₁) 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hxk : ‖x₀‖ ≤ (k : ℝ) := le_trans hK₀ (Nat.cast_le.mpr
    (le_trans (le_max_left K₀ K₁) (le_trans (le_max_left (max K₀ K₁) 1) hk)))
  have hkK₁ : K₁ ≤ k := le_trans (le_max_right K₀ K₁) (le_trans (le_max_left (max K₀ K₁) 1) hk)
  obtain ⟨hδ0, _, _, _, _, _, _, _, _⟩ := oscillator_quantized_params hk1 hxk
  have hδ_small : oscillatorQuantizedDelta x₀ k < η / (2 * (N : ℝ)) := by
    have hdist := hK₁ k hkK₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ0] at hdist
  have hdist_le := oscillator_quantized_dist_le x₀ t hk1 hxk hstep_le hN_pos
  have h2Nδ : 2 * ((N : ℝ) * oscillatorQuantizedDelta x₀ k) < η := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mp hδ_small; linarith
  linarith

end HarmonicOscillatorLimit

end Papers.arxiv_2404_07913
