module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.ShortIntervalDyadic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Short-Interval Prime Variance and Goldston–Yang Mean-Value Estimates

This module formalizes the short-interval mean-square and circle-method estimates in
Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`, §2.3 & §4),
building on `ShortIntervalGallagher` (`integral_norm_expSumCentered_sq_le` and
`norm_dirichletKernel_le`) and `ShortIntervalDyadic`:

* `exists_short_interval_psi_l2_rh` and `exists_short_interval_psi_l2_general`: short-interval
  mean-square estimates for `Λ(n) - 1` under `RiemannHypothesis` (`O(h X (log X)^4)`)
  and unconditionally in terms of `B = zetaZeroSup` (`O_η(h X^{2B + η})`).
* `exists_intervalMean_expSumCentered_sq_le_rh` and
  `exists_intervalMean_expSumCentered_sq_le_general`: Goldston–Yang Lemma 7 (`\label{EX}`) bounding
  `∫_{-1/(2h)}^{1/(2h)} E_X(‖S_0(α)‖²) dα`.
* `exists_norm_intervalMean_circle_integral_le_rh` and
  `exists_norm_intervalMean_circle_integral_le_general`: expected minor/major-arc integral estimate
  `\eqref{I_0}` (`O_k(X^{k-1} (log X)^3)` under RH, `O_{k,η}(X^{k - 2 + (4B + 2)/3 + η})`
  unconditionally).

* **Source correspondence** (`arXiv:2409.13368v1`): §2.3 Lemma `\label{EX}` and `\eqref{I_0}`, plus
  their §4 general-`B` counterparts.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

private lemma continuous_finset_sum' {ι X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → X → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_shortIntervalCenteredSum_l2_core :
    ∃ C : ℝ, 0 < C ∧ ∀ {X h x B₀ : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X → X ≤ x → x ≤ 2 * X →
      1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (17 * X ^ 2), ρ.re ≤ B₀) →
      ∫ t in (0 : ℝ)..x, (shortIntervalCenteredSum x h t) ^ 2 ≤
        C * h * X ^ (2 * B₀) * (Real.log X) ^ 2 := by
  obtain ⟨D, hD, hdyad⟩ := exists_integral_shortIntervalCenteredSum_dyadic_le
  obtain ⟨C_int, hC_int, hint_psi⟩ := exists_integral_psi_sub_self_le
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set C_base : ℝ := (6 * C_int * (68 : ℝ) ^ 3 * 25 * 4 + 816) / (Real.log 4) ^ 2 + 1
  set C_tail : ℝ := 8 * D * 16 / (Real.log 4) ^ 2 + 1
  have hlog4_sq_le : (Real.log 4) ^ 2 ≤ 4 := by
    have : Real.log 4 ≤ 2 := by
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) (by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.add_one_le_exp 1])
        _ = 2 := Real.log_exp 2
    nlinarith
  refine ⟨C_base + C_tail, by positivity,
    fun {X h x B₀} hX hh1 hhX hXx hx2X hB₀_lo hB₀_hi hzero ↦ ?_⟩
  have hlogX : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hm_psi : Measurable fun u : ℝ ↦ (Chebyshev.psi u - u) ^ 2 :=
    (Chebyshev.psi_mono.measurable.sub measurable_id).pow_const 2
  have hbase : ∀ {Z : ℝ}, 0 ≤ Z → Z ≤ x → Z ≤ 68 * h →
      ∫ t in (0 : ℝ)..Z, (shortIntervalCenteredSum x h t) ^ 2 ≤
        C_base * h * X ^ (2 * B₀) * (Real.log X) ^ 2 := by
    intro Z hZ0 hZx hZh
    set Z' : ℝ := max Z 1
    have hZ'1 : 1 ≤ Z' := le_max_right Z 1
    have hZ'_le : Z' ≤ 68 * h := max_le hZh (by linarith)
    have hZ'_le_X : Z' ≤ 68 * X := hZ'_le.trans (by linarith)
    have hzero_Z' : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Z', ρ.re ≤ B₀ := fun ρ hρ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact hzero ρ (RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, by nlinarith⟩)
    have hpsi_Z' : ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2 ≤
        C_int * (68 * h) ^ (2 * B₀ + 1) * (5 * Real.log X) ^ 2 := by
      have h1 := intervalIntegral.integral_mono_interval le_rfl hZ0 (le_max_left Z 1)
        (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _) (intervalIntegrable_psi_sub_self_sq 0 Z')
      have h2 := hint_psi hZ'1 hB₀_lo hB₀_hi hzero_Z'
      have hpow : Z' ^ (2 * B₀ + 1) ≤ (68 * h) ^ (2 * B₀ + 1) :=
        Real.rpow_le_rpow (by positivity) hZ'_le (by linarith)
      have h2Z_le : 2 * Z' ≤ X ^ (5 : ℕ) := by
        have h1 : 2 * Z' ≤ 136 * X := by linarith
        have h2 : 136 * X ≤ X ^ (5 : ℕ) := by
          have h256 : (256 : ℝ) ≤ X ^ 4 := by
            calc (256 : ℝ) = 4 ^ 4 := by norm_num
              _ ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
          calc 136 * X ≤ 256 * X := by linarith
            _ ≤ X ^ 4 * X := mul_le_mul_of_nonneg_right h256 (by linarith)
            _ = X ^ (5 : ℕ) := by ring
        linarith
      have hlog5Z : Real.log (2 * Z') ≤ 5 * Real.log X :=
        (Real.log_le_log (by positivity) h2Z_le).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have hlog_sq : (Real.log (2 * Z')) ^ 2 ≤ (5 * Real.log X) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]; exact hlog5Z)
      calc ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2
          ≤ ∫ u in (0 : ℝ)..Z', (Chebyshev.psi u - u) ^ 2 := h1
        _ ≤ C_int * Z' ^ (2 * B₀ + 1) * (Real.log (2 * Z')) ^ 2 := h2
        _ ≤ C_int * (68 * h) ^ (2 * B₀ + 1) * (5 * Real.log X) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_int.le) hlog_sq (sq_nonneg _)
              (by positivity)
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Z, (shortIntervalCenteredSum x h t) ^ 2 ≤
          3 * (Chebyshev.psi t - t) ^ 2 +
            3 * (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2 + 12 := by
      intro t ht
      have hdiff := shortIntervalCenteredSum_eq_psi_sub (show 0 ≤ x by linarith) (show 0 ≤
        h by linarith) t
      dsimp only at hdiff
      rw [max_eq_left ht.1, min_eq_left (ht.2.trans hZx),
        min_eq_left (max_le (by linarith [ht.2]) (by linarith))] at hdiff
      exact sq_le_three_sq_of_abs_sub_le_two hdiff
    have hint_shift : ∫ t in (0 : ℝ)..Z, (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2 ≤
        ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2 := by
      have hpsi0 : Chebyshev.psi 0 = 0 := by simp [Chebyshev.psi]
      rcases le_or_gt Z h with hZh' | hhZ
      · have hzero_int : ∫ t in (0 : ℝ)..Z, (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2 =
        0 := by
          rw [intervalIntegral.integral_of_le hZ0]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            rw [max_eq_right (by linarith [ht.2]), hpsi0]; norm_num
        rw [hzero_int]
        exact intervalIntegral.integral_nonneg hZ0 fun _ _ ↦ sq_nonneg _
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_psi_sub_self_max_sq h 0 h)
          (intervalIntegrable_psi_sub_self_max_sq h h Z)
        have hleft0 : ∫ t in (0 : ℝ)..h, (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2 =
          0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            rw [max_eq_right (by linarith [ht.2]), hpsi0]; norm_num
        have hcongr : ∫ t in h..Z, (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2 =
            ∫ t in h..Z, (Chebyshev.psi (t - h) - (t - h)) ^ 2 :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hhZ.le] at ht; rw [max_eq_left (by linarith [ht.1])]
        rw [← hsplit, hleft0, zero_add, hcongr,
          intervalIntegral.integral_comp_sub_right (fun u ↦ (Chebyshev.psi u - u) ^ 2) h, sub_self]
        exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _) (intervalIntegrable_psi_sub_self_sq 0 Z)
    have h68_pow : (68 * h) ^ (2 * B₀ + 1) ≤ (68 : ℝ) ^ 3 * h * X ^ (2 * B₀) := by
      have h1 : (68 : ℝ) ^ (2 * B₀ + 1) ≤ (68 : ℝ) ^ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 2 * B₀ + 1 ≤ 3 by linarith)).trans_eq
          (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      have h2 : h ^ (2 * B₀ + 1) = h * h ^ (2 * B₀) := by
        rw [add_comm, Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      have h3 : h ^ (2 * B₀) ≤ X ^ (2 * B₀) := Real.rpow_le_rpow (by linarith) hhX (by linarith)
      calc (68 * h) ^ (2 * B₀ + 1) = (68 : ℝ) ^ (2 * B₀ + 1) * h ^ (2 * B₀ + 1) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ (68 : ℝ) ^ 3 * (h * X ^ (2 * B₀)) := by
            rw [h2]; exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by linarith))
              (by positivity) (by positivity)
        _ = (68 : ℝ) ^ 3 * h * X ^ (2 * B₀) := by ring
    have hX_pow_ge1 : 1 ≤ X ^ (2 * B₀) := Real.one_le_rpow (by linarith) (by linarith)
    have hlog_ge : 1 ≤ (Real.log X / Real.log 4) ^ 2 := by
      have : 1 ≤ Real.log X / Real.log 4 := (one_le_div hlog4).mpr hlogX
      nlinarith
    have hi1 : IntervalIntegrable (fun t ↦ (Chebyshev.psi t - t) ^ 2) MeasureTheory.volume 0 Z :=
      intervalIntegrable_psi_sub_self_sq 0 Z
    have hi2 : IntervalIntegrable
        (fun t ↦ (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2) MeasureTheory.volume 0 Z :=
      intervalIntegrable_psi_sub_self_max_sq h 0 Z
    have hmono := intervalIntegral.integral_mono_on hZ0
      (intervalIntegrable_shortIntervalCenteredSum_sq x h 0 Z)
      (((hi1.const_mul 3).add (hi2.const_mul 3)).add (intervalIntegrable_const (c := (12 : ℝ)))) hpt
    rw [intervalIntegral.integral_add ((hi1.const_mul 3).add (hi2.const_mul 3))
        (intervalIntegrable_const (c := (12 : ℝ))),
      intervalIntegral.integral_add (hi1.const_mul 3) (hi2.const_mul 3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm Z 12] at hmono
    have hmono' : ∫ t in (0 : ℝ)..Z, (shortIntervalCenteredSum x h t) ^ 2 ≤
        6 * (∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2) + 12 * Z := by
      change ∫ t in (0 : ℝ)..Z, (shortIntervalCenteredSum x h t) ^ 2 ≤
        3 * (∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2) +
          3 * (∫ t in (0 : ℝ)..Z, (Chebyshev.psi (max (t - h) 0) - max (t - h) 0) ^ 2) +
          12 * Z at hmono
      linarith [hint_shift]
    calc ∫ t in (0 : ℝ)..Z, (shortIntervalCenteredSum x h t) ^ 2
        ≤ 6 * (C_int * ((68 : ℝ) ^ 3 * h * X ^ (2 * B₀)) * (5 * Real.log X) ^ 2) +
            12 * (68 * h) * X ^ (2 * B₀) * (Real.log X / Real.log 4) ^ 2 := by
          have hterm1 : 6 * (∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2) ≤
              6 * (C_int * ((68 : ℝ) ^ 3 * h * X ^ (2 * B₀)) * (5 * Real.log X) ^ 2) := by
            have : ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2 ≤
                C_int * ((68 : ℝ) ^ 3 * h * X ^ (2 * B₀)) * (5 * Real.log X) ^ 2 := by
              calc ∫ u in (0 : ℝ)..Z, (Chebyshev.psi u - u) ^ 2
                  ≤ C_int * (68 * h) ^ (2 * B₀ + 1) * (5 * Real.log X) ^ 2 := hpsi_Z'
                _ ≤ C_int * ((68 : ℝ) ^ 3 * h * X ^ (2 * B₀)) * (5 * Real.log X) ^ 2 :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left h68_pow hC_int.le) (sq_nonneg _)
            linarith
          have hterm2 : 12 * Z ≤ 12 * (68 * h) * X ^ (2 * B₀) * (Real.log X / Real.log 4) ^ 2 := by
            calc 12 * Z ≤ 12 * (68 * h) := by linarith
              _ = (12 * (68 * h) * 1) * 1 := by ring
              _ ≤ (12 * (68 * h) * X ^ (2 * B₀)) * (Real.log X / Real.log 4) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hX_pow_ge1 (by positivity))
                    hlog_ge zero_le_one (by positivity)
              _ = 12 * (68 * h) * X ^ (2 * B₀) * (Real.log X / Real.log 4) ^ 2 := by ring
          linarith
      _ = ((6 * C_int * (68 : ℝ) ^ 3 * 25 + 816 / (Real.log 4) ^ 2) * h * X ^ (2 * B₀) *
            (Real.log X) ^ 2) := by field_simp [hlog4.ne']; ring
      _ ≤ C_base * h * X ^ (2 * B₀) * (Real.log X) ^ 2 := by
          have hdiv1 : 6 * C_int * (68 : ℝ) ^ 3 * 25 ≤
              (6 * C_int * (68 : ℝ) ^ 3 * 25 * 4) / (Real.log 4) ^ 2 := by
            have h1 : (6 * C_int * (68 : ℝ) ^ 3 * 25 * 4) / 4 ≤
                (6 * C_int * (68 : ℝ) ^ 3 * 25 * 4) / (Real.log 4) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog4_sq_le
            linarith
          have hc_le : 6 * C_int * (68 : ℝ) ^ 3 * 25 + 816 / (Real.log 4) ^ 2 ≤ C_base := by
            dsimp only [C_base]; rw [add_div]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by linarith))
              (by positivity)) (sq_nonneg _)
  rcases le_or_gt x (4 * h + 64) with hx_sm | hx_lg
  · exact (hbase (by linarith) le_rfl (by linarith)).trans (by
      have : C_base ≤ C_base + C_tail := by linarith [show 0 < C_tail by positivity]
      nlinarith [show 0 ≤ h * X ^ (2 * B₀) * (Real.log X) ^ 2 by positivity])
  · set Y₀ : ℝ := 4 * h + 64
    have hY₀_pos : 0 < Y₀ := by dsimp only [Y₀]; linarith
    have hzero_sub : ∀ {Y : ℝ}, 1 ≤ Y → Y ≤ 2 * X →
        ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (Y ^ 2), ρ.re ≤ B₀ := by
      intro Y hY1 hY2 ρ hρ
      obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact hzero ρ (RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, by nlinarith⟩)
    have hind : ∀ (N : ℕ) {Y : ℝ}, Y₀ ≤ Y → Y ≤ x → Y ≤ Y₀ * (2 : ℝ) ^ N →
        ∫ t in Y₀..Y, (shortIntervalCenteredSum x h t) ^ 2 ≤
          2 * D * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by
      intro N; induction N with
      | zero =>
        intro Y hY1 _ hY2; simp only [pow_zero, mul_one] at hY2
        have hYeq : Y = Y₀ := le_antisymm hY2 hY1; subst hYeq
        simp only [shortIntervalCenteredSum_def, intervalIntegral.integral_same, ge_iff_le]
        positivity
      | succ N ih =>
        intro Y hY1 hYx hYN
        have hY_ge1 : 1 ≤ Y := by dsimp only [Y₀] at hY1; linarith
        rcases le_or_gt (Y / 2) Y₀ with hhalf_le | hhalf_gt
        · have h1 := hdyad hh1 hY1 hYx hhalf_le hY1 le_rfl hB₀_lo hB₀_hi
            (hzero_sub hY_ge1 (hYx.trans hx2X))
          nlinarith [show 0 ≤ D * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 by positivity]
        · have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_shortIntervalCenteredSum_sq x h Y₀ (Y / 2))
            (intervalIntegrable_shortIntervalCenteredSum_sq x h (Y / 2) Y)
          have hleft := ih hhalf_gt.le (by linarith) (by rw [pow_succ] at hYN; linarith)
          have hright := hdyad hh1 (by linarith) hYx le_rfl (by linarith) le_rfl hB₀_lo hB₀_hi
            (hzero_sub hY_ge1 (hYx.trans hx2X))
          have hhalf_pow : (Y / 2) ^ (2 * B₀) ≤ (1 / 2) * Y ^ (2 * B₀) := by
            have h1 : (Y / 2) ^ (2 * B₀) = (1 / 2 : ℝ) ^ (2 * B₀) * Y ^ (2 * B₀) := by
              rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (by positivity)]; norm_num
            have h2 : (1 / 2 : ℝ) ^ (2 * B₀) ≤ 1 / 2 :=
              (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans_eq
                (Real.rpow_one _)
            rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
          have hlog_pow2 : (Real.log (Y / 2)) ^ 2 ≤ (Real.log Y) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by dsimp only [Y₀] at hhalf_gt; linarith))
              (Real.log_le_log (by linarith) (by linarith)) 2
          rw [← hsplit]
          calc (∫ t in Y₀..(Y / 2), (shortIntervalCenteredSum x h t) ^ 2) +
                ∫ t in (Y / 2)..Y, (shortIntervalCenteredSum x h t) ^ 2
              ≤ 2 * D * h * (Y / 2) ^ (2 * B₀) * (Real.log (Y / 2)) ^ 2 +
                  D * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := add_le_add hleft hright
            _ ≤ 2 * D * h * ((1 / 2) * Y ^ (2 * B₀)) * (Real.log Y) ^ 2 +
                  D * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by gcongr
            _ = 2 * D * h * Y ^ (2 * B₀) * (Real.log Y) ^ 2 := by ring
    set N : ℕ := ⌈x / Y₀⌉₊
    have hxN : x ≤ Y₀ * (2 : ℝ) ^ N := by
      have h1 : x / Y₀ ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        have hnat : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
        exact_mod_cast hnat
      have h3 := (div_le_iff₀ hY₀_pos).mp (h1.trans h2)
      linarith [show (2 : ℝ) ^ N * Y₀ = Y₀ * (2 : ℝ) ^ N by ring]
    have hsplit_all := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shortIntervalCenteredSum_sq x h 0 Y₀)
      (intervalIntegrable_shortIntervalCenteredSum_sq x h Y₀ x)
    have hbase_Y₀ := hbase hY₀_pos.le hx_lg.le (by dsimp only [Y₀]; linarith)
    have htail_x := hind N hx_lg.le le_rfl hxN
    have hx_pow : x ^ (2 * B₀) ≤ 4 * X ^ (2 * B₀) := by
      have h2B : (2 : ℝ) ^ (2 * B₀) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 2 * B₀ ≤ 2 by linarith)).trans_eq
          (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
      calc x ^ (2 * B₀) ≤ (2 * X) ^ (2 * B₀) := Real.rpow_le_rpow (by linarith) hx2X (by linarith)
        _ = (2 : ℝ) ^ (2 * B₀) * X ^ (2 * B₀) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * X ^ (2 * B₀) := mul_le_mul_of_nonneg_right h2B (by positivity)
    have hlog_x : (Real.log x) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
      have hx_le : x ≤ X ^ (2 : ℕ) := by nlinarith
      have h1 : Real.log x ≤ 2 * Real.log X :=
        (Real.log_le_log (by linarith) hx_le).trans_eq (by rw [Real.log_pow]; norm_num)
      have h2 : (Real.log x) ^ 2 ≤ (2 * Real.log X) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
      linarith [show (2 * Real.log X) ^ 2 = 4 * (Real.log X) ^ 2 by ring]
    have htail_bound : 2 * D * h * x ^ (2 * B₀) * (Real.log x) ^ 2 ≤
        C_tail * h * X ^ (2 * B₀) * (Real.log X) ^ 2 := by
      calc 2 * D * h * x ^ (2 * B₀) * (Real.log x) ^ 2
          ≤ 2 * D * h * (4 * X ^ (2 * B₀)) * (4 * (Real.log X) ^ 2) := by gcongr
        _ = (32 * D / (Real.log 4) ^ 2) * (Real.log 4) ^ 2 * h * X ^ (2 * B₀) *
          (Real.log X) ^ 2 := by field_simp [hlog4.ne']; ring
        _ ≤ C_tail * h * X ^ (2 * B₀) * (Real.log X) ^ 2 := by
            have h1 : (32 * D / (Real.log 4) ^ 2) * (Real.log 4) ^ 2 ≤ C_tail := by
              dsimp only [C_tail]
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hlog4.ne')]
              have hdiv : 32 * D ≤ 8 * D * 16 / (Real.log 4) ^ 2 := by
                rw [le_div_iff₀ (pow_pos hlog4 2)]
                nlinarith [hlog4_sq_le]
              linarith
            nlinarith [show 0 ≤ h * X ^ (2 * B₀) * (Real.log X) ^ 2 by positivity]
    rw [← hsplit_all]
    nlinarith [hbase_Y₀, htail_x, htail_bound, show 0 ≤
      h * X ^ (2 * B₀) * (Real.log X) ^ 2 by positivity]

private lemma exists_shortIntervalCenteredSum_l2_twoX_plus_h :
    ∃ C : ℝ, 0 < C ∧ ∀ {X h B : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      1 / 2 ≤ B → B ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (17 * X ^ 2), ρ.re ≤ B) →
      ∫ t in (0 : ℝ)..(2 * X + h), (shortIntervalCenteredSum (2 * X) h t) ^ 2 ≤
        C * h * X ^ (2 * B) * (Real.log X) ^ 4 := by
  obtain ⟨C₁, hC₁, hcore⟩ := exists_shortIntervalCenteredSum_l2_core
  obtain ⟨C₂, hC₂, hpt⟩ := exists_psi_sub_self_le
  refine ⟨C₁ + 6 * C₂ ^ 2 * 4 * 16 + 12, by positivity,
    fun {X h B} hX hh1 hhX hB_lo hB_hi hzero ↦ ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_shortIntervalCenteredSum_sq (2 * X) h 0 (2 * X))
    (intervalIntegrable_shortIntervalCenteredSum_sq (2 * X) h (2 * X) (2 * X + h))
  have hleft := hcore (B₀ := B) hX hh1 hhX (by linarith) le_rfl hB_lo hB_hi hzero
  have hlog_ge : 1 ≤ Real.log X := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have h1_le_log_sq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
  have hlog_sq_le_4 : (Real.log X) ^ 2 ≤ (Real.log X) ^ 4 := by
    calc (Real.log X) ^ 2 = (Real.log X) ^ 2 * 1 := by ring
      _ ≤ (Real.log X) ^ 2 * (Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_left h1_le_log_sq (sq_nonneg _)
      _ = (Real.log X) ^ 4 := by ring
  have h2X_pow : (2 * X) ^ (2 * B) ≤ 4 * X ^ (2 * B) := by
    have h2B : (2 : ℝ) ^ (2 * B) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 2 * B ≤ 2)).trans_eq (by norm_num)
    calc (2 * X) ^ (2 * B) = (2 : ℝ) ^ (2 * B) * X ^ (2 * B) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 * X ^ (2 * B) := mul_le_mul_of_nonneg_right h2B (by positivity)
  have hpsi_Icc : ∀ u ∈ Set.Icc X (2 * X),
      (Chebyshev.psi u - u) ^ 2 ≤ C₂ ^ 2 * (4 * X ^ (2 * B)) * (16 * (Real.log X) ^ 4) := by
    intro u hu
    have h1 := hpt (u := u) (B₀ := B) (by linarith [hu.1]) hB_lo hB_hi fun _ hρ ↦ hzero _ (by
      obtain ⟨a, b, c, d⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨a, b, c, by nlinarith [hu.2]⟩)
    have hu_pow : u ^ B ≤ (2 * X) ^ B := Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by linarith)
    have hlog_u : Real.log u ≤ 2 * Real.log X := (Real.log_le_log (by linarith [hu.1])
        (hu.2.trans (by nlinarith : 2 * X ≤ X ^ 2))).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hlog_u_sq : (Real.log u) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hu.1])
      nlinarith
    have h1' : |Chebyshev.psi u - u| ≤ C₂ * (2 * X) ^ B * (4 * (Real.log X) ^ 2) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu_pow hC₂.le) hlog_u_sq
        (sq_nonneg _) (by positivity))
    have h2 : (Chebyshev.psi u - u) ^ 2 ≤ (C₂ * (2 * X) ^ B * (4 * (Real.log X) ^ 2)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith) _))
          (mul_nonneg (by norm_num) (sq_nonneg _)))]
        exact h1')
    have h3 : ((2 * X) ^ B) ^ 2 = (2 * X) ^ (2 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    calc (Chebyshev.psi u - u) ^ 2
        ≤ C₂ ^ 2 * ((2 * X) ^ B) ^ 2 * (16 * (Real.log X) ^ 4) := by
          linarith [show (C₂ * (2 * X) ^ B * (4 * (Real.log X) ^ 2)) ^ 2 =
            C₂ ^ 2 * ((2 * X) ^ B) ^ 2 * (16 * (Real.log X) ^ 4) by ring]
      _ = C₂ ^ 2 * (2 * X) ^ (2 * B) * (16 * (Real.log X) ^ 4) := by rw [h3]
      _ ≤ C₂ ^ 2 * (4 * X ^ (2 * B)) * (16 * (Real.log X) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2X_pow (sq_nonneg C₂))
            (by positivity)
  set M : ℝ := C₂ ^ 2 * (4 * X ^ (2 * B)) * (16 * (Real.log X) ^ 4)
  have hright : ∫ t in (2 * X)..(2 * X + h), (shortIntervalCenteredSum (2 * X) h t) ^ 2 ≤
      (6 * M + 12) * h := by
    have hpt_r : ∀ t ∈ Set.Icc (2 * X) (2 * X + h),
        (shortIntervalCenteredSum (2 * X) h t) ^ 2 ≤ 6 * M + 12 := by
      intro t ht
      have hdiff := shortIntervalCenteredSum_eq_psi_sub
        (show 0 ≤ 2 * X by linarith) (show 0 ≤ h by linarith) t
      dsimp only at hdiff
      rw [max_eq_left (by linarith [ht.1]), min_eq_right ht.1,
        max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2])] at hdiff
      have hsq := sq_le_three_sq_of_abs_sub_le_two hdiff
      have h2X := hpsi_Icc (2 * X) ⟨by linarith, le_rfl⟩
      have hth := hpsi_Icc (t - h) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp only [M]; linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_shortIntervalCenteredSum_sq (2 * X) h (2 * X) (2 * X + h))
      (intervalIntegrable_const (c := 6 * M + 12)) hpt_r
    rw [intervalIntegral.integral_const, show 2 * X + h - 2 * X = h by ring,
      smul_eq_mul, mul_comm h] at hmono
    exact hmono
  rw [← hsplit]
  have hleft4 : ∫ t in (0 : ℝ)..(2 * X), (shortIntervalCenteredSum (2 * X) h t) ^ 2 ≤
      C₁ * h * X ^ (2 * B) * (Real.log X) ^ 4 :=
    hleft.trans (mul_le_mul_of_nonneg_left hlog_sq_le_4 (by positivity))
  have h4 : 12 * h ≤ 12 * h * X ^ (2 * B) * (Real.log X) ^ 4 := by
    have hX_ge1 : 1 ≤ X ^ (2 * B) := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith [show 0 ≤ h * X ^ (2 * B) by positivity]
  have hM_eq : 6 * M * h = 6 * C₂ ^ 2 * 4 * 16 * h * X ^ (2 * B) * (Real.log X) ^ 4 := by
    dsimp only [M]; ring
  linarith [hleft4, hright, h4, hM_eq]

/-- Under the Riemann Hypothesis, the short-interval mean square of `Λ(n) - 1` over `t ∈ [0, 2 X +
  h]`
is bounded by `O(h X (log X)^4)` for `X ≥ 4` and `1 ≤ h ≤ X`. -/
theorem exists_short_interval_psi_l2_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X h : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      ∫ t in (0 : ℝ)..(2 * X + h),
        (∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
          vonMangoldtCentered n) ^ 2 ≤ C * h * X * (Real.log X) ^ 4 := by
  obtain ⟨C, hC, hcore⟩ := exists_shortIntervalCenteredSum_l2_twoX_plus_h
  refine ⟨C, hC, fun {X h} hX hh1 hhX ↦ ?_⟩
  have h1 := hcore (B := 1 / 2) hX hh1 hhX (by norm_num) (by norm_num)
    fun ρ hρ ↦ (re_mem_zetaZerosInBox_eq_half_of_rh hRH hρ).le
  simpa only [shortIntervalCenteredSum_def, show 2 * (1 / 2 : ℝ) =
    1 by norm_num, Real.rpow_one] using h1

/-- Unconditional short-interval mean square bound for `Λ(n) - 1` on `[0, 2 X + h]` in terms of
`B = zetaZeroSup`. -/
theorem exists_short_interval_psi_l2_general :
    ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ {X h : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      ∫ t in (0 : ℝ)..(2 * X + h),
        (∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
          vonMangoldtCentered n) ^ 2 ≤ C * h * X ^ (2 * zetaZeroSup + η) := by
  intro η hη
  obtain ⟨C, hC, hcore⟩ := exists_shortIntervalCenteredSum_l2_twoX_plus_h
  set B : ℝ := zetaZeroSup
  have hB_lo : 1 / 2 ≤ B := half_le_zetaZeroSup
  have hB_hi : B ≤ 1 := zetaZeroSup_le_one
  refine ⟨C * (4 / η) ^ 4 + 1, by positivity, fun {X h} hX hh1 hhX ↦ ?_⟩
  have hcomb := hcore (B := B) hX hh1 hhX hB_lo hB_hi
    fun _ hρ ↦ re_mem_zetaZerosInBox_le_zetaZeroSup hρ
  have hlog_rpow : (Real.log X) ^ 4 ≤ (4 / η) ^ 4 * X ^ η := by
    have h1 := log_le_rpow_div (by positivity : 0 < X) (by positivity : 0 < η / 4)
    have h1' : Real.log X ≤ (4 / η) * X ^ (η / 4) := by convert h1 using 1; field_simp [hη.ne']
    have hnn_rhs : 0 ≤ (4 / η) * X ^ (η / 4) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    have h4 : (Real.log X) ^ 4 ≤ ((4 / η) * X ^ (η / 4)) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1' 4
    have hrp : (X ^ (η / 4)) ^ 4 = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    calc (Real.log X) ^ 4 ≤ ((4 / η) * X ^ (η / 4)) ^ 4 := h4
      _ = (4 / η) ^ 4 * (X ^ (η / 4)) ^ 4 := by ring
      _ = (4 / η) ^ 4 * X ^ η := by rw [hrp]
  have hpow_add : X ^ (2 * B + η) = X ^ (2 * B) * X ^ η := Real.rpow_add (by positivity) _ _
  rw [hpow_add]
  calc ∫ t in (0 : ℝ)..(2 * X + h),
        (∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
          vonMangoldtCentered n) ^ 2
      ≤ C * h * X ^ (2 * B) * (Real.log X) ^ 4 := hcomb
    _ ≤ C * h * X ^ (2 * B) * ((4 / η) ^ 4 * X ^ η) := by gcongr
    _ ≤ (C * (4 / η) ^ 4 + 1) * h * (X ^ (2 * B) * X ^ η) := by
          nlinarith [show 0 ≤ h * (X ^ (2 * B) * X ^ η) by positivity]

private lemma exists_intervalMean_expSumCentered_sq_le_core :
    ∃ C : ℝ, 0 < C ∧ ∀ {X h B₀ : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      1 / 2 ≤ B₀ → B₀ ≤ 1 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (17 * X ^ 2), ρ.re ≤ B₀) →
      ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re ≤
        C * X ^ (2 * B₀) * (Real.log X) ^ 2 / h := by
  obtain ⟨C₁, hC₁, hcore⟩ := exists_shortIntervalCenteredSum_l2_core
  obtain ⟨C₂, hC₂, hint⟩ := exists_integral_psi_sub_self_le
  refine ⟨Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12) + 1, by positivity,
    fun {X h B₀} hX hh1 hhX hB₀_lo hB₀_hi hzero ↦ ?_⟩
  have hlo_le_hi : -1 / (2 * h) ≤ 1 / (2 * h) := by
    rw [neg_div]; exact neg_le_self (by positivity)
  have hrew_re : ∀ α : ℝ, (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re =
      X⁻¹ * ∫ x in X..(2 * X), ‖expSumCentered α x‖ ^ 2 := fun α ↦ by
    rw [intervalMean_def]
    have hinv : (X : ℂ)⁻¹ = ((X⁻¹ : ℝ) : ℂ) := by simp only [Complex.ofReal_inv]
    rw [hinv, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hrew_re]
  rw [intervalIntegral.integral_const_mul]
  let g : ℝ × ℝ → ℝ := fun p ↦ ‖expSumCentered p.1 p.2‖ ^ 2
  let g_dom : ℝ × ℝ → ℝ := fun p ↦ ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
      if (n : ℝ) ≤ p.2 then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * p.1) else 0‖ ^ 2
  have hg_meas : StronglyMeasurable g_dom :=
    (continuous_pow 2).comp_stronglyMeasurable (stronglyMeasurable_expSumCentered_on X).norm
  set M_S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |vonMangoldtCentered n|
  have hM_nn : 0 ≤ M_S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg_int : MeasureTheory.IntegrableOn g
      (Set.Ioc (-1 / (2 * h)) (1 / (2 * h)) ×ˢ Set.Ioc X (2 * X)) := by
    have hae : MeasureTheory.AEStronglyMeasurable g_dom
        (MeasureTheory.volume.restrict (Set.Ioc (-1 / (2 * h)) (1 / (2 * h)) ×ˢ Set.Ioc X
          (2 * X))) := hg_meas.aestronglyMeasurable
    have hae_g : MeasureTheory.AEStronglyMeasurable g
        (MeasureTheory.volume.restrict (Set.Ioc (-1 / (2 * h)) (1 / (2 * h)) ×ˢ Set.Ioc X
          (2 * X))) := by
      refine hae.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      dsimp only [g, g_dom]
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (expSumCentered_eq_sum_ite hp.2.2).symm
    refine MeasureTheory.IntegrableOn.of_bound
      (by rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
      hae_g (M_S ^ 2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nn]
      exact norm_expSumCentered_le_sum_abs hp.2.2)
  have hswap : ∫ α in (-1 / (2 * h))..(1 / (2 * h)), ∫ x in X..(2 * X), g (α, x) =
      ∫ x in X..(2 * X), ∫ α in (-1 / (2 * h))..(1 / (2 * h)), g (α, x) := by
    simp_rw [intervalIntegral.integral_of_le hlo_le_hi,
      intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
    have hg_int' : MeasureTheory.Integrable (Function.uncurry fun α x ↦ g (α, x))
        ((MeasureTheory.volume.restrict (Set.Ioc (-1 / (2 * h)) (1 / (2 * h)))).prod
          (MeasureTheory.volume.restrict (Set.Ioc X (2 * X)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact hg_int
    exact MeasureTheory.integral_integral_swap hg_int'
  have hinner : ∀ x ∈ Set.Icc X (2 * X), ∫ α in (-1 / (2 * h))..(1 / (2 * h)), g (α, x) ≤
        (Real.pi ^ 2 / h ^ 2) * ((C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) +
            3 * h * (Chebyshev.psi x - x) ^ 2 +
            3 * (∫ u in (x - h)..x, (Chebyshev.psi u - u) ^ 2) + 12 * h) := by
    intro x hx
    have hgal := integral_norm_expSumCentered_sq_le (x := x) (h := h) (by linarith [hx.1]) hh1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shortIntervalCenteredSum_sq x h 0 x)
      (intervalIntegrable_shortIntervalCenteredSum_sq x h x (x + h))
    have hleft := hcore (by linarith) hh1 hhX hx.1 hx.2 hB₀_lo hB₀_hi hzero
    have hpt_r : ∀ t ∈ Set.Icc x (x + h), (shortIntervalCenteredSum x h t) ^ 2 ≤
          3 * (Chebyshev.psi x - x) ^ 2 + 3 * (Chebyshev.psi (t - h) - (t - h)) ^ 2 + 12 := by
      intro t ht
      have hdiff := shortIntervalCenteredSum_eq_psi_sub
        (show 0 ≤ x by linarith [hx.1]) (show 0 ≤ h by linarith) t
      dsimp only at hdiff
      rw [max_eq_left (by linarith [hx.1, ht.1]), min_eq_right ht.1,
        max_eq_left (by linarith [hx.1, ht.1]), min_eq_left (by linarith [ht.2])] at hdiff
      exact sq_le_three_sq_of_abs_sub_le_two hdiff
    have hright : ∫ t in x..(x + h), (shortIntervalCenteredSum x h t) ^ 2 ≤
        3 * h * (Chebyshev.psi x - x) ^ 2 +
          3 * (∫ u in (x - h)..x, (Chebyshev.psi u - u) ^ 2) + 12 * h := by
      have hi_sh_x : IntervalIntegrable
          (fun t ↦ (Chebyshev.psi (t - h) - (t - h)) ^ 2) MeasureTheory.volume x (x + h) := by
        have h1 := (intervalIntegrable_psi_sub_self_sq (x - h) x).comp_sub_right h
        rw [sub_add_cancel] at h1
        exact h1
      have hmono := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_shortIntervalCenteredSum_sq x h x (x + h))
        ((intervalIntegrable_const (c := 3 * (Chebyshev.psi x - x) ^ 2 + 12)).add
          (hi_sh_x.const_mul 3))
        fun t ht ↦ by linarith [hpt_r t ht]
      rw [intervalIntegral.integral_add
          (intervalIntegrable_const (c := 3 * (Chebyshev.psi x - x) ^ 2 + 12))
          (hi_sh_x.const_mul 3),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ (Chebyshev.psi u - u) ^ 2) h,
        add_sub_cancel_right, show x + h - x = h by ring, smul_eq_mul] at hmono
      linarith
    have hsum : ∫ t in (0 : ℝ)..(x + h), (shortIntervalCenteredSum x h t) ^ 2 ≤
        C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2 + 3 * h * (Chebyshev.psi x - x) ^ 2 +
          3 * (∫ u in (x - h)..x, (Chebyshev.psi u - u) ^ 2) + 12 * h := by
      rw [← hsplit]; linarith
    exact hgal.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hint_2X : ∫ u in (0 : ℝ)..(2 * X), (Chebyshev.psi u - u) ^ 2 ≤
      C₂ * (8 * X ^ (2 * B₀ + 1)) * (16 * (Real.log X) ^ 2) := by
    have h1 := hint (Y := 2 * X) (B₀ := B₀) (by linarith) hB₀_lo hB₀_hi
      fun _ hρ ↦ hzero _ (by
        obtain ⟨a, b, c, d⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨a, b, c, by nlinarith⟩)
    have h2X_pow : (2 * X) ^ (2 * B₀ + 1) ≤ 8 * X ^ (2 * B₀ + 1) := by
      have h2B : (2 : ℝ) ^ (2 * B₀ + 1) ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 2 * B₀ + 1 ≤ 3)).trans_eq (by norm_num)
      calc (2 * X) ^ (2 * B₀ + 1) = (2 : ℝ) ^ (2 * B₀ + 1) * X ^ (2 * B₀ + 1) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 8 * X ^ (2 * B₀ + 1) := mul_le_mul_of_nonneg_right h2B (by positivity)
    have hlog_sq : (Real.log (4 * X)) ^ 2 ≤ 16 * (Real.log X) ^ 2 := by
      have hlog_4X : Real.log (4 * X) ≤ 4 * Real.log X := by
        have h1 : Real.log (4 * X) ≤ 2 * Real.log X :=
          (Real.log_le_log (by positivity) (by nlinarith : 4 * X ≤ X ^ 2)).trans_eq
            (by rw [Real.log_pow]; norm_num)
        linarith [Real.log_nonneg (by linarith : 1 ≤ X)]
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hlog4X_nn : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
      nlinarith
    rw [show 2 * (2 * X) = 4 * X by ring] at h1
    calc ∫ u in (0 : ℝ)..(2 * X), (Chebyshev.psi u - u) ^ 2
        ≤ C₂ * (2 * X) ^ (2 * B₀ + 1) * (Real.log (4 * X)) ^ 2 := h1
      _ ≤ C₂ * (8 * X ^ (2 * B₀ + 1)) * (16 * (Real.log X) ^ 2) := by gcongr
  let f : ℝ → ℝ := fun u ↦ (Chebyshev.psi u - u) ^ 2
  let K : ℝ × ℝ → ℝ := fun p ↦ (Set.Ioc (p.1 - h) p.1).indicator f p.2
  have hK_meas : StronglyMeasurable K := by
    have hset : {p : ℝ × ℝ | p.2 ∈ Set.Ioc (p.1 - h) p.1} =
        {p : ℝ × ℝ | p.1 - h < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} := by ext p; simp [Set.mem_Ioc]
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (p.1 - h) p.1} := by
      rw [hset]
      exact (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have heq : K = {p : ℝ × ℝ | p.2 ∈ Set.Ioc (p.1 - h) p.1}.indicator (fun p ↦ f p.2) := rfl
    rw [heq]
    exact (((Chebyshev.psi_mono.measurable.sub measurable_id).pow_const 2).comp measurable_snd
      |>.indicator hmeas_set).stronglyMeasurable
  have hK_int : MeasureTheory.IntegrableOn K (Set.Ioc X (2 * X) ×ˢ Set.Ioc (0 : ℝ) (2 * X)) := by
    refine MeasureTheory.IntegrableOn.of_bound
      (by rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
      hK_meas.aestronglyMeasurable ((Chebyshev.psi (2 * X) + 2 * X) ^ 2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    change (Set.Ioc (p.1 - h) p.1).indicator f p.2 ≤ _
    by_cases hp' : p.2 ∈ Set.Ioc (p.1 - h) p.1
    · rw [Set.indicator_of_mem hp']; dsimp only [f]
      have h1 : 0 ≤ Chebyshev.psi p.2 :=
        (by simp [Chebyshev.psi] : Chebyshev.psi 0 = 0) ▸ Chebyshev.psi_mono hp.2.1.le
      have h2 : Chebyshev.psi p.2 ≤ Chebyshev.psi (2 * X) := Chebyshev.psi_mono hp.2.2
      have habs : |Chebyshev.psi p.2 - p.2| ≤ Chebyshev.psi (2 * X) + 2 * X := by
        calc |Chebyshev.psi p.2 - p.2|
            ≤ |Chebyshev.psi p.2| + |p.2| := abs_sub _ _
          _ = Chebyshev.psi p.2 + p.2 := by
              rw [abs_of_nonneg h1, abs_of_nonneg hp.2.1.le]
          _ ≤ Chebyshev.psi (2 * X) + 2 * X := add_le_add h2 hp.2.2
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (add_nonneg (Chebyshev.psi_nonneg _) (by positivity))]
        exact habs)
    · rw [Set.indicator_of_notMem hp']; positivity
  have hrew_x : ∀ x ∈ Set.uIcc X (2 * X),
      (∫ u in (x - h)..x, f u) = ∫ u in (0 : ℝ)..(2 * X), K (x, u) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * X)]
    have hsub : Set.Ioc (x - h) x ⊆ Set.Ioc (0 : ℝ) (2 * X) := fun u hu ↦
      ⟨by linarith [hx.1, hu.1], hu.2.trans hx.2⟩
    simp_rw [K, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  have hfub_shift : ∫ x in X..(2 * X), (∫ u in (x - h)..x, f u) ≤
      h * ∫ u in (0 : ℝ)..(2 * X), f u := by
    calc ∫ x in X..(2 * X), ∫ u in (x - h)..x, f u
        = ∫ x in X..(2 * X), ∫ u in (0 : ℝ)..(2 * X), K (x, u) :=
          intervalIntegral.integral_congr hrew_x
      _ = ∫ u in (0 : ℝ)..(2 * X), ∫ x in X..(2 * X), K (x, u) := by
          simp_rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
            intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * X)]
          have hK_int' := hK_int
          rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
            ← MeasureTheory.Measure.prod_restrict] at hK_int'
          exact MeasureTheory.integral_integral_swap hK_int'
      _ ≤ ∫ u in (0 : ℝ)..(2 * X), h * f u := by
          have hK_l : IntervalIntegrable (fun u ↦ ∫ x in X..(2 * X), K (x, u))
              MeasureTheory.volume 0 (2 * X) := by
            simp_rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
            rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
            have hK_int' := hK_int
            rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
              ← MeasureTheory.Measure.prod_restrict] at hK_int'
            exact hK_int'.integral_prod_right
          refine intervalIntegral.integral_mono_on (by linarith) hK_l
            ((intervalIntegrable_psi_sub_self_sq 0 (2 * X)).const_mul h) fun u _ ↦ ?_
          rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
          have hsub_u : ∀ x : ℝ, K (x, u) ≤ (Set.Ico u (u + h)).indicator (fun _ ↦ f u) x :=
            fun x ↦ by
              change (Set.Ioc (x - h) x).indicator f u ≤ _
              by_cases hp : u ∈ Set.Ioc (x - h) x
              · rw [Set.indicator_of_mem hp,
                  Set.indicator_of_mem (⟨hp.2, by linarith [hp.1]⟩ : x ∈ Set.Ico u (u + h))]
              · rw [Set.indicator_of_notMem hp]
                exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
          have hm1 : MeasureTheory.IntegrableOn (fun x ↦ K (x, u)) (Set.Ioc X (2 * X)) :=
            MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
              ((hK_meas.measurable.comp (measurable_id.prodMk measurable_const))
                |>.stronglyMeasurable.aestronglyMeasurable) (f u) (by
                filter_upwards with x
                rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
                change (Set.Ioc (x - h) x).indicator f u ≤ f u
                by_cases hp : u ∈ Set.Ioc (x - h) x
                · rw [Set.indicator_of_mem hp]
                · rw [Set.indicator_of_notMem hp]; positivity)
          have hm2 : MeasureTheory.Integrable
              ((Set.Ico u (u + h)).indicator (fun _ : ℝ ↦ f u)) :=
            (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
              (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
          calc ∫ x in Set.Ioc X (2 * X), K (x, u)
              ≤ ∫ x in Set.Ioc X (2 * X), (Set.Ico u (u + h)).indicator (fun _ ↦ f u) x :=
                MeasureTheory.setIntegral_mono_on hm1 hm2.integrableOn
                  measurableSet_Ioc fun x _ ↦ hsub_u x
            _ ≤ ∫ x : ℝ, (Set.Ico u (u + h)).indicator (fun _ ↦ f u) x :=
                MeasureTheory.setIntegral_le_integral hm2
                  (Filter.Eventually.of_forall fun _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
            _ = h * f u := by
                rw [MeasureTheory.integral_indicator measurableSet_Ico,
                  MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ico,
                  ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left, smul_eq_mul]
      _ = h * ∫ u in (0 : ℝ)..(2 * X), f u := intervalIntegral.integral_const_mul h f
  have houter : ∫ x in X..(2 * X), ∫ α in (-1 / (2 * h))..(1 / (2 * h)), g (α, x) ≤
      (Real.pi ^ 2 / h ^ 2) * (X * (C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) +
          3 * h * (∫ x in (0 : ℝ)..(2 * X), (Chebyshev.psi x - x) ^ 2) +
          3 * (h * ∫ u in (0 : ℝ)..(2 * X), (Chebyshev.psi u - u) ^ 2) + 12 * h * X) := by
    have hi_psi : IntervalIntegrable (fun x ↦ (Chebyshev.psi x - x) ^ 2)
        MeasureTheory.volume X (2 * X) := intervalIntegrable_psi_sub_self_sq X (2 * X)
    have hi_sh : IntervalIntegrable (fun x ↦ ∫ u in (x - h)..x, f u)
        MeasureTheory.volume X (2 * X) := by
      have hK_r : IntervalIntegrable (fun x ↦ ∫ u in (0 : ℝ)..(2 * X), K (x, u))
          MeasureTheory.volume X (2 * X) := by
        simp_rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * X)]
        rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
        have hK_int' := hK_int
        rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
          ← MeasureTheory.Measure.prod_restrict] at hK_int'
        exact hK_int'.integral_prod_left
      refine ⟨hK_r.1.congr_fun (fun x hx ↦ (hrew_x x (Set.Ioc_subset_Icc_self.trans
          Set.Icc_subset_uIcc hx)).symm) measurableSet_Ioc,
        hK_r.2.congr_fun (fun x hx ↦ by linarith [hx.1, hx.2]) measurableSet_Ioc⟩
    have hrhs_int : IntervalIntegrable (fun x ↦ (Real.pi ^ 2 / h ^ 2) *
          ((C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) + 3 * h * (Chebyshev.psi x - x) ^ 2 +
            3 * (∫ u in (x - h)..x, (Chebyshev.psi u - u) ^ 2) + 12 * h))
        MeasureTheory.volume X (2 * X) :=
      (((intervalIntegrable_const (c := _)).add (hi_psi.const_mul _)).add (hi_sh.const_mul _)).add
        (intervalIntegrable_const (c := _)) |>.const_mul _
    have hlhs_int : IntervalIntegrable
        (fun x ↦ ∫ α in (-1 / (2 * h))..(1 / (2 * h)), g (α, x)) MeasureTheory.volume X (2 * X) :=
          by
      simp_rw [intervalIntegral.integral_of_le hlo_le_hi]
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
      rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict] at hg_int
      exact hg_int.integral_prod_right
    have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith) hlhs_int hrhs_int
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
        exact hinner x hx)
    have hX_split : ∫ x in X..(2 * X), (Chebyshev.psi x - x) ^ 2 ≤
        ∫ x in (0 : ℝ)..(2 * X), (Chebyshev.psi x - x) ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
        (intervalIntegrable_psi_sub_self_sq 0 (2 * X))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (((intervalIntegrable_const (c := _)).add (hi_psi.const_mul _)).add
          (hi_sh.const_mul _)) (intervalIntegrable_const (c := _)),
      intervalIntegral.integral_add ((intervalIntegrable_const (c := _)).add (hi_psi.const_mul _))
        (hi_sh.const_mul _),
      intervalIntegral.integral_add (intervalIntegrable_const (c := _)) (hi_psi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show 2 * X - X = X by ring, smul_eq_mul, smul_eq_mul] at hmono
    have hpi_nn : 0 ≤ Real.pi ^ 2 / h ^ 2 := by positivity
    have hinner_sum : X * (C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) +
          3 * h * (∫ x in X..(2 * X), (Chebyshev.psi x - x) ^ 2) +
          3 * (∫ x in X..(2 * X), ∫ u in (x - h)..x, (Chebyshev.psi u - u) ^ 2) + X * (12 * h) ≤
        X * (C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) +
          3 * h * (∫ x in (0 : ℝ)..(2 * X), (Chebyshev.psi x - x) ^ 2) +
          3 * (h * ∫ u in (0 : ℝ)..(2 * X), (Chebyshev.psi u - u) ^ 2) + 12 * h * X := by
      dsimp only [f] at hfub_shift; nlinarith [hX_split, hfub_shift]
    exact hmono.trans (mul_le_mul_of_nonneg_left hinner_sum hpi_nn)
  have hX_pow_split : X ^ (2 * B₀ + 1) = X * X ^ (2 * B₀) := by
    rw [add_comm, Real.rpow_add (by positivity), Real.rpow_one]
  have hX_pow_cancel : X⁻¹ * (X * X ^ (2 * B₀)) = X ^ (2 * B₀) := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hlog_ge1 : 1 ≤ Real.log X := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have h1_le_log_sq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
  rw [hswap]
  calc X⁻¹ * ∫ x in X..(2 * X), ∫ α in (-1 / (2 * h))..(1 / (2 * h)), g (α, x)
      ≤ X⁻¹ * ((Real.pi ^ 2 / h ^ 2) * (X * (C₁ * h * X ^ (2 * B₀) * (Real.log X) ^ 2) +
            3 * h * (C₂ * (8 * X ^ (2 * B₀ + 1)) * (16 * (Real.log X) ^ 2)) +
            3 * (h * (C₂ * (8 * X ^ (2 * B₀ + 1)) * (16 * (Real.log X) ^ 2))) + 12 * h * X)) :=
          mul_le_mul_of_nonneg_left (houter.trans (mul_le_mul_of_nonneg_left
            (by nlinarith [hint_2X]) (by positivity))) (by positivity)
    _ = (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16)) * (X⁻¹ * (X * X ^ (2 * B₀))) *
          (Real.log X) ^ 2 / h + (Real.pi ^ 2 * 12) * (X⁻¹ * X) / h := by
          rw [hX_pow_split]; field_simp [show X ≠ 0 by linarith, show h ≠ 0 by linarith]; ring
    _ ≤ (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12) + 1) * X ^ (2 * B₀) * (Real.log X) ^ 2 / h := by
          rw [hX_pow_cancel, inv_mul_cancel₀ (by positivity)]
          have h1 : 1 ≤ X ^ (2 * B₀) := Real.one_le_rpow (by linarith) (by linarith)
          have h2 : (Real.pi ^ 2 * 12) * 1 ≤
              (Real.pi ^ 2 * 12) * (X ^ (2 * B₀) * (Real.log X) ^ 2) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1 h1_le_log_sq)
              (by positivity)
          have h4 : (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12)) * X ^ (2 * B₀) *
              (Real.log X) ^ 2 / h ≤
              (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12) + 1) * X ^ (2 * B₀) *
              (Real.log X) ^ 2 / h := by gcongr; linarith
          have h5 : (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16)) * X ^ (2 * B₀) *
              (Real.log X) ^ 2 / h + (Real.pi ^ 2 * 12) * 1 / h ≤
              (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12)) * X ^ (2 * B₀) *
              (Real.log X) ^ 2 / h := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by linarith [show
              (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16 + 12)) * X ^ (2 * B₀) * (Real.log X) ^ 2 =
              (Real.pi ^ 2 * (C₁ + 6 * C₂ * 8 * 16)) * X ^ (2 * B₀) * (Real.log X) ^ 2 +
              (Real.pi ^ 2 * 12) * (X ^ (2 * B₀) * (Real.log X) ^ 2) by ring]) (by positivity)
          linarith

/-- Short-interval mean-square bound for `S_0` under the Riemann Hypothesis: for `X ≥ 4` and
`1 ≤ h ≤ X`, `∫_{-1/(2h)}^{1/(2h)} E_X(|S_0(α)|^2) dα ≤ C * X * (log X)^2 / h`. -/
theorem exists_intervalMean_expSumCentered_sq_le_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X h : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re ≤
        C * X * (Real.log X) ^ 2 / h := by
  obtain ⟨C, hC, hcore⟩ := exists_intervalMean_expSumCentered_sq_le_core
  refine ⟨C, hC, fun {X h} hX hh1 hhX ↦ ?_⟩
  have h1 := hcore (B₀ := 1 / 2) hX hh1 hhX (by norm_num) (by norm_num)
    fun ρ hρ ↦ (re_mem_zetaZerosInBox_eq_half_of_rh hRH hρ).le
  rwa [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1

/-- Unconditional general-`B` short-interval mean-square bound for `S_0`: for every `η > 0`,
`∫_{-1/(2h)}^{1/(2h)} E_X(|S_0(α)|^2) dα ≤ C * X^{2 B + η} / h`. -/
theorem exists_intervalMean_expSumCentered_sq_le_general :
    ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ {X h : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re ≤
        C * X ^ (2 * zetaZeroSup + η) / h := by
  intro η hη
  obtain ⟨C, hC, hcore⟩ := exists_intervalMean_expSumCentered_sq_le_core
  set B : ℝ := zetaZeroSup
  have hB_lo : 1 / 2 ≤ B := half_le_zetaZeroSup
  have hB_hi : B ≤ 1 := zetaZeroSup_le_one
  refine ⟨C * (2 / η) ^ 2 + 1, by positivity, fun {X h} hX hh1 hhX ↦ ?_⟩
  have h1 := hcore (B₀ := B) hX hh1 hhX hB_lo hB_hi
    fun _ hρ ↦ re_mem_zetaZerosInBox_le_zetaZeroSup hρ
  have hlog_rpow : (Real.log X) ^ 2 ≤ (2 / η) ^ 2 * X ^ η := by
    have h2 := log_le_rpow_div (by positivity : 0 < X) (by positivity : 0 < η / 2)
    have h2' : Real.log X ≤ (2 / η) * X ^ (η / 2) := by convert h2 using 1; field_simp [hη.ne']
    have hnn2 : 0 ≤ (2 / η) * X ^ (η / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    have hsq : (Real.log X) ^ 2 ≤ ((2 / η) * X ^ (η / 2)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hnn2]; exact h2')
    have hrp : (X ^ (η / 2)) ^ 2 = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    calc (Real.log X) ^ 2 ≤ ((2 / η) * X ^ (η / 2)) ^ 2 := hsq
      _ = (2 / η) ^ 2 * (X ^ (η / 2)) ^ 2 := by ring
      _ = (2 / η) ^ 2 * X ^ η := by rw [hrp]
  have hpow_add : X ^ (2 * B + η) = X ^ (2 * B) * X ^ η := Real.rpow_add (by positivity) _ _
  rw [hpow_add]
  calc ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re
      ≤ C * X ^ (2 * B) * (Real.log X) ^ 2 / h := h1
    _ ≤ C * X ^ (2 * B) * ((2 / η) ^ 2 * X ^ η) / h := by gcongr
    _ = (C * (2 / η) ^ 2) * (X ^ (2 * B) * X ^ η) / h := by ring
    _ ≤ (C * (2 / η) ^ 2 + 1) * (X ^ (2 * B) * X ^ η) / h := by gcongr; linarith

/-! ### 6. Dyadic circle-integral estimates (`\eqref{I_0}` and general-`B` counterpart) -/

private lemma exists_norm_intervalMean_circle_integral_le_core {γ : ℝ} (p : ℕ)
    {C_ex : ℝ} (hC_ex : 0 < C_ex)
    (hex : ∀ {X h : ℝ}, 4 ≤ X → 1 ≤ h → h ≤ X →
      ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re ≤
        C_ex * X ^ γ * (Real.log X) ^ p / h) :
    ∀ {k : ℕ}, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 4 ≤ X →
      ‖intervalMean X (fun x ↦
        ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))‖ ≤
        C * X ^ ((k : ℝ) - 2 + γ) * (Real.log X) ^ (p + 1) := by
  intro k hk
  obtain ⟨C_s, hC_s, hS_bd⟩ := norm_expSumCentered_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(2 * C_s) ^ (k - 2) * (C_ex * (1 / Real.log 4 + 8 / Real.log 2)) + 1, by positivity,
    fun {X} hX ↦ ?_⟩
  let E₂ : ℝ → ℝ := fun α ↦ (intervalMean X (fun x ↦ ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ))).re
  have hE₂_nn : ∀ α : ℝ, 0 ≤ E₂ α := fun α ↦ by
    dsimp only [E₂]; rw [intervalMean_def]
    have hinv : (X : ℂ)⁻¹ = ((X⁻¹ : ℝ) : ℂ) := by simp only [Complex.ofReal_inv]
    rw [hinv, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
  set M_S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |vonMangoldtCentered n|
  have hM_nn : 0 ≤ M_S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hE₂_cont : Continuous E₂ := by
    dsimp only [E₂]; simp_rw [intervalMean_def]
    have hrew : ∀ α : ℝ,
        (((X : ℂ)⁻¹) * ∫ x in X..(2 * X), ((‖expSumCentered α x‖ ^ 2 : ℝ) : ℂ)).re =
        X⁻¹ * ∫ x in X..(2 * X), ‖expSumCentered α x‖ ^ 2 := fun α ↦ by
      have hinv : (X : ℂ)⁻¹ = ((X⁻¹ : ℝ) : ℂ) := by simp only [Complex.ofReal_inv]
      rw [hinv, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hrew]; refine continuous_const.mul ?_
    let g : ℝ × ℝ → ℝ := fun p ↦ ‖expSumCentered p.1 p.2‖ ^ 2
    have hg_cont_l : ∀ x : ℝ, Continuous fun α : ℝ ↦ g (α, x) := fun x ↦ by
      have hS : Continuous fun α : ℝ ↦ expSumCentered α x := by
        have heq : (fun α : ℝ ↦ expSumCentered α x) = fun α ↦
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) :=
          funext fun α ↦ expSumCentered_def α x
        rw [heq]
        refine continuous_finset_sum' _ fun n _ ↦ continuous_const.mul ?_
        have hadd : (fun α : ℝ ↦ addChar ((n : ℝ) * α)) = fun α ↦
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)) :=
              funext fun α ↦ addChar_def _
        rw [hadd]; fun_prop
      exact hS.norm.pow 2
    have hae_α : ∀ α : ℝ, MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ ↦ g (α, x)) (MeasureTheory.volume.restrict (Set.Ioc X (2 * X))) := fun α ↦ by
      let g_dom_x : ℝ → ℝ := fun x ↦ ‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          if (n : ℝ) ≤ x then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) else 0‖ ^ 2
      have hm : Measurable g_dom_x := by
        dsimp only [g_dom_x]
        exact (Finset.measurable_fun_sum (Finset.Icc 1 ⌊2 * X⌋₊)
          fun n _ ↦ Measurable.ite (measurableSet_Ici (a := (n : ℝ)))
            measurable_const measurable_const).norm.pow_const 2
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [g, g_dom_x]
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (expSumCentered_eq_sum_ite hx.2).symm
    simp_rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
    exact MeasureTheory.continuous_of_dominated hae_α
      (fun α ↦ by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nn]
          exact norm_expSumCentered_le_sum_abs hx.2))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun x ↦ hg_cont_l x)
  have hdk_cont : Continuous fun α : ℝ ↦ dirichletKernel X (-α) := by
    have heq : (fun α : ℝ ↦ dirichletKernel X (-α)) = fun α ↦
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar ((n : ℝ) * (-α)) :=
      funext fun α ↦ dirichletKernel_def X (-α)
    rw [heq]
    refine continuous_finset_sum' _ fun n _ ↦ ?_
    have hadd : (fun α : ℝ ↦ addChar ((n : ℝ) * (-α))) = fun α ↦
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (-α) : ℝ) : ℂ)) :=
          funext fun α ↦ addChar_def _
    rw [hadd]; fun_prop
  have hdk_le_X : ∀ α : ℝ, ‖dirichletKernel X (-α)‖ ≤ X := fun α ↦ by
    rw [dirichletKernel_def]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar ((n : ℝ) * (-α))‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖addChar ((n : ℝ) * (-α))‖ := norm_sum_le _ _
      _ = (⌊X⌋₊ : ℝ) := by simp [Finset.sum_const]
      _ ≤ X := Nat.floor_le (by linarith)
  have hshift_per : ∀ x : ℝ, ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α) =
      ∫ α in (-1 / 2 : ℝ)..(1 / 2), expSumCentered α x ^ k * dirichletKernel X (-α) := by
    intro x
    have hper : Function.Periodic
        (fun α : ℝ ↦ expSumCentered α x ^ k * dirichletKernel X (-α)) 1 := by
      intro α
      have h1 : expSumCentered (α + 1) x = expSumCentered α x := by
        rw [expSumCentered_def, expSumCentered_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) by push_cast; ring,
          addChar_add, addChar_intCast, mul_one]
      have h2 : dirichletKernel X (-(α + 1)) = dirichletKernel X (-α) := by
        rw [dirichletKernel_def, dirichletKernel_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (n : ℝ) * -(α + 1) = (n : ℝ) * (-α) + ((-n : ℤ) : ℝ) by push_cast; ring,
          addChar_add, addChar_intCast, mul_one]
      dsimp only; rw [h1, h2]
    have h3 := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    norm_num at h3
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
    exact h3.symm
  have hmean_le :
      ‖intervalMean X (fun x ↦ ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k *
        dirichletKernel X (-α))‖ ≤
        (2 * C_s * X) ^ (k - 2) *
          ∫ α in (-1 / 2 : ℝ)..(1 / 2), E₂ α * ‖dirichletKernel X (-α)‖ := by
    simp_rw [hshift_per]
    rw [intervalMean_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ X)]
    have houter_norm : ‖∫ x in X..(2 * X), ∫ α in (-1 / 2 : ℝ)..(1 / 2),
          expSumCentered α x ^ k * dirichletKernel X (-α)‖ ≤
        ∫ x in X..(2 * X), ‖∫ α in (-1 / 2 : ℝ)..(1 / 2),
          expSumCentered α x ^ k * dirichletKernel X (-α)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hinner_norm : ∀ x ∈ Set.Icc X (2 * X),
        ‖∫ α in (-1 / 2 : ℝ)..(1 / 2), expSumCentered α x ^ k * dirichletKernel X (-α)‖ ≤
          (2 * C_s * X) ^ (k - 2) *
            ∫ α in (-1 / 2 : ℝ)..(1 / 2), ‖expSumCentered α x‖ ^ 2 * ‖dirichletKernel X (-α)‖ := by
      intro x hx
      have h1 : ‖∫ α in (-1 / 2 : ℝ)..(1 / 2), expSumCentered α x ^ k * dirichletKernel X (-α)‖ ≤
          ∫ α in (-1 / 2 : ℝ)..(1 / 2), ‖expSumCentered α x ^ k * dirichletKernel X (-α)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      have hS_cont_x : Continuous fun α : ℝ ↦ expSumCentered α x := by
        have heq : (fun α : ℝ ↦ expSumCentered α x) = fun α ↦
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) :=
          funext fun α ↦ expSumCentered_def α x
        rw [heq]
        refine continuous_finset_sum' _ fun n _ ↦ continuous_const.mul ?_
        have hadd : (fun α : ℝ ↦ addChar ((n : ℝ) * α)) = fun α ↦
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)) :=
              funext fun α ↦ addChar_def _
        rw [hadd]; fun_prop
      have hpt : ∀ α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          ‖expSumCentered α x ^ k * dirichletKernel X (-α)‖ ≤
            (2 * C_s * X) ^ (k - 2) * (‖expSumCentered α x‖ ^ 2 * ‖dirichletKernel X (-α)‖) := by
        intro α _; rw [norm_mul, norm_pow]
        have hk_split : ‖expSumCentered α x‖ ^ k =
            ‖expSumCentered α x‖ ^ (k - 2) * ‖expSumCentered α x‖ ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        have hS_x : ‖expSumCentered α x‖ ≤ 2 * C_s * X :=
          (hS_bd (X := X) (by linarith) hx).trans (by nlinarith [hx.2])
        have hpow : ‖expSumCentered α x‖ ^ (k - 2) ≤ (2 * C_s * X) ^ (k - 2) :=
          pow_le_pow_left₀ (norm_nonneg _) hS_x (k - 2)
        rw [hk_split]
        calc ‖expSumCentered α x‖ ^ (k - 2) * ‖expSumCentered α x‖ ^ 2 * ‖dirichletKernel X (-α)‖
            ≤ (2 * C_s * X) ^ (k - 2) * ‖expSumCentered α x‖ ^ 2 * ‖dirichletKernel X (-α)‖ := by
              gcongr
          _ = (2 * C_s * X) ^ (k - 2) * (‖expSumCentered α x‖ ^ 2 * ‖dirichletKernel X (-α)‖) :=
            by ring
      have hmono := intervalIntegral.integral_mono_on (by norm_num)
        ((hS_cont_x.pow k |>.mul hdk_cont).norm.intervalIntegrable
          (μ := MeasureTheory.volume) (-1 / 2) (1 / 2))
        (((hS_cont_x.norm.pow 2).mul hdk_cont.norm).const_mul _ |>.intervalIntegrable
          (μ := MeasureTheory.volume) (-1 / 2) (1 / 2))
        hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      exact h1.trans hmono
    let h_prod : ℝ × ℝ → ℝ := fun p ↦ ‖expSumCentered p.1 p.2‖ ^ 2 * ‖dirichletKernel X (-p.1)‖
    let h_prod_dom : ℝ × ℝ → ℝ := fun p ↦ (‖∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        if (n : ℝ) ≤ p.2 then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * p.1) else 0‖ ^ 2) *
        ‖dirichletKernel X (-p.1)‖
    have hh_meas : StronglyMeasurable h_prod_dom :=
      ((continuous_pow 2).comp_stronglyMeasurable (stronglyMeasurable_expSumCentered_on X).norm).mul
        (hdk_cont.norm.measurable.comp measurable_fst).stronglyMeasurable
    have hh_int : MeasureTheory.IntegrableOn h_prod
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X)) := by
      have hae : MeasureTheory.AEStronglyMeasurable h_prod_dom
          (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X))) :=
        hh_meas.aestronglyMeasurable
      have hae_h : MeasureTheory.AEStronglyMeasurable h_prod
          (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X))) := by
        refine hae.congr ?_
        filter_upwards [MeasureTheory.ae_restrict_mem
          (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        dsimp only [h_prod, h_prod_dom]
        rw [expSumCentered_eq_sum_ite hp.2.2]
      refine MeasureTheory.IntegrableOn.of_bound
        (by rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
        hae_h (M_S ^ 2 * X) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_of_nonneg (by dsimp only [h_prod]; positivity)]; dsimp only [h_prod]
      exact mul_le_mul (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nn]
        exact norm_expSumCentered_le_sum_abs hp.2.2)) (hdk_le_X p.1) (norm_nonneg _) (sq_nonneg _)
    have hswap : ∫ x in X..(2 * X), ∫ α in (-1 / 2 : ℝ)..(1 / 2), h_prod (α, x) =
        ∫ α in (-1 / 2 : ℝ)..(1 / 2), ∫ x in X..(2 * X), h_prod (α, x) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
      have hh_int' : MeasureTheory.Integrable (Function.uncurry fun α x ↦ h_prod (α, x))
          ((MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).prod
            (MeasureTheory.volume.restrict (Set.Ioc X (2 * X)))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact hh_int
      exact (MeasureTheory.integral_integral_swap hh_int').symm
    have hE₂_rew : ∀ α : ℝ,
        X⁻¹ * ∫ x in X..(2 * X), h_prod (α, x) = E₂ α * ‖dirichletKernel X (-α)‖ := fun α ↦ by
      dsimp only [E₂, h_prod]
      rw [intervalIntegral.integral_mul_const, intervalMean_def]
      have hinv : (X : ℂ)⁻¹ = ((X⁻¹ : ℝ) : ℂ) := by simp only [Complex.ofReal_inv]
      rw [hinv, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have hF_meas : IntervalIntegrable
        (fun x ↦ ‖∫ α in (-1 / 2 : ℝ)..(1 / 2), expSumCentered α x ^ k * dirichletKernel X (-α)‖)
        MeasureTheory.volume X (2 * X) := by
      let F : ℝ × ℝ → ℂ := fun p ↦ expSumCentered p.1 p.2 ^ k * dirichletKernel X (-p.1)
      let F_dom : ℝ × ℝ → ℂ := fun p ↦ (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          if (n : ℝ) ≤ p.2 then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * p.1) else 0) ^ k *
          dirichletKernel X (-p.1)
      have hF_meas' : StronglyMeasurable F_dom :=
        ((continuous_pow k).comp_stronglyMeasurable (stronglyMeasurable_expSumCentered_on X)).mul
          (hdk_cont.measurable.comp measurable_fst).stronglyMeasurable
      have hF_int : MeasureTheory.IntegrableOn F
          (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X)) := by
        have hae : MeasureTheory.AEStronglyMeasurable F_dom
            (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X))) :=
          hF_meas'.aestronglyMeasurable
        have hae_F : MeasureTheory.AEStronglyMeasurable F
            (MeasureTheory.volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc X (2 * X))) :=
              by
          refine hae.congr ?_
          filter_upwards [MeasureTheory.ae_restrict_mem
            (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          dsimp only [F, F_dom]
          rw [expSumCentered_eq_sum_ite hp.2.2]
        refine MeasureTheory.IntegrableOn.of_bound
          (by rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
              exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
          hae_F (M_S ^ k * X) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem
          (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        dsimp only [F]; rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
          (norm_expSumCentered_le_sum_abs hp.2.2) k) (hdk_le_X p.1) (norm_nonneg _)
            (pow_nonneg hM_nn k)
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
      rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict] at hF_int
      exact hF_int.integral_prod_right.norm
    have hrhs_int : IntervalIntegrable
        (fun x ↦ (2 * C_s * X) ^ (k - 2) * ∫ α in (-1 / 2 : ℝ)..(1 / 2), h_prod (α, x))
        MeasureTheory.volume X (2 * X) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
      rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict] at hh_int
      exact hh_int.integral_prod_right.const_mul _
    have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith) hF_meas hrhs_int
      (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
          exact hinner_norm x hx)
    rw [intervalIntegral.integral_const_mul, hswap] at hmono
    calc X⁻¹ * ‖∫ x in X..(2 * X), ∫ α in (-1 / 2 : ℝ)..(1 / 2),
            expSumCentered α x ^ k * dirichletKernel X (-α)‖
        ≤ X⁻¹ * ((2 * C_s * X) ^ (k - 2) *
            ∫ α in (-1 / 2 : ℝ)..(1 / 2), ∫ x in X..(2 * X), h_prod (α, x)) :=
          mul_le_mul_of_nonneg_left (houter_norm.trans hmono) (by positivity)
      _ = (2 * C_s * X) ^ (k - 2) *
            ∫ α in (-1 / 2 : ℝ)..(1 / 2), X⁻¹ * ∫ x in X..(2 * X), h_prod (α, x) := by
          simp_rw [← mul_assoc, mul_comm X⁻¹ ((2 * C_s * X) ^ (k - 2)), mul_assoc]
          rw [intervalIntegral.integral_const_mul]
      _ = (2 * C_s * X) ^ (k - 2) * ∫ α in (-1 / 2 : ℝ)..(1 / 2), E₂ α * ‖dirichletKernel X (-α)‖ :=
          congrArg ((2 * C_s * X) ^ (k - 2) * ·)
            (intervalIntegral.integral_congr fun α _ ↦ hE₂_rew α)
  set J : ℕ := ⌊Real.log X / Real.log 2⌋₊ + 1
  let a : ℕ → ℝ := fun j ↦ min (1 / 2 : ℝ) ((2 : ℝ) ^ j / (2 * X))
  have ha_mono : ∀ j : ℕ, a j ≤ a (j + 1) := fun j ↦ min_le_min le_rfl (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (by positivity))
  have ha0 : a 0 = 1 / (2 * X) := by dsimp only [a]; rw [pow_zero]; exact min_eq_right (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have haJ : a J = 1 / 2 := by
    dsimp only [a]; refine min_eq_left ?_
    have hlt : Real.log X / Real.log 2 < (J : ℝ) := by
      dsimp only [J]; push_cast; linarith [Nat.lt_floor_add_one (Real.log X / Real.log 2)]
    have hlog_lt : Real.log X < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2).mp hlt
    have hX_lt : X < (2 : ℝ) ^ J := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    rw [le_div_iff₀ (by positivity)]; linarith
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ le_min (by norm_num) (by positivity)
  have ha_le_half : ∀ j : ℕ, a j ≤ 1 / 2 := fun j ↦ min_le_left _ _
  have hlogX_ge1 : 1 ≤ Real.log X := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hJ_le : (J : ℝ) ≤ 4 * Real.log X / Real.log 2 := by
    have h1 : (⌊Real.log X / Real.log 2⌋₊ : ℝ) ≤ Real.log X / Real.log 2 :=
      Nat.floor_le (by positivity)
    have h2 : 1 ≤ Real.log X / Real.log 2 := by
      rw [one_le_div hlog2]
      exact (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 4)).trans
        (Real.log_le_log (by norm_num) hX)
    have hJ_eq : (J : ℝ) = (⌊Real.log X / Real.log 2⌋₊ : ℝ) + 1 := by dsimp only [J]; push_cast; rfl
    have h4 : 4 * (Real.log X / Real.log 2) = 4 * Real.log X / Real.log 2 := by ring
    linarith
  have htele : ∀ n : ℕ, ∫ α in (-a n)..(a n), E₂ α * ‖dirichletKernel X (-α)‖ =
        (∫ α in (-a 0)..(a 0), E₂ α * ‖dirichletKernel X (-α)‖) + ∑ j ∈ Finset.range n,
            ((∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖) +
              ∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have hint_m : IntervalIntegrable (fun α ↦ E₂ α * ‖dirichletKernel X (-α)‖)
          MeasureTheory.volume (-a (m + 1)) (a (m + 1)) :=
        (hE₂_cont.mul hdk_cont.norm).intervalIntegrable _ _
      have hmem1 : -a m ∈ Set.uIcc (-a (m + 1)) (a (m + 1)) :=
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith [ha_mono m], by linarith [ha_mono m, ha_nonneg m]⟩)
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_m.mono_set (Set.uIcc_subset_uIcc_left hmem1))
        (hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem1))
      have hmem2 : a m ∈ Set.uIcc (-a m) (a (m + 1)) :=
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith [ha_nonneg m], ha_mono m⟩)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem1)).mono_set
          (Set.uIcc_subset_uIcc_left hmem2))
        ((hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem1)).mono_set
          (Set.uIcc_subset_uIcc_right hmem2))
      linarith
  have hcentral : ∫ α in (-a 0)..(a 0), E₂ α * ‖dirichletKernel X (-α)‖ ≤
      (C_ex / Real.log 4) * X ^ γ * (Real.log X) ^ (p + 1) := by
    rw [ha0, show -(1 / (2 * X)) = -1 / (2 * X) by ring]
    have hneg : -1 / (2 * X) ≤ 1 / (2 * X) := by
      rw [neg_div]; exact neg_le_self (by positivity)
    have hmono := intervalIntegral.integral_mono_on hneg
      ((hE₂_cont.mul hdk_cont.norm).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((hE₂_cont.const_mul X).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      fun α _ ↦ by
        rw [mul_comm X]
        exact mul_le_mul_of_nonneg_left (hdk_le_X α) (hE₂_nn α)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hex_X := hex (h := X) hX (by linarith) le_rfl
    have hlog_ge : 1 ≤ Real.log X / Real.log 4 :=
      (one_le_div hlog4).mpr (Real.log_le_log (by norm_num) hX)
    calc ∫ α in (-1 / (2 * X))..(1 / (2 * X)), E₂ α * ‖dirichletKernel X (-α)‖
        ≤ X * ∫ α in (-1 / (2 * X))..(1 / (2 * X)), E₂ α := hmono
      _ ≤ X * (C_ex * X ^ γ * (Real.log X) ^ p / X) :=
          mul_le_mul_of_nonneg_left hex_X (by positivity)
      _ = C_ex * X ^ γ * (Real.log X) ^ p := by field_simp [show X ≠ 0 by linarith]
      _ ≤ (C_ex * X ^ γ * (Real.log X) ^ p) * (Real.log X / Real.log 4) := by
          nlinarith [show 0 ≤ C_ex * X ^ γ * (Real.log X) ^ p by positivity]
      _ = (C_ex / Real.log 4) * X ^ γ * (Real.log X) ^ (p + 1) := by
          rw [pow_succ]; ring
  have hshell : ∀ j ∈ Finset.range J,
      (∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖) +
        (∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖) ≤
      2 * C_ex * X ^ γ * (Real.log X) ^ p := by
    intro j _
    rcases le_or_gt (1 / 2 : ℝ) ((2 : ℝ) ^ j / (2 * X)) with hge_half | hlt_half
    · have haj : a j = 1 / 2 := min_eq_left hge_half
      have haj1 : a (j + 1) = 1 / 2 := le_antisymm (ha_le_half _) (haj ▸ ha_mono j)
      rw [haj, haj1, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      positivity
    · have haj : a j = (2 : ℝ) ^ j / (2 * X) := min_eq_right hlt_half.le
      have haj_pos : 0 < a j := by rw [haj]; positivity
      have hdk_shell : ∀ α : ℝ, a j ≤ |α| → |α| ≤ 1 / 2 →
          ‖dirichletKernel X (-α)‖ ≤ X / (2 : ℝ) ^ j := by
        intro α hlo hhi
        have hα0 : -α ≠ 0 := neg_ne_zero.mpr (abs_pos.mp (haj_pos.trans_le hlo))
        have hmem : -α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [(abs_le.mp hhi).2], by linarith [(abs_le.mp hhi).1]⟩
        refine (norm_dirichletKernel_le (by linarith) hmem hα0).trans ((min_le_right _ _).trans ?_)
        rw [abs_neg, div_le_div_iff₀ (mul_pos (by norm_num) (haj_pos.trans_le hlo)) (by positivity)]
        rw [haj] at hlo
        have h1 : (2 : ℝ) ^ j ≤ 2 * X * |α| := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * X)).mp hlo
          linarith [show |α| * (2 * X) = 2 * X * |α| by ring]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
      have hleft_sh : ∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖ ≤
          (X / (2 : ℝ) ^ j) * ∫ α in (-a (j + 1))..(-a j), E₂ α := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith [ha_mono j])
          ((hE₂_cont.mul hdk_cont.norm).intervalIntegrable (μ := MeasureTheory.volume) _ _)
          ((hE₂_cont.const_mul _).intervalIntegrable (μ := MeasureTheory.volume) _ _) fun α hα ↦ ?_
        have habs : a j ≤ |α| ∧ |α| ≤ 1 / 2 :=
          ⟨by rw [abs_of_nonpos (by linarith [hα.2, haj_pos])]; linarith [hα.2],
           by rw [abs_of_nonpos (by linarith [hα.2, haj_pos])]; linarith [hα.1, ha_le_half (j + 1)]⟩
        rw [mul_comm (X / (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left (hdk_shell α habs.1 habs.2) (hE₂_nn α)
      have hright_sh : ∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖ ≤
          (X / (2 : ℝ) ^ j) * ∫ α in (a j)..(a (j + 1)), E₂ α := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (ha_mono j)
          ((hE₂_cont.mul hdk_cont.norm).intervalIntegrable (μ := MeasureTheory.volume) _ _)
          ((hE₂_cont.const_mul _).intervalIntegrable (μ := MeasureTheory.volume) _ _) fun α hα ↦ ?_
        have habs : a j ≤ |α| ∧ |α| ≤ 1 / 2 :=
          ⟨by rw [abs_of_nonneg (by linarith [hα.1, haj_pos])]; exact hα.1,
           by rw [abs_of_nonneg (by linarith [hα.1, haj_pos])]
              exact hα.2.trans (ha_le_half (j + 1))⟩
        rw [mul_comm (X / (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left (hdk_shell α habs.1 habs.2) (hE₂_nn α)
      have hsum_E₂ : (∫ α in (-a (j + 1))..(-a j), E₂ α) + (∫ α in (a j)..(a (j + 1)), E₂ α) ≤
          ∫ α in (-a (j + 1))..(a (j + 1)), E₂ α := by
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hE₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (-a (j + 1)) (-a j))
          (hE₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (-a j) (a (j + 1)))
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hE₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (-a j) (a j))
          (hE₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (a j) (a (j + 1)))
        have hmid_nn : 0 ≤ ∫ α in (-a j)..(a j), E₂ α :=
          intervalIntegral.integral_nonneg (by linarith [haj_pos]) fun _ _ ↦ hE₂_nn _
        linarith
      set h_j : ℝ := max 1 (X / (2 : ℝ) ^ (j + 1))
      have hh_j1 : 1 ≤ h_j := le_max_left _ _
      have hh_jX : h_j ≤ X := max_le (by linarith)
        (div_le_self (by linarith) (one_le_pow₀ (by norm_num)))
      have haj1_le : a (j + 1) ≤ 1 / (2 * h_j) := by
        rcases le_or_gt (1 : ℝ) (X / (2 : ℝ) ^ (j + 1)) with h1 | h2
        · have hh_eq : h_j = X / (2 : ℝ) ^ (j + 1) := max_eq_right h1
          have hdiv_eq : 1 / (2 * h_j) = (2 : ℝ) ^ (j + 1) / (2 * X) := by
            rw [hh_eq]; field_simp [show X ≠ 0 by linarith]
          rw [hdiv_eq]; exact min_le_right _ _
        · have hh_eq : h_j = 1 := max_eq_left h2.le
          rw [hh_eq, mul_one]; exact ha_le_half (j + 1)
      have hint_hj : ∫ α in (-a (j + 1))..(a (j + 1)), E₂ α ≤
          C_ex * X ^ γ * (Real.log X) ^ p * ((2 : ℝ) ^ (j + 1) / X) := by
        have hlo_j : -1 / (2 * h_j) ≤ -a (j + 1) := by
          rw [neg_div]; exact neg_le_neg haj1_le
        have hsub := intervalIntegral.integral_mono_interval
          hlo_j (neg_le_self (ha_nonneg (j + 1))) haj1_le
          (MeasureTheory.ae_of_all _ fun _ ↦ hE₂_nn _)
          (hE₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / (2 * h_j)) (1 / (2 * h_j)))
        have hex_j := hex hX hh_j1 hh_jX
        have hinv_hj : 1 / h_j ≤ (2 : ℝ) ^ (j + 1) / X := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hle : X / (2 : ℝ) ^ (j + 1) ≤ h_j := le_max_right _ _
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))).mp hle
          linarith
        calc ∫ α in (-a (j + 1))..(a (j + 1)), E₂ α
            ≤ ∫ α in (-1 / (2 * h_j))..(1 / (2 * h_j)), E₂ α := hsub
          _ ≤ C_ex * X ^ γ * (Real.log X) ^ p / h_j := hex_j
          _ = C_ex * X ^ γ * (Real.log X) ^ p * (1 / h_j) := by ring
          _ ≤ C_ex * X ^ γ * (Real.log X) ^ p * ((2 : ℝ) ^ (j + 1) / X) := by gcongr
      calc (∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖) +
            (∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖)
          ≤ (X / (2 : ℝ) ^ j) *
              ((∫ α in (-a (j + 1))..(-a j), E₂ α) + (∫ α in (a j)..(a (j + 1)), E₂ α)) := by
            linarith [hleft_sh, hright_sh]
        _ ≤ (X / (2 : ℝ) ^ j) * (C_ex * X ^ γ * (Real.log X) ^ p * ((2 : ℝ) ^ (j + 1) / X)) :=
            mul_le_mul_of_nonneg_left (hsum_E₂.trans hint_hj) (by positivity)
        _ = 2 * C_ex * X ^ γ * (Real.log X) ^ p := by
            rw [pow_succ]; field_simp [show X ≠ 0 by linarith]
  have hfull : ∫ α in (-1 / 2 : ℝ)..(1 / 2), E₂ α * ‖dirichletKernel X (-α)‖ ≤
      (C_ex * (1 / Real.log 4 + 8 / Real.log 2)) * X ^ γ * (Real.log X) ^ (p + 1) := by
    have hteleJ := htele J
    rw [haJ, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hteleJ
    rw [hteleJ]
    have hsumJ : ∑ j ∈ Finset.range J,
          ((∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖) +
            ∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖) ≤
        (J : ℝ) * (2 * C_ex * X ^ γ * (Real.log X) ^ p) :=
      (Finset.sum_le_sum hshell).trans (by simp)
    calc (∫ α in (-a 0)..(a 0), E₂ α * ‖dirichletKernel X (-α)‖) + ∑ j ∈ Finset.range J,
            ((∫ α in (-a (j + 1))..(-a j), E₂ α * ‖dirichletKernel X (-α)‖) +
              ∫ α in (a j)..(a (j + 1)), E₂ α * ‖dirichletKernel X (-α)‖)
        ≤ (C_ex / Real.log 4) * X ^ γ * (Real.log X) ^ (p + 1) +
            (4 * Real.log X / Real.log 2) * (2 * C_ex * X ^ γ * (Real.log X) ^ p) :=
          add_le_add hcentral (hsumJ.trans (mul_le_mul_of_nonneg_right hJ_le (by positivity)))
      _ = (C_ex * (1 / Real.log 4 + 8 / Real.log 2)) * X ^ γ * (Real.log X) ^ (p + 1) := by
          rw [pow_succ]; ring
  have hpow_k : (2 * C_s * X) ^ (k - 2) * X ^ γ = (2 * C_s) ^ (k - 2) * X ^ ((k : ℝ) - 2 + γ) := by
    have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub hk
    calc (2 * C_s * X) ^ (k - 2) * X ^ γ
        = (2 * C_s) ^ (k - 2) * X ^ (k - 2) * X ^ γ := by rw [mul_pow]
      _ = (2 * C_s) ^ (k - 2) * (X ^ ((k : ℝ) - 2) * X ^ γ) := by
          rw [← Real.rpow_natCast X (k - 2), hk_cast]; ring
      _ = (2 * C_s) ^ (k - 2) * X ^ ((k : ℝ) - 2 + γ) := by
          rw [← Real.rpow_add (by positivity)]
  calc ‖intervalMean X (fun x ↦ ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))‖
      ≤ (2 * C_s * X) ^ (k - 2) * ∫ α in (-1 / 2 : ℝ)..(1 / 2), E₂ α * ‖dirichletKernel X (-α)‖ :=
        hmean_le
    _ ≤ (2 * C_s * X) ^ (k - 2) *
          ((C_ex * (1 / Real.log 4 + 8 / Real.log 2)) * X ^ γ * (Real.log X) ^ (p + 1)) := by gcongr
    _ = ((2 * C_s) ^ (k - 2) * (C_ex * (1 / Real.log 4 + 8 / Real.log 2))) *
          X ^ ((k : ℝ) - 2 + γ) * (Real.log X) ^ (p + 1) := by
        calc (2 * C_s * X) ^ (k - 2) *
              ((C_ex * (1 / Real.log 4 + 8 / Real.log 2)) * X ^ γ * (Real.log X) ^ (p + 1))
            = ((2 * C_s * X) ^ (k - 2) * X ^ γ) *
                (C_ex * (1 / Real.log 4 + 8 / Real.log 2)) * (Real.log X) ^ (p + 1) := by ring
          _ = _ := by rw [hpow_k]; ring
    _ ≤ ((2 * C_s) ^ (k - 2) * (C_ex * (1 / Real.log 4 + 8 / Real.log 2)) + 1) *
          X ^ ((k : ℝ) - 2 + γ) * (Real.log X) ^ (p + 1) := by
        nlinarith [show 0 ≤ X ^ ((k : ℝ) - 2 + γ) * (Real.log X) ^ (p + 1) by positivity]

/-- Under the Riemann Hypothesis, for every `k ≥ 2` and `X ≥ 4`,
`‖E_X(∫_0^1 S_0(α, x)^k I(X, -α) dα)‖ ≤ C_k * X^{k - 1} * (log X)^3`. -/
theorem exists_norm_intervalMean_circle_integral_le_rh (hRH : RiemannHypothesis) :
    ∀ {k : ℕ}, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 4 ≤ X →
      ‖intervalMean X (fun x ↦
        ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))‖ ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  intro k hk
  obtain ⟨C_ex, hC_ex, hex⟩ := exists_intervalMean_expSumCentered_sq_le_rh hRH
  obtain ⟨C, hC, hcore⟩ := exists_norm_intervalMean_circle_integral_le_core (γ := 1) 2 hC_ex
    (fun hX hh1 hhX ↦ by rw [Real.rpow_one]; exact hex hX hh1 hhX) hk
  refine ⟨C, hC, fun {X} hX ↦ ?_⟩
  have h1 := hcore hX
  have hk_eq : X ^ ((k : ℝ) - 2 + 1) = X ^ (k - 1) := by
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 2 + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast
      ring
    rw [← hsub, Real.rpow_natCast]
  rw [hk_eq] at h1
  exact h1

/-- Unconditional general-`B` mean circle-integral bound: for every `k ≥ 2` and `η > 0`,
`‖E_X(∫_0^1 S_0(α, x)^k I(X, -α) dα)‖ ≤ C * X^{k - 2 + (4B + 2) / 3 + η}` where
`B = zetaZeroSup`. -/
theorem exists_norm_intervalMean_circle_integral_le_general :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 4 ≤ X →
      ‖intervalMean X (fun x ↦
        ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))‖ ≤
        C * X ^ ((k : ℝ) - 2 + (4 * zetaZeroSup + 2) / 3 + η) := by
  intro k hk η hη
  set B : ℝ := zetaZeroSup
  have hB_lo : 1 / 2 ≤ B := half_le_zetaZeroSup
  have hB_hi : B ≤ 1 := zetaZeroSup_le_one
  obtain ⟨C_ex, hC_ex, hex⟩ :=
    exists_intervalMean_expSumCentered_sq_le_general (η := η / 2) (by positivity)
  obtain ⟨C, hC, hcore⟩ := exists_norm_intervalMean_circle_integral_le_core
    (γ := 2 * B + η / 2) 0 hC_ex
    (fun hX hh1 hhX ↦ by rw [pow_zero, mul_one]; exact hex hX hh1 hhX) hk
  refine ⟨C * (2 / η) + 1, by positivity, fun {X} hX ↦ ?_⟩
  have h1 := hcore hX
  have hlog_rpow : Real.log X ≤ (2 / η) * X ^ (η / 2) := by
    have h2 := log_le_rpow_div (by positivity : 0 < X) (by positivity : 0 < η / 2)
    rwa [one_div_div] at h2
  have hexp_le : (k : ℝ) - 2 + (2 * B + η / 2) + η / 2 ≤
      (k : ℝ) - 2 + (4 * B + 2) / 3 + η := by linarith
  have hpow_le : X ^ ((k : ℝ) - 2 + (2 * B + η / 2)) * X ^ (η / 2) ≤
      X ^ ((k : ℝ) - 2 + (4 * B + 2) / 3 + η) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  calc ‖intervalMean X (fun x ↦ ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α))‖
      ≤ C * X ^ ((k : ℝ) - 2 + (2 * B + η / 2)) * (Real.log X) ^ (0 + 1) := h1
    _ = C * X ^ ((k : ℝ) - 2 + (2 * B + η / 2)) * Real.log X := by ring
    _ ≤ C * X ^ ((k : ℝ) - 2 + (2 * B + η / 2)) * ((2 / η) * X ^ (η / 2)) := by gcongr
    _ = (C * (2 / η)) * (X ^ ((k : ℝ) - 2 + (2 * B + η / 2)) * X ^ (η / 2)) := by ring
    _ ≤ (C * (2 / η)) * X ^ ((k : ℝ) - 2 + (4 * B + 2) / 3 + η) := by gcongr
    _ ≤ (C * (2 / η) + 1) * X ^ ((k : ℝ) - 2 + (4 * B + 2) / 3 + η) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Papers.arxiv_2409_13368
