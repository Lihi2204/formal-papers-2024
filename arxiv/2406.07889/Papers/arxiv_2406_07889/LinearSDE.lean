module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2406_07889.LimitingODE

/-!
# Linear Bifractional SDE: Dyadic Riemann Sums, Duhamel Existence, and Pathwise Uniqueness

Existence and pathwise uniqueness of continuous solutions to the linear stochastic differential
equation driven by a bifractional Brownian motion `W`:
`X_t = x₀ + ∫ 0..t, θ(s) X_s ds + ε W_t` (`0 ≤ t ≤ T`).

## Main declarations

* `Papers.«arxiv-2406.07889».dyadicNode` and
  `Papers.«arxiv-2406.07889».tendsto_dyadicRiemannSum`: dyadic grid approximation of interval
  integrals `∫ 0..t, g(s) w(s) ds` for bounded integrable `g` and continuous `w`.
* `Papers.«arxiv-2406.07889».isLinearBifbmSDESolution_linearBifbmSDESolution`: existence of a
  pathwise continuous solution via the explicit Duhamel variation-of-constants formula
  `linearBifbmSDESolution`.
* `Papers.«arxiv-2406.07889».ae_eq_of_isLinearBifbmSDESolution` and
  `Papers.«arxiv-2406.07889».eq_duhamel_of_isLinearBifbmSDESolution`: pathwise uniqueness on
  `[0, T]` via Grönwall comparison and a.e. identification with `linearBifbmSDESolution`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 3 (equation (3.1)).

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Dyadic Riemann sum approximation -/

/-- The `k`-th dyadic grid node `(k : ℝ) / 2 ^ n * t` on `[0, t]`. -/
noncomputable def dyadicNode (t : ℝ) (n k : ℕ) : ℝ :=
  (k : ℝ) / (2 : ℝ) ^ n * t

/-- Definitional unfolding of `dyadicNode`. -/
theorem dyadicNode_def (t : ℝ) (n k : ℕ) :
    dyadicNode t n k = (k : ℝ) / (2 : ℝ) ^ n * t := by
  rfl

/-- At `k = 0`, `dyadicNode t n 0 = 0`. -/
@[simp]
theorem dyadicNode_zero (t : ℝ) (n : ℕ) : dyadicNode t n 0 = 0 := by
  simp [dyadicNode_def]

/-- At `k = 2 ^ n`, `dyadicNode t n (2 ^ n) = t`. -/
@[simp]
theorem dyadicNode_two_pow (t : ℝ) (n : ℕ) : dyadicNode t n (2 ^ n) = t := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [dyadicNode_def]
  push_cast
  field_simp [hpow]

/-- Monotonicity of `dyadicNode t n` in the node index when `0 ≤ t`. -/
theorem dyadicNode_mono {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : Monotone (dyadicNode t n) := by
  intro i j hij
  rw [dyadicNode_def, dyadicNode_def]
  gcongr

/-- For `k ≤ 2 ^ n` and `0 ≤ t`, `dyadicNode t n k ∈ [0, t]`. -/
theorem dyadicNode_mem_Icc {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicNode t n k ∈ Icc 0 t := by
  refine ⟨?_, ?_⟩
  · simpa [dyadicNode_zero] using dyadicNode_mono ht n (Nat.zero_le k)
  · simpa [dyadicNode_two_pow] using dyadicNode_mono ht n hk

/-- Uniform mesh spacing `dyadicNode t n (k + 1) - dyadicNode t n k = t / 2 ^ n`. -/
theorem dyadicNode_sub (t : ℝ) (n k : ℕ) :
    dyadicNode t n (k + 1) - dyadicNode t n k = t / (2 : ℝ) ^ n := by
  rw [dyadicNode_def, dyadicNode_def]
  push_cast
  ring

/-- Convergence of dyadic Riemann sums of `g * w` to `∫ s in 0..t, g s * w s` for bounded
interval-integrable `g` and continuous `w` on `[0, t]`. -/
theorem tendsto_dyadicRiemannSum {g w : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hg_int : IntervalIntegrable g volume 0 t)
    (hg_bdd : ∀ s ∈ Icc 0 t, |g s| ≤ M)
    (hw_cont : ContinuousOn w (Icc 0 t)) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 ^ n),
        (∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s) * w (dyadicNode t n k))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g s * w s)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [dyadicNode_def]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg_bdd 0 (left_mem_Icc.mpr ht_pos.le))
  have hgw_int : IntervalIntegrable (fun s ↦ g s * w s) volume 0 t :=
    hg_int.mul_continuousOn (by rwa [uIcc_of_le ht_pos.le])
  rw [Metric.tendsto_atTop]
  intro η hη
  have hM1 : 0 < (M + 1) * t := by positivity
  have hw_uc : UniformContinuousOn w (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (η / ((M + 1) * t))
    (div_pos hη hM1)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos ht_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : t / (2 : ℝ) ^ n < δ := by
    have hpow_le : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 : t * (2⁻¹ : ℝ) ^ n < δ := by
      calc t * (2⁻¹ : ℝ) ^ n ≤ t * (2⁻¹ : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le ht_pos.le
        _ < δ := by rw [mul_comm]; exact (lt_div_iff₀ ht_pos).mp hN
    simpa [div_eq_mul_inv] using h2
  have hint_sub : ∀ k < 2 ^ n,
      IntervalIntegrable (fun s ↦ g s * w s) volume
        (dyadicNode t n k) (dyadicNode t n (k + 1)) :=
    fun k hk ↦ hgw_int.mono_set (by
      rw [uIcc_of_le (dyadicNode_mono ht_pos.le n k.le_succ), uIcc_of_le ht_pos.le]
      exact Icc_subset_Icc (dyadicNode_mem_Icc ht_pos.le n (Nat.le_of_lt hk)).1
        (dyadicNode_mem_Icc ht_pos.le n hk).2)
  have hsum_full :
      (∫ s in (0 : ℝ)..t, g s * w s) =
        ∑ k ∈ Finset.range (2 ^ n),
          ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s * w s := by
    have hsum := (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
    rwa [dyadicNode_zero, dyadicNode_two_pow] at hsum
  have hg_sub : ∀ k ∈ Finset.range (2 ^ n),
      IntervalIntegrable g volume (dyadicNode t n k) (dyadicNode t n (k + 1)) := fun k hk ↦ by
    have hk' : k < 2 ^ n := Finset.mem_range.mp hk
    refine hg_int.mono_set ?_
    rw [uIcc_of_le (dyadicNode_mono ht_pos.le n k.le_succ), uIcc_of_le ht_pos.le]
    exact Icc_subset_Icc (dyadicNode_mem_Icc ht_pos.le n (Nat.le_of_lt hk')).1
      (dyadicNode_mem_Icc ht_pos.le n hk').2
  have hdiff_sum :
      (∑ k ∈ Finset.range (2 ^ n),
          (∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s) * w (dyadicNode t n k)) -
        (∫ s in (0 : ℝ)..t, g s * w s) =
      ∑ k ∈ Finset.range (2 ^ n),
        ∫ s in dyadicNode t n k..dyadicNode t n (k + 1),
          g s * (w (dyadicNode t n k) - w s) := by
    rw [hsum_full, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← intervalIntegral.integral_mul_const]
    have hconst_int : IntervalIntegrable (fun s ↦ g s * w (dyadicNode t n k)) volume
        (dyadicNode t n k) (dyadicNode t n (k + 1)) :=
      (hg_sub k hk).mul_const (w (dyadicNode t n k))
    rw [← intervalIntegral.integral_sub hconst_int (hint_sub k (Finset.mem_range.mp hk))]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [Real.dist_eq, hdiff_sum]
  have hterm_le : ∀ k ∈ Finset.range (2 ^ n),
      |∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s * (w (dyadicNode t n k) - w s)| ≤
        (M * (η / ((M + 1) * t))) * (dyadicNode t n (k + 1) - dyadicNode t n k) := by
    intro k hk
    have hk' : k < 2 ^ n := Finset.mem_range.mp hk
    have hle_node : dyadicNode t n k ≤ dyadicNode t n (k + 1) :=
      dyadicNode_mono ht_pos.le n k.le_succ
    have hk_mem : dyadicNode t n k ∈ Icc 0 t := dyadicNode_mem_Icc ht_pos.le n hk'.le
    have hk1_mem : dyadicNode t n (k + 1) ∈ Icc 0 t := dyadicNode_mem_Icc ht_pos.le n hk'
    have hsub_Icc : Icc (dyadicNode t n k) (dyadicNode t n (k + 1)) ⊆ Icc 0 t :=
      Icc_subset_Icc hk_mem.1 hk1_mem.2
    have hsub_int : IntervalIntegrable (fun s ↦ g s * (w (dyadicNode t n k) - w s)) volume
        (dyadicNode t n k) (dyadicNode t n (k + 1)) :=
      (hg_sub k hk).mul_continuousOn (by
        rw [uIcc_of_le hle_node]
        exact continuousOn_const.sub (hw_cont.mono hsub_Icc))
    calc |∫ s in dyadicNode t n k..dyadicNode t n (k + 1),
            g s * (w (dyadicNode t n k) - w s)|
        ≤ ∫ s in dyadicNode t n k..dyadicNode t n (k + 1),
            |g s * (w (dyadicNode t n k) - w s)| :=
          intervalIntegral.abs_integral_le_integral_abs hle_node
      _ ≤ ∫ _ in dyadicNode t n k..dyadicNode t n (k + 1), M * (η / ((M + 1) * t)) := by
          refine intervalIntegral.integral_mono_on hle_node hsub_int.abs intervalIntegrable_const
            fun s hs ↦ ?_
          have hs_mem : s ∈ Icc 0 t := hsub_Icc hs
          have hdist_s : dist (dyadicNode t n k) s < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
            exact (sub_le_sub_right hs.2 _).trans_lt
              (by rw [dyadicNode_sub]; exact hstep_lt)
          have hw_le : |w (dyadicNode t n k) - w s| ≤ η / ((M + 1) * t) := by
            rw [← Real.dist_eq]
            exact (hδ _ hk_mem _ hs_mem hdist_s).le
          rw [abs_mul]
          exact mul_le_mul (hg_bdd s hs_mem) hw_le (abs_nonneg _) hM
      _ = (M * (η / ((M + 1) * t))) * (dyadicNode t n (k + 1) - dyadicNode t n k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsum_abs :
      |∑ k ∈ Finset.range (2 ^ n),
          ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s * (w (dyadicNode t n k) - w s)| ≤
        M * (η / ((M + 1) * t)) * t := by
    calc |∑ k ∈ Finset.range (2 ^ n),
            ∫ s in dyadicNode t n k..dyadicNode t n (k + 1),
              g s * (w (dyadicNode t n k) - w s)|
        ≤ ∑ k ∈ Finset.range (2 ^ n),
            |∫ s in dyadicNode t n k..dyadicNode t n (k + 1),
              g s * (w (dyadicNode t n k) - w s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ n),
            (M * (η / ((M + 1) * t))) * (dyadicNode t n (k + 1) - dyadicNode t n k) :=
          Finset.sum_le_sum hterm_le
      _ = (M * (η / ((M + 1) * t))) *
            ∑ k ∈ Finset.range (2 ^ n), (dyadicNode t n (k + 1) - dyadicNode t n k) :=
          (Finset.mul_sum _ _ _).symm
      _ = (M * (η / ((M + 1) * t))) * t := by
          rw [Finset.sum_range_sub (dyadicNode t n), dyadicNode_zero, dyadicNode_two_pow, sub_zero]
  have hlt_eta : M * (η / ((M + 1) * t)) * t < η := by
    have hfrac : M * (η / ((M + 1) * t)) * t = (M / (M + 1)) * η := by
      field_simp [ht_pos.ne', (by positivity : M + 1 ≠ 0)]
    rw [hfrac]
    have hM_lt : M / (M + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact mul_lt_of_lt_one_left hη hM_lt
  exact hsum_abs.trans_lt hlt_eta

/-! ### Duhamel factorization, existence, and pathwise uniqueness -/

private lemma duhamel_factorization {x₀ ε T L : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 T)) :
    let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, θ r
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, θ s * Real.exp (-F s) * w s
    (∀ t ∈ Icc 0 T,
      limitingODE x₀ θ t + ε * w t +
          ε * ∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * w s =
        Real.exp (F t) * (x₀ + ε * G t) + ε * w t) ∧
    (∀ t ∈ Icc 0 T,
      Real.exp (F t) * (x₀ + ε * G t) + ε * w t =
        x₀ + (∫ s in (0 : ℝ)..t, θ s * (Real.exp (F s) * (x₀ + ε * G s) + ε * w s)) +
          ε * w t) := by
  intro F G
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hF_ac : AbsolutelyContinuousOnInterval F 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hF_maps : MapsTo F (uIcc 0 T) (Icc (-(L * T)) (L * T)) := fun s hs ↦ by
    rw [uIcc_of_le hT] at hs
    exact abs_le.mp ((abs_integral_le_mul_of_bdd hs.1 fun r hr ↦
      hθ_bdd r ⟨hr.1, hr.2.trans hs.2⟩).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left hs.2 hL))
  have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (F s)) 0 T :=
    (lipschitzOnWith_exp_Icc (L := L) (T := T)).comp_absolutelyContinuousOnInterval hF_maps hF_ac
  have hnegF_cont : ContinuousOn (fun s ↦ Real.exp (-F s)) (Icc 0 T) := by
    have hFc : ContinuousOn F (Icc 0 T) := by rw [← uIcc_of_le hT]; exact hF_ac.continuousOn
    exact Real.continuous_exp.comp_continuousOn hFc.neg
  have hker_int : IntervalIntegrable (fun s ↦ θ s * Real.exp (-F s) * w s) volume 0 T :=
    (hint.mul_continuousOn (by rw [uIcc_of_le hT]; exact hnegF_cont)).mul_continuousOn
      (by rw [uIcc_of_le hT]; exact hw_cont)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 T :=
    hker_int.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 T := by
    rw [absolutelyContinuousOnInterval_iff]
    intro η hη
    exact ⟨1, zero_lt_one, fun (n, _) _ _ ↦ by simpa using hη⟩
  have hH_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (F s) * (x₀ + ε * G s)) 0 T :=
    hE_ac.mul (hconst_ac.add (hG_ac.const_mul ε))
  have hfact : ∀ t ∈ Icc 0 T,
      limitingODE x₀ θ t + ε * w t +
          ε * ∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * w s =
        Real.exp (F t) * (x₀ + ε * G t) + ε * w t := by
    intro t ht
    have hint_t : IntervalIntegrable θ volume 0 t :=
      hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hcongr : (∫ s in (0 : ℝ)..t, θ s * Real.exp (∫ r in s..t, θ r) * w s) =
        Real.exp (F t) * G t := by
      dsimp only [G]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hint_s : IntervalIntegrable θ volume 0 s :=
        hint_t.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
      have hsub : ∫ r in s..t, θ r = F t - F s :=
        (intervalIntegral.integral_interval_sub_left hint_t hint_s).symm
      rw [hsub, sub_eq_add_neg, Real.exp_add]
      ring
    rw [limitingODE_apply, hcongr]
    change x₀ * Real.exp (F t) + ε * w t + ε * (Real.exp (F t) * G t) =
      Real.exp (F t) * (x₀ + ε * G t) + ε * w t
    ring
  refine ⟨hfact, fun t ht ↦ ?_⟩
  let H : ℝ → ℝ := fun s ↦ Real.exp (F s) * (x₀ + ε * G s)
  have hHt_ac : AbsolutelyContinuousOnInterval H 0 t :=
    hH_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hftc := hHt_ac.integral_deriv_eq_sub
  have hH0 : H 0 = x₀ := by simp [H, F, G]
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      deriv H s = θ s * (H s + ε * w s) := by
    filter_upwards [hint.ae_hasDerivAt_integral, hker_int.ae_hasDerivAt_integral]
      with s hsF hsG hst
    have hs_mem : s ∈ uIcc 0 T := by
      rw [uIcc_of_le hT]
      rw [uIoc_of_le ht.1] at hst
      exact ⟨hst.1.le, hst.2.trans ht.2⟩
    have h0_mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT
    have hdsF : HasDerivAt F (θ s) s := hsF hs_mem 0 h0_mem
    have hdsG : HasDerivAt G (θ s * Real.exp (-F s) * w s) s := hsG hs_mem 0 h0_mem
    have hdsE : HasDerivAt (fun r ↦ Real.exp (F r)) (Real.exp (F s) * θ s) s :=
      (Real.hasDerivAt_exp (F s)).comp s hdsF
    have hdsR : HasDerivAt (fun r ↦ x₀ + ε * G r) (ε * (θ s * Real.exp (-F s) * w s)) s :=
      (hdsG.const_mul ε).const_add x₀
    have hdsH : HasDerivAt H
        (Real.exp (F s) * θ s * (x₀ + ε * G s) +
          Real.exp (F s) * (ε * (θ s * Real.exp (-F s) * w s))) s :=
      hdsE.mul hdsR
    have hcancel : Real.exp (F s) * Real.exp (-F s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hdsH.deriv]
    dsimp only [H]
    calc Real.exp (F s) * θ s * (x₀ + ε * G s) +
          Real.exp (F s) * (ε * (θ s * Real.exp (-F s) * w s))
        = θ s * (Real.exp (F s) * (x₀ + ε * G s)) +
            ε * θ s * (Real.exp (F s) * Real.exp (-F s)) * w s := by ring
      _ = θ s * (Real.exp (F s) * (x₀ + ε * G s) + ε * w s) := by rw [hcancel]; ring
  rw [hH0, intervalIntegral.integral_congr_ae hae] at hftc
  linarith

/-- Existence of a solution to the linear SDE driven by a bifractional Brownian motion `W`:
`linearBifbmSDESolution x₀ ε θ W` satisfies `IsLinearBifbmSDESolution x₀ ε T θ W P`. -/
theorem isLinearBifbmSDESolution_linearBifbmSDESolution {Ω : Type*} [MeasurableSpace Ω]
    {H K x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) (hW : IsBifractionalBrownianMotion H K W P) :
    IsLinearBifbmSDESolution x₀ ε T θ W P (linearBifbmSDESolution x₀ ε θ W) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hF_ac : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0 : ℝ)..s, θ r) 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hF_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, θ r) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact hF_ac.continuousOn
  have hExpF_cont : ContinuousOn (fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, θ r)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hF_cont
  have hnegF_cont : ContinuousOn (fun s ↦ Real.exp (-∫ r in (0 : ℝ)..s, θ r)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hF_cont.neg
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hW.ae_continuous] with ω hω
    have hw_cont : Continuous (fun t : ℝ ↦ W t.toNNReal ω) := hω.comp continuous_real_toNNReal
    have hfact := (duhamel_factorization (x₀ := x₀) (ε := ε) hT hθ_meas hθ_bdd
      hw_cont.continuousOn).1
    have hker_int : IntervalIntegrable
        (fun s ↦ θ s * Real.exp (-∫ r in (0 : ℝ)..s, θ r) * W s.toNNReal ω) volume 0 T :=
      (hint.mul_continuousOn (by rw [uIcc_of_le hT]; exact hnegF_cont)).mul_continuousOn
        (by rw [uIcc_of_le hT]; exact hw_cont.continuousOn)
    have hG_cont : ContinuousOn
        (fun t ↦ ∫ s in (0 : ℝ)..t,
          θ s * Real.exp (-∫ r in (0 : ℝ)..s, θ r) * W s.toNNReal ω) (Icc 0 T) := by
      rw [← uIcc_of_le hT]
      exact (hker_int.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)).continuousOn
    have hRHS_cont : ContinuousOn
        (fun t ↦ Real.exp (∫ r in (0 : ℝ)..t, θ r) *
          (x₀ + ε * ∫ s in (0 : ℝ)..t,
            θ s * Real.exp (-∫ r in (0 : ℝ)..s, θ r) * W s.toNNReal ω) + ε * W t.toNNReal ω)
        (Icc 0 T) :=
      (hExpF_cont.mul (continuousOn_const.add (continuousOn_const.mul hG_cont))).add
        (continuousOn_const.mul hw_cont.continuousOn)
    exact hRHS_cont.congr fun t ht ↦ by
      simpa only [linearBifbmSDESolution_apply] using hfact t ht
  · intro t ht
    let g : ℝ → ℝ := fun s ↦ θ s * Real.exp (∫ r in s..t, θ r)
    have hg_cont_exp : ContinuousOn (fun s ↦ Real.exp (∫ r in s..t, θ r)) (Icc 0 t) := by
      have hsub_eq : EqOn (fun s ↦ Real.exp (∫ r in s..t, θ r))
          (fun s ↦ Real.exp ((∫ r in (0 : ℝ)..t, θ r) - ∫ r in (0 : ℝ)..s, θ r)) (Icc 0 t) := by
        intro s hs
        have hint_t : IntervalIntegrable θ volume 0 t :=
          hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
        have hint_s : IntervalIntegrable θ volume 0 s :=
          hint_t.mono_set (by
            rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
        dsimp only
        rw [intervalIntegral.integral_interval_sub_left hint_t hint_s]
      exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.sub (hF_cont.mono (Icc_subset_Icc_right ht.2)))).congr hsub_eq
    have hg_int : IntervalIntegrable g volume 0 t :=
      (hint.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)).mul_continuousOn
        (by rw [uIcc_of_le ht.1]; exact hg_cont_exp)
    have hg_bdd : ∀ s ∈ Icc 0 t, |g s| ≤ L * Real.exp (L * t) := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hexp_le : Real.exp (∫ r in s..t, θ r) ≤ Real.exp (L * t) := by
        refine Real.exp_le_exp.mpr ?_
        have habs := abs_integral_le_mul_of_bdd hs.2 fun r hr ↦
          hθ_bdd r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
        exact ((abs_le.mp habs).2).trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hL)
      rw [show g s = θ s * Real.exp (∫ r in s..t, θ r) from rfl, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hθ_bdd s hsT) hexp_le (Real.exp_pos _).le hL
    let S : ℕ → Ω → ℝ := fun n ω ↦
      ∑ k ∈ Finset.range (2 ^ n),
        (∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s) *
          W (dyadicNode t n k).toNNReal ω
    have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S n) P := fun n ↦
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hW.aemeasurable (dyadicNode t n k).toNNReal).aestronglyMeasurable.const_mul _)
    have htend_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ S n ω) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, g s * W s.toNNReal ω)) := by
      filter_upwards [hW.ae_continuous] with ω hω
      exact tendsto_dyadicRiemannSum ht.1 hg_int hg_bdd
        (hω.comp continuous_real_toNNReal).continuousOn
    have hI_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, g s * W s.toNNReal ω) P :=
      aestronglyMeasurable_of_tendsto_ae atTop hS_meas htend_ae
    have hfull_meas :
        AEStronglyMeasurable (fun ω ↦ limitingODE x₀ θ t + ε * W t.toNNReal ω +
          ε * ∫ s in (0 : ℝ)..t, g s * W s.toNNReal ω) P :=
      (aestronglyMeasurable_const.add
        ((hW.aemeasurable t.toNNReal).aestronglyMeasurable.const_mul ε)).add
        (hI_meas.const_mul ε)
    have hsol_eq : linearBifbmSDESolution x₀ ε θ W t =
        fun ω ↦ limitingODE x₀ θ t + ε * W t.toNNReal ω +
          ε * ∫ s in (0 : ℝ)..t, g s * W s.toNNReal ω := by
      ext ω
      rw [linearBifbmSDESolution_apply]
    rw [hsol_eq]
    exact hfull_meas.aemeasurable
  · filter_upwards [hW.ae_continuous] with ω hω
    have hw_cont : Continuous (fun t : ℝ ↦ W t.toNNReal ω) := hω.comp continuous_real_toNNReal
    have hdu := duhamel_factorization (x₀ := x₀) (ε := ε) hT hθ_meas hθ_bdd hw_cont.continuousOn
    intro t ht
    have hfact_all : ∀ s ∈ Icc 0 T,
        linearBifbmSDESolution x₀ ε θ W s ω =
          Real.exp (∫ r in (0 : ℝ)..s, θ r) *
            (x₀ + ε * ∫ τ in (0 : ℝ)..s,
              θ τ * Real.exp (-∫ r in (0 : ℝ)..τ, θ r) * W τ.toNNReal ω) +
          ε * W s.toNNReal ω :=
      fun s hs ↦ by simpa only [linearBifbmSDESolution_apply] using hdu.1 s hs
    have hcongr_int :
        (∫ s in (0 : ℝ)..t, θ s * linearBifbmSDESolution x₀ ε θ W s ω) =
          ∫ s in (0 : ℝ)..t,
            θ s * (Real.exp (∫ r in (0 : ℝ)..s, θ r) *
              (x₀ + ε * ∫ τ in (0 : ℝ)..s,
                θ τ * Real.exp (-∫ r in (0 : ℝ)..τ, θ r) * W τ.toNNReal ω) +
              ε * W s.toNNReal ω) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [hfact_all s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hfact_all t ht, hcongr_int]
    exact hdu.2 t ht

/-- Pathwise uniqueness on `[0, T]` for `IsLinearBifbmSDESolution`. -/
theorem ae_eq_of_isLinearBifbmSDESolution {Ω : Type*} [MeasurableSpace Ω]
    {x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X Y : ℝ → Ω → ℝ}
    (hT : 0 ≤ T) (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L)
    (hX : IsLinearBifbmSDESolution x₀ ε T θ W P X)
    (hY : IsLinearBifbmSDESolution x₀ ε T θ W P Y) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = Y t ω := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  filter_upwards [hX.ae_continuousOn, hY.ae_continuousOn, hX.ae_eq_integral, hY.ae_eq_integral]
    with ω hXc hYc hXi hYi
  let u : ℝ → ℝ := fun t ↦ |X t ω - Y t ω|
  have hu_cont : ContinuousOn u (Icc 0 T) := (hXc.sub hYc).abs
  have hint_prod (Z : ℝ → ℝ) (hZc : ContinuousOn Z (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ θ s * Z s) volume 0 t :=
    ((intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)).mul_continuousOn
      (by rw [uIcc_of_le ht.1]; exact hZc.mono (Icc_subset_Icc_right ht.2))
  have hgron_le : ∀ t ∈ Icc 0 T, u t ≤ (0 : ℝ) + L * ∫ s in (0 : ℝ)..t, u s := fun t ht ↦ by
    have hsub_eq : X t ω - Y t ω = ∫ s in (0 : ℝ)..t, θ s * (X s ω - Y s ω) := by
      rw [hXi t ht, hYi t ht]
      have h1 := hint_prod (X · ω) hXc ht
      have h2 := hint_prod (Y · ω) hYc ht
      rw [show (x₀ + (∫ s in (0 : ℝ)..t, θ s * X s ω) + ε * W t.toNNReal ω) -
            (x₀ + (∫ s in (0 : ℝ)..t, θ s * Y s ω) + ε * W t.toNNReal ω) =
            (∫ s in (0 : ℝ)..t, θ s * X s ω) - ∫ s in (0 : ℝ)..t, θ s * Y s ω by ring,
        ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsub_int := hint_prod (fun s ↦ X s ω - Y s ω) (hXc.sub hYc) ht
    have hu_int : IntervalIntegrable u volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact hu_cont.mono (Icc_subset_Icc_right ht.2))
    calc u t = |∫ s in (0 : ℝ)..t, θ s * (X s ω - Y s ω)| := by
            dsimp only [u]; rw [hsub_eq]
      _ ≤ ∫ s in (0 : ℝ)..t, |θ s * (X s ω - Y s ω)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, L * u s :=
          intervalIntegral.integral_mono_on ht.1 hsub_int.abs (hu_int.const_mul L) fun s hs ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hθ_bdd s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
      _ = (0 : ℝ) + L * ∫ s in (0 : ℝ)..t, u s := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hgron := ODE.le_mul_exp_mul_sub_of_le_add_mul_integral_of_init_nonneg
    hu_cont continuousOn_const monotoneOn_const continuousOn_const monotoneOn_const
    (fun _ _ ↦ hL) le_rfl hgron_le
  intro t ht
  have hut0 : u t ≤ 0 := by simpa using hgron t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hut0 (abs_nonneg _)))

/-- Every solution `X` of `IsLinearBifbmSDESolution` agrees `P`-a.e. on `[0, T]` with the
explicit Duhamel formula `linearBifbmSDESolution x₀ ε θ W`. -/
theorem eq_duhamel_of_isLinearBifbmSDESolution {Ω : Type*} [MeasurableSpace Ω]
    {H K x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hT : 0 ≤ T) (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) (hW : IsBifractionalBrownianMotion H K W P)
    (hX : IsLinearBifbmSDESolution x₀ ε T θ W P X) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = linearBifbmSDESolution x₀ ε θ W t ω :=
  ae_eq_of_isLinearBifbmSDESolution hT hθ_meas hθ_bdd hX
    (isLinearBifbmSDESolution_linearBifbmSDESolution hT hθ_meas hθ_bdd hW)

/-- Measurability of `ω ↦ ∫ τ in 0..T, f τ * Y τ ω` when `f` is bounded and a.e. strongly
measurable on `[0, T]` and `Y` has `P`-a.e. continuous paths on `[0, T]` with `AEMeasurable`
marginals. -/
theorem aestronglyMeasurable_intervalIntegral_mul_of_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T M : ℝ} {f : ℝ → ℝ} {Y : ℝ → Ω → ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hf_bdd : ∀ τ ∈ Icc 0 T, |f τ| ≤ M)
    (hY_meas : ∀ τ ∈ Icc 0 T, AEMeasurable (Y τ) P)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Icc 0 T)) :
    AEStronglyMeasurable (fun ω ↦ ∫ τ in (0 : ℝ)..T, f τ * Y τ ω) P := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp only [intervalIntegral.integral_same]
    exact aestronglyMeasurable_const
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 (left_mem_Icc.mpr hT))
  have hf_int_Icc : IntegrableOn f (Icc 0 T) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas hf_bdd
  let I : ℕ → ℕ → Set ℝ := fun n k ↦ Ico (dyadicNode T n k) (dyadicNode T n (k + 1))
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range (2 ^ n), (∫ τ in I n k, f τ) * Y (dyadicNode T n k) ω
  have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S n) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦
      ((hY_meas _ (dyadicNode_mem_Icc hT n (Finset.mem_range.mp hk).le)).const_mul
        _).aestronglyMeasurable
  have hI_sub (n k : ℕ) (hk : k < 2 ^ n) : I n k ⊆ Ico 0 T := by
    intro τ hτ
    have hm1 := dyadicNode_mem_Icc hT n hk.le
    have hm2 := dyadicNode_mem_Icc hT n hk
    exact ⟨hm1.1.trans hτ.1, hτ.2.trans_le hm2.2⟩
  have htend_ae :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (∫ τ in (0 : ℝ)..T, f τ * Y τ ω)) := by
    filter_upwards [hY_cont] with ω hω
    obtain ⟨MY, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
    have hMY0 : 0 ≤ MY := by
      simpa only [Real.norm_eq_abs] using (abs_nonneg _).trans (hMY 0 (left_mem_Icc.mpr hT))
    have hfY_int : IntegrableOn (fun τ ↦ f τ * Y τ ω) (Ico 0 T) volume := by
      have hmeas : AEStronglyMeasurable (fun τ ↦ f τ * Y τ ω) (volume.restrict (Ico 0 T)) :=
        (hf_meas.mono_measure (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).mul
          ((hω.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico)
      refine (integrableOn_const (C := M * MY) (μ := volume) (s := Ico 0 T)
        measure_Ico_lt_top.ne).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
      have hτ_Icc := Set.Ico_subset_Icc_self hτ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bdd τ hτ_Icc) (by simpa [Real.norm_eq_abs] using hMY τ hτ_Icc)
        (abs_nonneg _) hM
    let F : ℕ → ℝ → ℝ := fun n τ ↦
      ∑ k ∈ Finset.range (2 ^ n), (I n k).indicator (fun τ' ↦ f τ' * Y (dyadicNode T n k) ω) τ
    have hF_meas (n : ℕ) :
        AEStronglyMeasurable (F n) (volume.restrict (Ico 0 T)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hm_sub : I n k ⊆ Icc 0 T :=
        (hI_sub n k (Finset.mem_range.mp hk)).trans Set.Ico_subset_Icc_self
      have hf_sub : AEStronglyMeasurable (fun τ' ↦ f τ' * Y (dyadicNode T n k) ω)
          (volume.restrict (I n k)) :=
        (hf_meas.mono_measure (Measure.restrict_mono hm_sub le_rfl)).mul_const _
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico]
      have hmono : (volume.restrict (Ico 0 T)).restrict (I n k) = volume.restrict (I n k) := by
        rw [Measure.restrict_restrict measurableSet_Ico,
          inter_eq_self_of_subset_left (hI_sub n k (Finset.mem_range.mp hk))]
      rwa [hmono]
    have hF_bound (n : ℕ) : ∀ᵐ τ ∂(volume.restrict (Ico 0 T)), ‖F n τ‖ ≤ M * MY := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
      have hstep_pos : 0 < T / (2 : ℝ) ^ n := by positivity
      let k₀ : ℕ := Nat.floor (τ / (T / (2 : ℝ) ^ n))
      have hk₀_lt : k₀ < 2 ^ n := by
        have h1 : (k₀ : ℝ) ≤ τ / (T / (2 : ℝ) ^ n) :=
          Nat.floor_le (div_nonneg hτ.1 hstep_pos.le)
        have h2 : τ / (T / (2 : ℝ) ^ n) < (2 : ℝ) ^ n := by
          rw [div_lt_iff₀ hstep_pos]
          calc τ < T := hτ.2
            _ = (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) := by
                have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
                field_simp [h2n]
        exact_mod_cast h1.trans_lt h2
      have hτ_k₀ : τ ∈ I n k₀ := by
        refine ⟨?_, ?_⟩
        · rw [dyadicNode_def,
            show (k₀ : ℝ) / (2 : ℝ) ^ n * T = (k₀ : ℝ) * (T / (2 : ℝ) ^ n) by ring]
          exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hτ.1 hstep_pos.le))
        · rw [dyadicNode_def]
          push_cast
          rw [show ((k₀ : ℝ) + 1) / (2 : ℝ) ^ n * T =
              ((k₀ : ℝ) + 1) * (T / (2 : ℝ) ^ n) by ring]
          exact (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
      have hτ_not (k : ℕ) (hk : k ≠ k₀) : τ ∉ I n k := fun hm ↦ by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hle : dyadicNode T n (k + 1) ≤ dyadicNode T n k₀ := dyadicNode_mono hT n hlt
          linarith [hm.2, hτ_k₀.1]
        · have hle : dyadicNode T n (k₀ + 1) ≤ dyadicNode T n k := dyadicNode_mono hT n hgt
          linarith [hτ_k₀.2, hm.1]
      have hFn_eq : F n τ = f τ * Y (dyadicNode T n k₀) ω := by
        dsimp only [F]
        rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hτ_k₀]
        · intro k _ hk_ne
          rw [Set.indicator_of_notMem (hτ_not k hk_ne)]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
      rw [hFn_eq, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bdd τ (Set.Ico_subset_Icc_self hτ))
        (by simpa [Real.norm_eq_abs] using hMY _ (dyadicNode_mem_Icc hT n hk₀_lt.le))
        (abs_nonneg _) hM
    have hF_lim :
        ∀ᵐ τ ∂(volume.restrict (Ico 0 T)), Tendsto (fun n ↦ F n τ) atTop (𝓝 (f τ * Y τ ω)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with τ hτ
      let k₀ : ℕ → ℕ := fun n ↦ Nat.floor (τ / (T / (2 : ℝ) ^ n))
      have hk₀_lt (n : ℕ) : k₀ n < 2 ^ n := by
        have hstep_pos : 0 < T / (2 : ℝ) ^ n := by positivity
        have h1 : (k₀ n : ℝ) ≤ τ / (T / (2 : ℝ) ^ n) :=
          Nat.floor_le (div_nonneg hτ.1 hstep_pos.le)
        have h2 : τ / (T / (2 : ℝ) ^ n) < (2 : ℝ) ^ n := by
          rw [div_lt_iff₀ hstep_pos]
          calc τ < T := hτ.2
            _ = (2 : ℝ) ^ n * (T / (2 : ℝ) ^ n) := by
                have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
                field_simp [h2n]
        exact_mod_cast h1.trans_lt h2
      have hτ_k₀ (n : ℕ) : τ ∈ I n (k₀ n) := by
        have hstep_pos : 0 < T / (2 : ℝ) ^ n := by positivity
        refine ⟨?_, ?_⟩
        · rw [dyadicNode_def,
            show (k₀ n : ℝ) / (2 : ℝ) ^ n * T = (k₀ n : ℝ) * (T / (2 : ℝ) ^ n) by ring]
          exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hτ.1 hstep_pos.le))
        · rw [dyadicNode_def]
          push_cast
          rw [show ((k₀ n : ℝ) + 1) / (2 : ℝ) ^ n * T =
              ((k₀ n : ℝ) + 1) * (T / (2 : ℝ) ^ n) by ring]
          exact (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
      have hFn_eq (n : ℕ) : F n τ = f τ * Y (dyadicNode T n (k₀ n)) ω := by
        dsimp only [F]
        rw [Finset.sum_eq_single (k₀ n)]
        · rw [Set.indicator_of_mem (hτ_k₀ n)]
        · intro k _ hk_ne
          rw [Set.indicator_of_notMem fun hm ↦ by
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · have hle := dyadicNode_mono hT n hlt
              linarith [hm.2, (hτ_k₀ n).1]
            · have hle := dyadicNode_mono hT n hgt
              linarith [(hτ_k₀ n).2, hm.1]]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (hk₀_lt n)) hnot
      have hnode_tend : Tendsto (fun n ↦ dyadicNode T n (k₀ n)) atTop (𝓝 τ) := by
        have hstep_tend : Tendsto (fun n ↦ T * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul T
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub hstep_tend)
          tendsto_const_nhds (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
        · have hm := hτ_k₀ n
          have hsub := dyadicNode_sub T n (k₀ n)
          rw [div_eq_mul_inv] at hsub
          linarith [hm.2]
        · exact (hτ_k₀ n).1
      have hnode_within :
          Tendsto (fun n : ℕ ↦ dyadicNode T n (k₀ n)) atTop (𝓝[Icc 0 T] τ) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hnode_tend, .of_forall fun n ↦ dyadicNode_mem_Icc hT n (hk₀_lt n).le⟩
      have hY_tend : Tendsto (fun n ↦ Y (dyadicNode T n (k₀ n)) ω) atTop (𝓝 (Y τ ω)) :=
        (hω.continuousWithinAt (Set.Ico_subset_Icc_self hτ)).tendsto.comp hnode_within
      simpa only [hFn_eq] using tendsto_const_nhds.mul hY_tend
    have hS_eq (n : ℕ) : S n ω = ∫ τ in Ico 0 T, F n τ := by
      have hterm_int (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
          IntegrableOn (fun τ ↦ (I n k).indicator (fun τ' ↦ f τ' * Y (dyadicNode T n k) ω) τ)
            (Ico 0 T) volume := by
        have hm_sub : I n k ⊆ Icc 0 T :=
          (hI_sub n k (Finset.mem_range.mp hk)).trans Set.Ico_subset_Icc_self
        have hint_k : IntegrableOn (fun τ' ↦ f τ' * Y (dyadicNode T n k) ω) (I n k) volume :=
          (hf_int_Icc.mono_set hm_sub).mul_const _
        exact (hint_k.integrable_indicator measurableSet_Ico).integrableOn
      change ∑ k ∈ Finset.range (2 ^ n), (∫ τ in I n k, f τ) * Y (dyadicNode T n k) ω =
        ∫ τ in Ico 0 T,
          ∑ k ∈ Finset.range (2 ^ n),
            (I n k).indicator (fun τ' ↦ f τ' * Y (dyadicNode T n k) ω) τ
      rw [MeasureTheory.integral_finsetSum _ hterm_int]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [setIntegral_indicator measurableSet_Ico,
        inter_eq_self_of_subset_right (hI_sub n k (Finset.mem_range.mp hk)), integral_mul_const]
    have hbound_int : IntegrableOn (fun _ : ℝ ↦ M * MY) (Ico 0 T) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ M * MY) hF_meas hbound_int
      hF_bound hF_lim
    have heq_int : ∫ τ in Ico 0 T, f τ * Y τ ω = ∫ τ in (0 : ℝ)..T, f τ * Y τ ω := by
      rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    rw [heq_int] at hdom
    exact hdom.congr fun n ↦ (hS_eq n).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_meas htend_ae

end Papers.arxiv_2406_07889
