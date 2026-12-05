module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.BetaBinomialExample
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Beta-Binomial Example Asymptotics (Appendix B, Example 2)

Large-$n$ asymptotic analysis for Example 2 in Appendix B (`\label{app:corr}`) of Fahs,
Abou-Faycal, and Issa (`arXiv:2408.06269v1`), proved under standard Lean axioms using Robbins's
bounds (`PaperLib.Analysis.SpecialFunctions.StirlingGamma`):

1. `tendsto_ex2ThresholdIdx_asymptotic`: `(i₀(n) - n / 2) / ((1 / 2) * √(n * log n)) → 1`.
2. `tendsto_ex2PMiss_div_sqrt`: `ex2PMiss n / √(log n / n) → 1`.
3. `tendsto_ex2PFalseAlarm_div`: `ex2PFalseAlarm n * √(n * log n) → 1`.
4. `not_tendsto_ex2PFalseAlarm_div_paper`: counterexample refuting the spurious `√(2 / π)`
   factor in `Arxiv.tex` line 1404.

## Main declarations

- `tendsto_ex2ThresholdIdx_asymptotic`: asymptotic of the optimal threshold index `i₀(n)`.
- `tendsto_ex2PMiss_div_sqrt`: asymptotic of the missed-detection probability `1 - P_D`.
- `tendsto_ex2PFalseAlarm_div`: repaired asymptotic of the false-alarm probability `P_F`.
- `not_tendsto_ex2PFalseAlarm_div_paper`: refutation of the `√(2 / π)` factor on `P_F`.

## Source correspondence

- `Arxiv.tex` lines 1380–1420 (`\label{app:corr}`, Appendix B Example 2, Eqs.
  `\eqref{eq:limitindex}`, `\eqref{eq:bdlimindex}`,
  `\eqref{eq:approx11}`–`\eqref{eq:Qapproxappendix}`).

-/

public section
noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2408_06269

private lemma sqrt_mul_log_eq {n : ℕ} (hn : (0 : ℝ) < n) :
    √((n : ℝ) * log n) = n * √(log n / n) := by
  rw [show (n : ℝ) * log n = (n : ℝ) ^ 2 * (log n / n) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]

private lemma tendsto_log_div_nat : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
    (f₂ := fun x : ℝ ↦ log x / x)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp [rpow_one])).comp
    tendsto_natCast_atTop_atTop

private lemma tendsto_log_sq_div_nat : Tendsto (fun n : ℕ ↦ (log n) ^ 2 / n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ log x / √x) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr'
      (f₂ := fun x : ℝ ↦ log x / √x) ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
        simp [sqrt_eq_rpow])
  have hsq : Tendsto (fun x : ℝ ↦ (log x / √x) ^ 2) atTop (𝓝 0) := by simpa using h0.pow 2
  exact (hsq.comp tendsto_natCast_atTop_atTop).congr' (f₂ := fun n : ℕ ↦ (log n) ^ 2 / n)
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := by positivity
      dsimp only [Function.comp_apply]
      rw [div_pow, sq_sqrt hn0.le])

private lemma nonneg_Icc_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hc : ContinuousOn f (Set.Icc 0 (1 / 2)))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (f' t) t ∧ 0 ≤ f' t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hc ?_ fun x hx ↦ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hd x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hd x hx).1.deriv]
      exact (hd x hx).2
  simpa [hf0] using hmono ⟨le_rfl, by norm_num⟩ ht ht.1

private lemma binEnt_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    t ^ 2 ≤ (1 + t) * log (1 + t) + (1 - t) * log (1 - t) ∧
      (1 + t) * log (1 + t) + (1 - t) * log (1 - t) ≤ t ^ 2 + t ^ 4 := by
  have hdp : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun y ↦ log (1 + y) - log (1 - y)) ((1 + x)⁻¹ + (1 - x)⁻¹) x := fun x hx ↦ by
    have hp : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hm : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).log hp
    have h2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).log hm
    convert h1.fun_sub h2 using 1
    ring
  have hd_g : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt
      (fun y ↦ (1 + y) * log (1 + y) + (1 - y) * log (1 - y)) (log (1 + x) - log (1 - x)) x := by
    intro x hx
    have hp : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hm : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have dp := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
    have dm := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    convert (dp.fun_mul (dp.log hp)).fun_add (dm.fun_mul (dm.log hm)) using 1
    field_simp
    ring
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ log (1 + x) - log (1 - x) - 2 * x := fun x hx ↦ by
    refine nonneg_Icc_of_deriv (f := fun y ↦ log (1 + y) - log (1 - y) - 2 * y)
      (f' := fun y ↦ (1 + y)⁻¹ + (1 - y)⁻¹ - 2) (by simp)
      (by fun_prop (disch := intro z hz; simp only [Set.mem_Icc] at hz; linarith))
      (fun y hy ↦ ⟨by
        convert (hdp y hy).fun_sub ((hasDerivAt_id' y).const_mul 2) using 1
        ring, ?_⟩) hx
    have ⟨hy1, hy2⟩ : 0 < 1 + y ∧ 0 < 1 - y := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [inv_eq_one_div, inv_eq_one_div]
    field_simp
    nlinarith [hy.1, hy.2]
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ 2 * x + 4 * x ^ 3 - (log (1 + x) - log (1 - x)) := fun x hx ↦ by
    refine nonneg_Icc_of_deriv
      (f := fun y ↦ 2 * y + 4 * y ^ 3 - (log (1 + y) - log (1 - y)))
      (f' := fun y ↦ 2 + 12 * y ^ 2 - ((1 + y)⁻¹ + (1 - y)⁻¹)) (by simp)
      (by fun_prop (disch := intro z hz; simp only [Set.mem_Icc] at hz; linarith))
      (fun y hy ↦ ⟨?_, ?_⟩) hx
    · convert (((hasDerivAt_id' y).const_mul 2).fun_add
        (((hasDerivAt_id' y).fun_pow 3).const_mul 4)).fun_sub (hdp y hy) using 1
      ring
    · have ⟨hy1, hy2⟩ : 0 < 1 + y ∧ 0 < 1 - y := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsq : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
      rw [inv_eq_one_div, inv_eq_one_div]
      field_simp
      nlinarith [hy.1, hy.2, sq_nonneg y, hsq]
  refine ⟨sub_nonneg.mp (nonneg_Icc_of_deriv
    (f := fun y ↦ (1 + y) * log (1 + y) + (1 - y) * log (1 - y) - y ^ 2)
    (f' := fun y ↦ log (1 + y) - log (1 - y) - 2 * y) (by simp)
    (by fun_prop (disch := intro z hz; simp only [Set.mem_Icc] at hz; linarith))
    (fun y hy ↦ ⟨by convert (hd_g y hy).fun_sub ((hasDerivAt_id' y).fun_pow 2) using 1; ring,
      h1 y ⟨hy.1.le, hy.2.le⟩⟩) ht),
    sub_nonneg.mp (nonneg_Icc_of_deriv
      (f := fun y ↦ y ^ 2 + y ^ 4 - ((1 + y) * log (1 + y) + (1 - y) * log (1 - y)))
      (f' := fun y ↦ 2 * y + 4 * y ^ 3 - (log (1 + y) - log (1 - y))) (by simp)
      (by fun_prop (disch := intro z hz; simp only [Set.mem_Icc] at hz; linarith))
      (fun y hy ↦ ⟨by
        convert (((hasDerivAt_id' y).fun_pow 2).fun_add
          ((hasDerivAt_id' y).fun_pow 4)).fun_sub (hd_g y hy) using 1
        ring, h2 y ⟨hy.1.le, hy.2.le⟩⟩) ht)⟩

private lemma log_choose_bounds {n i : ℕ} (hn : 4 ≤ n) (hi_lo : (n + 1) / 2 ≤ i)
    (hi_hi : 4 * i ≤ 3 * n) :
    let t : ℝ := (2 * (i : ℝ) - n) / n
    (n : ℝ) * log 2 - ((n : ℝ) / 2) * (t ^ 2 + t ^ 4) -
        log (Real.pi * n * (1 - t ^ 2) / 2) / 2 - 1 / 6 ≤ log (n.choose i : ℝ) ∧
      log (n.choose i : ℝ) ≤ (n : ℝ) * log 2 - ((n : ℝ) / 2) * t ^ 2 -
        log (Real.pi * n * (1 - t ^ 2) / 2) / 2 + 1 / 12 := by
  intro t
  have ⟨hi_ge, hni_ge, hi_le⟩ : 1 ≤ i ∧ 1 ≤ n - i ∧ i ≤ n := ⟨by omega, by omega, by omega⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : n ≤ 2 * i))) hn0.le, ?_⟩
    rw [div_le_div_iff₀ hn0 zero_lt_two]
    have h4 : (4 * i : ℝ) ≤ 3 * n := by exact_mod_cast hi_hi
    linarith
  have ⟨h1p, h1m⟩ : 0 < 1 + t ∧ 0 < 1 - t := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [h1p, h1m]
  have hi_eq : (i : ℝ) = n * ((1 + t) / 2) := by dsimp [t]; field_simp; ring
  have hni_eq : ((n - i : ℕ) : ℝ) = n * ((1 - t) / 2) := by
    rw [Nat.cast_sub hi_le]
    dsimp [t]
    field_simp
    ring
  have hch : (n.choose i : ℝ) =
      (n.factorial : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hi_le
    rw [mul_assoc] at hmul
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hmul
  have hlog_ch : log (n.choose i : ℝ) =
      log (n.factorial : ℝ) - log (i.factorial : ℝ) - log ((n - i).factorial : ℝ) := by
    rw [hch, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    ring
  have hr : ∀ m : ℕ, 1 ≤ m → 0 < robbinsRem m ∧ robbinsRem m < 1 / 12 := fun m hm ↦ by
    have h1 := one_div_twelve_mul_add_one_lt_robbinsRem hm
    have h2 := robbinsRem_lt_one_div_twelve_mul hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨lt_trans (by positivity) h1, h2.trans_le (div_le_div_of_nonneg_left zero_le_one
      (by norm_num) (by linarith))⟩
  have hr_n := hr n (by omega)
  have hr_i := hr i hi_ge
  have hr_ni := hr (n - i) hni_ge
  have hfn := robbinsRem_def n
  have hfi := robbinsRem_def i
  have hfni := robbinsRem_def (n - i)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hli : log (i : ℝ) = log n + log (1 + t) - log 2 := by
    rw [hi_eq, log_mul hn0.ne' (by positivity), log_div h1p.ne' two_ne_zero]
    ring
  have hlni : log ((n - i : ℕ) : ℝ) = log n + log (1 - t) - log 2 := by
    rw [hni_eq, log_mul hn0.ne' (by positivity), log_div h1m.ne' two_ne_zero]
    ring
  have hl2pi_n : log (2 * Real.pi * n) = log 2 + log (Real.pi * n) := by
    rw [mul_assoc, log_mul two_ne_zero (by positivity)]
  have hl2pi_i : log (2 * Real.pi * i) = log (Real.pi * n) + log (1 + t) := by
    rw [show 2 * Real.pi * (i : ℝ) = Real.pi * n * (1 + t) by rw [hi_eq]; ring,
      log_mul (by positivity) h1p.ne']
  have hl2pi_ni : log (2 * Real.pi * ((n - i : ℕ) : ℝ)) = log (Real.pi * n) + log (1 - t) := by
    rw [show 2 * Real.pi * ((n - i : ℕ) : ℝ) = Real.pi * n * (1 - t) by rw [hni_eq]; ring,
      log_mul (by positivity) h1m.ne']
  have hl_prod : log (Real.pi * n * (1 - t ^ 2) / 2) =
      log (Real.pi * n) + log (1 + t) + log (1 - t) - log 2 := by
    rw [log_div (by positivity) two_ne_zero, log_mul (by positivity) ht2.ne',
      show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, log_mul h1p.ne' h1m.ne']
    ring
  have hent := binEnt_bounds ht_mem
  have halg : log (n.choose i : ℝ) = (n : ℝ) * log 2 -
      ((n : ℝ) / 2) * ((1 + t) * log (1 + t) + (1 - t) * log (1 - t)) -
      log (Real.pi * n * (1 - t ^ 2) / 2) / 2 +
      (robbinsRem n - robbinsRem i - robbinsRem (n - i)) := by
    have hn_eq : log (n.factorial : ℝ) = (n : ℝ) * log n - n + log (2 * Real.pi * n) / 2 +
        robbinsRem n := by linarith only [hfn]
    have hi_f : log (i.factorial : ℝ) = (i : ℝ) * log i - i + log (2 * Real.pi * i) / 2 +
        robbinsRem i := by linarith only [hfi]
    have hni_f : log ((n - i).factorial : ℝ) = ((n - i : ℕ) : ℝ) * log ((n - i : ℕ) : ℝ) -
        ((n - i : ℕ) : ℝ) + log (2 * Real.pi * ((n - i : ℕ) : ℝ)) / 2 + robbinsRem (n - i) := by
      linarith only [hfni]
    rw [hlog_ch, hn_eq, hi_f, hni_f, hl2pi_n, hl2pi_i, hl2pi_ni, hl_prod, hli, hlni, hi_eq,
      hni_eq]
    ring
  refine ⟨?_, ?_⟩ <;> nlinarith only [halg, hent.1, hent.2, hr_n.1, hr_n.2, hr_i.1, hr_i.2,
    hr_ni.1, hr_ni.2, hn0]

/-- Asymptotic of the threshold index: `(i₀(n) - n / 2) / ((1 / 2) * √(n * log n)) → 1`. -/
theorem tendsto_ex2ThresholdIdx_asymptotic :
    Tendsto (fun n : ℕ ↦ ((ex2ThresholdIdx n : ℝ) - (n : ℝ) / 2) /
      ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  rw [← Filter.eventually_atTop]
  set ε : ℝ := min ε₀ (1 / 4)
  set δ : ℝ := ε / 2
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by dsimp [δ, ε]; linarith [min_le_right ε₀ (1 / 4 : ℝ)]
  have hlog_inf := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_inf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * √((n : ℝ) * log n)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_inf))
  have h_ev1 : ∀ᶠ n : ℕ in atTop, 32 ≤ n ∧ 2 ≤ log n ∧ log n / n ≤ 1 / 16 ∧
      max (2 / δ) (1 / δ) ≤ (1 / 2 : ℝ) * √((n : ℝ) * log n) :=
    (eventually_ge_atTop 32).and ((hlog_inf.eventually_ge_atTop 2).and
      ((tendsto_log_div_nat.eventually_le_const (by norm_num)).and
        (hL_inf.eventually_ge_atTop (max (2 / δ) (1 / δ)))))
  have h_ev2 : ∀ᶠ n : ℕ in atTop, log 2 + 1 / 12 < (δ + δ ^ 2 / 2) * log n ∧
      (1 - δ) ^ 4 * (log n) ^ 2 / (2 * n) + log (Real.pi / 2) / 2 + log 2 + 1 / 6 <
        (δ - δ ^ 2 / 2) * log n := by
    have hlo1 := Tendsto.const_mul_atTop (by positivity : 0 < δ + δ ^ 2 / 2) hlog_inf
    have hlo2 := Tendsto.const_mul_atTop (by nlinarith : 0 < δ - δ ^ 2 / 2) hlog_inf
    set C : ℝ := 1 + log (Real.pi / 2) / 2 + log 2 + 1 / 6
    have hup : Tendsto (fun n : ℕ ↦ (1 - δ) ^ 4 * (log n) ^ 2 / (2 * n) +
        log (Real.pi / 2) / 2 + log 2 + 1 / 6) atTop
        (𝓝 (0 + log (Real.pi / 2) / 2 + log 2 + 1 / 6)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - δ) ^ 4 * (log n) ^ 2 / (2 * n)) atTop (𝓝 0) := by
        have hmul := tendsto_log_sq_div_nat.const_mul ((1 - δ) ^ 4 / 2)
        rw [mul_zero] at hmul
        exact hmul.congr (fun n ↦ by ring)
      exact ((h0.add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds
    have hC_lt : (0 : ℝ) + log (Real.pi / 2) / 2 + log 2 + 1 / 6 < C := by dsimp [C]; linarith
    refine (hlo1.eventually_gt_atTop (log 2 + 1 / 12)).and ?_
    filter_upwards [hup.eventually_le_const hC_lt, hlo2.eventually_gt_atTop C] with n h1 h2
    dsimp only [Function.comp_apply] at h2
    linarith
  filter_upwards [h_ev1, h_ev2] with n ⟨hn32, hlog2, hldiv, hLge⟩ ⟨hc1, hc2⟩
  set L : ℝ := (1 / 2 : ℝ) * √((n : ℝ) * log n)
  have ⟨hn0, hlog0⟩ : (0 : ℝ) < n ∧ 0 < log n := ⟨by positivity, by linarith⟩
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hL2 : 2 ≤ δ * L :=
    ((div_le_iff₀ hδ_pos).mp ((le_max_left _ _).trans hLge)).trans_eq (mul_comm _ _)
  have hL1 : 1 ≤ δ * L :=
    ((div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hLge)).trans_eq (mul_comm _ _)
  have hsqrt_le : √(log n / n) ≤ 1 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsqrt_sq : √(log n / n) ^ 2 = log n / n := sq_sqrt (div_nonneg hlog0.le hn0.le)
  have hLn : L = (n : ℝ) * √(log n / n) / 2 := by
    dsimp [L]; rw [sqrt_mul_log_eq hn0]; ring
  set i_hi : ℕ := Nat.ceil ((n : ℝ) / 2 + (1 + δ) * L)
  have hi_hi_ge : (n : ℝ) / 2 + (1 + δ) * L ≤ i_hi := Nat.le_ceil _
  have hi_hi_lt : (i_hi : ℝ) < (n : ℝ) / 2 + (1 + δ) * L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hi_hi_lo : (n + 1) / 2 ≤ i_hi := by
    have : 2 ≤ (1 + δ) * L := by nlinarith [hLpos, hL1]
    have hdiv_nat : (((n + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n + 1) 2
    push_cast at hdiv_nat
    exact_mod_cast (by linarith : (((n + 1) / 2 : ℕ) : ℝ) ≤ i_hi)
  have hi_hi_ub : 4 * i_hi ≤ 3 * n := by
    have h1 : (1 + δ) * L ≤ 5 / 32 * n := by rw [hLn]; nlinarith [hδ_le, hsqrt_le, hn0]
    have hn_r : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    exact_mod_cast (by linarith : (4 : ℝ) * i_hi ≤ 3 * n)
  have ht_hi_ge : (1 + δ) * √(log n / n) ≤ (2 * (i_hi : ℝ) - n) / n := by
    have : 2 * (1 + δ) * L ≤ 2 * (i_hi : ℝ) - n := by linarith
    rw [hLn] at this
    rw [le_div_iff₀ hn0]
    linarith
  have ht_hi_le : (2 * (i_hi : ℝ) - n) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have h4 : (4 * i_hi : ℝ) ≤ 3 * n := by exact_mod_cast hi_hi_ub
    linarith
  have ht_hi_0 : 0 ≤ (2 * (i_hi : ℝ) - n) / n :=
    le_trans (mul_nonneg (by positivity) (sqrt_nonneg _)) ht_hi_ge
  have hlog_pi_hi : log n / 2 ≤
      log (Real.pi * n * (1 - ((2 * (i_hi : ℝ) - n) / n) ^ 2) / 2) / 2 := by
    have hpi_ge : (9 : ℝ) / 8 ≤ Real.pi * (1 - ((2 * (i_hi : ℝ) - n) / n) ^ 2) / 2 := by
      have hsq_le : ((2 * (i_hi : ℝ) - n) / n) ^ 2 ≤ 1 / 4 := by nlinarith [ht_hi_0, ht_hi_le]
      nlinarith [Real.pi_gt_three, hsq_le]
    gcongr
    nlinarith [hpi_ge, hn0]
  have hb_hi := (log_choose_bounds (by omega) hi_hi_lo hi_hi_ub).2
  have hsq_hi : ((1 + δ) ^ 2 / 2) * log n ≤ (n : ℝ) / 2 * ((2 * (i_hi : ℝ) - n) / n) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) ht_hi_ge 2
    rw [mul_pow, hsqrt_sq] at h1
    calc ((1 + δ) ^ 2 / 2) * log n = (n : ℝ) / 2 * ((1 + δ) ^ 2 * (log n / n)) := by field_simp
      _ ≤ (n : ℝ) / 2 * ((2 * (i_hi : ℝ) - n) / n) ^ 2 := by gcongr
  have hacc_hi : ex2AcceptCond n i_hi := by
    rw [ex2AcceptCond_iff,
      ← Real.log_le_log_iff (by exact_mod_cast Nat.choose_pos (by omega)) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    have hln1 : log ((n : ℝ) + 1) ≤ log n + log 2 := by
      rw [← Real.log_mul hn0.ne' two_ne_zero]
      exact Real.log_le_log (by positivity)
        (by linarith [show (32 : ℝ) ≤ n by exact_mod_cast hn32])
    linarith only [hb_hi, hsq_hi, hlog_pi_hi, hln1, hc1]
  have hi0_le_hi : ex2ThresholdIdx n ≤ i_hi :=
    ex2ThresholdIdx_le_of_mem hi_hi_lo (by omega) hacc_hi
  set i_lo : ℕ := Nat.floor ((n : ℝ) / 2 + (1 - δ) * L)
  have hi_lo_le : (i_lo : ℝ) ≤ (n : ℝ) / 2 + (1 - δ) * L :=
    Nat.floor_le (by nlinarith only [hLpos, hδ_le, hn0])
  have hi_lo_gt : (n : ℝ) / 2 + (1 - δ) * L - 1 < i_lo := by
    have hfl := Nat.lt_floor_add_one ((n : ℝ) / 2 + (1 - δ) * L)
    linarith only [hfl]
  have hi_lo_lo : (n + 1) / 2 ≤ i_lo := by
    have h2L : 2 ≤ (1 - δ) * L := by nlinarith only [hδ_le, hLpos, hL2]
    have hdiv_nat : (((n + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n + 1) 2
    push_cast at hdiv_nat
    have hlt : (((n + 1) / 2 : ℕ) : ℝ) < ((i_lo + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [h2L, hdiv_nat, hi_lo_gt]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hi_lo_ub : 4 * i_lo ≤ 3 * n := by
    have hns : (n : ℝ) * √(log n / n) ≤ n / 4 := by nlinarith only [hsqrt_le, hn0]
    have h1 : (1 - δ) * L ≤ 5 / 32 * n := by
      rw [hLn]; nlinarith only [hδ_le, hδ_pos, hns, hn0]
    have hn_r : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    exact_mod_cast (by linarith only [hi_lo_le, h1, hn_r] : (4 : ℝ) * i_lo ≤ 3 * n)
  have ht_lo_0 : 0 ≤ (2 * (i_lo : ℝ) - n) / n :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : n ≤ 2 * i_lo))) hn0.le
  have ht_lo_le : (2 * (i_lo : ℝ) - n) / n ≤ (1 - δ) * √(log n / n) := by
    have h1 : 2 * (i_lo : ℝ) - n ≤ 2 * (1 - δ) * L := by linarith only [hi_lo_le]
    rw [hLn] at h1
    rw [div_le_iff₀ hn0]
    linarith only [h1]
  have hlog_pi_lo : log (Real.pi * n * (1 - ((2 * (i_lo : ℝ) - n) / n) ^ 2) / 2) / 2 ≤
      log n / 2 + log (Real.pi / 2) / 2 := by
    have hle_half : (2 * (i_lo : ℝ) - n) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]
      have h4 : (4 * i_lo : ℝ) ≤ 3 * n := by exact_mod_cast hi_lo_ub
      linarith only [h4]
    have h1m_pos : 1 / 2 ≤ 1 - ((2 * (i_lo : ℝ) - n) / n) ^ 2 := by
      nlinarith only [ht_lo_0, hle_half]
    have hpn : 0 < Real.pi * n := mul_pos Real.pi_pos hn0
    calc log (Real.pi * n * (1 - ((2 * (i_lo : ℝ) - n) / n) ^ 2) / 2) / 2
        ≤ log (Real.pi / 2 * n) / 2 := div_le_div_of_nonneg_right (Real.log_le_log
          (by nlinarith only [hpn, h1m_pos])
          (by nlinarith only [hpn, sq_nonneg ((2 * (i_lo : ℝ) - n) / n)])) zero_le_two
      _ = log n / 2 + log (Real.pi / 2) / 2 := by
          rw [Real.log_mul (by positivity) hn0.ne']; ring
  have hb_lo := (log_choose_bounds (by omega) hi_lo_lo hi_lo_ub).1
  have hsq_lo : (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 2 ≤ ((1 - δ) ^ 2 / 2) * log n := by
    have h1 := pow_le_pow_left₀ ht_lo_0 ht_lo_le 2
    rw [mul_pow, hsqrt_sq] at h1
    calc (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 2
        ≤ (n : ℝ) / 2 * ((1 - δ) ^ 2 * (log n / n)) := by gcongr
      _ = ((1 - δ) ^ 2 / 2) * log n := by field_simp
  have hqu_lo : (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 4 ≤
      (1 - δ) ^ 4 * (log n) ^ 2 / (2 * n) := by
    have h1 : ((2 * (i_lo : ℝ) - n) / n) ^ 4 ≤ (1 - δ) ^ 4 * (log n) ^ 2 / n ^ 2 :=
      (pow_le_pow_left₀ ht_lo_0 ht_lo_le 4).trans_eq (by
        rw [mul_pow, show √(log n / n) ^ 4 = (√(log n / n) ^ 2) ^ 2 by ring, hsqrt_sq,
          div_pow, mul_div_assoc])
    calc (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 4
        ≤ (n : ℝ) / 2 * ((1 - δ) ^ 4 * (log n) ^ 2 / n ^ 2) := by gcongr
      _ = (1 - δ) ^ 4 * (log n) ^ 2 / (2 * n) := by field_simp
  have hnot_lo : ¬ ex2AcceptCond n i_lo := by
    rw [ex2AcceptCond_iff, not_le, ← Real.log_lt_log_iff (by positivity)
      (by exact_mod_cast Nat.choose_pos (by omega)),
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    have hln1 : log n ≤ log ((n : ℝ) + 1) := Real.log_le_log hn0 (by linarith only [hn0])
    have hl2 : 0 < log 2 := Real.log_pos one_lt_two
    have hexp_sq : ((1 - δ) ^ 2 / 2) * log n = log n / 2 - (δ - δ ^ 2 / 2) * log n := by ring
    have hdistr :
        (n : ℝ) / 2 * (((2 * (i_lo : ℝ) - n) / n) ^ 2 + ((2 * (i_lo : ℝ) - n) / n) ^ 4) =
          (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 2 +
            (n : ℝ) / 2 * ((2 * (i_lo : ℝ) - n) / n) ^ 4 := by ring
    linarith only [hb_lo, hdistr, hsq_lo, hexp_sq, hqu_lo, hlog_pi_lo, hln1, hl2, hc2]
  have hi_lo_lt_i0 : i_lo < ex2ThresholdIdx n := by
    by_contra hle
    push Not at hle
    have hch_le : n.choose i_lo ≤ n.choose (ex2ThresholdIdx n) :=
      choose_antitone_upper (half_add_one_le_ex2ThresholdIdx n) hle (by omega)
    exact hnot_lo ((ex2AcceptCond_iff n i_lo).mpr (le_trans (by exact_mod_cast hch_le)
      ((ex2AcceptCond_iff n (ex2ThresholdIdx n)).mp (ex2AcceptCond_ex2ThresholdIdx n))))
  have hi0_ge_lo : (n : ℝ) / 2 + (1 - δ) * L < (ex2ThresholdIdx n : ℝ) := by
    have h1 : (i_lo : ℝ) + 1 ≤ (ex2ThresholdIdx n : ℝ) := by exact_mod_cast hi_lo_lt_i0
    linarith only [hi_lo_gt, h1]
  have hub : ((ex2ThresholdIdx n : ℝ) - (n : ℝ) / 2) / L < 1 + ε := by
    have h1 : (ex2ThresholdIdx n : ℝ) ≤ i_hi := by exact_mod_cast hi0_le_hi
    have hεL : (1 + δ) * L + δ * L = (1 + ε) * L := by dsimp [δ]; ring
    rw [div_lt_iff₀ hLpos]
    linarith only [h1, hi_hi_lt, hL1, hεL]
  have hlb : 1 - ε < ((ex2ThresholdIdx n : ℝ) - (n : ℝ) / 2) / L := by
    have hε2 : ε = 2 * δ := by dsimp [δ]; ring
    rw [lt_div_iff₀ hLpos]
    nlinarith only [hi0_ge_lo, hLpos, hδ_pos, hε2]
  have hε_le : ε ≤ ε₀ := min_le_left ε₀ (1 / 4 : ℝ)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hub, hlb, hε_le]

private lemma tendsto_nat_div_add_one_ex2 :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h0
  exact h0.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
    ring)

/-- Asymptotic of missed-detection probability: `ex2PMiss n / √(log n / n) → 1`. -/
theorem tendsto_ex2PMiss_div_sqrt :
    Tendsto (fun n : ℕ ↦ ex2PMiss n / Real.sqrt (Real.log n / n)) atTop (𝓝 1) := by
  have h_inv := tendsto_nat_div_add_one_ex2
  have h_err : Tendsto
      (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * Real.sqrt (Real.log n / n))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' _
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    change √(log n) ≤ ((n : ℝ) + 1) * √(log n / n)
    have hn0 : (0 : ℝ) < n := by positivity
    rw [Real.sqrt_div (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))), ← mul_div_assoc,
      le_div_iff₀ (Real.sqrt_pos.mpr hn0)]
    have hle : √n ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (0 : ℝ) ≤ n by positivity]⟩
    nlinarith [hle, Real.sqrt_nonneg (log n)]
  have hlim := (tendsto_ex2ThresholdIdx_asymptotic.mul h_inv).sub h_err
  rw [mul_one, sub_zero] at hlim
  refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  dsimp only
  have hi0 := half_add_one_lt_ex2ThresholdIdx hn
  have h2i : n + 2 ≤ 2 * ex2ThresholdIdx n := by omega
  have hcast : ((2 * ex2ThresholdIdx n - n - 1 : ℕ) : ℝ) =
      2 * ((ex2ThresholdIdx n : ℝ) - (n : ℝ) / 2) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn0 : (0 : ℝ) < n := by positivity
  have hs_ne : Real.sqrt (Real.log n / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hlog_pos hn0)).ne'
  have hL : (1 / 2 : ℝ) * √((n : ℝ) * log n) = (1 / 2 : ℝ) * n * √(log n / n) := by
    rw [sqrt_mul_log_eq hn0]
    ring
  rw [ex2PMiss_eq hn, hcast, hL]
  field_simp

private lemma choose_succ_div_eq {n i₀ k : ℕ} (hi : i₀ ≤ n) (_ : i₀ + k ≤ n) :
    (n.choose (i₀ + k + 1) : ℝ) / (n.choose i₀ : ℝ) =
      ((n.choose (i₀ + k) : ℝ) / (n.choose i₀ : ℝ)) *
        (((n - (i₀ + k) : ℕ) : ℝ) / ((i₀ + k : ℕ) + 1 : ℝ)) := by
  have hmul : (n.choose (i₀ + k) : ℝ) * ((n - (i₀ + k) : ℕ) : ℝ) =
      (n.choose (i₀ + k + 1) : ℝ) * ((i₀ + k : ℕ) + 1 : ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq n (i₀ + k)).symm
  have hch : (n.choose i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
  have hden : ((i₀ + k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private lemma choose_ratio_le {n i₀ : ℕ} (hn : i₀ ≤ n) : ∀ k ≤ n - i₀,
    (n.choose (i₀ + k) : ℝ) / (n.choose i₀ : ℝ) ≤ (((n : ℝ) - i₀) / ((i₀ : ℝ) + 1)) ^ k := by
  intro k hk
  induction k with
  | zero => exact div_self_le_one _
  | succ k ih =>
    have hstep : ((n - (i₀ + k) : ℕ) : ℝ) / ((i₀ + k : ℕ) + 1 : ℝ) ≤
        ((n : ℝ) - i₀) / ((i₀ : ℝ) + 1) := by
      simp only [Nat.cast_sub (by omega : i₀ + k ≤ n), Nat.cast_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, show (i₀ : ℝ) ≤ n by exact_mod_cast hn]
    rw [pow_succ, ← Nat.add_assoc, choose_succ_div_eq hn (by omega)]
    exact mul_le_mul (ih (Nat.le_of_succ_le hk)) hstep (by positivity)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (by positivity)) k)

private lemma choose_ratio_ge {n i₀ K : ℕ} (hK : i₀ + K ≤ n) : ∀ k ≤ K,
    (((n : ℝ) - i₀ - K) / ((i₀ : ℝ) + K + 1)) ^ k ≤
      (n.choose (i₀ + k) : ℝ) / (n.choose i₀ : ℝ) := by
  intro k hk
  induction k with
  | zero => exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')).ge
  | succ k ih =>
    have hsub : (0 : ℝ) ≤ (n : ℝ) - i₀ - K := by
      have hle : (i₀ + K : ℝ) ≤ n := by exact_mod_cast hK
      linarith
    have hstep : ((n : ℝ) - i₀ - K) / ((i₀ : ℝ) + K + 1) ≤
        ((n - (i₀ + k) : ℕ) : ℝ) / ((i₀ + k : ℕ) + 1 : ℝ) := by
      simp only [Nat.cast_sub (by omega : i₀ + k ≤ n), Nat.cast_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkn : (k : ℝ) ≤ K := by exact_mod_cast Nat.le_of_succ_le hk
      nlinarith
    rw [pow_succ, ← Nat.add_assoc, choose_succ_div_eq (by omega) (by omega)]
    exact mul_le_mul (ih (Nat.le_of_succ_le hk)) hstep
      (div_nonneg hsub (by positivity)) (by positivity)

/-- Repaired asymptotic of false-alarm probability: `ex2PFalseAlarm n * √(n * log n) → 1`. -/
theorem tendsto_ex2PFalseAlarm_div :
    Tendsto (fun n : ℕ ↦ ex2PFalseAlarm n * Real.sqrt ((n : ℝ) * Real.log n)) atTop (𝓝 1) := by
  set L : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n)
  set f : ℕ → ℝ := fun n ↦ ((ex2ThresholdIdx n : ℝ) - (n : ℝ) / 2) / L n
  set K : ℕ → ℕ := Nat.sqrt
  have hf : Tendsto f atTop (𝓝 1) := tendsto_ex2ThresholdIdx_asymptotic
  have hlog_inf := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_div : Tendsto (fun n : ℕ ↦ √(log n / n)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp tendsto_log_div_nat
  have h_inv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_sqrt_nlog : Tendsto (fun n : ℕ ↦ √((n : ℝ) * log n)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_inf)
  have hi0_div : Tendsto (fun n : ℕ ↦ (ex2ThresholdIdx n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / 2 + (1 / 2 : ℝ) * (f n * √(log n / n))) atTop
        (𝓝 (1 / 2 + (1 / 2 : ℝ) * (1 * 0))) :=
      tendsto_const_nhds.add ((hf.mul hsqrt_div).const_mul (1 / 2))
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine hlim.congr' (eventually_ge_atTop 2 |>.and (hlog_inf.eventually_gt_atTop 0) |>.mono ?_)
    rintro n ⟨hn, hlog0⟩
    dsimp only [Function.comp_apply] at hlog0
    have hn0 : (0 : ℝ) < n := by positivity
    have hs_ne : √(log n / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hlog0 hn0)).ne'
    have hL : L n = (1 / 2 : ℝ) * n * √(log n / n) := by
      dsimp [L]; rw [sqrt_mul_log_eq hn0]; ring
    dsimp [f]
    rw [hL]
    field_simp [hs_ne, hn0.ne']
    ring
  have hn_succ := tendsto_nat_div_add_one_ex2
  set u : ℕ → ℝ := fun n ↦ (n.choose (ex2ThresholdIdx n) : ℝ) * ((n : ℝ) + 1) / (2 : ℝ) ^ n
  have hu : Tendsto u atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦
        (1 - (ex2ThresholdIdx n : ℝ) / n + 1 / (n : ℝ)) / ((ex2ThresholdIdx n : ℝ) / n))
        atTop (𝓝 1) := by
      convert (((tendsto_const_nhds (x := (1 : ℝ))).sub hi0_div).add h_inv_n).div
        hi0_div (by norm_num)
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hi0 := half_add_one_lt_ex2ThresholdIdx hn
      have hi0_le := ex2ThresholdIdx_le n
      have hnot : ¬ ex2AcceptCond n (ex2ThresholdIdx n - 1) := fun hacc ↦ by
        have hle := ex2ThresholdIdx_le_of_mem (Nat.le_sub_one_of_lt hi0)
          ((Nat.sub_le _ 1).trans hi0_le) hacc
        omega
      rw [ex2AcceptCond_iff, not_le] at hnot
      have hrec : (n.choose (ex2ThresholdIdx n - 1) : ℝ) * ((n : ℝ) - ex2ThresholdIdx n + 1) =
          (n.choose (ex2ThresholdIdx n) : ℝ) * ex2ThresholdIdx n := by
        have hm := Nat.choose_succ_right_eq n (ex2ThresholdIdx n - 1)
        rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi0))] at hm
        have hmul : (n.choose (ex2ThresholdIdx n - 1) : ℝ) *
            ((n - (ex2ThresholdIdx n - 1) : ℕ) : ℝ) =
            (n.choose (ex2ThresholdIdx n) : ℝ) * ex2ThresholdIdx n := by exact_mod_cast hm.symm
        have hcast : ((n - (ex2ThresholdIdx n - 1) : ℕ) : ℝ) =
            (n : ℝ) - ex2ThresholdIdx n + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        rwa [hcast] at hmul
      have hi0_pos : (0 : ℝ) < ex2ThresholdIdx n := by exact_mod_cast Nat.zero_lt_of_lt hi0
      have hn0 : (0 : ℝ) < n := by positivity
      have h3 : (2 : ℝ) ^ n < (n.choose (ex2ThresholdIdx n - 1) : ℝ) * ((n : ℝ) + 1) :=
        (div_lt_iff₀ (by positivity)).mp hnot
      have hsub_nn : (0 : ℝ) ≤ (n : ℝ) - ex2ThresholdIdx n + 1 := by
        have : (ex2ThresholdIdx n : ℝ) ≤ n := by exact_mod_cast hi0_le
        linarith
      have h4 : ((n : ℝ) - ex2ThresholdIdx n + 1) * (2 : ℝ) ^ n ≤
          (n.choose (ex2ThresholdIdx n) : ℝ) * ((n : ℝ) + 1) * ex2ThresholdIdx n := by
        nlinarith [h3, hrec, hsub_nn]
      have h1 : ((n : ℝ) - ex2ThresholdIdx n + 1) / ex2ThresholdIdx n ≤ u n := by
        dsimp [u]
        rw [div_le_div_iff₀ hi0_pos (by positivity)]
        exact h4
      refine h1.trans_eq' ?_
      field_simp
    · filter_upwards [eventually_ge_atTop 2] with n _
      dsimp [u]
      rw [div_le_one (by positivity)]
      exact (le_div_iff₀ (by positivity)).mp
        ((ex2AcceptCond_iff n (ex2ThresholdIdx n)).mp (ex2AcceptCond_ex2ThresholdIdx n))
  set S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n - ex2ThresholdIdx n + 1),
    (n.choose (ex2ThresholdIdx n + k) : ℝ) / (n.choose (ex2ThresholdIdx n) : ℝ)
  set v : ℕ → ℝ := fun n ↦ S n * (2 * √(log n / n))
  have hK_n : Tendsto (fun n : ℕ ↦ (K n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    change (K n : ℝ) / n ≤ 1 / √n
    have hn0 : (0 : ℝ) < n := by positivity
    have hsq : (K n : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    rw [div_le_div_iff₀ hn0 (Real.sqrt_pos.mpr hn0), one_mul]
    calc (K n : ℝ) * √n ≤ √n * √n := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = n := mul_self_sqrt hn0.le
  have hK_div : Tendsto (fun n : ℕ ↦ (K n : ℝ) / √((n : ℝ) * log n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_sqrt_atTop.comp hlog_inf))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2, hlog_inf.eventually_gt_atTop 0] with n _ hlog0
    dsimp only [Function.comp_apply] at hlog0
    change (K n : ℝ) / √((n : ℝ) * log n) ≤ 1 / √(log n)
    have hn0 : (0 : ℝ) < n := by positivity
    have hsq : (K n : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    rw [Real.sqrt_mul hn0.le, ← div_div, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hlog0)]
    exact (div_le_one (Real.sqrt_pos.mpr hn0)).mpr hsq
  have h_evK : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 2 ≤ log n ∧ ex2ThresholdIdx n + K n ≤ n ∧
      (1 / 2 : ℝ) ≤ f n := by
    have hsum : Tendsto (fun n : ℕ ↦ ((ex2ThresholdIdx n : ℝ) + K n) / n) atTop (𝓝 (1 / 2)) := by
      simpa using (hi0_div.add hK_n).congr (fun n ↦ by ring)
    filter_upwards [eventually_ge_atTop 4, hlog_inf.eventually_ge_atTop 2,
      hsum.eventually_le_const (by norm_num : (1 / 2 : ℝ) < 3 / 4),
      hf.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn4 hlog2 hle hf1
    have hn0 : (0 : ℝ) < n := by positivity
    have : (ex2ThresholdIdx n : ℝ) + K n ≤ 3 / 4 * n := (div_le_iff₀ hn0).mp hle
    exact ⟨hn4, hlog2, by exact_mod_cast (by linarith : (ex2ThresholdIdx n : ℝ) + K n ≤ n), hf1⟩
  have hv_ub : Tendsto (fun n : ℕ ↦ ((ex2ThresholdIdx n : ℝ) + 1) / n /
      (f n / 2 + 1 / (2 * √((n : ℝ) * log n)))) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ ((ex2ThresholdIdx n : ℝ) + 1) / n) atTop (𝓝 (1 / 2)) := by
      simpa using (hi0_div.add h_inv_n).congr (fun n ↦ by ring)
    have hden : Tendsto (fun n : ℕ ↦ f n / 2 + 1 / (2 * √((n : ℝ) * log n))) atTop
        (𝓝 (1 / 2 + 0)) :=
      (hf.div_const 2).add (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop two_pos h_sqrt_nlog))
    rw [add_zero] at hden
    convert hnum.div hden (by norm_num)
    norm_num
  set lbExp : ℕ → ℝ := fun n ↦ Real.exp (-((K n + 1 : ℝ) *
    ((2 * (ex2ThresholdIdx n : ℝ) + 2 * (K n : ℝ) - n + 1) /
      ((ex2ThresholdIdx n : ℝ) + K n + 1))))
  set lbDen : ℕ → ℝ := fun n ↦ f n / 2 + ((K n : ℝ) + 1 / 2) / √((n : ℝ) * log n)
  have hv_lb : Tendsto (fun n : ℕ ↦
      (1 - lbExp n) * (((ex2ThresholdIdx n : ℝ) + K n + 1) / n / lbDen n)) atTop (𝓝 1) := by
    have hexp0 : Tendsto lbExp atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      refine tendsto_atTop_mono' _ (h_evK.mono fun n ⟨hn4, hlog2, hK, hf1⟩ ↦ ?_)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
          (tendsto_sqrt_atTop.comp hlog_inf))
      dsimp only
      have hn0 : (0 : ℝ) < n := by positivity
      have hK_gt : √n < (K n : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr (by
        rw [sq]; exact_mod_cast Nat.lt_succ_sqrt n)
      have hdiff : 1 / 2 * √((n : ℝ) * log n) ≤ 2 * (ex2ThresholdIdx n : ℝ) - n := by
        have h1 : 1 / 2 ≤ f n := hf1
        dsimp [f, L] at h1
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have hden : (ex2ThresholdIdx n : ℝ) + K n + 1 ≤ 2 * n := by
        have hle1 : (ex2ThresholdIdx n + K n : ℝ) ≤ n := by exact_mod_cast hK
        have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      have hsq2 : (n : ℝ) * √(log n / n) = √((n : ℝ) * log n) := (sqrt_mul_log_eq hn0).symm
      have hfrac : √(log n / n) / 4 ≤
          (2 * (ex2ThresholdIdx n : ℝ) + 2 * (K n : ℝ) - n + 1) /
            ((ex2ThresholdIdx n : ℝ) + K n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hdiff, hden, hsq2, Real.sqrt_nonneg ((n : ℝ) * log n), hn0]
      calc (1 / 4 : ℝ) * √(log n) = √n * (√(log n / n) / 4) := by
            rw [Real.sqrt_div (by linarith), mul_div_assoc', mul_div_assoc',
              ← Real.sqrt_mul hn0.le, mul_comm (n : ℝ), Real.sqrt_mul (by linarith)]
            field_simp
        _ ≤ _ := mul_le_mul hK_gt.le hfrac (by positivity) (by positivity)
    have hnum : Tendsto (fun n : ℕ ↦ ((ex2ThresholdIdx n : ℝ) + K n + 1) / n)
        atTop (𝓝 (1 / 2)) := by
      simpa using ((hi0_div.add hK_n).add h_inv_n).congr (fun n ↦ by ring)
    have hden : Tendsto lbDen atTop (𝓝 (1 / 2)) := by
      have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / √((n : ℝ) * log n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h_sqrt_nlog
      have h1 : Tendsto (fun n : ℕ ↦ f n / 2 +
          ((K n : ℝ) / √((n : ℝ) * log n) + (1 / 2 : ℝ) / √((n : ℝ) * log n))) atTop
          (𝓝 (1 / 2 + (0 + 0))) :=
        (hf.div_const 2).add (hK_div.add hhalf)
      rw [add_zero, add_zero] at h1
      exact h1.congr (fun n ↦ by dsimp [lbDen]; ring)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).mul (hnum.div hden (by norm_num))
    convert h1
    norm_num
  have hv : Tendsto v atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv_lb hv_ub ?_ ?_
    · filter_upwards [h_evK] with n ⟨hn4, hlog2, hK, _⟩
      have hi0 := half_add_one_lt_ex2ThresholdIdx (by omega : 2 ≤ n)
      have hn0 : (0 : ℝ) < n := by positivity
      set r₁ : ℝ := ((n : ℝ) - ex2ThresholdIdx n - K n) / ((ex2ThresholdIdx n : ℝ) + K n + 1)
      have hr₁_nonneg : 0 ≤ r₁ := div_nonneg (sub_nonneg.mpr (by
        have : (ex2ThresholdIdx n + K n : ℝ) ≤ n := by exact_mod_cast hK
        linarith)) (by positivity)
      have h1r₁ : 1 - r₁ = (2 * (ex2ThresholdIdx n : ℝ) + 2 * (K n : ℝ) - n + 1) /
          ((ex2ThresholdIdx n : ℝ) + K n + 1) := by dsimp [r₁]; field_simp; ring
      have h1r₁_pos : 0 < 1 - r₁ := by
        rw [h1r₁]
        refine div_pos ?_ (by positivity)
        have h2i : (n : ℝ) + 2 ≤ 2 * ex2ThresholdIdx n := by
          exact_mod_cast (by omega : n + 2 ≤ 2 * ex2ThresholdIdx n)
        linarith [Nat.cast_nonneg (α := ℝ) (K n)]
      have hr₁_ne : r₁ ≠ 1 := fun h ↦ h1r₁_pos.ne' (by linarith)
      have hsum_le : ∑ k ∈ Finset.range (K n + 1), r₁ ^ k ≤ S n := by
        calc ∑ k ∈ Finset.range (K n + 1), r₁ ^ k
            ≤ ∑ k ∈ Finset.range (K n + 1),
                (n.choose (ex2ThresholdIdx n + k) : ℝ) / (n.choose (ex2ThresholdIdx n) : ℝ) :=
              Finset.sum_le_sum fun k hk ↦ choose_ratio_ge hK k
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          _ ≤ S n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ ↦ by positivity)
      have hgeom : ∑ k ∈ Finset.range (K n + 1), r₁ ^ k = (1 - r₁ ^ (K n + 1)) / (1 - r₁) := by
        rw [geom_sum_eq hr₁_ne]
        field_simp
        ring
      have hexp : r₁ ^ (K n + 1) ≤ lbExp n := by
        have hre : r₁ ≤ Real.exp (-(1 - r₁)) := by linarith [Real.add_one_le_exp (-(1 - r₁))]
        calc r₁ ^ (K n + 1) ≤ (Real.exp (-(1 - r₁))) ^ (K n + 1) :=
              pow_le_pow_left₀ hr₁_nonneg hre _
          _ = Real.exp (((K n + 1 : ℕ) : ℝ) * (-(1 - r₁))) := (Real.exp_nat_mul _ _).symm
          _ = lbExp n := by dsimp [lbExp]; rw [h1r₁]; push_cast; ring_nf
      have h2s : 2 * √(log n / n) / (1 - r₁) =
          ((ex2ThresholdIdx n : ℝ) + K n + 1) / n / lbDen n := by
        have hs : √(log n / n) = √((n : ℝ) * log n) / n := by
          rw [sqrt_mul_log_eq hn0]; field_simp
        dsimp [f, L, lbDen]
        rw [h1r₁, hs]
        field_simp
        ring
      have hprod_eq : (1 - r₁ ^ (K n + 1)) / (1 - r₁) * (2 * √(log n / n)) =
          (1 - r₁ ^ (K n + 1)) * (2 * √(log n / n) / (1 - r₁)) := by ring
      dsimp only [v]
      calc (1 - lbExp n) * (((ex2ThresholdIdx n : ℝ) + K n + 1) / n / lbDen n)
          ≤ (1 - r₁ ^ (K n + 1)) * (((ex2ThresholdIdx n : ℝ) + K n + 1) / n / lbDen n) := by
            gcongr
        _ = (1 - r₁ ^ (K n + 1)) / (1 - r₁) * (2 * √(log n / n)) := by rw [← h2s, hprod_eq]
        _ ≤ S n * (2 * √(log n / n)) :=
            mul_le_mul_of_nonneg_right (hgeom ▸ hsum_le) (by positivity)
    · filter_upwards [eventually_ge_atTop 2, hlog_inf.eventually_gt_atTop 0] with n hn hlog0
      have hi0 := half_add_one_lt_ex2ThresholdIdx hn
      have hi0_le := ex2ThresholdIdx_le n
      have hn0 : (0 : ℝ) < n := by positivity
      set r₀ : ℝ := ((n : ℝ) - ex2ThresholdIdx n) / ((ex2ThresholdIdx n : ℝ) + 1)
      have hr₀_nonneg : 0 ≤ r₀ :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hi0_le)) (by positivity)
      have h1r₀ : 1 - r₀ =
          (2 * (ex2ThresholdIdx n : ℝ) - n + 1) / ((ex2ThresholdIdx n : ℝ) + 1) := by
        dsimp [r₀]; field_simp; ring
      have h1r₀_pos : 0 < 1 - r₀ := by
        rw [h1r₀]
        refine div_pos ?_ (by positivity)
        have h2i : (n : ℝ) + 2 ≤ 2 * ex2ThresholdIdx n := by
          exact_mod_cast (by omega : n + 2 ≤ 2 * ex2ThresholdIdx n)
        linarith
      have hr₀_ne : r₀ ≠ 1 := fun h ↦ h1r₀_pos.ne' (by linarith)
      have hS_le : S n ≤ 1 / (1 - r₀) := by
        calc S n
            ≤ ∑ k ∈ Finset.range (n - ex2ThresholdIdx n + 1), r₀ ^ k :=
              Finset.sum_le_sum fun k hk ↦ choose_ratio_le hi0_le k
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          _ = (1 - r₀ ^ (n - ex2ThresholdIdx n + 1)) / (1 - r₀) := by
              rw [geom_sum_eq hr₀_ne]; field_simp; ring
          _ ≤ 1 / (1 - r₀) := div_le_div_of_nonneg_right (by
              linarith [pow_nonneg hr₀_nonneg (n - ex2ThresholdIdx n + 1)]) h1r₀_pos.le
      have h2s : 1 / (1 - r₀) * (2 * √(log n / n)) =
          ((ex2ThresholdIdx n : ℝ) + 1) / n / (f n / 2 + 1 / (2 * √((n : ℝ) * log n))) := by
        have hs : √(log n / n) = √((n : ℝ) * log n) / n := by
          rw [sqrt_mul_log_eq hn0]; field_simp
        dsimp [f, L]
        rw [h1r₀, hs]
        field_simp
      exact (mul_le_mul_of_nonneg_right hS_le (by positivity)).trans_eq h2s
  have hprod := (hu.mul hn_succ).mul hv
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' (eventually_ge_atTop 2 |>.and (hlog_inf.eventually_gt_atTop 0) |>.mono ?_)
  rintro n ⟨hn, hlog0⟩
  dsimp only [Function.comp_apply] at hlog0
  dsimp only
  have hn0 : (0 : ℝ) < n := by positivity
  have hs_ne : √(log n / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hlog0 hn0)).ne'
  have hi0_le := ex2ThresholdIdx_le n
  have hsum_icc : ∑ i ∈ Finset.Icc (ex2ThresholdIdx n) n, (n.choose i : ℝ) =
      (n.choose (ex2ThresholdIdx n) : ℝ) * S n := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - ex2ThresholdIdx n)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun k hk ↦ ⟨ex2ThresholdIdx n + k, ?_, ?_⟩) (fun i hi ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · omega
    · simp only [Finset.mem_Icc] at hi
      have hch : (n.choose (ex2ThresholdIdx n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hi0_le).ne'
      rw [Nat.add_sub_cancel' hi.1, mul_div_cancel₀ _ hch]
  rw [ex2PFalseAlarm_eq hn, hsum_icc, sqrt_mul_log_eq hn0]
  have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  dsimp [u, v]
  field_simp [hs_ne]
  calc (n.choose (ex2ThresholdIdx n) : ℝ) * S n
      = (n.choose (ex2ThresholdIdx n) : ℝ) * S n * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
          rw [hpow, mul_one]
    _ = (n.choose (ex2ThresholdIdx n) : ℝ) * (2 : ℝ) ^ n * S n * (1 / 2 : ℝ) ^ n := by ring

/-- Counterexample showing `ex2PFalseAlarm n / (√(2 / π) / √(n * log n))` does not tend to `1`. -/
theorem not_tendsto_ex2PFalseAlarm_div_paper :
    ¬ Tendsto (fun n : ℕ ↦
      ex2PFalseAlarm n / (Real.sqrt (2 / Real.pi) / Real.sqrt ((n : ℝ) * Real.log n)))
      atTop (𝓝 1) := by
  intro h
  have h1 : Tendsto (fun n : ℕ ↦
      ex2PFalseAlarm n * Real.sqrt ((n : ℝ) * Real.log n) / Real.sqrt (2 / Real.pi))
      atTop (𝓝 (1 / Real.sqrt (2 / Real.pi))) := tendsto_ex2PFalseAlarm_div.div_const _
  have h2 : Tendsto (fun n : ℕ ↦
      ex2PFalseAlarm n * Real.sqrt ((n : ℝ) * Real.log n) / Real.sqrt (2 / Real.pi))
      atTop (𝓝 1) := h.congr (fun n ↦ by rw [div_div_eq_mul_div, mul_comm (ex2PFalseAlarm n) _])
  have heq : 1 / Real.sqrt (2 / Real.pi) = 1 := tendsto_nhds_unique h1 h2
  have hsqrt : Real.sqrt (2 / Real.pi) = 1 := by field_simp at heq; exact heq.symm
  have hdiv : 2 / Real.pi = 1 := by
    have h2 := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by positivity), one_pow] at h2
    exact h2
  have : Real.pi = 2 := by field_simp at hdiv; exact hdiv.symm
  linarith [Real.pi_gt_three]

end Papers.arxiv_2408_06269
