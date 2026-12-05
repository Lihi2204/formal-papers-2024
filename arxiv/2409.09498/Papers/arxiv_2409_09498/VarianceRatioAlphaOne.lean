module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.VarianceRatioCore

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2409_09498.VarianceRatioSummable

/-!
# Harmonic Regime Variance Ratio Convergence ($\alpha = 1$)

Formalizes asymptotic variance scaling and $R_n(T) \xrightarrow{P} 1$ in the harmonic boundary
regime $\alpha = 1$ with $\mathbb{E}[\Delta_1] = \infty$ (`arXiv:2409.09498`).

* `tendsto_variance_and_ratio_alpha_one`
* `tendstoInMeasure_sampledVarianceRatio_alpha_one`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 4. Regime 3: Harmonic Case $\alpha = 1$ with $\mathbb{E}[\Delta_1] = \infty$ -/

section AlphaOneRegime

private lemma monotoneOn_logSlowVar_one_le {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) : MonotoneOn (logSlowVar ℓ) (Set.Ici 1) := by
  have := hht.isProbabilityMeasure
  intro x hx y hy hxy
  rw [logSlowVar_def, logSlowVar_def]
  have hf_int (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t ↦ ℓ t / t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ((integrableOn_const (C := b ^ α / a) (hs := measure_Icc_lt_top.ne)).mono'
      (((measurable_tailFactor μ α).div measurable_id).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          dsimp only [Pi.div_apply, id_eq]; rw [← hht.eq_tailFactor_of_one_le (ha.trans ht.1)]))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_))
    have ht1 : 1 ≤ t := ha.trans ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hht.slowlyVarying_pos ht1).le
      (zero_lt_one.trans_le ht1).le)]
    exact (div_le_div_of_nonneg_right (hht.karamata_bounds ht1 ht.2).2.2
      (zero_lt_one.trans_le ht1).le).trans (div_le_div_of_nonneg_left
      (Real.rpow_nonneg (zero_le_one.trans (ha.trans hab)) _) (zero_lt_one.trans_le ha) ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 1 x le_rfl hx)
    (hf_int x y hx hxy)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t ht ↦
    div_nonneg (hht.slowlyVarying_pos (hx.trans ht.1)).le (zero_lt_one.trans_le (hx.trans ht.1)).le)

private lemma tendsto_logSlowVar_ratio_of_squeeze {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ 1 ℓ) {k_seq : ℕ → ℕ}
    (hk_top : Tendsto k_seq atTop atTop) (hk_le : ∀ᶠ n in atTop, k_seq n ≤ n)
    {c : ℝ} (hc : 0 < c) (hc_le : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ k_seq n) :
    Tendsto (fun n : ℕ ↦
      logSlowVar ℓ (renewalQuantile μ (k_seq n)) / logSlowVar ℓ (renewalQuantile μ n))
      atTop (𝓝 1) := by
  obtain ⟨C, hC, hpot⟩ := hht.exists_potter_bound_renewalQuantile (δ := 1) zero_lt_one
  obtain ⟨n₀, _, hbn₀⟩ := hht.exists_one_lt_renewalQuantile
  let γ : ℝ := min 1 ((c / 2) ^ 2 / C)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos (sq_pos_of_ne_zero (half_pos hc).ne') hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((hht.isSlowlyVarying_logSlowVar.tendsto_div hγ_pos).comp hht.tendsto_renewalQuantile_atTop)
    tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (max n₀ 2), hk_le, hc_le,
      hk_top.eventually (eventually_ge_atTop (max n₀ 2)),
      hht.tendsto_renewalQuantile_atTop.eventually (eventually_ge_atTop γ⁻¹)]
      with n hn hkn hck hk hn_q
  · have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
    have hk_n₀ : n₀ ≤ k_seq n := (le_max_left _ _).trans hk
    have hpot_k := hpot (k_seq n) n ((le_max_right _ _).trans hk) hkn
    rw [div_one, show (1 : ℝ) + 1 = 2 by norm_num] at hpot_k
    have hnk_le : (n : ℝ) / k_seq n ≤ c⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hc]; linarith
    have hb_ratio : renewalQuantile μ n / renewalQuantile μ (k_seq n) ≤ γ⁻¹ :=
      hpot_k.trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hnk_le
        (by norm_num)).trans (Real.rpow_le_rpow (by positivity)
        (inv_anti₀ (half_pos hc) (half_le_self hc.le)) (by norm_num))) hC.le).trans
        ((by rw [Real.rpow_two, inv_pow, inv_div]; field_simp [hc.ne', hC.ne'] :
          C * ((c / 2)⁻¹) ^ (2 : ℝ) = ((c / 2) ^ 2 / C)⁻¹).le.trans
          (inv_anti₀ hγ_pos (min_le_right _ _))))
    have hγb_le : γ * renewalQuantile μ n ≤ renewalQuantile μ (k_seq n) := by
      rw [mul_comm, ← le_div_iff₀ hγ_pos]
      exact ((div_le_iff₀ (zero_lt_one.trans (hbn₀ (k_seq n) hk_n₀).1)).mp hb_ratio).trans_eq
        (by rw [div_eq_mul_inv, mul_comm])
    have h1_γb : 1 ≤ γ * renewalQuantile μ n := by
      simpa only [mul_inv_cancel₀ hγ_pos.ne'] using mul_le_mul_of_nonneg_left hn_q hγ_pos.le
    exact div_le_div_of_nonneg_right
      (monotoneOn_logSlowVar_one_le hht h1_γb (hbn₀ (k_seq n) hk_n₀).1.le hγb_le)
      (hbn₀ n hn_n₀).2.2.le
  · have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
    have hk_n₀ : n₀ ≤ k_seq n := (le_max_left _ _).trans hk
    exact (div_le_one (hbn₀ n hn_n₀).2.2).mpr
      (monotoneOn_logSlowVar_one_le hht (hbn₀ (k_seq n) hk_n₀).1.le (hbn₀ n hn_n₀).1.le
        (hht.monotoneOn_renewalQuantile (by exact_mod_cast (by omega : 1 ≤ k_seq n))
          (by exact_mod_cast (by omega : 1 ≤ n)) hkn))

private lemma tendsto_l1_of_tendstoInMeasure_of_bound_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hint_g : Integrable g μ)
    (hm : TendstoInMeasure μ f atTop g) {p : ℝ} (hp : 1 < p) {B : ℝ}
    (hB : ∀ᶠ n in atTop, Integrable (fun x ↦ |f n x| ^ p) μ ∧ ∫ x, |f n x| ^ p ∂μ ≤ B) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  have hB_nn : 0 ≤ B :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hN₀ N₀ le_rfl).2
  let f' (n : ℕ) := f (n + N₀)
  have hf'_m (n : ℕ) : AEStronglyMeasurable (f' n) μ := (hf (n + N₀)).aestronglyMeasurable
  have hf'_int (n : ℕ) : Integrable (f' n) μ := by
    have h1 : ∀ x, |f' n x| ≤ 1 + |f' n x| ^ p := fun x ↦ by
      rcases le_total |f' n x| 1 with h | h
      · linarith [Real.rpow_nonneg (abs_nonneg (f' n x)) p]
      · exact (le_add_of_nonneg_left zero_le_one).trans'
          ((Real.rpow_one |f' n x|).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h hp.le))
    exact ((integrable_const (1 : ℝ)).add (hN₀ _ (Nat.le_add_left _ _)).1).mono' (hf'_m n)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h1 x)
  have hui : UnifIntegrable f' 1 μ := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf'_m fun ε hε ↦ ?_
    rcases eq_or_lt_of_le (le_top : ε ≤ ∞) with rfl | hε_top
    · exact ⟨0, fun _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
    obtain ⟨M_nat, hM⟩ := exists_nat_gt (max (1 : ℝ) ((B + 1) / ε.toReal) ^ (1 / (p - 1)))
    let C : ℝ≥0 := ⟨M_nat, Nat.cast_nonneg _⟩
    have hC1 : (1 : ℝ) ≤ C := (Real.one_le_rpow (le_max_left _ _) (by positivity)).trans hM.le
    have hC_pos : (0 : ℝ) < C := zero_lt_one.trans_le hC1
    refine ⟨C, fun i ↦ ?_⟩
    let S : Set α := {x | C ≤ ‖f' i x‖₊}
    have hS_ind : Integrable (S.indicator (f' i)) μ :=
      (hf'_int i).indicator (measurableSet_le measurable_const (hf (i + N₀)).nnNorm)
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hS_ind.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hS_ind]
    have hle : ∫ x, ‖S.indicator (f' i) x‖ ∂μ ≤ B / (C : ℝ) ^ (p - 1) := by
      refine (integral_mono hS_ind.norm ((hN₀ _ (Nat.le_add_left N₀ i)).1.div_const _)
        fun x ↦ ?_).trans ((integral_div _ _).le.trans
        (div_le_div_of_nonneg_right (hN₀ _ (Nat.le_add_left N₀ i)).2 (by positivity)))
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
        have hxC : (C : ℝ) ≤ |f' i x| := by rw [← Real.norm_eq_abs]; exact NNReal.coe_le_coe.mpr hx
        have hpow := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hC_pos.le hxC (sub_pos.mpr hp).le) (abs_nonneg (f' i x))
        rw [← Real.rpow_one_add' (abs_nonneg (f' i x)) (by linarith : 1 + (p - 1) ≠ 0),
          show 1 + (p - 1) = p by ring] at hpow
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hC_pos _)).mpr hpow
      · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
    refine (ENNReal.ofReal_le_ofReal (hle.trans ?_)).trans (ENNReal.ofReal_toReal hε_top.ne).le
    have hpow : (B + 1) / ε.toReal < (C : ℝ) ^ (p - 1) := by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have := Real.rpow_lt_rpow (by positivity) hM hp1
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at this
      exact (le_max_right _ _).trans_lt this
    calc B / (C : ℝ) ^ (p - 1) ≤ (B + 1) / (C : ℝ) ^ (p - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (B + 1) / ((B + 1) / ε.toReal) :=
          (div_lt_div_of_pos_left (by positivity) (by positivity) hpow).le
      _ = ε.toReal := by field_simp [(by positivity : B + 1 ≠ 0), hε_pos.ne']
  have hl1' := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hf'_m
    (memLp_one_iff_integrable.mpr hint_g) hui (hm.comp (tendsto_add_atTop_nat N₀))
  refine (tendsto_add_atTop_iff_nat N₀).mp ?_
  have hcongr (n : ℕ) : (eLpNorm (f' n - g) 1 μ).toReal = ∫ x, |f' n x - g x| ∂μ := by
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm ((hf'_m n).sub hint_g.aestronglyMeasurable),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hf'_int n).sub hint_g),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simpa only [ENNReal.toReal_zero] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1').congr hcongr

private lemma identDistrib_renewal_sub_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (k l : ℕ) :
    IdentDistrib (fun ω ↦ ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ l ω : ℤ)).natAbs)
      (linearRenewalTime τ (Int.natAbs ((k : ℤ) - l))) P P := by
  have := hτ_indep.isProbabilityMeasure
  have hT := measurable_linearRenewalTime hτ_meas
  refine ⟨((Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ ((q.1 : ℤ) - (q.2 : ℤ)).natAbs)).comp
    ((hT k).prodMk (hT l))).aemeasurable, (hT _).aemeasurable, ?_⟩
  wlog hlk : l ≤ k generalizing k l
  · rw [show ((k : ℤ) - l).natAbs = ((l : ℤ) - k).natAbs by omega,
      show (fun ω ↦ ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ l ω : ℤ)).natAbs) =
        fun ω ↦ ((linearRenewalTime τ l ω : ℤ) - (linearRenewalTime τ k ω : ℤ)).natAbs by
        ext ω; omega]
    exact this l k (le_of_not_ge hlk)
  have hid := identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas l (k - l)
  have heq : (fun ω ↦ ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ l ω : ℤ)).natAbs) =
      fun ω ↦ ∑ i ∈ Finset.Ico l (l + (k - l)), τ i ω := by
    ext ω
    have := linearRenewalTime_sub_eq_sum τ hlk ω
    have := linearRenewalTime_mono τ hlk ω
    rw [show l + (k - l) = k by omega]; omega
  rw [heq, show ((k : ℤ) - l).natAbs = k - l by omega]
  simpa only [← funext (linearRenewalTime_apply τ (k - l))] using hid.map_eq

private lemma tendstoInMeasure_alphaOneKernel_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d σSq : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P) (hht : HasHeavyTail μ 1 ℓ)
    (hnot : ¬ Integrable id μ) {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hne : p.1 ≠ p.2) :
    TendstoInMeasure P (fun n ω ↦ renewalKernel a σSq d τ
      (fun m ↦ renewalQuantile μ m *
        (logSlowVar ℓ (renewalQuantile μ m) / ℓ (renewalQuantile μ m))) n p ω)
      atTop (fun _ ↦ surgailisCoeff σSq d C_d * |p.1 - p.2| ^ (2 * d - 1)) := by
  have := hht.isProbabilityMeasure
  obtain ⟨hΔ_meas, hΔ_indep, hΔ_law⟩ := hasLaw_natCast_renewal hτ_indep hτ_ident hτ_meas hτ_law
  let a_norm (m : ℕ) : ℝ :=
    renewalQuantile μ m * (logSlowVar ℓ (renewalQuantile μ m) / ℓ (renewalQuantile μ m))
  let k_seq (n : ℕ) : ℕ := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
  have hk_div : Tendsto (fun n : ℕ ↦ (k_seq n : ℝ) / n) atTop (𝓝 |p.1 - p.2|) := by
    refine (((tendsto_floor_mul_div hp.1.1.le).sub (tendsto_floor_mul_div hp.2.1.le)).abs).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_eq : (k_seq n : ℝ) = |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - ⌊(n : ℝ) * p.2⌋₊| := by
      simpa only [k_seq, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
        Nat.cast_natAbs (α := ℝ) ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
    dsimp only; rw [h_eq, ← sub_div, abs_div, abs_of_pos hn_pos]
  have hxy_pos : 0 < |p.1 - p.2| := abs_sub_pos.mpr hne
  have hk_top : Tendsto k_seq atTop atTop := tendsto_natCast_atTop_iff.mp
    ((hk_div.pos_mul_atTop hxy_pos tendsto_natCast_atTop_atTop).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']))
  have hk_le : ∀ᶠ n in atTop, k_seq n ≤ n := eventually_ge_atTop 1 |>.mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have := (Nat.floor_lt (mul_nonneg hn_pos.le hp.1.1.le)).mpr (by nlinarith [hp.1.2, hn_pos])
    have := (Nat.floor_lt (mul_nonneg hn_pos.le hp.2.1.le)).mpr (by nlinarith [hp.2.2, hn_pos])
    dsimp only [k_seq]; omega
  have hck_le : ∀ᶠ n : ℕ in atTop, (|p.1 - p.2| / 2) * (n : ℝ) ≤ k_seq n := by
    filter_upwards [eventually_ge_atTop 1, hk_div.eventually (Ioi_mem_nhds (half_lt_self hxy_pos))]
      with n hn hlt
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hlt).le
  have hls_ratio := tendsto_logSlowVar_ratio_of_squeeze hht hk_top hk_le (half_pos hxy_pos) hck_le
  obtain ⟨n₀, _, hbn₀⟩ := hht.exists_one_lt_renewalQuantile
  have ha_ratio : Tendsto (fun n : ℕ ↦ a_norm (k_seq n) / a_norm n) atTop (𝓝 |p.1 - p.2|) := by
    have hq_lim := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
    have hdiv := hq_lim.div (hq_lim.comp hk_top) one_ne_zero; rw [div_one] at hdiv
    have hprod := (hk_div.mul hdiv).mul hls_ratio; rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop n₀, hk_top.eventually (eventually_ge_atTop n₀)]
      with n hn hk
    obtain ⟨hbn1, hℓn_pos, hlsn_pos⟩ := hbn₀ n hn
    obtain ⟨hbk1, hℓk_pos, hlsk_pos⟩ := hbn₀ (k_seq n) hk
    dsimp only [a_norm, Function.comp_def, Pi.div_apply]
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne',
      (Nat.cast_pos.mpr (by omega : 0 < k_seq n)).ne', (zero_lt_one.trans hbn1).ne',
      (zero_lt_one.trans hbk1).ne', hℓn_pos.ne', hℓk_pos.ne', hlsn_pos.ne', hlsk_pos.ne']
  have ha_top : Tendsto a_norm atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hht.tendsto_renewalQuantile_atTop
    filter_upwards [eventually_ge_atTop n₀,
      (hht.tendsto_div_logSlowVar_zero.comp hht.tendsto_renewalQuantile_atTop).eventually
        (Iio_mem_nhds one_pos)] with n hn hlt
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hbn₀ n hn
    exact le_mul_of_one_le_right (zero_lt_one.trans hbn1).le
      ((one_le_div hℓ_pos).mpr ((div_lt_one hls_pos).mp hlt).le)
  have hmain_W : TendstoInMeasure P
      (fun n ω ↦ (linearRenewalTime τ (k_seq n) ω : ℝ) / a_norm (k_seq n)) atTop (fun _ ↦ 1) := by
    refine ((tendstoInMeasure_renewalWalk_div_alpha_one hΔ_indep hΔ_meas hΔ_law hht hnot).comp
      hk_top).congr' (eventually_atTop.mpr ?_) EventuallyEq.rfl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_top.eventually (eventually_ge_atTop n₀))
    refine ⟨N, fun n hn ↦ ae_of_all _ fun ω ↦ ?_⟩
    obtain ⟨hbk1, hℓk_pos, hlsk_pos⟩ := hbn₀ (k_seq n) (hN n hn)
    have hwalk : renewalWalk (fun j ω ↦ (τ j ω : ℝ)) (k_seq n) ω =
        (linearRenewalTime τ (k_seq n) ω : ℝ) := by
      simp [renewalWalk_apply, linearRenewalTime_apply]
    dsimp only [Function.comp_def, a_norm]
    rw [hwalk]; field_simp [(zero_lt_one.trans hbk1).ne', hℓk_pos.ne', hlsk_pos.ne']
  have hT_scale_k : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
        (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs : ℝ) / a_norm (k_seq n))
      atTop (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hmain_W ⊢; intro δ hδ
    refine (hmain_W δ hδ).congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    have hid_g := (identDistrib_renewal_sub_abs hτ_indep hτ_ident hτ_meas
      (⌊(n : ℝ) * p.1⌋₊ + 1) (⌊(n : ℝ) * p.2⌋₊ + 1)).comp
      (u := fun m : ℕ ↦ (m : ℝ) / a_norm (k_seq n)) Measurable.of_discrete
    have hm_set : MeasurableSet {x : ℝ | δ ≤ ‖x - 1‖} := measurableSet_le measurable_const
      (continuous_norm.measurable.comp (measurable_id.sub_const 1))
    rw [show Int.natAbs (((⌊(n : ℝ) * p.1⌋₊ + 1 : ℕ) : ℤ) - (⌊(n : ℝ) * p.2⌋₊ + 1 : ℕ)) =
      k_seq n by dsimp only [k_seq]; omega] at hid_g
    exact (congrArg ENNReal.toReal (hid_g.measure_mem_eq hm_set)).symm
  have hT_add1_inM : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ ((((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
        (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs : ℝ) + 1) / a_norm n)
      atTop (fun _ ↦ |p.1 - p.2|) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hT_scale_k ⊢; intro δ hδ
    have hsmall : ∀ᶠ (n : ℕ) in atTop,
        abs (a_norm (k_seq n) / a_norm n - |p.1 - p.2|) < δ / 3 ∧ (a_norm n)⁻¹ < δ / 3 ∧
        a_norm (k_seq n) / a_norm n ≤ |p.1 - p.2| + 1 ∧ 0 < a_norm n ∧ 0 < a_norm (k_seq n) := by
      filter_upwards [ha_ratio.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 3)),
        (tendsto_inv_atTop_zero.comp ha_top).eventually (Iio_mem_nhds (by positivity : 0 < δ / 3)),
        ha_ratio.eventually (Iio_mem_nhds (lt_add_one |p.1 - p.2|)),
        ha_top.eventually (eventually_gt_atTop (0 : ℝ)),
        (ha_top.comp hk_top).eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2 h3 h4 h5
      exact ⟨by simpa [Real.dist_eq] using h1, h2, h3.le, h4, h5⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hT_scale_k (δ / (3 * (|p.1 - p.2| + 1))) (by positivity))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hsmall] with n ⟨h_a_err, h_inv_err, h_a_bd, han_pos, hak_pos⟩
    refine measureReal_mono fun ω hω ↦ ?_
    set N_k := (((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
      (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs : ℝ)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    by_contra hlt; push Not at hlt
    have hdecomp : (N_k + 1) / a_norm n - |p.1 - p.2| =
        (N_k / a_norm (k_seq n) - 1) * (a_norm (k_seq n) / a_norm n) +
        (a_norm (k_seq n) / a_norm n - |p.1 - p.2|) + (a_norm n)⁻¹ := by
      field_simp [han_pos.ne', hak_pos.ne']; ring
    have habs_le : abs ((N_k + 1) / a_norm n - |p.1 - p.2|) ≤
        |N_k / a_norm (k_seq n) - 1| * |a_norm (k_seq n) / a_norm n| +
        abs (a_norm (k_seq n) / a_norm n - |p.1 - p.2|) + |(a_norm n)⁻¹| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_mul _ _).le le_rfl)) le_rfl)
    have hprod_lt : |N_k / a_norm (k_seq n) - 1| * |a_norm (k_seq n) / a_norm n| < δ / 3 := by
      rw [abs_of_pos (div_pos hak_pos han_pos)]
      calc |N_k / a_norm (k_seq n) - 1| * (a_norm (k_seq n) / a_norm n)
          ≤ |N_k / a_norm (k_seq n) - 1| * (|p.1 - p.2| + 1) :=
            mul_le_mul_of_nonneg_left h_a_bd (abs_nonneg _)
        _ < (δ / (3 * (|p.1 - p.2| + 1))) * (|p.1 - p.2| + 1) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ = δ / 3 := by field_simp [(by positivity : |p.1 - p.2| + 1 ≠ 0)]
    rw [abs_of_pos (inv_pos.mpr han_pos)] at habs_le; linarith
  let D_n (n : ℕ) (ω : Ω) : ℕ := ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
    (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs
  rw [tendstoInMeasure_iff_measureReal_norm] at hT_add1_inM ⊢; intro δ hδ
  obtain ⟨K_cov, _, hbd_cov⟩ := exists_bound_abs_linearAutocov ha σSq
  let C_tilde := surgailisCoeff σSq d C_d
  let u (h : ℕ) : ℝ := linearAutocov a σSq (h : ℤ) / ((h : ℝ) + 1) ^ (2 * d - 1)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const |p.1 - p.2| (2 * d - 1) (Or.inl hxy_pos.ne'))
    (δ / (2 * (K_cov + 1))) (by positivity)
  let r_bnd : ℝ := |p.1 - p.2| ^ (2 * d - 1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_linearAutocov_div_add_one_rpow ha σSq).eventually
      (Metric.ball_mem_nhds C_tilde (by positivity : 0 < δ / (2 * (r_bnd + 1)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hT_add1_inM η hη_pos)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hk_top.eventually (eventually_ge_atTop M₀),
    ha_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hkM han_pos
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hlt; push Not at hlt
  have hDn : k_seq n ≤ D_n n ω :=
    renewal_diff_ge_floor_diff hτ_pos ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊ ω
  have hu_err : |u (D_n n ω) - C_tilde| < δ / (2 * (r_bnd + 1)) := by
    simpa [Real.dist_eq, u] using hM₀ (D_n n ω) (hkM.trans hDn)
  have hrp_err : |((((D_n n ω : ℝ) + 1) / a_norm n) ^ (2 * d - 1)) - r_bnd| <
      δ / (2 * (K_cov + 1)) := by
    change abs (((D_n n ω : ℝ) + 1) / a_norm n - |p.1 - p.2|) < η at hlt
    exact hη (by simpa [Real.dist_eq] using hlt)
  have hu_bd : |u (D_n n ω)| ≤ K_cov := by
    have hp_pos : (0 : ℝ) < (D_n n ω : ℝ) + 1 := by positivity
    dsimp only [u]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)).mpr
      (by simpa only [Int.natAbs_natCast] using hbd_cov (D_n n ω : ℤ))
  have hker_eq : renewalKernel a σSq d τ a_norm n p ω =
      u (D_n n ω) * (((D_n n ω : ℝ) + 1) / a_norm n) ^ (2 * d - 1) := by
    dsimp only [u]; rw [renewalKernel_apply]
    have hp_pos : (0 : ℝ) < (D_n n ω : ℝ) + 1 := by positivity
    have hcov_eq : linearAutocov a σSq ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
        (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)) =
        linearAutocov a σSq (D_n n ω : ℤ) := by
      simp only [linearAutocov_apply, D_n, Int.natAbs_natCast]
    rw [hcov_eq, Real.div_rpow hp_pos.le han_pos.le]
    field_simp [(Real.rpow_pos_of_pos hp_pos (2 * d - 1)).ne',
      (Real.rpow_pos_of_pos han_pos (2 * d - 1)).ne']
  have h1 : |u (D_n n ω)| * |((((D_n n ω : ℝ) + 1) / a_norm n) ^ (2 * d - 1)) - r_bnd| < δ / 2 :=
    (mul_le_mul_of_nonneg_right (hu_bd.trans (le_add_of_nonneg_right zero_le_one))
      (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hrp_err (by positivity)).trans_eq
      (by field_simp [(by positivity : K_cov + 1 ≠ 0)]))
  have h2 : |u (D_n n ω) - C_tilde| * |r_bnd| < δ / 2 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hu_err (by positivity))).trans_eq
      (by dsimp only [r_bnd]; field_simp [(by positivity : |p.1 - p.2| ^ (2 * d - 1) + 1 ≠ 0)])
  have hsub : renewalKernel a σSq d τ a_norm n p ω - C_tilde * r_bnd =
      u (D_n n ω) * ((((D_n n ω : ℝ) + 1) / a_norm n) ^ (2 * d - 1) - r_bnd) +
        (u (D_n n ω) - C_tilde) * r_bnd := by rw [hker_eq]; ring
  rw [hsub] at hω
  have htri1 := abs_mul (u (D_n n ω)) ((((D_n n ω : ℝ) + 1) / a_norm n) ^ (2 * d - 1) - r_bnd)
  have htri2 := abs_mul (u (D_n n ω) - C_tilde) r_bnd
  linarith [(abs_add_le _ _).trans (add_le_add htri1.le htri2.le)]

/-- Asymptotic unconditional variance and convergence in probability $R_n(T) \xrightarrow{P} 1$
in the harmonic regime $\alpha = 1$ with infinite mean $\mathbb{E}[\Delta_1] = \infty$. -/
theorem tendsto_variance_and_ratio_alpha_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ) :
    Tendsto (fun n : ℕ ↦ Var[sampledLinearSum a ε τ n; P] /
        ((n : ℝ) ^ 2 * (renewalQuantile μ n *
          (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))) ^ (2 * d - 1)))
      atTop (𝓝 (surgailisCoeff σSq d C_d * (1 / (d * (2 * d + 1))))) ∧
      TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) := by
  have := hht.isProbabilityMeasure
  let a_norm : ℕ → ℝ := fun m ↦
    renewalQuantile μ m * (logSlowVar ℓ (renewalQuantile μ m) / ℓ (renewalQuantile μ m))
  let a_scale : ℕ → ℝ := fun m ↦ (m : ℝ) ^ 2 * (a_norm m) ^ (2 * d - 1)
  let L : ℝ := surgailisCoeff σSq d C_d * (1 / (d * (2 * d + 1)))
  have hL_pos : 0 < L := mul_pos (surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1)
    (one_div_pos.mpr (mul_pos ha.1 (by linarith [ha.1])))
  obtain ⟨hΔ_meas, hΔ_indep, hΔ_law⟩ := hasLaw_natCast_renewal hτ_indep hτ_ident hτ_meas hτ_law
  let r : ℝ := 1 - d
  have hr0 : 0 < r := by dsimp only [r]; linarith [ha.1, ha.2.1]
  obtain ⟨n₀, hn₀1, hbn₀, C_iv, hC_iv⟩ :=
    lemma_technical_iv_abs hΔ_indep hΔ_meas hΔ_law hht hr0 (by dsimp only [r]; linarith [ha.1])
  have ha_pos : ∀ᶠ m : ℕ in atTop, 0 < a_scale m :=
    eventually_ge_atTop n₀ |>.mono fun m hm ↦ by
      obtain ⟨hbm1, hℓ_pos, hls_pos⟩ := hbn₀ m hm
      exact mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hn₀1.trans hm)))
        (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hbm1) (div_pos hls_pos hℓ_pos)) _)
  let ν : Measure (ℝ × ℝ) := volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
  let f : ℕ → (ℝ × ℝ) × Ω → ℝ := fun n z ↦ renewalKernel a σSq d τ a_norm n z.1 z.2
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ surgailisCoeff σSq d C_d * |p.1 - p.2| ^ (2 * d - 1)
  let g : (ℝ × ℝ) × Ω → ℝ := fun z ↦ g₀ z.1
  have hf_meas (n : ℕ) : Measurable (f n) := measurable_renewalKernel a σSq d hτ_meas a_norm n
  have hg₀_meas : Measurable g₀ := measurable_const.mul
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  have hg₀_int : Integrable g₀ ν :=
    (show IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (2 * d - 1))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume by
      simpa only [neg_neg] using
        integrableOn_prod_abs_sub_rpow_neg (β := -(2 * d - 1)) (by linarith [ha.1])).const_mul _
  have hm : TendstoInMeasure (ν.prod P) f atTop g := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro δ hδ
    let S (n : ℕ) : Set ((ℝ × ℝ) × Ω) := {z | δ ≤ ‖f n z - g z‖}
    have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const
      (continuous_norm.measurable.comp ((hf_meas n).sub (hg₀_meas.comp measurable_fst)))
    have hpt : ∀ᵐ p : ℝ × ℝ ∂ν, Tendsto (fun i ↦ P.real (Prod.mk p ⁻¹' S i)) atTop (𝓝 0) :=
      ae_unitSquare_off_diag.mono fun p ⟨hp, hne⟩ ↦
        (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_alphaOneKernel_pointwise
          (σSq := σSq) ha hτ_pos hτ_indep hτ_ident hτ_meas hτ_law hht hnot hp hne)) δ hδ
    have h_lim := tendsto_integral_filter_of_dominated_convergence (μ := ν)
      (F := fun n p ↦ P.real (Prod.mk p ⁻¹' S n)) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦
        (measurable_measure_prodMk_left (hS_meas n)).ennreal_toReal.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      (integrable_const _) hpt
    rw [integral_zero] at h_lim
    refine h_lim.congr fun n ↦ ?_
    change ∫ p, (P (Prod.mk p ⁻¹' S n)).toReal ∂ν = (ν.prod P).real (S n)
    rw [measureReal_def, Measure.prod_apply (hS_meas n),
      integral_toReal (measurable_measure_prodMk_left (hS_meas n)).aemeasurable
        (ae_of_all _ fun p ↦ measure_lt_top P _)]
  let p_exp : ℝ := (1 - d) / (1 - 2 * d)
  have h12d_pos : 0 < 1 - 2 * d := sub_pos.mpr (by linarith [ha.2.1])
  have hp_gt1 : 1 < p_exp := (one_lt_div h12d_pos).mpr (by linarith [ha.1])
  have hexp_eq : (2 * d - 1) * p_exp = -r := by
    dsimp only [r, p_exp]; field_simp [h12d_pos.ne']; ring
  obtain ⟨K_cov, hK_cov, hbd_cov⟩ := exists_bound_abs_linearAutocov ha σSq
  obtain ⟨K₀, _, hbd₀⟩ := exists_const_bound_abs_linearAutocov ha σSq
  have hB : ∀ᶠ n in atTop, Integrable (fun z ↦ |f n z| ^ p_exp) (ν.prod P) ∧
      ∫ z, |f n z| ^ p_exp ∂(ν.prod P) ≤ K_cov ^ p_exp * max C_iv 0 := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨hbm1, hℓ_pos, hls_pos⟩ := hbn₀ n hn
    have han_pos : 0 < a_norm n := mul_pos (zero_lt_one.trans hbm1) (div_pos hls_pos hℓ_pos)
    have hpow_int : Integrable (fun z ↦ |f n z| ^ p_exp) (ν.prod P) := by
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp (hf_meas n)).pow_const p_exp).aestronglyMeasurable
        ((K₀ / (a_norm n) ^ (2 * d - 1)) ^ p_exp) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_lt_one.trans hp_gt1).le
      dsimp only [f]; rw [renewalKernel_apply]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos han_pos _)]
      exact div_le_div_of_nonneg_right (hbd₀ _) (Real.rpow_nonneg han_pos.le _)
    have hpt_le (z : (ℝ × ℝ) × Ω) : |f n z| ^ p_exp ≤ K_cov ^ p_exp *
        (((((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs : ℝ) + 1) /
          a_norm n) ^ (-r) := by
      dsimp only [f]; rw [renewalKernel_apply]
      set N_z := (((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
        (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs : ℝ)
      have h1 : |linearAutocov a σSq ((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
            (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)) / (a_norm n) ^ (2 * d - 1)| ≤
          K_cov * ((N_z + 1) / a_norm n) ^ (2 * d - 1) := by
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos han_pos _)]
        refine (div_le_div_of_nonneg_right (hbd_cov _) (Real.rpow_nonneg han_pos.le _)).trans_eq ?_
        rw [mul_div_assoc, ← Real.div_rpow (by positivity) han_pos.le]
      have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (zero_lt_one.trans hp_gt1).le
      rwa [Real.mul_rpow hK_cov.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), hexp_eq] at h2
    have h_eq_iv (p : ℝ × ℝ) :
        ∫ ω, (((((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
            (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs : ℝ) + 1) /
            a_norm n) ^ (-r) ∂P =
        ∫ ω, ((|renewalWalk (fun j ω ↦ (τ j ω : ℝ)) ⌊(n : ℝ) * p.1⌋₊ ω -
            renewalWalk (fun j ω ↦ (τ j ω : ℝ)) ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
          renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P := by
      let g₁ : ℝ → ℝ := fun x ↦ ((x + 1) / a_norm n) ^ (-r)
      have hL1 := ((identDistrib_renewal_sub_abs hτ_indep hτ_ident hτ_meas
        (⌊(n : ℝ) * p.1⌋₊ + 1) (⌊(n : ℝ) * p.2⌋₊ + 1)).comp
        (u := fun m : ℕ ↦ g₁ (m : ℝ)) Measurable.of_discrete).integral_eq
      have hR1 := ((identDistrib_renewal_sub_abs hτ_indep hτ_ident hτ_meas
        ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊).comp
        (u := fun m : ℕ ↦ g₁ (m : ℝ)) Measurable.of_discrete).integral_eq
      rw [show Int.natAbs (((⌊(n : ℝ) * p.1⌋₊ + 1 : ℕ) : ℤ) - (⌊(n : ℝ) * p.2⌋₊ + 1 : ℕ)) =
        Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊) by omega] at hL1
      refine (hL1.trans hR1.symm).trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
      have ha_eq (x : ℝ) : (x + 1) / a_norm n = (x + 1) / renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) := by
        dsimp only [a_norm]; field_simp [(zero_lt_one.trans hbm1).ne', hℓ_pos.ne', hls_pos.ne']
      have habs_nat : (((linearRenewalTime τ ⌊(n : ℝ) * p.1⌋₊ ω : ℤ) -
          (linearRenewalTime τ ⌊(n : ℝ) * p.2⌋₊ ω : ℤ)).natAbs : ℝ) =
          |renewalWalk (fun j ω ↦ (τ j ω : ℝ)) ⌊(n : ℝ) * p.1⌋₊ ω -
            renewalWalk (fun j ω ↦ (τ j ω : ℝ)) ⌊(n : ℝ) * p.2⌋₊ ω| := by
        have hcast : ∀ k, (linearRenewalTime τ k ω : ℝ) =
            renewalWalk (fun j ω ↦ (τ j ω : ℝ)) k ω := fun k ↦ by
          simp [renewalWalk_apply, linearRenewalTime_apply]
        rw [← hcast, ← hcast]
        simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using Nat.cast_natAbs (α := ℝ)
          ((linearRenewalTime τ ⌊(n : ℝ) * p.1⌋₊ ω : ℤ) -
            (linearRenewalTime τ ⌊(n : ℝ) * p.2⌋₊ ω : ℤ))
      simp only [Function.comp_def, g₁, habs_nat, ha_eq]
    have hm_nat : Measurable (fun z : (ℝ × ℝ) × Ω ↦
        ((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs) :=
      (Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ ((q.1 : ℤ) - (q.2 : ℤ)).natAbs)).comp
        ((measurable_renewalAtFloor hτ_meas n Prod.fst measurable_fst).prodMk
          (measurable_renewalAtFloor hτ_meas n Prod.snd measurable_snd))
    have hpt_int : Integrable (fun z : (ℝ × ℝ) × Ω ↦ K_cov ^ p_exp *
        (((((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs : ℝ) + 1) /
          a_norm n) ^ (-r)) (ν.prod P) := by
      refine Integrable.of_bound
        (measurable_const.mul
          ((((((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hm_nat).add_const
            1).div_const _)).pow_const _)).aestronglyMeasurable
        (K_cov ^ p_exp * (1 / a_norm n) ^ (-r)) (ae_of_all _ fun z ↦ ?_)
      have hnn_num : (0 : ℝ) < (((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hK_cov.le _)
        (Real.rpow_nonneg (div_nonneg hnn_num.le han_pos.le) _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr han_pos)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) han_pos.le)
        (neg_nonpos.mpr hr0.le)) (Real.rpow_nonneg hK_cov.le _)
    refine ⟨hpow_int, ?_⟩
    calc ∫ z, |f n z| ^ p_exp ∂(ν.prod P)
        ≤ ∫ z, K_cov ^ p_exp *
            (((((linearRenewalTime τ (⌊(n : ℝ) * z.1.1⌋₊ + 1) z.2 : ℤ) -
              (linearRenewalTime τ (⌊(n : ℝ) * z.1.2⌋₊ + 1) z.2 : ℤ)).natAbs : ℝ) + 1) /
              a_norm n) ^ (-r) ∂(ν.prod P) := integral_mono hpow_int hpt_int hpt_le
      _ = K_cov ^ p_exp * ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
            ∫ ω, (((((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
              (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs : ℝ) + 1) /
              a_norm n) ^ (-r) ∂P := by
          rw [integral_prod _ hpt_int,
            setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
              (fun p _ ↦ MeasureTheory.integral_const_mul (K_cov ^ p_exp) _),
            MeasureTheory.integral_const_mul (K_cov ^ p_exp) _]
      _ ≤ K_cov ^ p_exp * max C_iv 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_cov.le _)
          rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ h_eq_iv p]
          exact (hC_iv n hn).trans (le_max_left _ 0)
  have hl1_prod :=
    tendsto_l1_of_tendstoInMeasure_of_bound_rpow hf_meas (hg₀_int.comp_fst P) hm hp_gt1 hB
  have hl1 : Tendsto (fun n : ℕ ↦ ∫ ω, |scaledAutocovDoubleSum a σSq τ a_scale n ω - L| ∂P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl1_prod
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_ge_atTop (max n₀ 1) |>.mono fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨hbm1, hℓ_pos, hls_pos⟩ := hbn₀ n ((le_max_left _ _).trans hn)
    have han_pos : 0 < a_norm n := mul_pos (zero_lt_one.trans hbm1) (div_pos hls_pos hℓ_pos)
    have hdiff_int : Integrable (fun z : (ℝ × ℝ) × Ω ↦ |f n z - g z|) (ν.prod P) :=
      ((Integrable.of_bound (hf_meas n).aestronglyMeasurable (K₀ / (a_norm n) ^ (2 * d - 1))
        (ae_of_all _ fun z ↦ by
          dsimp only [f]; rw [renewalKernel_apply]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos han_pos _)]
          exact div_le_div_of_nonneg_right (hbd₀ _) (Real.rpow_nonneg han_pos.le _))).sub
        (hg₀_int.comp_fst P)).abs
    have hnum_eq (ω : Ω) : scaledAutocovDoubleSum a σSq τ a_scale n ω - L =
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (f n (p, ω) - g (p, ω)) ∂volume := by
      have hsc := scaledAutocovDoubleSum_eq_unitSquare_renewalKernel a σSq d τ a_norm hn1 ω
      have hL_eq : L = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, g (p, ω) ∂volume := by
        dsimp only [L, g, g₀]; rw [integral_const_mul, integral_unitSquare_abs_sub_rpow ha.1]
      have hfω : Integrable (fun p : ℝ × ℝ ↦ f n (p, ω)) ν :=
        Integrable.of_bound ((hf_meas n).comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable (K₀ / (a_norm n) ^ (2 * d - 1)) (ae_of_all _ fun p ↦ by
          dsimp only [f]; rw [renewalKernel_apply]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos han_pos _)]
          exact div_le_div_of_nonneg_right (hbd₀ _) (Real.rpow_nonneg han_pos.le _))
      rw [hsc, hL_eq, integral_sub hfω hg₀_int]
    have hint_lhs : Integrable (fun ω ↦ |scaledAutocovDoubleSum a σSq τ a_scale n ω - L|) P :=
      ((integrable_scaledAutocovDoubleSum ha σSq hτ_meas a_scale n).sub (integrable_const L)).norm
    calc ∫ ω, |scaledAutocovDoubleSum a σSq τ a_scale n ω - L| ∂P
        ≤ ∫ ω, (∫ p, |f n (p, ω) - g (p, ω)| ∂ν) ∂P := by
          refine integral_mono hint_lhs hdiff_int.integral_prod_right fun ω ↦ ?_
          rw [hnum_eq ω]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun p ↦ f n (p, ω) - g (p, ω))
      _ = ∫ z, |f n z - g z| ∂(ν.prod P) := (integral_prod_symm _ hdiff_int).symm
  exact tendsto_den_and_ratio_of_tendsto_l1 ha hε_indep hε_ident hε_meas hε_mem hε_mean hε_var
    hτ_indep hτ_ident hτ_meas hτε ha_pos hL_pos hl1

/-- Convergence in probability $R_n(T) \xrightarrow{P} 1$ in the harmonic regime $\alpha = 1$ with
infinite mean $\mathbb{E}[\Delta_1] = \infty$. -/
theorem tendstoInMeasure_sampledVarianceRatio_alpha_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ) :
    TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) :=
  (tendsto_variance_and_ratio_alpha_one ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ hε_var
    hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hnot).2

end AlphaOneRegime

end Papers.arxiv_2409_09498
