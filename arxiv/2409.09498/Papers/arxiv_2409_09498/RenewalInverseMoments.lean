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

public import Papers.arxiv_2409_09498.RenewalMoments
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib

/-!
# Lemma 1 Parts (i) and (iii): Inverse-Moment Bounds

Establishes Lemma 1(i) (`sup_{n ≥ 2}`) and Lemma 1(iii) (`\label{technical}`) from Ould-Haye and
Philippe (`arXiv:2409.09498`), together with the unconditional `n = 1` quantile boundary theorem
`hasHeavyTail_renewalQuantile_one_eq_zero` (`b_1 = 0` at `n = 1` for all `HasHeavyTail`
distributions, so `(M_1 + 1)/b_1` is undefined at `n = 1`) and the `n = 1` Pareto(`1`) witness
`pareto_one_logSlowVar_quantile_one_eq_zero`.

## Main declarations

- `Papers.«arxiv-2409.09498».lemma_technical_i`
- `Papers.«arxiv-2409.09498».lemma_technical_iii`
- `Papers.«arxiv-2409.09498».hasHeavyTail_renewalQuantile_one_eq_zero`
- `Papers.«arxiv-2409.09498».pareto_one_logSlowVar_quantile_one_eq_zero`

## Formalization notes

- Lemma 1(i) (`\label{technical}`) is stated for `n ≥ 1`, whereas under the quantile convention
  `b_n = F⁻¹(1 - 1/n)` every `HasHeavyTail` distribution has `b_1 = 0` at `n = 1`
  (`hasHeavyTail_renewalQuantile_one_eq_zero`), so `(M_1 + 1)/b_1` is undefined at `n = 1`; the
  uniform bound `sup_{n ≥ 2} 𝔼[((M_n + 1) / b_n)^{-r}] < ∞` holds for all `n ≥ 2`
  (`lemma_technical_i`).
- Lemma 1(iii) (`\label{technical}`) holds for `n ≥ n₀` with `b_n > 1` and `ℓ*(b_n) > 0`; at
  `n = 1` for Pareto(`1`) on `[1, ∞)`, `b_1 = 0` and `ℓ*(b_1) = 0`
  (`pareto_one_logSlowVar_quantile_one_eq_zero`).
- In the Appendix proof of `\label{technical}` (iii), `2⁻¹ n 𝔼[(Δ₁ / b_n)² 1_{Δ₁ ≤ b_n}] → 1/2`
  asymptotically rather than equaling `1/2`, and the mean-squared denominator offset is `2 μ_n²/n`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09498

section InverseMoments

private lemma exp_neg_mul_rpow_le_inv_sq {c p x : ℝ} (hc : 0 < c) (hp : 0 < p) (hx : 1 ≤ x) :
    Real.exp (-c * x ^ p) ≤
      ((Nat.factorial (Nat.ceil (2 / p)) : ℝ) / c ^ (Nat.ceil (2 / p))) * x ^ (-2 : ℝ) := by
  let k : ℕ := Nat.ceil (2 / p)
  have hk_ge : 2 / p ≤ k := Nat.le_ceil _
  have hkp : 2 ≤ (k : ℝ) * p := (div_le_iff₀ hp).mp hk_ge
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hu_nn : 0 ≤ c * x ^ p := mul_nonneg hc.le (Real.rpow_nonneg hx_pos.le _)
  have hfact := Real.pow_div_factorial_le_exp (c * x ^ p) hu_nn k
  have hexp_inv : Real.exp (-c * x ^ p) ≤ (Nat.factorial k : ℝ) / (c * x ^ p) ^ k := by
    rw [show -c * x ^ p = -(c * x ^ p) by ring, Real.exp_neg]
    rw [le_div_iff₀ (pow_pos (mul_pos hc (Real.rpow_pos_of_pos hx_pos _)) k)]
    calc (Real.exp (c * x ^ p))⁻¹ * (c * x ^ p) ^ k
        = (Real.exp (c * x ^ p))⁻¹ *
            ((c * x ^ p) ^ k / (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ)) := by
          field_simp [(Nat.factorial_pos k).ne']
      _ ≤ (Real.exp (c * x ^ p))⁻¹ * (Real.exp (c * x ^ p) * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfact (Nat.cast_nonneg _))
            (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (Nat.factorial k : ℝ) := by field_simp [(Real.exp_pos _).ne']
  have hpow_ge : x ^ (2 : ℝ) ≤ x ^ ((k : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le hx hkp
  have h_eq : (c * x ^ p) ^ k = c ^ k * x ^ ((k : ℝ) * p) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ p), ← Real.rpow_mul hx_pos.le, mul_comm p k]
  calc Real.exp (-c * x ^ p)
      ≤ (Nat.factorial k : ℝ) / (c ^ k * x ^ ((k : ℝ) * p)) := h_eq ▸ hexp_inv
    _ ≤ (Nat.factorial k : ℝ) / (c ^ k * x ^ (2 : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (mul_pos (pow_pos hc k) (Real.rpow_pos_of_pos hx_pos 2))
          (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hc.le k))
    _ = ((Nat.factorial k : ℝ) / c ^ k) * x ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx_pos.le]; ring


private lemma identDistrib_finset_sup'_runningMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) {s : Finset ℕ} (hs : s.Nonempty) :
    IdentDistrib (fun ω ↦ s.sup' hs (fun j ↦ Δ j ω)) (runningMax Δ s.card) P P := by
  have := hindep.isProbabilityMeasure
  let f₁ (ω : Ω) : ℝ := s.sup' hs (fun j ↦ Δ j ω)
  have hf₁_eq : f₁ = s.sup' hs Δ := by ext ω; exact (Finset.sup'_apply hs Δ ω).symm
  have hf₁ : Measurable f₁ := hf₁_eq ▸ Finset.measurable_sup' hs (fun j _ ↦ hΔ_meas j)
  have hf₂ : Measurable (runningMax Δ s.card) := measurable_runningMax hΔ_meas s.card
  refine ⟨hf₁.aemeasurable, hf₂.aemeasurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply hf₁ measurableSet_Iic, Measure.map_apply hf₂ measurableSet_Iic]
  have h1 : f₁ ⁻¹' Set.Iic y = ⋂ j ∈ s, Δ j ⁻¹' Set.Iic y := by
    ext ω; simp [f₁, Finset.sup'_le_iff]
  have h2 : runningMax Δ s.card ⁻¹' Set.Iic y = ⋂ j ∈ Finset.range s.card, Δ j ⁻¹' Set.Iic y := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, runningMax_of_pos Δ hs.card_pos ω,
      Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h i hi ↦ (Finset.le_sup' (fun j ↦ Δ j ω) (Finset.mem_range.mpr hi)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun i hi ↦ h i (Finset.mem_range.mp hi)⟩
  rw [h1, h2,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) s (sets := fun _ ↦ Set.Iic y)
      (fun _ _ ↦ measurableSet_Iic),
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) (Finset.range s.card)
      (sets := fun _ ↦ Set.Iic y) (fun _ _ ↦ measurableSet_Iic)]
  have h_eq_mem (j : ℕ) : P (Δ j ⁻¹' Set.Iic y) = μ (Set.Iic y) := by
    rw [← Measure.map_apply (hΔ_meas j) measurableSet_Iic, (hlaw j).map_eq]
  simp_rw [h_eq_mem, Finset.prod_const, Finset.card_range]


/-- Uniform inverse-moment bound for the scaled running maximum: for `0 < α ≤ 1` and `r > 0`,
`sup_{n ≥ 2} 𝔼[((M_n + 1) / b_n)^{-r}] < ∞` (`b_1 = 0` for all `HasHeavyTail` distributions by
`hasHeavyTail_renewalQuantile_one_eq_zero`, so `(M_1 + 1)/b_1` is undefined at `n = 1`). -/
theorem lemma_technical_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ n ≥ 2, ∫ ω, ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ∂P ≤ C := by
  have := hindep.isProbabilityMeasure
  have := hht.isProbabilityMeasure
  have hΔ_nn (j : ℕ) : 0 ≤ᵐ[P] Δ j := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic,
      measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hM_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ runningMax Δ n ω := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_of_all _ fun _ ↦ by simp
    · have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j
      exact hall.mono fun ω hω ↦ by
        rw [runningMax_of_pos Δ hn]
        exact (hω 0 (Finset.mem_range.mpr hn)).trans
          (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr hn))
  obtain ⟨C_pot, hC_pot, n₁, hn₁2, h_pot⟩ :=
    hht.exists_potter_lower_tailFactor hr (half_pos hht.alpha_pos)
  obtain ⟨n₂, hn₂2, hn₂⟩ := hht.exists_one_lt_renewalQuantile
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let n₀ : ℕ := max n₁ (max n₂ N)
  let c : ℝ := (1 / 2) * C_pot
  have hc : 0 < c := by positivity
  let p : ℝ := α / (2 * r)
  have hp : 0 < p := div_pos hht.alpha_pos (by positivity)
  let K : ℝ := (Nat.factorial (Nat.ceil (2 / p)) : ℝ) / c ^ (Nat.ceil (2 / p))
  have h_ge_n₀ (n : ℕ) (hn : n₀ ≤ n) :
      ∫ ω, ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ∂P ≤ 1 + K := by
    have hn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
    have hn₂' : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hN' : N ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hbn1 : 1 < renewalQuantile μ n := (hn₂ n hn₂').1
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    have hℓ_pos : 0 < ℓ (renewalQuantile μ n) := (hn₂ n hn₂').2.1
    have hq_half : 1 / 2 < (n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n) :=
      hN n hN'
    let Y : Ω → ℝ := fun ω ↦ ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r)
    have hY_meas : Measurable Y :=
      ((measurable_runningMax hΔ_meas n).add_const 1).div_const _ |>.pow_const _
    have hY_nn : 0 ≤ᵐ[P] Y := (hM_nn n).mono fun ω hM ↦
      Real.rpow_nonneg (div_nonneg (by linarith) hbn_pos.le) _
    have h_inv_r : renewalQuantile μ n ^ r = (1 / renewalQuantile μ n) ^ (-r) := by
      rw [one_div, Real.inv_rpow hbn_pos.le, ← Real.rpow_neg hbn_pos.le, neg_neg]
    have hY_bdd : Y ≤ᵐ[P] fun _ ↦ renewalQuantile μ n ^ r := (hM_nn n).mono fun ω hM ↦ by
      change ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ≤ renewalQuantile μ n ^ r
      rw [h_inv_r]
      exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbn_pos)
        (div_le_div_of_nonneg_right (by linarith) hbn_pos.le) (neg_nonpos.mpr hr.le)
    have hY_int : Integrable Y P := (integrable_const (renewalQuantile μ n ^ r)).mono'
      hY_meas.aestronglyMeasurable
      ((hY_nn.and hY_bdd).mono fun ω ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1)
    have h_layer := lintegral_eq_lintegral_meas_lt P hY_nn hY_meas.aemeasurable
    have h_ofReal : ENNReal.ofReal (∫ ω, Y ω ∂P) = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hY_int hY_nn
    have h_split : ∫⁻ t in Set.Ioi (0 : ℝ), P {a | t < Y a} =
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, P {a | t < Y a}) +
          ∫⁻ t in Set.Ioi (1 : ℝ), P {a | t < Y a} := by
      rw [← lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have h_head : ∫⁻ t in Set.Ioc (0 : ℝ) 1, P {a | t < Y a} ≤ ENNReal.ofReal 1 := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, P {a | t < Y a}
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
        _ = ENNReal.ofReal 1 := by simp [Real.volume_Ioc]
    have h_tail_pt (t : ℝ) (ht1 : 1 < t) :
        P {a | t < Y a} ≤ ENNReal.ofReal (K * t ^ (-2 : ℝ)) := by
      by_cases htb : renewalQuantile μ n ^ r < t
      · have hnull : P {a | t < Y a} = 0 := (measure_eq_zero_iff_ae_notMem).mpr
          (hY_bdd.mono fun ω hω ↦ not_lt.mpr (hω.trans htb.le))
        rw [hnull]; exact bot_le
      · push Not at htb
        let y : ℝ := renewalQuantile μ n * t ^ (-(1 / r))
        have hy1 : 1 ≤ y := by
          have ht_r : t ^ (1 / r) ≤ renewalQuantile μ n := by
            calc t ^ (1 / r) ≤ (renewalQuantile μ n ^ r) ^ (1 / r) :=
                  Real.rpow_le_rpow (zero_le_one.trans ht1.le) htb (by positivity)
              _ = renewalQuantile μ n := by
                  rw [← Real.rpow_mul hbn_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one]
          dsimp only [y]; rw [Real.rpow_neg (zero_le_one.trans ht1.le), ← div_eq_mul_inv]
          exact (one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _)).mpr ht_r
        have h_sub : {a | t < Y a} ∩ {a | 0 ≤ runningMax Δ n a} ⊆
            ⋂ j ∈ Finset.range n, {a | Δ j a < y} := by
          rintro ω ⟨htY, hM⟩
          change t < Y ω at htY; change 0 ≤ runningMax Δ n ω at hM
          have hpos_M : 0 < (runningMax Δ n ω + 1) / renewalQuantile μ n :=
            div_pos (by linarith) hbn_pos
          have h_lt_rpow : (runningMax Δ n ω + 1) / renewalQuantile μ n < t ^ (-(1 / r)) := by
            have h_base : Y ω ^ (-(1 / r)) = (runningMax Δ n ω + 1) / renewalQuantile μ n := by
              dsimp only [Y]; rw [← Real.rpow_mul hpos_M.le, neg_mul_neg,
                mul_one_div_cancel hr.ne', Real.rpow_one]
            rw [← h_base]
            exact Real.rpow_lt_rpow_of_neg (zero_lt_one.trans ht1) htY
              (neg_lt_zero.mpr (one_div_pos.mpr hr))
          have h_lt_y : runningMax Δ n ω < y := by
            have h1 := (div_lt_iff₀ hbn_pos).mp h_lt_rpow
            dsimp only [y]; linarith
          have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) (hn₁2.trans hn₁)
          rw [runningMax_lt_iff hn_pos ω] at h_lt_y
          exact Set.mem_iInter₂.mpr fun j hj ↦ h_lt_y j hj
        have h_meas_prod : P {a | t < Y a} ≤ ∏ j ∈ Finset.range n, P {a | Δ j a < y} := by
          have hnull_M : P {a | 0 ≤ runningMax Δ n a}ᶜ = 0 :=
            (measure_eq_zero_iff_ae_notMem).mpr ((hM_nn n).mono fun _ h ↦ not_not.mpr h)
          have h_cover : {a | t < Y a} ⊆
              ({a | t < Y a} ∩ {a | 0 ≤ runningMax Δ n a}) ∪ {a | 0 ≤ runningMax Δ n a}ᶜ :=
            fun ω hω ↦ by
              by_cases hM : 0 ≤ runningMax Δ n ω
              · exact Or.inl ⟨hω, hM⟩
              · exact Or.inr hM
          calc P {a | t < Y a}
              ≤ P ({a | t < Y a} ∩ {a | 0 ≤ runningMax Δ n a}) + P {a | 0 ≤ runningMax Δ n a}ᶜ :=
                (measure_mono h_cover).trans (measure_union_le _ _)
            _ = P ({a | t < Y a} ∩ {a | 0 ≤ runningMax Δ n a}) := by rw [hnull_M, add_zero]
            _ ≤ P (⋂ j ∈ Finset.range n, {a | Δ j a < y}) := measure_mono h_sub
            _ = ∏ j ∈ Finset.range n, P {a | Δ j a < y} := by
                have h_ind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
                  (Finset.range n) (sets := fun _ ↦ Set.Iio y)
                  (fun _ _ ↦ measurableSet_Iio)
                simpa [Set.preimage] using h_ind
        have h_single (j : ℕ) : P.real {a | Δ j a < y} = 1 - y ^ (-α) * ℓ y := by
          have hcomp : {a | Δ j a < y} = ({a | y ≤ Δ j a})ᶜ := by ext; simp [not_le]
          have hm_Ici : MeasurableSet {a | y ≤ Δ j a} := (hΔ_meas j) measurableSet_Ici
          rw [hcomp, measureReal_compl hm_Ici, probReal_univ]
          have hpre : {a | y ≤ Δ j a} = Δ j ⁻¹' Set.Ici y := rfl
          rw [hpre, ← map_measureReal_apply (hΔ_meas j) measurableSet_Ici, (hlaw j).map_eq,
            hht.measureReal_Ici hy1]
        have h_real_prod : P.real {a | t < Y a} ≤ (1 - y ^ (-α) * ℓ y) ^ n := by
          have hfin : (∏ j ∈ Finset.range n, P {a | Δ j a < y}) ≠ ∞ :=
            (ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top P _).ne
          have h1 := ENNReal.toReal_mono hfin h_meas_prod
          rw [ENNReal.toReal_prod] at h1
          simp only [← measureReal_def, h_single, Finset.prod_const, Finset.card_range] at h1
          exact h1
        have h_01 : 0 ≤ 1 - y ^ (-α) * ℓ y := by
          rw [← h_single 0]; exact measureReal_nonneg
        have h_exp_bd : (1 - y ^ (-α) * ℓ y) ^ n ≤
            Real.exp (-((n : ℝ) * (y ^ (-α) * ℓ y))) := by
          have h1 : 1 - y ^ (-α) * ℓ y ≤ Real.exp (-(y ^ (-α) * ℓ y)) := by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(y ^ (-α) * ℓ y))
          calc (1 - y ^ (-α) * ℓ y) ^ n
              ≤ (Real.exp (-(y ^ (-α) * ℓ y))) ^ n := pow_le_pow_left₀ h_01 h1 n
            _ = Real.exp (-((n : ℝ) * (y ^ (-α) * ℓ y))) := by
                rw [← Real.exp_nat_mul]; ring_nf
        have h_pot_t := h_pot n hn₁ t ⟨ht1.le, htb⟩
        have h_ny_eq : (n : ℝ) * (y ^ (-α) * ℓ y) =
            ((n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n)) *
              t ^ (α / r) * (ℓ y / ℓ (renewalQuantile μ n)) := by
          have ht_nn : 0 ≤ t := zero_le_one.trans ht1.le
          have hy_pow : y ^ (-α) = renewalQuantile μ n ^ (-α) * t ^ (α / r) := by
            dsimp only [y]
            rw [Real.mul_rpow hbn_pos.le (Real.rpow_nonneg ht_nn _), ← Real.rpow_mul ht_nn]
            congr 2; ring
          rw [hy_pow]; field_simp [hℓ_pos.ne']
        have h_ny_ge : c * t ^ p ≤ (n : ℝ) * (y ^ (-α) * ℓ y) := by
          rw [h_ny_eq]
          have h1 : (1 / 2 : ℝ) * t ^ (α / r) * (C_pot * t ^ (-(α / 2 / r))) ≤
              ((n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n)) *
                t ^ (α / r) * (ℓ y / ℓ (renewalQuantile μ n)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hq_half.le
                (Real.rpow_nonneg (zero_le_one.trans ht1.le) _))
              h_pot_t (by positivity)
              (mul_nonneg (by linarith) (Real.rpow_nonneg (zero_le_one.trans ht1.le) _))
          have h_tp : (1 / 2 : ℝ) * t ^ (α / r) * (C_pot * t ^ (-(α / 2 / r))) = c * t ^ p := by
            dsimp only [c, p]
            have hpow : t ^ (α / r) * t ^ (-(α / 2 / r)) = t ^ (α / (2 * r)) := by
              rw [← Real.rpow_add (zero_lt_one.trans ht1)]; congr 1; ring
            calc (1 / 2 : ℝ) * t ^ (α / r) * (C_pot * t ^ (-(α / 2 / r)))
                = (1 / 2 * C_pot) * (t ^ (α / r) * t ^ (-(α / 2 / r))) := by ring
              _ = (1 / 2 * C_pot) * t ^ (α / (2 * r)) := by rw [hpow]
          exact h_tp ▸ h1
        have h_final_real : P.real {a | t < Y a} ≤ K * t ^ (-2 : ℝ) := by
          have hexp_le : Real.exp (-((n : ℝ) * (y ^ (-α) * ℓ y))) ≤ Real.exp (-c * t ^ p) := by
            rw [show -c * t ^ p = -(c * t ^ p) by ring]
            exact Real.exp_le_exp.mpr (neg_le_neg h_ny_ge)
          exact h_real_prod.trans (h_exp_bd.trans (hexp_le.trans
            (exp_neg_mul_rpow_le_inv_sq hc hp ht1.le)))
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal h_final_real
    have h_tail : ∫⁻ t in Set.Ioi (1 : ℝ), P {a | t < Y a} ≤ ENNReal.ofReal K := by
      have h_int_inv : ∫ t in Set.Ioi (1 : ℝ), K * t ^ (-2 : ℝ) = K := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
        norm_num
      have h_integrable : IntegrableOn (fun t : ℝ ↦ K * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul K
      calc ∫⁻ t in Set.Ioi (1 : ℝ), P {a | t < Y a}
          ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (K * t ^ (-2 : ℝ)) :=
            setLIntegral_mono' measurableSet_Ioi fun t ht ↦ h_tail_pt t ht
        _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ), K * t ^ (-2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal h_integrable
              (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦
                mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans ht.le) _))).symm
        _ = ENNReal.ofReal K := by rw [h_int_inv]
    have h_tot : ENNReal.ofReal (∫ ω, Y ω ∂P) ≤ ENNReal.ofReal (1 + K) := by
      rw [h_ofReal, h_layer, h_split, ENNReal.ofReal_add zero_le_one (by positivity)]
      exact add_le_add h_head h_tail
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_tot
  let C_fin : ℝ := (Finset.Icc 2 n₀).sup'
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn₁2.trans (le_max_left _ _)⟩⟩
    (fun n ↦ renewalQuantile μ n ^ r)
  refine ⟨max (1 + K) C_fin, fun n hn ↦ ?_⟩
  by_cases hn_ge : n₀ ≤ n
  · exact (h_ge_n₀ n hn_ge).trans (le_max_left _ _)
  · push Not at hn_ge
    have hb_pos : 0 < renewalQuantile μ n := hht.renewalQuantile_pos hn
    have h_inv_r : renewalQuantile μ n ^ r = (1 / renewalQuantile μ n) ^ (-r) := by
      rw [one_div, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le, neg_neg]
    have h_ae : (fun ω ↦ ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r)) ≤ᵐ[P]
        fun _ ↦ renewalQuantile μ n ^ r := (hM_nn n).mono fun ω hM ↦ by
      change ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ≤ renewalQuantile μ n ^ r
      rw [h_inv_r]
      exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hb_pos)
        (div_le_div_of_nonneg_right (by linarith) hb_pos.le) (neg_nonpos.mpr hr.le)
    have h_int : Integrable
        (fun ω ↦ ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r)) P :=
      (integrable_const (renewalQuantile μ n ^ r)).mono'
        ((((measurable_runningMax hΔ_meas n).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        ((hM_nn n).and h_ae |>.mono fun ω ⟨hM, hle⟩ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hb_pos.le) _)]
          exact hle)
    have h_lt_bd :
        ∫ ω, ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ∂P ≤
          renewalQuantile μ n ^ r := by
      calc ∫ ω, ((runningMax Δ n ω + 1) / renewalQuantile μ n) ^ (-r) ∂P
          ≤ ∫ _ : Ω, renewalQuantile μ n ^ r ∂P :=
            integral_mono_ae h_int (integrable_const _) h_ae
        _ = renewalQuantile μ n ^ r := by simp
    exact h_lt_bd.trans
      ((Finset.le_sup' (fun k ↦ renewalQuantile μ k ^ r)
        (Finset.mem_Icc.mpr ⟨hn, hn_ge.le⟩)).trans (le_max_right _ _))

/-- Conditional Fubini + Pittenger bound for independent `S ≥ 0` and `Y ≥ c > 0`. -/
private lemma indepFun_pittenger_inv_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S Y : Ω → ℝ} (hS_meas : Measurable S) (hY_meas : Measurable Y)
    (hSY : IndepFun S Y P) (hS_memLp : MemLp S 2 P) (hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (hμ_pos : 0 < ∫ ω, S ω ∂P) {c : ℝ} (hc : 0 < c) (hY_ge : ∀ᵐ ω ∂P, c ≤ Y ω) :
    ∫ ω, (S ω + Y ω) ^ (-2 : ℝ) ∂P ≤
      (variance S P / (variance S P + (∫ ω, S ω ∂P) ^ 2)) * (∫ ω, Y ω ^ (-2 : ℝ) ∂P) +
        (∫ ω, S ω ∂P) ^ (-2 : ℝ) := by
  let μS := P.map S; let μY := P.map Y
  let μ_n := ∫ ω, S ω ∂P; let σ2_n := variance S P
  let F : ℝ × ℝ → ℝ := fun sy ↦ (sy.1 + sy.2) ^ (-2 : ℝ)
  have hF_meas : Measurable F := (measurable_fst.add measurable_snd).pow_const (-2 : ℝ)
  have hSY_prod : P.map (fun ω ↦ (S ω, Y ω)) = μS.prod μY :=
    hSY.map_prod_eq_prod_map_map hS_meas.aemeasurable hY_meas.aemeasurable
  have h_inv_c : c ^ (-2 : ℝ) = (c⁻¹) ^ 2 := by
    rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, Real.rpow_two]
  have h_ae_sy : ∀ᵐ sy ∂(μS.prod μY), 0 ≤ sy.1 ∧ c ≤ sy.2 := by
    have h1 : ∀ᵐ s ∂μS, 0 ≤ s := (ae_map_iff hS_meas.aemeasurable measurableSet_Ici).mpr hS_nn
    have h2 : ∀ᵐ y ∂μY, c ≤ y := (ae_map_iff hY_meas.aemeasurable measurableSet_Ici).mpr hY_ge
    exact (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
      (h1.mono fun s hs ↦ h2.mono fun y hy ↦ ⟨hs, hy⟩)
  have hF_int : Integrable F (μS.prod μY) :=
    (integrable_const (c ^ (-2 : ℝ))).mono' hF_meas.aestronglyMeasurable
      (h_ae_sy.mono fun ⟨s, y⟩ ⟨hs, hy⟩ ↦ by
        have hsy : c ≤ s + y := by linarith
        have hsy_pos : 0 < s + y := lt_of_lt_of_le hc hsy
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hsy_pos.le _)]
        exact Real.rpow_le_rpow_of_nonpos hc hsy (by norm_num))
  have h_lhs_eq : ∫ ω, (S ω + Y ω) ^ (-2 : ℝ) ∂P = ∫ sy, F sy ∂(μS.prod μY) := by
    rw [← hSY_prod,
      integral_map (hS_meas.prodMk hY_meas).aemeasurable hF_meas.aestronglyMeasurable]
  rw [h_lhs_eq, integral_prod_symm F hF_int]
  have h_inner_bd (y : ℝ) (hy : c ≤ y) :
      (∫ s, F (s, y) ∂μS) ≤
        (σ2_n / (σ2_n + μ_n ^ 2)) * y ^ (-2 : ℝ) + μ_n ^ (-2 : ℝ) := by
    have h_map : ∫ s, F (s, y) ∂μS = ∫ ω, (S ω + y) ^ (-2 : ℝ) ∂P :=
      integral_map hS_meas.aemeasurable
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [h_map]
    exact pittenger_inv_sq_le hS_memLp hS_nn hμ_pos (lt_of_lt_of_le hc hy)
  have hY_int2 : Integrable (fun y : ℝ ↦ y ^ (-2 : ℝ)) μY := by
    have h_ae_y : ∀ᵐ y ∂μY, c ≤ y :=
      (ae_map_iff hY_meas.aemeasurable measurableSet_Ici).mpr hY_ge
    exact (integrable_const (c ^ (-2 : ℝ))).mono'
      (measurable_id.pow_const (-2 : ℝ)).aestronglyMeasurable
      (h_ae_y.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hc hy).le _)]
        exact Real.rpow_le_rpow_of_nonpos hc hy (by norm_num))
  have h_outer_ae : (fun y ↦ ∫ s, F (s, y) ∂μS) ≤ᵐ[μY]
      fun y ↦ (σ2_n / (σ2_n + μ_n ^ 2)) * y ^ (-2 : ℝ) + μ_n ^ (-2 : ℝ) :=
    ((ae_map_iff hY_meas.aemeasurable measurableSet_Ici).mpr hY_ge).mono h_inner_bd
  have h_rhs_int :
      Integrable (fun y ↦ (σ2_n / (σ2_n + μ_n ^ 2)) * y ^ (-2 : ℝ) + μ_n ^ (-2 : ℝ)) μY :=
    (hY_int2.const_mul _).add (integrable_const _)
  calc ∫ y, (∫ s, F (s, y) ∂μS) ∂μY
      ≤ ∫ y, ((σ2_n / (σ2_n + μ_n ^ 2)) * y ^ (-2 : ℝ) + μ_n ^ (-2 : ℝ)) ∂μY :=
        integral_mono_ae hF_int.integral_prod_right h_rhs_int h_outer_ae
    _ = (σ2_n / (σ2_n + μ_n ^ 2)) * (∫ y, y ^ (-2 : ℝ) ∂μY) + μ_n ^ (-2 : ℝ) := by
        rw [integral_add (hY_int2.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = (σ2_n / (σ2_n + μ_n ^ 2)) * (∫ ω, Y ω ^ (-2 : ℝ) ∂P) + μ_n ^ (-2 : ℝ) := by
        congr 2; exact integral_map hY_meas.aemeasurable
          (measurable_id.pow_const (-2 : ℝ)).aestronglyMeasurable

/-- Uniform inverse second-moment bound for the scaled renewal walk at `α = 1`: for `n ≥ n₀`
(where `b_n > 1` and `ℓ*(b_n) > 0`),
`sup_{n ≥ n₀} 𝔼[((T_n + 1) / b_n * (ℓ(b_n) / ℓ*(b_n)))^{-2}] < ∞`. -/
theorem lemma_technical_iii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) :
    ∃ n₀ ≥ 1, (∀ n ≥ n₀, 1 < renewalQuantile μ n ∧ 0 < ℓ (renewalQuantile μ n) ∧
        0 < logSlowVar ℓ (renewalQuantile μ n)) ∧
      ∃ C : ℝ, ∀ n ≥ n₀,
        ∫ ω, ((renewalWalk Δ n ω + 1) / renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ) ∂P ≤ C := by
  have := hindep.isProbabilityMeasure
  have := hht.isProbabilityMeasure
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic,
      measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  obtain ⟨n₁, hn₁2, hn₁⟩ := hht.exists_one_lt_renewalQuantile
  obtain ⟨C₁, hC₁⟩ := lemma_technical_i hindep hΔ_meas hlaw hht (r := 2) zero_lt_two
  obtain ⟨C_pot, hC_pot, h_pot⟩ :=
    hht.exists_potter_bound_renewalQuantile (δ := 1 / 2) (by norm_num)
  obtain ⟨C_int, hC_int, T₁, hT₁, h_int_le⟩ := hht.exists_integral_tailFactor_le
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have hq_lim := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
  have hrat_zero :
      Tendsto (fun n : ℕ ↦ ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))
      atTop (𝓝 0) := hht.tendsto_div_logSlowVar_zero.comp hb_top
  have hL := hht.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  have hL_inc : Tendsto (fun x : ℝ ↦ x * tailFactor μ 1 x) atTop atTop :=
    (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_one, mul_comm])
  have h_n_b2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (renewalQuantile μ n) ^ 2) atTop (𝓝 0) := by
    have hdom := hq_lim.mul ((tendsto_inv_atTop_zero.comp hL_inc).comp hb_top)
    rw [mul_zero] at hdom
    refine hdom.congr' ((eventually_ge_atTop n₁).mono fun n hn ↦ ?_)
    obtain ⟨hbn1, hℓ_pos, _⟩ := hn₁ n hn
    simp only [Function.comp_apply]
    rw [← hht.eq_tailFactor_of_one_le hbn1.le, Real.rpow_neg_one]
    field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne']
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hq_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hrat_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hb_top.eventually (eventually_ge_atTop T₁))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp (h_n_b2.eventually (gt_mem_nhds one_pos))
  let n₀ : ℕ := max n₁ (max (2 * n₁) (max N₁ (max N₂ (max N₃ (max N₄ 4)))))
  have hn₀_ge_n₁ : n₁ ≤ n₀ := le_max_left _ _
  let C_iii : ℝ := 64 * (1 + 3 * C_int) * (max 0 C₁ * (C_pot * (3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2) + 64
  have h_bound (n : ℕ) (hn : n₀ ≤ n) :
      ∫ ω, ((renewalWalk Δ n ω + 1) / renewalQuantile μ n *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ) ∂P ≤ C_iii := by
    have hn_n₁ : n₁ ≤ n := hn₀_ge_n₁.trans hn
    have hbn1 : 1 < renewalQuantile μ n := (hn₁ n hn_n₁).1
    have hℓ_pos : 0 < ℓ (renewalQuantile μ n) := (hn₁ n hn_n₁).2.1
    have hls_pos : 0 < logSlowVar ℓ (renewalQuantile μ n) := (hn₁ n hn_n₁).2.2
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    have h_two_n₁ : 2 * n₁ ≤ n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h_N1 : N₁ ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
    have h_N2 : N₂ ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
    have h_N3 : N₃ ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hn
    have h_N4 : N₄ ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))).trans hn
    have hn4 : 4 ≤ n :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))).trans hn
    let m : ℕ := n / 2
    let k : ℕ := n - m
    have hm_pos : 1 ≤ m := by omega
    have hk_pos : 1 ≤ k := by omega
    have hk_ge_n₁ : n₁ ≤ k := by omega
    have hk_ge_2 : 2 ≤ k := hn₁2.trans hk_ge_n₁
    have hk_le_n : k ≤ n := Nat.sub_le _ _
    have hm_le_n : m ≤ n := Nat.div_le_self _ _
    have hk_half : (n : ℝ) / 3 ≤ (k : ℝ) := by
      have h1 : n ≤ 3 * k := by omega
      have h1r : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hq_ball :
        dist ((n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n)) 1 < 1 / 2 :=
      hN₁ n h_N1
    rw [Real.dist_eq, abs_lt] at hq_ball
    have hq_lo : 1 / 2 < (n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n) := by
      linarith [hq_ball.1]
    have hq_hi : (n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n) < 3 / 2 := by
      linarith [hq_ball.2]
    have hrat_lt :
        ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n) < 1 / 4 := hN₂ n h_N2
    have hbn_T₁ : T₁ ≤ renewalQuantile μ n := hN₃ n h_N3
    have h_nb2_lt : (n : ℝ) / (renewalQuantile μ n) ^ 2 < 1 := hN₄ n h_N4
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m,
      (if Δ j ω ≤ renewalQuantile μ n then Δ j ω else 0) / renewalQuantile μ n
    let Ico_mn : Finset ℕ := Finset.Ico m n
    have hIco_ne : Ico_mn.Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let Mstar : Ω → ℝ := fun ω ↦ Ico_mn.sup' hIco_ne (fun j ↦ Δ j ω)
    let Y : Ω → ℝ := fun ω ↦ (Mstar ω + 1) / renewalQuantile μ n
    have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦
      (Measurable.ite ((hΔ_meas j) measurableSet_Iic) (hΔ_meas j) measurable_const).div_const _
    have hMstar_meas : Measurable Mstar := by
      have h_eq : Mstar = Ico_mn.sup' hIco_ne Δ := by
        ext ω; exact (Finset.sup'_apply hIco_ne Δ ω).symm
      exact h_eq ▸ Finset.measurable_sup' hIco_ne (fun j _ ↦ hΔ_meas j)
    have hY_meas : Measurable Y := (hMstar_meas.add_const 1).div_const _
    have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := by
      have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range m))).mpr fun j _ ↦ hΔ_nn j
      exact hall.mono fun ω hω ↦ Finset.sum_nonneg fun j hj ↦ div_nonneg (by
        split_ifs
        · exact hω j hj
        · exact le_rfl) hbn_pos.le
    have hMstar_nn : ∀ᵐ ω ∂P, 0 ≤ Mstar ω := by
      have hall := (ae_ball_iff (Finset.countable_toSet Ico_mn)).mpr fun j _ ↦ hΔ_nn j
      exact hall.mono fun ω hω ↦ (hω m (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).trans
        (Finset.le_sup' (Δ · ω) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have hY_pos : ∀ᵐ ω ∂P, 1 / renewalQuantile μ n ≤ Y ω := hMstar_nn.mono fun ω hM ↦
      div_le_div_of_nonneg_right (by linarith) hbn_pos.le
    have hS_memLp : MemLp S 2 P := by
      refine MemLp.of_bound hS_meas.aestronglyMeasurable m (hS_nn.mono fun ω h0 ↦ ?_)
      rw [Real.norm_of_nonneg h0]
      calc S ω ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [div_le_one hbn_pos]; split_ifs with hle
            · exact hle
            · exact hbn_pos.le
        _ = m := by simp
    have hS_indep_Y : IndepFun S Y P := by
      have hdisj : Disjoint (Finset.range m) Ico_mn :=
        Finset.disjoint_iff_ne.mpr fun a ha b hb _ ↦ by
        rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega
      have h_tup := iIndepFun.indepFun_finset (Finset.range m) Ico_mn hdisj hindep hΔ_meas
      let fS : (Finset.range m → ℝ) → ℝ := fun v ↦
        ∑ j : Finset.range m, (if v j ≤ renewalQuantile μ n then v j else 0) / renewalQuantile μ n
      have h_univ_ne : (Finset.univ : Finset Ico_mn).Nonempty :=
        ⟨⟨m, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, Finset.mem_univ _⟩
      let fY : (Ico_mn → ℝ) → ℝ := fun v ↦
        ((Finset.univ : Finset Ico_mn).sup' h_univ_ne v + 1) / renewalQuantile μ n
      have hfS : Measurable fS := Finset.measurable_sum _ fun j _ ↦
        (Measurable.ite ((measurable_pi_apply j) measurableSet_Iic) (measurable_pi_apply j)
          measurable_const).div_const _
      have hfY : Measurable fY := by
        have h_sup_eq : (fun v : Ico_mn → ℝ ↦ (Finset.univ : Finset Ico_mn).sup' h_univ_ne v) =
            (Finset.univ : Finset Ico_mn).sup' h_univ_ne (fun j v ↦ v j) := by
          ext v; exact (Finset.sup'_apply h_univ_ne (fun j (w : Ico_mn → ℝ) ↦ w j) v).symm
        have h_sup_meas : Measurable (fun v : Ico_mn → ℝ ↦
            (Finset.univ : Finset Ico_mn).sup' h_univ_ne v) :=
          h_sup_eq ▸ Finset.measurable_sup' h_univ_ne fun j _ ↦ measurable_pi_apply j
        exact (h_sup_meas.add_const 1).div_const _
      have h1 := h_tup.comp hfS hfY
      have h_eq1 : fS ∘ (fun ω (j : Finset.range m) ↦ Δ j ω) = S := by
        ext ω; dsimp only [Function.comp_apply, fS, S]
        rw [← Finset.sum_attach (Finset.range m) (fun j ↦
          (if Δ j ω ≤ renewalQuantile μ n then Δ j ω else 0) / renewalQuantile μ n)]
        rfl
      have h_eq2 : fY ∘ (fun ω (j : Ico_mn) ↦ Δ j ω) = Y := by
        ext ω; dsimp only [Function.comp_apply, fY, Y, Mstar]
        congr 2
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (Δ · ω) j.2)
          (Finset.sup'_le _ _ fun j hj ↦
            Finset.le_sup' (fun i : Ico_mn ↦ Δ i ω) (Finset.mem_univ ⟨j, hj⟩))
      rwa [h_eq1, h_eq2] at h1
    let u_n : ℝ := logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)
    have hu_pos : 0 < u_n := div_pos hls_pos hℓ_pos
    let μ_n : ℝ := ∫ ω, S ω ∂P
    let σ2_n : ℝ := variance S P
    have hμ_ge : (1 / 8) * u_n ≤ μ_n := by
      have h_single (j : ℕ) :
          ∫ ω, (if Δ j ω ≤ renewalQuantile μ n then Δ j ω else 0) / renewalQuantile μ n ∂P =
            ((∫ x in (0 : ℝ)..1, μ.real {y | x < y}) + logSlowVar ℓ (renewalQuantile μ n) -
              renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y}) /
              renewalQuantile μ n := by
        rw [integral_div]
        have hht_j : HasHeavyTail (P.map (Δ j)) 1 ℓ := (hlaw j).map_eq.symm ▸ hht
        rw [hht_j.integral_mul_indicator_le (hΔ_meas j) hbn1.le]
        have hset_eq (x : ℝ) : P.real {ω | x < Δ j ω} = μ.real {y | x < y} := by
          have hpre : {ω | x < Δ j ω} = Δ j ⁻¹' Set.Ioi x := rfl
          rw [hpre, ← map_measureReal_apply (hΔ_meas j) measurableSet_Ioi, (hlaw j).map_eq]; rfl
        simp_rw [hset_eq]
      have h_int_sum : μ_n = (m : ℝ) *
          (((∫ x in (0 : ℝ)..1, μ.real {y | x < y}) + logSlowVar ℓ (renewalQuantile μ n) -
            renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y}) /
            renewalQuantile μ n) := by
        dsimp only [μ_n, S]
        rw [integral_finsetSum _ fun j _ ↦ by
          refine (integrable_const (1 : ℝ)).mono' ?_ ?_
          · exact ((Measurable.ite ((hΔ_meas j) measurableSet_Iic) (hΔ_meas j)
              measurable_const).div_const _).aestronglyMeasurable
          · exact (hΔ_nn j).mono fun ω hω ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (ite_nonneg hω le_rfl) hbn_pos.le),
                div_le_one hbn_pos]
              split_ifs with hle
              · exact hle
              · exact hbn_pos.le]
        simp_rw [h_single, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h_head_nn : 0 ≤ ∫ x in (0 : ℝ)..1, μ.real {y | x < y} :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ measureReal_nonneg
      have h_tail_le : renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y} ≤
          ℓ (renewalQuantile μ n) := by
        have h1 : μ.real {y | renewalQuantile μ n < y} ≤
            renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n) :=
          (measureReal_mono Set.Ioi_subset_Ici_self).trans_eq (hht.measureReal_Ici hbn1.le)
        rw [Real.rpow_neg_one] at h1
        calc renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y}
            ≤ renewalQuantile μ n * ((renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n)) :=
              mul_le_mul_of_nonneg_left h1 hbn_pos.le
          _ = ℓ (renewalQuantile μ n) := by field_simp [hbn_pos.ne']
      have h_num_ge : (3 / 4 : ℝ) * logSlowVar ℓ (renewalQuantile μ n) ≤
          (∫ x in (0 : ℝ)..1, μ.real {y | x < y}) + logSlowVar ℓ (renewalQuantile μ n) -
            renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y} := by
        have h_ℓ_lt : ℓ (renewalQuantile μ n) < (1 / 4 : ℝ) * logSlowVar ℓ (renewalQuantile μ n) :=
          (div_lt_iff₀ hls_pos).mp hrat_lt
        linarith
      have hm_div_ge : (1 / 3 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
        have : n ≤ 3 * m := by omega
        have : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hq_lo_inv :
          (1 / 2 : ℝ) ≤ (n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n) := by
        simpa [Real.rpow_neg_one] using hq_lo.le
      rw [h_int_sum]
      calc (1 / 8 : ℝ) * u_n
          = ((1 / 3 : ℝ) * (1 / 2 : ℝ)) * ((3 / 4 : ℝ) * u_n) := by ring
        _ ≤ (((m : ℝ) / (n : ℝ)) *
              ((n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n))) *
              ((3 / 4 : ℝ) * u_n) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hm_div_ge hq_lo_inv (by norm_num) (by positivity))
              (by positivity)
        _ = (m : ℝ) * (((3 / 4 : ℝ) * logSlowVar ℓ (renewalQuantile μ n)) /
              renewalQuantile μ n) := by
            dsimp only [u_n]; field_simp [(by positivity : (0 : ℝ) < n), hbn_pos.ne', hℓ_pos.ne']
        _ ≤ (m : ℝ) * (((∫ x in (0 : ℝ)..1, μ.real {y | x < y}) +
              logSlowVar ℓ (renewalQuantile μ n) -
              renewalQuantile μ n * μ.real {y | renewalQuantile μ n < y}) /
              renewalQuantile μ n) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_num_ge hbn_pos.le)
              (Nat.cast_nonneg m)
    have hμ_pos : 0 < μ_n := lt_of_lt_of_le (by positivity) hμ_ge
    have hσ_le : σ2_n ≤ 1 + 3 * C_int := by
      let X (j : ℕ) (ω : Ω) : ℝ :=
        (if Δ j ω ≤ renewalQuantile μ n then Δ j ω else 0) / renewalQuantile μ n
      have hX_indep : iIndepFun X P :=
        hindep.comp (fun _ x ↦ (if x ≤ renewalQuantile μ n then x else 0) / renewalQuantile μ n)
          (fun _ ↦ (Measurable.ite measurableSet_Iic measurable_id measurable_const).div_const _)
      have hX_memLp (j : ℕ) : MemLp (X j) 2 P :=
        MemLp.of_bound
          (((Measurable.ite ((hΔ_meas j) measurableSet_Iic) (hΔ_meas j)
            measurable_const).div_const _).aestronglyMeasurable) 1
          ((hΔ_nn j).mono fun ω hω ↦ by
            dsimp only [X]
            rw [Real.norm_of_nonneg (div_nonneg (ite_nonneg hω le_rfl) hbn_pos.le),
              div_le_one hbn_pos]
            split_ifs with hle
            · exact hle
            · exact hbn_pos.le)
      have h_var_sum : σ2_n = ∑ j ∈ Finset.range m, variance (X j) P := by
        dsimp only [σ2_n, S]
        simpa only [Finset.sum_fn] using IndepFun.variance_sum (fun j _ ↦ hX_memLp j)
          (fun _ _ _ _ hij ↦ hX_indep.indepFun hij)
      have h_each (j : ℕ) : variance (X j) P ≤
          (1 + 2 * C_int * (renewalQuantile μ n * ℓ (renewalQuantile μ n))) /
            (renewalQuantile μ n) ^ 2 := by
        have h1 : variance (X j) P ≤ ∫ ω, X j ω ^ 2 ∂P := by
          rw [variance_eq_sub (hX_memLp j)]
          change ∫ ω, X j ω ^ 2 ∂P - (∫ ω, X j ω ∂P) ^ 2 ≤ _
          linarith [sq_nonneg (∫ ω, X j ω ∂P)]
        have h_sq_eq : ∫ ω, X j ω ^ 2 ∂P =
            (∫ ω, (if Δ j ω ≤ renewalQuantile μ n then Δ j ω else 0) ^ 2 ∂P) /
              (renewalQuantile μ n) ^ 2 := by
          dsimp only [X]; simp_rw [div_pow]; exact integral_div _ _
        have hht_j : HasHeavyTail (P.map (Δ j)) 1 ℓ := (hlaw j).map_eq.symm ▸ hht
        have h2 := hht_j.integral_sq_indicator_le (hΔ_meas j) hbn1.le
        have h3 := h_int_le (renewalQuantile μ n) hbn_T₁
        exact h1.trans (h_sq_eq ▸ div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
      have hm_le_n_r : (m : ℝ) ≤ n := by exact_mod_cast hm_le_n
      have hsum_le : σ2_n ≤
          (n : ℝ) / (renewalQuantile μ n) ^ 2 +
            2 * C_int * ((n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n)) := by
        rw [h_var_sum]
        calc ∑ j ∈ Finset.range m, variance (X j) P
            ≤ ∑ _j ∈ Finset.range m,
                ((1 + 2 * C_int * (renewalQuantile μ n * ℓ (renewalQuantile μ n))) /
                  (renewalQuantile μ n) ^ 2) := Finset.sum_le_sum fun j _ ↦ h_each j
          _ = (m : ℝ) * ((1 + 2 * C_int * (renewalQuantile μ n * ℓ (renewalQuantile μ n))) /
                (renewalQuantile μ n) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((1 + 2 * C_int * (renewalQuantile μ n * ℓ (renewalQuantile μ n))) /
                (renewalQuantile μ n) ^ 2) :=
              mul_le_mul_of_nonneg_right hm_le_n_r (by positivity)
          _ = (n : ℝ) / (renewalQuantile μ n) ^ 2 +
                2 * C_int * ((n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n)) := by
              field_simp [hbn_pos.ne']
      have hq_hi' : (n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n) < 3 / 2 := by
        simpa [Real.rpow_neg_one] using hq_hi
      nlinarith [hC_int]
    have hall_n := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j
    have hT_nn_n : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ n ω := hall_n.mono fun ω hω ↦ by
      rw [renewalWalk_def]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
    have h_split_ae : (fun ω ↦ ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-2 : ℝ)) ≤ᵐ[P]
        fun ω ↦ (S ω + Y ω) ^ (-2 : ℝ) := by
      exact (hall_n.and (hS_nn.and hY_pos)).mono fun ω ⟨hω, hS0, hYp⟩ ↦ by
        have hm_sub : Finset.range m ⊆ Finset.range n := Finset.range_mono hm_le_n
        have h_sum1 : S ω ≤ (∑ j ∈ Finset.range m, Δ j ω) / renewalQuantile μ n := by
          dsimp only [S]; rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_) hbn_pos.le
          split_ifs
          · exact le_rfl
          · exact hω j (hm_sub hj)
        have h_sum2 : Mstar ω ≤ ∑ j ∈ Ico_mn, Δ j ω := by
          dsimp only [Mstar]; refine Finset.sup'_le _ _ fun j hj ↦ ?_
          exact Finset.single_le_sum
            (fun i hi ↦ hω i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)) hj
        have h_walk_eq : renewalWalk Δ n ω =
            (∑ j ∈ Finset.range m, Δ j ω) + ∑ j ∈ Ico_mn, Δ j ω := by
          change ∑ j ∈ Finset.range n, Δ j ω = _
          exact (Finset.sum_range_add_sum_Ico (fun j ↦ Δ j ω) hm_le_n).symm
        have h_le : S ω + Y ω ≤ (renewalWalk Δ n ω + 1) / renewalQuantile μ n := by
          dsimp only [Y]; rw [h_walk_eq, add_div, add_div, add_div]
          have h2_div := div_le_div_of_nonneg_right h_sum2 hbn_pos.le
          linarith [h_sum1, h2_div]
        have hSY_pos : 0 < S ω + Y ω :=
          add_pos_of_nonneg_of_pos hS0 (lt_of_lt_of_le (one_div_pos.mpr hbn_pos) hYp)
        exact Real.rpow_le_rpow_of_nonpos hSY_pos h_le (by norm_num)
    have h_Y_mom : ∫ ω, Y ω ^ (-2 : ℝ) ∂P ≤
        max 0 C₁ * (C_pot * (3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have hid := identDistrib_finset_sup'_runningMax hindep hΔ_meas hlaw hIco_ne
      have hcard_Ico : Ico_mn.card = k := by simp [Ico_mn, k, Nat.card_Ico]
      have hbk1 : 1 < renewalQuantile μ k := (hn₁ k hk_ge_n₁).1
      have hbk_pos : 0 < renewalQuantile μ k := zero_lt_one.trans hbk1
      have hid_Y : IdentDistrib Y
          (fun ω ↦ (renewalQuantile μ n / renewalQuantile μ k)⁻¹ *
            ((runningMax Δ k ω + 1) / renewalQuantile μ k)) P P := by
        have h1 : IdentDistrib Mstar (runningMax Δ k) P P := by simpa [Mstar, hcard_Ico] using hid
        have h2 :=
          h1.comp ((measurable_id.add_const (1 : ℝ)).div_const (renewalQuantile μ n))
        refine ⟨h2.aemeasurable_fst, h2.aemeasurable_snd.congr ?_, h2.map_eq.trans ?_⟩
        · exact ae_of_all _ fun ω ↦ by
            simp only [Function.comp_apply, id_eq]; field_simp [hbk_pos.ne', hbn_pos.ne']
        · congr 1; ext ω
          simp only [Function.comp_apply, id_eq]; field_simp [hbk_pos.ne', hbn_pos.ne']
      have hM_nn_k : ∀ᵐ ω ∂P, 0 ≤ runningMax Δ k ω := by
        have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hΔ_nn j
        exact hall.mono fun ω hω ↦ by
          rw [runningMax_of_pos Δ hk_pos ω]
          exact (hω 0 (Finset.mem_range.mpr hk_pos)).trans
            (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr hk_pos))
      have h_int_eq : ∫ ω, Y ω ^ (-2 : ℝ) ∂P =
          (renewalQuantile μ n / renewalQuantile μ k) ^ 2 *
            ∫ ω, ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-2 : ℝ) ∂P := by
        have hid_pow := (hid_Y.comp (measurable_id.pow_const (-2 : ℝ))).integral_eq
        simp only [Function.comp_apply, id_eq] at hid_pow
        rw [hid_pow]
        have heq : (fun ω ↦ ((renewalQuantile μ n / renewalQuantile μ k)⁻¹ *
              ((runningMax Δ k ω + 1) / renewalQuantile μ k)) ^ (-2 : ℝ)) =ᵐ[P]
            fun ω ↦ (renewalQuantile μ n / renewalQuantile μ k) ^ 2 *
              ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-2 : ℝ) :=
          hM_nn_k.mono fun ω hM ↦ by
            change ((renewalQuantile μ n / renewalQuantile μ k)⁻¹ *
              ((runningMax Δ k ω + 1) / renewalQuantile μ k)) ^ (-2 : ℝ) =
              (renewalQuantile μ n / renewalQuantile μ k) ^ 2 *
                ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-2 : ℝ)
            rw [Real.mul_rpow (inv_nonneg.mpr (div_nonneg hbn_pos.le hbk_pos.le))
              (div_nonneg (by linarith) hbk_pos.le),
              Real.rpow_neg (inv_nonneg.mpr (div_nonneg hbn_pos.le hbk_pos.le)),
              Real.inv_rpow (div_nonneg hbn_pos.le hbk_pos.le), inv_inv, Real.rpow_two]
        rw [integral_congr_ae heq, integral_const_mul]
      have h_pot_bk : renewalQuantile μ n / renewalQuantile μ k ≤
          C_pot * (3 : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 := h_pot k n hk_ge_2 hk_le_n
        rw [show (1 / 1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] at h1
        have h_nk_le : (n : ℝ) / (k : ℝ) ≤ 3 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]; linarith
        have h_rpow_le : ((n : ℝ) / (k : ℝ)) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h_nk_le (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h_rpow_le hC_pot.le)
      have h_sq_bk : (renewalQuantile μ n / renewalQuantile μ k) ^ 2 ≤
          (C_pot * (3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hbn_pos.le hbk_pos.le) h_pot_bk 2
      have h_mom_k := (hC₁ k hk_ge_2).trans (le_max_right 0 C₁)
      have h_mom_nn : 0 ≤ ∫ ω, ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-2 : ℝ) ∂P :=
        integral_nonneg_of_ae (hM_nn_k.mono fun _ hM ↦
          Real.rpow_nonneg (div_nonneg (by linarith) hbk_pos.le) _)
      rw [h_int_eq]
      exact (mul_le_mul h_sq_bk h_mom_k h_mom_nn (by positivity)).trans_eq (mul_comm _ _)
    have h_fubini : ∫ ω, (S ω + Y ω) ^ (-2 : ℝ) ∂P ≤
        (σ2_n / (σ2_n + μ_n ^ 2)) * (∫ ω, Y ω ^ (-2 : ℝ) ∂P) + μ_n ^ (-2 : ℝ) :=
      indepFun_pittenger_inv_sq_le hS_meas hY_meas hS_indep_Y hS_memLp hS_nn hμ_pos
        (one_div_pos.mpr hbn_pos) hY_pos
    have h_inv2 : renewalQuantile μ n ^ 2 = (1 / renewalQuantile μ n) ^ (-2 : ℝ) := by
      rw [one_div, Real.rpow_neg (inv_nonneg.mpr hbn_pos.le),
        Real.inv_rpow hbn_pos.le, inv_inv, Real.rpow_two]
    have h_walk_int : Integrable
        (fun ω ↦ ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-2 : ℝ)) P :=
      (integrable_const (renewalQuantile μ n ^ 2)).mono'
        ((((measurable_renewalWalk hΔ_meas n).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        (hT_nn_n.mono fun ω hT ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hbn_pos.le) _),
            h_inv2]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbn_pos)
            (div_le_div_of_nonneg_right (by linarith) hbn_pos.le) (by norm_num))
    have h_SY_int : Integrable (fun ω ↦ (S ω + Y ω) ^ (-2 : ℝ)) P :=
      (integrable_const (renewalQuantile μ n ^ 2)).mono'
        ((hS_meas.add hY_meas).pow_const (-2 : ℝ)).aestronglyMeasurable
        ((hS_nn.and hY_pos).mono fun ω ⟨hS0, hYp⟩ ↦ by
          have h1 : 1 / renewalQuantile μ n ≤ S ω + Y ω := by linarith
          have hpos : 0 < S ω + Y ω := lt_of_lt_of_le (one_div_pos.mpr hbn_pos) h1
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), h_inv2]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbn_pos) h1 (by norm_num))
    have h_scale_eq :
        ∫ ω, ((renewalWalk Δ n ω + 1) / renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ) ∂P =
        u_n ^ 2 * ∫ ω, ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-2 : ℝ) ∂P := by
      have heq : (fun ω ↦ ((renewalWalk Δ n ω + 1) / renewalQuantile μ n *
            (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ)) =ᵐ[P]
          fun ω ↦ u_n ^ 2 * ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-2 : ℝ) :=
        hT_nn_n.mono fun ω hT ↦ by
          change (((renewalWalk Δ n ω + 1) / renewalQuantile μ n) *
              (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ) =
            u_n ^ 2 * ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-2 : ℝ)
          rw [Real.mul_rpow (div_nonneg (by linarith) hbn_pos.le)
            (div_nonneg hℓ_pos.le hls_pos.le),
            Real.rpow_neg (div_nonneg hℓ_pos.le hls_pos.le),
            ← Real.inv_rpow (div_nonneg hℓ_pos.le hls_pos.le), inv_div, Real.rpow_two, mul_comm]
      rw [integral_congr_ae heq, integral_const_mul]
    have h_u2_mu2 : u_n ^ 2 / μ_n ^ 2 ≤ 64 := by
      have h1 : u_n ≤ 8 * μ_n := by linarith
      have h2 : u_n ^ 2 ≤ 64 * μ_n ^ 2 := by nlinarith [hu_pos, hμ_pos]
      exact (div_le_iff₀ (sq_pos_of_pos hμ_pos)).mpr h2
    have h_coeff : u_n ^ 2 * (σ2_n / (σ2_n + μ_n ^ 2)) ≤ 64 * (1 + 3 * C_int) := by
      have hσ_nn : 0 ≤ σ2_n := variance_nonneg _ _
      calc u_n ^ 2 * (σ2_n / (σ2_n + μ_n ^ 2))
          ≤ u_n ^ 2 * (σ2_n / μ_n ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hσ_nn (sq_pos_of_pos hμ_pos) (by linarith))
              (sq_nonneg u_n)
        _ = (u_n ^ 2 / μ_n ^ 2) * σ2_n := by ring
        _ ≤ 64 * (1 + 3 * C_int) := mul_le_mul h_u2_mu2 hσ_le hσ_nn (by norm_num)
    have h_u2_inv : u_n ^ 2 * μ_n ^ (-2 : ℝ) ≤ 64 := by
      rw [Real.rpow_neg hμ_pos.le, Real.rpow_two, ← div_eq_mul_inv]; exact h_u2_mu2
    rw [h_scale_eq]
    have h_step1 := (integral_mono_ae h_walk_int h_SY_int h_split_ae).trans h_fubini
    have h_step2 := mul_le_mul_of_nonneg_left h_step1 (sq_nonneg u_n)
    rw [mul_add, ← mul_assoc] at h_step2
    have hY_nn_int : 0 ≤ ∫ ω, Y ω ^ (-2 : ℝ) ∂P :=
      integral_nonneg_of_ae (hY_pos.mono fun _ hYp ↦
        Real.rpow_nonneg (lt_of_lt_of_le (one_div_pos.mpr hbn_pos) hYp).le _)
    exact h_step2.trans (add_le_add (mul_le_mul h_coeff h_Y_mom hY_nn_int (by positivity)) h_u2_inv)
  refine ⟨n₀, by omega, fun n hn ↦ hn₁ n (hn₀_ge_n₁.trans hn), C_iii, h_bound⟩

/-- Unconditional quantile boundary at `n = 1`: for every heavy-tailed distribution under the
quantile convention `b_n = F⁻¹(1 - 1/n)`, one has `b_1 = F⁻¹(0) = 0`, so `(M_1 + 1)/b_1` is
undefined at `n = 1`. -/
theorem hasHeavyTail_renewalQuantile_one_eq_zero {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : renewalQuantile μ 1 = 0 := by
  have := h.isProbabilityMeasure
  rw [renewalQuantile_def]
  exact (ProbabilityTheory.isCdf_cdf μ).genInvCdf_of_nonpos (by simp)

/-- Boundary witness at `n = 1` for Pareto(`1`) on `[1, ∞)` (`ℓ ≡ 1`): the lower quantile is
`b_1 = 0`, and every solution `b` of `1 - F(b) = 1` (`1 / (1 - F(b_1)) = 1`) satisfies `b ≤ 1`,
with `ℓ*(b) = 0` whenever `1 ≤ b` (`b = 1`). -/
theorem pareto_one_logSlowVar_quantile_one_eq_zero :
    renewalQuantile (paretoMeasure 1 1) 1 = 0 ∧
      ∀ b : ℝ, 1 - ProbabilityTheory.cdf (paretoMeasure 1 1) b = 1 →
        b ≤ 1 ∧ (1 ≤ b → logSlowVar (fun _ ↦ 1) b = 0) := by
  have hb1 : renewalQuantile (paretoMeasure 1 1) 1 = 0 := by
    have hcdf := ProbabilityTheory.isCdf_cdf (paretoMeasure 1 1)
    exact hcdf.genInvCdf_of_nonpos (by simp)
  refine ⟨hb1, fun b hb ↦ ?_⟩
  have hle1 : b ≤ 1 := by
    by_contra hgt; push Not at hgt
    rw [TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos b,
      ite_eq_right_iff.mpr fun hlt ↦ absurd (hgt.trans hlt) (lt_irrefl _), Real.rpow_one] at hb
    have hb_inv : 1 / b = 1 := by linarith
    have hb_eq : 1 = b := (div_eq_one_iff_eq (zero_lt_one.trans hgt).ne').mp hb_inv
    linarith
  refine ⟨hle1, fun hge1 ↦ ?_⟩
  have hb_eq : b = 1 := le_antisymm hle1 hge1
  simp [hb_eq, logSlowVar_def]

end InverseMoments

end Papers.arxiv_2409_09498

end
