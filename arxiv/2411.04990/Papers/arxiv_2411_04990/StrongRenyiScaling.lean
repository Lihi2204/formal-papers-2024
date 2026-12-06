module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.StrongRenyi

import PaperLib.Geometry.Sphere.ZonalIntegral

/-!
# General-Dimension Scaling of Expected Strong Rényi Center Counts

General-dimension $\Theta(\delta^{-(d-1)})$ scaling bound for the expected number of strong
Rényi parking centers under i.i.d. uniform spherical draws (Appendix D.4) from Karagodin,
Polyanskiy, and Rigollet (`arXiv:2411.04990v1`).

## Main declarations

- `Papers.«arxiv-2411.04990».lintegral_strongRenyiCount_uniform_scaling`: for
  $2 \le \dim_{\mathbb{R}} E$ and $\delta \in (0, \pi / 2]$, the expected strong Rényi center
  count is bounded above and below by positive $d$-dependent multiples of $\delta^{-(d-1)}$.

## Source correspondence

Corresponds to Appendix D.4 (line 1817) of `main_arxiv.tex`.
-/

public section

namespace Papers.arxiv_2411_04990

open MeasureTheory Metric ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

section StrongRenyiScaling

private lemma sphericalCapMeasure_scaling_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ b_lo > 0, ∃ b_hi > 0, b_lo ≤ b_hi ∧ ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (Real.pi / 2) →
      b_lo * δ ^ d ≤ Metric.sphericalCapMeasure d (Real.cos δ) ∧
        Metric.sphericalCapMeasure d (Real.cos δ) ≤ b_hi * δ ^ d := by
  let a_lo : ℝ := (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
    (1 / 2) * (2 / Real.pi) ^ d
  let a_hi : ℝ := Real.sqrt 2 / Real.sqrt (2 * Real.pi * d)
  have hd_gt_one : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans hd_gt_one
  have h1sub_pos : 0 < 1 - 1 / (d : ℝ) := sub_pos.mpr ((div_lt_one hd_pos).mpr hd_gt_one)
  have ha_lo_pos : 0 < a_lo := by
    dsimp [a_lo]
    positivity
  have ha_hi_pos : 0 < a_hi := by
    dsimp [a_hi]
    positivity
  have hcase_pi_div_four : ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (Real.pi / 4) →
      a_lo * δ ^ d ≤ Metric.sphericalCapMeasure d (Real.cos δ) ∧
        Metric.sphericalCapMeasure d (Real.cos δ) ≤ a_hi * δ ^ d := by
    intro δ hδ
    have hδ_lt_pi2 : δ < Real.pi / 2 := hδ.2.trans_lt (by linarith [Real.pi_pos])
    have ht_lt_one : Real.cos δ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hδ.1.le, by linarith [Real.pi_pos, hδ.2]⟩ hδ.1
    have ht_ge_sqrt2 : Real.sqrt 2 / 2 ≤ Real.cos δ := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ.1.le (by linarith [Real.pi_pos]) hδ.2
    have ht_pos : 0 < Real.cos δ := lt_of_lt_of_le (by positivity) ht_ge_sqrt2
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1
      (hδ_lt_pi2.trans (by linarith [Real.pi_pos]))
    have hsin_lb : 2 / Real.pi * δ ≤ Real.sin δ := Real.mul_le_sin hδ.1.le hδ_lt_pi2.le
    have hsin_ub : Real.sin δ ≤ δ := Real.sin_le hδ.1.le
    have hpow_eq : (1 - Real.cos δ ^ 2) ^ ((d : ℝ) / 2) = Real.sin δ ^ d := by
      rw [show (1 - Real.cos δ ^ 2 : ℝ) = Real.sin δ ^ 2 by linarith [Real.sin_sq_add_cos_sq δ],
        ← Real.rpow_natCast (Real.sin δ) 2, ← Real.rpow_mul hsin_pos.le]
      push_cast
      rw [mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast]
    obtain ⟨hlo_raw, hhi_raw⟩ :=
      Metric.sphericalCapMeasure_bounds (by omega : 1 ≤ d) ⟨ht_pos, ht_lt_one⟩
    rw [hpow_eq] at hlo_raw hhi_raw
    have ht_sq_ge : (1 / 2 : ℝ) ≤ Real.cos δ ^ 2 := by
      have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos δ ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_ge_sqrt2 2
      linarith
    have hfac_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (((d : ℝ) + 2) * Real.cos δ ^ 2) := by
      have hden_ge : (2 : ℝ) ≤ ((d : ℝ) + 2) * Real.cos δ ^ 2 := by
        have hd2 : (4 : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ d + 2)
        nlinarith
      have hinv_le : 1 / (((d : ℝ) + 2) * Real.cos δ ^ 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hden_ge
      linarith
    have hsin_pow_lb : (2 / Real.pi) ^ d * δ ^ d ≤ Real.sin δ ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hδ.1.le)
        hsin_lb d
    have hsin_pow_ub : Real.sin δ ^ d ≤ δ ^ d := pow_le_pow_left₀ hsin_pos.le hsin_ub d
    have hdiv_ge : Real.sin δ ^ d ≤ Real.sin δ ^ d / Real.cos δ :=
      le_div_self (pow_nonneg hsin_pos.le d) ht_pos ht_lt_one.le
    have hc_pos : 0 < Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d) := by positivity
    have hlo_step : a_lo * δ ^ d ≤ Metric.sphericalCapMeasure d (Real.cos δ) := by
      have h1' : (2 / Real.pi) ^ d * δ ^ d ≤ Real.sin δ ^ d / Real.cos δ :=
        hsin_pow_lb.trans hdiv_ge
      have h1 : a_lo * δ ^ d ≤
          (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
            (Real.sin δ ^ d / Real.cos δ) * (1 / 2) := by
        dsimp [a_lo]
        rw [show Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d) * (1 / 2) *
            (2 / Real.pi) ^ d * δ ^ d =
          Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d) *
            ((2 / Real.pi) ^ d * δ ^ d) * (1 / 2) by ring]
        gcongr
      have h2 : (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
            (Real.sin δ ^ d / Real.cos δ) * (1 / 2) ≤
          (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
            (Real.sin δ ^ d / Real.cos δ) * (1 - 1 / (((d : ℝ) + 2) * Real.cos δ ^ 2)) := by
        gcongr
      exact (h1.trans h2).trans hlo_raw.le
    have hhi_step : Metric.sphericalCapMeasure d (Real.cos δ) ≤ a_hi * δ ^ d := by
      have hcos_inv_le : (Real.cos δ)⁻¹ ≤ Real.sqrt 2 := by
        rw [inv_le_comm₀ ht_pos (by positivity)]
        have hsqrt_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
          field_simp
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have h1 : (1 / Real.sqrt (2 * Real.pi * d)) * (Real.sin δ ^ d / Real.cos δ) ≤
          a_hi * δ ^ d := by
        dsimp [a_hi]
        rw [div_eq_mul_inv (Real.sin δ ^ d) (Real.cos δ), div_eq_mul_inv (Real.sqrt 2) _,
          mul_assoc, one_div]
        have h2 : Real.sin δ ^ d * (Real.cos δ)⁻¹ ≤ δ ^ d * Real.sqrt 2 :=
          mul_le_mul hsin_pow_ub hcos_inv_le (inv_nonneg.mpr ht_pos.le) (pow_nonneg hδ.1.le d)
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
      exact hhi_raw.le.trans h1
    exact ⟨hlo_step, hhi_step⟩
  refine ⟨a_lo / 2 ^ d, by positivity, max a_hi ((1 / 2 : ℝ) * (4 / Real.pi) ^ d),
    by positivity, ?_, ?_⟩
  · have hpi4_mem : Real.pi / 4 ∈ Set.Ioc 0 (Real.pi / 4) := ⟨by positivity, le_rfl⟩
    obtain ⟨hlo4, hhi4⟩ := hcase_pi_div_four hpi4_mem
    have ha_le : a_lo ≤ a_hi := by
      have hpos4 : 0 < (Real.pi / 4) ^ d := by positivity
      exact le_of_mul_le_mul_right (hlo4.trans hhi4) hpos4
    have hpow2 : (1 : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
    exact (div_le_self ha_lo_pos.le hpow2).trans (ha_le.trans (le_max_left _ _))
  · intro δ hδ
    by_cases hδ4 : δ ≤ Real.pi / 4
    · obtain ⟨hlo, hhi⟩ := hcase_pi_div_four ⟨hδ.1, hδ4⟩
      have hpow2 : (1 : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      exact ⟨(mul_le_mul_of_nonneg_right (div_le_self ha_lo_pos.le hpow2)
        (pow_nonneg hδ.1.le d)).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (pow_nonneg hδ.1.le d))⟩
    · have hpi4_lt : Real.pi / 4 < δ := lt_of_not_ge hδ4
      have hcos_le : Real.cos δ ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hδ.2, Real.pi_pos])
          hpi4_lt.le
      have hcos_nn : 0 ≤ Real.cos δ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hδ.1, Real.pi_pos], hδ.2⟩
      have hlo4 := (hcase_pi_div_four ⟨by positivity, le_rfl⟩).1
      have hmono_lo : a_lo * (Real.pi / 4) ^ d ≤ Metric.sphericalCapMeasure d (Real.cos δ) :=
        hlo4.trans (Metric.sphericalCapMeasure_antitone d hcos_le)
      have hpow_le : (δ / 2) ^ d ≤ (Real.pi / 4) ^ d :=
        pow_le_pow_left₀ (div_nonneg hδ.1.le (by norm_num)) (by linarith [hδ.2]) d
      have hlo_done : a_lo / 2 ^ d * δ ^ d ≤ Metric.sphericalCapMeasure d (Real.cos δ) := by
        calc
          a_lo / 2 ^ d * δ ^ d = a_lo * (δ / 2) ^ d := by rw [div_pow]; ring
          _ ≤ a_lo * (Real.pi / 4) ^ d := by gcongr
          _ ≤ Metric.sphericalCapMeasure d (Real.cos δ) := hmono_lo
      have hhi_zero : Metric.sphericalCapMeasure d (Real.cos δ) ≤ 1 / 2 := by
        calc
          Metric.sphericalCapMeasure d (Real.cos δ) ≤ Metric.sphericalCapMeasure d 0 :=
            Metric.sphericalCapMeasure_antitone d hcos_nn
          _ = 1 / 2 := Metric.sphericalCapMeasure_zero (by omega)
      have hpow_ge_one : 1 ≤ (4 / Real.pi * δ) ^ d := by
        refine one_le_pow₀ ?_
        have h1 : 1 ≤ 4 / Real.pi * (Real.pi / 4) := by
          field_simp [Real.pi_pos.ne']
          norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left hpi4_lt.le (by positivity))
      have hhi_done : Metric.sphericalCapMeasure d (Real.cos δ) ≤
          max a_hi ((1 / 2 : ℝ) * (4 / Real.pi) ^ d) * δ ^ d := by
        calc
          Metric.sphericalCapMeasure d (Real.cos δ) ≤ 1 / 2 := hhi_zero
          _ ≤ (1 / 2 : ℝ) * (4 / Real.pi * δ) ^ d := by
            simpa using mul_le_mul_of_nonneg_left hpow_ge_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          _ = ((1 / 2 : ℝ) * (4 / Real.pi) ^ d) * δ ^ d := by rw [mul_pow]; ring
          _ ≤ max a_hi ((1 / 2 : ℝ) * (4 / Real.pi) ^ d) * δ ^ d :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le d)
      exact ⟨hlo_done, hhi_done⟩

/-- **General-dimension $\Theta(\delta^{-(d-1)})$ scaling (Appendix D.4, line 1817)**: for any
finite-dimensional real inner product space $E$ with $d = \dim_{\mathbb{R}} E \ge 2$ and any
i.i.d. uniform sequence $X$ on $\mathbb{S}^{d-1}$, there exist positive constants $0 < C_1 \le C_2$
depending only on $d$ such that for every $\delta \in (0, \pi / 2]$, the expected number of strong
Rényi centers satisfies $C_1 \delta^{-(d - 1)} \le \mathbb{E}[N_\delta] \le C_2 \delta^{-(d - 1)}$.
-/
theorem lintegral_strongRenyiCount_uniform_scaling {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {X : ℕ → Ω → Metric.sphere (0 : E) 1}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hMeas : ∀ k : ℕ, Measurable (X k))
    (hLaw : ∀ k : ℕ, Measure.map (X k) P = TauCeti.Probability.uniformSphereMeasure E) :
    ∃ C₁ > 0, ∃ C₂ > 0, C₁ ≤ C₂ ∧ ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (Real.pi / 2) →
      ENNReal.ofReal (C₁ * (δ ^ (Module.finrank ℝ E - 1))⁻¹) ≤
          (∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) ∧
        (∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) ≤
          ENNReal.ofReal (C₂ * (δ ^ (Module.finrank ℝ E - 1))⁻¹) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let b := stdOrthonormalBasis ℝ E
  let a : Metric.sphere (0 : E) 1 :=
    ⟨b ⟨0, by omega⟩, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 _)⟩
  rcases eq_or_lt_of_le hd with hd2 | hd3
  · refine ⟨Real.pi, Real.pi_pos, Real.pi, Real.pi_pos, le_rfl, fun {δ} hδ ↦ ?_⟩
    have hδ_pi : δ ∈ Set.Ioc 0 Real.pi := ⟨hδ.1, hδ.2.trans (by linarith [Real.pi_pos])⟩
    rw [lintegral_strongRenyiCount_finrank_two P hd2.symm hIndep hMeas hLaw hδ_pi, ← hd2]
    norm_num
  · obtain ⟨b_lo, hb_lo_pos, b_hi, hb_hi_pos, hb_le, hb_bound⟩ :=
      sphericalCapMeasure_scaling_of_two_le (d := Module.finrank ℝ E - 1) (by omega)
    refine ⟨b_hi⁻¹, inv_pos.mpr hb_hi_pos, b_lo⁻¹, inv_pos.mpr hb_lo_pos,
      inv_anti₀ hb_lo_pos hb_le, fun {δ} hδ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hb_bound hδ
    have hδ_pow_pos : 0 < δ ^ (Module.finrank ℝ E - 1) := pow_pos hδ.1 _
    have hcap_pos : 0 < Metric.sphericalCapMeasure (Module.finrank ℝ E - 1) (Real.cos δ) :=
      lt_of_lt_of_le (mul_pos hb_lo_pos hδ_pow_pos) hlo
    have h_eq : (∫⁻ ω : Ω, ∑' k : ℕ, (strongRenyiSelectedSet X δ k).indicator 1 ω ∂P) =
        ENNReal.ofReal (Metric.sphericalCapMeasure (Module.finrank ℝ E - 1) (Real.cos δ))⁻¹ := by
      rw [lintegral_strongRenyiCount_uniform P hIndep hMeas hLaw a δ,
        show {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 a y ≤ δ} =
          {y : Metric.sphere (0 : E) 1 | Metric.sphericalDist 1 y a ≤ δ} by
          ext y; simp only [mem_ofPred_eq]; rw [Metric.sphericalDist_comm],
        MeasureTheory.setOf_sphericalDist_le_eq_closedSphericalCap a
          ⟨hδ.1.le, hδ.2.trans (by linarith [Real.pi_pos])⟩,
        Metric.uniformSphereMeasure_closedSphericalCap hd a (Real.cos δ),
        ENNReal.ofReal_inv_of_pos hcap_pos]
    rw [h_eq]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · rw [← mul_inv]
      exact inv_anti₀ hcap_pos hhi
    · rw [← mul_inv]
      exact inv_anti₀ (mul_pos hb_lo_pos hδ_pow_pos) hlo

end StrongRenyiScaling

end Papers.arxiv_2411_04990
