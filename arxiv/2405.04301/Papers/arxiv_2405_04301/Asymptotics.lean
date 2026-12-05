module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.BraceAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boundary Asymptotics in $(\gamma, E)$ Coordinates and Main Period Theorems

Boundary asymptotic limits of $\Theta_{p, q}(\gamma, E)$ and $\Theta_p(\gamma, E)$ as
$\gamma \to 0^+$, $E \to +\infty$, and $E \to (\bar{E}_\gamma^*)^+$ (resp. $(E_\gamma^*)^+$),
together with the bundled statements of Theorem 6.3 and Theorem 3.1 for `arXiv:2405.04301`
under standard Lean axioms.

## Main declarations

* `two_rpow_div_lt_minEnergyPQ`, `tendsto_uCritPQ_gamma_nhdsGT_zero`,
  `tendsto_minEnergyPQ_gamma_nhdsGT_zero`, `tendsto_minEnergyP_gamma_nhdsGT_zero`,
  `eventually_mem_periodDomainBarD1_nhdsGT_zero`, `eventually_mem_periodDomainD1_nhdsGT_zero`:
  zero-$\gamma$ behavior of the critical radius $u_\gamma$ and minimal energy $\bar{E}_\gamma^*$.
* `tendsto_periodThetaPQ_gamma_nhdsGT_zero`, `tendsto_periodThetaP_gamma_nhdsGT_zero`:
  $\gamma \to 0^+$ limit $\pi / 2$.
* `tendsto_periodThetaPQ_E_atTop`, `tendsto_periodThetaP_E_atTop`:
  $E \to +\infty$ limit $\pi / 2$.
* `tendsto_uMinusPQ_nhdsGT_minEnergy`, `tendsto_uPlusPQ_nhdsGT_minEnergy`,
  `tendsto_periodThetaPQ_E_nhdsGT_minEnergy`, `tendsto_periodThetaP_E_nhdsGT_minEnergy`:
  turning-point collapse and $E \to (\bar{E}_\gamma^*)^+$ Morse limit.
* `theorem_6_3`, `theorem_3_1`: bundled statements of Section 6.3 Theorem 6.3 and Section 3
  Theorem 3.1.

## Source correspondence

* `main.tex` (`arXiv:2405.04301`) — Section 3 `\label{Thm3.1}`
  (lines 461–489) and Section 6.3 `\label{Thm6.3}` (lines 865–895).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2405_04301

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-! ### Part 1: Asymptotic Limits in $(\gamma, E)$ Coordinates -/

/-- Lower bound $2^q / q < \bar{E}_\gamma^*$ for $p < 0$, $1 \le q$, and $\gamma > 0$. -/
theorem two_rpow_div_lt_minEnergyPQ {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    (2 : ℝ) ^ q / q < minEnergyPQ p q γ := by
  have hq_pos := zero_lt_one.trans_le hq
  have hu_pos := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  have h2_lt : (2 : ℝ) < (uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ) := by
    rw [rpow_neg_two_eq hu_pos]; have := mul_inv_cancel₀ (sq_pos_of_pos hu_pos).ne'
    nlinarith [sq_pos_of_pos (show 0 < (uCritPQ p q γ) ^ 2 - 1 by
      nlinarith [(uCritPQ_spec hp hq hγ).1])]
  have h1 := div_lt_div_of_pos_right (Real.rpow_lt_rpow zero_le_two h2_lt hq_pos) hq_pos
  have h2 : 0 < -(2 ^ q * γ / p * (uCritPQ p q γ) ^ (2 * p)) :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two q) hγ) hp) (Real.rpow_pos_of_pos hu_pos _))
  rw [minEnergyPQ_def, energyWellPQ_def]; linarith

/-- Limit $\lim_{\gamma \to 0^+} u_\gamma(p, q) = 1$ for $p < 0$ and $1 \le q$. -/
theorem tendsto_uCritPQ_gamma_nhdsGT_zero {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    Tendsto (uCritPQ p q) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact ha.trans (uCritPQ_spec hp hq hγ).1
  · set b' := min b 2; have hb'_gt : 1 < b' := lt_min hb one_lt_two
    have hγ₀_pos : 0 < weightedConstLHS p q (b' ^ 2) := by
      have h0 : weightedConstLHS p q 1 = 0 := by rw [weightedConstLHS_def]; simp
      have hb2_gt1 : 1 < b' ^ 2 := by nlinarith
      exact h0 ▸ strictMonoOn_weightedConstLHS hp.le hq le_rfl hb2_gt1.le hb2_gt1
    filter_upwards [Ioo_mem_nhdsGT hγ₀_pos] with γ ⟨hγ_pos, hγ_lt⟩
    have hlt : weightedConstLHS p q ((uCritPQ p q γ) ^ 2) < weightedConstLHS p q (b' ^ 2) := by
      rw [weightedConstLHS_uCritPQ_sq_eq hp hq hγ_pos]; exact hγ_lt
    have husq : (uCritPQ p q γ) ^ 2 < b' ^ 2 := by
      by_contra! hge
      linarith [(strictMonoOn_weightedConstLHS hp.le hq).monotoneOn
        (by nlinarith : (1 : ℝ) ≤ b' ^ 2)
        (by nlinarith [(uCritPQ_spec hp hq hγ_pos).1] : (1 : ℝ) ≤ (uCritPQ p q γ) ^ 2) hge]
    exact (by nlinarith [zero_lt_one.trans (uCritPQ_spec hp hq hγ_pos).1] :
      uCritPQ p q γ < b').trans_le (min_le_left b 2)

/-- Limit $\lim_{\gamma \to 0^+} \bar{E}_\gamma^* = 2^q / q$ for $p < 0$ and $1 \le q$. -/
theorem tendsto_minEnergyPQ_gamma_nhdsGT_zero {p q : ℝ} (hp : p < 0) (hq : 1 ≤ q) :
    Tendsto (minEnergyPQ p q) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ q / q)) := by
  have ht_u := tendsto_uCritPQ_gamma_nhdsGT_zero hp hq
  have ht_pow : Tendsto (fun γ ↦
      ((uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ)) ^ q / q) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ q / q)) := by
    have h1 : Tendsto (fun γ ↦ (uCritPQ p q γ) ^ 2) (𝓝[>] 0) (𝓝 1) := by simpa using ht_u.pow 2
    have h2 : Tendsto (fun γ ↦ (uCritPQ p q γ) ^ (-2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ht_u.rpow_const (p := (-2 : ℝ)) (Or.inl one_ne_zero)
    have h := ((h1.add h2).rpow_const (p := q)
      (Or.inl (by norm_num : (1 : ℝ) + 1 ≠ 0))).div_const q
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have ht_rem : Tendsto (fun γ ↦ 2 ^ q * γ / p * (uCritPQ p q γ) ^ (2 * p)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
      (continuousWithinAt_id : ContinuousWithinAt (fun γ : ℝ ↦ γ) (Ioi 0) 0).tendsto
    have h2 : Tendsto (fun γ ↦ (uCritPQ p q γ) ^ (2 * p)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ht_u.rpow_const (p := 2 * p) (Or.inl one_ne_zero)
    simpa using (((h0.const_mul ((2 : ℝ) ^ q)).div_const p)).mul h2
  have hsub := ht_pow.sub ht_rem; rw [sub_zero] at hsub
  exact hsub.congr fun γ ↦ by simp [minEnergyPQ_def, energyWellPQ_def]

/-- Limit $\lim_{\gamma \to 0^+} E_\gamma^* = 2$ for $p < 0$. -/
theorem tendsto_minEnergyP_gamma_nhdsGT_zero {p : ℝ} (hp : p < 0) :
    Tendsto (minEnergyP p) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_minEnergyPQ_gamma_nhdsGT_zero hp le_rfl
  rw [Real.rpow_one, div_one] at h; exact h.congr fun γ ↦ minEnergyPQ_one p γ

/-- For $p < 0$, $1 \le q$, and $E > 2^q / q$, $(\gamma, E) \in \bar{D}_1(p, q)$ holds
eventually as $\gamma \to 0^+$. -/
theorem eventually_mem_periodDomainBarD1_nhdsGT_zero {p q E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hE : (2 : ℝ) ^ q / q < E) :
    ∀ᶠ γ in 𝓝[>] 0, (γ, E) ∈ periodDomainBarD1 p q :=
  (Filter.Eventually.and (self_mem_nhdsWithin)
    ((tendsto_minEnergyPQ_gamma_nhdsGT_zero hp hq).eventually (Iio_mem_nhds hE)))

/-- For $p < 0$ and $E > 2$, $(\gamma, E) \in D_1(p)$ holds eventually as $\gamma \to 0^+$. -/
theorem eventually_mem_periodDomainD1_nhdsGT_zero {p E : ℝ} (hp : p < 0) (hE : 2 < E) :
    ∀ᶠ γ in 𝓝[>] 0, (γ, E) ∈ periodDomainD1 p :=
  (eventually_mem_periodDomainBarD1_nhdsGT_zero hp le_rfl (by simpa using hE)).mono fun _ h ↦
    by rwa [← periodDomainBarD1_one]

private lemma strictMonoOn_sq_add_inv_sq_Ici :
    StrictMonoOn (fun u : ℝ ↦ u ^ 2 + u ^ (-2 : ℝ)) (Ici 1) := fun a ha b hb hab ↦ by
  have ha_pos := zero_lt_one.trans_le ha; have hb_pos := zero_lt_one.trans_le hb
  dsimp only; rw [rpow_neg_two_eq ha_pos, rpow_neg_two_eq hb_pos, ← sub_pos,
    show b ^ 2 + (b ^ 2)⁻¹ - (a ^ 2 + (a ^ 2)⁻¹) =
      (b ^ 2 - a ^ 2) * (a ^ 2 * b ^ 2 - 1) / (a ^ 2 * b ^ 2) by
      field_simp [ha_pos.ne', hb_pos.ne']; ring]
  exact div_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha_pos.le two_ne_zero))
    (sub_pos.mpr (one_lt_mul_of_le_of_lt (one_le_pow₀ ha)
      (one_lt_pow₀ (ha.trans_lt hab) two_ne_zero)))) (by positivity)

private lemma strictAntiOn_sq_add_inv_sq_Ioc :
    StrictAntiOn (fun u : ℝ ↦ u ^ 2 + u ^ (-2 : ℝ)) (Ioc 0 1) := fun a ha b hb hab ↦ by
  have ha_pos := ha.1; have hb_pos := hb.1
  have hab_lt1 : a * b < 1 :=
    (mul_lt_mul_of_pos_right (hab.trans_le hb.2) hb_pos).trans_le (by linarith [hb.2])
  dsimp only; rw [rpow_neg_two_eq ha_pos, rpow_neg_two_eq hb_pos, ← sub_pos,
    show a ^ 2 + (a ^ 2)⁻¹ - (b ^ 2 + (b ^ 2)⁻¹) =
      (b ^ 2 - a ^ 2) * (1 - a ^ 2 * b ^ 2) / (a ^ 2 * b ^ 2) by
      field_simp [ha_pos.ne', hb_pos.ne']; ring]
  exact div_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha_pos.le two_ne_zero))
    (sub_pos.mpr (by nlinarith [mul_pos ha_pos hb_pos]))) (by positivity)

/-- Limit $\lim_{\gamma \to 0^+} \Theta_{p, q}(\gamma, E) = \pi / 2$ for $p \le -1$,
$1 \le q$, and $E > 2^q / q$. -/
theorem tendsto_periodThetaPQ_gamma_nhdsGT_zero {p q E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hE : (2 : ℝ) ^ q / q < E) :
    Tendsto (fun γ ↦ periodThetaPQ p q γ E) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos := zero_lt_one.trans_le hq
  have hE_pos : 0 < E := lt_trans (by positivity) hE; set C := (q * E) ^ (1 / q)
  have hC_gt2 : 2 < C := by
    calc (2 : ℝ) = ((2 : ℝ) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ < C :=
        Real.rpow_lt_rpow (by positivity) ((div_lt_iff₀' hq_pos).mp hE) (one_div_pos.mpr hq_pos)
  set D := Real.sqrt (C ^ 2 - 4); have hD_sq : D ^ 2 = C ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set u₀ := Real.sqrt ((C + D) / 2); have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hC_sub_D : 0 < C - D := by nlinarith [hD_sq, hD_pos, hC_gt2]
  have hu₀_gt1 : 1 < u₀ := by
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ zero_lt_two]; nlinarith [hD_sq]
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans hu₀_gt1
  have hu₀_sq : u₀ ^ 2 = (C + D) / 2 := Real.sq_sqrt (by positivity)
  have hu₀_inv_sq : u₀ ^ (-2 : ℝ) = (C - D) / 2 := by
    rw [rpow_neg_two_eq hu₀_pos, hu₀_sq]; field_simp [hC_sub_D.ne']; linarith [hD_sq]
  have hu₀_well_eq : (u₀ ^ 2 + u₀ ^ (-2 : ℝ)) ^ q / q = E := by
    rw [show u₀ ^ 2 + u₀ ^ (-2 : ℝ) = C by rw [hu₀_sq, hu₀_inv_sq]; ring,
      show C = (q * E) ^ (1 / q) from rfl, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one, mul_div_cancel_left₀ _ hq_pos.ne']
  have hev_dom := eventually_mem_periodDomainBarD1_nhdsGT_zero hp_neg hq hE
  have ht_well : ∀ y : ℝ, 0 < y → Tendsto (fun γ ↦ energyWellPQ p q γ y - E) (𝓝[>] 0)
      (𝓝 ((y ^ 2 + y ^ (-2 : ℝ)) ^ q / q - E)) := fun y _ ↦ by
    have h0 : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
      (continuousWithinAt_id : ContinuousWithinAt (fun γ : ℝ ↦ γ) (Ioi 0) 0).tendsto
    have h1 : Tendsto (fun γ : ℝ ↦ (2 : ℝ) ^ q * γ / p * y ^ (2 * p)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((h0.const_mul ((2 : ℝ) ^ q)).div_const p).mul_const (y ^ (2 * p))
    have h2 := ((tendsto_const_nhds (x := (y ^ 2 + y ^ (-2 : ℝ)) ^ q / q)).sub h1).sub_const E
    rw [sub_zero] at h2; exact h2.congr fun _ ↦ by simp [energyWellPQ_def]
  have hup_lim : Tendsto (fun γ ↦ uPlusPQ p q γ E) (𝓝[>] 0) (𝓝 u₀) := by
    refine tendsto_of_strictMonoOn_interior (F := fun γ y ↦ energyWellPQ p q γ y - E)
      (I := fun γ ↦ Ioi (uCritPQ p q γ)) (a₀ := (1 + u₀) / 2) (b₀ := u₀ + 1)
      ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · filter_upwards [hev_dom, (tendsto_uCritPQ_gamma_nhdsGT_zero hp_neg hq).eventually
        (Iio_mem_nhds (by linarith : 1 < (1 + u₀) / 2))] with γ ⟨hγ, hEγ⟩ hcrit
      obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp_neg hq hγ hEγ
      exact ⟨fun _ hy ↦ hcrit.trans hy.1, hup_gt, sub_eq_zero.mpr hup_eq, fun _ hy₁ _ hy₂ hlt ↦
        sub_lt_sub_right (strictMonoOn_energyWellPQ_Ici hp_neg hq hγ hy₁.le hy₂.le hlt) _⟩
    · intro y hy; have hy_gt1 : 1 < y := lt_of_le_of_lt (by linarith) hy.1
      refine (ht_well y (zero_lt_one.trans hy_gt1)).eventually (Iio_mem_nhds ?_)
      rw [← hu₀_well_eq, sub_neg]
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (strictMonoOn_sq_add_inv_sq_Ici hy_gt1.le hu₀_gt1.le hy.2) hq_pos) hq_pos
    · intro y hy; refine (ht_well y (hu₀_pos.trans hy.1)).eventually (Ioi_mem_nhds ?_)
      rw [← hu₀_well_eq, sub_pos]
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (strictMonoOn_sq_add_inv_sq_Ici hu₀_gt1.le (hu₀_gt1.trans hy.1).le hy.1) hq_pos) hq_pos
  have hu₀_inv_lt1 : u₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu₀_gt1
  have hu₀_inv_pos : 0 < u₀⁻¹ := inv_pos.mpr hu₀_pos
  have hu₀_inv_eq : (u₀⁻¹) ^ 2 + (u₀⁻¹) ^ (-2 : ℝ) = u₀ ^ 2 + u₀ ^ (-2 : ℝ) := by
    rw [rpow_neg_two_eq hu₀_pos, rpow_neg_two_eq hu₀_inv_pos, inv_pow, inv_inv]; ring
  have hum_lim : Tendsto (fun γ ↦ uMinusPQ p q γ E) (𝓝[>] 0) (𝓝 u₀⁻¹) := by
    have ha₀_pos : 0 < u₀⁻¹ / 2 := half_pos hu₀_inv_pos
    have hb₀_lt1 : (u₀⁻¹ + 1) / 2 < 1 := by linarith
    refine tendsto_of_strictMonoOn_interior (F := fun γ y ↦ E - energyWellPQ p q γ y)
      (I := fun γ ↦ Ioo 0 (uCritPQ p q γ)) (a₀ := u₀⁻¹ / 2) (b₀ := (u₀⁻¹ + 1) / 2)
      ⟨by linarith, by linarith⟩ ?_ ?_ ?_
    · filter_upwards [hev_dom] with γ ⟨hγ, hEγ⟩
      obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp_neg hq hγ hEγ
      exact ⟨fun _ hy ↦ ⟨ha₀_pos.trans hy.1, (hy.2.trans hb₀_lt1).trans
          (uCritPQ_spec hp_neg hq hγ).1⟩, ⟨hum_pos, hum_lt⟩, sub_eq_zero.mpr hum_eq.symm,
        fun _ hy₁ _ hy₂ hlt ↦ sub_lt_sub_left (strictAntiOn_energyWellPQ_Ioc hp_neg hq hγ
          ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ hlt) _⟩
    · intro y hy; have hy_pos := ha₀_pos.trans hy.1
      refine ((ht_well y hy_pos).neg.congr fun _ ↦ by ring).eventually (Iio_mem_nhds ?_)
      rw [neg_sub, ← hu₀_well_eq, sub_neg, ← hu₀_inv_eq]
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (strictAntiOn_sq_add_inv_sq_Ioc ⟨hy_pos, (hy.2.trans hu₀_inv_lt1).le⟩
          ⟨hu₀_inv_pos, hu₀_inv_lt1.le⟩ hy.2) hq_pos) hq_pos
    · intro y hy; have hy_pos := hu₀_inv_pos.trans hy.1
      refine ((ht_well y hy_pos).neg.congr fun _ ↦ by ring).eventually (Ioi_mem_nhds ?_)
      rw [neg_sub, ← hu₀_well_eq, sub_pos, ← hu₀_inv_eq]
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (strictAntiOn_sq_add_inv_sq_Ioc ⟨hu₀_inv_pos, hu₀_inv_lt1.le⟩
          ⟨hy_pos, (hy.2.trans hb₀_lt1).le⟩ hy.1) hq_pos) hq_pos
  set Φ : ℝ → ℝ × ℝ × ℝ × ℝ := fun γ ↦
    (p, q, (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹, uPlusPQ p q γ E / uMinusPQ p q γ E)
  have hΦ_lim : Tendsto Φ (𝓝[>] 0) (𝓝 (p, q, 1, u₀ ^ 2)) := by
    have hα_lim : Tendsto (fun γ ↦ (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa [inv_mul_cancel₀ hu₀_pos.ne'] using (hum_lim.mul hup_lim).inv₀
        (mul_ne_zero hu₀_inv_pos.ne' hu₀_pos.ne')
    have hr_lim : Tendsto (fun γ ↦ uPlusPQ p q γ E / uMinusPQ p q γ E) (𝓝[>] 0) (𝓝 (u₀ ^ 2)) := by
      have h' := hup_lim.div hum_lim hu₀_inv_pos.ne'; rwa [div_inv_eq_mul, ← sq] at h'
    simpa only [nhds_prod_eq] using (tendsto_const_nhds (x := p)).prodMk
      ((tendsto_const_nhds (x := q)).prodMk (hα_lim.prodMk hr_lim))
  have hΦ_ev : ∀ᶠ γ in 𝓝[>] 0, Φ γ ∈ Iic (-1) ×ˢ Ici 1 ×ˢ Icc 0 1 ×ˢ Ioi 1 :=
    hev_dom.mono fun γ hD ↦ by
      obtain ⟨⟨hα0, hα1, hr⟩, _, _⟩ := alpha_r_mem_periodDomainD2_and_inv hp_neg hq hD
      exact ⟨hp, hq, ⟨hα0.le, hα1.le⟩, hr⟩
  have hu₀_sq_gt1 : 1 < u₀ ^ 2 := one_lt_pow₀ hu₀_gt1 two_ne_zero
  have hcomp := (continuousOn_periodThetaPQBrace_joint (p, q, 1, u₀ ^ 2)
    ⟨hp, hq, ⟨zero_le_one, le_rfl⟩, hu₀_sq_gt1⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Φ hΦ_lim hΦ_ev)
  dsimp only at hcomp; rw [periodThetaPQBrace_one_left hp_neg hq_pos hu₀_sq_gt1] at hcomp
  exact hcomp.congr'
    (hev_dom.mono fun γ hD ↦ (periodThetaPQ_eq_periodThetaPQBrace hp_neg hq hD).symm)

/-- Limit $\lim_{\gamma \to 0^+} \Theta_p(\gamma, E) = \pi / 2$ for $p \le -1$ and $E > 2$. -/
theorem tendsto_periodThetaP_gamma_nhdsGT_zero {p E : ℝ} (hp : p ≤ -1) (hE : 2 < E) :
    Tendsto (fun γ ↦ periodThetaP p γ E) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
  (tendsto_periodThetaPQ_gamma_nhdsGT_zero hp le_rfl (by simpa using hE)).congr fun γ ↦
    periodThetaPQ_one p γ E

/-- Limit $\lim_{E \to +\infty} \Theta_{p, q}(\gamma, E) = \pi / 2$ for $p \le -1$, $1 \le q$,
and $\gamma > 0$. -/
theorem tendsto_periodThetaPQ_E_atTop {p q γ : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) :
    Tendsto (fun E ↦ periodThetaPQ p q γ E) atTop (𝓝 (Real.pi / 2)) := by
  have hp_neg : p < 0 := by linarith
  obtain ⟨_, _, hup_top, hum_zero⟩ := (lemma_2_1_weighted hp_neg hq).1 γ hγ
  have hev_dom : ∀ᶠ E in atTop, (γ, E) ∈ periodDomainBarD1 p q :=
    Filter.Eventually.mono (Ioi_mem_atTop (minEnergyPQ p q γ)) fun _ hE ↦ ⟨hγ, hE⟩
  have hα_bd : ∀ᶠ E in atTop,
      0 ≤ (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹ ∧
        (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹ ≤ 1 := hev_dom.mono fun E hD ↦ by
    obtain ⟨⟨hα0, hα1, _⟩, _, _⟩ := alpha_r_mem_periodDomainD2_and_inv hp_neg hq hD
    exact ⟨hα0.le, hα1.le⟩
  have hr_top : Tendsto (fun E ↦ uPlusPQ p q γ E / uMinusPQ p q γ E) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((hev_dom.and (hum_zero.eventually (Iio_mem_nhds one_pos))).mono fun E ⟨hD, hm1⟩ ↦
        le_div_self ((zero_lt_one.trans (uCritPQ_spec hp_neg hq hγ).1).trans
          (uPlusPQ_spec hp_neg hq hγ hD.2).1).le (uMinusPQ_spec hp_neg hq hγ hD.2).1.1 hm1.le)
      hup_top
  exact (tendsto_periodThetaPQBrace_of_tendsto_atTop hp hq hα_bd hr_top).congr'
    (hev_dom.mono fun E hD ↦ (periodThetaPQ_eq_periodThetaPQBrace hp_neg hq hD).symm)

/-- Limit $\lim_{E \to +\infty} \Theta_p(\gamma, E) = \pi / 2$ for $p \le -1$ and
$\gamma > 0$. -/
theorem tendsto_periodThetaP_E_atTop {p γ : ℝ} (hp : p ≤ -1) (hγ : 0 < γ) :
    Tendsto (fun E ↦ periodThetaP p γ E) atTop (𝓝 (Real.pi / 2)) :=
  (tendsto_periodThetaPQ_E_atTop hp le_rfl hγ).congr fun E ↦ periodThetaPQ_one p γ E

/-- Convergence $u_-(p, q, \gamma, E) \to u_\gamma$ as $E \to (\bar{E}_\gamma^*)^+$ for
$p < 0$, $1 \le q$, and $\gamma > 0$. -/
theorem tendsto_uMinusPQ_nhdsGT_minEnergy {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    Tendsto (uMinusPQ p q γ) (𝓝[>] (minEnergyPQ p q γ)) (𝓝 (uCritPQ p q γ)) := by
  set E₀ := minEnergyPQ p q γ; set u₀ := uCritPQ p q γ
  have hu₀_pos := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set a' := max a (u₀ / 2)
    have ha'_oo : a' ∈ Ioo 0 u₀ :=
      ⟨lt_of_lt_of_le (half_pos hu₀_pos) (le_max_right _ _), max_lt ha (half_lt_self hu₀_pos)⟩
    filter_upwards [Ioo_mem_nhdsGT (strictAntiOn_energyWellPQ_Ioc hp hq hγ
      ⟨ha'_oo.1, ha'_oo.2.le⟩ ⟨hu₀_pos, le_rfl⟩ ha'_oo.2)] with E ⟨hE₀, hEa⟩
    obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE₀
    refine (le_max_left a (u₀ / 2)).trans_lt ?_; by_contra! hle
    linarith [(strictAntiOn_energyWellPQ_Ioc hp hq hγ).antitoneOn
      ⟨hum_pos, hum_lt.le⟩ ⟨ha'_oo.1, ha'_oo.2.le⟩ hle]
  · filter_upwards [self_mem_nhdsWithin] with E (hE : E₀ < E)
    exact (uMinusPQ_spec hp hq hγ hE).1.2.trans hb

/-- Convergence $u_+(p, q, \gamma, E) \to u_\gamma$ as $E \to (\bar{E}_\gamma^*)^+$ for
$p < 0$, $1 \le q$, and $\gamma > 0$. -/
theorem tendsto_uPlusPQ_nhdsGT_minEnergy {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    Tendsto (uPlusPQ p q γ) (𝓝[>] (minEnergyPQ p q γ)) (𝓝 (uCritPQ p q γ)) := by
  set E₀ := minEnergyPQ p q γ; set u₀ := uCritPQ p q γ
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with E (hE : E₀ < E)
    exact ha.trans (uPlusPQ_spec hp hq hγ hE).1
  · filter_upwards [Ioo_mem_nhdsGT (strictMonoOn_energyWellPQ_Ici hp hq hγ le_rfl hb.le hb)]
      with E ⟨hE₀, hEb⟩
    obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE₀; by_contra! hge
    linarith [(strictMonoOn_energyWellPQ_Ici hp hq hγ).monotoneOn hb.le hup_gt.le hge]

/-- Limit $\lim_{E \to (\bar{E}_\gamma^*)^+} \Theta_{p, q}(\gamma, E) = \pi /
\sqrt{(2 - 2p) + (2 + 2p) u_\gamma^{-4} + (2q - 2) \frac{(1 - u_\gamma^{-4})^2}{1 +
u_\gamma^{-4}}}$ for $p \le -1$, $1 \le q$, and $\gamma > 0$. -/
theorem tendsto_periodThetaPQ_E_nhdsGT_minEnergy {p q γ : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) :
    let uγ := uCritPQ p q γ
    Tendsto (fun E ↦ periodThetaPQ p q γ E) (𝓝[>] (minEnergyPQ p q γ))
      (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * uγ ^ (-4 : ℝ) +
        (2 * q - 2) * (1 - uγ ^ (-4 : ℝ)) ^ 2 / (1 + uγ ^ (-4 : ℝ))))) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  set u₀ := uCritPQ p q γ; set E₀ := minEnergyPQ p q γ
  have hu₀_gt1 : 1 < u₀ := (uCritPQ_spec hp_neg hq hγ).1
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans hu₀_gt1
  set c₁ := (u₀ ^ 2 + u₀ ^ (-2 : ℝ)) ^ q
  have hw₀_pos : 0 < u₀ ^ 2 + u₀ ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hu₀_pos (-2 : ℝ); positivity
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hw₀_pos q
  set B : ℝ × ℝ → ℝ := fun w ↦ q * w.2 + 2 ^ q * q * γ / p * w.1 ^ (2 * p)
  have hB₀ : B (u₀, E₀) = c₁ := by
    dsimp [B, E₀]; rw [minEnergyPQ_def, energyWellPQ_def]
    field_simp [hp_neg.ne, hq_pos.ne']; ring
  have hB_cont : ContinuousAt B (u₀, E₀) := (continuousAt_const.mul continuousAt_snd).add
    (continuousAt_const.mul (continuousAt_fst.rpow continuousAt_const (Or.inl hu₀_pos.ne')))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hB_cont (c₁ / 2) (half_pos hc₁_pos)
  set δ := min (u₀ / 2) r₀; have hδ_pos : 0 < δ := lt_min (half_pos hu₀_pos) hr₀_pos
  set U := Ioo (u₀ - δ) (u₀ + δ); set V := Ioo (E₀ - r₀) (E₀ + r₀)
  have hB_pos : ∀ p' ∈ U ×ˢ V, 0 < B p' := fun ⟨u, E⟩ ⟨hu, hE⟩ ↦ by
    have hdm : δ ≤ r₀ := min_le_right _ _
    have hb := hr₀ (x := (u, E)) (max_lt
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hE.1], by linarith [hE.2]⟩))
    rw [Real.dist_eq, hB₀, abs_lt] at hb; linarith
  have hU_pos : ∀ u ∈ U, 0 < u := fun u hu ↦
    lt_of_le_of_lt (by linarith [min_le_left (u₀ / 2) r₀]) hu.1
  have hB_cd : ContDiffOn ℝ 2 B (U ×ˢ V) := (contDiffOn_const.mul contDiffOn_snd).add
    (contDiffOn_const.mul (contDiffOn_fst.rpow_const_of_ne
      fun (p' : ℝ × ℝ) (hp' : p' ∈ U ×ˢ V) ↦ (hU_pos p'.1 hp'.1).ne'))
  set f : ℝ → ℝ → ℝ := fun u E ↦ (B (u, E)) ^ (1 / q) - u ^ 2 - u ^ (-2 : ℝ)
  have hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V) :=
    ((hB_cd.rpow_const_of_ne fun (p' : ℝ × ℝ) (hp' : p' ∈ U ×ˢ V) ↦
      (hB_pos p' hp').ne').sub (contDiffOn_fst.pow 2)).sub (contDiffOn_fst.rpow_const_of_ne
        fun (p' : ℝ × ℝ) (hp' : p' ∈ U ×ˢ V) ↦ (hU_pos p'.1 hp'.1).ne')
  set A := (2 - 2 * p) + (2 + 2 * p) * u₀ ^ (-4 : ℝ) +
    (2 * q - 2) * (1 - u₀ ^ (-4 : ℝ)) ^ 2 / (1 + u₀ ^ (-4 : ℝ))
  have hA_pos : 0 < A := by
    have hu₄ : u₀ ^ (-4 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hu₀_gt1 (by norm_num)
    have h4 := Real.rpow_pos_of_pos hu₀_pos (-4 : ℝ)
    exact add_pos_of_pos_of_nonneg (by nlinarith)
      (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))
  have hcrit := uCritPQ_rpow_sub_eq hp_neg hq hγ
  change u₀ ^ (2 - 2 * p) - u₀ ^ (-2 - 2 * p) =
    2 ^ q * γ * (u₀ ^ 2 + u₀ ^ (-2 : ℝ)) ^ (1 - q) at hcrit
  have hdB_at : ∀ u > 0, HasDerivAt (fun x ↦ B (x, E₀))
      (2 ^ (q + 1) * q * γ * u ^ (2 * p - 1)) u := fun u hu_pos ↦ by
    refine ((hasDerivAt_const u (q * E₀)).add (((hasDerivAt_id' u).rpow_const (p := 2 * p)
      (Or.inl hu_pos.ne')).const_mul (2 ^ q * q * γ / p))).congr_deriv ?_
    rw [Real.rpow_add_one zero_lt_two.ne']; field_simp [hp_neg.ne]; ring
  set f'₀ : ℝ → ℝ := fun u ↦
    2 ^ (q + 1) * γ * u ^ (2 * p - 1) * (B (u, E₀)) ^ (1 / q - 1) - 2 * u + 2 * u ^ (-3 : ℝ)
  have hf'_at : ∀ u ∈ U, HasDerivAt (fun x ↦ f x E₀) (f'₀ u) u := fun u hu ↦ by
    have hu_pos : 0 < u := hU_pos u hu
    have hBu : 0 < B (u, E₀) := hB_pos (u, E₀) ⟨hu, ⟨by linarith, by linarith⟩⟩
    refine ((((hdB_at u hu_pos).rpow_const (p := 1 / q) (Or.inl hBu.ne')).sub
      (hasDerivAt_pow 2 u)).sub ((hasDerivAt_id' u).rpow_const (p := (-2 : ℝ))
      (Or.inl hu_pos.ne'))).congr_deriv ?_
    dsimp [f'₀]; simp only [one_mul, show (-2 : ℝ) - 1 = -3 by norm_num]
    field_simp [hq_pos.ne']; ring
  have hddf0 : deriv (deriv (fun u ↦ f u E₀)) u₀ = -2 * A := by
    have hev_d : deriv (fun x ↦ f x E₀) =ᶠ[𝓝 u₀] f'₀ :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : u₀ ∈ U))
        fun u hu ↦ (hf'_at u hu).deriv
    have hd_f'₀ : HasDerivAt f'₀
        (2 ^ (q + 1) * γ * ((2 * p - 1) * u₀ ^ (2 * p - 2)) * c₁ ^ (1 / q - 1) +
          2 ^ (q + 1) * γ * u₀ ^ (2 * p - 1) * ((1 / q - 1) * c₁ ^ (1 / q - 2) *
            (2 ^ (q + 1) * q * γ * u₀ ^ (2 * p - 1))) - 2 - 6 * u₀ ^ (-4 : ℝ)) u₀ := by
      have h1 := ((hasDerivAt_id' u₀).rpow_const (p := 2 * p - 1)
        (Or.inl hu₀_pos.ne')).const_mul (2 ^ (q + 1) * γ)
      have h2 := ((hdB_at u₀ hu₀_pos).rpow_const (p := 1 / q - 1)
        (Or.inl (hB₀ ▸ hc₁_pos).ne')).congr_deriv
        (by rw [hB₀, show 1 / q - 1 - 1 = 1 / q - 2 by ring])
      have h3 := ((hasDerivAt_id' u₀).rpow_const (p := (-3 : ℝ)) (Or.inl hu₀_pos.ne')).const_mul 2
      refine (((h1.mul h2).sub ((hasDerivAt_id' u₀).const_mul 2)).add h3).congr_deriv ?_
      simp only [one_mul, hB₀, show 2 * p - 1 - 1 = 2 * p - 2 by ring,
        show (-3 : ℝ) - 1 = -4 by norm_num]; ring
    rw [(hd_f'₀.congr_of_eventuallyEq hev_d).deriv]
    set W := u₀ ^ 2 + u₀ ^ (-2 : ℝ)
    have hc1_1q : c₁ ^ (1 / q - 1) = W ^ (1 - q) := by
      change (W ^ q) ^ (1 / q - 1) = _
      rw [← Real.rpow_mul hw₀_pos.le]; congr 1; field_simp [hq_pos.ne']
    have hc1_2q : c₁ ^ (1 / q - 2) = (W ^ (1 - q)) ^ 2 * W⁻¹ := by
      change (W ^ q) ^ (1 / q - 2) = _
      rw [← Real.rpow_natCast (W ^ (1 - q)) 2, ← Real.rpow_mul hw₀_pos.le,
        ← Real.rpow_mul hw₀_pos.le, ← Real.rpow_neg_one W, ← Real.rpow_add hw₀_pos]
      congr 1; push_cast; field_simp [hq_pos.ne']; ring
    have hK_eq : 2 ^ (q + 1) * γ * u₀ ^ (2 * p - 1) * W ^ (1 - q) = 2 * (u₀ - u₀ ^ (-3 : ℝ)) := by
      have hp1 : u₀ ^ (2 * p - 1) * u₀ ^ (2 - 2 * p) = u₀ := by
        rw [← Real.rpow_add hu₀_pos, show 2 * p - 1 + (2 - 2 * p) = 1 by ring, Real.rpow_one]
      have hp2 : u₀ ^ (2 * p - 1) * u₀ ^ (-2 - 2 * p) = u₀ ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hu₀_pos]; congr 1; ring
      rw [Real.rpow_add_one zero_lt_two.ne',
        show 2 ^ q * 2 * γ * u₀ ^ (2 * p - 1) * W ^ (1 - q) =
          2 * (u₀ ^ (2 * p - 1) * (2 ^ q * γ * W ^ (1 - q))) by ring, ← hcrit, mul_sub, hp1, hp2]
    have hm2 : u₀ ^ (2 * p - 2) = u₀⁻¹ * u₀ ^ (2 * p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu₀_pos]; congr 1; ring
    have hm3 : u₀⁻¹ * u₀ ^ (-3 : ℝ) = u₀ ^ (-4 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu₀_pos]; congr 1; ring
    have hm3' : u₀ ^ (-3 : ℝ) = u₀⁻¹ * u₀ ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu₀_pos]; congr 1; ring
    have hm4 : u₀ ^ (-4 : ℝ) = (u₀ ^ (-2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu₀_pos.le]; norm_num
    have hW_fac : (u₀ - u₀ ^ (-3 : ℝ)) ^ 2 * W⁻¹ =
        (1 - u₀ ^ (-4 : ℝ)) ^ 2 / (1 + u₀ ^ (-4 : ℝ)) := by
      rw [hm3', hm4]; dsimp [W]; rw [rpow_neg_two_eq hu₀_pos]; field_simp [hu₀_pos.ne']
    have hq_fac : (1 / q - 1) * q = 1 - q := by field_simp [hq_pos.ne']
    rw [hc1_1q, hc1_2q, hm2,
      show 2 ^ (q + 1) * γ * ((2 * p - 1) * (u₀⁻¹ * u₀ ^ (2 * p - 1))) * W ^ (1 - q) =
        (2 * p - 1) * (u₀⁻¹ * (2 ^ (q + 1) * γ * u₀ ^ (2 * p - 1) * W ^ (1 - q))) by ring,
      show 2 ^ (q + 1) * γ * u₀ ^ (2 * p - 1) * ((1 / q - 1) * ((W ^ (1 - q)) ^ 2 * W⁻¹) *
          (2 ^ (q + 1) * q * γ * u₀ ^ (2 * p - 1))) = ((1 / q - 1) * q) *
        ((2 ^ (q + 1) * γ * u₀ ^ (2 * p - 1) * W ^ (1 - q)) ^ 2 * W⁻¹) by ring,
      hq_fac, hK_eq,
      show u₀⁻¹ * (2 * (u₀ - u₀ ^ (-3 : ℝ))) = 2 * (u₀⁻¹ * u₀ - u₀⁻¹ * u₀ ^ (-3 : ℝ)) by ring,
      inv_mul_cancel₀ hu₀_pos.ne', hm3,
      show (2 * (u₀ - u₀ ^ (-3 : ℝ))) ^ 2 * W⁻¹ = 4 * ((u₀ - u₀ ^ (-3 : ℝ)) ^ 2 * W⁻¹) by ring,
      hW_fac]
    have hu4_pos : 0 < 1 + u₀ ^ (-4 : ℝ) := by
      have := Real.rpow_pos_of_pos hu₀_pos (-4 : ℝ); positivity
    dsimp [A]; field_simp [hu4_pos.ne']; ring
  have hroots : ∀ᶠ E in 𝓝[>] E₀, uMinusPQ p q γ E < u₀ ∧ u₀ < uPlusPQ p q γ E ∧
      f (uMinusPQ p q γ E) E = 0 ∧ f (uPlusPQ p q γ E) E = 0 ∧
      ∀ u ∈ Ioo (uMinusPQ p q γ E) (uPlusPQ p q γ E), 0 < f u E := by
    filter_upwards [self_mem_nhdsWithin] with E (hE : E₀ < E)
    obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp_neg hq hγ hE
    obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp_neg hq hγ hE
    have hzero : ∀ {v : ℝ}, 0 < v → energyWellPQ p q γ v = E → f v E = 0 := fun {v} hv hvE ↦ by
      have hw : 0 < v ^ 2 + v ^ (-2 : ℝ) := by
        have := Real.rpow_pos_of_pos hv (-2 : ℝ); positivity
      have hB_eq : B (v, E) = (v ^ 2 + v ^ (-2 : ℝ)) ^ q := by
        dsimp [B]; rw [← hvE, energyWellPQ_def]; field_simp [hp_neg.ne, hq_pos.ne']; ring
      dsimp [f]; rw [hB_eq, ← Real.rpow_mul hw.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      ring
    refine ⟨hum_lt, hup_gt, hzero hum_pos hum_eq,
      hzero (hum_pos.trans (hum_lt.trans hup_gt)) hup_eq, fun u hu ↦ ?_⟩
    have hu_pos := hum_pos.trans hu.1
    have hlt_well := ((energyWellPQ_lt_and_eq_iff hp_neg hq hγ hE hu_pos).1).mpr hu
    have hw : 0 < u ^ 2 + u ^ (-2 : ℝ) := by
      have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
    have hB_lt : (u ^ 2 + u ^ (-2 : ℝ)) ^ q < B (u, E) := by
      have hB_well : B (u, E) = q * (E - energyWellPQ p q γ u) + (u ^ 2 + u ^ (-2 : ℝ)) ^ q := by
        dsimp [B]; rw [energyWellPQ_def]; field_simp [hp_neg.ne, hq_pos.ne']; ring
      rw [hB_well]; linarith [mul_pos hq_pos (sub_pos.mpr hlt_well)]
    have h1q := Real.rpow_lt_rpow (by positivity) hB_lt (one_div_pos.mpr hq_pos)
    rw [← Real.rpow_mul hw.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1q
    dsimp [f]; linarith
  have hlim := lemma_6_4_of_c2_on (f := f) (g := fun _ _ ↦ 1) isOpen_Ioo isOpen_Ioo
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hf_c2
    (Filter.Eventually.of_forall fun _ ↦ continuousOn_const) continuousAt_const hA_pos hddf0
    (tendsto_uMinusPQ_nhdsGT_minEnergy hp_neg hq hγ)
    (tendsto_uPlusPQ_nhdsGT_minEnergy hp_neg hq hγ) hroots
  rw [one_mul] at hlim
  exact hlim.congr fun E ↦ by
    rw [periodThetaPQ_def]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [f, B]; simp [one_div]

/-- Limit $\lim_{E \to (E_\gamma^*)^+} \Theta_p(\gamma, E) =
\pi / \sqrt{(2 - 2p) + (2 + 2p) u_\gamma^{-4}}$ for $p \le -1$ and $\gamma > 0$. -/
theorem tendsto_periodThetaP_E_nhdsGT_minEnergy {p γ : ℝ} (hp : p ≤ -1) (hγ : 0 < γ) :
    let uγ := uCritP p γ
    Tendsto (fun E ↦ periodThetaP p γ E) (𝓝[>] (minEnergyP p γ))
      (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * uγ ^ (-4 : ℝ)))) := by
  have h := tendsto_periodThetaPQ_E_nhdsGT_minEnergy hp le_rfl hγ
  dsimp only at h ⊢
  rw [show (2 * (1 : ℝ) - 2) * (1 - (uCritPQ p 1 γ) ^ (-4 : ℝ)) ^ 2 /
      (1 + (uCritPQ p 1 γ) ^ (-4 : ℝ)) = 0 by ring, add_zero, minEnergyPQ_one, uCritPQ_one] at h
  exact h.congr fun E ↦ periodThetaPQ_one p γ E

/-! ### Part 2: Bundled Statements of Theorem 6.3 and Theorem 3.1 -/

/-- Bundled statement of continuity, parameter continuity, and all boundary asymptotic limits
of the $q$-weighted period functions $\Theta_{p, q}$ and $\Theta_{p, q}\{\cdot, \cdot\}$ for
$p \le -1$ and $q \ge 1$. -/
theorem theorem_6_3 {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    ContinuousOn (Function.uncurry (periodThetaPQ p q)) (periodDomainBarD1 p q) ∧
      ContinuousOn (Function.uncurry (periodThetaPQBrace p q)) periodDomainD2 ∧
      (∀ γ E, ContinuousOn (fun p' ↦ periodThetaPQ p' q γ E)
        {p' | p' ≤ -1 ∧ (γ, E) ∈ periodDomainBarD1 p' q}) ∧
      (∀ γ E, ContinuousOn (fun q' ↦ periodThetaPQ p q' γ E)
        {q' | 1 ≤ q' ∧ (γ, E) ∈ periodDomainBarD1 p q'}) ∧
      (∀ {α r : ℝ}, (α, r) ∈ periodDomainD2 →
        Tendsto (fun p' ↦ periodThetaPQBrace p' q α r) atBot
          (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2)))))) ∧
      (∀ {α r : ℝ}, (α, r) ∈ periodDomainD2 →
        Tendsto (fun q' ↦ periodThetaPQBrace p q' α r) atTop
          (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2)))))) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        Tendsto (periodThetaPQBrace p q α) (𝓝[>] 1)
          (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * α ^ 2 +
            (2 * q - 2) * (1 - α ^ 2) ^ 2 / (1 + α ^ 2))))) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        Tendsto (periodThetaPQBrace p q α) atTop (𝓝 (Real.pi / 2))) ∧
      (∀ {E : ℝ}, (2 : ℝ) ^ q / q < E →
        Tendsto (fun γ ↦ periodThetaPQ p q γ E) (𝓝[>] 0) (𝓝 (Real.pi / 2))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        Tendsto (fun E ↦ periodThetaPQ p q γ E) atTop (𝓝 (Real.pi / 2))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        Tendsto (fun E ↦ periodThetaPQ p q γ E) (𝓝[>] (minEnergyPQ p q γ))
          (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * (uCritPQ p q γ) ^ (-4 : ℝ) +
            (2 * q - 2) * (1 - (uCritPQ p q γ) ^ (-4 : ℝ)) ^ 2 /
              (1 + (uCritPQ p q γ) ^ (-4 : ℝ)))))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        1 < uCritPQ p q γ ∧
          (uCritPQ p q γ) ^ (2 - 2 * p) - (uCritPQ p q γ) ^ (-2 - 2 * p) =
            2 ^ q * γ * ((uCritPQ p q γ) ^ 2 + (uCritPQ p q γ) ^ (-2 : ℝ)) ^ (1 - q)) :=
  ⟨continuousOn_periodThetaPQ hp hq, continuousOn_periodThetaPQBrace hp hq,
    fun _ _ ↦ continuousOn_periodThetaPQ_p hq, fun _ _ ↦ continuousOn_periodThetaPQ_q hp,
    fun h ↦ tendsto_periodThetaPQBrace_p_atBot hq h,
    fun h ↦ tendsto_periodThetaPQBrace_q_atTop hp h,
    fun hα0 hα1 ↦ tendsto_periodThetaPQBrace_r_nhdsGT_one hp hq hα0 hα1,
    fun hα0 hα1 ↦ tendsto_periodThetaPQBrace_r_atTop hp hq hα0 hα1,
    fun hE ↦ tendsto_periodThetaPQ_gamma_nhdsGT_zero hp hq hE,
    fun hγ ↦ tendsto_periodThetaPQ_E_atTop hp hq hγ,
    fun hγ ↦ tendsto_periodThetaPQ_E_nhdsGT_minEnergy hp hq hγ,
    fun hγ ↦ ⟨(uCritPQ_spec (by linarith) hq hγ).1, uCritPQ_rpow_sub_eq (by linarith) hq hγ⟩⟩

/-- Bundled statement of continuity, parameter continuity, boundary asymptotic limits, and
$\pi / 2$ special values of the unweighted period functions $\Theta_p$ and
$\Theta_p\{\cdot, \cdot\}$ for $p \le -1$. -/
theorem theorem_3_1 {p : ℝ} (hp : p ≤ -1) :
    ContinuousOn (Function.uncurry (periodThetaP p)) (periodDomainD1 p) ∧
      ContinuousOn (Function.uncurry (periodThetaPBrace p)) periodDomainD2 ∧
      (∀ γ E, ContinuousOn (fun p' ↦ periodThetaP p' γ E)
        {p' | p' ≤ -1 ∧ (γ, E) ∈ periodDomainD1 p'}) ∧
      (∀ {α r : ℝ}, (α, r) ∈ periodDomainD2 →
        Tendsto (fun p' ↦ periodThetaPBrace p' α r) atBot
          (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2)))))) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        Tendsto (periodThetaPBrace p α) (𝓝[>] 1)
          (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * α ^ 2)))) ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        Tendsto (periodThetaPBrace p α) atTop (𝓝 (Real.pi / 2))) ∧
      (∀ {E : ℝ}, 2 < E →
        Tendsto (fun γ ↦ periodThetaP p γ E) (𝓝[>] 0) (𝓝 (Real.pi / 2))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        Tendsto (fun E ↦ periodThetaP p γ E) atTop (𝓝 (Real.pi / 2))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        Tendsto (fun E ↦ periodThetaP p γ E) (𝓝[>] (minEnergyP p γ))
          (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * (uCritP p γ) ^ (-4 : ℝ))))) ∧
      (∀ {γ : ℝ}, 0 < γ →
        1 < uCritP p γ ∧ (uCritP p γ) ^ (2 - 2 * p) - (uCritP p γ) ^ (-2 - 2 * p) = 2 * γ) ∧
      (∀ {γ E : ℝ}, (γ, E) ∈ periodDomainD1 (-1) → periodThetaP (-1) γ E = Real.pi / 2) ∧
      (∀ {r : ℝ}, 1 < r → periodThetaPBrace p 1 r = Real.pi / 2) :=
  ⟨continuousOn_periodThetaP hp, continuousOn_periodThetaPBrace hp,
    fun _ _ ↦ continuousOn_periodThetaP_p,
    fun h ↦ tendsto_periodThetaPBrace_p_atBot h,
    fun hα0 hα1 ↦ tendsto_periodThetaPBrace_r_nhdsGT_one hp hα0 hα1,
    fun hα0 hα1 ↦ tendsto_periodThetaPBrace_r_atTop hp hα0 hα1,
    fun hE ↦ tendsto_periodThetaP_gamma_nhdsGT_zero hp hE,
    fun hγ ↦ tendsto_periodThetaP_E_atTop hp hγ,
    fun hγ ↦ tendsto_periodThetaP_E_nhdsGT_minEnergy hp hγ,
    fun hγ ↦ ⟨(uCritPQ_spec (by linarith) le_rfl hγ).1, uCritP_rpow_sub_eq (by linarith) hγ⟩,
    fun h ↦ periodThetaP_neg_one h,
    fun hr ↦ periodThetaPBrace_one_left (by linarith) hr⟩

end Papers.arxiv_2405_04301
