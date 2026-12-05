module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.DifferenceFunction
public import Papers.arxiv_2409_05362.SingularPoints

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Directional Limits and Sign Regions of the Difference Function

This module formalizes Sections 4.2b and 4.3 of Imoto and Deguchi (`arXiv:2409.05362v1`):

- Values and continuity of `diffP` at $\lambda_1^{*J_1}$ (`diffP_lambdaStar`,
  `tendsto_diffP_lambdaStar`).
- Directional limits of `mu2Tan`, `mu2`, and `diffP` at each singular point $K^{J_1}$, at $0^+$,
  and at $(\pi/2)^-$ (`tendsto_mu2Tan_singularK_left`, `tendsto_mu2Tan_singularK_right`,
  `tendsto_mu2_singularK_left`, `tendsto_mu2_singularK_right`, `tendsto_diffP_singularK_left`,
  `tendsto_diffP_singularK_right`, `tendsto_mu2_zero_right`, `tendsto_diffP_zero_right`,
  `tendsto_mu2_pi_div_two_left`, `tendsto_diffP_pi_div_two_left`).
- Sign regions of $P(\mu_1) + \pi/2$ on $(K^{J_1}, \lambda_1^{*J_1})$,
  $(\lambda_1^{*J_1}, K^{J_1+1})$, and $(K^{(N-1)/2}, \pi/2)$ (`diffP_gt_neg_pi_div_two_of_mem`,
  `diffP_lt_neg_pi_div_two_of_mem`, `diffP_gt_neg_pi_div_two_top`).
- Explicit counterexample and swapped-interval witnesses refuting the Section 4.3 region
  inequalities (`erratum_diffP_region_counterexample`, `erratum_diffP_swapped_intervals_witness`).
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma neg_one_zpow_ne (m : ℤ) : (-1 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)

/-! ## Section 4.2b: Directional Limits of `mu2` and `diffP` -/

/-- At $\mu_1 = \lambda_1^{*J_1}$ for $J_1 = m + 1/2$ with $0 \le m$ and $m + 1 < N / 2$,
we have $\lambda_1^{*J_1} \in (0, \pi/2)$, `mu2TanDen N ζ (lambdaStar N ζ J₁) ≠ 0`,
$\mu_2(\lambda_1^{*J_1}) = \lambda_1^{*J_1} - \pi/2$, and $P(\lambda_1^{*J_1}) = -\pi/2$. -/
theorem diffP_lambdaStar {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    lambdaStar N ζ J₁ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      mu2TanDen N ζ (lambdaStar N ζ J₁) ≠ 0 ∧
      mu2 N ζ (lambdaStar N ζ J₁) = lambdaStar N ζ J₁ - Real.pi / 2 ∧
      diffP N ζ (lambdaStar N ζ J₁) = -Real.pi / 2 := by
  intro J₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ_lo : 0 < Real.pi / N * (J₁ + 1 / 2) := by
    have : 0 < J₁ + 1 / 2 := by dsimp [J₁]; linarith
    positivity
  have hθ_hi : Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]; dsimp [J₁]; nlinarith [Real.pi_pos]
  have hmu_pos : 0 < lambdaStar N ζ J₁ := by
    rw [lambdaStar_def]
    exact Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1 (tan_pos_Ioo hθ_lo hθ_hi))
  have hmu_lt : lambdaStar N ζ J₁ < Real.pi / 2 := lambdaStar_lt_pi_div_two N ζ J₁
  have hA : phaseA N ζ (lambdaStar N ζ J₁) = ((m + 1 : ℤ) : ℝ) * Real.pi := by
    rw [phaseA_lambdaStar hN hζ (by linarith [Real.pi_pos, hθ_lo]) hθ_hi]
    push_cast; dsimp [J₁]; ring
  have hsinA : Real.sin (phaseA N ζ (lambdaStar N ζ J₁)) = 0 := by
    rw [hA, Real.sin_int_mul_pi]
  have hcosA : Real.cos (phaseA N ζ (lambdaStar N ζ J₁)) = (-1 : ℝ) ^ (m + 1) := by
    rw [hA, Real.cos_int_mul_pi]
  have hsin_ne : Real.sin (lambdaStar N ζ J₁) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hmu_pos (by linarith)).ne'
  have hcos_ne : Real.cos (lambdaStar N ζ J₁) ≠ 0 :=
    (cos_pos_Ioo (by linarith [Real.pi_pos]) hmu_lt).ne'
  have htan_pos : 0 < Real.tan (lambdaStar N ζ J₁) := tan_pos_Ioo hmu_pos hmu_lt
  have hden : mu2TanDen N ζ (lambdaStar N ζ J₁) ≠ 0 := by
    rw [mu2TanDen_def, hsinA, hcosA, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero htan_pos.ne' (tanh_mem_Ioo hζ).1.ne')
      (neg_one_zpow_ne (m + 1)))
  have hmu2Tan : mu2Tan N ζ (lambdaStar N ζ J₁) = Real.tan (lambdaStar N ζ J₁ - Real.pi / 2) := by
    rw [mu2Tan_def, hsinA, hcosA, Real.tan_eq_sin_div_cos (lambdaStar N ζ J₁ - Real.pi / 2),
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.tan_eq_sin_div_cos]
    have htne := (tanh_mem_Ioo hζ).1.ne'
    have hzne := neg_one_zpow_ne (m + 1)
    field_simp [hsin_ne, hcos_ne, htne, hzne]
    ring
  have hmu2 : mu2 N ζ (lambdaStar N ζ J₁) = lambdaStar N ζ J₁ - Real.pi / 2 := by
    rw [mu2_def, hmu2Tan, Real.arctan_tan (by linarith) (by linarith)]
  refine ⟨⟨hmu_pos, hmu_lt⟩, hden, hmu2, ?_⟩
  rw [diffP_def, hmu2]; ring

/-- As $\mu_1 \to \lambda_1^{*J_1}$, `diffP N ζ μ₁` converges to $-\pi/2$. -/
theorem tendsto_diffP_lambdaStar {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    Tendsto (diffP N ζ) (𝓝 (lambdaStar N ζ ((m : ℝ) + 1 / 2))) (𝓝 (-Real.pi / 2)) := by
  obtain ⟨hmem, hden, _, hval⟩ := diffP_lambdaStar hN hζ hm hmN
  have hcont := (hasDerivAt_diffP (N := N) hζ
    (cos_pos_Ioo (by linarith [Real.pi_pos, hmem.1]) hmem.2).ne' hden).continuousAt
  have ht := hcont.tendsto
  rwa [hval] at ht

/-- Positivity of the sign-adjusted `mu2Tan` numerator and continuity of numerator and denominator
at `singularK N ζ ((m : ℝ) + 1 / 2)`. -/
lemma singularK_num_pos_and_cont {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let J₁ := (m : ℝ) + 1 / 2
    let K := singularK N ζ J₁
    let num := fun μ ↦ Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ)
    K ∈ Set.Ioo 0 (Real.pi / 2) ∧ 0 < (-1 : ℝ) ^ m * num K ∧
      ContinuousAt (fun μ ↦ (-1 : ℝ) ^ m * num μ) K ∧
      ContinuousAt (fun μ ↦ (-1 : ℝ) ^ m * mu2TanDen N ζ μ) K := by
  intro J₁ K num
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hKmem, hKzero⟩ := singularK_spec hN hζ hm hmN
  have hK02 : K ∈ Set.Ioo 0 (Real.pi / 2) := (singularK_mem_Ioo hN hζ hm hmN).2
  have hK_in : K ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hK02.1], hK02.2⟩
  have hθ_hi : Real.pi * J₁ / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]; dsimp [J₁]; nlinarith [Real.pi_pos]
  have hθ_lo : -Real.pi / 2 < Real.pi / N * (J₁ - 1 + 1 / 2) ∧
      Real.pi / N * (J₁ - 1 + 1 / 2) < Real.pi / 2 := by
    rw [show J₁ - 1 + 1 / 2 = (m : ℝ) by dsimp [J₁]; ring]
    have hpos : 0 < Real.pi / N * (m : ℝ) := by positivity
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos two_pos]
    nlinarith [Real.pi_pos]
  have hA_lo : (m : ℝ) * Real.pi < phaseA N ζ K := by
    have hlo_A : phaseA N ζ (lambdaStar N ζ (J₁ - 1)) = (m : ℝ) * Real.pi := by
      rw [phaseA_lambdaStar hNpos_nat hζ hθ_lo.1 hθ_lo.2]
      dsimp [J₁]; ring
    have hlt := strictMonoOn_phaseA hNpos_nat hζ
      ⟨lambdaStar_gt_neg_pi_div_two N ζ _, lambdaStar_lt_pi_div_two N ζ _⟩ hK_in hKmem.1
    linarith
  have hA_hi : phaseA N ζ K < (m : ℝ) * Real.pi + Real.pi / 2 := by
    have hθ_pos : 0 < Real.pi * J₁ / N :=
      div_pos (mul_pos Real.pi_pos (by dsimp [J₁]; linarith)) hNpos
    have h0_A : phaseA N ζ (Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * J₁ / N))) =
        (m : ℝ) * Real.pi + Real.pi / 2 := by
      rw [phaseA_arctan_tanh_mul_tan (N := N) hζ (by linarith [Real.pi_pos, hθ_pos]) hθ_hi]
      dsimp [J₁]; field_simp [hNpos.ne']
    have hlt := strictMonoOn_phaseA hNpos_nat hζ hK_in
      ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hKmem.2
    linarith
  have hcosK : 0 < (-1 : ℝ) ^ m * Real.cos (phaseA N ζ K) := by
    have hc := cos_pos_Ioo (by linarith [Real.pi_pos])
      (by linarith : phaseA N ζ K - (m : ℝ) * Real.pi < Real.pi / 2)
    rw [← sub_add_cancel (phaseA N ζ K) ((m : ℝ) * Real.pi), Real.cos_add_int_mul_pi,
      ← mul_assoc, ← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]
    simpa using hc
  have hsinK : Real.sin (phaseA N ζ K) = Real.tan K * Real.tanh ζ * Real.cos (phaseA N ζ K) := by
    rw [mu2TanDen_def] at hKzero; linarith
  have hnum_pos : 0 < (-1 : ℝ) ^ m * num K := by
    have hEq : (-1 : ℝ) ^ m * num K =
        (1 + Real.tan K ^ 2) * Real.tanh ζ * ((-1 : ℝ) ^ m * Real.cos (phaseA N ζ K)) := by
      dsimp [num]; rw [hsinK]; ring
    rw [hEq]
    exact mul_pos (mul_pos (by positivity) (tanh_mem_Ioo hζ).1) hcosK
  have hcont_num : ContinuousOn (fun μ ↦ (-1 : ℝ) ^ m * num μ)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    have htan : ContinuousOn Real.tan (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
      Real.continuousOn_tan.mono fun _ hμ ↦ (cos_pos_Ioo hμ.1 hμ.2).ne'
    exact continuousOn_const.mul
      ((htan.mul (Real.continuous_sin.comp_continuousOn (continuousOn_phaseA hζ))).add
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn (continuousOn_phaseA hζ))))
  have hcont_den : ContinuousOn (fun μ ↦ (-1 : ℝ) ^ m * mu2TanDen N ζ μ)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    continuousOn_const.mul (continuousOn_mu2TanDen hζ)
  exact ⟨hK02, hnum_pos,
    hcont_num.continuousAt (Ioo_mem_nhds hK_in.1 hK_in.2),
    hcont_den.continuousAt (Ioo_mem_nhds hK_in.1 hK_in.2)⟩

/-- Left limit at the singular point $K^{J_1}$:
$\lim_{\mu_1 \uparrow K^{J_1}} \tan\mu_2(\mu_1) = -\infty$. -/
theorem tendsto_mu2Tan_singularK_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    Tendsto (mu2Tan N ζ) (𝓝[<] singularK N ζ ((m : ℝ) + 1 / 2)) atBot := by
  set J₁ := (m : ℝ) + 1 / 2
  set K := singularK N ζ J₁
  obtain ⟨_, hnum_pos, hcont_num, hcont_den⟩ := singularK_num_pos_and_cont hN hζ hm hmN
  obtain ⟨hKmem, hKzero⟩ := singularK_spec hN hζ hm hmN
  have hden_lim : Tendsto (fun μ ↦ (-1 : ℝ) ^ m * mu2TanDen N ζ μ) (𝓝[<] K) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := hcont_den.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio K))
      rwa [hKzero, mul_zero] at ht
    · filter_upwards [Ioo_mem_nhdsLT hKmem.1] with μ hμ
      exact mu2TanDen_sign_left hN hζ hm hmN hμ
  have hEq : mu2Tan N ζ = fun μ ↦ ((-1 : ℝ) ^ m *
      (Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ))) *
      ((-1 : ℝ) ^ m * mu2TanDen N ζ μ)⁻¹ := by
    funext μ
    rw [mu2Tan_def, mu2TanDen_def, mul_inv, div_eq_mul_inv]
    calc (Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ)) *
          (Real.sin (phaseA N ζ μ) - Real.tan μ * Real.tanh ζ * Real.cos (phaseA N ζ μ))⁻¹
        = ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m)⁻¹) *
          ((Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ)) *
            (Real.sin (phaseA N ζ μ) - Real.tan μ * Real.tanh ζ *
              Real.cos (phaseA N ζ μ))⁻¹) := by
          rw [mul_inv_cancel₀ (neg_one_zpow_ne m), one_mul]
      _ = _ := by ring
  rw [hEq]
  exact (hcont_num.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atBot
    hnum_pos hden_lim.inv_tendsto_nhdsLT_zero

/-- Right limit at the singular point $K^{J_1}$:
$\lim_{\mu_1 \downarrow K^{J_1}} \tan\mu_2(\mu_1) = +\infty$. -/
theorem tendsto_mu2Tan_singularK_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    Tendsto (mu2Tan N ζ) (𝓝[>] singularK N ζ ((m : ℝ) + 1 / 2)) atTop := by
  set J₁ := (m : ℝ) + 1 / 2
  set K := singularK N ζ J₁
  obtain ⟨_, hnum_pos, hcont_num, hcont_den⟩ := singularK_num_pos_and_cont hN hζ hm hmN
  obtain ⟨_, hKzero⟩ := singularK_spec hN hζ hm hmN
  have hKmem := (singularK_mem_Ioo hN hζ hm hmN).1
  have hden_lim : Tendsto (fun μ ↦ (-1 : ℝ) ^ m * mu2TanDen N ζ μ) (𝓝[>] K) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := hcont_den.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi K))
      rwa [hKzero, mul_zero] at ht
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hKmem.2))]
        with μ hμ
      exact mu2TanDen_sign_right hN hζ (by omega) hmN hμ
  have hEq : mu2Tan N ζ = fun μ ↦ ((-1 : ℝ) ^ m *
      (Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ))) *
      ((-1 : ℝ) ^ m * mu2TanDen N ζ μ)⁻¹ := by
    funext μ
    rw [mu2Tan_def, mu2TanDen_def, mul_inv, div_eq_mul_inv]
    calc (Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ)) *
          (Real.sin (phaseA N ζ μ) - Real.tan μ * Real.tanh ζ * Real.cos (phaseA N ζ μ))⁻¹
        = ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m)⁻¹) *
          ((Real.tan μ * Real.sin (phaseA N ζ μ) + Real.tanh ζ * Real.cos (phaseA N ζ μ)) *
            (Real.sin (phaseA N ζ μ) - Real.tan μ * Real.tanh ζ *
              Real.cos (phaseA N ζ μ))⁻¹) := by
          rw [mul_inv_cancel₀ (neg_one_zpow_ne m), one_mul]
      _ = _ := by ring
  rw [hEq]
  exact (hcont_num.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop
    hnum_pos hden_lim.inv_tendsto_nhdsGT_zero

/-- Left limit at $K^{J_1}$: $\lim_{\mu_1 \uparrow K^{J_1}} \mu_2(\mu_1) = -\pi/2$. -/
theorem tendsto_mu2_singularK_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    Tendsto (mu2 N ζ) (𝓝[<] singularK N ζ ((m : ℝ) + 1 / 2)) (𝓝 (-Real.pi / 2)) := by
  have hfun : mu2 N ζ = Real.arctan ∘ mu2Tan N ζ := by funext μ; exact mu2_def N ζ μ
  rw [hfun, neg_div]
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_mu2Tan_singularK_left hN hζ hm hmN)

/-- Right limit at $K^{J_1}$: $\lim_{\mu_1 \downarrow K^{J_1}} \mu_2(\mu_1) = \pi/2$. -/
theorem tendsto_mu2_singularK_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    Tendsto (mu2 N ζ) (𝓝[>] singularK N ζ ((m : ℝ) + 1 / 2)) (𝓝 (Real.pi / 2)) := by
  have hfun : mu2 N ζ = Real.arctan ∘ mu2Tan N ζ := by funext μ; exact mu2_def N ζ μ
  rw [hfun]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_mu2Tan_singularK_right hN hζ hm hmN)

/-- Left limit of `diffP` at $K^{J_1}$:
$\lim_{\mu_1 \uparrow K^{J_1}} P(\mu_1) = -\pi/2 - K^{J_1} < -\pi/2$. -/
theorem tendsto_diffP_singularK_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let K := singularK N ζ ((m : ℝ) + 1 / 2)
    Tendsto (diffP N ζ) (𝓝[<] K) (𝓝 (-Real.pi / 2 - K)) ∧ -Real.pi / 2 - K < -Real.pi / 2 := by
  intro K
  have hfun : diffP N ζ = fun μ ↦ mu2 N ζ μ - μ := by funext μ; exact diffP_def N ζ μ
  have hK0 : 0 < K := (singularK_mem_Ioo hN hζ hm hmN).2.1
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[<] K) (𝓝 K) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [hfun]
  exact ⟨(tendsto_mu2_singularK_left hN hζ hm hmN).sub hid, by linarith⟩

/-- Right limit of `diffP` at $K^{J_1}$:
$\lim_{\mu_1 \downarrow K^{J_1}} P(\mu_1) = \pi/2 - K^{J_1} > -\pi/2$. -/
theorem tendsto_diffP_singularK_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let K := singularK N ζ ((m : ℝ) + 1 / 2)
    Tendsto (diffP N ζ) (𝓝[>] K) (𝓝 (Real.pi / 2 - K)) ∧ -Real.pi / 2 < Real.pi / 2 - K := by
  intro K
  have hfun : diffP N ζ = fun μ ↦ mu2 N ζ μ - μ := by funext μ; exact diffP_def N ζ μ
  have hKpi : K < Real.pi / 2 := (singularK_mem_Ioo hN hζ hm hmN).2.2
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] K) (𝓝 K) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [hfun]
  exact ⟨(tendsto_mu2_singularK_right hN hζ hm hmN).sub hid, by linarith [Real.pi_pos]⟩

/-- Right limit at $0$: $\lim_{\mu_1 \downarrow 0} \mu_2(\mu_1) = \pi/2$. -/
theorem tendsto_mu2_zero_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (mu2 N ζ) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  set mu0 := Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi * (1 / 2) / N))
  have hNpos : (0 : ℝ) < N := by positivity
  have hθ_lo : 0 < Real.pi * (1 / 2) / N := by positivity
  have hθ_hi : Real.pi * (1 / 2) / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]
    nlinarith [Real.pi_pos, show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hmu0 : 0 < mu0 := Real.arctan_pos.mpr (mul_pos (tanh_half_mem_Ioo hζ).1
    (tan_pos_Ioo hθ_lo hθ_hi))
  have hden0 : mu2TanDen N ζ 0 = 0 := by simp [mu2TanDen_def]
  have hcont_den : ContinuousAt (mu2TanDen N ζ) 0 :=
    (continuousOn_mu2TanDen hζ).continuousAt
      (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_div_two_pos)
  have hden_lim : Tendsto (mu2TanDen N ζ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := hcont_den.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hden0] at ht
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hmu0))]
        with μ hμ
      exact mu2TanDen_zero_to_mid_pos hN hζ hμ.1 hμ.2
  have hcont_num : ContinuousAt (fun μ ↦ Real.tan μ * Real.sin (phaseA N ζ μ) +
      Real.tanh ζ * Real.cos (phaseA N ζ μ)) 0 := by
    have htan : ContinuousOn Real.tan (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
      Real.continuousOn_tan.mono fun _ hμ ↦ (cos_pos_Ioo hμ.1 hμ.2).ne'
    have hcon : ContinuousOn (fun μ ↦ Real.tan μ * Real.sin (phaseA N ζ μ) +
        Real.tanh ζ * Real.cos (phaseA N ζ μ)) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
      (htan.mul (Real.continuous_sin.comp_continuousOn (continuousOn_phaseA hζ))).add
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn (continuousOn_phaseA hζ)))
    exact hcon.continuousAt (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_div_two_pos)
  have hnum_lim : Tendsto (fun μ ↦ Real.tan μ * Real.sin (phaseA N ζ μ) +
      Real.tanh ζ * Real.cos (phaseA N ζ μ)) (𝓝[>] 0) (𝓝 (Real.tanh ζ)) := by
    have ht := hcont_num.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.tan_zero, phaseA_zero] using ht
  have hmu2Tan : Tendsto (mu2Tan N ζ) (𝓝[>] 0) atTop := by
    have hfun : mu2Tan N ζ = fun μ ↦ (Real.tan μ * Real.sin (phaseA N ζ μ) +
        Real.tanh ζ * Real.cos (phaseA N ζ μ)) * (mu2TanDen N ζ μ)⁻¹ := by
      funext μ; rw [mu2Tan_def, mu2TanDen_def, div_eq_mul_inv]
    rw [hfun]
    exact hnum_lim.pos_mul_atTop (tanh_mem_Ioo hζ).1 hden_lim.inv_tendsto_nhdsGT_zero
  have hfun2 : mu2 N ζ = Real.arctan ∘ mu2Tan N ζ := by funext μ; exact mu2_def N ζ μ
  rw [hfun2]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmu2Tan

/-- Right limit of `diffP` at $0$: $\lim_{\mu_1 \downarrow 0} P(\mu_1) = \pi/2$. -/
theorem tendsto_diffP_zero_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (diffP N ζ) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hfun : diffP N ζ = fun μ ↦ mu2 N ζ μ - μ := by funext μ; exact diffP_def N ζ μ
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [hfun]
  have hsub := (tendsto_mu2_zero_right hN hζ).sub hid
  rwa [sub_zero] at hsub

/-- Left limit at $\pi/2$ for even $N$: $\lim_{\mu_1 \uparrow \pi/2} \mu_2(\mu_1) = 0$. -/
theorem tendsto_mu2_pi_div_two_left {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (mu2 N ζ) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  rcases hNeven with ⟨r, rfl⟩
  have ht2pos : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have htpos : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have htan : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := Real.tendsto_tan_pi_div_two
  have hdiv : Tendsto (fun μ ↦ Real.tan μ / Real.tanh (ζ / 2)) (𝓝[<] (Real.pi / 2)) atTop := by
    have hmul := (tendsto_const_nhds (x := (Real.tanh (ζ / 2))⁻¹)).pos_mul_atTop
      (inv_pos.mpr ht2pos) htan
    exact hmul.congr fun μ ↦ by ring
  have harc : Tendsto (fun μ ↦ Real.arctan (Real.tan μ / Real.tanh (ζ / 2)))
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hA : Tendsto (phaseA (r + r) ζ) (𝓝[<] (Real.pi / 2)) (𝓝 ((r : ℝ) * Real.pi)) := by
    have hmul := (tendsto_const_nhds (x := ((r + r : ℕ) : ℝ))).mul harc
    have heq : ((r + r : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi := by push_cast; ring
    rw [heq] at hmul
    exact hmul.congr fun μ ↦ (phaseA_def (r + r) ζ μ).symm
  have hsinA : Tendsto (fun μ ↦ Real.sin (phaseA (r + r) ζ μ)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := Real.continuous_sin.continuousAt.tendsto.comp hA
    rwa [Real.sin_nat_mul_pi] at h
  have hcosA : Tendsto (fun μ ↦ Real.cos (phaseA (r + r) ζ μ))
      (𝓝[<] (Real.pi / 2)) (𝓝 ((-1 : ℝ) ^ r)) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp hA
    rwa [Real.cos_nat_mul_pi] at h
  have hcos_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have htanA : Tendsto (fun μ ↦ Real.tan (phaseA (r + r) ζ μ)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := (hsinA.div hcosA hcos_ne).congr fun μ ↦ (Real.tan_eq_sin_div_cos _).symm
    rwa [zero_div] at h
  have htanA_div : Tendsto (fun μ ↦ Real.tan (phaseA (r + r) ζ μ) / Real.tan μ)
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := htanA.div_atTop htan
  have htz_div : Tendsto (fun μ ↦ Real.tanh ζ / Real.tan μ)
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := tendsto_const_nhds.div_atTop htan
  have hrat : Tendsto (fun μ ↦ (Real.tan (phaseA (r + r) ζ μ) + Real.tanh ζ / Real.tan μ) /
      (Real.tan (phaseA (r + r) ζ μ) / Real.tan μ - Real.tanh ζ))
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := (htanA.add htz_div).div (htanA_div.sub tendsto_const_nhds) (by linarith)
    rw [add_zero, zero_sub, zero_div] at h
    exact h
  have hmu2Tan : Tendsto (mu2Tan (r + r) ζ) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    refine hrat.congr' ?_
    filter_upwards [htan (Ioi_mem_atTop 0),
      hcosA.eventually_ne hcos_ne] with μ htan_pos hcos_ne'
    have htan_ne : Real.tan μ ≠ 0 := (Set.mem_Ioi.mp htan_pos).ne'
    rw [mu2Tan_def, Real.tan_eq_sin_div_cos (phaseA (r + r) ζ μ)]
    field_simp [htan_ne, hcos_ne']
  have hfun2 : mu2 (r + r) ζ = Real.arctan ∘ mu2Tan (r + r) ζ := by
    funext μ; exact mu2_def (r + r) ζ μ
  rw [hfun2]
  have hres := Real.continuous_arctan.continuousAt.tendsto.comp hmu2Tan
  rwa [Real.arctan_zero] at hres

/-- Left limit of `diffP` at $\pi/2$ for even $N$:
$\lim_{\mu_1 \uparrow \pi/2} P(\mu_1) = -\pi/2$. -/
theorem tendsto_diffP_pi_div_two_left {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (diffP N ζ) (𝓝[<] (Real.pi / 2)) (𝓝 (-Real.pi / 2)) := by
  have hfun : diffP N ζ = fun μ ↦ mu2 N ζ μ - μ := by funext μ; exact diffP_def N ζ μ
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [hfun]
  have hsub := (tendsto_mu2_pi_div_two_left hN hNeven hζ).sub hid
  rwa [zero_sub, ← neg_div] at hsub

/-! ## Section 4.3: Sign Regions of `diffP + \pi/2` and Erratum Counterexamples -/

/-- On $(K^{J_1}, \lambda_1^{*J_1})$ (for $1/2 \le J_1 < (N-1)/2$), $P(\mu_1) > -\pi/2$,
i.e., $\mu_1 - \mu_2 < \pi/2$. -/
theorem diffP_gt_neg_pi_div_two_of_mem {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) {μ₁ : ℝ}
    (hμ : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2)) (lambdaStar N ζ ((m : ℝ) + 1 / 2))) :
    -Real.pi / 2 < diffP N ζ μ₁ := by
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hmN' : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by linarith
  have hK1 := (singularK_lt_lambdaStar_lt_singularK hN hNeven hζ hm hmN).2
  have hsub := singularK_interval_Ioo_subset hN hNeven hζ hm hmN'
  have hden : ∀ μ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2),
      mu2TanDen N ζ μ ≠ 0 :=
    fun μ h ↦ (mu2TanDen_ne_zero_on_Ioo hN hNeven hζ hm hmN' h).2
  have hanti := strictAntiOn_diffP hNpos hζ hsub hden
  have hite : (if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) =
      singularK N ζ ((m : ℝ) + 3 / 2) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hmN h
  have hμ_in : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) :=
    ⟨hμ.1, by rw [hite]; exact lt_trans hμ.2 hK1⟩
  have hl_in : lambdaStar N ζ ((m : ℝ) + 1 / 2) ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) :=
    ⟨lt_trans hμ.1 hμ.2, by rw [hite]; exact hK1⟩
  have hval := (diffP_lambdaStar hNpos hζ hm hmN).2.2.2
  linarith [hanti hμ_in hl_in hμ.2]

/-- On $(\lambda_1^{*J_1}, K^{J_1 + 1})$ (for $1/2 \le J_1 < (N-1)/2$), $P(\mu_1) < -\pi/2$,
i.e., $\mu_1 - \mu_2 > \pi/2$. -/
theorem diffP_lt_neg_pi_div_two_of_mem {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) {μ₁ : ℝ}
    (hμ : μ₁ ∈ Set.Ioo (lambdaStar N ζ ((m : ℝ) + 1 / 2)) (singularK N ζ ((m : ℝ) + 3 / 2))) :
    diffP N ζ μ₁ < -Real.pi / 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN
  have hmN' : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by linarith
  have hK0_lt := (singularK_lt_lambdaStar_lt_singularK hN hNeven hζ hm hmN).1
  have hsub := singularK_interval_Ioo_subset hN hNeven hζ hm hmN'
  have hden : ∀ μ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2),
      mu2TanDen N ζ μ ≠ 0 :=
    fun μ h ↦ (mu2TanDen_ne_zero_on_Ioo hN hNeven hζ hm hmN' h).2
  have hanti := strictAntiOn_diffP hNpos hζ hsub hden
  have hite : (if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) =
      singularK N ζ ((m : ℝ) + 3 / 2) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hmN h
  have hl_in : lambdaStar N ζ ((m : ℝ) + 1 / 2) ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) :=
    ⟨hK0_lt, by rw [hite]; exact lt_trans hμ.1 hμ.2⟩
  have hμ_in : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) :=
    ⟨lt_trans hK0_lt hμ.1, by rw [hite]; exact hμ.2⟩
  have hval := (diffP_lambdaStar hNpos hζ hm hmN).2.2.2
  linarith [hanti hl_in hμ_in hμ.1]

/-- On the top interval $(K^{(N-1)/2}, \pi/2)$, $P(\mu_1) > -\pi/2$. -/
theorem diffP_gt_neg_pi_div_two_top {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {μ₁ : ℝ}
    (hμ : μ₁ ∈ Set.Ioo (singularK N ζ (((N : ℝ) - 1) / 2)) (Real.pi / 2)) :
    -Real.pi / 2 < diffP N ζ μ₁ := by
  rcases hNeven with ⟨r, rfl⟩
  have hr : 1 ≤ r := by omega
  set m : ℤ := (r : ℤ) - 1
  have hm : 0 ≤ m := by dsimp [m]; omega
  have hmN : (m : ℝ) + 1 / 2 ≤ (((r + r : ℕ) : ℝ) - 1) / 2 := by
    dsimp [m]; push_cast; linarith
  have hnot : ¬ ((m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2) := by
    dsimp [m]; push_cast; linarith
  have hJ : ((m : ℝ) + 1 / 2) = (((r + r : ℕ) : ℝ) - 1) / 2 := by
    dsimp [m]; push_cast; ring
  have hμ' : μ₁ ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2)) (Real.pi / 2) := by
    rwa [hJ]
  have hsub := singularK_interval_Ioo_subset hN ⟨r, rfl⟩ hζ hm hmN
  have hden : ∀ μ ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2),
      mu2TanDen (r + r) ζ μ ≠ 0 :=
    fun μ h ↦ (mu2TanDen_ne_zero_on_Ioo hN ⟨r, rfl⟩ hζ hm hmN h).2
  have hanti := strictAntiOn_diffP (lt_of_lt_of_le Nat.zero_lt_two hN) hζ hsub hden
  set y := (μ₁ + Real.pi / 2) / 2
  have hy_lo : μ₁ < y := by dsimp [y]; linarith [hμ'.2]
  have hy_hi : y < Real.pi / 2 := by dsimp [y]; linarith [hμ'.2]
  have hite : (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
      then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) = Real.pi / 2 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hμ_in : μ₁ ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
    rw [hite]; exact hμ'
  have hy_in : y ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
        then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
    rw [hite]; exact ⟨lt_trans hμ'.1 hy_lo, hy_hi⟩
  have hlim := tendsto_diffP_pi_div_two_left (lt_of_lt_of_le Nat.zero_lt_two hN) ⟨r, rfl⟩ hζ
  have hle : -Real.pi / 2 ≤ diffP (r + r) ζ y := by
    refine le_of_tendsto hlim ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hy_hi)) self_mem_nhdsWithin]
      with z hz
    have hz_in : z ∈ Set.Ioo (singularK (r + r) ζ ((m : ℝ) + 1 / 2))
        (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
          then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
      rw [hite]; exact ⟨lt_trans hy_in.1 hz.1, hz.2⟩
    exact (hanti hy_in hz_in hz.1).le
  linarith [hanti hμ_in hy_in hy_lo]

/-- Counterexample refuting the literal global inequality $P(\mu_1) < -\pi/2$ for
$\mu_1 \ge \lambda_1^{*J_1}$ and the swapped interval $(\lambda_1^{*J_1}, K^{J_1})$ in
Section 4.3: for $N = 4$, $\zeta = 1$, and $J_1 = 1/2$, we have
$P(\lambda_1^{*1/2}) = -\pi/2$, while $\mu_0 = \arctan(\tanh(1/2)\tan(3\pi/8))$ satisfies
$\lambda_1^{*1/2} < \mu_0$, $\mu_0 \in (K^{3/2}, \pi/2)$, and $P(\mu_0) = 0 > -\pi/2$. -/
theorem erratum_diffP_region_counterexample :
    let μ₀ := Real.arctan (Real.tanh (1 / 2) * Real.tan (3 * Real.pi / 8))
    diffP 4 1 (lambdaStar 4 1 (1 / 2)) = -Real.pi / 2 ∧
      lambdaStar 4 1 (1 / 2) < μ₀ ∧
      μ₀ ∈ Set.Ioo (singularK 4 1 (3 / 2)) (Real.pi / 2) ∧
      diffP 4 1 μ₀ = 0 ∧
      -Real.pi / 2 < diffP 4 1 μ₀ := by
  intro μ₀
  have hdiff_star := (diffP_lambdaStar (N := 4) (by omega) (ζ := 1) one_pos
    (m := 0) le_rfl (by norm_num)).2.2.2
  norm_num at hdiff_star
  have hspec := singularK_spec (N := 4) (by norm_num) (ζ := 1) one_pos
    (m := 1) le_rfl (by norm_num)
  norm_num at hspec
  have hK_lo : singularK 4 1 (3 / 2) < μ₀ := by
    have h := hspec.1.2
    rwa [show Real.pi * (3 / 2 : ℝ) / 4 = 3 * Real.pi / 8 by ring] at h
  have hK_mid := hspec.1.1
  have hstar_lt : lambdaStar 4 1 (1 / 2) < μ₀ := lt_trans hK_mid hK_lo
  have hμ₀_lt : μ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hμ₀_pos : 0 < μ₀ := Real.arctan_pos.mpr
    (mul_pos (tanh_half_mem_Ioo one_pos).1
      (tan_pos_Ioo (by positivity) (by linarith [Real.pi_pos])))
  have hA : phaseA 4 1 μ₀ = 3 * Real.pi / 2 := by
    have h := phaseA_arctan_tanh_mul_tan (N := 4) (ζ := 1) one_pos
      (by linarith [Real.pi_pos] : -Real.pi / 2 < 3 * Real.pi / 8) (by linarith [Real.pi_pos])
    calc phaseA 4 1 μ₀ = (4 : ℝ) * (3 * Real.pi / 8) := h
      _ = 3 * Real.pi / 2 := by ring
  have hsinA : Real.sin (phaseA 4 1 μ₀) = -1 := by
    rw [hA, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hcosA : Real.cos (phaseA 4 1 μ₀) = 0 := by
    rw [hA, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hmu2 : mu2 4 1 μ₀ = μ₀ := by
    rw [mu2_def, mu2Tan_def, hsinA, hcosA, mul_neg_one, mul_zero, add_zero, mul_zero, sub_zero,
      neg_div_neg_eq, div_one, Real.arctan_tan (by linarith [Real.pi_pos]) hμ₀_lt]
  have hdiff0 : diffP 4 1 μ₀ = 0 := by rw [diffP_def, hmu2, sub_self]
  exact ⟨hdiff_star, hstar_lt, ⟨hK_lo, hμ₀_lt⟩, hdiff0, by rw [hdiff0]; linarith [Real.pi_pos]⟩

/-- Explicit witnesses refuting the swapped intervals in Section 4.3 (`arxiv_ver1.tex:897-905`):
for $N = 4, \zeta = 1$, $(\lambda_1^{*1/2}, K^{3/2})$ is nonempty with $P < -\pi/2$ and
$(K^{3/2}, \pi/2)$ is nonempty with $P > -\pi/2$; for $N = 6, \zeta = 1$, both
$(\lambda_1^{*1/2}, K^{3/2})$ and $(K^{3/2}, \lambda_1^{*3/2})$ are nonempty with opposite signs
of $P + \pi/2$, the paper's stated interval $(\lambda_1^{*3/2}, K^{3/2})$ is empty, and
$(K^{1/2}, \lambda_1^{*3/2})$ contains points with $P > -\pi/2$. -/
theorem erratum_diffP_swapped_intervals_witness :
    (Set.Ioo (lambdaStar 4 1 (1 / 2)) (singularK 4 1 (3 / 2))).Nonempty ∧
      (∀ μ₁ ∈ Set.Ioo (lambdaStar 4 1 (1 / 2)) (singularK 4 1 (3 / 2)),
        diffP 4 1 μ₁ < -Real.pi / 2) ∧
      (Set.Ioo (singularK 4 1 (3 / 2)) (Real.pi / 2)).Nonempty ∧
      (∀ μ₁ ∈ Set.Ioo (singularK 4 1 (3 / 2)) (Real.pi / 2),
        -Real.pi / 2 < diffP 4 1 μ₁) ∧
      (Set.Ioo (lambdaStar 6 1 (1 / 2)) (singularK 6 1 (3 / 2))).Nonempty ∧
      (∀ μ₁ ∈ Set.Ioo (lambdaStar 6 1 (1 / 2)) (singularK 6 1 (3 / 2)),
        diffP 6 1 μ₁ < -Real.pi / 2) ∧
      (Set.Ioo (singularK 6 1 (3 / 2)) (lambdaStar 6 1 (3 / 2))).Nonempty ∧
      (∀ μ₁ ∈ Set.Ioo (singularK 6 1 (3 / 2)) (lambdaStar 6 1 (3 / 2)),
        -Real.pi / 2 < diffP 6 1 μ₁) ∧
      Set.Ioo (lambdaStar 6 1 (3 / 2)) (singularK 6 1 (3 / 2)) = ∅ ∧
      ∃ μ₁ ∈ Set.Ioo (singularK 6 1 (1 / 2)) (lambdaStar 6 1 (3 / 2)),
        -Real.pi / 2 < diffP 6 1 μ₁ := by
  have h4_int := singularK_lt_lambdaStar_lt_singularK (N := 4) (by norm_num) ⟨2, rfl⟩
    (ζ := 1) one_pos (m := 0) le_rfl (by norm_num)
  norm_num at h4_int
  have h4_top : singularK 4 1 (3 / 2) < Real.pi / 2 := by
    have h := (singularK_mem_Ioo (N := 4) (by norm_num) (ζ := 1) one_pos
      (m := 1) le_rfl (by norm_num)).2.2
    norm_num at h; exact h
  have h6_0 := singularK_lt_lambdaStar_lt_singularK (N := 6) (by norm_num) ⟨3, rfl⟩
    (ζ := 1) one_pos (m := 0) le_rfl (by norm_num)
  norm_num at h6_0
  have h6_1 := singularK_lt_lambdaStar_lt_singularK (N := 6) (by norm_num) ⟨3, rfl⟩
    (ζ := 1) one_pos (m := 1) zero_le_one (by norm_num)
  norm_num at h6_1
  have h6_K0 : singularK 6 1 (1 / 2) = 0 := singularK_one_half (by norm_num) one_pos
  have h6_K0_lt_star : singularK 6 1 (1 / 2) < lambdaStar 6 1 (1 / 2) := by
    have h := h6_0.1; simpa [h6_K0] using h
  refine ⟨Set.nonempty_Ioo.mpr h4_int.2, ?_, Set.nonempty_Ioo.mpr h4_top, ?_,
      Set.nonempty_Ioo.mpr h6_0.2, ?_, Set.nonempty_Ioo.mpr h6_1.1, ?_,
      Set.Ioo_eq_empty (not_lt.mpr h6_1.1.le), ?_⟩
  · intro μ₁ hμ
    have h := diffP_lt_neg_pi_div_two_of_mem (N := 4) (by norm_num) ⟨2, rfl⟩
      (ζ := 1) one_pos (m := 0) le_rfl (by norm_num) (μ₁ := μ₁)
    norm_num at h; exact h hμ.1 hμ.2
  · intro μ₁ hμ
    have h := diffP_gt_neg_pi_div_two_top (N := 4) (by norm_num) ⟨2, rfl⟩
      (ζ := 1) one_pos (μ₁ := μ₁)
    norm_num at h; exact h hμ.1 hμ.2
  · intro μ₁ hμ
    have h := diffP_lt_neg_pi_div_two_of_mem (N := 6) (by norm_num) ⟨3, rfl⟩
      (ζ := 1) one_pos (m := 0) le_rfl (by norm_num) (μ₁ := μ₁)
    norm_num at h; exact h hμ.1 hμ.2
  · intro μ₁ hμ
    have h := diffP_gt_neg_pi_div_two_of_mem (N := 6) (by norm_num) ⟨3, rfl⟩
      (ζ := 1) one_pos (m := 1) zero_le_one (by norm_num) (μ₁ := μ₁)
    norm_num at h; exact h hμ.1 hμ.2
  · set μ₁ := (singularK 6 1 (3 / 2) + lambdaStar 6 1 (3 / 2)) / 2
    have hμ₁_gt : singularK 6 1 (3 / 2) < μ₁ := by dsimp [μ₁]; linarith [h6_1.1]
    have hμ₁_lt : μ₁ < lambdaStar 6 1 (3 / 2) := by dsimp [μ₁]; linarith [h6_1.1]
    have hgt := diffP_gt_neg_pi_div_two_of_mem (N := 6) (by norm_num) ⟨3, rfl⟩
      (ζ := 1) one_pos (m := 1) zero_le_one (by norm_num) (μ₁ := μ₁)
    norm_num at hgt
    exact ⟨μ₁, ⟨lt_trans (lt_trans h6_K0_lt_star h6_0.2) hμ₁_gt, hμ₁_lt⟩,
      hgt hμ₁_gt hμ₁_lt⟩

end Papers.arxiv_2409_05362
