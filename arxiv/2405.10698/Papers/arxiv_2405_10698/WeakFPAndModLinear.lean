module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v1),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.SteadyStateLimits

/-!
# Weak Resetting Fokker-Planck Equations, Density Symmetries, and Mod-Linear Limit

This module formalizes the remaining Section III (`Sec:ProbabilityDensities`) properties of
`arXiv:2405.10698v1`:
1. Weak Dirac-delta Fokker-Planck equations `subeq:FP_resetting_dimensionless1` and
   `subeq:FP_resetting_dimensionless2` for $\tilde{P}_R$ and total weak continuity
   `eq:continuityeq`.
2. Global minimum of $\tilde{P}_D$ at $\tilde{x} = \ell / 2$ and reflection symmetry of
   $\tilde{P}_R$ when $\delta = 1/2$ (`main.tex:364`).
3. Infinite-domain mod-linear resetting reduction ($a = L/2$, $L, h \to \infty$ with fixed slope
   $v = h / a = h / (L - a)$, `main.tex:248`, Ref. [gupta2021]).

## Source correspondence

* Section III (`Sec:ProbabilityDensities`), Eqs. `eq:continuityeq`,
  `eq:FP_dimensionless` (`subeq:FP_resetting_dimensionless1`–`2`), and text lines `248`, `364` of
  `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Weak resetting Fokker-Planck formulation `(9b)`–`(9c)` and continuity `(7)` -/

private lemma resetCurrent_eqOn_1 (p_D ℓ κ δ : ℝ)
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Set.EqOn (resetCurrent p_D ℓ κ δ) (resetCurrent1 p_D ℓ κ δ) (Set.Icc 0 (δ * ℓ)) := by
  intro x hx
  rw [resetCurrent_apply]
  split_ifs with hlt
  · rfl
  · have hxeq : x = δ * ℓ := le_antisymm hx.2 (not_lt.mp hlt)
    rw [hxeq, resetCurrent_apex hℓ.ne' hδ0.ne' (sub_pos.mpr hδ1).ne']

private lemma resetCurrent_eqOn_2 (p_D ℓ κ δ : ℝ) :
    Set.EqOn (resetCurrent p_D ℓ κ δ) (resetCurrent2 p_D ℓ κ δ) (Set.Icc (δ * ℓ) ℓ) := by
  intro x hx
  rw [resetCurrent_apply]
  split_ifs with hlt
  · exact False.elim ((not_lt.mpr hx.1) hlt)
  · rfl

theorem continuous_resetCurrent1 (p_D ℓ κ δ : ℝ) : Continuous (resetCurrent1 p_D ℓ κ δ) := by
  rw [show resetCurrent1 p_D ℓ κ δ =
      fun x ↦ -diffCurrent p_D ℓ x - dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ from
      funext (resetCurrent1_eq p_D ℓ κ δ)]
  exact (continuous_diffCurrent p_D ℓ).neg.sub continuous_const

theorem continuous_resetCurrent2 (p_D ℓ κ δ : ℝ) : Continuous (resetCurrent2 p_D ℓ κ δ) := by
  rw [show resetCurrent2 p_D ℓ κ δ =
      fun x ↦ -diffCurrent p_D ℓ x - dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ from
      funext (resetCurrent2_eq p_D ℓ κ δ)]
  exact (continuous_diffCurrent p_D ℓ).neg.sub continuous_const

theorem hasDerivAt_resetCurrent1 (p_D ℓ κ δ x : ℝ) :
    HasDerivAt (resetCurrent1 p_D ℓ κ δ) (diffDensity p_D ℓ x) x := by
  have hfun : resetCurrent1 p_D ℓ κ δ =
      fun y ↦ -diffCurrent p_D ℓ y - dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ :=
    funext (resetCurrent1_eq p_D ℓ κ δ)
  have hd := ((hasDerivAt_diffCurrent p_D ℓ x).neg).sub_const
    (dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ)
  rw [hfun]
  convert hd using 1
  ring

theorem hasDerivAt_resetCurrent2 (p_D ℓ κ δ x : ℝ) :
    HasDerivAt (resetCurrent2 p_D ℓ κ δ) (diffDensity p_D ℓ x) x := by
  have hfun : resetCurrent2 p_D ℓ κ δ =
      fun y ↦ -diffCurrent p_D ℓ y - dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ :=
    funext (resetCurrent2_eq p_D ℓ κ δ)
  have hd := ((hasDerivAt_diffCurrent p_D ℓ x).neg).sub_const
    (dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ)
  rw [hfun]
  convert hd using 1
  ring

/-- Weak Dirac-delta Fokker-Planck equation combining `subeq:FP_resetting_dimensionless1` and
`subeq:FP_resetting_dimensionless2` against any periodic $C^1$ test function $\varphi$
($\varphi(0) = \varphi(\ell)$):
$\int_0^\ell (\varphi' \tilde{J}_R + \varphi \tilde{P}_D)\,d\tilde{x} - p_D \varphi(0) = 0$. -/
theorem resetDensity_weak_fp {p_D ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 ℓ))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 ℓ, HasDerivAt φ (φ' x) x)
    (hφ'_int : IntervalIntegrable φ' volume 0 ℓ)
    (hφ_per : φ 0 = φ ℓ) :
    (∫ x in (0 : ℝ)..ℓ, (φ' x * resetCurrent p_D ℓ κ δ x + φ x * diffDensity p_D ℓ x)) -
      p_D * φ 0 = 0 := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  have hφ_1 : ContinuousOn φ (Set.Icc 0 (δ * ℓ)) := hφ_cont.mono (Set.Icc_subset_Icc_right hmL)
  have hφ_2 : ContinuousOn φ (Set.Icc (δ * ℓ) ℓ) := hφ_cont.mono (Set.Icc_subset_Icc_left hm0)
  have hφ'_1 : IntervalIntegrable φ' volume 0 (δ * ℓ) := hφ'_int.mono_set (by
    rw [Set.uIcc_of_le hm0, Set.uIcc_of_le hℓ.le]; exact Set.Icc_subset_Icc_right hmL)
  have hφ'_2 : IntervalIntegrable φ' volume (δ * ℓ) ℓ := hφ'_int.mono_set (by
    rw [Set.uIcc_of_le hmL, Set.uIcc_of_le hℓ.le]; exact Set.Icc_subset_Icc_left hm0)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (u' := φ') (v := resetCurrent1 p_D ℓ κ δ) (v' := diffDensity p_D ℓ)
    (by simpa [Set.uIcc_of_le hm0] using hφ_1)
    (by simpa [Set.uIcc_of_le hm0] using (continuous_resetCurrent1 p_D ℓ κ δ).continuousOn)
    (fun x hx ↦ hφ_deriv x (by
      rw [min_eq_left hm0, max_eq_right hm0] at hx; exact ⟨hx.1, hx.2.trans_le hmL⟩))
    (fun x _ ↦ hasDerivAt_resetCurrent1 p_D ℓ κ δ x)
    hφ'_1 ((continuous_diffDensity p_D ℓ).intervalIntegrable _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (u' := φ') (v := resetCurrent2 p_D ℓ κ δ) (v' := diffDensity p_D ℓ)
    (by simpa [Set.uIcc_of_le hmL] using hφ_2)
    (by simpa [Set.uIcc_of_le hmL] using (continuous_resetCurrent2 p_D ℓ κ δ).continuousOn)
    (fun x hx ↦ hφ_deriv x (by
      rw [min_eq_left hmL, max_eq_right hmL] at hx; exact ⟨hm0.trans_lt hx.1, hx.2⟩))
    (fun x _ ↦ hasDerivAt_resetCurrent2 p_D ℓ κ δ x)
    hφ'_2 ((continuous_diffDensity p_D ℓ).intervalIntegrable _ _)
  have hcJR : ContinuousOn (resetCurrent p_D ℓ κ δ) (Set.Icc 0 ℓ) := by
    have hc1 := (continuous_resetCurrent1 p_D ℓ κ δ).continuousOn.congr
      (fun x hx ↦ (resetCurrent_eqOn_1 p_D ℓ κ δ hℓ hδ0 hδ1 hx))
    have hc2 := (continuous_resetCurrent2 p_D ℓ κ δ).continuousOn.congr
      (fun x hx ↦ (resetCurrent_eqOn_2 p_D ℓ κ δ hx))
    exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono fun x hx ↦ by
      rcases le_or_gt x (δ * ℓ) with hle | hgt
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨hgt.le, hx.2⟩
  have hint_l : IntervalIntegrable (fun x ↦ φ' x * resetCurrent p_D ℓ κ δ x) volume 0 (δ * ℓ) :=
    hφ'_1.mul_continuousOn (by
      simpa [Set.uIcc_of_le hm0] using hcJR.mono (Set.Icc_subset_Icc_right hmL))
  have hint_r : IntervalIntegrable (fun x ↦ φ' x * resetCurrent p_D ℓ κ δ x) volume (δ * ℓ) ℓ :=
    hφ'_2.mul_continuousOn (by
      simpa [Set.uIcc_of_le hmL] using hcJR.mono (Set.Icc_subset_Icc_left hm0))
  have hsplit_JR : ∫ x in (0 : ℝ)..ℓ, φ' x * resetCurrent p_D ℓ κ δ x =
      (∫ x in (0 : ℝ)..(δ * ℓ), φ' x * resetCurrent1 p_D ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, φ' x * resetCurrent2 p_D ℓ κ δ x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hm0] at hx
      rw [resetCurrent_eqOn_1 p_D ℓ κ δ hℓ hδ0 hδ1 hx]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hmL] at hx
      rw [resetCurrent_eqOn_2 p_D ℓ κ δ hx]
  have hsplit_PD : ∫ x in (0 : ℝ)..ℓ, φ x * diffDensity p_D ℓ x =
      (∫ x in (0 : ℝ)..(δ * ℓ), φ x * diffDensity p_D ℓ x) +
        (∫ x in (δ * ℓ)..ℓ, φ x * diffDensity p_D ℓ x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hφ_1.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable_of_Icc hm0)
      ((hφ_2.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable_of_Icc hmL)).symm
  have h_add : ∫ x in (0 : ℝ)..ℓ, (φ' x * resetCurrent p_D ℓ κ δ x + φ x * diffDensity p_D ℓ x) =
      (∫ x in (0 : ℝ)..ℓ, φ' x * resetCurrent p_D ℓ κ δ x) +
        (∫ x in (0 : ℝ)..ℓ, φ x * diffDensity p_D ℓ x) :=
    intervalIntegral.integral_add (hint_l.trans hint_r)
      ((hφ_cont.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable_of_Icc hℓ.le)
  have hapex := resetCurrent_apex (p_D := p_D) (κ := κ) hℓ.ne' hδ0.ne' h1δ
  have hjump := (resetDensity_origin_jump (p_D := p_D) (κ := κ) hℓ.ne' hδ0.ne' h1δ).2
  rw [← hφ_per] at hibp2
  rw [h_add, hsplit_JR, hsplit_PD]
  linear_combination hibp1 + hibp2 + φ (δ * ℓ) * hapex + φ 0 * hjump

/-- Weak steady-state continuity equation `eq:continuityeq`: summing `diffDensity_weak_fp` and
`resetDensity_weak_fp` cancels the Dirac-delta sources and gives
$\int_0^\ell \varphi'(\tilde{x}) (\tilde{J}_D(\tilde{x}) + \tilde{J}_R(\tilde{x}))\,d\tilde{x} = 0$
for any periodic $C^1$ test function $\varphi$. -/
theorem totalCurrent_weak_continuity {p_D ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 ℓ))
    (hφ_deriv : ∀ x ∈ Set.Ioo 0 ℓ, HasDerivAt φ (φ' x) x)
    (hφ'_int : IntervalIntegrable φ' volume 0 ℓ)
    (hφ_per : φ 0 = φ ℓ) :
    ∫ x in (0 : ℝ)..ℓ, φ' x * (diffCurrent p_D ℓ x + resetCurrent p_D ℓ κ δ x) = 0 := by
  have hD := diffDensity_weak_fp p_D ℓ hℓ.ne'
    (by simpa [Set.uIcc_of_le hℓ.le] using hφ_cont)
    (fun x hx ↦ hφ_deriv x (by simpa [hℓ.le] using hx))
    hφ'_int hφ_per
  have hR := resetDensity_weak_fp (p_D := p_D) (κ := κ) hℓ hδ0 hδ1 hφ_cont hφ_deriv hφ'_int hφ_per
  have hcJR : ContinuousOn (resetCurrent p_D ℓ κ δ) (Set.Icc 0 ℓ) := by
    have hc1 := (continuous_resetCurrent1 p_D ℓ κ δ).continuousOn.congr
      (fun x hx ↦ (resetCurrent_eqOn_1 p_D ℓ κ δ hℓ hδ0 hδ1 hx))
    have hc2 := (continuous_resetCurrent2 p_D ℓ κ δ).continuousOn.congr
      (fun x hx ↦ (resetCurrent_eqOn_2 p_D ℓ κ δ hx))
    exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono fun x hx ↦ by
      rcases le_or_gt x (δ * ℓ) with hle | hgt
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨hgt.le, hx.2⟩
  have h1 : IntervalIntegrable (fun x ↦ φ' x * diffCurrent p_D ℓ x - φ x * diffDensity p_D ℓ x)
      volume 0 ℓ :=
    (hφ'_int.mul_continuousOn (by simpa [Set.uIcc_of_le hℓ.le] using
      (continuous_diffCurrent p_D ℓ).continuousOn)).sub
      ((hφ_cont.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable_of_Icc hℓ.le)
  have h2 : IntervalIntegrable (fun x ↦ φ' x * resetCurrent p_D ℓ κ δ x +
      φ x * diffDensity p_D ℓ x) volume 0 ℓ :=
    (hφ'_int.mul_continuousOn (by simpa [Set.uIcc_of_le hℓ.le] using hcJR)).add
      ((hφ_cont.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable_of_Icc hℓ.le)
  have hcongr : (fun x ↦ φ' x * (diffCurrent p_D ℓ x + resetCurrent p_D ℓ κ δ x)) =
      fun x ↦ (φ' x * diffCurrent p_D ℓ x - φ x * diffDensity p_D ℓ x) +
        (φ' x * resetCurrent p_D ℓ κ δ x + φ x * diffDensity p_D ℓ x) := by
    ext x; ring
  rw [hcongr, intervalIntegral.integral_add h1 h2]
  linarith

/-! ### Density extrema and reflection symmetries (`main.tex:364`) -/

/-- $\tilde{P}_D(\tilde{x})$ attains its global minimum at the midpoint $\tilde{x} = \ell / 2$
(`main.tex:364`). -/
theorem diffDensity_min_half {p_D ℓ : ℝ} (hp : 0 < p_D) (hℓ : 0 < ℓ) (x : ℝ) :
    diffDensity p_D ℓ (ℓ / 2) ≤ diffDensity p_D ℓ x := by
  rw [diffDensity_def, diffDensity_def, sub_self, Real.cosh_zero]
  have hs : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.one_le_cosh _) hs.le) (half_pos hp).le

/-- When the ratchet is symmetric ($\delta = 1/2$), $\tilde{P}_R$ is symmetric about
$\tilde{x} = \ell / 2$ (`main.tex:364`). -/
theorem resetDensity_symm_half {p_D ℓ κ x : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) :
    resetDensity p_D ℓ κ (1 / 2) (ℓ - x) = resetDensity p_D ℓ κ (1 / 2) x := by
  have h := resetDensity_reflect (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := 1 / 2) (x := x)
    hℓ hκ (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Infinite-domain mod-linear resetting limit (`main.tex:248`, Ref. [gupta2021]) -/

/-- Potential reduction (`main.tex:248`): setting $a = L/2$ and $h = v L / 2$ keeps the slopes
$\pm v$ fixed and converges pointwise to the symmetric mod-linear potential $v x$ on $[0, \infty)$
(and symmetrically $v y$ near $L - y$) as $L \to \infty$. -/
theorem ratchetPotential_tendsto_modLinear (v x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ L in atTop, ratchetPotential (v * L / 2) (L / 2) L x = v * x := by
  filter_upwards [eventually_gt_atTop (2 * max x 1)] with L hL
  have h0 : 0 < L / 2 := by
    have : 2 * (1 : ℝ) ≤ 2 * max x 1 := by gcongr; exact le_max_right _ _
    linarith
  have hLpos : 0 < L := by linarith
  have hx_lt : x < L / 2 := by
    have : 2 * x ≤ 2 * max x 1 := by gcongr; exact le_max_left _ _
    linarith
  have hxL : x < L := by linarith
  rw [ratchetPotential_eq_base ⟨hx, hxL⟩, ratchetPotentialBase_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx_lt))]
  field_simp [h0.ne', hLpos.ne']

/-- Diffusion-phase density reduction (`main.tex:248`): as $L \to \infty$, the dimensionful
diffusion-phase density $P_D(x)$ converges on $[0, \infty)$ to the exponential steady state
$(p_D / (2\sigma)) e^{-x/\sigma}$ of the infinite-line resetting model. -/
theorem dimfulDiffDensity_tendsto_exp {p_D D₀ r : ℝ} (x : ℝ)
    (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun L ↦ dimfulDiffDensity p_D L D₀ r x) atTop
      (𝓝 ((p_D / (2 * diffLengthScale D₀ r)) * Real.exp (-x / diffLengthScale D₀ r))) := by
  set σ := diffLengthScale D₀ r
  have hσ : 0 < σ := diffLengthScale_pos hD hr
  have hexp_inv : Tendsto (fun L : ℝ ↦ Real.exp (-L / σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hσ)
  have hexp_xL : Tendsto (fun L : ℝ ↦ Real.exp ((2 * x - L) / σ)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsub : Tendsto (fun L : ℝ ↦ 2 * x - L) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨2 * x - b, fun L hL ↦ by linarith⟩
    exact hsub.atBot_div_const hσ
  have hlim : Tendsto (fun L : ℝ ↦ (p_D / (2 * σ)) *
      ((Real.exp (-x / σ) + Real.exp ((2 * x - L) / σ) * Real.exp (-x / σ)) /
        (1 - Real.exp (-L / σ)))) atTop
      (𝓝 ((p_D / (2 * σ)) *
        ((Real.exp (-x / σ) + 0 * Real.exp (-x / σ)) / (1 - 0)))) := by
    refine tendsto_const_nhds.mul ?_
    refine (tendsto_const_nhds.add (hexp_xL.mul tendsto_const_nhds)).div
      (tendsto_const_nhds.sub hexp_inv) (by norm_num)
  have hlim' : Tendsto (fun L : ℝ ↦ (p_D / (2 * σ)) *
      ((Real.exp (-x / σ) + Real.exp ((2 * x - L) / σ) * Real.exp (-x / σ)) /
        (1 - Real.exp (-L / σ)))) atTop
      (𝓝 ((p_D / (2 * σ)) * Real.exp (-x / σ))) := by
    simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hℓ : rescaledLength L D₀ r ≠ 0 := (rescaledLength_pos hL hD hr).ne'
  rw [dimfulDiffDensity_def, diffDensity_eq_exp p_D (rescaledLength L D₀ r) (x / σ) hℓ,
    rescaledLength_def]
  have hden : Real.exp (L / σ) - 1 = Real.exp (L / σ) * (1 - Real.exp (-L / σ)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show L / σ + -L / σ = 0 by ring, Real.exp_zero]
  have h1 : Real.exp (L / σ - x / σ) / Real.exp (L / σ) = Real.exp (-x / σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h2 : Real.exp (x / σ) / Real.exp (L / σ) =
      Real.exp ((2 * x - L) / σ) * Real.exp (-x / σ) := by
    rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
  have hexL : Real.exp (L / σ) ≠ 0 := Real.exp_ne_zero _
  have h1m : 1 - Real.exp (-L / σ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-L / σ)).mp
      (div_ne_zero (neg_ne_zero.mpr hL.ne') hσ.ne')))
  rw [hden]
  calc p_D / (2 * σ) *
        ((Real.exp (-x / σ) + Real.exp ((2 * x - L) / σ) * Real.exp (-x / σ)) /
          (1 - Real.exp (-L / σ)))
      = p_D / (2 * σ) *
          ((Real.exp (L / σ - x / σ) / Real.exp (L / σ) + Real.exp (x / σ) / Real.exp (L / σ)) /
            (1 - Real.exp (-L / σ))) := by rw [h1, h2]
    _ = p_D / 2 * ((Real.exp (x / σ) + Real.exp (L / σ - x / σ)) /
          (Real.exp (L / σ) * (1 - Real.exp (-L / σ)))) / σ := by
        field_simp [hσ.ne', hexL, h1m]; ring

/-- Resetting-phase region-1 density reduction (`main.tex:248`, non-degenerate slope
$v \neq \sqrt{D_0 r}$): with $a = L/2$ and $h = v L / 2$, as $L \to \infty$ the region-1
dimensionful resetting-phase density converges pointwise to the infinite-domain mod-linear
resetting solution of Ref. [gupta2021]. -/
theorem dimfulResetDensity_tendsto_modLinear {p_D v D₀ r : ℝ} (x : ℝ)
    (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r)
    (hnondeg : v ≠ Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    let g := v * σ / D₀
    Tendsto (fun L ↦ dimfulResetDensity p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ * (g - 1))) * (Real.exp (-x / σ) - Real.exp (-v * x / D₀)))) := by
  intro σ g
  have hσ : 0 < σ := diffLengthScale_pos hD hr
  have hg1 : g - 1 ≠ 0 := by
    intro heq
    apply hnondeg
    have hg_eq : v * σ = D₀ := by
      have : g = 1 := sub_eq_zero.mp heq
      dsimp [g] at this
      exact (div_eq_one_iff_eq hD.ne').mp this
    have hσ2 : σ ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
    have hv2 : v ^ 2 = D₀ * r := by
      have hsq : (v * σ) ^ 2 = D₀ ^ 2 := by rw [hg_eq]
      rw [mul_pow, hσ2] at hsq
      field_simp [hr.ne'] at hsq ⊢
      linarith
    rw [← Real.sqrt_sq hv.le, hv2]
  have hg_pos : 0 < g := by dsimp [g]; positivity
  have hg1p : g + 1 ≠ 0 := by linarith
  have hexp_inv : Tendsto (fun L : ℝ ↦ Real.exp (-L / σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hσ)
  have hlim : Tendsto (fun L : ℝ ↦
      (p_D / (2 * σ)) * (Real.exp (-x / σ) / (g - 1) -
        Real.exp ((x - L) / σ) / (g + 1) -
        (1 / (g - 1) - Real.exp (-L / σ) / (g + 1)) * Real.exp (-v * x / D₀)) /
        (1 - Real.exp (-L / σ))) atTop
      (𝓝 ((p_D / (2 * σ)) * (Real.exp (-x / σ) / (g - 1) - 0 / (g + 1) -
        (1 / (g - 1) - 0 / (g + 1)) * Real.exp (-v * x / D₀)) / (1 - 0))) := by
    have hexp_xL : Tendsto (fun L : ℝ ↦ Real.exp ((x - L) / σ)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsub : Tendsto (fun L : ℝ ↦ x - L) atTop atBot :=
        Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨x - b, fun L hL ↦ by linarith⟩
      exact hsub.atBot_div_const hσ
    refine (tendsto_const_nhds.mul ?_).div (tendsto_const_nhds.sub hexp_inv) (by norm_num)
    exact ((tendsto_const_nhds.sub (hexp_xL.div_const (g + 1))).sub
      ((tendsto_const_nhds.sub (hexp_inv.div_const (g + 1))).mul tendsto_const_nhds))
  have hlim' : Tendsto (fun L : ℝ ↦
      (p_D / (2 * σ)) * (Real.exp (-x / σ) / (g - 1) -
        Real.exp ((x - L) / σ) / (g + 1) -
        (1 / (g - 1) - Real.exp (-L / σ) / (g + 1)) * Real.exp (-v * x / D₀)) /
        (1 - Real.exp (-L / σ))) atTop
      (𝓝 ((p_D / (2 * σ * (g - 1))) * (Real.exp (-x / σ) - Real.exp (-v * x / D₀)))) := by
    convert hlim using 2
    field_simp [hσ.ne', hg1, hg1p]; ring
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * max x 1)] with L hL
  have hLpos : 0 < L := by
    have : 2 * (1 : ℝ) ≤ 2 * max x 1 := by gcongr; exact le_max_right _ _
    linarith
  have hx_lt : x < L / 2 := by
    have : 2 * x ≤ 2 * max x 1 := by gcongr; exact le_max_left _ _
    linarith
  have hδ_eq : asymmetryParam (L / 2) L = 1 / 2 := by
    rw [asymmetryParam_def]; field_simp [hLpos.ne']
  have hℓ : rescaledLength L D₀ r = L / σ := rescaledLength_def L D₀ r
  have hκ : couplingStrength (v * L / 2) D₀ = v * L / (2 * D₀) := by
    rw [couplingStrength_def]; ring
  have h1m : lambda1Minus (L / σ) (couplingStrength (v * L / 2) D₀) (1 / 2) =
      (L / (2 * σ)) * (g - 1) := by
    rw [lambda1Minus_def, hκ]; dsimp [g]; field_simp [hσ.ne', hD.ne']
  have h1p : lambda1Plus (L / σ) (couplingStrength (v * L / 2) D₀) (1 / 2) =
      (L / (2 * σ)) * (g + 1) := by
    rw [lambda1Plus_def, hκ]; dsimp [g]; field_simp [hσ.ne', hD.ne']
  have h1m_ne' : lambda1Minus (rescaledLength L D₀ r) (couplingStrength (v * L / 2) D₀)
      (1 / 2) ≠ 0 := by
    rw [hℓ, h1m]; exact mul_ne_zero (div_ne_zero hLpos.ne' (by positivity)) hg1
  have hΔB0 : resetDeltaB p_D (rescaledLength L D₀ r) (couplingStrength (v * L / 2) D₀) (1 / 2) =
      0 := by
    have href := resetDeltaB_reflect p_D (rescaledLength L D₀ r)
      (couplingStrength (v * L / 2) D₀) (1 / 2)
    norm_num at href; linarith
  have hdg : -dimlessGrad1 (couplingStrength (v * L / 2) D₀) (rescaledLength L D₀ r) (1 / 2) *
      (x / σ) = -v * x / D₀ := by
    rw [dimlessGrad1_def, hℓ, hκ]; field_simp [hLpos.ne', hσ.ne', hD.ne']
  rw [dimfulResetDensity_apply hLpos hD hr, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx_lt)),
    dimfulResetDensity1_def, hδ_eq, resetDensity1_def, resetConstA1_def, resetConstB1_def,
    hΔB0, mul_zero, sub_zero, add_zero, hdg,
    resetParticular1_eq_gen h1m_ne', resetParticular1_eq_gen h1m_ne',
    resetParticular1Gen_def, resetParticular1Gen_def, hℓ, h1m, h1p]
  have hden : Real.exp (L / σ) - 1 = Real.exp (L / σ) * (1 - Real.exp (-L / σ)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show L / σ + -L / σ = 0 by ring, Real.exp_zero]
  have hexL : Real.exp (L / σ) ≠ 0 := Real.exp_ne_zero _
  have h1m_exp : 1 - Real.exp (-L / σ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-L / σ)).mp
      (div_ne_zero (neg_ne_zero.mpr hLpos.ne') hσ.ne')))
  have he1 : Real.exp (L / σ - x / σ) = Real.exp (L / σ) * Real.exp (-x / σ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (x / σ) = Real.exp (L / σ) * Real.exp ((x - L) / σ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (L / σ - 0) = Real.exp (L / σ) := by rw [sub_zero]
  have he4 : Real.exp (0 : ℝ) = Real.exp (L / σ) * Real.exp (-L / σ) := by
    rw [← Real.exp_add, show L / σ + -L / σ = 0 by ring]
  rw [hden, he1, he2, he3, he4]
  dsimp only [σ, g]
  field_simp [hLpos.ne', hσ.ne', hg1, hg1p, hexL, h1m_exp]
  ring

/-- Periodic lift of `dimfulDiffDensity` onto `AddCircle L` and back to $\mathbb{R}$. -/
noncomputable def dimfulDiffDensityPeriodic (p_D L D₀ r x : ℝ) : ℝ :=
  if hL : 0 < L then
    have : Fact (0 < L) := ⟨hL⟩
    AddCircle.liftIco L 0 (dimfulDiffDensity p_D L D₀ r) (x : AddCircle L)
  else 0

theorem dimfulDiffDensityPeriodic_periodic (p_D L D₀ r : ℝ) :
    Function.Periodic (dimfulDiffDensityPeriodic p_D L D₀ r) L := by
  intro x
  by_cases hL : 0 < L
  · simp [dimfulDiffDensityPeriodic, hL]
  · simp [dimfulDiffDensityPeriodic, hL]

theorem dimfulDiffDensityPeriodic_eq_base {p_D L D₀ r x : ℝ} (hx : x ∈ Set.Ico 0 L) :
    dimfulDiffDensityPeriodic p_D L D₀ r x = dimfulDiffDensity p_D L D₀ r x := by
  have hL : 0 < L := hx.1.trans_lt hx.2
  have : Fact (0 < L) := ⟨hL⟩
  simp only [dimfulDiffDensityPeriodic, hL, ↓reduceDIte]
  exact AddCircle.liftIco_zero_coe_apply hx

/-- Periodic lift of `dimfulResetDensity` onto `AddCircle L` and back to $\mathbb{R}$. -/
noncomputable def dimfulResetDensityPeriodic (p_D L a h D₀ r x : ℝ) : ℝ :=
  if hL : 0 < L then
    have : Fact (0 < L) := ⟨hL⟩
    AddCircle.liftIco L 0 (dimfulResetDensity p_D L a h D₀ r) (x : AddCircle L)
  else 0

theorem dimfulResetDensityPeriodic_periodic (p_D L a h D₀ r : ℝ) :
    Function.Periodic (dimfulResetDensityPeriodic p_D L a h D₀ r) L := by
  intro x
  by_cases hL : 0 < L
  · simp [dimfulResetDensityPeriodic, hL]
  · simp [dimfulResetDensityPeriodic, hL]

theorem dimfulResetDensityPeriodic_eq_base {p_D L a h D₀ r x : ℝ} (hx : x ∈ Set.Ico 0 L) :
    dimfulResetDensityPeriodic p_D L a h D₀ r x = dimfulResetDensity p_D L a h D₀ r x := by
  have hL : 0 < L := hx.1.trans_lt hx.2
  have : Fact (0 < L) := ⟨hL⟩
  simp only [dimfulResetDensityPeriodic, hL, ↓reduceDIte]
  exact AddCircle.liftIco_zero_coe_apply hx

/-- Periodic diffusion-phase density reduction on $[0, \infty)$ (`main.tex:248`). -/
theorem dimfulDiffDensityPeriodic_tendsto_exp {p_D D₀ r : ℝ} (x : ℝ)
    (hx : 0 ≤ x) (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun L ↦ dimfulDiffDensityPeriodic p_D L D₀ r x) atTop
      (𝓝 ((p_D / (2 * diffLengthScale D₀ r)) * Real.exp (-x / diffLengthScale D₀ r))) := by
  refine (dimfulDiffDensity_tendsto_exp x hD hr).congr' ?_
  filter_upwards [eventually_gt_atTop x, eventually_gt_atTop (0 : ℝ)] with L hLx hL0
  exact (dimfulDiffDensityPeriodic_eq_base ⟨hx, hLx⟩).symm

/-- Full-line periodic resetting-phase density reduction on $\mathbb{R}$ (`main.tex:248`,
non-degenerate slope $v \neq \sqrt{D_0 r}$): for every $x \in \mathbb{R}$, the symmetric
mod-linear limit is $(p_D / (2\sigma(g-1)))(e^{-|x|/\sigma} - e^{-v|x|/D_0})$. -/
theorem dimfulResetDensityPeriodic_tendsto_modLinear_abs {p_D v D₀ r : ℝ} (x : ℝ)
    (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r) (hnondeg : v ≠ Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    let g := v * σ / D₀
    Tendsto (fun L ↦ dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ * (g - 1))) *
        (Real.exp (-|x| / σ) - Real.exp (-v * |x| / D₀)))) := by
  intro σ g
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine (dimfulResetDensity_tendsto_modLinear x hv hD hr hnondeg).congr' ?_
    filter_upwards [eventually_gt_atTop x, eventually_gt_atTop (0 : ℝ)] with L hLx _
    exact (dimfulResetDensityPeriodic_eq_base ⟨hx, hLx⟩).symm
  · rw [abs_of_neg hx]
    refine (dimfulResetDensity_tendsto_modLinear (-x) hv hD hr hnondeg).congr' ?_
    filter_upwards [eventually_gt_atTop (2 * max (-x) 1)] with L hL
    have hLpos : 0 < L := by
      have : 2 * (1 : ℝ) ≤ 2 * max (-x) 1 := by gcongr; exact le_max_right _ _
      linarith
    have hnx_lt : -x < L / 2 := by
      have : 2 * (-x) ≤ 2 * max (-x) 1 := by gcongr; exact le_max_left _ _
      linarith
    have hLx_mem : L + x ∈ Set.Ico (0 : ℝ) L := ⟨by linarith, by linarith⟩
    have hper : dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x =
        dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r (L + x) := by
      have hp := dimfulResetDensityPeriodic_periodic p_D L (L / 2) (v * L / 2) D₀ r x
      rw [add_comm x L] at hp
      exact hp.symm
    rw [hper, dimfulResetDensityPeriodic_eq_base hLx_mem,
      dimfulResetDensity_apply hLpos hD hr, dimfulResetDensity_apply hLpos hD hr,
      ite_eq_right_iff.mpr (fun hlt ↦ False.elim ((by linarith : ¬ L + x < L / 2) hlt)),
      ite_eq_left_iff.mpr (fun hge ↦ False.elim (hge hnx_lt)),
      dimfulResetDensity2_def, dimfulResetDensity1_def]
    have hσ := diffLengthScale_pos hD hr
    have hℓ : rescaledLength L D₀ r ≠ 0 := (rescaledLength_pos hLpos hD hr).ne'
    have hδ : asymmetryParam (L / 2) L = 1 / 2 := by
      rw [asymmetryParam_def]; field_simp [hLpos.ne']
    rw [hδ]
    have href := resetDensity2_reflect (p_D := p_D) (ℓ := rescaledLength L D₀ r)
      (κ := couplingStrength (v * L / 2) D₀) (δ := 1 / 2) (x := -x / diffLengthScale D₀ r)
      hℓ (by norm_num)
    norm_num at href
    have harg : rescaledLength L D₀ r - -x / diffLengthScale D₀ r =
        (L + x) / diffLengthScale D₀ r := by
      rw [rescaledLength_def]; field_simp [hσ.ne']; ring
    rw [harg] at href
    rw [href]

/-- Periodic resetting-phase density reduction on $[0, \infty)$ (`main.tex:248`, non-degenerate
slope $v \neq \sqrt{D_0 r}$). -/
theorem dimfulResetDensityPeriodic_tendsto_modLinear {p_D v D₀ r : ℝ} (x : ℝ)
    (hx : 0 ≤ x) (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r)
    (hnondeg : v ≠ Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    let g := v * σ / D₀
    Tendsto (fun L ↦ dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ * (g - 1))) * (Real.exp (-x / σ) - Real.exp (-v * x / D₀)))) := by
  simpa [abs_of_nonneg hx] using dimfulResetDensityPeriodic_tendsto_modLinear_abs x hv hD hr hnondeg

/-- Resetting-phase region-1 density reduction (`main.tex:248`, degenerate slope
$v = \sqrt{D_0 r}$, $g = 1$): with $a = L/2$ and $h = v L / 2$, as $L \to \infty$ the region-1
dimensionful resetting-phase density converges pointwise to
$\frac{p_D}{2\sigma^2} x e^{-x/\sigma}$. -/
theorem dimfulResetDensity_tendsto_modLinear_deg {p_D v D₀ r : ℝ} (x : ℝ)
    (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r) (hdeg : v = Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    Tendsto (fun L ↦ dimfulResetDensity p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ ^ 2)) * x * Real.exp (-x / σ))) := by
  intro σ
  have hσ : 0 < σ := diffLengthScale_pos hD hr
  have hvσ : v * σ = D₀ := by
    have hsq : (v * σ) ^ 2 = D₀ ^ 2 := by
      rw [mul_pow, hdeg, Real.sq_sqrt (mul_pos hD hr).le, diffLengthScale_sq hD.le hr]
      field_simp [hr.ne']
    have hpos : 0 < v * σ + D₀ := add_pos (mul_pos hv hσ) hD
    nlinarith
  have hexp_inv : Tendsto (fun L : ℝ ↦ Real.exp (-L / σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hσ)
  have hexp_sum : Tendsto (fun L : ℝ ↦ Real.exp (-(L + x) / σ)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsub : Tendsto (fun L : ℝ ↦ -(L + x)) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨-b - x, fun L hL ↦ by linarith⟩
    exact hsub.atBot_div_const hσ
  have hexp_xL : Tendsto (fun L : ℝ ↦ Real.exp ((x - L) / σ)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsub : Tendsto (fun L : ℝ ↦ x - L) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨x - b, fun L hL ↦ by linarith⟩
    exact hsub.atBot_div_const hσ
  have hlim : Tendsto (fun L : ℝ ↦
      (p_D / (4 * σ)) * (2 * (x / σ) * Real.exp (-x / σ) +
        Real.exp (-(L + x) / σ) - Real.exp ((x - L) / σ)) / (1 - Real.exp (-L / σ))) atTop
      (𝓝 ((p_D / (4 * σ)) * (2 * (x / σ) * Real.exp (-x / σ) + 0 - 0) / (1 - 0))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.add hexp_sum).sub hexp_xL)).div
      (tendsto_const_nhds.sub hexp_inv) (by norm_num)
  have hlim' : Tendsto (fun L : ℝ ↦
      (p_D / (4 * σ)) * (2 * (x / σ) * Real.exp (-x / σ) +
        Real.exp (-(L + x) / σ) - Real.exp ((x - L) / σ)) / (1 - Real.exp (-L / σ))) atTop
      (𝓝 ((p_D / (2 * σ ^ 2)) * x * Real.exp (-x / σ))) := by
    convert hlim using 2
    field_simp [hσ.ne']
    ring
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * max x 1)] with L hL
  have hLpos : 0 < L := by
    have : 2 * (1 : ℝ) ≤ 2 * max x 1 := by gcongr; exact le_max_right _ _
    linarith
  have hx_lt : x < L / 2 := by
    have : 2 * x ≤ 2 * max x 1 := by gcongr; exact le_max_left _ _
    linarith
  have hδ_eq : asymmetryParam (L / 2) L = 1 / 2 := by
    rw [asymmetryParam_def]; field_simp [hLpos.ne']
  have hℓ : rescaledLength L D₀ r = L / σ := rescaledLength_def L D₀ r
  have hκ : couplingStrength (v * L / 2) D₀ = L / (2 * σ) := by
    rw [couplingStrength_def, ← hvσ]; field_simp [hσ.ne', hD.ne']
  have h1m : lambda1Minus (rescaledLength L D₀ r) (couplingStrength (v * L / 2) D₀)
      (1 / 2) = 0 := by
    rw [lambda1Minus_def, hℓ, hκ]; ring
  have hΔB0 : resetDeltaB p_D (rescaledLength L D₀ r) (couplingStrength (v * L / 2) D₀)
      (1 / 2) = 0 := by
    have href := resetDeltaB_reflect p_D (rescaledLength L D₀ r)
      (couplingStrength (v * L / 2) D₀) (1 / 2)
    norm_num at href; linarith
  have hdg : -dimlessGrad1 (couplingStrength (v * L / 2) D₀) (rescaledLength L D₀ r) (1 / 2) *
      (x / σ) = -x / σ := by
    rw [dimlessGrad1_def, hℓ, hκ]; field_simp [hLpos.ne', hσ.ne']
  rw [dimfulResetDensity_apply hLpos hD hr, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx_lt)),
    dimfulResetDensity1_def, hδ_eq, resetDensity1_def, resetConstA1_def, resetConstB1_def,
    hΔB0, mul_zero, sub_zero, add_zero, hdg,
    resetParticular1_eq_edge h1m, resetParticular1_eq_edge h1m,
    resetParticular1Edge_def, resetParticular1Edge_def, hℓ]
  have hden : Real.exp (L / σ) - 1 = Real.exp (L / σ) * (1 - Real.exp (-L / σ)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show L / σ + -L / σ = 0 by ring, Real.exp_zero]
  have hexL : Real.exp (L / σ) ≠ 0 := Real.exp_ne_zero _
  have h1m_exp : 1 - Real.exp (-L / σ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-L / σ)).mp
      (div_ne_zero (neg_ne_zero.mpr hLpos.ne') hσ.ne')))
  have he1 : Real.exp (L / σ - x / σ) = Real.exp (L / σ) * Real.exp (-x / σ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp ((x - L) / σ) = Real.exp (x / σ) / Real.exp (L / σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he3 : Real.exp (L / σ - 0) = Real.exp (L / σ) := by rw [sub_zero]
  have he4 : Real.exp (-(L + x) / σ) = Real.exp (-x / σ) / Real.exp (L / σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hden, he1, he2, he3, he4, add_zero, mul_one, Real.exp_zero]
  dsimp only [σ]
  field_simp [hσ.ne', hexL, h1m_exp]
  ring

/-- Full-line periodic resetting-phase density reduction on $\mathbb{R}$ (`main.tex:248`,
degenerate slope $v = \sqrt{D_0 r}$): for every $x \in \mathbb{R}$, the symmetric mod-linear
limit is $\frac{p_D}{2\sigma^2} |x| e^{-|x|/\sigma}$. -/
theorem dimfulResetDensityPeriodic_tendsto_modLinear_abs_deg {p_D v D₀ r : ℝ} (x : ℝ)
    (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r) (hdeg : v = Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    Tendsto (fun L ↦ dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ ^ 2)) * |x| * Real.exp (-|x| / σ))) := by
  intro σ
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine (dimfulResetDensity_tendsto_modLinear_deg x hv hD hr hdeg).congr' ?_
    filter_upwards [eventually_gt_atTop x, eventually_gt_atTop (0 : ℝ)] with L hLx _
    exact (dimfulResetDensityPeriodic_eq_base ⟨hx, hLx⟩).symm
  · rw [abs_of_neg hx]
    refine (dimfulResetDensity_tendsto_modLinear_deg (-x) hv hD hr hdeg).congr' ?_
    filter_upwards [eventually_gt_atTop (2 * max (-x) 1)] with L hL
    have hLpos : 0 < L := by
      have : 2 * (1 : ℝ) ≤ 2 * max (-x) 1 := by gcongr; exact le_max_right _ _
      linarith
    have hnx_lt : -x < L / 2 := by
      have : 2 * (-x) ≤ 2 * max (-x) 1 := by gcongr; exact le_max_left _ _
      linarith
    have hLx_mem : L + x ∈ Set.Ico (0 : ℝ) L := ⟨by linarith, by linarith⟩
    have hper : dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x =
        dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r (L + x) := by
      have hp := dimfulResetDensityPeriodic_periodic p_D L (L / 2) (v * L / 2) D₀ r x
      rw [add_comm x L] at hp
      exact hp.symm
    rw [hper, dimfulResetDensityPeriodic_eq_base hLx_mem,
      dimfulResetDensity_apply hLpos hD hr, dimfulResetDensity_apply hLpos hD hr,
      ite_eq_right_iff.mpr (fun hlt ↦ False.elim ((by linarith : ¬ L + x < L / 2) hlt)),
      ite_eq_left_iff.mpr (fun hge ↦ False.elim (hge hnx_lt)),
      dimfulResetDensity2_def, dimfulResetDensity1_def]
    have hσ := diffLengthScale_pos hD hr
    have hℓ : rescaledLength L D₀ r ≠ 0 := (rescaledLength_pos hLpos hD hr).ne'
    have hδ : asymmetryParam (L / 2) L = 1 / 2 := by
      rw [asymmetryParam_def]; field_simp [hLpos.ne']
    rw [hδ]
    have href := resetDensity2_reflect (p_D := p_D) (ℓ := rescaledLength L D₀ r)
      (κ := couplingStrength (v * L / 2) D₀) (δ := 1 / 2) (x := -x / diffLengthScale D₀ r)
      hℓ (by norm_num)
    norm_num at href
    have harg : rescaledLength L D₀ r - -x / diffLengthScale D₀ r =
        (L + x) / diffLengthScale D₀ r := by
      rw [rescaledLength_def]; field_simp [hσ.ne']; ring
    rw [harg] at href
    rw [href]

/-- Periodic resetting-phase density reduction on $[0, \infty)$ (`main.tex:248`, degenerate slope
$v = \sqrt{D_0 r}$). -/
theorem dimfulResetDensityPeriodic_tendsto_modLinear_deg {p_D v D₀ r : ℝ} (x : ℝ)
    (hx : 0 ≤ x) (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r)
    (hdeg : v = Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    Tendsto (fun L ↦ dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 ((p_D / (2 * σ ^ 2)) * x * Real.exp (-x / σ))) := by
  simpa [abs_of_nonneg hx] using
    dimfulResetDensityPeriodic_tendsto_modLinear_abs_deg x hv hD hr hdeg

/-- Unified infinite-domain mod-linear resetting steady-state density limit (`main.tex:248`)
covering both the non-degenerate ($v \neq \sqrt{D_0 r}$) and degenerate ($v = \sqrt{D_0 r}$,
$g = 1$) regimes. -/
noncomputable def modLinearResetLimit (p_D v D₀ r x : ℝ) : ℝ :=
  let σ := diffLengthScale D₀ r
  if v = Real.sqrt (D₀ * r) then (p_D / (2 * σ ^ 2)) * |x| * Real.exp (-|x| / σ)
  else let g := v * σ / D₀
    (p_D / (2 * σ * (g - 1))) * (Real.exp (-|x| / σ) - Real.exp (-v * |x| / D₀))

theorem modLinearResetLimit_def (p_D v D₀ r x : ℝ) :
    modLinearResetLimit p_D v D₀ r x =
      let σ := diffLengthScale D₀ r
      if v = Real.sqrt (D₀ * r) then (p_D / (2 * σ ^ 2)) * |x| * Real.exp (-|x| / σ)
      else let g := v * σ / D₀
        (p_D / (2 * σ * (g - 1))) * (Real.exp (-|x| / σ) - Real.exp (-v * |x| / D₀)) := by
  rfl

/-- Unified full-line periodic resetting-phase density reduction on $\mathbb{R}$ (`main.tex:248`)
valid for all $v, D_0, r > 0$. -/
theorem dimfulResetDensityPeriodic_tendsto_modLinear_all {p_D v D₀ r : ℝ} (x : ℝ)
    (hv : 0 < v) (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun L ↦ dimfulResetDensityPeriodic p_D L (L / 2) (v * L / 2) D₀ r x) atTop
      (𝓝 (modLinearResetLimit p_D v D₀ r x)) := by
  rw [modLinearResetLimit_def]
  split_ifs with hdeg
  · exact dimfulResetDensityPeriodic_tendsto_modLinear_abs_deg x hv hD hr hdeg
  · exact dimfulResetDensityPeriodic_tendsto_modLinear_abs x hv hD hr hdeg

end

end Papers.arxiv_2405_10698
