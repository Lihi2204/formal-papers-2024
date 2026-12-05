module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00893.PDEExamples

/-!
# Non-Vacuity Benchmark for 2D Time-Dependent Fractional Diffusion on `(0, 1)^2`

Constructs an explicit non-degenerate product-sine solution
$u(t, x) = (1 + t^2)^{-1} u_0(x)$ on $(0, 1)^2$ with initial datum
$u_0(x_1, x_2) = 10 \sin(\pi x_1) \sin(\pi x_2)$ and establishes the Caputo derivative bound
for $(1 + t^2)^{-1}$ in order to witness joint satisfiability of all hypotheses of
`unitSquare_continuous_pde_decay`.

## Main declarations

- `unitSquare_continuous_pde_witness`: joint non-vacuity benchmark for
  `unitSquare_continuous_pde_decay` on $(0, 1)^2$ for any $0 < \alpha < 1$ and $-\alpha < \beta$
  with $\alpha + \beta \le 2$.

## Source correspondence (`CM-preserving_final.tex`, Subsection 5.2)

Eq. `\eqref{pde_1}` on $\Omega = (0, 1)^2$ with initial datum
$u_0(x_1, x_2) = 10\sin(\pi x_1)\sin(\pi x_2)$.
-/

public section

open Filter InnerProductSpace Laplacian _root_.MeasureTheory
  NumericalAnalysis Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2407_00893

section ContinuousPDEWitness

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

private lemma intervalIntegrable_rpow_sub_ex {α t a b : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume a b := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume (t - b) (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_sub_cancel] using (h0.comp_sub_left t).symm

private lemma inv_one_add_sq_hasDerivAt (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) (-2 * s / (1 + s ^ 2) ^ 2) s := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  exact (((hasDerivAt_pow 2 s).const_add (1 : ℝ)).inv hden).congr_deriv
    (by field_simp [hden]; ring)

private lemma caputoDeriv_inv_one_add_sq_integral_le_one {α β t : ℝ} (hα1 : α < 1)
    (hβ : -α < β) (hαβ : α + β ≤ 2) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      (18 / (1 - α)) * 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) := by
  have h1α : 0 < 1 - α := by linarith
  have hαβ_pos : 0 < α + β := by linarith
  have hcont_pos : Continuous (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun s ↦ by positivity
  have hint_all : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) volume 0 t :=
    (intervalIntegrable_rpow_sub_ex hα1).mul_continuousOn hcont_pos.continuousOn
  have hmono : (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * t) := by
    refine intervalIntegral.integral_mono_on ht.le hint_all
      ((intervalIntegrable_rpow_sub_ex hα1).mul_const _) fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) (-α))
    have hden1 : (1 : ℝ) ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
    exact (div_le_self (by linarith [hs.1]) hden1).trans (by linarith [hs.2])
  have h_int_t : ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) = t ^ (1 - α) / (1 - α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) t, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
      Real.zero_rpow h1α.ne', sub_zero]
  rw [intervalIntegral.integral_mul_const, h_int_t] at hmono
  have hpow_merge : t ^ (1 - α) / (1 - α) * (2 * t) = (2 / (1 - α)) * t ^ (2 - α) := by
    have h1 : t ^ (1 - α) * t = t ^ (2 - α) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, show (1 - α) + 1 = 2 - α by ring]
    rw [show t ^ (1 - α) / (1 - α) * (2 * t) = (2 / (1 - α)) * (t ^ (1 - α) * t) by ring, h1]
  have ht_pow : t ^ (2 - α) ≤ t ^ β :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have htp1 : (t + 1) ^ (α + β) ≤ 2 ^ (α + β) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hαβ_pos.le
  have htβ_le : t ^ β ≤ 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    exact (mul_le_mul_of_nonneg_left htp1 (Real.rpow_nonneg ht.le β)).trans_eq (mul_comm _ _)
  have hconst_le : 2 / (1 - α) ≤ 18 / (1 - α) :=
    div_le_div_of_nonneg_right (by norm_num) h1α.le
  rw [hpow_merge] at hmono
  exact hmono.trans ((mul_le_mul hconst_le (ht_pow.trans htβ_le) (Real.rpow_nonneg ht.le _)
    (by positivity)).trans_eq (by ring))

private lemma caputoDeriv_inv_one_add_sq_integral_gt_one {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (ht1 : 1 < t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      (18 / (1 - α)) * 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) := by
  have ht : 0 < t := zero_lt_one.trans ht1
  have h1α : 0 < 1 - α := by linarith
  have hαβ_pos : 0 < α + β := by linarith
  have hcont_pos : Continuous (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun s ↦ by positivity
  have hint_all : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) volume 0 t :=
    (intervalIntegrable_rpow_sub_ex hα1).mul_continuousOn hcont_pos.continuousOn
  have hhalf : t / 2 ∈ uIcc 0 t := by rw [uIcc_of_le ht.le]; exact ⟨by linarith, by linarith⟩
  have hint_left := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hhalf)
  have hint_right := hint_all.mono_set (uIcc_subset_uIcc hhalf right_mem_uIcc)
  have hleft : (∫ s in (0 : ℝ)..(t / 2), (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      2 * t ^ (-α) := by
    have hmono : (∫ s in (0 : ℝ)..(t / 2), (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
        ∫ s in (0 : ℝ)..(t / 2), (2 ^ α * t ^ (-α)) * (2 * s / (1 + s ^ 2) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_left
        (hcont_pos.continuousOn.intervalIntegrable.const_mul _) fun s hs ↦ ?_
      have hpow : (t - s) ^ (-α) ≤ (t / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith)
      have hk_eq : (t / 2) ^ (-α) = 2 ^ α * t ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), neg_neg]; ring
      exact mul_le_mul_of_nonneg_right (hpow.trans_eq hk_eq)
        (div_nonneg (by linarith [hs.1]) (by positivity))
    have hint_phi : ∫ s in (0 : ℝ)..(t / 2), 2 * s / (1 + s ^ 2) ^ 2 =
        1 - (1 + (t / 2) ^ 2)⁻¹ := by
      have hd : ∀ s ∈ uIcc 0 (t / 2),
          HasDerivAt (fun r : ℝ ↦ -(1 + r ^ 2)⁻¹) (2 * s / (1 + s ^ 2) ^ 2) s := fun s _ ↦
        ((inv_one_add_sq_hasDerivAt s).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        hcont_pos.continuousOn.intervalIntegrable]
      norm_num; ring
    have h2α_le : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le).trans_eq (Real.rpow_one 2)
    have hint_le1 : ∫ s in (0 : ℝ)..(t / 2), 2 * s / (1 + s ^ 2) ^ 2 ≤ 1 := by
      rw [hint_phi]; linarith [inv_pos.mpr (by positivity : 0 < 1 + (t / 2) ^ 2)]
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hint_le1 (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_right h2α_le (Real.rpow_nonneg ht.le (-α))))
  have hright : (∫ s in (t / 2)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      (16 / (1 - α)) * t ^ (-α) := by
    have hmono : (∫ s in (t / 2)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
        ∫ s in (t / 2)..t, (t - s) ^ (-α) * (16 / t ^ 3) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_right
        ((intervalIntegrable_rpow_sub_ex hα1).mul_const _) fun s hs ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) (-α))
      have hs_pos : 0 < s := by linarith [hs.1]
      have hpow4 : s ^ 4 ≤ (1 + s ^ 2) ^ 2 := by
        have : s ^ 2 ≤ 1 + s ^ 2 := by linarith
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ ≤ (1 + s ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg s) this 2
      have h1 : 2 * s / (1 + s ^ 2) ^ 2 ≤ 2 / s ^ 3 := by
        refine (div_le_div_of_nonneg_left (by linarith) (by positivity) hpow4).trans_eq ?_
        field_simp [hs_pos.ne']
      have h2 : 2 / s ^ 3 ≤ 16 / t ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (t / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by linarith) hs.1 3
        nlinarith
      exact h1.trans h2
    have h_int_r : ∫ s in (t / 2)..t, (t - s) ^ (-α) = (t / 2) ^ (1 - α) / (1 - α) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero, show t - t / 2 = t / 2 by ring]
    rw [intervalIntegral.integral_mul_const, h_int_r] at hmono
    have hpow_le : (t / 2) ^ (1 - α) ≤ t ^ (1 - α) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1α.le
    have ht1a_le : t ^ (1 - α) / t ^ 3 ≤ t ^ (-α) := by
      rw [show t ^ (1 - α) = t * t ^ (-α) by
          nth_rw 2 [← Real.rpow_one t]
          rw [← Real.rpow_add ht, show 1 + -α = 1 - α by ring],
        div_le_iff₀ (pow_pos ht 3)]
      calc t * t ^ (-α) = t * 1 * t ^ (-α) := by ring
        _ ≤ t * t ^ 2 * t ^ (-α) := by
          have h1t : (1 : ℝ) ≤ t ^ 2 := by nlinarith
          gcongr
        _ = t ^ (-α) * t ^ 3 := by ring
    refine hmono.trans ?_
    calc (t / 2) ^ (1 - α) / (1 - α) * (16 / t ^ 3)
        ≤ t ^ (1 - α) / (1 - α) * (16 / t ^ 3) := by gcongr
      _ = (16 / (1 - α)) * (t ^ (1 - α) / t ^ 3) := by ring
      _ ≤ (16 / (1 - α)) * t ^ (-α) := mul_le_mul_of_nonneg_left ht1a_le (by positivity)
  have htp1 : (t + 1) ^ (α + β) ≤ 2 ^ (α + β) * t ^ (α + β) := by
    rw [← Real.mul_rpow zero_le_two ht.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hαβ_pos.le
  have htα_le : t ^ (-α) ≤ 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    calc t ^ (-α) * (t + 1) ^ (α + β)
        ≤ t ^ (-α) * (2 ^ (α + β) * t ^ (α + β)) :=
          mul_le_mul_of_nonneg_left htp1 (Real.rpow_nonneg ht.le _)
      _ = 2 ^ (α + β) * (t ^ (-α) * t ^ (α + β)) := by ring
      _ = 2 ^ (α + β) * t ^ β := by rw [← Real.rpow_add ht, show -α + (α + β) = β by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have h2le : (2 : ℝ) ≤ 2 / (1 - α) := le_div_self (by norm_num) h1α (by linarith)
  have hsum : (∫ s in (0 : ℝ)..(t / 2), (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) +
        ∫ s in (t / 2)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2) ≤
      (18 / (1 - α)) * t ^ (-α) := by
    calc (∫ s in (0 : ℝ)..(t / 2), (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) +
          ∫ s in (t / 2)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)
        ≤ 2 * t ^ (-α) + (16 / (1 - α)) * t ^ (-α) := add_le_add hleft hright
      _ ≤ (2 / (1 - α)) * t ^ (-α) + (16 / (1 - α)) * t ^ (-α) := by gcongr
      _ = (18 / (1 - α)) * t ^ (-α) := by ring
  exact hsum.trans ((mul_le_mul_of_nonneg_left htα_le (by positivity)).trans_eq (by ring))

private lemma caputoDeriv_inv_one_add_sq_bound {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hαβ : α + β ≤ 2) (ht : 0 < t) :
    |caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t| ≤
      ((18 / (1 - α)) * 2 ^ (α + β) / Real.Gamma (1 - α)) *
        (t ^ β / (t + 1) ^ (α + β)) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcap_eq : -caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t =
      (Real.Gamma (1 - α))⁻¹ *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [(inv_one_add_sq_hasDerivAt s).deriv, smul_eq_mul, show (1 - α) - 1 = -α by ring]
    ring
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-α))
      (div_nonneg (by linarith [hs.1]) (by positivity))
  have hcap_abs : |caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t| =
      (Real.Gamma (1 - α))⁻¹ *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2) := by
    rw [← abs_neg, hcap_eq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hG.le) hint_nn)]
  have hint_le : (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * (2 * s / (1 + s ^ 2) ^ 2)) ≤
      (18 / (1 - α)) * 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · exact caputoDeriv_inv_one_add_sq_integral_le_one hα1 hβ hαβ ht ht1
    · exact caputoDeriv_inv_one_add_sq_integral_gt_one hα0 hα1 hβ ht1
  rw [hcap_abs]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hG.le)).trans_eq (by ring)

private lemma unitSquare_witness_scalar_bound {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hαβ : α + β ≤ 2) (ht : 0 < t) :
    |caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t +
        2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹| * 5 ≤
      5 * ((18 / (1 - α)) * 2 ^ (α + β) / Real.Gamma (1 - α) + 4 * π ^ 2 * 2 ^ (α + β)) *
        t ^ β / (t + 1) ^ (α + β) := by
  have h1 := caputoDeriv_inv_one_add_sq_bound hα0 hα1 hβ hαβ ht
  have hαβ_pos : 0 < α + β := by linarith
  have h2t : (t + 1) ^ (α + β) ≤ 2 ^ (α + β) * (2 * (1 + t ^ 2)) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · calc (t + 1) ^ (α + β) ≤ 2 ^ (α + β) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hαβ_pos.le
        _ ≤ 2 ^ (α + β) * (2 * (1 + t ^ 2)) :=
          le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg t])
    · have hsq2 : (t + 1) ^ (α + β) ≤ (t + 1) ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hαβ).trans_eq (Real.rpow_two _)
      have h2ge : 1 ≤ (2 : ℝ) ^ (α + β) := Real.one_le_rpow one_le_two hαβ_pos.le
      have hlin : (t + 1) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      exact hsq2.trans (hlin.trans (le_mul_of_one_le_left (by positivity) h2ge))
  have hφ_bd : (1 + t ^ 2)⁻¹ ≤ 2 * 2 ^ (α + β) / (t + 1) ^ (α + β) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by linarith) _),
      one_mul]
    linarith
  have h2 : 2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹ ≤
      4 * π ^ 2 * 2 ^ (α + β) * (t ^ β / (t + 1) ^ (α + β)) :=
    (mul_le_mul_of_nonneg_left hφ_bd (mul_nonneg (by positivity)
      (Real.rpow_nonneg ht.le β))).trans_eq (by ring)
  have hpos_t : 0 ≤ 2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le β))
      (inv_nonneg.mpr (by positivity))
  refine (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add h1 (le_trans (le_of_eq (abs_of_nonneg hpos_t)) h2)))
    (by norm_num)).trans_eq ?_
  ring

private noncomputable def witnessTraj (t : ℝ) : W1p0 volume unitSquareDomain 2 :=
  (1 + t ^ 2)⁻¹ • unitSquareInitialDatum

private lemma witnessTraj_def (t : ℝ) :
    witnessTraj t = (1 + t ^ 2)⁻¹ • unitSquareInitialDatum :=
  rfl

private noncomputable def witnessTrajDeriv (t : ℝ) :
    Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (-2 * t / (1 + t ^ 2) ^ 2) • W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)

private lemma witnessTrajDeriv_def (t : ℝ) :
    witnessTrajDeriv t =
      (-2 * t / (1 + t ^ 2) ^ 2) •
        W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2) :=
  rfl

private noncomputable def witnessSource (α β t : ℝ) :
    Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t + 2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹) •
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)

private lemma witnessSource_def (α β t : ℝ) :
    witnessSource α β t =
      (caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t + 2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹) •
        W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2) :=
  rfl

private lemma witnessTraj_energy_eq (t : ℝ) :
    energyFormH1 (fun _ ↦ 1) 0 0 (witnessTraj t : W1p volume unitSquareDomain 2)
        (witnessTraj t : W1p volume unitSquareDomain 2) =
      (1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * (2 * π ^ 2 * 25) := by
  let u₀ : W1p volume unitSquareDomain 2 := unitSquareInitialDatum
  let ut : W1p volume unitSquareDomain 2 := witnessTraj t
  have hsymm : ∀ a b : W1p volume unitSquareDomain 2,
      energyFormH1 (fun _ ↦ 1) 0 0 a b = energyFormH1 (fun _ ↦ 1) 0 0 b a :=
    energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := unitSquareDomain)
      (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
  have hsharp0 : energyFormH1 (fun _ ↦ 1) 0 0 u₀ u₀ = 2 * π ^ 2 * 5 ^ 2 := by
    have hsharp := unitSquare_poincare_sharp
    rw [norm_unitSquareInitialDatum] at hsharp
    exact hsharp.symm
  have hu_smul : ut = (1 + t ^ 2)⁻¹ • u₀ := Submodule.coe_smul (1 + t ^ 2)⁻¹ unitSquareInitialDatum
  calc energyFormH1 (fun _ ↦ 1) 0 0 ut ut
      = energyFormH1 (fun _ ↦ 1) 0 0 ((1 + t ^ 2)⁻¹ • u₀) ut := by rw [hu_smul]
    _ = (1 + t ^ 2)⁻¹ * energyFormH1 (fun _ ↦ 1) 0 0 u₀ ut :=
        energyFormH1_smul_left (fun _ ↦ 1) 0 0 (1 + t ^ 2)⁻¹ u₀ ut
    _ = (1 + t ^ 2)⁻¹ * energyFormH1 (fun _ ↦ 1) 0 0 ut u₀ := by rw [hsymm u₀ ut]
    _ = (1 + t ^ 2)⁻¹ * energyFormH1 (fun _ ↦ 1) 0 0 ((1 + t ^ 2)⁻¹ • u₀) u₀ := by rw [hu_smul]
    _ = (1 + t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹ * energyFormH1 (fun _ ↦ 1) 0 0 u₀ u₀) := by
        rw [energyFormH1_smul_left (fun _ ↦ 1) 0 0 (1 + t ^ 2)⁻¹ u₀ u₀]
    _ = (1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * (2 * π ^ 2 * 25) := by rw [hsharp0]; ring

private lemma witnessTraj_hasIntegrableTimeDerivOn (T : ℝ) :
    HasIntegrableTimeDerivOn
      (fun t ↦ W1p.value (witnessTraj t : W1p volume unitSquareDomain 2))
      witnessTrajDeriv 0 T := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun t ↦ -2 * t / (1 + t ^ 2) ^ 2
  let v₀ : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
  have hval_eq : ∀ t : ℝ, W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) = φ t • v₀ :=
    fun t ↦ unitSquare_value_smul (φ t) unitSquareInitialDatum
  simp_rw [hval_eq]
  rw [show witnessTrajDeriv = fun t ↦ φ' t • v₀ from funext witnessTrajDeriv_def]
  have hcont_φ' : ContinuousOn φ' (Icc 0 T) :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.add (continuousOn_id.pow 2)).pow 2) fun _ _ ↦ by positivity
  refine ⟨(hcont_φ'.smul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self,
    fun t ht ↦ ?_, ?_⟩
  · rw [integral_smul_const φ' v₀, show ∫ s in Ioo 0 t, φ' s = φ t - φ 0 by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ inv_one_add_sq_hasDerivAt s)
        ((hcont_φ'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1),
      sub_smul, add_sub_cancel]
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t _ ↦ (inv_one_add_sq_hasDerivAt t).smul_const v₀

private lemma witnessTraj_pde_ae (α β T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in unitSquareDomain, W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) x *
          (caputoDeriv α 0 (fun r ↦
            W1p.value (witnessTraj r : W1p volume unitSquareDomain 2)) t) x) +
        t ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (witnessTraj t : W1p volume unitSquareDomain 2)
          (witnessTraj t : W1p volume unitSquareDomain 2) =
      ∫ x in unitSquareDomain, W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) x *
        (witnessSource α β t) x := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun t ↦ -2 * t / (1 + t ^ 2) ^ 2
  let v₀ : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
  have hval_eq : ∀ t : ℝ, W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) = φ t • v₀ :=
    fun t ↦ unitSquare_value_smul (φ t) unitSquareInitialDatum
  rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t _ ↦ ?_
  have hcap_u : caputoDeriv α 0
      (fun r ↦ W1p.value (witnessTraj r : W1p volume unitSquareDomain 2)) t =
      caputoDeriv α 0 φ t • v₀ := by
    simp_rw [hval_eq]
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    have h1 : ∫ s in Ioo 0 t,
          ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
            deriv (fun r ↦ φ r • v₀) s =
        ∫ s in Ioo 0 t,
          (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * φ' s) • v₀ :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [((inv_one_add_sq_hasDerivAt s).smul_const v₀).deriv, smul_smul]
    have h2 : ∫ s in Ioo 0 t,
          ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv φ s =
        ∫ s in Ioo 0 t,
          ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * φ' s :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [(inv_one_add_sq_hasDerivAt s).deriv, smul_eq_mul]
    rw [h1, integral_smul_const, h2]
  have hinner_pair : ∀ b : ℝ,
      ∫ x in unitSquareDomain, W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) x *
          (b • v₀ :
            Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) x =
        φ t * b * 25 := fun b ↦ by
    have hL2 : ∫ x in unitSquareDomain,
          W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) x *
          (b • v₀ :
            Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) x =
        ⟪φ t • v₀, b • v₀⟫_ℝ := by
      rw [L2.inner_def, hval_eq t]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
    rw [hL2, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_unitSquareInitialDatum]; ring
  rw [hcap_u, hinner_pair (caputoDeriv α 0 φ t), witnessTraj_energy_eq t, witnessSource_def]
  rw [hinner_pair (caputoDeriv α 0 φ t + 2 * π ^ 2 * t ^ β * φ t)]
  dsimp only [φ]; ring

private lemma witnessTraj_zero : witnessTraj 0 = unitSquareInitialDatum := by
  rw [witnessTraj_def]; norm_num

private lemma witnessTraj_pos_norm {t : ℝ} (ht : 0 ≤ t) :
    witnessTraj t ≠ 0 ∧
      ‖W1p.value (witnessTraj t : W1p volume unitSquareDomain 2)‖ = 5 / (1 + t ^ 2) := by
  have _ := ht
  let φ : ℝ → ℝ := fun r ↦ (1 + r ^ 2)⁻¹
  let v₀ : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
  have hv₀_norm : ‖v₀‖ = 5 := norm_unitSquareInitialDatum
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hval_eq : W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) = φ t • v₀ :=
    unitSquare_value_smul (φ t) unitSquareInitialDatum
  have hφ_pos : 0 < φ t := inv_pos.mpr (by positivity)
  refine ⟨fun h0 ↦ hv₀_ne ?_, ?_⟩
  · have := congrArg (fun w : W1p0 volume unitSquareDomain 2 ↦
      W1p.value (w : W1p volume unitSquareDomain 2)) h0
    rw [hval_eq, ← W1p0.valueL_apply, map_zero] at this
    exact (smul_eq_zero.mp this).resolve_left hφ_pos.ne'
  · rw [hval_eq, norm_smul, Real.norm_of_nonneg hφ_pos.le, hv₀_norm]
    dsimp only [φ]; ring

private lemma witnessTraj_nonneg_ae (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
      (W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) := by
  let φ : ℝ → ℝ := fun r ↦ (1 + r ^ 2)⁻¹
  let v₀ : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
  have hval : W1p.value (witnessTraj t : W1p volume unitSquareDomain 2) = φ t • v₀ :=
    unitSquare_value_smul (φ t) unitSquareInitialDatum
  rw [hval]
  have hφ_nn : 0 ≤ φ t := inv_nonneg.mpr (by positivity)
  filter_upwards [Lp.coeFn_smul (φ t) v₀, unitSquareInitialDatum_nonneg_ae] with x h1 h2
  rw [Pi.zero_apply] at h2 ⊢; rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hφ_nn h2

private lemma witnessSource_bound {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hαβ : α + β ≤ 2) (ht : 0 < t) :
    ‖witnessSource α β t‖ ≤
      (5 * ((18 / (1 - α)) * 2 ^ (α + β) / Real.Gamma (1 - α) + 4 * π ^ 2 * 2 ^ (α + β))) *
        t ^ β / (t + 1) ^ (α + β) := by
  have hnorm_f : ‖witnessSource α β t‖ =
      |caputoDeriv α 0 (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t +
        2 * π ^ 2 * t ^ β * (1 + t ^ 2)⁻¹| * 5 := by
    rw [witnessSource_def, norm_smul, Real.norm_eq_abs, norm_unitSquareInitialDatum]
  rw [hnorm_f]
  exact unitSquare_witness_scalar_bound hα0 hα1 hβ hαβ ht

/-- Non-vacuity benchmark for `unitSquare_continuous_pde_decay`: for any $0 < \alpha < 1$ and
$-\alpha < \beta$ with $\alpha + \beta \le 2$, the product-sine trajectory
$u(t, x) = (1 + t^2)^{-1} u_0(x)$ satisfies all hypotheses of the continuous PDE decay theorem on
$(0, 1)^2$ with exact $L^2((0, 1)^2)$ norm $5 / (1 + t^2)$ and uniform Mittag-Leffler decay
estimate. -/
theorem unitSquare_continuous_pde_witness {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hαβ : α + β ≤ 2) :
    ∃ (K : ℝ) (u : ℝ → W1p0 volume unitSquareDomain 2)
      (u' f : ℝ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))),
      0 < K ∧ u 0 = unitSquareInitialDatum ∧
      (∀ t : ℝ, 0 ≤ t → u t ≠ 0 ∧
        ‖W1p.value (u t : W1p volume unitSquareDomain 2)‖ = 5 / (1 + t ^ 2)) ∧
      (∀ T : ℝ, 0 < T →
        HasIntegrableTimeDerivOn (fun t ↦ W1p.value (u t : W1p volume unitSquareDomain 2)) u' 0 T) ∧
      (∀ t : ℝ, 0 ≤ t →
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
          (W1p.value (u t : W1p volume unitSquareDomain 2) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β)) ∧
      (∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x *
            (caputoDeriv α 0 (fun r ↦ W1p.value (u r : W1p volume unitSquareDomain 2)) t) x) +
          t ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (u t : W1p volume unitSquareDomain 2)
            (u t : W1p volume unitSquareDomain 2) =
        ∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x * (f t) x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        ‖W1p.value (u t : W1p volume unitSquareDomain 2)‖ ≤ C / (1 + t ^ (α + β)) := by
  let K : ℝ := 5 * ((18 / (1 - α)) * 2 ^ (α + β) / Real.Gamma (1 - α) + 4 * π ^ 2 * 2 ^ (α + β))
  have h1α : 0 < 1 - α := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hK : 0 < K := by positivity
  obtain ⟨C, hC_pos, hdecay⟩ := unitSquare_continuous_pde_decay hα0 hα1 hβ hK
    (fun T _ ↦ witnessTraj_hasIntegrableTimeDerivOn T)
    (fun t _ ↦ witnessTraj_nonneg_ae t)
    (fun _ ht ↦ witnessSource_bound hα0 hα1 hβ hαβ ht)
    (fun T _ ↦ witnessTraj_pde_ae α β T)
  refine ⟨K, witnessTraj, witnessTrajDeriv, witnessSource α β, ?_⟩
  exact ⟨hK, witnessTraj_zero, fun _ ht ↦ witnessTraj_pos_norm ht,
    fun T _ ↦ witnessTraj_hasIntegrableTimeDerivOn T,
    fun t _ ↦ witnessTraj_nonneg_ae t,
    fun _ ht ↦ witnessSource_bound hα0 hα1 hβ hαβ ht,
    fun T _ ↦ witnessTraj_pde_ae α β T, C, hC_pos, hdecay⟩

end ContinuousPDEWitness

end Papers.arxiv_2407_00893
