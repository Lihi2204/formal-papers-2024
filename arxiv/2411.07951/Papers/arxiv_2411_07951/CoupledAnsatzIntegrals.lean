module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.SelfInteractionIntegrals

/-!
# Logarithmic `U³`-Coupling Expansions (`U³ V³` and `U³ V² Z_{k,t}`)

Proves the sharp logarithmic `U³`-coupling expansions (`integral_U_cubed_V_cubed_sub_le`,
`neg_beta_div_three_integral_U_cubed_V_cubed_sub_le`, `integral_U_cubed_V_sq_Zkt_sub_le`,
`beta_integral_U_cubed_V_sq_Zkt_sub_le`) required by Propositions `\ref{P.expansion2}` and
`\ref{P.reduction3}` for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical
systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.integral_U_cubed_V_cubed_sub_le`,
  `neg_beta_div_three_integral_U_cubed_V_cubed_sub_le`:
  sharp logarithmic `U³ V³` coupling expansion `\eqref{E.conclussionEnergyExpansion}`.
* `integral_U_cubed_V_sq_Zkt_sub_le`, `beta_integral_U_cubed_V_sq_Zkt_sub_le`:
  sharp logarithmic `I₂ = β ∫ U³ V² Z_{k,t}` expansion with remainder `O(δ_β / |log δ_β|)`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.expansion2}` (L1304–1339):
    `integral_U_cubed_V_cubed_sub_le`, `neg_beta_div_three_integral_U_cubed_V_cubed_sub_le`.
  * Proposition `\ref{P.reduction3}` (L1720–1734):
    `integral_U_cubed_V_sq_Zkt_sub_le`, `beta_integral_U_cubed_V_sq_Zkt_sub_le`.

## Formalization Notes

See `Papers/arxiv_2411_07951/README.md` (`## Formalization Notes`) and `Errata.lean` for
Proposition `\ref{P.reduction3}` (where `I₂` has true remainder
`O(|β| δ_β^{3/2}) = O(δ_β / |log δ_β|)` proved in `beta_integral_U_cubed_V_sq_Zkt_sub_le`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 2. Logarithmic `U³`-Coupling Expansions (`U³ V³` and `U³ V² Z_{k,t}`) -/

private lemma pv_omega1_three_le (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (hm : m ≤ 2)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∫ x in Omega1 k t β,
          U x ^ 3 * Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (3 - m) ≤
        C * deltaBeta β ^ (3 / 2 : ℝ) := by
  let _ : NeZero k := ⟨by omega⟩
  have hm_sum : (m : ℝ) + ((3 - m : ℕ) : ℝ) = 3 := by
    rw [Nat.cast_sub (by omega : m ≤ 3)]; ring
  have hm_lt3 : (m : ℝ) < 3 := by exact_mod_cast (by omega : m < 3)
  obtain ⟨C₀, hC₀, hbd⟩ := lemma_PremoselliVetois_fixed_k k hk
    (ν := (m : ℝ)) (γ := ((3 - m : ℕ) : ℝ)) (Nat.cast_nonneg m) (Nat.cast_nonneg _)
    (by linarith) ha hab
  let M_f : ℝ := 1 + (k : ℝ) ^ ((m : ℝ) - 3)
  have hMf : 0 < M_f := by dsimp only [M_f]; positivity
  refine ⟨C₀ * M_f, mul_pos hC₀ hMf, fun {β} hβ {t} ht ↦ ?_⟩
  have h_eq : ∫ x in Omega1 k t β,
      U x ^ 3 * Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (3 - m) =
      ∫ x in Omega1 k t β,
        U x ^ (6 - (m : ℝ) - ((3 - m : ℕ) : ℝ)) * Utj k t β 0 x ^ (m : ℝ) *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ ((3 - m : ℕ) : ℝ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show 6 - (m : ℝ) - ((3 - m : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num; linarith,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast])
  rw [h_eq]
  refine (hbd hβ ht).trans ?_
  rw [f2_def, ite_eq_left_iff.mpr fun h ↦ (h hm_lt3).elim, hm_sum]
  exact le_of_eq (by dsimp only [M_f]; ring)

private lemma integral_compl_U_cubed_bubble_cubed_le {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) {ξ₀ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ₀‖ ≤ 1) :
    ∫ x in (ball ξ₀ r₀)ᶜ, U x ^ 3 * bubble ε ξ₀ x ^ 3 ≤
      (64 * (3 : ℝ) ^ (3 / 2 : ℝ) *
        (∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-3 : ℝ)) / r₀ ^ 3) *
        ε ^ (3 / 2 : ℝ) := by
  have hi3 := integrable_one_add_norm_sq_neg_ai (τ := 3) (by norm_num)
  have h_pt : ∀ x ∈ (ball ξ₀ r₀)ᶜ,
      U x ^ 3 * bubble ε ξ₀ x ^ 3 ≤
        (64 * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 3 * ε ^ (3 / 2 : ℝ)) *
          (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := fun x hx ↦ by
    have hx_ge : r₀ ≤ ‖x - ξ₀‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hx
    have h_cmp : r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2) ≤ ‖x - ξ₀‖ := by
      by_cases hx2 : ‖x‖ ≤ 2
      · have hs4 : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 4 := by
          rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
        calc r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2) ≤ r₀ / 4 * 4 := by gcongr
          _ = r₀ := by ring
          _ ≤ ‖x - ξ₀‖ := hx_ge
      · push Not at hx2
        have htr : ‖x‖ ≤ ‖x - ξ₀‖ + ‖ξ₀‖ := norm_le_insert' x ξ₀ |>
          fun _ ↦ by simpa only [sub_add_cancel] using norm_add_le (x - ξ₀) ξ₀
        have hx_half : ‖x‖ / 2 ≤ ‖x - ξ₀‖ := by linarith
        have hs2x : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 2 * ‖x‖ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖x‖)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        calc r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2)
            ≤ 1 / 4 * (2 * ‖x‖) := mul_le_mul (by linarith) hs2x (by positivity) (by norm_num)
          _ = ‖x‖ / 2 := by ring
          _ ≤ ‖x - ξ₀‖ := hx_half
    have hb_le : bubble ε ξ₀ x ≤
        4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [bubble_eq_sqrt_div hε, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hden : r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2) ≤ Real.sqrt (ε ^ 2 + ‖x - ξ₀‖ ^ 2) :=
        h_cmp.trans ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])))
      have hinv := inv_anti₀ (by positivity) hden
      calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * (Real.sqrt (ε ^ 2 + ‖x - ξ₀‖ ^ 2))⁻¹
          ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ε * (r₀ / 4 * Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by
            gcongr
        _ = 4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by
            field_simp [hr₀.ne']
    have hb3 := pow_le_pow_left₀ (bubble_nonneg hε.le _ _) hb_le 3
    have hU3 : U x ^ 3 = (3 : ℝ) ^ (3 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [U_def, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 3,
        ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) 3,
        ← Real.rpow_mul (by positivity)]; norm_num
    have h3_add : (3 : ℝ) ^ (3 / 4 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    have hε3 : Real.sqrt ε ^ 3 = ε ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le]; norm_num
    have hx3 : (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 3 =
        (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]; norm_num
    calc U x ^ 3 * bubble ε ξ₀ x ^ 3
        ≤ ((3 : ℝ) ^ (3 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) *
            (4 * (3 : ℝ) ^ (1 / 4 : ℝ) / r₀ * Real.sqrt ε *
              (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 3 := by
          rw [← hU3]; exact mul_le_mul_of_nonneg_left hb3 (pow_nonneg (U_nonneg x) 3)
      _ = (64 * ((3 : ℝ) ^ (3 / 4 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3) / r₀ ^ 3 *
            Real.sqrt ε ^ 3) *
            ((1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 3) := by ring
      _ = (64 * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 3 * ε ^ (3 / 2 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
          rw [h3_add, hε3, hx3]
  have hmono : ∫ x in (ball ξ₀ r₀)ᶜ, U x ^ 3 * bubble ε ξ₀ x ^ 3 ≤
      ∫ x in (ball ξ₀ r₀)ᶜ,
        (64 * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 3 * ε ^ (3 / 2 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ mul_nonneg (pow_nonneg (U_nonneg x) 3)
        (pow_nonneg (bubble_nonneg hε.le _ _) 3))
      (hi3.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    exact h_pt x hx
  refine hmono.trans ?_
  rw [integral_const_mul]
  have hle_all := setIntegral_le_integral (s := (ball ξ₀ r₀)ᶜ) hi3
    (ae_of_all _ fun _ ↦ by positivity)
  calc (64 * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 3 * ε ^ (3 / 2 : ℝ)) *
          ∫ x in (ball ξ₀ r₀)ᶜ, (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)
      ≤ (64 * (3 : ℝ) ^ (3 / 2 : ℝ) / r₀ ^ 3 * ε ^ (3 / 2 : ℝ)) *
          ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_left hle_all (by positivity)
    _ = _ := by ring

private lemma U_cubed_shift_sub_le {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {ξ₀ : EuclideanSpace ℝ (Fin 3)} (hξ_sq : ‖ξ₀‖ ^ 2 = 1 - ε ^ 2)
    (y : EuclideanSpace ℝ (Fin 3)) :
    |U (ε • y + ξ₀) ^ 3 - (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))| ≤
      3 * (3 : ℝ) ^ (3 / 4 : ℝ) * (ε * ‖y‖ + ε ^ 2) := by
  let P := Real.sqrt (1 + ‖ε • y + ξ₀‖ ^ 2)
  let P₀ := Real.sqrt (1 + ‖ξ₀‖ ^ 2)
  let Q := Real.sqrt 2
  have hP1 : 1 ≤ P := by
    dsimp only [P]
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ε • y + ξ₀‖])
  have hP0_1 : 1 ≤ P₀ := by
    dsimp only [P₀]
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ₀‖])
  have hQ1 : 1 ≤ Q := by
    dsimp only [Q]
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hP_pos : 0 < P := zero_lt_one.trans_le hP1
  have hP0_pos : 0 < P₀ := zero_lt_one.trans_le hP0_1
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ1
  have hU3 : U (ε • y + ξ₀) ^ 3 = (3 : ℝ) ^ (3 / 4 : ℝ) * (P ^ 3)⁻¹ := by
    dsimp only [P]
    rw [U_def, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * (3 : ℕ) = 3 / 4 by norm_num,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_pow]
  have hc3 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (Q ^ 3)⁻¹ := by
    dsimp only [Q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul two_pos.le,
      Real.rpow_neg two_pos.le]; norm_num
  have h_inv3 : |(P ^ 3)⁻¹ - (Q ^ 3)⁻¹| ≤ 3 * |P - Q| := by
    have hid : (P ^ 3)⁻¹ - (Q ^ 3)⁻¹ =
        (Q - P) * ((P ^ 3 * Q)⁻¹ + (P ^ 2 * Q ^ 2)⁻¹ + (P * Q ^ 3)⁻¹) := by
      field_simp [hP_pos.ne', hQ_pos.ne']; ring
    have hd1 : (P ^ 3 * Q)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hQ1)
    have hd2 : (P ^ 2 * Q ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hQ1))
    have hd3 : (P * Q ^ 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hQ1))
    have hsum_pos : 0 < (P ^ 3 * Q)⁻¹ + (P ^ 2 * Q ^ 2)⁻¹ + (P * Q ^ 3)⁻¹ := by positivity
    rw [hid, abs_mul, abs_sub_comm Q P, abs_of_pos hsum_pos]
    calc |P - Q| * ((P ^ 3 * Q)⁻¹ + (P ^ 2 * Q ^ 2)⁻¹ + (P * Q ^ 3)⁻¹)
        ≤ |P - Q| * 3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 3 * |P - Q| := by ring
  have h_PP0 : |P - P₀| ≤ ε * ‖y‖ := by
    have hdiff : P - P₀ =
        (‖ε • y + ξ₀‖ - ‖ξ₀‖) * ((‖ε • y + ξ₀‖ + ‖ξ₀‖) / (P + P₀)) := by
      have hp2 : P ^ 2 = 1 + ‖ε • y + ξ₀‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hp02 : P₀ ^ 2 = 1 + ‖ξ₀‖ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [(by positivity : 0 < P + P₀).ne']
      linear_combination hp2 - hp02
    have hn1 : ‖ε • y + ξ₀‖ ≤ P := by
      dsimp only [P]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hn0 : ‖ξ₀‖ ≤ P₀ := by
      dsimp only [P₀]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrat : (‖ε • y + ξ₀‖ + ‖ξ₀‖) / (P + P₀) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have h_tri : |‖ε • y + ξ₀‖ - ‖ξ₀‖| ≤ ε * ‖y‖ := by
      refine (abs_norm_sub_norm_le (ε • y + ξ₀) ξ₀).trans_eq ?_
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
    rw [hdiff, abs_mul,
      abs_of_nonneg (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))]
    calc |‖ε • y + ξ₀‖ - ‖ξ₀‖| * ((‖ε • y + ξ₀‖ + ‖ξ₀‖) / (P + P₀))
        ≤ |‖ε • y + ξ₀‖ - ‖ξ₀‖| * 1 :=
          mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
      _ ≤ ε * ‖y‖ := by linarith
  have h_P0Q : |P₀ - Q| ≤ ε ^ 2 := by
    have hdiff : Q - P₀ = ε ^ 2 / (Q + P₀) := by
      have hq2 : Q ^ 2 = 2 := Real.sq_sqrt two_pos.le
      have hp02 : P₀ ^ 2 = 2 - ε ^ 2 := by
        dsimp only [P₀]; rw [Real.sq_sqrt (by positivity), hξ_sq]; ring
      field_simp [(by positivity : 0 < Q + P₀).ne']
      linear_combination hq2 - hp02
    rw [abs_sub_comm, hdiff, abs_of_pos (by positivity)]
    exact div_le_self (sq_nonneg ε) (by linarith)
  rw [hU3, hc3, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc (3 : ℝ) ^ (3 / 4 : ℝ) * |(P ^ 3)⁻¹ - (Q ^ 3)⁻¹|
      ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * (3 * |P - Q|) :=
        mul_le_mul_of_nonneg_left h_inv3 (by positivity)
    _ ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * (3 * (|P - P₀| + |P₀ - Q|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_sub_le P P₀ Q) (by norm_num)) (by positivity)
    _ ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * (3 * (ε * ‖y‖ + ε ^ 2)) := by gcongr
    _ = 3 * (3 : ℝ) ^ (3 / 4 : ℝ) * (ε * ‖y‖ + ε ^ 2) := by ring

private lemma integral_ball_norm_add_one_rpow_neg_three_halves_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤
      8 * Real.pi * R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  have hm_dom : Measurable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (measurable_id.norm.add measurable_const).mul
      ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const _)
  have hint : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (ball 0 R) volume := by
    refine (integrableOn_const (C := R + 1) (hs := measure_ball_lt_top.ne)).mono'
      hm_dom.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    have hyR : ‖y‖ ≤ R := (Metric.mem_ball.mp hy).le |> fun h ↦ by simpa using h
    have hr1 : (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by norm_num)
    calc (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
        ≤ (R + 1) * 1 := mul_le_mul (by linarith) hr1 (by positivity) (by positivity)
      _ = R + 1 := mul_one _
  have hnn : ∀ y : EuclideanSpace ℝ (Fin 3),
      0 ≤ (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := fun _ ↦ by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  let g : ℝ → ℝ≥0∞ :=
    (Iio R).indicator fun r ↦ ENNReal.ofReal ((r + 1) * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)))
  have hg_m : Measurable g :=
    ((((measurable_id.add measurable_const).mul
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal)).indicator
      measurableSet_Iio
  have h_ind : (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ENNReal.ofReal ((‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), g ‖y - 0‖ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    simp only [g, sub_zero, Metric.mem_ball, dist_zero_right, mem_Iio, indicator]
  rw [h_ind, lintegral_radial_fin_ofReal 3 (by omega) 0 g hg_m,
    show (3 - 1 : ℕ) = 2 from rfl, sphereVol_three]
  have h_rad_le : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r ≤
      ∫⁻ _r in Ioo (0 : ℝ) R, ENNReal.ofReal 2 := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine (setLIntegral_mono' (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      fun r hr ↦ ?_).trans ((lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _))
    have hr0 : 0 < r := hr
    dsimp only [g]
    by_cases hlt : r < R
    · rw [indicator_of_mem (s := Iio R) hlt, indicator_of_mem (s := Ioo 0 R) ⟨hr0, hlt⟩,
        ← ENNReal.ofReal_mul (sq_nonneg r)]
      refine ENNReal.ofReal_le_ofReal ?_
      let s := Real.sqrt (1 + r ^ 2)
      have hs_r : r ≤ s := by
        dsimp only [s]; conv_lhs => rw [← Real.sqrt_sq hr0.le]
        exact Real.sqrt_le_sqrt (by linarith)
      have hs_1 : 1 ≤ s := by
        dsimp only [s]; conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
      have hs3_inv : (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) = (s ^ 3)⁻¹ := by
        dsimp only [s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          Real.rpow_neg (by positivity)]; norm_num
      rw [hs3_inv]
      have hr3 : r ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr0.le hs_r 3
      have hr2 : r ^ 2 ≤ s ^ 3 :=
        (pow_le_pow_left₀ hr0.le hs_r 2).trans
          (by
            have : s ^ 2 * 1 ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left hs_1 (sq_nonneg s)
            linarith)
      calc r ^ 2 * ((r + 1) * (s ^ 3)⁻¹) = (r ^ 3 + r ^ 2) * (s ^ 3)⁻¹ := by ring
        _ ≤ (s ^ 3 + s ^ 3) * (s ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))
        _ = 2 := by field_simp [(zero_lt_one.trans_le hs_1).ne']; ring
    · rw [indicator_of_notMem (s := Iio R) hlt, mul_zero]; exact zero_le
  calc ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r
      ≤ ENNReal.ofReal (4 * Real.pi) * ∫⁻ _r in Ioo (0 : ℝ) R, ENNReal.ofReal 2 := by gcongr
    _ ≤ ENNReal.ofReal (8 * Real.pi * R) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma integral_ball_U_cubed_Utj_zero_cubed_sub_le (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let r₀ : ℝ := (2 * (k : ℝ))⁻¹
    ∃ C_b > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → b * deltaBeta β ≤ r₀ →
      ∀ {t : ℝ}, t ∈ Icc a b →
      |(∫ x in ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3) -
        3 * Real.sqrt 6 * Real.pi * (t * deltaBeta β) ^ (3 / 2 : ℝ) *
          (|Real.log (deltaBeta β)|)| ≤
        C_b * deltaBeta β ^ (3 / 2 : ℝ) := by
  have hb : 0 < b := ha.trans hab
  let r₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [← one_div]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact one_div_le_one_div_of_le two_pos (by linarith)
  let M_log : ℝ := max |Real.log (2 * r₀ / a) - 1| |Real.log (2 * r₀ / b) - 1|
  let K_rem : ℝ := (3 : ℝ) ^ (3 / 4 : ℝ) * (24 * Real.pi * (3 : ℝ) ^ (3 / 4 : ℝ) * r₀) +
    (3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (3 * Real.pi + 4 * Real.pi * M_log)
  refine ⟨K_rem * b ^ (3 / 2 : ℝ) + 1, by dsimp only [K_rem, M_log]; positivity,
    fun {β} hβ hbδ {t} ht ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  let ε : ℝ := t * deltaBeta β
  have hε_pos : 0 < ε := mul_pos ht0 hδ0
  have hε_r₀ : ε ≤ r₀ := (mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ
  have hε_half : ε ≤ 1 / 2 := hε_r₀.trans hr₀_le_half
  have hR_ge1 : 1 ≤ r₀ / ε := (one_le_div hε_pos).mpr hε_r₀
  let ξ₀ := xi k t β 0
  have hξ_sq : ‖ξ₀‖ ^ 2 = 1 - ε ^ 2 := by
    have htδ2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
      have hsq : ε ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ hε_pos.le (hε_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) 2
      dsimp only [ε] at hsq; rwa [mul_pow, one_pow] at hsq
    simpa only [ξ₀, ε, mul_pow] using norm_sq_xi htδ2 (0 : Fin k)
  have h_chg : ∫ x in ball ξ₀ r₀, U x ^ 3 * Utj k t β 0 x ^ 3 =
      ε ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
          U (ε • y + ξ₀) ^ 3 * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    let g_y : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε)).indicator
        fun y ↦ ε ^ (-(3 / 2 : ℝ)) * (3 : ℝ) ^ (3 / 4 : ℝ) *
          (U (ε • y + ξ₀) ^ 3 * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
    have h_cv := TauCeti.integral_comp_inv_smul_sub hε_pos ξ₀ g_y
    have h_lhs : ∫ x in ball ξ₀ r₀, U x ^ 3 * Utj k t β 0 x ^ 3 =
        ∫ x, g_y (ε⁻¹ • (x - ξ₀)) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hmem : x ∈ ball ξ₀ r₀ ↔
          ε⁻¹ • (x - ξ₀) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε) := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_lt_iff₀' hε_pos,
          div_mul_cancel₀ _ hε_pos.ne']
      by_cases hx : x ∈ ball ξ₀ r₀
      · dsimp only [g_y]
        rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx),
          smul_inv_smul₀ hε_pos.ne', sub_add_cancel, Utj_def, bubble_def,
          show t * deltaBeta β = ε from rfl, show xi k t β 0 = ξ₀ from rfl, U_def, U_def, mul_pow,
          mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul hε_pos.le,
          ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 + ‖ε⁻¹ • (x - ξ₀)‖ ^ 2) ^ (-(1 / 2 : ℝ))) 3,
          ← Real.rpow_mul (by positivity)]
        norm_num; ring
      · dsimp only [g_y]; rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]
    rw [h_lhs, h_cv]; dsimp only [g_y]
    rw [integral_indicator measurableSet_ball, integral_const_mul, Nat.cast_ofNat, ← mul_assoc,
      show ε ^ (3 : ℝ) * (ε ^ (-(3 / 2 : ℝ)) * (3 : ℝ) ^ (3 / 4 : ℝ)) =
        ε ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) by
        rw [← mul_assoc, ← Real.rpow_add hε_pos]; norm_num]
  rw [h_chg]
  let c_U : ℝ := (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))
  have hm_ker : Measurable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (measurable_const.add (measurable_id.norm.pow_const 2)).pow_const _
  have hint_ker : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (ball 0 (r₀ / ε)) volume := by
    refine (integrableOn_const (C := 1) (hs := measure_ball_lt_top.ne)).mono'
      hm_ker.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by norm_num)
  have hint_prod : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        U (ε • y + ξ₀) ^ 3 * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (ball 0 (r₀ / ε)) volume := by
    have hm_u : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ U (ε • y + ξ₀) ^ 3) :=
      ((contDiff_U.continuous.measurable).comp
        ((measurable_id.const_smul ε).add measurable_const)).pow_const 3
    refine (hint_ker.const_mul ((3 : ℝ) ^ (3 / 4 : ℝ))).mono'
      (hm_u.mul hm_ker).aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (U_nonneg _) 3) (by positivity))]
    have hu3 : U (ε • y + ξ₀) ^ 3 ≤ (3 : ℝ) ^ (3 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (U_nonneg _) (U_le _) 3).trans_eq ?_
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hu3 (by positivity)
  have h_lip_int : |∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
      (U (ε • y + ξ₀) ^ 3 - c_U) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))| ≤
      24 * Real.pi * (3 : ℝ) ^ (3 / 4 : ℝ) * r₀ := by
    have hm_dom : Measurable
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
      (measurable_id.norm.add measurable_const).mul hm_ker
    have hint_dom : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (3 * (3 : ℝ) ^ (3 / 4 : ℝ) * ε) * ((‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))))
        (ball 0 (r₀ / ε)) volume := by
      refine ((integrableOn_const (C := r₀ / ε + 1) (hs := measure_ball_lt_top.ne)).mono'
        hm_dom.aestronglyMeasurable.restrict ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      have hyR : ‖y‖ ≤ r₀ / ε := (Metric.mem_ball.mp hy).le |> fun h ↦ by simpa using h
      have hr1 : (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by norm_num)
      calc (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
          ≤ (r₀ / ε + 1) * 1 := mul_le_mul (by linarith) hr1 (by positivity) (by positivity)
        _ = r₀ / ε + 1 := mul_one _
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_dom
        (ae_of_all _ fun y ↦ ?_)).trans ?_)
    · dsimp only
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))]
      have h1 := U_cubed_shift_sub_le hε_pos hε_half hξ_sq y
      have hε2 : ε * ‖y‖ + ε ^ 2 ≤ ε * (‖y‖ + 1) := by nlinarith
      calc |U (ε • y + ξ₀) ^ 3 - c_U| * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
          ≤ (3 * (3 : ℝ) ^ (3 / 4 : ℝ) * (ε * (‖y‖ + 1))) *
              (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (h1.trans (mul_le_mul_of_nonneg_left hε2 (by positivity))) (by positivity)
        _ = (3 * (3 : ℝ) ^ (3 / 4 : ℝ) * ε) *
              ((‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by ring
    · rw [integral_const_mul]
      calc (3 * (3 : ℝ) ^ (3 / 4 : ℝ) * ε) *
              ∫ y in ball 0 (r₀ / ε), (‖y‖ + 1) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
          ≤ (3 * (3 : ℝ) ^ (3 / 4 : ℝ) * ε) * (8 * Real.pi * (r₀ / ε)) :=
            mul_le_mul_of_nonneg_left
              (integral_ball_norm_add_one_rpow_neg_three_halves_le (by positivity))
              (by positivity)
        _ = 24 * Real.pi * (3 : ℝ) ^ (3 / 4 : ℝ) * r₀ := by field_simp [hε_pos.ne']; ring
  have h_polar := integral_ball_one_add_norm_sq_neg_three_halves hR_ge1
  have hR2_inv : 3 * Real.pi / (r₀ / ε) ^ 2 ≤ 3 * Real.pi :=
    div_le_self (by positivity) (one_le_pow₀ hR_ge1)
  have h_log_split : Real.log (2 * (r₀ / ε)) - 1 =
      |Real.log (deltaBeta β)| + (Real.log (2 * r₀ / t) - 1) := by
    dsimp only [ε]
    rw [show 2 * (r₀ / (t * deltaBeta β)) = (2 * r₀ / t) / deltaBeta β by ring,
      Real.log_div (by positivity) hδ0.ne', abs_log_deltaBeta_eq_neg_log hβ]
    ring
  have h_log_bd : |Real.log (2 * r₀ / t) - 1| ≤ M_log := by
    have h_lo : 2 * r₀ / b ≤ 2 * r₀ / t :=
      div_le_div_of_nonneg_left (by positivity) ht0 ht.2
    have h_hi : 2 * r₀ / t ≤ 2 * r₀ / a :=
      div_le_div_of_nonneg_left (by positivity) ha ht.1
    have hl_lo := Real.log_le_log (by positivity) h_lo
    have hl_hi := Real.log_le_log (by positivity) h_hi
    dsimp only [M_log]
    rw [abs_le]
    have h1 := le_abs_self (Real.log (2 * r₀ / b) - 1)
    have h2 := neg_abs_le (Real.log (2 * r₀ / b) - 1)
    have h3 := le_abs_self (Real.log (2 * r₀ / a) - 1)
    have h4 := neg_abs_le (Real.log (2 * r₀ / a) - 1)
    have hm1 := le_max_left |Real.log (2 * r₀ / a) - 1| |Real.log (2 * r₀ / b) - 1|
    have hm2 := le_max_right |Real.log (2 * r₀ / a) - 1| |Real.log (2 * r₀ / b) - 1|
    constructor <;> linarith
  have hc_prod : (3 : ℝ) ^ (3 / 4 : ℝ) * c_U * (4 * Real.pi) = 3 * Real.sqrt 6 * Real.pi := by
    dsimp only [c_U]
    have h3s : (3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) = 3 * Real.sqrt 3 := by
      rw [← Real.rpow_add (by norm_num), show (3 / 4 : ℝ) + 3 / 4 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    have h2s : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 = Real.sqrt 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
        Real.sqrt_eq_rpow]; norm_num
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (3 : ℝ) ^ (3 / 4 : ℝ) * ((3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
            (4 * Real.pi)
        = ((3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4) * Real.pi := by ring
      _ = 3 * (Real.sqrt 3 * Real.sqrt 2) * Real.pi := by rw [h3s, h2s]; ring
      _ = 3 * Real.sqrt 6 * Real.pi := by rw [h6]
  have h_34_cU : (3 : ℝ) ^ (3 / 4 : ℝ) * c_U =
      (3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [c_U]
    rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
  let I_full := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
    U (ε • y + ξ₀) ^ 3 * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
  let I_ker := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
    (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))
  have h_diff_I : I_full - c_U * I_ker =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / ε),
        (U (ε • y + ξ₀) ^ 3 - c_U) * (1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← integral_const_mul, ← integral_sub hint_prod (hint_ker.const_mul c_U)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  have h_rearr : ε ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * I_full -
      3 * Real.sqrt 6 * Real.pi * ε ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| =
      ε ^ (3 / 2 : ℝ) *
        ((3 : ℝ) ^ (3 / 4 : ℝ) * (I_full - c_U * I_ker) +
          (3 : ℝ) ^ (3 / 4 : ℝ) * c_U *
            ((I_ker - 4 * Real.pi * (Real.log (2 * (r₀ / ε)) - 1)) +
              4 * Real.pi * (Real.log (2 * r₀ / t) - 1))) := by
    rw [h_log_split, ← hc_prod]; ring
  dsimp only [ε] at h_rearr ⊢
  rw [h_rearr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
  have h_inner_bd : |(3 : ℝ) ^ (3 / 4 : ℝ) * (I_full - c_U * I_ker) +
      (3 : ℝ) ^ (3 / 4 : ℝ) * c_U *
        ((I_ker - 4 * Real.pi * (Real.log (2 * (r₀ / (t * deltaBeta β))) - 1)) +
          4 * Real.pi * (Real.log (2 * r₀ / t) - 1))| ≤ K_rem := by
    refine (abs_add_le _ _).trans ?_
    rw [h_diff_I, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (3 / 4 : ℝ)), h_34_cU,
      abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)))]
    have h_ker_bd : |(I_ker - 4 * Real.pi * (Real.log (2 * (r₀ / (t * deltaBeta β))) - 1)) +
        4 * Real.pi * (Real.log (2 * r₀ / t) - 1)| ≤ 3 * Real.pi + 4 * Real.pi * M_log := by
      refine (abs_add_le _ _).trans (add_le_add (h_polar.trans hR2_inv) ?_)
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left h_log_bd (by positivity)
    dsimp only [K_rem]
    exact add_le_add (mul_le_mul_of_nonneg_left h_lip_int (by positivity))
      (mul_le_mul_of_nonneg_left h_ker_bd (by positivity))
  have h_rpow_le : (t * deltaBeta β) ^ (3 / 2 : ℝ) ≤
      b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow ht0.le hδ0.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 (by norm_num))
      (Real.rpow_nonneg hδ0.le _)
  calc (t * deltaBeta β) ^ (3 / 2 : ℝ) *
          |(3 : ℝ) ^ (3 / 4 : ℝ) * (I_full - c_U * I_ker) +
            (3 : ℝ) ^ (3 / 4 : ℝ) * c_U *
              ((I_ker - 4 * Real.pi * (Real.log (2 * (r₀ / (t * deltaBeta β))) - 1)) +
                4 * Real.pi * (Real.log (2 * r₀ / t) - 1))|
      ≤ (b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ)) * K_rem :=
        mul_le_mul h_rpow_le h_inner_bd (abs_nonneg _) (by positivity)
    _ ≤ (K_rem * b ^ (3 / 2 : ℝ) + 1) * deltaBeta β ^ (3 / 2 : ℝ) := by
        nlinarith [Real.rpow_nonneg hδ0.le (3 / 2 : ℝ)]

/-- Sharp `U³ V³` coupling integral asymptotic (`\ref{P.expansion2}`, L1304–1338):
`∫_{ℝ³} U³ V³ dx = 3 \mathtt{c}_2 (t δ_β)^{3/2} |log δ_β| + O(δ_β^{3/2})` uniformly on `[a, b]`. -/
theorem integral_U_cubed_V_cubed_sub_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |(∫ x, U x ^ 3 * V k t β x ^ 3) -
        3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)| ≤
        C * deltaBeta β ^ (3 / 2 : ℝ) := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  let r₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [← one_div]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact one_div_le_one_div_of_le two_pos (by linarith)
  obtain ⟨β₀, hβ₀_lt, hβ₀⟩ := exists_beta_small_eps hk hb
  obtain ⟨C0, hC0, hPV0⟩ := pv_omega1_three_le k hk (m := 0) (by omega) ha hab
  obtain ⟨C1, hC1, hPV1⟩ := pv_omega1_three_le k hk (m := 1) (by omega) ha hab
  obtain ⟨C2, hC2, hPV2⟩ := pv_omega1_three_le k hk (m := 2) (by omega) ha hab
  obtain ⟨C_b, hCb, hball⟩ := integral_ball_U_cubed_Utj_zero_cubed_sub_le k hk ha hab
  let I3 : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-3 : ℝ)
  have hI3_nn : 0 ≤ I3 := integral_nonneg fun _ ↦ by positivity
  let C_out : ℝ := (64 * (3 : ℝ) ^ (3 / 2 : ℝ) * I3 / r₀ ^ 3) * b ^ (3 / 2 : ℝ)
  let C_tot : ℝ := (k : ℝ) * (3 * C2 + 3 * C1 + C0 + C_out + C_b)
  refine ⟨β₀, hβ₀_lt, C_tot + 1, by dsimp only [C_tot, C_out]; positivity,
    fun {β} hβ_le {t} ht ↦ ?_⟩
  obtain ⟨hβ, hbδ⟩ := hβ₀ hβ_le
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  let ε : ℝ := t * deltaBeta β
  have hε_pos : 0 < ε := mul_pos ht0 hδ0
  have hε_r₀ : ε ≤ r₀ := (mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ
  have htδ_half : |t * deltaBeta β| ≤ 1 / 2 := by
    rw [abs_of_pos hε_pos]; exact hε_r₀.trans hr₀_le_half
  have htδ_lt1 : t * deltaBeta β < 1 := by linarith [hε_r₀.trans hr₀_le_half]
  obtain ⟨_, hball_sub⟩ := sep_and_ball_subset_Omega1 hk htδ_half
  have h_symm : ∫ x, U x ^ 3 * V k t β x ^ 3 =
      (k : ℝ) * ∫ x in Omega1 k t β, U x ^ 3 * V k t β x ^ 3 := by
    have h := integral_Utj_Omega1_symm hk ht0 hβ htδ_lt1 3 3
    simpa only [Real.rpow_ofNat] using h
  have h_mem6_U0 : MemLp U 6 volume :=
    (memLp_embVal U_D1p0).ae_eq embVal_U_D1p0_ae
  have h_mem6_Utj : ∀ j : Fin k, MemLp (Utj k t β j) 6 volume := fun j ↦ by
    have : Utj k t β j = bubble ε (xi k t β j) := funext (Utj_def k t β j)
    rw [this]; exact memLp_bubble hε_pos _
  have h_mem6_V : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have h_int_UV : Integrable (fun x ↦ U x ^ 3 * V k t β x ^ 3) volume :=
    (integrable_six_L6 h_mem6_U0 h_mem6_U0 h_mem6_U0 h_mem6_V h_mem6_V h_mem6_V).congr
      (ae_of_all _ fun x ↦ by dsimp only; ring)
  have h_int_UA : Integrable (fun x ↦ U x ^ 3 * Utj k t β 0 x ^ 3) volume :=
    (integrable_six_L6 h_mem6_U0 h_mem6_U0 h_mem6_U0
      (h_mem6_Utj 0) (h_mem6_Utj 0) (h_mem6_Utj 0)).congr
      (ae_of_all _ fun x ↦ by dsimp only; ring)
  have h_rem_V : |∫ x in Omega1 k t β, (U x ^ 3 * V k t β x ^ 3 - U x ^ 3 * Utj k t β 0 x ^ 3)| ≤
      (3 * C2 + 3 * C1 + C0) * deltaBeta β ^ (3 / 2 : ℝ) := by
    have hi_pv (m : ℕ) (hm : m ≤ 2) : IntegrableOn
        (fun x ↦ U x ^ 3 * Utj k t β 0 x ^ m *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (3 - m))
        (Omega1 k t β) volume := by
      have h0 := integrableOn_Omega1_PremoselliVetois hk (ν := (m : ℝ)) (γ := ((3 - m : ℕ) : ℝ))
        (Nat.cast_nonneg m) (Nat.cast_nonneg _)
        (by rw [Nat.cast_sub (by omega : m ≤ 3)]; push_cast; linarith) ht0 hβ
      exact h0.congr_fun (fun x _ ↦ by
        dsimp only
        rw [show 6 - (m : ℝ) - ((3 - m : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : m ≤ 3)]; push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast])
        (measurableSet_Omega1 k t β)
    have hi2 := hi_pv 2 (by omega); have hi1 := hi_pv 1 (by omega)
    have hi0 := hi_pv 0 (by omega)
    have h_dom : IntegrableOn (fun x ↦
        3 * (U x ^ 3 * Utj k t β 0 x ^ 2 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 1) +
        3 * (U x ^ 3 * Utj k t β 0 x ^ 1 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
        (U x ^ 3 * Utj k t β 0 x ^ 0 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3))
        (Omega1 k t β) volume := ((hi2.const_mul 3).add (hi1.const_mul 3)).add hi0
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_dom
        (ae_of_all _ fun x ↦ ?_)).trans ?_)
    · have hV : V k t β x = Utj k t β 0 x + ∑ j ∈ Finset.univ.erase 0, Utj k t β j x :=
        V_eq_Utj_zero_add_sum t β x
      have hA : 0 ≤ Utj k t β 0 x := Utj_nonneg ht0.le hβ 0 x
      have hS : 0 ≤ ∑ j ∈ Finset.univ.erase 0, Utj k t β j x :=
        Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
      dsimp only
      rw [hV]
      have hnn : 0 ≤ U x ^ 3 * (Utj k t β 0 x + ∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3 -
          U x ^ 3 * Utj k t β 0 x ^ 3 :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA (le_add_of_nonneg_right hS) 3) (pow_nonneg (U_nonneg x) 3))
      rw [abs_of_nonneg hnn]
      exact le_of_eq (by ring)
    · rw [setIntegral_add3 (hi2.const_mul 3) (hi1.const_mul 3) hi0,
        integral_const_mul, integral_const_mul]
      have b2 := hPV2 hβ ht; have b1 := hPV1 hβ ht; have b0 := hPV0 hβ ht
      linarith
  have h_out : |∫ x in Omega1 k t β \ ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3| ≤
      C_out * deltaBeta β ^ (3 / 2 : ℝ) := by
    have hnn : ∀ x, 0 ≤ U x ^ 3 * Utj k t β 0 x ^ 3 := fun x ↦
      mul_nonneg (pow_nonneg (U_nonneg x) 3) (pow_nonneg (Utj_nonneg ht0.le hβ 0 x) 3)
    rw [abs_of_nonneg (setIntegral_nonneg
      ((measurableSet_Omega1 k t β).diff measurableSet_ball) fun x _ ↦ hnn x)]
    have hξ_le1 : ‖xi k t β 0‖ ≤ 1 := by
      have htδ2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
        linarith [mul_self_lt_mul_self hε_pos.le htδ_lt1]
      have hsq := norm_sq_xi htδ2 (0 : Fin k)
      have hprod_nn : 0 ≤ t ^ 2 * deltaBeta β ^ 2 :=
        mul_nonneg (sq_nonneg t) (sq_nonneg (deltaBeta β))
      exact (Real.le_sqrt_of_sq_le (by linarith)).trans_eq Real.sqrt_one
    have h1 : ∫ x in Omega1 k t β \ ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3 ≤
        ∫ x in (ball (xi k t β 0) r₀)ᶜ, U x ^ 3 * bubble ε (xi k t β 0) x ^ 3 := by
      have heq : (fun x ↦ U x ^ 3 * Utj k t β 0 x ^ 3) =
          fun x ↦ U x ^ 3 * bubble ε (xi k t β 0) x ^ 3 :=
        funext fun x ↦ by dsimp only [ε]; rw [Utj_def]
      have hsub_c : Omega1 k t β \ ball (xi k t β 0) r₀ ⊆ (ball (xi k t β 0) r₀)ᶜ :=
        fun _ hx ↦ hx.2
      rw [heq]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun x ↦ by rw [← heq]; exact hnn x)
        hsub_c.eventuallySubset
      rw [← heq]; exact h_int_UA.integrableOn
    refine h1.trans ((integral_compl_U_cubed_bubble_cubed_le hε_pos hr₀_pos
      (hr₀_le_half.trans (by norm_num)) hξ_le1).trans ?_)
    have h_rpow : ε ^ (3 / 2 : ℝ) ≤ b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ) := by
      dsimp only [ε]; rw [Real.mul_rpow ht0.le hδ0.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 (by norm_num))
        (Real.rpow_nonneg hδ0.le _)
    calc (64 * (3 : ℝ) ^ (3 / 2 : ℝ) * I3 / r₀ ^ 3) * ε ^ (3 / 2 : ℝ)
        ≤ (64 * (3 : ℝ) ^ (3 / 2 : ℝ) * I3 / r₀ ^ 3) *
            (b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_rpow (by positivity)
      _ = C_out * deltaBeta β ^ (3 / 2 : ℝ) := by dsimp only [C_out]; ring
  have h_split : ∫ x in Omega1 k t β, U x ^ 3 * V k t β x ^ 3 =
      (∫ x in Omega1 k t β, (U x ^ 3 * V k t β x ^ 3 - U x ^ 3 * Utj k t β 0 x ^ 3)) +
      (∫ x in Omega1 k t β \ ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3) +
      ∫ x in ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3 := by
    have h1 : ∫ x in Omega1 k t β, U x ^ 3 * V k t β x ^ 3 =
        (∫ x in Omega1 k t β, (U x ^ 3 * V k t β x ^ 3 - U x ^ 3 * Utj k t β 0 x ^ 3)) +
          ∫ x in Omega1 k t β, U x ^ 3 * Utj k t β 0 x ^ 3 := by
      have h_sub_on : IntegrableOn
          (fun x ↦ U x ^ 3 * V k t β x ^ 3 - U x ^ 3 * Utj k t β 0 x ^ 3)
          (Omega1 k t β) volume := (h_int_UV.sub h_int_UA).integrableOn
      rw [← integral_add h_sub_on h_int_UA.integrableOn]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    have h_om : Omega1 k t β = ball (xi k t β 0) r₀ ∪ (Omega1 k t β \ ball (xi k t β 0) r₀) :=
      (Set.union_sdiff_cancel hball_sub).symm
    have h2 : ∫ x in Omega1 k t β, U x ^ 3 * Utj k t β 0 x ^ 3 =
        (∫ x in ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3) +
          ∫ x in Omega1 k t β \ ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3 := by
      conv_lhs => rw [h_om]
      exact setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_Omega1 k t β).diff measurableSet_ball)
        h_int_UA.integrableOn h_int_UA.integrableOn
    rw [h1, h2]; ring
  have hc2_rew : 3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| =
      (k : ℝ) * (3 * Real.sqrt 6 * Real.pi * (t * deltaBeta β) ^ (3 / 2 : ℝ) *
        |Real.log (deltaBeta β)|) := by
    rw [c2Const_def]; ring
  rw [h_symm, h_split, hc2_rew, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h_ball_b := hball hβ hbδ ht
  let R1 := ∫ x in Omega1 k t β, (U x ^ 3 * V k t β x ^ 3 - U x ^ 3 * Utj k t β 0 x ^ 3)
  let R2 := ∫ x in Omega1 k t β \ ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3
  let R3 := ∫ x in ball (xi k t β 0) r₀, U x ^ 3 * Utj k t β 0 x ^ 3
  let M0 := 3 * Real.sqrt 6 * Real.pi * (t * deltaBeta β) ^ (3 / 2 : ℝ) *
    |Real.log (deltaBeta β)|
  have h_tr : |(R1 + R2 + R3) - M0| ≤ |R1| + |R2| + |R3 - M0| := by
    rw [show (R1 + R2 + R3) - M0 = R1 + R2 + (R3 - M0) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h_sum_om : |(R1 + R2 + R3) - M0| ≤
      (3 * C2 + 3 * C1 + C0 + C_out + C_b) * deltaBeta β ^ (3 / 2 : ℝ) := by
    refine h_tr.trans ?_
    calc |R1| + |R2| + |R3 - M0|
        ≤ (3 * C2 + 3 * C1 + C0) * deltaBeta β ^ (3 / 2 : ℝ) +
            C_out * deltaBeta β ^ (3 / 2 : ℝ) + C_b * deltaBeta β ^ (3 / 2 : ℝ) :=
          add_le_add (add_le_add h_rem_V h_out) h_ball_b
      _ = (3 * C2 + 3 * C1 + C0 + C_out + C_b) * deltaBeta β ^ (3 / 2 : ℝ) := by ring
  calc (k : ℝ) * |(R1 + R2 + R3) - M0|
      ≤ (k : ℝ) * ((3 * C2 + 3 * C1 + C0 + C_out + C_b) * deltaBeta β ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_sum_om (Nat.cast_nonneg k)
    _ ≤ (C_tot + 1) * deltaBeta β ^ (3 / 2 : ℝ) := by
        dsimp only [C_tot]; nlinarith [Real.rpow_nonneg hδ0.le (3 / 2 : ℝ)]

/-- Rescaled coupling energy `\eqref{E.conclussionEnergyExpansion}` (`\ref{P.expansion2}`, L1310):
`-\frac{β}{3} ∫_{ℝ³} U³ V³ dx = \mathtt{c}_2 δ_β t^{3/2} + O(δ_β / |log δ_β|)` on `t ∈ [a, b]`. -/
theorem neg_beta_div_three_integral_U_cubed_V_cubed_sub_le (k : ℕ) (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |-(β / 3) * (∫ x, U x ^ 3 * V k t β x ^ 3) -
        c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ)| ≤
        C * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  obtain ⟨β₀, hβ₀_lt, C₀, hC₀, hbd⟩ := integral_U_cubed_V_cubed_sub_le k hk ha hab
  refine ⟨β₀, hβ₀_lt, C₀ / 3, by positivity, fun {β} hβ_le {t} ht ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  have h_id_main : -(β / 3) *
      (3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|) =
      c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ) := by
    have hrpow : (t * deltaBeta β) ^ (3 / 2 : ℝ) =
        t ^ (3 / 2 : ℝ) * (deltaBeta β * Real.sqrt (deltaBeta β)) := by
      rw [Real.mul_rpow ht0.le hδ0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hδ0, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hbal := sqrt_deltaBeta_mul_abs_log hβ
    have hbal' : (-β) * (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|) = 1 := by
      rw [hbal]; field_simp [hβ_neg.ne]
    rw [hrpow]
    linear_combination c2Const k * deltaBeta β * t ^ (3 / 2 : ℝ) * hbal'
  rw [← h_id_main, ← mul_sub, abs_mul,
    show |-(β / 3)| = |β| / 3 by rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]]
  have h_err : (|β| / 3) * (C₀ * deltaBeta β ^ (3 / 2 : ℝ)) =
      (C₀ / 3) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    have hrpow : deltaBeta β ^ (3 / 2 : ℝ) = deltaBeta β * Real.sqrt (deltaBeta β) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrpow, show (|β| / 3) * (C₀ * (deltaBeta β * Real.sqrt (deltaBeta β))) =
      (C₀ / 3) * deltaBeta β * (Real.sqrt (deltaBeta β) * |β|) by ring,
      sqrt_deltaBeta_mul_abs_eq hβ]; ring
  calc (|β| / 3) *
          |(∫ x, U x ^ 3 * V k t β x ^ 3) -
            3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)|
      ≤ (|β| / 3) * (C₀ * deltaBeta β ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd hβ_le ht) (by positivity)
    _ = (C₀ / 3) * (deltaBeta β / |Real.log (deltaBeta β)|) := h_err

/-- Sharp `U³ V² Z_{k,t}` coupling integral asymptotic (`\ref{P.reduction3}`, L1720–1733):
`∫_{ℝ³} U³ V² Z_{k,t} dx = \tilde{\mathtt{c}}_2 (t δ_β)^{3/2} |log δ_β| + O(δ_β^{3/2})` on
`t ∈ [a, b]`. -/
theorem integral_U_cubed_V_sq_Zkt_sub_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |(∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) -
        tildeC2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)| ≤
        C * deltaBeta β ^ (3 / 2 : ℝ) := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  let r₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [← one_div]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact one_div_le_one_div_of_le two_pos (by linarith)
  obtain ⟨β₁, hβ₁_lt, hβ₁⟩ := exists_beta_small_eps hk hb
  obtain ⟨β₂, hβ₂_lt, C_uv, hCuv, huv⟩ := integral_U_cubed_V_cubed_sub_le k hk ha hab
  obtain ⟨C0, hC0, hPV0⟩ := pv_omega1_three_le k hk (m := 0) (by omega) ha hab
  obtain ⟨C1, hC1, hPV1⟩ := pv_omega1_three_le k hk (m := 1) (by omega) ha hab
  obtain ⟨C2, hC2, hPV2⟩ := pv_omega1_three_le k hk (m := 2) (by omega) ha hab
  let I52 : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))
  have hI52_nn : 0 ≤ I52 := integral_nonneg fun _ ↦ by positivity
  let C_alg : ℝ := (3 : ℝ) ^ (3 / 2 : ℝ) * I52 * b ^ (3 / 2 : ℝ)
  let C_om : ℝ := (9 / 2 : ℝ) * C2 + (9 / 2 : ℝ) * C1 + (3 / 2 : ℝ) * C0 + C_alg
  refine ⟨min β₁ β₂, lt_of_le_of_lt (min_le_left _ _) hβ₁_lt,
    (k : ℝ) * C_om + C_uv / 2 + 1, by dsimp only [C_om, C_alg]; positivity,
    fun {β} hβ_le {t} ht ↦ ?_⟩
  obtain ⟨hβ, hbδ⟩ := hβ₁ (hβ_le.trans (min_le_left _ _))
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  let ε : ℝ := t * deltaBeta β
  have hε_pos : 0 < ε := mul_pos ht0 hδ0
  have htδ_lt1 : t * deltaBeta β < 1 := by
    linarith [((mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ).trans hr₀_le_half]
  have h_mem6_U0 : MemLp U 6 volume :=
    (memLp_embVal U_D1p0).ae_eq embVal_U_D1p0_ae
  have h_mem6_V : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have h_mem6_Z : MemLp (Zkt k t β) 6 volume := memLp_Zkt ht0 hβ
  let fnZ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ U x ^ 3 * V k t β x ^ 2 * Zkt k t β x
  let fnV : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ U x ^ 3 * V k t β x ^ 3
  have hint_fnZ : Integrable fnZ volume :=
    (integrable_six_L6 h_mem6_U0 h_mem6_U0 h_mem6_U0 h_mem6_V h_mem6_V h_mem6_Z).congr
      (ae_of_all _ fun x ↦ by dsimp only [fnZ]; ring)
  have hint_fnV : Integrable fnV volume :=
    (integrable_six_L6 h_mem6_U0 h_mem6_U0 h_mem6_U0 h_mem6_V h_mem6_V h_mem6_V).congr
      (ae_of_all _ fun x ↦ by dsimp only [fnV]; ring)
  have h_symm_diff : ∫ x, (fnZ x - (1 / 2 : ℝ) * fnV x) =
      (k : ℝ) * ∫ x in Omega1 k t β, (fnZ x - (1 / 2 : ℝ) * fnV x) :=
    integral_rot_symm_eq_mul_Omega1_of_integrable hk ht0 hβ htδ_lt1
      (hint_fnZ.sub (hint_fnV.const_mul _))
      (ae_of_all _ fun x ↦ by
        dsimp only [fnZ, fnV]
        rw [U_rot_eq, V_rot_eq (k := k) (by omega), Zkt_rot_eq (k := k) (by omega)])
  have h_core_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
      Utj k t β 0 x ^ 2 * Z0tj k t β 0 x - (1 / 2 : ℝ) * Utj k t β 0 x ^ 3 =
        -(3 : ℝ) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
          (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) := fun x ↦ by
    let y := ε⁻¹ • (x - xi k t β 0)
    have hb : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hd32 : (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have hu2z : U y ^ 2 * Z0 y - (1 / 2 : ℝ) * U y ^ 3 =
        -(3 : ℝ) ^ (3 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
      have hp2 : ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + ‖y‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hp3 : ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 3 = ((1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hb.le,
          show -(1 / 2 : ℝ) * (3 : ℕ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hb.le]
      have hp52 : (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
          ((1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hb.le, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
          Real.rpow_add hb, Real.rpow_one]
      have h3_3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (3 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [U_def, Z0_def, mul_pow, mul_pow, hp2, hp3, hp52]
      field_simp [hb.ne', hd32]
      rw [h3_3]
      ring
    have hscale : Utj k t β 0 x ^ 2 * Z0tj k t β 0 x - (1 / 2 : ℝ) * Utj k t β 0 x ^ 3 =
        ε ^ (-(3 / 2 : ℝ)) * (U y ^ 2 * Z0 y - (1 / 2 : ℝ) * U y ^ 3) := by
      dsimp only [y]
      rw [Utj_def, Z0tj_def, bubble_def, Z0Bubble_def,
        show t * deltaBeta β = ε from rfl, mul_pow, mul_pow,
        ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hε_pos.le,
        ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul hε_pos.le]
      have he : ε ^ (-(1 / 2 : ℝ) * (2 : ℕ)) * ε ^ (-(1 / 2 : ℝ)) =
          ε ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hε_pos]; norm_num
      have he3 : ε ^ (-(1 / 2 : ℝ) * (3 : ℕ)) = ε ^ (-(3 / 2 : ℝ)) := by norm_num
      rw [he3]
      linear_combination U (ε⁻¹ • (x - xi k t β 0)) ^ 2 *
        Z0 (ε⁻¹ • (x - xi k t β 0)) * he
    rw [hscale, hu2z]; ring
  have h_core_int : Integrable
      (fun x ↦ (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
        (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ))) volume ∧
      ∫ x, (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
        (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) ≤
        C_alg * deltaBeta β ^ (3 / 2 : ℝ) := by
    have hint : Integrable
        (fun x ↦ (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
          (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ))) volume :=
      (integrable_one_add_inv_smul_sub_sq_neg_five_halves hε_pos (xi k t β 0)).const_mul _
    refine ⟨hint, ?_⟩
    rw [integral_const_mul,
      TauCeti.integral_comp_inv_smul_sub hε_pos (xi k t β 0)
        (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))),
      Nat.cast_ofNat]
    have hexp : (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) * (ε ^ (3 : ℝ) * I52) =
        (3 : ℝ) ^ (3 / 2 : ℝ) * I52 * ε ^ (3 / 2 : ℝ) := by
      have : ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 : ℝ) = ε ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hε_pos]; norm_num
      linear_combination (3 : ℝ) ^ (3 / 2 : ℝ) * I52 * this
    change (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) * (ε ^ (3 : ℝ) * I52) ≤ _
    rw [hexp]
    have h_rpow : ε ^ (3 / 2 : ℝ) ≤ b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ) := by
      dsimp only [ε]; rw [Real.mul_rpow ht0.le hδ0.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 (by norm_num))
        (Real.rpow_nonneg hδ0.le _)
    calc (3 : ℝ) ^ (3 / 2 : ℝ) * I52 * ε ^ (3 / 2 : ℝ)
        ≤ (3 : ℝ) ^ (3 / 2 : ℝ) * I52 * (b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_rpow (by positivity)
      _ = C_alg * deltaBeta β ^ (3 / 2 : ℝ) := by dsimp only [C_alg]; ring
  have h_om_diff : |∫ x in Omega1 k t β, (fnZ x - (1 / 2 : ℝ) * fnV x)| ≤
      C_om * deltaBeta β ^ (3 / 2 : ℝ) := by
    have hi_pv (m : ℕ) (hm : m ≤ 2) : IntegrableOn
        (fun x ↦ U x ^ 3 * Utj k t β 0 x ^ m *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (3 - m))
        (Omega1 k t β) volume := by
      have h0 := integrableOn_Omega1_PremoselliVetois hk (ν := (m : ℝ)) (γ := ((3 - m : ℕ) : ℝ))
        (Nat.cast_nonneg m) (Nat.cast_nonneg _)
        (by rw [Nat.cast_sub (by omega : m ≤ 3)]; push_cast; linarith) ht0 hβ
      exact h0.congr_fun (fun x _ ↦ by
        dsimp only
        rw [show 6 - (m : ℝ) - ((3 - m : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : m ≤ 3)]; push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast])
        (measurableSet_Omega1 k t β)
    have hi2 := hi_pv 2 (by omega); have hi1 := hi_pv 1 (by omega)
    have hi0 := hi_pv 0 (by omega)
    have h_dom : IntegrableOn (fun x ↦
        (9 / 2 : ℝ) * (U x ^ 3 * Utj k t β 0 x ^ 2 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 1) +
        (9 / 2 : ℝ) * (U x ^ 3 * Utj k t β 0 x ^ 1 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
        (3 / 2 : ℝ) * (U x ^ 3 * Utj k t β 0 x ^ 0 *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3) +
        (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
          (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)))
        (Omega1 k t β) volume :=
      (((hi2.const_mul (9 / 2)).add (hi1.const_mul (9 / 2))).add
        (hi0.const_mul (3 / 2))).add h_core_int.1.integrableOn
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_dom
        (ae_of_all _ fun x ↦ ?_)).trans ?_)
    · let A := Utj k t β 0 x
      let S := ∑ j ∈ Finset.univ.erase 0, Utj k t β j x
      let Z_0 := Z0tj k t β 0 x
      let Z_S := ∑ j ∈ Finset.univ.erase 0, Z0tj k t β j x
      have hA : 0 ≤ A := Utj_nonneg ht0.le hβ 0 x
      have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
      have hZ_j : ∀ j : Fin k, |Z0tj k t β j x| ≤ Utj k t β j x := fun j ↦ by
        rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_bubble hε_pos.le _ _
      have hZ0 : |Z_0| ≤ A := hZ_j 0
      have hZS : |Z_S| ≤ S :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hZ_j j)
      have hZ_sum : |Z_0 + Z_S| ≤ A + S := (abs_add_le Z_0 Z_S).trans (add_le_add hZ0 hZS)
      have hV : V k t β x = A + S := V_eq_Utj_zero_add_sum t β x
      have hZ : Zkt k t β x = Z_0 + Z_S := by
        rw [Zkt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have h_split_pt : fnZ x - (1 / 2 : ℝ) * fnV x =
          U x ^ 3 * ((V k t β x ^ 2 * Zkt k t β x - A ^ 2 * Z_0) -
            (1 / 2 : ℝ) * (V k t β x ^ 3 - A ^ 3)) +
          U x ^ 3 * (A ^ 2 * Z_0 - (1 / 2 : ℝ) * A ^ 3) := by dsimp only [fnZ, fnV]; ring
      have h_v2z : |V k t β x ^ 2 * Zkt k t β x - A ^ 2 * Z_0| ≤
          3 * A ^ 2 * S + 3 * A * S ^ 2 + S ^ 3 := by
        rw [hV, hZ, show (A + S) ^ 2 * (Z_0 + Z_S) - A ^ 2 * Z_0 =
          A ^ 2 * Z_S + (2 * A * S + S ^ 2) * (Z_0 + Z_S) by ring]
        calc |A ^ 2 * Z_S + (2 * A * S + S ^ 2) * (Z_0 + Z_S)|
            ≤ |A ^ 2 * Z_S| + |(2 * A * S + S ^ 2) * (Z_0 + Z_S)| := abs_add_le _ _
          _ = A ^ 2 * |Z_S| + (2 * A * S + S ^ 2) * |Z_0 + Z_S| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg A), abs_mul,
                abs_of_nonneg (by positivity : 0 ≤ 2 * A * S + S ^ 2)]
          _ ≤ A ^ 2 * S + (2 * A * S + S ^ 2) * (A + S) :=
              add_le_add (mul_le_mul_of_nonneg_left hZS (sq_nonneg A))
                (mul_le_mul_of_nonneg_left hZ_sum (by positivity))
          _ = 3 * A ^ 2 * S + 3 * A * S ^ 2 + S ^ 3 := by ring
      have h_v3 : |(1 / 2 : ℝ) * (V k t β x ^ 3 - A ^ 3)| ≤
          (3 / 2 : ℝ) * A ^ 2 * S + (3 / 2 : ℝ) * A * S ^ 2 + (1 / 2 : ℝ) * S ^ 3 := by
        rw [hV, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (show 0 ≤ (A + S) ^ 3 - A ^ 3 by
            nlinarith [mul_nonneg hA hS, sq_nonneg A, sq_nonneg S])]
        linarith
      have h_core_abs : U x ^ 3 * |A ^ 2 * Z_0 - (1 / 2 : ℝ) * A ^ 3| ≤
          (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
            (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
        dsimp only [A, Z_0]
        rw [h_core_eq x, show -(3 : ℝ) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
              (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
            -((3 : ℝ) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
              (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ))) by ring,
          abs_neg, abs_of_pos (by positivity)]
        have hu3 : U x ^ 3 ≤ (3 : ℝ) ^ (3 / 4 : ℝ) := by
          refine (pow_le_pow_left₀ (U_nonneg x) (U_le x) 3).trans_eq ?_
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
        have h3_sq : (3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        calc U x ^ 3 * ((3 : ℝ) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
                (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)))
            ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * ((3 : ℝ) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
                (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hu3 (by positivity)
          _ = (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
                (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
              rw [← mul_assoc, ← mul_assoc, h3_sq]
      dsimp only
      rw [h_split_pt]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (U_nonneg x) 3),
        abs_mul, abs_of_nonneg (pow_nonneg (U_nonneg x) 3)]
      have h_tail1 := (abs_sub _ _).trans (add_le_add h_v2z h_v3)
      calc U x ^ 3 * |(V k t β x ^ 2 * Zkt k t β x - A ^ 2 * Z_0) -
              (1 / 2 : ℝ) * (V k t β x ^ 3 - A ^ 3)| +
            U x ^ 3 * |A ^ 2 * Z_0 - (1 / 2 : ℝ) * A ^ 3|
          ≤ U x ^ 3 * ((9 / 2 : ℝ) * A ^ 2 * S + (9 / 2 : ℝ) * A * S ^ 2 +
              (3 / 2 : ℝ) * S ^ 3) +
            (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
              (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (h_tail1.trans_eq (by ring))
                (pow_nonneg (U_nonneg x) 3))
              h_core_abs
        _ = (9 / 2 : ℝ) * (U x ^ 3 * A ^ 2 * S ^ 1) +
            (9 / 2 : ℝ) * (U x ^ 3 * A ^ 1 * S ^ 2) +
            (3 / 2 : ℝ) * (U x ^ 3 * A ^ 0 * S ^ 3) +
            (3 : ℝ) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) *
              (1 + ‖ε⁻¹ • (x - xi k t β 0)‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by ring
    · rw [setIntegral_add4 (hi2.const_mul (9 / 2)) (hi1.const_mul (9 / 2))
          (hi0.const_mul (3 / 2)) h_core_int.1.integrableOn,
        integral_const_mul, integral_const_mul, integral_const_mul]
      have b2 := hPV2 hβ ht; have b1 := hPV1 hβ ht; have b0 := hPV0 hβ ht
      have bc := (setIntegral_le_integral (s := Omega1 k t β) h_core_int.1
        (ae_of_all _ fun _ ↦ by positivity)).trans h_core_int.2
      dsimp only [C_om]; linarith
  have h_uv_bd := huv (hβ_le.trans (min_le_right _ _)) ht
  have h_decomp : (∫ x, fnZ x) -
      tildeC2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| =
      (∫ x, (fnZ x - (1 / 2 : ℝ) * fnV x)) +
        (1 / 2 : ℝ) * ((∫ x, fnV x) -
          3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|) := by
    rw [integral_sub hint_fnZ (hint_fnV.const_mul (1 / 2 : ℝ)), integral_const_mul,
      tildeC2Const_eq]
    dsimp only [fnZ, fnV]; ring
  change |(∫ x, fnZ x) -
      tildeC2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)| ≤ _
  rw [h_decomp]
  refine (abs_add_le _ _).trans ?_
  rw [h_symm_diff, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := mul_le_mul_of_nonneg_left h_om_diff (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left h_uv_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  nlinarith [Real.rpow_nonneg hδ0.le (3 / 2 : ℝ)]

/-- Sharp `I₂` coupling expansion (`\ref{P.reduction3}`, L1720–1733, with repaired remainder
`O(δ_β / |log δ_β|)`):
`β ∫_{ℝ³} U³ V² Z_{k,t} dx = \tilde{\mathtt{c}}_2 β (t δ_β)^{3/2} |log δ_β| +
O(δ_β / |log δ_β|)` uniformly on `t ∈ [a, b]`. -/
theorem beta_integral_U_cubed_V_sq_Zkt_sub_le (k : ℕ) (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |β * (∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) -
        tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)| ≤
        C * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  obtain ⟨β₀, hβ₀_lt, C₀, hC₀, hbd⟩ := integral_U_cubed_V_sq_Zkt_sub_le k hk ha hab
  refine ⟨β₀, hβ₀_lt, C₀, hC₀, fun {β} hβ_le {t} ht ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  rw [show tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| =
      β * (tildeC2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|) by ring,
    ← mul_sub, abs_mul]
  have h_err : |β| * (C₀ * deltaBeta β ^ (3 / 2 : ℝ)) =
      C₀ * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    have hrpow : deltaBeta β ^ (3 / 2 : ℝ) = deltaBeta β * Real.sqrt (deltaBeta β) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrpow, show |β| * (C₀ * (deltaBeta β * Real.sqrt (deltaBeta β))) =
      C₀ * deltaBeta β * (Real.sqrt (deltaBeta β) * |β|) by ring,
      sqrt_deltaBeta_mul_abs_eq hβ]; ring
  calc |β| * |(∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) -
          tildeC2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)|
      ≤ |β| * (C₀ * deltaBeta β ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd hβ_le ht) (abs_nonneg β)
    _ = C₀ * (deltaBeta β / |Real.log (deltaBeta β)|) := h_err

end Papers.arxiv_2411_07951
