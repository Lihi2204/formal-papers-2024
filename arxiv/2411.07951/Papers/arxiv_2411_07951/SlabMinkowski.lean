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

public import Papers.arxiv_2411_07951.SlabIntegrals

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Premoselli–Vétois Slab Estimate (`γ ≥ 1` and `γ ∈ (0, 1)`)

Minkowski-based slab estimate for `γ ≥ 1` and Riesz–Thorin interpolation for `γ ∈ (0, 1)` on
`Ω₁ ∩ B(0, 2) \ B(ξ_{t,0}, (2k)⁻¹)` for Fernández–Medina–Pistoia (*Blowing-up solutions to
competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.pv_slab_gamma_ge_one`, `pv_slab_bound`:
  full cylindrical slab estimate on `(Ω₁ ∩ B(0, 2)) \ B(ξ_{t,0}, (2k)⁻¹)` for all `ν, γ ≥ 0`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Lemma `\ref{L.PremoselliVetois}` (L812–840).

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Premoselli–Vétois Cylindrical Slab Bound for `γ ≥ 1` -/

private lemma pv_slab_gamma_ge_one {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 1 ≤ γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b → t * deltaBeta β < 1 / 2 →
      ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
          ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
  have hb : 0 < b := ha.trans hab
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨Cs1, hCs1, hslab1⟩ := slab_max_bound_hi hν
  obtain ⟨Cs2, hCs2, hslab2⟩ := slab_max_bound (add_nonneg hν hγ_pos.le)
  have hsum_exp : -1 < if ν < 2 then (2 - ν) / γ - 1 else 0 := by
    split_ifs with h2
    · have : 0 < (2 - ν) / γ := div_pos (by linarith) hγ_pos
      linarith
    · norm_num
  obtain ⟨Cm, hCm, hmin_rpow⟩ := sum_minIndex_rpow_le hsum_exp
  have hhalf_exp : -1 < -(1 / (2 * γ)) := by
    have : 1 / (2 * γ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨Ch, hCh, hmin_half⟩ := sum_minIndex_rpow_le hhalf_exp
  let M0 : ℝ := ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ (ν + γ)
  have hcb_pos : 0 < constUBall (6 - ν - γ) := constUBall_pos _
  have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let c1 : ℝ :=
    if ν < 2 then 2 ^ (2 - ν) else if ν = 2 then 5 * (1 + (Real.log 2)⁻¹) else 4 ^ (ν - 2)
  let c2 : ℝ :=
    if ν + γ < 2 then 1 else if ν + γ = 2 then 2 * Real.sqrt 8 else
      2 ^ (ν + γ - 2) * (if ν = 2 then (Real.log 2)⁻¹ else 1)
  have hc1_pos : 0 < c1 := by dsimp only [c1]; split_ifs <;> positivity
  have hc2_pos : 0 < c2 := by dsimp only [c2]; split_ifs <;> positivity
  let C_W1 : ℝ := Cs1 * constUBall (6 - ν - γ) * M0 * c1
  let C_W2 : ℝ := Cs2 * constUBall (6 - ν - γ) * M0 * c2
  have hCW1 : 0 < C_W1 := by dsimp only [C_W1]; positivity
  have hCW2 : 0 < C_W2 := by dsimp only [C_W2]; positivity
  let C_sum1 : ℝ := max (Cm ^ γ) ((2 * (1 + (Real.log 2)⁻¹)) ^ γ)
  let C_sum : ℝ := max C_sum1 (max (Ch ^ γ) (1 : ℝ))
  have hCsum1 : 0 < C_sum1 := lt_max_of_lt_left (Real.rpow_pos_of_pos hCm γ)
  have hCsum : 0 < C_sum := lt_max_of_lt_left hCsum1
  let K : ℝ := 2 ^ γ * (C_W1 + C_W2) * C_sum
  refine ⟨K, by dsimp only [K]; positivity, fun k _ hk β hβ t ht htδ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_pos_log : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  let S := (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
  have hSm : MeasurableSet S :=
    ((measurableSet_Omega1 k t β).inter measurableSet_ball).diff measurableSet_ball
  let h (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
    ENNReal.ofReal (U x ^ ((6 - ν - γ) / γ) * Utj k t β 0 x ^ (ν / γ) * Utj k t β j x)
  have hm_h (j : Fin k) : Measurable (h j) :=
    (((contDiff_U.continuous.measurable.pow_const _).mul
      ((measurable_Utj k t β 0).pow_const _)).mul
      (measurable_Utj k t β j)).ennreal_ofReal
  have hmink : (∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν γ x)) ^ (1 / γ) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin k), (∫⁻ x in S, h j x ^ γ) ^ (1 / γ) := by
    have heq : ∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν γ x) =
        ∫⁻ x in S, (∑ j ∈ Finset.univ.erase (0 : Fin k), h j x) ^ γ := by
      refine lintegral_congr fun x ↦ ?_
      have ha_nn (j : Fin k) :
          0 ≤ U x ^ ((6 - ν - γ) / γ) * Utj k t β 0 x ^ (ν / γ) * Utj k t β j x :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)) (Utj_nonneg ht0.le hβ j x)
      have hsum_eq : ∑ j ∈ Finset.univ.erase (0 : Fin k), h j x =
          ENNReal.ofReal (∑ j ∈ Finset.univ.erase (0 : Fin k),
            U x ^ ((6 - ν - γ) / γ) * Utj k t β 0 x ^ (ν / γ) * Utj k t β j x) :=
        (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ha_nn j)).symm
      rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun j _ ↦ ha_nn j) hγ_pos.le]
      congr 1; rw [pvIntegrand_def]
      rw [← Finset.mul_sum, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
        (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _))
        (Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x),
        Real.mul_rpow (Real.rpow_nonneg (U_nonneg x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _),
        ← Real.rpow_mul (U_nonneg x), ← Real.rpow_mul (Utj_nonneg ht0.le hβ 0 x),
        div_mul_cancel₀ _ hγ_pos.ne', div_mul_cancel₀ _ hγ_pos.ne']
    rw [heq]
    have hind : ∀ s : Finset (Fin k),
        (∫⁻ x in S, (∑ j ∈ s, h j x) ^ γ) ^ (1 / γ) ≤
          ∑ j ∈ s, (∫⁻ x in S, h j x ^ γ) ^ (1 / γ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hγ_pos]
      | insert a s ha_s ih =>
        simp only [Finset.sum_insert ha_s]
        have hadd := ENNReal.lintegral_Lp_add_le (μ := volume.restrict S)
          (hm_h a).aemeasurable (Finset.measurable_sum s fun j _ ↦ hm_h j).aemeasurable hγ
        exact hadd.trans (add_le_add_right ih _)
    exact hind _
  let W1 (m : ℕ) : ℝ := if ν < 2 then (k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (2 - ν - γ)
    else if ν = 2 then (k : ℝ) ^ (γ - 1) * Real.log k * (m : ℝ) ^ (-γ)
    else (k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (-γ)
  let W2 (m : ℕ) : ℝ :=
    if ν + γ < 2 then (k : ℝ)⁻¹
    else if ν + γ = 2 then (k : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))
    else W1 m
  have hW1_nn (m : ℕ) : 0 ≤ W1 m := by dsimp only [W1]; split_ifs <;> positivity
  have hW2_nn (m : ℕ) : 0 ≤ W2 m := by dsimp only [W2]; split_ifs <;> positivity
  have hterm (j : Fin k) (hj : j ∈ Finset.univ.erase (0 : Fin k)) :
      ∫⁻ x in S, h j x ^ γ ≤
        ENNReal.ofReal ((C_W1 * W1 (minIndex k j) + C_W2 * W2 (minIndex k j)) *
          deltaBeta β ^ ((ν + γ) / 2)) := by
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    set m := minIndex k j
    have hm1 : 1 ≤ m := by
      dsimp only [m]; rw [minIndex_def]
      exact le_min (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)) (Nat.sub_pos_of_lt j.isLt)
    have hmk : m ≤ k := by
      dsimp only [m]; rw [minIndex_def]; exact (min_le_left _ _).trans j.isLt.le
    have hm_pos : (0 : ℝ) < m := by positivity
    let f_j (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
      U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν * Utj k t β j x ^ γ
    have hfj_eq : ∀ x, h j x ^ γ = ENNReal.ofReal (f_j x) := fun x ↦ by
      have ha_nn : 0 ≤ U x ^ ((6 - ν - γ) / γ) * Utj k t β 0 x ^ (ν / γ) * Utj k t β j x :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)) (Utj_nonneg ht0.le hβ j x)
      dsimp only [h, f_j]; rw [ENNReal.ofReal_rpow_of_nonneg ha_nn hγ_pos.le]; congr 1
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
        (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)) (Utj_nonneg ht0.le hβ j x),
        Real.mul_rpow (Real.rpow_nonneg (U_nonneg x) _)
          (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _),
        ← Real.rpow_mul (U_nonneg x), ← Real.rpow_mul (Utj_nonneg ht0.le hβ 0 x),
        div_mul_cancel₀ _ hγ_pos.ne', div_mul_cancel₀ _ hγ_pos.ne']
    have hM0_rpow : ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
        ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ = M0 := by
      dsimp only [M0]; rw [← Real.rpow_add (by positivity)]
    have hδ_rpow : deltaBeta β ^ (ν / 2) * deltaBeta β ^ (γ / 2) =
        deltaBeta β ^ ((ν + γ) / 2) := by
      rw [← Real.rpow_add (deltaBeta_pos hβ)]; congr 1; ring
    let E1 := S ∩ {x | ‖x - xi k t β 0‖ ≤ (m : ℝ) / k}
    let E2 := S ∩ {x | (m : ℝ) / k < ‖x - xi k t β 0‖}
    have hE1_m : MeasurableSet E1 := hSm.inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    have hE2_m : MeasurableSet E2 :=
      hSm.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have hS_sub : S ⊆ E1 ∪ E2 := fun x hx ↦ by
      by_cases hle : ‖x - xi k t β 0‖ ≤ (m : ℝ) / k
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, not_le.mp hle⟩
    have hm_div_k_le : (m : ℝ) / k ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hmk)
    have hpre (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ S) :
        U x ^ (6 - ν - γ) ≤ constUBall (6 - ν - γ) ∧
        (2 * k : ℝ)⁻¹ ≤ ‖x - xi k t β 0‖ ∧ x ≠ xi k t β 0 ∧
        (m : ℝ) / k ≤ ‖x - xi k t β j‖ ∧ x ≠ xi k t β j ∧
        Utj k t β j x ^ γ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ *
          deltaBeta β ^ (γ / 2) * ((k : ℝ) / m) ^ γ := by
      have hU := U_rpow_le_on_ball_two (by simpa [mem_ball, dist_zero_right] using hx.1.2)
        (6 - ν - γ)
      have hnot : (2 * k : ℝ)⁻¹ ≤ ‖x - xi k t β 0‖ := by
        simpa [mem_ball, dist_eq_norm, not_lt] using hx.2
      have hne0 : x ≠ xi k t β 0 :=
        sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnot))
      have hdistj := dist_Omega1_ge_min hk ht0 hβ htδ hx.1.1 hj0
      have hnej : x ≠ xi k t β j :=
        sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdistj))
      have hinvj : ‖x - xi k t β j‖⁻¹ ≤ (k : ℝ) / m := by
        rw [← inv_div]; exact inv_anti₀ (by positivity) hdistj
      have hj_bd : Utj k t β j x ^ γ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ *
          deltaBeta β ^ (γ / 2) * ((k : ℝ) / m) ^ γ := by
        have h1 := Real.rpow_le_rpow (Utj_nonneg ht0.le hβ j x)
          ((Utj_le_of_ne ht0 ht.2 hβ j hnej).trans
            (mul_le_mul_of_nonneg_left hinvj (by positivity))) hγ_pos.le
        rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b * Real.sqrt (deltaBeta β) * ((k : ℝ) / m) =
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) *
              (Real.sqrt (deltaBeta β) * ((k : ℝ) / m)) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (Real.sqrt_nonneg _) (div_nonneg hk0.le hm_pos.le),
          Real.sqrt_eq_rpow (deltaBeta β), ← Real.rpow_mul (deltaBeta_pos hβ).le,
          show (1 / 2 : ℝ) * γ = γ / 2 by ring, ← mul_assoc] at h1
        exact h1
      exact ⟨hU, hnot, hne0, hdistj, hnej, hj_bd⟩
    have hE1 : ∫⁻ x in E1, ENNReal.ofReal (f_j x) ≤
        ENNReal.ofReal (C_W1 * W1 m * deltaBeta β ^ ((ν + γ) / 2)) := by
      let A1 := constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) * ((k : ℝ) / m) ^ γ
      have hA1 : 0 ≤ A1 := mul_nonneg (mul_nonneg (mul_nonneg hcb_pos.le hM0_pos.le)
        (Real.rpow_nonneg (deltaBeta_pos hβ).le _))
        (Real.rpow_nonneg (div_nonneg hk0.le hm_pos.le) _)
      let rHi : ℝ := if ν < 2 then 2 * (m : ℝ) / k else 4
      have h4k_le_rHi : (4 * k : ℝ)⁻¹ ≤ rHi := by
        dsimp only [rHi]; split_ifs
        · calc (4 * k : ℝ)⁻¹ ≤ (1 : ℝ) / k := by
                rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk0]; linarith
            _ ≤ 2 * (m : ℝ) / k := by
                have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
                exact div_le_div_of_nonneg_right (by linarith) hk0.le
        · exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 4 * k))).trans
            (by norm_num)
      have hrat : 1 ≤ rHi / (4 * k : ℝ)⁻¹ := by
        rw [one_le_div (by positivity)]; exact h4k_le_rHi
      have h4rat : ν = 2 → 4 ≤ rHi / (4 * k : ℝ)⁻¹ := fun hν2 ↦ by
        dsimp only [rHi]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)), div_inv_eq_mul]
        have : (1 : ℝ) ≤ k := hk1_r
        linarith
      have hx_hi : ∀ x ∈ E1,
          ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ < rHi :=
        fun x hx ↦ by
          have hle := max_half_le_norm_sub_xi0 (le_refl 0) (k := k) (t := t) (β := β) (x := x)
            (norm_nonneg _)
          have h2d : ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ ≤
              ‖x - xi k t β 0‖ := hle.trans' (le_max_right _ _)
          dsimp only [rHi]; split_ifs
          · exact h2d.trans_lt (hx.2.trans_lt (by
              rw [mul_div_assoc]; linarith [div_pos hm_pos hk0]))
          · have hx2 : ‖x‖ < 2 := by simpa [mem_ball, dist_zero_right] using hx.1.1.2
            have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
              have : 0 ≤ t * deltaBeta β := mul_nonneg ht0.le (deltaBeta_pos hβ).le; nlinarith
            have hxi0 := norm_xi_le_one (k := k) htd2 (0 : Fin k)
            have htr : ‖x - xi k t β 0‖ ≤ ‖x‖ + ‖xi k t β 0‖ := norm_sub_le x (xi k t β 0)
            linarith
      refine (hslab1 k hk ht0 hβ htδ (by positivity) h4k_le_rHi hrat h4rat hA1 hE1_m
        (Set.inter_subset_left.trans Set.sdiff_subset) hx_hi fun x hx ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨_, hnot, hne0, _, _, hj_bd⟩ := hpre x hx.1
        have hU := U_rpow_le_on_ball_two (by simpa [mem_ball, dist_zero_right] using hx.1.1.2)
          (6 - ν - γ)
        have hmax_pos : 0 < max ((4 * k : ℝ)⁻¹)
            ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ :=
          lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have h0 : Utj k t β 0 x ^ ν ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
            deltaBeta β ^ (ν / 2) * (max ((4 * k : ℝ)⁻¹)
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) := by
          have h1 := Utj_rpow_le_of_ne hν ht0 ht.2 hβ 0 hne0
          have hmax := max_half_le_norm_sub_xi0 (by positivity) (k := k) (t := t) (β := β) hnot
          rw [show (2 * k : ℝ)⁻¹ / 2 = (4 * k : ℝ)⁻¹ by field_simp [hk0.ne']; ring] at hmax
          have h2 := Real.rpow_le_rpow_of_nonpos hmax_pos hmax (neg_nonpos.mpr hν)
          exact h1.trans (mul_le_mul_of_nonneg_left h2
            (mul_nonneg (by positivity) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)))
        have h0nn : 0 ≤ Utj k t β 0 x ^ ν := Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _
        have hjnn : 0 ≤ Utj k t β j x ^ γ := Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _
        have hprod_nn : 0 ≤ constUBall (6 - ν - γ) *
            (((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * deltaBeta β ^ (ν / 2) *
              (max ((4 * k : ℝ)⁻¹)
                ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν)) :=
          mul_nonneg hcb_pos.le (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (deltaBeta_pos hβ).le _)) (Real.rpow_nonneg hmax_pos.le _))
        refine (mul_le_mul (mul_le_mul hU h0 h0nn hcb_pos.le) hj_bd hjnn hprod_nn).trans_eq ?_
        dsimp only [A1]; linear_combination
          constUBall (6 - ν - γ) * deltaBeta β ^ (ν / 2) * deltaBeta β ^ (γ / 2) *
            ((k : ℝ) / m) ^ γ * (max ((4 * k : ℝ)⁻¹)
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) *
            hM0_rpow + constUBall (6 - ν - γ) * M0 * ((k : ℝ) / m) ^ γ *
            (max ((4 * k : ℝ)⁻¹)
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) *
            hδ_rpow
      · dsimp only [A1, rHi, c1, W1, C_W1]; rw [slabRadWeightHi_def, Real.div_rpow hk0.le hm_pos.le]
        have hpref : 0 ≤ Cs1 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg hCs1.le hcb_pos.le) hM0_pos.le)
            (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
        have hpowm : ((m : ℝ) ^ γ)⁻¹ = (m : ℝ) ^ (-γ) := (Real.rpow_neg hm_pos.le γ).symm
        by_cases h2 : ν < 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          rw [Real.div_rpow (by positivity) hk0.le, Real.mul_rpow (by norm_num) hm_pos.le,
            div_eq_mul_inv (2 ^ (2 - ν) * (m : ℝ) ^ (2 - ν)) ((k : ℝ) ^ (2 - ν)),
            ← Real.rpow_neg hk0.le]
          have hpowm_tot : (m : ℝ) ^ (-γ) * (m : ℝ) ^ (2 - ν) = (m : ℝ) ^ (2 - ν - γ) := by
            rw [← Real.rpow_add hm_pos, show -γ + (2 - ν) = 2 - ν - γ by ring]
          have hpowk_tot : (k : ℝ) ^ γ * (k : ℝ)⁻¹ * (k : ℝ) ^ (-(2 - ν)) =
              (k : ℝ) ^ (ν + γ - 3) := by
            rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0, ← Real.rpow_add hk0]
            congr 1; ring
          refine le_of_eq ?_
          calc Cs1 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                ((k : ℝ) ^ γ / (m : ℝ) ^ γ)) * (k : ℝ)⁻¹ *
                ((2 : ℝ) ^ (2 - ν) * (m : ℝ) ^ (2 - ν) * (k : ℝ) ^ (-(2 - ν)))
              = Cs1 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (2 - ν) *
                  ((k : ℝ) ^ γ * (k : ℝ)⁻¹ * (k : ℝ) ^ (-(2 - ν))) *
                  (((m : ℝ) ^ γ)⁻¹ * (m : ℝ) ^ (2 - ν)) * deltaBeta β ^ ((ν + γ) / 2) := by ring
            _ = Cs1 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (2 - ν) *
                  ((k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (2 - ν - γ)) *
                  deltaBeta β ^ ((ν + γ) / 2) := by
                rw [hpowk_tot, hpowm, hpowm_tot]; ring
        · by_cases heq2 : ν = 2
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h)]
            have hpowk : (k : ℝ) ^ γ * (k : ℝ)⁻¹ = (k : ℝ) ^ (γ - 1) := by
              rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0, sub_eq_add_neg]
            have heq16 : (4 : ℝ) / ((4 * k : ℝ)⁻¹) = 16 * k := by field_simp [hk0.ne']; ring
            have h16 : Real.log 16 = 4 * Real.log 2 := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
            have hlog : Real.log (16 * k) ≤ 5 * (1 + (Real.log 2)⁻¹) * Real.log k := by
              rw [Real.log_mul (by norm_num) hk0.ne', h16]
              have h1_le : Real.log 2 ≤ Real.log k :=
                Real.log_le_log (by norm_num) (by exact_mod_cast hk)
              have h4 : 4 * Real.log 2 + Real.log k ≤ 5 * Real.log k := by linarith
              have h5 : (5 : ℝ) ≤ 5 * (1 + (Real.log 2)⁻¹) := by
                have : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hl2.le
                linarith
              exact h4.trans (mul_le_mul_of_nonneg_right h5 hk_pos_log.le)
            have hstep : ((k : ℝ) ^ γ / (m : ℝ) ^ γ) * (k : ℝ)⁻¹ * Real.log (16 * k) ≤
                5 * (1 + (Real.log 2)⁻¹) * ((k : ℝ) ^ (γ - 1) * Real.log k * (m : ℝ) ^ (-γ)) := by
              calc ((k : ℝ) ^ γ / (m : ℝ) ^ γ) * (k : ℝ)⁻¹ * Real.log (16 * k)
                  = ((k : ℝ) ^ γ * (k : ℝ)⁻¹) * ((m : ℝ) ^ γ)⁻¹ * Real.log (16 * k) := by ring
                _ = (k : ℝ) ^ (γ - 1) * (m : ℝ) ^ (-γ) * Real.log (16 * k) := by rw [hpowk, hpowm]
                _ ≤ (k : ℝ) ^ (γ - 1) * (m : ℝ) ^ (-γ) *
                      (5 * (1 + (Real.log 2)⁻¹) * Real.log k) :=
                    mul_le_mul_of_nonneg_left hlog (by positivity)
                _ = _ := by ring
            rw [heq16]
            calc Cs1 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                  ((k : ℝ) ^ γ / (m : ℝ) ^ γ)) * (k : ℝ)⁻¹ * Real.log (16 * k)
                = Cs1 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                    (((k : ℝ) ^ γ / (m : ℝ) ^ γ) * (k : ℝ)⁻¹ * Real.log (16 * k)) := by ring
              _ ≤ Cs1 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                    (5 * (1 + (Real.log 2)⁻¹) *
                      ((k : ℝ) ^ (γ - 1) * Real.log k * (m : ℝ) ^ (-γ))) :=
                  mul_le_mul_of_nonneg_left hstep hpref
              _ = _ := by ring
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq2)]
            rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              show -(2 - ν) = ν - 2 by ring, Real.mul_rpow (by norm_num) hk0.le]
            have hpowk2 : (k : ℝ) ^ γ * (k : ℝ)⁻¹ * (k : ℝ) ^ (ν - 2) = (k : ℝ) ^ (ν + γ - 3) := by
              rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0, ← Real.rpow_add hk0]
              congr 1; ring
            rw [div_eq_mul_inv ((k : ℝ) ^ γ) ((m : ℝ) ^ γ), hpowm]
            refine le_of_eq ?_
            calc Cs1 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                  ((k : ℝ) ^ γ * (m : ℝ) ^ (-γ))) * (k : ℝ)⁻¹ *
                  ((4 : ℝ) ^ (ν - 2) * (k : ℝ) ^ (ν - 2))
                = Cs1 * constUBall (6 - ν - γ) * M0 * (4 : ℝ) ^ (ν - 2) *
                    (((k : ℝ) ^ γ * (k : ℝ)⁻¹ * (k : ℝ) ^ (ν - 2)) * (m : ℝ) ^ (-γ)) *
                    deltaBeta β ^ ((ν + γ) / 2) := by ring
              _ = Cs1 * constUBall (6 - ν - γ) * M0 * (4 : ℝ) ^ (ν - 2) *
                    ((k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (-γ)) *
                    deltaBeta β ^ ((ν + γ) / 2) := by rw [hpowk2]
    have hE2 : ∫⁻ x in E2, ENNReal.ofReal (f_j x) ≤
        ENNReal.ofReal (C_W2 * W2 m * deltaBeta β ^ ((ν + γ) / 2)) := by
      let A2 := constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2)
      have hA2 : 0 ≤ A2 := mul_nonneg (mul_nonneg hcb_pos.le hM0_pos.le)
        (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
      have hm2k_pos : 0 < (m : ℝ) / (2 * k) := by positivity
      have hm2k_le : (m : ℝ) / (2 * k) ≤ 1 := by
        calc (m : ℝ) / (2 * k) ≤ (m : ℝ) / k :=
              div_le_div_of_nonneg_left hm_pos.le hk0 (by linarith)
          _ ≤ 1 := hm_div_k_le
      refine (hslab2 k hk ht0 hβ htδ hm2k_pos hm2k_le hA2 hE2_m
        (Set.inter_subset_left.trans Set.sdiff_subset) fun x hx ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · have hU := U_rpow_le_on_ball_two (by simpa [mem_ball, dist_zero_right] using hx.1.1.2)
          (6 - ν - γ)
        have hmk_lt : (m : ℝ) / k < ‖x - xi k t β 0‖ := hx.2
        have h0j_le : ‖x - xi k t β 0‖ ≤ ‖x - xi k t β j‖ :=
          ((mem_Omega1_iff.mp hx.1.1.1) j hj0).le
        have hmax0 := max_half_le_norm_sub_xi0 (div_nonneg hm_pos.le hk0.le)
          (k := k) (t := t) (β := β) hmk_lt.le
        have hmax0' : (m : ℝ) / k / 2 = (m : ℝ) / (2 * k) := by ring
        have hmaxj : max ((m : ℝ) / (2 * k))
            ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ ≤
            ‖x - xi k t β j‖ := (hmax0' ▸ hmax0).trans h0j_le
        have hne0 : x ≠ xi k t β 0 :=
          sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hmk_lt.le))
        have hnej : x ≠ xi k t β j :=
          sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hmk_lt.le.trans h0j_le)))
        have hmax_pos : 0 < max ((m : ℝ) / (2 * k))
            ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ :=
          lt_of_lt_of_le hm2k_pos (le_max_left _ _)
        have h0_bd : Utj k t β 0 x ^ ν ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
            deltaBeta β ^ (ν / 2) * (max ((m : ℝ) / (2 * k))
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) := by
          have h1 := Utj_rpow_le_of_ne hν ht0 ht.2 hβ 0 hne0
          have h2 := Real.rpow_le_rpow_of_nonpos hmax_pos (hmax0' ▸ hmax0) (neg_nonpos.mpr hν)
          exact h1.trans (mul_le_mul_of_nonneg_left h2
            (mul_nonneg (by positivity) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)))
        have hj_bd : Utj k t β j x ^ γ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ *
            deltaBeta β ^ (γ / 2) * (max ((m : ℝ) / (2 * k))
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-γ) := by
          have h1 := Utj_rpow_le_of_ne hγ_pos.le ht0 ht.2 hβ j hnej
          have h2 := Real.rpow_le_rpow_of_nonpos hmax_pos hmaxj (neg_nonpos.mpr hγ_pos.le)
          exact h1.trans (mul_le_mul_of_nonneg_left h2
            (mul_nonneg (by positivity) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)))
        have hmul_max : (max ((m : ℝ) / (2 * k))
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) *
            (max ((m : ℝ) / (2 * k))
              ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-γ) =
            (max ((m : ℝ) / (2 * k))
              ‖(splitCoord1 x).2 -
                center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-(ν + γ)) := by
          rw [← Real.rpow_add hmax_pos, show -ν + -γ = -(ν + γ) by ring]
        have h0nn : 0 ≤ Utj k t β 0 x ^ ν := Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _
        have hjnn : 0 ≤ Utj k t β j x ^ γ := Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _
        have hprod_nn : 0 ≤ constUBall (6 - ν - γ) *
            (((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * deltaBeta β ^ (ν / 2) *
              (max ((m : ℝ) / (2 * k))
                ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν)) :=
          mul_nonneg hcb_pos.le (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (deltaBeta_pos hβ).le _)) (Real.rpow_nonneg hmax_pos.le _))
        refine (mul_le_mul (mul_le_mul hU h0_bd h0nn hcb_pos.le) hj_bd hjnn hprod_nn).trans_eq ?_
        calc constUBall (6 - ν - γ) *
              (((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * deltaBeta β ^ (ν / 2) *
                (max ((m : ℝ) / (2 * k)) _) ^ (-ν)) *
              (((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ * deltaBeta β ^ (γ / 2) *
                (max ((m : ℝ) / (2 * k)) _) ^ (-γ))
            = constUBall (6 - ν - γ) *
                ((((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
                  ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ γ) *
                 (deltaBeta β ^ (ν / 2) * deltaBeta β ^ (γ / 2)) *
                 ((max ((m : ℝ) / (2 * k)) _) ^ (-ν) * (max ((m : ℝ) / (2 * k)) _) ^ (-γ))) := by
                ring
          _ = _ := by rw [hM0_rpow, hδ_rpow, hmul_max]; dsimp only [A2]; ring
      · dsimp only [A2, c2, W2, C_W2]; rw [slabRadWeight_def]
        by_cases hlt2 : ν + γ < 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h)]; ring_nf; exact le_rfl
        · by_cases heq_sum : ν + γ = 2
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq_sum h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq_sum h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_left_iff.mpr (fun h ↦ absurd heq_sum h)]
            have hrat_eq : 4 / ((m : ℝ) / (2 * k)) = 8 * (k : ℝ) / m := by
              field_simp [hm_pos.ne', hk0.ne']; ring
            have hlog_bd : Real.log (4 / ((m : ℝ) / (2 * k))) ≤
                2 * Real.sqrt 8 * ((k : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [hrat_eq]
              have h1 := log_le_rpow_div (x := 8 * (k : ℝ) / m) (ε := 1 / 2) (by positivity)
                (by norm_num)
              have h2 : (8 * (k : ℝ) / m) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) =
                  2 * Real.sqrt 8 * ((k : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
                rw [Real.div_rpow (by positivity) hm_pos.le, Real.mul_rpow (by norm_num) hk0.le,
                  ← Real.sqrt_eq_rpow 8, Real.rpow_neg hm_pos.le]; ring
              exact h1.trans_eq h2
            have hk_pow : (k : ℝ)⁻¹ * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0]; congr 1; norm_num
            have hcoeff_nn : 0 ≤ Cs2 * constUBall (6 - ν - γ) * M0 *
                deltaBeta β ^ ((ν + γ) / 2) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCs2.le hcb_pos.le) hM0_pos.le)
                (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
            calc Cs2 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2)) * (k : ℝ)⁻¹ *
                  Real.log (4 / ((m : ℝ) / (2 * k)))
                = Cs2 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                    ((k : ℝ)⁻¹ * Real.log (4 / ((m : ℝ) / (2 * k)))) := by ring
              _ ≤ Cs2 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                    ((k : ℝ)⁻¹ *
                      (2 * Real.sqrt 8 * ((k : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hlog_bd (inv_nonneg.mpr hk0.le)) hcoeff_nn
              _ = _ := by
                  calc Cs2 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                        ((k : ℝ)⁻¹ *
                          (2 * Real.sqrt 8 * ((k : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)))))
                      = Cs2 * constUBall (6 - ν - γ) * M0 * (2 * Real.sqrt 8) *
                          (((k : ℝ)⁻¹ * (k : ℝ) ^ (1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                          deltaBeta β ^ ((ν + γ) / 2) := by ring
                    _ = _ := by rw [hk_pow]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq_sum),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq_sum),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h heq_sum)]
            rw [Real.div_rpow hm_pos.le (by positivity),
              div_eq_mul_inv ((m : ℝ) ^ (2 - (ν + γ))) ((2 * (k : ℝ)) ^ (2 - (ν + γ))),
              ← Real.rpow_neg (by positivity : 0 ≤ 2 * (k : ℝ)),
              show -(2 - (ν + γ)) = ν + γ - 2 by ring,
              Real.mul_rpow (by norm_num) hk0.le]
            have hk_tot : (k : ℝ)⁻¹ * (k : ℝ) ^ (ν + γ - 2) = (k : ℝ) ^ (ν + γ - 3) := by
              rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0]; congr 1; ring
            have hkm_le_W1 : (k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (2 - ν - γ) ≤
                (if ν = 2 then (Real.log 2)⁻¹ else 1) * W1 m := by
              dsimp only [W1]
              by_cases hν2 : ν < 2
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hν2 h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hν2.ne), one_mul]
              · by_cases heq2 : ν = 2
                · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hν2),
                    ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h), heq2]
                  have hk_eq : (k : ℝ) ^ (2 + γ - 3) = (k : ℝ) ^ (γ - 1) := by congr 1; ring
                  have hm_eq : (m : ℝ) ^ (2 - 2 - γ) = (m : ℝ) ^ (-γ) := by congr 1; ring
                  rw [hk_eq, hm_eq]
                  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log k := by
                    rw [← div_eq_inv_mul, le_div_iff₀ hl2, one_mul]
                    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk)
                  calc (k : ℝ) ^ (γ - 1) * (m : ℝ) ^ (-γ)
                      ≤ (k : ℝ) ^ (γ - 1) * (m : ℝ) ^ (-γ) * ((Real.log 2)⁻¹ * Real.log k) :=
                        le_mul_of_one_le_right (by positivity) h1
                    _ = _ := by ring
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq2),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hν2),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h heq2), one_mul]
                  have hm_mono : (m : ℝ) ^ (2 - ν - γ) ≤ (m : ℝ) ^ (-γ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
                  exact mul_le_mul_of_nonneg_left hm_mono (Real.rpow_nonneg hk0.le _)
            have hlhs_eq : Cs2 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2)) *
                  (k : ℝ)⁻¹ * ((m : ℝ) ^ (2 - (ν + γ)) *
                    ((2 : ℝ) ^ (ν + γ - 2) * (k : ℝ) ^ (ν + γ - 2))) =
                Cs2 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (ν + γ - 2) *
                  ((k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (2 - ν - γ)) *
                  deltaBeta β ^ ((ν + γ) / 2) := by
              rw [show (2 : ℝ) - (ν + γ) = 2 - ν - γ by ring]
              linear_combination
                Cs2 * constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2) *
                  ((2 : ℝ) ^ (ν + γ - 2) * (m : ℝ) ^ (2 - ν - γ)) * hk_tot
            have hfact : 0 ≤ Cs2 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (ν + γ - 2) := by
              positivity
            have hδp : 0 ≤ deltaBeta β ^ ((ν + γ) / 2) := Real.rpow_nonneg (deltaBeta_pos hβ).le _
            calc Cs2 * (constUBall (6 - ν - γ) * M0 * deltaBeta β ^ ((ν + γ) / 2)) * (k : ℝ)⁻¹ *
                    ((m : ℝ) ^ (2 - (ν + γ)) * ((2 : ℝ) ^ (ν + γ - 2) * (k : ℝ) ^ (ν + γ - 2)))
                = Cs2 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (ν + γ - 2) *
                    ((k : ℝ) ^ (ν + γ - 3) * (m : ℝ) ^ (2 - ν - γ)) *
                    deltaBeta β ^ ((ν + γ) / 2) := hlhs_eq
              _ ≤ Cs2 * constUBall (6 - ν - γ) * M0 * (2 : ℝ) ^ (ν + γ - 2) *
                    ((if ν = 2 then (Real.log 2)⁻¹ else 1) * W1 m) *
                    deltaBeta β ^ ((ν + γ) / 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkm_le_W1 hfact) hδp
              _ = _ := by ring
    calc ∫⁻ x in S, h j x ^ γ = ∫⁻ x in S, ENNReal.ofReal (f_j x) :=
          setLIntegral_congr_fun hSm fun x _ ↦ hfj_eq x
      _ ≤ ∫⁻ x in E1 ∪ E2, ENNReal.ofReal (f_j x) := lintegral_mono_set hS_sub
      _ ≤ (∫⁻ x in E1, ENNReal.ofReal (f_j x)) + ∫⁻ x in E2, ENNReal.ofReal (f_j x) :=
          lintegral_union_le (fun x ↦ ENNReal.ofReal (f_j x)) E1 E2
      _ ≤ ENNReal.ofReal (C_W1 * W1 m * deltaBeta β ^ ((ν + γ) / 2)) +
            ENNReal.ofReal (C_W2 * W2 m * deltaBeta β ^ ((ν + γ) / 2)) :=
          add_le_add hE1 hE2
      _ = ENNReal.ofReal ((C_W1 * W1 m + C_W2 * W2 m) * deltaBeta β ^ ((ν + γ) / 2)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCW1.le (hW1_nn m))
              (Real.rpow_nonneg (deltaBeta_pos hβ).le _))
            (mul_nonneg (mul_nonneg hCW2.le (hW2_nn m))
              (Real.rpow_nonneg (deltaBeta_pos hβ).le _))]
          ring_nf
  have hsum_W1 : ∑ j ∈ Finset.univ.erase (0 : Fin k), W1 (minIndex k j) ^ (1 / γ) ≤
      C_sum ^ (1 / γ) * f1 k ν γ ^ (1 / γ) := by
    have hCsum1_le : C_sum1 ^ (1 / γ) ≤ C_sum ^ (1 / γ) :=
      Real.rpow_le_rpow hCsum1.le (le_max_left _ _) (by positivity)
    have hCcm_le : Cm ≤ C_sum1 ^ (1 / γ) := by
      have hmax : Cm ^ γ ≤ C_sum1 := le_max_left _ _
      have := Real.rpow_le_rpow (Real.rpow_nonneg hCm.le γ) hmax (by positivity : 0 ≤ 1 / γ)
      rwa [← Real.rpow_mul hCm.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at this
    have hClog_le : 2 * (1 + (Real.log 2)⁻¹) ≤ C_sum1 ^ (1 / γ) := by
      have h2l : 0 < 2 * (1 + (Real.log 2)⁻¹) := by positivity
      have hmax : (2 * (1 + (Real.log 2)⁻¹)) ^ γ ≤ C_sum1 := le_max_right _ _
      have := Real.rpow_le_rpow (Real.rpow_nonneg h2l.le γ) hmax (by positivity : 0 ≤ 1 / γ)
      rwa [← Real.rpow_mul h2l.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at this
    rw [f1_def]; dsimp only [W1]
    by_cases h2 : ν < 2
    · simp only [h2, ↓reduceIte]
      have hterm_eq (j : Fin k) :
          ((k : ℝ) ^ (ν + γ - 3) * (minIndex k j : ℝ) ^ (2 - ν - γ)) ^ (1 / γ) =
          (k : ℝ) ^ ((ν + γ - 3) / γ) * (minIndex k j : ℝ) ^ ((2 - ν) / γ - 1) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le,
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div, mul_one_div,
          show (2 - ν - γ) / γ = (2 - ν) / γ - 1 by field_simp [hγ_pos.ne']]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hmin' := hmin_rpow k hk; simp only [h2, ↓reduceIte] at hmin'
      calc (k : ℝ) ^ ((ν + γ - 3) / γ) *
            ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ) ^ ((2 - ν) / γ - 1)
          ≤ (k : ℝ) ^ ((ν + γ - 3) / γ) * (Cm * (k : ℝ) ^ ((2 - ν) / γ - 1 + 1)) := by gcongr
        _ = Cm * ((k : ℝ) ^ ((ν + γ - 3) / γ) * (k : ℝ) ^ ((2 - ν) / γ)) := by ring_nf
        _ = Cm * (k : ℝ) ^ ((γ - 1) / γ) := by
            rw [← Real.rpow_add hk0]; congr 2; field_simp [hγ_pos.ne']; ring
        _ ≤ C_sum ^ (1 / γ) * ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) := by
            rw [← Real.rpow_mul hk0.le, mul_one_div]
            exact mul_le_mul_of_nonneg_right (hCcm_le.trans hCsum1_le) (by positivity)
    · by_cases heq2 : ν = 2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h)]
        simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h)]
        have hterm_eq (j : Fin k) :
            ((k : ℝ) ^ (γ - 1) * Real.log k * (minIndex k j : ℝ) ^ (-γ)) ^ (1 / γ) =
              ((k : ℝ) ^ (γ - 1) * Real.log k) ^ (1 / γ) * (minIndex k j : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
            neg_mul, mul_one_div_cancel hγ_pos.ne', Real.rpow_neg_one]
        simp_rw [hterm_eq, ← Finset.mul_sum]
        have hmul_log : Real.log k ^ (1 / γ) * Real.log k = Real.log k ^ ((γ + 1) / γ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.log k)]
          rw [← Real.rpow_add hk_pos_log]; congr 1; field_simp [hγ_pos.ne']; ring
        calc ((k : ℝ) ^ (γ - 1) * Real.log k) ^ (1 / γ) *
              ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ)⁻¹
            ≤ ((k : ℝ) ^ (γ - 1) * Real.log k) ^ (1 / γ) *
                (2 * (1 + (Real.log 2)⁻¹) * Real.log k) :=
              mul_le_mul_of_nonneg_left (sum_minIndex_inv_le hk) (by positivity)
          _ = (2 * (1 + (Real.log 2)⁻¹)) *
                ((k : ℝ) ^ ((γ - 1) / γ) * (Real.log k ^ (1 / γ) * Real.log k)) := by
              rw [Real.mul_rpow (by positivity) hk_pos_log.le, ← Real.rpow_mul hk0.le, mul_one_div]
              ring
          _ ≤ C_sum ^ (1 / γ) * ((k : ℝ) ^ (γ - 1) * Real.log k ^ (γ + 1)) ^ (1 / γ) := by
              rw [hmul_log, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk_pos_log.le, mul_one_div, mul_one_div]
              exact mul_le_mul_of_nonneg_right (hClog_le.trans hCsum1_le) (by positivity)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq2)]
        simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq2)]
        have hterm_eq (j : Fin k) :
            ((k : ℝ) ^ (ν + γ - 3) * (minIndex k j : ℝ) ^ (-γ)) ^ (1 / γ) =
              (k : ℝ) ^ ((ν + γ - 3) / γ) * (minIndex k j : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le,
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div, neg_mul,
            mul_one_div_cancel hγ_pos.ne', Real.rpow_neg_one]
        simp_rw [hterm_eq, ← Finset.mul_sum]
        calc (k : ℝ) ^ ((ν + γ - 3) / γ) * ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ)⁻¹
            ≤ (k : ℝ) ^ ((ν + γ - 3) / γ) * (2 * (1 + (Real.log 2)⁻¹) * Real.log k) :=
              mul_le_mul_of_nonneg_left (sum_minIndex_inv_le hk) (by positivity)
          _ = (2 * (1 + (Real.log 2)⁻¹)) * ((k : ℝ) ^ ((ν + γ - 3) / γ) * Real.log k) := by ring
          _ ≤ C_sum ^ (1 / γ) * ((k : ℝ) ^ (ν + γ - 3) * Real.log k ^ γ) ^ (1 / γ) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le,
                ← Real.rpow_mul hk_pos_log.le, mul_one_div, mul_one_div_cancel hγ_pos.ne',
                Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (hClog_le.trans hCsum1_le) (by positivity)
  have hsum_W2 : ∑ j ∈ Finset.univ.erase (0 : Fin k), W2 (minIndex k j) ^ (1 / γ) ≤
      C_sum ^ (1 / γ) * f1 k ν γ ^ (1 / γ) := by
    have h1_le : (1 : ℝ) ≤ C_sum ^ (1 / γ) := by
      have : (1 : ℝ) ≤ C_sum := le_trans (le_max_right _ _) (le_max_right _ _)
      exact Real.one_le_rpow this (by positivity)
    have hCh_le : Ch ≤ C_sum ^ (1 / γ) := by
      have h1 : Ch ^ γ ≤ C_sum := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hCh.le γ) h1 (by positivity : 0 ≤ 1 / γ)
      rwa [← Real.rpow_mul hCh.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at h2
    dsimp only [W2]
    by_cases hlt2 : ν + γ < 2
    · have hν2 : ν < 2 := by linarith
      rw [f1_def, ite_eq_left_iff.mpr (fun h ↦ absurd hν2 h)]
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h)]
      have hcard : ((Finset.univ.erase (0 : Fin k)).card : ℝ) ≤ k := by
        exact_mod_cast Finset.card_erase_le.trans (by simp)
      have hpow_eq : (k : ℝ) * ((k : ℝ)⁻¹) ^ (1 / γ) = ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) := by
        rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le]
        conv_lhs => lhs; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk0]
        congr 1; field_simp [hγ_pos.ne']; ring
      calc ∑ _j ∈ Finset.univ.erase (0 : Fin k), ((k : ℝ)⁻¹) ^ (1 / γ)
          ≤ (k : ℝ) * ((k : ℝ)⁻¹) ^ (1 / γ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) := hpow_eq
        _ ≤ C_sum ^ (1 / γ) * ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) :=
            le_mul_of_one_le_left (by positivity) h1_le
    · by_cases heq_sum : ν + γ = 2
      · have hν2 : ν < 2 := by linarith
        rw [f1_def, ite_eq_left_iff.mpr (fun h ↦ absurd hν2 h)]
        simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq_sum h)]
        have hterm_eq (j : Fin k) :
            ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (minIndex k j : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / γ) =
              (k : ℝ) ^ (-(1 / (2 * γ))) * (minIndex k j : ℝ) ^ (-(1 / (2 * γ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1 <;> congr 1 <;> ring
        simp_rw [hterm_eq, ← Finset.mul_sum]
        have hk_comb : (k : ℝ) ^ (-(1 / (2 * γ))) * (k : ℝ) ^ (-(1 / (2 * γ)) + 1) =
            ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) := by
          rw [← Real.rpow_add hk0, ← Real.rpow_mul hk0.le]
          congr 1; field_simp [hγ_pos.ne']; ring
        calc (k : ℝ) ^ (-(1 / (2 * γ))) *
              ∑ j ∈ Finset.univ.erase (0 : Fin k), (minIndex k j : ℝ) ^ (-(1 / (2 * γ)))
            ≤ (k : ℝ) ^ (-(1 / (2 * γ))) * (Ch * (k : ℝ) ^ (-(1 / (2 * γ)) + 1)) :=
              mul_le_mul_of_nonneg_left (hmin_half k hk) (by positivity)
          _ = Ch * ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) := by rw [← mul_left_comm, hk_comb]
          _ ≤ C_sum ^ (1 / γ) * ((k : ℝ) ^ (γ - 1)) ^ (1 / γ) :=
              mul_le_mul_of_nonneg_right hCh_le (by positivity)
      · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq_sum)]
        exact hsum_W1
  have hsum_bd : ∑ j ∈ Finset.univ.erase (0 : Fin k), (∫⁻ x in S, h j x ^ γ) ^ (1 / γ) ≤
      ENNReal.ofReal (K ^ (1 / γ) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) ^ (1 / γ)) := by
    have hrpow_sum : ∀ j ∈ Finset.univ.erase (0 : Fin k),
        (∫⁻ x in S, h j x ^ γ) ^ (1 / γ) ≤
          ENNReal.ofReal (((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) *
            (W1 (minIndex k j) ^ (1 / γ) + W2 (minIndex k j) ^ (1 / γ))) := fun j hj ↦ by
      set m := minIndex k j
      have hpow := ENNReal.rpow_le_rpow (hterm j hj) (show (0 : ℝ) ≤ 1 / γ by positivity)
      have harg_nn : 0 ≤ (C_W1 * W1 m + C_W2 * W2 m) * deltaBeta β ^ ((ν + γ) / 2) :=
        mul_nonneg (add_nonneg (mul_nonneg hCW1.le (hW1_nn m)) (mul_nonneg hCW2.le (hW2_nn m)))
          (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
      rw [ENNReal.ofReal_rpow_of_nonneg harg_nn (by positivity)] at hpow
      refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmax_rpow : (C_W1 * W1 m + C_W2 * W2 m) ^ (1 / γ) ≤
          (C_W1 + C_W2) ^ (1 / γ) * (W1 m ^ (1 / γ) + W2 m ^ (1 / γ)) := by
        have h1 : C_W1 * W1 m ≤ C_W1 * max (W1 m) (W2 m) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hCW1.le
        have h2 : C_W2 * W2 m ≤ C_W2 * max (W1 m) (W2 m) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hCW2.le
        have hsum_le : C_W1 * W1 m + C_W2 * W2 m ≤
            (C_W1 + C_W2) * max (W1 m) (W2 m) := by linarith
        have hmax_sum : max (W1 m) (W2 m) ^ (1 / γ) ≤ W1 m ^ (1 / γ) + W2 m ^ (1 / γ) := by
          rcases le_total (W1 m) (W2 m) with h12 | h12
          · rw [max_eq_right h12]; exact le_add_of_nonneg_left (Real.rpow_nonneg (hW1_nn m) _)
          · rw [max_eq_left h12]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hW2_nn m) _)
        calc (C_W1 * W1 m + C_W2 * W2 m) ^ (1 / γ)
            ≤ ((C_W1 + C_W2) * max (W1 m) (W2 m)) ^ (1 / γ) :=
              Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
          _ = (C_W1 + C_W2) ^ (1 / γ) * (max (W1 m) (W2 m)) ^ (1 / γ) :=
              Real.mul_rpow (by positivity) (le_max_of_le_left (hW1_nn m))
          _ ≤ (C_W1 + C_W2) ^ (1 / γ) * (W1 m ^ (1 / γ) + W2 m ^ (1 / γ)) :=
              mul_le_mul_of_nonneg_left hmax_sum (by positivity)
      have hδγ_nn : 0 ≤ (deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) :=
        Real.rpow_nonneg (Real.rpow_nonneg (deltaBeta_pos hβ).le _) _
      rw [Real.mul_rpow (add_nonneg (mul_nonneg hCW1.le (hW1_nn m))
          (mul_nonneg hCW2.le (hW2_nn m))) (Real.rpow_nonneg (deltaBeta_pos hβ).le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)]
      calc (C_W1 * W1 m + C_W2 * W2 m) ^ (1 / γ) * (deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ)
          ≤ ((C_W1 + C_W2) ^ (1 / γ) * (W1 m ^ (1 / γ) + W2 m ^ (1 / γ))) *
              (deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) :=
            mul_le_mul_of_nonneg_right hmax_rpow hδγ_nn
        _ = _ := by ring
    have hK_eq : ((C_W1 + C_W2) ^ (1 / γ)) * (2 * C_sum ^ (1 / γ)) = K ^ (1 / γ) := by
      dsimp only [K]
      rw [Real.mul_rpow (by positivity) hCsum.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul two_pos.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one]; ring
    have hCw_nn : 0 ≤ ((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) :=
      Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)) _
    calc ∑ j ∈ Finset.univ.erase (0 : Fin k), (∫⁻ x in S, h j x ^ γ) ^ (1 / γ)
        ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k),
            ENNReal.ofReal (((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) *
              (W1 (minIndex k j) ^ (1 / γ) + W2 (minIndex k j) ^ (1 / γ))) :=
          Finset.sum_le_sum hrpow_sum
      _ = ENNReal.ofReal (((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) *
            (∑ j ∈ Finset.univ.erase (0 : Fin k), W1 (minIndex k j) ^ (1 / γ) +
              ∑ j ∈ Finset.univ.erase (0 : Fin k), W2 (minIndex k j) ^ (1 / γ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hCw_nn
              (add_nonneg (Real.rpow_nonneg (hW1_nn _) _) (Real.rpow_nonneg (hW2_nn _) _))),
            ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (K ^ (1 / γ) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) ^ (1 / γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h12 := add_le_add hsum_W1 hsum_W2
          rw [← two_mul] at h12
          calc ((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) *
                (∑ j ∈ Finset.univ.erase (0 : Fin k), W1 (minIndex k j) ^ (1 / γ) +
                  ∑ j ∈ Finset.univ.erase (0 : Fin k), W2 (minIndex k j) ^ (1 / γ))
              ≤ ((C_W1 + C_W2) * deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) *
                  (2 * (C_sum ^ (1 / γ) * f1 k ν γ ^ (1 / γ))) :=
                  mul_le_mul_of_nonneg_left h12 hCw_nn
            _ = (((C_W1 + C_W2) ^ (1 / γ)) * (2 * C_sum ^ (1 / γ))) *
                  ((deltaBeta β ^ ((ν + γ) / 2)) ^ (1 / γ) * f1 k ν γ ^ (1 / γ)) := by
                rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)]; ring
            _ = K ^ (1 / γ) * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) ^ (1 / γ) := by
                rw [hK_eq, Real.mul_rpow (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
                  (f1_pos hk ν γ).le]
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hprod_nn : 0 ≤ deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ :=
    mul_nonneg (Real.rpow_nonneg (deltaBeta_pos hβ).le _) (f1_pos hk ν γ).le
  have hpowγ := ENNReal.rpow_le_rpow (hmink.trans hsum_bd) hγ_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hγ_pos.ne', ENNReal.rpow_one] at hpowγ
  refine hpowγ.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hK_pos.le _)
      (Real.rpow_nonneg hprod_nn _)) hγ_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hprod_nn _),
    ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hprod_nn,
    one_div_mul_cancel hγ_pos.ne', Real.rpow_one, Real.rpow_one]

/-- Premoselli–Vétois cylindrical slab estimate on `(Ω₁ ∩ B(0, 2)) \ B(ξ_{t,0}, (2k)⁻¹)`
for all `ν ≥ 0` and `γ ≥ 0`. -/
theorem pv_slab_bound {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (_hνγ : ν + γ ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b → t * deltaBeta β < 1 / 2 →
      ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
          ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ)) := by
  by_cases hγ0 : γ = 0
  · subst hγ0; simpa only [add_zero] using pv_slab_gamma_zero hν ha hab
  · by_cases hγ1 : 1 ≤ γ
    · exact pv_slab_gamma_ge_one hν hγ1 ha hab
    · push Not at hγ1
      have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      obtain ⟨C0, hC0, hb0⟩ := pv_slab_gamma_zero hν ha hab
      obtain ⟨C1, hC1, hb1⟩ := pv_slab_gamma_ge_one hν (le_refl 1) ha hab
      let K : ℝ := max C0 C1
      refine ⟨K, lt_max_of_lt_left hC0, fun k _ hk β hβ t ht htδ ↦ ?_⟩
      have hpq : Real.HolderConjugate (1 - γ)⁻¹ γ⁻¹ :=
        Real.holderConjugate_iff.mpr
          ⟨(one_lt_inv₀ (by linarith : 0 < 1 - γ)).mpr (by linarith), by simp⟩
      let S := (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
      have ht0 : 0 < t := ha.trans_le ht.1
      let F0 (x : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
        ENNReal.ofReal (pvIntegrand k t β ν 0 x) ^ (1 - γ)
      let F1 (x : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
        ENNReal.ofReal (pvIntegrand k t β ν 1 x) ^ γ
      have hm0 : Measurable F0 :=
        ((measurable_pvIntegrand k t β ν 0).ennreal_ofReal).pow_const _
      have hm1 : Measurable F1 :=
        ((measurable_pvIntegrand k t β ν 1).ennreal_ofReal).pow_const _
      have hpt : ∀ x, ENNReal.ofReal (pvIntegrand k t β ν γ x) = (F0 * F1) x := fun x ↦ by
        have hU_nn : 0 ≤ U x := U_nonneg x
        have h0_nn : 0 ≤ Utj k t β 0 x := Utj_nonneg ht0.le hβ 0 x
        have hs_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x :=
          Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
        have hp0_nn : 0 ≤ pvIntegrand k t β ν 0 x := pvIntegrand_nonneg ht0.le hβ ν 0 x
        have hp1_nn : 0 ≤ pvIntegrand k t β ν 1 x := pvIntegrand_nonneg ht0.le hβ ν 1 x
        dsimp only [Pi.mul_apply, F0, F1]
        rw [ENNReal.ofReal_rpow_of_nonneg hp0_nn (show 0 ≤ 1 - γ by linarith),
          ENNReal.ofReal_rpow_of_nonneg hp1_nn hγ_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0_nn _)]
        congr 1; rw [pvIntegrand_def, pvIntegrand_def, pvIntegrand_def]
        rw [Real.rpow_zero, mul_one, Real.rpow_one, sub_zero,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg h0_nn _))
            hs_nn,
          Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg h0_nn _),
          Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg h0_nn _)]
        have hU_eq :
            U x ^ (6 - ν - γ) = U x ^ ((6 - ν) * (1 - γ)) * U x ^ ((6 - ν - 1) * γ) := by
          have hpos := U_pos x
          rw [← Real.rpow_add hpos]; congr 1; ring
        have h0_eq :
            Utj k t β 0 x ^ ν = Utj k t β 0 x ^ (ν * (1 - γ)) * Utj k t β 0 x ^ (ν * γ) := by
          have hpos : 0 < Utj k t β 0 x := by
            rw [Utj_def]; exact bubble_pos (mul_pos ht0 (deltaBeta_pos hβ)) _ _
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [← Real.rpow_mul hU_nn, ← Real.rpow_mul h0_nn, ← Real.rpow_mul hU_nn,
          ← Real.rpow_mul h0_nn]
        calc U x ^ (6 - ν - γ) * Utj k t β 0 x ^ ν *
              (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ
            = (U x ^ ((6 - ν) * (1 - γ)) * U x ^ ((6 - ν - 1) * γ)) *
                (Utj k t β 0 x ^ (ν * (1 - γ)) * Utj k t β 0 x ^ (ν * γ)) *
                (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ := by rw [hU_eq, h0_eq]
          _ = _ := by ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq hm0.aemeasurable
        hm1.aemeasurable
      have hF0_pow : (fun x ↦ F0 x ^ (1 - γ)⁻¹) =
          fun x ↦ ENNReal.ofReal (pvIntegrand k t β ν 0 x) := by
        ext x; dsimp only [F0]
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith), ENNReal.rpow_one]
      have hF1_pow : (fun x ↦ F1 x ^ γ⁻¹) =
          fun x ↦ ENNReal.ofReal (pvIntegrand k t β ν 1 x) := by
        ext x; dsimp only [F1]
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hγ_pos.ne', ENNReal.rpow_one]
      have hhold' : ∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
          (∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν 0 x)) ^ (1 - γ) *
            (∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν 1 x)) ^ γ := by
        have hL : ∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν γ x) = ∫⁻ x in S, (F0 * F1) x :=
          lintegral_congr hpt
        have hR1 : (∫⁻ x in S, F0 x ^ (1 - γ)⁻¹) ^ (1 / (1 - γ)⁻¹) =
            (∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν 0 x)) ^ (1 - γ) := by
          rw [one_div, inv_inv, hF0_pow]
        have hR2 : (∫⁻ x in S, F1 x ^ γ⁻¹) ^ (1 / γ⁻¹) =
            (∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν 1 x)) ^ γ := by
          rw [one_div, inv_inv, hF1_pow]
        simpa only [hL, hR1, hR2] using hhold
      refine hhold'.trans ?_
      have h0' := ENNReal.rpow_le_rpow (hb0 k hk hβ ht htδ) (show (0 : ℝ) ≤ 1 - γ by linarith)
      have h1' := ENNReal.rpow_le_rpow (hb1 k hk hβ ht htδ) hγ_pos.le
      have hc0_nn : 0 ≤ C0 * (deltaBeta β ^ (ν / 2) * f1 k ν 0) :=
        mul_nonneg hC0.le
          (mul_nonneg (Real.rpow_nonneg (deltaBeta_pos hβ).le _) (f1_pos hk ν 0).le)
      have hc1_nn : 0 ≤ C1 * (deltaBeta β ^ ((ν + 1) / 2) * f1 k ν 1) :=
        mul_nonneg hC1.le
          (mul_nonneg (Real.rpow_nonneg (deltaBeta_pos hβ).le _) (f1_pos hk ν 1).le)
      rw [ENNReal.ofReal_rpow_of_nonneg hc0_nn (show 0 ≤ 1 - γ by linarith)] at h0'
      rw [ENNReal.ofReal_rpow_of_nonneg hc1_nn hγ_pos.le] at h1'
      refine (mul_le_mul' h0' h1').trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ_pos := deltaBeta_pos hβ
      have hC_prod : C0 ^ (1 - γ) * C1 ^ γ ≤ K := by
        calc C0 ^ (1 - γ) * C1 ^ γ
            ≤ K ^ (1 - γ) * K ^ γ := by
              exact mul_le_mul (Real.rpow_le_rpow hC0.le (le_max_left _ _) (by linarith))
                (Real.rpow_le_rpow hC1.le (le_max_right _ _) hγ_pos.le)
                (Real.rpow_nonneg hC1.le _) (Real.rpow_nonneg (lt_max_of_lt_left hC0).le _)
          _ = K := by
              rw [← Real.rpow_add (lt_max_of_lt_left hC0), sub_add_cancel, Real.rpow_one]
      have hδ_prod : (deltaBeta β ^ (ν / 2)) ^ (1 - γ) * (deltaBeta β ^ ((ν + 1) / 2)) ^ γ =
          deltaBeta β ^ ((ν + γ) / 2) := by
        rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_add hδ_pos]
        congr 1; ring
      have hf1_prod : f1 k ν 0 ^ (1 - γ) * f1 k ν 1 ^ γ = f1 k ν γ := by
        have hk0 : (0 : ℝ) < k := by positivity
        have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        rw [f1_def, f1_def, f1_def]
        by_cases h2 : ν < 2
        · simp only [h2, ↓reduceIte]
          rw [← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]
          congr 1; ring
        · by_cases heq2 : ν = 2
          · subst heq2
            have hn2 : ¬ (2 : ℝ) < 2 := lt_irrefl 2
            simp only [hn2, ↓reduceIte]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le,
              ← Real.rpow_mul hlog.le, ← Real.rpow_mul hlog.le]
            calc ((k : ℝ) ^ ((0 - 1) * (1 - γ)) * Real.log k ^ ((0 + 1) * (1 - γ))) *
                  ((k : ℝ) ^ ((1 - 1) * γ) * Real.log k ^ ((1 + 1) * γ))
                = ((k : ℝ) ^ ((0 - 1) * (1 - γ)) * (k : ℝ) ^ ((1 - 1) * γ)) *
                    (Real.log k ^ ((0 + 1) * (1 - γ)) * Real.log k ^ ((1 + 1) * γ)) := by ring
              _ = (k : ℝ) ^ (γ - 1) * Real.log k ^ (γ + 1) := by
                  rw [← Real.rpow_add hk0, ← Real.rpow_add hlog]; congr 2 <;> ring
          · simp only [h2, heq2, ↓reduceIte, Real.rpow_zero, mul_one, Real.rpow_one]
            rw [Real.mul_rpow (by positivity) hlog.le,
              ← Real.rpow_mul hk0.le, ← Real.rpow_mul hk0.le]
            calc (k : ℝ) ^ ((ν + 0 - 3) * (1 - γ)) * ((k : ℝ) ^ ((ν + 1 - 3) * γ) * Real.log k ^ γ)
                = ((k : ℝ) ^ ((ν + 0 - 3) * (1 - γ)) * (k : ℝ) ^ ((ν + 1 - 3) * γ)) *
                    Real.log k ^ γ := by ring
              _ = (k : ℝ) ^ (ν + γ - 3) * Real.log k ^ γ := by
                  rw [← Real.rpow_add hk0]; congr 2; ring
      have hc01 : 0 ≤ deltaBeta β ^ (ν / 2) * f1 k ν 0 :=
        mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (f1_pos hk ν 0).le
      have hc11 : 0 ≤ deltaBeta β ^ ((ν + 1) / 2) * f1 k ν 1 :=
        mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (f1_pos hk ν 1).le
      rw [Real.mul_rpow hC0.le hc01, Real.mul_rpow hC1.le hc11,
        Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (f1_pos hk ν 0).le,
        Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (f1_pos hk ν 1).le]
      calc C0 ^ (1 - γ) * ((deltaBeta β ^ (ν / 2)) ^ (1 - γ) * f1 k ν 0 ^ (1 - γ)) *
            (C1 ^ γ * ((deltaBeta β ^ ((ν + 1) / 2)) ^ γ * f1 k ν 1 ^ γ))
          = (C0 ^ (1 - γ) * C1 ^ γ) *
              (((deltaBeta β ^ (ν / 2)) ^ (1 - γ) * (deltaBeta β ^ ((ν + 1) / 2)) ^ γ) *
               (f1 k ν 0 ^ (1 - γ) * f1 k ν 1 ^ γ)) := by ring
        _ ≤ K * (deltaBeta β ^ ((ν + γ) / 2) * f1 k ν γ) := by
            rw [hδ_prod, hf1_prod]
            exact mul_le_mul_of_nonneg_right hC_prod
              (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (f1_pos hk ν γ).le)

end Papers.arxiv_2411_07951
