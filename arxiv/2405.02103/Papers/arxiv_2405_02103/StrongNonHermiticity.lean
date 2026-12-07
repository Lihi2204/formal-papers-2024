module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v2), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2405_02103.Defs

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Papers.arxiv_2405_02103.AiryIdentities
import Papers.arxiv_2405_02103.ComplexMehler
import Papers.arxiv_2405_02103.StrongNonHermiticityCLT
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Strong Non-Hermiticity (SNH) Edge Limits for Elliptic Ginibre Ensembles

This module proves the Strong Non-Hermiticity (SNH) edge scaling limits of Crumpton & Würfel
(`arXiv:2405.02103v2`) for fixed ellipticity parameter `τ ∈ [0, 1)` at any boundary angle `θ`
(with `sin θ ≠ 0` for `eGinOE`) and normal offset `η ∈ ℝ`:

- Proposition 2.2(a)–(b): SNH edge limits of `rhoEGinUE` and `rhoEGinOE`
  (`prop_rho_eGinUE_SNH_edge`, `prop_rho_eGinOE_SNH_edge`), plus the negative-limit companion
  for literal Eq. (2.4) when `sin θ < 0` (`prop_rho_eGinOELiteral_SNH_edge_of_sin_neg`);
- Theorem 2.3(a)–(b): SNH edge limits of `overlapEGinUE` and `overlapEGinOE`
  (`thm_overlap_eGinUE_SNH_edge`, `thm_overlap_eGinOE_SNH_edge`);
- Corollary 2.4: SNH edge limits of `condOverlapEGinUE` and `condOverlapEGinOE`
  (`cor_weightedCondOverlap_eGinUE_SNH_edge`, `cor_weightedCondOverlap_eGinOE_SNH_edge`).

All results are proved under standard Lean axioms using the CLT and Chernoff tail bound from
`Papers.arxiv_2405_02103.StrongNonHermiticityCLT` together with dominated convergence.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Filter MeasureTheory Real Set Topology
open scoped BigOperators

/-! ### Section 1: `eGinUE` Strong Non-Hermiticity Edge Limits -/

/-- Proposition 2.2(a) (Eq. 2.14): SNH edge limit of the `eGinUE` complex eigenvalue density. -/
theorem prop_rho_eGinUE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) :
    Tendsto (fun N : ℕ => rhoEGinUE N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (rhoSNHEdge τ η)) := by
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hpi1 : Real.pi * (1 - τ ^ 2) ≠ 0 := mul_ne_zero Real.pi_pos.ne' h1sq.ne'
  have hm : Tendsto (fun N : ℕ => ((N : ℝ) - (N : ℝ)) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    simp
  have hdiv := (tendsto_pi_mul_one_sub_sq_mul_rhoEGinUE_snh hτ0 hτ1 θ η hm).const_mul
    (Real.pi * (1 - τ ^ 2))⁻¹
  have hval : (Real.pi * (1 - τ ^ 2))⁻¹ *
      ((1 / 2 : ℝ) * TauCeti.Real.erfc
        (Real.sqrt (2 / (1 - τ ^ 2)) * η +
          0 * Real.sqrt (1 - τ ^ 2) / (Real.sqrt 2 * snhNormFactor τ θ))) =
      rhoSNHEdge τ η := by
    rw [rhoSNHEdge_def]; simp only [zero_mul, zero_div, add_zero]; field_simp [hpi1]
  rw [hval] at hdiv
  exact hdiv.congr fun N => by field_simp [hpi1]

/-- Step-function representation of the Riemann sum
`(√N)⁻¹ * ∑_{m=1}^{N-1} π (1 - τ²) ρ_m^{(eGinUE,c)}(z_N)` as an integral over `(0, ∞)`. -/
private lemma integral_snh_step_eq_sum (τ θ η : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ),
        (if u ≤ ((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) then
          Real.pi * (1 - τ ^ 2) *
            rhoEGinUE (N - Nat.ceil (u * Real.sqrt (N : ℝ))) τ (snhEdgePoint N τ θ η)
        else 0) =
      (Real.sqrt (N : ℝ))⁻¹ *
        ∑ m ∈ Finset.Ico 1 N,
          Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ (snhEdgePoint N τ θ η) := by
  set L : ℝ := ((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)
  set g : ℝ → ℝ := fun u =>
    if u ≤ L then
      Real.pi * (1 - τ ^ 2) *
        rhoEGinUE (N - Nat.ceil (u * Real.sqrt (N : ℝ))) τ (snhEdgePoint N τ θ η)
    else 0
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hL_nn : 0 ≤ L := by positivity
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 L ∪ Set.Ioi L := (Set.Ioc_union_Ioi_eq_Ioi hL_nn).symm
  have hzero_tail : ∫ u in Set.Ioi L, g u = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      have hnot : ¬ u ≤ L := not_le.mpr hu
      dsimp [g]; simp only [hnot, ↓reduceIte]
  have hind : ∀ k : ℕ, k ≤ N - 1 →
      IntegrableOn g (Set.Ioc 0 ((k : ℝ) / Real.sqrt (N : ℝ))) ∧
      ∫ u in Set.Ioc 0 ((k : ℝ) / Real.sqrt (N : ℝ)), g u =
        (Real.sqrt (N : ℝ))⁻¹ *
          ∑ j ∈ Finset.range k,
            Real.pi * (1 - τ ^ 2) * rhoEGinUE (N - (j + 1)) τ (snhEdgePoint N τ θ η) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hint_k, hval_k⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := (k : ℝ) / Real.sqrt (N : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)
      have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hsqN.le
      set cval : ℝ := Real.pi * (1 - τ ^ 2) * rhoEGinUE (N - (k + 1)) τ (snhEdgePoint N τ θ η)
      have hpiece_eq : ∀ u ∈ Set.Ioc a b, g u = cval := by
        intro u hu
        have huL : u ≤ L := le_trans hu.2
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hsqN.le)
        have hceil : Nat.ceil (u * Real.sqrt (N : ℝ)) = k + 1 := by
          rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
          exact ⟨by simpa using (div_lt_iff₀ hsqN).mp hu.1, (le_div_iff₀ hsqN).mp hu.2⟩
        dsimp [g, cval]; simp only [huL, ↓reduceIte, hceil]
      have hint_piece : IntegrableOn g (Set.Ioc a b) :=
        (integrableOn_const (C := cval) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun u hu => (hpiece_eq u hu).symm) measurableSet_Ioc
      have hval_piece : ∫ u in Set.Ioc a b, g u = (Real.sqrt (N : ℝ))⁻¹ * cval := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpiece_eq,
          MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
        congr 1; dsimp [a, b]; push_cast; field_simp [hsqN.ne']; ring
      have hunion : Set.Ioc 0 b = Set.Ioc 0 a ∪ Set.Ioc a b :=
        (Set.Ioc_union_Ioc_eq_Ioc (by positivity) hab).symm
      exact ⟨by rw [hunion]; exact hint_k.union hint_piece, by
        rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc hint_k hint_piece, hval_k, hval_piece,
          Finset.sum_range_succ, mul_add]⟩
  obtain ⟨hint_main, hval_main⟩ := hind (N - 1) le_rfl
  have hint_tail : IntegrableOn g (Set.Ioi L) :=
    integrableOn_zero.congr_fun (fun u hu => by
      have hnot : ¬ u ≤ L := not_le.mpr hu
      dsimp [g]; simp only [hnot, ↓reduceIte]) measurableSet_Ioi
  rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_main hint_tail, hval_main, hzero_tail, add_zero]
  congr 1
  refine Finset.sum_bij (fun j _ => N - (j + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro m hm; rw [Finset.mem_Ico] at hm
    exact ⟨N - 1 - m, by rw [Finset.mem_range]; omega, by omega⟩

/-- Core Riemann-sum limit used by both `eGinUE` and `eGinOE` overlap theorems:
`(√N)⁻¹ * (1 - τ²) * ∑_{m=1}^{N-1} ρ_m^{(eGinUE,c)}(z_N) → overlapSNHEdge τ θ η`. -/
private lemma tendsto_inv_sqrt_mul_sum_rhoEGinUE_snh {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η : ℝ) :
    Tendsto
      (fun N : ℕ =>
        (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
          ∑ m ∈ Finset.Ico 1 N, rhoEGinUE m τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (overlapSNHEdge τ θ η)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1sq
  have hD : 0 < snhNormFactor τ θ := snhNormFactor_pos hτ θ
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  obtain ⟨C, hCpos, hC⟩ := exists_snh_chernoff_tail_bound hτ0 hτ1 θ η
  set g : ℕ → ℝ → ℝ := fun N u =>
    if u ≤ ((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) then
      Real.pi * (1 - τ ^ 2) *
        rhoEGinUE (N - Nat.ceil (u * Real.sqrt (N : ℝ))) τ (snhEdgePoint N τ θ η)
    else 0
  set limFn : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) * TauCeti.Real.erfc
      (Real.sqrt (2 / (1 - τ ^ 2)) * η +
        u * Real.sqrt (1 - τ ^ 2) / (Real.sqrt 2 * snhNormFactor τ θ))
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable (g N) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro N
    have hceil_meas : Measurable (fun u : ℝ => Nat.ceil (u * Real.sqrt (N : ℝ))) :=
      (Monotone.measurable fun _ _ h => Nat.ceil_mono h).comp (measurable_id.mul_const _)
    have hrho_meas : Measurable (fun u : ℝ =>
        Real.pi * (1 - τ ^ 2) *
          rhoEGinUE (N - Nat.ceil (u * Real.sqrt (N : ℝ))) τ (snhEdgePoint N τ θ η)) :=
      (measurable_of_countable (fun k : ℕ =>
        Real.pi * (1 - τ ^ 2) * rhoEGinUE (N - k) τ (snhEdgePoint N τ θ η))).comp hceil_meas
    exact (hrho_meas.ite measurableSet_Iic measurable_const).aestronglyMeasurable
  have hbound_int : Integrable (fun u : ℝ => C * Real.exp (-u))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)).const_mul C
  have hdom : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖g N u‖ ≤ C * Real.exp (-u) := by
    intro N hN
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hsqN : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))
    rw [Real.norm_eq_abs]; dsimp [g]
    split_ifs with hle
    · have hnn : 0 ≤ Real.pi * (1 - τ ^ 2) *
          rhoEGinUE (N - Nat.ceil (u * Real.sqrt (N : ℝ))) τ (snhEdgePoint N τ θ η) := by
        rw [← sum_range_snhProbMass]
        exact Finset.sum_nonneg fun k _ => snhProbMass_nonneg hτ0 hτ1 _ k
      rw [abs_of_nonneg hnn]
      have hceil_leN : Nat.ceil (u * Real.sqrt (N : ℝ)) ≤ N :=
        le_trans (Nat.ceil_le.mpr ((le_div_iff₀ hsqN).mp hle)) (Nat.sub_le N 1)
      refine (hC N hN (N - Nat.ceil (u * Real.sqrt (N : ℝ)))).trans ?_
      have hexp_le : -(((N : ℝ) - ((N - Nat.ceil (u * Real.sqrt (N : ℝ)) : ℕ) : ℝ)) /
          Real.sqrt (N : ℝ)) ≤ -u := by
        rw [Nat.cast_sub hceil_leN, sub_sub_cancel, neg_le_neg_iff, le_div_iff₀ hsqN]
        exact Nat.le_ceil _
      gcongr
    · rw [abs_zero]; positivity
  have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun N : ℕ => g N u) atTop (𝓝 (limFn u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hinv_sq : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hL_top : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) atTop atTop := by
      have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) - (Real.sqrt (N : ℝ))⁻¹) atTop atTop :=
        Filter.Tendsto.atTop_add (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          hinv_sq.neg
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
      rw [Nat.cast_sub hN, Nat.cast_one]
      field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; rw [Real.sq_sqrt hN_pos.le]
    have hm_lim : Tendsto
        (fun N : ℕ => ((N : ℝ) - ((N - Nat.ceil (u * Real.sqrt (N : ℝ)) : ℕ) : ℝ)) /
          Real.sqrt (N : ℝ)) atTop (𝓝 u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hinv_sq) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1,
            hL_top.eventually (Filter.eventually_ge_atTop u)] with N hN hle
        have hsqN : 0 < Real.sqrt (N : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))
        have hceil_leN : Nat.ceil (u * Real.sqrt (N : ℝ)) ≤ N :=
          le_trans (Nat.ceil_le.mpr ((le_div_iff₀ hsqN).mp hle)) (Nat.sub_le N 1)
        rw [Nat.cast_sub hceil_leN, sub_sub_cancel, le_div_iff₀ hsqN]
        exact Nat.le_ceil _
      · filter_upwards [Filter.eventually_ge_atTop 1,
            hL_top.eventually (Filter.eventually_ge_atTop u)] with N hN hle
        have hsqN : 0 < Real.sqrt (N : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))
        have hceil_leN : Nat.ceil (u * Real.sqrt (N : ℝ)) ≤ N :=
          le_trans (Nat.ceil_le.mpr ((le_div_iff₀ hsqN).mp hle)) (Nat.sub_le N 1)
        rw [Nat.cast_sub hceil_leN, sub_sub_cancel, div_le_iff₀ hsqN]
        calc (Nat.ceil (u * Real.sqrt (N : ℝ)) : ℝ)
            ≤ u * Real.sqrt (N : ℝ) + 1 :=
              (Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hu) hsqN.le)).le
          _ = (u + (Real.sqrt (N : ℝ))⁻¹) * Real.sqrt (N : ℝ) := by field_simp [hsqN.ne']
    refine (tendsto_pi_mul_one_sub_sq_mul_rhoEGinUE_snh hτ0 hτ1 θ η hm_lim).congr' ?_
    filter_upwards [hL_top.eventually (Filter.eventually_ge_atTop u)] with N hle
    dsimp [g]; simp [hle]
  have hdct' : Tendsto (fun N : ℕ => ∫ u in Set.Ioi (0 : ℝ), g N u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), limFn u)) :=
    (tendsto_add_atTop_iff_nat 1).mp <|
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun u => C * Real.exp (-u))
        (fun N => hmeas (N + 1)) hbound_int (fun N => hdom (N + 1) (Nat.succ_pos N))
        (hpt.mono fun u hu => hu.comp (tendsto_add_atTop_nat 1))
  have hlim_val : Real.pi⁻¹ * ∫ u in Set.Ioi (0 : ℝ), limFn u = overlapSNHEdge τ θ η := by
    set c : ℝ := Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ
    set a : ℝ := Real.sqrt (2 / (1 - τ ^ 2)) * η
    have hc : 0 < c := div_pos hs1 hD
    have hchange :
        ∫ u in Set.Ioi (0 : ℝ), limFn u =
          c⁻¹ * ∫ v in Set.Ioi (0 : ℝ),
            (1 / 2 : ℝ) * TauCeti.Real.erfc (a + v / Real.sqrt 2) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hcomp := MeasureTheory.Measure.integral_comp_mul_left
        (fun v : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun v => (1 / 2 : ℝ) * TauCeti.Real.erfc (a + v / Real.sqrt 2)) v) c
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] at hcomp
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : 0 < u
      · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu
        have hcu' : c * u ∈ Set.Ioi (0 : ℝ) := mul_pos hc hu
        simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hcu', limFn, a, c]
        congr 3; ring
      · have hu' : u ∉ Set.Ioi (0 : ℝ) := hu
        have hcu' : c * u ∉ Set.Ioi (0 : ℝ) := fun h => hu (pos_of_mul_pos_right h hc.le)
        simp [Set.indicator_of_notMem hu', Set.indicator_of_notMem hcu']
    rw [hchange, integral_half_erfc_shift_Ioi a, overlapSNHEdge_def]
    have hc_inv : c⁻¹ = Real.sqrt ((1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) / (1 - τ ^ 2)) := by
      dsimp [c]
      rw [inv_div, ← snhNormFactor_sq τ θ, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hD.le]
    have ha_sq : a ^ 2 = 2 * η ^ 2 / (1 - τ ^ 2) := by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have ha_div : a / Real.sqrt 2 = η / Real.sqrt (1 - τ ^ 2) := by
      dsimp [a]; rw [Real.sqrt_div zero_le_two]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hs1.ne']
    rw [hc_inv, ha_sq, ha_div]; dsimp only [a]; ring
  rw [← hlim_val]
  refine (hdct'.const_mul Real.pi⁻¹).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [integral_snh_step_eq_sum τ θ η hN, ← Finset.mul_sum]; field_simp [hpi]

/-- Theorem 2.3(a) (Eq. 2.17): SNH edge limit of the `eGinUE` mean eigenvector self-overlap. -/
theorem thm_overlap_eGinUE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) :
    Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹ * overlapEGinUE N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (overlapSNHEdge τ θ η)) := by
  have hinv_sq : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hfirst : Tendsto
      (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹ * rhoEGinUE N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 0) := by
    simpa using hinv_sq.mul (prop_rho_eGinUE_SNH_edge hτ0 hτ1 θ η)
  have hsum : Tendsto
      (fun N : ℕ =>
        (Real.sqrt (N : ℝ))⁻¹ * rhoEGinUE N τ (snhEdgePoint N τ θ η) +
          (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
            ∑ m ∈ Finset.Ico 1 N, rhoEGinUE m τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (overlapSNHEdge τ θ η)) := by
    simpa only [zero_add] using hfirst.add (tendsto_inv_sqrt_mul_sum_rhoEGinUE_snh hτ0 hτ1 θ η)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [overlapEGinUE_eq_sum_rhoEGinUE hN]; ring

/-! ### Section 2: `eGinOE` Edge Limits, Literal Eq. (2.4) Limit, and Corollary 2.4 -/

/-- For `sin θ ≠ 0`, `|(snhEdgePoint N τ θ η).im| → +∞`. -/
private lemma tendsto_abs_snhEdgePoint_im_atTop {τ : ℝ} (hτ1 : τ < 1) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto (fun N : ℕ => |(snhEdgePoint N τ θ η).im|) atTop atTop := by
  set a : ℝ := (1 - τ) * Real.sin θ
  set b : ℝ := η * (1 + τ) * Real.sin θ / snhNormFactor τ θ
  have ha : 0 < |a| := abs_pos.mpr (mul_ne_zero (sub_pos.mpr hτ1).ne' hθ)
  have hlow : Tendsto (fun N : ℕ => |a| * Real.sqrt (N : ℝ) - |b|) atTop atTop :=
    Filter.Tendsto.atTop_add
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
      tendsto_const_nhds
  refine tendsto_atTop_mono (fun N => ?_) hlow
  rw [snhEdgePoint_im]
  have h1 : |a| * Real.sqrt (N : ℝ) = |Real.sqrt (N : ℝ) * a| := by
    rw [abs_mul (Real.sqrt (N : ℝ)) a, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  rw [h1]
  have htri := abs_sub_abs_le_abs_sub (Real.sqrt (N : ℝ) * a) (-b)
  rw [sub_neg_eq_add, abs_neg] at htri
  exact htri

/-- Exact identity for `prefactorRhoOE / prefactorUE` in terms of `y = √(2 / (1 - τ²)) |z.im|`. -/
private lemma prefactorRhoOE_div_prefactorUE_eq {τ : ℝ} (hτ : |τ| < 1) (z : ℂ) :
    prefactorRhoOE τ z / prefactorUE τ z =
      (1 - τ) * (Real.sqrt Real.pi * (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) *
        Real.exp ((Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) ^ 2) *
        TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|)) := by
  have h1p : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
  have h1m : 0 < 1 - τ := by linarith [(abs_lt.mp hτ).2]
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1sq
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [prefactorRhoOE_def, prefactorUE_def, ue_exponent_eq hτ z]
  have hy_sq : (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) ^ 2 = 2 * z.im ^ 2 / (1 - τ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
  have hexp :
      Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) /
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) =
        Real.exp (2 * z.im ^ 2 / (1 - τ ^ 2)) := by
    rw [← Real.exp_sub]; congr 1; field_simp [h1p.ne', h1m.ne', h1sq.ne']; ring
  rw [hy_sq, ← hexp, Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two]
  have hexp_ne : Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h1p.ne', h1m.ne', h1sq.ne', hs1.ne', hspi.ne', hs2.ne', Real.pi_pos.ne', hexp_ne]
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt h1sq.le]; ring

/-- Limit `prefactorRhoOE τ z_N / prefactorUE τ z_N → 1 - τ` whenever `sin θ ≠ 0`. -/
private lemma tendsto_prefactorRhoOE_div_prefactorUE {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto
      (fun N : ℕ =>
        prefactorRhoOE τ (snhEdgePoint N τ θ η) / prefactorUE τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (1 - τ)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hy_top : Tendsto
      (fun N : ℕ => Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) atTop atTop :=
    (tendsto_abs_snhEdgePoint_im_atTop hτ1 hθ η).const_mul_atTop
      (Real.sqrt_pos.mpr (by positivity))
  have hlim := (tendsto_mul_exp_sq_mul_erfc_atTop.comp hy_top).const_mul (1 - τ)
  rw [mul_one] at hlim
  exact hlim.congr fun N => (prefactorRhoOE_div_prefactorUE_eq hτ (snhEdgePoint N τ θ η)).symm

/-- Exact identity for `prefactorOverlapOE / prefactorUE` for `z.im ≠ 0`. -/
private lemma prefactorOverlapOE_div_prefactorUE_eq {τ : ℝ} (hτ : |τ| < 1) {z : ℂ}
    (hz : z.im ≠ 0) :
    prefactorOverlapOE τ z / prefactorUE τ z =
      (1 - τ) *
        (1 + (Real.sqrt Real.pi * (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) *
            Real.exp ((Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) ^ 2) *
            TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|)) /
          (2 * (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) ^ 2)) := by
  have h1p : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
  have h1m : 0 < 1 - τ := by linarith [(abs_lt.mp hτ).2]
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1sq
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hzim : 0 < |z.im| := abs_pos.mpr hz
  rw [prefactorOverlapOE_def, prefactorUE_def, ue_exponent_eq hτ z]
  have hy_sq : (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) ^ 2 = 2 * z.im ^ 2 / (1 - τ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
  have hexp_eq : -(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ) =
      -(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ)) := by ring
  have hsqrt_rat : Real.sqrt ((1 - τ) / (1 + τ)) * Real.sqrt (1 - τ ^ 2) = 1 - τ := by
    rw [← Real.sqrt_mul (by positivity),
      show (1 - τ) / (1 + τ) * (1 - τ ^ 2) = (1 - τ) ^ 2 by field_simp [h1p.ne']; ring,
      Real.sqrt_sq h1m.le]
  have hsqrt_mid : Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) =
      Real.sqrt Real.pi * Real.sqrt (1 - τ ^ 2) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
  rw [hy_sq, hexp_eq, hsqrt_mid, Real.sqrt_div zero_le_two]
  have hexp_ne : Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) ≠ 0 := (Real.exp_pos _).ne'
  have hlead :
      Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) *
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) /
        ((Real.pi * Real.sqrt (1 - τ ^ 2))⁻¹ *
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ)))) = 1 - τ := by
    rw [mul_div_mul_right _ _ hexp_ne]
    calc Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) / (Real.pi * Real.sqrt (1 - τ ^ 2))⁻¹
        = Real.sqrt ((1 - τ) / (1 + τ)) * Real.sqrt (1 - τ ^ 2) := by
          field_simp [Real.pi_pos.ne', hs1.ne']
      _ = 1 - τ := hsqrt_rat
  rw [mul_div_right_comm, hlead]
  congr 2
  have hzsq : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
  field_simp [hs1.ne', hs2.ne', hzim.ne', hz, h1sq.ne']
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt h1sq.le, ← hzsq]

/-- Limit `prefactorOverlapOE τ z_N / prefactorUE τ z_N → 1 - τ` whenever `sin θ ≠ 0`. -/
private lemma tendsto_prefactorOverlapOE_div_prefactorUE {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto
      (fun N : ℕ =>
        prefactorOverlapOE τ (snhEdgePoint N τ θ η) / prefactorUE τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (1 - τ)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hy_top : Tendsto
      (fun N : ℕ => Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) atTop atTop :=
    (tendsto_abs_snhEdgePoint_im_atTop hτ1 hθ η).const_mul_atTop
      (Real.sqrt_pos.mpr (by positivity))
  have hfrac : Tendsto
      (fun N : ℕ =>
        (Real.sqrt Real.pi * (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) *
            Real.exp ((Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) ^ 2) *
            TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|)) /
          (2 * (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) ^ 2))
      atTop (𝓝 0) :=
    (tendsto_mul_exp_sq_mul_erfc_atTop.comp hy_top).div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hy_top).const_mul_atTop zero_lt_two)
  have hlim : Tendsto
      (fun N : ℕ =>
        (1 - τ) *
          (1 + (Real.sqrt Real.pi * (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) *
              Real.exp ((Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) ^ 2) *
              TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|)) /
            (2 * (Real.sqrt (2 / (1 - τ ^ 2)) * |(snhEdgePoint N τ θ η).im|) ^ 2)))
      atTop (𝓝 (1 - τ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hfrac).const_mul (1 - τ)
  refine hlim.congr' ?_
  filter_upwards [(tendsto_abs_snhEdgePoint_im_atTop hτ1 hθ η).eventually
    (Filter.eventually_gt_atTop (0 : ℝ))] with N hpos
  exact (prefactorOverlapOE_div_prefactorUE_eq hτ (abs_pos.mp hpos)).symm

/-- Uniform bound `rhoEGinUE m τ z ≤ (π (1 - τ²))⁻¹` for all `m : ℕ`, `z : ℂ`. -/
private lemma rhoEGinUE_le_inv_pi_mul_one_sub_sq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (m : ℕ) (z : ℂ) :
    rhoEGinUE m τ z ≤ (Real.pi * (1 - τ ^ 2))⁻¹ := by
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hpi1 : 0 < Real.pi * (1 - τ ^ 2) := mul_pos Real.pi_pos h1sq
  have hle : Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ z ≤ 1 := by
    rw [← sum_range_snhProbMass]
    exact sum_le_hasSum (Finset.range m) (fun k _ => snhProbMass_nonneg hτ0 hτ1 z k)
      (hasSum_snhProbMass_one hτ0 hτ1 z)
  calc rhoEGinUE m τ z
      = (Real.pi * (1 - τ ^ 2))⁻¹ * (Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ z) := by
        field_simp [hpi1.ne']
    _ ≤ (Real.pi * (1 - τ ^ 2))⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpi1.le)
    _ = (Real.pi * (1 - τ ^ 2))⁻¹ := mul_one _

/-- Limit of `prefactorUE τ z_N * auxPN (N - 2) τ z_N → (1 - τ)⁻¹ * rhoSNHEdge τ η`. -/
private lemma tendsto_prefactorUE_mul_auxPN {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) :
    Tendsto (fun N : ℕ => prefactorUE τ (snhEdgePoint N τ θ η) *
        auxPN (N - 2) τ (snhEdgePoint N τ θ η))
      atTop (𝓝 ((1 - τ)⁻¹ * rhoSNHEdge τ η)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hpi1 : 0 < Real.pi * (1 - τ ^ 2) := mul_pos Real.pi_pos h1sq
  set f : ℕ → ℕ → ℝ := fun N j =>
    if j < N - 1 then τ ^ j * rhoEGinUE (N - 1 - j) τ (snhEdgePoint N τ θ η) else 0
  have htsum_eq : ∀ N : ℕ, 2 ≤ N →
      prefactorUE τ (snhEdgePoint N τ θ η) * auxPN (N - 2) τ (snhEdgePoint N τ θ η) =
        ∑' j : ℕ, f N j := by
    intro N hN
    rw [auxPN_eq_geometric_sum_sumUE, Finset.mul_sum]
    have hfin :
        ∑ m ∈ Finset.Ico 1 (N - 2 + 2),
            prefactorUE τ (snhEdgePoint N τ θ η) *
              (τ ^ (N - 2 + 1 - m) * sumUE m (snhEdgePoint N τ θ η) τ) =
          ∑ j ∈ Finset.range (N - 1),
            τ ^ j * rhoEGinUE (N - 1 - j) τ (snhEdgePoint N τ θ η) := by
      refine Finset.sum_bij (fun m _ => N - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨N - 1 - j, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm
        rw [show N - 2 + 1 - m = N - 1 - m by omega,
          show N - 1 - (N - 1 - m) = m by omega, rhoEGinUE_def]; ring
    rw [hfin, tsum_eq_sum (s := Finset.range (N - 1)) (fun j hj => by
      dsimp [f]; rw [Finset.mem_range] at hj; simp [hj])]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp [f]; rw [Finset.mem_range] at hj; simp [hj]
  have hpt : ∀ j : ℕ, Tendsto (fun N : ℕ => f N j) atTop (𝓝 (τ ^ j * rhoSNHEdge τ η)) := by
    intro j
    have hm : Tendsto (fun N : ℕ => ((N : ℝ) - ((N - 1 - j : ℕ) : ℝ)) / Real.sqrt (N : ℝ))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ((j + 1 : ℕ) : ℝ) * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul ((j + 1 : ℕ) : ℝ)
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with N hN
      rw [show N - 1 - j = N - (j + 1) by omega, Nat.cast_sub hN, sub_sub_cancel, div_eq_mul_inv]
    have hclt := (tendsto_pi_mul_one_sub_sq_mul_rhoEGinUE_snh hτ0 hτ1 θ η hm).const_mul
      (Real.pi * (1 - τ ^ 2))⁻¹
    have hval : (Real.pi * (1 - τ ^ 2))⁻¹ *
        ((1 / 2 : ℝ) * TauCeti.Real.erfc
          (Real.sqrt (2 / (1 - τ ^ 2)) * η +
            0 * Real.sqrt (1 - τ ^ 2) / (Real.sqrt 2 * snhNormFactor τ θ))) =
        rhoSNHEdge τ η := by
      rw [rhoSNHEdge_def]; simp only [zero_mul, zero_div, add_zero]; field_simp [hpi1.ne']
    rw [hval] at hclt
    have hrho : Tendsto (fun N : ℕ => rhoEGinUE (N - 1 - j) τ (snhEdgePoint N τ θ η))
        atTop (𝓝 (rhoSNHEdge τ η)) := hclt.congr fun N => by field_simp [hpi1.ne']
    refine (hrho.const_mul (τ ^ j)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + 2)] with N hN
    dsimp [f]; simp only [show j < N - 1 by omega, ↓reduceIte]
  have hdom : ∀ N j : ℕ, ‖f N j‖ ≤ (Real.pi * (1 - τ ^ 2))⁻¹ * τ ^ j := by
    intro N j
    rw [Real.norm_eq_abs]; dsimp [f]
    split_ifs
    · have hnn : 0 ≤ τ ^ j * rhoEGinUE (N - 1 - j) τ (snhEdgePoint N τ θ η) := by
        rw [rhoEGinUE_def]
        exact mul_nonneg (pow_nonneg hτ0 j)
          (mul_nonneg (prefactorUE_pos hτ _).le (sumUE_nonneg _ _ _))
      rw [abs_of_nonneg hnn, mul_comm]
      exact mul_le_mul_of_nonneg_right (rhoEGinUE_le_inv_pi_mul_one_sub_sq hτ0 hτ1 _ _)
        (pow_nonneg hτ0 j)
    · rw [abs_zero]; positivity
  have htsum_lim := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hτ0 hτ1).mul_left (Real.pi * (1 - τ ^ 2))⁻¹)
    hpt (Filter.Eventually.of_forall hdom)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hτ0 hτ1] at htsum_lim
  refine htsum_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact (htsum_eq N hN).symm

/-- Proposition 2.2(b) (Eq. 2.15): SNH edge limit of the `eGinOE` complex eigenvalue density
(for any boundary angle with `sin θ ≠ 0`, avoiding the real-axis depletion regime). -/
theorem prop_rho_eGinOE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto (fun N : ℕ => rhoEGinOE N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (rhoSNHEdge τ η)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1m : 1 - τ ≠ 0 := (sub_pos.mpr hτ1).ne'
  have hprod := (tendsto_prefactorRhoOE_div_prefactorUE hτ0 hτ1 hθ η).mul
    (tendsto_prefactorUE_mul_auxPN hτ0 hτ1 θ η)
  rw [show (1 - τ) * ((1 - τ)⁻¹ * rhoSNHEdge τ η) = rhoSNHEdge τ η by field_simp [h1m]] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [rhoEGinOE_of_two_le hN]
  field_simp [(prefactorUE_pos hτ (snhEdgePoint N τ θ η)).ne']

/-- Companion to `README.md#formalization-notes`: when `sin θ < 0`, the literal signed formula of
Eq. (2.4) converges
to `-rhoSNHEdge τ η < 0` rather than `+rhoSNHEdge τ η`. -/
theorem prop_rho_eGinOELiteral_SNH_edge_of_sin_neg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {θ : ℝ} (hθ : Real.sin θ < 0) (η : ℝ) :
    Tendsto (fun N : ℕ => rhoEGinOELiteral N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (-rhoSNHEdge τ η)) := by
  have hneg_im : Tendsto (fun N : ℕ => (snhEdgePoint N τ θ η).im) atTop atBot := by
    have hcoeff : (1 - τ) * Real.sin θ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hτ1) hθ
    have hmul : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ)) atTop atBot :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const_of_neg hcoeff
    exact (Filter.Tendsto.atBot_add hmul
      (tendsto_const_nhds (x := η * (1 + τ) * Real.sin θ / snhNormFactor τ θ))).congr fun N =>
      (snhEdgePoint_im N τ θ η).symm
  refine (prop_rho_eGinOE_SNH_edge hτ0 hτ1 hθ.ne η).neg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2,
      hneg_im.eventually (Filter.eventually_le_atBot (-1 : ℝ))] with N hN him_le
  have him : (snhEdgePoint N τ θ η).im < 0 := by linarith
  rw [rhoEGinOELiteral_def, rhoEGinOE_of_two_le hN, prefactorRhoOE_def]
  simp only [hN, ↓reduceIte, abs_of_neg him]; ring

/-- Double-sum swap for `∑_{m=0}^{N-3} prefactorUE * auxPN m` in `eGinOE`. -/
private lemma sum_prefactorUE_mul_auxPN_swap {N : ℕ} (hN : 4 ≤ N) (τ : ℝ) (z : ℂ) :
    ∑ m ∈ Finset.range (N - 2), prefactorUE τ z * auxPN m τ z =
      ∑ j ∈ Finset.range (N - 2), τ ^ j * ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ z := by
  have hinner : ∀ m : ℕ,
      prefactorUE τ z * auxPN m τ z =
        ∑ j ∈ Finset.range (m + 1), τ ^ j * rhoEGinUE (m + 1 - j) τ z := by
    intro m
    rw [auxPN_eq_geometric_sum_sumUE, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => m + 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨m + 1 - j, by rw [Finset.mem_Ico]; omega, by omega⟩
    · intro r hr; rw [Finset.mem_Ico] at hr
      rw [show m + 1 - (m + 1 - r) = r by omega, rhoEGinUE_def]; ring
  simp_rw [hinner]
  calc
    ∑ m ∈ Finset.range (N - 2), ∑ j ∈ Finset.range (m + 1), τ ^ j * rhoEGinUE (m + 1 - j) τ z
        = ∑ m ∈ Finset.range (N - 2), ∑ j ∈ Finset.range (N - 2),
            if j ≤ m then τ ^ j * rhoEGinUE (m + 1 - j) τ z else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = ∑ j ∈ Finset.range (N - 2), ∑ m ∈ Finset.range (N - 2),
          if j ≤ m then τ ^ j * rhoEGinUE (m + 1 - j) τ z else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (N - 2), τ ^ j * ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ z := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj; rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun m _ => m + 1 - j) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
            rw [Finset.mem_Ico]; omega
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂; omega
          · intro r hr; rw [Finset.mem_Ico] at hr
            exact ⟨r + j - 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩

/-- Theorem 2.3(b) (Eq. 2.18): SNH edge limit of the `eGinOE` mean eigenvector self-overlap. -/
theorem thm_overlap_eGinOE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹ * overlapEGinOE N τ (snhEdgePoint N τ θ η))
      atTop (𝓝 (overlapSNHEdge τ θ η)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have h1m : 1 - τ ≠ 0 := (sub_pos.mpr hτ1).ne'
  have hinv_sq : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum_ue := tendsto_inv_sqrt_mul_sum_rhoEGinUE_snh hτ0 hτ1 θ η
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hsum_ue).subset_closedBall 0
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hsum_ue_le : ∀ N : ℕ,
      (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
        ∑ r ∈ Finset.Ico 1 N, rhoEGinUE r τ (snhEdgePoint N τ θ η) ≤ M₀ := by
    intro N
    have hmem : (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
        ∑ r ∈ Finset.Ico 1 N, rhoEGinUE r τ (snhEdgePoint N τ θ η) ∈
        Metric.closedBall (0 : ℝ) M := hM ⟨N, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact le_trans (le_trans (le_abs_self _) hmem) (le_max_left M 0)
  set F : ℕ → ℕ → ℝ := fun N j =>
    if j < N - 2 then
      τ ^ j * ((Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
        ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η))
    else 0
  have hdom : ∀ N j : ℕ, ‖F N j‖ ≤ M₀ * τ ^ j := by
    intro N j
    rw [Real.norm_eq_abs]; dsimp [F]
    split_ifs
    · have hrho_nn : ∀ r : ℕ, 0 ≤ rhoEGinUE r τ (snhEdgePoint N τ θ η) := fun r => by
        rw [rhoEGinUE_def]; exact mul_nonneg (prefactorUE_pos hτ _).le (sumUE_nonneg _ _ _)
      have hle_sum :
          ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η) ≤
            ∑ r ∈ Finset.Ico 1 N, rhoEGinUE r τ (snhEdgePoint N τ θ η) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun r _ _ => hrho_nn r
      have hnn : 0 ≤ τ ^ j * ((Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
          ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η)) :=
        mul_nonneg (pow_nonneg hτ0 j)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hrho_nn r))
      rw [abs_of_nonneg hnn, mul_comm M₀]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hle_sum (by positivity)) (hsum_ue_le N))
        (pow_nonneg hτ0 j)
    · rw [abs_zero]; positivity
  have hpt : ∀ j : ℕ, Tendsto (fun N : ℕ => F N j) atTop (𝓝 (τ ^ j * overlapSNHEdge τ θ η)) := by
    intro j
    have hdiff : Tendsto
        (fun N : ℕ =>
          (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
            ∑ r ∈ Finset.Ico 1 N, rhoEGinUE r τ (snhEdgePoint N τ θ η) -
          (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
            ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using hinv_sq.const_mul (((j + 1 : ℕ) : ℝ) * Real.pi⁻¹))
      filter_upwards [Filter.eventually_ge_atTop (j + 2)] with N hN
      have hsub_eq :
          ∑ r ∈ Finset.Ico 1 N, rhoEGinUE r τ (snhEdgePoint N τ θ η) -
            ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η) =
          ∑ r ∈ Finset.Ico (N - 1 - j) N, rhoEGinUE r τ (snhEdgePoint N τ θ η) := by
        linarith [Finset.sum_Ico_consecutive (f := fun r => rhoEGinUE r τ (snhEdgePoint N τ θ η))
          (show 1 ≤ N - 1 - j by omega) (show N - 1 - j ≤ N by omega)]
      rw [← mul_sub, hsub_eq]
      have hnn : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
          ∑ r ∈ Finset.Ico (N - 1 - j) N, rhoEGinUE r τ (snhEdgePoint N τ θ η) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => by
          rw [rhoEGinUE_def]; exact mul_nonneg (prefactorUE_pos hτ _).le (sumUE_nonneg _ _ _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hsum_le :
          ∑ r ∈ Finset.Ico (N - 1 - j) N, rhoEGinUE r τ (snhEdgePoint N τ θ η) ≤
            ((j + 1 : ℕ) : ℝ) * (Real.pi * (1 - τ ^ 2))⁻¹ := by
        calc _ ≤ ∑ _r ∈ Finset.Ico (N - 1 - j) N, (Real.pi * (1 - τ ^ 2))⁻¹ :=
              Finset.sum_le_sum fun r _ => rhoEGinUE_le_inv_pi_mul_one_sub_sq hτ0 hτ1 r _
          _ = ((Finset.Ico (N - 1 - j) N).card : ℝ) * (Real.pi * (1 - τ ^ 2))⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((j + 1 : ℕ) : ℝ) * (Real.pi * (1 - τ ^ 2))⁻¹ := by
              rw [Nat.card_Ico]; congr 2; omega
      calc (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
              ∑ r ∈ Finset.Ico (N - 1 - j) N, rhoEGinUE r τ (snhEdgePoint N τ θ η)
          ≤ (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
              (((j + 1 : ℕ) : ℝ) * (Real.pi * (1 - τ ^ 2))⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((j : ℝ) + 1) * Real.pi⁻¹ * (Real.sqrt (N : ℝ))⁻¹ := by
            push_cast; field_simp [h1sq.ne', Real.pi_pos.ne']
    have hlim_j : Tendsto
        (fun N : ℕ =>
          (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
            ∑ r ∈ Finset.Ico 1 (N - 1 - j), rhoEGinUE r τ (snhEdgePoint N τ θ η))
        atTop (𝓝 (overlapSNHEdge τ θ η)) := by
      simpa only [sub_zero, sub_sub_cancel] using hsum_ue.sub hdiff
    refine (hlim_j.const_mul (τ ^ j)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + 3)] with N hN
    dsimp [F]; simp only [show j < N - 2 by omega, ↓reduceIte]
  have htsum_lim := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hτ0 hτ1).mul_left M₀) hpt (Filter.Eventually.of_forall hdom)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hτ0 hτ1] at htsum_lim
  have hfirst : Tendsto
      (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹ *
        (prefactorUE τ (snhEdgePoint N τ θ η) * auxPN (N - 2) τ (snhEdgePoint N τ θ η)))
      atTop (𝓝 0) := by
    simpa using hinv_sq.mul (tendsto_prefactorUE_mul_auxPN hτ0 hτ1 θ η)
  have hinner : Tendsto
      (fun N : ℕ =>
        (Real.sqrt (N : ℝ))⁻¹ *
            (prefactorUE τ (snhEdgePoint N τ θ η) * auxPN (N - 2) τ (snhEdgePoint N τ θ η)) +
          ∑' j : ℕ, F N j)
      atTop (𝓝 ((1 - τ)⁻¹ * overlapSNHEdge τ θ η)) := by
    simpa only [zero_add] using hfirst.add htsum_lim
  have hprod := (tendsto_prefactorOverlapOE_div_prefactorUE hτ0 hτ1 hθ η).mul hinner
  rw [show (1 - τ) * ((1 - τ)⁻¹ * overlapSNHEdge τ θ η) = overlapSNHEdge τ θ η by
    field_simp [h1m]] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  rw [overlapEGinOE_eq_sum_auxPN hN]
  have htsum_F :
      ∑' j : ℕ, F N j =
        (Real.sqrt (N : ℝ))⁻¹ * (1 - τ ^ 2) *
          ∑ m ∈ Finset.range (N - 2),
            prefactorUE τ (snhEdgePoint N τ θ η) * auxPN m τ (snhEdgePoint N τ θ η) := by
    rw [tsum_eq_sum (s := Finset.range (N - 2)) (fun j hj => by
      dsimp [F]; rw [Finset.mem_range] at hj; simp [hj]),
      sum_prefactorUE_mul_auxPN_swap hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp [F]; rw [Finset.mem_range] at hj; simp only [hj, ↓reduceIte]; ring
  rw [htsum_F, ← Finset.mul_sum]
  field_simp [(prefactorUE_pos hτ (snhEdgePoint N τ θ η)).ne']

/-- Corollary 2.4 (`eGinUE`, Eq. 2.19): SNH edge limit of the mean weighted conditional
self-overlap in `eGinUE`. -/
theorem cor_weightedCondOverlap_eGinUE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) :
    Tendsto
      (fun N : ℕ =>
        (2 * Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))))⁻¹ *
          ((Real.sqrt (N : ℝ))⁻¹ * condOverlapEGinUE N τ (snhEdgePoint N τ θ η)))
      atTop (𝓝 (weightedCondOverlapSNHEdge (η / Real.sqrt (1 - τ ^ 2)))) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have hmul := ((thm_overlap_eGinUE_SNH_edge hτ0 hτ1 θ η).div
    (prop_rho_eGinUE_SNH_edge hτ0 hτ1 θ η) (rhoSNHEdge_pos hτ η).ne').const_mul
    (2 * Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))))⁻¹
  rw [weightedCondOverlapSNHEdge_eq_ratio hτ] at hmul
  exact hmul.congr fun N => by rw [Pi.div_apply, condOverlapEGinUE_def]; ring

/-- Corollary 2.4 (`eGinOE`, Eq. 2.19): SNH edge limit of the mean weighted conditional
self-overlap in `eGinOE`. -/
theorem cor_weightedCondOverlap_eGinOE_SNH_edge {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (η : ℝ) :
    Tendsto
      (fun N : ℕ =>
        (2 * Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))))⁻¹ *
          ((Real.sqrt (N : ℝ))⁻¹ * condOverlapEGinOE N τ (snhEdgePoint N τ θ η)))
      atTop (𝓝 (weightedCondOverlapSNHEdge (η / Real.sqrt (1 - τ ^ 2)))) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have hmul := ((thm_overlap_eGinOE_SNH_edge hτ0 hτ1 hθ η).div
    (prop_rho_eGinOE_SNH_edge hτ0 hτ1 hθ η) (rhoSNHEdge_pos hτ η).ne').const_mul
    (2 * Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))))⁻¹
  rw [weightedCondOverlapSNHEdge_eq_ratio hτ] at hmul
  exact hmul.congr fun N => by rw [Pi.div_apply, condOverlapEGinOE_def]; ring

end Papers.arxiv_2405_02103
