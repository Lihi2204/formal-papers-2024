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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Papers.arxiv_2405_02103.AiryIdentities
import Papers.arxiv_2405_02103.ComplexHermiteEdge
import Papers.arxiv_2405_02103.WeakNonHermiticityMoments
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Weak Non-Hermiticity (WNH) Edge Scaling Limits for `eGinUE` and `eGinOE`

This module proves the weak non-Hermiticity edge scaling limits of Crumpton & Würfel
(`arXiv:2405.02103v2`, Section 2.2.2 and Section 4), all under standard Lean axioms:

- Eq. (2.22) (`tendsto_rho_eGinUE_WNH_edge`): WNH edge complex eigenvalue density for `eGinUE`;
- Proposition 2.6 / Eq. (2.24) (`prop_rho_eGinOE_WNH_edge`): WNH edge complex eigenvalue density
  for `eGinOE`;
- Remark 2.7 (`rem_condOverlap_eGinUE_WNH_edge_tendsto_one`): convergence of the `eGinUE` mean
  conditional self-overlap to `1`;
- Theorem 2.8 / Eq. (2.26) (`thm_shiftedCondOverlap_eGinUE_WNH_edge`): WNH edge shifted mean
  conditional self-overlap for `eGinUE`;
- Theorem 2.9 / Eq. (2.27) (`thm_condOverlap_eGinOE_WNH_edge`): WNH edge mean conditional
  self-overlap for `eGinOE`;
- Remark 2.10 (`rem_WNH_nonuniversality_condOverlap`): WNH non-universality of the limiting mean
  conditional self-overlap between `eGinUE` and `eGinOE`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Filter MeasureTheory Real Set Topology

/-! ### Section 1: Algebraic Summation Identities and Prefactor Limits -/

private lemma wnhTau_bounds {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (hNκ : κ < (N : ℝ)) :
    0 < wnhTau N κ ∧ wnhTau N κ < 1 ∧ |wnhTau N κ| < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hNκ
  have h0 : 0 < wnhTau N κ := by rw [wnhTau_def]; linarith [(div_lt_one hNpos).mpr hNκ]
  have h1 : wnhTau N κ < 1 := by rw [wnhTau_def]; linarith [div_pos hκ hNpos]
  exact ⟨h0, h1, abs_lt.mpr ⟨by linarith, h1⟩⟩

private lemma nat_gt_of_ceil_add_one {r : ℝ} {N : ℕ} (h : Nat.ceil r + 1 ≤ N) : r < (N : ℝ) :=
  lt_of_le_of_lt (Nat.le_ceil r) (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) h)

private lemma sum_Ico_sum_range_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.range m, f k =
      ∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      have hIco : Finset.Ico 1 (N + 2) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (f := fun k => ((N + 1 - k : ℕ) : ℝ) * f k),
        Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < N + 1 := Finset.mem_range.mp hk
      rw [show N + 1 - k = (N - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_Ico_geom_sum_range_eq (N : ℕ) (τ : ℝ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico 1 N, τ ^ (N - 1 - m) * ∑ k ∈ Finset.range m, f k =
      ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (N - 1 - k), τ ^ j) * f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      have hIco : Finset.Ico 1 (N + 2) = insert (N + 1) (Finset.Ico 1 (N + 1)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.sub_self, pow_zero, one_mul]
      have hshift :
          ∑ m ∈ Finset.Ico 1 (N + 1), τ ^ (N + 1 - m) * ∑ k ∈ Finset.range m, f k =
            τ * ∑ m ∈ Finset.Ico 1 (N + 1), τ ^ (N - m) * ∑ k ∈ Finset.range m, f k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : m ≤ N := by have := (Finset.mem_Ico.mp hm).2; omega
        rw [show N + 1 - m = (N - m) + 1 by omega, pow_succ']; ring
      rw [hshift, ih, Finset.mul_sum,
        Finset.sum_range_succ (f := fun k => (∑ j ∈ Finset.range (N + 1 - k), τ ^ j) * f k),
        Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < N + 1 := Finset.mem_range.mp hk
      rw [show N + 1 - k = (N - k) + 1 by omega, Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ']
      rw [← Finset.mul_sum]; ring

private lemma one_sub_mul_le_one_sub_pow {a : ℝ} (ha1 : a ≤ 1) (j : ℕ) :
    1 - (j : ℝ) * a ≤ (1 - a) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]; push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - a)
    nlinarith only [h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg a)]

private lemma tendsto_N_mul_one_sub_wnhTau_sq {κ : ℝ} :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - wnhTau N κ ^ 2)) atTop (𝓝 (2 * κ)) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => 2 * κ - κ ^ 2 * (N : ℝ)⁻¹) atTop (𝓝 (2 * κ)) := by
    simpa using (tendsto_const_nhds (x := 2 * κ)).sub (hinv.const_mul (κ ^ 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [wnhTau_def]; field_simp [hNpos.ne']; ring

private lemma inv_N_mul_prefactorUE_auxPN_eq {N : ℕ} (hN2 : 2 ≤ N) (κ x y : ℝ) :
    (N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
        auxPN (N - 2) (wnhTau N κ) (wnhEdgePoint N x y) =
      (N : ℝ) ^ (-(1 / 3 : ℝ)) *
        ∑ k ∈ Finset.range N,
          ((∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j) / (N : ℝ) ^ ((1 : ℝ) / 3)) *
            wnhTerm N κ x y k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ := wnhTau N κ; set z := wnhEdgePoint N x y; set a := (N : ℝ) ^ ((1 : ℝ) / 3)
  rw [auxPN_eq_geometric_sum_sumUE (N - 2) τ z, show N - 2 + 2 = N by omega,
    show N - 2 + 1 = N - 1 by omega]
  simp_rw [sumUE_def]
  rw [sum_Ico_geom_sum_range_eq N τ (fun k => ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wnhTerm_def]
  have hpow : (N : ℝ) ^ (-(1 / 3 : ℝ)) * a⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) = (N : ℝ)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num; exact Real.rpow_neg_one (N : ℝ)
  calc
    (N : ℝ)⁻¹ * prefactorUE τ z *
        ((∑ j ∈ Finset.range (N - 1 - k), τ ^ j) *
          (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)))
        = ((N : ℝ) ^ (-(1 / 3 : ℝ)) * a⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ))) * prefactorUE τ z *
          ((∑ j ∈ Finset.range (N - 1 - k), τ ^ j) *
            (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))) := by rw [hpow]
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) *
          ((∑ j ∈ Finset.range (N - 1 - k), τ ^ j) / a *
            ((N : ℝ) ^ (-(1 / 3 : ℝ)) * prefactorUE τ z *
              (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)))) := by
      rw [div_eq_mul_inv]; ring

private lemma tendsto_inv_N_mul_prefactorUE_auxPN {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Tendsto
      (fun N : ℕ =>
        (N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
          auxPN (N - 2) (wnhTau N κ) (wnhEdgePoint N x y))
      atTop
      (𝓝 ((Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
        ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2)) := by
  obtain ⟨C₂, _, N₂, hM₂⟩ := exists_wnh_moment2_le hκ x y
  have hdiff :
      Tendsto
        (fun N : ℕ =>
          wnhMoment 1 N κ x y -
            (N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
              auxPN (N - 2) (wnhTau N κ) (wnhEdgePoint N x y))
        atTop (𝓝 0) := by
    have hub : Tendsto (fun N : ℕ => κ * C₂ * (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      have h23 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
      have h23m : Tendsto (fun N : ℕ => κ * C₂ * ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) atTop (𝓝 0) := by
        simpa using h23.const_mul (κ * C₂)
      refine h23m.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      rw [Real.rpow_neg (Nat.cast_nonneg N)]
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil κ + 1))] with N hN
      have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
      have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
      have ⟨hτ0, hτ1, _⟩ := wnhTau_bounds hκ hNκ
      rw [inv_N_mul_prefactorUE_auxPN_eq hN2 κ x y, wnhMoment_def]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
      simp only [pow_one, ← sub_mul, ← sub_div]
      refine mul_nonneg (div_nonneg ?_ (by positivity)) (wnhTerm_nonneg N hκ x y k hNκ)
      have hle : ∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j ≤ ((N - 1 - k : ℕ) : ℝ) :=
        (Finset.sum_le_sum fun j _ => pow_le_one₀ hτ0.le hτ1.le).trans (by simp)
      linarith
    · filter_upwards [eventually_ge_atTop (max N₂ (max 2 (Nat.ceil κ + 1)))] with N hN
      have hNN₂ : N₂ ≤ N := (le_max_left _ _).trans hN
      have hN2 : 2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
      have hNκ : κ < (N : ℝ) :=
        nat_gt_of_ceil_add_one ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set a := (N : ℝ) ^ ((1 : ℝ) / 3)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hNpos _
      rw [inv_N_mul_prefactorUE_auxPN_eq hN2 κ x y, wnhMoment_def]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm_le :
          ∑ k ∈ Finset.range N,
              ((((N - 1 - k : ℕ) : ℝ) / a) ^ 1 * wnhTerm N κ x y k -
                ((∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j) / a) * wnhTerm N κ x y k) ≤
            (κ * (N : ℝ) ^ (-(2 / 3 : ℝ))) *
              ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) / a) ^ 2 * wnhTerm N κ x y k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [pow_one, ← sub_mul, ← sub_div]
        have hgeom_lb :
            ((N - 1 - k : ℕ) : ℝ) - ((N - 1 - k : ℕ) : ℝ) ^ 2 * (κ / (N : ℝ)) ≤
              ∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j := by
          have h1 :
              ∑ _j ∈ Finset.range (N - 1 - k), (1 - ((N - 1 - k : ℕ) : ℝ) * (κ / (N : ℝ))) ≤
                ∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hbern := one_sub_mul_le_one_sub_pow ((div_lt_one hNpos).mpr hNκ).le j
            rw [← wnhTau_def N κ] at hbern
            have hj_le : (j : ℝ) * (κ / (N : ℝ)) ≤ ((N - 1 - k : ℕ) : ℝ) * (κ / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)
                (div_nonneg hκ.le hNpos.le)
            linarith
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
          linarith
        have hcoef :
            (((N - 1 - k : ℕ) : ℝ) - ∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j) / a ≤
              κ * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (((N - 1 - k : ℕ) : ℝ) / a) ^ 2 := by
          have h1 := div_le_div_of_nonneg_right (by linarith :
            ((N - 1 - k : ℕ) : ℝ) - ∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j ≤
              ((N - 1 - k : ℕ) : ℝ) ^ 2 * (κ / (N : ℝ))) ha_pos.le
          have hpow : (N : ℝ)⁻¹ * a⁻¹ = (N : ℝ) ^ (-(2 / 3 : ℝ)) * (a ^ 2)⁻¹ := by
            dsimp only [a]
            rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_neg hNpos.le,
              ← Real.rpow_add hNpos, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 2,
              ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
            norm_num
          have h2 : (((N - 1 - k : ℕ) : ℝ) ^ 2 * (κ / (N : ℝ))) / a =
              κ * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (((N - 1 - k : ℕ) : ℝ) / a) ^ 2 := by
            calc
              (((N - 1 - k : ℕ) : ℝ) ^ 2 * (κ / (N : ℝ))) / a
                  = κ * ((N - 1 - k : ℕ) : ℝ) ^ 2 * ((N : ℝ)⁻¹ * a⁻¹) := by ring
              _ = κ * ((N - 1 - k : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * (a ^ 2)⁻¹) := by
                rw [hpow]
              _ = κ * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (((N - 1 - k : ℕ) : ℝ) / a) ^ 2 := by
                rw [div_pow]; ring
          linarith
        have := mul_le_mul_of_nonneg_right hcoef (wnhTerm_nonneg N hκ x y k hNκ)
        linarith
      calc
        (N : ℝ) ^ (-(1 / 3 : ℝ)) *
            ∑ k ∈ Finset.range N,
              ((((N - 1 - k : ℕ) : ℝ) / a) ^ 1 * wnhTerm N κ x y k -
                ((∑ j ∈ Finset.range (N - 1 - k), wnhTau N κ ^ j) / a) * wnhTerm N κ x y k)
            ≤ κ * (N : ℝ) ^ (-(2 / 3 : ℝ)) * wnhMoment 2 N κ x y := by
          have := mul_le_mul_of_nonneg_left hterm_le
            (by positivity : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)))
          rw [wnhMoment_def]; linarith
        _ ≤ κ * C₂ * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (hM₂ N hNN₂)
            (by positivity : 0 ≤ κ * (N : ℝ) ^ (-(2 / 3 : ℝ)))
          linarith
  have hcomb := (tendsto_wnh_moment1 hκ x y).sub hdiff
  rw [sub_zero] at hcomb
  exact hcomb.congr fun N => by ring

private lemma tendsto_N_mul_prefactorRhoOE_div_prefactorUE {κ : ℝ} (hκ : 0 < κ) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ =>
        (N : ℝ) *
          (prefactorRhoOE (wnhTau N κ) (wnhEdgePoint N x y) /
            prefactorUE (wnhTau N κ) (wnhEdgePoint N x y)))
      atTop
      (𝓝 (Real.sqrt (Real.pi * κ) * y * Real.exp (y ^ 2 / κ) *
        TauCeti.Real.erfc (y / Real.sqrt κ))) := by
  have h1τ2_lim : Tendsto (fun N : ℕ => (N : ℝ) * (1 - wnhTau N κ ^ 2)) atTop (𝓝 (2 * κ)) :=
    tendsto_N_mul_one_sub_wnhTau_sq
  have h1pτ_lim : Tendsto (fun N : ℕ => 1 + wnhTau N κ) atTop (𝓝 2) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.const_mul κ)
    rw [mul_zero, sub_zero] at h
    exact h.congr fun N => by rw [wnhTau_def, div_eq_mul_inv]; ring
  have hlim1 :
      Tendsto
        (fun N : ℕ =>
          Real.sqrt (2 * Real.pi) * y * Real.sqrt ((N : ℝ) * (1 - wnhTau N κ ^ 2)) /
            (1 + wnhTau N κ))
        atTop (𝓝 (Real.sqrt (Real.pi * κ) * y)) := by
    have hq := ((h1τ2_lim.sqrt).const_mul (Real.sqrt (2 * Real.pi) * y)).div h1pτ_lim (by norm_num)
    have hprod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * κ) = 2 * Real.sqrt (Real.pi * κ) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (2 * κ) = 2 ^ 2 * (Real.pi * κ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hval : Real.sqrt (2 * Real.pi) * y * Real.sqrt (2 * κ) / 2 =
        Real.sqrt (Real.pi * κ) * y := by
      calc
        Real.sqrt (2 * Real.pi) * y * Real.sqrt (2 * κ) / 2
            = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * κ)) * y / 2 := by ring
        _ = (2 * Real.sqrt (Real.pi * κ)) * y / 2 := by rw [hprod]
        _ = Real.sqrt (Real.pi * κ) * y := by ring
    rwa [hval] at hq
  have hlim2 :
      Tendsto (fun N : ℕ => Real.exp (2 * y ^ 2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2))))
        atTop (𝓝 (Real.exp (y ^ 2 / κ))) := by
    have harg := (tendsto_const_nhds (x := 2 * y ^ 2)).div h1τ2_lim (by positivity)
    rw [show 2 * y ^ 2 / (2 * κ) = y ^ 2 / κ by field_simp [hκ.ne']] at harg
    exact (Real.continuous_exp.tendsto _).comp harg
  have hlim3 :
      Tendsto
        (fun N : ℕ => TauCeti.Real.erfc (y * Real.sqrt (2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2)))))
        atTop (𝓝 (TauCeti.Real.erfc (y / Real.sqrt κ))) := by
    have harg :=
      (((tendsto_const_nhds (x := (2 : ℝ))).div h1τ2_lim (by positivity)).sqrt).const_mul y
    rw [show y * Real.sqrt (2 / (2 * κ)) = y / Real.sqrt κ by
      rw [show (2 : ℝ) / (2 * κ) = κ⁻¹ by field_simp [hκ.ne'], Real.sqrt_inv, div_eq_mul_inv]]
      at harg
    exact (TauCeti.Real.continuous_erfc.tendsto _).comp harg
  refine ((hlim1.mul hlim2).mul hlim3).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil κ + 1))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ := wnhTau N κ; set z := wnhEdgePoint N x y
  have ⟨hτ0, hτ1, hτ_abs⟩ := wnhTau_bounds hκ hNκ
  have h1pτ : 0 < 1 + τ := by linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith only [hτ0, hτ1]
  have hzim : z.im = y / Real.sqrt (N : ℝ) := wnhEdgePoint_im N x y
  rw [prefactorRhoOE_def, prefactorUE_def, ue_exponent_eq hτ_abs z,
    show |z.im| = y / Real.sqrt (N : ℝ) by rw [hzim]; exact abs_of_pos (by positivity)]
  have hexp_ratio :
      Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) /
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) =
        Real.exp (2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2))) := by
    rw [← Real.exp_sub]; congr 1
    rw [hzim, div_pow, Real.sq_sqrt hNpos.le, show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring]
    field_simp [hNpos.ne', h1pτ.ne', h1mτ.ne']; ring
  have herfc_arg :
      Real.sqrt (2 / (1 - τ ^ 2)) * (y / Real.sqrt (N : ℝ)) =
        y * Real.sqrt (2 / ((N : ℝ) * (1 - τ ^ 2))) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul hNpos.le]
    field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr h1τ2).ne']
  have hsqrt_alg :
      (N : ℝ) * (Real.sqrt (2 / Real.pi) * (y / Real.sqrt (N : ℝ) / (1 + τ)) *
          (Real.pi * Real.sqrt (1 - τ ^ 2))) =
        Real.sqrt (2 * Real.pi) * y * Real.sqrt ((N : ℝ) * (1 - τ ^ 2)) / (1 + τ) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_mul hNpos.le]
    field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', h1pτ.ne']
    have h1 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    nlinarith only [h1, h2]
  rw [herfc_arg]
  have hpi_ne : Real.pi * Real.sqrt (1 - τ ^ 2) ≠ 0 := by positivity
  have hexp_ne : Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) ≠ 0 := (Real.exp_pos _).ne'
  change (Real.sqrt (2 * Real.pi) * y * Real.sqrt ((N : ℝ) * (1 - τ ^ 2)) / (1 + τ)) *
      Real.exp (2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2))) *
      TauCeti.Real.erfc (y * Real.sqrt (2 / ((N : ℝ) * (1 - τ ^ 2)))) = _
  rw [← hsqrt_alg, ← hexp_ratio]
  field_simp [hpi_ne, hexp_ne]
  rw [mul_comm]; congr 2; dsimp only [τ]; ring

private lemma tendsto_prefactorOverlapOE_div_prefactorRhoOE {κ : ℝ} (hκ : 0 < κ) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ =>
        prefactorOverlapOE (wnhTau N κ) (wnhEdgePoint N x y) /
          prefactorRhoOE (wnhTau N κ) (wnhEdgePoint N x y))
      atTop (𝓝 (condOverlapWNHEdgeOE κ y)) := by
  have h1τ2_lim : Tendsto (fun N : ℕ => (N : ℝ) * (1 - wnhTau N κ ^ 2)) atTop (𝓝 (2 * κ)) :=
    tendsto_N_mul_one_sub_wnhTau_sq
  have hterm1 :
      Tendsto
        (fun N : ℕ =>
          (y * TauCeti.Real.erfc (y * Real.sqrt (2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2)))))⁻¹ *
            (Real.sqrt ((N : ℝ) * (1 - wnhTau N κ ^ 2) / (2 * Real.pi)) *
              Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2))))))
        atTop
        (𝓝 ((y * TauCeti.Real.erfc (y / Real.sqrt κ))⁻¹ *
          (Real.sqrt (κ / Real.pi) * Real.exp (-(y ^ 2 / κ))))) := by
    have herfc_lim :
        Tendsto
          (fun N : ℕ => TauCeti.Real.erfc (y * Real.sqrt (2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2)))))
          atTop (𝓝 (TauCeti.Real.erfc (y / Real.sqrt κ))) := by
      have harg :=
        (((tendsto_const_nhds (x := (2 : ℝ))).div h1τ2_lim (by positivity)).sqrt).const_mul y
      rw [show y * Real.sqrt (2 / (2 * κ)) = y / Real.sqrt κ by
        rw [show (2 : ℝ) / (2 * κ) = κ⁻¹ by field_simp [hκ.ne'], Real.sqrt_inv, div_eq_mul_inv]]
        at harg
      exact (TauCeti.Real.continuous_erfc.tendsto _).comp harg
    have hinv_lim := (herfc_lim.const_mul y).inv₀ (mul_pos hy (TauCeti.Real.erfc_pos _)).ne'
    have hsq_lim :
        Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) * (1 - wnhTau N κ ^ 2) / (2 * Real.pi)))
          atTop (𝓝 (Real.sqrt (κ / Real.pi))) := by
      have h := (h1τ2_lim.div_const (2 * Real.pi)).sqrt
      rwa [show 2 * κ / (2 * Real.pi) = κ / Real.pi by field_simp [Real.pi_pos.ne']] at h
    have hexp_lim :
        Tendsto (fun N : ℕ => Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - wnhTau N κ ^ 2)))))
          atTop (𝓝 (Real.exp (-(y ^ 2 / κ)))) := by
      have harg := ((tendsto_const_nhds (x := 2 * y ^ 2)).div h1τ2_lim (by positivity)).neg
      rw [show -(2 * y ^ 2 / (2 * κ)) = -(y ^ 2 / κ) by field_simp [hκ.ne']] at harg
      exact (Real.continuous_exp.tendsto _).comp harg
    exact hinv_lim.mul (hsq_lim.mul hexp_lim)
  have hterm2 :
      Tendsto (fun N : ℕ => (N : ℝ) * (1 - wnhTau N κ ^ 2) / (4 * y ^ 2))
        atTop (𝓝 (κ / (2 * y ^ 2))) := by
    have h := h1τ2_lim.div_const (4 * y ^ 2)
    rwa [show 2 * κ / (4 * y ^ 2) = κ / (2 * y ^ 2) by field_simp [hy.ne']; ring] at h
  have hsum := hterm1.add hterm2
  have hlim_eq :
      (y * TauCeti.Real.erfc (y / Real.sqrt κ))⁻¹ *
          (Real.sqrt (κ / Real.pi) * Real.exp (-(y ^ 2 / κ))) +
        κ / (2 * y ^ 2) = condOverlapWNHEdgeOE κ y := by
    rw [condOverlapWNHEdgeOE_def, mul_add]
    congr 1; field_simp [hy.ne', (TauCeti.Real.erfc_pos _).ne']
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil κ + 1))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ := wnhTau N κ; set z := wnhEdgePoint N x y
  have ⟨hτ0, hτ1, _⟩ := wnhTau_bounds hκ hNκ
  have h1pτ : 0 < 1 + τ := by linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith only [hτ0, hτ1]
  have hzim : z.im = y / Real.sqrt (N : ℝ) := wnhEdgePoint_im N x y
  have herfc_arg :
      Real.sqrt (2 / (1 - τ ^ 2)) * (y / Real.sqrt (N : ℝ)) =
        y * Real.sqrt (2 / ((N : ℝ) * (1 - τ ^ 2))) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul hNpos.le]
    field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr h1τ2).ne']
  have hexp_arg : 2 * z.im ^ 2 / (1 - τ ^ 2) = 2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2)) := by
    rw [hzim, div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne', h1τ2.ne']
  have hexp_ratio :
      Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) /
          Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) =
        Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2)))) := by
    rw [← Real.exp_sub]; congr 1
    rw [hzim, div_pow, Real.sq_sqrt hNpos.le, show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring]
    field_simp [hNpos.ne', h1pτ.ne', h1mτ.ne']; ring
  rw [prefactorOverlapOE_def, prefactorRhoOE_def,
    show |z.im| = y / Real.sqrt (N : ℝ) by rw [hzim]; exact abs_of_pos (by positivity),
    herfc_arg, hexp_arg]
  set E := TauCeti.Real.erfc (y * Real.sqrt (2 / ((N : ℝ) * (1 - τ ^ 2))))
  set A := Real.exp (2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2)))
  have hE_ne : E ≠ 0 := (TauCeti.Real.erfc_pos _).ne'
  have hE1_ne : Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) ≠ 0 := (Real.exp_pos _).ne'
  have hsq_rel :
      Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) /
          (Real.sqrt (2 / Real.pi) * (y / Real.sqrt (N : ℝ) / (1 + τ))) =
        y⁻¹ * Real.sqrt ((N : ℝ) * (1 - τ ^ 2) / (2 * Real.pi)) := by
    rw [Real.sqrt_div h1mτ.le, Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity),
      Real.sqrt_mul hNpos.le, show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
      Real.sqrt_mul h1mτ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hy.ne', Real.pi_pos.ne', h1pτ.ne', (Real.sqrt_pos.mpr hNpos).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr h1pτ).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have h1 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2 : Real.sqrt (1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt h1pτ.le
    nlinarith only [h1, h2]
  have hsq_prod :
      Real.sqrt ((N : ℝ) * (1 - τ ^ 2) / (2 * Real.pi)) * Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) =
        Real.sqrt (N : ℝ) * (1 - τ ^ 2) / 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (N : ℝ) * (1 - τ ^ 2) / (2 * Real.pi) * (Real.pi * (1 - τ ^ 2) / 2) =
        (N : ℝ) * ((1 - τ ^ 2) / 2) ^ 2 by field_simp [Real.pi_pos.ne'],
      Real.sqrt_mul hNpos.le, Real.sqrt_sq (by positivity)]
    ring
  have hexp_inv : Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2)))) * A = 1 := by
    dsimp only [A]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep_div :
      Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) *
            Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) *
            (1 + Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) * A *
              (2 * (y / Real.sqrt (N : ℝ)))⁻¹ * E) /
          (Real.sqrt (2 / Real.pi) * (y / Real.sqrt (N : ℝ) / (1 + τ)) *
            Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) * E) =
        (y * E)⁻¹ * (Real.sqrt ((N : ℝ) * (1 - τ ^ 2) / (2 * Real.pi)) *
            Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2))))) *
          (1 + Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) * A *
            (2 * (y / Real.sqrt (N : ℝ)))⁻¹ * E) := by
    rw [mul_div_right_comm]
    congr 1
    have h1 :
        Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) *
              Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) /
            (Real.sqrt (2 / Real.pi) * (y / Real.sqrt (N : ℝ) / (1 + τ)) *
              Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) * E) =
          (Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) /
              (Real.sqrt (2 / Real.pi) * (y / Real.sqrt (N : ℝ) / (1 + τ)))) *
            (Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) /
              Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ))) * E⁻¹ := by
      field_simp [hE1_ne, hE_ne]
    rw [h1, hsq_rel, hexp_ratio, mul_inv]; ring
  rw [hstep_div, mul_add, mul_one]
  congr 1
  calc
    (N : ℝ) * (1 - τ ^ 2) / (4 * y ^ 2)
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (1 - τ ^ 2) / (4 * y ^ 2) := by
      rw [Real.mul_self_sqrt hNpos.le]
    _ = (y * E)⁻¹ *
          ((Real.sqrt ((N : ℝ) * (1 - τ ^ 2) / (2 * Real.pi)) *
            Real.sqrt (Real.pi * (1 - τ ^ 2) / 2)) *
          (Real.exp (-(2 * y ^ 2 / ((N : ℝ) * (1 - τ ^ 2)))) * A)) *
          (2 * (y / Real.sqrt (N : ℝ)))⁻¹ * E := by
      rw [hsq_prod, hexp_inv]
      field_simp [hy.ne', hE_ne, (Real.sqrt_pos.mpr hNpos).ne']; ring
    _ = _ := by ring

/-! ### Section 2: Main Weak Non-Hermiticity Edge Scaling Limit Theorems -/

/-- Eq. (2.22) (WNH edge complex eigenvalue density for `eGinUE`):
`N^{-2/3} ρ_N^{(eGinUE,c)}(z_N) → (√(π κ))⁻¹ exp(-y² / κ) ∫_0^∞ Ai(x + t)² dt`. -/
theorem tendsto_rho_eGinUE_WNH_edge {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ)) * rhoEGinUE N (wnhTau N κ) (wnhEdgePoint N x y))
      atTop (𝓝 (rhoWNHEdgeUE κ x y)) := by
  rw [rhoWNHEdgeUE_def]
  refine (tendsto_wnh_moment0 hκ x y).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [wnhMoment_def]; simp only [pow_zero, one_mul]
  exact sum_range_wnhTerm_eq N κ x y N hN

/-- Proposition 2.6 (Eq. 2.24): WNH edge complex eigenvalue density for `eGinOE`. -/
theorem prop_rho_eGinOE_WNH_edge {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ => rhoEGinOE N (wnhTau N κ) (wnhEdgePoint N x y))
      atTop (𝓝 (rhoWNHEdgeOE κ x y)) := by
  have hprod := (tendsto_N_mul_prefactorRhoOE_div_prefactorUE hκ x hy).mul
    (tendsto_inv_N_mul_prefactorUE_auxPN hκ x y)
  have hval :
      Real.sqrt (Real.pi * κ) * y * Real.exp (y ^ 2 / κ) * TauCeti.Real.erfc (y / Real.sqrt κ) *
          ((Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
            ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2) =
        rhoWNHEdgeOE κ x y := by
    rw [rhoWNHEdgeOE_def, integral_airy_wronskian_eq_integral_mul_sq x]
    have hsq_ne : Real.sqrt (Real.pi * κ) ≠ 0 := by positivity
    have hexp_cancel : Real.exp (y ^ 2 / κ) * Real.exp (-(y ^ 2 / κ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.sqrt (Real.pi * κ) * y * Real.exp (y ^ 2 / κ) * TauCeti.Real.erfc (y / Real.sqrt κ) *
          ((Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
            ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2)
          = (Real.sqrt (Real.pi * κ) * (Real.sqrt (Real.pi * κ))⁻¹) *
            (Real.exp (y ^ 2 / κ) * Real.exp (-(y ^ 2 / κ))) *
            (y * TauCeti.Real.erfc (y / Real.sqrt κ) *
              ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hsq_ne, hexp_cancel, one_mul, one_mul]
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil κ + 1))] with N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ⟨_, _, hτ_abs⟩ := wnhTau_bounds hκ hNκ
  rw [rhoEGinOE_of_two_le hN2]
  field_simp [hNpos.ne', (prefactorUE_pos hτ_abs _).ne']

/-- Theorem 2.8 (Eq. 2.26): WNH edge mean shifted conditional self-overlap for `eGinUE`. -/
theorem thm_shiftedCondOverlap_eGinUE_WNH_edge {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Tendsto
      (fun N : ℕ =>
        (N : ℝ) ^ ((2 : ℝ) / 3) * (condOverlapEGinUE N (wnhTau N κ) (wnhEdgePoint N x y) - 1))
      atTop (𝓝 (shiftedCondOverlapWNHEdgeUE κ x)) := by
  have hq := ((tendsto_N_mul_one_sub_wnhTau_sq (κ := κ)).mul (tendsto_wnh_moment1 hκ x y)).div
    (tendsto_rho_eGinUE_WNH_edge hκ x y) (rhoWNHEdgeUE_pos hκ).ne'
  have hval :
      2 * κ *
          ((Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
            ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2) /
        rhoWNHEdgeUE κ x y = shiftedCondOverlapWNHEdgeUE κ x := by
    rw [rhoWNHEdgeUE_def, shiftedCondOverlapWNHEdgeUE_def]
    have hc_ne : (Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) ≠ 0 := by positivity
    field_simp [hc_ne, (integral_airyAi_sq_Ioi_pos x).ne']
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil κ + 1))] with N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ := wnhTau N κ; set z := wnhEdgePoint N x y
  have ⟨_, _, hτ_abs⟩ := wnhTau_bounds hκ hNκ
  have hrho_ne : rhoEGinUE N τ z ≠ 0 := (rhoEGinUE_pos (by omega) hτ_abs z).ne'
  have hsum_eq : ∑ m ∈ Finset.Ico 1 N, rhoEGinUE m τ z = (N : ℝ) * wnhMoment 1 N κ x y := by
    simp_rw [rhoEGinUE_def, sumUE_def, ← Finset.mul_sum]
    rw [sum_Ico_sum_range_eq N (fun k => ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))]
    rw [wnhMoment_def]
    simp_rw [pow_one, wnhTerm_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ *
        (N : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_neg hNpos.le, mul_assoc (N : ℝ), mul_assoc (N : ℝ),
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      norm_num
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
    calc
      prefactorUE τ z *
            (((N - 1 - k : ℕ) : ℝ) * (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)))
          = ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ *
              (N : ℝ) ^ (-(1 / 3 : ℝ))) * prefactorUE τ z *
                (((N - 1 - k : ℕ) : ℝ) * (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))) := by
        rw [hpow, one_mul]
      _ = _ := by rw [div_eq_mul_inv]; ring
  dsimp only [Pi.div_apply]
  change (N : ℝ) * (1 - τ ^ 2) * wnhMoment 1 N κ x y /
      ((N : ℝ) ^ (-(2 / 3 : ℝ)) * rhoEGinUE N τ z) =
    (N : ℝ) ^ ((2 : ℝ) / 3) * (condOverlapEGinUE N τ z - 1)
  rw [condOverlapEGinUE_def, overlapEGinUE_eq_sum_rhoEGinUE hN2, hsum_eq,
    Real.rpow_neg hNpos.le]
  have h23_ne : (N : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  field_simp [hrho_ne, h23_ne]; ring

/-- Remark 2.7: at weak non-Hermiticity in `eGinUE`, the mean conditional self-overlap converges
to `1`. -/
theorem rem_condOverlap_eGinUE_WNH_edge_tendsto_one {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Tendsto
      (fun N : ℕ => condOverlapEGinUE N (wnhTau N κ) (wnhEdgePoint N x y))
      atTop (𝓝 1) := by
  have h23_inv : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
  have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
    (h23_inv.mul (thm_shiftedCondOverlap_eGinUE_WNH_edge hκ x y))
  rw [zero_mul, add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h23_ne : (N : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
  field_simp [h23_ne]; ring

/-- Theorem 2.9 (Eq. 2.27): WNH edge mean conditional self-overlap for `eGinOE`. -/
theorem thm_condOverlap_eGinOE_WNH_edge {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ => condOverlapEGinOE N (wnhTau N κ) (wnhEdgePoint N x y))
      atTop (𝓝 (condOverlapWNHEdgeOE κ y)) := by
  obtain ⟨C₂, _, N₂, hM₂⟩ := exists_wnh_moment2_le hκ x y
  have hden := tendsto_inv_N_mul_prefactorUE_auxPN hκ x y
  have hden_pos :
      0 < (Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
        ∫ t in Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2 := by
    have := integral_mul_airyAi_sq_Ioi_pos x; positivity
  have hnum_zero :
      Tendsto
        (fun N : ℕ =>
          (1 - wnhTau N κ ^ 2) *
            ((N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
              ∑ m ∈ Finset.range (N - 2), auxPN m (wnhTau N κ) (wnhEdgePoint N x y)))
        atTop (𝓝 0) := by
    have hub :
        Tendsto
          (fun N : ℕ => ((N : ℝ) * (1 - wnhTau N κ ^ 2)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) * C₂)
          atTop (𝓝 0) := by
      have h23 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
            tendsto_natCast_atTop_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N _
        simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg N)]
      simpa using ((tendsto_N_mul_one_sub_wnhTau_sq (κ := κ)).mul h23).mul_const C₂
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_ge_atTop (max 4 (Nat.ceil κ + 1))] with N hN
      have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
      have ⟨hτ0, hτ1, hτ_abs⟩ := wnhTau_bounds hκ hNκ
      have h1τ2 : 0 ≤ 1 - wnhTau N κ ^ 2 := by nlinarith only [hτ0, hτ1]
      have hpre := (prefactorUE_pos hτ_abs (wnhEdgePoint N x y)).le
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (N - 2),
          auxPN m (wnhTau N κ) (wnhEdgePoint N x y) :=
        Finset.sum_nonneg fun m _ => auxPN_nonneg m hτ0.le (wnhEdgePoint N x y)
      positivity
    · filter_upwards [eventually_ge_atTop (max N₂ (max 4 (Nat.ceil κ + 1)))] with N hN
      have hNN₂ : N₂ ≤ N := (le_max_left _ _).trans hN
      have hN4 : 4 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
      have hNκ : κ < (N : ℝ) :=
        nat_gt_of_ceil_add_one ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set τ := wnhTau N κ; set z := wnhEdgePoint N x y
      have ⟨hτ0, hτ1, hτ_abs⟩ := wnhTau_bounds hκ hNκ
      have h1τ2_nn : 0 ≤ 1 - τ ^ 2 := by nlinarith only [hτ0, hτ1]
      have hpre_nn : 0 ≤ prefactorUE τ z := (prefactorUE_pos hτ_abs z).le
      let f : ℕ → ℝ := fun k => ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)
      have hf_nn : ∀ k, 0 ≤ f k := fun k => by positivity
      have haux_le : ∀ m ∈ Finset.range (N - 2),
          auxPN m τ z ≤ ∑ k ∈ Finset.range N, ((m + 1 - k : ℕ) : ℝ) * f k := by
        intro m hm
        have hm_lt : m < N - 2 := Finset.mem_range.mp hm
        rw [auxPN_eq_geometric_sum_sumUE m τ z]
        simp_rw [sumUE_def]
        have hgeom := sum_Ico_geom_sum_range_eq (m + 2) τ f
        rw [show m + 2 - 1 = m + 1 by omega] at hgeom
        rw [hgeom]
        have h1 :
            ∑ k ∈ Finset.range (m + 2), (∑ j ∈ Finset.range (m + 1 - k), τ ^ j) * f k ≤
              ∑ k ∈ Finset.range (m + 2), ((m + 1 - k : ℕ) : ℝ) * f k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum fun j _ => pow_le_one₀ hτ0.le hτ1.le).trans (by simp)) (hf_nn k)
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hf_nn k))
      have hsum_aux_le :
          ∑ m ∈ Finset.range (N - 2), auxPN m τ z ≤
            ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) ^ 2) * f k := by
        calc
          ∑ m ∈ Finset.range (N - 2), auxPN m τ z
              ≤ ∑ k ∈ Finset.range N,
                  (∑ m ∈ Finset.range (N - 2), ((m + 1 - k : ℕ) : ℝ)) * f k := by
            refine (Finset.sum_le_sum haux_le).trans_eq ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) ^ 2) * f k := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hf_nn k)
            have hcoef : ∑ m ∈ Finset.range (N - 2), ((m + 1 - k : ℕ) : ℝ) =
                ∑ m ∈ Finset.Ico k (N - 2), ((m + 1 - k : ℕ) : ℝ) := by
              by_cases hk : k ≤ N - 2
              · rw [← Finset.sum_range_add_sum_Ico _ hk,
                  Finset.sum_eq_zero fun m hm => by
                    have := Finset.mem_range.mp hm; simp [show m + 1 - k = 0 by omega],
                  zero_add]
              · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
                exact Finset.sum_eq_zero fun m hm => by
                  have := Finset.mem_range.mp hm; simp [show m + 1 - k = 0 by omega]
            rw [hcoef]
            calc
              ∑ m ∈ Finset.Ico k (N - 2), ((m + 1 - k : ℕ) : ℝ)
                  ≤ ∑ _m ∈ Finset.Ico k (N - 2), ((N - 1 - k : ℕ) : ℝ) :=
                Finset.sum_le_sum fun m hm => by
                  have := (Finset.mem_Ico.mp hm).2
                  exact_mod_cast (show m + 1 - k ≤ N - 1 - k by omega)
              _ = ((N - 2 - k : ℕ) : ℝ) * ((N - 1 - k : ℕ) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ ≤ ((N - 1 - k : ℕ) : ℝ) ^ 2 := by
                rw [sq]
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (show N - 2 - k ≤ N - 1 - k by omega)) (Nat.cast_nonneg _)
      have hmom2_eq :
          prefactorUE τ z * ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) ^ 2) * f k =
            (N : ℝ) ^ ((4 : ℝ) / 3) * wnhMoment 2 N κ x y := by
        rw [wnhMoment_def]; dsimp only [f]
        simp_rw [wnhTerm_def, div_pow]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : (N : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
            (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hNpos.le,
            ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
            ← Real.rpow_add hNpos]
          norm_num
        calc
          prefactorUE τ z * (((N - 1 - k : ℕ) : ℝ) ^ 2 *
              (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)))
              = ((N : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
                  (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
                prefactorUE τ z * (((N - 1 - k : ℕ) : ℝ) ^ 2 *
                  (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))) := by rw [hpow, one_mul]
          _ = _ := by rw [div_eq_mul_inv]; ring
      have hpow_comb : (N : ℝ)⁻¹ * (N : ℝ) ^ ((4 : ℝ) / 3) =
          (N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
        calc
          (N : ℝ)⁻¹ * (N : ℝ) ^ ((4 : ℝ) / 3)
              = (N : ℝ) ^ ((-1 : ℝ) + 4 / 3) := by
            rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := by norm_num
          _ = (N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [Real.rpow_add hNpos, Real.rpow_one]
      calc
        (1 - τ ^ 2) * ((N : ℝ)⁻¹ * prefactorUE τ z * ∑ m ∈ Finset.range (N - 2), auxPN m τ z)
            = (1 - τ ^ 2) * (N : ℝ)⁻¹ *
                (prefactorUE τ z * ∑ m ∈ Finset.range (N - 2), auxPN m τ z) := by
          ring
        _ ≤ (1 - τ ^ 2) * (N : ℝ)⁻¹ *
              (prefactorUE τ z * ∑ k ∈ Finset.range N, (((N - 1 - k : ℕ) : ℝ) ^ 2) * f k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_aux_le hpre_nn) (by positivity)
        _ = ((N : ℝ) * (1 - τ ^ 2)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) * wnhMoment 2 N κ x y := by
          rw [hmom2_eq]
          rw [show (1 - τ ^ 2) * (N : ℝ)⁻¹ * ((N : ℝ) ^ ((4 : ℝ) / 3) * wnhMoment 2 N κ x y) =
            (1 - τ ^ 2) * ((N : ℝ)⁻¹ * (N : ℝ) ^ ((4 : ℝ) / 3)) * wnhMoment 2 N κ x y by ring,
            hpow_comb]; ring
        _ ≤ ((N : ℝ) * (1 - τ ^ 2)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) * C₂ :=
          mul_le_mul_of_nonneg_left (hM₂ N hNN₂) (by positivity)
  have hratio_zero :
      Tendsto
        (fun N : ℕ =>
          ((1 - wnhTau N κ ^ 2) *
            ((N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
              ∑ m ∈ Finset.range (N - 2), auxPN m (wnhTau N κ) (wnhEdgePoint N x y))) /
          ((N : ℝ)⁻¹ * prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
            auxPN (N - 2) (wnhTau N κ) (wnhEdgePoint N x y)))
        atTop (𝓝 0) := by
    have h := hnum_zero.div hden hden_pos.ne'
    rw [zero_div] at h
    exact h
  have hmain := (tendsto_prefactorOverlapOE_div_prefactorRhoOE hκ x hy).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add hratio_zero)
  rw [add_zero, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (max 4 (Nat.ceil κ + 1))] with N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hNκ : κ < (N : ℝ) := nat_gt_of_ceil_add_one ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set τ := wnhTau N κ; set z := wnhEdgePoint N x y
  have ⟨hτ0, _, hτ_abs⟩ := wnhTau_bounds hκ hNκ
  have hzim_ne : z.im ≠ 0 := by
    rw [show z.im = y / Real.sqrt (N : ℝ) from wnhEdgePoint_im N x y]; positivity
  change prefactorOverlapOE τ z / prefactorRhoOE τ z *
      (1 + (1 - τ ^ 2) * ((N : ℝ)⁻¹ * prefactorUE τ z * ∑ m ∈ Finset.range (N - 2), auxPN m τ z) /
        ((N : ℝ)⁻¹ * prefactorUE τ z * auxPN (N - 2) τ z)) =
    condOverlapEGinOE N τ z
  have hpre_ne : prefactorUE τ z ≠ 0 := (prefactorUE_pos hτ_abs z).ne'
  have hrho_ne : prefactorRhoOE τ z ≠ 0 := (prefactorRhoOE_pos hτ_abs hzim_ne).ne'
  have haux_ne : auxPN (N - 2) τ z ≠ 0 := (auxPN_pos (N - 2) hτ0.le z).ne'
  rw [condOverlapEGinOE_def, overlapEGinOE_eq_sum_auxPN hN4, rhoEGinOE_of_two_le hN2]
  field_simp [hNpos.ne', hpre_ne, hrho_ne, haux_ne]

/-- Remark 2.10: WNH non-universality of the limiting conditional self-overlap between `eGinUE`
(which converges to `1`) and `eGinOE` (which converges to `condOverlapWNHEdgeOE κ y > 1`). -/
theorem rem_WNH_nonuniversality_condOverlap {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N : ℕ => condOverlapEGinUE N (wnhTau N κ) (wnhEdgePoint N x y)) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ => condOverlapEGinOE N (wnhTau N κ) (wnhEdgePoint N x y))
        atTop (𝓝 (condOverlapWNHEdgeOE κ y)) ∧
      1 < condOverlapWNHEdgeOE κ y :=
  ⟨rem_condOverlap_eGinUE_WNH_edge_tendsto_one hκ x y,
    thm_condOverlap_eGinOE_WNH_edge hκ x hy,
    one_lt_condOverlapWNHEdgeOE hκ hy⟩

end Papers.arxiv_2405_02103
