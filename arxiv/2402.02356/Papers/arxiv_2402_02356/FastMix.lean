/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.Basic

/-!
# FastMix Multi-Consensus Mixing Convergence (`main.tex:560, 689`)

Elementary proof (under standard Lean axioms, without external megatheorems) of
`fastmix_lemma` (`main.tex:689`) and mean preservation for Algorithm 2 (`FastMix`):
for any symmetric gossip-mixing matrix `W` (`Matrix.IsGossipMixing W`) and parameter
`η = (1 + √(1 - λ₂(W)²))⁻¹`, every iterate `M` satisfies
`‖fastMix W hW w₀ M - 1 w̄‖ ≤ √14 * (1 - (1 - 1 / √2) * √(1 - λ₂(W))) ^ M * ‖w₀ - 1 w̄‖`,
and likewise for `M + 1` steps (`for k = 0..M` in `main.tex:564`).
-/

noncomputable section

open Complex Matrix
open scoped BigOperators RealInnerProductSpace

@[expose] public section

namespace Papers.arxiv_2402_02356

section FastMixAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ}

/-- Every iterate of `FastMix` preserves the agent mean `TauCeti.finiteMean ℝ`. -/
theorem finiteMean_fastMix {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsHermitian)
    [Matrix.IsGossipMixing W] (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) :
    TauCeti.finiteMean ℝ (fastMix W hW w₀ M) = TauCeti.finiteMean ℝ w₀ := by
  have hWT : Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 :=
    Matrix.IsGossipMixing.transpose_mulVec_const_one W
  have aux : ∀ k : ℕ,
      TauCeti.finiteMean ℝ (Matrix.accGossipState W (fastMixParam hW) w₀ k).1 =
        TauCeti.finiteMean ℝ w₀ ∧
      TauCeti.finiteMean ℝ (Matrix.accGossipState W (fastMixParam hW) w₀ k).2 =
        TauCeti.finiteMean ℝ w₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Matrix.accGossipState_succ]
      refine ⟨ih.2, ?_⟩
      rw [TauCeti.finiteMean_eq_inv_smul_sum]
      simp only [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [smul_sub, smul_comm (Fintype.card (Fin m) : ℝ)⁻¹ (1 + fastMixParam hW),
        smul_comm (Fintype.card (Fin m) : ℝ)⁻¹ (fastMixParam hW),
        ← TauCeti.finiteMean_eq_inv_smul_sum, ← TauCeti.finiteMean_eq_inv_smul_sum,
        Matrix.finiteMean_kronIdMap_eq hWT, ih.2, ih.1, ← sub_smul]
      simp
  exact (aux M).2

private def scalarRec (η μ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := scalarRec η μ k
    (p.2, (1 + η) * μ * p.2 - η * p.1)

private lemma scalarRec_eq_re_complex {η μ : ℝ} (hdisc : ((1 + η) * μ / 2) ^ 2 < η) (k : ℕ) :
    let a : ℝ := (1 + η) * μ / 2
    let b : ℝ := Real.sqrt (η - a ^ 2)
    let z₀ : ℂ := ⟨1, -((a - η) / b)⟩
    let r : ℂ := ⟨a, b⟩
    (scalarRec η μ k).2 = (z₀ * r ^ k).re ∧
      (scalarRec η μ (k + 1)).1 = (z₀ * r ^ k).re := by
  intro a b z₀ r
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hb2 : b ^ 2 = η - a ^ 2 := Real.sq_sqrt (sub_pos.mpr hdisc).le
  have hr_sq : r ^ 2 = ((2 * a : ℝ) : ℂ) * r - (η : ℂ) := by
    apply Complex.ext
    · simp only [r, pow_two, mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [hb2]
    · simp only [r, pow_two, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
      ring
  have hrec_c : ∀ j : ℕ, (z₀ * r ^ (j + 2)).re =
      (1 + η) * μ * (z₀ * r ^ (j + 1)).re - η * (z₀ * r ^ j).re := fun j ↦ by
    have heq : z₀ * r ^ (j + 2) =
        ((2 * a : ℝ) : ℂ) * (z₀ * r ^ (j + 1)) - (η : ℂ) * (z₀ * r ^ j) := by
      calc z₀ * r ^ (j + 2) = (z₀ * r ^ j) * r ^ 2 := by ring
        _ = (z₀ * r ^ j) * (((2 * a : ℝ) : ℂ) * r - (η : ℂ)) := by rw [hr_sq]
        _ = ((2 * a : ℝ) : ℂ) * (z₀ * r ^ (j + 1)) - (η : ℂ) * (z₀ * r ^ j) := by ring
    have h2a : 2 * a = (1 + η) * μ := by dsimp [a]; ring
    rw [heq, sub_re, re_ofReal_mul, re_ofReal_mul, ← h2a]
  have hmain : ∀ j : ℕ, (scalarRec η μ j).2 = (z₀ * r ^ j).re := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [scalarRec, z₀]
    | one =>
      simp only [scalarRec, mul_one, pow_one, mul_re, z₀, r]
      have hne : b ≠ 0 := hb_pos.ne'
      field_simp [hne]
      dsimp [a]; ring
    | more j ih0 ih1 =>
      have hs : (scalarRec η μ (j + 2)).2 =
          (1 + η) * μ * (scalarRec η μ (j + 1)).2 - η * (scalarRec η μ j).2 := rfl
      rw [hs, ih1, ih0, hrec_c j]
  exact ⟨hmain k, hmain k⟩

private lemma norm_fastMix_rate_bound {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let c : ℝ := Real.sqrt (1 - lam ^ 2)
    let η : ℝ := (1 + c)⁻¹
    0 < Real.sqrt η ∧
      Real.sqrt η ≤ 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam) := by
  intro c η
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hη_pos : 0 < η := inv_pos.mpr (by linarith)
  refine ⟨Real.sqrt_pos.mpr hη_pos, ?_⟩
  set t : ℝ := Real.sqrt (1 - lam)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have ht2 : t ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht_le_c : t ≤ c := by
    rw [← Real.sqrt_sq hc_nn, ← Real.sqrt_sq ht0]
    exact Real.sqrt_le_sqrt (by
      rw [hc2, ht2]
      nlinarith [hlam0, hlam1])
  set k : ℝ := 1 - 1 / Real.sqrt 2
  have hk0 : 0 ≤ k := by
    have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
    dsimp [k]; linarith
  have hk_val : 1 - 2 * k = Real.sqrt 2 - 1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [k]; field_simp [hpos.ne']; nlinarith [hsq2]
  have hk_sq : k ^ 2 - 2 * k = -(1 / 2 : ℝ) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [k]; field_simp [hpos.ne']; nlinarith [hsq2]
  have hrhs_nn : 0 ≤ 1 - k * t := by
    have hk_le1 : k ≤ 1 := by
      have : 0 ≤ 1 / Real.sqrt 2 := by positivity
      dsimp [k]; linarith
    nlinarith
  have hpoly : (1 - k * t) ^ 2 * (1 + t) - 1 = t * (1 - t) * (Real.sqrt 2 - 1 - k ^ 2 * t) := by
    have h1 : (1 - k * t) ^ 2 * (1 + t) - 1 =
        t * ((1 - 2 * k) + (k ^ 2 - 2 * k) * t + k ^ 2 * t ^ 2) := by ring
    have hk2_eq : k ^ 2 - 2 * k = -(1 - 2 * k + k ^ 2) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      dsimp [k]; field_simp [hpos.ne']; nlinarith [hsq2]
    rw [h1, hk2_eq, hk_val]
    ring
  have hfac_nn : 0 ≤ Real.sqrt 2 - 1 - k ^ 2 * t := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hk_lt : k ^ 2 ≤ 1 / 2 := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hk1 : k ≤ 1 - 1 / 2 := by
        dsimp [k]
        have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        have h12 : 1 / 2 ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le hpos hsq2_le2
        linarith
      nlinarith
    have hsqrt_ge : 1.4 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg k)]
  have hineq1 : 1 ≤ (1 - k * t) ^ 2 * (1 + t) := by
    have hnonneg : 0 ≤ t * (1 - t) * (Real.sqrt 2 - 1 - k ^ 2 * t) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hfac_nn
    linarith [hpoly, hnonneg]
  have hineq2 : η ≤ (1 - k * t) ^ 2 := by
    have h1t : 0 < 1 + t := by linarith
    have h1c : 1 + t ≤ 1 + c := by linarith
    calc η = (1 + c)⁻¹ := rfl
      _ ≤ (1 + t)⁻¹ := inv_anti₀ h1t h1c
      _ ≤ (1 - k * t) ^ 2 := by
          rw [inv_le_iff_one_le_mul₀' h1t]
          linarith [hineq1]
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hineq2

private lemma poly_z0_bound {c η a lam : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hc2 : c ^ 2 = 1 - lam ^ 2) (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hη_eq : η = (1 + c)⁻¹) (hlam0 : 0 ≤ lam)
    (ha_nn : 0 ≤ a) (ha_le : a ≤ (1 + η) * lam / 2) :
    2 * a ^ 2 - 2 * a * η + η ^ 2 - η ≤ 0 := by
  have hquad_end1 : ((2 + c) * lam - 1) ^ 2 ≤ 1 + 2 * c := by
    have hlam_ub : lam ≤ 1 - c ^ 2 / 2 := by
      have hs : 0 ≤ 1 - c ^ 2 / 2 := by nlinarith [hc_le1]
      have hsq_le : lam ^ 2 ≤ (1 - c ^ 2 / 2) ^ 2 := by
        have hc4 : 0 ≤ c ^ 4 / 4 := by positivity
        linarith [hc2, hc4, show (1 - c ^ 2 / 2) ^ 2 = 1 - c ^ 2 + c ^ 4 / 4 by ring]
      exact le_of_sq_le_sq hsq_le hs
    have h1 : (2 + c) * lam - 1 ≤ 1 + c - c ^ 2 - c ^ 3 / 2 := by nlinarith [hlam_ub, hc_pos]
    have h2 : -Real.sqrt (1 + 2 * c) ≤ (2 + c) * lam - 1 := by
      have h12c : (1 : ℝ) ≤ Real.sqrt (1 + 2 * c) :=
        Real.one_le_sqrt.mpr (by linarith)
      have hmul : 0 ≤ (2 + c) * lam := by positivity
      linarith
    by_cases hsgn : 0 ≤ (2 + c) * lam - 1
    · have hp1 : ((2 + c) * lam - 1) ^ 2 ≤ (1 + c - c ^ 2 - c ^ 3 / 2) ^ 2 :=
        pow_le_pow_left₀ hsgn h1 2
      have hp2 : (1 + 2 * c) - (1 + c - c ^ 2 - c ^ 3 / 2) ^ 2 =
          c ^ 2 * ((1 - c ^ 3) + c * (3 - c ^ 3 / 4)) := by ring
      have hc3 : c ^ 3 ≤ 1 := by nlinarith [hc_le1, hc_pos, sq_nonneg c]
      have hnonneg : 0 ≤ c ^ 2 * ((1 - c ^ 3) + c * (3 - c ^ 3 / 4)) := by
        have h3 : 0 ≤ 3 - c ^ 3 / 4 := by linarith
        have h1c3 : 0 ≤ 1 - c ^ 3 := by linarith
        exact mul_nonneg (sq_nonneg c) (add_nonneg h1c3 (mul_nonneg hc_pos.le h3))
      linarith [hp1, hp2, hnonneg]
    · push Not at hsgn
      have habs : -((2 + c) * lam - 1) ≤ Real.sqrt (1 + 2 * c) := by linarith
      calc ((2 + c) * lam - 1) ^ 2 = (-((2 + c) * lam - 1)) ^ 2 := by ring
        _ ≤ (Real.sqrt (1 + 2 * c)) ^ 2 := pow_le_pow_left₀ (by linarith) habs 2
        _ = 1 + 2 * c := Real.sq_sqrt (by positivity)
  set aMax : ℝ := (1 + η) * lam / 2
  have ha_end1 : 2 * aMax ^ 2 - 2 * aMax * η + η ^ 2 - η ≤ 0 := by
    have h1c : (0 : ℝ) < 1 + c := by linarith
    have h2a_eta : 2 * aMax - η = ((2 + c) * lam - 1) / (1 + c) := by
      dsimp [aMax]; rw [hη_eq]; field_simp [h1c.ne']; ring
    have hsq : (2 * aMax - η) ^ 2 ≤ η * (2 - η) := by
      rw [h2a_eta, div_pow]
      have hrhs : η * (2 - η) = (1 + 2 * c) / (1 + c) ^ 2 := by
        rw [hη_eq]; field_simp [h1c.ne']; ring
      rw [hrhs]
      exact div_le_div_of_nonneg_right hquad_end1 (sq_nonneg _)
    nlinarith [show (2 * aMax - η) ^ 2 - η * (2 - η) =
      2 * (2 * aMax ^ 2 - 2 * aMax * η + η ^ 2 - η) by ring]
  have hη_sq_le : η ^ 2 - η ≤ 0 := by nlinarith [hη_pos, hη_le1]
  by_cases hlam_z : lam = 0
  · have haMax0 : aMax = 0 := by simp [aMax, hlam_z]
    have haz : a = 0 := le_antisymm (ha_le.trans haMax0.le) ha_nn
    rw [haz]; linarith
  · have haMax_pos : 0 < aMax := by
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_z)
      positivity
    have hw0 : 0 ≤ 1 - a / aMax := sub_nonneg.mpr ((div_le_one haMax_pos).mpr ha_le)
    have hw1 : 0 ≤ a / aMax := div_nonneg ha_nn haMax_pos.le
    have hq : 2 * a ^ 2 - 2 * a * η + (η ^ 2 - η) =
        (1 - a / aMax) * (η ^ 2 - η) +
          (a / aMax) * (2 * aMax ^ 2 - 2 * aMax * η + (η ^ 2 - η)) -
          2 * a * (aMax - a) := by
      field_simp [haMax_pos.ne']
      ring
    have h1 : (1 - a / aMax) * (η ^ 2 - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hη_sq_le
    have h2 : (a / aMax) * (2 * aMax ^ 2 - 2 * aMax * η + (η ^ 2 - η)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw1 (by linarith [ha_end1])
    have h3 : 0 ≤ 2 * a * (aMax - a) := mul_nonneg (by positivity) (sub_nonneg.mpr ha_le)
    linarith

private lemma abs_scalarRec_le {lam μ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ lam) (K : ℕ) :
    let c : ℝ := Real.sqrt (1 - lam ^ 2)
    let η : ℝ := (1 + c)⁻¹
    |(scalarRec η μ K).2| ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam)) ^ K := by
  intro c η
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc_le1 : c ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg lam))
  have hc2 : c ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  have hη_pos : 0 < η := inv_pos.mpr (by linarith)
  have hη_le1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set a : ℝ := (1 + η) * μ / 2
  have ha_nn : 0 ≤ a := by positivity
  have ha_le : a ≤ (1 + η) * lam / 2 := by dsimp [a]; gcongr
  have hdisc_max : ((1 + η) * lam / 2) ^ 2 < η := by
    have h1c : (0 : ℝ) < 1 + c := by linarith
    have hnum : (2 + c) ^ 2 * (1 - c) < 4 := by
      have : 4 - (2 + c) ^ 2 * (1 - c) = c ^ 2 * (3 + c) := by ring
      nlinarith [sq_pos_of_pos hc_pos, hc_pos]
    have hl : ((1 + η) * lam / 2) ^ 2 = (2 + c) ^ 2 * (1 - c) / (4 * (1 + c)) := by
      have hlam2 : lam ^ 2 = (1 - c) * (1 + c) := by linarith [hc2]
      have h1η : 1 + η = (2 + c) / (1 + c) := by dsimp [η]; field_simp [h1c.ne']; ring
      rw [div_pow, mul_pow, h1η, hlam2]
      field_simp [h1c.ne']; ring
    have hr : η = 4 / (4 * (1 + c)) := by dsimp [η]; field_simp [h1c.ne']
    rw [hl, hr]
    exact div_lt_div_of_pos_right hnum (by positivity)
  have hdisc : a ^ 2 < η :=
    lt_of_le_of_lt (pow_le_pow_left₀ ha_nn ha_le 2) hdisc_max
  set b : ℝ := Real.sqrt (η - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hb2 : b ^ 2 = η - a ^ 2 := Real.sq_sqrt (sub_pos.mpr hdisc).le
  have hrec := scalarRec_eq_re_complex hdisc K
  dsimp only at hrec
  rw [hrec.1]
  set z₀ : ℂ := ⟨1, -((a - η) / b)⟩
  set r : ℂ := ⟨a, b⟩
  have hre_le : |(z₀ * r ^ K).re| ≤ ‖z₀‖ * ‖r‖ ^ K := by
    calc |(z₀ * r ^ K).re| ≤ ‖z₀ * r ^ K‖ := Complex.abs_re_le_norm _
      _ = ‖z₀‖ * ‖r ^ K‖ := norm_mul _ _
      _ = ‖z₀‖ * ‖r‖ ^ K := by rw [norm_pow]
  have hr_norm : ‖r‖ = Real.sqrt η := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [r]
    rw [show a * a + b * b = η by nlinarith [hb2]]
  have hz_norm_sq : ‖z₀‖ ^ 2 = 1 + ((a - η) / b) ^ 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sq_sqrt]
    · simp only [z₀]; ring
    · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hz_le_sqrt2 : ‖z₀‖ ≤ Real.sqrt 2 := by
    have hpoly_a := poly_z0_bound hc_pos hc_le1 hc2 hη_pos hη_le1 rfl hlam0 ha_nn ha_le
    have hamp2 : ‖z₀‖ ^ 2 ≤ 2 := by
      rw [hz_norm_sq, div_pow, one_add_div (pow_ne_zero 2 hb_pos.ne')]
      rw [div_le_iff₀ (pow_pos hb_pos 2), hb2]
      linarith [hpoly_a]
    rw [← Real.sqrt_sq (norm_nonneg z₀)]
    exact Real.sqrt_le_sqrt hamp2
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt 14 := Real.sqrt_le_sqrt (by norm_num)
  have hrate := norm_fastMix_rate_bound hlam0 hlam1
  rw [hr_norm] at hre_le
  exact hre_le.trans (mul_le_mul (hz_le_sqrt2.trans hsqrt2_le)
    (pow_le_pow_left₀ hrate.1.le hrate.2 K) (pow_nonneg hrate.1.le K) (Real.sqrt_nonneg 14))

private lemma kronIdMap_eigenvectorUnitary_norm {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (X : PiLp 2 fun _ : Fin m ↦ H) :
    ‖Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ X‖ = ‖X‖ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hW.eigenvectorUnitary
  have hUtU_star : U * Uᵀ = 1 := by
    have hus : U * star U = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hus
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Matrix.norm_kronIdMap_sq_eq_inner,
    transpose_transpose, hUtU_star, Matrix.kronIdMap_id, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

private lemma kronIdMap_eigenvectorUnitary_mul_W {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (X : PiLp 2 fun _ : Fin m ↦ H) (i : Fin m) :
    Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ
        (Matrix.kronIdMap W X) i =
      hW.eigenvalues i •
        Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ X i := by
  let U : Matrix (Fin m) (Fin m) ℝ := hW.eigenvectorUnitary
  have hspec : W = U * diagonal hW.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using hW.spectral_theorem
  have hsu : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hmat : Uᵀ * W = diagonal hW.eigenvalues * Uᵀ := by
    conv_lhs => rw [hspec]
    calc Uᵀ * (U * diagonal hW.eigenvalues * Uᵀ)
        = (Uᵀ * U) * diagonal hW.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal hW.eigenvalues * Uᵀ := by rw [hsu, one_mul]
  have hlin : Matrix.kronIdMap Uᵀ (Matrix.kronIdMap W X) =
      Matrix.kronIdMap (diagonal hW.eigenvalues) (Matrix.kronIdMap Uᵀ X) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      ← Matrix.kronIdMap_mul, hmat]
  have hi := congrFun (congrArg (fun (y : PiLp 2 fun _ : Fin m ↦ H) ↦ (y : Fin m → H)) hlin) i
  simpa [Matrix.kronIdMap_apply, diagonal_apply, -IsHermitian.eigenvectorUnitary_apply] using hi

private lemma kronIdMap_eigenvectorUnitary_accGossipState {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (η : ℝ) (Z : PiLp 2 fun _ : Fin m ↦ H) (k : ℕ) (i : Fin m) :
    Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ
        (Matrix.accGossipState W η Z k).1 i =
      (scalarRec η (hW.eigenvalues i) k).1 •
        Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ Z i ∧
    Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ
        (Matrix.accGossipState W η Z k).2 i =
      (scalarRec η (hW.eigenvalues i) k).2 •
        Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ Z i := by
  induction k with
  | zero => simp [scalarRec]
  | succ k ih =>
    rw [Matrix.accGossipState_succ]
    refine ⟨ih.2, ?_⟩
    rw [map_sub, map_smul, map_smul]
    simp only [PiLp.sub_apply, PiLp.smul_apply]
    rw [kronIdMap_eigenvectorUnitary_mul_W hW, ih.2, ih.1]
    simp only [scalarRec, smul_smul, ← sub_smul]
    congr 1; ring

private lemma accGossipState_sub_replicate {W : Matrix (Fin m) (Fin m) ℝ}
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (η : ℝ) (Y : PiLp 2 fun _ : Fin m ↦ H) (z : H)
    (k : ℕ) :
    let mVec : PiLp 2 fun _ : Fin m ↦ H := WithLp.toLp 2 fun _ ↦ z
    Matrix.accGossipState W η (Y - mVec) k =
      ((Matrix.accGossipState W η Y k).1 - mVec, (Matrix.accGossipState W η Y k).2 - mVec) := by
  intro mVec
  have hm : Matrix.kronIdMap W mVec = mVec := by
    ext i
    have hrow : ∑ j : Fin m, W i j = 1 := by simpa [mulVec, dotProduct] using congrFun hW1 i
    simp [Matrix.kronIdMap_apply, mVec, ← Finset.sum_smul, hrow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.accGossipState_succ, Matrix.accGossipState_succ, ih]
    refine Prod.ext rfl ?_
    rw [map_sub, hm]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_sub, add_smul, one_smul]
    abel

private lemma spectral_mode_zero_of_eigenvalue_one {W : Matrix (Fin m) (Fin m) ℝ}
    [hgm : Matrix.IsGossipMixing W] (hW : W.IsHermitian) {Z : PiLp 2 fun _ : Fin m ↦ H}
    (hZ : ∑ j : Fin m, Z j = 0) {i : Fin m} (hi : hW.eigenvalues i = 1) :
    Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ Z i = 0 := by
  let v : Fin m → ℝ := ⇑(hW.eigenvectorBasis i)
  have hker : (1 - W) *ᵥ v = 0 := by
    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, hi, one_smul, sub_self]
  have hconst := hgm.ker_one_sub_le_const v hker
  simp only [Matrix.kronIdMap_apply, transpose_apply, IsHermitian.eigenvectorUnitary_apply]
  calc ∑ j : Fin m, v j • Z j = ∑ j : Fin m, v i • Z j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i]
    _ = v i • ∑ j : Fin m, Z j := by rw [Finset.smul_sum]
    _ = 0 := by rw [hZ, smul_zero]

/-- **Lemma (`main.tex:689`, `fastmix_lemma`)**:
For any `0 < m`, any gossip-mixing matrix `W : Matrix (Fin m) (Fin m) ℝ`, and any `w₀`:
`‖fastMix W hW w₀ M - 1 w̄‖ ≤ √14 * (1 - (1 - 1 / √2) * √(1 - λ₂(W))) ^ M * ‖w₀ - 1 w̄‖`. -/
theorem fastmix_lemma (hm : 0 < m) {W : Matrix (Fin m) (Fin m) ℝ} [hgm : Matrix.IsGossipMixing W]
    (hW : W.IsHermitian) (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) :
    let wMean : PiLp 2 fun _ : Fin m ↦ H := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ w₀
    ‖fastMix W hW w₀ M - wMean‖ ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
        Real.sqrt (Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W))) ^ M *
        ‖w₀ - wMean‖ := by
  intro wMean
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Z : PiLp 2 fun _ : Fin m ↦ H := w₀ - wMean
  have hZ_sum : ∑ j : Fin m, Z j = 0 := by
    simpa [Z, wMean] using TauCeti.sum_sub_finiteMean (R := ℝ) w₀
  have hdiff : fastMix W hW w₀ M - wMean = fastMix W hW Z M := by
    rw [fastMix_def, fastMix_def]
    exact (congrArg Prod.snd (accGossipState_sub_replicate hgm.mulVec_const_one
      (fastMixParam hW) w₀ (TauCeti.finiteMean ℝ w₀) M)).symm
  rw [hdiff]
  set lam : ℝ := Matrix.secondLargestEigenvalue hW
  set ρ : ℝ := 1 - (1 - 1 / Real.sqrt 2) *
    Real.sqrt (Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W))
  have hlam0 : 0 ≤ lam := Matrix.secondLargestEigenvalue_nonneg hW
  have hlam1 : lam < 1 := Matrix.secondLargestEigenvalue_lt_one hW
  have hgap_eq : Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W) = 1 - lam := rfl
  have hρ_nn : 0 ≤ ρ := by
    have hr := norm_fastMix_rate_bound hlam0 hlam1
    dsimp only [ρ]; rw [hgap_eq]
    exact hr.1.le.trans hr.2
  set C : ℝ := Real.sqrt 14 * ρ ^ M
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_nn M)
  have hsq : ‖fastMix W hW Z M‖ ^ 2 ≤ (C * ‖Z‖) ^ 2 := by
    rw [mul_pow, ← kronIdMap_eigenvectorUnitary_norm hW (fastMix W hW Z M),
      ← kronIdMap_eigenvectorUnitary_norm hW Z,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord := (kronIdMap_eigenvectorUnitary_accGossipState hW (fastMixParam hW) Z M i).2
    rw [← fastMix_def] at hcoord
    rw [hcoord, norm_smul, Real.norm_eq_abs, mul_pow]
    by_cases hZi : Matrix.kronIdMap (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ Z i = 0
    · simp [hZi]
    · have hne1 : hW.eigenvalues i ≠ 1 := fun hi ↦
        hZi (spectral_mode_zero_of_eigenvalue_one hW hZ_sum hi)
      have hμ_bounds := Matrix.eigenvalues_mem_Icc_zero_one hW i
      have hμ_le_lam : hW.eigenvalues i ≤ lam := by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
        let k := e.symm i
        have heq : hW.eigenvalues i = hW.eigenvalues₀ k := by simp [k, e, IsHermitian.eigenvalues]
        have hk0 : k ≠ ⟨0, Fintype.card_pos⟩ := fun hk ↦ by
          apply hne1; rw [heq, hk, Matrix.eigenvalues₀_zero_eq_one hW]
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun hk ↦ hk0 (Fin.ext hk))
        have hcard2 : 2 ≤ Fintype.card (Fin m) := by omega
        rw [heq, show lam = Matrix.secondLargestEigenvalue hW from rfl,
          Matrix.secondLargestEigenvalue_def]
        split_ifs
        exact hW.eigenvalues₀_antitone (Fin.le_def.mpr hk_pos)
      have hsc : |(scalarRec (fastMixParam hW) (hW.eigenvalues i) M).2| ≤ C := by
        simpa [C, ρ, hgap_eq, fastMixParam_def] using
          abs_scalarRec_le hlam0 hlam1 hμ_bounds.1 hμ_le_lam M
      simpa [sq_abs] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsc 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg Z))

/-- Variant for `M + 1` steps (matching `for k = 0..M` literally in `main.tex:564`), showing
that running `M + 1` steps achieves at least the contraction factor at `M` steps. -/
theorem fastmix_lemma_succ (hm : 0 < m) {W : Matrix (Fin m) (Fin m) ℝ}
    [Matrix.IsGossipMixing W] (hW : W.IsHermitian) (w₀ : PiLp 2 fun _ : Fin m ↦ H) (M : ℕ) :
    let wMean : PiLp 2 fun _ : Fin m ↦ H := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ w₀
    ‖fastMix W hW w₀ (M + 1) - wMean‖ ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
        Real.sqrt (Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W))) ^ M *
        ‖w₀ - wMean‖ := by
  intro wMean
  have hM1 := fastmix_lemma hm hW w₀ (M + 1)
  have hlam0 : 0 ≤ Matrix.secondLargestEigenvalue hW := Matrix.secondLargestEigenvalue_nonneg hW
  have hlam1 : Matrix.secondLargestEigenvalue hW < 1 := Matrix.secondLargestEigenvalue_lt_one hW
  set ρ : ℝ := 1 - (1 - 1 / Real.sqrt 2) *
    Real.sqrt (Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W))
  have hρ_nn : 0 ≤ ρ := by
    have hr := norm_fastMix_rate_bound hlam0 hlam1
    exact hr.1.le.trans hr.2
  have hρ_le1 : ρ ≤ 1 := by
    have h1 : 0 ≤ 1 - 1 / Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith [div_le_one_of_le₀ this (Real.sqrt_nonneg 2)]
    dsimp [ρ]
    linarith [mul_nonneg h1
      (Real.sqrt_nonneg (Matrix.hermitianSpectralGap (Matrix.IsGossipMixing.isHermitian W)))]
  have hpow : ρ ^ (M + 1) ≤ ρ ^ M := pow_le_pow_of_le_one hρ_nn hρ_le1 (Nat.le_succ M)
  exact hM1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) (norm_nonneg _))

end FastMixAnalysis

end Papers.arxiv_2402_02356

end
