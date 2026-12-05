module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.SpectralPairing

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Coefficient Bounds and `φ` Disk Estimates on `[0, b]`

This module proves the `O(1 / (k + 1))` asymptotic pairing bounds for `ρ_k - ρ̃_k`,
`(M_k - M̃_k) θ_k²`, and `ξ_k`, uniform Cauchy–FTC difference estimates on complex disks,
and `θ_k`-scaled bounds on `expGrowthE L.a₁ z x` and `φ(z², x)` for V. A. Yurko, *"Global
Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval with
Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `rho_sub_rhot_asymp`, `Mseq_sub_Mtseq_mul_theta_sq_asymp`, `xiSeq_asymp_bound`,
  `Mseq_mul_theta_sq_bound`: `O(1 / (k + 1))` bounds on spectral differences and `M_k θ_k²`.
* `norm_sub_le_of_ball_bound`: Cauchy–FTC difference bound on complex disks.
* `theta_expGrowth_bound`, `phiLeft_ball_theta_bound`: uniform `θ_k`-scaled disk bounds on `[0, b]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398: asymptotic
  estimates leading to Eq. `(3.4)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Asymptotic Bounds on `ρ_k - ρ̃_k`, `(M_k - M̃_k) θ_k²`, `ξ_k`, and `M_k θ_k²` -/

private lemma finset_range_sup_le {K : ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∃ C ≥ (0 : ℝ), ∀ n < K, f n ≤ C / ((n : ℝ) + 1) := by
  by_cases hK : K = 0
  · subst hK; exact ⟨0, le_rfl, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  · have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)⟩
    set C : ℝ := (Finset.range K).sup' hne (fun n ↦ ((n : ℝ) + 1) * f n)
    have hC : 0 ≤ C := le_trans (by have := hf 0; positivity)
      (Finset.le_sup' (fun (n : ℕ) ↦ ((n : ℝ) + 1) * f n)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)))
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact Finset.le_sup' (fun (m : ℕ) ↦ ((m : ℝ) + 1) * f m) (Finset.mem_range.mpr hn)

private lemma tail_inv_le_add_one {n K_init k_b m : ℕ} (hk : 1 ≤ k_b + m)
    (hn : n = K_init + 2 * m ∨ n = K_init + 2 * m + 1) :
    (1 : ℝ) / ((k_b + m : ℕ) : ℝ) ≤ (2 * (K_init : ℝ) + 4) / ((n : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < ((k_b + m : ℕ) : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hk_pos hn_pos]
  have hbound : n + 1 ≤ (2 * K_init + 4) * (k_b + m) := by
    have h1 : 1 ≤ k_b + m := hk
    rcases hn with rfl | rfl <;> nlinarith
  have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((2 * K_init + 4 : ℕ) : ℝ) * ((k_b + m : ℕ) : ℝ) := by
    exact_mod_cast hbound
  push_cast at hcast
  push_cast
  linarith

private lemma tail_branch_split {K_init M_cut n : ℕ} (hn : ¬ n < K_init + 2 * M_cut + 2) :
    ∃ m : ℕ, M_cut + 1 ≤ m ∧ (n = K_init + 2 * m ∨ n = K_init + 2 * m + 1) := by
  refine ⟨(n - K_init) / 2, by omega, ?_⟩
  rcases Nat.even_or_odd (n - K_init) with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; omega
  · right; omega

/-- Asymptotic pairing bound `‖P.rho k - P.rhot k‖ ≤ C / (k + 1)`. -/
theorem rho_sub_rhot_asymp {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁) (hT : L.T = Ltilde.T)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, ‖P.rho k - P.rhot k‖ ≤ C / ((k : ℝ) + 1) := by
  let F := canonicalBirkhoffSectorFSS L
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨k_ρ1, C_ρ1, hC_ρ1, hrho1⟩ := rhoBranch1_asymptotics L F
  obtain ⟨k_ρt1, C_ρt1, hC_ρt1, hrhott1⟩ := rhoBranch1_asymptotics Ltilde Ft
  obtain ⟨k_ρ2, C_ρ2, hC_ρ2, hrho2⟩ := rhoBranch2_asymptotics L F
  obtain ⟨k_ρt2, C_ρt2, hC_ρt2, hrhott2⟩ := rhoBranch2_asymptotics Ltilde Ft
  set M_cut : ℕ := max (max k_ρ1 k_ρt1) (max k_ρ2 k_ρt2) + 1
  set N_pref : ℕ := P.K_init + 2 * M_cut + 2
  obtain ⟨C_pref, hC_pref, hpref⟩ :=
    finset_range_sup_le (K := N_pref) (fun k ↦ ‖P.rho k - P.rhot k‖) (fun _ ↦ norm_nonneg _)
  set C_tail : ℝ := (C_ρ1 + C_ρt1 + C_ρ2 + C_ρt2) * (2 * (P.K_init : ℝ) + 4)
  have hC_tail : 0 ≤ C_tail := by positivity
  refine ⟨max C_pref C_tail, le_max_of_le_left hC_pref, fun n ↦ ?_⟩
  by_cases hn : n < N_pref
  · exact (hpref n hn).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨m, hm_ge, hn_eq | hn_eq⟩ := tail_branch_split hn
    · have hbr := P.rho_branch1 m
      rw [← hn_eq] at hbr
      have hkm1 : k_ρ1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt1 : k_ρt1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := (hrho1 (P.k₁ + m) hkm1).2.2.2.1
      have h2 := (hrhott1 (P.k₁ + m) hkmt1).2.2.2.1
      have hce := shared_asympRhoBranch1_eq hb ha₁ ha₂ hd₁ (P.k₁ + m)
      have hinv := tail_inv_le_add_one (K_init := P.K_init) (k_b := P.k₁) (m := m) (by omega)
        (Or.inl hn_eq)
      calc
        ‖P.rho n - P.rhot n‖
            = ‖(L.rhoBranch1 (P.k₁ + m) - L.asympRhoBranch1 (P.k₁ + m)) -
                (Ltilde.rhoBranch1 (P.k₁ + m) - L.asympRhoBranch1 (P.k₁ + m))‖ := by
              rw [hbr.1, hbr.2.1]; ring_nf
        _ ≤ ‖L.rhoBranch1 (P.k₁ + m) - L.asympRhoBranch1 (P.k₁ + m)‖ +
              ‖Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m)‖ := by
            rw [← hce]; exact norm_sub_le _ _
        _ ≤ (C_ρ1 + C_ρt1) * (1 / ((P.k₁ + m : ℕ) : ℝ)) := by
            have := add_le_add h1 h2; linarith [show (C_ρ1 + C_ρt1) * (1 / ((P.k₁ + m : ℕ) : ℝ)) =
              C_ρ1 / ((P.k₁ + m : ℕ) : ℝ) + C_ρt1 / ((P.k₁ + m : ℕ) : ℝ) by ring]
        _ ≤ (C_ρ1 + C_ρt1) * ((2 * (P.K_init : ℝ) + 4) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ C_tail / ((n : ℝ) + 1) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ ≤ max C_pref C_tail / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hbr := P.rho_branch2 m
      rw [← hn_eq] at hbr
      have hkm2 : k_ρ2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt2 : k_ρt2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := (hrho2 (P.k₂ + m) hkm2).2.2.2.1
      have h2 := (hrhott2 (P.k₂ + m) hkmt2).2.2.2.1
      have hce := shared_asympRhoBranch2_eq hT hb ha₁ ha₂ hd₁ (P.k₂ + m)
      have hinv := tail_inv_le_add_one (K_init := P.K_init) (k_b := P.k₂) (m := m) (by omega)
        (Or.inr hn_eq)
      calc
        ‖P.rho n - P.rhot n‖
            = ‖(L.rhoBranch2 (P.k₂ + m) - L.asympRhoBranch2 (P.k₂ + m)) -
                (Ltilde.rhoBranch2 (P.k₂ + m) - L.asympRhoBranch2 (P.k₂ + m))‖ := by
              rw [hbr.1, hbr.2.1]; ring_nf
        _ ≤ ‖L.rhoBranch2 (P.k₂ + m) - L.asympRhoBranch2 (P.k₂ + m)‖ +
              ‖Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)‖ := by
            rw [← hce]; exact norm_sub_le _ _
        _ ≤ (C_ρ2 + C_ρt2) * (1 / ((P.k₂ + m : ℕ) : ℝ)) := by
            have := add_le_add h1 h2; linarith [show (C_ρ2 + C_ρt2) * (1 / ((P.k₂ + m : ℕ) : ℝ)) =
              C_ρ2 / ((P.k₂ + m : ℕ) : ℝ) + C_ρt2 / ((P.k₂ + m : ℕ) : ℝ) by ring]
        _ ≤ (C_ρ2 + C_ρt2) * ((2 * (P.K_init : ℝ) + 4) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ C_tail / ((n : ℝ) + 1) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ ≤ max C_pref C_tail / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma shared_branch2_lead_mul_theta_sq (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) (k : ℕ) :
    let α := P.φ₁ - P.φ₂ + Real.pi / 2
    let leadL :=
      8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
          Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁) *
        Complex.exp (↑(2 * ↑k * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
          (↑(Real.cos α) + Complex.I * ↑(Real.sin α)))
    let leadLt :=
      8 / (Ltilde.omegaMinusL * Ltilde.omegaPlusL * ↑Ltilde.l₂) *
          Complex.exp (2 * Complex.I * shiftConstC2 Ltilde.a₁ Ltilde.a₂ Ltilde.d₁ Ltilde.l₂ *
            Ltilde.a₁ * ↑Ltilde.l₁) *
        Complex.exp (↑(2 * ↑k * Real.pi * P.r₁ * Ltilde.l₁ / (P.r₂ * Ltilde.l₂)) *
          (↑(Real.cos α) + Complex.I * ↑(Real.sin α)))
    let c₀ := ‖8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
      Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁)‖
    leadL = leadLt ∧ leadL ≠ 0 ∧
      ‖leadL‖ * (Real.exp (-((k : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
        Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 = c₀ := by
  intro α leadL leadLt c₀
  have hlead_eq : leadL = leadLt := by
    dsimp only [leadL, leadLt]
    rw [shared_omegaMinus_eq ha₁ ha₂ hd₁, shared_omegaPlus_eq ha₁ ha₂ hd₁,
      shared_l1_eq hb, shared_l2_eq hT hb, ha₁, ha₂, hd₁]
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
  have hlead_ne : leadL ≠ 0 := by
    dsimp only [leadL]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero hwm hwp) hl₂_ne)) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  refine ⟨hlead_eq, hlead_ne, ?_⟩
  have hexp_norm :
      ‖Complex.exp (↑(2 * ↑k * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
        (↑(Real.cos α) + Complex.I * ↑(Real.sin α)))‖ =
        Real.exp ((2 * (k : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) * Real.cos α) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hsq_exp :
      (Real.exp (-((k : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
        Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 =
        Real.exp (-(2 * (k : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂) * Real.cos α)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [alphaAngle_def]
    dsimp only [α]
    ring
  dsimp only [leadL, c₀]
  rw [norm_mul, hexp_norm, hsq_exp, mul_assoc, ← Real.exp_add]
  simp

/-- Asymptotic Weyl-residue difference bound
`‖P.Mseq k - P.Mtseq k‖ * (P.theta k) ^ 2 ≤ C / (k + 1)`. -/
theorem Mseq_sub_Mtseq_mul_theta_sq_asymp {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, ‖P.Mseq k - P.Mtseq k‖ * (P.theta k) ^ 2 ≤ C / ((k : ℝ) + 1) := by
  obtain ⟨km1, Cm1, hCm1, hm1⟩ := weylRes_branch1_asymptotics L
  obtain ⟨kmt1, Cmt1, hCmt1, hmt1⟩ := weylRes_branch1_asymptotics Ltilde
  obtain ⟨_, km2, Cm2, hCm2, hm2⟩ := weylRes_branch2_asymptotics L
    P.hr₂ P.hφ₂ P.hφ₁₂ P.hφ₁ P.ha₁_polar P.ha₂_polar
  have ha₁_t : Ltilde.a₁ = (P.r₁ : ℂ) * Complex.exp (Complex.I * (P.φ₁ : ℂ)) :=
    ha₁.symm.trans P.ha₁_polar
  have ha₂_t : Ltilde.a₂ = (P.r₂ : ℂ) * Complex.exp (Complex.I * (P.φ₂ : ℂ)) :=
    ha₂.symm.trans P.ha₂_polar
  obtain ⟨_, kmt2, Cmt2, hCmt2, hmt2⟩ := weylRes_branch2_asymptotics Ltilde
    P.hr₂ P.hφ₂ P.hφ₁₂ P.hφ₁ ha₁_t ha₂_t
  set c₀ := ‖8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
    Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁)‖
  set M_cut : ℕ := max (max km1 kmt1) (max km2 kmt2) + 1
  set N_pref : ℕ := P.K_init + 2 * M_cut + 2
  obtain ⟨C_pref, hC_pref, hpref⟩ :=
    finset_range_sup_le (K := N_pref) (fun k ↦ ‖P.Mseq k - P.Mtseq k‖ * (P.theta k) ^ 2)
      (fun _ ↦ by positivity)
  set C_tail : ℝ := ((Cm1 + Cmt1) + (Cm2 + Cmt2) * c₀) * (2 * (P.K_init : ℝ) + 4)
  have hC_tail : 0 ≤ C_tail := by positivity
  refine ⟨max C_pref C_tail, le_max_of_le_left hC_pref, fun n ↦ ?_⟩
  by_cases hn : n < N_pref
  · exact (hpref n hn).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨m, hm_ge, hn_eq | hn_eq⟩ := tail_branch_split hn
    · have hbr := P.rho_branch1 m
      rw [← hn_eq] at hbr
      have hlam_eq : P.lam n = L.lambdaBranch1 (P.k₁ + m) := by
        rw [← P.rho_sq n, hbr.1, L.lambdaBranch1_def]
      have hlamt_eq : P.lamt n = Ltilde.lambdaBranch1 (P.k₁ + m) := by
        rw [← P.rhot_sq n, hbr.2.1, Ltilde.lambdaBranch1_def]
      have hkm1 : km1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt1 : kmt1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := hm1 (P.k₁ + m) hkm1
      have h2 := hmt1 (P.k₁ + m) hkmt1
      have hconst : (2 : ℂ) / (L.a₁ ^ 2 * ↑L.l₁) = 2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁) := by
        rw [ha₁, shared_l1_eq hb]
      have hinv := tail_inv_le_add_one (K_init := P.K_init) (k_b := P.k₁) (m := m) (by omega)
        (Or.inl hn_eq)
      rw [P.Mseq_eq n, P.Mtseq_eq n, hlam_eq, hlamt_eq, hbr.2.2, one_pow, mul_one]
      calc
        ‖weylRes L (L.lambdaBranch1 (P.k₁ + m)) - weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m))‖
            = ‖(weylRes L (L.lambdaBranch1 (P.k₁ + m)) - 2 / (L.a₁ ^ 2 * ↑L.l₁)) -
                (weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m)) - 2 / (L.a₁ ^ 2 * ↑L.l₁))‖ := by
              ring_nf
        _ ≤ ‖weylRes L (L.lambdaBranch1 (P.k₁ + m)) - 2 / (L.a₁ ^ 2 * ↑L.l₁)‖ +
              ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m)) -
                2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁)‖ := by rw [← hconst]; exact norm_sub_le _ _
        _ ≤ (Cm1 + Cmt1) * (1 / ((P.k₁ + m : ℕ) : ℝ)) := by
            have := add_le_add h1 h2; linarith [show (Cm1 + Cmt1) * (1 / ((P.k₁ + m : ℕ) : ℝ)) =
              Cm1 / ((P.k₁ + m : ℕ) : ℝ) + Cmt1 / ((P.k₁ + m : ℕ) : ℝ) by ring]
        _ ≤ (Cm1 + Cmt1) * ((2 * (P.K_init : ℝ) + 4) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ C_tail / ((n : ℝ) + 1) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (Cm2 + Cmt2) * c₀ by positivity])
                (by positivity)) (by positivity)
        _ ≤ max C_pref C_tail / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hbr := P.rho_branch2 m
      rw [← hn_eq] at hbr
      have hlam_eq : P.lam n = L.lambdaBranch2 (P.k₂ + m) := by
        rw [← P.rho_sq n, hbr.1, L.lambdaBranch2_def]
      have hlamt_eq : P.lamt n = Ltilde.lambdaBranch2 (P.k₂ + m) := by
        rw [← P.rhot_sq n, hbr.2.1, Ltilde.lambdaBranch2_def]
      have hkm2 : km2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt2 : kmt2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := hm2 (P.k₂ + m) hkm2
      have h2 := hmt2 (P.k₂ + m) hkmt2
      obtain ⟨hlead_eq, hlead_ne, hlead_norm⟩ :=
        shared_branch2_lead_mul_theta_sq L Ltilde hT hb ha₁ ha₂ hd₁ P (P.k₂ + m)
      rw [Nat.cast_add] at hlead_norm
      set leadL :=
        8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
            Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁) *
          Complex.exp (↑(2 * ↑(P.k₂ + m) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
            (↑(Real.cos (P.φ₁ - P.φ₂ + Real.pi / 2)) +
              Complex.I * ↑(Real.sin (P.φ₁ - P.φ₂ + Real.pi / 2))))
      have h1' : ‖weylRes L (L.lambdaBranch2 (P.k₂ + m)) - leadL‖ ≤
          (Cm2 / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖ := by
        have hid : weylRes L (L.lambdaBranch2 (P.k₂ + m)) - leadL =
            (weylRes L (L.lambdaBranch2 (P.k₂ + m)) / leadL - 1) * leadL := by
          field_simp [hlead_ne]
        rw [hid, norm_mul]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h2' : ‖weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m)) - leadL‖ ≤
          (Cmt2 / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖ := by
        have hid : weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m)) - leadL =
            (weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m)) / leadL - 1) * leadL := by
          field_simp [hlead_ne]
        rw [hid, norm_mul]
        rw [hlead_eq]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have hinv := tail_inv_le_add_one (K_init := P.K_init) (k_b := P.k₂) (m := m) (by omega)
        (Or.inr hn_eq)
      rw [P.Mseq_eq n, P.Mtseq_eq n, hlam_eq, hlamt_eq, hbr.2.2]
      calc
        ‖weylRes L (L.lambdaBranch2 (P.k₂ + m)) - weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ +
          m))‖ *
            (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
              Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2
            ≤ (‖weylRes L (L.lambdaBranch2 (P.k₂ + m)) - leadL‖ +
                ‖weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m)) - leadL‖) *
                (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
                  Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 := by
              gcongr
              calc
                ‖weylRes L (L.lambdaBranch2 (P.k₂ + m)) -
                    weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m))‖
                    = ‖(weylRes L (L.lambdaBranch2 (P.k₂ + m)) - leadL) -
                        (weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m)) - leadL)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
        _ ≤ (((Cm2 + Cmt2) / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖) *
                (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
                  Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 := by
              gcongr
              have := add_le_add h1' h2'
              linarith [show ((Cm2 + Cmt2) / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖ =
                (Cm2 / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖ +
                  (Cmt2 / ((P.k₂ + m : ℕ) : ℝ)) * ‖leadL‖ by ring]
        _ = (Cm2 + Cmt2) * c₀ * (1 / ((P.k₂ + m : ℕ) : ℝ)) := by
              dsimp only [leadL] at *
              push_cast at hlead_norm ⊢
              rw [mul_assoc, hlead_norm]; ring
        _ ≤ (Cm2 + Cmt2) * c₀ * ((2 * (P.K_init : ℝ) + 4) / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ C_tail / ((n : ℝ) + 1) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Cm1 + Cmt1 by positivity])
                  (by positivity)) (by positivity)
        _ ≤ max C_pref C_tail / ((n : ℝ) + 1) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Asymptotic decay bound for `ξ_k = ‖ρ_k - ρ̃_k‖ + ‖M_k - M̃_k‖ θ_k² ≤ C / (k + 1)`. -/
theorem xiSeq_asymp_bound {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k ≤ C / ((k : ℝ) + 1) := by
  obtain ⟨C₁, hC₁, hρ⟩ := rho_sub_rhot_asymp hb ha₁ ha₂ hd₁ hT P
  obtain ⟨C₂, hC₂, hM⟩ := Mseq_sub_Mtseq_mul_theta_sq_asymp hT hb ha₁ ha₂ hd₁ P
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ ?_⟩
  rw [xiSeq_def, add_div]
  exact add_le_add (hρ k) (hM k)

/-- Uniform upper bound `‖P.Mseq k‖ * (P.theta k) ^ 2 ≤ C` and
`‖P.Mtseq k‖ * (P.theta k) ^ 2 ≤ C`. -/
theorem Mseq_mul_theta_sq_bound {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ,
      ‖P.Mseq k‖ * (P.theta k) ^ 2 ≤ C ∧ ‖P.Mtseq k‖ * (P.theta k) ^ 2 ≤ C := by
  obtain ⟨km1, Cm1, hCm1, hm1⟩ := weylRes_branch1_asymptotics L
  obtain ⟨kmt1, Cmt1, hCmt1, hmt1⟩ := weylRes_branch1_asymptotics Ltilde
  obtain ⟨_, km2, Cm2, hCm2, hm2⟩ := weylRes_branch2_asymptotics L
    P.hr₂ P.hφ₂ P.hφ₁₂ P.hφ₁ P.ha₁_polar P.ha₂_polar
  have ha₁_t : Ltilde.a₁ = (P.r₁ : ℂ) * Complex.exp (Complex.I * (P.φ₁ : ℂ)) :=
    ha₁.symm.trans P.ha₁_polar
  have ha₂_t : Ltilde.a₂ = (P.r₂ : ℂ) * Complex.exp (Complex.I * (P.φ₂ : ℂ)) :=
    ha₂.symm.trans P.ha₂_polar
  obtain ⟨_, kmt2, Cmt2, hCmt2, hmt2⟩ := weylRes_branch2_asymptotics Ltilde
    P.hr₂ P.hφ₂ P.hφ₁₂ P.hφ₁ ha₁_t ha₂_t
  set c₁ := ‖(2 : ℂ) / (L.a₁ ^ 2 * ↑L.l₁)‖
  set c₀ := ‖8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
    Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁)‖
  set M_cut : ℕ := max (max km1 kmt1) (max km2 kmt2) + 1
  set N_pref : ℕ := P.K_init + 2 * M_cut + 2
  set C_pref : ℝ := (Finset.range N_pref).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ (‖P.Mseq k‖ + ‖P.Mtseq k‖) * (P.theta k) ^ 2)
  have hC_pref : 0 ≤ C_pref := le_trans (by positivity) (Finset.le_sup'
    (fun k ↦ (‖P.Mseq k‖ + ‖P.Mtseq k‖) * (P.theta k) ^ 2)
    (Finset.mem_range.mpr (by omega : 0 < N_pref)))
  set C_tail : ℝ := (c₁ + Cm1 + Cmt1) + (1 + Cm2 + Cmt2) * c₀
  have hC_tail : 0 ≤ C_tail := by positivity
  refine ⟨max C_pref C_tail, le_max_of_le_left hC_pref, fun n ↦ ?_⟩
  by_cases hn : n < N_pref
  · have hle := Finset.le_sup' (fun k ↦ (‖P.Mseq k‖ + ‖P.Mtseq k‖) * (P.theta k) ^ 2)
      (Finset.mem_range.mpr hn)
    have h1 : ‖P.Mseq n‖ * (P.theta n) ^ 2 ≤ C_pref := by
      nlinarith [norm_nonneg (P.Mtseq n), sq_nonneg (P.theta n)]
    have h2 : ‖P.Mtseq n‖ * (P.theta n) ^ 2 ≤ C_pref := by
      nlinarith [norm_nonneg (P.Mseq n), sq_nonneg (P.theta n)]
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
  · obtain ⟨m, hm_ge, hn_eq | hn_eq⟩ := tail_branch_split hn
    · have hbr := P.rho_branch1 m
      rw [← hn_eq] at hbr
      have hlam_eq : P.lam n = L.lambdaBranch1 (P.k₁ + m) := by
        rw [← P.rho_sq n, hbr.1, L.lambdaBranch1_def]
      have hlamt_eq : P.lamt n = Ltilde.lambdaBranch1 (P.k₁ + m) := by
        rw [← P.rhot_sq n, hbr.2.1, Ltilde.lambdaBranch1_def]
      have hkm1 : km1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt1 : kmt1 ≤ P.k₁ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := hm1 (P.k₁ + m) hkm1
      have h2 := hmt1 (P.k₁ + m) hkmt1
      have hconst : (2 : ℂ) / (L.a₁ ^ 2 * ↑L.l₁) = 2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁) := by
        rw [ha₁, shared_l1_eq hb]
      have hk1 : (1 : ℝ) ≤ ((P.k₁ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₁ + m)
      rw [P.Mseq_eq n, P.Mtseq_eq n, hlam_eq, hlamt_eq, hbr.2.2, one_pow, mul_one, mul_one]
      have b1 : ‖weylRes L (L.lambdaBranch1 (P.k₁ + m))‖ ≤ c₁ + Cm1 := by
        have htri : ‖weylRes L (L.lambdaBranch1 (P.k₁ + m))‖ ≤
            ‖weylRes L (L.lambdaBranch1 (P.k₁ + m)) - 2 / (L.a₁ ^ 2 * ↑L.l₁)‖ + c₁ := by
          calc
            ‖weylRes L (L.lambdaBranch1 (P.k₁ + m))‖
                = ‖(weylRes L (L.lambdaBranch1 (P.k₁ + m)) - 2 / (L.a₁ ^ 2 * ↑L.l₁)) +
                    2 / (L.a₁ ^ 2 * ↑L.l₁)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        linarith [div_le_self hCm1 hk1]
      have b2 : ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m))‖ ≤ c₁ + Cmt1 := by
        have htri : ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m))‖ ≤
            ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m)) -
              2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁)‖ + c₁ := by
          calc
            ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m))‖
                = ‖(weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m)) -
                      2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁)) +
                    2 / (Ltilde.a₁ ^ 2 * ↑Ltilde.l₁)‖ := by ring_nf
            _ ≤ _ := by rw [← hconst]; exact norm_add_le _ _
        linarith [div_le_self hCmt1 hk1]
      have hc₀_nn : 0 ≤ c₀ := norm_nonneg _
      have h2_nn : 0 ≤ (1 + Cm2 + Cmt2) * c₀ := mul_nonneg (by linarith) hc₀_nn
      dsimp only [C_tail]
      exact ⟨(by linarith : ‖weylRes L (L.lambdaBranch1 (P.k₁ + m))‖ ≤
          (c₁ + Cm1 + Cmt1) + (1 + Cm2 + Cmt2) * c₀).trans (le_max_right _ _),
        (by linarith : ‖weylRes Ltilde (Ltilde.lambdaBranch1 (P.k₁ + m))‖ ≤
          (c₁ + Cm1 + Cmt1) + (1 + Cm2 + Cmt2) * c₀).trans (le_max_right _ _)⟩
    · have hbr := P.rho_branch2 m
      rw [← hn_eq] at hbr
      have hlam_eq : P.lam n = L.lambdaBranch2 (P.k₂ + m) := by
        rw [← P.rho_sq n, hbr.1, L.lambdaBranch2_def]
      have hlamt_eq : P.lamt n = Ltilde.lambdaBranch2 (P.k₂ + m) := by
        rw [← P.rhot_sq n, hbr.2.1, Ltilde.lambdaBranch2_def]
      have hkm2 : km2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have hkmt2 : kmt2 ≤ P.k₂ + m := by dsimp only [M_cut] at hm_ge; omega
      have h1 := hm2 (P.k₂ + m) hkm2
      have h2 := hmt2 (P.k₂ + m) hkmt2
      obtain ⟨hlead_eq, hlead_ne, hlead_norm⟩ :=
        shared_branch2_lead_mul_theta_sq L Ltilde hT hb ha₁ ha₂ hd₁ P (P.k₂ + m)
      rw [Nat.cast_add] at hlead_norm
      set leadL :=
        8 / (L.omegaMinusL * L.omegaPlusL * ↑L.l₂) *
            Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * ↑L.l₁) *
          Complex.exp (↑(2 * ↑(P.k₂ + m) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
            (↑(Real.cos (P.φ₁ - P.φ₂ + Real.pi / 2)) +
              Complex.I * ↑(Real.sin (P.φ₁ - P.φ₂ + Real.pi / 2))))
      have hk1 : (1 : ℝ) ≤ ((P.k₂ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₂ + m)
      have hb_fn : ∀ w : ℂ, ∀ Cw ≥ (0 : ℝ), ‖w / leadL - 1‖ ≤ Cw / ((P.k₂ + m : ℕ) : ℝ) →
          ‖w‖ ≤ (1 + Cw) * ‖leadL‖ := by
        intro w Cw hCw hw
        have hquot : ‖w / leadL‖ ≤ 1 + Cw := by
          have htri := norm_add_le (w / leadL - 1) 1
          rw [sub_add_cancel, norm_one] at htri
          linarith [div_le_self hCw hk1]
        rw [norm_div] at hquot
        have hpos : 0 < ‖leadL‖ := norm_pos_iff.mpr hlead_ne
        exact (div_le_iff₀ hpos).mp hquot
      have b1' := hb_fn (weylRes L (L.lambdaBranch2 (P.k₂ + m))) Cm2 hCm2 h1
      have b2' := hb_fn (weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m))) Cmt2 hCmt2
        (by rwa [← hlead_eq] at h2)
      rw [P.Mseq_eq n, P.Mtseq_eq n, hlam_eq, hlamt_eq, hbr.2.2]
      have hth_nn : 0 ≤ (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
          Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 := by positivity
      have b1 : ‖weylRes L (L.lambdaBranch2 (P.k₂ + m))‖ *
          (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
            Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 ≤ C_tail := by
        calc
          _ ≤ ((1 + Cm2) * ‖leadL‖) * _ := mul_le_mul_of_nonneg_right b1' hth_nn
          _ = (1 + Cm2) * c₀ := by
            dsimp only [leadL] at *; push_cast at hlead_norm ⊢; rw [mul_assoc, hlead_norm]
          _ ≤ C_tail := by
            have h0 : 0 ≤ c₁ + Cm1 + Cmt1 := by positivity
            have h1'' : 0 ≤ Cmt2 * c₀ := by positivity
            dsimp only [C_tail]; nlinarith
      have b2 : ‖weylRes Ltilde (Ltilde.lambdaBranch2 (P.k₂ + m))‖ *
          (Real.exp (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
            Real.cos (alphaAngle P.φ₁ P.φ₂))) ^ 2 ≤ C_tail := by
        calc
          _ ≤ ((1 + Cmt2) * ‖leadL‖) * _ := mul_le_mul_of_nonneg_right b2' hth_nn
          _ = (1 + Cmt2) * c₀ := by
            dsimp only [leadL] at *; push_cast at hlead_norm ⊢; rw [mul_assoc, hlead_norm]
          _ ≤ C_tail := by
            have h0 : 0 ≤ c₁ + Cm1 + Cmt1 := by positivity
            have h1'' : 0 ≤ Cm2 * c₀ := by positivity
            dsimp only [C_tail]; nlinarith
      exact ⟨b1.trans (le_max_right _ _), b2.trans (le_max_right _ _)⟩

/-! ### Part 2: Cauchy–FTC Disk Difference Helper and `θ_k`-Scaled `φ` Bounds -/

/-- For any entire function `g : ℂ → ℂ` bounded by `M` on `closedBall w₀ R` (`0 < R`),
`‖g w₁ - g w₀‖ ≤ (2 * M / R) * ‖w₁ - w₀‖` for every `w₁ ∈ closedBall w₀ (R / 2)`. -/
theorem norm_sub_le_of_ball_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w₀ w₁ : ℂ}
    {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M) (hw₁ : w₁ ∈ closedBall w₀ (R / 2))
    (hbound : ∀ z ∈ closedBall w₀ R, ‖g z‖ ≤ M) :
    ‖g w₁ - g w₀‖ ≤ (2 * M / R) * ‖w₁ - w₀‖ := by
  have hderiv_bound : ∀ z ∈ closedBall w₀ (R / 2), ‖deriv g z‖ ≤ 2 * M / R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsph : ∀ ζ ∈ sphere z (R / 2), ‖g ζ‖ ≤ M := by
      intro ζ hζ
      rw [mem_sphere_iff_norm] at hζ
      apply hbound
      rw [mem_closedBall, dist_eq_norm]
      have htri : ‖ζ - w₀‖ ≤ ‖ζ - z‖ + ‖z - w₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - w₀)
      linarith
    have hc_eq : deriv g z =
        (2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ := by
      have hcif := (hg.differentiableOn (s := closedBall z (R / 2))).deriv_eq_smul_circleIntegral
        (half_pos hR)
      have hne : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hcif, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hint_le : ‖(2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ‖ ≤
        (R / 2) * (M / (R / 2) ^ 2) := by
      refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (half_pos hR).le
        fun ζ hζ ↦ ?_
      have hζ_norm : ‖ζ - z‖ = R / 2 := mem_sphere_iff_norm.mp hζ
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hζ_norm, one_div]
      calc
        ((R / 2) ^ 2)⁻¹ * ‖g ζ‖ ≤ ((R / 2) ^ 2)⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hsph ζ hζ) (by positivity)
        _ = M / (R / 2) ^ 2 := (div_eq_inv_mul _ _).symm
    rw [hc_eq]
    calc
      ‖(2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ‖
          ≤ (R / 2) * (M / (R / 2) ^ 2) := hint_le
      _ = 2 * M / R := by
        have hR0 : R ≠ 0 := hR.ne'
        field_simp [hR0]
  let γ : ℝ → ℂ := fun t ↦ w₀ + (t : ℂ) * (w₁ - w₀)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall w₀ (R / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [γ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [mem_closedBall, dist_eq_norm] at hw₁
    nlinarith [ht.2, norm_nonneg (w₁ - w₀)]
  have hhasDeriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (γ s)) (deriv g (γ t) * (w₁ - w₀)) t := by
    intro t _
    have hγ_deriv : HasDerivAt γ (w₁ - w₀) t := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w₁ - w₀)
      have hid' := hid.const_add w₀
      dsimp only [γ]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hid'
    have hcomp := (hg.differentiableAt (x := γ t)).hasDerivAt.scomp t hγ_deriv
    simpa only [Function.comp_def, smul_eq_mul, mul_comm (w₁ - w₀)] using hcomp
  have hcont : Continuous (fun t : ℝ ↦ deriv g (γ t) * (w₁ - w₀)) := by
    have han : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg.analyticAt z
    have hdc : Continuous (deriv g) :=
      continuous_iff_continuousAt.mpr fun z ↦ (han.deriv z trivial).continuousAt
    have hγ_cont : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hdc.comp hγ_cont).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhasDeriv
    (hcont.continuousOn.intervalIntegrable)
  have hsub_eq : g w₁ - g w₀ = ∫ t in (0 : ℝ)..1, deriv g (γ t) * (w₁ - w₀) := by
    rw [hftc]
    simp [γ]
  rw [hsub_eq]
  calc
    ‖∫ t in (0 : ℝ)..1, deriv g (γ t) * (w₁ - w₀)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖deriv g (γ t) * (w₁ - w₀)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (2 * M / R) * ‖w₁ - w₀‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
          intervalIntegrable_const fun t ht ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hderiv_bound (γ t) (hγ_mem t ht)) (norm_nonneg _)
    _ = (2 * M / R) * ‖w₁ - w₀‖ := by simp

/-- Uniform `θ_k`-scaled exponential-growth disk bound on `expGrowthE L.a₁ z x` for all
`z ∈ closedBall (P.rhot k) (1 / 2)` and `x ∈ Icc 0 L.b`. -/
theorem theta_expGrowth_bound {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L.b, ‖expGrowthE L.a₁ z x‖ ≤ C * P.theta k := by
  let F := canonicalBirkhoffSectorFSS L
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨_, _, _, _, _, _, _⟩ := branch1_tail_properties L F rfl
  obtain ⟨_, M_imt1, _, him_bt1, _, _, _⟩ := branch1_tail_properties Ltilde Ft ha₁.symm
  obtain ⟨k_ρt1, _, _, _⟩ := rhoBranch1_asymptotics Ltilde Ft
  obtain ⟨k_ρt2, C_ρt2, hC_ρt2, hrhott2⟩ := rhoBranch2_asymptotics Ltilde Ft
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  set margin : ℝ := Real.exp ((1 / 2) * ‖L.a₁‖ * L.b)
  set N_pref : ℕ := P.K_init + 2 * (max k_ρt1 k_ρt2 + 1) + 2
  set C_pref : ℝ := (Finset.range N_pref).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ margin * Real.exp (|(P.rhot k * L.a₁).im| * L.b) / P.theta k)
  have hth0 : 0 < P.theta 0 := P.theta_pos 0
  have hC_pref : 0 ≤ C_pref := le_trans (by positivity) (Finset.le_sup'
    (fun (k : ℕ) ↦ margin * Real.exp (|(P.rhot k * L.a₁).im| * L.b) / P.theta k)
    (Finset.mem_range.mpr (by omega : 0 < N_pref)))
  set C_b1 : ℝ := margin * Real.exp (M_imt1 * L.b)
  set C_b2 : ℝ := margin * Real.exp ((|(C₂ * L.a₁).im| + C_ρt2 * ‖L.a₁‖) * L.b)
  set C_all : ℝ := max C_pref (max C_b1 C_b2)
  have hC_all : 0 ≤ C_all := le_trans hC_pref (le_max_left _ _)
  refine ⟨C_all, hC_all, fun n z hz x hx ↦ ?_⟩
  have hz_im : |(z * L.a₁).im| ≤ |(P.rhot n * L.a₁).im| + (1 / 2) * ‖L.a₁‖ := by
    have hdiff : z * L.a₁ = P.rhot n * L.a₁ + (z - P.rhot n) * L.a₁ := by ring
    rw [hdiff, Complex.add_im]
    rw [mem_closedBall, dist_eq_norm] at hz
    have h2 : |((z - P.rhot n) * L.a₁).im| ≤ (1 / 2) * ‖L.a₁‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg L.a₁)
    exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
  have hexp_z : ‖expGrowthE L.a₁ z x‖ ≤ margin * Real.exp (|(P.rhot n * L.a₁).im| * L.b) := by
    rw [norm_expGrowthE]
    have hmul : |(z * L.a₁).im| * x ≤ |(P.rhot n * L.a₁).im| * L.b + (1 / 2) * ‖L.a₁‖ * L.b := by
      calc
        |(z * L.a₁).im| * x ≤ (|(P.rhot n * L.a₁).im| + (1 / 2) * ‖L.a₁‖) * L.b :=
          mul_le_mul hz_im hx.2 hx.1 (by positivity)
        _ = _ := by ring
    calc
      Real.exp (|(z * L.a₁).im| * x)
          ≤ Real.exp ((1 / 2) * ‖L.a₁‖ * L.b + |(P.rhot n * L.a₁).im| * L.b) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = margin * Real.exp (|(P.rhot n * L.a₁).im| * L.b) := Real.exp_add _ _
  by_cases hn : n < N_pref
  · have hsup := Finset.le_sup'
      (fun (k : ℕ) ↦ margin * Real.exp (|(P.rhot k * L.a₁).im| * L.b) / P.theta k)
      (Finset.mem_range.mpr hn)
    have hth_pos : 0 < P.theta n := P.theta_pos n
    have hle_pref : margin * Real.exp (|(P.rhot n * L.a₁).im| * L.b) ≤ C_pref * P.theta n :=
      (div_le_iff₀ hth_pos).mp hsup
    exact hexp_z.trans (hle_pref.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hth_pos.le))
  · push Not at hn
    set d : ℕ := n - P.K_init
    have hd_ge : 2 * (max k_ρt1 k_ρt2 + 1) + 2 ≤ d := by omega
    set m : ℕ := d / 2
    have hm_ge : max k_ρt1 k_ρt2 + 1 ≤ m := by omega
    by_cases hev : d % 2 = 0
    · have hn_eq : n = P.K_init + 2 * m := by omega
      have hbr := P.rho_branch1 m
      rw [← hn_eq] at hbr
      have him_le : |(P.rhot n * L.a₁).im| ≤ M_imt1 := by
        rw [hbr.2.1]; exact him_bt1 (P.k₁ + m)
      have hexp_le : Real.exp (|(P.rhot n * L.a₁).im| * L.b) ≤ Real.exp (M_imt1 * L.b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right him_le L.hb_pos.le)
      calc
        ‖expGrowthE L.a₁ z x‖ ≤ margin * Real.exp (|(P.rhot n * L.a₁).im| * L.b) := hexp_z
        _ ≤ C_b1 * P.theta n := by
          rw [hbr.2.2, mul_one]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ C_all * P.theta n :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (P.theta_pos n).le
    · have hn_eq : n = P.K_init + 2 * m + 1 := by omega
      have hbr := P.rho_branch2 m
      rw [← hn_eq] at hbr
      have hk_ge : k_ρt2 ≤ P.k₂ + m := by omega
      have hρ_err := (hrhott2 (P.k₂ + m) hk_ge).2.2.2.1
      have hk1 : (1 : ℝ) ≤ ((P.k₂ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₂ + m)
      have hρ_err1 : ‖Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)‖ ≤ C_ρt2 :=
        hρ_err.trans (div_le_self hC_ρt2 hk1)
      have hce : Ltilde.asympRhoBranch2 (P.k₂ + m) =
          ↑(P.k₂ + m) * ↑Real.pi / (↑P.r₂ * ↑L.l₂) * Complex.exp (Complex.I * ↑(-P.φ₂)) + C₂ := by
        rw [Ltilde.asympRhoBranch2_eq_polar P.hr₂ (ha₂.symm.trans P.ha₂_polar) (φ₁ := P.φ₁),
          sectorTheta_zero]
        congr 1
        · rw [shared_l2_eq hT hb]
        · rw [← ha₁, ← ha₂, ← hd₁, ← shared_l2_eq hT hb]
      have hmul_a1 : Ltilde.asympRhoBranch2 (P.k₂ + m) * L.a₁ =
          ((↑(P.k₂ + m) * Real.pi * P.r₁ / (P.r₂ * L.l₂) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ↑(P.φ₁ - P.φ₂)) + C₂ * L.a₁ := by
        rw [hce, add_mul, P.ha₁_polar]
        congr 1
        have hr2_ne : (P.r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hr₂.ne'
        have hl2_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
        calc
          ↑(P.k₂ + m) * ↑Real.pi / (↑P.r₂ * ↑L.l₂) * Complex.exp (Complex.I * ↑(-P.φ₂)) *
              (↑P.r₁ * Complex.exp (Complex.I * ↑P.φ₁))
              = (↑(P.k₂ + m) * ↑Real.pi * ↑P.r₁ / (↑P.r₂ * ↑L.l₂)) *
                  (Complex.exp (Complex.I * ↑(-P.φ₂)) * Complex.exp (Complex.I * ↑P.φ₁)) := by
                field_simp [hr2_ne, hl2_ne]
          _ = _ := by
              rw [← Complex.exp_add]; push_cast; congr 2; ring
      have him_c : (Ltilde.asympRhoBranch2 (P.k₂ + m) * L.a₁).im =
          -((P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂)) * Real.cos (alphaAngle P.φ₁ P.φ₂) +
            (C₂ * L.a₁).im := by
        rw [hmul_a1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_comm Complex.I, Complex.exp_mul_I]
        have hsin : (Complex.cos ↑(P.φ₁ - P.φ₂) + Complex.sin ↑(P.φ₁ - P.φ₂) * Complex.I).im =
            Real.sin (P.φ₁ - P.φ₂) := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im,
            Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
          ring
        rw [hsin, cos_alphaAngle]
        push_cast
        ring
      have hcos_neg := cos_alphaAngle_neg P.hφ₂ P.hφ₁₂ P.hφ₁
      have him_abs_c : |(Ltilde.asympRhoBranch2 (P.k₂ + m) * L.a₁).im| ≤
          -((P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂)) * Real.cos (alphaAngle P.φ₁ P.φ₂) +
            |(C₂ * L.a₁).im| := by
        rw [him_c]
        have hnn : 0 ≤ -((P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂)) *
            Real.cos (alphaAngle P.φ₁ P.φ₂) := by
          have h1 : 0 ≤ (P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂) := by
            have := P.hr₁.le; have := P.hr₂; have := L.hl₂_pos; positivity
          nlinarith
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hnn])
      have him_le : |(P.rhot n * L.a₁).im| ≤
          -((P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂)) * Real.cos (alphaAngle P.φ₁ P.φ₂) +
            |(C₂ * L.a₁).im| + C_ρt2 * ‖L.a₁‖ := by
        rw [hbr.2.1]
        have hdiff : Ltilde.rhoBranch2 (P.k₂ + m) * L.a₁ =
            Ltilde.asympRhoBranch2 (P.k₂ + m) * L.a₁ +
              (Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)) * L.a₁ := by ring
        have herr : |((Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)) *
            L.a₁).im| ≤ C_ρt2 * ‖L.a₁‖ := by
          refine (Complex.abs_im_le_norm _).trans ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hρ_err1 (norm_nonneg L.a₁)
        rw [hdiff, Complex.add_im]
        linarith [abs_add_le (Ltilde.asympRhoBranch2 (P.k₂ + m) * L.a₁).im
          ((Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)) * L.a₁).im]
      have hmul_b : |(P.rhot n * L.a₁).im| * L.b ≤
          -((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
            Real.cos (alphaAngle P.φ₁ P.φ₂) +
          (|(C₂ * L.a₁).im| + C_ρt2 * ‖L.a₁‖) * L.b := by
        have hb_eq : L.b = L.l₁ := L.l₁_def.symm
        calc
          |(P.rhot n * L.a₁).im| * L.b
              ≤ (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ / (P.r₂ * L.l₂)) *
                  Real.cos (alphaAngle P.φ₁ P.φ₂) +
                  (|(C₂ * L.a₁).im| + C_ρt2 * ‖L.a₁‖)) * L.b :=
                mul_le_mul_of_nonneg_right (by linarith) L.hb_pos.le
          _ = _ := by rw [hb_eq]; ring
      calc
        ‖expGrowthE L.a₁ z x‖ ≤ margin * Real.exp (|(P.rhot n * L.a₁).im| * L.b) := hexp_z
        _ ≤ margin * Real.exp
            (-((P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂)) *
              Real.cos (alphaAngle P.φ₁ P.φ₂) +
            (|(C₂ * L.a₁).im| + C_ρt2 * ‖L.a₁‖) * L.b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_b) (by positivity)
        _ = C_b2 * P.theta n := by rw [Real.exp_add, hbr.2.2]; dsimp only [C_b2]; ring
        _ ≤ C_all * P.theta n :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (P.theta_pos n).le

/-- Uniform `θ_k`-scaled disk bound on `L₀.phiLeft (z ^ 2) x` for any regular operator `L₀`
sharing `(b, a₁)` with `L` and `Ltilde`. -/
theorem phiLeft_ball_theta_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiLeft (z ^ 2) x‖ ≤ C * P.theta k := by
  obtain ⟨C_φ, hC_φ, hphi⟩ := phi_expGrowth_bound_left L₀ (canonicalBirkhoffSectorFSS L₀)
  obtain ⟨C_e, hC_e, hexp⟩ := theta_expGrowth_bound hT hb ha₁ ha₂ hd₁ P
  refine ⟨C_φ * C_e, mul_nonneg hC_φ.le hC_e, fun k z hz x hx ↦ ?_⟩
  have h1 := hphi z x hx
  have h2 := hexp k hz x (by rwa [hb₀] at hx)
  rw [← ha₁₀] at h2
  calc
    ‖L₀.phiLeft (z ^ 2) x‖ ≤ C_φ * ‖expGrowthE L₀.a₁ z x‖ := h1
    _ ≤ C_φ * (C_e * P.theta k) := mul_le_mul_of_nonneg_left h2 hC_φ.le
    _ = (C_φ * C_e) * P.theta k := by ring

end Papers.arxiv_2402_05697
