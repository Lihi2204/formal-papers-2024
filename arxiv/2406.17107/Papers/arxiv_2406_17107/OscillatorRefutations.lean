module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.OscillatorCounterexample
public import Papers.arxiv_2406_17107.SoundLemmas

/-!
# Formal Refutations of Asymptotic Convergence Claims (`arXiv:2406.17107`)

Uses the bounded-multiplier oscillator trajectory family (`OscillatorCounterexample.lean`) to prove
formal zero-`sorry`, standard-Lean-axioms counterexample refutations of the asymptotic convergence
and KKT limit-point claims for both PLADA (`alg:plada`) and PPALA (`alg:ppala`) in
Moon–Kim–Chandra–Brinton–Hashemi (*Beyond Convexity: Proximal-Perturbed Lagrangian Methods for
Efficient Functional Constrained Optimization*, `arXiv:2406.17107`, 2025-10-28):

- `oscPLADA_midCycle_witness`, `oscPPALA_midCycle_witness`: infinitely often, the iterates cross
  through `s_{k_mid} ∈ [-1/2, 1/2]` where `|D_{k_mid}| ≥ 7.78`, producing a KKT stationarity
  residual `≥ 1/2`.
- `oscPLADA_posPeak_witness`, `oscPPALA_posPeak_witness`: infinitely often, `x_k = e₁` (`s_k = 1`)
  and `D_k ≥ 7.78`, giving `‖λ_k - μ_k‖ ≥ √2`, primal feasibility violation `‖[g(x_k)]^+‖ = 1`,
  `λ_k(0) ≥ 19`, `⟪λ_k, g(x_k)⟫ ≥ 9`, and componentwise complementary slackness sum `≥ 19`.
- `oscPPALA_ppal_nonconvergent`, `refute_lem_lagrangian_convergence`: `ℒ_ρ(w_k)` oscillates by
  `> 12` infinitely often, refuting `lem_ppal_decrease_converge` Part (b)
  (`lem_lagrangian_convergence`, `arxiv.tex:1257-1259`).
- `refute_lem_primal_convergence_plada_part2`, `refute_lem_stationarity_ppala_part2`: refutations
  of the limit-point stationarity claims (`arxiv.tex:307`, `481`).
- `refute_lem_feasibility_plada`, `refute_lem_feasibility_ppala`: refutations of
  `lim_{k → ∞} ‖λ_k - μ_k‖ = 0` and limit-point primal feasibility (`arxiv.tex:325-329`,
  `510-517`).
- `refute_lem_complementary_slackness_plada`, `refute_lem_complementary_slackness_ppala`:
  refutations of limit-point complementary slackness `bar_λᵀ g(bar_x) = 0` (`arxiv.tex:335-337`,
  `523-525`).
- `refute_thm_KKT_plada`, `refute_thm_kkt_ppala`: refutations of the main asymptotic KKT
  limit-point convergence theorems (`arxiv.tex:339-341`, `527-529`).
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section OscSystems

private noncomputable def vec1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

@[simp]
private theorem vec1_apply (s : ℝ) (i : Fin 1) : vec1 s i = s := rfl

private theorem oscProb_r_of_mem {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Set.Icc (-1 : ℝ) 1) :
    oscProb.r x = 0 := by
  rw [oscProb_r_eq, Optimization.erealIndicator_of_mem (mem_oscBox_iff.mpr hx)]

private noncomputable def oscPLADASys : OscXSys where
  s k := (oscPLADASeq k).x 0
  D k := (oscPLADASeq k).mu 0 - (oscPLADASeq k).mu 1
  pert k := (1 / 10 : ℝ) * (oscPLADASeq k).lam 2
  sig k := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k)
    (oscPLADASeq k).lam (oscPLADASeq k).mu
  a := 5 / 4
  eps := 1 / 10
  T_exit := 99 / 10
  T_hi := 103 / 10
  hs_mem k := (oscPLADASeq_inv k).hs_mem
  hD_succ k := (oscPLADASeq_step_coords k).2.1
  hs_succ k := (oscPLADASeq_step_coords k).1
  hpert_bd k := by
    have hb := oscInv_bounds (Or.inl rfl) (oscPLADASeq_inv k)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hb.hl2]
  hsig_bd k := by
    rw [pladaSigma_def, pladaDelta_def]
    exact ⟨le_min (by norm_num) (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩
  hsig_div k0 S := oscPLADASeq_sig_div k0 S
  ha1 := ⟨by norm_num, by norm_num⟩
  heps := ⟨by norm_num, by norm_num⟩
  hstay := by norm_num
  hstep_hi := by norm_num
  hstep_9 := by norm_num
  hstep_half := by norm_num
  hno_overshoot := by norm_num
  hT_ge := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def oscPPALASys : OscXSys where
  s k := (oscPPALASeq (k + 1)).x 0
  D k := (oscPPALASeq (k + 1)).mu 0 - (oscPPALASeq (k + 1)).mu 1
  pert k := (1 / 10 : ℝ) * (2 * (oscPPALASeq (k + 1)).lam 2 - (oscPPALASeq (k + 1)).mu 2)
  sig k := ppalaSigma (ppalaDelta 10000 1 (k + 1))
    (oscPPALASeq (k + 1)).lam (oscPPALASeq (k + 1)).mu
  a := 6 / 5
  eps := 3 / 20
  T_exit := 39 / 5
  T_hi := 83 / 10
  hs_mem k := (oscPPALASeq_inv_succ k).hs_mem
  hD_succ k := (oscPPALASeq_step_coords k).2.1
  hs_succ k := (oscPPALASeq_step_coords k).1
  hpert_bd k := by
    have hb := oscInv_bounds (Or.inr rfl) (oscPPALASeq_inv_succ k)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hb.h2l2]
  hsig_bd k := by
    rw [ppalaSigma_def, ppalaDelta_q_one]
    have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hd : 1 / (10000 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨div_nonneg (one_div_nonneg.mpr (by positivity)) (by positivity),
      le_trans (div_le_self (by positivity)
        (by linarith [sq_nonneg ‖(oscPPALASeq (k + 1)).lam - (oscPPALASeq (k + 1)).mu‖])) hd⟩
  hsig_div k0 S := oscPPALASeq_sig_div k0 S
  ha1 := ⟨by norm_num, by norm_num⟩
  heps := ⟨by norm_num, by norm_num⟩
  hstay := by norm_num
  hstep_hi := by norm_num
  hstep_9 := by norm_num
  hstep_half := by norm_num
  hno_overshoot := by norm_num
  hT_ge := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem oscX_cycle_step (sys : OscXSys) {k0 : ℕ}
    (hs0 : sys.s k0 = 1) (hD0 : sys.D k0 ≤ sys.T_exit) :
    ∃ k1 k2 k_mid k3 k1_neg k2_neg k0' : ℕ,
      k0 ≤ k1 ∧ k1 < k2 ∧ k2 ≤ k_mid ∧ k_mid < k3 ∧ k3 ≤ k1_neg ∧
      k1_neg < k2_neg ∧ k2_neg ≤ k0' ∧ k0' ≤ k2_neg + 58 ∧
      (∀ k ∈ Finset.Ico k0 k1, sys.s k = 1) ∧
      sys.s k1 = 1 ∧ sys.T_exit < sys.D k1 ∧
      (∀ k ∈ Finset.Ico k1 k2, 9 / 10 < sys.s k) ∧
      ∑ k ∈ Finset.Ico k1 k2, sys.sig k ≤ 17 / 60 ∧ k3 ≤ k2 + 58 ∧
      sys.s k_mid ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      sys.T_exit - 1 / 50 ≤ sys.D k_mid ∧
      sys.s k3 = -1 ∧ sys.T_exit - 1 / 50 ≤ sys.D k3 ∧ sys.D k3 ≤ sys.T_hi + 1 / 20 ∧
      (∀ k ∈ Finset.Ico k3 (k1_neg + 1), sys.s k = -1) ∧
      sys.T_exit - 1 / 50 < ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k ∧
      (∀ k ∈ Finset.Ico k1_neg k2_neg, sys.s k < -(9 / 10 : ℝ)) ∧
      ∑ k ∈ Finset.Ico k1_neg k2_neg, sys.sig k ≤ 17 / 60 ∧
      sys.s k0' = 1 ∧ sys.D k0' ≤ -(sys.T_exit - 1 / 50) := by
  obtain ⟨k1, k2, k_mid, k3, hk01, hk12, hk2m, hkm3, hmk2, hk3m, hk0_k1, hsk1, hDk1, _,
    hk1_k2, hsig12, _, _, hsm, hDm1, _, hsk3, hDk3_1, hDk3_2⟩ :=
    oscX_cross_pos_to_neg sys hs0 hD0
  have hkm_lt_k3 : k_mid < k3 := by
    rcases eq_or_lt_of_le hkm3 with heq | hlt
    · rw [← heq] at hsk3; linarith [hsm.1]
    · exact hlt
  have hD_neg_le : sys.neg.D k3 ≤ sys.neg.T_exit := by
    rw [sys.neg_D, sys.neg_T_exit]; linarith [sys.hT_ge.1, sys.hT_ge.2.1, hDk3_1]
  obtain ⟨k1_neg, k2_neg, k_mid', k0', hk3_1, hk12', hk2m', hkm3', hmk2', hk3m',
    hk3_k1n, hsk1n, hDk1n, _, hk1n_k2n, hsig12n, _, _, _, _, _, hsk0', hDk0_1', _⟩ :=
    oscX_cross_pos_to_neg sys.neg (by rw [sys.neg_s, hsk3]; ring) hD_neg_le
  rw [sys.neg_s] at hsk1n hsk0'
  rw [sys.neg_D, sys.neg_T_exit] at hDk1n hDk0_1'
  have hs_neg_dwell : ∀ k ∈ Finset.Ico k3 (k1_neg + 1), sys.s k = -1 := by
    intro k hk; rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk.2) with rfl | hlt
    · linarith
    · have h1 := (hk3_k1n k (Finset.mem_Ico.mpr ⟨hk.1, hlt⟩)).1
      rw [sys.neg_s] at h1; linarith
  have hsum_neg : sys.T_exit - 1 / 50 < ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k := by
    have hd := oscX_D_sum_eq sys hk3_1
    have hcongr : ∑ k ∈ Finset.Ico k3 k1_neg, 2 * sys.sig k * sys.s k =
        -(2 * ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k) := by
      have h1 : ∀ k ∈ Finset.Ico k3 k1_neg, 2 * sys.sig k * sys.s k = (-2) * sys.sig k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [hs_neg_dwell k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      ring
    linarith [sys.hT_ge.1]
  refine ⟨k1, k2, k_mid, k3, k1_neg, k2_neg, k0', hk01, hk12, hk2m, hkm_lt_k3, hk3_1,
    hk12', by omega, by omega, fun k hk ↦ (hk0_k1 k hk).1, hsk1, hDk1,
    fun k hk ↦ (hk1_k2 k hk).1, hsig12, by omega, hsm, hDm1, hsk3, hDk3_1, hDk3_2,
    hs_neg_dwell, hsum_neg, ?_, hsig12n, by linarith, by linarith⟩
  intro k hk
  have h1 := (hk1n_k2n k hk).1
  rw [sys.neg_s] at h1; linarith

theorem oscX_infinitely_often (sys : OscXSys)
    (hs0 : sys.s 0 = 1) (hD0 : sys.D 0 ≤ sys.T_exit) (K : ℕ) :
    ∃ k1 k_mid k3 : ℕ, K ≤ k1 ∧ k1 < k_mid ∧ k_mid < k3 ∧
      sys.s k1 = 1 ∧ sys.T_exit < sys.D k1 ∧
      sys.s k_mid ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      sys.T_exit - 1 / 50 ≤ sys.D k_mid ∧
      sys.s k3 = -1 ∧ sys.T_exit - 1 / 50 ≤ sys.D k3 := by
  have hstep_gen : ∀ n : ℕ, ∃ k0 : ℕ, n ≤ k0 ∧ sys.s k0 = 1 ∧ sys.D k0 ≤ sys.T_exit := fun n ↦ by
    induction n with
    | zero => exact ⟨0, le_rfl, hs0, hD0⟩
    | succ m ih =>
      rcases ih with ⟨k0, hm, hsk0, hDk0⟩
      obtain ⟨k1, _, _, k3, _, _, k0', hk01, _, _, hmk3, hk3_1, hk12', hk20', _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsk0', hDk0'⟩ :=
        oscX_cycle_step sys hsk0 hDk0
      exact ⟨k0', by omega, hsk0', by linarith [sys.hT_ge.1, sys.hT_ge.2.1]⟩
  obtain ⟨k0, hk0_K, hsk0, hDk0⟩ := hstep_gen K
  obtain ⟨k1, k2, k_mid, k3, _, _, _, hk01, hk12, hk2m, hkm3, _, _, _, _,
    _, hsk1, hDk1, _, _, _, hsm, hDm1, hsk3, hDk3_1, _, _, _, _, _, _, _⟩ :=
    oscX_cycle_step sys hsk0 hDk0
  exact ⟨k1, k_mid, k3, by omega, by omega, hkm3, hsk1, hDk1, hsm, hDm1, hsk3, hDk3_1⟩

private theorem oscInv_posPeak_residuals {fl : ℝ} {w : AlgoState 1 3}
    (hw : OscInv fl w) (hs1 : w.x 0 = 1) (hD_ge : 7 ≤ w.mu 0 - w.mu 1) :
    Real.sqrt 2 ≤ ‖w.lam - w.mu‖ ∧
      ‖posPartVec (oscProb.g w.x)‖ = 1 ∧
      19 ≤ w.lam 0 ∧
      9 ≤ ⟪w.lam, oscProb.g w.x⟫_ℝ ∧
      19 ≤ ∑ j : Fin 3, |w.lam j * oscProb.g w.x j| := by
  have hg := oscProb_g_apply w.x
  have hl0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw.hlam
  have hl1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw.hlam
  have hl2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw.hlam
  simp only [PiLp.add_apply, hg.1, hg.2.1, hg.2.2, hw.hu0, hw.hu1, add_zero, hs1] at hl0 hl1 hl2
  have hl0_ge : 19 ≤ w.lam 0 := by linarith [hw.hmu_sum]
  have hdiff_lb : Real.sqrt 2 ≤ ‖w.lam - w.mu‖ := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Real.sq_sqrt (by norm_num)]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hl0, hl1, hl2]
    nlinarith [sq_nonneg (w.u 2)]
  have hfeas : ‖posPartVec (oscProb.g w.x)‖ = 1 := by
    have hsq1 : ‖posPartVec (oscProb.g w.x)‖ ^ 2 = 1 := by
      rw [norm_posPartVec_sq, Fin.sum_univ_three, hg.1, hg.2.1, hg.2.2, hs1]
      norm_num
    exact (sq_eq_one_iff.mp hsq1).resolve_right
      (by linarith [norm_nonneg (posPartVec (oscProb.g w.x))])
  have hinner : 9 ≤ ⟪w.lam, oscProb.g w.x⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hg.1, hg.2.1, hg.2.2, hs1]
    linarith
  have hcomp : 19 ≤ ∑ j : Fin 3, |w.lam j * oscProb.g w.x j| := by
    rw [Fin.sum_univ_three, hg.1, hs1, mul_one, abs_of_nonneg (by linarith)]
    linarith [abs_nonneg (w.lam 1 * oscProb.g w.x 1), abs_nonneg (w.lam 2 * oscProb.g w.x 2)]
  exact ⟨hdiff_lb, hfeas, hl0_ge, hinner, hcomp⟩

private theorem oscMidCycle_stationarity_of_closed {w : AlgoState 1 3}
    (hs_mem : w.x 0 ∈ Set.Icc (-1 : ℝ) 1) (hu0 : w.u 0 = 0) (hu1 : w.u 1 = 0)
    (hlam : w.lam = w.mu + (oscProb.g w.x + w.u)) (hl2 : |w.lam 2| ≤ 1)
    (hs_mid : w.x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hD_lo : (389 / 50 : ℝ) ≤ |w.mu 0 - w.mu 1|) :
    ∀ v ∈ convexSubdiff oscProb.r w.x, ∀ wg ∈ subgradMulSet oscProb.g w.x w.lam,
      1 / 2 ≤ ‖∇ oscProb.f w.x + v + wg‖ := by
  have hg := oscProb_g_apply w.x
  have hl0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hlam
  have hl1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hlam
  simp only [PiLp.add_apply, hg.1, hg.2.1, hu0, hu1, add_zero] at hl0 hl1
  intro v hv wg hwg
  rw [subgradMulSet_eq_singleton_of_contDiffAt w.lam (fun j ↦ oscProb_g_comp_contDiffAt j w.x),
    Set.mem_singleton_iff, ← smoothJacobianTransposeMul_def] at hwg
  rw [hwg]
  have hv0 : v 0 = 0 := by
    rw [mem_convexSubdiff_iff, oscProb_r_of_mem hs_mem] at hv
    have hp1 : w.x + vec1 (1 / 4 : ℝ) ∈ oscBox := by
      rw [mem_oscBox_iff]; simp only [PiLp.add_apply, vec1_apply]
      exact ⟨by linarith [hs_mid.1], by linarith [hs_mid.2]⟩
    have hm1 : w.x + vec1 (-(1 / 4 : ℝ)) ∈ oscBox := by
      rw [mem_oscBox_iff]; simp only [PiLp.add_apply, vec1_apply]
      exact ⟨by linarith [hs_mid.1], by linarith [hs_mid.2]⟩
    have hle1 := hv.2.2 (w.x + vec1 (1 / 4 : ℝ))
    have hle2 := hv.2.2 (w.x + vec1 (-(1 / 4 : ℝ)))
    rw [oscProb_r_of_mem (mem_oscBox_iff.mp hp1), add_sub_cancel_left, ← EReal.coe_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle1
    rw [oscProb_r_of_mem (mem_oscBox_iff.mp hm1), add_sub_cancel_left, ← EReal.coe_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle2
    have hi1 : ⟪vec1 (1 / 4 : ℝ), v⟫_ℝ = (1 / 4 : ℝ) * v 0 := by
      rw [PiLp.inner_apply]; simp [vec1, mul_comm]
    have hi2 : ⟪vec1 (-(1 / 4 : ℝ)), v⟫_ℝ = -(1 / 4 : ℝ) * v 0 := by
      rw [PiLp.inner_apply]; simp [vec1]; ring
    linarith
  have hnorm_ge : |(∇ oscProb.f w.x + v + smoothJacobianTransposeMul oscProb.g w.x w.lam) 0| ≤
      ‖∇ oscProb.f w.x + v + smoothJacobianTransposeMul oscProb.g w.x w.lam‖ := by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hcoord : (∇ oscProb.f w.x + v + smoothJacobianTransposeMul oscProb.g w.x w.lam) 0 =
      (w.mu 0 - w.mu 1) - 10 * w.x 0 + (1 / 10 : ℝ) * w.lam 2 := by
    simp only [PiLp.add_apply, oscProb_f_grad_apply, oscProb_smoothJacobian_apply, hv0, hl0, hl1]
    ring
  have hcoord_abs :
      1 / 2 ≤ |(w.mu 0 - w.mu 1) - 10 * w.x 0 + (1 / 10 : ℝ) * w.lam 2| := by
    have htri : |w.mu 0 - w.mu 1| - |10 * w.x 0 - (1 / 10 : ℝ) * w.lam 2| ≤
        |(w.mu 0 - w.mu 1) - 10 * w.x 0 + (1 / 10 : ℝ) * w.lam 2| := by
      have h1 := abs_sub_abs_le_abs_sub (w.mu 0 - w.mu 1) (10 * w.x 0 - (1 / 10 : ℝ) * w.lam 2)
      rwa [show (w.mu 0 - w.mu 1) - (10 * w.x 0 - (1 / 10 : ℝ) * w.lam 2) =
        (w.mu 0 - w.mu 1) - 10 * w.x 0 + (1 / 10 : ℝ) * w.lam 2 by ring] at h1
    have hpert : |10 * w.x 0 - (1 / 10 : ℝ) * w.lam 2| ≤ 51 / 10 := by
      have h1 : |10 * w.x 0 - (1 / 10 : ℝ) * w.lam 2| ≤
          |10 * w.x 0| + |(1 / 10 : ℝ) * w.lam 2| :=
        abs_sub _ _
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)] at h1
      linarith [(abs_le.mpr hs_mid : |w.x 0| ≤ 1 / 2), hl2]
    linarith [htri, hpert, hD_lo]
  rw [← hcoord] at hcoord_abs
  exact le_trans hcoord_abs hnorm_ge

end OscSystems

/-! ### 2. Infinitely-Often Oscillation Witnesses and PPAL Non-Convergence -/

section OscWitnesses

/-- Infinitely often, `oscPLADASeq` crosses through `x_k(0) ∈ [-1/2, 1/2]` where the KKT
stationarity residual is `≥ 1/2`. -/
theorem oscPLADA_midCycle_witness (K : ℕ) :
    ∃ k ≥ K,
      ∀ v ∈ convexSubdiff oscProb.r (oscPLADASeq k).x,
        ∀ wg ∈ subgradMulSet oscProb.g (oscPLADASeq k).x (oscPLADASeq k).lam,
          1 / 2 ≤ ‖∇ oscProb.f (oscPLADASeq k).x + v + wg‖ := by
  obtain ⟨_, k_mid, _, hk1_ge, _, _, _, _, hsm, hDm1, _, _⟩ :=
    oscX_infinitely_often oscPLADASys oscPLADASeq_zero_coords.1
      (by change (oscPLADASeq 0).mu 0 - (oscPLADASeq 0).mu 1 ≤ 99 / 10
          linarith [oscPLADASeq_zero_coords.2]) K
  have hD_lo : (389 / 50 : ℝ) ≤ |(oscPLADASeq k_mid).mu 0 - (oscPLADASeq k_mid).mu 1| := by
    change 99 / 10 - 1 / 50 ≤ oscPLADASys.D k_mid at hDm1
    exact le_trans (by norm_num) (hDm1.trans (le_abs_self _))
  have hw := oscPLADASeq_inv k_mid
  exact ⟨k_mid, by omega, oscMidCycle_stationarity_of_closed hw.hs_mem hw.hu0 hw.hu1 hw.hlam
    (oscInv_bounds (Or.inl rfl) hw).hl2 hsm hD_lo⟩

/-- Infinitely often, `oscPPALASeq` crosses through `x_k(0) ∈ [-1/2, 1/2]` where the KKT
stationarity residual is `≥ 1/2`. -/
theorem oscPPALA_midCycle_witness (K : ℕ) :
    ∃ k ≥ K,
      ∀ v ∈ convexSubdiff oscProb.r (oscPPALASeq k).x,
        ∀ wg ∈ subgradMulSet oscProb.g (oscPPALASeq k).x (oscPPALASeq k).lam,
          1 / 2 ≤ ‖∇ oscProb.f (oscPPALASeq k).x + v + wg‖ := by
  obtain ⟨_, k_mid, _, hk1_ge, _, _, _, _, hsm, hDm1, _, _⟩ :=
    oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
      (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
          linarith [oscPPALASeq_one_coords.2]) K
  have hD_lo : (389 / 50 : ℝ) ≤
      |(oscPPALASeq (k_mid + 1)).mu 0 - (oscPPALASeq (k_mid + 1)).mu 1| := by
    change 39 / 5 - 1 / 50 ≤ oscPPALASys.D k_mid at hDm1
    exact le_trans (by norm_num) (hDm1.trans (le_abs_self _))
  have hw := oscPPALASeq_inv_succ k_mid
  exact ⟨k_mid + 1, by omega, oscMidCycle_stationarity_of_closed hw.hs_mem hw.hu0 hw.hu1 hw.hlam
    (oscInv_bounds (Or.inr rfl) hw).hl2 hsm hD_lo⟩

/-- Infinitely often, `oscPLADASeq` visits `(x_k(0) = 1, D_k ≥ 7.78)`, giving `‖λ_k - μ_k‖ ≥ √2`,
primal feasibility violation `1`, `λ_k(0) ≥ 19`, `⟪λ_k, g(x_k)⟫ ≥ 9`, and complementary slackness
sum `≥ 19`. -/
theorem oscPLADA_posPeak_witness (K : ℕ) :
    ∃ k ≥ K,
      (oscPLADASeq k).x 0 = 1 ∧
      (389 / 50 : ℝ) ≤ (oscPLADASeq k).mu 0 - (oscPLADASeq k).mu 1 ∧
      Real.sqrt 2 ≤ ‖(oscPLADASeq k).lam - (oscPLADASeq k).mu‖ ∧
      ‖posPartVec (oscProb.g (oscPLADASeq k).x)‖ = 1 ∧
      19 ≤ (oscPLADASeq k).lam 0 ∧
      9 ≤ ⟪(oscPLADASeq k).lam, oscProb.g (oscPLADASeq k).x⟫_ℝ ∧
      19 ≤ ∑ j : Fin 3, |(oscPLADASeq k).lam j * oscProb.g (oscPLADASeq k).x j| := by
  obtain ⟨k1, _, _, hk_ge, _, _, hsk1, hDk1, _, _, _, _⟩ :=
    oscX_infinitely_often oscPLADASys oscPLADASeq_zero_coords.1
      (by change (oscPLADASeq 0).mu 0 - (oscPLADASeq 0).mu 1 ≤ 99 / 10
          linarith [oscPLADASeq_zero_coords.2]) K
  have hD_ge : (389 / 50 : ℝ) ≤ (oscPLADASeq k1).mu 0 - (oscPLADASeq k1).mu 1 := by
    change 99 / 10 < (oscPLADASeq k1).mu 0 - (oscPLADASeq k1).mu 1 at hDk1; linarith
  obtain ⟨hdiff, hfeas, hl0, hinner, hcomp⟩ :=
    oscInv_posPeak_residuals (oscPLADASeq_inv k1) hsk1 (by linarith)
  exact ⟨k1, hk_ge, hsk1, hD_ge, hdiff, hfeas, hl0, hinner, hcomp⟩

/-- Infinitely often, `oscPPALASeq` visits `(x_k(0) = 1, D_k ≥ 7.78)`, giving `‖λ_k - μ_k‖ ≥ √2`,
primal feasibility violation `1`, `λ_k(0) ≥ 19`, `⟪λ_k, g(x_k)⟫ ≥ 9`, and complementary slackness
sum `≥ 19`. -/
theorem oscPPALA_posPeak_witness (K : ℕ) :
    ∃ k ≥ K,
      (oscPPALASeq k).x 0 = 1 ∧
      (389 / 50 : ℝ) ≤ (oscPPALASeq k).mu 0 - (oscPPALASeq k).mu 1 ∧
      Real.sqrt 2 ≤ ‖(oscPPALASeq k).lam - (oscPPALASeq k).mu‖ ∧
      ‖posPartVec (oscProb.g (oscPPALASeq k).x)‖ = 1 ∧
      19 ≤ (oscPPALASeq k).lam 0 ∧
      9 ≤ ⟪(oscPPALASeq k).lam, oscProb.g (oscPPALASeq k).x⟫_ℝ ∧
      19 ≤ ∑ j : Fin 3, |(oscPPALASeq k).lam j * oscProb.g (oscPPALASeq k).x j| := by
  obtain ⟨k1, _, _, hk_ge, _, _, hsk1, hDk1, _, _, _, _⟩ :=
    oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
      (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
          linarith [oscPPALASeq_one_coords.2]) K
  have hD_ge : (389 / 50 : ℝ) ≤ (oscPPALASeq (k1 + 1)).mu 0 - (oscPPALASeq (k1 + 1)).mu 1 := by
    change 39 / 5 < (oscPPALASeq (k1 + 1)).mu 0 - (oscPPALASeq (k1 + 1)).mu 1 at hDk1; linarith
  obtain ⟨hdiff, hfeas, hl0, hinner, hcomp⟩ :=
    oscInv_posPeak_residuals (oscPPALASeq_inv_succ k1) hsk1 (by linarith)
  exact ⟨k1 + 1, by omega, hsk1, hD_ge, hdiff, hfeas, hl0, hinner, hcomp⟩

private theorem oscPPALA_ppal_at_peak {w : AlgoState 1 3}
    (hw : OscInv 1 w) (hs : w.x 0 = 1 ∨ w.x 0 = -1) :
    |(ppalLagrangian oscProb 2 (1 / 2) w.x w.u w.z w.lam w.mu).toReal -
      ((1 / 2 : ℝ) * ((w.lam 0) ^ 2 + (w.lam 1) ^ 2 - (w.mu 0) ^ 2 - (w.mu 1) ^ 2) - 6)| ≤
      13 / 8 := by
  have hbd := oscInv_bounds (Or.inr rfl) hw
  have hL_eq : (ppalLagrangian oscProb 2 (1 / 2) w.x w.u w.z w.lam w.mu).toReal =
      ppalSmooth oscProb 2 (1 / 2) w.x w.u w.z w.lam w.mu := by
    rw [ppalLagrangian_def, oscProb_r_of_mem hw.hs_mem, add_zero, EReal.toReal_coe]
  have hsm := ppalSmooth_eq_norm_sq_diff oscProb (alpha := 2) (beta := 1 / 2)
    (by norm_num) (by norm_num) (by rw [oscProb_rho, one_smul]; exact hw.hlam) hw.hz
  rw [oscProb_rho] at hsm
  have hf_val : oscProb.f w.x = -6 := by
    rw [oscProb_f_def]
    rcases hs with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  set l0 := w.lam 0
  set l1 := w.lam 1
  set l2' := w.lam 2
  set m0 := w.mu 0
  set m1 := w.mu 1
  set m2' := w.mu 2
  have hnorm_lam : ‖w.lam‖ ^ 2 = l0 ^ 2 + l1 ^ 2 + l2' ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, l0, l1, l2']
  have hnorm_mu : ‖w.mu‖ ^ 2 = m0 ^ 2 + m1 ^ 2 + m2' ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, m0, m1, m2']
  have hnorm_diff : ‖w.lam - w.mu‖ ^ 2 =
      (l0 - m0) ^ 2 + (l1 - m1) ^ 2 + (l2' - m2') ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, l0, l1, l2', m0, m1, m2']
  have hg := oscProb_g_apply w.x
  have hl0 : l0 = m0 + w.x 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw.hlam
    simp only [PiLp.add_apply, hg.1, hw.hu0, add_zero] at h
    exact h
  have hl1 : l1 = m1 + -(w.x 0) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw.hlam
    simp only [PiLp.add_apply, hg.2.1, hw.hu1, add_zero] at h
    exact h
  have hl2 : l2' = m2' + ((1 / 10 : ℝ) * (w.x 0 - 1) + w.u 2) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw.hlam
    simp only [PiLp.add_apply, hg.2.2] at h
    exact h
  have h01_sq : (l0 - m0) ^ 2 + (l1 - m1) ^ 2 = 2 := by
    rw [hl0, hl1]
    rcases hs with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hl2_sq : l2' ^ 2 ≤ 1 := by
    rcases abs_le.mp hbd.hl2 with ⟨ha, hb⟩; nlinarith only [ha, hb]
  have hm2_lo' : -(1 : ℝ) ≤ m2' := by linarith only [hbd.hm2_lo]
  have hm2_hi' : m2' ≤ 1 := by linarith only [hbd.hm2_hi]
  have hm2_sq : m2' ^ 2 ≤ 1 := by nlinarith only [hm2_lo', hm2_hi']
  have hdiff2_lo : -(1 / 2 : ℝ) ≤ l2' - m2' := by
    rw [hl2]; rcases hs with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> linarith only [hw.hu2_ge]
  have hdiff2_hi : l2' - m2' ≤ 1 / 2 := by
    rw [hl2]; rcases hs with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> linarith only [hw.hu2_lt]
  have hdiff2_sq : (l2' - m2') ^ 2 ≤ 1 / 4 := by nlinarith only [hdiff2_lo, hdiff2_hi]
  have hval : (ppalLagrangian oscProb 2 (1 / 2) w.x w.u w.z w.lam w.mu).toReal -
      ((1 / 2 : ℝ) * (l0 ^ 2 + l1 ^ 2 - m0 ^ 2 - m1 ^ 2) - 6) =
      1 + (1 / 2 : ℝ) * (l2' ^ 2 + (l2' - m2') ^ 2 - m2' ^ 2) := by
    rw [hL_eq, hsm, hf_val, hnorm_lam, hnorm_mu, hnorm_diff, h01_sq]
    ring
  rw [hval, abs_le]
  constructor
  · linarith only [sq_nonneg l2', sq_nonneg (l2' - m2'), hm2_sq]
  · linarith only [hl2_sq, hdiff2_sq, sq_nonneg m2']

/-- `oscPPALASeq` visits `(x_{k₁}(0) = 1, D_{k₁} > 7.8)` and `(x_{k₃}(0) = -1, D_{k₃} ≥ 7.78)`
with `ℒ_ρ(w_{k₁}) - ℒ_ρ(w_{k₃}) > 12`, refuting `lem_ppal_decrease_converge` Part (b)
(`lem_lagrangian_convergence`, `arxiv.tex:1257-1259`). -/
theorem oscPPALA_ppal_nonconvergent :
    ¬ ∃ L : ℝ, Tendsto (fun k : ℕ ↦
      (ppalLagrangian oscProb oscPPALAParams.alpha oscPPALAParams.beta
        (oscPPALASeq k).x (oscPPALASeq k).u (oscPPALASeq k).z
        (oscPPALASeq k).lam (oscPPALASeq k).mu).toReal) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hL.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨k1, _, k3, hk_ge, _, _, hsk1, hDk1, _, _, hsk3, hDk3⟩ :=
    oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
      (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
          linarith [oscPPALASeq_one_coords.2]) N
  set w1 := oscPPALASeq (k1 + 1)
  set w3 := oscPPALASeq (k3 + 1)
  have hw1 : OscInv 1 w1 := oscPPALASeq_inv_succ k1
  have hw3 : OscInv 1 w3 := oscPPALASeq_inv_succ k3
  have hpk1 := oscPPALA_ppal_at_peak hw1 (Or.inl hsk1)
  have hpk3 := oscPPALA_ppal_at_peak hw3 (Or.inr hsk3)
  have hg1 := oscProb_g_apply w1.x
  have hl10 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw1.hlam
  have hl11 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw1.hlam
  simp only [PiLp.add_apply, hg1.1, hg1.2.1, hw1.hu0, hw1.hu1, add_zero] at hl10 hl11
  have hg3 := oscProb_g_apply w3.x
  have hl30 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw3.hlam
  have hl31 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw3.hlam
  simp only [PiLp.add_apply, hg3.1, hg3.2.1, hw3.hu0, hw3.hu1, add_zero] at hl30 hl31
  have hs1_eq : w1.x 0 = 1 := hsk1
  have hs3_eq : w3.x 0 = -1 := hsk3
  have hquad1 :
      (1 / 2 : ℝ) * ((w1.lam 0) ^ 2 + (w1.lam 1) ^ 2 - (w1.mu 0) ^ 2 - (w1.mu 1) ^ 2) - 6 =
        (w1.mu 0 - w1.mu 1) - 5 := by
    rw [hl10, hl11, hs1_eq]; ring
  have hquad3 :
      (1 / 2 : ℝ) * ((w3.lam 0) ^ 2 + (w3.lam 1) ^ 2 - (w3.mu 0) ^ 2 - (w3.mu 1) ^ 2) - 6 =
        -(w3.mu 0 - w3.mu 1) - 5 := by
    rw [hl30, hl31, hs3_eq]; ring
  rw [hquad1] at hpk1; rw [hquad3] at hpk3
  have hD1_ge : (39 / 5 : ℝ) < w1.mu 0 - w1.mu 1 := hDk1
  have hD3_ge : (389 / 50 : ℝ) ≤ w3.mu 0 - w3.mu 1 := by
    have h1 : (39 / 5 : ℝ) - 1 / 50 ≤ oscPPALASys.D k3 := hDk3
    change (39 / 5 : ℝ) - 1 / 50 ≤ w3.mu 0 - w3.mu 1 at h1
    linarith
  have hL1_lb : (47 / 40 : ℝ) <
      (ppalLagrangian oscProb 2 (1 / 2) w1.x w1.u w1.z w1.lam w1.mu).toReal := by
    linarith [(abs_le.mp hpk1).1]
  have hL3_ub : (ppalLagrangian oscProb 2 (1 / 2) w3.x w3.u w3.z w3.lam w3.mu).toReal ≤
      -(2231 / 200 : ℝ) := by
    linarith [(abs_le.mp hpk3).2]
  have hb1 : |(ppalLagrangian oscProb oscPPALAParams.alpha oscPPALAParams.beta
      w1.x w1.u w1.z w1.lam w1.mu).toReal - L| < 1 := by
    simpa [Real.dist_eq, w1] using hN (k1 + 1) (by omega)
  have hb3 : |(ppalLagrangian oscProb oscPPALAParams.alpha oscPPALAParams.beta
      w3.x w3.u w3.z w3.lam w3.mu).toReal - L| < 1 := by
    simpa [Real.dist_eq, w3] using hN (k3 + 1) (by omega)
  rcases oscPPALAParams_fields with ⟨ha2, hb2, _, _⟩
  rw [ha2, hb2] at hb1 hb3
  linarith [hL1_lb, hL3_ub, (abs_lt.mp hb1).2, (abs_lt.mp hb3).1]

end OscWitnesses

/-! ### 3. Subsequential Limit Extraction and Formal Refutations -/

section OscRefutations

private noncomputable def chooseSubseq {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) : ℕ → ℕ
  | 0 => Classical.choose (hwit 0)
  | n + 1 => Classical.choose (hwit (chooseSubseq hwit n + 1))

private theorem chooseSubseq_spec {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) (n : ℕ) :
    P (chooseSubseq hwit n) := by
  cases n with
  | zero => exact (Classical.choose_spec (hwit 0)).2
  | succ n => exact (Classical.choose_spec (hwit (chooseSubseq hwit n + 1))).2

private theorem chooseSubseq_strictMono {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) :
    StrictMono (chooseSubseq hwit) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hge := (Classical.choose_spec (hwit (chooseSubseq hwit n + 1))).1
  rw [chooseSubseq]
  omega

private theorem oscInv_mu_norm_le {fl : ℝ} {w : AlgoState 1 3}
    (hfl : fl = 0 ∨ fl = 1) (hw : OscInv fl w) : ‖w.mu‖ ≤ 30 := by
  have hbd := oscInv_bounds hfl hw
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h01 : (w.mu 0) ^ 2 + (w.mu 1) ^ 2 =
      ((w.mu 0 + w.mu 1) ^ 2 + (w.mu 0 - w.mu 1) ^ 2) / 2 := by ring
  have hsum : (w.mu 0 + w.mu 1) ^ 2 = 40 ^ 2 := by rw [hw.hmu_sum]
  rcases abs_le.mp hbd.hD_bd with ⟨hD1, hD2⟩
  have hdiff : (w.mu 0 - w.mu 1) ^ 2 ≤ 12 ^ 2 := by nlinarith
  have hm1 : -(1 : ℝ) ≤ w.mu 2 := by
    have := hbd.hm2_lo
    rcases hfl with rfl | rfl <;> linarith
  have hm2 : w.mu 2 ≤ 1 := by linarith [hbd.hm2_hi]
  have h2sq : (w.mu 2) ^ 2 ≤ 1 := by nlinarith
  linarith

private theorem osc_extract_subseq_limit {fl : ℝ} (hfl : fl = 0 ∨ fl = 1)
    {wSeq : ℕ → AlgoState 1 3} (hinv : ∀ k, OscInv fl (wSeq k))
    (P : AlgoState 1 3 → Prop) (hwit : ∀ K : ℕ, ∃ k ≥ K, P (wSeq k)) :
    ∃ (bar_w : AlgoState 1 3) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, P (wSeq (φ n))) ∧
      Tendsto (fun n ↦ (wSeq (φ n)).x) atTop (𝓝 bar_w.x) ∧
      Tendsto (fun n ↦ (wSeq (φ n)).u) atTop (𝓝 bar_w.u) ∧
      Tendsto (fun n ↦ (wSeq (φ n)).z) atTop (𝓝 bar_w.z) ∧
      Tendsto (fun n ↦ (wSeq (φ n)).lam) atTop (𝓝 bar_w.lam) ∧
      Tendsto (fun n ↦ (wSeq (φ n)).mu) atTop (𝓝 bar_w.mu) ∧
      bar_w.x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      bar_w.u 0 = 0 ∧ bar_w.u 1 = 0 ∧
      bar_w.lam = bar_w.mu + (oscProb.g bar_w.x + bar_w.u) ∧
      |bar_w.lam 2| ≤ 1 := by
  let idx := chooseSubseq hwit
  let Kset : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    oscBox ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      oscLamBox ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30
  have hK : IsCompact Kset :=
    oscBox_isCompact.prod ((isCompact_closedBall _ _).prod
      (oscLamBox_isCompact.prod (isCompact_closedBall _ _)))
  have hmem : ∀ n, ((wSeq (idx n)).x, (wSeq (idx n)).u, (wSeq (idx n)).lam,
      (wSeq (idx n)).mu) ∈ Kset := fun n ↦ by
    have hwn := hinv (idx n)
    have hbd := oscInv_bounds hfl hwn
    refine ⟨mem_oscBox_iff.mpr hwn.hs_mem, ?_, hbd.hlam_box, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hbd.hu_norm
    · rw [Metric.mem_closedBall, dist_zero_right]; exact oscInv_mu_norm_le hfl hwn
  obtain ⟨⟨bx, bu, blam, bmu⟩, _, sub, hsub_mono, hlim⟩ := hK.tendsto_subseq hmem
  let φ : ℕ → ℕ := idx ∘ sub
  have hφ_mono : StrictMono φ := (chooseSubseq_strictMono hwit).comp hsub_mono
  have hx : Tendsto (fun n ↦ (wSeq (φ n)).x) atTop (𝓝 bx) :=
    continuous_fst.tendsto _ |>.comp hlim
  have hu : Tendsto (fun n ↦ (wSeq (φ n)).u) atTop (𝓝 bu) :=
    continuous_fst.comp continuous_snd |>.tendsto _ |>.comp hlim
  have hlam : Tendsto (fun n ↦ (wSeq (φ n)).lam) atTop (𝓝 blam) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd) |>.tendsto _ |>.comp hlim
  have hmu : Tendsto (fun n ↦ (wSeq (φ n)).mu) atTop (𝓝 bmu) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd) |>.tendsto _ |>.comp hlim
  have hz : Tendsto (fun n ↦ (wSeq (φ n)).z) atTop (𝓝 (optZ 2 blam bmu)) := by
    have hzeq : (fun n ↦ (wSeq (φ n)).z) =
        fun n ↦ (1 / 2 : ℝ) • ((wSeq (φ n)).lam - (wSeq (φ n)).mu) := by
      ext n; rw [(hinv (φ n)).hz, optZ_def]
    rw [hzeq, optZ_def]
    exact tendsto_const_nhds.smul (hlam.sub hmu)
  have hx0_lim : Tendsto (fun n ↦ (wSeq (φ n)).x 0) atTop (𝓝 (bx 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bx |>.comp hx
  have hu0_lim : Tendsto (fun n ↦ (wSeq (φ n)).u 0) atTop (𝓝 (bu 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto bu |>.comp hu
  have hu1_lim : Tendsto (fun n ↦ (wSeq (φ n)).u 1) atTop (𝓝 (bu 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto bu |>.comp hu
  have hl2_lim : Tendsto (fun n ↦ (wSeq (φ n)).lam 2) atTop (𝓝 (blam 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto blam |>.comp hlam
  have hbx_mem : bx 0 ∈ Set.Icc (-1 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hx0_lim (Eventually.of_forall fun n ↦ (hinv (φ n)).hs_mem)
  have hbu0 : bu 0 = 0 :=
    tendsto_nhds_unique hu0_lim (by simp only [(hinv (φ _)).hu0]; exact tendsto_const_nhds)
  have hbu1 : bu 1 = 0 :=
    tendsto_nhds_unique hu1_lim (by simp only [(hinv (φ _)).hu1]; exact tendsto_const_nhds)
  have hblam_eq : blam = bmu + (oscProb.g bx + bu) := by
    ext j
    have hlj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto blam |>.comp hlam
    have hmj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto bmu |>.comp hmu
    have huj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto bu |>.comp hu
    have hgj : Tendsto (fun n ↦ oscProb.g (wSeq (φ n)).x j) atTop (𝓝 (oscProb.g bx j)) :=
      (oscProb_g_comp_contDiffAt j bx).continuousAt.tendsto.comp hx
    have hsumj : Tendsto (fun n ↦ (wSeq (φ n)).mu j +
        (oscProb.g (wSeq (φ n)).x j + (wSeq (φ n)).u j)) atTop
        (𝓝 (bmu j + (oscProb.g bx j + bu j))) := hmj.add (hgj.add huj)
    have heq : (fun n ↦ (wSeq (φ n)).mu j + (oscProb.g (wSeq (φ n)).x j + (wSeq (φ n)).u j)) =
        fun n ↦ (wSeq (φ n)).lam j := by
      ext n
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) (hinv (φ n)).hlam
      simp only [PiLp.add_apply] at h
      exact h.symm
    rw [heq] at hsumj
    exact tendsto_nhds_unique hlj hsumj
  have hbl2 : |blam 2| ≤ 1 :=
    abs_le.mpr (isClosed_Icc.mem_of_tendsto hl2_lim (Eventually.of_forall fun n ↦
      abs_le.mp (oscInv_bounds hfl (hinv (φ n))).hl2))
  exact ⟨⟨bx, bu, optZ 2 blam bmu, blam, bmu⟩, φ, hφ_mono,
    fun n ↦ chooseSubseq_spec hwit (sub n), hx, hu, hz, hlam, hmu, hbx_mem, hbu0, hbu1,
    hblam_eq, hbl2⟩

private lemma oscPLADA_apply
    {Q : ∀ (n m : ℕ), FuncConstrainedProb n m → ∀ (Lf : ℝ), ℝ → ℝ → ℝ → ∀ (Mg : ℝ),
      PLADAParams Lf Mg → (ℕ → AlgoState n m) → Prop}
    (h : ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta) (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq → Q n m P Lf Lg Dx Bg Mg hp wSeq) :
    Q 1 3 oscProb 12 (3 / 152) 2 2 (3 / 2) oscPLADAParams oscPLADASeq := by
  rcases oscillator_standing_nonvacuous with
    ⟨hr, hsk, hk, hLf, hLg, hDom, hSg, hVJ, hT1, hT2, hMp, _, _, _, _, hx0, hu0, hz0, hl0⟩
  exact h _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp
    (by rw [oscPLADASeq_zero]; exact hx0) (by rw [oscPLADASeq_zero]; exact hu0)
    (by rw [oscPLADASeq_zero, oscPLADAParams_fields.1, oscPLADAParams_fields.2, oscProb_rho]
        exact hl0)
    (by rw [oscPLADASeq_zero, oscPLADAParams_fields.1]; exact hz0) hT1 hT2

private lemma oscPPALA_apply
    {Q : ∀ (n m : ℕ), FuncConstrainedProb n m → ℝ → ℝ → ℝ → ℝ → ∀ (Mg : ℝ), ℝ → ℝ →
      ∀ (Ll : ℝ), PPALAParams Ll Mg → AlgoState n m → (ℕ → AlgoState n m) → Prop}
    (h : ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → Q n m P Lf Lg Dx Bg Mg B_lam B_u Ll hp w0 wSeq) :
    Q 1 3 oscProb 12 (3 / 152) 2 2 (3 / 2) 35 1 15 oscPPALAParams oscW0 oscPPALASeq := by
  rcases oscillator_standing_nonvacuous with
    ⟨hr, hsk, hk, hLf, hLg, hDom, hSg, hVJ, _, _, _, hT, hMp, hbd, hLl, hx0, hu0, hz0, hl0⟩
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp
    (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2) hLl hx0 hu0
    (by rw [oscPPALAParams_fields.1, oscPPALAParams_fields.2.1, oscProb_rho]; exact hl0)
    (by rw [oscPPALAParams_fields.1]; exact hz0) oscPPALASeq_def hT

/-- Refutation of `lem_ppal_decrease_converge` Part (b) (`lem_lagrangian_convergence`,
`arxiv.tex:1257-1259`): `ℒ_ρ(w_k)` does not converge to any finite limit along `oscPPALASeq`. -/
theorem refute_lem_lagrangian_convergence :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∃ L : ℝ, Tendsto (fun k : ℕ ↦
          (ppalLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u (wSeq k).z
            (wSeq k).lam (wSeq k).mu).toReal) atTop (𝓝 L) :=
  fun h ↦ oscPPALA_ppal_nonconvergent (oscPPALA_apply h)

/-- Refutation of `lem_primal_convergence_plada` Part 2 (`arxiv.tex:307`): `oscPLADASeq` admits a
limit point `(bar_x, bar_λ)` whose KKT stationarity residual is `≥ 1/2`. -/
theorem refute_lem_primal_convergence_plada_part2 :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ∃ v ∈ convexSubdiff P.r bar_x, ∃ wg ∈ subgradMulSet P.g bar_x bar_lam,
            ∇ P.f bar_x + v + wg = 0 := by
  intro h
  have hclaim := oscPLADA_apply h
  have hwit : ∀ K : ℕ, ∃ k ≥ K,
      (oscPLADASeq k).x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      (389 / 50 : ℝ) ≤ |(oscPLADASeq k).mu 0 - (oscPLADASeq k).mu 1| := fun K ↦ by
    obtain ⟨_, k_mid, _, hk1, hk1m, _, _, _, hsm, hDm1, _, _⟩ :=
      oscX_infinitely_often oscPLADASys oscPLADASeq_zero_coords.1
        (by change (oscPLADASeq 0).mu 0 - (oscPLADASeq 0).mu 1 ≤ 99 / 10
            linarith [oscPLADASeq_zero_coords.2]) K
    have hD_lo : (389 / 50 : ℝ) ≤ |(oscPLADASeq k_mid).mu 0 - (oscPLADASeq k_mid).mu 1| := by
      change 99 / 10 - 1 / 50 ≤ oscPLADASys.D k_mid at hDm1
      exact le_trans (by norm_num) (hDm1.trans (le_abs_self _))
    exact ⟨k_mid, by omega, hsm, hD_lo⟩
  obtain ⟨bw, φ, hφ, hP, hx, _, _, hlam, hmu, hbx_mem, hbu0, hbu1, hblam, hbl2⟩ :=
    osc_extract_subseq_limit (Or.inl rfl) oscPLADASeq_inv
      (fun w : AlgoState 1 3 ↦ w.x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        (389 / 50 : ℝ) ≤ |w.mu 0 - w.mu 1|) hwit
  obtain ⟨v, hv, wg, hwg, hzero⟩ := hclaim bw.x bw.lam φ hφ hx hlam
  have hx0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hm0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).mu 0) atTop (𝓝 (bw.mu 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hm1_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).mu 1) atTop (𝓝 (bw.mu 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hmid : bw.x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    isClosed_Icc.mem_of_tendsto hx0_lim (Eventually.of_forall fun n ↦ (hP n).1)
  have hD_lo : (389 / 50 : ℝ) ≤ |bw.mu 0 - bw.mu 1| :=
    isClosed_Ici.mem_of_tendsto (hm0_lim.sub hm1_lim).abs (Eventually.of_forall fun n ↦ (hP n).2)
  have hlb := oscMidCycle_stationarity_of_closed hbx_mem hbu0 hbu1 hblam hbl2 hmid hD_lo v hv wg hwg
  rw [hzero, norm_zero] at hlb
  norm_num at hlb

/-- Refutation of `lem_stationarity_ppala` Part 2 (`arxiv.tex:481`): `oscPPALASeq` admits a limit
point `(bar_x, bar_λ)` whose KKT stationarity residual is `≥ 1/2`. -/
theorem refute_lem_stationarity_ppala_part2 :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ∃ v ∈ convexSubdiff P.r bar_x, ∃ wg ∈ subgradMulSet P.g bar_x bar_lam,
            ∇ P.f bar_x + v + wg = 0 := by
  intro h
  have hclaim := oscPPALA_apply h
  let seq1 : ℕ → AlgoState 1 3 := fun k ↦ oscPPALASeq (k + 1)
  have hwit : ∀ K : ℕ, ∃ k ≥ K,
      (seq1 k).x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      (389 / 50 : ℝ) ≤ |(seq1 k).mu 0 - (seq1 k).mu 1| := fun K ↦ by
    obtain ⟨_, k_mid, _, hk1, hk1m, _, _, _, hsm, hDm1, _, _⟩ :=
      oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
        (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
            linarith [oscPPALASeq_one_coords.2]) K
    have hD_lo : (389 / 50 : ℝ) ≤ |(seq1 k_mid).mu 0 - (seq1 k_mid).mu 1| := by
      change 39 / 5 - 1 / 50 ≤ oscPPALASys.D k_mid at hDm1
      exact le_trans (by norm_num) (hDm1.trans (le_abs_self _))
    exact ⟨k_mid, by omega, hsm, hD_lo⟩
  obtain ⟨bw, φ, hφ, hP, hx, _, _, hlam, hmu, hbx_mem, hbu0, hbu1, hblam, hbl2⟩ :=
    osc_extract_subseq_limit (Or.inr rfl) oscPPALASeq_inv_succ
      (fun w : AlgoState 1 3 ↦ w.x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        (389 / 50 : ℝ) ≤ |w.mu 0 - w.mu 1|) hwit
  let ψ : ℕ → ℕ := fun n ↦ φ n + 1
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
  obtain ⟨v, hv, wg, hwg, hzero⟩ := hclaim bw.x bw.lam ψ hψ hx hlam
  have hx0_lim : Tendsto (fun n ↦ (seq1 (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hm0_lim : Tendsto (fun n ↦ (seq1 (φ n)).mu 0) atTop (𝓝 (bw.mu 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hm1_lim : Tendsto (fun n ↦ (seq1 (φ n)).mu 1) atTop (𝓝 (bw.mu 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hmid : bw.x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    isClosed_Icc.mem_of_tendsto hx0_lim (Eventually.of_forall fun n ↦ (hP n).1)
  have hD_lo : (389 / 50 : ℝ) ≤ |bw.mu 0 - bw.mu 1| :=
    isClosed_Ici.mem_of_tendsto (hm0_lim.sub hm1_lim).abs (Eventually.of_forall fun n ↦ (hP n).2)
  have hlb := oscMidCycle_stationarity_of_closed hbx_mem hbu0 hbu1 hblam hbl2 hmid hD_lo v hv wg hwg
  rw [hzero, norm_zero] at hlb
  norm_num at hlb

/-- Refutation of `lem_feasibility_plada` (`arxiv.tex:325-329`): both `lim_{k → ∞} ‖λ_k - μ_k‖ = 0`
and limit-point primal feasibility `g(bar_x) ≤ 0` fail on `oscPLADASeq`. -/
theorem refute_lem_feasibility_plada :
    (¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        Tendsto (fun k : ℕ ↦ ‖(wSeq k).lam - (wSeq k).mu‖) atTop (𝓝 0)) ∧
    (¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ), StrictMono φ →
          Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          ∀ j : Fin m, P.g bar_x j ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have htend := oscPLADA_apply h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨k, hk_ge, _, _, hdiff, _, _, _, _⟩ := oscPLADA_posPeak_witness N
    have hk_ball := hN k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk_ball
    have hsq : (2 : ℝ) ≤ ‖(oscPLADASeq k).lam - (oscPLADASeq k).mu‖ ^ 2 := by
      calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ ‖(oscPLADASeq k).lam - (oscPLADASeq k).mu‖ ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    nlinarith [norm_nonneg ((oscPLADASeq k).lam - (oscPLADASeq k).mu)]
  · intro h
    have hclaim := oscPLADA_apply h
    have hwit : ∀ K : ℕ, ∃ k ≥ K, (oscPLADASeq k).x 0 = 1 := fun K ↦
      let ⟨k, hk, hx1, _⟩ := oscPLADA_posPeak_witness K
      ⟨k, hk, hx1⟩
    obtain ⟨bw, φ, hφ, hP, hx, _, _, _, _, _, _, _, _, _⟩ :=
      osc_extract_subseq_limit (Or.inl rfl) oscPLADASeq_inv
        (fun w : AlgoState 1 3 ↦ w.x 0 = 1) hwit
    have hx0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
    have hx0_const : (fun n ↦ (oscPLADASeq (φ n)).x 0) = fun _ ↦ (1 : ℝ) := funext hP
    have hbx1 : bw.x 0 = 1 :=
      tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
    have hle := hclaim bw.x φ hφ hx 0
    rw [(oscProb_g_apply bw.x).1] at hle
    linarith

/-- Refutation of `lem_feasibility_ppala` (`arxiv.tex:510-517`): both `lim_{k → ∞} ‖λ_k - μ_k‖ = 0`
and limit-point primal feasibility `g(bar_x) ≤ 0` fail on `oscPPALASeq` (complementing the rate
refutation `refute_lem_feasibility_ppala_rate` in `ConvexSlowRateCounterexample.lean`). -/
theorem refute_lem_feasibility_ppala :
    (¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        Tendsto (fun k : ℕ ↦ ‖(wSeq k).lam - (wSeq k).mu‖) atTop (𝓝 0)) ∧
    (¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ), StrictMono φ →
          Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          ∀ j : Fin m, P.g bar_x j ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have htend := oscPPALA_apply h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨k, hk_ge, _, _, hdiff, _, _, _, _⟩ := oscPPALA_posPeak_witness N
    have hk_ball := hN k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk_ball
    have hsq : (2 : ℝ) ≤ ‖(oscPPALASeq k).lam - (oscPPALASeq k).mu‖ ^ 2 := by
      calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ ‖(oscPPALASeq k).lam - (oscPPALASeq k).mu‖ ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    nlinarith [norm_nonneg ((oscPPALASeq k).lam - (oscPPALASeq k).mu)]
  · intro h
    have hclaim := oscPPALA_apply h
    let seq1 : ℕ → AlgoState 1 3 := fun k ↦ oscPPALASeq (k + 1)
    have hwit : ∀ K : ℕ, ∃ k ≥ K, (seq1 k).x 0 = 1 := fun K ↦ by
      obtain ⟨k1, _, _, hk_ge, _, _, hsk1, _⟩ :=
        oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
          (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
              linarith [oscPPALASeq_one_coords.2]) K
      exact ⟨k1, hk_ge, hsk1⟩
    obtain ⟨bw, φ, hφ, hP, hx, _, _, _, _, _, _, _, _, _⟩ :=
      osc_extract_subseq_limit (Or.inr rfl) oscPPALASeq_inv_succ
        (fun w : AlgoState 1 3 ↦ w.x 0 = 1) hwit
    let ψ : ℕ → ℕ := fun n ↦ φ n + 1
    have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
    have hx0_lim : Tendsto (fun n ↦ (seq1 (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
    have hx0_const : (fun n ↦ (seq1 (φ n)).x 0) = fun _ ↦ (1 : ℝ) := funext hP
    have hbx1 : bw.x 0 = 1 :=
      tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
    have hle := hclaim bw.x ψ hψ hx 0
    rw [(oscProb_g_apply bw.x).1] at hle
    linarith

/-- Refutation of `lem_complementary_slackness_plada` (`arxiv.tex:335-337`): `oscPLADASeq` admits
a limit point `(bar_x, bar_λ)` with `⟪bar_λ, g(bar_x)⟫ ≥ 9 ≠ 0`. -/
theorem refute_lem_complementary_slackness_plada :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ⟪bar_lam, P.g bar_x⟫_ℝ = 0 := by
  intro h
  have hclaim := oscPLADA_apply h
  have hwit : ∀ K : ℕ, ∃ k ≥ K,
      (oscPLADASeq k).x 0 = 1 ∧ (389 / 50 : ℝ) ≤ (oscPLADASeq k).mu 0 - (oscPLADASeq k).mu 1 :=
    fun K ↦
      let ⟨k, hk, hx1, hD, _⟩ := oscPLADA_posPeak_witness K
      ⟨k, hk, hx1, hD⟩
  obtain ⟨bw, φ, hφ, hP, hx, _, _, hlam, hmu, _, hbu0, hbu1, hblam, _⟩ :=
    osc_extract_subseq_limit (Or.inl rfl) oscPLADASeq_inv
      (fun w : AlgoState 1 3 ↦ w.x 0 = 1 ∧ (389 / 50 : ℝ) ≤ w.mu 0 - w.mu 1) hwit
  have hx0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hm0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).mu 0) atTop (𝓝 (bw.mu 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hm1_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).mu 1) atTop (𝓝 (bw.mu 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hx0_const : (fun n ↦ (oscPLADASeq (φ n)).x 0) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ (hP n).1
  have hbx1 : bw.x 0 = 1 :=
    tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
  have hbD : (389 / 50 : ℝ) ≤ bw.mu 0 - bw.mu 1 :=
    isClosed_Ici.mem_of_tendsto (hm0_lim.sub hm1_lim) (Eventually.of_forall fun n ↦ (hP n).2)
  have hcs := hclaim bw.x bw.lam φ hφ hx hlam
  have hg := oscProb_g_apply bw.x
  have hl0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hblam
  have hl1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hblam
  simp only [PiLp.add_apply, hg.1, hg.2.1, hbu0, hbu1, add_zero, hbx1] at hl0 hl1
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hcs
  simp only [RCLike.inner_apply, conj_trivial, hg.1, hg.2.1, hg.2.2, hbx1, hl0, hl1] at hcs
  linarith

/-- Refutation of `lem_complementary_slackness_ppala` (`arxiv.tex:523-525`): `oscPPALASeq` admits
a limit point `(bar_x, bar_λ)` with `⟪bar_λ, g(bar_x)⟫ ≥ 9 ≠ 0`. -/
theorem refute_lem_complementary_slackness_ppala :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ⟪bar_lam, P.g bar_x⟫_ℝ = 0 := by
  intro h
  have hclaim := oscPPALA_apply h
  let seq1 : ℕ → AlgoState 1 3 := fun k ↦ oscPPALASeq (k + 1)
  have hwit : ∀ K : ℕ, ∃ k ≥ K,
      (seq1 k).x 0 = 1 ∧ (389 / 50 : ℝ) ≤ (seq1 k).mu 0 - (seq1 k).mu 1 := fun K ↦ by
    obtain ⟨k1, _, _, hk_ge, _, _, hsk1, hDk1, _, _, _, _⟩ :=
      oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
        (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
            linarith [oscPPALASeq_one_coords.2]) K
    have hD_ge : (389 / 50 : ℝ) ≤ (seq1 k1).mu 0 - (seq1 k1).mu 1 := by
      have h1 : (39 / 5 : ℝ) < oscPPALASys.D k1 := hDk1
      change (39 / 5 : ℝ) < (seq1 k1).mu 0 - (seq1 k1).mu 1 at h1
      linarith
    exact ⟨k1, hk_ge, hsk1, hD_ge⟩
  obtain ⟨bw, φ, hφ, hP, hx, _, _, hlam, hmu, _, hbu0, hbu1, hblam, _⟩ :=
    osc_extract_subseq_limit (Or.inr rfl) oscPPALASeq_inv_succ
      (fun w : AlgoState 1 3 ↦ w.x 0 = 1 ∧ (389 / 50 : ℝ) ≤ w.mu 0 - w.mu 1) hwit
  let ψ : ℕ → ℕ := fun n ↦ φ n + 1
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
  have hx0_lim : Tendsto (fun n ↦ (seq1 (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hm0_lim : Tendsto (fun n ↦ (seq1 (φ n)).mu 0) atTop (𝓝 (bw.mu 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hm1_lim : Tendsto (fun n ↦ (seq1 (φ n)).mu 1) atTop (𝓝 (bw.mu 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto bw.mu |>.comp hmu
  have hx0_const : (fun n ↦ (seq1 (φ n)).x 0) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ (hP n).1
  have hbx1 : bw.x 0 = 1 :=
    tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
  have hbD : (389 / 50 : ℝ) ≤ bw.mu 0 - bw.mu 1 :=
    isClosed_Ici.mem_of_tendsto (hm0_lim.sub hm1_lim) (Eventually.of_forall fun n ↦ (hP n).2)
  have hcs := hclaim bw.x bw.lam ψ hψ hx hlam
  have hg := oscProb_g_apply bw.x
  have hl0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hblam
  have hl1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hblam
  simp only [PiLp.add_apply, hg.1, hg.2.1, hbu0, hbu1, add_zero, hbx1] at hl0 hl1
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hcs
  simp only [RCLike.inner_apply, conj_trivial, hg.1, hg.2.1, hg.2.2, hbx1, hl0, hl1] at hcs
  linarith

/-- Refutation of `thm_KKT_plada` (`arxiv.tex:339-341`): `oscPLADASeq` admits a full iterate limit
point `bar_w` whose primal component `bar_w.x` is infeasible (`g₀(bar_w.x) = 1 > 0`), so no
multiplier `ν` can make `(bar_w.x, ν)` a KKT point. -/
theorem refute_thm_KKT_plada :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        ∀ (bar_w : AlgoState n m) (φ : ℕ → ℕ), StrictMono φ →
          Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_w.x) →
          Tendsto (fun k ↦ (wSeq (φ k)).u) atTop (𝓝 bar_w.u) →
          Tendsto (fun k ↦ (wSeq (φ k)).z) atTop (𝓝 bar_w.z) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_w.lam) →
          Tendsto (fun k ↦ (wSeq (φ k)).mu) atTop (𝓝 bar_w.mu) →
          ∃ nu : EuclideanSpace ℝ (Fin m), IsKKTPoint P bar_w.x nu := by
  intro h
  have hclaim := oscPLADA_apply h
  have hwit : ∀ K : ℕ, ∃ k ≥ K, (oscPLADASeq k).x 0 = 1 := fun K ↦
    let ⟨k, hk, hx1, _⟩ := oscPLADA_posPeak_witness K
    ⟨k, hk, hx1⟩
  obtain ⟨bw, φ, hφ, hP, hx, hu, hz, hlam, hmu, _, _, _, _, _⟩ :=
    osc_extract_subseq_limit (Or.inl rfl) oscPLADASeq_inv
      (fun w : AlgoState 1 3 ↦ w.x 0 = 1) hwit
  have hx0_lim : Tendsto (fun n ↦ (oscPLADASeq (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hx0_const : (fun n ↦ (oscPLADASeq (φ n)).x 0) = fun _ ↦ (1 : ℝ) := funext hP
  have hbx1 : bw.x 0 = 1 :=
    tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
  obtain ⟨nu, hnu⟩ := hclaim bw φ hφ hx hu hz hlam hmu
  have hfeas0 := (isKKTPoint_iff.mp hnu).2.2.1 0
  rw [(oscProb_g_apply bw.x).1] at hfeas0
  linarith

/-- Refutation of `thm_kkt_ppala` (`arxiv.tex:527-529`): `oscPPALASeq` admits a full iterate limit
point `bar_w` whose primal component `bar_w.x` is infeasible (`g₀(bar_w.x) = 1 > 0`), so no
multiplier `ν` can make `(bar_w.x, ν)` a KKT point. -/
theorem refute_thm_kkt_ppala :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∀ (bar_w : AlgoState n m) (φ : ℕ → ℕ), StrictMono φ →
          Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_w.x) →
          Tendsto (fun k ↦ (wSeq (φ k)).u) atTop (𝓝 bar_w.u) →
          Tendsto (fun k ↦ (wSeq (φ k)).z) atTop (𝓝 bar_w.z) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_w.lam) →
          Tendsto (fun k ↦ (wSeq (φ k)).mu) atTop (𝓝 bar_w.mu) →
          ∃ nu : EuclideanSpace ℝ (Fin m), IsKKTPoint P bar_w.x nu := by
  intro h
  have hclaim := oscPPALA_apply h
  let seq1 : ℕ → AlgoState 1 3 := fun k ↦ oscPPALASeq (k + 1)
  have hwit : ∀ K : ℕ, ∃ k ≥ K, (seq1 k).x 0 = 1 := fun K ↦ by
    obtain ⟨k1, _, _, hk_ge, _, _, hsk1, _⟩ :=
      oscX_infinitely_often oscPPALASys oscPPALASeq_one_coords.1
        (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
            linarith [oscPPALASeq_one_coords.2]) K
    exact ⟨k1, hk_ge, hsk1⟩
  obtain ⟨bw, φ, hφ, hP, hx, hu, hz, hlam, hmu, _, _, _, _, _⟩ :=
    osc_extract_subseq_limit (Or.inr rfl) oscPPALASeq_inv_succ
      (fun w : AlgoState 1 3 ↦ w.x 0 = 1) hwit
  let ψ : ℕ → ℕ := fun n ↦ φ n + 1
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
  have hx0_lim : Tendsto (fun n ↦ (seq1 (φ n)).x 0) atTop (𝓝 (bw.x 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto bw.x |>.comp hx
  have hx0_const : (fun n ↦ (seq1 (φ n)).x 0) = fun _ ↦ (1 : ℝ) := funext hP
  have hbx1 : bw.x 0 = 1 :=
    tendsto_nhds_unique hx0_lim (by rw [hx0_const]; exact tendsto_const_nhds)
  obtain ⟨nu, hnu⟩ := hclaim bw ψ hψ hx hu hz hlam hmu
  have hfeas0 := (isKKTPoint_iff.mp hnu).2.2.1 0
  rw [(oscProb_g_apply bw.x).1] at hfeas0
  linarith

end OscRefutations

end Papers.arxiv_2406_17107
