/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2MultiEpoch

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Additional Source Statement Discrepancy Counterexamples (CE 10–CE 12)

Machine-checked counterexamples on `NLSetup` and `MinimaxProblem` for three source statement
discrepancies in Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods for
Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0):

## Main declarations

- `counterexample_phiGamma_le_phi0_without_b_nonneg` (CE 10): refutes $\phi_\gamma \le \phi_0$
  and $\Psi_\gamma(\widetilde{w}^0) - \Psi_\gamma^\star \le \Psi_0(\widetilde{w}_0) - \Psi_0^\star
  + \gamma B_{\phi_0}$ without $b \ge 0$ on $\mathrm{dom}(h)$.
- `counterexample_alg2Full_fails_without_A4` (CE 11): refutes literal Lemma C.7 and Theorems
  C.2, 4.2 ($\mu_H > 0, \mu_h = 0$), and 4.3 ($\mu_h > 0, \mu_H = 0$) without `AssumptionA4`.
- `counterexample_alg2Full_floor_S_and_eta_sq` (CE 12): refutes the floor $S = \lfloor
  \ln(7/2)/(\mu\hat{\eta})\rfloor$ ($S = 0$) and $+8(C_w + C_u)\eta^2$ (vs. $\hat{\eta}^2$) term.

## Source correspondence

- `suppdocs/SGM_supp_docs_part1.tex:82` (`le:psi_eta_pro1`(c)); `SGM_supp_docs_part2.tex:514-515`.
- `sections/SGM_main_paper_alg2.tex:132-145`; `suppdocs/SGM_supp_docs_part3.tex:762-1000`.
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

/-! ### Private Euclidean, Proximal, Exponential, and Strong-Convexity Helpers -/

private def e10 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
private def e20 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
private def e21 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
private lemma norm_e10 : ‖e10‖ = 1 := by simp [e10, EuclideanSpace.single]
private lemma norm_e20 : ‖e20‖ = 1 := by simp [e20, EuclideanSpace.single]
private lemma euc1_eq_smul (x : Euc 1) : x = (x 0) • e10 := by
  ext i; fin_cases i; simp [e10, EuclideanSpace.single]
private lemma euc1_norm_eq_abs (x : Euc 1) : ‖x‖ = |x 0| := by
  calc ‖x‖ = ‖(x 0) • e10‖ := by rw [← euc1_eq_smul]
    _ = |x 0| := by rw [norm_smul, norm_e10, mul_one, Real.norm_eq_abs]
private lemma euc1_inner_eq_mul (x y : Euc 1) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
private lemma euc2_norm_sq (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma hasFDerivAt_coord_idx {d : ℕ} (j : Fin d) (x : Euc d) :
    HasFDerivAt (fun z : Euc d ↦ z j) (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
  ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp)

private lemma avg_fin2_eq {α : Type*} [AddCommMonoid α] [Module ℝ α] (f : Fin 2 → α)
    (h : f 0 = f 1) : ((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, f i = f 0 := by
  rw [Fin.sum_univ_two, ← h, ← two_smul ℝ (f 0), show ((2 : ℕ) : ℝ) = (2 : ℝ) from rfl, smul_smul]
  norm_num

private lemma hasFDerivAt_half_norm_sq {d : ℕ} (u : Euc d) :
    HasFDerivAt (fun z : Euc d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ u) u :=
  (((hasFDerivAt_id u).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, id_eq]; ring)

private lemma inGamma0_zero_euc (d : ℕ) : InGamma0 (fun _ : Euc d ↦ (0 : EReal)) :=
  ⟨⟨fun _ ↦ by simp, 0, by simp⟩, lowerSemicontinuous_const, fun x hx y hy a b ha hb _ ↦
    EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.mp (by simpa using hx)))
      (mul_nonneg hb (EReal.coe_nonneg.mp (by simpa using hy))))⟩

private lemma inGamma0_closedBall_euc (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    InGamma0 (charIndicator (closedBall (0 : Euc d) R)) :=
  inGamma0_charIndicator_iff.mpr ⟨⟨0, mem_closedBall_self hR⟩, isClosed_closedBall,
    convex_closedBall 0 R⟩

private lemma assumptionA2_closedBall_euc {p q n : ℕ} (P : MinimaxProblem p q n) {R : ℝ}
    (hR : 0 ≤ R) (hh : P.h = charIndicator (closedBall (0 : Euc q) R)) :
    P.AssumptionA2 0 R :=
  ⟨le_rfl, hR,
    hh ▸ isStronglyConvexWith_zero_iff.mpr (inGamma0_closedBall_euc q hR).convex_epigraph,
    fun _ hu ↦ mem_closedBall_zero_iff.mp <| by
      by_contra hnot; exact hu (by rw [hh, charIndicator_of_notMem hnot])⟩

private lemma inGamma0_quad_add_closedBall {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    InGamma0 (fun u : Euc d ↦
      ((c / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc d) 1) u) := by
  convert (inGamma0_closedBall_euc d zero_le_one).add_coe_mul_halfNormSq (c := c) hc using 1
  ext u; rw [add_comm]; simp only [halfNormSq_apply]
  by_cases hm : u ∈ closedBall (0 : Euc d) 1
  · simp only [charIndicator_of_mem hm, zero_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
  · rw [charIndicator_of_notMem hm, ← EReal.coe_mul, EReal.top_add_coe, EReal.top_add_coe]

private lemma isStronglyConvexWith_quad_add_closedBall {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsStronglyConvexWith c (fun u : Euc d ↦
      ((c / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc d) 1) u) := by
  rw [isStronglyConvexWith_iff_strongConvexOn (inGamma0_quad_add_closedBall (d := d) hc).ne_bot]
  have hdom : {u : Euc d | ((c / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
        charIndicator (closedBall (0 : Euc d) 1) u ≠ ⊤} = closedBall (0 : Euc d) 1 := by
    ext u; simp only [Set.mem_ofPred_eq,
      EReal.add_ne_top_iff_ne_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    exact ⟨fun h ↦ by by_contra hnot; exact h (charIndicator_of_notMem hnot),
      fun hm ↦ by simp [charIndicator_of_mem hm]⟩
  rw [hdom]; refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := ((isStronglyConvexWith_iff_strongConvexOn (fun _ ↦ EReal.coe_ne_bot _)).mp
    (isStronglyConvexWith_half_mul_norm_sq (H := Euc d) c)).2
    (EReal.coe_ne_top (c / 2 * ‖x‖ ^ 2)) (EReal.coe_ne_top (c / 2 * ‖y‖ ^ 2)) ha hb hab
  have hto : ∀ z ∈ closedBall (0 : Euc d) 1, (((c / 2 * ‖z‖ ^ 2 : ℝ) : EReal) +
      charIndicator (closedBall (0 : Euc d) 1) z).toReal = c / 2 * ‖z‖ ^ 2 := fun z hz ↦ by
    rw [charIndicator_of_mem hz, add_zero, EReal.toReal_coe]
  dsimp only at hsc ⊢; rw [hto _ ((convex_closedBall 0 1) hx hy ha hb hab), hto _ hx, hto _ hy]
  simpa only [EReal.toReal_coe] using hsc

private lemma proximalOp_eq_self_of_isMin {d : ℕ} {g : Euc d → EReal} (hg : InGamma0 g)
    {η : ℝ≥0} (hη : 0 < η) {x : Euc d} (hmin : IsMinOn g Set.univ x) :
    proximalOp g η x = x := by
  symm; refine (eq_proximalOp_iff_mem_subdifferential hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous hη).mpr ?_
  rwa [sub_self, smul_zero,
    zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc d)) hg.isProperPotential]

private lemma proximalOp_zero_fun {d : ℕ} {η : ℝ≥0} (hη : 0 < η) (x : Euc d) :
    proximalOp (fun _ : Euc d ↦ (0 : EReal)) η x = x :=
  proximalOp_eq_self_of_isMin (inGamma0_zero_euc d) hη isMinOn_const

private lemma proximalOp_closedBall_of_mem {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {η : ℝ≥0} (hη : 0 < η)
    {x : Euc d} (hx : x ∈ closedBall (0 : Euc d) R) :
    proximalOp (charIndicator (closedBall (0 : Euc d) R)) η x = x :=
  proximalOp_eq_self_of_isMin (inGamma0_closedBall_euc d hR) hη fun z _ ↦ by
    by_cases hzm : z ∈ closedBall (0 : Euc d) R <;> simp [charIndicator_of_mem hx, hzm]

private lemma proximalOp_quad_add_closedBall_one_of_ge {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {η : ℝ≥0} (hη : 0 < η) {x : Euc d} (hx : 1 + c * (η : ℝ) ≤ ‖x‖) :
    proximalOp (fun u : Euc d ↦
        ((c / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc d) 1) u) η x =
      (‖x‖⁻¹) • x := by
  have hg := inGamma0_quad_add_closedBall (d := d) hc
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hcn : 0 ≤ c * (η : ℝ) := mul_nonneg hc hη_pos.le
  have hx_pos : 0 < ‖x‖ := by linarith
  set p : Euc d := (‖x‖⁻¹) • x
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hp_mem : p ∈ closedBall (0 : Euc d) 1 := by rw [mem_closedBall_zero_iff, hp_norm]
  symm; refine (eq_proximalOp_iff_mem_subdifferential hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous hη).mpr ?_
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hg.ne_bot _, by rw [charIndicator_of_mem hp_mem, add_zero]; exact EReal.coe_ne_top _,
    fun z ↦ ?_⟩
  by_cases hzm : z ∈ closedBall (0 : Euc d) 1
  · have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzm
    have hsub_eq : (η : ℝ)⁻¹ • (x - p) = ((‖x‖ - 1) / (η : ℝ)) • p := by
      have hx_eq : x = ‖x‖ • p := by rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      conv_lhs => enter [2, 1]; rw [hx_eq]
      rw [show ‖x‖ • p - p = (‖x‖ - 1) • p by module, smul_smul]; congr 1; ring
    have hinner_eq : ⟪z - p, (η : ℝ)⁻¹ • (x - p)⟫ = ((‖x‖ - 1) / (η : ℝ)) * (⟪z, p⟫ - 1) := by
      rw [hsub_eq, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hp_norm,
        one_pow]
    have hcs : ⟪z, p⟫ ≤ ‖z‖ := (real_inner_le_norm z p).trans_eq (by rw [hp_norm, mul_one])
    have hdiff_ge : c ≤ (‖x‖ - 1) / (η : ℝ) := (le_div_iff₀ hη_pos).mpr (by linarith)
    rw [charIndicator_of_mem hp_mem, charIndicator_of_mem hzm, add_zero, add_zero,
      innerₗ_apply_apply, hinner_eq, hp_norm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz_norm)
        (by nlinarith : c * (1 + ‖z‖) / 2 - (‖x‖ - 1) / (η : ℝ) ≤ 0),
      mul_le_mul_of_nonneg_left (by linarith : ⟪z, p⟫ - 1 ≤ ‖z‖ - 1)
        (div_nonneg (sub_nonneg.mpr (by linarith)) hη_pos.le)]
  · rw [charIndicator_of_notMem hzm, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

private lemma proximalOp_closedBall_one_of_ge {d : ℕ} {η : ℝ≥0} (hη : 0 < η)
    {x : Euc d} (hx : 1 ≤ ‖x‖) :
    proximalOp (charIndicator (closedBall (0 : Euc d) 1)) η x = (‖x‖⁻¹) • x := by
  convert proximalOp_quad_add_closedBall_one_of_ge (d := d) le_rfl hη (by simpa using hx) using 2
  ext u; simp

private lemma sqp2 {x a b c : ℝ} {k m : ℕ} (hm : m = 4 * k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ x ^ k) (hba : b ≤ a ^ 2) (hcb : c ≤ b ^ 2) : c ≤ x ^ m := by
  rw [hm, mul_comm, pow_mul, show (x ^ k) ^ 4 = ((x ^ k) ^ 2) ^ 2 by ring]
  exact hcb.trans (pow_le_pow_left₀ hb (hba.trans (pow_le_pow_left₀ ha hax 2)) 2)

private lemma psq2 {x a b c : ℝ} {k m : ℕ} (hm : m = 4 * k) (hx : 0 ≤ x)
    (hxa : x ^ k ≤ a) (hab : a ^ 2 ≤ b) (hbc : b ^ 2 ≤ c) : x ^ m ≤ c := by
  rw [hm, mul_comm, pow_mul, show (x ^ k) ^ 4 = ((x ^ k) ^ 2) ^ 2 by ring]
  exact (pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) hxa 2).trans hab) 2).trans hbc

private lemma exp_div_le_pow {M : ℝ} (hM : 1 < M) (k : ℕ) :
    Real.exp ((k : ℝ) / M) ≤ (M / (M - 1)) ^ k := by
  have h1 : (M - 1) / M ≤ Real.exp (-(1 / M)) := by
    rw [show (M - 1) / M = -(1 / M) + 1 by field_simp; ring]; exact Real.add_one_le_exp _
  have h3 : Real.exp (1 / M) ≤ M / (M - 1) := by
    rw [show (1 / M : ℝ) = -(-(1 / M)) by ring, Real.exp_neg,
      show M / (M - 1) = ((M - 1) / M)⁻¹ by field_simp]
    exact inv_anti₀ (div_pos (sub_pos.mpr hM) (by positivity)) h1
  calc Real.exp ((k : ℝ) / M) = (Real.exp (1 / M)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (M / (M - 1)) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h3 k

private lemma pow_one_add_le_exp {M : ℝ} (hM : 0 < M) (k : ℕ) :
    (1 + 1 / M) ^ k ≤ Real.exp ((k : ℝ) / M) := by
  calc (1 + 1 / M) ^ k ≤ (Real.exp (1 / M)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / M)]) k
    _ = Real.exp ((k : ℝ) / M) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_five_quarters_le_seven_halves : Real.exp (5 / 4) ≤ 7 / 2 := by
  have hp5 : (256 / 255 : ℝ) ^ 5 ≤ 258 / 253 := by norm_num
  have hp40 : (256 / 255 : ℝ) ^ 40 ≤ 69 / 59 := by
    rw [show (40 : ℕ) = 5 * 8 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) hp5 8).trans (by norm_num)
  have hp320 : (256 / 255 : ℝ) ^ 320 ≤ 7 / 2 := by
    rw [show (320 : ℕ) = 40 * 8 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) hp40 8).trans (by norm_num)
  have hex := exp_div_le_pow (by norm_num : (1 : ℝ) < 256) 320
  norm_num at hex; exact hex.trans hp320

private lemma seven_halves_lt_exp_321_div_256 : (7 / 2 : ℝ) < Real.exp (321 / 256) := by
  have h4 : (1003911 / 1000000 : ℝ) ≤ (1025 / 1024 : ℝ) ^ 4 := by norm_num
  have h16 := sqp2 (m := 16) rfl (by norm_num) (by norm_num) h4
    (by norm_num : (1007837 / 1000000 : ℝ) ≤ _ ^ 2) (by norm_num : (1015735 / 1000000 : ℝ) ≤ _ ^ 2)
  have h64 := sqp2 (m := 64) rfl (by norm_num) (by norm_num) h16
    (by norm_num : (1031717 / 1000000 : ℝ) ≤ _ ^ 2) (by norm_num : (1064439 / 1000000 : ℝ) ≤ _ ^ 2)
  have h256 := sqp2 (m := 256) rfl (by norm_num) (by norm_num) h64
    (by norm_num : (1133030 / 1000000 : ℝ) ≤ _ ^ 2) (by norm_num : (1283756 / 1000000 : ℝ) ≤ _ ^ 2)
  have h1024 := sqp2 (m := 1024) rfl (by norm_num) (by norm_num) h256
    (by norm_num : (1648029 / 1000000 : ℝ) ≤ _ ^ 2) (by norm_num : (2715999 / 1000000 : ℝ) ≤ _ ^ 2)
  have h1284 : (7 / 2 : ℝ) < (1025 / 1024 : ℝ) ^ 1284 := by
    rw [show (1284 : ℕ) = 1024 + 256 + 4 by norm_num, pow_add, pow_add]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul
      (mul_le_mul h1024 h256 (by positivity) (by positivity)) h4 (by positivity) (by positivity))
  have hex := pow_one_add_le_exp (by norm_num : (0 : ℝ) < 1024) 1284
  norm_num at hex; exact h1284.trans_le hex

private lemma exp_31_div_25_le_seven_halves : Real.exp (31 / 25) ≤ 7 / 2 := by
  have hp2 : (50 / 49 : ℝ) ^ 2 ≤ 1041233 / 1000000 := by norm_num
  have hp8 := psq2 (m := 8) rfl (by norm_num) hp2
    (by norm_num : _ ^ 2 ≤ (1084167 / 1000000 : ℝ)) (by norm_num : _ ^ 2 ≤ (1175419 / 1000000 : ℝ))
  have hp32 := psq2 (m := 32) rfl (by norm_num) hp8
    (by norm_num : _ ^ 2 ≤ (1381610 / 1000000 : ℝ)) (by norm_num : _ ^ 2 ≤ (1908847 / 1000000 : ℝ))
  have hp16 : (50 / 49 : ℝ) ^ 16 ≤ 1381610 / 1000000 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp8 2).trans (by norm_num)
  have hp4 : (50 / 49 : ℝ) ^ 4 ≤ 1084167 / 1000000 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp2 2).trans (by norm_num)
  have hp62 : (50 / 49 : ℝ) ^ 62 ≤ 7 / 2 := by
    rw [show (62 : ℕ) = 32 + 16 + 8 + 4 + 2 by norm_num, pow_add, pow_add, pow_add, pow_add]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hp32 hp16 (by positivity) (by positivity))
      hp8 (by positivity) (by positivity)) hp4 (by positivity) (by positivity)) hp2
      (by positivity) (by positivity)).trans (by norm_num)
  have hex := exp_div_le_pow (by norm_num : (1 : ℝ) < 50) 62
  rw [show ((62 : ℕ) : ℝ) / 50 = 31 / 25 by norm_num,
    show (50 : ℝ) / (50 - 1) = 50 / 49 by norm_num] at hex
  exact hex.trans hp62

private lemma seven_halves_lt_exp_32_div_25 : (7 / 2 : ℝ) < Real.exp (32 / 25) := by
  have h8 : (11715 / 10000 : ℝ) ≤ (51 / 50 : ℝ) ^ 8 := by norm_num
  have h64 : (7 / 2 : ℝ) < (51 / 50 : ℝ) ^ 64 := by
    rw [show (64 : ℕ) = 8 * 8 by norm_num, pow_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h8 8)
  have hex := pow_one_add_le_exp (by norm_num : (0 : ℝ) < 50) 64
  rw [show (1 + 1 / (50 : ℝ)) = 51 / 50 by norm_num,
    show ((64 : ℕ) : ℝ) / 50 = 32 / 25 by norm_num] at hex
  exact h64.trans_le hex

/-! ### Counterexample 10: Omitting $b \ge 0$ in Lemma A.1(c) & Theorem B.1 -/

private lemma inGamma0_two_norm_sub_e10 :
    InGamma0 (fun w : Euc 1 ↦ ((2 * ‖w - (2 : ℝ) • e10‖ : ℝ) : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.mpr
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).lowerSemicontinuous,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx hy ⊢
  change 2 * ‖a • x.1 + b • y.1 - (2 : ℝ) • e10‖ ≤ a * x.2 + b * y.2
  have hsp : (a • x.1 + b • y.1) - (2 : ℝ) • e10 =
      a • (x.1 - (2 : ℝ) • e10) + b • (y.1 - (2 : ℝ) • e10) := by
    conv_lhs => rw [← one_smul ℝ ((2 : ℝ) • e10), ← hab]
    module
  have htr : ‖a • (x.1 - (2 : ℝ) • e10) + b • (y.1 - (2 : ℝ) • e10)‖ ≤
      a * ‖x.1 - (2 : ℝ) • e10‖ + b * ‖y.1 - (2 : ℝ) • e10‖ :=
    (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  rw [hsp]; nlinarith

/-- **Counterexample to $\phi_\gamma \le \phi_0$ and $\Psi_\gamma(\widetilde{w}^0) -
\Psi_\gamma^\star \le \Psi_0(\widetilde{w}_0) - \Psi_0^\star + \gamma B_{\phi_0}$ without
$b \ge 0$ on $\mathrm{dom}(h)$** (`suppdocs/SGM_supp_docs_part1.tex:82`,
`SGM_supp_docs_part2.tex:514-515`). -/
theorem counterexample_phiGamma_le_phi0_without_b_nonneg :
    ∃ (S : NLSetup 1 1 1 1) (JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1))
      (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1) (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1),
      let e0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
      S.toMinimaxProblem.AssumptionA0 gradW gradU ∧
      S.AssumptionA1 JComp (fun _ ↦ 0) (fun _ ↦ 1) 1 ∧
      S.toMinimaxProblem.AssumptionA2 0 1 ∧
      (∀ u : Euc 1, S.h u ≠ ⊤ → S.b u ≤ (-1 / 2 : ℝ)) ∧
      S.toMinimaxProblem.Psi0Star = (2 : EReal) ∧
      ¬ (S.phiGamma 1 0 ≤ S.phi0 0) ∧
      ¬ (S.PsiGamma 1 0 ≤ S.toMinimaxProblem.Psi0 0) ∧
      ¬ ((S.PhiGamma 1 0 + (S.f 0).toReal) -
          (S.PhiGamma 1 ((2 : ℝ) • e0) + (S.f ((2 : ℝ) • e0)).toReal) ≤
          (S.toMinimaxProblem.Psi0 0).toReal - 2 + 1 * (-1 / 2 : ℝ)) ∧
      ¬ ((S.PsiGamma 1 0).toReal - (⨅ w : Euc 1, S.PsiGamma 1 w).toReal ≤
          (S.toMinimaxProblem.Psi0 0).toReal - (S.toMinimaxProblem.Psi0Star).toReal +
            1 * (-1 / 2 : ℝ)) := by
  let S : NLSetup 1 1 1 1 := {
    FComp := fun _ w ↦ w, K := ContinuousLinearMap.id ℝ (Euc 1),
    f := fun w ↦ ((2 * ‖w - (2 : ℝ) • e10‖ : ℝ) : EReal),
    h := charIndicator (closedBall (0 : Euc 1) 1), hn := Nat.succ_pos 0,
    hf := inGamma0_two_norm_sub_e10, hh := inGamma0_closedBall_euc 1 zero_le_one,
    b := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - 1, gradB := id,
    hb_deriv := fun u ↦ (hasFDerivAt_half_norm_sq u).sub_const 1,
    hb_strong := by
      rw [strongConvexOn_iff_convex]
      convert convexOn_const (-1 : ℝ) convex_univ using 1; ext z; ring }
  let JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1) := fun _ _ ↦ ContinuousLinearMap.id ℝ (Euc 1)
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ u
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ w _ ↦ w
  have hh_eq : ∀ u, S.h u = charIndicator (closedBall (0 : Euc 1) 1) u := fun _ ↦ rfl
  have hFAvg : ∀ w, S.FAvg w = w := fun w ↦ by simp [S, NLSetup.FAvg_apply]
  have hPhi0_at : ∀ v : Euc 1, S.phi0 v = ((‖v‖ : ℝ) : EReal) := fun v ↦ by
    rw [NLSetup.phi0_apply, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · by_cases hm : u ∈ closedBall (0 : Euc 1) 1
      · have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hm
        rw [hh_eq, charIndicator_of_mem hm, sub_zero, EReal.coe_le_coe_iff, innerₗ_apply_apply,
          ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        exact (real_inner_le_norm u v).trans (by nlinarith [norm_nonneg v])
      · rw [hh_eq, charIndicator_of_notMem hm, EReal.sub_top]; exact bot_le
    · let s : Euc 1 := if 0 ≤ v 0 then e10 else -e10
      have hm : s ∈ closedBall (0 : Euc 1) 1 := by
        rw [mem_closedBall_zero_iff]; dsimp only [s]; split_ifs <;> simp [norm_e10]
      refine le_iSup_of_le s ?_
      rw [hh_eq, charIndicator_of_mem hm, sub_zero, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, euc1_inner_eq_mul,
        euc1_norm_eq_abs]
      dsimp only [s]; split_ifs with hv
      · simp [e10, EuclideanSpace.single, abs_of_nonneg hv]
      · simp [e10, EuclideanSpace.single, abs_of_neg (not_le.mp hv)]
  have h2e10 : ‖(2 : ℝ) • e10‖ = 2 := by
    rw [norm_smul, norm_e10, Real.norm_of_nonneg zero_le_two, mul_one]
  have hPsi0_lb : ∀ w : Euc 1, (2 : EReal) ≤ S.toMinimaxProblem.Psi0 w := fun w ↦ by
    have hphi_lb : ((‖w‖ : ℝ) : EReal) ≤ S.toMinimaxProblem.Phi0 w := by
      rw [← S.phi0_FAvg_eq_Phi0, hFAvg, hPhi0_at]
    have htr := norm_add_le w ((2 : ℝ) • e10 - w); rw [add_sub_cancel, h2e10, norm_sub_rev] at htr
    rw [MinimaxProblem.Psi0_apply, NLSetup.toMinimaxProblem_f]
    calc ((2 : ℝ) : EReal) ≤ ((‖w‖ + 2 * ‖w - (2 : ℝ) • e10‖ : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith [norm_nonneg (w - (2 : ℝ) • e10)])
      _ = ((‖w‖ : ℝ) : EReal) + S.f w := by rw [EReal.coe_add]
      _ ≤ S.toMinimaxProblem.Phi0 w + S.f w := add_le_add hphi_lb le_rfl
  have hA0 : S.toMinimaxProblem.AssumptionA0 gradW gradU :=
    ⟨⟨2, hPsi0_lb⟩, fun _ _ u ↦ (innerSL ℝ u).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [S, innerSL_apply_apply, real_inner_comm]),
      fun _ w _ ↦ (innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [S, innerSL_apply_apply]),
      fun _ _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [S, NLSetup.toMinimaxProblem_HComp, ContinuousLinearMap.id_apply, map_add,
          map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]; exact le_rfl⟩⟩
  have hA1 : S.AssumptionA1 JComp (fun _ ↦ 0) (fun _ ↦ 1) 1 :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, zero_lt_one, fun _ w ↦ hasFDerivAt_id w,
      fun _ _ _ ↦ by simp [JComp], fun _ _ ↦ by simp [JComp], fun _ ↦ by simp [JComp]⟩
  have hA2 : S.toMinimaxProblem.AssumptionA2 0 1 :=
    assumptionA2_closedBall_euc S.toMinimaxProblem zero_le_one (NLSetup.toMinimaxProblem_h S)
  have hf_0_e : S.f 0 = ((4 : ℝ) : EReal) := by
    change ((2 * ‖(0 : Euc 1) - (2 : ℝ) • e10‖ : ℝ) : EReal) = ((4 : ℝ) : EReal)
    rw [zero_sub, norm_neg, h2e10, EReal.coe_eq_coe_iff]; norm_num
  have hPsi0_2e0 : S.toMinimaxProblem.Psi0 ((2 : ℝ) • e10) = ((2 : ℝ) : EReal) := by
    rw [MinimaxProblem.Psi0_apply, ← S.phi0_FAvg_eq_Phi0, hFAvg, hPhi0_at, h2e10,
      NLSetup.toMinimaxProblem_f]; simp [S]
  have hPsi0Star : S.toMinimaxProblem.Psi0Star = ((2 : ℝ) : EReal) :=
    le_antisymm ((iInf_le _ ((2 : ℝ) • e10)).trans_eq hPsi0_2e0) (le_iInf hPsi0_lb)
  have hPsi0_0 : S.toMinimaxProblem.Psi0 0 = ((4 : ℝ) : EReal) := by
    rw [MinimaxProblem.Psi0_apply, ← S.phi0_FAvg_eq_Phi0, hFAvg, hPhi0_at, norm_zero,
      EReal.coe_zero, zero_add, NLSetup.toMinimaxProblem_f, hf_0_e]
  have hphiG_0 : S.phiGamma 1 0 = ((1 : ℝ) : EReal) := by
    rw [NLSetup.phiGamma_apply, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun u ↦ ?_)
      (le_iSup_of_le (0 : Euc 1) (by simp [S, NLSetup.hSmoothed_apply]))
    by_cases hm : u ∈ closedBall (0 : Euc 1) 1
    · simp only [S, NLSetup.hSmoothed_apply, charIndicator_of_mem hm, zero_add, map_zero,
        EReal.coe_zero, zero_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg ‖u‖]
    · simp only [S, NLSetup.hSmoothed_apply, charIndicator_of_notMem hm]; exact bot_le
  have hphiG_2e0 : S.phiGamma 1 ((2 : ℝ) • e10) = ((5 / 2 : ℝ) : EReal) := by
    rw [NLSetup.phiGamma_apply, TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun u ↦ ?_) (le_iSup_of_le e10 ?_)
    · by_cases hm : u ∈ closedBall (0 : Euc 1) 1
      · have hu_le : u 0 ≤ 1 := (le_abs_self _).trans <| by
          rw [← euc1_norm_eq_abs]; exact mem_closedBall_zero_iff.mp hm
        simp only [S, NLSetup.hSmoothed_apply, charIndicator_of_mem hm, zero_add,
          ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, innerₗ_apply_apply,
          euc1_inner_eq_mul, euc1_norm_eq_abs, sq_abs]
        rw [show ((2 : ℝ) • e10) 0 = 2 by simp [e10, EuclideanSpace.single], ← EReal.coe_sub,
          EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (u 0 - 2), show u 0 - 2 ≤ -1 by linarith]
      · simp only [S, NLSetup.hSmoothed_apply, charIndicator_of_notMem hm]; exact bot_le
    · have hm1 : e10 ∈ closedBall (0 : Euc 1) 1 := by rw [mem_closedBall_zero_iff, norm_e10]
      simp only [S, NLSetup.hSmoothed_apply, charIndicator_of_mem hm1, zero_add,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, innerₗ_apply_apply,
        euc1_inner_eq_mul, norm_e10, PiLp.smul_apply, smul_eq_mul,
        show e10 0 = 1 by simp [e10, EuclideanSpace.single], ← EReal.coe_sub,
        EReal.coe_le_coe_iff]; norm_num
  have hPhiG_0 : S.PhiGamma 1 0 = 1 := by
    change (S.phiGamma 1 (S.FAvg 0)).toReal = 1; rw [hFAvg, hphiG_0, EReal.toReal_coe]
  have hPhiG_2e0 : S.PhiGamma 1 ((2 : ℝ) • e10) = 5 / 2 := by
    change (S.phiGamma 1 (S.FAvg ((2 : ℝ) • e10))).toReal = 5 / 2
    rw [hFAvg, hphiG_2e0, EReal.toReal_coe]
  have hf_0 : (S.f 0).toReal = 4 := by rw [hf_0_e, EReal.toReal_coe]
  have hf_2e0 : (S.f ((2 : ℝ) • e10)).toReal = 0 := by simp [S]
  have hPsiG_lb : ∀ w : Euc 1, ((1 : ℝ) : EReal) ≤ S.PsiGamma 1 w := fun w ↦ by
    have hphi_lb : ((1 : ℝ) : EReal) ≤ S.phiGamma 1 (S.FAvg w) := by
      rw [NLSetup.phiGamma_apply, TauCeti.fenchelConjugate_apply]
      exact le_iSup_of_le (0 : Euc 1) (by simp [S, NLSetup.hSmoothed_apply])
    have hne_top := (S.hSmoothed_conjugate_gradient_spec
      (by simpa only [NLSetup.toMinimaxProblem_h] using hA2.strongConvex) zero_le_one
      (by norm_num : (0 : ℝ) < 0 + 1) (μh := 0)).1 (S.K.adjoint (S.FAvg w))
    have hne_bot :=
      (S.hSmoothed_inGamma0 zero_le_one).fenchelConjugate.ne_bot (S.K.adjoint (S.FAvg w))
    change ((1 : ℝ) : EReal) ≤ ((S.PhiGamma 1 w : ℝ) : EReal) + S.f w
    rw [show ((S.PhiGamma 1 w : ℝ) : EReal) = S.phiGamma 1 (S.FAvg w) by
      change ((S.phiGamma 1 (S.FAvg w)).toReal : EReal) = _
      rw [NLSetup.phiGamma_apply]; exact EReal.coe_toReal hne_top hne_bot]
    exact le_trans (by simp) (add_le_add hphi_lb (EReal.coe_nonneg.mpr (by positivity)))
  have hinf_le : (⨅ w : Euc 1, S.PsiGamma 1 w).toReal ≤ 5 / 2 := by
    have h1 : ((1 : ℝ) : EReal) ≤ ⨅ w : Euc 1, S.PsiGamma 1 w := le_iInf hPsiG_lb
    have h2 : ⨅ w : Euc 1, S.PsiGamma 1 w ≤ ((5 / 2 : ℝ) : EReal) :=
      (iInf_le _ ((2 : ℝ) • e10)).trans_eq (by
        change ((S.PhiGamma 1 ((2 : ℝ) • e10) : ℝ) : EReal) + S.f ((2 : ℝ) • e10) = _
        rw [hPhiG_2e0]; simp [S])
    have hb : ⨅ w : Euc 1, S.PsiGamma 1 w ≠ ⊥ :=
      fun h ↦ by rw [h] at h1; exact absurd h1 (by decide)
    have ht : ⨅ w : Euc 1, S.PsiGamma 1 w ≠ ⊤ :=
      fun h ↦ by rw [h] at h2; exact absurd h2 (by decide)
    rwa [← EReal.coe_toReal ht hb, EReal.coe_le_coe_iff] at h2
  refine ⟨S, JComp, gradW, gradU, hA0, hA1, hA2, fun u hu ↦ ?_, hPsi0Star, ?_, ?_, ?_, ?_⟩
  · have hu1 : ‖u‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp <| by by_contra hnot; exact hu (charIndicator_of_notMem hnot)
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 - 1 ≤ -1 / 2; nlinarith [norm_nonneg u]
  · rw [hphiG_0, hPhi0_at, norm_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    norm_num
  · change ¬ (((S.PhiGamma 1 0 : ℝ) : EReal) + S.f 0 ≤ S.toMinimaxProblem.Psi0 0)
    rw [hPhiG_0, hf_0_e, hPsi0_0, ← EReal.coe_add, EReal.coe_le_coe_iff]; norm_num
  · change ¬ ((S.PhiGamma 1 0 + (S.f 0).toReal) -
        (S.PhiGamma 1 ((2 : ℝ) • e10) + (S.f ((2 : ℝ) • e10)).toReal) ≤
        (S.toMinimaxProblem.Psi0 0).toReal - 2 + 1 * (-1 / 2 : ℝ))
    rw [hPhiG_0, hf_0, hPhiG_2e0, hf_2e0, hPsi0_0, EReal.toReal_coe]; norm_num
  · change ¬ ((((S.PhiGamma 1 0 : ℝ) : EReal) + S.f 0).toReal -
        (⨅ w : Euc 1, S.PsiGamma 1 w).toReal ≤ _)
    rw [hPhiG_0, hf_0_e, ← EReal.coe_add, EReal.toReal_coe, hPsi0_0, EReal.toReal_coe,
      hPsi0Star, EReal.toReal_coe]; linarith

/-! ### Counterexample 11: Full-Shuffling Failure Without `AssumptionA4` -/

private def ce11Prob1 : MinimaxProblem 1 2 2 := {
  HComp := fun _ w u ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + w 0 * u 1 -
    (5 / 2 : ℝ) * ‖u‖ ^ 2 - 4 * u 0 * u 1 + 100 * u 0 + 4 * u 1,
  f := fun _ ↦ 0, h := charIndicator (closedBall (0 : Euc 2) 1),
  hn := by decide, hf := inGamma0_zero_euc 1, hh := inGamma0_closedBall_euc 2 zero_le_one }

private def ce11Prob2 : MinimaxProblem 1 2 2 := {
  HComp := fun _ w u ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + w 0 * u 1 -
    2 * (u 0 + u 1) ^ 2 + 100 * u 0 + 4 * u 1,
  f := fun _ ↦ 0,
  h := fun u ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc 2) 1) u,
  hn := by decide, hf := inGamma0_zero_euc 1,
  hh := inGamma0_quad_add_closedBall (d := 2) zero_le_one }

private def ce11GradW : Fin 2 → Euc 1 → Euc 2 → Euc 1 := fun _ w u ↦ (w 0 + u 1) • e10
private def ce11GradU1 : Fin 2 → Euc 1 → Euc 2 → Euc 2 :=
  fun _ w u ↦ (-5 * u 0 - 4 * u 1 + 100) • e20 + (w 0 - 4 * u 0 - 5 * u 1 + 4) • e21
private def ce11GradU2 : Fin 2 → Euc 1 → Euc 2 → Euc 2 :=
  fun _ w u ↦ (-4 * u 0 - 4 * u 1 + 100) • e20 + (w 0 - 4 * u 0 - 4 * u 1 + 4) • e21

private lemma ce11_HAvg1_eq (w : Euc 1) (u : Euc 2) :
    ce11Prob1.HAvg w u = (1 / 2 : ℝ) * (w 0) ^ 2 + w 0 * u 1 -
      (5 / 2 : ℝ) * ‖u‖ ^ 2 - 4 * u 0 * u 1 + 100 * u 0 + 4 * u 1 := by
  simp only [ce11Prob1, MinimaxProblem.HAvg_apply, Fin.sum_univ_two]; ring

private lemma ce11_prob2_val_eq (w : Euc 1) (z : Euc 2) :
    ((ce11Prob2.HAvg w z : ℝ) : EReal) - ce11Prob2.h z =
      ((ce11Prob1.HAvg w z : ℝ) : EReal) - ce11Prob1.h z := by
  by_cases hzm : z ∈ closedBall (0 : Euc 2) 1
  · simp only [ce11Prob2, ce11Prob1, MinimaxProblem.HAvg_apply, Fin.sum_univ_two,
      charIndicator_of_mem hzm, add_zero, sub_zero, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
      euc2_norm_sq]; ring
  · rw [show ce11Prob2.h z = ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) +
        charIndicator (closedBall (0 : Euc 2) 1) z from rfl,
      show ce11Prob1.h z = charIndicator (closedBall (0 : Euc 2) 1) z from rfl,
      charIndicator_of_notMem hzm, EReal.coe_add_top, EReal.sub_top, EReal.sub_top]

private lemma ce11_HComp_hasFDerivAt_w {g : Euc 2 → ℝ} (w : Euc 1) (u : Euc 2) :
    HasFDerivAt (fun w' : Euc 1 ↦ (1 / 2 : ℝ) * (w' 0) ^ 2 + w' 0 * u 1 + g u)
      (innerSL ℝ ((w 0 + u 1) • e10)) w := by
  have hd0 := hasFDerivAt_coord_idx 0 w
  refine ((((hd0.pow 2).const_mul (1 / 2 : ℝ)).add (hd0.mul_const (u 1))).add_const
    (g u)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left, euc1_inner_eq_mul, e10, EuclideanSpace.single, PiLp.single_apply,
    ite_true]; ring

private lemma ce11_HComp1_hasFDerivAt_u (i : Fin 2) (w : Euc 1) (u : Euc 2) :
    HasFDerivAt (fun u' ↦ ce11Prob1.HComp i w u') (innerSL ℝ (ce11GradU1 i w u)) u := by
  have hd0 := hasFDerivAt_coord_idx 0 u; have hd1 := hasFDerivAt_coord_idx 1 u
  have hnsq : HasFDerivAt (fun z : Euc 2 ↦ (5 / 2 : ℝ) * ‖z‖ ^ 2) ((5 : ℝ) • innerSL ℝ u) u :=
    ((hasFDerivAt_half_norm_sq u).const_mul 5).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      by ring)
  refine ((((((hd1.const_mul (w 0)).const_add ((1 / 2 : ℝ) * (w 0) ^ 2)).sub hnsq).sub
    ((hd0.const_mul 4).mul hd1)).add (hd0.const_mul 100)).add
    (hd1.const_mul 4)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ce11GradU1, add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, e20, e21, EuclideanSpace.inner_single_left]
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma ce11_HComp2_hasFDerivAt_u (i : Fin 2) (w : Euc 1) (u : Euc 2) :
    HasFDerivAt (fun u' ↦ ce11Prob2.HComp i w u') (innerSL ℝ (ce11GradU2 i w u)) u := by
  refine (((ce11_HComp1_hasFDerivAt_u i w u).add (hasFDerivAt_half_norm_sq u)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, ce11Prob1, ce11Prob2, euc2_norm_sq]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, innerSL_apply_apply, ce11GradU1, ce11GradU2, inner_add_left,
    real_inner_smul_left, e20, e21, EuclideanSpace.inner_single_left]
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma ce11_prob1_strongConcave (i : Fin 2) (w : Euc 1) :
    StrongConcaveOn univ 1 (fun u ↦ ce11Prob1.HComp i w u) := by
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.neg_apply, ce11Prob1, smul_eq_mul, euc2_norm_sq, PiLp.add_apply, PiLp.smul_apply]
  rw [show b = 1 - a by linarith only [hab], ← sub_nonneg]
  convert mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha) (by linarith : 0 ≤ 1 - a))
    (sq_nonneg ((x 0 + x 1) - (y 0 + y 1))) using 1; ring

private lemma ce11_prob2_concave (i : Fin 2) (w : Euc 1) :
    ConcaveOn ℝ univ (fun u ↦ ce11Prob2.HComp i w u) := by
  convert strongConcaveOn_iff_convex.mp (ce11_prob1_strongConcave i w) using 1
  ext u; simp only [ce11Prob1, ce11Prob2, euc2_norm_sq]; ring

private lemma ce11_prob1_psi0_lb (z : Euc 1) : ((195 / 2 : ℝ) : EReal) ≤ ce11Prob1.Psi0 z := by
  rw [MinimaxProblem.Psi0_apply, show ce11Prob1.f z = 0 from rfl, add_zero,
    MinimaxProblem.Phi0_apply]
  refine le_iSup_of_le e20 ?_
  rw [show ce11Prob1.h e20 = charIndicator (closedBall (0 : Euc 2) 1) e20 from rfl,
    charIndicator_of_mem (by rw [mem_closedBall_zero_iff, norm_e20]), sub_zero,
    EReal.coe_le_coe_iff, ce11_HAvg1_eq, norm_e20]
  simp only [e20, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false]; nlinarith [sq_nonneg (z 0)]

private lemma ce11_a3_of_zero_f {p q n : ℕ} (P : MinimaxProblem p q n) (hf : P.f = fun _ ↦ 0)
    (gradPhi : Euc p → Euc p) {η : ℝ≥0} (hη : 0 < η) :
    P.AssumptionA3 gradPhi η 1 0 := ⟨le_rfl, le_rfl, fun w _ ↦ by
  rw [MinimaxProblem.gradMapping_apply, hf, proximalOp_zero_fun hη,
    show w - (w - (η : ℝ) • gradPhi w) = (η : ℝ) • gradPhi w by abel,
    smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.mpr hη).ne', one_smul, one_mul, add_zero]⟩

private lemma ce11_gradW_var (w : Euc 1) (u : Euc 2) :
    ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ‖ce11GradW i w u - MinimaxProblem.gradWAvg ce11GradW w u‖ ^ 2 ≤
      0 * ‖MinimaxProblem.gradWAvg ce11GradW w u‖ ^ 2 + 0 ^ 2 := by
  rw [MinimaxProblem.gradWAvg_apply, avg_fin2_eq _ rfl]; simp [ce11GradW]

private lemma ce11_prob1_spec :
    ce11Prob1.AssumptionA0 ce11GradW ce11GradU1 ∧ ce11Prob1.AssumptionA2 0 1 ∧
    AssumptionA3_NC ce11Prob1 ce11GradW ce11GradU1 1 11 10 0 0 0 0 ∧
    (∀ {η : ℝ≥0}, 0 < η → ce11Prob1.AssumptionA3 (ce11Prob1.gradPhi0 ce11GradW) η 1 0) := by
  refine ⟨⟨⟨195 / 2, ce11_prob1_psi0_lb⟩, fun _ w u ↦ (ce11_HComp_hasFDerivAt_w
      (g := fun z : Euc 2 ↦ -(5 / 2 : ℝ) * ‖z‖ ^ 2 - 4 * z 0 * z 1 + 100 * z 0 + 4 * z 1) w u
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [ce11Prob1]; ring),
    ce11_HComp1_hasFDerivAt_u,
    fun i w ↦ strongConcaveOn_zero.mp ((ce11_prob1_strongConcave i w).mono zero_le_one)⟩,
    assumptionA2_closedBall_euc ce11Prob1 zero_le_one rfl, ?_,
    fun hη ↦ ce11_a3_of_zero_f ce11Prob1 rfl _ hη⟩
  refine ⟨zero_le_one, by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl,
    ce11_prob1_strongConcave, fun _ w₁ u₁ w₂ u₂ ↦ ?_, ce11_gradW_var, fun w u ↦ ?_⟩
  · rw [euc1_norm_eq_abs, sq_abs, euc2_norm_sq, euc1_norm_eq_abs, sq_abs, euc2_norm_sq]
    simp only [ce11GradW, ce11GradU1, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e10, e20, e21, EuclideanSpace.single, PiLp.single_apply]; norm_num
    nlinarith [sq_nonneg (2 * (w₁ 0 - w₂ 0) + 2 * (u₁ 0 - u₂ 0)),
      sq_nonneg (2 * (w₁ 0 - w₂ 0) + 2 * (u₁ 1 - u₂ 1)), sq_nonneg ((u₁ 0 - u₂ 0) - (u₁ 1 - u₂ 1)),
      sq_nonneg (w₁ 0 - w₂ 0), sq_nonneg (u₁ 0 - u₂ 0), sq_nonneg (u₁ 1 - u₂ 1)]
  · rw [MinimaxProblem.gradUAvg_apply, avg_fin2_eq _ rfl]; simp [ce11GradU1]

private lemma ce11_prob2_spec :
    ce11Prob2.AssumptionA0 ce11GradW ce11GradU2 ∧ ce11Prob2.AssumptionA2 1 1 ∧
    AssumptionA3_NC ce11Prob2 ce11GradW ce11GradU2 0 11 10 0 0 0 0 ∧
    (∀ {η : ℝ≥0}, 0 < η → ce11Prob2.AssumptionA3 (ce11Prob2.gradPhi0 ce11GradW) η 1 0) := by
  have hpsi : ∀ z : Euc 1, ((195 / 2 : ℝ) : EReal) ≤ ce11Prob2.Psi0 z := fun z ↦ by
    have h1 := ce11_prob1_psi0_lb z
    rw [MinimaxProblem.Psi0_apply, show ce11Prob1.f z = 0 from rfl, add_zero] at h1
    rw [MinimaxProblem.Psi0_apply, show ce11Prob2.f z = 0 from rfl, add_zero,
      show ce11Prob2.Phi0 z = ce11Prob1.Phi0 z from by
        simp only [MinimaxProblem.Phi0_apply, ce11_prob2_val_eq]]; exact h1
  refine ⟨⟨⟨195 / 2, hpsi⟩, fun _ w u ↦ (ce11_HComp_hasFDerivAt_w
      (g := fun z : Euc 2 ↦ -2 * (z 0 + z 1) ^ 2 + 100 * z 0 + 4 * z 1) w u
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [ce11Prob2]; ring),
    ce11_HComp2_hasFDerivAt_u, ce11_prob2_concave⟩,
    ⟨zero_le_one, zero_le_one, isStronglyConvexWith_quad_add_closedBall zero_le_one, fun u hu ↦
      mem_closedBall_zero_iff.mp <| by_contra fun hnot ↦ hu (by
        rw [show ce11Prob2.h u = ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
          charIndicator (closedBall (0 : Euc 2) 1) u from rfl,
          charIndicator_of_notMem hnot, EReal.coe_add_top])⟩,
    ?_, fun hη ↦ ce11_a3_of_zero_f ce11Prob2 rfl _ hη⟩
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl,
    fun i w ↦ strongConcaveOn_zero.mpr (ce11_prob2_concave i w), fun _ w₁ u₁ w₂ u₂ ↦ ?_,
    ce11_gradW_var, fun w u ↦ ?_⟩
  · rw [euc1_norm_eq_abs, sq_abs, euc2_norm_sq, euc1_norm_eq_abs, sq_abs, euc2_norm_sq]
    simp only [ce11GradW, ce11GradU2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e10, e20, e21, EuclideanSpace.single, PiLp.single_apply]; norm_num
    nlinarith [sq_nonneg (2 * (w₁ 0 - w₂ 0) + 2 * (u₁ 0 - u₂ 0)),
      sq_nonneg (2 * (w₁ 0 - w₂ 0) + 2 * (u₁ 1 - u₂ 1)), sq_nonneg ((w₁ 0 - w₂ 0) - (u₁ 1 - u₂ 1)),
      sq_nonneg ((u₁ 0 - u₂ 0) - (u₁ 1 - u₂ 1)), sq_nonneg (w₁ 0 - w₂ 0),
      sq_nonneg (u₁ 0 - u₂ 0), sq_nonneg (u₁ 1 - u₂ 1)]
  · rw [MinimaxProblem.gradUAvg_apply, avg_fin2_eq _ rfl]; simp [ce11GradU2]

private lemma ce11_u_ub_of_mem {u : Euc 2} (hmem : u ∈ closedBall (0 : Euc 2) 1) : u 0 ≤ 1 :=
  (le_abs_self _).trans <| by
    have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hmem, norm_nonneg u]
    rw [euc2_norm_sq] at this
    simpa [sq_abs] using (sq_le_one_iff_abs_le_one (u 0)).mp (by nlinarith [sq_nonneg (u 1)])

private lemma ce11_e20_mem : e20 ∈ closedBall (0 : Euc 2) 1 :=
  mem_closedBall_zero_iff.mpr norm_e20.le

private lemma ce11_prob1_u0Star_zero : ce11Prob1.u0Star 0 = e20 := by
  obtain ⟨hA0, hA2, hNC, _⟩ := ce11_prob1_spec
  refine ce11Prob1.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex (by norm_num) ?_
  rw [ce11Prob1.isLowerArgmax_iff_gradU_mem_subdifferential hA0, TauCeti.mem_subdifferential_iff]
  refine ⟨ce11Prob1.hh.ne_bot _, by simp [ce11Prob1, charIndicator_of_mem ce11_e20_mem], fun z ↦ ?_⟩
  by_cases hzm : z ∈ closedBall (0 : Euc 2) 1
  · have hz0 := ce11_u_ub_of_mem hzm
    have havg : MinimaxProblem.gradUAvg ce11GradU1 0 e20 = (95 : ℝ) • e20 := by
      ext j; fin_cases j <;> simp [MinimaxProblem.gradUAvg_apply, ce11GradU1, e20, e21,
        EuclideanSpace.single]; norm_num
    rw [show ce11Prob1.h e20 = charIndicator (closedBall (0 : Euc 2) 1) e20 from rfl,
      show ce11Prob1.h z = charIndicator (closedBall (0 : Euc 2) 1) z from rfl,
      charIndicator_of_mem ce11_e20_mem, charIndicator_of_mem hzm, zero_add, innerₗ_apply_apply,
      ← EReal.coe_zero, EReal.coe_le_coe_iff, havg, real_inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [e20, EuclideanSpace.single, PiLp.sub_apply, PiLp.single_apply,
      RCLike.inner_apply, conj_trivial]; norm_num; linarith
  · simp [ce11Prob1, charIndicator_of_notMem hzm]

private lemma ce11_prob2_u0Star_eq (w : Euc 1) : ce11Prob2.u0Star w = ce11Prob1.u0Star w := by
  obtain ⟨hA0_2, hA2_2, hNC_2, _⟩ := ce11_prob2_spec
  obtain ⟨hA0_1, hA2_1, hNC_1, _⟩ := ce11_prob1_spec
  refine ce11Prob2.u0Star_eq_of_isLowerArgmax hA0_2 hNC_2 hA2_2.strongConvex (by norm_num)
    fun u ↦ ?_
  rw [ce11_prob2_val_eq, ce11_prob2_val_eq]
  exact ce11Prob1.isLowerArgmax_u0Star hA0_1 hNC_1 hA2_1.strongConvex (by norm_num) w u

private lemma ce11_u0Star_snd_nonneg_of_fst_pos {w : Euc 1} (hw : 0 < w 0) :
    0 ≤ (ce11Prob1.u0Star w) 1 := by
  obtain ⟨hA0, hA2, hNC, _⟩ := ce11_prob1_spec; set uStar := ce11Prob1.u0Star w
  by_contra hneg; push Not at hneg
  have hu_mem : uStar ∈ closedBall (0 : Euc 2) 1 := by
    by_contra hnot; exact ce11Prob1.h_u0Star_ne_top hA0 hNC hA2.strongConvex (by norm_num) w
      (charIndicator_of_notMem hnot)
  have hu_n : ‖uStar‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hu_mem, norm_nonneg uStar]
  rw [euc2_norm_sq] at hu_n
  have hu0_lt : uStar 0 < 1 := (le_abs_self _).trans_lt <| by
    by_contra hge; push Not at hge
    have : 1 ≤ uStar 0 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hge 2
    nlinarith [sq_pos_iff.mpr hneg.ne]
  let uFlip : Euc 2 := (uStar 0) • e20 + (-uStar 1) • e21
  have hflip_norm : ‖uFlip‖ ^ 2 = ‖uStar‖ ^ 2 := by
    rw [euc2_norm_sq, euc2_norm_sq]; simp [uFlip, e20, e21, EuclideanSpace.single]
  have hflip_mem : uFlip ∈ closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]
    nlinarith [mem_closedBall_zero_iff.mp hu_mem, norm_nonneg uFlip, norm_nonneg uStar]
  have hmax := ce11Prob1.isLowerArgmax_u0Star hA0 hNC hA2.strongConvex (by norm_num) w uFlip
  rw [show ce11Prob1.h uFlip = charIndicator (closedBall (0 : Euc 2) 1) uFlip from rfl,
    show ce11Prob1.h uStar = charIndicator (closedBall (0 : Euc 2) 1) uStar from rfl,
    charIndicator_of_mem hflip_mem, charIndicator_of_mem hu_mem, sub_zero, sub_zero,
    EReal.coe_le_coe_iff, ce11_HAvg1_eq, ce11_HAvg1_eq, hflip_norm] at hmax
  simp only [uFlip, e20, e21, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at hmax
  nlinarith [mul_pos (neg_pos.mpr hneg) (by linarith : 0 < w 0 - 4 * uStar 0 + 4)]

private lemma ce11_prob1_Phi0Real_gt_of_fst_pos {w : Euc 1} (hw : 0 < w 0) :
    195 / 2 < ce11Prob1.Phi0Real w := by
  obtain ⟨hA0, hA2, hNC, _⟩ := ce11_prob1_spec
  rw [ce11Prob1.Phi0Real_eq hA0 hNC hA2.strongConvex (by norm_num)]
  have hmax := ce11Prob1.isLowerArgmax_u0Star hA0 hNC hA2.strongConvex (by norm_num) w e20
  rw [show ce11Prob1.h e20 = charIndicator (closedBall (0 : Euc 2) 1) e20 from rfl,
    charIndicator_of_mem ce11_e20_mem, sub_zero,
    ← EReal.coe_toReal (ce11Prob1.h_u0Star_ne_top hA0 hNC hA2.strongConvex (by norm_num) w)
      (ce11Prob1.hh.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff, ce11_HAvg1_eq,
      norm_e20] at hmax
  simp only [e20, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false] at hmax; nlinarith [sq_pos_iff.mpr hw.ne']

private lemma ce11_upper_step_fst_pos (P : MinimaxProblem 1 2 2) (hf : P.f = fun _ ↦ 0)
    {u : Euc 2} (hu : u 1 < 0) : 0 < (P.alg2UpperShufflingEpoch ce11GradW (1 / 1000) u 1 0) 0 := by
  rw [MinimaxProblem.alg2UpperShufflingEpoch_apply, hf, proximalOp_zero_fun (by norm_num),
    show (⟨2, by decide⟩ : Fin 3) = (⟨1, by decide⟩ : Fin 2).succ from rfl,
    MinimaxProblem.alg2UpperShufflingInner_succ,
    show (⟨1, by decide⟩ : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
    MinimaxProblem.alg2UpperShufflingInner_succ, Fin.castSucc_zero,
    MinimaxProblem.alg2UpperShufflingInner_zero]
  simp [ce11GradW, e10, EuclideanSpace.single]; linarith

private lemma ce11_lower_epoch_in_inv (P : MinimaxProblem 1 2 2)
    (gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2) {u u2 : Euc 2}
    (hu2_eq : u2 = MinimaxProblem.alg2LowerShufflingInner gradU (1 / 256) 0 1 u ⟨2, by decide⟩)
    (h54 : 5 / 4 ≤ u2 0) (hu2_neg : u2 1 < 0) (hu2_lb : -(3 * (1 / 512 : ℝ) * (5 / 4)) ≤ u2 1)
    (hprox : 5 / 4 ≤ ‖u2‖ → proximalOp P.h (1 / 256) u2 = (‖u2‖⁻¹) • u2) :
    let u' := P.alg2LowerShufflingEpoch gradU (1 / 256) 0 1 u
    u' ∈ closedBall (0 : Euc 2) 1 ∧ 1 - 9 * (1 / 512 : ℝ) ^ 2 ≤ u' 0 ∧
      -3 * (1 / 512 : ℝ) ≤ u' 1 ∧ u' 1 < 0 := by
  have hnorm : 5 / 4 ≤ ‖u2‖ := by
    nlinarith [norm_nonneg u2, show (5 / 4 : ℝ) ^ 2 ≤ ‖u2‖ ^ 2 by rw [euc2_norm_sq]; nlinarith]
  set p : Euc 2 := (‖u2‖⁻¹) • u2
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  have hp1_lt : p 1 < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) hu2_neg
  have hp1_lb : -3 * (1 / 512 : ℝ) ≤ p 1 := by
    rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
      le_div_iff₀ (show (0 : ℝ) < ‖u2‖ by linarith)]; nlinarith
  have hp0_lb : 1 - 9 * (1 / 512 : ℝ) ^ 2 ≤ p 0 := by
    have hp0 : 0 ≤ p 0 := by
      rw [PiLp.smul_apply,
        smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)
    nlinarith [show p 0 ^ 2 + p 1 ^ 2 = 1 by rw [← euc2_norm_sq, hp_norm, one_pow],
      show p 1 ^ 2 ≤ 9 * (1 / 512 : ℝ) ^ 2 by nlinarith, sq_nonneg (p 0)]
  rw [MinimaxProblem.alg2LowerShufflingEpoch_apply, ← hu2_eq, hprox hnorm]
  exact ⟨by rw [mem_closedBall_zero_iff, hp_norm], hp0_lb, hp1_lb, hp1_lt⟩

private def ce11EpochInv (u : Euc 2) : Prop :=
  u ∈ closedBall (0 : Euc 2) 1 ∧ 1 - 9 * (1 / 512 : ℝ) ^ 2 ≤ u 0 ∧ -3 * (1 / 512 : ℝ) ≤ u 1

private lemma ce11_shuffling_snd_neg (S : ℕ) (hS : 1 ≤ S) :
    (ce11Prob1.alg2LowerShuffling ce11GradU1 (1 / 256) 0 (fun _ : Fin S ↦ 1) e20) 1 < 0 ∧
    (ce11Prob2.alg2LowerShuffling ce11GradU2 (1 / 256) 0 (fun _ : Fin S ↦ 1) e20) 1 < 0 := by
  have step : ∀ (P : MinimaxProblem 1 2 2) (gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2)
      (_ : ∀ u, ce11EpochInv u → u 1 ≤ 0 →
        let u' := P.alg2LowerShufflingEpoch gradU (1 / 256) 0 1 u
        ce11EpochInv u' ∧ u' 1 < 0)
      (k : ℕ) (_ : 1 ≤ k) (πs : Fin k → Equiv.Perm (Fin 2)) (_ : ∀ j, πs j = 1),
      let u := P.alg2LowerShuffling gradU (1 / 256) 0 πs e20
      ce11EpochInv u ∧ u 1 < 0 := by
    intro P gradU hstep k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro πs hπ; rw [MinimaxProblem.alg2LowerShuffling_succ, hπ (Fin.last k)]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [MinimaxProblem.alg2LowerShuffling_zero]
        exact hstep e20 ⟨ce11_e20_mem, by simp [e20, EuclideanSpace.single],
          by simp [e20, EuclideanSpace.single]⟩ (by simp [e20, EuclideanSpace.single])
      · obtain ⟨hi, h1u⟩ := ih (Nat.pos_of_ne_zero hk0) (fun j ↦ πs j.castSucc)
          (fun j ↦ hπ j.castSucc)
        exact hstep _ hi h1u.le
  have inner_eq : ∀ (gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2) (u : Euc 2),
      MinimaxProblem.alg2LowerShufflingInner gradU (1 / 256) 0 1 u ⟨2, by decide⟩ =
        let u1 := u + ((1 / 512 : ℝ≥0) : ℝ) • gradU 0 0 u
        u1 + ((1 / 512 : ℝ≥0) : ℝ) • gradU 1 0 u1 := fun gradU u ↦ by
    rw [show (⟨2, by decide⟩ : Fin 3) = (⟨1, by decide⟩ : Fin 2).succ from rfl,
      MinimaxProblem.alg2LowerShufflingInner_succ,
      show (⟨1, by decide⟩ : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      MinimaxProblem.alg2LowerShufflingInner_succ, Fin.castSucc_zero,
      MinimaxProblem.alg2LowerShufflingInner_zero]; norm_num
  have hs1 : ∀ u, ce11EpochInv u → u 1 ≤ 0 →
      let u' := ce11Prob1.alg2LowerShufflingEpoch ce11GradU1 (1 / 256) 0 1 u
      ce11EpochInv u' ∧ u' 1 < 0 := fun u ⟨hm, hu0, hu1l⟩ hu1u ↦ by
    have hu0_ub := ce11_u_ub_of_mem hm
    set u2 := MinimaxProblem.alg2LowerShufflingInner ce11GradU1 (1 / 256) 0 1 u ⟨2, by decide⟩
    have hi : u2 0 = (1 - 10 * (1 / 512 : ℝ) + 41 * (1 / 512 : ℝ) ^ 2) * u 0 +
          (-8 * (1 / 512 : ℝ) + 40 * (1 / 512 : ℝ) ^ 2) * u 1 +
          (200 * (1 / 512 : ℝ) - 516 * (1 / 512 : ℝ) ^ 2) ∧
        u2 1 = (1 - 10 * (1 / 512 : ℝ) + 41 * (1 / 512 : ℝ) ^ 2) * u 1 +
          (8 * (1 / 512 : ℝ) - 40 * (1 / 512 : ℝ) ^ 2) * (1 - u 0) - 380 * (1 / 512 : ℝ) ^ 2 := by
      dsimp only [u2]; rw [inner_eq]; simp only [ce11GradU1, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, e20, e21, EuclideanSpace.single, PiLp.single_apply, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat]; constructor <;> (norm_num; ring)
    have hres := ce11_lower_epoch_in_inv ce11Prob1 ce11GradU1 (u := u) (u2 := u2) rfl
      (by nlinarith) (by nlinarith) (by nlinarith)
      (fun _ ↦ proximalOp_closedBall_one_of_ge (by norm_num) (by linarith))
    exact ⟨⟨hres.1, hres.2.1, hres.2.2.1⟩, hres.2.2.2⟩
  have hs2 : ∀ u, ce11EpochInv u → u 1 ≤ 0 →
      let u' := ce11Prob2.alg2LowerShufflingEpoch ce11GradU2 (1 / 256) 0 1 u
      ce11EpochInv u' ∧ u' 1 < 0 := fun u ⟨hm, hu0, hu1l⟩ hu1u ↦ by
    have hu0_ub := ce11_u_ub_of_mem hm
    set u2 := MinimaxProblem.alg2LowerShufflingInner ce11GradU2 (1 / 256) 0 1 u ⟨2, by decide⟩
    have hi : u2 0 = (1 - 8 * (1 / 512 : ℝ) + 32 * (1 / 512 : ℝ) ^ 2) * u 0 +
          (-8 * (1 / 512 : ℝ) + 32 * (1 / 512 : ℝ) ^ 2) * u 1 +
          (200 * (1 / 512 : ℝ) - 416 * (1 / 512 : ℝ) ^ 2) ∧
        u2 1 = (1 - 8 * (1 / 512 : ℝ) + 32 * (1 / 512 : ℝ) ^ 2) * u 1 +
          (8 * (1 / 512 : ℝ) - 32 * (1 / 512 : ℝ) ^ 2) * (1 - u 0) - 384 * (1 / 512 : ℝ) ^ 2 := by
      dsimp only [u2]; rw [inner_eq]; simp only [ce11GradU2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, e20, e21, EuclideanSpace.single, PiLp.single_apply, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat]; constructor <;> (norm_num; ring)
    have hres := ce11_lower_epoch_in_inv ce11Prob2 ce11GradU2 (u := u) (u2 := u2) rfl
      (by nlinarith) (by nlinarith) (by nlinarith)
      (fun _ ↦ proximalOp_quad_add_closedBall_one_of_ge (c := 1) zero_le_one (by norm_num)
        (by push_cast; linarith))
    exact ⟨⟨hres.1, hres.2.1, hres.2.2.1⟩, hres.2.2.2⟩
  exact ⟨(step ce11Prob1 ce11GradU1 hs1 S hS (fun _ ↦ 1) (fun _ ↦ rfl)).2,
    (step ce11Prob2 ce11GradU2 hs2 S hS (fun _ ↦ 1) (fun _ ↦ rfl)).2⟩

private lemma ce11_refute_common (P : MinimaxProblem 1 2 2)
    (gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2) (μH μh : ℝ)
    (hf : P.f = fun _ ↦ 0) (hu0 : P.u0Star 0 = e20) (hPhi0_0 : P.Phi0Real 0 = 195 / 2)
    (huStar_eq : ∀ w : Euc 1, P.u0Star w = ce11Prob1.u0Star w)
    (hPhi0_eq : ∀ w : Euc 1, P.Phi0 w = ce11Prob1.Phi0 w) {S : ℕ}
    (hsnd : (P.alg2LowerShuffling gradU (1 / 256) 0 (fun _ : Fin S ↦ 1) e20) 1 < 0) :
    let traj := P.alg2FullTrajectory ce11GradW gradU (1 / 1000) (1 / 256) S (0, P.u0Star 0)
      (fun _ _ ↦ 1) (fun _ ↦ 1) 1
    let κ1 : ℝ := 10 / (1 + 0)
    let LPhi1 : ℝ := (1 + κ1) * 11
    let K : ℝ := 1 + 1 + 2 * 1 ^ 2 * 10 ^ 2 * κ1 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) ^ 2 +
      4 * 11 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) ^ 2
    let Bt : ℝ := 1 - 2 * LPhi1 * ((1 / 1000 : ℝ≥0) : ℝ) -
      2 * 11 ^ 2 * (3 * 0 + 1) * 1 * ((1 / 1000 : ℝ≥0) : ℝ) ^ 2
    ¬ (P.Phi0Real (traj 1).1 + (P.f (traj 1).1).toReal +
          (1 * 10 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) / 2) *
            ‖(traj 1).2 - P.u0Star (traj 1).1‖ ^ 2 ≤
        P.Phi0Real 0 + (P.f 0).toReal +
          (1 * 10 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) / 2) * ‖P.u0Star 0 - P.u0Star 0‖ ^ 2 -
          (((1 / 1000 : ℝ≥0) : ℝ) * Bt / 2) *
            ‖P.gradMapping (P.gradPhi0 ce11GradW) (1 / 1000) 0‖ ^ 2 +
          (3 * 11 ^ 2 * 0 ^ 2 + 11 ^ 2 * (3 * 0 + 1) * 0) * ((1 / 1000 : ℝ≥0) : ℝ) ^ 3 +
          (10 ^ 3 / 2) * K * (0 * (0 + 1) + 0 ^ 2) *
            alg2CS 2 μh μH (1 / 256) S * ((1 / 1000 : ℝ≥0) : ℝ) *
            ((1 / 256 : ℝ≥0) : ℝ) ^ 3) ∧
    ¬ ((1 / 2 : ℝ) * ∑ t : Fin 2,
          ‖P.gradMapping (P.gradPhi0 ce11GradW) (1 / 1000) (traj t).1‖ ^ 2 ≤ 0) := by
  intro traj κ1 LPhi1 K Bt
  have htr : (traj 1).1 = P.alg2UpperShufflingEpoch ce11GradW (1 / 1000)
      (P.alg2LowerShuffling gradU (1 / 256) 0 (fun _ : Fin S ↦ 1) e20) 1 0 := by
    dsimp only [traj]; rw [show (1 : Fin 2) = Fin.last 1 from rfl,
      P.alg2FullTrajectory_last_succ, P.alg2FullTrajectory_zero_step, hu0]
  have hw1_pos : 0 < (traj 1).1 0 := by rw [htr]; exact ce11_upper_step_fst_pos P hf hsnd
  have hPhi_lb : 195 / 2 < P.Phi0Real (traj 1).1 := by
    change 195 / 2 < (P.Phi0 (traj 1).1).toReal; rw [hPhi0_eq]
    exact ce11_prob1_Phi0Real_gt_of_fst_pos hw1_pos
  have hg1_pos : 0 < ‖P.gradMapping (P.gradPhi0 ce11GradW) (1 / 1000) (traj 1).1‖ ^ 2 := by
    rw [MinimaxProblem.gradMapping_apply, hf, proximalOp_zero_fun (by norm_num),
      show (traj 1).1 - ((traj 1).1 - ((1 / 1000 : ℝ≥0) : ℝ) • P.gradPhi0 ce11GradW (traj 1).1) =
        ((1 / 1000 : ℝ≥0) : ℝ) • P.gradPhi0 ce11GradW (traj 1).1 by abel, smul_smul,
      show ((1 / 1000 : ℝ≥0) : ℝ)⁻¹ * ((1 / 1000 : ℝ≥0) : ℝ) = 1 by push_cast; norm_num, one_smul,
      euc1_norm_eq_abs, sq_abs]
    have hs : 0 ≤ (P.u0Star (traj 1).1) 1 := by
      rw [huStar_eq]; exact ce11_u0Star_snd_nonneg_of_fst_pos hw1_pos
    have hc0 : 0 < (P.gradPhi0 ce11GradW (traj 1).1) 0 := by
      rw [MinimaxProblem.gradPhi0_apply, MinimaxProblem.gradWAvg_apply, Fin.sum_univ_two]
      simp [ce11GradW, e10, EuclideanSpace.single]; linarith
    exact sq_pos_iff.mpr hc0.ne'
  have hg0 : P.gradMapping (P.gradPhi0 ce11GradW) (1 / 1000) 0 = 0 := by
    rw [MinimaxProblem.gradMapping_apply, hf, proximalOp_zero_fun (by norm_num),
      MinimaxProblem.gradPhi0_apply, hu0, MinimaxProblem.gradWAvg_apply, Fin.sum_univ_two]
    simp [ce11GradW, e10, e20, EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · have hterm : 0 ≤ (1 * 10 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) / 2) *
        ‖(traj 1).2 - P.u0Star (traj 1).1‖ ^ 2 := by positivity
    rw [show (P.f 0).toReal = 0 by rw [hf]; simp,
      show (P.f (traj 1).1).toReal = 0 by rw [hf]; simp, hPhi0_0, hg0]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, zero_mul]
    linarith
  · have htr0 : (traj 0).1 = 0 := by dsimp only [traj]; rw [P.alg2FullTrajectory_zero]
    rw [Fin.sum_univ_two, htr0, hg0, norm_zero, zero_pow two_ne_zero, zero_add]; linarith

/-- **Counterexample to full-shuffling convergence without `AssumptionA4`**
(`suppdocs/SGM_supp_docs_part3.tex:762-783,848-880`; `sections/SGM_main_paper_alg2.tex:132-145`):
for both $\mu_H > 0, \mu_h = 0$ (`P1`) and $\mu_h > 0, \mu_H = 0$ (`P2`), all standing assumptions
except `AssumptionA4` hold, yet literal Lemma C.7 fails at $t = 1$ and literal Theorems C.2 / 4.2
/ 4.3 fail at $T = 1$. -/
theorem counterexample_alg2Full_fails_without_A4 :
    ∃ (P1 P2 : MinimaxProblem 1 2 2)
      (gradW1 gradW2 : Fin 2 → Euc 1 → Euc 2 → Euc 1)
      (gradU1 gradU2 : Fin 2 → Euc 1 → Euc 2 → Euc 2),
      let η : ℝ≥0 := 1 / 1000
      let ηHat : ℝ≥0 := 1 / 256
      let SFloor : ℕ := 320
      let SCeil : ℕ := 321
      let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
      let κ1 : ℝ := 10 / (1 + 0)
      let LPhi1 : ℝ := (1 + κ1) * 11
      let K : ℝ := 1 + 1 + 2 * 1 ^ 2 * 10 ^ 2 * κ1 ^ 2 * (η : ℝ) ^ 2 + 4 * 11 ^ 2 * (η : ℝ) ^ 2
      let Bt : ℝ := 1 - 2 * LPhi1 * (η : ℝ) - 2 * 11 ^ 2 * (3 * 0 + 1) * 1 * (η : ℝ) ^ 2
      P1.AssumptionA0 gradW1 gradU1 ∧ P1.AssumptionA2 0 1 ∧
      AssumptionA3_NC P1 gradW1 gradU1 1 11 10 0 0 0 0 ∧
      (∀ {η' : ℝ≥0}, 0 < η' → P1.AssumptionA3 (P1.gradPhi0 gradW1) η' 1 0) ∧
      (∀ z : Euc 1, ((195 / 2 : ℝ) : EReal) ≤ P1.Psi0 z) ∧
      P1.Psi0Star = ((195 / 2 : ℝ) : EReal) ∧
      P1.u0Star 0 = e0 ∧ P1.Phi0Real 0 = 195 / 2 ∧
      P2.AssumptionA0 gradW2 gradU2 ∧ P2.AssumptionA2 1 1 ∧
      AssumptionA3_NC P2 gradW2 gradU2 0 11 10 0 0 0 0 ∧
      (∀ {η' : ℝ≥0}, 0 < η' → P2.AssumptionA3 (P2.gradPhi0 gradW2) η' 1 0) ∧
      (∀ z : Euc 1, ((195 / 2 : ℝ) : EReal) ≤ P2.Psi0 z) ∧
      P2.Psi0Star = ((195 / 2 : ℝ) : EReal) ∧
      P2.u0Star 0 = e0 ∧ P2.Phi0Real 0 = 195 / 2 ∧
      3 * (11 : ℝ) ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * LPhi1 * (η : ℝ) + 2 * 1 * 10 ^ 2 * κ1 ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * Real.sqrt (2 * 1 * 11 ^ 2 * (3 * 0 + 1)) * (η : ℝ) ≤ 1 ∧
      4 * LPhi1 * (η : ℝ) ≤ 1 ∧ 2 * 10 * κ1 * (η : ℝ) ≤ 1 ∧
      (10 : ℝ) * (ηHat : ℝ) ≤ 2 ∧ (10 + 1 : ℝ) * (ηHat : ℝ) ≤ 2 ∧
      (ηHat : ℝ) ≤ Real.sqrt 1 / (2 * Real.sqrt (14 * 1 * 10 ^ 3 * (0 + 1))) ∧
      Nat.floor (Real.log (7 / 2) / (1 * (ηHat : ℝ))) = SFloor ∧
      Real.log (7 / 2) ≤ (SCeil : ℝ) * 1 * (ηHat : ℝ) ∧
      (∀ S ∈ ({SFloor, SCeil} : Set ℕ),
        let traj1 := P1.alg2FullTrajectory gradW1 gradU1 η ηHat S (0, P1.u0Star 0)
          (fun _ _ ↦ 1) (fun _ ↦ 1) 1
        let traj2 := P2.alg2FullTrajectory gradW2 gradU2 η ηHat S (0, P2.u0Star 0)
          (fun _ _ ↦ 1) (fun _ ↦ 1) 1
        (1 / (1 + 2 * (0 : ℝ) * (ηHat : ℝ))) ^ S *
            (1 - (1 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * S) * K ≤ 1 ∧
        (1 / (1 + 2 * (1 : ℝ) * (ηHat : ℝ))) ^ S *
            (1 - (0 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * S) * K ≤ 1 ∧
        ¬ (P1.Phi0Real (traj1 1).1 + (P1.f (traj1 1).1).toReal +
              (1 * 10 ^ 2 * (η : ℝ) / 2) * ‖(traj1 1).2 - P1.u0Star (traj1 1).1‖ ^ 2 ≤
            P1.Phi0Real 0 + (P1.f 0).toReal +
              (1 * 10 ^ 2 * (η : ℝ) / 2) * ‖P1.u0Star 0 - P1.u0Star 0‖ ^ 2 -
              ((η : ℝ) * Bt / 2) * ‖P1.gradMapping (P1.gradPhi0 gradW1) η 0‖ ^ 2 +
              (3 * 11 ^ 2 * 0 ^ 2 + 11 ^ 2 * (3 * 0 + 1) * 0) * (η : ℝ) ^ 3 +
              (10 ^ 3 / 2) * K * (0 * (0 + 1) + 0 ^ 2) *
                alg2CS 2 0 1 ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3) ∧
        ¬ ((1 / 2 : ℝ) * ∑ t : Fin 2,
              ‖P1.gradMapping (P1.gradPhi0 gradW1) η (traj1 t).1‖ ^ 2 ≤ 0) ∧
        ¬ (P2.Phi0Real (traj2 1).1 + (P2.f (traj2 1).1).toReal +
              (1 * 10 ^ 2 * (η : ℝ) / 2) * ‖(traj2 1).2 - P2.u0Star (traj2 1).1‖ ^ 2 ≤
            P2.Phi0Real 0 + (P2.f 0).toReal +
              (1 * 10 ^ 2 * (η : ℝ) / 2) * ‖P2.u0Star 0 - P2.u0Star 0‖ ^ 2 -
              ((η : ℝ) * Bt / 2) * ‖P2.gradMapping (P2.gradPhi0 gradW2) η 0‖ ^ 2 +
              (3 * 11 ^ 2 * 0 ^ 2 + 11 ^ 2 * (3 * 0 + 1) * 0) * (η : ℝ) ^ 3 +
              (10 ^ 3 / 2) * K * (0 * (0 + 1) + 0 ^ 2) *
                alg2CS 2 1 0 ηHat S * (η : ℝ) * (ηHat : ℝ) ^ 3) ∧
        ¬ ((1 / 2 : ℝ) * ∑ t : Fin 2,
              ‖P2.gradMapping (P2.gradPhi0 gradW2) η (traj2 t).1‖ ^ 2 ≤ 0)) := by
  obtain ⟨hA0_1, hA2_1, hNC_1, hA3_1⟩ := ce11_prob1_spec
  obtain ⟨hA0_2, hA2_2, hNC_2, hA3_2⟩ := ce11_prob2_spec
  have hPhi0_1 : ce11Prob1.Phi0Real 0 = 195 / 2 := by
    rw [ce11Prob1.Phi0Real_eq hA0_1 hNC_1 hA2_1.strongConvex (by norm_num) 0,
      ce11_prob1_u0Star_zero, show ce11Prob1.h e20 =
        charIndicator (closedBall (0 : Euc 2) 1) e20 from rfl,
      charIndicator_of_mem ce11_e20_mem, EReal.toReal_zero, sub_zero, ce11_HAvg1_eq, norm_e20]
    simp [e20, EuclideanSpace.single]; norm_num
  have hPhi0_eq : ∀ w : Euc 1, ce11Prob2.Phi0 w = ce11Prob1.Phi0 w := fun w ↦ by
    simp only [MinimaxProblem.Phi0_apply, ce11_prob2_val_eq]
  have hPhi0_2 : ce11Prob2.Phi0Real 0 = 195 / 2 := by
    change (ce11Prob2.Phi0 0).toReal = 195 / 2; rw [hPhi0_eq]; exact hPhi0_1
  have hPsi0_2 : ∀ z : Euc 1, ((195 / 2 : ℝ) : EReal) ≤ ce11Prob2.Psi0 z := fun z ↦ by
    have h1 := ce11_prob1_psi0_lb z
    rw [MinimaxProblem.Psi0_apply, show ce11Prob1.f z = 0 from rfl, add_zero] at h1
    rw [MinimaxProblem.Psi0_apply, show ce11Prob2.f z = 0 from rfl, add_zero, hPhi0_eq]; exact h1
  have hPsiStar_1 : ce11Prob1.Psi0Star = ((195 / 2 : ℝ) : EReal) :=
    le_antisymm ((iInf_le _ 0).trans_eq <| by
      rw [MinimaxProblem.Psi0_apply, show ce11Prob1.f 0 = 0 from rfl, add_zero,
        ← EReal.coe_toReal (ce11Prob1.Phi0_ne_top hA0_1 hNC_1 hA2_1.strongConvex (by norm_num) 0)
          (ce11Prob1.Phi0_ne_bot 0)]
      change ((ce11Prob1.Phi0Real 0 : ℝ) : EReal) = _; rw [hPhi0_1]) (le_iInf ce11_prob1_psi0_lb)
  have hPsiStar_2 : ce11Prob2.Psi0Star = ((195 / 2 : ℝ) : EReal) := by
    change ⨅ w : Euc 1, ce11Prob2.Psi0 w = ((195 / 2 : ℝ) : EReal)
    rw [show (fun w : Euc 1 ↦ ce11Prob2.Psi0 w) = fun w ↦ ce11Prob1.Psi0 w from funext fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, MinimaxProblem.Psi0_apply, show ce11Prob2.f w = 0 from rfl,
        show ce11Prob1.f w = 0 from rfl, hPhi0_eq]]
    exact hPsiStar_1
  have hlog_ub := (Real.log_lt_iff_lt_exp (by norm_num)).mpr seven_halves_lt_exp_321_div_256
  have hfloor : Nat.floor (Real.log (7 / 2) / (1 * ((1 / 256 : ℝ≥0) : ℝ))) = 320 := by
    rw [Nat.floor_eq_iff (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7 / 2)]),
      show Real.log (7 / 2) / (1 * ((1 / 256 : ℝ≥0) : ℝ)) = 256 * Real.log (7 / 2) by
        push_cast; ring]
    have := (Real.le_log_iff_exp_le (by norm_num)).mpr exp_five_quarters_le_seven_halves
    constructor <;> linarith
  refine ⟨ce11Prob1, ce11Prob2, ce11GradW, ce11GradW, ce11GradU1, ce11GradU2,
    hA0_1, hA2_1, hNC_1, hA3_1, ce11_prob1_psi0_lb, hPsiStar_1, ce11_prob1_u0Star_zero, hPhi0_1,
    hA0_2, hA2_2, hNC_2, hA3_2, hPsi0_2, hPsiStar_2,
      (ce11_prob2_u0Star_eq 0).trans ce11_prob1_u0Star_zero,
    hPhi0_2, by push_cast; norm_num, by push_cast; norm_num, ?_, by push_cast; norm_num,
    by push_cast; norm_num, by push_cast; norm_num, by push_cast; norm_num, ?_, hfloor,
    by push_cast; linarith, fun S hS ↦ ?_⟩
  · have hsq : Real.sqrt (2 * 1 * 11 ^ 2 * (3 * 0 + 1)) ≤ 16 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two)
      (by positivity)).trans (by push_cast; norm_num)
  · rw [Real.sqrt_one, le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (14 * 1 * 10 ^ 3 * (0 + 1)) ≤ 120 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two)
      (by positivity)).trans (by push_cast; norm_num)
  · have hS1 : 1 ≤ S := by rcases hS with rfl | rfl <;> omega
    have hS' : (320 : ℝ) ≤ S := by exact_mod_cast (by rcases hS with rfl | rfl <;> omega : 320 ≤ S)
    let Kval : ℝ := 1 + 1 + 2 * 1 ^ 2 * 10 ^ 2 * (10 / (1 + 0 : ℝ)) ^ 2 *
      ((1 / 1000 : ℝ≥0) : ℝ) ^ 2 + 4 * 11 ^ 2 * ((1 / 1000 : ℝ≥0) : ℝ) ^ 2
    have hK_le : Kval ≤ 9 / 4 := by dsimp only [Kval]; push_cast; norm_num
    have hc1 : (1 / (1 + 2 * (0 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ))) ^ S *
        (1 - (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ) / 2) ^ (2 * S) * Kval ≤ 1 := by
      have hb : (1 - ((1 / 256 : ℝ≥0) : ℝ) / 2) ≤ Real.exp (-(1 / 512 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 512 : ℝ)); push_cast; linarith
      have hpow : (1 - ((1 / 256 : ℝ≥0) : ℝ) / 2) ^ (2 * S) ≤ Real.exp (-(2 * S : ℝ) / 512) :=
        (pow_le_pow_left₀ (by push_cast; norm_num) hb _).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
      have hexp : Real.exp (-(2 * S : ℝ) / 512) ≤ 4 / 9 := by
        rw [show -(2 * S : ℝ) / 512 = -((2 * S : ℝ) / 512) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [Real.exp_le_exp.mpr (by linarith : (5 / 4 : ℝ) ≤ (2 * S : ℝ) / 512),
          Real.add_one_le_exp (5 / 4 : ℝ)]
      simp only [zero_mul, mul_zero, add_zero, div_one, one_pow, one_mul]
      nlinarith [hpow.trans hexp,
        show 0 ≤ (1 - ((1 / 256 : ℝ≥0) : ℝ) / 2) ^ (2 * S) by push_cast; positivity]
    have hc2 : (1 / (1 + 2 * (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ))) ^ S *
        (1 - (0 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ) / 2) ^ (2 * S) * Kval ≤ 1 := by
      have h1 := one_add_mul_le_pow (by push_cast; norm_num : -2 ≤
        2 * (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ)) S
      have hinv : (1 / (1 + 2 * (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ))) ^ S ≤ 2 / 7 := by
        rw [one_div_pow, one_div, inv_le_iff_one_le_mul₀ (pow_pos (by positivity) S)]
        nlinarith [show (7 / 2 : ℝ) ≤ 1 + (S : ℝ) * (2 * (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ)) by
          push_cast; nlinarith]
      simp only [zero_mul, zero_div, sub_zero, one_pow, mul_one]
      nlinarith [show 0 ≤ (1 / (1 + 2 * (1 : ℝ) * ((1 / 256 : ℝ≥0) : ℝ))) ^ S by positivity]
    obtain ⟨hsnd1, hsnd2⟩ := ce11_shuffling_snd_neg S hS1
    have hr1 := ce11_refute_common ce11Prob1 ce11GradU1 1 0 rfl ce11_prob1_u0Star_zero hPhi0_1
      (fun _ ↦ rfl) (fun _ ↦ rfl) hsnd1
    have hr2 := ce11_refute_common ce11Prob2 ce11GradU2 0 1 rfl
      ((ce11_prob2_u0Star_eq 0).trans ce11_prob1_u0Star_zero) hPhi0_2 ce11_prob2_u0Star_eq
      hPhi0_eq hsnd2
    exact ⟨hc1, hc2, hr1.1, hr1.2, hr2.1, hr2.2⟩

/-! ### Counterexample 12: Floor $S = 0$ and $+8(C_w + C_u)\eta^2$ vs $\hat{\eta}^2$ -/

private def ce12Prob1 : MinimaxProblem 1 1 2 := {
  HComp := fun _ _ u ↦ -‖u‖ ^ 2, f := fun _ ↦ 0,
  h := charIndicator (closedBall (0 : Euc 1) 1), hn := by decide,
  hf := inGamma0_zero_euc 1, hh := inGamma0_closedBall_euc 1 zero_le_one }

private def ce12Prob2 : MinimaxProblem 1 1 2 := {
  HComp := fun _ _ _ ↦ 0, f := fun _ ↦ 0,
  h := fun u ↦ ((2 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator (closedBall (0 : Euc 1) 1) u,
  hn := by decide, hf := inGamma0_zero_euc 1, hh := inGamma0_quad_add_closedBall zero_le_two }

private lemma ce12_floor_part1 :
    let gradW1 : Fin 2 → Euc 1 → Euc 1 → Euc 1 := 0
    let gradU1 : Fin 2 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ (-2 : ℝ) • u
    let gradW2 : Fin 2 → Euc 1 → Euc 1 → Euc 1 := 0
    let gradU2 : Fin 2 → Euc 1 → Euc 1 → Euc 1 := 0
    let S1 : ℕ := Nat.floor (Real.log (7 / 2) / (2 * ((1 : ℝ≥0) : ℝ)))
    ce12Prob1.AssumptionA0 gradW1 gradU1 ∧ ce12Prob1.AssumptionA2 0 1 ∧
    AssumptionA3_NC ce12Prob1 gradW1 gradU1 2 0 2 0 0 0 0 ∧
    (2 : ℝ) * ((1 : ℝ≥0) : ℝ) ≤ 2 ∧ S1 = 0 ∧
    ¬ ((1 / (1 + 2 * (0 : ℝ) * ((1 : ℝ≥0) : ℝ))) ^ S1 *
        (1 - (2 : ℝ) * ((1 : ℝ≥0) : ℝ) / 2) ^ (2 * S1) ≤ 2 / 7) ∧
    ¬ (‖ce12Prob1.alg2LowerShuffling gradU1 1 0 (fun _ : Fin S1 ↦ 1) e10 -
        ce12Prob1.u0Star 0‖ ^ 2 ≤ (2 / 7 : ℝ) * ‖e10 - ce12Prob1.u0Star 0‖ ^ 2) ∧
    ce12Prob2.AssumptionA0 gradW2 gradU2 ∧ ce12Prob2.AssumptionA2 2 1 ∧
    IsStronglyConvexWith 2 ce12Prob2.h ∧
    AssumptionA3_NC ce12Prob2 gradW2 gradU2 0 0 0 0 0 0 0 ∧
    (0 : ℝ) * ((1 : ℝ≥0) : ℝ) ≤ 2 ∧ S1 = 0 ∧
    ¬ ((1 / (1 + 2 * (2 : ℝ) * ((1 : ℝ≥0) : ℝ))) ^ S1 *
        (1 - (0 : ℝ) * ((1 : ℝ≥0) : ℝ) / 2) ^ (2 * S1) ≤ 2 / 7) ∧
    ¬ (‖ce12Prob2.alg2LowerShuffling gradU2 1 0 (fun _ : Fin S1 ↦ 1) e10 -
        ce12Prob2.u0Star 0‖ ^ 2 ≤ (2 / 7 : ℝ) * ‖e10 - ce12Prob2.u0Star 0‖ ^ 2) := by
  intro gradW1 gradU1 gradW2 gradU2 S1
  have hS1 : S1 = 0 := by
    have hexp : (7 / 2 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7 / 2)
    rw [Nat.floor_eq_iff (by push_cast; positivity)]; push_cast; constructor <;> linarith
  have hsc1 : ∀ i w, StrongConcaveOn univ 2 (fun u ↦ ce12Prob1.HComp i w u) := fun _ _ ↦ by
    rw [strongConcaveOn_iff_convex]; convert concaveOn_const (0 : ℝ) convex_univ using 1
    ext u; simp [ce12Prob1]
  have hA0_1 : ce12Prob1.AssumptionA0 gradW1 gradU1 :=
    ⟨⟨-1, fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, show ce12Prob1.f w = 0 from rfl, add_zero,
        MinimaxProblem.Phi0_apply]
      calc (-1 : EReal) ≤ ↑(ce12Prob1.HAvg w 0) - ce12Prob1.h 0 := by
              simp [ce12Prob1, MinimaxProblem.HAvg_apply, charIndicator_of_mem]
        _ ≤ ⨆ u, ↑(ce12Prob1.HAvg w u) - ce12Prob1.h u :=
              le_iSup (fun u ↦ ((ce12Prob1.HAvg w u : ℝ) : EReal) - ce12Prob1.h u) 0⟩,
      fun _ w _ ↦ (hasFDerivAt_const _ w).congr_fderiv (by ext; simp [gradW1]),
      fun _ _ u ↦ ((hasFDerivAt_half_norm_sq u).const_mul (-2)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp [ce12Prob1]; ring) |>.congr_fderiv
        (by ext v; simp [gradU1, innerSL_apply_apply]),
      fun i w ↦ strongConcaveOn_zero.mp ((hsc1 i w).mono zero_le_two)⟩
  have hA2_1 : ce12Prob1.AssumptionA2 0 1 := assumptionA2_closedBall_euc ce12Prob1 zero_le_one rfl
  have hNC_1 : AssumptionA3_NC ce12Prob1 gradW1 gradU1 2 0 2 0 0 0 0 :=
    ⟨zero_le_two, le_rfl, zero_le_two, le_rfl, le_rfl, le_rfl, le_rfl, hsc1, fun _ _ u₁ _ u₂ ↦ by
      simp only [gradW1, gradU1, Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero,
        zero_add, zero_mul, ← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two]
      linarith [show (2 * ‖u₁ - u₂‖) ^ 2 = 2 ^ 2 * ‖u₁ - u₂‖ ^ 2 by ring],
      fun _ _ ↦ by simp [gradW1, MinimaxProblem.gradWAvg_apply],
      fun w u ↦ by rw [MinimaxProblem.gradUAvg_apply, avg_fin2_eq _ rfl]; simp [gradU1]⟩
  have hu0_1 : ce12Prob1.u0Star 0 = 0 :=
    ce12Prob1.u0Star_eq_of_isLowerArgmax hA0_1 hNC_1 hA2_1.strongConvex (by norm_num) fun u ↦ by
      by_cases hm : u ∈ closedBall (0 : Euc 1) 1
      · simp [ce12Prob1, MinimaxProblem.HAvg_apply, charIndicator_of_mem hm]
      · rw [show ce12Prob1.h u = charIndicator (closedBall (0 : Euc 1) 1) u from rfl,
          charIndicator_of_notMem hm, EReal.sub_top]; exact bot_le
  have hA0_2 : ce12Prob2.AssumptionA0 gradW2 gradU2 :=
    ⟨⟨0, fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, show ce12Prob2.f w = 0 from rfl, add_zero,
        MinimaxProblem.Phi0_apply]
      exact le_iSup_of_le 0 <| by simp [ce12Prob2, MinimaxProblem.HAvg_apply]⟩,
      fun _ w _ ↦ (hasFDerivAt_const (0 : ℝ) w).congr_fderiv (by ext; simp [gradW2]),
      fun _ _ u ↦ (hasFDerivAt_const (0 : ℝ) u).congr_fderiv (by ext; simp [gradU2]),
      fun _ _ ↦ concaveOn_const _ convex_univ⟩
  have hA2_2 : ce12Prob2.AssumptionA2 2 1 :=
    ⟨zero_le_two, zero_le_one, isStronglyConvexWith_quad_add_closedBall zero_le_two, fun u hu ↦
      mem_closedBall_zero_iff.mp <| by_contra fun hnot ↦ hu (by
        rw [show ce12Prob2.h u = ((2 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
          charIndicator (closedBall (0 : Euc 1) 1) u from rfl,
          charIndicator_of_notMem hnot, EReal.coe_add_top])⟩
  have hNC_2 : AssumptionA3_NC ce12Prob2 gradW2 gradU2 0 0 0 0 0 0 0 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ ↦ strongConcaveOn_zero.mpr (concaveOn_const _ convex_univ),
      fun _ _ _ _ _ ↦ by simp [gradW2, gradU2],
      fun _ _ ↦ by simp [gradW2, MinimaxProblem.gradWAvg_apply],
      fun _ _ ↦ by simp [gradU2, MinimaxProblem.gradUAvg_apply]⟩
  have hu0_2 : ce12Prob2.u0Star 0 = 0 :=
    ce12Prob2.u0Star_eq_of_isLowerArgmax hA0_2 hNC_2 hA2_2.strongConvex (by norm_num) fun u ↦ by
      by_cases hm : u ∈ closedBall (0 : Euc 1) 1
      · simp only [ce12Prob2, MinimaxProblem.HAvg_apply, Fin.sum_univ_two, charIndicator_of_mem hm,
          charIndicator_of_mem (mem_closedBall_self zero_le_one), add_zero, norm_zero,
          zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero, zero_sub]
        rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg ‖u‖]
      · rw [show ce12Prob2.h u = ((2 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
            charIndicator (closedBall (0 : Euc 1) 1) u from rfl,
          charIndicator_of_notMem hm, EReal.coe_add_top, EReal.sub_top]; exact bot_le
  refine ⟨hA0_1, hA2_1, hNC_1, by push_cast; norm_num, hS1, by rw [hS1]; push_cast; norm_num,
    by rw [hS1, MinimaxProblem.alg2LowerShuffling_zero, hu0_1, sub_zero, norm_e10]; norm_num,
    hA0_2, hA2_2, hA2_2.strongConvex, hNC_2, by push_cast; norm_num, hS1,
    by rw [hS1]; push_cast; norm_num,
    by rw [hS1, MinimaxProblem.alg2LowerShuffling_zero, hu0_2, sub_zero, norm_e10]; norm_num⟩

private def ce12ProbEta : MinimaxProblem 1 1 2 := {
  HComp := fun i w u ↦ w 0 * u 0 - (1 / 2 : ℝ) * ‖u‖ ^ 2 + (if i = 0 then u 0 else -u 0),
  f := charIndicator (closedBall (0 : Euc 1) 1), h := charIndicator (closedBall (0 : Euc 1) 2),
  hn := by decide, hf := inGamma0_closedBall_euc 1 zero_le_one,
  hh := inGamma0_closedBall_euc 1 zero_le_two }

private def ce12GradWEta : Fin 2 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ u
private def ce12GradUEta : Fin 2 → Euc 1 → Euc 1 → Euc 1 :=
  fun i w u ↦ w - u + (if i = 0 then e10 else -e10)

private def ce12Traj (T : ℕ) : Fin (T + 1) → Euc 1 × Euc 1 :=
  ce12ProbEta.alg2FullTrajectory ce12GradWEta ce12GradUEta (1 / 50000) (1 / 25) 32
    (0, 0) (fun _ _ ↦ 1) (fun _ ↦ 1) T

private lemma ce12_eta_spec :
    ce12ProbEta.AssumptionA0 ce12GradWEta ce12GradUEta ∧ ce12ProbEta.AssumptionA2 0 2 ∧
    AssumptionA3_NC ce12ProbEta ce12GradWEta ce12GradUEta 1 2 2 0 0 0 1 ∧
    ce12ProbEta.AssumptionA3 (ce12ProbEta.gradPhi0 ce12GradWEta) (1 / 50000) 1 0 ∧
    ce12ProbEta.AssumptionA4 (MinimaxProblem.gradUAvg ce12GradUEta) (1 / 25) 1 0 ∧
    (∀ z : Euc 1, ((0 : ℝ) : EReal) ≤ ce12ProbEta.Psi0 z) ∧
    ce12ProbEta.Psi0Star = 0 ∧ ce12ProbEta.Phi0Real 0 = 0 ∧
    (∀ w ∈ closedBall (0 : Euc 1) 2, ce12ProbEta.u0Star w = w) := by
  have hpsi : ∀ z : Euc 1, ((0 : ℝ) : EReal) ≤ ce12ProbEta.Psi0 z := fun z ↦ by
    rw [MinimaxProblem.Psi0_apply]; refine add_nonneg ?_ ?_
    · rw [MinimaxProblem.Phi0_apply]
      exact le_iSup_of_le 0 <| by simp [ce12ProbEta, MinimaxProblem.HAvg_apply]
    · by_cases hm : z ∈ closedBall (0 : Euc 1) 1 <;> simp [ce12ProbEta, charIndicator_of_mem, hm]
  have hsc : ∀ i w, StrongConcaveOn univ 1 (fun u ↦ ce12ProbEta.HComp i w u) := fun i w ↦ by
    rw [strongConcaveOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [ce12ProbEta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> exact le_of_eq (by simp; ring)
  have hA0 : ce12ProbEta.AssumptionA0 ce12GradWEta ce12GradUEta :=
    ⟨⟨0, hpsi⟩, fun i w u ↦ (((hasFDerivAt_coord_idx 0 w).mul_const (u 0)).sub_const
        ((1 / 2 : ℝ) * ‖u‖ ^ 2) |>.add_const _).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [ce12GradWEta, innerSL_apply_apply,
          euc1_inner_eq_mul]),
      fun i w u ↦ ((((hasFDerivAt_coord_idx 0 u).const_mul (w 0)).sub
          (hasFDerivAt_half_norm_sq u)).add ((hasFDerivAt_coord_idx 0 u).const_mul
          (if i = 0 then 1 else -1))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp [ce12ProbEta]; split_ifs <;> ring) |>.congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by fin_cases i <;>
          simp [ce12GradUEta, innerSL_apply_apply, euc1_inner_eq_mul, e10, EuclideanSpace.single]),
      fun i w ↦ strongConcaveOn_zero.mp ((hsc i w).mono zero_le_one)⟩
  have hA2 : ce12ProbEta.AssumptionA2 0 2 := assumptionA2_closedBall_euc ce12ProbEta zero_le_two rfl
  have hgU : ∀ w u, MinimaxProblem.gradUAvg ce12GradUEta w u = w - u := fun w u ↦ by
    rw [MinimaxProblem.gradUAvg_apply, Fin.sum_univ_two]
    ext j; fin_cases j; simp [ce12GradUEta, e10, EuclideanSpace.single]; ring
  have hgW : ∀ w u, MinimaxProblem.gradWAvg ce12GradWEta w u = u := fun w u ↦ by
    rw [MinimaxProblem.gradWAvg_apply, avg_fin2_eq _ rfl]; rfl
  have hNC : AssumptionA3_NC ce12ProbEta ce12GradWEta ce12GradUEta 1 2 2 0 0 0 1 :=
    ⟨zero_le_one, zero_le_two, zero_le_two, le_rfl, le_rfl, le_rfl, zero_le_one, hsc,
      fun _ w₁ u₁ w₂ u₂ ↦ by
        simp only [ce12GradWEta, ce12GradUEta, add_sub_add_right_eq_sub, euc1_norm_eq_abs, sq_abs,
          PiLp.sub_apply]; norm_num
        nlinarith [sq_nonneg ((w₁ 0 - w₂ 0) + (u₁ 0 - u₂ 0)), sq_nonneg (w₁ 0 - w₂ 0),
          sq_nonneg (u₁ 0 - u₂ 0)],
      fun w u ↦ by rw [hgW]; simp [ce12GradWEta],
      fun w u ↦ by rw [hgU, Fin.sum_univ_two]; simp [ce12GradUEta, norm_e10]; norm_num⟩
  have huStar : ∀ w ∈ closedBall (0 : Euc 1) 2, ce12ProbEta.u0Star w = w := fun w hw ↦ by
    refine ce12ProbEta.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex (by norm_num) ?_
    rw [ce12ProbEta.isLowerArgmax_iff_gradU_mem_subdifferential hA0, hgU, sub_self,
      zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc 1)) ce12ProbEta.hh.isProperPotential]
    intro z _; by_cases hz : z ∈ closedBall (0 : Euc 1) 2 <;> simp [ce12ProbEta, hw, hz]
  have hPhi0_0 : ce12ProbEta.Phi0Real 0 = 0 := by
    rw [ce12ProbEta.Phi0Real_eq hA0 hNC hA2.strongConvex (by norm_num) 0,
      huStar 0 (mem_closedBall_self zero_le_two)]; simp [ce12ProbEta, MinimaxProblem.HAvg_apply]
  have hPsiStar : ce12ProbEta.Psi0Star = 0 := le_antisymm ((iInf_le _ 0).trans_eq <| by
    rw [MinimaxProblem.Psi0_apply, show ce12ProbEta.f 0 = charIndicator (closedBall (0 : Euc 1) 1) 0
      from rfl, charIndicator_of_mem (mem_closedBall_self zero_le_one), add_zero,
      ← EReal.coe_toReal (ce12ProbEta.Phi0_ne_top hA0 hNC hA2.strongConvex (by norm_num) 0)
        (ce12ProbEta.Phi0_ne_bot 0)]
    change ((ce12ProbEta.Phi0Real 0 : ℝ) : EReal) = 0; rw [hPhi0_0, EReal.coe_zero]) (le_iInf hpsi)
  have hA3 : ce12ProbEta.AssumptionA3 (ce12ProbEta.gradPhi0 ce12GradWEta) (1 / 50000) 1 0 :=
    ⟨le_rfl, le_rfl, fun w hw ↦ by
      have hm1 : w ∈ closedBall (0 : Euc 1) 1 := by_contra fun h ↦ hw (charIndicator_of_notMem h)
      have hstep : w - ((1 / 50000 : ℝ≥0) : ℝ) • w ∈ closedBall (0 : Euc 1) 1 := by
        rw [show w - ((1 / 50000 : ℝ≥0) : ℝ) • w = (49999 / 50000 : ℝ) • w by push_cast; module,
          mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp hm1]
      rw [MinimaxProblem.gradMapping_apply, MinimaxProblem.gradPhi0_apply,
        huStar w (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hm1), hgW,
        show ce12ProbEta.f = charIndicator (closedBall (0 : Euc 1) 1) from rfl,
        proximalOp_closedBall_of_mem zero_le_one (by norm_num) hstep, sub_sub_cancel, smul_smul]
      push_cast; norm_num⟩
  have hA4 : ce12ProbEta.AssumptionA4 (MinimaxProblem.gradUAvg ce12GradUEta) (1 / 25) 1 0 :=
    ⟨le_rfl, le_rfl, fun w u hw hu ↦ by
      have hm2w : w ∈ closedBall (0 : Euc 1) 2 := closedBall_subset_closedBall
        (by norm_num : (1 : ℝ) ≤ 2) (by_contra fun h ↦ hw (charIndicator_of_notMem h))
      have hm2u : u ∈ closedBall (0 : Euc 1) 2 := by_contra fun h ↦ hu (charIndicator_of_notMem h)
      have hmem : u + ((1 / 25 : ℝ≥0) : ℝ) • (w - u) ∈ closedBall (0 : Euc 1) 2 := by
        rw [show u + ((1 / 25 : ℝ≥0) : ℝ) • (w - u) = (24 / 25 : ℝ) • u + (1 / 25 : ℝ) • w by
          push_cast; module]
        exact (convex_closedBall (0 : Euc 1) 2) hm2u hm2w (by norm_num) (by norm_num) (by norm_num)
      rw [MinimaxProblem.lowerGradMapping_apply, hgU,
        show ce12ProbEta.h = charIndicator (closedBall (0 : Euc 1) 2) from rfl,
        proximalOp_closedBall_of_mem zero_le_two (by norm_num) hmem,
        sub_add_cancel_left, smul_neg, smul_smul, norm_sub_rev]; push_cast; norm_num⟩
  exact ⟨hA0, hA2, hNC, hA3, hA4, hpsi, hPsiStar, hPhi0_0, huStar⟩

private lemma ce12_eta_lower_multi (s : ℕ) {w u : Euc 1} (hw : |w 0| ≤ 1 / 99)
    (hu : |u 0| ≤ 2 / 99) :
    let us := ce12ProbEta.alg2LowerShuffling ce12GradUEta (1 / 25) w (fun _ : Fin s ↦ 1) u
    us 0 - (w 0 - 1 / 99) = (49 / 50 : ℝ) ^ (2 * s) * (u 0 - (w 0 - 1 / 99)) ∧ |us 0| ≤ 2 / 99 := by
  induction s with
  | zero => rw [MinimaxProblem.alg2LowerShuffling_zero, mul_zero, pow_zero, one_mul]; exact ⟨rfl,
      hu⟩
  | succ s ih =>
    intro us; obtain ⟨ih_eq, ih_abs⟩ := ih
    set up := ce12ProbEta.alg2LowerShuffling ce12GradUEta (1 / 25) w (fun _ : Fin s ↦ 1) u
    set u2 := MinimaxProblem.alg2LowerShufflingInner ce12GradUEta (1 / 25) w 1 up ⟨2, by decide⟩
    have hu2 : u2 0 = (2401 / 2500 : ℝ) * up 0 + (99 / 2500 : ℝ) * (w 0 - 1 / 99) := by
      dsimp only [u2]
      rw [show (⟨2, by decide⟩ : Fin 3) = (⟨1, by decide⟩ : Fin 2).succ from rfl,
        MinimaxProblem.alg2LowerShufflingInner_succ,
        show (⟨1, by decide⟩ : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
        MinimaxProblem.alg2LowerShufflingInner_succ, Fin.castSucc_zero,
        MinimaxProblem.alg2LowerShufflingInner_zero]
      simp [ce12GradUEta, e10, EuclideanSpace.single]; ring
    have hw_sub : |w 0 - 1 / 99| ≤ 2 / 99 := by rw [abs_le] at hw ⊢; constructor <;> linarith
    have hu2_abs : |u2 0| ≤ 2 / 99 := by
      rw [hu2]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2401 / 2500),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 2500)]; nlinarith
    have hus : us = u2 := by
      dsimp only [us]; rw [MinimaxProblem.alg2LowerShuffling_succ,
        MinimaxProblem.alg2LowerShufflingEpoch_apply]
      exact proximalOp_closedBall_of_mem zero_le_two (by norm_num)
        (by rw [mem_closedBall_zero_iff, euc1_norm_eq_abs]; linarith)
    rw [hus]; refine ⟨?_, hu2_abs⟩
    rw [hu2, show 2 * (s + 1) = 2 + 2 * s by omega, pow_add, mul_assoc, ← ih_eq]; ring

private lemma ce12_eta_traj_inv (k : ℕ) :
    let pt := ce12Traj k (Fin.last k); let x := 1 / 99 - pt.1 0
    0 ≤ x ∧ x ≤ (1 - 1 / 100000 : ℝ) ^ k * (1 / 99) ∧ -(2 * x) ≤ pt.2 0 ∧ pt.2 0 ≤ 0 ∧
      pt.1 ∈ closedBall (0 : Euc 1) 1 := by
  have hq_ub : (49 / 50 : ℝ) ^ (2 * 32) ≤ 2 / 7 := calc
    (49 / 50 : ℝ) ^ (2 * 32) ≤ (Real.exp (-(1 / 50 : ℝ))) ^ (2 * 32) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]) _
    _ = Real.exp (-(32 / 25 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    _ ≤ 2 / 7 := by rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
                    nlinarith [seven_halves_lt_exp_32_div_25]
  have hq_nn : 0 ≤ (49 / 50 : ℝ) ^ (2 * 32) := by positivity
  induction k with
  | zero => dsimp only [ce12Traj]; rw [MinimaxProblem.alg2FullTrajectory_zero_step]
            exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
              mem_closedBall_self zero_le_one⟩
  | succ k ih =>
    obtain ⟨hx_nn, hx_ub, hu_lb, hu_ub, _⟩ := ih
    set prev := ce12Traj k (Fin.last k); set x := 1 / 99 - prev.1 0
    have hx_le : x ≤ 1 / 99 := hx_ub.trans <|
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hw_abs : |prev.1 0| ≤ 1 / 99 := by
      dsimp only [x] at *; rw [abs_le]; constructor <;> linarith
    have hu_abs : |prev.2 0| ≤ 2 / 99 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨huN_eq, _⟩ := ce12_eta_lower_multi 32 hw_abs hu_abs
    set uNext := ce12ProbEta.alg2LowerShuffling ce12GradUEta (1 / 25) prev.1
      (fun _ : Fin 32 ↦ 1) prev.2
    have huN_val : uNext 0 =
        -(1 - (49 / 50 : ℝ) ^ (2 * 32)) * x + (49 / 50 : ℝ) ^ (2 * 32) * prev.2 0 := by
      dsimp only [uNext, x] at huN_eq ⊢; linarith
    have huN_lb : -(1 + (49 / 50 : ℝ) ^ (2 * 32)) * x ≤ uNext 0 := by
      linarith [mul_le_mul_of_nonneg_left hu_lb hq_nn]
    have huN_ub : uNext 0 ≤ -(1 / 2 : ℝ) * x := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hq_nn hu_ub]
    set w2 := MinimaxProblem.alg2UpperShufflingInner ce12GradWEta (1 / 50000) uNext 1 prev.1
      ⟨2, by decide⟩
    have hw2_eq : w2 = prev.1 - ((1 / 50000 : ℝ≥0) : ℝ) • uNext := by
      dsimp only [w2]; rw [show (⟨2, by decide⟩ : Fin 3) = (⟨1, by decide⟩ : Fin 2).succ from rfl,
        MinimaxProblem.alg2UpperShufflingInner_succ,
        show (⟨1, by decide⟩ : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
        MinimaxProblem.alg2UpperShufflingInner_succ, Fin.castSucc_zero,
        MinimaxProblem.alg2UpperShufflingInner_zero]; push_cast [ce12GradWEta]; module
    have hx'_eq : 1 / 99 - w2 0 = x + (1 / 50000 : ℝ) * uNext 0 := by
      rw [hw2_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; dsimp only [x]; ring
    have hw2_mem : w2 ∈ closedBall (0 : Euc 1) 1 := by
      rw [mem_closedBall_zero_iff, euc1_norm_eq_abs, abs_le]
      constructor <;> linarith [show 1 / 99 - w2 0 ≤ x by rw [hx'_eq]; linarith]
    have htr : ce12Traj (k + 1) (Fin.last (k + 1)) = (w2, uNext) := by
      dsimp only [ce12Traj]; rw [ce12ProbEta.alg2FullTrajectory_last_succ]; dsimp only
      rw [MinimaxProblem.alg2UpperShufflingEpoch_apply]
      exact Prod.ext (proximalOp_closedBall_of_mem zero_le_one (by norm_num) hw2_mem) rfl
    change let pt := ce12Traj (k + 1) (Fin.last (k + 1)); _
    rw [htr]; refine ⟨by rw [hx'_eq]; nlinarith, ?_, ?_, huN_ub.trans (by linarith), hw2_mem⟩
    · rw [hx'_eq, pow_succ', mul_assoc]
      exact (by linarith : x + (1 / 50000 : ℝ) * uNext 0 ≤ (1 - 1 / 100000 : ℝ) * x).trans
        (mul_le_mul_of_nonneg_left hx_ub (by norm_num))
    · rw [hx'_eq]; nlinarith [hq_ub.trans (by norm_num : (2 / 7 : ℝ) ≤ 1 / 2)]

private lemma ce12_eta_avg_lb :
    (1 / 1000 : ℝ) ^ 2 < ((200000 + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (200000 + 1),
      ‖ce12ProbEta.gradMapping (ce12ProbEta.gradPhi0 ce12GradWEta) (1 / 50000)
        (ce12Traj 200000 t).1‖ ^ 2 := by
  let g (t : Fin 200001) : ℝ := ‖ce12ProbEta.gradMapping (ce12ProbEta.gradPhi0 ce12GradWEta)
    (1 / 50000) (ce12Traj 200000 t).1‖ ^ 2
  have htraj_eq : ∀ {T : ℕ} (t : Fin (T + 1)), ce12Traj T t = ce12Traj t.1 (Fin.last t.1) := by
    intro T; induction T with
    | zero => intro t; fin_cases t; rfl
    | succ T ih => intro t; refine Fin.lastCases rfl (fun k ↦ ?_) t
                   dsimp only [ce12Traj]; rw [MinimaxProblem.alg2FullTrajectory_castSucc]
                   exact ih k
  obtain ⟨_, _, _, _, _, _, _, _, huStar⟩ := ce12_eta_spec
  have hgmap : ∀ t : Fin 200001, g t = ((ce12Traj t.1 (Fin.last t.1)).1 0) ^ 2 := fun t ↦ by
    set wt := (ce12Traj t.1 (Fin.last t.1)).1
    have hwt_mem : wt ∈ closedBall (0 : Euc 1) 1 := (ce12_eta_traj_inv t.1).2.2.2.2
    have hgphi : ce12ProbEta.gradPhi0 ce12GradWEta wt = wt := by
      rw [MinimaxProblem.gradPhi0_apply,
        huStar wt (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hwt_mem),
        MinimaxProblem.gradWAvg_apply, avg_fin2_eq _ rfl]; rfl
    have hsm : wt - ((1 / 50000 : ℝ≥0) : ℝ) • wt ∈ closedBall (0 : Euc 1) 1 := by
      rw [show wt - ((1 / 50000 : ℝ≥0) : ℝ) • wt = (49999 / 50000 : ℝ) • wt by push_cast; module,
        mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [mem_closedBall_zero_iff.mp hwt_mem]
    dsimp only [g]
    rw [congrArg Prod.fst (htraj_eq t), MinimaxProblem.gradMapping_apply, hgphi,
      show ce12ProbEta.f = charIndicator (closedBall (0 : Euc 1) 1) from rfl,
      proximalOp_closedBall_of_mem zero_le_one (by norm_num) hsm, sub_sub_cancel, smul_smul,
      show ((1 / 50000 : ℝ≥0) : ℝ)⁻¹ * ((1 / 50000 : ℝ≥0) : ℝ) = 1 by push_cast; norm_num,
      one_smul, euc1_norm_eq_abs, sq_abs]
  have hterm_lb : ∀ j : Fin 100001,
      (1 / 198 : ℝ) ^ 2 ≤ ((ce12Traj (Fin.natAdd 100000 j).1 (Fin.last _)).1 0) ^ 2 := fun j ↦ by
    have hinv := ce12_eta_traj_inv (Fin.natAdd 100000 j).1
    have hpow_le : (1 - 1 / 100000 : ℝ) ^ (Fin.natAdd 100000 j).1 ≤ 1 / 2 := calc
      (1 - 1 / 100000 : ℝ) ^ (Fin.natAdd 100000 j).1 ≤
          (Real.exp (-(1 / 100000 : ℝ))) ^ (Fin.natAdd 100000 j).1 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 100000 : ℝ))]) _
      _ = Real.exp (-((Fin.natAdd 100000 j : ℕ) : ℝ) / 100000) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(1 : ℝ)) := Real.exp_le_exp.mpr <| by
        have hge : (100000 : ℝ) ≤ ((Fin.natAdd 100000 j : ℕ) : ℝ) := by
          exact_mod_cast (by simp [Fin.natAdd] : 100000 ≤ (Fin.natAdd 100000 j).1)
        linarith
      _ ≤ 1 / 2 := by rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
                      linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [show 1 / 198 ≤ (ce12Traj (Fin.natAdd 100000 j).1 (Fin.last _)).1 0 by
      linarith [hinv.2.1]]
  have hsum : (100001 : ℝ) * (1 / 198 : ℝ) ^ 2 ≤ ∑ t : Fin 200001, g t := by
    have h1_nn : 0 ≤ ∑ j : Fin 100000, g (Fin.castAdd 100001 j) :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2_lb : (100001 : ℝ) * (1 / 198 : ℝ) ^ 2 ≤ ∑ j : Fin 100001, g (Fin.natAdd 100000 j) := by
      calc (100001 : ℝ) * (1 / 198 : ℝ) ^ 2 = ∑ _j : Fin 100001, (1 / 198 : ℝ) ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by rw [hgmap (Fin.natAdd 100000 j)]; exact hterm_lb j
    linarith [Fin.sum_univ_add (a := 100000) (b := 100001) g]
  have havg := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((200000 + 1 : ℕ) : ℝ)⁻¹)
  calc (1 / 1000 : ℝ) ^ 2 < ((200000 + 1 : ℕ) : ℝ)⁻¹ * ((100001 : ℝ) * (1 / 198 : ℝ) ^ 2) := by
        push_cast; norm_num
    _ ≤ _ := havg

/-- **Counterexample to the floor $S = \lfloor \ln(7/2)/(\mu\hat{\eta})\rfloor$ and $+8(C_w +
C_u)\eta^2$ variance formulas** (`sections/SGM_main_paper_alg2.tex:135,144`;
`suppdocs/SGM_supp_docs_part3.tex:860,873,1000`): shows both that the printed floor yields $S = 0$
with no lower-level contraction and that $+8(C_w + C_u)\eta^2$ fails at $S = 32$. -/
theorem counterexample_alg2Full_floor_S_and_eta_sq :
    (∃ (P1 : MinimaxProblem 1 1 2) (gradW1 gradU1 : Fin 2 → Euc 1 → Euc 1 → Euc 1)
       (P2 : MinimaxProblem 1 1 2) (gradW2 gradU2 : Fin 2 → Euc 1 → Euc 1 → Euc 1),
      let ηHat : ℝ≥0 := 1
      let u0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
      let S1 : ℕ := Nat.floor (Real.log (7 / 2) / (2 * (ηHat : ℝ)))
      P1.AssumptionA0 gradW1 gradU1 ∧ P1.AssumptionA2 0 1 ∧
      AssumptionA3_NC P1 gradW1 gradU1 2 0 2 0 0 0 0 ∧ (2 : ℝ) * (ηHat : ℝ) ≤ 2 ∧ S1 = 0 ∧
      ¬ ((1 / (1 + 2 * (0 : ℝ) * (ηHat : ℝ))) ^ S1 *
          (1 - (2 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * S1) ≤ 2 / 7) ∧
      ¬ (‖P1.alg2LowerShuffling gradU1 ηHat 0 (fun _ : Fin S1 ↦ 1) u0 - P1.u0Star 0‖ ^ 2 ≤
          (2 / 7 : ℝ) * ‖u0 - P1.u0Star 0‖ ^ 2) ∧
      P2.AssumptionA0 gradW2 gradU2 ∧ P2.AssumptionA2 2 1 ∧
      IsStronglyConvexWith 2 P2.h ∧
      AssumptionA3_NC P2 gradW2 gradU2 0 0 0 0 0 0 0 ∧ (0 : ℝ) * (ηHat : ℝ) ≤ 2 ∧ S1 = 0 ∧
      ¬ ((1 / (1 + 2 * (2 : ℝ) * (ηHat : ℝ))) ^ S1 *
          (1 - (0 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * S1) ≤ 2 / 7) ∧
      ¬ (‖P2.alg2LowerShuffling gradU2 ηHat 0 (fun _ : Fin S1 ↦ 1) u0 - P2.u0Star 0‖ ^ 2 ≤
          (2 / 7 : ℝ) * ‖u0 - P2.u0Star 0‖ ^ 2)) ∧
    (∃ (P : MinimaxProblem 1 1 2) (gradW gradU : Fin 2 → Euc 1 → Euc 1 → Euc 1),
      let η : ℝ≥0 := 1 / 50000
      let ηHat : ℝ≥0 := 1 / 25
      let SFloor : ℕ := 31
      let SCeil : ℕ := 32
      let T : ℕ := 200000
      let ε : ℝ := 1 / 1000
      let κ1 : ℝ := 2 / (1 + 0)
      let LPhi1 : ℝ := (1 + κ1) * 2
      let K : ℝ := 1 + 1 + 2 * 1 ^ 2 * 2 ^ 2 * κ1 ^ 2 * (η : ℝ) ^ 2 + 4 * 2 ^ 2 * (η : ℝ) ^ 2
      let Cw : ℝ := 2 ^ 2 * ((3 * 0 + 1) * 0 + 3 * 0 ^ 2)
      let Cu : ℝ := 7 * 2 ^ 3 / (2 * 1) * (0 * (0 + 1) + 1 ^ 2)
      let traj := P.alg2FullTrajectory gradW gradU η ηHat SCeil (0, P.u0Star 0)
        (fun _ _ ↦ 1) (fun _ ↦ 1) T
      P.AssumptionA0 gradW gradU ∧ P.AssumptionA2 0 2 ∧
      AssumptionA3_NC P gradW gradU 1 2 2 0 0 0 1 ∧
      P.AssumptionA3 (P.gradPhi0 gradW) η 1 0 ∧
      P.AssumptionA4 (MinimaxProblem.gradUAvg gradU) ηHat 1 0 ∧
      (∀ z : Euc 1, ((0 : ℝ) : EReal) ≤ P.Psi0 z) ∧
      P.Psi0Star = 0 ∧ P.u0Star 0 = 0 ∧ P.Phi0Real 0 = 0 ∧ P.f 0 ≠ ⊤ ∧
      3 * (2 : ℝ) ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * LPhi1 * (η : ℝ) + 2 * 1 * 2 ^ 2 * κ1 ^ 2 * (η : ℝ) ^ 2 ≤ 1 ∧
      2 * Real.sqrt (2 * 1 * 2 ^ 2 * (3 * 0 + 1)) * (η : ℝ) ≤ 1 ∧
      4 * LPhi1 * (η : ℝ) ≤ 1 ∧ 2 * 2 * κ1 * (η : ℝ) ≤ 1 ∧
      (2 : ℝ) * (ηHat : ℝ) ≤ 2 ∧ (2 + 1 : ℝ) * (ηHat : ℝ) ≤ 2 ∧
      (ηHat : ℝ) ≤ Real.sqrt 1 / (2 * Real.sqrt (14 * 1 * 2 ^ 3 * (0 + 1))) ∧
      Nat.floor (Real.log (7 / 2) / (1 * (ηHat : ℝ))) = SFloor ∧
      Real.log (7 / 2) ≤ (SCeil : ℝ) * 1 * (ηHat : ℝ) ∧
      (1 / (1 + 2 * (0 : ℝ) * (ηHat : ℝ))) ^ SCeil *
          (1 - (1 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * SCeil) * K ≤ 1 ∧
      8 * (Cw + Cu) * (η : ℝ) ^ 2 ≤ ε ^ 2 / 2 ∧
      8 * (2 * ((P.Phi0Real 0 + (P.f 0).toReal) - 0) +
          2 ^ 2 * (η : ℝ) * ‖P.u0Star 0 - P.u0Star 0‖ ^ 2) ≤
        (η : ℝ) * ((T + 1 : ℕ) : ℝ) * ε ^ 2 ∧
      ¬ (((T + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (T + 1),
          ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤
        4 * (2 * ((P.Phi0Real 0 + (P.f 0).toReal) - 0) +
            2 ^ 2 * (η : ℝ) * ‖P.u0Star 0 - P.u0Star 0‖ ^ 2) / ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
          8 * (Cw + Cu) * (η : ℝ) ^ 2) ∧
      ¬ (((T + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (T + 1),
          ‖P.gradMapping (P.gradPhi0 gradW) η (traj t).1‖ ^ 2 ≤ ε ^ 2)) := by
  refine ⟨⟨ce12Prob1, 0, fun _ _ u ↦ (-2 : ℝ) • u, ce12Prob2, 0, 0, ce12_floor_part1⟩, ?_⟩
  obtain ⟨hA0, hA2, hNC, hA3, hA4, hpsi, hPsiStar, hPhi0_0, huStar⟩ := ce12_eta_spec
  have hu0 : ce12ProbEta.u0Star 0 = 0 := huStar 0 (mem_closedBall_self zero_le_two)
  have hf0 : (ce12ProbEta.f 0).toReal = 0 := by simp [ce12ProbEta]
  have hf0_top : ce12ProbEta.f 0 ≠ ⊤ := by simp [ce12ProbEta]
  have hlog_lb := (Real.le_log_iff_exp_le (by norm_num)).mpr exp_31_div_25_le_seven_halves
  have hlog_ub := (Real.log_lt_iff_lt_exp (by norm_num)).mpr seven_halves_lt_exp_32_div_25
  have hfloor : Nat.floor (Real.log (7 / 2) / (1 * ((1 / 25 : ℝ≥0) : ℝ))) = 31 := by
    rw [Nat.floor_eq_iff (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7 / 2)]),
      show Real.log (7 / 2) / (1 * ((1 / 25 : ℝ≥0) : ℝ)) = 25 * Real.log (7 / 2) by push_cast; ring]
    constructor <;> linarith
  have hcontr : (1 / (1 + 2 * (0 : ℝ) * ((1 / 25 : ℝ≥0) : ℝ))) ^ 32 *
      (1 - (1 : ℝ) * ((1 / 25 : ℝ≥0) : ℝ) / 2) ^ (2 * 32) *
      (1 + 1 + 2 * 1 ^ 2 * 2 ^ 2 * (2 / (1 + 0 : ℝ)) ^ 2 * ((1 / 50000 : ℝ≥0) : ℝ) ^ 2 +
        4 * 2 ^ 2 * ((1 / 50000 : ℝ≥0) : ℝ) ^ 2) ≤ 1 := by
    refine full_contraction_of_muH_pos (by decide) le_rfl (by push_cast; norm_num)
      (by push_cast; positivity) (by push_cast; norm_num) ?_; push_cast; linarith
  have havg := ce12_eta_avg_lb
  refine ⟨ce12ProbEta, ce12GradWEta, ce12GradUEta, hA0, hA2, hNC, hA3, hA4, hpsi, hPsiStar,
    hu0, hPhi0_0, hf0_top, by push_cast; norm_num, by push_cast; norm_num, ?_,
    by push_cast; norm_num, by push_cast; norm_num, by push_cast; norm_num, by push_cast; norm_num,
    ?_, hfloor, by push_cast; linarith, hcontr, by push_cast; norm_num,
    by rw [hPhi0_0, hf0, sub_self, norm_zero]; push_cast; norm_num, ?_, ?_⟩
  · have hsq : Real.sqrt (2 * 1 * 2 ^ 2 * (3 * 0 + 1)) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two)
      (by positivity)).trans (by push_cast; norm_num)
  · rw [Real.sqrt_one, le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (14 * 1 * 2 ^ 3 * (0 + 1)) ≤ 11 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two)
      (by positivity)).trans (by push_cast; norm_num)
  · rw [hu0]
    have hrhs : 4 * (2 * (ce12ProbEta.Phi0Real 0 + (ce12ProbEta.f 0).toReal - 0) +
          2 ^ 2 * ((1 / 50000 : ℝ≥0) : ℝ) * ‖(0 : Euc 1) - 0‖ ^ 2) /
          (((1 / 50000 : ℝ≥0) : ℝ) * ((200000 + 1 : ℕ) : ℝ)) +
        8 * (2 ^ 2 * ((3 * 0 + 1) * 0 + 3 * 0 ^ 2) +
          7 * 2 ^ 3 / (2 * 1) * (0 * (0 + 1) + 1 ^ 2)) * ((1 / 50000 : ℝ≥0) : ℝ) ^ 2 ≤
        (1 / 1000 : ℝ) ^ 2 := by rw [hPhi0_0, hf0]; push_cast; norm_num
    exact fun hle ↦ not_lt_of_ge (hle.trans hrhs) havg
  · rw [hu0]; exact fun hle ↦ not_lt_of_ge hle havg

end Papers.arxiv_2410_22297
