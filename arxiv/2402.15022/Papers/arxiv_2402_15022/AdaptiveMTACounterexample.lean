module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.AdaptiveMTA

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexample to Uncoupled Adaptive-MTA Parameter Bounds (Section 4.2)

Constructs an explicit full `IsAdaptiveMTASeq` trajectory on `EuclideanSpace ℝ (Fin 1)` refuting
the uncoupled upper bound `M_{p,k} ≤ 2 (R_p + L_p)` at `ex_article_rev2.tex:633` even when
`M_{p,0} ≤ 2 (R_p + L_p)` and `M_{q,0}^1 ≤ 2 (η_3 + L_q^1)`, accompanying the coupled repair in
`Papers/arxiv_2402_15022/AdaptiveMTA.lean`.

## Main declarations

- `Papers.arxiv_2402_15022.counterexample_adaptive_mta_param_bound`

## Formalization Notes

See `README.md#formalization-notes` (Item 6).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

section AdaptiveCounterexample

private noncomputable def adaptCeE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def adaptCeF0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - adaptCeE0‖ ^ 2

private noncomputable def adaptCeF (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  512 * ‖x‖ ^ 2 - ⟪adaptCeE0, x⟫

private lemma adaptCeE0_norm : ‖adaptCeE0‖ = 1 := by simp [adaptCeE0]

private lemma adaptCe_decomp (v : EuclideanSpace ℝ (Fin 1)) : v = ⟪adaptCeE0, v⟫ • adaptCeE0 := by
  have hc : v = (v.ofLp 0) • adaptCeE0 := by
    ext k; fin_cases k; dsimp only [adaptCeE0]; rw [PiLp.smul_apply, PiLp.single_apply]; simp
  have hin : ⟪adaptCeE0, v⟫ = v.ofLp 0 := by
    conv_lhs => rw [hc]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, adaptCeE0_norm]; ring
  rw [hin]; exact hc

private lemma adaptCeF0_props :
    ContDiff ℝ 1 adaptCeF0 ∧
    (∀ x, HasGradientAt adaptCeF0 (x - adaptCeE0) x) ∧
    Optimization.HasLipschitzIteratedFDeriv adaptCeF0 1 1 := by
  have hgrad : ∀ x, HasGradientAt adaptCeF0 (x - adaptCeE0) x := fun x ↦ by
    have h1 := ((hasFDerivAt_id x).sub_const adaptCeE0).norm_sq
    have h2 := h1.const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    exact h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
  have hcd : ContDiff ℝ 1 adaptCeF0 :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨hcd, hgrad, Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
    ⟨zero_le_one, fun x y v hv ↦ ?_⟩ hcd⟩
  simp only [Optimization.iteratedDirectionalDeriv_one]
  rw [(hgrad x).hasFDerivAt.fderiv, (hgrad y).hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← inner_sub_left, show (x - adaptCeE0) - (y - adaptCeE0) = x - y by abel]
  simpa using (abs_real_inner_le_norm (x - y) v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

private lemma adaptCeF_props :
    ContDiff ℝ 1 (adaptCeF 0) ∧
    (∀ x, HasGradientAt (adaptCeF 0) ((1024 : ℝ) • x - adaptCeE0) x) ∧
    Optimization.HasLipschitzIteratedFDeriv (adaptCeF 0) 1 1024 := by
  let L_e0 := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) adaptCeE0
  have hgrad : ∀ x, HasGradientAt (adaptCeF 0) ((1024 : ℝ) • x - adaptCeE0) x := fun x ↦ by
    have hsq := ((hasFDerivAt_id x).norm_sq).const_mul (512 : ℝ)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪adaptCeE0, y⟫) L_e0 x :=
      L_e0.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hsq.sub hlin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [L_e0, innerSL_apply_apply]; ring
  have hcd : ContDiff ℝ 1 (adaptCeF 0) :=
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub L_e0.contDiff
  refine ⟨hcd, hgrad, Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
    ⟨by norm_num, fun x y v hv ↦ ?_⟩ hcd⟩
  simp only [Optimization.iteratedDirectionalDeriv_one]
  rw [(hgrad x).hasFDerivAt.fderiv, (hgrad y).hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← inner_sub_left,
    show ((1024 : ℝ) • x - adaptCeE0) - ((1024 : ℝ) • y - adaptCeE0) =
      (1024 : ℝ) • (x - y) by module,
    real_inner_smul_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm (x - y) v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    (by norm_num)

private lemma adaptCe_obj_eq (x_curr : EuclideanSpace ℝ (Fin 1)) (Mp : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    mtaObjModel adaptCeF0 1 1 Mp 1 y x_curr =
      adaptCeF0 x_curr + ⟪x_curr - adaptCeE0, y - x_curr⟫ +
        ((Mp + 1) / 2) * ‖y - x_curr‖ ^ 2 := by
  rw [mtaObjModel_def, Optimization.highOrderTaylorPoly_succ _ 0,
    Optimization.highOrderTaylorPoly_zero, Optimization.iteratedDirectionalDeriv_one,
    (adaptCeF0_props.2.1 x_curr).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  simp [Nat.factorial_two]; ring

private lemma adaptCe_con_eq (x_curr : EuclideanSpace ℝ (Fin 1)) (Mq : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    mtaConModel (adaptCeF 0) 1 Mq y x_curr =
      adaptCeF 0 x_curr + ⟪(1024 : ℝ) • x_curr - adaptCeE0, y - x_curr⟫ +
        (Mq / 2) * ‖y - x_curr‖ ^ 2 := by
  rw [mtaConModel_def, Optimization.highOrderTaylorPoly_succ _ 0,
    Optimization.highOrderTaylorPoly_zero, Optimization.iteratedDirectionalDeriv_one,
    (adaptCeF_props.2.1 x_curr).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  simp [Nat.factorial_two]

private lemma adaptCe_grad_obj (x_curr : EuclideanSpace ℝ (Fin 1)) (Mp : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun w ↦ mtaObjModel adaptCeF0 1 1 Mp 1 w x_curr) y =
      (x_curr - adaptCeE0) + (Mp + 1) • (y - x_curr) := by
  have h1 := gradient_mtaObjModel le_rfl le_rfl adaptCeF0_props.1.contDiffAt Mp 1 y (x := x_curr)
  have h2 : ∇ (fun w ↦ Optimization.highOrderTaylorPoly adaptCeF0 1 x_curr w) y =
      x_curr - adaptCeE0 := by
    let L_g := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (x_curr - adaptCeE0)
    have heq : (fun w ↦ Optimization.highOrderTaylorPoly adaptCeF0 1 x_curr w) =
        fun w ↦ (adaptCeF0 x_curr - ⟪x_curr - adaptCeE0, x_curr⟫) + L_g w := funext fun w ↦ by
      rw [Optimization.highOrderTaylorPoly_succ _ 0, Optimization.highOrderTaylorPoly_zero,
        Optimization.iteratedDirectionalDeriv_one,
        (adaptCeF0_props.2.1 x_curr).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
      simp only [L_g, InnerProductSpace.toDual_apply_apply, inner_sub_right]; ring
    rw [heq]; refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    exact ((hasFDerivAt_const _ y).add L_g.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [L_g])
  rw [h1, h2]; simp [Nat.factorial_one]; module

private lemma adaptCe_grad_con (x_curr : EuclideanSpace ℝ (Fin 1)) (Mq : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun w ↦ mtaConModel (adaptCeF 0) 1 Mq w x_curr) y =
      ((1024 : ℝ) • x_curr - adaptCeE0) + Mq • (y - x_curr) := by
  have h1 := gradient_mtaConModel le_rfl adaptCeF_props.1.contDiffAt Mq y (x := x_curr)
  have h2 : ∇ (fun w ↦ Optimization.highOrderTaylorPoly (adaptCeF 0) 1 x_curr w) y =
      (1024 : ℝ) • x_curr - adaptCeE0 := by
    let L_g := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      ((1024 : ℝ) • x_curr - adaptCeE0)
    have heq : (fun w ↦ Optimization.highOrderTaylorPoly (adaptCeF 0) 1 x_curr w) =
        fun w ↦ (adaptCeF 0 x_curr - ⟪(1024 : ℝ) • x_curr - adaptCeE0, x_curr⟫) + L_g w :=
      funext fun w ↦ by
        rw [Optimization.highOrderTaylorPoly_succ _ 0, Optimization.highOrderTaylorPoly_zero,
          Optimization.iteratedDirectionalDeriv_one,
          (adaptCeF_props.2.1 x_curr).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
        simp only [L_g, InnerProductSpace.toDual_apply_apply, inner_sub_right]; ring
    rw [heq]; refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    exact ((hasFDerivAt_const _ y).add L_g.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [L_g])
  rw [h1, h2]; simp [Nat.factorial_one]

private lemma adaptCe_step0_lower_bound {j : ℕ} {x₁ : EuclideanSpace ℝ (Fin 1)}
    {u₁ : Fin 1 → ℝ} {Λ₁ : EuclideanSpace ℝ (Fin 1)}
    (htrial : IsAdaptiveMTATrial adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 1 1 1 1 2 (fun _ ↦ 1) 0
      j x₁ u₁ Λ₁) :
    7 ≤ j ∧ 2 * ((1 : ℝ) + 1) < max ((2 : ℝ) ^ ((j : ℤ) - 1) * 2) 2 := by
  rcases isAdaptiveMTATrial_iff.mp htrial with ⟨_, hakkt, _, hfeas₁⟩
  rcases isMTAApproxKKT_iff.mp hakkt with ⟨hu_nn, hΛ, hstat, _, _⟩
  have hΛ0 : Λ₁ = 0 := by
    have h1 := (mem_convexSubdiff_iff.mp hΛ) (x₁ + Λ₁)
    simp only [zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg ‖Λ₁‖)))
  have hfeas0 := mem_feasibleSet_iff.mp hfeas₁ 0
  dsimp only [adaptCeF] at hfeas0
  have hx₁_ge0 : 0 ≤ ⟪adaptCeE0, x₁⟫ := by nlinarith [sq_nonneg ‖x₁‖]
  have hnorm_eq : ‖x₁‖ = ⟪adaptCeE0, x₁⟫ := by
    conv_lhs => rw [adaptCe_decomp x₁, norm_smul, Real.norm_eq_abs, adaptCeE0_norm, mul_one,
      abs_of_nonneg hx₁_ge0]
  have hx₁_le : ‖x₁‖ ≤ 1 / 512 := by rw [hnorm_eq] at hfeas0 ⊢; nlinarith
  have hj7 : 7 ≤ j := by
    by_contra hlt; push Not at hlt
    have hpow_le : (2 : ℝ) ^ j ≤ 64 :=
      (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 6).trans_eq
        (by norm_num)
    rw [adaptCe_grad_obj 0, hΛ0, add_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, adaptCe_grad_con 0] at hstat
    simp only [zero_sub, smul_zero, sub_zero, min_self, pow_one] at hstat
    have hvec : (-adaptCeE0 + ((2 : ℝ) ^ j * 2 + 1) • x₁) +
          u₁ 0 • (-adaptCeE0 + ((2 : ℝ) ^ j * 1) • x₁) =
        (-(1 + u₁ 0) + ((2 : ℝ) ^ j * 2 + 1 + u₁ 0 * (2 : ℝ) ^ j) * ‖x₁‖) • adaptCeE0 := by
      have hc : x₁ = ‖x₁‖ • adaptCeE0 := by rw [hnorm_eq]; exact adaptCe_decomp x₁
      conv_lhs => rw [hc]
      rw [smul_smul, smul_smul, smul_add, smul_smul]; module
    rw [hvec, norm_smul, Real.norm_eq_abs, adaptCeE0_norm, mul_one] at hstat
    have habs := (abs_le.mp hstat).1
    have hu_prod : 0 ≤ u₁ 0 * (1 - (2 : ℝ) ^ j * ‖x₁‖) :=
      mul_nonneg (hu_nn 0) (by nlinarith [norm_nonneg x₁])
    nlinarith [norm_nonneg x₁]
  refine ⟨hj7, ?_⟩
  have hj_cast : (6 : ℤ) ≤ (j : ℤ) - 1 := by omega
  have hpow_ge : (64 : ℝ) ≤ (2 : ℝ) ^ ((j : ℤ) - 1) :=
    (by norm_num : (64 : ℝ) = (2 : ℝ) ^ (6 : ℤ)).trans_le
      (zpow_le_zpow_right₀ (by norm_num) hj_cast)
  linarith [le_max_left ((2 : ℝ) ^ ((j : ℤ) - 1) * 2) 2]

private lemma adaptCe_cand_exists (hsmooth : HasSmoothData adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1
      (fun _ ↦ 1024))
    (x_curr : EuclideanSpace ℝ (Fin 1)) (Mp_cur : ℝ) (Mq_cur : Fin 1 → ℝ)
    (hx_feas : x_curr ∈ feasibleSet adaptCeF) (hMp_pos : 0 < Mp_cur)
    (hMq_pos : ∀ i, 0 < Mq_cur i) :
    ∃ j : ℕ, ∃ x_next u_next Λ_next,
      IsAdaptiveMTAStep adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 1 1 1 1 2 (fun _ ↦ 1)
        x_curr Mp_cur Mq_cur j x_next u_next Λ_next
        (max ((2 : ℝ) ^ ((j : ℤ) - 1) * Mp_cur) 2)
        (fun i ↦ max ((2 : ℝ) ^ ((j : ℤ) - 1) * Mq_cur i) 1) := by
  let c : ℝ := ⟪adaptCeE0, x_curr⟫
  have hx_eq : x_curr = c • adaptCeE0 := adaptCe_decomp x_curr
  have hx_norm : ‖x_curr‖ = |c| := by
    rw [hx_eq, norm_smul, Real.norm_eq_abs, adaptCeE0_norm, mul_one]
  have hfeas_c : 512 * c ^ 2 - c ≤ 0 := by
    have h0 := mem_feasibleSet_iff.mp hx_feas 0
    dsimp only [adaptCeF] at h0; rwa [hx_norm, sq_abs] at h0
  have hc_nn : 0 ≤ c := by nlinarith [sq_nonneg c]
  have hc_le : c ≤ 1 / 512 := by
    rcases eq_or_lt_of_le hc_nn with h0 | hc_pos
    · linarith
    · nlinarith
  let cand : ℕ → EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) := fun j ↦
    let Mp := (2 : ℝ) ^ j * Mp_cur
    let Mq := (2 : ℝ) ^ j * Mq_cur 0
    let d := 512 * c ^ 2 - c
    let b := 1024 * c - 1
    let a := Mq / 2
    let Δ := b ^ 2 - 4 * a * d
    let t_right := (-b + Real.sqrt Δ) / (2 * a)
    let t0 := (1 - c) / (Mp + 1)
    let tStar := min t0 t_right
    let x' := (c + tStar) • adaptCeE0
    let u' : Fin 1 → ℝ := fun _ ↦
      if t0 ≤ t_right then 0 else ((1 - c) - (Mp + 1) * t_right) / (2 * a * t_right + b)
    (x', u', 0)
  have hcand : ∀ j : ℕ,
      IsMTADescent adaptCeF0 (fun _ ↦ 0) 1 1 ((2 : ℝ) ^ j * Mp_cur) 1 x_curr (cand j).1 ∧
      IsMTAApproxKKT adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 ((2 : ℝ) ^ j * Mp_cur) 1
        (fun i ↦ (2 : ℝ) ^ j * Mq_cur i) 1 1 1 x_curr (cand j).1 (cand j).2.1 (cand j).2.2 := by
    intro j; dsimp only [cand]
    set Mp := (2 : ℝ) ^ j * Mp_cur
    set Mq := (2 : ℝ) ^ j * Mq_cur 0
    set d := 512 * c ^ 2 - c
    set b := 1024 * c - 1
    set a := Mq / 2
    set Δ := b ^ 2 - 4 * a * d
    set t_right := (-b + Real.sqrt Δ) / (2 * a)
    set t0 := (1 - c) / (Mp + 1)
    set tStar := min t0 t_right
    have hMp_j : 0 < Mp := mul_pos (by positivity) hMp_pos
    have hMq_j : 0 < Mq := mul_pos (by positivity) (hMq_pos 0)
    have ha_pos : 0 < a := half_pos hMq_j
    have hΔ_pos : 0 < Δ := by
      by_cases hb0 : b = 0
      · have hc_eq : c = 1 / 1024 := by dsimp [b] at hb0; linarith
        have hd_neg : d < 0 := by dsimp [d]; rw [hc_eq]; norm_num
        dsimp [Δ]; rw [hb0]; nlinarith
      · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
        dsimp [Δ]; nlinarith
    have hsq_Δ : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hsqrt_abs : |b| ≤ Real.sqrt Δ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [Δ]; nlinarith)
    have hb_le : b ≤ Real.sqrt Δ := (le_abs_self b).trans hsqrt_abs
    have htr_nn : 0 ≤ t_right := div_nonneg (by linarith [hb_le]) (by linarith)
    have ht0_pos : 0 < t0 := div_pos (by linarith) (by linarith)
    have htStar_nn : 0 ≤ tStar := le_min ht0_pos.le htr_nn
    have hdiff_eq : (c + tStar) • adaptCeE0 - x_curr = tStar • adaptCeE0 := by
      rw [hx_eq]; module
    have hdiff_norm : ‖(c + tStar) • adaptCeE0 - x_curr‖ = tStar := by
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg htStar_nn, adaptCeE0_norm, mul_one]
    have hinner_diff : ∀ v : EuclideanSpace ℝ (Fin 1),
        ⟪v, tStar • adaptCeE0⟫ = ⟪adaptCeE0, v⟫ * tStar := fun v ↦ by
      rw [real_inner_smul_right, real_inner_comm, mul_comm]
    have hin_obj : ⟪x_curr - adaptCeE0, (c + tStar) • adaptCeE0 - x_curr⟫ =
        (c - 1) * tStar := by
      rw [hdiff_eq, hinner_diff, inner_sub_right, hx_eq, real_inner_smul_right,
        real_inner_self_eq_norm_sq, adaptCeE0_norm]; ring
    have hin_con : ⟪(1024 : ℝ) • x_curr - adaptCeE0, (c + tStar) • adaptCeE0 - x_curr⟫ =
        b * tStar := by
      rw [hdiff_eq, hinner_diff, inner_sub_right, real_inner_smul_right, hx_eq,
        real_inner_smul_right, real_inner_self_eq_norm_sq, adaptCeE0_norm]; dsimp [b]; ring
    have hFx : adaptCeF 0 x_curr = d := by
      dsimp [adaptCeF, d]; rw [hx_norm, sq_abs, hx_eq, real_inner_smul_right,
        real_inner_self_eq_norm_sq, adaptCeE0_norm]; ring
    have hq_val : mtaConModel (adaptCeF 0) 1 Mq ((c + tStar) • adaptCeE0) x_curr =
        a * tStar ^ 2 + b * tStar + d := by
      rw [adaptCe_con_eq, hFx, hin_con, hdiff_norm]; dsimp [a]; ring
    have hq_tr : a * t_right ^ 2 + b * t_right + d = 0 := by
      dsimp [t_right]; field_simp [ha_pos.ne']
      nlinarith [hsq_Δ, show Δ = b ^ 2 - 4 * a * d from rfl]
    have hq_le0 : mtaConModel (adaptCeF 0) 1 Mq ((c + tStar) • adaptCeE0) x_curr ≤ 0 := by
      rw [hq_val, show a * tStar ^ 2 + b * tStar + d =
        (tStar - t_right) * (a * tStar + a * t_right + b) + (a * t_right ^ 2 + b * t_right + d)
        by ring, hq_tr, add_zero]
      have hnegb_le : -b ≤ Real.sqrt Δ := (neg_le_abs b).trans hsqrt_abs
      have hsum_nn : 0 ≤ a * t_right + b := by
        have : 2 * (a * t_right + b) = b + Real.sqrt Δ := by
          dsimp [t_right]; field_simp [ha_pos.ne']; ring
        linarith [neg_le.mp hnegb_le]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _)) (by nlinarith)
    have h2a_pos : 0 < 2 * a * t_right + b := by
      have : 2 * a * t_right + b = Real.sqrt Δ := by
        dsimp [t_right]; field_simp [ha_pos.ne']; ring
      rw [this]; exact Real.sqrt_pos.mpr hΔ_pos
    refine ⟨?_, ?_⟩
    · rw [isMTADescent_iff, adaptCe_obj_eq, hin_obj, hdiff_norm, compositeObj_apply]
      simp only [add_zero]
      have hlin : (c - 1) + ((Mp + 1) / 2) * tStar ≤ 0 := by
        have hle : tStar ≤ (1 - c) / (Mp + 1) := min_le_left _ _
        have hmul : tStar * (Mp + 1) ≤ 1 - c := (le_div_iff₀ (by positivity)).mp hle
        linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos htStar_nn hlin]
    · rw [isMTAApproxKKT_iff]
      refine ⟨fun _ ↦ ?_, by simp, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩
      · split_ifs with hcase
        · exact le_rfl
        · push Not at hcase
          have hnum : 0 ≤ (1 - c) - (Mp + 1) * t_right := by
            have hlt : t_right * (Mp + 1) < 1 - c := (lt_div_iff₀ (by positivity)).mp hcase
            linarith
          exact div_nonneg hnum h2a_pos.le
      · rw [adaptCe_grad_obj, add_zero, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, adaptCe_grad_con, hdiff_eq, hx_eq]
        have hvec : ((c • adaptCeE0 - adaptCeE0) + (Mp + 1) • (tStar • adaptCeE0)) +
            (if t0 ≤ t_right then (0 : ℝ)
              else ((1 - c) - (Mp + 1) * t_right) / (2 * a * t_right + b)) •
              (((1024 : ℝ) • (c • adaptCeE0) - adaptCeE0) +
                ((2 : ℝ) ^ j * Mq_cur 0) • (tStar • adaptCeE0)) = 0 := by
          split_ifs with hcase
          · have ht_eq : tStar = t0 := min_eq_left hcase
            have hmul : (Mp + 1) * t0 = 1 - c := by
              dsimp [t0]; field_simp [(by linarith : Mp + 1 ≠ 0)]
            rw [ht_eq]
            calc ((c • adaptCeE0 - adaptCeE0) + (Mp + 1) • (t0 • adaptCeE0)) + (0 : ℝ) • _
                = ((c - 1) + (Mp + 1) * t0) • adaptCeE0 := by
                    rw [zero_smul, add_zero]; module
              _ = 0 := by rw [hmul]; simp
          · push Not at hcase
            have ht_eq : tStar = t_right := min_eq_right hcase.le
            have hMq_eq : (2 : ℝ) ^ j * Mq_cur 0 = 2 * a := by dsimp [a, Mq]; ring
            rw [ht_eq, hMq_eq]
            have hcoeff : ((c - 1) + (Mp + 1) * t_right) +
                (((1 - c) - (Mp + 1) * t_right) / (2 * a * t_right + b)) *
                  (2 * a * t_right + b) = 0 := by
              rw [div_mul_cancel₀ _ h2a_pos.ne']; ring
            calc ((c • adaptCeE0 - adaptCeE0) + (Mp + 1) • (t_right • adaptCeE0)) +
                  (((1 - c) - (Mp + 1) * t_right) / (2 * a * t_right + b)) •
                    (((1024 : ℝ) • (c • adaptCeE0) - adaptCeE0) +
                      (2 * a) • (t_right • adaptCeE0))
                = (((c - 1) + (Mp + 1) * t_right) +
                    (((1 - c) - (Mp + 1) * t_right) / (2 * a * t_right + b)) *
                      (2 * a * t_right + b)) • adaptCeE0 := by dsimp [b]; module
              _ = 0 := by rw [hcoeff, zero_smul]
        rw [hvec, norm_zero]; positivity
      · split_ifs with hcase
        · simp
        · push Not at hcase
          have ht_eq : tStar = t_right := min_eq_right hcase.le
          have hm0 : mtaConModel (adaptCeF 0) 1 ((2 : ℝ) ^ j * Mq_cur 0)
              ((c + tStar) • adaptCeE0) x_curr = 0 := by
            rw [show (2 : ℝ) ^ j * Mq_cur 0 = Mq from rfl, hq_val, ht_eq, hq_tr]
          simp [hm0]
      · rw [show (2 : ℝ) ^ j * Mq_cur 0 = Mq from rfl]
        have hm : max 0 (mtaConModel (adaptCeF 0) 1 Mq ((c + tStar) • adaptCeE0) x_curr) = 0 :=
          max_eq_left hq_le0
        rw [hm]; positivity
  obtain ⟨j, hj⟩ := exists_minimal_adaptive_mta_trial (R_p := 1) (M := 1) (η₁ := 1) (η₂ := 1)
    (η₃ := 1) (M_p0 := 2) (M_q0 := fun _ ↦ 1) hsmooth hMp_pos hMq_pos cand hcand
  exact ⟨j, (cand j).1, (cand j).2.1, (cand j).2.2, hj⟩

/-- **Counterexample to the uncoupled parameter bound `M_{p,k} ≤ 2 (R_p + L_p)` at
`ex_article_rev2.tex:633`** on `EuclideanSpace ℝ (Fin 1)` with `m = 1`, `p = q = 1`: even when
`M_{p,0} ≤ 2 (R_p + L_p)` and `M_{q,0}^1 ≤ 2 (η_3 + L_q^1)`, there exists a full coupled
`IsAdaptiveMTASeq` trajectory starting at `x 0 = 0` whose first step forces `j_seq 0 ≥ 7` and
`M_p_seq 1 ≥ 128 > 4 = 2 (R_p + L_p)` (and every valid Step-0 trial forces `j ≥ 7`). -/
theorem counterexample_adaptive_mta_param_bound :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let e0 : E1 := EuclideanSpace.single 0 1
    let F₀ : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - e0‖ ^ 2
    let F : Fin 1 → E1 → ℝ := fun _ x ↦ 512 * ‖x‖ ^ 2 - ⟪e0, x⟫
    let h : E1 → ℝ := fun _ ↦ 0
    let L_q : Fin 1 → ℝ := fun _ ↦ 1024
    let M_q0 : Fin 1 → ℝ := fun _ ↦ 1
    HasSmoothData F₀ h F 1 1 1 L_q ∧
    HasFeasibleBoundedSublevels F₀ h F ∧
    HasMFCQ F ∧
    (0 : E1) ∈ feasibleSet F ∧
    (2 : ℝ) ≤ 2 * ((1 : ℝ) + 1) ∧
    (∀ i, M_q0 i ≤ 2 * ((1 : ℝ) + L_q i)) ∧
    (∃ (M_p_seq : ℕ → ℝ) (M_q_seq : ℕ → Fin 1 → ℝ) (j_seq : ℕ → ℕ)
      (x : ℕ → E1) (u : ℕ → Fin 1 → ℝ) (Λ : ℕ → E1),
      x 0 = 0 ∧
      IsAdaptiveMTASeq F₀ h F 1 1 1 1 1 1 1 2 M_q0 M_p_seq M_q_seq j_seq x u Λ ∧
      7 ≤ j_seq 0 ∧ 2 * ((1 : ℝ) + 1) < M_p_seq 1) ∧
    (∀ j x₁ u₁ Λ₁, IsAdaptiveMTATrial F₀ h F 1 1 1 1 1 1 1 2 M_q0 0 j x₁ u₁ Λ₁ →
      7 ≤ j ∧ 2 * ((1 : ℝ) + 1) < max ((2 : ℝ) ^ ((j : ℤ) - 1) * 2) 2) := by
  change HasSmoothData adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 (fun _ ↦ 1024) ∧
    HasFeasibleBoundedSublevels adaptCeF0 (fun _ ↦ 0) adaptCeF ∧
    HasMFCQ adaptCeF ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleSet adaptCeF ∧
    (2 : ℝ) ≤ 2 * ((1 : ℝ) + 1) ∧
    (∀ i : Fin 1, (1 : ℝ) ≤ 2 * ((1 : ℝ) + 1024)) ∧
    (∃ (M_p_seq : ℕ → ℝ) (M_q_seq : ℕ → Fin 1 → ℝ) (j_seq : ℕ → ℕ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Fin 1 → ℝ)
      (Λ : ℕ → EuclideanSpace ℝ (Fin 1)),
      x 0 = 0 ∧
      IsAdaptiveMTASeq adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 1 1 1 1 2 (fun _ ↦ 1)
        M_p_seq M_q_seq j_seq x u Λ ∧
      7 ≤ j_seq 0 ∧ 2 * ((1 : ℝ) + 1) < M_p_seq 1) ∧
    (∀ j x₁ u₁ Λ₁, IsAdaptiveMTATrial adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 1 1 1 1 2
      (fun _ ↦ 1) 0 j x₁ u₁ Λ₁ →
      7 ≤ j ∧ 2 * ((1 : ℝ) + 1) < max ((2 : ℝ) ^ ((j : ℤ) - 1) * 2) 2)
  have hsmooth : HasSmoothData adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 (fun _ ↦ 1024) :=
    hasSmoothData_iff.mpr ⟨le_rfl, le_rfl, zero_lt_one, fun _ ↦ by norm_num,
      adaptCeF0_props.1, adaptCeF0_props.2.2, fun i ↦ by fin_cases i; exact adaptCeF_props.1,
      fun i ↦ by fin_cases i; exact adaptCeF_props.2.2, convexOn_const 0 convex_univ,
      continuous_const⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleSet adaptCeF :=
    mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [adaptCeF]
  have hsub : HasFeasibleBoundedSublevels adaptCeF0 (fun _ ↦ 0) adaptCeF := by
    refine hasFeasibleBoundedSublevels_iff.mpr ⟨⟨0, h0_feas⟩, fun x₀ _ ↦ ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨‖x₀ - adaptCeE0‖ + 1, fun x hx ↦ ?_⟩
    have hle := (mem_sublevelSet_iff.mp hx).2
    simp only [compositeObj_apply, adaptCeF0, add_zero] at hle
    have hnorm : ‖x - adaptCeE0‖ ≤ ‖x₀ - adaptCeE0‖ := by
      have hsq : ‖x - adaptCeE0‖ ^ 2 ≤ ‖x₀ - adaptCeE0‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (x - adaptCeE0), norm_nonneg (x₀ - adaptCeE0)]
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - adaptCeE0) + adaptCeE0‖ := by abel_nf
      _ ≤ ‖x - adaptCeE0‖ + ‖adaptCeE0‖ := norm_add_le _ _
      _ ≤ ‖x₀ - adaptCeE0‖ + 1 := by linarith [adaptCeE0_norm]
  have hmfcq : HasMFCQ adaptCeF := by
    refine hasMFCQ_iff.mpr fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; refine ⟨adaptCeE0, Fin.forall_fin_one.mpr fun _ ↦ ?_⟩
      rw [(adaptCeF_props.2.1 0).gradient]; simp [adaptCeE0_norm]
    · refine ⟨-x, Fin.forall_fin_one.mpr fun hi ↦ ?_⟩
      have hact : 512 * ‖x‖ ^ 2 - ⟪adaptCeE0, x⟫ = 0 := mem_activeSet_iff.mp hi
      rw [(adaptCeF_props.2.1 x).gradient, inner_neg_right, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      linarith [pow_pos (norm_pos_iff.mpr hx0) 2]
  let State := {s : ℝ × (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) //
    0 < s.1 ∧ (∀ i, 0 < s.2.1 i) ∧ s.2.2 ∈ feasibleSet adaptCeF}
  let s0 : State := ⟨(2, fun _ ↦ 1, 0), by norm_num, fun _ ↦ zero_lt_one, h0_feas⟩
  let stepChoice (s : State) :=
    adaptCe_cand_exists hsmooth s.1.2.2 s.1.1 s.1.2.1 s.2.2.2 s.2.1 s.2.2.1
  let nextFn (s : State) : State × ℕ × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) ×
      EuclideanSpace ℝ (Fin 1) :=
    let j := Classical.choose (stepChoice s)
    let x_next := Classical.choose (Classical.choose_spec (stepChoice s))
    let u_next := Classical.choose (Classical.choose_spec (Classical.choose_spec (stepChoice s)))
    let Λ_next := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (stepChoice s))))
    let hstep := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (stepChoice s))))
    let Mp_next := max ((2 : ℝ) ^ ((j : ℤ) - 1) * s.1.1) 2
    let Mq_next : Fin 1 → ℝ := fun i ↦ max ((2 : ℝ) ^ ((j : ℤ) - 1) * s.1.2.1 i) 1
    let s_next : State := ⟨(Mp_next, Mq_next, x_next),
      lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      (isAdaptiveMTATrial_iff.mp (isAdaptiveMTAStep_iff.mp hstep).1).2.2.2⟩
    (s_next, j, x_next, u_next, Λ_next)
  let seqState : ℕ → State := Nat.rec s0 (fun _ s ↦ (nextFn s).1)
  let M_p_seq : ℕ → ℝ := fun k ↦ (seqState k).1.1
  let M_q_seq : ℕ → Fin 1 → ℝ := fun k ↦ (seqState k).1.2.1
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (seqState k).1.2.2
  let j_seq : ℕ → ℕ := fun k ↦ (nextFn (seqState k)).2.1
  let u : ℕ → Fin 1 → ℝ := fun k ↦ match k with
    | 0 => fun _ ↦ 0
    | k + 1 => (nextFn (seqState k)).2.2.2.1
  let Λ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ match k with
    | 0 => 0
    | k + 1 => (nextFn (seqState k)).2.2.2.2
  have hseq : IsAdaptiveMTASeq adaptCeF0 (fun _ ↦ 0) adaptCeF 1 1 1 1 1 1 1 2 (fun _ ↦ 1)
      M_p_seq M_q_seq j_seq x u Λ :=
    isAdaptiveMTASeq_iff.mpr ⟨rfl, fun _ ↦ rfl, fun k ↦ Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (stepChoice (seqState k)))))⟩
  have hstep0_seq := adaptCe_step0_lower_bound
    (isAdaptiveMTAStep_iff.mp ((isAdaptiveMTASeq_iff.mp hseq).2.2 0)).1
  have hMp1_gt : 2 * ((1 : ℝ) + 1) < M_p_seq 1 := by
    have hEq := (isAdaptiveMTAStep_iff.mp ((isAdaptiveMTASeq_iff.mp hseq).2.2 0)).2.2.1
    change M_p_seq 1 = max ((2 : ℝ) ^ ((j_seq 0 : ℤ) - 1) * 2) 2 at hEq
    rw [hEq]; exact hstep0_seq.2
  exact ⟨hsmooth, hsub, hmfcq, h0_feas, by norm_num, fun _ ↦ by norm_num,
    ⟨M_p_seq, M_q_seq, j_seq, x, u, Λ, rfl, hseq, hstep0_seq.1, hMp1_gt⟩,
    fun j x₁ u₁ Λ₁ ↦ adaptCe_step0_lower_bound⟩

end AdaptiveCounterexample

end Papers.arxiv_2402_15022
