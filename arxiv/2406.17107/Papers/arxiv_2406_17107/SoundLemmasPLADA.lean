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

public import Papers.arxiv_2406_17107.SoundLemmas

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sound PLADA Ergodic Primal Stationarity Rates (`arXiv:2406.17107`)

Formalization of the bounded-slack guarantee (`plada_u_norm_le`), the squared successive
iterate difference rate (`rmk_rate_iterates_plada`), the ergodic primal stationarity rate
(`lem_primal_convergence_plada` Part 1), and the auxiliary-multiplier ergodic stationarity rate
(`lem_rate_primal_stationarity_plada`) for PLADA (`alg:plada`) from
Moon–Kim–Chandra–Brinton–Hashemi (*Beyond Convexity: Proximal-Perturbed Lagrangian Methods
for Efficient Functional Constrained Optimization*, `arXiv:2406.17107`, 2025-10-28).

All omitted multiplier-boundedness hypotheses (`‖μ_k‖ ≤ B_μ`) and `k = 0` initialization
consistency assumptions (`x_0 ∈ dom(r)`, `u_0 ∈ ℝᵐ_+`, `λ_0 = optLambda`) are stated
explicitly.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section PLADARates

private lemma two_mul_inner_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  have h := norm_sub_sq_real a b
  linarith

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

private lemma exists_lower_bound_f_add_r {n m : ℕ} {P : FuncConstrainedProb n m} {Dx : ℝ}
    (hr : IsProperClosedConvex P.r) (hDx : HasBoundedDom P Dx)
    (hf : ∀ x ∈ effDom P.r, DifferentiableAt ℝ P.f x) :
    ∃ Lfr : ℝ, ∀ x ∈ effDom P.r, Lfr ≤ P.f x + (P.r x).toReal := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hDx' := hasBoundedDom_iff.mp hDx
  have hlsc : LowerSemicontinuousOn (fun x ↦ P.f x + (P.r x).toReal) (effDom P.r) := by
    intro x hx a ha
    set rx : ℝ := (P.r x).toReal
    set eps : ℝ := (P.f x + rx - a) / 2
    have heps : 0 < eps := by dsimp only [eps, rx]; linarith
    have hf_nhds : ∀ᶠ y in 𝓝 x, P.f x - eps < P.f y :=
      (hf x hx).continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith))
    have hlt_r : ((rx - eps : ℝ) : EReal) < P.r x := by
      have hx_coe : (rx : EReal) = P.r x :=
        EReal.coe_toReal (mem_effDom_iff.mp hx) (hr'.1.ne_bot x)
      rw [← hx_coe, EReal.coe_lt_coe_iff]
      linarith
    have hr_nhds : ∀ᶠ y in 𝓝 x, ((rx - eps : ℝ) : EReal) < P.r y :=
      hr'.2.1 x _ hlt_r
    have hmem : ∀ᶠ y in 𝓝[effDom P.r] x, y ∈ effDom P.r := self_mem_nhdsWithin
    filter_upwards [hf_nhds.filter_mono nhdsWithin_le_nhds,
      hr_nhds.filter_mono nhdsWithin_le_nhds, hmem] with y hfy hry hy
    set ry : ℝ := (P.r y).toReal
    have hy_coe : (ry : EReal) = P.r y :=
      EReal.coe_toReal (mem_effDom_iff.mp hy) (hr'.1.ne_bot y)
    rw [← hy_coe, EReal.coe_lt_coe_iff] at hry
    dsimp only [eps, rx, ry] at hfy hry
    linarith
  obtain ⟨xmin, _, hmin⟩ := hlsc.exists_isMinOn hDx'.1 hDx'.2.1
  exact ⟨P.f xmin + (P.r xmin).toReal, fun x hx ↦ hmin hx⟩

private lemma sum_inv_succ_sq_le (T : ℕ) :
    ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases T with
  | zero => simp
  | succ t =>
      have h : ∀ s : ℕ,
          ∑ k ∈ Finset.range (s + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
            2 - 1 / ((s : ℝ) + 1) := by
        intro s
        induction s with
        | zero => norm_num
        | succ s ih =>
            rw [Finset.sum_range_succ]
            have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
            have hs1 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
            have hstep : 1 / ((s : ℝ) + 1 + 1) ^ 2 ≤
                1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 1 + 1) := by
              have hle : ((s : ℝ) + 1) * ((s : ℝ) + 2) ≤ ((s : ℝ) + 2) ^ 2 := by
                nlinarith
              have heq : 1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 1 + 1) =
                  1 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
                field_simp [hs.ne', hs1.ne']
                ring
              rw [heq, show ((s : ℝ) + 1 + 1) ^ 2 = ((s : ℝ) + 2) ^ 2 by ring]
              exact one_div_le_one_div_of_le (by positivity) hle
            push_cast at ih ⊢
            linarith
      have h1 := h t
      have ht : 0 ≤ 1 / ((t : ℝ) + 1) := by positivity
      linarith

private lemma sum_pladaDelta_sq_le (kappa : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, (pladaDelta kappa k) ^ 2 ≤ 2 * kappa ^ 2 := by
  have hrew : ∑ k ∈ Finset.range T, (pladaDelta kappa k) ^ 2 =
      kappa ^ 2 * ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pladaDelta_def, div_pow]
    ring
  rw [hrew]
  nlinarith [sum_inv_succ_sq_le T, sq_nonneg kappa]

private lemma sum_inv_succ_le_log_succ (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) ≤
      (1 / Real.log 2 + 1) * Real.log ((T : ℝ) + 1) := by
  have hlog : ∀ s : ℕ, 1 ≤ s →
      ∑ k ∈ Finset.range s, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (s : ℝ) := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
        cases s with
        | zero => simp
        | succ s0 =>
            rw [Finset.sum_range_succ]
            have ihs := ih (by omega)
            set r : ℝ := (s0 : ℝ) + 1
            have hr : 0 < r := by positivity
            have hr1 : 0 < r + 1 := by positivity
            have hlog_ineq : Real.log (r / (r + 1)) ≤ r / (r + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hr hr1)
            rw [Real.log_div hr.ne' hr1.ne'] at hlog_ineq
            have hfrac : r / (r + 1) - 1 = -(1 / (r + 1)) := by
              field_simp [hr1.ne']; ring
            have hstep : 1 / (r + 1) ≤ Real.log (r + 1) - Real.log r := by linarith
            push_cast at ihs ⊢
            change ∑ k ∈ Finset.range (s0 + 1), (1 : ℝ) / ((k : ℝ) + 1) + 1 / (r + 1) ≤
              1 + Real.log (r + 1)
            change ∑ k ∈ Finset.range (s0 + 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log r at ihs
            linarith
  have hbase := hlog T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlog_mono : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log hTpos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log ((T : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hmul : 1 ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  nlinarith

private lemma telescope_decrease_rate {a L dhat : ℕ → ℝ} {Cp Lmin : ℝ} (hCp : 0 < Cp)
    (hdec : ∀ k, Cp * a k ≤ L k - L (k + 1) + dhat k)
    (hlow : ∀ T : ℕ, 1 ≤ T → Lmin ≤ L T) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, a k ≤ (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / Cp := by
  have hsum : Cp * ∑ k ∈ Finset.range T, a k ≤
      L 0 - L T + ∑ k ∈ Finset.range T, dhat k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range T, Cp * a k
        ≤ ∑ k ∈ Finset.range T, (L k - L (k + 1) + dhat k) :=
            Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (∑ k ∈ Finset.range T, (L k - L (k + 1))) + ∑ k ∈ Finset.range T, dhat k :=
            Finset.sum_add_distrib
      _ = L 0 - L T + ∑ k ∈ Finset.range T, dhat k := by
            rw [Finset.sum_range_sub' L T]
  have hL : L 0 - L T ≤ L 0 - Lmin := sub_le_sub_left (hlow T hT) _
  rw [le_div_iff₀ hCp, mul_comm]
  linarith

private lemma tendsto_const_add_log_succ_div (A1 A2 : ℝ) :
    Tendsto (fun T : ℕ ↦ A1 / (T : ℝ) + A2 * Real.log ((T : ℝ) + 1) / (T : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ A1 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun T : ℕ ↦ Real.log ((T : ℝ) + 1) / ((T : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun T : ℕ ↦ (1 : ℝ) + 1 / (T : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hTpos : (T : ℝ) ≠ 0 := by positivity
    field_simp [hTpos]
  have h2 : Tendsto (fun T : ℕ ↦ A2 * Real.log ((T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun T : ℕ ↦
        A2 * ((Real.log ((T : ℝ) + 1) / ((T : ℝ) + 1)) * (((T : ℝ) + 1) / (T : ℝ))))
        atTop (𝓝 (A2 * (0 * 1))) :=
      tendsto_const_nhds.mul (hlog.mul hrat)
    simp only [zero_mul, mul_zero] at hprod
    refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hTpos : (T : ℝ) ≠ 0 := by positivity
    have hT1pos : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hTpos, hT1pos]
  simpa using h1.add h2

/-- Under bounded auxiliary multipliers `‖μ_k‖ ≤ B_μ`, the PLADA slack iterates `u_k` remain
uniformly bounded (`arxiv.tex:252`). -/
theorem plada_u_norm_le {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg Dx Bmu : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu := by
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hDx' := hasBoundedDom_iff.mp hDx
  have hMg' := hasBoundedSubgradG_iff.mp hMg
  obtain ⟨xg, hxg, hxg_max⟩ := hDx'.2.1.exists_isMaxOn hDx'.1 hMg'.2.1.norm
  set Bg := ‖P.g xg‖
  have hBg_nonneg : 0 ≤ Bg := norm_nonneg _
  have hBmu_nonneg : 0 ≤ Bmu := le_trans (norm_nonneg _) (hBmu 0)
  set Bu := max ‖(wSeq 0).u‖ ((Bmu + rho * Bg) / rho)
  have hBu_nonneg : 0 ≤ Bu := le_trans (norm_nonneg _) (le_max_left _ _)
  have htr : hp.tau * rho < 1 := by
    have hlt : hp.tau < 1 / (3 * rho) := hp.tau_lt
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [mul_pos hp.tau_pos hrho]
  have h1tr : 0 ≤ 1 - hp.tau * rho := by linarith
  refine ⟨Bu, hBu_nonneg, fun k ↦ ?_⟩
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
      have hlamk := plada_traj_lam_eq htraj hlam0 k
      rw [optLambda_def] at hlamk
      have hxk := plada_traj_mem_effDom htraj hx0 k
      have hgk : ‖P.g (wSeq k).x‖ ≤ Bg := hxg_max hxk
      have hpos : ∀ v : EuclideanSpace ℝ (Fin m), ‖posPartVec v‖ ≤ ‖v‖ := fun v ↦ by
        have hsq : ‖posPartVec v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [norm_posPartVec_sq, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          rcases le_total 0 (v j) with hv | hv
          · rw [max_eq_right hv]
          · rw [max_eq_left hv]; simp [sq_nonneg]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      have hsplit : (wSeq k).u - hp.tau • (wSeq k).lam =
          (1 - hp.tau * rho) • (wSeq k).u - hp.tau • ((wSeq k).mu + rho • P.g (wSeq k).x) := by
        rw [hlamk]; dsimp only [rho]; module
      have hnorm : ‖(wSeq (k + 1)).u‖ ≤
          (1 - hp.tau * rho) * ‖(wSeq k).u‖ +
            hp.tau * (‖(wSeq k).mu‖ + rho * ‖P.g (wSeq k).x‖) := by
        rw [hstep.2.1, metricProj_nonnegOrthant_eq]
        refine (hpos _).trans ?_
        rw [hsplit]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1tr,
          Real.norm_of_nonneg hp.tau_pos.le]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp.tau_pos.le)
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hrho.le]
      have hmax : (Bmu + rho * Bg) / rho ≤ Bu := le_max_right _ _
      have htail : hp.tau * (Bmu + rho * Bg) ≤ (hp.tau * rho) * Bu := by
        calc hp.tau * (Bmu + rho * Bg) = (hp.tau * rho) * ((Bmu + rho * Bg) / rho) := by
              field_simp [hrho.ne']
          _ ≤ (hp.tau * rho) * Bu :=
              mul_le_mul_of_nonneg_left hmax (mul_nonneg hp.tau_pos.le hrho.le)
      have h1 : (1 - hp.tau * rho) * ‖(wSeq k).u‖ ≤ (1 - hp.tau * rho) * Bu :=
        mul_le_mul_of_nonneg_left ih h1tr
      have h2 : hp.tau * (‖(wSeq k).mu‖ + rho * ‖P.g (wSeq k).x‖) ≤
          hp.tau * (Bmu + rho * Bg) :=
        mul_le_mul_of_nonneg_left (add_le_add (hBmu k) (mul_le_mul_of_nonneg_left hgk hrho.le))
          hp.tau_pos.le
      calc ‖(wSeq (k + 1)).u‖ ≤ (1 - hp.tau * rho) * Bu + hp.tau * (Bmu + rho * Bg) := by
            linarith
        _ ≤ (1 - hp.tau * rho) * Bu + (hp.tau * rho) * Bu := by linarith
        _ = Bu := by ring

private lemma plada_ppl_lower_bound {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg Dx Bmu : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ Lmin : ℝ, ∀ T : ℕ, 1 ≤ T →
      Lmin ≤ (pplLagrangian P hp.alpha hp.beta (wSeq T).x (wSeq T).u
        (wSeq T).z (wSeq T).lam (wSeq T).mu).toReal := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hLf' := hasLipschitzGradF_iff.mp hLf
  obtain ⟨Lfr, hLfr⟩ := exists_lower_bound_f_add_r hr hDx hLf'.2.1
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hab : 1 + hp.alpha * hp.beta ≠ 0 := (add_pos one_pos (mul_pos halpha hp.beta_pos)).ne'
  refine ⟨Lfr - (1 / (2 * rho)) * Bmu ^ 2, fun T hT ↦ ?_⟩
  cases T with
  | zero => omega
  | succ t =>
      have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj t
      have hxT := plada_traj_mem_effDom htraj hx0 (t + 1)
      have hL_eq : (pplLagrangian P hp.alpha hp.beta (wSeq (t + 1)).x (wSeq (t + 1)).u
          (wSeq (t + 1)).z (wSeq (t + 1)).lam (wSeq (t + 1)).mu).toReal =
          reducedPplSmooth P hp.alpha hp.beta (wSeq (t + 1)).x (wSeq (t + 1)).u
            (wSeq (t + 1)).lam (wSeq (t + 1)).mu + (P.r (wSeq (t + 1)).x).toReal := by
        rw [pplLagrangian_def, hstep.2.2.2.2, pplSmooth_optZ_eq_reduced P halpha.ne' hab,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
            (mem_effDom_iff.mp hxT) (hr'.1.ne_bot _),
          EReal.toReal_coe]
      have hred_eq : reducedPplSmooth P hp.alpha hp.beta (wSeq (t + 1)).x (wSeq (t + 1)).u
          (wSeq (t + 1)).lam (wSeq (t + 1)).mu =
          P.f (wSeq (t + 1)).x + (1 / (2 * rho)) * ‖(wSeq (t + 1)).lam‖ ^ 2 -
            (1 / (2 * rho)) * ‖(wSeq (t + 1)).mu‖ ^ 2 := by
        rw [reducedPplSmooth_def]
        have hgu : P.g (wSeq (t + 1)).x + (wSeq (t + 1)).u =
            (1 / rho) • ((wSeq (t + 1)).lam - (wSeq (t + 1)).mu) := by
          rw [hstep.2.2.2.1, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hrho.ne',
            one_smul]
        rw [hgu, inner_smul_right]
        have hid := two_mul_inner_eq_norm_sq (wSeq (t + 1)).lam
          ((wSeq (t + 1)).lam - (wSeq (t + 1)).mu)
        have hsub : (wSeq (t + 1)).lam - ((wSeq (t + 1)).lam - (wSeq (t + 1)).mu) =
            (wSeq (t + 1)).mu := by abel
        rw [hsub] at hid
        have heq : ⟪(wSeq (t + 1)).lam, (wSeq (t + 1)).lam - (wSeq (t + 1)).mu⟫_ℝ =
            (1 / 2) * (‖(wSeq (t + 1)).lam‖ ^ 2 + ‖(wSeq (t + 1)).lam - (wSeq (t + 1)).mu‖ ^ 2 -
              ‖(wSeq (t + 1)).mu‖ ^ 2) := by linarith
        rw [heq]
        dsimp only [rho]
        field_simp [hrho.ne']
        ring
      have hmu_sq : ‖(wSeq (t + 1)).mu‖ ^ 2 ≤ Bmu ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hBmu (t + 1)) 2
      have hlam_sq : 0 ≤ (1 / (2 * rho)) * ‖(wSeq (t + 1)).lam‖ ^ 2 := by positivity
      have hfr : Lfr ≤ P.f (wSeq (t + 1)).x + (P.r (wSeq (t + 1)).x).toReal := hLfr _ hxT
      dsimp only [rho] at hred_eq
      rw [hL_eq, hred_eq]
      nlinarith [show 0 ≤ 1 / (2 * rho) by positivity]

private lemma plada_iterates_sum_rate {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Mg Dx Bmu : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ A1 A2 : ℝ, 0 ≤ A1 ∧ 0 ≤ A2 ∧
      ∀ T : ℕ, 1 ≤ T →
        ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          A1 + A2 * Real.log ((T : ℝ) + 1) := by
  set rho := rhoParam hp.alpha hp.beta
  set C1 := (1 / 2) * (1 / hp.eta - Lf - 3 * rho * Mg ^ 2)
  set C2 := (1 / 2) * (1 / hp.tau - 3 * rho)
  set Cp := min C1 C2
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have h0 := lem_one_iter_ppl hr hLf hMg htraj hx0 hu0 hlam0 0
  have hcp : 0 < Cp := lt_min h0.1 h0.2.1
  let L : ℕ → ℝ := fun k ↦ (pplLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u
    (wSeq k).z (wSeq k).lam (wSeq k).mu).toReal
  let dhat : ℕ → ℝ := fun k ↦
    (pladaDelta hp.kappa k) ^ 2 / (2 * rho) + (pladaDelta hp.kappa k) / rho
  have hdec : ∀ k, Cp * (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
      ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤ L k - L (k + 1) + dhat k := fun k ↦ by
    have hk := lem_one_iter_ppl hr hLf hMg htraj hx0 hu0 hlam0 k
    have hle1 : Cp * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 ≤
        C1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : Cp * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 ≤
        C2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    dsimp only at hk
    dsimp only [L, dhat, rho, C1, C2] at hle1 hle2 ⊢
    linarith [hk.2.2]
  obtain ⟨Lmin, hlow⟩ := plada_ppl_lower_bound hr hLf hDx htraj hx0 hBmu
  set A1 := max 0 ((L 0 - Lmin + hp.kappa ^ 2 / rho) / Cp)
  set A2 := (hp.kappa * (1 / Real.log 2 + 1)) / (rho * Cp)
  have hA1 : 0 ≤ A1 := le_max_left _ _
  have hA2 : 0 ≤ A2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpos : 0 ≤ 1 / Real.log 2 + 1 := by positivity
    exact div_nonneg (mul_nonneg hp.kappa_pos.le hpos) (mul_nonneg hrho.le hcp.le)
  refine ⟨A1, A2, hA1, hA2, fun T hT ↦ ?_⟩
  have htel := telescope_decrease_rate hcp hdec hlow hT
  have hsum_sq : ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2 ≤ 2 * hp.kappa ^ 2 :=
    sum_pladaDelta_sq_le hp.kappa T
  have hsum_lin : ∑ k ∈ Finset.range T, pladaDelta hp.kappa k ≤
      hp.kappa * (1 / Real.log 2 + 1) * Real.log ((T : ℝ) + 1) := by
    have hrew : ∑ k ∈ Finset.range T, pladaDelta hp.kappa k =
        hp.kappa * ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pladaDelta_def]
      ring
    rw [hrew, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_log_succ T hT) hp.kappa_pos.le
  have hdhat_sum : ∑ k ∈ Finset.range T, dhat k ≤
      hp.kappa ^ 2 / rho +
        (hp.kappa * (1 / Real.log 2 + 1) / rho) * Real.log ((T : ℝ) + 1) := by
    have hsplit : ∑ k ∈ Finset.range T, dhat k =
        (1 / (2 * rho)) * ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2 +
          (1 / rho) * ∑ k ∈ Finset.range T, pladaDelta hp.kappa k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [dhat]; ring
    rw [hsplit]
    have h1 : (1 / (2 * rho)) * ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2 ≤
        hp.kappa ^ 2 / rho := by
      calc (1 / (2 * rho)) * ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2
          ≤ (1 / (2 * rho)) * (2 * hp.kappa ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = hp.kappa ^ 2 / rho := by field_simp [hrho.ne']
    have h2 : (1 / rho) * ∑ k ∈ Finset.range T, pladaDelta hp.kappa k ≤
        (hp.kappa * (1 / Real.log 2 + 1) / rho) * Real.log ((T : ℝ) + 1) := by
      calc (1 / rho) * ∑ k ∈ Finset.range T, pladaDelta hp.kappa k
          ≤ (1 / rho) * (hp.kappa * (1 / Real.log 2 + 1) * Real.log ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsum_lin (by positivity)
        _ = (hp.kappa * (1 / Real.log 2 + 1) / rho) * Real.log ((T : ℝ) + 1) := by ring
    linarith
  have hnum : (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / Cp ≤
      (L 0 - Lmin + hp.kappa ^ 2 / rho) / Cp + A2 * Real.log ((T : ℝ) + 1) := by
    have hdiv : (L 0 - Lmin + (hp.kappa ^ 2 / rho +
        (hp.kappa * (1 / Real.log 2 + 1) / rho) * Real.log ((T : ℝ) + 1))) / Cp =
        (L 0 - Lmin + hp.kappa ^ 2 / rho) / Cp + A2 * Real.log ((T : ℝ) + 1) := by
      dsimp only [A2]
      field_simp [hcp.ne', hrho.ne']
      ring
    calc (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / Cp
        ≤ (L 0 - Lmin + (hp.kappa ^ 2 / rho +
            (hp.kappa * (1 / Real.log 2 + 1) / rho) * Real.log ((T : ℝ) + 1))) / Cp :=
            div_le_div_of_nonneg_right (by linarith) hcp.le
      _ = (L 0 - Lmin + hp.kappa ^ 2 / rho) / Cp + A2 * Real.log ((T : ℝ) + 1) := hdiv
  have hA1_ge : (L 0 - Lmin + hp.kappa ^ 2 / rho) / Cp ≤ A1 := le_max_right _ _
  linarith

/-- Squared successive-difference ergodic rate for PLADA (`rmk_rate_iterates_plada`,
`arxiv.tex:315-320`), adding the omitted boundedness hypothesis `∀ k, ‖μ_k‖ ≤ B_μ`. -/
theorem rmk_rate_iterates_plada {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Mg Dx Bmu : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2))
        atTop (𝓝 0) := by
  obtain ⟨A1, A2, hA1, hA2, hsum⟩ :=
    plada_iterates_sum_rate hr hLf hDx hMg htraj hx0 hu0 hlam0 hBmu
  refine ⟨A1, A2, hA1, hA2, fun T hT ↦ ?_, ?_⟩
  · have hTpos : (0 : ℝ) < T := by positivity
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2)
        ≤ (1 / (T : ℝ)) * (A1 + A2 * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hsum T hT) (by positivity)
      _ = A1 / (T : ℝ) + A2 * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_add_log_succ_div A1 A2)
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2)
        ≤ (1 / (T : ℝ)) * (A1 + A2 * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hsum T hT) (by positivity)
      _ = A1 / (T : ℝ) + A2 * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring

/-- Along a PLADA trajectory, `∇_z ℓ_{αβ}(w_{k+1}) = 0` (`arxiv.tex:950`). -/
theorem pplSmooth_hasGradientAt_z_zero {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Mg : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (k : ℕ) :
    HasGradientAt
      (fun z ↦ pplSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u z
        (wSeq (k + 1)).lam (wSeq (k + 1)).mu)
      0 (wSeq (k + 1)).z := by
  set wk1 := wSeq (k + 1)
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have hz : wk1.z = optZ hp.alpha wk1.lam wk1.mu := hstep.2.2.2.2
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hlin1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪wk1.lam, P.g wk1.x + wk1.u - z⟫_ℝ)
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) wk1.lam)) wk1.z := by
    have h1 := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      wk1.lam).hasFDerivAt (x := wk1.z)).const_sub (⟪wk1.lam, P.g wk1.x + wk1.u⟫_ℝ)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_sub_right, InnerProductSpace.toDual_apply_apply]
  have hlin2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪wk1.mu, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) wk1.mu) wk1.z :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) wk1.mu).hasFDerivAt
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (hp.alpha / 2) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (hp.alpha • wk1.z)) wk1.z := by
    have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) wk1.z :=
      hasFDerivAt_id (𝕜 := ℝ) wk1.z
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) ((2 : ℝ) • wk1.z)) wk1.z := by
      refine ((HasFDerivAt.inner ℝ hid hid).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        real_inner_smul_right, real_inner_comm]
      ring
    convert hsq.const_mul (hp.alpha / 2) using 1
    rw [← map_smul, smul_smul]; congr 2; ring
  have htot : HasFDerivAt
      (fun z ↦ pplSmooth P hp.alpha hp.beta wk1.x wk1.u z wk1.lam wk1.mu)
      (((0 + (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) wk1.lam))) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) wk1.mu) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (hp.alpha • wk1.z) - 0) wk1.z := by
    refine (((((hasFDerivAt_const (P.f wk1.x) wk1.z).add hlin1).add hlin2).add hquad).sub
      (hasFDerivAt_const ((hp.beta / 2) * ‖wk1.lam - wk1.mu‖ ^ 2) wk1.z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [pplSmooth_def, Pi.add_apply, Pi.sub_apply]
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  refine htot.congr_fderiv ?_
  ext v
  simp only [zero_apply, add_apply, neg_apply, InnerProductSpace.toDual_apply_apply,
    zero_add, sub_zero]
  have hcancel : hp.alpha • wk1.z - wk1.lam + wk1.mu = 0 := by
    rw [hz, optZ_def, smul_smul, one_div, mul_inv_cancel₀ halpha.ne', one_smul]
    abel
  calc -⟪wk1.lam, v⟫_ℝ + ⟪wk1.mu, v⟫_ℝ + ⟪hp.alpha • wk1.z, v⟫_ℝ
      = ⟪hp.alpha • wk1.z - wk1.lam + wk1.mu, v⟫_ℝ := by
          rw [inner_add_left, inner_sub_left]; ring
    _ = ⟪(0 : EuclideanSpace ℝ (Fin m)), v⟫_ℝ := by rw [hcancel]
    _ = 0 := inner_zero_left v

/-- Ergodic primal stationarity convergence for nonsmooth PLADA (`lem_primal_convergence_plada`
Part 1, `arxiv.tex:302-308`, `1025-1063`), without any `C¹` smoothness hypothesis on `P.g`,
adding the omitted boundedness hypothesis `∀ k, ‖μ_k‖ ≤ B_μ`. -/
theorem lem_primal_convergence_plada_part1 {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Mg Dx Bmu : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ zetaX : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (zetaX k) ∈
          VariationalAnalysis.limitingSubdiff
            (fun x ↦ pplLagrangian P hp.alpha hp.beta x (wSeq (k + 1)).u
              (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu)
            (wSeq (k + 1)).x) ∧
      ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        (∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
            C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
        Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2))
          atTop (𝓝 0) := by
  set rho := rhoParam hp.alpha hp.beta
  set d1 := max (Lf + 1 / hp.eta + rho * (Mg ^ 2 + Mg)) (rho * (Mg + 1) + 1 / hp.tau)
  have hMg_pos : 0 < Mg := (hasBoundedSubgradG_iff.mp hMg).1
  obtain ⟨A1, A2, hA1, hA2, hsum⟩ :=
    plada_iterates_sum_rate hr hLf hDx hMg htraj hx0 hu0 hlam0 hBmu
  have hsub_all : ∀ k : ℕ, ∃ zetaX_k : EuclideanSpace ℝ (Fin n),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) zetaX_k ∈
        VariationalAnalysis.limitingSubdiff
          (fun x ↦ pplLagrangian P hp.alpha hp.beta x (wSeq (k + 1)).u
            (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu)
          (wSeq (k + 1)).x ∧
      Real.sqrt (‖zetaX_k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
        d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
          (Mg + 1) * pladaDelta hp.kappa k := fun k ↦
    (lem_upper_bound_primal_gradient_plada hr hLf hDx hMg htraj hx0 hlam0 k).2
  choose zetaX hzeta_mem hzeta_bd using hsub_all
  refine ⟨zetaX, hzeta_mem, ?_⟩
  have hstep_sq : ∀ k : ℕ,
      ‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2 ≤
      3 * d1 ^ 2 *
        (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
        3 * (Mg + 1) ^ 2 * (pladaDelta hp.kappa k) ^ 2 := fun k ↦ by
    have hbd := hzeta_bd k
    have hres_sq : ‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2 ≤
        (d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
          (Mg + 1) * pladaDelta hp.kappa k) ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity :
        0 ≤ ‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2)
      have hsq2 : (Real.sqrt (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2)) ^ 2 ≤
          (d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
            (Mg + 1) * pladaDelta hp.kappa k) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
      linarith
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
      fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h3' := h3 (d1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖)
      (d1 * ‖(wSeq (k + 1)).u - (wSeq k).u‖) ((Mg + 1) * pladaDelta hp.kappa k)
    have hrew : d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
        (Mg + 1) * pladaDelta hp.kappa k =
        d1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ + d1 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ +
          (Mg + 1) * pladaDelta hp.kappa k := by ring
    rw [mul_pow, mul_pow, mul_pow] at h3'
    rw [hrew] at hres_sq
    linarith
  set C1' := 3 * d1 ^ 2 * A1 + 6 * (Mg + 1) ^ 2 * hp.kappa ^ 2
  set C2' := 3 * d1 ^ 2 * A2
  have hC1' : 0 ≤ C1' := by positivity
  have hC2' : 0 ≤ C2' := by positivity
  have hbound : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
      C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := fun T hT ↦ by
    have hsum_d : ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2 ≤ 2 * hp.kappa ^ 2 :=
      sum_pladaDelta_sq_le hp.kappa T
    have htot : ∑ k ∈ Finset.range T,
        (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
        C1' + C2' * Real.log ((T : ℝ) + 1) := by
      calc ∑ k ∈ Finset.range T,
            (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2)
          ≤ ∑ k ∈ Finset.range T, (3 * d1 ^ 2 *
              (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
              3 * (Mg + 1) ^ 2 * (pladaDelta hp.kappa k) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ hstep_sq k
        _ = 3 * d1 ^ 2 * ∑ k ∈ Finset.range T,
              (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
              3 * (Mg + 1) ^ 2 * ∑ k ∈ Finset.range T, (pladaDelta hp.kappa k) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 3 * d1 ^ 2 * (A1 + A2 * Real.log ((T : ℝ) + 1)) +
              3 * (Mg + 1) ^ 2 * (2 * hp.kappa ^ 2) := by
            gcongr
            exact hsum T hT
        _ = C1' + C2' * Real.log ((T : ℝ) + 1) := by dsimp only [C1', C2']; ring
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2)
        ≤ (1 / (T : ℝ)) * (C1' + C2' * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
      _ = C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring
  refine ⟨C1', C2', hC1', hC2', hbound, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_log_succ_div C1' C2')
    (Filter.Eventually.of_forall fun T ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)

/-- Ergodic primal stationarity rate and vanishing multiplier-average gap for nonsmooth PLADA
(`lem_rate_primal_stationarity_plada`, `arxiv.tex:357-363`, `1118-1138`), without any `C¹`
smoothness hypothesis on `P.g`, adding the omitted boundedness hypothesis `∀ k, ‖μ_k‖ ≤ B_μ`.
The limiting-subdifferential inclusion `zetaX k ∈ ∂_x ℒ_{αβ}(w_{k+1})` and `Õ(1/T)` rate
follow from `lem_primal_convergence_plada_part1`, while the averaged multiplier gap satisfies
`‖bar_ν_T - bar_λ_T‖ ≤ (2 B_u) / (τ T) = O(1/T)` (`arxiv.tex:1135-1137`). -/
theorem lem_rate_primal_stationarity_plada_bound {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Mg Dx Bmu : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    (∀ k : ℕ, pladaNu hp.tau wSeq k ∈ nonnegOrthant m) ∧
    (∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ T : ℕ, 1 ≤ T →
      ‖(1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (pladaNu hp.tau wSeq k - (wSeq k).lam)‖ ≤
        (2 * Bu) / (hp.tau * (T : ℝ))) ∧
    ∃ zetaX : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (zetaX k) ∈
          VariationalAnalysis.limitingSubdiff
            (fun x ↦ pplLagrangian P hp.alpha hp.beta x (wSeq (k + 1)).u
              (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu)
            (wSeq (k + 1)).x) ∧
      ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        (∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
            C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
        Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖zetaX k‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2))
          atTop (𝓝 0) := by
  obtain ⟨Bu, hBu_nn, hBu⟩ := plada_u_norm_le hDx hMg htraj hx0 hlam0 hBmu
  have havg : ∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ T : ℕ, 1 ≤ T →
      ‖(1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (pladaNu hp.tau wSeq k - (wSeq k).lam)‖ ≤
        (2 * Bu) / (hp.tau * (T : ℝ)) := by
    refine ⟨Bu, hBu_nn, fun T hT ↦ ?_⟩
    have htau := hp.tau_pos
    rw [pladaNu_avg_sub_lam_avg_eq hp.tau wSeq T, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr (mul_nonneg htau.le (Nat.cast_nonneg T)))]
    have htri : ‖(wSeq T).u - (wSeq 0).u‖ ≤ ‖(wSeq T).u‖ + ‖(wSeq 0).u‖ := norm_sub_le _ _
    have hle : ‖(wSeq T).u - (wSeq 0).u‖ ≤ 2 * Bu := by linarith [hBu T, hBu 0]
    calc (1 / (hp.tau * (T : ℝ))) * ‖(wSeq T).u - (wSeq 0).u‖
        ≤ (1 / (hp.tau * (T : ℝ))) * (2 * Bu) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * Bu) / (hp.tau * (T : ℝ)) := by ring
  exact ⟨pladaNu_mem_nonnegOrthant htraj, havg,
    lem_primal_convergence_plada_part1 hr hLf hDx hMg htraj hx0 hu0 hlam0 hBmu⟩

end PLADARates

end Papers.arxiv_2406_17107
