module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.NeuralOperatorApprox

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Unrepaired Lyapunov Counterexample under $C^0$-Only Kernel Pair Approximation

Closed-loop counterexample showing that `\label{eq:khat_property}` (`\label{theorem:NO_k}`,
Section 3, lines 397–405) alone — uncoupled $C^0$ DeepONets $(D_K, D_{K_1})$ without branch
Fréchet derivative control — does not imply `\label{eq-bound-Vdot}` (`\label{lemma:V_bound}`,
Section 5, lines 608–633) in `arXiv:2401.07862v1`. Adding $(\varepsilon / 4)\tanh(A
\hat{\beta}(0, t))$ to $\hat{\mathcal{K}}$ preserves `\label{eq:khat_property}` yet yields
$\dot{V}(0) > 0$, exhibiting the error in `\label{eq:kt_weak_bound}` (line 665). See
`Papers.arxiv_2401_07862.C1KernelDeepONet` for the strengthened $C^1$ repair.

## Main declarations

- `Papers.arxiv_2401_07862.not_lyapunov_vdot_bound_of_theorem_NO_k_only`

## Source correspondence

- `\label{lemma:V_bound}`, `\label{eq-bound-Vdot}` (Section 5, lines 608–633) and
  `\label{theorem:NO_k}` / `\label{eq:khat_property}` (Section 3, lines 397–405):
  `not_lyapunov_vdot_bound_of_theorem_NO_k_only`.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral BoundedContinuousFunction
open scoped NNReal

section UnrepairedLyapunovCounterexample

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  fun_prop

private lemma abs_halfLineConv_le_mul_of_bdd {f g : ℝ → ℝ} {Cf Cg : ℝ} (hCf : 0 ≤ Cf)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf) (hg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |halfLineConv f g x| ≤ Cf * Cg := by
  have hCg : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rw [halfLineConv_eq_intervalIntegral f g hx.1, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun y ↦ f y * g (x - y)) (C := Cf * Cg) fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf y ⟨hy.1.le, hy.2.trans hx.2⟩)
        (hg (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩) (abs_nonneg _) hCf
  rw [sub_zero, abs_of_nonneg hx.1] at h1
  exact h1.trans (mul_le_of_le_one_right (mul_nonneg hCf hCg) hx.2)

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_abs (Real.sinh x), Real.cosh_pos x]

private lemma halfLineConv_const_left (κ : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineConv (fun _ ↦ κ) f x = κ * ∫ y in (0 : ℝ)..x, f y := by
  rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral f (fun _ ↦ κ) hx]
  simp_rw [mul_comm _ κ]; exact intervalIntegral.integral_const_mul κ _

private noncomputable def counterexampleDK (ε A : ℝ) : DeepOperator.DeepONet 1 1 1 1 :=
  DeepOperator.DeepONet.ofSingleHiddenLayer
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ A) (fun _ : Fin 1 ↦ 0)
    (Matrix.of fun (_ : Fin (1 * 1)) (_ : Fin 1) ↦ ε / 4)
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 0) (fun _ : Fin 1 ↦ 1)
    (Matrix.of fun (_ : Fin (1 * 1)) (_ : Fin 1) ↦ 1)

private lemma counterexampleDK_evalScalar (ε A : ℝ) (v : Fin 1 → ℝ) (x : ℝ) :
    (counterexampleDK ε A).evalScalar Real.tanh v (toEuclid1 x) =
      (ε / 4) * Real.tanh 1 * Real.tanh (A * v 0) := by
  simp [counterexampleDK, DeepOperator.DeepONet.evalScalar_eq_eval_zero,
    DeepOperator.DeepONet.eval_apply, DeepOperator.DeepONet.ofSingleHiddenLayer_branchEval_apply,
    DeepOperator.DeepONet.ofSingleHiddenLayer_trunkEval_apply, Matrix.mulVec, dotProduct]
  ring

private noncomputable def counterexampleDK1 : DeepOperator.DeepONet (1 * 2) 1 1 0 :=
  DeepOperator.DeepONet.ofSingleHiddenLayer (0 : Matrix (Fin 0) (Fin (1 * 2)) ℝ) 0 0
    (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 0

private def ceBigPsi (x : ℝ) : ℝ := x * (1 - x) ^ 3
private def cePsi (x : ℝ) : ℝ := (1 - x) ^ 2 * (1 - 4 * x)
private def cePsiDeriv (x : ℝ) : ℝ := -6 + 18 * x - 12 * x ^ 2
private def ceBeta (x : ℝ) : ℝ := 5 - 12 * x + 3 * x ^ 2 + 4 * x ^ 3

private lemma continuous_ceBigPsi : Continuous ceBigPsi := by unfold ceBigPsi; fun_prop
private lemma continuous_cePsi : Continuous cePsi := by unfold cePsi; fun_prop
private lemma continuous_ceBeta : Continuous ceBeta := by unfold ceBeta; fun_prop

private lemma hasDerivAt_ceBigPsi (x : ℝ) : HasDerivAt ceBigPsi (cePsi x) x :=
  ((hasDerivAt_id x).mul (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 3)).congr_deriv
    (by dsimp [cePsi]; ring)

private lemma hasDerivAt_cePsi (x : ℝ) : HasDerivAt cePsi (cePsiDeriv x) x :=
  ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2).mul
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 4))).congr_deriv
    (by dsimp [cePsiDeriv]; ring)

private lemma integral_cePsi (x : ℝ) : ∫ y in (0 : ℝ)..x, cePsi y = ceBigPsi x := by
  simpa [ceBigPsi] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_ceBigPsi y) (continuous_cePsi.intervalIntegrable 0 x)

private lemma integral_ceBeta (x : ℝ) :
    ∫ y in (0 : ℝ)..x, ceBeta y = 1 - cePsi x - ceBigPsi x := by
  have hd : ∀ y, HasDerivAt (fun z ↦ -ceBigPsi z - cePsi z) (ceBeta y) y := fun y ↦
    ((hasDerivAt_ceBigPsi y).neg.sub (hasDerivAt_cePsi y)).congr_deriv
      (by dsimp [ceBeta, cePsi, cePsiDeriv]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    (continuous_ceBeta.intervalIntegrable 0 x)]
  dsimp [ceBigPsi, cePsi]; ring

private lemma ceProfile_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |ceBigPsi x| ≤ 1 ∧ |cePsi x| ≤ 3 ∧ |ceBeta x| ≤ 7 := by
  have hx0 := hx.1; have hx1 := hx.2; have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  refine ⟨?_, ?_, ?_⟩
  · rw [ceBigPsi, abs_of_nonneg (mul_nonneg hx0 (pow_nonneg h1x 3))]
    exact (mul_le_mul hx1 (pow_le_one₀ h1x (by linarith)) (pow_nonneg h1x 3) zero_le_one).trans_eq
      (one_mul 1)
  · rw [cePsi, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ h1x (by linarith)
    have hlin : |1 - 4 * x| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - 4 * x)]
  · rw [ceBeta]
    have hcube1 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    have hcube2 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg x]⟩

private lemma ceBeta_lip {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |ceBeta x - ceBeta y| ≤ 12 * |x - y| := by
  have hfac : ceBeta x - ceBeta y =
      (x - y) * (-12 + 3 * (x + y) + 4 * (x ^ 2 + x * y + y ^ 2)) := by dsimp [ceBeta]; ring
  have hbd : |-12 + 3 * (x + y) + 4 * (x ^ 2 + x * y + y ^ 2)| ≤ 12 :=
    abs_le.mpr ⟨by nlinarith [hx.1, hy.1, sq_nonneg x, sq_nonneg y],
      by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  rw [hfac, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma ceQ2_pos : 0 < ∫ x in (0 : ℝ)..1, Real.exp x * (ceBigPsi x) ^ 2 := by
  refine intervalIntegral.integral_pos zero_lt_one
    (Real.continuous_exp.mul (continuous_ceBigPsi.pow 2)).continuousOn
    (fun x _ ↦ mul_nonneg (Real.exp_pos x).le (sq_nonneg _))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show ceBigPsi (1 / 2) = 1 / 16 by dsimp [ceBigPsi]; norm_num]; positivity

private lemma integral_cePsi_mul_ceBigPsi :
    ∫ x in (0 : ℝ)..1, Real.exp x * (cePsi x * ceBigPsi x) =
      -(1 / 2) * ∫ x in (0 : ℝ)..1, Real.exp x * (ceBigPsi x) ^ 2 := by
  have hd : ∀ x, HasDerivAt (fun z ↦ (1 / 2) * Real.exp z * (ceBigPsi z) ^ 2)
      ((1 / 2) * (Real.exp x * (ceBigPsi x) ^ 2) + Real.exp x * (cePsi x * ceBigPsi x)) x :=
    fun x ↦ (((Real.hasDerivAt_exp x).const_mul (1 / 2)).mul
      ((hasDerivAt_ceBigPsi x).pow 2)).congr_deriv (by simp; ring)
  have hc1 : Continuous fun y ↦ Real.exp y * (ceBigPsi y) ^ 2 :=
    Real.continuous_exp.mul (continuous_ceBigPsi.pow 2)
  have hc2 : Continuous fun y ↦ Real.exp y * (cePsi y * ceBigPsi y) :=
    Real.continuous_exp.mul (continuous_cePsi.mul continuous_ceBigPsi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (((hc1.const_mul (1 / 2)).add hc2).intervalIntegrable 0 1)
  have hG01 : (1 / 2 : ℝ) * Real.exp 1 * (ceBigPsi 1) ^ 2 -
      (1 / 2) * Real.exp 0 * (ceBigPsi 0) ^ 2 = 0 := by dsimp [ceBigPsi]; ring
  rw [hG01, intervalIntegral.integral_add ((hc1.const_mul (1 / 2)).intervalIntegrable 0 1)
    (hc2.intervalIntegrable 0 1), intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma integral_exp_neg2_mul_le {C : ℝ} (hC : 0 ≤ C) {T : ℝ} (_hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, C * Real.exp (-2 * s) ≤ C := by
  have hd : ∀ s, HasDerivAt (fun z ↦ -(C / 2) * Real.exp (-2 * z)) (C * Real.exp (-2 * s)) s :=
    fun s ↦ ((((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).const_mul (-(C / 2))).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s ↦ C * Real.exp (-2 * s)).intervalIntegrable 0 T)]
  have := Real.exp_pos (-2 * T); rw [mul_zero, Real.exp_zero]; nlinarith

private lemma exists_global_integral_ode {F : ℝ → ℝ → ℝ} {C_F L_F : ℝ}
    (hCF : 0 ≤ C_F) (hLF : 0 < L_F) (hF_cont : Continuous (Function.uncurry F))
    (hF_bdd : ∀ s b, |F s b| ≤ C_F * Real.exp (-2 * max s 0))
    (hF_lip : ∀ s ≥ 0, ∀ b₁ b₂, |F s b₁ - F s b₂| ≤ L_F * Real.exp (-2 * s) * |b₁ - b₂|) :
    ∃ b₀ : ℝ → ℝ, Continuous b₀ ∧ b₀ 0 = 0 ∧
      ∀ t ≥ 0, b₀ t = (∫ s in (0 : ℝ)..t, F s (b₀ s)) ∧ HasDerivAt b₀ (F t (b₀ t)) t := by
  let wPos : ℝ → ℝ := fun s ↦ Real.exp (L_F * (1 - Real.exp (-2 * max s 0)))
  let wNeg : ℝ → ℝ := fun s ↦ Real.exp (-L_F * (1 - Real.exp (-2 * max s 0)))
  have hwPos_cont : Continuous wPos := by unfold wPos; fun_prop
  have hwNeg_cont : Continuous wNeg := by unfold wNeg; fun_prop
  have hwNeg_le : ∀ t, wNeg t ≤ 1 := fun t ↦ Real.exp_le_one_iff.mpr <| by
    have : Real.exp (-2 * max t 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])
    nlinarith
  let Φ : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun g ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun t ↦ wNeg t * ∫ s in (0 : ℝ)..max t 0, F s (wPos s * g s), by
        have hfg : Continuous fun s ↦ F s (wPos s * g s) :=
          hF_cont.comp (continuous_id.prodMk (hwPos_cont.mul g.continuous))
        exact hwNeg_cont.mul ((continuous_iff_continuousAt.mpr fun u ↦
          (hasDerivAt_integral_of_continuous hfg u).continuousAt).comp
            (continuous_id.max continuous_const))⟩
      (2 * C_F) (fun t₁ t₂ ↦ by
        have hb : ∀ t, |wNeg t * ∫ s in (0 : ℝ)..max t 0, F s (wPos s * g s)| ≤ C_F := fun t ↦ by
          have hT : 0 ≤ max t 0 := le_max_right t 0
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
          have h1 := (intervalIntegral.norm_integral_le_of_norm_le hT
            (Filter.Eventually.of_forall fun s hs ↦ by
              rw [Real.norm_eq_abs]; simpa [max_eq_left hs.1.le] using hF_bdd s (wPos s * g s))
            ((by fun_prop : Continuous fun s ↦
              C_F * Real.exp (-2 * s)).intervalIntegrable 0 (max t 0))).trans
              (integral_exp_neg2_mul_le hCF hT)
          exact (mul_le_mul (hwNeg_le t) h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul C_F)
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (hb t₁) (hb t₂)).trans_eq (by ring)))
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := ⟨by norm_num, fun g₁ g₂ ↦ by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ENNReal.toReal_ofReal dist_nonneg]
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
    let T := max t 0; have hT : 0 ≤ T := le_max_right t 0
    change |wNeg t * (∫ s in (0 : ℝ)..T, F s (wPos s * g₁ s)) -
      wNeg t * (∫ s in (0 : ℝ)..T, F s (wPos s * g₂ s))| ≤ (1 / 2) * dist g₁ g₂
    have hfg1 : Continuous fun s ↦ F s (wPos s * g₁ s) :=
      hF_cont.comp (continuous_id.prodMk (hwPos_cont.mul g₁.continuous))
    have hfg2 : Continuous fun s ↦ F s (wPos s * g₂ s) :=
      hF_cont.comp (continuous_id.prodMk (hwPos_cont.mul g₂.continuous))
    rw [← mul_sub, ← intervalIntegral.integral_sub (hfg1.intervalIntegrable 0 T)
      (hfg2.intervalIntegrable 0 T), abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
    let B_int : ℝ → ℝ := fun s ↦
      L_F * Real.exp (-2 * s) * Real.exp (L_F * (1 - Real.exp (-2 * s))) * dist g₁ g₂
    have hB_cont : Continuous B_int := by dsimp [B_int]; fun_prop
    have hint_le : ‖∫ s in (0 : ℝ)..T, (F s (wPos s * g₁ s) - F s (wPos s * g₂ s))‖ ≤
        ∫ s in (0 : ℝ)..T, B_int s :=
      intervalIntegral.norm_integral_le_of_norm_le hT (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hwp : |wPos s * g₁ s - wPos s * g₂ s| ≤
            Real.exp (L_F * (1 - Real.exp (-2 * s))) * dist g₁ g₂ := by
          dsimp [wPos]; rw [max_eq_left hs.1.le, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (Real.dist_eq (g₁ s) (g₂ s) ▸ BoundedContinuousFunction.dist_coe_le_dist s)
            (Real.exp_pos _).le
        exact (hF_lip s hs.1.le _ _).trans ((mul_le_mul_of_nonneg_left hwp (by positivity)).trans_eq
          (by dsimp [B_int]; ring))) (hB_cont.intervalIntegrable 0 T)
    have hdB : ∀ s, HasDerivAt
        (fun z ↦ (1 / 2) * Real.exp (L_F * (1 - Real.exp (-2 * z))) * dist g₁ g₂)
        (B_int s) s := fun s ↦ by
      have h1 : HasDerivAt (fun z ↦ Real.exp (-2 * z)) (-2 * Real.exp (-2 * s)) s :=
        ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp.congr_deriv (by simp; ring)
      have h2 : HasDerivAt (fun z ↦ L_F * (1 - Real.exp (-2 * z)))
          (2 * L_F * Real.exp (-2 * s)) s :=
        ((h1.const_sub 1).const_mul L_F).congr_deriv (by ring)
      exact (((h2.exp.const_mul (1 / 2)).mul_const (dist g₁ g₂)).congr_deriv
        (by dsimp [B_int]; ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdB s)
      (hB_cont.intervalIntegrable 0 T)] at hint_le
    have hexp_mul : wNeg t * Real.exp (L_F * (1 - Real.exp (-2 * T))) = 1 := by
      dsimp [wNeg, T]; rw [← Real.exp_add]; simp
    have hprod := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _ : 0 < wNeg t).le
    rw [mul_zero, Real.exp_zero, sub_self, mul_zero, Real.exp_zero] at hprod
    have hrew : wNeg t * ((1 / 2) * Real.exp (L_F * (1 - Real.exp (-2 * T))) * dist g₁ g₂ -
        (1 / 2) * 1 * dist g₁ g₂) = (1 / 2) * (1 - wNeg t) * dist g₁ g₂ := by
      linear_combination (1 / 2) * dist g₁ g₂ * hexp_mul
    rw [hrew] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_pos (-L_F * (1 - Real.exp (-2 * T)))]) dist_nonneg)⟩
  let gStar := ContractingWith.fixedPoint Φ hΦ
  have hfp : Φ gStar = gStar := ContractingWith.fixedPoint_isFixedPt hΦ
  have hfg : Continuous fun s ↦ F s (wPos s * gStar s) :=
    hF_cont.comp (continuous_id.prodMk (hwPos_cont.mul gStar.continuous))
  let b₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F s (wPos s * gStar s)
  have hb₀_eq : ∀ s ≥ 0, wPos s * gStar s = b₀ s := fun s hs ↦ by
    have h1 := congrArg (fun f : ℝ →ᵇ ℝ ↦ f s) hfp.symm
    change wPos s * gStar s = ∫ u in (0 : ℝ)..s, F u (wPos u * gStar u)
    rw [h1]; change wPos s * (wNeg s * ∫ u in (0 : ℝ)..max s 0, F u (wPos u * gStar u)) = _
    have hmul : wPos s * wNeg s = 1 := by dsimp [wPos, wNeg]; rw [← Real.exp_add]; simp
    rw [← mul_assoc, hmul, one_mul, max_eq_left hs]
  refine ⟨b₀, continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_integral_of_continuous hfg u).continuousAt, by simp [b₀], fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hb₀_eq s hs.1]
  · exact (hasDerivAt_integral_of_continuous hfg t).congr_deriv (congrArg (F t) (hb₀_eq t ht))

private noncomputable def ceQ₀ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp y * (cePsi y) ^ 2
private noncomputable def ceQ₁ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp y * (cePsi y * ceBigPsi y)
private noncomputable def ceQ₂ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp y * (ceBigPsi y) ^ 2
private noncomputable def ceQpoly (κ : ℝ) : ℝ := ceQ₀ - 2 * κ * ceQ₁ + κ ^ 2 * ceQ₂

private lemma ceQpoly_eq (κ : ℝ) :
    weightedL2Sq01 1 (fun y ↦ cePsi y - κ * ceBigPsi y) = ceQpoly κ := by
  have hc0 : Continuous fun y ↦ Real.exp y * (cePsi y) ^ 2 :=
    Real.continuous_exp.mul (continuous_cePsi.pow 2)
  have hc1 : Continuous fun y ↦ -(2 * κ) * (Real.exp y * (cePsi y * ceBigPsi y)) :=
    (Real.continuous_exp.mul (continuous_cePsi.mul continuous_ceBigPsi)).const_mul _
  have hc2 : Continuous fun y ↦ κ ^ 2 * (Real.exp y * (ceBigPsi y) ^ 2) :=
    (Real.continuous_exp.mul (continuous_ceBigPsi.pow 2)).const_mul _
  have hc01 : Continuous fun y ↦ Real.exp y * (cePsi y) ^ 2 +
      -(2 * κ) * (Real.exp y * (cePsi y * ceBigPsi y)) := hc0.add hc1
  have hexp : (fun y ↦ Real.exp (1 * y) * (cePsi y - κ * ceBigPsi y) ^ 2) = fun y ↦
      (Real.exp y * (cePsi y) ^ 2 + -(2 * κ) * (Real.exp y * (cePsi y * ceBigPsi y))) +
        κ ^ 2 * (Real.exp y * (ceBigPsi y) ^ 2) := by ext y; rw [one_mul]; ring
  rw [weightedL2Sq01_apply, hexp,
    intervalIntegral.integral_add (hc01.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_add (hc0.intervalIntegrable 0 1) (hc1.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp [ceQpoly, ceQ₀, ceQ₁, ceQ₂]; ring

private noncomputable def cePhi (i : Fin 4) (x : ℝ) : ℝ :=
  if i = 0 then Real.exp x * cePsi x
  else if i = 1 then Real.exp x * ceBigPsi x
  else if i = 2 then ∫ y in x..1, Real.exp y * cePsi y
  else ∫ y in x..1, Real.exp y * ceBigPsi y

private lemma continuous_cePhi (i : Fin 4) : Continuous (cePhi i) := by
  have h0 : Continuous fun y ↦ Real.exp y * cePsi y := Real.continuous_exp.mul continuous_cePsi
  have h1 : Continuous fun y ↦ Real.exp y * ceBigPsi y :=
    Real.continuous_exp.mul continuous_ceBigPsi
  have hto1 : ∀ {fn : ℝ → ℝ}, Continuous fn → Continuous fun x ↦ ∫ y in x..1, fn y :=
    fun {fn} hf ↦ by
      rw [show (fun x ↦ ∫ y in x..1, fn y) = fun x ↦ -(∫ y in (1 : ℝ)..x, fn y) from
        funext fun x ↦ intervalIntegral.integral_symm 1 x]
      exact (continuous_iff_continuousAt.mpr fun x ↦
        (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 1 x)
          (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt).continuousAt).neg
  fin_cases i <;> [exact h0; exact h1; exact hto1 h0; exact hto1 h1]

private lemma cePhi_bdd {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |cePhi 0 x| ≤ 3 * Real.exp 1 ∧ |cePhi 1 x| ≤ Real.exp 1 ∧
    |cePhi 2 x| ≤ 3 * Real.exp 1 ∧ |cePhi 3 x| ≤ Real.exp 1 := by
  have hpt : ∀ z ∈ Icc (0 : ℝ) 1,
      |Real.exp z * cePsi z| ≤ 3 * Real.exp 1 ∧ |Real.exp z * ceBigPsi z| ≤ Real.exp 1 :=
    fun z hz ↦ ⟨by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul (ceProfile_bounds hz).2.1 (Real.exp_le_exp.mpr hz.2)
        (Real.exp_pos _).le (by norm_num),
      by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (Real.exp_le_exp.mpr hz.2) (ceProfile_bounds hz).1
          (abs_nonneg _) (Real.exp_pos 1).le).trans_eq (mul_one _)⟩
  have hint : ∀ {gn : ℝ → ℝ} {C : ℝ}, 0 ≤ C → (∀ z ∈ Icc (0 : ℝ) 1, |gn z| ≤ C) →
      |∫ z in x..1, gn z| ≤ C := fun {_ C} hC hg ↦ by
    rw [← Real.norm_eq_abs]
    have hlen : |1 - x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun z hz ↦ by
      rw [uIoc_of_le hx.2] at hz; exact hg z ⟨hx.1.trans hz.1.le, hz.2⟩).trans
      (mul_le_of_le_one_right hC hlen)
  exact ⟨(hpt x hx).1, (hpt x hx).2, hint (by positivity) fun z hz ↦ (hpt z hz).1,
    hint (Real.exp_pos 1).le fun z hz ↦ (hpt z hz).2⟩

private lemma cePhi_lip {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |cePhi 0 x - cePhi 0 y| ≤ 7 * Real.exp 1 * |x - y| ∧
    |cePhi 1 x - cePhi 1 y| ≤ 4 * Real.exp 1 * |x - y| ∧
    |cePhi 2 x - cePhi 2 y| ≤ 3 * Real.exp 1 * |x - y| ∧
    |cePhi 3 x - cePhi 3 y| ≤ Real.exp 1 * |x - y| := by
  have hint_lip : ∀ {gn : ℝ → ℝ} {C : ℝ}, Continuous gn → (∀ z ∈ Icc (0 : ℝ) 1, |gn z| ≤ C) →
      |(∫ z in x..1, gn z) - ∫ z in y..1, gn z| ≤ C * |x - y| := fun {gn _} hg hb ↦ by
    have heq : (∫ z in x..1, gn z) - ∫ z in y..1, gn z = ∫ z in x..y, gn z := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable x y) (hg.intervalIntegrable y 1)]
    rw [heq, ← Real.norm_eq_abs, abs_sub_comm x y]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
      hb z ((Ioc_subset_Icc_self.trans (uIcc_subset_Icc hx hy)) hz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := cePhi 0)
        (f' := fun z ↦ -Real.exp z * ceBeta z) (s := Icc 0 1) (C := 7 * Real.exp 1)
        (fun z _ ↦ (((Real.hasDerivAt_exp z).mul (hasDerivAt_cePsi z)).congr_deriv
          (by dsimp [ceBeta, cePsi, cePsiDeriv]; ring)).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul (ceProfile_bounds hz).2.2 (Real.exp_le_exp.mpr hz.2)
            (Real.exp_pos _).le (by norm_num)) (convex_Icc 0 1) hy hx
  · simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := cePhi 1)
        (f' := fun z ↦ Real.exp z * (ceBigPsi z + cePsi z)) (s := Icc 0 1) (C := 4 * Real.exp 1)
        (fun z _ ↦ (((Real.hasDerivAt_exp z).mul (hasDerivAt_ceBigPsi z)).congr_deriv
          (by ring)).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul ((abs_add_le _ _).trans
            (by linarith [(ceProfile_bounds hz).1, (ceProfile_bounds hz).2.1]))
            (Real.exp_le_exp.mpr hz.2) (Real.exp_pos _).le (by norm_num))
        (convex_Icc 0 1) hy hx
  · exact hint_lip (Real.continuous_exp.mul continuous_cePsi) fun z hz ↦ (cePhi_bdd hz).1
  · exact hint_lip (Real.continuous_exp.mul continuous_ceBigPsi) fun z hz ↦ (cePhi_bdd hz).2.1

private noncomputable def ceKapOf (ε A b : ℝ) : ℝ := (ε / 4) * Real.tanh 1 * Real.tanh (A * b)

private lemma abs_ceKapOf_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (A b : ℝ) :
    |ceKapOf ε A b| ≤ 1 := by
  have hc : (ε / 4) * Real.tanh 1 ≤ 1 := by
    nlinarith [tanh_one_pos, (le_abs_self (Real.tanh 1)).trans (abs_tanh_le_one 1)]
  rw [ceKapOf, abs_mul, abs_of_pos (mul_pos (by positivity) tanh_one_pos)]
  exact (mul_le_mul hc (abs_tanh_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private noncomputable def ceF₀ (ε γ δ_u A s b : ℝ) : ℝ :=
  (γ * δ_u ^ 2 * Real.exp (-2 * max s 0) /
    (1 + δ_u ^ 2 * Real.exp (-2 * max s 0) * ceQpoly (ceKapOf ε A b))) *
    (1 - ceKapOf ε A b * cePhi 2 0 + (ceKapOf ε A b) ^ 2 * cePhi 3 0)

private lemma exists_ce_b₀ {ε γ δ_u A : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ_u) (hδ1 : δ_u ≤ 1) (hA : 0 < A) :
    ∃ b₀ : ℝ → ℝ, Continuous b₀ ∧ b₀ 0 = 0 ∧
      ∀ t ≥ 0, b₀ t = (∫ s in (0 : ℝ)..t, ceF₀ ε γ δ_u A s (b₀ s)) ∧
        HasDerivAt b₀ (ceF₀ ε γ δ_u A t (b₀ t)) t := by
  have hQpoly_nn : ∀ κ, 0 ≤ ceQpoly κ := fun κ ↦ ceQpoly_eq κ ▸ weightedL2Sq01_nonneg 1 _
  have hQ2p : 0 < ceQ₂ := ceQ2_pos
  have hJ_bdd : |cePhi 2 0| ≤ 3 * Real.exp 1 ∧ |cePhi 3 0| ≤ Real.exp 1 :=
    ⟨(cePhi_bdd ⟨le_rfl, zero_le_one⟩).2.2.1, (cePhi_bdd ⟨le_rfl, zero_le_one⟩).2.2.2⟩
  let C_N : ℝ := 1 + 4 * Real.exp 1; let L_N : ℝ := 5 * Real.exp 1
  let L_D : ℝ := 2 * |ceQ₁| + 2 * ceQ₂; let L_F : ℝ := A * (L_N + C_N * L_D) + 1
  have hCN : 0 ≤ C_N := by dsimp [C_N]; positivity
  have hLN : 0 ≤ L_N := by dsimp [L_N]; positivity
  have hLD : 0 ≤ L_D := by dsimp [L_D]; positivity
  have hN_bound : ∀ κ : ℝ, |κ| ≤ 1 → |1 - κ * cePhi 2 0 + κ ^ 2 * cePhi 3 0| ≤ C_N :=
    fun κ hk ↦ by
      have hk2 : κ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk 2
      have hm1 : |κ * cePhi 2 0| ≤ 3 * Real.exp 1 := by
        rw [abs_mul]; exact (mul_le_mul hk hJ_bdd.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hm2 : |κ ^ 2 * cePhi 3 0| ≤ Real.exp 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul hk2 hJ_bdd.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [abs_add_le (1 - κ * cePhi 2 0) (κ ^ 2 * cePhi 3 0),
        show |1 - κ * cePhi 2 0| ≤ 1 + |κ * cePhi 2 0| from by
          simpa only [abs_one] using abs_sub (1 : ℝ) (κ * cePhi 2 0)]
  have hF_cont : Continuous (Function.uncurry (ceF₀ ε γ δ_u A)) := by
    have hden : ∀ x : ℝ × ℝ,
        1 + δ_u ^ 2 * Real.exp (-2 * max x.1 0) * ceQpoly (ceKapOf ε A x.2) ≠ 0 := fun x ↦ by
      have := hQpoly_nn (ceKapOf ε A x.2); positivity
    have hkap_c : Continuous fun x : ℝ × ℝ ↦ ceKapOf ε A x.2 :=
      continuous_const.mul ((NeuralNetwork.contDiff_tanh (k := 0)).continuous.comp
        (continuous_const.mul continuous_snd))
    have hsP_c : Continuous fun x : ℝ × ℝ ↦ Real.exp (-2 * max x.1 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.max continuous_const))
    have hQp_c : Continuous fun x : ℝ × ℝ ↦ ceQpoly (ceKapOf ε A x.2) :=
      (continuous_const.sub ((continuous_const.mul hkap_c).mul continuous_const)).add
        ((hkap_c.pow 2).mul continuous_const)
    exact ((continuous_const.mul hsP_c).div
      (continuous_const.add ((continuous_const.mul hsP_c).mul hQp_c)) hden).mul
      ((continuous_const.sub (hkap_c.mul continuous_const)).add
        ((hkap_c.pow 2).mul continuous_const))
  refine exists_global_integral_ode (C_F := C_N) (L_F := L_F) hCN
    (by dsimp [L_F]; positivity) hF_cont (fun s b ↦ ?_) (fun s hs b₁ b₂ ↦ ?_)
  · dsimp [ceF₀]
    have hden : 1 ≤ 1 + δ_u ^ 2 * Real.exp (-2 * max s 0) * ceQpoly (ceKapOf ε A b) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (hQpoly_nn _))
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos (by linarith)]
    have hq_le : γ * δ_u ^ 2 * Real.exp (-2 * max s 0) /
        (1 + δ_u ^ 2 * Real.exp (-2 * max s 0) * ceQpoly (ceKapOf ε A b)) ≤
        Real.exp (-2 * max s 0) :=
      (div_le_self (by positivity) hden).trans
        (mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith))
    exact (mul_le_mul hq_le (hN_bound _ (abs_ceKapOf_le_one hε0 hε1 A b)) (abs_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · let κ₁ := ceKapOf ε A b₁; let κ₂ := ceKapOf ε A b₂
    have hk1 := abs_ceKapOf_le_one hε0 hε1 A b₁; have hk2 := abs_ceKapOf_le_one hε0 hε1 A b₂
    have hsum_k : |κ₁ + κ₂| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    let D₁ := 1 + δ_u ^ 2 * Real.exp (-2 * s) * ceQpoly κ₁
    let D₂ := 1 + δ_u ^ 2 * Real.exp (-2 * s) * ceQpoly κ₂
    have hD1 : 1 ≤ D₁ := le_add_of_nonneg_right (mul_nonneg (by positivity) (hQpoly_nn _))
    have hD2 : 1 ≤ D₂ := le_add_of_nonneg_right (mul_nonneg (by positivity) (hQpoly_nn _))
    have hDD_pos : 0 < D₁ * D₂ := by positivity
    let N₁ := 1 - κ₁ * cePhi 2 0 + κ₁ ^ 2 * cePhi 3 0
    let N₂ := 1 - κ₂ * cePhi 2 0 + κ₂ ^ 2 * cePhi 3 0
    have hN_sub : |N₁ - N₂| ≤ L_N * |κ₁ - κ₂| := by
      rw [show N₁ - N₂ = (κ₁ - κ₂) * (-cePhi 2 0 + (κ₁ + κ₂) * cePhi 3 0) by
          dsimp [N₁, N₂]; ring, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have ht := abs_add_le (-cePhi 2 0) ((κ₁ + κ₂) * cePhi 3 0)
      rw [abs_neg, abs_mul] at ht; dsimp [L_N]
      nlinarith [hJ_bdd.1, hJ_bdd.2, hsum_k, abs_nonneg (cePhi 3 0)]
    have hD_sub : |D₂ - D₁| ≤ L_D * |κ₁ - κ₂| := by
      have hfac : δ_u ^ 2 * Real.exp (-2 * s) ≤ 1 :=
        (mul_le_mul (by nlinarith) (Real.exp_le_one_iff.mpr (by linarith))
          (Real.exp_pos (-2 * s)).le zero_le_one).trans_eq (one_mul 1)
      have hmid : |-2 * ceQ₁ + (κ₁ + κ₂) * ceQ₂| ≤ L_D := by
        have ht := abs_add_le (-2 * ceQ₁) ((κ₁ + κ₂) * ceQ₂)
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_mul, abs_of_pos hQ2p] at ht
        dsimp [L_D]; nlinarith [ht, hsum_k]
      rw [show D₂ - D₁ = (δ_u ^ 2 * Real.exp (-2 * s)) *
          ((κ₂ - κ₁) * (-2 * ceQ₁ + (κ₁ + κ₂) * ceQ₂)) by dsimp [D₁, D₂, ceQpoly]; ring,
        abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_sub_comm κ₂ κ₁]
      exact (mul_le_mul hfac (mul_le_mul_of_nonneg_left hmid (abs_nonneg _))
        (by positivity) zero_le_one).trans_eq (by ring)
    have hF_rew : ceF₀ ε γ δ_u A s b₁ - ceF₀ ε γ δ_u A s b₂ =
        γ * δ_u ^ 2 * Real.exp (-2 * s) * (((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)) / (D₁ * D₂)) := by
      dsimp [ceF₀]; rw [max_eq_left hs]
      change (γ * δ_u ^ 2 * Real.exp (-2 * s) / D₁) * N₁ -
        (γ * δ_u ^ 2 * Real.exp (-2 * s) / D₂) * N₂ = _
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_sub_div _ _ (by linarith : D₁ ≠ 0) (by linarith : D₂ ≠ 0)]
      ring
    have hquot : |((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁))| / (D₁ * D₂) ≤
        (L_N + C_N * L_D) * |κ₁ - κ₂| := by
      rw [div_le_iff₀ hDD_pos]
      have h1 : |N₁ - N₂| * D₂ ≤ (L_N * |κ₁ - κ₂|) * (D₁ * D₂) :=
        mul_le_mul hN_sub (le_mul_of_one_le_left (by linarith) hD1) (by linarith) (by positivity)
      have h2 : |N₂| * |D₂ - D₁| ≤ (C_N * L_D * |κ₁ - κ₂|) * (D₁ * D₂) :=
        (mul_le_mul (hN_bound κ₂ hk2) hD_sub (abs_nonneg _) hCN).trans
          ((le_mul_of_one_le_right (by positivity)
            (one_le_mul_of_one_le_of_one_le hD1 hD2)).trans_eq' (by ring))
      calc |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)|
          ≤ |N₁ - N₂| * D₂ + |N₂| * |D₂ - D₁| := (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < D₂)])
        _ ≤ (L_N + C_N * L_D) * |κ₁ - κ₂| * (D₁ * D₂) := by linarith
    have hkap_lip : |κ₁ - κ₂| ≤ A * |b₁ - b₂| := by
      have htan : |Real.tanh (A * b₁) - Real.tanh (A * b₂)| ≤ |A * b₁ - A * b₂| := by
        simpa only [Real.norm_eq_abs, one_mul] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
            (f' := fun z ↦ 1 / Real.cosh z ^ 2) (s := univ) (C := 1)
            (fun z _ ↦ (Real.hasDerivAt_tanh z).hasDerivWithinAt)
            (fun z _ ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
              exact div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh z)) (by positivity))
            convex_univ (mem_univ (A * b₂)) (mem_univ (A * b₁))
      have hc : (ε / 4) * Real.tanh 1 ≤ 1 := by
        nlinarith [tanh_one_pos, (le_abs_self (Real.tanh 1)).trans (abs_tanh_le_one 1)]
      have hpos_t := mul_pos (div_pos hε0 (by norm_num : (0 : ℝ) < 4)) tanh_one_pos
      calc |κ₁ - κ₂| = ((ε / 4) * Real.tanh 1) * |Real.tanh (A * b₁) - Real.tanh (A * b₂)| := by
            dsimp [κ₁, κ₂, ceKapOf]; rw [← mul_sub, abs_mul, abs_of_pos hpos_t]
        _ ≤ 1 * |A * b₁ - A * b₂| := mul_le_mul hc htan (abs_nonneg _) zero_le_one
        _ = A * |b₁ - b₂| := by rw [one_mul, ← mul_sub, abs_mul, abs_of_pos hA]
    rw [hF_rew, abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos hDD_pos]
    have hgd : γ * δ_u ^ 2 ≤ 1 := by nlinarith
    have hC_nn : 0 ≤ L_N + C_N * L_D := add_nonneg hLN (mul_nonneg hCN hLD)
    calc γ * δ_u ^ 2 * Real.exp (-2 * s) * (|(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| / (D₁ * D₂))
        ≤ 1 * Real.exp (-2 * s) * ((L_N + C_N * L_D) * (A * |b₁ - b₂|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hgd (Real.exp_pos _).le)
            (hquot.trans (mul_le_mul_of_nonneg_left hkap_lip hC_nn)) (by positivity) (by positivity)
      _ ≤ L_F * Real.exp (-2 * s) * |b₁ - b₂| := by
          have hLF_ge : (L_N + C_N * L_D) * A ≤ L_F := by dsimp [L_F]; linarith
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLF_ge
            (Real.exp_pos _).le) (abs_nonneg _)).trans_eq' (by ring)

private lemma hasDerivAt_ce_log_W {δ_u κ'0 : ℝ} {κ : ℝ → ℝ}
    (hκ0 : κ 0 = 0) (hκd : HasDerivAt κ κ'0 0) :
    HasDerivAt
      (fun t ↦ (1 / 2) * Real.log (1 + δ_u ^ 2 * Real.exp (-2 * t) * ceQpoly (κ t)))
      ((-δ_u ^ 2 * ceQ₀ + (1 / 2) * δ_u ^ 2 * ceQ₂ * κ'0) / (1 + δ_u ^ 2 * ceQ₀)) 0 := by
  have hQ0_nn : 0 ≤ ceQ₀ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hd1 : HasDerivAt (fun t ↦ δ_u ^ 2 * Real.exp (-2 * t)) (-2 * δ_u ^ 2) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp).const_mul (δ_u ^ 2)).congr_deriv
      (by simp; ring)
  have hd2 : HasDerivAt (fun t ↦ ceQpoly (κ t)) (κ'0 * ceQ₂) 0 := by
    change HasDerivAt (fun t ↦ ceQ₀ - 2 * κ t * ceQ₁ + (κ t) ^ 2 * ceQ₂) (κ'0 * ceQ₂) 0
    exact (((hasDerivAt_const (0 : ℝ) ceQ₀).sub ((hκd.const_mul 2).mul_const ceQ₁)).add
      ((hκd.pow 2).mul_const ceQ₂)).congr_deriv
      (by rw [hκ0]; dsimp [ceQ₁, ceQ₂]; rw [integral_cePsi_mul_ceBigPsi]; ring)
  have hW_deriv : HasDerivAt (fun t ↦ 1 + δ_u ^ 2 * Real.exp (-2 * t) * ceQpoly (κ t))
      (-2 * δ_u ^ 2 * ceQ₀ + δ_u ^ 2 * ceQ₂ * κ'0) 0 :=
    ((hd1.mul hd2).const_add 1).congr_deriv
      (by rw [mul_zero, Real.exp_zero]; dsimp [ceQpoly]; rw [hκ0]; ring)
  have hW0 : 1 + δ_u ^ 2 * Real.exp (-2 * (0 : ℝ)) * ceQpoly (κ 0) = 1 + δ_u ^ 2 * ceQ₀ := by
    rw [mul_zero, Real.exp_zero, hκ0]; dsimp [ceQpoly]; ring
  exact (((Real.hasDerivAt_log (hW0 ▸ (by positivity : 0 < 1 + δ_u ^ 2 * ceQ₀).ne')).comp 0
    hW_deriv).const_mul (1 / 2)).congr_deriv (by rw [hW0]; ring)

private lemma intervalIntegral_sum4 {f : Fin 4 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (a b : ℝ) :
    ∫ x in a..b, (∑ i : Fin 4, f i x) = ∑ i : Fin 4, ∫ x in a..b, f i x :=
  intervalIntegral.integral_finsetSum fun i _ ↦ (hf i).intervalIntegrable (μ := volume) a b

private lemma hasDerivAt_ce_l2_err {γ δ_u : ℝ} (hγ : 0 < γ)
    {G g : Fin 4 → ℝ → ℝ} (hG0 : ∀ i, G i 0 = 0) (hGd : ∀ i, HasDerivAt (G i) (g i 0) 0)
    (hg0 : g 0 0 = γ * δ_u ^ 2 / (1 + δ_u ^ 2 * ceQ₀)) (hg123 : ∀ i ≠ 0, g i 0 = 0) :
    HasDerivAt
      (fun t ↦ (1 / (2 * γ)) * l2Sq01 (fun x ↦ ceBeta x - ∑ i : Fin 4, G i t * cePhi i x))
      (-(δ_u ^ 2 * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi 0 x) / (1 + δ_u ^ 2 * ceQ₀)) 0 := by
  let R_quad : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, (∑ i : Fin 4, G i t * cePhi i x) ^ 2
  have hR_deriv : HasDerivAt R_quad 0 0 := by
    let B_G : ℝ → ℝ := fun t ↦ 4 * (8 * Real.exp 1) ^ 2 * ∑ i : Fin 4, (G i t) ^ 2
    have hBGd : HasDerivAt B_G 0 0 :=
      (((HasDerivAt.fun_sum fun i _ ↦ (hGd i).pow 2).const_mul
        (4 * (8 * Real.exp 1) ^ 2)).congr_deriv (by simp [hG0]))
    rw [hasDerivAt_iff_tendsto] at hBGd ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBGd (fun t ↦ by positivity)
      fun t ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    have hc : Continuous fun x ↦ (∑ i : Fin 4, G i t * cePhi i x) ^ 2 :=
      (continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_cePhi i)).pow 2
    have hle : R_quad t ≤ B_G t := (intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := B_G t)) fun x hx ↦ by
        obtain ⟨hb0, hb1, hb2, hb3⟩ := cePhi_bdd hx
        have hbd4 : ∀ i : Fin 4, |cePhi i x| ≤ 8 * Real.exp 1 := fun i ↦ by
          have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
          fin_cases i <;> [exact hb0.trans (by linarith); exact hb1.trans (by linarith);
            exact hb2.trans (by linarith); exact hb3.trans (by linarith)]
        have habs : |∑ i : Fin 4, G i t * cePhi i x| ≤ (8 * Real.exp 1) * ∑ i : Fin 4, |G i t| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hbd4 i) (abs_nonneg _)).trans_eq
              (Finset.mul_sum _ _ _).symm
        have hsq1 : (∑ i : Fin 4, G i t * cePhi i x) ^ 2 ≤
            (8 * Real.exp 1) ^ 2 * (∑ i : Fin 4, |G i t|) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs, mul_pow] at this
        have hcs : (∑ i : Fin 4, |G i t|) ^ 2 ≤ 4 * ∑ i : Fin 4, (G i t) ^ 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          nlinarith [sq_abs (G 0 t), sq_abs (G 1 t), sq_abs (G 2 t), sq_abs (G 3 t),
            sq_nonneg (|G 0 t| - |G 1 t|), sq_nonneg (|G 0 t| - |G 2 t|),
            sq_nonneg (|G 0 t| - |G 3 t|), sq_nonneg (|G 1 t| - |G 2 t|),
            sq_nonneg (|G 1 t| - |G 3 t|), sq_nonneg (|G 2 t| - |G 3 t|)]
        nlinarith).trans_eq (by simp [B_G])
    have hnn : 0 ≤ R_quad t := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hsum_nn : 0 ≤ ∑ i : Fin 4, (G i t) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hBG_nn : 0 ≤ B_G t := mul_nonneg (by positivity) hsum_nn
    have hR0 : R_quad 0 = 0 := by simp [R_quad, hG0]
    have hBG0 : B_G 0 = 0 := by simp [B_G, hG0]
    simp only [hR0, hBG0, sub_zero, smul_zero, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg hBG_nn]
    exact hle
  have hl2_eq : ∀ t, l2Sq01 (fun x ↦ ceBeta x - ∑ i : Fin 4, G i t * cePhi i x) =
      (l2Sq01 ceBeta - 2 * ∑ i : Fin 4, G i t * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi i x) +
        R_quad t := fun t ↦ by
    let βh : ℝ → ℝ := fun x ↦ ∑ i : Fin 4, G i t * cePhi i x
    have hcβ : Continuous βh :=
      continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_cePhi i)
    have hlin : ∫ x in (0 : ℝ)..1, ceBeta x * βh x =
        ∑ i : Fin 4, G i t * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi i x := by
      have hs : (fun x ↦ ceBeta x * βh x) =
          fun x ↦ ∑ i : Fin 4, G i t * (ceBeta x * cePhi i x) := by
        ext x; dsimp [βh]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hadd : ∫ x in (0 : ℝ)..1, (∑ i : Fin 4, G i t * (ceBeta x * cePhi i x)) =
          ∑ i : Fin 4, ∫ x in (0 : ℝ)..1, G i t * (ceBeta x * cePhi i x) :=
        intervalIntegral_sum4
          (fun i ↦ continuous_const.mul (continuous_ceBeta.mul (continuous_cePhi i))) 0 1
      rw [hs, hadd]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    have hci0 : Continuous fun x ↦ (ceBeta x) ^ 2 := continuous_ceBeta.pow 2
    have hci3 : Continuous fun x ↦ 2 * (ceBeta x * βh x) :=
      (continuous_ceBeta.mul hcβ).const_mul 2
    have hci1 : Continuous fun x ↦ (ceBeta x) ^ 2 - 2 * (ceBeta x * βh x) := hci0.sub hci3
    have hci2 : Continuous fun x ↦ (βh x) ^ 2 := hcβ.pow 2
    rw [l2Sq01_apply, show (fun x ↦ (ceBeta x - βh x) ^ 2) = fun x ↦
        ((ceBeta x) ^ 2 - 2 * (ceBeta x * βh x)) + (βh x) ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hci1.intervalIntegrable 0 1) (hci2.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (hci0.intervalIntegrable 0 1) (hci3.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hlin, ← l2Sq01_apply]
  have heq_fn : (fun t ↦ (1 / (2 * γ)) *
        l2Sq01 (fun x ↦ ceBeta x - ∑ i : Fin 4, G i t * cePhi i x)) =
      fun t ↦ (1 / (2 * γ)) *
        ((l2Sq01 ceBeta - 2 * ∑ i : Fin 4, G i t * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi i x) +
          R_quad t) := funext fun t ↦ by rw [hl2_eq t]
  rw [heq_fn]
  have hd_sum : HasDerivAt
      (fun t ↦ ∑ i : Fin 4, G i t * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi i x)
      ((γ * δ_u ^ 2 / (1 + δ_u ^ 2 * ceQ₀)) * ∫ x in (0 : ℝ)..1, ceBeta x * cePhi 0 x) 0 := by
    refine (HasDerivAt.fun_sum fun i _ ↦ (hGd i).mul_const _).congr_deriv ?_
    rw [Fin.sum_univ_four, hg0, hg123 1 (by decide), hg123 2 (by decide), hg123 3 (by decide)]
    ring
  have hQ0_nn : 0 ≤ ceQ₀ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hden : 1 + δ_u ^ 2 * ceQ₀ ≠ 0 := by positivity
  exact ((((hasDerivAt_const (0 : ℝ) (l2Sq01 ceBeta)).sub
    (hd_sum.const_mul 2)).add hR_deriv).const_mul (1 / (2 * γ))).congr_deriv
    (by field_simp [hγ.ne', hden]; ring)

private lemma ce_dk_pair_approx {ε M K A : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMK : M * (1 + Real.exp 1) ^ 2 ≤ ε / 4)
    {α : C(Set.Icc (0 : ℝ) 1, ℝ)} (hα : α ∈ lipBoundedSet01 M K)
    {α₁ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hα₁ : α₁ ∈ lipBoundedSet01 M K)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (s₁ s₂ : Fin 1 → Icc (0 : ℝ) 1) :
    |exactKernelOp (extend01 α) x - (counterexampleDK ε A).evalScalar Real.tanh
        (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (s₁ j).1)
          (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
      |kernelDerivOp (extend01 α) (extend01 α₁) x - counterexampleDK1.evalScalar Real.tanh
        (DeepOperator.sensorEncode (fun j ↦ toEuclid1 (s₂ j).1)
          (pairExtend01 α α₁)) (toEuclid1 x)| < ε := by
  have hα_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α y| ≤ M := fun y hy ↦ by
    rw [extend01_of_mem α hy]; exact (mem_lipBoundedSet01_iff.mp hα).1 ⟨y, hy⟩
  have hα₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α₁ y| ≤ M := fun y hy ↦ by
    rw [extend01_of_mem α₁ hy]; exact (mem_lipBoundedSet01_iff.mp hα₁).1 ⟨y, hy⟩
  have hk_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |exactKernelOp (extend01 α) y| ≤ M * Real.exp 1 :=
    fun y hy ↦ (abs_exactKernelOp_le_exp hM0 hα_bdd hy).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM1) hM0)
  have hk_x : |exactKernelOp (extend01 α) x| ≤ ε / 4 :=
    (hk_bdd x hx).trans ((mul_le_mul_of_nonneg_left
      (by nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)] :
        Real.exp 1 ≤ (1 + Real.exp 1) ^ 2) hM0).trans hMK)
  have hDK_x : |(counterexampleDK ε A).evalScalar Real.tanh
      (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (s₁ j).1)
        (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| ≤ ε / 4 := by
    rw [counterexampleDK_evalScalar, mul_assoc, abs_mul, abs_mul,
      abs_of_pos (div_pos hε (by norm_num)), abs_of_pos tanh_one_pos]
    exact mul_le_of_le_one_right (div_nonneg hε.le (by norm_num))
      ((mul_le_of_le_one_left (abs_nonneg _)
        (le_trans (le_abs_self _) (abs_tanh_le_one 1))).trans (abs_tanh_le_one _))
  have hc1 : ∀ y ∈ Icc (0 : ℝ) 1,
      |halfLineConv (extend01 α₁) (exactKernelOp (extend01 α)) y| ≤ M * (M * Real.exp 1) :=
    fun y hy ↦ abs_halfLineConv_le_mul_of_bdd hM0 hα₁_bdd hk_bdd hy
  have hc2 : |halfLineConv (halfLineConv (extend01 α₁) (exactKernelOp (extend01 α)))
      (exactKernelOp (extend01 α)) x| ≤ (M * (M * Real.exp 1)) * (M * Real.exp 1) :=
    abs_halfLineConv_le_mul_of_bdd (by positivity) hc1 hk_bdd hx
  have hk1_x : |kernelDerivOp (extend01 α) (extend01 α₁) x| ≤ ε / 4 := by
    rw [kernelDerivOp_apply]
    have ht1 := abs_sub (-extend01 α₁ x +
      2 * halfLineConv (extend01 α₁) (exactKernelOp (extend01 α)) x)
      (halfLineConv (halfLineConv (extend01 α₁) (exactKernelOp (extend01 α)))
        (exactKernelOp (extend01 α)) x)
    have ht2 := abs_add_le (-extend01 α₁ x)
      (2 * halfLineConv (extend01 α₁) (exactKernelOp (extend01 α)) x)
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht2
    have hM2 : M * M ≤ M := mul_le_of_le_one_right hM0 hM1
    have hM3 : M * M * M ≤ M := (mul_le_of_le_one_right (mul_nonneg hM0 hM0) hM1).trans hM2
    have hsum : M + 2 * (M * (M * Real.exp 1)) +
        (M * (M * Real.exp 1)) * (M * Real.exp 1) ≤ M * (1 + Real.exp 1) ^ 2 := by
      nlinarith [Real.exp_pos 1, mul_pos (Real.exp_pos 1) (Real.exp_pos 1)]
    linarith [hα₁_bdd x hx, hc1 x hx]
  have hDK1_zero : counterexampleDK1.evalScalar Real.tanh
      (DeepOperator.sensorEncode (fun j ↦ toEuclid1 (s₂ j).1) (pairExtend01 α α₁))
      (toEuclid1 x) = 0 := by
    simp [counterexampleDK1, DeepOperator.DeepONet.evalScalar_eq_eval_zero,
      DeepOperator.DeepONet.eval_apply]
  rw [hDK1_zero, sub_zero]
  linarith [abs_sub (exactKernelOp (extend01 α) x) ((counterexampleDK ε A).evalScalar Real.tanh
    (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (s₁ j).1)
      (fun z ↦ extend01 α (z 0))) (toEuclid1 x))]

private lemma ce_lin_comb_mem {M K δ_u : ℝ} (hδ0 : 0 < δ_u) (hδ1 : δ_u ≤ 1)
    (hδ_sq : δ_u ^ 2 * (8 * Real.exp 1) ≤ M / 2) (hK_ge : 15 * Real.exp 1 ≤ K)
    (c : Fin 4 → ℝ) (hc : ∀ i, |c i| ≤ δ_u ^ 2) :
    (⟨fun x : Icc (0 : ℝ) 1 ↦ ∑ i : Fin 4, c i * cePhi i x.1,
      continuous_sum_finset _ fun i _ ↦
        continuous_const.mul ((continuous_cePhi i).comp continuous_subtype_val)⟩ :
      C(Icc (0 : ℝ) 1, ℝ)) ∈ lipBoundedSet01 M K ∧
    ∀ x ∈ Icc (0 : ℝ) 1, |∑ i : Fin 4, c i * cePhi i x| ≤ M / 2 := by
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |∑ i : Fin 4, c i * cePhi i x| ≤ M / 2 := fun x hx ↦ by
    obtain ⟨hb0, hb1, hb2, hb3⟩ := cePhi_bdd hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_four]; simp only [abs_mul]
    linarith [mul_le_mul (hc 0) hb0 (abs_nonneg _) (sq_nonneg _),
      mul_le_mul (hc 1) hb1 (abs_nonneg _) (sq_nonneg _),
      mul_le_mul (hc 2) hb2 (abs_nonneg _) (sq_nonneg _),
      mul_le_mul (hc 3) hb3 (abs_nonneg _) (sq_nonneg _), hδ_sq]
  have hM0 : 0 ≤ M := by
    linarith [(abs_nonneg (∑ i : Fin 4, c i * cePhi i 0)).trans (hpt 0 ⟨le_rfl, zero_le_one⟩)]
  refine ⟨mem_lipBoundedSet01_iff.mpr ⟨fun x ↦ (hpt x.1 x.2).trans (by linarith), fun x y ↦ ?_⟩,
    hpt⟩
  obtain ⟨hl0, hl1, hl2, hl3⟩ := cePhi_lip x.2 y.2
  change |(∑ i : Fin 4, c i * cePhi i x.1) - ∑ i : Fin 4, c i * cePhi i y.1| ≤ K * |x.1 - y.1|
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_four]; simp_rw [← mul_sub, abs_mul]
  have hsum : δ_u ^ 2 * (15 * Real.exp 1) ≤ K :=
    (mul_le_of_le_one_left (by positivity) (by nlinarith)).trans hK_ge
  nlinarith [mul_le_mul (hc 0) hl0 (abs_nonneg _) (sq_nonneg _),
    mul_le_mul (hc 1) hl1 (abs_nonneg _) (sq_nonneg _),
    mul_le_mul (hc 2) hl2 (abs_nonneg _) (sq_nonneg _),
    mul_le_mul (hc 3) hl3 (abs_nonneg _) (sq_nonneg _), abs_nonneg (x.1 - y.1)]

private lemma ce_w_pde_eq {δ_u κ_t κ'_t x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {βh : ℝ → ℝ} (hβh : ContinuousOn βh (Icc (0 : ℝ) 1)) :
    let w : ℝ → ℝ := fun y ↦ δ_u * Real.exp (-t) * (cePsi y - κ_t * ceBigPsi y)
    let w_x := δ_u * Real.exp (-t) * (cePsiDeriv x - κ_t * cePsi x)
    let w_t := -δ_u * Real.exp (-t) * (cePsi x - κ_t * ceBigPsi x) -
      δ_u * Real.exp (-t) * κ'_t * ceBigPsi x
    w_t = w_x + backsteppingOp (fun y ↦ ceBeta y - βh y) (fun _ ↦ κ_t) x * w 0 -
      halfLineConv (fun _ ↦ κ'_t) (backsteppingOp w (invApproxKernelOp (fun _ ↦ κ_t))) x +
      w 0 * (-(exactKernelOp βh x - κ_t) +
        halfLineConv βh (fun y ↦ exactKernelOp βh y - κ_t) x) := by
  intro w w_x w_t
  let u : ℝ → ℝ := fun y ↦ δ_u * Real.exp (-t) * cePsi y
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_cePsi).continuousOn
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := (continuous_const.mul
    (continuous_cePsi.sub (continuous_const.mul continuous_ceBigPsi))).continuousOn
  have hw_back : EqOn (backsteppingOp u (fun _ ↦ κ_t)) w (Icc (0 : ℝ) 1) := fun y hy ↦ by
    rw [backsteppingOp_apply, halfLineConv_const_left κ_t u hy.1]
    dsimp [u, w]; rw [intervalIntegral.integral_const_mul, integral_cePsi]; ring
  have hl_inv : EqOn (backsteppingOp w (invApproxKernelOp (fun _ ↦ κ_t))) u (Icc (0 : ℝ) 1) :=
    fun y hy ↦ by
      rw [invApproxKernelOp_def]
      exact (((backsteppingOp_eq_iff hu_cont hw_cont continuousOn_const).mp hw_back) hy).symm
  have hΩ : halfLineConv (fun _ ↦ κ'_t)
      (backsteppingOp w (invApproxKernelOp (fun _ ↦ κ_t))) x =
      δ_u * Real.exp (-t) * κ'_t * ceBigPsi x := by
    rw [halfLineConv_congr_Icc (fun _ _ ↦ rfl) hl_inv hx, halfLineConv_const_left κ'_t u hx.1]
    dsimp [u]; rw [intervalIntegral.integral_const_mul, integral_cePsi]; ring
  have hkbreve := exactKernelOp_eq hβh hx
  have hsum_err : backsteppingOp (fun y ↦ ceBeta y - βh y) (fun _ ↦ κ_t) x +
      (-(exactKernelOp βh x - κ_t) + halfLineConv βh (fun y ↦ exactKernelOp βh y - κ_t) x) =
      ceBeta x + κ_t * cePsi x + κ_t * ceBigPsi x := by
    have hc1 := halfLineConv_sub_right_of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ κ_t) _)
      continuous_ceBeta.continuousOn hβh hx
    have hc2 := halfLineConv_sub_right_of_continuousOn hβh (continuousOn_exactKernelOp hβh)
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ κ_t) _) hx
    have hcc := halfLineConv_comm (fun _ ↦ κ_t) βh x
    have hcb : halfLineConv (fun _ ↦ κ_t) ceBeta x = κ_t * (1 - cePsi x - ceBigPsi x) := by
      rw [halfLineConv_const_left κ_t ceBeta hx.1, integral_ceBeta]
    rw [backsteppingOp_apply]
    change (ceBeta x - βh x - halfLineConv (fun _ ↦ κ_t) (ceBeta - βh) x) +
      (-(exactKernelOp βh x - κ_t) +
        halfLineConv βh (exactKernelOp βh - fun _ ↦ κ_t) x) = _
    rw [hc1, hc2, hcc, hcb]; linarith
  have hw0 : w 0 = δ_u * Real.exp (-t) := by dsimp [w, cePsi, ceBigPsi]; ring
  rw [hΩ]
  calc w_t = w_x + (δ_u * Real.exp (-t)) * (ceBeta x + κ_t * cePsi x + κ_t * ceBigPsi x) -
        δ_u * Real.exp (-t) * κ'_t * ceBigPsi x := by
        dsimp [w_t, w_x, ceBeta, cePsi, cePsiDeriv]; ring
    _ = w_x + w 0 * (backsteppingOp (fun y ↦ ceBeta y - βh y) (fun _ ↦ κ_t) x +
          (-(exactKernelOp βh x - κ_t) +
            halfLineConv βh (fun y ↦ exactKernelOp βh y - κ_t) x)) -
        δ_u * Real.exp (-t) * κ'_t * ceBigPsi x := by rw [hw0, hsum_err]
    _ = _ := by ring

/-- Counterexample showing that $C^0$ DeepONet pair approximation of $(\mathcal{K}, \mathcal{K}_1)$
alone — without controlling the branch Fréchet derivative of $D_K$ — does not imply the Lyapunov
decay inequality for the perturbed target system: for $B = 7$, $c = 1$, and arbitrary positive
thresholds $\varepsilon_0, \gamma_0 > 0$, there exist $\varepsilon \in (0, \varepsilon_0)$,
$\gamma \in (0, \gamma_0)$, $M, K > 0$, single-hidden-layer `Real.tanh` DeepONets $(D_K, D_{K_1})$,
a Lipschitz plant parameter $\beta$ bounded by $B$, and a global smooth solution
$(u, w, \hat{\beta})$ on $[0, 1] \times [0, \infty)$ of the closed-loop PDE, approximate
backstepping transformation, perturbed target PDE, and projected update law with
$\hat{\beta}(\cdot, t), \hat{\beta}_t(\cdot, t) \in H_{M, K}$ for all $t \ge 0$ whose Lyapunov
functional $V(t)$ has strictly positive right-hand time derivative $\dot{V}(0) > 0$ at $t = 0$. -/
theorem not_lyapunov_vdot_bound_of_theorem_NO_k_only {ε₀ γ₀ : ℝ} (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ₀) :
    ∃ (ε γ M K : ℝ) (m₁ p₁ m₂ p₂ : ℕ)
      (sensors₁ : Fin m₁ → Set.Icc (0 : ℝ) 1) (sensors₂ : Fin m₂ → Set.Icc (0 : ℝ) 1)
      (D_K : DeepOperator.DeepONet m₁ 1 1 p₁) (D_K1 : DeepOperator.DeepONet (m₂ * 2) 1 1 p₂)
      (β : ℝ → ℝ) (u w βhat βhat_t u_x u_t w_x w_t khat khat_t : ℝ → ℝ → ℝ) (V'₀ : ℝ),
      let B : ℝ := 7
      let c : ℝ := 1
      0 < ε ∧ ε < ε₀ ∧ 0 < γ ∧ γ < γ₀ ∧ 0 < M ∧ 0 < K ∧
      D_K.branch.length = 2 ∧ D_K.trunk.length = 2 ∧
      D_K1.branch.length = 2 ∧ D_K1.trunk.length = 2 ∧
      (∀ ⦃α : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ ⦃α₁ : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K →
          ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |exactKernelOp (extend01 α) x - D_K.evalScalar Real.tanh
              (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors₁ j).1)
                (fun z ↦ extend01 α (z 0))) (toEuclid1 x)| +
            |kernelDerivOp (extend01 α) (extend01 α₁) x - D_K1.evalScalar Real.tanh
              (DeepOperator.sensorEncode (fun j ↦ toEuclid1 (sensors₂ j).1)
                (pairExtend01 α α₁)) (toEuclid1 x)| < ε) ∧
      ContinuousOn β (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |β x| ≤ B) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |β x - β y| ≤ K * |x - y|) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |βhat x 0| ≤ B) ∧
      (∀ t ≥ 0, ∃ α α₁ : C(Set.Icc (0 : ℝ) 1, ℝ),
        α ∈ lipBoundedSet01 M K ∧ α₁ ∈ lipBoundedSet01 M K ∧
        (∀ x : Set.Icc (0 : ℝ) 1, α x = βhat x.1 t ∧ α₁ x = βhat_t x.1 t) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          khat x t = D_K.evalScalar Real.tanh
            (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors₁ j).1)
              (fun z ↦ extend01 α (z 0))) (toEuclid1 x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0, |βhat x t| ≤ B) ∧
      ContinuousOn (Function.uncurry u) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry w) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
      ContinuousOn (Function.uncurry βhat) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivAt (fun y ↦ u y t) (u_x x t) x ∧
        HasDerivWithinAt (fun s ↦ u x s) (u_t x t) (Set.Ici (0 : ℝ)) t ∧
        HasDerivAt (fun y ↦ w y t) (w_x x t) x ∧
        HasDerivWithinAt (fun s ↦ w x s) (w_t x t) (Set.Ici (0 : ℝ)) t ∧
        HasDerivWithinAt (fun s ↦ βhat x s) (βhat_t x t) (Set.Ici (0 : ℝ)) t ∧
        HasDerivWithinAt (fun s ↦ khat x s) (khat_t x t) (Set.Ici (0 : ℝ)) t) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0, u_t x t = u_x x t + β x * u 0 t) ∧
      (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0,
        w x t = backsteppingOp (fun y ↦ u y t) (fun y ↦ khat y t) x) ∧
      (∀ t ≥ 0, w 1 t = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0,
        let βtilde := fun y ↦ β y - βhat y t
        let ktilde := fun y ↦ exactKernelOp (fun z ↦ βhat z t) y - khat y t
        let δ_err := -ktilde x + halfLineConv (fun y ↦ βhat y t) ktilde x
        let lhat := invApproxKernelOp (fun y ↦ khat y t)
        let Ω := halfLineConv (fun y ↦ khat_t y t) (backsteppingOp (fun y ↦ w y t) lhat) x
        w_t x t = w_x x t + backsteppingOp βtilde (fun y ↦ khat y t) x * w 0 t -
          Ω + w 0 t * δ_err) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ≥ 0,
        let τ := (γ / (1 + weightedL2Sq01 c (fun y ↦ w y t))) *
          (Real.exp (c * x) * w x t -
            adjConv01 (fun y ↦ khat y t) (fun y ↦ Real.exp (c * y) * w y t) x) * w 0 t
        βhat_t x t = projOp B τ (βhat x t)) ∧
      HasDerivWithinAt
        (fun t ↦ (1 / 2) * Real.log (1 + weightedL2Sq01 c (fun x ↦ w x t)) +
          (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x t))
        V'₀ (Set.Ici (0 : ℝ)) 0 ∧
      0 < V'₀ ∧
      ¬ V'₀ ≤ -(c / 4) * (weightedL2Sq01 c (fun x ↦ w x 0) /
          (1 + weightedL2Sq01 c (fun x ↦ w x 0))) -
        (1 / 8) * ((w 0 0) ^ 2 / (1 + weightedL2Sq01 c (fun x ↦ w x 0))) := by
  let ε : ℝ := min (ε₀ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) zero_lt_one
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  let γ : ℝ := min (γ₀ / 2) 1
  have hγ_pos : 0 < γ := lt_min (half_pos hγ₀) zero_lt_one
  have hγ_lt : γ < γ₀ := (min_le_left _ _).trans_lt (half_lt_self hγ₀)
  have hγ_le1 : γ ≤ 1 := min_le_right _ _
  let M : ℝ := min 1 (ε / (4 * (1 + Real.exp 1) ^ 2))
  have hM_pos : 0 < M := lt_min zero_lt_one (div_pos hε_pos (by positivity))
  have hM_le1 : M ≤ 1 := min_le_left _ _
  have hM_ker : M * (1 + Real.exp 1) ^ 2 ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (4 * (1 + Real.exp 1) ^ 2)))
      (by positivity : 0 ≤ (1 + Real.exp 1) ^ 2)).trans_eq
      (by field_simp [show (1 + Real.exp 1) ^ 2 ≠ 0 by positivity])
  let K : ℝ := max 12 (15 * Real.exp 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 12 _)
  let δ_u : ℝ := min (1 / 2) (Real.sqrt (M / (16 * Real.exp 1)))
  have hδu_pos : 0 < δ_u := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδu_le1 : δ_u ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδu_sq : δ_u ^ 2 * (8 * Real.exp 1) ≤ M / 2 :=
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hδu_pos.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity))) (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos 1).ne']; ring)
  have hQ₀_nn : 0 ≤ ceQ₀ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hQ₂_pos : 0 < ceQ₂ := ceQ2_pos
  have hQpoly_nn : ∀ κ, 0 ≤ ceQpoly κ := fun κ ↦ ceQpoly_eq κ ▸ weightedL2Sq01_nonneg 1 _
  let IB : ℝ := ∫ x in (0 : ℝ)..1, ceBeta x * cePhi 0 x
  let q0 : ℝ := γ * δ_u ^ 2 / (1 + δ_u ^ 2 * ceQ₀)
  have hq0_pos : 0 < q0 := div_pos (by positivity) (by positivity)
  let C₀ : ℝ := δ_u ^ 2 * ceQ₀ + δ_u ^ 2 * IB
  let S₀ : ℝ := (1 / 2) * δ_u ^ 2 * ceQ₂ * ((ε / 4) * Real.tanh 1 * q0)
  have hS₀_pos : 0 < S₀ := by have := tanh_one_pos; dsimp [S₀]; positivity
  let A : ℝ := (|C₀| + 1) / S₀
  have hA_pos : 0 < A := div_pos (by positivity) hS₀_pos
  obtain ⟨b₀, hb₀_cont, hb₀_zero, hb₀_ode⟩ :=
    exists_ce_b₀ hε_pos hε_le1 hγ_pos hγ_le1 hδu_pos hδu_le1 hA_pos
  let κ : ℝ → ℝ := fun t ↦ ceKapOf ε A (b₀ t)
  let κ' : ℝ → ℝ := fun t ↦
    (ε / 4) * Real.tanh 1 * (1 / Real.cosh (A * b₀ t) ^ 2) * (A * ceF₀ ε γ δ_u A t (b₀ t))
  have hκ_cont : Continuous κ := continuous_const.mul
    ((NeuralNetwork.contDiff_tanh (k := 0)).continuous.comp (continuous_const.mul hb₀_cont))
  have hκ_zero : κ 0 = 0 := by simp [κ, ceKapOf, hb₀_zero]
  have hκ_deriv : ∀ t ≥ 0, HasDerivAt κ (κ' t) t := fun t ht ↦
    (((Real.hasDerivAt_tanh (A * b₀ t)).comp t (((hb₀_ode t ht).2).const_mul A)).const_mul
      ((ε / 4) * Real.tanh 1)).congr_deriv (by dsimp [κ']; ring)
  let q : ℝ → ℝ := fun s ↦
    γ * δ_u ^ 2 * Real.exp (-2 * max s 0) /
      (1 + δ_u ^ 2 * Real.exp (-2 * max s 0) * ceQpoly (κ (max s 0)))
  let g : Fin 4 → ℝ → ℝ := fun i s ↦
    if i = 0 then q s else if i = 1 then -q s * κ (max s 0)
    else if i = 2 then -q s * κ (max s 0) else q s * (κ (max s 0)) ^ 2
  have hg_cont : ∀ i : Fin 4, Continuous (g i) := fun i ↦ by
    have hsP : Continuous fun s : ℝ ↦ Real.exp (-2 * max s 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
    have hkp : Continuous fun s : ℝ ↦ κ (max s 0) :=
      hκ_cont.comp (continuous_id.max continuous_const)
    have hQp : Continuous fun s : ℝ ↦ ceQpoly (κ (max s 0)) :=
      (continuous_const.sub ((continuous_const.mul hkp).mul continuous_const)).add
        ((hkp.pow 2).mul continuous_const)
    have hqc : Continuous q := (continuous_const.mul hsP).div
      (continuous_const.add ((continuous_const.mul hsP).mul hQp))
      fun s ↦ by have := hQpoly_nn (κ (max s 0)); positivity
    fin_cases i <;> [exact hqc; exact hqc.neg.mul hkp; exact hqc.neg.mul hkp;
      exact hqc.mul (hkp.pow 2)]
  have hg_bdd : ∀ (i : Fin 4) (s : ℝ), |g i s| ≤ δ_u ^ 2 * Real.exp (-2 * max s 0) := fun i s ↦ by
    have hq_nn : 0 ≤ q s := div_nonneg (by positivity)
      (add_nonneg zero_le_one (mul_nonneg (by positivity) (hQpoly_nn _)))
    have hq_le : q s ≤ δ_u ^ 2 * Real.exp (-2 * max s 0) :=
      (div_le_self (by positivity) (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (hQpoly_nn _)))).trans
        (by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hγ_le1)
    have hk_le : |κ (max s 0)| ≤ 1 := abs_ceKapOf_le_one hε_pos hε_le1 A _
    have hk_sq : (κ (max s 0)) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk_le 2
    have hneg : |-q s * κ (max s 0)| ≤ δ_u ^ 2 * Real.exp (-2 * max s 0) := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hq_nn]
      exact (mul_le_of_le_one_right hq_nn hk_le).trans hq_le
    fin_cases i
    · dsimp [g]; rwa [abs_of_nonneg hq_nn]
    · exact hneg
    · exact hneg
    · dsimp [g]; rw [abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (sq_nonneg (κ (max s 0)))]
      exact (mul_le_of_le_one_right hq_nn hk_sq).trans hq_le
  let G : Fin 4 → ℝ → ℝ := fun i t ↦ ∫ s in (0 : ℝ)..t, g i s
  have hG_deriv : ∀ (i : Fin 4) (t : ℝ), HasDerivAt (G i) (g i t) t :=
    fun i t ↦ hasDerivAt_integral_of_continuous (hg_cont i) t
  have hG_cont : ∀ i : Fin 4, Continuous (G i) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv i t).continuousAt
  have hG_bdd : ∀ (i : Fin 4) {t : ℝ}, 0 ≤ t → |G i t| ≤ δ_u ^ 2 := fun i {t} ht ↦ by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; simpa [max_eq_left hs.1.le] using hg_bdd i s)
      ((by fun_prop : Continuous fun s ↦ δ_u ^ 2 * Real.exp (-2 * s)).intervalIntegrable 0 t)).trans
      (integral_exp_neg2_mul_le (sq_nonneg δ_u) ht)
  let u : ℝ → ℝ → ℝ := fun x t ↦ δ_u * Real.exp (-t) * cePsi x
  let u_x : ℝ → ℝ → ℝ := fun x t ↦ δ_u * Real.exp (-t) * cePsiDeriv x
  let u_t : ℝ → ℝ → ℝ := fun x t ↦ -δ_u * Real.exp (-t) * cePsi x
  let w : ℝ → ℝ → ℝ := fun x t ↦ δ_u * Real.exp (-t) * (cePsi x - κ t * ceBigPsi x)
  let w_x : ℝ → ℝ → ℝ := fun x t ↦ δ_u * Real.exp (-t) * (cePsiDeriv x - κ t * cePsi x)
  let w_t : ℝ → ℝ → ℝ := fun x t ↦
    -δ_u * Real.exp (-t) * (cePsi x - κ t * ceBigPsi x) - δ_u * Real.exp (-t) * κ' t * ceBigPsi x
  let βhat : ℝ → ℝ → ℝ := fun x t ↦ ∑ i : Fin 4, G i t * cePhi i x
  let βhat_t : ℝ → ℝ → ℝ := fun x t ↦ ∑ i : Fin 4, g i t * cePhi i x
  let khat : ℝ → ℝ → ℝ := fun _ t ↦ κ t
  let khat_t : ℝ → ℝ → ℝ := fun _ t ↦ κ' t
  let sensors₁ : Fin 1 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  let V'₀ : ℝ := (-C₀ + S₀ * A) / (1 + δ_u ^ 2 * ceQ₀)
  have hβhat0_eq : ∀ t ≥ 0, βhat 0 t = b₀ t := fun t ht ↦ by
    dsimp [βhat]
    have hsum : (∑ i : Fin 4, G i t * cePhi i 0) =
        ∫ s in (0 : ℝ)..t, ∑ i : Fin 4, g i s * cePhi i 0 := by
      rw [intervalIntegral_sum4 fun i ↦ (hg_cont i).mul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_mul_const _ _).symm
    rw [hsum, (hb₀_ode t ht).1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp only [Fin.sum_univ_four, g, cePhi, q, ceF₀, κ, max_eq_left hs.1,
      Fin.reduceEq, ↓reduceIte, Real.exp_zero, one_mul]
    dsimp [cePsi, ceBigPsi]; ring
  have hw_l2 : ∀ t, weightedL2Sq01 1 (fun x ↦ w x t) =
      δ_u ^ 2 * Real.exp (-2 * t) * ceQpoly (κ t) := fun t ↦ by
    have heq : (fun y ↦ Real.exp (1 * y) * (w y t) ^ 2) = fun y ↦
        (δ_u ^ 2 * Real.exp (-2 * t)) * (Real.exp (1 * y) * (cePsi y - κ t * ceBigPsi y) ^ 2) := by
      have hexp2 : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      ext y; dsimp [w]; rw [mul_pow, mul_pow, hexp2]; ring
    rw [weightedL2Sq01_apply, heq, intervalIntegral.integral_const_mul, ← weightedL2Sq01_apply,
      ceQpoly_eq]
  have hV'_pos : 0 < V'₀ := by
    have hnum : 1 ≤ -C₀ + S₀ * A := by
      have : S₀ * A = |C₀| + 1 := mul_div_cancel₀ _ hS₀_pos.ne'
      linarith [le_abs_self C₀]
    exact div_pos (by linarith) (by positivity)
  refine ⟨ε, γ, M, K, 1, 1, 1, 0, sensors₁, sensors₁, counterexampleDK ε A, counterexampleDK1,
    ceBeta, u, w, βhat, βhat_t, u_x, u_t, w_x, w_t, khat, khat_t, V'₀,
    hε_pos, hε_lt, hγ_pos, hγ_lt, hM_pos, hK_pos,
    DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
    DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length ..,
    DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
    DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length ..,
    fun α hα α₁ hα₁ x hx ↦ ce_dk_pair_approx hε_pos hM_pos.le hM_le1 hM_ker hα hα₁ hx _ _,
    continuous_ceBeta.continuousOn, fun x hx ↦ (ceProfile_bounds hx).2.2,
    fun x hx y hy ↦ (ceBeta_lip hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left 12 _) (abs_nonneg _)),
    fun x _ ↦ by simp [βhat, G], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hV'_pos, ?_⟩
  · intro t ht
    have h1 := (ce_lin_comb_mem hδu_pos hδu_le1 hδu_sq (le_max_right 12 _) (fun i ↦ G i t)
      fun i ↦ hG_bdd i ht).1
    have h2 := (ce_lin_comb_mem hδu_pos hδu_le1 hδu_sq (le_max_right 12 _) (fun i ↦ g i t)
      fun i ↦ (hg_bdd i t).trans (mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])))).1
    refine ⟨_, _, h1, h2, fun _ ↦ ⟨rfl, rfl⟩, fun x _ ↦ ?_⟩
    rw [counterexampleDK_evalScalar]
    have hs0 : DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors₁ j).1)
        (fun z ↦ extend01 ⟨fun y : Icc (0 : ℝ) 1 ↦ βhat y.1 t,
          continuous_sum_finset _ fun i _ ↦
            continuous_const.mul ((continuous_cePhi i).comp continuous_subtype_val)⟩ (z 0)) 0 =
        b₀ t := by simp [sensors₁, hβhat0_eq t ht]
    rw [hs0]; rfl
  · exact fun x hx t ht ↦ ((ce_lin_comb_mem hδu_pos hδu_le1 hδu_sq (le_max_right 12 _)
      (fun i ↦ G i t) fun i ↦ hG_bdd i ht).2 x hx).trans (by linarith)
  · exact (Continuous.mul (continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg))
      (continuous_cePsi.comp continuous_fst)).continuousOn
  · exact (Continuous.mul (continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg))
      ((continuous_cePsi.comp continuous_fst).sub
        ((hκ_cont.comp continuous_snd).mul
          (continuous_ceBigPsi.comp continuous_fst)))).continuousOn
  · exact (continuous_sum_finset _ fun i _ ↦
      ((hG_cont i).comp continuous_snd).mul ((continuous_cePhi i).comp continuous_fst)).continuousOn
  · intro x _ t ht
    refine ⟨(hasDerivAt_cePsi x).const_mul _, ?_, ?_, ?_, ?_, (hκ_deriv t ht).hasDerivWithinAt⟩
    · exact (((((hasDerivAt_id t).neg).exp).const_mul δ_u).mul_const (cePsi x)).congr_deriv
        (by dsimp [u_t]; ring) |>.hasDerivWithinAt
    · exact ((hasDerivAt_cePsi x).sub ((hasDerivAt_ceBigPsi x).const_mul (κ t))).const_mul _
    · exact ((((((hasDerivAt_id t).neg).exp).const_mul δ_u).mul
        ((hasDerivAt_const t (cePsi x)).sub ((hκ_deriv t ht).mul_const (ceBigPsi x)))).congr_deriv
        (by dsimp [w_t]; ring)).hasDerivWithinAt
    · exact (HasDerivAt.fun_sum fun i _ ↦ (hG_deriv i t).mul_const (cePhi i x)).hasDerivWithinAt
  · intro x _ t _; dsimp [u_t, u_x, u, ceBeta, cePsi, cePsiDeriv]; ring
  · intro t _
    have hu1 : u 1 t = 0 := by dsimp [u, cePsi]; ring
    have hint : ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t =
        (κ t * δ_u * Real.exp (-t)) * ∫ y in (0 : ℝ)..1, cePsi y := by
      rw [show (fun y ↦ khat (1 - y) t * u y t) = fun y ↦ (κ t * δ_u * Real.exp (-t)) * cePsi y
        from funext fun y ↦ by dsimp [khat, u]; ring, intervalIntegral.integral_const_mul]
    rw [hu1, hint, integral_cePsi 1]; dsimp [ceBigPsi]; ring
  · intro x hx t _
    rw [backsteppingOp_apply, show (fun y ↦ khat y t) = fun _ ↦ κ t from rfl,
      halfLineConv_const_left (κ t) _ hx.1]
    have hint : ∫ y in (0 : ℝ)..x, u y t = δ_u * Real.exp (-t) * ceBigPsi x := by
      dsimp [u]; rw [intervalIntegral.integral_const_mul, integral_cePsi]
    rw [hint]; dsimp [w, u]; ring
  · intro t _; dsimp [w, cePsi, ceBigPsi]; ring
  · intro x hx t ht
    exact ce_w_pde_eq hx
      (continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_cePhi i)).continuousOn
  · intro x hx t ht; dsimp only
    have hb_lt : |βhat x t| < 7 :=
      ((ce_lin_comb_mem hδu_pos hδu_le1 hδu_sq (le_max_right 12 _) (fun i ↦ G i t)
        fun i ↦ hG_bdd i ht).2 x hx).trans_lt (by linarith)
    have hproj : ∀ a, projOp 7 a (βhat x t) = a := fun a ↦ by
      rw [projOp_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hb_lt)
    have hw0 : w 0 t = δ_u * Real.exp (-t) := by dsimp [w, cePsi, ceBigPsi]; ring
    have hexp2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hadj : adjConv01 (fun _ ↦ κ t) (fun y ↦ Real.exp (1 * y) * w y t) x =
        δ_u * Real.exp (-t) * (κ t * cePhi 2 x - (κ t) ^ 2 * cePhi 3 x) := by
      have hc1 : Continuous fun y ↦ Real.exp y * cePsi y :=
        Real.continuous_exp.mul continuous_cePsi
      have hc2 : Continuous fun y ↦ κ t * (Real.exp y * ceBigPsi y) :=
        (Real.continuous_exp.mul continuous_ceBigPsi).const_mul _
      rw [adjConv01_apply, intervalIntegral.integral_const_mul]
      rw [show (fun y ↦ Real.exp (1 * y) * w y t) = fun y ↦ δ_u * Real.exp (-t) *
          ((Real.exp y * cePsi y) - κ t * (Real.exp y * ceBigPsi y)) from
          funext fun y ↦ by dsimp [w]; rw [one_mul]; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc1.intervalIntegrable x 1) (hc2.intervalIntegrable x 1),
        intervalIntegral.integral_const_mul]
      dsimp [cePhi]; ring
    rw [hproj, hw_l2 t, show (fun y ↦ khat y t) = fun _ ↦ κ t from rfl, hadj, hw0, one_mul]
    simp only [βhat_t, Fin.sum_univ_four, g, cePhi, q, max_eq_left ht, Fin.reduceEq, ↓reduceIte]
    dsimp [w, cePhi]; rw [hexp2]; ring
  · have hlog_deriv : HasDerivAt
        (fun t ↦ (1 / 2) * Real.log (1 + weightedL2Sq01 1 (fun x ↦ w x t)))
        ((-δ_u ^ 2 * ceQ₀ + (1 / 2) * δ_u ^ 2 * ceQ₂ * κ' 0) / (1 + δ_u ^ 2 * ceQ₀)) 0 := by
      rw [show (fun t ↦ (1 / 2) * Real.log (1 + weightedL2Sq01 1 (fun x ↦ w x t))) =
          fun t ↦ (1 / 2) * Real.log (1 + δ_u ^ 2 * Real.exp (-2 * t) * ceQpoly (κ t)) from
          funext fun t ↦ by rw [hw_l2 t]]
      exact hasDerivAt_ce_log_W hκ_zero (hκ_deriv 0 le_rfl)
    have hl2_deriv : HasDerivAt (fun t ↦ (1 / (2 * γ)) * l2Sq01 (fun x ↦ ceBeta x - βhat x t))
        (-(δ_u ^ 2 * IB) / (1 + δ_u ^ 2 * ceQ₀)) 0 := by
      refine hasDerivAt_ce_l2_err hγ_pos (fun i ↦ by simp [G]) (fun i ↦ hG_deriv i 0) ?_ ?_
      · dsimp [g, q, ceQpoly]; rw [max_self, mul_zero, Real.exp_zero, hκ_zero]; ring
      · intro i hi; fin_cases i <;>
          [exact absurd rfl hi; simp [g, hκ_zero]; simp [g, hκ_zero]; simp [g, hκ_zero]]
    have hκ0v : ceKapOf ε A 0 = 0 := by rw [ceKapOf, mul_zero, Real.tanh_zero, mul_zero]
    have hF00 : ceF₀ ε γ δ_u A 0 0 = q0 := by
      dsimp [ceF₀, q0, ceQpoly]; rw [max_self, hκ0v, mul_zero, Real.exp_zero]; ring
    have hκ'0 : κ' 0 = (ε / 4) * Real.tanh 1 * q0 * A := by
      dsimp [κ']; rw [hb₀_zero, mul_zero, Real.cosh_zero, hF00]; ring
    have halg : (-δ_u ^ 2 * ceQ₀ + (1 / 2) * δ_u ^ 2 * ceQ₂ * κ' 0) / (1 + δ_u ^ 2 * ceQ₀) +
        -(δ_u ^ 2 * IB) / (1 + δ_u ^ 2 * ceQ₀) = V'₀ := by
      dsimp only [V'₀, C₀, S₀]; rw [hκ'0]; ring
    exact ((hlog_deriv.add hl2_deriv).congr_deriv halg).hasDerivWithinAt
  · have hw_nn := weightedL2Sq01_nonneg 1 (fun x ↦ w x 0)
    have h1 : 0 ≤ (1 / 4) * (weightedL2Sq01 1 (fun x ↦ w x 0) /
        (1 + weightedL2Sq01 1 (fun x ↦ w x 0))) := by positivity
    have h2 : 0 ≤ (1 / 8) * ((w 0 0) ^ 2 / (1 + weightedL2Sq01 1 (fun x ↦ w x 0))) := by positivity
    exact not_le.mpr (by linarith)

end UnrepairedLyapunovCounterexample

end Papers.arxiv_2401_07862
