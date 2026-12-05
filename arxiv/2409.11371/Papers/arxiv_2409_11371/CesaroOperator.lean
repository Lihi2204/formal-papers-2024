module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.LogGrowthSpace

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Classical and Symbol-Generalized Cesàro Operators on $H(\mathbb{D})$

This module formalizes the symbol-generalized Cesàro operator $\mathsf{C}_g$, the classical
Cesàro operator $\mathsf{C} : H(\mathbb{D}) \to H(\mathbb{D})$, its Taylor-coefficient formula,
its explicit inverse $\mathsf{C}^{-1} f(z) = (1 - z)(z f(z))'$, the Fréchet isomorphism
$\mathsf{C} : H(\mathbb{D}) \simeqL[\mathbb{C}] H(\mathbb{D})$, and the failure of
$\mathsf{C}(\mathbf{1}) \in H^\infty(\mathbb{D})$, from Sections 1–2 of José Bonet's
*Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

* `cesaroSymbolOp`, `hasDerivAt_mul_toFunC_cesaroSymbolOp`, `mul_toFunC_cesaroSymbolOp_ofReal`:
  the symbol-generalized Cesàro operator $\mathsf{C}_g$ on $H(\mathbb{D})$.
* `logOneSubHolomorphic`, `cesaroHolomorphicCLM`, `taylorCoeff_cesaroHolomorphicCLM`:
  the classical Cesàro operator $\mathsf{C}$ on $H(\mathbb{D})$ and its Taylor series action.
* `cesaroHolomorphicInvMap`, `cesaroHolomorphicEquiv`,
  `toFunC_cesaroHolomorphicCLM_one_of_ne_zero`, `cesaro_one_notMem_boundedHolomorphic`:
  Fréchet automorphism $\mathsf{C} : H(\mathbb{D}) \simeqL[\mathbb{C}] H(\mathbb{D})$ and
  $\mathsf{C}(\mathbf{1}) \notin H^\infty(\mathbb{D})$.

## Source correspondence

* `main.tex`, Section 1 (lines 193–203) and Section 2
  (lines 285–286, 319): definition, Taylor series, Fréchet isomorphism, and inverse of $\mathsf{C}$
  on $H(\mathbb{D})$, and $\mathsf{C}(\mathbf{1}) \notin H^\infty(\mathbb{D})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### The symbol-generalized Cesàro operator $\mathsf{C}_g$ on $H(\mathbb{D})$ -/

section CesaroSymbolOp

private lemma norm_ofReal_mul_lt' {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    ‖(t : ℂ) * z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

/-- Holomorphicity on $\mathbb{D}$ of the product $f(z) g'(z)$. -/
theorem differentiableOn_mul_deriv_toFunC (g f : HolomorphicOnDisc) :
    DifferentiableOn ℂ (fun z : ℂ ↦ toFunC f z * deriv (toFunC g) z) (ball (0 : ℂ) 1) :=
  (differentiableOn_toFunC f).mul ((differentiableOn_toFunC g).deriv isOpen_ball)

/-- The symbol-generalized Cesàro operator $\mathsf{C}_g : H(\mathbb{D}) \to H(\mathbb{D})$,
defined for $g \in H(\mathbb{D})$ by
$(\mathsf{C}_g f)(z) = \frac{1}{z}\int_0^z f(\zeta) g'(\zeta)\,d\zeta$
for $z \ne 0$ and $(\mathsf{C}_g f)(0) = f(0) g'(0)$. -/
noncomputable def cesaroSymbolOp (g : HolomorphicOnDisc) :
    HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc :=
  let toLin : HolomorphicOnDisc →ₗ[ℂ] HolomorphicOnDisc :=
    { toFun := fun f ↦ ofHolomorphicOn
        (fun z ↦ ∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) * deriv (toFunC g) ((t : ℂ) * z))
        (differentiableOn_radialIntegral (differentiableOn_mul_deriv_toFunC g f))
      map_add' := fun f₁ f₂ ↦ by
        ext z hz
        rw [toFunC_add]
        simp only [toFunC_ofHolomorphicOn _ _ hz]
        have hcont : ∀ h : HolomorphicOnDisc, ContinuousOn
            (fun t : ℝ ↦ toFunC h ((t : ℂ) * z) * deriv (toFunC g) ((t : ℂ) * z)) (Icc 0 1) :=
          fun h ↦ (differentiableOn_mul_deriv_toFunC g h).continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun t ht ↦ mem_ball_zero_iff.mpr (norm_ofReal_mul_lt' ht hz)
        simp_rw [toFunC_add, add_mul]
        exact intervalIntegral.integral_add ((hcont f₁).intervalIntegrable_of_Icc zero_le_one)
          ((hcont f₂).intervalIntegrable_of_Icc zero_le_one)
      map_smul' := fun c f ↦ by
        ext z hz
        rw [RingHom.id_apply, toFunC_smul]
        simp only [toFunC_ofHolomorphicOn _ _ hz, toFunC_smul, mul_assoc,
          intervalIntegral.integral_const_mul] }
  { toLinearMap := toLin
    cont := continuous_radialIntegral_op
      ((differentiableOn_toFunC g).deriv isOpen_ball).continuousOn
      toLin fun f z hz ↦ toFunC_ofHolomorphicOn _ _ hz }

/-- Pointwise evaluation formula for `cesaroSymbolOp g f` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_cesaroSymbolOp (g f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroSymbolOp g f) z =
      ∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) * deriv (toFunC g) ((t : ℂ) * z) :=
  toFunC_ofHolomorphicOn _ _ hz

/-- Value of `cesaroSymbolOp g f` at the origin: $(\mathsf{C}_g f)(0) = f(0) g'(0)$. -/
theorem toFunC_cesaroSymbolOp_zero (g f : HolomorphicOnDisc) :
    toFunC (cesaroSymbolOp g f) 0 = toFunC f 0 * deriv (toFunC g) 0 := by
  rw [toFunC_cesaroSymbolOp g f (by simp)]
  simp

/-- Derivative relation $\frac{d}{dz}(z (\mathsf{C}_g f)(z)) = f(z) g'(z)$ for $z \in \mathbb{D}$.
-/
theorem hasDerivAt_mul_toFunC_cesaroSymbolOp (g f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * toFunC (cesaroSymbolOp g f) w)
      (toFunC f z * deriv (toFunC g) z) z := by
  have heq : (fun w : ℂ ↦ w * toFunC (cesaroSymbolOp g f) w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ w * ∫ t in (0 : ℝ)..1,
        toFunC f ((t : ℂ) * w) * deriv (toFunC g) ((t : ℂ) * w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [toFunC_cesaroSymbolOp g f (mem_ball_zero_iff.mp hw)]
  exact (hasDerivAt_mul_radialIntegral
    (differentiableOn_mul_deriv_toFunC g f) hz).congr_of_eventuallyEq heq

/-- Real-interval integral identity $x (\mathsf{C}_g f)(x) = \int_0^x f(s) g'(s)\,ds$ for
$x \in (-1, 1)$. -/
theorem mul_toFunC_cesaroSymbolOp_ofReal (g f : HolomorphicOnDisc) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) * toFunC (cesaroSymbolOp g f) (x : ℂ) =
      ∫ s in (0 : ℝ)..x, toFunC f (s : ℂ) * deriv (toFunC g) (s : ℂ) := by
  have hx1 : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  rw [toFunC_cesaroSymbolOp g f hx1]
  exact mul_radialIntegral_ofReal (fun s : ℂ ↦ toFunC f s * deriv (toFunC g) s) x

end CesaroSymbolOp

/-! ### The classical Cesàro operator $\mathsf{C}$ on $H(\mathbb{D})$ -/

section ClassicalCesaroOnDisc

/-- The logarithmic symbol $g(z) = -\log(1 - z)$ in $H(\mathbb{D})$, satisfying
$g'(z) = (1 - z)^{-1}$. -/
noncomputable def logOneSubHolomorphic : HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ -Complex.log (1 - z)) fun z hz ↦ by
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) z :=
      ((differentiableAt_const 1).sub differentiableAt_id).clog
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    exact hlog.neg.differentiableWithinAt

/-- Pointwise evaluation of `logOneSubHolomorphic` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_logOneSubHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC logOneSubHolomorphic z = -Complex.log (1 - z) :=
  toFunC_ofHolomorphicOn _ _ hz

/-- Complex derivative of `toFunC logOneSubHolomorphic` at any point of $\mathbb{D}$. -/
theorem hasDerivAt_logOneSubHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (toFunC logOneSubHolomorphic) (1 - z)⁻¹ z := by
  have heq : toFunC logOneSubHolomorphic =ᶠ[𝓝 z] fun w : ℂ ↦ -Complex.log (1 - w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact toFunC_logOneSubHolomorphic (mem_ball_zero_iff.mp hw)
  have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 := (h1.clog (one_sub_mem_slitPlane_of_norm_lt_one hz)).neg
  have hval : -((-1 : ℂ) / (1 - z)) = (1 - z)⁻¹ := by ring
  rw [hval] at h2
  exact h2.congr_of_eventuallyEq heq

/-- Value of `deriv (toFunC logOneSubHolomorphic)` on $\mathbb{D}$: $g'(z) = (1 - z)^{-1}$. -/
@[simp, grind =]
theorem deriv_toFunC_logOneSubHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (toFunC logOneSubHolomorphic) z = (1 - z)⁻¹ :=
  (hasDerivAt_logOneSubHolomorphic hz).deriv

/-- The classical Cesàro operator $\mathsf{C} : H(\mathbb{D}) \to H(\mathbb{D})$, given by
$(\mathsf{C} f)(z) = \frac{1}{z}\int_0^z \frac{f(\zeta)}{1 - \zeta}\,d\zeta$ for $z \ne 0$ and
$(\mathsf{C} f)(0) = f(0)$. -/
noncomputable def cesaroHolomorphicCLM : HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc :=
  cesaroSymbolOp logOneSubHolomorphic

/-- Definitional unfolding of `cesaroHolomorphicCLM` as a symbol-generalized Cesàro operator. -/
theorem cesaroHolomorphicCLM_eq_cesaroSymbolOp :
    cesaroHolomorphicCLM = cesaroSymbolOp logOneSubHolomorphic := rfl

/-- Pointwise evaluation formula for `cesaroHolomorphicCLM f` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_cesaroHolomorphicCLM (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroHolomorphicCLM f) z =
      ∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := by
  rw [cesaroHolomorphicCLM_eq_cesaroSymbolOp, toFunC_cesaroSymbolOp _ f hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have htz : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  rw [deriv_toFunC_logOneSubHolomorphic htz, div_eq_mul_inv]

/-- Value of `cesaroHolomorphicCLM f` at the origin: $(\mathsf{C} f)(0) = f(0)$. -/
theorem toFunC_cesaroHolomorphicCLM_zero (f : HolomorphicOnDisc) :
    toFunC (cesaroHolomorphicCLM f) 0 = toFunC f 0 := by
  rw [cesaroHolomorphicCLM_eq_cesaroSymbolOp, toFunC_cesaroSymbolOp_zero,
    deriv_toFunC_logOneSubHolomorphic (by simp), sub_zero, inv_one, mul_one]

/-- Derivative relation $\frac{d}{dz}(z (\mathsf{C} f)(z)) = \frac{f(z)}{1 - z}$ for
$z \in \mathbb{D}$. -/
theorem hasDerivAt_mul_toFunC_cesaroHolomorphicCLM (f : HolomorphicOnDisc) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * toFunC (cesaroHolomorphicCLM f) w) (toFunC f z / (1 - z)) z := by
  have h := hasDerivAt_mul_toFunC_cesaroSymbolOp logOneSubHolomorphic f hz
  rw [deriv_toFunC_logOneSubHolomorphic hz, ← div_eq_mul_inv] at h
  exact h

/-- Real-interval integral identity $x (\mathsf{C} f)(x) = \int_0^x \frac{f(s)}{1 - s}\,ds$ for
$x \in (-1, 1)$. -/
theorem mul_toFunC_cesaroHolomorphicCLM_ofReal (f : HolomorphicOnDisc) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) * toFunC (cesaroHolomorphicCLM f) (x : ℂ) =
      ∫ s in (0 : ℝ)..x, toFunC f (s : ℂ) / (1 - (s : ℂ)) := by
  rw [cesaroHolomorphicCLM_eq_cesaroSymbolOp, mul_toFunC_cesaroSymbolOp_ofReal _ f hx]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_abs : |s| < 1 := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0] at hs
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt hx.2
    · rw [uIcc_of_ge hx0.le] at hs
      rw [abs_of_nonpos hs.2]
      linarith [hx.1, hs.1]
  have hs1 : ‖(s : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [deriv_toFunC_logOneSubHolomorphic hs1, div_eq_mul_inv]

private lemma iteratedDeriv_id_mul_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (m : ℕ) :
    iteratedDeriv (m + 1) (fun w : ℂ ↦ w * φ w) 0 =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m φ 0 := by
  have h1 : ContDiffAt ℂ (m + 1) (fun w : ℂ ↦ w) 0 := contDiffAt_id
  have h2 : ContDiffAt ℂ (m + 1) φ 0 := hφ.contDiffAt.of_le le_top
  change iteratedDeriv (m + 1) ((fun w : ℂ ↦ w) * φ) 0 = _
  rw [iteratedDeriv_mul h1 h2]
  dsimp only
  have hsplit : ∀ i ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ w) 0 *
        iteratedDeriv (m + 1 - i) φ 0 =
      if i = 1 then ((m + 1 : ℕ) : ℂ) * iteratedDeriv m φ 0 else 0 := by
    intro i _
    rw [iteratedDeriv_fun_id_zero]
    split_ifs with hi
    · subst hi
      simp [Nat.choose_one_right]
    · simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
  simp [Finset.mem_range]

private lemma iteratedDeriv_one_sub_mul_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun w : ℂ ↦ (1 - w) * φ w) 0 =
      iteratedDeriv (n + 1) φ 0 - ((n + 1 : ℕ) : ℂ) * iteratedDeriv n φ 0 := by
  have h1 : ContDiffAt ℂ (n + 1) (fun w : ℂ ↦ (1 : ℂ) - w) 0 :=
    (contDiffAt_const.sub contDiffAt_id)
  have h2 : ContDiffAt ℂ (n + 1) φ 0 := hφ.contDiffAt.of_le le_top
  change iteratedDeriv (n + 1) ((fun w : ℂ ↦ (1 : ℂ) - w) * φ) 0 = _
  rw [iteratedDeriv_mul h1 h2]
  dsimp only
  have hder : ∀ i : ℕ, iteratedDeriv i (fun w : ℂ ↦ (1 : ℂ) - w) 0 =
      if i = 0 then 1 else if i = 1 then -1 else 0 := fun i ↦ by
    rcases i with _ | _ | k
    · simp
    · simp [iteratedDeriv_one]
    · rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd1 : deriv (fun w : ℂ ↦ (1 : ℂ) - w) = fun _ ↦ -1 := funext fun w ↦
        ((hasDerivAt_id w).const_sub (1 : ℂ)).deriv
      rw [hd1]
      have hd2 : deriv (fun _ : ℂ ↦ (-1 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd2, iteratedDeriv_const]
      simp
  have hsum : ∀ i ∈ Finset.range (n + 1 + 1),
      ((n + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ (1 : ℂ) - w) 0 *
        iteratedDeriv (n + 1 - i) φ 0 =
      if i = 0 then iteratedDeriv (n + 1) φ 0
      else if i = 1 then -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n φ 0) else 0 := by
    intro i _
    rw [hder i]
    split_ifs with h0 h1'
    · subst h0; simp
    · subst h1'; simp [Nat.choose_one_right]; ring
    · simp
  rw [Finset.sum_congr rfl hsum, show n + 1 + 1 = n + 2 from rfl,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hrem : ∑ k ∈ Finset.range n,
      (if k + 1 + 1 = 1 then -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n φ 0) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ by omega
  rw [hrem, zero_add]
  ring

/-- Taylor-coefficient formula for the classical Cesàro operator:
$\widehat{\mathsf{C} f}(n) = \frac{1}{n + 1}\sum_{k=0}^n \widehat{f}(k)$ for all $n \in \mathbb{N}$.
-/
theorem taylorCoeff_cesaroHolomorphicCLM (f : HolomorphicOnDisc) (n : ℕ) :
    taylorCoeff (cesaroHolomorphicCLM f) n =
      (∑ k ∈ Finset.range (n + 1), taylorCoeff f k) / ((n + 1 : ℕ) : ℂ) := by
  let g := cesaroHolomorphicCLM f
  let H : ℂ → ℂ := fun w ↦ w * toFunC g w
  let F : ℂ → ℂ := deriv H
  have hHF : ∀ w ∈ ball (0 : ℂ) 1, (1 - w) * F w = toFunC f w := fun w hw ↦ by
    have hd := (hasDerivAt_mul_toFunC_cesaroHolomorphicCLM f (mem_ball_zero_iff.mp hw)).deriv
    change F w = toFunC f w / (1 - w) at hd
    rw [hd, mul_div_cancel₀ _ (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hw))]
  have hH_an : AnalyticAt ℂ H 0 :=
    analyticAt_id.mul (analyticAt_toFunC g (by simp))
  have hF_an : AnalyticAt ℂ F 0 := hH_an.deriv
  have hrec : ∀ m : ℕ, ((m + 2 : ℕ) : ℂ) * taylorCoeff g (m + 1) =
      ((m + 1 : ℕ) : ℂ) * taylorCoeff g m + taylorCoeff f (m + 1) := by
    intro m
    have heq_f : toFunC f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (1 - w) * F w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      exact (hHF w hw).symm
    have hiter_f := heq_f.iteratedDeriv_eq (m + 1)
    rw [iteratedDeriv_one_sub_mul_zero hF_an m] at hiter_f
    have hF_m : iteratedDeriv m F 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (toFunC g) 0 := by
      change iteratedDeriv m (deriv H) 0 = _
      rw [← iteratedDeriv_succ']
      exact iteratedDeriv_id_mul_zero (analyticAt_toFunC g (by simp)) m
    have hF_m1 : iteratedDeriv (m + 1) F 0 =
        ((m + 2 : ℕ) : ℂ) * iteratedDeriv (m + 1) (toFunC g) 0 := by
      change iteratedDeriv (m + 1) (deriv H) 0 = _
      rw [← iteratedDeriv_succ']
      exact iteratedDeriv_id_mul_zero (analyticAt_toFunC g (by simp)) (m + 1)
    rw [hF_m, hF_m1] at hiter_f
    have hfac : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [taylorCoeff_def, taylorCoeff_def, taylorCoeff_def, hiter_f, Nat.factorial_succ,
      Nat.cast_mul]
    push_cast
    field_simp [hfac, hm1_ne]
    ring
  have hsum_eq : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) * taylorCoeff g m =
      ∑ k ∈ Finset.range (m + 1), taylorCoeff f k := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton]
      rw [taylorCoeff_def, taylorCoeff_def, iteratedDeriv_zero, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, div_one]
      exact toFunC_cesaroHolomorphicCLM_zero f
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, ← hrec m]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← hsum_eq n, mul_div_cancel_left₀ _ hn1]

/-- Explicit inverse $(\mathsf{C}^{-1} f)(z) = (1 - z) (z f(z))'$ on $H(\mathbb{D})$. -/
noncomputable def cesaroHolomorphicInvMap (f : HolomorphicOnDisc) : HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ (1 - z) * deriv (fun w : ℂ ↦ w * toFunC f w) z)
    (((differentiable_const 1).sub differentiable_id).differentiableOn.mul
      (((differentiable_id.differentiableOn.mul (differentiableOn_toFunC f))).deriv isOpen_ball))

/-- Pointwise evaluation of `cesaroHolomorphicInvMap f` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_cesaroHolomorphicInvMap (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroHolomorphicInvMap f) z = (1 - z) * deriv (fun w : ℂ ↦ w * toFunC f w) z :=
  toFunC_ofHolomorphicOn _ _ hz

/-- Left inverse identity $\mathsf{C}^{-1}(\mathsf{C} f) = f$ on $H(\mathbb{D})$. -/
theorem cesaroHolomorphicInvMap_cesaroHolomorphicCLM (f : HolomorphicOnDisc) :
    cesaroHolomorphicInvMap (cesaroHolomorphicCLM f) = f := by
  ext z hz
  rw [toFunC_cesaroHolomorphicInvMap _ hz,
    (hasDerivAt_mul_toFunC_cesaroHolomorphicCLM f hz).deriv,
    mul_div_cancel₀ _ (one_sub_ne_zero_of_norm_lt_one hz)]

/-- Right inverse identity $\mathsf{C}(\mathsf{C}^{-1} f) = f$ on $H(\mathbb{D})$. -/
theorem cesaroHolomorphicCLM_cesaroHolomorphicInvMap (f : HolomorphicOnDisc) :
    cesaroHolomorphicCLM (cesaroHolomorphicInvMap f) = f := by
  let g := cesaroHolomorphicCLM (cesaroHolomorphicInvMap f)
  let D : ℂ → ℂ := fun w ↦ w * toFunC g w - w * toFunC f w
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    (differentiable_id.differentiableOn.mul (differentiableOn_toFunC g)).sub
      (differentiable_id.differentiableOn.mul (differentiableOn_toFunC f))
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hg_at := hasDerivAt_mul_toFunC_cesaroHolomorphicCLM (cesaroHolomorphicInvMap f) hw1
    rw [toFunC_cesaroHolomorphicInvMap f hw1,
      mul_div_cancel_left₀ _ (one_sub_ne_zero_of_norm_lt_one hw1)] at hg_at
    have hf_at : HasDerivAt (fun u : ℂ ↦ u * toFunC f u)
        (deriv (fun u : ℂ ↦ u * toFunC f u) w) w :=
      ((differentiable_id.differentiableOn.mul (differentiableOn_toFunC f)).differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt
    exact (hg_at.sub hf_at).deriv.trans (sub_self _)
  ext z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [toFunC_cesaroHolomorphicCLM_zero, toFunC_cesaroHolomorphicInvMap f (by simp)]
    have hfat := (differentiableOn_toFunC f).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hprod : HasDerivAt (fun w : ℂ ↦ w * toFunC f w)
        (1 * toFunC f 0 + 0 * deriv (toFunC f) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hfat.hasDerivAt
    rw [hprod.deriv]; ring
  · have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv (by simp [D]) hz
    exact mul_left_cancel₀ hz0 (sub_eq_zero.mp hDz)

/-- The classical Cesàro operator $\mathsf{C} : H(\mathbb{D}) \to H(\mathbb{D})$ is bijective. -/
theorem bijective_cesaroHolomorphicCLM : Function.Bijective cesaroHolomorphicCLM :=
  ⟨Function.LeftInverse.injective cesaroHolomorphicInvMap_cesaroHolomorphicCLM,
    Function.RightInverse.surjective cesaroHolomorphicCLM_cesaroHolomorphicInvMap⟩

/-- The classical Cesàro operator $\mathsf{C}$ as a Fréchet-space automorphism
$H(\mathbb{D}) \simeqL[\mathbb{C}] H(\mathbb{D})$. -/
noncomputable def cesaroHolomorphicEquiv : HolomorphicOnDisc ≃L[ℂ] HolomorphicOnDisc :=
  let _ : FirstCountableTopology HolomorphicOnDisc :=
    isFrechetSpace_holomorphicOnDisc.firstCountableTopology
  let _ : BaireSpace HolomorphicOnDisc := isFrechetSpace_holomorphicOnDisc.baireSpace
  let _ : IsFrechetSpace ℂ HolomorphicOnDisc := isFrechetSpace_holomorphicOnDisc
  let hnm : ¬ IsMeagre (Set.range cesaroHolomorphicCLM) := by
    rw [bijective_cesaroHolomorphicCLM.surjective.range_eq]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  let hopen : IsOpenMap cesaroHolomorphicCLM :=
    cesaroHolomorphicCLM.isOpenMap_of_not_isMeagre_range_frechet hnm
  let eLin := LinearEquiv.ofBijective cesaroHolomorphicCLM.toLinearMap
    bijective_cesaroHolomorphicCLM
  { toLinearEquiv := eLin
    continuous_toFun := cesaroHolomorphicCLM.continuous
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      change IsOpen (eLin.symm ⁻¹' U)
      have him : eLin.symm ⁻¹' U = cesaroHolomorphicCLM '' U := by
        ext y; simp only [mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨eLin.symm y, hy, eLin.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using (eLin.symm_apply_apply x).symm ▸ hx)⟩
      rw [him]; exact hopen U hU }

/-- Underlying continuous linear map of `cesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem cesaroHolomorphicEquiv_toContinuousLinearMap :
    (cesaroHolomorphicEquiv : HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc) =
      cesaroHolomorphicCLM := by
  ext f; rfl

/-- Forward evaluation of `cesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem cesaroHolomorphicEquiv_apply (f : HolomorphicOnDisc) :
    cesaroHolomorphicEquiv f = cesaroHolomorphicCLM f := rfl

/-- Inverse evaluation of `cesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem cesaroHolomorphicEquiv_symm_apply (f : HolomorphicOnDisc) :
    cesaroHolomorphicEquiv.symm f = cesaroHolomorphicInvMap f := by
  apply bijective_cesaroHolomorphicCLM.injective
  calc cesaroHolomorphicCLM (cesaroHolomorphicEquiv.symm f)
      = cesaroHolomorphicEquiv (cesaroHolomorphicEquiv.symm f) := rfl
    _ = f := cesaroHolomorphicEquiv.apply_symm_apply f
    _ = cesaroHolomorphicCLM (cesaroHolomorphicInvMap f) :=
        (cesaroHolomorphicCLM_cesaroHolomorphicInvMap f).symm

/-- Explicit formula for $\mathsf{C}(\mathbf{1})$: for $z \in \mathbb{D} \setminus \{0\}$,
$(\mathsf{C}\mathbf{1})(z) = -\frac{\log(1 - z)}{z}$, and $(\mathsf{C}\mathbf{1})(0) = 1$. -/
theorem toFunC_cesaroHolomorphicCLM_one_of_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    toFunC (cesaroHolomorphicCLM 1) z = -Complex.log (1 - z) / z := by
  let D : ℂ → ℂ := fun w ↦ w * toFunC (cesaroHolomorphicCLM 1) w - toFunC logOneSubHolomorphic w
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    (differentiable_id.differentiableOn.mul
      (differentiableOn_toFunC (cesaroHolomorphicCLM 1))).sub
      (differentiableOn_toFunC logOneSubHolomorphic)
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hc := hasDerivAt_mul_toFunC_cesaroHolomorphicCLM 1 hw1
    rw [toFunC_one hw1, one_div] at hc
    have hsub := (hc.sub (hasDerivAt_logOneSubHolomorphic hw1)).deriv
    change deriv D w = (1 - w)⁻¹ - (1 - w)⁻¹ at hsub
    rw [hsub, sub_self]
  have hD0 : D 0 = 0 := by
    dsimp [D]
    rw [zero_mul, zero_sub, toFunC_logOneSubHolomorphic (by simp), sub_zero, Complex.log_one]
    simp
  have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv hD0 hz
  have hmul : z * toFunC (cesaroHolomorphicCLM 1) z = -Complex.log (1 - z) := by
    rw [sub_eq_zero.mp hDz, toFunC_logOneSubHolomorphic hz]
  exact (eq_div_iff hz0).mpr (by rw [mul_comm, hmul])

/-- Piecewise formula for $\mathsf{C}(\mathbf{1})$ on $\mathbb{D}$. -/
theorem toFunC_cesaroHolomorphicCLM_one {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroHolomorphicCLM 1) z =
      if z = 0 then 1 else -Complex.log (1 - z) / z := by
  split_ifs with hz0
  · subst hz0
    rw [toFunC_cesaroHolomorphicCLM_zero, toFunC_one (by simp)]
  · exact toFunC_cesaroHolomorphicCLM_one_of_ne_zero hz hz0

/-- $\mathsf{C}(\mathbf{1}) \notin H^\infty(\mathbb{D})$: the image of the constant function
$\mathbf{1}$ under $\mathsf{C}$ is unbounded on $\mathbb{D}$. -/
theorem cesaro_one_notMem_boundedHolomorphic :
    ∀ b : TauCeti.boundedHolomorphicFunctions ℂ unitDisc,
      boundedToHolomorphic b ≠ cesaroHolomorphicCLM 1 := by
  intro b hb
  let M : ℝ := ‖b‖ + 1
  have hM : 0 < M := by positivity
  let x : ℝ := 1 - Real.exp (-M)
  have hexp_lt : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hxnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hbd : ‖toFunC (cesaroHolomorphicCLM 1) (x : ℂ)‖ ≤ ‖b‖ := by
    rw [← hb, toFunC_boundedToHolomorphic b hxnorm]
    exact BoundedContinuousFunction.norm_coe_le_norm b.1 ⟨(x : ℂ), mem_unitDisc_iff.mpr hxnorm⟩
  have hval : toFunC (cesaroHolomorphicCLM 1) (x : ℂ) = (((M / x : ℝ) : ℂ)) := by
    rw [toFunC_cesaroHolomorphicCLM_one_of_ne_zero hxnorm (Complex.ofReal_ne_zero.mpr hx0.ne')]
    have h1x : (1 : ℂ) - (x : ℂ) = ((Real.exp (-M) : ℝ) : ℂ) := by
      dsimp [x]
      push_cast
      ring
    rw [h1x, ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    push_cast
    ring
  have hnorm_val : ‖toFunC (cesaroHolomorphicCLM 1) (x : ℂ)‖ = M / x := by
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM.le hx0.le)]
  have hge : M < M / x := (lt_div_iff₀ hx0).mpr (by nlinarith)
  linarith

end ClassicalCesaroOnDisc

end Papers.arxiv_2409_11371
