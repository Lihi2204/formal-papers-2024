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
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generalized Cesàro Operators $C_t$ on $H(\mathbb{D})$ and Discrete $C_t$

This module formalizes the definition of the generalized Cesàro operators $C_t$ ($t \in [0, 1]$)
on $H(\mathbb{D})$, their Taylor series representation via the discrete generalized Cesàro
operator, specializations $C_0$ (Hardy operator) and $C_1 = \mathsf{C}$, and the Fréchet-space
isomorphism $C_t : H(\mathbb{D}) \simeqL[\mathbb{C}] H(\mathbb{D})$ from Section 3 of José Bonet's
*Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

* `generalizedCesaroHolomorphicCLM`, `toFunC_generalizedCesaroHolomorphicCLM`,
  `toFunC_generalizedCesaroHolomorphicCLM_zero`,
  `hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM`, `toFunC_generalizedCesaro_zero`,
  `generalizedCesaroHolomorphicCLM_one`:
  the generalized Cesàro operators $C_t : H(\mathbb{D}) \to H(\mathbb{D})$ for $t \in [0, 1]$,
  their specialization to the Hardy operator $C_0$ and the classical Cesàro operator
  $C_1 = \mathsf{C}$.
* `discreteGeneralizedCesaro`, `taylorCoeff_generalizedCesaroHolomorphicCLM`:
  the discrete generalized Cesàro operator on $\mathbb{C}^{\mathbb{N}}$ and the Taylor series
  representation of $C_t f$.
* `generalizedCesaroHolomorphicInvMap`, `generalizedCesaroHolomorphicEquiv`:
  explicit inverse and Fréchet-space isomorphism
  $C_t : H(\mathbb{D}) \simeqL[\mathbb{C}] H(\mathbb{D})$ for $t \in [0, 1]$.

## Source correspondence

* `main.tex`, Section 3 (lines 434–464):
  definitions of $C_t$ and discrete $C_t$, specializations $C_0$ and $C_1 = \mathsf{C}$, and
  Proposition `from ABRrecent` part (i).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Part 1: The generalized Cesàro operators $C_t$ on $H(\mathbb{D})$ -/

section GeneralizedCesaroOnDisc

/-- For $t \in [0, 1]$ and $z \in \mathbb{D}$, $\lVert t z \rVert < 1$. -/
theorem norm_ofReal_mul_lt_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(t : ℂ) * z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

/-- For $t \in [0, 1]$ and $z \in \mathbb{D}$, $1 - t z \ne 0$. -/
theorem one_sub_ofReal_mul_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (t : ℂ) * z ≠ 0 :=
  one_sub_ne_zero_of_norm_lt_one (norm_ofReal_mul_lt_one ht hz)

/-- Holomorphicity on $\mathbb{D}$ of $z \mapsto (1 - t z)^{-1}$ for $t \in [0, 1]$. -/
theorem differentiableOn_inv_one_sub_mul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - (t : ℂ) * z)⁻¹) (ball (0 : ℂ) 1) := by
  intro z hz
  refine ((differentiableAt_const 1).sub
    ((differentiableAt_const (t : ℂ)).mul differentiableAt_id)).inv ?_
    |>.differentiableWithinAt
  exact one_sub_ofReal_mul_ne_zero ht (mem_ball_zero_iff.mp hz)

/-- Holomorphicity on $\mathbb{D}$ of $z \mapsto f(z) / (1 - t z)$ for $t \in [0, 1]$ and
$f \in H(\mathbb{D})$. -/
theorem differentiableOn_div_one_sub_mul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) :
    DifferentiableOn ℂ (fun z : ℂ ↦ toFunC f z / (1 - (t : ℂ) * z)) (ball (0 : ℂ) 1) :=
  (differentiableOn_toFunC f).div
    ((differentiable_const 1).sub ((differentiable_const (t : ℂ)).mul differentiable_id)
      |>.differentiableOn)
    fun _ hz ↦ one_sub_ofReal_mul_ne_zero ht (mem_ball_zero_iff.mp hz)

/-- The generalized Cesàro operator $C_t : H(\mathbb{D}) \to H(\mathbb{D})$ for $t \in [0, 1]$,
defined by $(C_t f)(z) = \int_0^1 \frac{f(s z)}{1 - t s z}\,ds$ on $\mathbb{D}$ (equivalently
$\frac{1}{z}\int_0^z \frac{f(\zeta)}{1 - t\zeta}\,d\zeta$ for $z \ne 0$ and $f(0)$ at $0$). -/
noncomputable def generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc :=
  let toLin : HolomorphicOnDisc →ₗ[ℂ] HolomorphicOnDisc :=
    { toFun := fun f ↦ ofHolomorphicOn
        (fun z ↦ ∫ s in (0 : ℝ)..1, toFunC f ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z)))
        (differentiableOn_radialIntegral (differentiableOn_div_one_sub_mul ht f))
      map_add' := fun f₁ f₂ ↦ by
        ext z hz
        rw [toFunC_add]
        simp only [toFunC_ofHolomorphicOn _ _ hz]
        have hcont : ∀ h : HolomorphicOnDisc, ContinuousOn
            (fun s : ℝ ↦ toFunC h ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z))) (Icc 0 1) :=
          fun h ↦ (differentiableOn_div_one_sub_mul ht h).continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun s hs ↦ mem_ball_zero_iff.mpr (norm_ofReal_mul_lt_one hs hz)
        simp_rw [toFunC_add, add_div]
        exact intervalIntegral.integral_add ((hcont f₁).intervalIntegrable_of_Icc zero_le_one)
          ((hcont f₂).intervalIntegrable_of_Icc zero_le_one)
      map_smul' := fun c f ↦ by
        ext z hz
        rw [RingHom.id_apply, toFunC_smul]
        simp only [toFunC_ofHolomorphicOn _ _ hz, toFunC_smul, mul_div_assoc,
          intervalIntegral.integral_const_mul] }
  { toLinearMap := toLin
    cont := continuous_radialIntegral_op (differentiableOn_inv_one_sub_mul ht).continuousOn toLin
      fun f z hz ↦ by
        change toFunC (ofHolomorphicOn _ _) z = _
        rw [toFunC_ofHolomorphicOn _ _ hz]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [div_eq_mul_inv] }

/-- Pointwise evaluation formula for `generalizedCesaroHolomorphicCLM` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (generalizedCesaroHolomorphicCLM t ht f) z =
      ∫ s in (0 : ℝ)..1, toFunC f ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z)) :=
  toFunC_ofHolomorphicOn _ _ hz

/-- Value of `generalizedCesaroHolomorphicCLM t ht f` at the origin: $(C_t f)(0) = f(0)$. -/
theorem toFunC_generalizedCesaroHolomorphicCLM_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) :
    toFunC (generalizedCesaroHolomorphicCLM t ht f) 0 = toFunC f 0 := by
  rw [toFunC_generalizedCesaroHolomorphicCLM t ht f (by simp)]
  simp

/-- Derivative relation $\frac{d}{dz}\bigl(z (C_t f)(z)\bigr) = \frac{f(z)}{1 - t z}$ for
$z \in \mathbb{D}$. -/
theorem hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * toFunC (generalizedCesaroHolomorphicCLM t ht f) w)
      (toFunC f z / (1 - (t : ℂ) * z)) z := by
  have heq : (fun w : ℂ ↦ w * toFunC (generalizedCesaroHolomorphicCLM t ht f) w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ w * ∫ s in (0 : ℝ)..1,
        toFunC f ((s : ℂ) * w) / (1 - (t : ℂ) * ((s : ℂ) * w)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [toFunC_generalizedCesaroHolomorphicCLM t ht f (mem_ball_zero_iff.mp hw)]
  exact (hasDerivAt_mul_radialIntegral
    (differentiableOn_div_one_sub_mul ht f) hz).congr_of_eventuallyEq heq

/-- Real-interval integral identity
$x (C_t f)(x) = \int_0^x \frac{f(s)}{1 - t s}\,ds$ for $x \in (-1, 1)$. -/
theorem mul_toFunC_generalizedCesaroHolomorphicCLM_ofReal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x : ℂ) * toFunC (generalizedCesaroHolomorphicCLM t ht f) (x : ℂ) =
      ∫ s in (0 : ℝ)..x, toFunC f (s : ℂ) / (1 - (t : ℂ) * (s : ℂ)) := by
  have hx1 : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  rw [toFunC_generalizedCesaroHolomorphicCLM t ht f hx1]
  exact mul_radialIntegral_ofReal (fun s : ℂ ↦ toFunC f s / (1 - (t : ℂ) * s)) x

/-- Specialization at $t = 0$ (the classical Hardy operator):
$(C_0 f)(z) = \int_0^1 f(s z)\,ds$ on $\mathbb{D}$. -/
theorem toFunC_generalizedCesaro_zero (ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (f : HolomorphicOnDisc)
    {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (generalizedCesaroHolomorphicCLM 0 ht f) z =
      ∫ s in (0 : ℝ)..1, toFunC f ((s : ℂ) * z) := by
  rw [toFunC_generalizedCesaroHolomorphicCLM 0 ht f hz]
  simp

/-- Derivative relation for the Hardy operator $C_0$: $\frac{d}{dz}(z (C_0 f)(z)) = f(z)$ on
$\mathbb{D}$. -/
theorem hasDerivAt_mul_toFunC_generalizedCesaro_zero (ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * toFunC (generalizedCesaroHolomorphicCLM 0 ht f) w)
      (toFunC f z) z := by
  simpa using hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM 0 ht f hz

/-- Real-interval integral identity for the Hardy operator $C_0$:
$x (C_0 f)(x) = \int_0^x f(s)\,ds$ for $x \in (-1, 1)$. -/
theorem mul_toFunC_generalizedCesaro_zero_ofReal (ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x : ℂ) * toFunC (generalizedCesaroHolomorphicCLM 0 ht f) (x : ℂ) =
      ∫ s in (0 : ℝ)..x, toFunC f (s : ℂ) := by
  simpa using mul_toFunC_generalizedCesaroHolomorphicCLM_ofReal 0 ht f hx

/-- Specialization at $t = 1$: $C_1$ coincides with the classical Cesàro operator $\mathsf{C}$
on $H(\mathbb{D})$. -/
theorem generalizedCesaroHolomorphicCLM_one :
    generalizedCesaroHolomorphicCLM 1 ⟨zero_le_one, le_rfl⟩ = cesaroHolomorphicCLM := by
  ext f z hz
  rw [toFunC_generalizedCesaroHolomorphicCLM 1 ⟨zero_le_one, le_rfl⟩ f hz,
    toFunC_cesaroHolomorphicCLM f hz]
  simp

/-- The discrete generalized Cesàro operator $C_t$ on $\mathbb{C}^{\mathbb{N}}$, defined by
$(C_t x)_n = \frac{1}{n + 1} \sum_{k=0}^n t^{n-k} x_k$. -/
noncomputable def discreteGeneralizedCesaro (t : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x n := (∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (n - k) * x k) / ((n + 1 : ℕ) : ℂ)
  map_add' x y := by
    ext n
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c x := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Definitional unfolding of `discreteGeneralizedCesaro`. -/
theorem discreteGeneralizedCesaro_def (t : ℝ) (x : ℕ → ℂ) (n : ℕ) :
    discreteGeneralizedCesaro t x n =
      (∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (n - k) * x k) / ((n + 1 : ℕ) : ℂ) := rfl

/-- Evaluation formula for `discreteGeneralizedCesaro`. -/
@[simp, grind =]
theorem discreteGeneralizedCesaro_apply (t : ℝ) (x : ℕ → ℂ) (n : ℕ) :
    discreteGeneralizedCesaro t x n =
      (∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ (n - k) * x k) / ((n + 1 : ℕ) : ℂ) := rfl

private lemma iteratedDeriv_id_mul_zero' {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (m : ℕ) :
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

private lemma iteratedDeriv_one_sub_mul_const_zero (t : ℂ) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun w : ℂ ↦ (1 - t * w) * φ w) 0 =
      iteratedDeriv (n + 1) φ 0 - ((n + 1 : ℕ) : ℂ) * t * iteratedDeriv n φ 0 := by
  have h1 : ContDiffAt ℂ (n + 1) (fun w : ℂ ↦ (1 : ℂ) - t * w) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  have h2 : ContDiffAt ℂ (n + 1) φ 0 := hφ.contDiffAt.of_le le_top
  change iteratedDeriv (n + 1) ((fun w : ℂ ↦ (1 : ℂ) - t * w) * φ) 0 = _
  rw [iteratedDeriv_mul h1 h2]
  dsimp only
  have hder : ∀ i : ℕ, iteratedDeriv i (fun w : ℂ ↦ (1 : ℂ) - t * w) 0 =
      if i = 0 then 1 else if i = 1 then -t else 0 := fun i ↦ by
    rcases i with _ | _ | k
    · simp
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - t * w) (-t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul t).const_sub (1 : ℂ)
      exact hd.deriv
    · rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd1 : deriv (fun w : ℂ ↦ (1 : ℂ) - t * w) = fun _ ↦ -t := funext fun w ↦ by
        have hd : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - t * u) (-t) w := by
          simpa using ((hasDerivAt_id w).const_mul t).const_sub (1 : ℂ)
        exact hd.deriv
      rw [hd1]
      have hd2 : deriv (fun _ : ℂ ↦ (-t : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd2, iteratedDeriv_const]
      simp
  have hsum : ∀ i ∈ Finset.range (n + 1 + 1),
      ((n + 1).choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ (1 : ℂ) - t * w) 0 *
        iteratedDeriv (n + 1 - i) φ 0 =
      if i = 0 then iteratedDeriv (n + 1) φ 0
      else if i = 1 then -(((n + 1 : ℕ) : ℂ) * t * iteratedDeriv n φ 0) else 0 := by
    intro i _
    rw [hder i]
    split_ifs with h0 h1'
    · subst h0; simp
    · subst h1'; simp [Nat.choose_one_right]
    · simp
  rw [Finset.sum_congr rfl hsum, show n + 1 + 1 = n + 2 from rfl,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hrem : ∑ k ∈ Finset.range n,
      (if k + 1 + 1 = 1 then -(((n + 1 : ℕ) : ℂ) * t * iteratedDeriv n φ 0) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ by omega
  rw [hrem, zero_add]
  ring

/-- Taylor-coefficient formula for the generalized Cesàro operator:
$\widehat{C_t f}(n) = (C_t \widehat{f})_n = \frac{1}{n + 1}\sum_{k=0}^n t^{n-k}\widehat{f}(k)$
for all $t \in [0, 1]$, $f \in H(\mathbb{D})$, and $n \in \mathbb{N}$. -/
theorem taylorCoeff_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) (n : ℕ) :
    taylorCoeff (generalizedCesaroHolomorphicCLM t ht f) n =
      discreteGeneralizedCesaro t (taylorCoeff f) n := by
  let g := generalizedCesaroHolomorphicCLM t ht f
  let H : ℂ → ℂ := fun w ↦ w * toFunC g w
  let F : ℂ → ℂ := deriv H
  have hHF : ∀ w ∈ ball (0 : ℂ) 1, (1 - (t : ℂ) * w) * F w = toFunC f w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hd := (hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM t ht f hw1).deriv
    change F w = toFunC f w / (1 - (t : ℂ) * w) at hd
    rw [hd, mul_div_cancel₀ _ (one_sub_ofReal_mul_ne_zero ht hw1)]
  have hH_an : AnalyticAt ℂ H 0 :=
    analyticAt_id.mul (analyticAt_toFunC g (by simp))
  have hF_an : AnalyticAt ℂ F 0 := hH_an.deriv
  have hrec : ∀ m : ℕ, ((m + 2 : ℕ) : ℂ) * taylorCoeff g (m + 1) =
      (t : ℂ) * (((m + 1 : ℕ) : ℂ) * taylorCoeff g m) + taylorCoeff f (m + 1) := by
    intro m
    have heq_f : toFunC f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (1 - (t : ℂ) * w) * F w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      exact (hHF w hw).symm
    have hiter_f := heq_f.iteratedDeriv_eq (m + 1)
    rw [iteratedDeriv_one_sub_mul_const_zero (t : ℂ) hF_an m] at hiter_f
    have hF_m : iteratedDeriv m F 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (toFunC g) 0 := by
      change iteratedDeriv m (deriv H) 0 = _
      rw [← iteratedDeriv_succ']
      exact iteratedDeriv_id_mul_zero' (analyticAt_toFunC g (by simp)) m
    have hF_m1 : iteratedDeriv (m + 1) F 0 =
        ((m + 2 : ℕ) : ℂ) * iteratedDeriv (m + 1) (toFunC g) 0 := by
      change iteratedDeriv (m + 1) (deriv H) 0 = _
      rw [← iteratedDeriv_succ']
      exact iteratedDeriv_id_mul_zero' (analyticAt_toFunC g (by simp)) (m + 1)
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
      ∑ k ∈ Finset.range (m + 1), (t : ℂ) ^ (m - k) * taylorCoeff f k := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton,
        Nat.sub_self, pow_zero]
      rw [taylorCoeff_def, taylorCoeff_def, iteratedDeriv_zero, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, div_one]
      exact toFunC_generalizedCesaroHolomorphicCLM_zero t ht f
    | succ m ih =>
      have hsum_step : ∑ k ∈ Finset.range (m + 1),
            (t : ℂ) * ((t : ℂ) ^ (m - k) * taylorCoeff f k) =
          ∑ k ∈ Finset.range (m + 1), (t : ℂ) ^ (m + 1 - k) * taylorCoeff f k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← mul_assoc, Nat.succ_sub hk_le, pow_succ']
      rw [hrec m, ih, Finset.mul_sum, hsum_step, Finset.sum_range_succ (n := m + 1),
        Nat.sub_self, pow_zero, one_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [discreteGeneralizedCesaro_apply, ← hsum_eq n, mul_div_cancel_left₀ _ hn1]

/-- Power-series representation of $C_t f$ on $\mathbb{D}$ in terms of the discrete generalized
Cesàro operator: $(C_t f)(z) = \sum_{n=0}^\infty (C_t \widehat{f})_n z^n$. -/
theorem hasSum_toFunC_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ discreteGeneralizedCesaro t (taylorCoeff f) n * z ^ n)
      (toFunC (generalizedCesaroHolomorphicCLM t ht f) z) := by
  simpa only [taylorCoeff_generalizedCesaroHolomorphicCLM t ht f] using
    hasSum_taylorCoeff (generalizedCesaroHolomorphicCLM t ht f) hz

end GeneralizedCesaroOnDisc

/-! ### Part 2: Fréchet-space isomorphism on $H(\mathbb{D})$ for $t \in [0, 1]$ -/

section FrechetIsomorphism

/-- Explicit inverse $(C_t^{-1} f)(z) = (1 - t z) (z f(z))'$ on $H(\mathbb{D})$. -/
noncomputable def generalizedCesaroHolomorphicInvMap (t : ℝ) (f : HolomorphicOnDisc) :
    HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ (1 - (t : ℂ) * z) * deriv (fun w : ℂ ↦ w * toFunC f w) z)
    (((differentiable_const 1).sub
      ((differentiable_const (t : ℂ)).mul differentiable_id)).differentiableOn.mul
      (((differentiable_id.differentiableOn.mul (differentiableOn_toFunC f))).deriv isOpen_ball))

/-- Pointwise evaluation of `generalizedCesaroHolomorphicInvMap t f` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_generalizedCesaroHolomorphicInvMap (t : ℝ) (f : HolomorphicOnDisc) {z : ℂ}
    (hz : ‖z‖ < 1) :
    toFunC (generalizedCesaroHolomorphicInvMap t f) z =
      (1 - (t : ℂ) * z) * deriv (fun w : ℂ ↦ w * toFunC f w) z :=
  toFunC_ofHolomorphicOn _ _ hz

/-- Left inverse identity $C_t^{-1}(C_t f) = f$ on $H(\mathbb{D})$ for $t \in [0, 1]$. -/
theorem generalizedCesaroHolomorphicInvMap_generalizedCesaroHolomorphicCLM (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (f : HolomorphicOnDisc) :
    generalizedCesaroHolomorphicInvMap t (generalizedCesaroHolomorphicCLM t ht f) = f := by
  ext z hz
  rw [toFunC_generalizedCesaroHolomorphicInvMap t _ hz,
    (hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM t ht f hz).deriv,
    mul_div_cancel₀ _ (one_sub_ofReal_mul_ne_zero ht hz)]

/-- Right inverse identity $C_t(C_t^{-1} f) = f$ on $H(\mathbb{D})$ for $t \in [0, 1]$. -/
theorem generalizedCesaroHolomorphicCLM_generalizedCesaroHolomorphicInvMap (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (f : HolomorphicOnDisc) :
    generalizedCesaroHolomorphicCLM t ht (generalizedCesaroHolomorphicInvMap t f) = f := by
  let g := generalizedCesaroHolomorphicCLM t ht (generalizedCesaroHolomorphicInvMap t f)
  let D : ℂ → ℂ := fun w ↦ w * toFunC g w - w * toFunC f w
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    (differentiable_id.differentiableOn.mul (differentiableOn_toFunC g)).sub
      (differentiable_id.differentiableOn.mul (differentiableOn_toFunC f))
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hg_at := hasDerivAt_mul_toFunC_generalizedCesaroHolomorphicCLM t ht
      (generalizedCesaroHolomorphicInvMap t f) hw1
    rw [toFunC_generalizedCesaroHolomorphicInvMap t f hw1,
      mul_div_cancel_left₀ _ (one_sub_ofReal_mul_ne_zero ht hw1)] at hg_at
    have hf_at : HasDerivAt (fun u : ℂ ↦ u * toFunC f u)
        (deriv (fun u : ℂ ↦ u * toFunC f u) w) w :=
      ((differentiable_id.differentiableOn.mul (differentiableOn_toFunC f)).differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt
    exact (hg_at.sub hf_at).deriv.trans (sub_self _)
  ext z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [toFunC_generalizedCesaroHolomorphicCLM_zero,
      toFunC_generalizedCesaroHolomorphicInvMap t f (by simp)]
    have hfat := (differentiableOn_toFunC f).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hprod : HasDerivAt (fun w : ℂ ↦ w * toFunC f w)
        (1 * toFunC f 0 + 0 * deriv (toFunC f) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hfat.hasDerivAt
    rw [hprod.deriv]; ring
  · have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv (by simp [D]) hz
    exact mul_left_cancel₀ hz0 (sub_eq_zero.mp hDz)

/-- For every $t \in [0, 1]$, $C_t : H(\mathbb{D}) \to H(\mathbb{D})$ is bijective. -/
theorem bijective_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Bijective (generalizedCesaroHolomorphicCLM t ht) :=
  ⟨Function.LeftInverse.injective
      (generalizedCesaroHolomorphicInvMap_generalizedCesaroHolomorphicCLM t ht),
    Function.RightInverse.surjective
      (generalizedCesaroHolomorphicCLM_generalizedCesaroHolomorphicInvMap t ht)⟩

/-- For every $t \in [0, 1]$, the generalized Cesàro operator $C_t$ is a continuous linear
automorphism of the Fréchet space $H(\mathbb{D})$. -/
noncomputable def generalizedCesaroHolomorphicEquiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HolomorphicOnDisc ≃L[ℂ] HolomorphicOnDisc :=
  let _ : FirstCountableTopology HolomorphicOnDisc :=
    isFrechetSpace_holomorphicOnDisc.firstCountableTopology
  let _ : BaireSpace HolomorphicOnDisc := isFrechetSpace_holomorphicOnDisc.baireSpace
  let _ : IsFrechetSpace ℂ HolomorphicOnDisc := isFrechetSpace_holomorphicOnDisc
  let hnm : ¬ IsMeagre (Set.range (generalizedCesaroHolomorphicCLM t ht)) := by
    rw [(bijective_generalizedCesaroHolomorphicCLM t ht).surjective.range_eq]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  let hopen : IsOpenMap (generalizedCesaroHolomorphicCLM t ht) :=
    (generalizedCesaroHolomorphicCLM t ht).isOpenMap_of_not_isMeagre_range_frechet hnm
  let eLin := LinearEquiv.ofBijective (generalizedCesaroHolomorphicCLM t ht).toLinearMap
    (bijective_generalizedCesaroHolomorphicCLM t ht)
  { toLinearEquiv := eLin
    continuous_toFun := (generalizedCesaroHolomorphicCLM t ht).continuous
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      change IsOpen (eLin.symm ⁻¹' U)
      have him : eLin.symm ⁻¹' U = (generalizedCesaroHolomorphicCLM t ht) '' U := by
        ext y; simp only [mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨eLin.symm y, hy, eLin.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using (eLin.symm_apply_apply x).symm ▸ hx)⟩
      rw [him]; exact hopen U hU }

/-- Underlying continuous linear map of `generalizedCesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem generalizedCesaroHolomorphicEquiv_toContinuousLinearMap (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (generalizedCesaroHolomorphicEquiv t ht : HolomorphicOnDisc →L[ℂ] HolomorphicOnDisc) =
      generalizedCesaroHolomorphicCLM t ht := by
  ext f; rfl

/-- Forward evaluation of `generalizedCesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem generalizedCesaroHolomorphicEquiv_apply (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) :
    generalizedCesaroHolomorphicEquiv t ht f = generalizedCesaroHolomorphicCLM t ht f := rfl

/-- Inverse evaluation of `generalizedCesaroHolomorphicEquiv`. -/
@[simp, grind =]
theorem generalizedCesaroHolomorphicEquiv_symm_apply (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : HolomorphicOnDisc) :
    (generalizedCesaroHolomorphicEquiv t ht).symm f =
      generalizedCesaroHolomorphicInvMap t f := by
  apply (bijective_generalizedCesaroHolomorphicCLM t ht).injective
  calc generalizedCesaroHolomorphicCLM t ht ((generalizedCesaroHolomorphicEquiv t ht).symm f)
      = generalizedCesaroHolomorphicEquiv t ht
          ((generalizedCesaroHolomorphicEquiv t ht).symm f) := rfl
    _ = f := (generalizedCesaroHolomorphicEquiv t ht).apply_symm_apply f
    _ = generalizedCesaroHolomorphicCLM t ht (generalizedCesaroHolomorphicInvMap t f) :=
        (generalizedCesaroHolomorphicCLM_generalizedCesaroHolomorphicInvMap t ht f).symm

end FrechetIsomorphism

end Papers.arxiv_2409_11371
