module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Gradient Descent, Random Reshuffling Setup, and SGD Descent

This module formalizes the stochastic optimization algorithms, domain-restricted and global
$L$-smoothness and $(\theta, \mu)$-Polyak–Łojasiewicz assumptions, an obstruction theorem showing
that global $L$-smoothness together with global $(\theta, \mu)$-PL for $\theta > 1/2$ forces a
constant objective, $L^2$-integrability propagation, and the one-step expected descent recursion
for Stochastic Gradient Descent over complete real inner product spaces in Lean 4 under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.sgdStep`, `Papers.arxiv_2406_05637.IsSGDTrajectory`,
  `Papers.arxiv_2406_05637.rrInnerIter`, `Papers.arxiv_2406_05637.rrEpochStep`,
  `Papers.arxiv_2406_05637.IsRRTrajectory`, `Papers.arxiv_2406_05637.fStar`,
  `Papers.arxiv_2406_05637.HasLipschitzGradOn`,
  `Papers.arxiv_2406_05637.SatisfiesThetaPLOn`, `Papers.arxiv_2406_05637.SatisfiesThetaPL`:
  stochastic gradient descent updates, without-replacement random reshuffling inner-epoch loops
  and telescoping epoch updates (using canonical `TauCeti.finiteSumObj` and
  `TauCeti.finiteSumGrad`), convex-domain $L$-smoothness, and $(\theta, \mu)$-Polyak–Łojasiewicz
  gradient dominance for $\theta \in [1/2, 1]$.
* `Papers.arxiv_2406_05637.eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`:
  proof that global $L$-smoothness ($L > 0$) and global $(\theta, \mu)$-PL with $\theta > 1/2$
  jointly force `f x = fStar f` everywhere on the space.
* `Papers.arxiv_2406_05637.SGDAssumptionsOn`, `Papers.arxiv_2406_05637.RRAssumptionsOn`,
  `Papers.arxiv_2406_05637.memLp_rrEpochStep`, `Papers.arxiv_2406_05637.optGap`,
  `Papers.arxiv_2406_05637.sgd_smooth_descent_step`,
  `Papers.arxiv_2406_05637.sgd_descent_step`:
  measure-theoretic adaptedness, $L^2$-integrability propagation, conditional unbiasedness,
  ABC-type conditional variance bounds, and Jensen expected $(\theta, \mu)$-PL descent for SGD.

## Source correspondence

From `main.tex`:

* `\label{sec:app-2}`, `\label{sec:assum&descent}`: ambient smooth
  minimization setup over complete real inner product spaces.
* `\label{algo:sgd}`: `sgdStep`, `sgdStep_def`, `IsSGDTrajectory`, `isSGDTrajectory_def`,
  `IsSGDTrajectory.memLp_of_le`.
* `\label{algo:rr}`: canonical `TauCeti.finiteSumObj`, `TauCeti.finiteSumGrad`,
  `hasLipschitzGradOn_finiteSumObj`, `rrInnerIter`, `rrEpochStep`, `rrEpochStep_eq_sub_sum`,
  `IsRRTrajectory`, `IsRRTrajectory.memLp_of_le`.
* `\label{assum:sgd}`: `SGDAssumptionsOn`, `sgdAssumptionsOn_def`.
* `\label{assum:rr1}`: `RRAssumptionsOn`,
  `rrAssumptionsOn_def`.
* `\label{def:PL}`: `fStar`, `SatisfiesThetaPLOn`, `SatisfiesThetaPL`,
  `SatisfiesThetaPLOn.two_mul_le_norm_sq`, `satisfiesThetaPLOn_iff_sq`,
  `satisfiesThetaPL_half_iff_isPolyakLojasiewicz`, `SatisfiesThetaPL.mu_le_of_half`.
* `\label{lem:descent-property}`: `optGap`,
  `sgd_smooth_descent_step`, `sgd_descent_step`, `memLp_comp_lipschitzOn`,
  `integrable_comp_hasLipschitzGradOn`, `rpow_optGap_le_integral_norm_grad_sq_on`.

## Formalization Notes

* Under the literally stated global hypotheses `(A.1)+(P)` or `(B.1)+(P)` on the whole space, any
  $\theta \in (1/2, 1]$ forces $f$ to be identically constant
  (`eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`); `HasLipschitzGradOn`,
  `SatisfiesThetaPLOn`, `SGDAssumptionsOn`, and `RRAssumptionsOn` restrict smoothness and PL
  dominance to a convex region $D$ containing the iterates (specialization `D = Set.univ`
  recovers the global statement for $\theta = 1/2$).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637


/-! ### Algorithms 1 & 2, Finite-Sum Smoothness, and the `(θ, μ)`-PL Condition -/

/-- One iteration of stochastic gradient descent from point `x` with step size `α` and
stochastic gradient direction `g`: `x - α • g`. -/
def sgdStep {E : Type*} [AddCommGroup E] [Module ℝ E] (α : ℝ) (x g : E) : E :=
  x - α • g

/-- Definitional formula for `sgdStep`. -/
@[simp, grind =]
theorem sgdStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (α : ℝ) (x g : E) :
    sgdStep α x g = x - α • g := by
  rfl

/-- Predicate stating that `x : ℕ → Ω → E` evolves over the first `K` iterations according to the
stochastic gradient descent update `x (k + 1) ω = x k ω - α k • g k ω`. -/
def IsSGDTrajectory {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (K : ℕ) (α : ℕ → ℝ)
    (x g : ℕ → Ω → E) : Prop :=
  ∀ k < K, ∀ ω : Ω, x (k + 1) ω = sgdStep (α k) (x k ω) (g k ω)

/-- Definitional expansion of `IsSGDTrajectory`. -/
@[simp, grind =]
theorem isSGDTrajectory_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (K : ℕ) (α : ℕ → ℝ)
    (x g : ℕ → Ω → E) :
    IsSGDTrajectory K α x g ↔
      ∀ k < K, ∀ ω : Ω, x (k + 1) ω = sgdStep (α k) (x k ω) (g k ω) := Iff.rfl

/-- Along an SGD trajectory, `MemLp · 2 P` propagates from `x 0` and the stochastic gradients
`g k` (`k < K`) to every iterate `x k` (`k ≤ K`). -/
theorem IsSGDTrajectory.memLp_of_le {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {α : ℕ → ℝ} {x g : ℕ → Ω → E} (htraj : IsSGDTrajectory K α x g)
    (hx0 : MemLp (x 0) 2 P) (hg : ∀ k < K, MemLp (g k) 2 P) {k : ℕ} (hk : k ≤ K) :
    MemLp (x k) 2 P := by
  induction k with
  | zero => exact hx0
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hk
    have hxj : MemLp (x j) 2 P := ih hjK.le
    have hgj : MemLp (g j) 2 P := hg j hjK
    have heq : x (j + 1) = fun ω ↦ x j ω - α j • g j ω :=
      funext fun ω ↦ htraj j hjK ω
    rw [heq]
    exact hxj.sub (hgj.const_smul (α j))

/-- Convex-domain `L`-smoothness on `D : Set E`: `0 ≤ L`, `D` is convex, `f` is `C^1` on `E` with
Fréchet gradient `g`, and `g` is `L`-Lipschitz on `D`. On `D = Set.univ`, this coincides with
`TauCeti.HasLipschitzGrad L f g`. -/
def HasLipschitzGradOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ Convex ℝ D ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ Continuous g ∧
    ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Definitional expansion of `HasLipschitzGradOn`. -/
@[simp, grind =]
theorem hasLipschitzGradOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGradOn D L f g ↔
      0 ≤ L ∧ Convex ℝ D ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ Continuous g ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Domain-restricted `L`-smoothness on `Set.univ` is equivalent to `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGradOn_univ_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasLipschitzGradOn Set.univ L f g ↔ TauCeti.HasLipschitzGrad L f g := by
  constructor
  · rintro ⟨hL, _, hderiv, _, hlip⟩
    exact ⟨hL, hderiv, fun x y ↦ hlip x (mem_univ x) y (mem_univ y)⟩
  · intro h
    exact ⟨h.nonneg, convex_univ, h.hasFDerivAt, h.continuous_grad, fun x _ y _ ↦ h.lipschitz x y⟩

/-- Global `TauCeti.HasLipschitzGrad` restricts to `HasLipschitzGradOn D` on any convex `D`. -/
theorem HasLipschitzGradOn.of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hD : Convex ℝ D) {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) : HasLipschitzGradOn D L f g :=
  ⟨h.nonneg, hD, h.hasFDerivAt, h.continuous_grad, fun x _ y _ ↦ h.lipschitz x y⟩

theorem HasLipschitzGradOn.nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g) : 0 ≤ L := h.1

theorem HasLipschitzGradOn.convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g) :
    Convex ℝ D := h.2.1

theorem HasLipschitzGradOn.hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.2.1 x

theorem HasLipschitzGradOn.continuous_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGradOn D L f g) : Continuous g := h.2.2.2.1

theorem HasLipschitzGradOn.continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasFDerivAt x).continuousAt

theorem HasLipschitzGradOn.lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : ‖g x - g y‖ ≤ L * ‖x - y‖ :=
  h.2.2.2.2 x hx y hy

/-- Negating a domain-`L`-smooth pair preserves `HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGradOn D L f g) :
    HasLipschitzGradOn D L (-f) (-g) := by
  refine ⟨h.nonneg, h.convex, fun x ↦ ?_, h.continuous_grad.neg, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt x).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact h.lipschitz hx hy

/-- Quadratic upper bound (`Descent Lemma`) on a convex domain `D` for `HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.apply_le_add_inner_add_div_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGradOn D L f g) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • (y - x)), y - x⟫
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf' := (h.hasFDerivAt (x + t • (y - x))).comp_hasDerivAt t hpath
    simpa [φ, φ', Function.comp_def, innerSL_apply_apply] using hf'
  have hcont_path : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_φ' : Continuous φ' := (h.continuous_grad.comp hcont_path).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = f y - f x := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_φ t)
      (hcont_φ'.intervalIntegrable 0 1)
    simpa [φ] using hint
  have hconst_int : ∫ _t in (0 : ℝ)..1, ⟪g x, y - x⟫ = ⟪g x, y - x⟫ := by simp
  have hquad_int : ∫ t in (0 : ℝ)..1, t * (L * ‖y - x‖ ^ 2) = L / 2 * ‖y - x‖ ^ 2 := by
    have hint_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        intro t _
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 1)
      norm_num at hsub
      exact hsub
    rw [intervalIntegral.integral_mul_const, hint_t]
    ring
  have hdiff_int : ∫ t in (0 : ℝ)..1, (φ' t - ⟪g x, y - x⟫) ≤ L / 2 * ‖y - x‖ ^ 2 := by
    have h1 : IntervalIntegrable (fun t ↦ φ' t - ⟪g x, y - x⟫) MeasureTheory.volume 0 1 :=
      (hcont_φ'.sub continuous_const).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t * (L * ‖y - x‖ ^ 2)) MeasureTheory.volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one h1 h2
      fun t ht ↦ ?_
    · exact hmono.trans_eq hquad_int
    · have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hseg : x + t • (y - x) ∈ D := by
        have heq : x + t • (y - x) = (1 - t) • x + t • y := by
          calc x + t • (y - x) = (1 : ℝ) • x + (t • y - t • x) := by rw [one_smul, smul_sub]
            _ = ((1 : ℝ) • x - t • x) + t • y := by abel
            _ = (1 - t) • x + t • y := by rw [sub_smul, one_smul]
        rw [heq]
        exact h.convex hx hy (sub_nonneg.mpr ht1) ht0 (by ring)
      have hsub_inner : φ' t - ⟪g x, y - x⟫ = ⟪g (x + t • (y - x)) - g x, y - x⟫ := by
        dsimp only [φ']
        rw [inner_sub_left]
      rw [hsub_inner]
      have hcs : ⟪g (x + t • (y - x)) - g x, y - x⟫ ≤ ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ :=
        real_inner_le_norm _ _
      have hlip := h.lipschitz hseg hx
      have hnorm_diff : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      rw [hnorm_diff] at hlip
      calc ⟪g (x + t • (y - x)) - g x, y - x⟫
          ≤ ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ := hcs
        _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = t * (L * ‖y - x‖ ^ 2) := by ring
  have hint_sub : ∫ t in (0 : ℝ)..1, (φ' t - ⟪g x, y - x⟫) = f y - f x - ⟪g x, y - x⟫ := by
    rw [intervalIntegral.integral_sub (hcont_φ'.intervalIntegrable 0 1) intervalIntegrable_const,
      hftc, hconst_int]
  linarith

/-- Quadratic smoothness sandwich on a convex domain `D`:
`|f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ D`. -/
theorem HasLipschitzGradOn.abs_sub_sub_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGradOn D L f g) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := h.neg.apply_le_add_inner_add_div_norm_sq hx hy
    simp only [Pi.neg_apply, inner_neg_left] at hneg
    linarith
  · linarith [h.apply_le_add_inner_add_div_norm_sq hx hy]

/-- If `1 ≤ N` and each component `f i` satisfies `HasLipschitzGradOn D L (f i) (gradF i)`, then
the empirical average `TauCeti.finiteSumObj f` satisfies
`HasLipschitzGradOn D L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF)`. -/
theorem hasLipschitzGradOn_finiteSumObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {D : Set E} {L : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    (hf : ∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i)) :
    HasLipschitzGradOn D L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF) := by
  have h0 : Fin N := ⟨0, by omega⟩
  have hL : 0 ≤ L := (hf h0).nonneg
  have hD : Convex ℝ D := (hf h0).convex
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hL, hD, fun x ↦ ?_, ?_, fun x hx y hy ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z : E ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), f i z)
        (∑ i ∈ (Finset.univ : Finset (Fin N)), innerSL ℝ (gradF i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt x
    have hsmul := hsum.const_smul (N : ℝ)⁻¹
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      innerSL_apply_apply, TauCeti.finiteSumGrad_def, real_inner_smul_left, smul_eq_mul, sum_inner,
      mul_sum]
  · have hsum_cont : ∀ s : Finset (Fin N), Continuous (fun z : E ↦ ∑ i ∈ s, gradF i z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        have heq : (fun z : E ↦ ∑ i ∈ insert a s, gradF i z) =
            fun z ↦ gradF a z + ∑ i ∈ s, gradF i z :=
          funext fun z ↦ Finset.sum_insert ha
        rw [heq]
        exact ((hf a).continuous_grad).add ih
    change Continuous (fun z : E ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, gradF i z)
    exact continuous_const.smul (hsum_cont Finset.univ)
  · rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub, ← sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have htri : ‖∑ i : Fin N, (gradF i x - gradF i y)‖ ≤
        ∑ i : Fin N, ‖gradF i x - gradF i y‖ := norm_sum_le univ _
    have hcomp : ∑ i : Fin N, ‖gradF i x - gradF i y‖ ≤
        ∑ _i : Fin N, L * ‖x - y‖ := sum_le_sum fun i _ ↦ (hf i).lipschitz hx hy
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (gradF i x - gradF i y)‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (htri.trans hcomp) (inv_nonneg.mpr hNpos.le)
      _ = L * ‖x - y‖ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]

/-- Inner-loop iterates of Random Reshuffling within a single epoch starting at `x`, using step
size `α` and permutation `π : Equiv.Perm (Fin N)`. -/
def rrInnerIter {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (gradF : Fin N → E → E)
    (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) : ℕ → E
  | 0 => x
  | i + 1 =>
      if h : i < N then
        rrInnerIter gradF α π x i - (α / (N : ℝ)) • gradF (π ⟨i, h⟩) (rrInnerIter gradF α π x i)
      else
        rrInnerIter gradF α π x i

/-- Initial inner iterate of Random Reshuffling equals the epoch starting point `x`. -/
@[simp, grind =]
theorem rrInnerIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) :
    rrInnerIter gradF α π x 0 = x := by
  rfl

/-- Inner-loop update step of Random Reshuffling for `i < N`. -/
@[simp]
theorem rrInnerIter_succ_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) {i : ℕ} (hi : i < N) :
    rrInnerIter gradF α π x (i + 1) =
      rrInnerIter gradF α π x i -
        (α / (N : ℝ)) • gradF (π ⟨i, hi⟩) (rrInnerIter gradF α π x i) := by
  simp [rrInnerIter, hi]

/-- Inner-loop stability of Random Reshuffling once `N ≤ i`. -/
theorem rrInnerIter_succ_of_ge {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) {i : ℕ} (hi : N ≤ i) :
    rrInnerIter gradF α π x (i + 1) = rrInnerIter gradF α π x i := by
  have hnot : ¬ i < N := not_lt.mpr hi
  simp [rrInnerIter, hnot]

/-- Telescoping representation of the `i`-th inner iterate of Random Reshuffling for `i ≤ N`. -/
theorem rrInnerIter_eq_sub_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) {i : ℕ} (hi : i ≤ N) :
    rrInnerIter gradF α π x i =
      x - (α / (N : ℝ)) •
        ∑ j ∈ Finset.range i,
          (if h : j < N then gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x j) else 0) := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_le hi
    have hstep := rrInnerIter_succ_of_lt gradF α π x hmN
    rw [hstep, Finset.sum_range_succ]
    simp only [hmN, ↓reduceDIte]
    rw [smul_add, ← sub_sub]
    congr 1
    exact ih hmN.le

/-- Full one-epoch map of Random Reshuffling: `rrInnerIter gradF α π x N`. -/
def rrEpochStep {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (gradF : Fin N → E → E)
    (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) : E :=
  rrInnerIter gradF α π x N

/-- Definitional formula for `rrEpochStep`. -/
@[simp, grind =]
theorem rrEpochStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) :
    rrEpochStep gradF α π x = rrInnerIter gradF α π x N := by
  rfl

/-- Telescoping sum identity for one full epoch of Random Reshuffling:
`rrEpochStep gradF α π x = x - (α / N) • ∑ i : Fin N, gradF (π i) (rrInnerIter gradF α π x i.1)`.
-/
theorem rrEpochStep_eq_sub_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (gradF : Fin N → E → E) (α : ℝ) (π : Equiv.Perm (Fin N)) (x : E) :
    rrEpochStep gradF α π x =
      x - (α / (N : ℝ)) • ∑ i : Fin N, gradF (π i) (rrInnerIter gradF α π x i.1) := by
  rw [rrEpochStep_def, rrInnerIter_eq_sub_sum gradF α π x le_rfl]
  congr 2
  refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp hj⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congr_arg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩) ?_
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  simp only [hjN, ↓reduceDIte]

/-- Predicate stating that `x : ℕ → Ω → E` evolves over `K` epochs according to the Random
Reshuffling update `x (k + 1) ω = rrEpochStep gradF (α k) (π k ω) (x k ω)`. -/
def IsRRTrajectory {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (K : ℕ)
    (gradF : Fin N → E → E) (α : ℕ → ℝ) (π : ℕ → Ω → Equiv.Perm (Fin N)) (x : ℕ → Ω → E) :
    Prop :=
  ∀ k < K, ∀ ω : Ω, x (k + 1) ω = rrEpochStep gradF (α k) (π k ω) (x k ω)

/-- Definitional expansion of `IsRRTrajectory`. -/
@[simp, grind =]
theorem isRRTrajectory_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (K : ℕ)
    (gradF : Fin N → E → E) (α : ℕ → ℝ) (π : ℕ → Ω → Equiv.Perm (Fin N)) (x : ℕ → Ω → E) :
    IsRRTrajectory K gradF α π x ↔
      ∀ k < K, ∀ ω : Ω, x (k + 1) ω = rrEpochStep gradF (α k) (π k ω) (x k ω) := Iff.rfl

/-- Greatest lower bound `f^* := inf_{x ∈ E} f(x)` of an objective `f : E → ℝ`. -/
def fStar {E : Type*} (f : E → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Definitional formula for `fStar`. -/
@[simp, grind =]
theorem fStar_def {E : Type*} (f : E → ℝ) : fStar f = sInf (Set.range f) := by
  rfl

/-- When `f` is bounded from below, `fStar f ≤ f x` for every `x : E`. -/
theorem fStar_le {E : Type*} {f : E → ℝ} (hbdd : BddBelow (Set.range f)) (x : E) :
    fStar f ≤ f x :=
  csInf_le hbdd ⟨x, rfl⟩

/-- When `f` is bounded from below, `0 ≤ f x - fStar f` for every `x : E`. -/
theorem sub_fStar_nonneg {E : Type*} {f : E → ℝ} (hbdd : BddBelow (Set.range f)) (x : E) :
    0 ≤ f x - fStar f :=
  sub_nonneg.mpr (fStar_le hbdd x)

/-- Domain-restricted `(θ, μ)`-Polyak–Łojasiewicz condition on `D : Set E`:
`θ ∈ [1/2, 1]`, `0 < μ`, `f` is bounded from below, and
`√(2 * μ) * (f x - fStar f) ^ θ ≤ ‖gradF x‖` for all `x ∈ D`. -/
def SatisfiesThetaPLOn {E : Type*} [NormedAddCommGroup E] (D : Set E) (θ μ : ℝ) (f : E → ℝ)
    (gradF : E → E) : Prop :=
  θ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < μ ∧ BddBelow (Set.range f) ∧
    ∀ x ∈ D, Real.sqrt (2 * μ) * (f x - fStar f) ^ θ ≤ ‖gradF x‖

/-- Definitional expansion of `SatisfiesThetaPLOn`. -/
@[simp, grind =]
theorem satisfiesThetaPLOn_def {E : Type*} [NormedAddCommGroup E] (D : Set E) (θ μ : ℝ)
    (f : E → ℝ) (gradF : E → E) :
    SatisfiesThetaPLOn D θ μ f gradF ↔
      θ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < μ ∧ BddBelow (Set.range f) ∧
        ∀ x ∈ D, Real.sqrt (2 * μ) * (f x - fStar f) ^ θ ≤ ‖gradF x‖ := Iff.rfl

/-- Domain monotonicity of `SatisfiesThetaPLOn`. -/
theorem SatisfiesThetaPLOn.mono {E : Type*} [NormedAddCommGroup E] {D₁ D₂ : Set E}
    (hsub : D₁ ⊆ D₂) {θ μ : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : SatisfiesThetaPLOn D₂ θ μ f gradF) : SatisfiesThetaPLOn D₁ θ μ f gradF :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- Global `(θ, μ)`-Polyak–Łojasiewicz condition on `f : E → ℝ` with gradient field `gradF`:
`SatisfiesThetaPLOn Set.univ θ μ f gradF`. -/
def SatisfiesThetaPL {E : Type*} [NormedAddCommGroup E] (θ μ : ℝ) (f : E → ℝ)
    (gradF : E → E) : Prop :=
  SatisfiesThetaPLOn Set.univ θ μ f gradF

/-- Definitional expansion of `SatisfiesThetaPL`. -/
@[simp, grind =]
theorem satisfiesThetaPL_def {E : Type*} [NormedAddCommGroup E] (θ μ : ℝ) (f : E → ℝ)
    (gradF : E → E) :
    SatisfiesThetaPL θ μ f gradF ↔
      θ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < μ ∧ BddBelow (Set.range f) ∧
        ∀ x : E, Real.sqrt (2 * μ) * (f x - fStar f) ^ θ ≤ ‖gradF x‖ := by
  simp [SatisfiesThetaPL, satisfiesThetaPLOn_def]

/-- Squared form of `SatisfiesThetaPLOn` at `x ∈ D`:
`2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2`. -/
theorem SatisfiesThetaPLOn.two_mul_le_norm_sq {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {θ μ : ℝ} {f : E → ℝ} {gradF : E → E} (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    {x : E} (hx : x ∈ D) :
    2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2 := by
  obtain ⟨hθ, hμ, hbdd, hineq⟩ := hPL
  have hsub : 0 ≤ f x - fStar f := sub_fStar_nonneg hbdd x
  have hlhs_nonneg : 0 ≤ Real.sqrt (2 * μ) * (f x - fStar f) ^ θ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hsub θ)
  have hsq : (Real.sqrt (2 * μ) * (f x - fStar f) ^ θ) ^ 2 ≤ ‖gradF x‖ ^ 2 :=
    pow_le_pow_left₀ hlhs_nonneg (hineq x hx) 2
  calc 2 * μ * (f x - fStar f) ^ (2 * θ)
      = (Real.sqrt (2 * μ)) ^ 2 * ((f x - fStar f) ^ θ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((f x - fStar f) ^ θ) 2,
          ← Real.rpow_mul hsub]
        ring_nf
    _ = (Real.sqrt (2 * μ) * (f x - fStar f) ^ θ) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ ‖gradF x‖ ^ 2 := hsq

/-- Squared form of the global `(θ, μ)`-PL inequality:
`2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2`. -/
theorem SatisfiesThetaPL.two_mul_le_norm_sq {E : Type*} [NormedAddCommGroup E] {θ μ : ℝ}
    {f : E → ℝ} {gradF : E → E} (hPL : SatisfiesThetaPL θ μ f gradF) (x : E) :
    2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2 :=
  SatisfiesThetaPLOn.two_mul_le_norm_sq hPL (mem_univ x)

/-- Equivalence between the square-root and squared formulations of `SatisfiesThetaPLOn`. -/
theorem satisfiesThetaPLOn_iff_sq {E : Type*} [NormedAddCommGroup E] {D : Set E} {θ μ : ℝ}
    {f : E → ℝ} {gradF : E → E} :
    SatisfiesThetaPLOn D θ μ f gradF ↔
      θ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < μ ∧ BddBelow (Set.range f) ∧
        ∀ x ∈ D, 2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ h.two_mul_le_norm_sq hx⟩, ?_⟩
  rintro ⟨hθ, hμ, hbdd, hsq⟩
  refine ⟨hθ, hμ, hbdd, fun x hx ↦ ?_⟩
  have hsub : 0 ≤ f x - fStar f := sub_fStar_nonneg hbdd x
  have h1 := hsq x hx
  have h2 : (Real.sqrt (2 * μ) * (f x - fStar f) ^ θ) ^ 2 ≤ ‖gradF x‖ ^ 2 := by
    calc (Real.sqrt (2 * μ) * (f x - fStar f) ^ θ) ^ 2
        = (Real.sqrt (2 * μ)) ^ 2 * ((f x - fStar f) ^ θ) ^ 2 := mul_pow _ _ 2
      _ = 2 * μ * (f x - fStar f) ^ (2 * θ) := by
          rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((f x - fStar f) ^ θ) 2,
            ← Real.rpow_mul hsub]
          ring_nf
      _ ≤ ‖gradF x‖ ^ 2 := h1
  exact le_of_sq_le_sq h2 (norm_nonneg _)

/-- Equivalence between the square-root and squared formulations of `SatisfiesThetaPL`. -/
theorem satisfiesThetaPL_iff_sq {E : Type*} [NormedAddCommGroup E] {θ μ : ℝ} {f : E → ℝ}
    {gradF : E → E} :
    SatisfiesThetaPL θ μ f gradF ↔
      θ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ 0 < μ ∧ BddBelow (Set.range f) ∧
        ∀ x : E, 2 * μ * (f x - fStar f) ^ (2 * θ) ≤ ‖gradF x‖ ^ 2 := by
  simpa [SatisfiesThetaPL] using (satisfiesThetaPLOn_iff_sq (D := (Set.univ : Set E)))

/-- At the classical exponent `θ = 1 / 2`, `SatisfiesThetaPL (1 / 2) μ f gradF` is equivalent to
`TauCeti.IsPolyakLojasiewicz μ (fStar f) f gradF`. -/
theorem satisfiesThetaPL_half_iff_isPolyakLojasiewicz {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ} {f : E → ℝ} {gradF : E → E} :
    SatisfiesThetaPL (1 / 2) μ f gradF ↔ TauCeti.IsPolyakLojasiewicz μ (fStar f) f gradF := by
  rw [satisfiesThetaPL_iff_sq, TauCeti.isPolyakLojasiewicz_iff]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hexp : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  constructor
  · rintro ⟨_, hμ, hbdd, hsq⟩
    refine ⟨hμ, fun x ↦ ⟨fStar_le hbdd x, ?_⟩⟩
    have hx := hsq x
    rwa [hexp, Real.rpow_one] at hx
  · rintro ⟨hμ, hall⟩
    refine ⟨hmem, hμ, ⟨fStar f, ?_⟩, fun x ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (hall x).1
    · rw [hexp, Real.rpow_one]
      exact (hall x).2

/-- On any `L`-smooth function (`0 < L`) satisfying `(1/2, μ)`-PL, if `f` is non-constant
(i.e. `∃ x, fStar f < f x`), then `μ ≤ L`. -/
theorem SatisfiesThetaPL.mu_le_of_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hL : 0 < L)
    (hPL : SatisfiesThetaPL (1 / 2) μ f gradF) {x : E} (hx : fStar f < f x) :
    μ ≤ L := by
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - (1 / L) • gradF x)
  have hdiff : x - (1 / L) • gradF x - x = -((1 / L) • gradF x) := by abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hstep
  have hfmin : fStar f ≤ f (x - (1 / L) • gradF x) := fStar_le hbdd _
  have hgrad_ub : ‖gradF x‖ ^ 2 ≤ 2 * L * (f x - fStar f) := by
    have hsimp : f x + -(1 / L * ‖gradF x‖ ^ 2) + L / 2 * (1 / L * ‖gradF x‖) ^ 2 =
        f x - (1 / (2 * L)) * ‖gradF x‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    rw [hsimp] at hstep
    have h3 : (1 / (2 * L)) * ‖gradF x‖ ^ 2 ≤ f x - fStar f := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * L by positivity)
    calc ‖gradF x‖ ^ 2
        = (2 * L) * ((1 / (2 * L)) * ‖gradF x‖ ^ 2) := by field_simp [hL.ne']
      _ ≤ 2 * L * (f x - fStar f) := h4
  have hpl_sq := hPL.two_mul_le_norm_sq x
  have hexp : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by ring
  rw [hexp, Real.rpow_one] at hpl_sq
  have hpos : 0 < f x - fStar f := sub_pos.mpr hx
  nlinarith

/-- Global-domain obstruction for `θ > 1 / 2`: any globally `L`-smooth function (`0 < L`)
satisfying the global `(θ, μ)`-PL condition on the entire space `E` with `1 / 2 < θ` is
identically constant (`∀ x : E, f x = fStar f`). Combining smoothness with PL forces
`f z - fStar f ≤ (L / μ) ^ (1 / (2 * θ - 1))` globally, whereas gradient ascent from any point
with `fStar f < f x` diverges to `+∞`. -/
theorem eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L θ μ : ℝ} (hL : 0 < L) (hθ : 1 / 2 < θ)
    {f : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hPL : SatisfiesThetaPL θ μ f gradF) (x : E) :
    f x = fStar f := by
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have h2θ_nonneg : 0 ≤ 2 * θ := by linarith
  have hgrad_ub : ∀ z : E, ‖gradF z‖ ^ 2 ≤ 2 * L * (f z - fStar f) := by
    intro z
    have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq z (z - (1 / L) • gradF z)
    have hdiff : z - (1 / L) • gradF z - z = -((1 / L) • gradF z) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hstep
    have hfmin : fStar f ≤ f (z - (1 / L) • gradF z) := fStar_le hbdd _
    have hsimp : f z + -(1 / L * ‖gradF z‖ ^ 2) + L / 2 * (1 / L * ‖gradF z‖) ^ 2 =
        f z - (1 / (2 * L)) * ‖gradF z‖ ^ 2 := by
      field_simp [hL.ne']; ring
    rw [hsimp] at hstep
    have h3 : (1 / (2 * L)) * ‖gradF z‖ ^ 2 ≤ f z - fStar f := by linarith
    calc ‖gradF z‖ ^ 2
        = (2 * L) * ((1 / (2 * L)) * ‖gradF z‖ ^ 2) := by field_simp [hL.ne']
      _ ≤ 2 * L * (f z - fStar f) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hf_ub : ∀ z : E, f z - fStar f ≤ (L / μ) ^ (1 / (2 * θ - 1)) := by
    intro z
    rcases eq_or_lt_of_le (sub_fStar_nonneg hbdd z) with hz0 | hz_pos
    · rw [← hz0]; exact Real.rpow_nonneg (by positivity) _
    · have hpl := hPL.two_mul_le_norm_sq z
      have hub := hgrad_ub z
      have hmul_le : μ * (f z - fStar f) ^ (2 * θ) ≤ L * (f z - fStar f) := by linarith
      have hrpow_sub : (f z - fStar f) ^ (2 * θ) =
          (f z - fStar f) ^ (2 * θ - 1) * (f z - fStar f) := by
        rw [← Real.rpow_add_one hz_pos.ne']
        congr 1; ring
      rw [hrpow_sub] at hmul_le
      have hdiv : (f z - fStar f) ^ (2 * θ - 1) ≤ L / μ := by
        rw [le_div_iff₀ hμ]
        have h1 : (f z - fStar f) ^ (2 * θ - 1) * μ * (f z - fStar f) ≤
            L * (f z - fStar f) := by linarith
        exact le_of_mul_le_mul_right h1 hz_pos
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hz_pos.le _) hdiv
        (one_div_nonneg.mpr h2θ1_pos.le)
      rwa [← Real.rpow_mul hz_pos.le, mul_one_div_cancel h2θ1_pos.ne', Real.rpow_one] at hp
  by_contra hne
  have hδ_pos : 0 < f x - fStar f :=
    lt_of_le_of_ne (sub_fStar_nonneg hbdd x) (Ne.symm (sub_ne_zero.mpr hne))
  let δ : ℝ := f x - fStar f
  let step : ℝ := (μ / L) * δ ^ (2 * θ)
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  let z : ℕ → E := Nat.rec x (fun _ prev ↦ prev + (1 / L) • gradF prev)
  have hasc : ∀ k : ℕ, δ + (k : ℝ) * step ≤ f (z k) - fStar f := by
    intro k
    induction k with
    | zero =>
      dsimp [z, δ]
      simp
    | succ j ih =>
      have hzj_pos : δ ≤ f (z j) - fStar f := le_trans (by
        have : 0 ≤ (j : ℝ) * step := by positivity
        linarith) ih
      have hneg := hsmooth.neg.apply_le_add_inner_add_div_norm_sq (z j) (z (j + 1))
      have hdiff : z (j + 1) - z j = (1 / L) • gradF (z j) := by
        change z j + (1 / L) • gradF (z j) - z j = (1 / L) • gradF (z j)
        abel
      simp only [Pi.neg_apply, inner_neg_left] at hneg
      rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hneg
      have hsimp : -(f (z j)) + -(1 / L * ‖gradF (z j)‖ ^ 2) +
          L / 2 * (1 / L * ‖gradF (z j)‖) ^ 2 =
          -(f (z j) + (1 / (2 * L)) * ‖gradF (z j)‖ ^ 2) := by
        field_simp [hL.ne']; ring
      rw [hsimp] at hneg
      have hgrow : f (z j) + (1 / (2 * L)) * ‖gradF (z j)‖ ^ 2 ≤ f (z (j + 1)) := by linarith
      have hpl := mul_le_mul_of_nonneg_left (hPL.two_mul_le_norm_sq (z j))
        (show 0 ≤ 1 / (2 * L) by positivity)
      have hrpow_mono : δ ^ (2 * θ) ≤ (f (z j) - fStar f) ^ (2 * θ) :=
        Real.rpow_le_rpow hδ_pos.le hzj_pos h2θ_nonneg
      have hstep_le : step ≤ (1 / (2 * L)) * (2 * μ * (f (z j) - fStar f) ^ (2 * θ)) := by
        dsimp [step]
        have heq : (1 / (2 * L)) * (2 * μ * (f (z j) - fStar f) ^ (2 * θ)) =
            (μ / L) * (f (z j) - fStar f) ^ (2 * θ) := by
          field_simp [hL.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrpow_mono (by positivity)
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (((L / μ) ^ (1 / (2 * θ - 1)) - δ) / step)
  have hK_mul : (L / μ) ^ (1 / (2 * θ - 1)) - δ < (K : ℝ) * step :=
    (div_lt_iff₀ hstep_pos).mp hK
  have hzK_ub := hf_ub (z K)
  have hzK_lb := hasc K
  linarith

/-- Negation form of the global-domain `θ > 1 / 2` obstruction: there exists no non-constant
function on `E` satisfying both global `L`-smoothness (`0 < L`) and global `(θ, μ)`-PL with
`1 / 2 < θ`. -/
theorem not_exists_nonconst_hasLipschitzGrad_thetaPL_gt_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L θ μ : ℝ} (hL : 0 < L) (hθ : 1 / 2 < θ) :
    ¬ ∃ (f : E → ℝ) (gradF : E → E) (x : E),
        TauCeti.HasLipschitzGrad L f gradF ∧ SatisfiesThetaPL θ μ f gradF ∧ fStar f < f x := by
  rintro ⟨f, gradF, x, hsmooth, hPL, hlt⟩
  have heq := eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half hL hθ hsmooth hPL x
  linarith

/-! ### Stochastic Assumptions, Integrability Propagation, and Expected Optimality Gap -/

/-- Domain-restricted filtered-probability conditions for Stochastic Gradient Descent over `K`
iterations on a convex set `D : Set E`: `L`-smoothness on `D` (`0 < L`), nonnegativity `0 ≤ A`,
`0 ≤ σ`, initial square-integrability `MemLp (x 0) 2 P`, iterate containment
`∀ k ≤ K, ∀ ω, x k ω ∈ D`, adaptedness `StronglyMeasurable[ℱ k] (x k)`, gradient
square-integrability `MemLp (g k) 2 P`, conditional unbiasedness `P[g k | ℱ k] =ᵐ[P] gradF ∘ x k`,
and conditional variance bound
`P[‖g k - gradF ∘ x k‖ ^ 2 | ℱ k] ≤ᵐ[P] A * (f ∘ x k - fStar f) + σ ^ 2` for all `k < K`. -/
def SGDAssumptionsOn {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : Set E) (P : Measure Ω) (ℱ : Filtration ℕ m) (K : ℕ)
    (L A σ : ℝ) (f : E → ℝ) (gradF : E → E) (x g : ℕ → Ω → E) : Prop :=
  0 < L ∧ HasLipschitzGradOn D L f gradF ∧ 0 ≤ A ∧ 0 ≤ σ ∧ MemLp (x 0) 2 P ∧
    (∀ k ≤ K, ∀ ω : Ω, x k ω ∈ D) ∧
    (∀ k < K, StronglyMeasurable[ℱ k] (x k)) ∧
    (∀ k < K, MemLp (g k) 2 P) ∧
    (∀ k < K, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradF (x k ω)) ∧
    ∀ k < K, P[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ A * (f (x k ω) - fStar f) + σ ^ 2

/-- Definitional expansion of `SGDAssumptionsOn`. -/
@[simp, grind =]
theorem sgdAssumptionsOn_def {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : Set E) (P : Measure Ω) (ℱ : Filtration ℕ m) (K : ℕ)
    (L A σ : ℝ) (f : E → ℝ) (gradF : E → E) (x g : ℕ → Ω → E) :
    SGDAssumptionsOn D P ℱ K L A σ f gradF x g ↔
      0 < L ∧ HasLipschitzGradOn D L f gradF ∧ 0 ≤ A ∧ 0 ≤ σ ∧ MemLp (x 0) 2 P ∧
        (∀ k ≤ K, ∀ ω : Ω, x k ω ∈ D) ∧
        (∀ k < K, StronglyMeasurable[ℱ k] (x k)) ∧
        (∀ k < K, MemLp (g k) 2 P) ∧
        (∀ k < K, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradF (x k ω)) ∧
        ∀ k < K, P[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun ω ↦ A * (f (x k ω) - fStar f) + σ ^ 2 := Iff.rfl

/-- Domain-restricted probability-theoretic conditions for Random Reshuffling over `K` epochs on
`N` components inside a convex domain `D : Set E`: `1 ≤ N`, componentwise `HasLipschitzGradOn D L`,
nonnegativity `0 ≤ A`, `0 ≤ σ`, empirical component variance bound on `D`, initial
square-integrability `MemLp (x 0) 2 P`, outer-iterate containment `∀ k ≤ K, ∀ ω, x k ω ∈ D`, and
for each epoch `k < K`, measurability, independence `π k ⟂ᵢ[P] x k`, and uniform distribution of
`π k` on `Equiv.Perm (Fin N)` equipped with the discrete measurable space `⊤`. -/
def RRAssumptionsOn {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (D : Set E) (P : Measure Ω) {N : ℕ} (K : ℕ)
    (L A σ : ℝ) (f : Fin N → E → ℝ) (gradF : Fin N → E → E) (π : ℕ → Ω → Equiv.Perm (Fin N))
    (x : ℕ → Ω → E) : Prop :=
  1 ≤ N ∧ 0 < L ∧ (∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i)) ∧
    0 ≤ A ∧ 0 ≤ σ ∧
    (∀ z ∈ D, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
      A * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + σ ^ 2) ∧
    MemLp (x 0) 2 P ∧
    (∀ k ≤ K, ∀ ω : Ω, x k ω ∈ D) ∧
    (∀ k < K, @Measurable Ω (Equiv.Perm (Fin N)) m ⊤ (π k)) ∧
    (∀ k < K, @IndepFun Ω (Equiv.Perm (Fin N)) E m ⊤ _ (π k) (x k) P) ∧
    ∀ k < K, ∀ σ₀ : Equiv.Perm (Fin N), P.real (π k ⁻¹' {σ₀}) = (Nat.factorial N : ℝ)⁻¹

/-- Definitional expansion of `RRAssumptionsOn`. -/
@[simp, grind =]
theorem rrAssumptionsOn_def {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (D : Set E) (P : Measure Ω) {N : ℕ} (K : ℕ)
    (L A σ : ℝ) (f : Fin N → E → ℝ) (gradF : Fin N → E → E) (π : ℕ → Ω → Equiv.Perm (Fin N))
    (x : ℕ → Ω → E) :
    RRAssumptionsOn D P K L A σ f gradF π x ↔
      1 ≤ N ∧ 0 < L ∧ (∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i)) ∧
        0 ≤ A ∧ 0 ≤ σ ∧
        (∀ z ∈ D, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
          A * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + σ ^ 2) ∧
        MemLp (x 0) 2 P ∧
        (∀ k ≤ K, ∀ ω : Ω, x k ω ∈ D) ∧
        (∀ k < K, @Measurable Ω (Equiv.Perm (Fin N)) m ⊤ (π k)) ∧
        (∀ k < K, @IndepFun Ω (Equiv.Perm (Fin N)) E m ⊤ _ (π k) (x k) P) ∧
        ∀ k < K, ∀ σ₀ : Equiv.Perm (Fin N),
          P.real (π k ⁻¹' {σ₀}) = (Nat.factorial N : ℝ)⁻¹ := Iff.rfl

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have hne : IsEmpty Ω := not_nonempty_iff.mp h
  have h1 : P Set.univ = 1 := measure_univ
  have h0 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
  exact one_ne_zero (h1.symm.trans h0)

/-- Compositions with continuous maps that are `L`-Lipschitz on `D` preserve `L^2(P)` membership
when `X` takes values in `D` and `x₀ ∈ D`. -/
lemma memLp_comp_lipschitzOn {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D)
    {L : ℝ} {g : E → E} (hcont : Continuous g)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {X : Ω → E} (hX : MemLp X 2 P) (hXD : ∀ ω : Ω, X ω ∈ D) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hdiff : MemLp (fun ω ↦ g (X ω) - g x₀) 2 P := by
    refine MemLp.of_le_mul (c := L) (hX.sub (memLp_const x₀)).norm
      ((hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ ?_)
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hlip (X ω) (hXD ω) x₀ hx₀
  have heq : (fun ω ↦ g (X ω)) = fun ω ↦ (g (X ω) - g x₀) + g x₀ := by
    ext ω; abel
  rw [heq]
  exact hdiff.add (memLp_const (g x₀))

/-- Domain-`L`-smooth objectives composed with `L^2(P)` random variables taking values in `D`
are integrable whenever `x₀ ∈ D`. -/
lemma integrable_comp_hasLipschitzGradOn {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {x₀ : E} (hx₀ : x₀ ∈ D) {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : HasLipschitzGradOn D L f gradF) {X : Ω → E} (hX : MemLp X 2 P)
    (hXD : ∀ ω : Ω, X ω ∈ D) : Integrable (fun ω ↦ f (X ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    hsmooth.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hXdiff : MemLp (fun ω ↦ X ω - x₀) 2 P := hX.sub (memLp_const x₀)
  have hX1 : Integrable (fun ω ↦ ‖X ω - x₀‖) P := (hXdiff.integrable one_le_two).norm
  have hX2 : Integrable (fun ω ↦ ‖X ω - x₀‖ ^ 2) P := hXdiff.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun ω ↦ |f x₀| + ‖gradF x₀‖ * ‖X ω - x₀‖ + L / 2 * ‖X ω - x₀‖ ^ 2) P :=
    ((integrable_const |f x₀|).add (hX1.const_mul ‖gradF x₀‖)).add (hX2.const_mul (L / 2))
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hs := hsmooth.abs_sub_sub_inner_le hx₀ (hXD ω)
  have hcs : |⟪gradF x₀, X ω - x₀⟫| ≤ ‖gradF x₀‖ * ‖X ω - x₀‖ :=
    abs_real_inner_le_norm (gradF x₀) (X ω - x₀)
  have habs1 : |f (X ω)| ≤ |f x₀| + |f (X ω) - f x₀| := by
    have h := abs_add_le (f x₀) (f (X ω) - f x₀)
    simpa using h
  have habs2 : |f (X ω) - f x₀| ≤
      |⟪gradF x₀, X ω - x₀⟫| + |f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫| := by
    have h := abs_add_le ⟪gradF x₀, X ω - x₀⟫ (f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫)
    simpa using h
  rw [Real.norm_eq_abs]
  linarith

private lemma memLp_finset_sum_aux {Ω E ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_L2 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have hs_L2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq]
    exact ha_L2.add hs_L2

private lemma memLp_rrInnerIter {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} {D : Set E}
    {x₀ : E} (hx₀ : x₀ ∈ D) {L : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    (hf : ∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i)) (α : ℝ)
    {π : Ω → Equiv.Perm (Fin N)} (hπ : @Measurable Ω (Equiv.Perm (Fin N)) m ⊤ π)
    {X : Ω → E} (hX : MemLp X 2 P)
    (h_mem : ∀ j < N, ∀ ω : Ω, rrInnerIter gradF α (π ω) (X ω) j ∈ D) :
    ∀ i : ℕ, MemLp (fun ω ↦ rrInnerIter gradF α (π ω) (X ω) i) 2 P
  | 0 => hX
  | i + 1 => by
    have ih := memLp_rrInnerIter hx₀ hf α hπ hX h_mem i
    by_cases hi : i < N
    · have heq : (fun ω ↦ rrInnerIter gradF α (π ω) (X ω) (i + 1)) =
          fun ω ↦ rrInnerIter gradF α (π ω) (X ω) i -
            (α / (N : ℝ)) • ∑ σ₀ : Equiv.Perm (Fin N),
              (π ⁻¹' {σ₀}).indicator
                (fun ω' ↦ gradF (σ₀ ⟨i, hi⟩) (rrInnerIter gradF α (π ω') (X ω') i)) ω := by
        ext ω
        rw [rrInnerIter_succ_of_lt gradF α (π ω) (X ω) hi]
        congr 2
        rw [Finset.sum_eq_single (π ω)]
        · simp
        · intro σ₀ _ hne
          exact Set.indicator_of_notMem (by simpa using hne.symm) _
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [heq]
      refine ih.sub (MemLp.const_smul ?_ _)
      refine memLp_finset_sum_aux Finset.univ fun σ₀ _ ↦ ?_
      have hset : MeasurableSet (π ⁻¹' {σ₀}) := hπ trivial
      exact MemLp.indicator hset.nullMeasurableSet
        (memLp_comp_lipschitzOn hx₀ (hf (σ₀ ⟨i, hi⟩)).continuous_grad
          (fun x hx y hy ↦ (hf (σ₀ ⟨i, hi⟩)).lipschitz hx hy) ih (h_mem i hi))
    · have hge : N ≤ i := not_lt.mp hi
      have heq : (fun ω ↦ rrInnerIter gradF α (π ω) (X ω) (i + 1)) =
          fun ω ↦ rrInnerIter gradF α (π ω) (X ω) i :=
        funext fun ω ↦ rrInnerIter_succ_of_ge gradF α (π ω) (X ω) hge
      rwa [heq]

/-- One epoch of Random Reshuffling preserves `MemLp · 2 P` when component gradients satisfy
`HasLipschitzGradOn D L`, the inner iterates remain in `D`, and the epoch permutation is measurable
with respect to the discrete `σ`-algebra. -/
theorem memLp_rrEpochStep {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} {D : Set E}
    {L : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    (hf : ∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i)) (α : ℝ)
    {π : Ω → Equiv.Perm (Fin N)} (hπ : @Measurable Ω (Equiv.Perm (Fin N)) m ⊤ π)
    {X : Ω → E} (hX : MemLp X 2 P)
    (h_mem : ∀ j ≤ N, ∀ ω : Ω, rrInnerIter gradF α (π ω) (X ω) j ∈ D) :
    MemLp (fun ω ↦ rrEpochStep gradF α (π ω) (X ω)) 2 P := by
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  have hx₀ : X ω₀ ∈ D := by
    simpa [rrInnerIter_zero] using h_mem 0 (Nat.zero_le N) ω₀
  exact memLp_rrInnerIter hx₀ hf α hπ hX (fun j hj ω ↦ h_mem j hj.le ω) N

/-- Along a Random Reshuffling trajectory under `RRAssumptionsOn D` with inner iterates staying in
`D`, every epoch iterate `x k` (`k ≤ K`) belongs to `L^2(P; E)`. -/
theorem IsRRTrajectory.memLp_of_le {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {D : Set E} {N K : ℕ} {L A σ : ℝ} {f : Fin N → E → ℝ}
    {gradF : Fin N → E → E} {α : ℕ → ℝ} {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF α π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (α k) σ₀ (x k ω) i ∈ D)
    {k : ℕ} (hk : k ≤ K) :
    MemLp (x k) 2 P := by
  obtain ⟨_, _, hf, _, _, _, hx0, _, hπ_meas, _, _⟩ := hassm
  induction k with
  | zero => exact hx0
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hk
    have heq : x (j + 1) = fun ω ↦ rrEpochStep gradF (α j) (π j ω) (x j ω) :=
      funext (htraj j hjK)
    rw [heq]
    exact memLp_rrEpochStep hf (α j) (hπ_meas j hjK) (ih hjK.le)
      (fun i hi ω ↦ hD_inner j hjK (π j ω) i hi ω)

/-- Expected suboptimality gap `E[f(X) - f^*]` of a random iterate `X : Ω → E`. -/
def optGap {Ω E : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (f : E → ℝ) (X : Ω → E) : ℝ :=
  ∫ ω, (f (X ω) - fStar f) ∂P

/-- Definitional formula for `optGap`. -/
@[simp, grind =]
theorem optGap_def {Ω E : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (f : E → ℝ)
    (X : Ω → E) : optGap P f X = ∫ ω, (f (X ω) - fStar f) ∂P := by
  rfl

/-- When `f` is bounded from below, `0 ≤ optGap P f X`. -/
theorem optGap_nonneg {Ω E : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) {f : E → ℝ}
    (hbdd : BddBelow (Set.range f)) (X : Ω → E) : 0 ≤ optGap P f X :=
  integral_nonneg fun ω ↦ sub_fStar_nonneg hbdd (X ω)

/-! ### Expected Descent Recursion for Stochastic Gradient Descent -/

/-- Expected smooth one-step descent inequality for Stochastic Gradient Descent prior to applying
the `(θ, μ)`-PL gradient-dominance bound (`0 < α k ≤ 1 / L`). -/
theorem sgd_smooth_descent_step {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {L A σ : ℝ} {f : E → ℝ} {gradF : E → E}
    {α : ℕ → ℝ} {x g : ℕ → Ω → E} (htraj : IsSGDTrajectory K α x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g) {k : ℕ} (hk : k < K)
    (hα_pos : 0 < α k) (hα_le : α k ≤ 1 / L) :
    optGap P f (x (k + 1)) ≤
      (1 + A * L * (α k) ^ 2 / 2) * optGap P f (x k) -
        (α k / 2) * (∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P) + L * σ ^ 2 * (α k) ^ 2 / 2 := by
  obtain ⟨hL, hsmooth, hA, hσ, hx0, hxD, hadapt, hg_L2, hunbias, hvar⟩ := hassm
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  have href : x k ω₀ ∈ D := hxD k hk.le ω₀
  have hxk_L2 : MemLp (x k) 2 P := htraj.memLp_of_le hx0 hg_L2 hk.le
  have hxk1_L2 : MemLp (x (k + 1)) 2 P := htraj.memLp_of_le hx0 hg_L2 (Nat.succ_le_of_lt hk)
  have hgk_L2 : MemLp (g k) 2 P := hg_L2 k hk
  have hgrad_L2 : MemLp (fun ω ↦ gradF (x k ω)) 2 P :=
    memLp_comp_lipschitzOn href hsmooth.continuous_grad (fun a ha b hb ↦ hsmooth.lipschitz ha hb)
      hxk_L2 (hxD k hk.le)
  have hdiff_L2 : MemLp (fun ω ↦ g k ω - gradF (x k ω)) 2 P := hgk_L2.sub hgrad_L2
  have hfxk_int : Integrable (fun ω ↦ f (x k ω) - fStar f) P :=
    (integrable_comp_hasLipschitzGradOn href hsmooth hxk_L2 (hxD k hk.le)).sub (integrable_const _)
  have hfxk1_int : Integrable (fun ω ↦ f (x (k + 1) ω) - fStar f) P :=
    (integrable_comp_hasLipschitzGradOn href hsmooth hxk1_L2
      (hxD (k + 1) (Nat.succ_le_of_lt hk))).sub (integrable_const _)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (x k ω)‖ ^ 2) P :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hg_sq_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P :=
    hgk_L2.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun ω ↦ ⟪gradF (x k ω), g k ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hgk_L2)
  have hgrad_meas : StronglyMeasurable[ℱ k] (fun ω ↦ gradF (x k ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable (hadapt k hk)
  have hinner_eq : (∫ ω, ⟪gradF (x k ω), g k ω⟫ ∂P) = ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P := by
    have hpull : P[fun ω ↦ ⟪gradF (x k ω), g k ω⟫ | ℱ k] =ᵐ[P]
        fun ω ↦ ⟪gradF (x k ω), P[g k | ℱ k] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgrad_meas hinner_int
        (hgk_L2.integrable one_le_two)
    have hae : P[fun ω ↦ ⟪gradF (x k ω), g k ω⟫ | ℱ k] =ᵐ[P]
        fun ω ↦ ‖gradF (x k ω)‖ ^ 2 := by
      filter_upwards [hpull, hunbias k hk] with ω hp hu
      rw [hp, hu, real_inner_self_eq_norm_sq]
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hae]
  have hnorm_gk_eq : (∫ ω, ‖g k ω‖ ^ 2 ∂P) =
      (∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P) + ∫ ω, ‖g k ω - gradF (x k ω)‖ ^ 2 ∂P := by
    have hzero : P[fun ω ↦ g k ω - gradF (x k ω) | ℱ k] =ᵐ[P] 0 := by
      have hsub_ce := condExp_sub (hgk_L2.integrable one_le_two)
        (hgrad_L2.integrable one_le_two) (ℱ k)
      have hgrad_ce : P[fun ω ↦ gradF (x k ω) | ℱ k] = fun ω ↦ gradF (x k ω) :=
        condExp_of_stronglyMeasurable (ℱ.le k) hgrad_meas (hgrad_L2.integrable one_le_two)
      filter_upwards [hsub_ce, hunbias k hk] with ω hs hu
      change P[g k - (fun ω' ↦ gradF (x k ω')) | ℱ k] ω = 0
      rw [hs, Pi.sub_apply, hgrad_ce, hu, sub_self]
    have hpyth := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
      (X := fun ω ↦ gradF (x k ω)) (Y := fun ω ↦ g k ω - gradF (x k ω)) (Z := g k)
      hgrad_meas hgrad_L2 hdiff_L2 hzero
      (Eventually.of_forall fun ω ↦ by simp [add_sub_cancel])
    calc (∫ ω, ‖g k ω‖ ^ 2 ∂P)
        = ∫ ω, P[fun ω' ↦ ‖g k ω'‖ ^ 2 | ℱ k] ω ∂P :=
          (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, (‖gradF (x k ω)‖ ^ 2 +
            P[fun ω' ↦ ‖g k ω' - gradF (x k ω')‖ ^ 2 | ℱ k] ω) ∂P :=
          integral_congr_ae hpyth
      _ = (∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P) + ∫ ω, ‖g k ω - gradF (x k ω)‖ ^ 2 ∂P := by
          rw [integral_add hgrad_sq_int integrable_condExp, integral_condExp (ℱ.le k)]
  have hvar_int : (∫ ω, ‖g k ω - gradF (x k ω)‖ ^ 2 ∂P) ≤
      A * optGap P f (x k) + σ ^ 2 := by
    have hrhs_int : Integrable (fun ω ↦ A * (f (x k ω) - fStar f) + σ ^ 2) P :=
      (hfxk_int.const_mul A).add (integrable_const (σ ^ 2))
    calc (∫ ω, ‖g k ω - gradF (x k ω)‖ ^ 2 ∂P)
        = ∫ ω, P[fun ω' ↦ ‖g k ω' - gradF (x k ω')‖ ^ 2 | ℱ k] ω ∂P :=
          (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ ω, (A * (f (x k ω) - fStar f) + σ ^ 2) ∂P :=
          integral_mono_ae integrable_condExp hrhs_int (hvar k hk)
      _ = A * optGap P f (x k) + σ ^ 2 := by
          rw [integral_add (hfxk_int.const_mul A) (integrable_const _),
            integral_const_mul, optGap_def, integral_const, probReal_univ, one_smul]
  have hpw : ∀ ω : Ω, f (x (k + 1) ω) - fStar f ≤
      (f (x k ω) - fStar f) - α k * ⟪gradF (x k ω), g k ω⟫ +
        (L * (α k) ^ 2 / 2) * ‖g k ω‖ ^ 2 := by
    intro ω
    have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq
      (hxD k hk.le ω) (hxD (k + 1) (Nat.succ_le_of_lt hk) ω)
    have hupd : x (k + 1) ω - x k ω = -(α k • g k ω) := by
      rw [htraj k hk ω, sgdStep_def]
      abel
    rw [hupd, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hα_pos.le] at hstep
    linarith
  have h12_int : Integrable (fun ω ↦ (f (x k ω) - fStar f) - α k * ⟪gradF (x k ω), g k ω⟫) P :=
    hfxk_int.sub (hinner_int.const_mul (α k))
  have h3_int : Integrable (fun ω ↦ (L * (α k) ^ 2 / 2) * ‖g k ω‖ ^ 2) P :=
    hg_sq_int.const_mul (L * (α k) ^ 2 / 2)
  have hint_step : optGap P f (x (k + 1)) ≤
      optGap P f (x k) - α k * (∫ ω, ⟪gradF (x k ω), g k ω⟫ ∂P) +
        (L * (α k) ^ 2 / 2) * (∫ ω, ‖g k ω‖ ^ 2 ∂P) := by
    calc optGap P f (x (k + 1))
        ≤ ∫ ω, (((f (x k ω) - fStar f) - α k * ⟪gradF (x k ω), g k ω⟫) +
            (L * (α k) ^ 2 / 2) * ‖g k ω‖ ^ 2) ∂P :=
          integral_mono hfxk1_int (h12_int.add h3_int) hpw
      _ = optGap P f (x k) - α k * (∫ ω, ⟪gradF (x k ω), g k ω⟫ ∂P) +
            (L * (α k) ^ 2 / 2) * (∫ ω, ‖g k ω‖ ^ 2 ∂P) := by
          rw [integral_add h12_int h3_int, integral_sub hfxk_int (hinner_int.const_mul (α k)),
            integral_const_mul, integral_const_mul, optGap_def]
  rw [hinner_eq, hnorm_gk_eq] at hint_step
  have hLα : L * α k ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hα_le hL.le
    rwa [mul_one_div_cancel hL.ne'] at this
  have hgrad_nonneg : 0 ≤ ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hcoeff_grad : (L * (α k) ^ 2 / 2 - α k) * (∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P) ≤
      -(α k / 2) * (∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂P) := by
    refine mul_le_mul_of_nonneg_right ?_ hgrad_nonneg
    nlinarith
  have hcoeff_var : (L * (α k) ^ 2 / 2) * (∫ ω, ‖g k ω - gradF (x k ω)‖ ^ 2 ∂P) ≤
      (L * (α k) ^ 2 / 2) * (A * optGap P f (x k) + σ ^ 2) :=
    mul_le_mul_of_nonneg_left hvar_int (by positivity)
  linarith

/-- Jensen + domain-restricted `(θ, μ)`-PL lower bound
`2 * μ * (optGap P f X) ^ (2 * θ) ≤ E[‖gradF X‖^2]` for random `X` with values in `D`. -/
lemma rpow_optGap_le_integral_norm_grad_sq_on {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set E} {L θ μ : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : HasLipschitzGradOn D L f gradF)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF) {X : Ω → E} (hX : MemLp X 2 P)
    (hXD : ∀ ω : Ω, X ω ∈ D) :
    2 * μ * (optGap P f X) ^ (2 * θ) ≤ ∫ ω, ‖gradF (X ω)‖ ^ 2 ∂P := by
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  have href : X ω₀ ∈ D := hXD ω₀
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have h2θ : 1 ≤ 2 * θ := by linarith [hθ.1]
  have hf_int : Integrable (fun ω ↦ f (X ω) - fStar f) P :=
    (integrable_comp_hasLipschitzGradOn href hsmooth hX hXD).sub (integrable_const _)
  have hgrad_L2 : MemLp (fun ω ↦ gradF (X ω)) 2 P :=
    memLp_comp_lipschitzOn href hsmooth.continuous_grad (fun a ha b hb ↦ hsmooth.lipschitz ha hb)
      hX hXD
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (X ω)‖ ^ 2) P :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hrpow_meas : AEStronglyMeasurable (fun ω ↦ (f (X ω) - fStar f) ^ (2 * θ)) P :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      hf_int.aestronglyMeasurable
  have hrpow_int : Integrable (fun ω ↦ (f (X ω) - fStar f) ^ (2 * θ)) P := by
    refine (hgrad_sq_int.const_mul (2 * μ)⁻¹).mono' hrpow_meas (Eventually.of_forall fun ω ↦ ?_)
    have hnonneg : 0 ≤ (f (X ω) - fStar f) ^ (2 * θ) :=
      Real.rpow_nonneg (sub_fStar_nonneg hbdd (X ω)) _
    rw [Real.norm_of_nonneg hnonneg]
    have hpl := hPL.two_mul_le_norm_sq (hXD ω)
    calc (f (X ω) - fStar f) ^ (2 * θ)
        = (2 * μ)⁻¹ * (2 * μ * (f (X ω) - fStar f) ^ (2 * θ)) := by
          field_simp [hμ.ne']
      _ ≤ (2 * μ)⁻¹ * ‖gradF (X ω)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpl (by positivity)
  have hjensen : (optGap P f X) ^ (2 * θ) ≤ ∫ ω, (f (X ω) - fStar f) ^ (2 * θ) ∂P := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (2 * θ)) :=
      convexOn_rpow h2θ
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * θ)) (Set.Ici (0 : ℝ)) :=
      (Real.continuous_rpow_const (by positivity)).continuousOn
    have hj := hconv.map_average_le hcont isClosed_Ici
      (Eventually.of_forall fun ω ↦ sub_fStar_nonneg hbdd (X ω)) hf_int hrpow_int
    simpa [average_eq_integral, optGap_def] using hj
  have hint_pl : ∫ ω, (2 * μ * (f (X ω) - fStar f) ^ (2 * θ)) ∂P ≤
      ∫ ω, ‖gradF (X ω)‖ ^ 2 ∂P :=
    integral_mono (hrpow_int.const_mul (2 * μ)) hgrad_sq_int
      fun ω ↦ hPL.two_mul_le_norm_sq (hXD ω)
  rw [integral_const_mul] at hint_pl
  calc 2 * μ * (optGap P f X) ^ (2 * θ)
      ≤ 2 * μ * ∫ ω, (f (X ω) - fStar f) ^ (2 * θ) ∂P :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ ≤ ∫ ω, ‖gradF (X ω)‖ ^ 2 ∂P := hint_pl

/-- Expected `(θ, μ)`-PL descent recursion for Stochastic Gradient Descent (`0 < α k ≤ 1 / L`)
under domain-restricted smoothness and `(θ, μ)`-PL on `D`:
`optGap P f (x (k + 1)) ≤ (1 + A * L * (α k) ^ 2 / 2) * optGap P f (x k) -
  μ * α k * (optGap P f (x k)) ^ (2 * θ) + L * σ ^ 2 * (α k) ^ 2 / 2`. -/
theorem sgd_descent_step {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {L A σ θ μ : ℝ} {f : E → ℝ} {gradF : E → E}
    {α : ℕ → ℝ} {x g : ℕ → Ω → E} (htraj : IsSGDTrajectory K α x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF) {k : ℕ} (hk : k < K) (hα_pos : 0 < α k)
    (hα_le : α k ≤ 1 / L) :
    optGap P f (x (k + 1)) ≤
      (1 + A * L * (α k) ^ 2 / 2) * optGap P f (x k) -
        μ * α k * (optGap P f (x k)) ^ (2 * θ) + L * σ ^ 2 * (α k) ^ 2 / 2 := by
  have hsmooth_step := sgd_smooth_descent_step P ℱ htraj hassm hk hα_pos hα_le
  obtain ⟨_, hsmooth, _, _, hx0, hxD, _, hg_L2, _, _⟩ := hassm
  have hxk_L2 : MemLp (x k) 2 P := htraj.memLp_of_le hx0 hg_L2 hk.le
  have hjensen := rpow_optGap_le_integral_norm_grad_sq_on P hsmooth hPL hxk_L2 (hxD k hk.le)
  have hmul := mul_le_mul_of_nonneg_left hjensen (show 0 ≤ α k / 2 by positivity)
  linarith


end Papers.arxiv_2406_05637

end
