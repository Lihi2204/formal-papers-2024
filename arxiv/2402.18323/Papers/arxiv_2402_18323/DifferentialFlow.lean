module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_18323.MeasurableSignalMetric
public import Papers.arxiv_2402_18323.TrajectorySpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Differential Flow, Carathéodory Solutions, and Continuity

This module formalizes the differential flow maps $\bar r : \mathcal{U}_M \times E \to
\mathcal{X}$ and $r : \mathcal{U}_M \times E \to E$ for parameterized Carathéodory vector fields
$f : E \times U \to E$, proves `(PA1)`/`(PA2)`/`(PA2')` and joint continuity (sharp form
of Proposition `\label{prop:pCont}`), and gives counterexamples showing why uniform continuity or
open non-complete domains fail to yield global flows.

## Main declarations

- `Papers.«arxiv-2402.18323».sqrtTwoMin`, `sqrtTwoMin_uniformContinuous`,
  `exists_two_solutions_sqrtTwoMin`: bounded uniformly continuous field failing uniqueness at $0$.
- `Papers.«arxiv-2402.18323».no_trajectory_Ioo_unitVecField`, `no_curve_Ioo_unitVecField`:
  finite-time boundary exit on $X = (-1, 1)$ for $f \equiv 1$.
- `Papers.«arxiv-2402.18323».gronwall_integral_le`, `bounded_at_zero_of_compact`.
- `Papers.«arxiv-2402.18323».IsCaratheodorySol`, `hasDerivAt_ae_of_isCaratheodorySol`,
  `hasDerivAt_of_continuous`, `existsUnique_caratheodorySol`: Carathéodory ODEs and global
  Picard–Lindelöf uniqueness/existence under standard Lean axioms.
- `Papers.«arxiv-2402.18323».odeFlowTrajectory`, `odeFlow`, `odeFlow_empty`, `odeFlow_segment`,
  `odeFlow_append`, `continuous_odeFlowTrajectory`, `continuous_odeFlow`.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`,
  `\label{ssec:SpaceOfTrajectories}`, `\label{eq:defofbarp}`, `\label{prop:pCont}`, L754–847).
- Literal-statement adjustments: without Lipschitz continuity in $x$ and completeness or
  forward-invariance of $X$, both uniqueness (`exists_two_solutions_sqrtTwoMin`) and global
  existence (`no_trajectory_Ioo_unitVecField`) fail; in `\label{prop:pCont}`, the $L^1$ signal
  metric requires splitting small/large input differences and bounding $[T_{\min}, T_{\max}]$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval NNReal Topology

namespace Papers.arxiv_2402_18323

/-! ### 1. Literal-statement errata counterexamples -/

/-- Counterexample vector field $x \mapsto 2 \sqrt{\min(|x|, 1)}$ on $\mathbb{R}$, bounded and
uniformly continuous on $\mathbb{R}$ yet failing uniqueness of integral curves at $0$. -/
noncomputable def sqrtTwoMin (x : ℝ) : ℝ := 2 * Real.sqrt (min |x| 1)

theorem sqrtTwoMin_def (x : ℝ) : sqrtTwoMin x = 2 * Real.sqrt (min |x| 1) := by rfl

/-- `sqrtTwoMin` is uniformly continuous on $\mathbb{R}$. -/
theorem sqrtTwoMin_uniformContinuous : UniformContinuous sqrtTwoMin := by
  let clampAbs : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨min |x| 1, le_min (abs_nonneg x) zero_le_one, min_le_right _ _⟩
  have hclamp : LipschitzWith 1 clampAbs := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    change |min |x| 1 - min |y| 1| ≤ |x - y|
    have hle : ∀ a b : ℝ, min a 1 - min b 1 ≤ |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add, add_comm |a - b|, min_add]
      exact min_le_min (by linarith [le_abs_self (a - b)]) (by linarith [abs_nonneg (a - b)])
    exact (abs_le.2 ⟨by linarith [hle |y| |x|, abs_sub_comm |x| |y|], hle |x| |y|⟩).trans
      (abs_abs_sub_abs_le_abs_sub x y)
  exact (CompactSpace.uniformContinuous_of_continuous
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_subtype_val))).comp
    hclamp.uniformContinuous

/-- The constant-in-input vector field $(x, u) \mapsto \mathrm{sqrtTwoMin}(x)$ is uniformly
continuous on $\mathbb{R} \times \mathrm{PUnit}$ and bounded by $2$, yet admits distinct
$C^1$ integral curves on $[0, 1]$ starting at $0$: $t \mapsto 0$ and $t \mapsto t^2$. -/
theorem exists_two_solutions_sqrtTwoMin :
    UniformContinuous (Function.uncurry (fun x (_ : PUnit) ↦ sqrtTwoMin x)) ∧
      (∀ x : ℝ, ‖sqrtTwoMin x‖ ≤ 2) ∧
      ∃ γ₁ γ₂ : ℝ → ℝ, γ₁ 0 = 0 ∧ γ₂ 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ₁ (sqrtTwoMin (γ₁ t)) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ₂ (sqrtTwoMin (γ₂ t)) t) ∧ γ₁ 1 ≠ γ₂ 1 := by
  refine ⟨sqrtTwoMin_uniformContinuous.comp uniformContinuous_fst, fun x ↦ ?_,
    fun _ ↦ 0, fun t ↦ t ^ 2, rfl, by norm_num, fun t _ ↦ ?_, fun t ht ↦ ?_, by norm_num⟩
  · rw [Real.norm_eq_abs, sqrtTwoMin_def, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [(Real.sqrt_le_sqrt (min_le_right |x| 1)).trans_eq Real.sqrt_one]
  · simp only [sqrtTwoMin_def, abs_zero, zero_le_one, min_eq_left, Real.sqrt_zero, mul_zero]
    exact hasDerivAt_const t 0
  · have hst : sqrtTwoMin (t ^ 2) = 2 * t := by
      rw [sqrtTwoMin_def, abs_of_nonneg (sq_nonneg t),
        min_eq_left (by nlinarith [ht.1, ht.2] : t ^ 2 ≤ 1), Real.sqrt_sq ht.1]
    simpa [hst] using hasDerivAt_pow 2 t

private lemma value_at_one_of_hasDerivWithinAt_one {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g 1 (Set.Ioo 0 1) t) :
    g 1 - g 0 = 1 := by
  have h1 : AntitoneOn (fun t ↦ g t - t) (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (hg_cont.sub continuousOn_id)
      (fun t ht ↦ by rw [interior_Icc] at ht; simpa using
        (hg_deriv t ht).fun_sub (hasDerivAt_id t).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have h2 : AntitoneOn (fun t ↦ t - g t) (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (continuousOn_id.sub hg_cont)
      (fun t ht ↦ by rw [interior_Icc] at ht; simpa using
        (hasDerivAt_id t).hasDerivWithinAt.fun_sub (hg_deriv t ht)) (fun _ _ ↦ le_rfl)
  linarith [h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one,
    h2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one]

/-- On the open interval $X = (-1, 1) \subset \mathbb{R}$ with constant vector field $f \equiv 1$,
no trajectory of duration $1$ starting at $0$ can have derivative $1$ throughout $[0, 1]$, since
the mean value theorem forces the value $1 \notin (-1, 1)$ at $t = 1$. -/
theorem no_trajectory_Ioo_unitVecField :
    ¬ ∃ γ : Trajectory ↥(Set.Ioo (-1 : ℝ) 1),
      γ.duration = 1 ∧ (γ.source : ℝ) = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ (γ.eval (Real.toNNReal s)).1) 1 (Set.Icc 0 1) t := by
  rintro ⟨γ, _, hsrc, hderiv⟩
  have hg_one := value_at_one_of_hasDerivWithinAt_one
    (continuous_subtype_val.comp (γ.continuous_eval.comp continuous_real_toNNReal)).continuousOn
    fun t ht ↦ (hderiv t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioo_subset_Icc_self
  simp only [Function.comp_apply, Real.toNNReal_one, Real.toNNReal_zero,
    Trajectory.eval_zero] at hg_one
  linarith [(γ.eval 1).2.2, show (γ.source : ℝ) = 0 from hsrc]

/-- Global-domain form of the boundary-exit counterexample on $X = (-1, 1)$: no curve
$\gamma : \mathbb{R} \to (-1, 1)$ with $\gamma(0) = 0$ satisfies $\gamma'(t) = 1$ on $[0, 1]$. -/
theorem no_curve_Ioo_unitVecField :
    ¬ ∃ γ : ℝ → ↥(Set.Ioo (-1 : ℝ) 1),
      (γ 0).1 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ (γ s).1) 1 t := by
  rintro ⟨γ, h0, hderiv⟩
  have hg_one := value_at_one_of_hasDerivWithinAt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
  linarith [(γ 1).2.2, show (γ 0).1 = 0 from h0]

/-! ### 2. Integral Grönwall inequality -/

/-- Integral Grönwall inequality: if $\varphi$ is continuous on $[0, T]$ with $0 \le T$,
$0 \le L$, and $\varphi(t) \le A + L \int_0^t \varphi(s)\,ds$ for all $t \in [0, T]$, then
$\varphi(t) \le A e^{Lt}$ for all $t \in [0, T]$. -/
theorem gronwall_integral_le {φ : ℝ → ℝ} {T A L : ℝ} (hT : 0 ≤ T)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hL : 0 ≤ L)
    (h_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ A + L * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ A * Real.exp (L * t) := by
  let ψ : ℝ → ℝ := fun s ↦ φ (min (max s 0) T)
  have hψ_cont : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 hφ_cont).comp
    (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const)
      fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩)
  have hψ_eq : ∀ s ∈ Set.Icc 0 T, ψ s = φ s := fun s hs ↦ by
    simp only [ψ, max_eq_left hs.1, min_eq_left hs.2]
  have hint_eq : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, ψ s = ∫ s in (0 : ℝ)..t, φ s :=
    fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ hψ_eq s (by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩)
  let G : ℝ → ℝ := fun t ↦ A + L * ∫ s in (0 : ℝ)..t, ψ s
  let H : ℝ → ℝ := fun t ↦ Real.exp (-L * t) * G t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.exp (-L * t) * L * (ψ t - G t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-L * s)) (Real.exp (-L * t) * (-L)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-L)).exp
    convert hexp.mul (((hψ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul L).const_add
      A) using 1; ring
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hH_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; have hm := Set.Ioo_subset_Icc_self ht
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hL)
      (by rw [hψ_eq t hm]; dsimp only [G]; rw [hint_eq t hm]; linarith [h_le t hm])
  intro t ht
  have hmul := mul_le_mul_of_nonneg_left
    ((hH_anti ⟨le_rfl, hT⟩ ht ht.1).trans_eq (show H 0 = A by simp [H, G]))
    (Real.exp_pos (L * t)).le
  have hleft : Real.exp (L * t) * H t = G t := by
    dsimp only [H]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hleft, mul_comm (Real.exp (L * t)) A] at hmul
  exact (by dsimp only [G]; rw [hint_eq t ht]; exact h_le t ht : φ t ≤ G t).trans hmul

/-- If `U` is compact and `u ↦ f 0 u` is continuous, then `f 0` is automatically bounded. -/
theorem bounded_at_zero_of_compact {E U : Type*} [NormedAddCommGroup E] [TopologicalSpace U]
    [CompactSpace U] {f : E → U → E} (hf0 : Continuous (f 0)) :
    ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M :=
  let ⟨M, hM⟩ := (isCompact_range (continuous_norm.comp hf0)).bddAbove; ⟨M, fun u ↦ hM ⟨u, rfl⟩⟩

/-! ### 3. Carathéodory integral solutions and Picard–Lindelöf -/

/-- A trajectory $\gamma \in \mathcal{X}$ is a Carathéodory integral solution of
$x' = f(x, \bar u(t))$ with initial state $x_0$ if $|\gamma| = |\bar u|$ and
$\gamma(t) = x_0 + \int_0^t f(\gamma(s), \bar u(s))\,ds$ for all $t \in [0, |\bar u|]$. -/
def IsCaratheodorySol {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (f : E → U → E) (u : MeasurableSignal U) (x₀ : E) (γ : Trajectory E) : Prop :=
  γ.duration = u.duration ∧ ∀ t ∈ Set.Icc (0 : ℝ) u.duration, γ.eval (Real.toNNReal t) =
    x₀ + ∫ s in (0 : ℝ)..t, f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s)

section SolutionAPI

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]

theorem isCaratheodorySol_iff (f : E → U → E) (u : MeasurableSignal U) (x₀ : E)
    (γ : Trajectory E) : IsCaratheodorySol f u x₀ γ ↔ γ.duration = u.duration ∧
      ∀ t ∈ Set.Icc (0 : ℝ) u.duration, γ.eval (Real.toNNReal t) =
        x₀ + ∫ s in (0 : ℝ)..t, f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s) := Iff.rfl

theorem IsCaratheodorySol.duration_eq {f : E → U → E} {u : MeasurableSignal U} {x₀ : E}
    {γ : Trajectory E} (h : IsCaratheodorySol f u x₀ γ) : γ.duration = u.duration := h.1

theorem IsCaratheodorySol.eval_eq {f : E → U → E} {u : MeasurableSignal U} {x₀ : E}
    {γ : Trajectory E} (h : IsCaratheodorySol f u x₀ γ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) u.duration) : γ.eval (Real.toNNReal t) =
      x₀ + ∫ s in (0 : ℝ)..t, f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s) := h.2 t ht

theorem IsCaratheodorySol.source_eq {f : E → U → E} {u : MeasurableSignal U} {x₀ : E}
    {γ : Trajectory E} (h : IsCaratheodorySol f u x₀ γ) : γ.source = x₀ := by
  simpa [Trajectory.eval_zero] using h.eval_eq (Set.left_mem_Icc.2 (NNReal.coe_nonneg u.duration))

end SolutionAPI

private lemma norm_vectorField_le {E U : Type*} [NormedAddCommGroup E] {f : E → U → E}
    {L : ℝ≥0} (hL : ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    {M : ℝ} (hM : ∀ u : U, ‖f 0 u‖ ≤ M) (x : E) (u : U) : ‖f x u‖ ≤ (L : ℝ) * ‖x‖ + M := by
  have h1 := norm_add_le (f x u - f 0 u) (f 0 u); rw [sub_add_cancel] at h1
  have h2 := hL u x 0; rw [sub_zero] at h2; linarith [hM u]

section Picard

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_vectorField (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) {g : ℝ → E} (hg_cont : Continuous g)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) u.duration) (hb : b ∈ Set.Icc (0 : ℝ) u.duration) :
    IntervalIntegrable (fun s ↦ f (g s) ((u.toAEEqFun : ℝ → U) s)) volume a b := by
  obtain ⟨L, hL⟩ := hf_lip; obtain ⟨M₀, hM₀⟩ := hf_bdd
  have hmeas : AEStronglyMeasurable (fun s ↦ f (g s) ((u.toAEEqFun : ℝ → U) s))
      (volume.restrict (Ι (0 : ℝ) u.duration)) := by
    rw [Set.uIoc_of_le (NNReal.coe_nonneg u.duration), ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hf_cont.comp_aestronglyMeasurable
      (hg_cont.aestronglyMeasurable.prodMk u.toAEEqFun.aestronglyMeasurable)
  obtain ⟨R, hR⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := u.duration)).image hg_cont).bddAbove_image
      (f := fun x ↦ ‖x‖) continuous_norm.continuousOn
  refine IntervalIntegrable.mono_set (a := (0 : ℝ)) (b := u.duration) ?_ (by
    rw [Set.uIcc_of_le (NNReal.coe_nonneg u.duration)]; exact Set.uIcc_subset_Icc ha hb)
  refine (intervalIntegrable_const (c := (L : ℝ) * R + max M₀ 0)).mono_fun' hmeas ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [Set.uIoc_of_le (NNReal.coe_nonneg u.duration)] at hs
  have hvf := norm_vectorField_le hL (fun v ↦ (hM₀ v).trans (le_max_left M₀ 0))
    (g s) ((u.toAEEqFun : ℝ → U) s)
  linarith [mul_le_mul_of_nonneg_left
    (hR ⟨g s, ⟨s, Set.Ioc_subset_Icc_self hs, rfl⟩, rfl⟩) (NNReal.coe_nonneg L)]

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_sol (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (γ : Trajectory E)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) u.duration) (hb : b ∈ Set.Icc (0 : ℝ) u.duration) :
    IntervalIntegrable (fun s ↦ f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s))
      volume a b :=
  intervalIntegrable_vectorField f hf_lip hf_cont hf_bdd u
    (γ.continuous_eval.comp continuous_real_toNNReal) ha hb

private def clampIcc (T : ℝ≥0) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨min (max s 0) T, le_min (le_max_right s 0) (NNReal.coe_nonneg T), min_le_right _ _⟩

private lemma continuous_clampIcc (T : ℝ≥0) : Continuous (clampIcc T) :=
  Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _

private lemma clampIcc_coe {T : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (clampIcc T s : ℝ) = s := by simp only [clampIcc, max_eq_left hs.1, min_eq_left hs.2]

private noncomputable def picardOp (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E)
    (g : C(Set.Icc (0 : ℝ) u.duration, E)) : C(Set.Icc (0 : ℝ) u.duration, E) where
  toFun t := x₀ + ∫ s in (0 : ℝ)..t.1, f (g (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s)
  continuous_toFun := by
    obtain ⟨L, hL⟩ := hf_lip; obtain ⟨M₀, hM₀⟩ := hf_bdd
    let F : ℝ → E := fun s ↦ f (g (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s)
    have hF_int : ∀ t : Set.Icc (0 : ℝ) u.duration, IntervalIntegrable F volume 0 t.1 := fun t ↦
      intervalIntegrable_vectorField f ⟨L, hL⟩ hf_cont ⟨M₀, hM₀⟩ u
        (g.continuous.comp (continuous_clampIcc u.duration)) ⟨le_rfl, NNReal.coe_nonneg _⟩ t.2
    have hF_bdd : ∀ s : ℝ, ‖F s‖ ≤ (L : ℝ) * ‖g‖ + max M₀ 0 := fun s ↦
      (norm_vectorField_le hL (fun v ↦ (hM₀ v).trans (le_max_left M₀ 0)) _ _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (NNReal.coe_nonneg L))
          le_rfl)
    refine LipschitzWith.continuous (K := Real.toNNReal ((L : ℝ) * ‖g‖ + max M₀ 0))
      (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_)
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hF_int t₁) (hF_int t₂)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂.1) (b := t₁.1)
      (f := F) (C := (L : ℝ) * ‖g‖ + max M₀ 0) fun s _ ↦ hF_bdd s
    rw [← Real.dist_eq, ← Subtype.dist_eq] at hle
    rwa [Real.coe_toNNReal _ (by positivity)]

private lemma picardOp_lipschitz (f : E → U → E)
    (L : ℝ≥0) (hL : ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    LipschitzWith (L * u.duration) (picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [ContinuousMap.dist_le (by positivity)]; intro t
  have h_int : ∀ g : C(Set.Icc (0 : ℝ) u.duration, E),
      IntervalIntegrable (fun s ↦ f (g (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s))
        volume 0 t.1 := fun g ↦
    intervalIntegrable_vectorField f ⟨L, hL⟩ hf_cont hf_bdd u
      (g.continuous.comp (continuous_clampIcc u.duration)) ⟨le_rfl, NNReal.coe_nonneg _⟩ t.2
  rw [dist_eq_norm]
  change ‖(x₀ + ∫ s in (0 : ℝ)..t.1, f (g₁ (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s)) -
    (x₀ + ∫ s in (0 : ℝ)..t.1, f (g₂ (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (h_int g₁) (h_int g₂)]
  have hle : ‖∫ s in (0 : ℝ)..t.1, (f (g₁ (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s) -
        f (g₂ (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s))‖ ≤
      ((L : ℝ) * dist g₁ g₂) * |t.1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ (hL _ _ _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [← dist_eq_norm] using
        ContinuousMap.dist_apply_le_dist (clampIcc u.duration s)) (NNReal.coe_nonneg L))
  have ht0 : |t.1 - 0| ≤ (u.duration : ℝ) := by rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  refine hle.trans ((mul_le_mul_of_nonneg_left ht0
    (mul_nonneg (NNReal.coe_nonneg L) dist_nonneg)).trans_eq ?_)
  rw [NNReal.coe_mul, mul_right_comm, mul_assoc (L : ℝ)]

private lemma picardOp_iterate_bound (f : E → U → E)
    (L : ℝ≥0) (hL : ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) (g : C(Set.Icc (0 : ℝ) u.duration, E)) :
    ∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) u.duration,
      ‖((picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀)^[n + 1] g) t -
          ((picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀)^[n] g) t‖ ≤
        ‖picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀ g - g‖ * ((L : ℝ) * t.1) ^ n /
          (Nat.factorial n : ℝ) := by
  intro n; let T_op := picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀
  change ∀ t : Set.Icc (0 : ℝ) u.duration, ‖(T_op^[n + 1] g) t - (T_op^[n] g) t‖ ≤
    ‖T_op g - g‖ * ((L : ℝ) * t.1) ^ n / (Nat.factorial n : ℝ)
  induction n with
  | zero =>
    intro t; simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq,
      pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (T_op g - g).norm_coe_le_norm t
  | succ n ih =>
    intro t
    have h_int : ∀ h : C(Set.Icc (0 : ℝ) u.duration, E),
        IntervalIntegrable (fun s ↦ f (h (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s))
          volume 0 t.1 := fun h ↦
      intervalIntegrable_vectorField f ⟨L, hL⟩ hf_cont hf_bdd u
        (h.continuous.comp (continuous_clampIcc u.duration)) ⟨le_rfl, NNReal.coe_nonneg _⟩ t.2
    have hsub : (T_op^[n + 1 + 1] g) t - (T_op^[n + 1] g) t = ∫ s in (0 : ℝ)..t.1,
        (f ((T_op^[n + 1] g) (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s) -
          f ((T_op^[n] g) (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s)) := by
      rw [Function.iterate_succ_apply' T_op (n + 1) g]
      nth_rw 2 [Function.iterate_succ_apply' T_op n g]
      change (x₀ + ∫ s in (0 : ℝ)..t.1, _) - (x₀ + ∫ s in (0 : ℝ)..t.1, _) = _
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (h_int (T_op^[n + 1] g)) (h_int (T_op^[n] g))]
    let C : ℝ := ‖T_op g - g‖ * (L : ℝ) ^ (n + 1) / (Nat.factorial n : ℝ)
    have hle := intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Eventually.of_forall fun s hs ↦ by
        refine (hL ((u.toAEEqFun : ℝ → U) s) _ _).trans
          ((mul_le_mul_of_nonneg_left (ih (clampIcc u.duration s))
            (NNReal.coe_nonneg L)).trans_eq ?_)
        dsimp only [C]; rw [clampIcc_coe ⟨hs.1.le, hs.2.trans t.2.2⟩, mul_pow, pow_succ]; ring)
      (((continuous_pow n : Continuous fun s : ℝ ↦ s ^ n).const_mul C).intervalIntegrable
        (μ := volume) 0 t.1)
    rw [hsub]; refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ, Nat.cast_mul]; dsimp only [C]
    rw [mul_pow]; push_cast; field_simp

/-- Global Carathéodory Picard–Lindelöf theorem: on any complete normed real vector space `E`, if
`f : E → U → E` is continuous, globally Lipschitz in `x` uniformly in `u`, and bounded at `0`,
then for every measurable control signal `u` and initial state `x₀ : E`, there exists a unique
trajectory `γ : Trajectory E` solving `IsCaratheodorySol f u x₀ γ`. -/
theorem existsUnique_caratheodorySol [CompleteSpace E] (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    ∃! γ : Trajectory E, IsCaratheodorySol f u x₀ γ := by
  obtain ⟨L, hL⟩ := hf_lip; let T_op := picardOp f ⟨L, hL⟩ hf_cont hf_bdd u x₀
  let g₀ : C(Set.Icc (0 : ℝ) u.duration, E) := ContinuousMap.const _ x₀
  let d : ℕ → ℝ := fun n ↦ ‖T_op g₀ - g₀‖ * ((L : ℝ) * u.duration) ^ n / (Nat.factorial n : ℝ)
  have hcauchy : CauchySeq (fun n ↦ T_op^[n] g₀) := by
    refine cauchySeq_of_dist_le_of_summable d (fun n ↦ ?_) (by
      simpa only [d, mul_div_assoc'] using
        (Real.summable_pow_div_factorial ((L : ℝ) * u.duration)).mul_left ‖T_op g₀ - g₀‖)
    rw [dist_comm, ContinuousMap.dist_le (by dsimp only [d]; positivity)]
    intro t; rw [dist_eq_norm]
    refine (picardOp_iterate_bound f L hL hf_cont hf_bdd u x₀ g₀ n t).trans (by
      dsimp only [d]; gcongr
      · exact mul_nonneg (NNReal.coe_nonneg L) t.2.1
      · exact t.2.2)
  let iso := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) u.duration) E
  obtain ⟨b_lim, hb_lim⟩ :=
    cauchySeq_tendsto_of_complete (iso.isometry.uniformContinuous.comp_cauchySeq hcauchy)
  let g_lim : C(Set.Icc (0 : ℝ) u.duration, E) := iso.symm b_lim
  have hg_lim : Tendsto (fun n ↦ T_op^[n] g₀) atTop (𝓝 g_lim) := by
    simpa only [Function.comp_def, iso.symm_apply_apply] using
      (iso.symm.continuous.tendsto b_lim).comp hb_lim
  have h_succ : Tendsto (fun n ↦ T_op (T_op^[n] g₀)) atTop (𝓝 g_lim) := by
    simp_rw [← Function.iterate_succ_apply' T_op]; exact (tendsto_add_atTop_iff_nat 1).2 hg_lim
  have hg_fix : T_op g_lim = g_lim := tendsto_nhds_unique (((picardOp_lipschitz f L hL hf_cont
    hf_bdd u x₀).continuous.tendsto g_lim).comp hg_lim) h_succ
  let γ : Trajectory E :=
    { duration := u.duration, toFun := g_lim, continuous_toFun := g_lim.continuous }
  have hγ_eval : ∀ {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) u.duration),
      γ.eval (Real.toNNReal s) = g_lim ⟨s, hs⟩ := fun {s} hs ↦ by
    rw [γ.eval_of_le (Real.toNNReal_le_iff_le_coe.2 hs.2)]
    congr 1; ext; exact Real.coe_toNNReal _ hs.1
  have hγ_sol : IsCaratheodorySol f u x₀ γ := by
    refine ⟨rfl, fun t ht ↦ ?_⟩
    rw [hγ_eval ht, ← congrArg (fun h : C(Set.Icc (0 : ℝ) u.duration, E) ↦ h ⟨t, ht⟩) hg_fix]
    change x₀ + ∫ s in (0 : ℝ)..t, f (g_lim (clampIcc u.duration s)) ((u.toAEEqFun : ℝ → U) s) =
      x₀ + ∫ s in (0 : ℝ)..t, f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s)
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsm : s ∈ Set.Icc (0 : ℝ) u.duration := ⟨hs.1, hs.2.trans ht.2⟩
    rw [show clampIcc u.duration s = ⟨s, hsm⟩ from Subtype.ext (clampIcc_coe hsm), hγ_eval hsm]
  refine ⟨γ, hγ_sol, fun γ' hγ' ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ ‖γ'.eval (Real.toNNReal t) - γ.eval (Real.toNNReal t)‖
  have hφ_cont : Continuous φ := ((γ'.continuous_eval.comp continuous_real_toNNReal).sub
    (γ.continuous_eval.comp continuous_real_toNNReal)).norm
  have hφ_le : ∀ t ∈ Set.Icc (0 : ℝ) u.duration,
      φ t ≤ 0 + (L : ℝ) * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    have hi1 := intervalIntegrable_sol f ⟨L, hL⟩ hf_cont hf_bdd u γ'
      ⟨le_rfl, NNReal.coe_nonneg _⟩ ht
    have hi2 := intervalIntegrable_sol f ⟨L, hL⟩ hf_cont hf_bdd u γ
      ⟨le_rfl, NNReal.coe_nonneg _⟩ ht
    dsimp only [φ]
    rw [hγ'.eval_eq ht, hγ_sol.eval_eq ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hi1 hi2, zero_add]
    simpa only [intervalIntegral.integral_const_mul] using
      intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s _ ↦ hL ((u.toAEEqFun : ℝ → U) s) _ _)
        ((hφ_cont.const_mul (L : ℝ)).intervalIntegrable 0 t)
  have hφ_zero := gronwall_integral_le (NNReal.coe_nonneg u.duration) hφ_cont.continuousOn
    (NNReal.coe_nonneg L) hφ_le
  have h_eq : ∀ {t : ℝ≥0}, t ≤ u.duration → γ'.eval t = γ.eval t := fun {t} ht ↦ by
    have hle0 := (hφ_zero (t : ℝ) ⟨NNReal.coe_nonneg t, ht⟩).trans_eq (zero_mul _)
    exact sub_eq_zero.1 (norm_eq_zero.1
      (le_antisymm (by simpa only [φ, Real.toNNReal_coe] using hle0) (norm_nonneg _)))
  refine Trajectory.ext_eval (hγ'.duration_eq.trans hγ_sol.duration_eq.symm) fun t ↦ ?_
  rcases le_or_gt t u.duration with ht | ht
  · exact h_eq ht
  · rw [γ'.eval_of_ge (hγ'.duration_eq.symm ▸ ht.le), Trajectory.target_def, hγ'.duration_eq,
      γ.eval_of_ge (hγ_sol.duration_eq.symm ▸ ht.le), Trajectory.target_def, hγ_sol.duration_eq]
    exact h_eq le_rfl

end Picard

/-- A Carathéodory integral solution satisfies $\gamma'(t) = f(\gamma(t), \bar u(t))$
Lebesgue-almost-everywhere on $[0, |\bar u|]$. -/
theorem hasDerivAt_ae_of_isCaratheodorySol {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace U] (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    {u : MeasurableSignal U} {x₀ : E} {γ : Trajectory E} (hγ : IsCaratheodorySol f u x₀ γ) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) u.duration →
      HasDerivAt (fun s ↦ γ.eval (Real.toNNReal s))
        (f (γ.eval (Real.toNNReal t)) ((u.toAEEqFun : ℝ → U) t)) t := by
  have hint := intervalIntegrable_sol f hf_lip hf_cont hf_bdd u γ
    ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩
  filter_upwards [hint.ae_hasDerivAt_integral, (by simp [ae_iff] : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0),
    (by simp [ae_iff] : ∀ᵐ (t : ℝ) ∂volume, t ≠ (u.duration : ℝ))] with t ht ht0 htT ht_mem
  have h_uIcc : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) u.duration → x ∈ Set.uIcc (0 : ℝ) u.duration :=
    fun hx ↦ by rwa [Set.uIcc_of_le (NNReal.coe_nonneg u.duration)]
  refine ((ht (h_uIcc ht_mem) 0 (h_uIcc ⟨le_rfl, NNReal.coe_nonneg _⟩)).const_add
    x₀).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne ht_mem.1 ht0.symm)
    (lt_of_le_of_ne ht_mem.2 htT)] with s hs using hγ.eval_eq hs

/-- When $\bar u$ agrees Lebesgue-a.e. on $[0, |\bar u|)$ with a continuous control signal
`u_raw`, any Carathéodory solution is classically differentiable within $[0, |\bar u|]$ at every
point $t \in [0, |\bar u|]$ with derivative $f(\gamma(t), u_{\mathrm{raw}}(t))$. -/
theorem hasDerivAt_of_continuous {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace U] (f : E → U → E)
    (hf_cont : Continuous (Function.uncurry f))
    {u : MeasurableSignal U} {u_raw : ℝ → U}
    (hu_cont : ContinuousOn u_raw (Set.Icc (0 : ℝ) u.duration))
    (hu_ae : ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) u.duration → (u.toAEEqFun : ℝ → U) t = u_raw t)
    {x₀ : E} {γ : Trajectory E} (hγ : IsCaratheodorySol f u x₀ γ) :
    ∀ t ∈ Set.Icc (0 : ℝ) u.duration,
      HasDerivWithinAt (fun s ↦ γ.eval (Real.toNNReal s))
        (f (γ.eval (Real.toNNReal t)) (u_raw t)) (Set.Icc 0 u.duration) t := by
  let ψ : ℝ → E := fun s ↦ f (γ.eval (Real.toNNReal s)) (u_raw (clampIcc u.duration s).1)
  have hψ_cont : Continuous ψ := hf_cont.comp
    ((γ.continuous_eval.comp continuous_real_toNNReal).prodMk
      ((continuousOn_iff_continuous_domRestrict.1 hu_cont).comp (continuous_clampIcc u.duration)))
  have hψ_eq : ∀ s ∈ Set.Icc (0 : ℝ) u.duration,
      ψ s = f (γ.eval (Real.toNNReal s)) (u_raw s) := fun s hs ↦ by simp only [ψ, clampIcc_coe hs]
  have hγ_int : ∀ s ∈ Set.Icc (0 : ℝ) u.duration,
      γ.eval (Real.toNNReal s) = x₀ + ∫ r in (0 : ℝ)..s, ψ r := fun s hs ↦ by
    rw [hγ.eval_eq hs]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hu_ae, (by simp [ae_iff] : ∀ᵐ (r : ℝ) ∂volume, r ≠ s)] with r hr hne_s hr_Ioc
    rw [Set.uIoc_of_le hs.1] at hr_Ioc
    have hr_Ico : r ∈ Set.Ico (0 : ℝ) u.duration :=
      ⟨hr_Ioc.1.le, (lt_of_le_of_ne hr_Ioc.2 hne_s).trans_le hs.2⟩
    rw [hr hr_Ico, hψ_eq r (Set.Ico_subset_Icc_self hr_Ico)]
  intro t ht
  have hderiv := (hψ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
  rw [hψ_eq t ht] at hderiv
  exact hderiv.hasDerivWithinAt.congr (fun s hs ↦ hγ_int s hs) (hγ_int t ht)

/-! ### 4. Differential flow maps $\bar r$ and $r$ and path-action laws -/

section FlowMaps

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U]

/-- The trajectory-valued differential flow map $\bar r : \mathcal{U}_M \times E \to \mathcal{X}$
sending $(\bar u, x_0)$ to the unique Carathéodory integral curve starting at $x_0$. -/
noncomputable def odeFlowTrajectory (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) : Trajectory E :=
  Classical.choose (existsUnique_caratheodorySol f hf_lip hf_cont hf_bdd u x₀).exists

/-- The endpoint differential flow map $r : \mathcal{U}_M \times E \to E$ given by
$r(\bar u, x_0) = \bar r(\bar u, x_0)(|\bar r(\bar u, x_0)|)$. -/
noncomputable def odeFlow (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) : E :=
  (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).target

theorem odeFlow_def (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    odeFlow f hf_lip hf_cont hf_bdd u x₀ =
      (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).target := by rfl

theorem isCaratheodorySol_odeFlowTrajectory (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    IsCaratheodorySol f u x₀ (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀) :=
  Classical.choose_spec (existsUnique_caratheodorySol f hf_lip hf_cont hf_bdd u x₀).exists

theorem eq_odeFlowTrajectory_of_isCaratheodorySol {f : E → U → E}
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    {u : MeasurableSignal U} {x₀ : E} {γ : Trajectory E} (hγ : IsCaratheodorySol f u x₀ γ) :
    γ = odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀ :=
  (existsUnique_caratheodorySol f hf_lip hf_cont hf_bdd u x₀).unique hγ
    (isCaratheodorySol_odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀)

@[simp] theorem duration_odeFlowTrajectory (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).duration = u.duration :=
  (isCaratheodorySol_odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).duration_eq

@[simp] theorem source_odeFlowTrajectory (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).source = x₀ :=
  (isCaratheodorySol_odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).source_eq

@[simp] theorem target_odeFlowTrajectory (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) :
    (odeFlowTrajectory f hf_lip hf_cont hf_bdd u x₀).target =
      odeFlow f hf_lip hf_cont hf_bdd u x₀ := by rfl

/-- Path-action identity `(PA1)`: the flow along the empty signal leaves every state fixed. -/
@[simp] theorem odeFlow_empty [Nonempty U] (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (x₀ : E) : odeFlow f hf_lip hf_cont hf_bdd MeasurableSignal.empty x₀ = x₀ := by
  have hsol : IsCaratheodorySol f MeasurableSignal.empty x₀ (Trajectory.refl x₀) := ⟨by simp,
    fun t ht ↦ by have h0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1; subst h0; simp⟩
  rw [odeFlow_def, ← eq_odeFlowTrajectory_of_isCaratheodorySol hf_lip hf_cont hf_bdd hsol,
    Trajectory.target_refl]

/-- Path-action concatenation law `(PA2')`: the flow along `u₁.append u₂` composes the flows
along `u₁` and `u₂`. -/
theorem odeFlow_append (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u₁ u₂ : MeasurableSignal U) (x₀ : E) :
    odeFlow f hf_lip hf_cont hf_bdd (u₁.append u₂) x₀ =
      odeFlow f hf_lip hf_cont hf_bdd u₂ (odeFlow f hf_lip hf_cont hf_bdd u₁ x₀) := by
  let γ₁ := odeFlowTrajectory f hf_lip hf_cont hf_bdd u₁ x₀
  let x₁ := odeFlow f hf_lip hf_cont hf_bdd u₁ x₀
  let γ₂ := odeFlowTrajectory f hf_lip hf_cont hf_bdd u₂ x₁
  have hγ₁ := isCaratheodorySol_odeFlowTrajectory f hf_lip hf_cont hf_bdd u₁ x₀
  have hγ₂ := isCaratheodorySol_odeFlowTrajectory f hf_lip hf_cont hf_bdd u₂ x₁
  have hx₁ : γ₁.target = x₁ := rfl
  let γ : Trajectory E :=
    { duration := u₁.duration + u₂.duration
      toFun := fun t ↦ if t.1 ≤ u₁.duration then γ₁.eval (Real.toNNReal t.1)
        else γ₂.eval (Real.toNNReal (t.1 - u₁.duration))
      continuous_toFun := continuous_if_le continuous_subtype_val continuous_const
        (γ₁.continuous_eval.comp (continuous_real_toNNReal.comp
          continuous_subtype_val)).continuousOn
        (γ₂.continuous_eval.comp (continuous_real_toNNReal.comp
          (continuous_subtype_val.sub continuous_const))).continuousOn fun t ht ↦ by
          rw [ht, Real.toNNReal_coe, sub_self, Real.toNNReal_zero, Trajectory.eval_zero,
            hγ₂.source_eq, ← hx₁, Trajectory.target_def, hγ₁.duration_eq] }
  have hdur : ((u₁.duration + u₂.duration : ℝ≥0) : ℝ) = u₁.duration + u₂.duration :=
    NNReal.coe_add u₁.duration u₂.duration
  have hγ_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ u₁.duration →
      γ.eval (Real.toNNReal t) = γ₁.eval (Real.toNNReal t) := fun {t} ht0 ht1 ↦ by
    rw [γ.eval_of_le (Real.toNNReal_le_iff_le_coe.2 (ht1.trans (by simp [γ, NNReal.coe_add])))]
    simp only [γ, Real.coe_toNNReal t ht0, ht1, ↓reduceIte]
  have hγ_ge : ∀ {t : ℝ}, (u₁.duration : ℝ) ≤ t → t ≤ u₁.duration + u₂.duration →
      γ.eval (Real.toNNReal t) = γ₂.eval (Real.toNNReal (t - u₁.duration)) := fun {t} ht1 ht2 ↦ by
    rw [γ.eval_of_le (Real.toNNReal_le_iff_le_coe.2 (by simpa [γ, NNReal.coe_add] using ht2))]
    simp only [γ, Real.coe_toNNReal t ((NNReal.coe_nonneg u₁.duration).trans ht1)]
    split_ifs with hle
    · rw [le_antisymm hle ht1, Real.toNNReal_coe, sub_self, Real.toNNReal_zero,
        Trajectory.eval_zero, hγ₂.source_eq, ← hx₁, Trajectory.target_def, hγ₁.duration_eq]
    · rfl
  have hint_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ u₁.duration →
      ∫ s in (0 : ℝ)..t, f (γ.eval (Real.toNNReal s)) (((u₁.append u₂).toAEEqFun : ℝ → U) s) =
        ∫ s in (0 : ℝ)..t, f (γ₁.eval (Real.toNNReal s)) ((u₁.toAEEqFun : ℝ → U) s) := by
    intro t ht0 ht1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasurableSignal.coeFn_append u₁ u₂,
      (by simp [ae_iff] : ∀ᵐ (s : ℝ) ∂volume, s ≠ t)] with s hs_app hne_t hs_Ioc
    rw [Set.uIoc_of_le ht0] at hs_Ioc
    have hslt : s < u₁.duration := (lt_of_le_of_ne hs_Ioc.2 hne_t).trans_le ht1
    rw [hγ_le hs_Ioc.1.le hslt.le, hs_app ⟨hs_Ioc.1.le, by
      rw [hdur]; linarith [NNReal.coe_nonneg u₂.duration]⟩,
      ite_eq_left_iff.mpr fun h ↦ absurd hslt h]
  have hγ_sol : IsCaratheodorySol f (u₁.append u₂) x₀ γ := by
    refine ⟨(MeasurableSignal.duration_append u₁ u₂).symm, fun t ht ↦ ?_⟩
    rw [MeasurableSignal.duration_append, hdur] at ht
    rcases le_or_gt t u₁.duration with hle | hgt
    · rw [hγ_le ht.1 hle, hγ₁.eval_eq ⟨ht.1, hle⟩, hint_le ht.1 hle]
    · have hF_int := intervalIntegrable_sol f hf_lip hf_cont hf_bdd (u₁.append u₂) γ
        ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨ht.1, by
          rw [MeasurableSignal.duration_append, hdur]; exact ht.2⟩
      have hp1 : ∫ s in (0 : ℝ)..u₁.duration,
          f (γ.eval (Real.toNNReal s)) (((u₁.append u₂).toAEEqFun : ℝ → U) s) = x₁ - x₀ := by
        have h1 := hγ₁.eval_eq ⟨NNReal.coe_nonneg _, le_rfl⟩
        have hev : γ₁.eval u₁.duration = x₁ := by
          rw [← hx₁, Trajectory.target_def, hγ₁.duration_eq]
        rw [Real.toNNReal_coe, hev] at h1
        rw [hint_le (NNReal.coe_nonneg _) le_rfl]; exact eq_sub_iff_add_eq'.2 h1.symm
      have hp2 : ∫ s in (u₁.duration : ℝ)..t,
          f (γ.eval (Real.toNNReal s)) (((u₁.append u₂).toAEEqFun : ℝ → U) s) =
          γ₂.eval (Real.toNNReal (t - u₁.duration)) - x₁ := by
        have h2 : ∫ s in (u₁.duration : ℝ)..t,
              f (γ.eval (Real.toNNReal s)) (((u₁.append u₂).toAEEqFun : ℝ → U) s) =
            ∫ s in (u₁.duration : ℝ)..t, f (γ₂.eval (Real.toNNReal (s - u₁.duration)))
              ((u₂.toAEEqFun : ℝ → U) (s - u₁.duration)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [MeasurableSignal.coeFn_append u₁ u₂,
            (by simp [ae_iff] : ∀ᵐ (s : ℝ) ∂volume, s ≠ t)] with s hs_app hne_t hs_Ioc
          rw [Set.uIoc_of_le hgt.le] at hs_Ioc
          have hslt : s < t := lt_of_le_of_ne hs_Ioc.2 hne_t
          rw [hγ_ge hs_Ioc.1.le (hslt.le.trans ht.2), hs_app
            ⟨(NNReal.coe_nonneg u₁.duration).trans hs_Ioc.1.le, by
              rw [hdur]; exact hslt.trans_le ht.2⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hs_Ioc.1.le)]
        rw [h2, intervalIntegral.integral_comp_sub_right
          (fun r ↦ f (γ₂.eval (Real.toNNReal r)) ((u₂.toAEEqFun : ℝ → U) r)) (u₁.duration : ℝ),
          sub_self]
        exact eq_sub_iff_add_eq'.2
          (hγ₂.eval_eq ⟨sub_nonneg.2 hgt.le, sub_le_iff_le_add'.2 ht.2⟩).symm
      have hu₁m : (u₁.duration : ℝ) ∈ Set.uIcc (0 : ℝ) t := by
        rw [Set.uIcc_of_le ht.1]; exact ⟨NNReal.coe_nonneg _, hgt.le⟩
      rw [hγ_ge hgt.le ht.2, ← intervalIntegral.integral_add_adjacent_intervals
          (hF_int.mono_set (Set.uIcc_subset_Icc Set.left_mem_uIcc hu₁m))
          (hF_int.mono_set (Set.uIcc_subset_Icc hu₁m Set.right_mem_uIcc)), hp1, hp2]; abel
  rw [odeFlow_def, ← eq_odeFlowTrajectory_of_isCaratheodorySol hf_lip hf_cont hf_bdd hγ_sol,
    Trajectory.target_def]
  have hge := hγ_ge (t := ((u₁.duration + u₂.duration : ℝ≥0) : ℝ))
    (by rw [hdur]; linarith [NNReal.coe_nonneg u₂.duration]) hdur.le
  change γ.eval (u₁.duration + u₂.duration) = _
  rw [← Real.toNNReal_coe (r := u₁.duration + u₂.duration), hge, hdur, add_sub_cancel_left,
    Real.toNNReal_coe, ← hγ₂.duration_eq, Trajectory.eval_duration]; rfl

/-- Path-action segmentation law `(PA2)`: splitting `u` at `t` gives
$r(\bar u, x_0) = r(\bar u_{\ge t}, r(\bar u_{< t}, x_0))$. -/
theorem odeFlow_segment (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    (u : MeasurableSignal U) (x₀ : E) (t : ℝ≥0) :
    odeFlow f hf_lip hf_cont hf_bdd u x₀ =
      odeFlow f hf_lip hf_cont hf_bdd (u.drop t)
        (odeFlow f hf_lip hf_cont hf_bdd (u.take t) x₀) := by
  conv_lhs => rw [← MeasurableSignal.take_append_drop u t]
  exact odeFlow_append f hf_lip hf_cont hf_bdd (u.take t) (u.drop t) x₀

end FlowMaps

/-! ### 5. Continuity of $\bar r$ and $r$ -/

private lemma norm_eval_odeFlowTrajectory_le {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace U] {f : E → U → E}
    {L : ℝ≥0} (hL : ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u : U, ‖f 0 u‖ ≤ M) (u : MeasurableSignal U) (x₀ : E) (t : ℝ≥0) :
    ‖(odeFlowTrajectory f ⟨L, hL⟩ hf_cont ⟨M, hM⟩ u x₀).eval t‖ ≤
      (‖x₀‖ + M * u.duration) * Real.exp ((L : ℝ) * u.duration) := by
  let γ := odeFlowTrajectory f ⟨L, hL⟩ hf_cont ⟨M, hM⟩ u x₀
  have hγ := isCaratheodorySol_odeFlowTrajectory f ⟨L, hL⟩ hf_cont ⟨M, hM⟩ u x₀
  let φ : ℝ → ℝ := fun s ↦ ‖γ.eval (Real.toNNReal s)‖
  have hφ_cont : Continuous φ := (γ.continuous_eval.comp continuous_real_toNNReal).norm
  have hφ_le : ∀ s ∈ Set.Icc (0 : ℝ) u.duration,
      φ s ≤ (‖x₀‖ + M * u.duration) + (L : ℝ) * ∫ r in (0 : ℝ)..s, φ r := fun s hs ↦ by
    have hnorm : ‖x₀ + ∫ r in (0 : ℝ)..s,
        f (γ.eval (Real.toNNReal r)) ((u.toAEEqFun : ℝ → U) r)‖ ≤
        ‖x₀‖ + ∫ r in (0 : ℝ)..s, ((L : ℝ) * φ r + M) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        (intervalIntegral.norm_integral_le_of_norm_le hs.1
          (Eventually.of_forall fun r _ ↦ norm_vectorField_le hL hM _ _)
          (((hφ_cont.const_mul (L : ℝ)).add continuous_const).intervalIntegrable 0 s)))
    have hsplit : ∫ r in (0 : ℝ)..s, ((L : ℝ) * φ r + M) =
        (L : ℝ) * (∫ r in (0 : ℝ)..s, φ r) + M * s := by
      rw [intervalIntegral.integral_add ((hφ_cont.const_mul (L : ℝ)).intervalIntegrable 0 s)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s M]
    dsimp only [φ]; rw [hγ.eval_eq hs]
    linarith [hnorm, hsplit, mul_le_mul_of_nonneg_left hs.2 hM0]
  have ht'_mem : ((min t u.duration : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) u.duration :=
    ⟨NNReal.coe_nonneg _, min_le_right _ _⟩
  have hgron := gronwall_integral_le (NNReal.coe_nonneg u.duration) hφ_cont.continuousOn
    (NNReal.coe_nonneg L) hφ_le _ ht'_mem
  rw [← γ.eval_min_duration t, hγ.duration_eq]
  refine (hgron.trans_eq' (by simp only [φ, Real.toNNReal_coe])).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht'_mem.2 (NNReal.coe_nonneg L))) ?_)
  positivity

private lemma norm_eval_sub_eval_le_of_bdd {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace U] {f : E → U → E}
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    {u : MeasurableSignal U} {x₀ : E} {γ : Trajectory E} (hγ : IsCaratheodorySol f u x₀ γ)
    {K : ℝ} (hK : ∀ s : ℝ≥0, ∀ v : U, ‖f (γ.eval s) v‖ ≤ K)
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ u.duration) (ht₂ : t₂ ≤ u.duration) :
    ‖γ.eval t₁ - γ.eval t₂‖ ≤ K * |(t₁ : ℝ) - t₂| := by
  have hi : ∀ {t : ℝ≥0}, t ≤ u.duration → IntervalIntegrable
      (fun s ↦ f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s)) volume 0 t := fun ht ↦
    intervalIntegrable_sol f hf_lip hf_cont hf_bdd u γ ⟨le_rfl, NNReal.coe_nonneg _⟩
      ⟨NNReal.coe_nonneg _, ht⟩
  have he : ∀ {t : ℝ≥0}, t ≤ u.duration → γ.eval t = x₀ + ∫ s in (0 : ℝ)..t,
      f (γ.eval (Real.toNNReal s)) ((u.toAEEqFun : ℝ → U) s) := fun ht ↦ by
    simpa only [Real.toNNReal_coe] using hγ.eval_eq ⟨NNReal.coe_nonneg _, ht⟩
  rw [he ht₁, he ht₂, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi ht₁) (hi ht₂)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hK (Real.toNNReal s) _

private lemma abs_duration_sub_le_dist {U : Type*} [MetricSpace U]
    (u₁ u₂ : MeasurableSignal U) : |(u₁.duration : ℝ) - u₂.duration| ≤ dist u₁ u₂ := by
  rw [MeasurableSignal.dist_eq]
  have hint : 0 ≤ ∫ t in Set.Ico (0 : ℝ) ((min u₁.duration u₂.duration : ℝ≥0) : ℝ),
      dist ((u₁.toAEEqFun : ℝ → U) t) ((u₂.toAEEqFun : ℝ → U) t) :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ dist_nonneg
  have hw := MeasurableSignal.one_le_durationWeight U
  nlinarith [abs_nonneg ((u₁.duration : ℝ) - u₂.duration)]

private lemma tail_eval_norm_le {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace U] {f : E → U → E}
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_cont : Continuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    {u₁ u₂ : MeasurableSignal U} {x₁ x₂ : E} {γ₁ γ₂ : Trajectory E}
    (hγ₁ : IsCaratheodorySol f u₁ x₁ γ₁) (hγ₂ : IsCaratheodorySol f u₂ x₂ γ₂)
    {K A E₁ : ℝ} (hK_nn : 0 ≤ K) (hK₂ : ∀ s : ℝ≥0, ∀ v : U, ‖f (γ₂.eval s) v‖ ≤ K)
    (hle : u₁.duration ≤ u₂.duration)
    (hmin : ‖γ₂.eval u₁.duration - γ₁.eval u₁.duration‖ ≤ A * E₁)
    {t : ℝ≥0} (hgt : u₁.duration < t) :
    ‖γ₂.eval t - γ₁.eval t‖ ≤ A * E₁ + K * dist u₂ u₁ := by
  have hγ₁_eq : γ₁.eval t = γ₁.eval u₁.duration := by
    rw [γ₁.eval_of_ge (hγ₁.duration_eq.symm ▸ hgt.le), Trajectory.target_def, hγ₁.duration_eq]
  have h_tail := norm_eval_sub_eval_le_of_bdd hf_lip hf_cont hf_bdd hγ₂ hK₂
    (min_le_right t u₂.duration) hle
  have habs_le : |((min t u₂.duration : ℝ≥0) : ℝ) - u₁.duration| ≤
      |(u₂.duration : ℝ) - u₁.duration| := by
    rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (le_min hgt.le hle))),
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hle))]
    exact sub_le_sub_right (NNReal.coe_le_coe.2 (min_le_right t u₂.duration)) _
  have htail' : ‖γ₂.eval t - γ₂.eval u₁.duration‖ ≤ K * dist u₂ u₁ := by
    rw [← γ₂.eval_min_duration t, hγ₂.duration_eq]
    exact h_tail.trans (mul_le_mul_of_nonneg_left (habs_le.trans (abs_duration_sub_le_dist u₂ u₁))
      hK_nn)
  have hsum := norm_sub_le_norm_sub_add_norm_sub (γ₂.eval t) (γ₂.eval u₁.duration) (γ₁.eval t)
  nth_rw 2 [hγ₁_eq] at hsum; linarith

/-- Joint continuity of the trajectory flow map $\bar r : \mathcal{U}_M \times E \to \mathcal{X}$
under global Lipschitz continuity in state, uniform continuity, and boundedness at $0$. -/
theorem continuous_odeFlowTrajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MetricSpace U] [BoundedSpace U] (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_uc : UniformContinuous (Function.uncurry f))
    (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M) :
    Continuous (Function.uncurry (odeFlowTrajectory f hf_lip hf_uc.continuous hf_bdd)) := by
  obtain ⟨L, hL⟩ := hf_lip; obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ u : U, ‖f 0 u‖ ≤ M := fun u ↦ (hM₀ u).trans (le_max_left M₀ 0)
  let rbar := odeFlowTrajectory f ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩
  change Continuous (Function.uncurry rbar)
  rw [continuous_iff_continuousAt]; rintro ⟨u₁, x₁⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let γ₁ := rbar u₁ x₁
  have hγ₁ := isCaratheodorySol_odeFlowTrajectory f ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩ u₁ x₁
  let T₁ : ℝ := u₁.duration; let E₁ : ℝ := Real.exp ((L : ℝ) * T₁)
  have hE₁_pos : 0 < E₁ := Real.exp_pos _
  let B : ℝ := (‖x₁‖ + 1 + M * (T₁ + 1)) * Real.exp ((L : ℝ) * (T₁ + 1))
  let K : ℝ := (L : ℝ) * B + M; have hK_nn : 0 ≤ K := by positivity
  let η : ℝ := ε / (4 * ((T₁ + 1) * E₁)); have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.1 hf_uc η hη_pos
  let C₁ : ℝ := 2 * K / δ₀; have hC₁_nn : 0 ≤ C₁ := by positivity
  let δ : ℝ := min 1 (min (ε / (4 * E₁)) (min (ε / (4 * ((C₁ + 1) * E₁))) (ε / (4 * (K + 1)))))
  refine ⟨δ, lt_min zero_lt_one (lt_min (div_pos hε (by positivity))
    (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity)))), ?_⟩
  rintro ⟨u₂, x₂⟩ hp_lt
  have hu_lt : dist u₂ u₁ < δ := (le_max_left _ _).trans_lt hp_lt
  have hx_lt : dist x₂ x₁ < δ := (le_max_right _ _).trans_lt hp_lt
  have hT₂_le : (u₂.duration : ℝ) ≤ T₁ + 1 := by
    linarith [(abs_lt.1 ((abs_duration_sub_le_dist u₂ u₁).trans_lt
      (hu_lt.trans_le (min_le_left _ _)))).2]
  have hx₂_le : ‖x₂‖ ≤ ‖x₁‖ + 1 := by
    have hxn : ‖x₂ - x₁‖ < 1 := by rw [← dist_eq_norm]; exact hx_lt.trans_le (min_le_left _ _)
    linarith [norm_le_norm_add_norm_sub' x₂ x₁]
  let γ₂ := rbar u₂ x₂
  have hγ₂ := isCaratheodorySol_odeFlowTrajectory f ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩ u₂ x₂
  have h_bdd_of : ∀ (u : MeasurableSignal U) (x : E), (u.duration : ℝ) ≤ T₁ + 1 →
      ‖x‖ ≤ ‖x₁‖ + 1 → ∀ s : ℝ≥0, ∀ v : U, ‖f ((rbar u x).eval s) v‖ ≤ K := by
    intro u x hu_le hx_le s v
    have h_ev : ‖(rbar u x).eval s‖ ≤ B :=
      (norm_eval_odeFlowTrajectory_le hL hf_uc.continuous hM0 hM u x s).trans (mul_le_mul
        (by linarith [mul_le_mul_of_nonneg_left hu_le hM0])
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu_le (NNReal.coe_nonneg L)))
        (Real.exp_pos _).le (by positivity))
    exact (norm_vectorField_le hL hM _ v).trans (by
      dsimp only [K]; linarith [mul_le_mul_of_nonneg_left h_ev (NNReal.coe_nonneg L)])
  have hf_bdd_γ₁ := h_bdd_of u₁ x₁ (by linarith) (by linarith)
  have hf_bdd_γ₂ := h_bdd_of u₂ x₂ hT₂_le hx₂_le
  let T_min : ℝ≥0 := min u₂.duration u₁.duration
  let φ : ℝ → ℝ := fun t ↦ ‖γ₂.eval (Real.toNNReal t) - γ₁.eval (Real.toNNReal t)‖
  have hφ_cont : Continuous φ := ((γ₂.continuous_eval.comp continuous_real_toNNReal).sub
    (γ₁.continuous_eval.comp continuous_real_toNNReal)).norm
  let A : ℝ := ‖x₂ - x₁‖ + η * (T₁ + 1) + C₁ * dist u₂ u₁
  have hA_nn : 0 ≤ A := by positivity
  have hφ_le : ∀ t ∈ Set.Icc (0 : ℝ) T_min,
      φ t ≤ A + (L : ℝ) * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    have ht₂ : t ∈ Set.Icc (0 : ℝ) u₂.duration :=
      ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.2 (min_le_left _ _))⟩
    have ht₁ : t ∈ Set.Icc (0 : ℝ) u₁.duration :=
      ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩
    have hii := intervalIntegrable_sol f ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩
    have hi2 := hii u₂ γ₂ ⟨le_rfl, NNReal.coe_nonneg _⟩ ht₂
    have hi1 := hii u₁ γ₁ ⟨le_rfl, NNReal.coe_nonneg _⟩ ht₁
    have hsub : γ₂.eval (Real.toNNReal t) - γ₁.eval (Real.toNNReal t) = (x₂ - x₁) +
        ∫ s in (0 : ℝ)..t, (f (γ₂.eval (Real.toNNReal s)) ((u₂.toAEEqFun : ℝ → U) s) -
          f (γ₁.eval (Real.toNNReal s)) ((u₁.toAEEqFun : ℝ → U) s)) := by
      rw [hγ₂.eval_eq ht₂, hγ₁.eval_eq ht₁]
      dsimp only [γ₁, γ₂, rbar] at hi1 hi2
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub hi2 hi1]
    let g_dist : ℝ → ℝ := fun s ↦ dist ((u₂.toAEEqFun : ℝ → U) s) ((u₁.toAEEqFun : ℝ → U) s)
    have hg_Ioc : IntegrableOn g_dist (Set.Ioc (0 : ℝ) (T_min : ℝ)) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact MeasurableSignal.integrableOn_dist_toAEEqFun u₂ u₁ le_rfl le_rfl
    have hg_ii : IntervalIntegrable g_dist volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        (hg_Ioc.mono_set (Set.Ioc_subset_Ioc_right ht.2))
    have h_markov : ∀ s : ℝ,
        ‖f (γ₁.eval (Real.toNNReal s)) ((u₂.toAEEqFun : ℝ → U) s) -
          f (γ₁.eval (Real.toNNReal s)) ((u₁.toAEEqFun : ℝ → U) s)‖ ≤ η + C₁ * g_dist s := by
      intro s; by_cases hd : g_dist s < δ₀
      · have huc := hδ₀ (show dist (γ₁.eval (Real.toNNReal s), (u₂.toAEEqFun : ℝ → U) s)
            (γ₁.eval (Real.toNNReal s), (u₁.toAEEqFun : ℝ → U) s) < δ₀ by
          simpa [Prod.dist_eq, g_dist] using hd)
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm] at huc
        linarith [mul_nonneg hC₁_nn (dist_nonneg : 0 ≤ g_dist s)]
      · have h2K := ((norm_sub_le (f (γ₁.eval (Real.toNNReal s)) ((u₂.toAEEqFun : ℝ → U) s))
            (f (γ₁.eval (Real.toNNReal s)) ((u₁.toAEEqFun : ℝ → U) s))).trans
          (add_le_add (hf_bdd_γ₁ (Real.toNNReal s) ((u₂.toAEEqFun : ℝ → U) s))
            (hf_bdd_γ₁ (Real.toNNReal s) ((u₁.toAEEqFun : ℝ → U) s)))).trans_eq
          (two_mul K).symm
        linarith [hη_pos.le, (div_mul_cancel₀ (2 * K) hδ₀_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (not_lt.1 hd) hC₁_nn)]
    have hnorm : φ t ≤
        ‖x₂ - x₁‖ + ∫ s in (0 : ℝ)..t, ((L : ℝ) * φ s + (η + C₁ * g_dist s)) := by
      dsimp only [φ]; rw [hsub]
      refine (norm_add_le _ _).trans (add_le_add le_rfl
        (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s _ ↦
          (norm_sub_le_norm_sub_add_norm_sub _
            (f (γ₁.eval (Real.toNNReal s)) ((u₂.toAEEqFun : ℝ → U) s)) _).trans
            (add_le_add (hL _ _ _) (h_markov s)))
          (((hφ_cont.const_mul (L : ℝ)).intervalIntegrable 0 t).add
            (intervalIntegrable_const.add (hg_ii.const_mul C₁)))))
    have hsplit : ∫ s in (0 : ℝ)..t, ((L : ℝ) * φ s + (η + C₁ * g_dist s)) =
        (L : ℝ) * (∫ s in (0 : ℝ)..t, φ s) + (η * t + C₁ * ∫ s in (0 : ℝ)..t, g_dist s) := by
      rw [intervalIntegral.integral_add ((hφ_cont.const_mul (L : ℝ)).intervalIntegrable 0 t)
          (intervalIntegrable_const.add (hg_ii.const_mul C₁)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (hg_ii.const_mul C₁),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm t η, intervalIntegral.integral_const_mul]
    have hg_le : ∫ s in (0 : ℝ)..t, g_dist s ≤ dist u₂ u₁ := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine (setIntegral_mono_set hg_Ioc (Eventually.of_forall fun _ ↦ dist_nonneg)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))).trans ?_
      rw [← integral_Ico_eq_integral_Ioc, MeasurableSignal.dist_eq]
      linarith [mul_nonneg (MeasurableSignal.durationWeight_pos U).le
        (abs_nonneg ((u₂.duration : ℝ) - u₁.duration))]
    have hηt : η * t ≤ η * (T₁ + 1) := mul_le_mul_of_nonneg_left
      (ht.2.trans (by linarith [NNReal.coe_le_coe.2 (min_le_right u₂.duration u₁.duration)]))
      hη_pos.le
    dsimp only [A]; linarith [hnorm, hsplit, hηt, mul_le_mul_of_nonneg_left hg_le hC₁_nn]
  have hgron := gronwall_integral_le (NNReal.coe_nonneg T_min) hφ_cont.continuousOn
    (NNReal.coe_nonneg L) hφ_le
  have h_on_min : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T_min → φ t ≤ A * E₁ := fun ht ↦
    (hgron _ ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (ht.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))) (NNReal.coe_nonneg L))) hA_nn)
  have h_all_t : ∀ t : ℝ≥0, dist (γ₂.eval t) (γ₁.eval t) ≤ A * E₁ + K * dist u₂ u₁ := by
    intro t; rw [dist_eq_norm]
    rcases le_or_gt t T_min with hle | hgt
    · exact (by simpa only [φ, Real.toNNReal_coe] using
        h_on_min ⟨NNReal.coe_nonneg t, hle⟩ : ‖γ₂.eval t - γ₁.eval t‖ ≤ A * E₁).trans
        (le_add_of_nonneg_right (mul_nonneg hK_nn dist_nonneg))
    · have hmin_eq : ‖γ₂.eval T_min - γ₁.eval T_min‖ ≤ A * E₁ := by
        simpa only [φ, Real.toNNReal_coe] using h_on_min ⟨NNReal.coe_nonneg T_min, le_rfl⟩
      rcases le_total u₁.duration u₂.duration with h12 | h21
      · have hT : T_min = u₁.duration := min_eq_right h12
        exact tail_eval_norm_le ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩ hγ₁ hγ₂ hK_nn hf_bdd_γ₂ h12
          (hT ▸ hmin_eq) (hT ▸ hgt)
      · have hT : T_min = u₂.duration := min_eq_left h21
        have hswap := tail_eval_norm_le ⟨L, hL⟩ hf_uc.continuous ⟨M, hM⟩ hγ₂ hγ₁ hK_nn hf_bdd_γ₁
          h21 (by rw [norm_sub_rev]; exact hT ▸ hmin_eq) (hT ▸ hgt)
        rwa [norm_sub_rev, dist_comm u₁ u₂] at hswap
  have h_dist_le : dist γ₂ γ₁ ≤ A * E₁ + (K + 1) * dist u₂ u₁ := by
    rw [Trajectory.dist_eq_iSup, NNReal.dist_eq, hγ₂.duration_eq, hγ₁.duration_eq]
    linarith [ciSup_le h_all_t, abs_duration_sub_le_dist u₂ u₁]
  have hT₁_pos : 0 < T₁ + 1 := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) zero_lt_one
  have hC₁_pos : 0 < C₁ + 1 := add_pos_of_nonneg_of_pos hC₁_nn zero_lt_one
  have hK₁_pos : 0 < K + 1 := add_pos_of_nonneg_of_pos hK_nn zero_lt_one
  have h1 : ‖x₂ - x₁‖ * E₁ < ε / 4 := by
    have hx : ‖x₂ - x₁‖ < ε / (4 * E₁) := by
      rw [← dist_eq_norm]; exact hx_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_lt_mul_of_pos_right hx hE₁_pos).trans_eq (by field_simp [hE₁_pos.ne'])
  have h2 : η * (T₁ + 1) * E₁ = ε / 4 := by dsimp only [η]; field_simp [hT₁_pos.ne', hE₁_pos.ne']
  have h3 : C₁ * dist u₂ u₁ * E₁ < ε / 4 := by
    have hu : dist u₂ u₁ < ε / (4 * ((C₁ + 1) * E₁)) := hu_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu hC₁_pos) hE₁_pos
    calc C₁ * dist u₂ u₁ * E₁ ≤ (C₁ + 1) * dist u₂ u₁ * E₁ := by gcongr; linarith
      _ < ε / 4 := hlt.trans_eq (by field_simp [hC₁_pos.ne', hE₁_pos.ne'])
  have h4 : (K + 1) * dist u₂ u₁ < ε / 4 := by
    have hu : dist u₂ u₁ < ε / (4 * (K + 1)) := hu_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_lt_mul_of_pos_left hu hK₁_pos).trans_eq (by field_simp [hK₁_pos.ne'])
  have hA_eq : A * E₁ = ‖x₂ - x₁‖ * E₁ + η * (T₁ + 1) * E₁ + C₁ * dist u₂ u₁ * E₁ := by
    dsimp only [A]; ring
  change dist γ₂ γ₁ < ε; linarith

/-- Joint continuity of the endpoint differential flow map $r : \mathcal{U}_M \times E \to E$
under global Lipschitz continuity in state, uniform continuity, and boundedness at $0$. -/
theorem continuous_odeFlow {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MetricSpace U] [BoundedSpace U] (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_uc : UniformContinuous (Function.uncurry f))
    (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M) :
    Continuous (Function.uncurry (odeFlow f hf_lip hf_uc.continuous hf_bdd)) :=
  Trajectory.continuous_target.comp (continuous_odeFlowTrajectory f hf_lip hf_uc hf_bdd)

end Papers.arxiv_2402_18323
