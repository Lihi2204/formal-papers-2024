module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.NashOneDim
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_10232.PenaltyProperties
public import Papers.arxiv_2403_10232.ProximalUpdates
public import Papers.arxiv_2403_10232.SmoothnessKL

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Kurdyka–Łojasiewicz Property of $Q$: Arbitrary $C^\infty$ Counterexample & Semialgebraic Repair

This module formalizes Section IV.A, Proposition 4 (`main.tex`,
lines 902–907) of Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`)
under standard Lean axioms:

1. **Refutation of arbitrary $C^2$/$C^\infty$ activations**: constructs the flat oscillatory
   $C^\infty$ activation `flatOscillatoryAct x = expNegInvGlue x * (2 + Real.sin (x⁻¹ ^ 2))`,
   proves `ContDiff ℝ ∞ flatOscillatoryAct` (hence `ContDiff ℝ 2`), and shows on a single-layer
   network that `(0 : _ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Q 0` while `Q` fails
   `VariationalAnalysis.HasLocalSubdiffKLAt Q 0`, `HasPowerKLAt Q 0`, and
   `VariationalAnalysis.IsSubdiffKLFun Q`.
2. **Semialgebraic KL property of $Q$**: proves that whenever every activation `act j` is
   univariate semialgebraic (`TauCeti.IsUnarySemialgebraic (act j)`), the coordinate pullback
   `totalObjectiveEReal ... ∘ coordToDNNNSRStateEquiv l n d` is semialgebraic in the extended-real
   sense (`VariationalAnalysis.IsSemialgebraicEReal`), using the Burer–Monteiro characterization of
   `Matrix.nuclearNorm` to show definability in `Real.semialgebraicOMinimalStructure`, and deduces
   `VariationalAnalysis.IsSubdiffKLFun (totalObjectiveEReal ...)` via the Bolte–Daniilidis–Lewis
   theorem.
3. **Concrete smooth semialgebraic activation witness**: verifies that
   `rationalSigmoid x = x / Real.sqrt (1 + x ^ 2)` is simultaneously real-analytic/smooth and
   univariate semialgebraic, yielding `VariationalAnalysis.IsSubdiffKLFun`.

## Source correspondence

Read against `main.tex` (Section IV.A, lines 902–907):
- Proposition 4 negative counterexample: `flatOscillatoryAct`, `flatOscillatoryAct_def`,
  `contDiff_flatOscillatoryAct`, `contDiff_two_flatOscillatoryAct`,
  `exists_contDiff_activation_not_isSubdiffKLFun_totalObjectiveEReal`.
- Proposition 4 positive semialgebraic theorem: `coordToDNNNSRStateEquiv`,
  `coordToDNNNSRStateEquiv_def`, `isSemialgebraicEReal_totalObjectiveEReal_comp`,
  `proposition_4_isSubdiffKLFun_totalObjectiveEReal`,
  `proposition_4_isSubdiffKLFun_of_isSemialgebraicEReal_comp`.
- Smooth semialgebraic witness: `rationalSigmoid`, `rationalSigmoid_def`,
  `contDiff_rationalSigmoid`, `isUnarySemialgebraic_rationalSigmoid`,
  `isSubdiffKLFun_totalObjectiveEReal_rationalSigmoid`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Polynomial Matrix Optimization
open scoped Topology ContDiff RealInnerProductSpace

/-! ### 1. Smooth Oscillatory Counterexample Refuting Arbitrary-$C^2$/$C^\infty$ Proposition 4 -/

section Counterexample

/-- Flat oscillatory $C^\infty$ activation function
`x ↦ expNegInvGlue x * (2 + Real.sin (x⁻¹ ^ 2))`. -/
noncomputable def flatOscillatoryAct (x : ℝ) : ℝ :=
  expNegInvGlue x * (2 + Real.sin (x⁻¹ ^ 2))

/-- Definitional expansion of `flatOscillatoryAct`. -/
theorem flatOscillatoryAct_def (x : ℝ) :
    flatOscillatoryAct x = expNegInvGlue x * (2 + Real.sin (x⁻¹ ^ 2)) := by rfl

theorem flatOscillatoryAct_nonneg (x : ℝ) : 0 ≤ flatOscillatoryAct x := by
  rw [flatOscillatoryAct_def]
  exact mul_nonneg (expNegInvGlue.nonneg x) (by linarith [Real.neg_one_le_sin (x⁻¹ ^ 2)])

theorem flatOscillatoryAct_of_nonpos {x : ℝ} (hx : x ≤ 0) : flatOscillatoryAct x = 0 := by
  rw [flatOscillatoryAct_def, expNegInvGlue.zero_of_nonpos hx, zero_mul]

theorem flatOscillatoryAct_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < flatOscillatoryAct x := by
  rw [flatOscillatoryAct_def]
  exact mul_pos (expNegInvGlue.pos_of_pos hx) (by linarith [Real.neg_one_le_sin (x⁻¹ ^ 2)])

private noncomputable def oscillatoryTerm (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin (x⁻¹ ^ 2) + q.eval x⁻¹ * Real.cos (x⁻¹ ^ 2)) * expNegInvGlue x

private lemma tendsto_oscillatoryTerm_zero (p q : ℝ[X]) :
    Tendsto (oscillatoryTerm p q) (𝓝 0) (𝓝 0) := by
  have hp : Tendsto (fun x ↦ (p.eval x⁻¹ * expNegInvGlue x) * Real.sin (x⁻¹ ^ 2)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x ↦ |p.eval x⁻¹ * expNegInvGlue x|) (fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · simpa only [abs_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).abs
  have hq : Tendsto (fun x ↦ (q.eval x⁻¹ * expNegInvGlue x) * Real.cos (x⁻¹ ^ 2)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x ↦ |q.eval x⁻¹ * expNegInvGlue x|) (fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · simpa only [abs_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).abs
  have hsum := hp.add hq
  rw [add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  simp only [oscillatoryTerm]
  ring

private lemma hasDerivAt_oscillatoryTerm (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (oscillatoryTerm p q)
      (oscillatoryTerm (X ^ 2 * (p - derivative (R := ℝ) p) + 2 * X ^ 3 * q)
        (X ^ 2 * (q - derivative (R := ℝ) q) - 2 * X ^ 3 * p) x) x := by
  set p' := X ^ 2 * (p - derivative (R := ℝ) p) + 2 * X ^ 3 * q
  set q' := X ^ 2 * (q - derivative (R := ℝ) q) - 2 * X ^ 3 * p
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hzero : oscillatoryTerm p' q' x = 0 := by
      simp only [oscillatoryTerm, expNegInvGlue.zero_of_nonpos hx.le, mul_zero]
    rw [hzero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp only [oscillatoryTerm, expNegInvGlue.zero_of_nonpos hy.le, mul_zero]
  · have hzero0 : oscillatoryTerm p q 0 = 0 := by
      simp only [oscillatoryTerm, expNegInvGlue.zero_of_nonpos le_rfl, mul_zero]
    have hzero1 : oscillatoryTerm p' q' 0 = 0 := by
      simp only [oscillatoryTerm, expNegInvGlue.zero_of_nonpos le_rfl, mul_zero]
    rw [hzero1, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_oscillatoryTerm_zero (p * X) (q * X)).mono_left inf_le_left).congr fun y ↦ ?_
    rw [slope_def_field, hzero0, sub_zero, div_eq_mul_inv]
    simp only [oscillatoryTerm, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  · have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have hinv_sq : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ 2) (2 * x⁻¹ * -(x ^ 2)⁻¹) x :=
      ((hasDerivAt_pow 2 x⁻¹).comp x hinv).congr_deriv (by simp)
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (y⁻¹ ^ 2))
        (Real.cos (x⁻¹ ^ 2) * (2 * x⁻¹ * -(x ^ 2)⁻¹)) x :=
      (Real.hasDerivAt_sin _).comp x hinv_sq
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (y⁻¹ ^ 2))
        (-Real.sin (x⁻¹ ^ 2) * (2 * x⁻¹ * -(x ^ 2)⁻¹)) x :=
      (Real.hasDerivAt_cos _).comp x hinv_sq
    have hp : HasDerivAt (fun y : ℝ ↦ p.eval y⁻¹)
        ((derivative (R := ℝ) p).eval x⁻¹ * -(x ^ 2)⁻¹) x := (p.hasDerivAt x⁻¹).comp x hinv
    have hq : HasDerivAt (fun y : ℝ ↦ q.eval y⁻¹)
        ((derivative (R := ℝ) q).eval x⁻¹ * -(x ^ 2)⁻¹) x := (q.hasDerivAt x⁻¹).comp x hinv
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y⁻¹))
        (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x := by
      have hexp0 := ((hasDerivAt_neg x⁻¹).comp x hinv).exp
      refine hexp0.congr_deriv ?_
      change Real.exp (-x⁻¹) * (-1 * -(x ^ 2)⁻¹) = Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)
      ring
    have hcomb := (((hp.mul hsin).add (hq.mul hcos)).mul hexp)
    refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp only [Pi.mul_apply, Pi.add_apply, oscillatoryTerm, expNegInvGlue, hy.not_ge, ↓reduceIte]
    · simp only [Pi.mul_apply, Pi.add_apply, oscillatoryTerm, p', q',
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, expNegInvGlue, hx.not_ge, ↓reduceIte]
      have hsq : -(x ^ 2)⁻¹ = -(x⁻¹ ^ 2) := by rw [inv_pow]
      rw [hsq]
      ring

private lemma contDiff_oscillatoryTerm (p q : ℝ[X]) :
    ContDiff ℝ ∞ (oscillatoryTerm p q) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.mpr <|
      Differentiable.continuous (fun x ↦ (hasDerivAt_oscillatoryTerm p q x).differentiableAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_oscillatoryTerm p q x).differentiableAt, by simp, ?_⟩
    have hderiv : deriv (oscillatoryTerm p q) =
        oscillatoryTerm (X ^ 2 * (p - derivative (R := ℝ) p) + 2 * X ^ 3 * q)
          (X ^ 2 * (q - derivative (R := ℝ) q) - 2 * X ^ 3 * p) :=
      funext fun x ↦ (hasDerivAt_oscillatoryTerm p q x).deriv
    rw [hderiv]
    exact ih _ _

/-- `flatOscillatoryAct` is infinitely continuously differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_flatOscillatoryAct : ContDiff ℝ ∞ flatOscillatoryAct := by
  have hrew : flatOscillatoryAct = fun x ↦ oscillatoryTerm 1 0 x + 2 * expNegInvGlue x := by
    ext x
    simp only [flatOscillatoryAct_def, oscillatoryTerm, Polynomial.eval_one, Polynomial.eval_zero,
      one_mul, zero_mul, add_zero]
    ring
  rw [hrew]
  exact (contDiff_oscillatoryTerm 1 0).add
    (contDiff_const.mul (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))))

/-- `flatOscillatoryAct` is twice continuously differentiable (`C^2`) on `ℝ`. -/
theorem contDiff_two_flatOscillatoryAct : ContDiff ℝ 2 flatOscillatoryAct :=
  contDiff_flatOscillatoryAct.of_le (by simp)

private lemma sin_add_nat_mul_two_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x :=
  (Real.sin_periodic.nat_mul k) x

private lemma neg_sqrt_add_pi_gt_exp_neg_one (T : ℝ) (hT : 4 ≤ T) :
    Real.exp (-Real.sqrt T) < 3 * Real.exp (-Real.sqrt (T + Real.pi)) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hT_pos : 0 < T := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : T + Real.pi < (Real.sqrt T + 1) ^ 2 := by
    have h1 : (Real.sqrt T + 1) ^ 2 = T + 2 * Real.sqrt T + 1 := by
      rw [add_sq, Real.sq_sqrt hT_pos.le]; ring
    linarith
  have hlt1 : Real.sqrt (T + Real.pi) - Real.sqrt T < 1 := by
    have hlt : Real.sqrt (T + Real.pi) < Real.sqrt T + 1 := Real.sqrt_lt' (by positivity) |>.mpr hsq
    linarith
  have hexp_lt : Real.exp (Real.sqrt (T + Real.pi) - Real.sqrt T) < 3 :=
    (Real.exp_strictMono hlt1).trans (Real.exp_one_lt_d9.trans (by norm_num))
  have hmul := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-Real.sqrt (T + Real.pi)))
  rw [← Real.exp_add, show Real.sqrt (T + Real.pi) - Real.sqrt T + -Real.sqrt (T + Real.pi) =
    -Real.sqrt T by ring] at hmul
  linarith

private lemma exists_oscillatory_interior_min (k : ℕ) :
    let T := 2 * ((k : ℝ) + 1) * Real.pi + 3 * Real.pi / 2
    let c := (Real.sqrt (T + Real.pi))⁻¹
    let a := (Real.sqrt (T - Real.pi))⁻¹
    ∃ b ∈ Set.Ioo c a,
      0 < flatOscillatoryAct b ∧
      flatOscillatoryAct b ≤ Real.exp (-Real.sqrt T) ∧
      IsMinOn flatOscillatoryAct (Set.Icc c a) b := by
  intro T c a
  let m : ℝ := (Real.sqrt T)⁻¹
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hT_ge : 4 ≤ T := by
    dsimp [T]; nlinarith
  have hT_sub_gt1 : 1 < T - Real.pi := by
    dsimp [T]; nlinarith
  have hsqrt_c : 0 < Real.sqrt (T + Real.pi) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_m : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_a : 1 < Real.sqrt (T - Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hcm : c < m := by
    dsimp [c, m]
    exact inv_strictAnti₀ hsqrt_m (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hma : m < a := by
    dsimp [m, a]
    exact inv_strictAnti₀ (by linarith) (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hm_mem : m ∈ Set.Icc c a := ⟨hcm.le, hma.le⟩
  have hcont : Continuous flatOscillatoryAct := contDiff_flatOscillatoryAct.continuous
  obtain ⟨b, hb_mem, hb_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨m, hm_mem⟩ hcont.continuousOn
  have hc_pos : 0 < c := inv_pos.mpr hsqrt_c
  have hm_pos : 0 < m := inv_pos.mpr hsqrt_m
  have ha_pos : 0 < a := inv_pos.mpr (by linarith)
  have hsin_m : Real.sin (m⁻¹ ^ 2) = -1 := by
    have hm_sq : m⁻¹ ^ 2 = 3 * Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [m]; rw [inv_inv, Real.sq_sqrt (by linarith)]; dsimp [T]; push_cast; ring
    rw [hm_sq, sin_add_nat_mul_two_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hsin_c : Real.sin (c⁻¹ ^ 2) = 1 := by
    have hc_sq : c⁻¹ ^ 2 = Real.pi / 2 + ((k + 2 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [c]; rw [inv_inv, Real.sq_sqrt (by linarith)]; dsimp [T]; push_cast; ring
    rw [hc_sq, sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_a : Real.sin (a⁻¹ ^ 2) = 1 := by
    have ha_sq : a⁻¹ ^ 2 = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [a]; rw [inv_inv, Real.sq_sqrt (by linarith)]; dsimp [T]; push_cast; ring
    rw [ha_sq, sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hval_m : flatOscillatoryAct m = Real.exp (-Real.sqrt T) := by
    rw [flatOscillatoryAct_def, hsin_m, show expNegInvGlue m = Real.exp (-m⁻¹) by
      simp [expNegInvGlue, hm_pos.not_ge], show m⁻¹ = Real.sqrt T by simp [m]]
    ring
  have hval_c : flatOscillatoryAct c = 3 * Real.exp (-Real.sqrt (T + Real.pi)) := by
    rw [flatOscillatoryAct_def, hsin_c, show expNegInvGlue c = Real.exp (-c⁻¹) by
      simp [expNegInvGlue, hc_pos.not_ge], show c⁻¹ = Real.sqrt (T + Real.pi) by simp [c]]
    ring
  have hval_a : flatOscillatoryAct a = 3 * Real.exp (-Real.sqrt (T - Real.pi)) := by
    rw [flatOscillatoryAct_def, hsin_a, show expNegInvGlue a = Real.exp (-a⁻¹) by
      simp [expNegInvGlue, ha_pos.not_ge], show a⁻¹ = Real.sqrt (T - Real.pi) by simp [a]]
    ring
  have hlt_c : flatOscillatoryAct m < flatOscillatoryAct c := by
    rw [hval_m, hval_c]; exact neg_sqrt_add_pi_gt_exp_neg_one T hT_ge
  have hlt_a : flatOscillatoryAct m < flatOscillatoryAct a := by
    rw [hval_m, hval_a]
    have hexp_le : Real.exp (-Real.sqrt T) ≤ Real.exp (-Real.sqrt (T - Real.pi)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (by linarith)))
    linarith [Real.exp_pos (-Real.sqrt (T - Real.pi))]
  have hbm : flatOscillatoryAct b ≤ Real.exp (-Real.sqrt T) := by
    rw [← hval_m]; exact hb_min hm_mem
  have hb_ne_c : b ≠ c := fun h ↦ by linarith [h ▸ hbm, hval_m ▸ hlt_c]
  have hb_ne_a : b ≠ a := fun h ↦ by linarith [h ▸ hbm, hval_m ▸ hlt_a]
  have hb_oo : b ∈ Set.Ioo c a :=
    ⟨lt_of_le_of_ne hb_mem.1 (Ne.symm hb_ne_c), lt_of_le_of_ne hb_mem.2 hb_ne_a⟩
  exact ⟨b, hb_oo, flatOscillatoryAct_pos_of_pos (hc_pos.trans hb_oo.1), hbm, hb_min⟩

private abbrev dOne : Fin 2 → ℕ := fun _ ↦ 1

private lemma single_layer_totalObjectiveReal_eq
    (act : Fin 1 → ℝ → ℝ) (ξ : DNNNSRState 0 1 dOne) :
    totalObjectiveReal 0 dOne act (Set.univ : Set (Fin (dOne 0) × Fin 1))
      (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
      (fun _ ↦ 1) ξ.fst ξ.snd.fst ξ.snd.snd =
    (act 0 (paramBias ξ.snd.snd 0 0)) ^ 2 + (paramWeight ξ.snd.snd 0 0 0) ^ 2 +
      (1 / 2 : ℝ) * (paramWeight ξ.snd.snd 0 0 0 - slackMatrix ξ.snd.fst 0 0 0) ^ 2 +
      Matrix.nuclearNorm (slackMatrix ξ.snd.fst 0) := by
  have hfcnn : fcnnOutput 0 dOne act ξ.snd.snd
      (colVec (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) 0) 0 =
      act 0 (paramBias ξ.snd.snd 0 0) := by
    rw [fcnnOutput_eq_layerForward, layerForward_apply]
    simp
  have hloss : matrixRegLoss 0 dOne act (Set.univ : Set (Fin (dOne 0) × Fin 1))
      (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) rfl 1 ξ.snd.snd =
      (act 0 (paramBias ξ.snd.snd 0 0)) ^ 2 + (paramWeight ξ.snd.snd 0 0 0) ^ 2 := by
    rw [matrixRegLoss_def]
    simp [Matrix.hadamard_apply, reconstructMatrixCast_apply, hfcnn]
  have hcouple : smoothCoupling 0 dOne act (Set.univ : Set (Fin (dOne 0) × Fin 1))
      (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) rfl 1 Fin.elim0 (fun _ ↦ 1)
      ξ.fst ξ.snd.fst ξ.snd.snd =
      (act 0 (paramBias ξ.snd.snd 0 0)) ^ 2 + (paramWeight ξ.snd.snd 0 0 0) ^ 2 +
        (1 / 2 : ℝ) * (paramWeight ξ.snd.snd 0 0 0 - slackMatrix ξ.snd.fst 0 0 0) ^ 2 := by
    rw [smoothCoupling_def, hloss, Fin.sum_univ_one, Fin.sum_univ_one]
    have hsq : ‖ξ.snd.fst 0 - (ξ.snd.snd 0).fst‖ ^ 2 =
        (paramWeight ξ.snd.snd 0 0 0 - slackMatrix ξ.snd.fst 0 0 0) ^ 2 := by
      have h := norm_sq_sub_weight_slack ξ.snd.fst ξ.snd.snd 0
      simpa using h
    rw [hsq]
    simp only [Fin.sum_univ_zero, add_zero]
    norm_num
  rw [totalObjectiveReal_def, hcouple]
  simp [rV_def]

private lemma flatOscillatoryAct_not_kl_dOne :
    let act : Fin 1 → ℝ → ℝ := fun _ ↦ flatOscillatoryAct
    let Q := totalObjectiveEReal 0 dOne act (Set.univ : Set (Fin (dOne 0) × Fin 1))
      (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
      (fun _ ↦ 1) 1
    (0 : DNNNSRState 0 1 dOne →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Q 0 ∧
      ¬ VariationalAnalysis.HasLocalSubdiffKLAt Q 0 ∧
      ¬ HasPowerKLAt Q 0 ∧
      ¬ VariationalAnalysis.IsSubdiffKLFun Q := by
  let act : Fin 1 → ℝ → ℝ := fun _ ↦ flatOscillatoryAct
  let Q := totalObjectiveEReal 0 dOne act (Set.univ : Set (Fin (dOne 0) × Fin 1))
    (0 : Matrix (Fin (dOne 0)) (Fin 1) ℝ) rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
    (fun _ ↦ 1) 1
  have hQ0_eq : Q 0 = 0 := by
    have h0 : paramsLinfNorm (0 : DNNNSRState 0 1 dOne).snd.snd ≤ 1 := by
      change paramsLinfNorm (0 : FCNNParams 0 dOne) ≤ 1
      rw [paramsLinfNorm_zero]; exact zero_le_one
    have hv0 : slackMatrix (0 : WeightSlackSpace 0 dOne) 0 = 0 := by
      ext r c; simp [slackMatrix_apply]
    rw [show Q 0 = totalObjectiveEReal 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1)
      Fin.elim0 (fun _ ↦ 1) 1 0 from rfl,
      totalObjectiveEReal_of_le 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
        (fun _ ↦ 1) h0,
      single_layer_totalObjectiveReal_eq]
    change (((act 0 (paramBias (0 : FCNNParams 0 dOne) 0 0)) ^ 2 +
      (paramWeight (0 : FCNNParams 0 dOne) 0 0 0) ^ 2 +
      (1 / 2 : ℝ) * (paramWeight (0 : FCNNParams 0 dOne) 0 0 0 -
        slackMatrix (0 : WeightSlackSpace 0 dOne) 0 0 0) ^ 2 +
      Matrix.nuclearNorm (slackMatrix (0 : WeightSlackSpace 0 dOne) 0) : ℝ) : EReal) = 0
    rw [hv0, Matrix.nuclearNorm_zero]
    simp [act, flatOscillatoryAct_of_nonpos le_rfl]
  have hQ_nonneg : ∀ ξ : DNNNSRState 0 1 dOne, (0 : EReal) ≤ Q ξ := fun ξ ↦
    totalObjectiveEReal_nonneg 0 dOne act Set.univ 0 rfl (α := Fin.elim0) (μ_h := Fin.elim0)
      zero_le_one (fun i ↦ i.elim0) (fun _ ↦ zero_le_one) (fun i ↦ i.elim0) (fun _ ↦ zero_le_one)
      1 ξ
  have h0_mem : (0 : DNNNSRState 0 1 dOne →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Q 0 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by rw [hQ0_eq]; exact EReal.coe_ne_bot 0) (by rw [hQ0_eq]; exact EReal.coe_ne_top 0)
      (Eventually.of_forall fun ξ ↦ by rw [hQ0_eq]; exact hQ_nonneg ξ)
  have hnot_kl0 : ¬ VariationalAnalysis.HasLocalSubdiffKLAt Q 0 := by
    rintro ⟨_, _, U, hU, η, ψ, hdes, hkl⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
    let T : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + 1) * Real.pi + 3 * Real.pi / 2
    have hT_sub_tendsto : Tendsto (fun k : ℕ ↦ T k - Real.pi) atTop atTop := by
      have hge : ∀ k : ℕ, 2 * Real.pi * (k : ℝ) ≤ T k - Real.pi := fun k ↦ by
        dsimp [T]; nlinarith [Real.pi_gt_three]
      exact tendsto_atTop_mono hge
        ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
    have ha_tendsto : Tendsto (fun k : ℕ ↦ (Real.sqrt (T k - Real.pi))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hT_sub_tendsto)
    have hT_tendsto : Tendsto T atTop atTop := by
      have hge : ∀ k : ℕ, T k - Real.pi ≤ T k := fun _ ↦ by linarith [Real.pi_gt_three]
      exact tendsto_atTop_mono hge hT_sub_tendsto
    have hexp_tendsto : Tendsto (fun k : ℕ ↦ (Real.exp (-Real.sqrt (T k))) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-Real.sqrt (T k))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hT_tendsto))
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
    obtain ⟨k, hk_r, hk_eta⟩ :=
      ((ha_tendsto.eventually (gt_mem_nhds hr_pos)).and
        (hexp_tendsto.eventually (gt_mem_nhds hdes.eta_pos))).exists
    obtain ⟨b, hb_oo, hb_act_pos, hb_act_le, hb_min⟩ := exists_oscillatory_interior_min k
    let c := (Real.sqrt (T k + Real.pi))⁻¹
    let a := (Real.sqrt (T k - Real.pi))⁻¹
    have hc_pos : 0 < c := by dsimp [c, T]; positivity
    have hb_pos : 0 < b := hc_pos.trans hb_oo.1
    have ha_lt_one : a < 1 := by
      dsimp [a, T]
      have h1 : 1 < Real.sqrt (2 * ((k : ℝ) + 1) * Real.pi + 3 * Real.pi / 2 - Real.pi) :=
        Real.lt_sqrt_of_sq_lt (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k])
      exact inv_lt_one_of_one_lt₀ h1
    have hb_lt_one : b < 1 := hb_oo.2.trans ha_lt_one
    let θ_k : FCNNParams 0 dOne :=
      mkFCNNParams (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ b))
    let ξ_k : DNNNSRState 0 1 dOne := WithLp.toLp 2 (0, WithLp.toLp 2 (0, θ_k))
    have hθk_box : paramsLinfNorm θ_k ≤ 1 := by
      rw [paramsLinfNorm_le_iff _ zero_le_one]
      refine ⟨fun j r c' ↦ by simp [θ_k, mkFCNNParams_def], fun j r ↦ ?_⟩
      simpa [θ_k, mkFCNNParams_def, abs_of_pos hb_pos] using hb_lt_one.le
    have hnorm_ξk : ‖ξ_k‖ = b := by
      have hsq : ‖ξ_k‖ ^ 2 = b ^ 2 := by
        have h0 : ‖ξ_k.fst‖ ^ 2 = 0 := by simp [ξ_k]
        have h1 : ‖ξ_k.snd.fst‖ ^ 2 = 0 := by simp [ξ_k]
        have hθ : ‖ξ_k.snd.snd‖ ^ 2 = b ^ 2 := by
          change ‖θ_k‖ ^ 2 = b ^ 2
          rw [norm_sq_fcnnParams]
          simp [θ_k, mkFCNNParams_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖ξ_k.fst‖ ^ 2 + (‖ξ_k.snd.fst‖ ^ 2 + ‖ξ_k.snd.snd‖ ^ 2) = b ^ 2
        rw [h0, h1, hθ]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hb_pos.le).mp hsq
    have hξk_U : ξ_k ∈ U := hr_ball <| by
      rw [Metric.mem_ball, dist_zero_right, hnorm_ξk]
      exact hb_oo.2.trans hk_r
    have hQξk_eq : Q ξ_k = (((flatOscillatoryAct b) ^ 2 : ℝ) : EReal) := by
      have hbox : paramsLinfNorm ξ_k.snd.snd ≤ 1 := hθk_box
      rw [show Q ξ_k = totalObjectiveEReal 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1)
        Fin.elim0 (fun _ ↦ 1) 1 ξ_k from rfl,
        totalObjectiveEReal_of_le 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
          (fun _ ↦ 1) hbox,
        single_layer_totalObjectiveReal_eq]
      have hw : paramWeight ξ_k.snd.snd 0 0 0 = 0 := by
        change paramWeight θ_k 0 0 0 = 0; simp [θ_k, mkFCNNParams_def]
      have hb' : paramBias ξ_k.snd.snd 0 0 = b := by
        change paramBias θ_k 0 0 = b; simp [θ_k, mkFCNNParams_def]
      have hv : slackMatrix ξ_k.snd.fst 0 = 0 := by
        ext r' c'; change slackMatrix (0 : WeightSlackSpace 0 dOne) 0 r' c' = 0
        simp [slackMatrix_apply]
      rw [hw, hb', hv, Matrix.nuclearNorm_zero]
      simp [act]
    have hcont_bias : Continuous (fun ξ : DNNNSRState 0 1 dOne ↦ paramBias ξ.snd.snd 0 0) :=
      (continuous_paramBias_entry 0 0).comp
        (((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace 0 dOne) (FCNNParams 0 dOne)).comp
          (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace 0 1 dOne)
            (WithLp 2 (WeightSlackSpace 0 dOne × FCNNParams 0 dOne))).snd).snd)
    have hnbhd : {ξ : DNNNSRState 0 1 dOne | paramBias ξ.snd.snd 0 0 ∈ Set.Ioo c a} ∈ 𝓝 ξ_k :=
      (isOpen_Ioo.preimage hcont_bias).mem_nhds (by
        change paramBias θ_k 0 0 ∈ Set.Ioo c a
        simpa [θ_k, mkFCNNParams_def] using hb_oo)
    have hξk_min : IsLocalMin Q ξ_k := by
      refine eventually_of_mem hnbhd fun ξ (hξ : paramBias ξ.snd.snd 0 0 ∈ Set.Ioo c a) ↦ ?_
      rw [hQξk_eq]
      have hact_le : flatOscillatoryAct b ≤ flatOscillatoryAct (paramBias ξ.snd.snd 0 0) :=
        hb_min ⟨hξ.1.le, hξ.2.le⟩
      have hsq_le : (flatOscillatoryAct b) ^ 2 ≤
          (flatOscillatoryAct (paramBias ξ.snd.snd 0 0)) ^ 2 :=
        pow_le_pow_left₀ hb_act_pos.le hact_le 2
      have hreal_le : (flatOscillatoryAct b) ^ 2 ≤
          totalObjectiveReal 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
            (fun _ ↦ 1) ξ.fst ξ.snd.fst ξ.snd.snd := by
        rw [single_layer_totalObjectiveReal_eq]
        have hnuc : 0 ≤ Matrix.nuclearNorm (slackMatrix ξ.snd.fst 0) := Matrix.nuclearNorm_nonneg _
        nlinarith [sq_nonneg (paramWeight ξ.snd.snd 0 0 0),
          sq_nonneg (paramWeight ξ.snd.snd 0 0 0 - slackMatrix ξ.snd.fst 0 0 0)]
      rw [show Q ξ = (totalObjectiveReal 0 dOne act Set.univ 0 rfl 1 Fin.elim0 (fun _ ↦ 1)
        Fin.elim0 (fun _ ↦ 1) ξ.fst ξ.snd.fst ξ.snd.snd : EReal) + rTheta 1 ξ.snd.snd
        from totalObjectiveEReal_def _ _ _ _ _ _ _ _ _ _ _ _ _]
      exact (EReal.coe_le_coe_iff.mpr hreal_le).trans
        (le_add_of_nonneg_right (rTheta_nonneg 1 ξ.snd.snd))
    have h0_ξk : (0 : DNNNSRState 0 1 dOne →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff Q ξ_k :=
      VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
        (by rw [hQξk_eq]; exact EReal.coe_ne_bot _) (by rw [hQξk_eq]; exact EReal.coe_ne_top _)
        hξk_min
    have hval_mem : (Q ξ_k).toReal ∈ Set.Ioo (Q 0).toReal ((Q 0).toReal + η) := by
      rw [hQξk_eq, hQ0_eq, EReal.toReal_coe, EReal.toReal_zero, zero_add]
      refine ⟨sq_pos_of_pos hb_act_pos, ?_⟩
      exact (pow_le_pow_left₀ hb_act_pos.le hb_act_le 2).trans_lt hk_eta
    have hineq := hkl ξ_k hξk_U (by rw [hQξk_eq]; exact EReal.coe_ne_bot _)
      (by rw [hQξk_eq]; exact EReal.coe_ne_top _) hval_mem 0 h0_ξk
    simp only [norm_zero, mul_zero] at hineq
    linarith
  exact ⟨h0_mem, hnot_kl0, fun hpwr ↦ hnot_kl0 hpwr.hasLocalSubdiffKLAt,
    fun hfun ↦ hnot_kl0 (hfun 0 ⟨0, h0_mem⟩)⟩

/-- **Counterexample to Proposition 4 under arbitrary $C^2$/$C^\infty$ activations**:
on a single-layer network (`l = 0`, `n = 1`, `d = ![1, 1]`, `X = 0`, `lam = 1`, `β = 1`,
`μ_v = 1`, `M = 1`), the `C^∞` (hence `C^2`) activation `flatOscillatoryAct` yields a critical
point `0` of `Q` (`0 ∈ limitingSubdiff Q 0`) at which `Q` fails `HasLocalSubdiffKLAt Q 0`,
`HasPowerKLAt Q 0`, and `IsSubdiffKLFun Q`. -/
theorem exists_contDiff_activation_not_isSubdiffKLFun_totalObjectiveEReal :
    ∃ act : Fin 1 → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (act j)) ∧
      (∀ j, ContDiff ℝ 2 (act j)) ∧
      let Q := totalObjectiveEReal 0 ![1, 1] act (Set.univ : Set (Fin (![1, 1] 0) × Fin 1))
        (0 : Matrix (Fin (![1, 1] 0)) (Fin 1) ℝ) rfl 1 Fin.elim0 (fun _ ↦ 1) Fin.elim0
        (fun _ ↦ 1) 1
      (0 : DNNNSRState 0 1 ![1, 1] →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Q 0 ∧
        ¬ VariationalAnalysis.HasLocalSubdiffKLAt Q 0 ∧
        ¬ HasPowerKLAt Q 0 ∧
        ¬ VariationalAnalysis.IsSubdiffKLFun Q := by
  refine ⟨fun _ ↦ flatOscillatoryAct, fun _ ↦ contDiff_flatOscillatoryAct,
    fun _ ↦ contDiff_two_flatOscillatoryAct, ?_⟩
  have hd : (![1, 1] : Fin 2 → ℕ) = dOne := by ext i; fin_cases i <;> rfl
  suffices ∀ (d : Fin 2 → ℕ) (_ : d = dOne) (hdim : d (Fin.last 1) = d 0),
      let Q := totalObjectiveEReal 0 d (fun _ ↦ flatOscillatoryAct)
        (Set.univ : Set (Fin (d 0) × Fin 1)) (0 : Matrix (Fin (d 0)) (Fin 1) ℝ) hdim 1
        Fin.elim0 (fun _ ↦ 1) Fin.elim0 (fun _ ↦ 1) 1
      (0 : DNNNSRState 0 1 d →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Q 0 ∧
        ¬ VariationalAnalysis.HasLocalSubdiffKLAt Q 0 ∧
        ¬ HasPowerKLAt Q 0 ∧
        ¬ VariationalAnalysis.IsSubdiffKLFun Q from this ![1, 1] hd rfl
  rintro d rfl _
  exact flatOscillatoryAct_not_kl_dOne

end Counterexample

/-! ### 2. Positive Proposition 4 via Semialgebraic Activations -/

section PositiveSemialgebraic

open Real.OMinimalStructure

/-- Continuous linear equivalence identifying `Fin (dnnnsrStateDim l n d) → ℝ` with
`DNNNSRState l n d`. -/
noncomputable def coordToDNNNSRStateEquiv (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    (Fin (dnnnsrStateDim l n d) → ℝ) ≃L[ℝ] DNNNSRState l n d :=
  (WithLp.linearEquiv 2 ℝ (Fin (dnnnsrStateDim l n d) → ℝ)).symm.toContinuousLinearEquiv.trans
    dnnnsrStateCoordEquiv.symm.toContinuousLinearEquiv

/-- Definitional expansion of `coordToDNNNSRStateEquiv`. -/
theorem coordToDNNNSRStateEquiv_def (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    coordToDNNNSRStateEquiv l n d =
      (WithLp.linearEquiv 2 ℝ (Fin (dnnnsrStateDim l n d) → ℝ)).symm.toContinuousLinearEquiv.trans
        dnnnsrStateCoordEquiv.symm.toContinuousLinearEquiv := by rfl

@[simp, grind =]
theorem fst_coordToDNNNSRStateEquiv {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (x : Fin (dnnnsrStateDim l n d) → ℝ) (q : Fin n) (i : Fin l) (r : Fin (d i.castSucc.succ)) :
    (coordToDNNNSRStateEquiv l n d x).fst q i r =
      x (dnnnsrStateFinEquiv l n d (Sum.inl ⟨q, i, r⟩)) := by
  change (dnnnsrStateCoordEquiv.symm (WithLp.toLp 2 x)).fst q i r = _
  rw [fst_dnnnsrStateCoordEquiv_symm]

/-- Matrix-block coordinate extraction for `coordToDNNNSRStateEquiv`. -/
theorem slackMatrix_coordToDNNNSRStateEquiv {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (x : Fin (dnnnsrStateDim l n d) → ℝ) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    slackMatrix (coordToDNNNSRStateEquiv l n d x).snd.fst j r c =
      x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inl ⟨j, r, c⟩))) := by
  change slackMatrix (dnnnsrStateCoordEquiv.symm (WithLp.toLp 2 x)).snd.fst j r c = _
  rw [slackMatrix_dnnnsrStateCoordEquiv_symm]

/-- Weight-matrix coordinate extraction for `coordToDNNNSRStateEquiv`. -/
theorem paramWeight_coordToDNNNSRStateEquiv {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (x : Fin (dnnnsrStateDim l n d) → ℝ) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    paramWeight (coordToDNNNSRStateEquiv l n d x).snd.snd j r c =
      x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inl (r, c)⟩))) := by
  change paramWeight (dnnnsrStateCoordEquiv.symm (WithLp.toLp 2 x)).snd.snd j r c = _
  rw [paramWeight_dnnnsrStateCoordEquiv_symm]

/-- Bias-vector coordinate extraction for `coordToDNNNSRStateEquiv`. -/
theorem paramBias_coordToDNNNSRStateEquiv {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (x : Fin (dnnnsrStateDim l n d) → ℝ) (j : Fin (l + 1)) (r : Fin (d j.succ)) :
    paramBias (coordToDNNNSRStateEquiv l n d x).snd.snd j r =
      x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inr r⟩))) := by
  change paramBias (dnnnsrStateCoordEquiv.symm (WithLp.toLp 2 x)).snd.snd j r = _
  rw [paramBias_dnnnsrStateCoordEquiv_symm]

private lemma isDefinableFun_of_isUnarySemialgebraic {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraic f) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0)) := by
  rw [isDefinableFun_iff, isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
  let σ : Fin 1 ⊕ Unit → Fin 2 := Sum.elim Fin.castSucc (fun _ ↦ Fin.last 1)
  have hg : TauCeti.IsSemialgebraic
      ((fun z : Fin 2 → ℝ ↦ z ∘ σ) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          {x : Fin 1 → ℝ | x 0 ∈ Set.univ}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)))) :=
    hf.graph.preimage_comp σ
  convert hg using 1
  ext z
  rw [mem_ofPred_eq, mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [mem_ofPred_eq, mem_univ, true_and, Function.comp_apply, σ, Sum.elim_inr,
    Sum.elim_inl, Fin.init_def]
  exact eq_comm

private lemma isDefinableFun_comp_unary {N : ℕ} {f : ℝ → ℝ} {g : (Fin N → ℝ) → ℝ}
    (hf : TauCeti.IsUnarySemialgebraic f)
    (hg : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ g) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x ↦ f (g x)) :=
  (isDefinableFun_of_isUnarySemialgebraic hf).comp_map (f := fun x (_ : Fin 1) ↦ g x)
    ⟨IsDefinable.univ _ N, fun _ ↦ hg⟩ (fun _ _ ↦ trivial)

private lemma isDefinableFun_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin N → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (f i)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (IsDefinableFun.const (IsDefinable.univ _ N) 0).congr fun _ _ ↦ by simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
      simp [Finset.sum_insert ha]

private lemma isDefinableFun_sq {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x ↦ (f x) ^ 2) :=
  (hf.mul hf).congr fun x _ ↦ (sq (f x)).symm

private lemma isDefinableFun_nuclearNorm (p q : ℕ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun v : Fin (p * q) → ℝ ↦
        Matrix.nuclearNorm
          (Matrix.of fun (r : Fin p) (c : Fin q) ↦ v (finProdFinEquiv (r, c)))) := by
  let m₁ : ℕ := p * q + 1
  let m₂ : ℕ := p * p + q * p
  let A_of : (Fin (p * q) → ℝ) → Matrix (Fin p) (Fin q) ℝ :=
    fun v ↦ Matrix.of fun r c ↦ v (finProdFinEquiv (r, c))
  let L_of : (Fin m₂ → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
    fun y ↦ Matrix.of fun r k ↦ y (Fin.castAdd (q * p) (finProdFinEquiv (r, k)))
  let R_of : (Fin m₂ → ℝ) → Matrix (Fin q) (Fin p) ℝ :=
    fun y ↦ Matrix.of fun c k ↦ y (Fin.natAdd (p * p) (finProdFinEquiv (c, k)))
  let hA_w : Fin p → Fin q → (Fin (m₁ + m₂) → ℝ) → ℝ := fun r c w ↦
    w (Fin.castAdd m₂ (finProdFinEquiv (r, c)).castSucc)
  let hLR_w : Fin p → Fin q → (Fin (m₁ + m₂) → ℝ) → ℝ := fun r c w ↦
    ∑ k : Fin p,
      w (Fin.natAdd m₁ (Fin.castAdd (q * p) (finProdFinEquiv (r, k)))) *
      w (Fin.natAdd m₁ (Fin.natAdd (p * p) (finProdFinEquiv (c, k))))
  have hmul_eq_def : Real.semialgebraicOMinimalStructure.IsDefinable {w : Fin (m₁ + m₂) → ℝ |
      L_of (splitRight w) * (R_of (splitRight w))ᵀ = A_of (Fin.init (splitLeft w))} := by
    have hrc : ∀ r : Fin p, ∀ c : Fin q,
        Real.semialgebraicOMinimalStructure.IsDefinable {w : Fin (m₁ + m₂) → ℝ |
          hLR_w r c w = hA_w r c w} := fun r c ↦
      (IsDefinable.eq_fun (isDefinableFun_finset_sum Finset.univ fun k _ ↦
        (IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂))
          (Fin.natAdd m₁ (Fin.castAdd (q * p) (finProdFinEquiv (r, k))))).mul
          (IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂))
            (Fin.natAdd m₁ (Fin.natAdd (p * p) (finProdFinEquiv (c, k))))))
        (IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂))
          (Fin.castAdd m₂ (finProdFinEquiv (r, c)).castSucc))).of_eq
        (Set.ext fun w ↦ by simp [hLR_w, hA_w])
    refine (IsDefinable.iInter_fin fun r ↦ IsDefinable.iInter_fin fun c ↦ hrc r c).of_eq
      (Set.ext fun w ↦ ?_)
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ Matrix.ext fun r c ↦ ?_, fun h r c ↦ ?_⟩
    · have hL : ∀ j : Fin m₂, w (Fin.natAdd m₁ j) = splitRight w j := fun j ↦ by
        conv_lhs => rw [← append_splitLeft_splitRight w]
        exact Fin.append_right (splitLeft w) (splitRight w) j
      have hA : ∀ i : Fin m₁, w (Fin.castAdd m₂ i) = splitLeft w i := fun i ↦ by
        conv_lhs => rw [← append_splitLeft_splitRight w]
        exact Fin.append_left (splitLeft w) (splitRight w) i
      have hrc := h r c
      simp only [L_of, R_of, A_of, hLR_w, hA_w, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.init, hL, hA] at hrc ⊢
      exact hrc
    · have hL : ∀ j : Fin m₂, w (Fin.natAdd m₁ j) = splitRight w j := fun j ↦ by
        conv_lhs => rw [← append_splitLeft_splitRight w]
        exact Fin.append_right (splitLeft w) (splitRight w) j
      have hA : ∀ i : Fin m₁, w (Fin.castAdd m₂ i) = splitLeft w i := fun i ↦ by
        conv_lhs => rw [← append_splitLeft_splitRight w]
        exact Fin.append_left (splitLeft w) (splitRight w) i
      have hrc := congrFun (congrFun h r) c
      simp only [L_of, R_of, A_of, hLR_w, hA_w, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.init, hL, hA] at hrc ⊢
      exact hrc
  let obj_w : (Fin (m₁ + m₂) → ℝ) → ℝ := fun w ↦
    ((∑ r : Fin p, ∑ k : Fin p,
        w (Fin.natAdd m₁ (Fin.castAdd (q * p) (finProdFinEquiv (r, k)))) ^ 2) +
      (∑ c : Fin q, ∑ k : Fin p,
        w (Fin.natAdd m₁ (Fin.natAdd (p * p) (finProdFinEquiv (c, k)))) ^ 2)) / 2
  have hobj_def : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ obj_w :=
    (((isDefinableFun_finset_sum Finset.univ fun r _ ↦
        isDefinableFun_finset_sum Finset.univ fun k _ ↦
          isDefinableFun_sq (IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂))
            (Fin.natAdd m₁ (Fin.castAdd (q * p) (finProdFinEquiv (r, k)))))).add
      (isDefinableFun_finset_sum Finset.univ fun c _ ↦
        isDefinableFun_finset_sum Finset.univ fun k _ ↦
          isDefinableFun_sq (IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂))
            (Fin.natAdd m₁ (Fin.natAdd (p * p) (finProdFinEquiv (c, k))))))).mul
      (IsDefinableFun.const (IsDefinable.univ _ (m₁ + m₂)) (1 / 2))).congr fun _ _ ↦ by
        simp [obj_w, div_eq_mul_inv]
  have ht_def : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun w : Fin (m₁ + m₂) → ℝ ↦ w (Fin.castAdd m₂ (Fin.last (p * q)))) :=
    IsDefinableFun.proj (IsDefinable.univ _ (m₁ + m₂)) (Fin.castAdd m₂ (Fin.last (p * q)))
  have hobj_eq_norm : ∀ y : Fin m₂ → ℝ, ∀ z : Fin m₁ → ℝ,
      obj_w (Fin.append z y) =
        (open scoped Matrix.Norms.Frobenius in (‖L_of y‖ ^ 2 + ‖R_of y‖ ^ 2) / 2) := fun y z ↦ by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq (L_of y),
      ← Matrix.frobeniusBilin_self_eq_norm_sq (R_of y),
      Matrix.frobeniusBilin_apply, Matrix.frobeniusBilin_apply]
    simp [obj_w, L_of, R_of, Fin.append_right, sq]
  let P_eq := {w : Fin (m₁ + m₂) → ℝ |
    L_of (splitRight w) * (R_of (splitRight w))ᵀ = A_of (Fin.init (splitLeft w)) ∧
      obj_w w = w (Fin.castAdd m₂ (Fin.last (p * q)))}
  let P_lt := {w : Fin (m₁ + m₂) → ℝ |
    L_of (splitRight w) * (R_of (splitRight w))ᵀ = A_of (Fin.init (splitLeft w)) ∧
      obj_w w < w (Fin.castAdd m₂ (Fin.last (p * q)))}
  have hobj_eq : Real.semialgebraicOMinimalStructure.IsDefinable
      {w : Fin (m₁ + m₂) → ℝ | obj_w w = w (Fin.castAdd m₂ (Fin.last (p * q)))} :=
    (IsDefinable.eq_fun hobj_def ht_def).of_eq (Set.ext fun w ↦ by simp)
  have hobj_lt : Real.semialgebraicOMinimalStructure.IsDefinable
      {w : Fin (m₁ + m₂) → ℝ | obj_w w < w (Fin.castAdd m₂ (Fin.last (p * q)))} :=
    (IsDefinable.lt_fun hobj_def ht_def).of_eq (Set.ext fun w ↦ by simp)
  have hP_eq : Real.semialgebraicOMinimalStructure.IsDefinable P_eq := hmul_eq_def.inter hobj_eq
  have hP_lt : Real.semialgebraicOMinimalStructure.IsDefinable P_lt := hmul_eq_def.inter hobj_lt
  rw [isDefinableFun_iff]
  refine (hP_eq.exists_append.inter hP_lt.exists_append.compl).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_univ, true_and]
  set A := A_of (Fin.init z)
  set t := z (Fin.last (p * q))
  have hrank : A.rank ≤ p := Matrix.rank_le_height A
  have hP_eq_iff : ∀ y : Fin m₂ → ℝ, Fin.append z y ∈ P_eq ↔
      L_of y * (R_of y)ᵀ = A ∧ obj_w (Fin.append z y) = t := fun y ↦ by
    simp only [P_eq, mem_ofPred_eq, splitLeft_append, splitRight_append, Fin.append_left]
    rfl
  have hP_lt_iff : ∀ y : Fin m₂ → ℝ, Fin.append z y ∈ P_lt ↔
      L_of y * (R_of y)ᵀ = A ∧ obj_w (Fin.append z y) < t := fun y ↦ by
    simp only [P_lt, mem_ofPred_eq, splitLeft_append, splitRight_append, Fin.append_left]
    rfl
  constructor
  · rintro ⟨⟨y₁, hy₁⟩, hno⟩
    obtain ⟨hmul₁, hobj₁⟩ := (hP_eq_iff y₁).mp hy₁
    rw [hobj_eq_norm] at hobj₁
    have hle : Matrix.nuclearNorm A ≤ t :=
      hobj₁ ▸ Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hmul₁
    by_contra hne
    have hlt : Matrix.nuclearNorm A < t := lt_of_le_of_ne hle (Ne.symm hne)
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨L, R, hLR, hLR_norm⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm A hrank
    let y₂ : Fin m₂ → ℝ := Fin.append (fun a : Fin (p * p) ↦ L (finProdFinEquiv.symm a).1
      (finProdFinEquiv.symm a).2)
      (fun b : Fin (q * p) ↦ R (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)
    have hL2 : L_of y₂ = L := by
      ext r k
      simp only [L_of, Matrix.of_apply, y₂, Fin.append_left, Equiv.symm_apply_apply]
    have hR2 : R_of y₂ = R := by
      ext c k
      simp only [R_of, Matrix.of_apply, y₂, Fin.append_right, Equiv.symm_apply_apply]
    refine hno ⟨y₂, (hP_lt_iff y₂).mpr ⟨by rw [hL2, hR2]; exact hLR, ?_⟩⟩
    rw [hobj_eq_norm, hL2, hR2, hLR_norm]
    exact hlt
  · intro ht_eq
    rw [mem_ofPred_eq] at ht_eq
    change t = Matrix.nuclearNorm A at ht_eq
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨L, R, hLR, hLR_norm⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm A hrank
    let y₁ : Fin m₂ → ℝ := Fin.append (fun a : Fin (p * p) ↦ L (finProdFinEquiv.symm a).1
      (finProdFinEquiv.symm a).2)
      (fun b : Fin (q * p) ↦ R (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)
    have hL1 : L_of y₁ = L := by
      ext r k
      simp only [L_of, Matrix.of_apply, y₁, Fin.append_left, Equiv.symm_apply_apply]
    have hR1 : R_of y₁ = R := by
      ext c k
      simp only [R_of, Matrix.of_apply, y₁, Fin.append_right, Equiv.symm_apply_apply]
    refine ⟨⟨y₁, (hP_eq_iff y₁).mpr ⟨by rw [hL1, hR1]; exact hLR, ?_⟩⟩, ?_⟩
    · rw [hobj_eq_norm, hL1, hR1, hLR_norm, ← ht_eq]
    · rintro ⟨y₂, hy₂⟩
      obtain ⟨hLR₂, hlt₂⟩ := (hP_lt_iff y₂).mp hy₂
      rw [hobj_eq_norm] at hlt₂
      have hge := Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hLR₂
      rw [ht_eq] at hlt₂
      linarith

private lemma isDefinableFun_layerOutput_coord {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, TauCeti.IsUnarySemialgebraic (act j))
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (q : Fin n) (i : Fin (l + 2)) (r : Fin (d i)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin (dnnnsrStateDim l n d) → ℝ ↦
        layerOutput l d act (coordToDNNNSRStateEquiv l n d x).snd.snd (colVec X q) i r) := by
  let D := Real.semialgebraicOMinimalStructure
  induction i using Fin.induction with
  | zero =>
    simpa only [layerOutput_zero, colVec_apply] using
      IsDefinableFun.const (IsDefinable.univ D _) (X r q)
  | succ j ih =>
    simp only [layerOutput_succ, layerForward_apply]
    refine isDefinableFun_comp_unary (hact j) ?_
    refine IsDefinableFun.add (isDefinableFun_finset_sum Finset.univ fun c _ ↦ ?_) ?_
    · have hW : D.IsDefinableFun Set.univ (fun x : Fin (dnnnsrStateDim l n d) → ℝ ↦
          paramWeight (coordToDNNNSRStateEquiv l n d x).snd.snd j r c) := by
        simp only [paramWeight_coordToDNNNSRStateEquiv]
        exact IsDefinableFun.proj (IsDefinable.univ D _) _
      exact hW.mul (ih c)
    · simp only [paramBias_coordToDNNNSRStateEquiv]
      exact IsDefinableFun.proj (IsDefinable.univ D _) _

private lemma isDefinableFun_totalObjectiveReal_comp {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (hact : ∀ j, TauCeti.IsUnarySemialgebraic (act j))
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin (dnnnsrStateDim l n d) → ℝ ↦
        let ξ := coordToDNNNSRStateEquiv l n d x
        totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd) := by
  let D := Real.semialgebraicOMinimalStructure
  let N := dnnnsrStateDim l n d
  have hloss : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
      matrixRegLoss l d act Ω X hdim lam (coordToDNNNSRStateEquiv l n d x).snd.snd) := by
    simp only [matrixRegLoss_def, Matrix.hadamard_apply, Matrix.sub_apply,
      reconstructMatrixCast_apply, fcnnOutput_def]
    refine IsDefinableFun.add
      (isDefinableFun_finset_sum Finset.univ fun i _ ↦
        isDefinableFun_finset_sum Finset.univ fun q _ ↦ isDefinableFun_sq <|
          (IsDefinableFun.const (IsDefinable.univ D _) (obsMaskMatrix Ω i q)).mul
            ((IsDefinableFun.const (IsDefinable.univ D _) (X i q)).sub
              (isDefinableFun_layerOutput_coord hact X q (Fin.last (l + 1)) (i.cast hdim.symm))))
      ((IsDefinableFun.const (IsDefinable.univ D _) lam).mul
        (isDefinableFun_finset_sum Finset.univ fun j _ ↦
          isDefinableFun_finset_sum Finset.univ fun r _ ↦
            isDefinableFun_finset_sum Finset.univ fun c _ ↦
              isDefinableFun_sq (by
                simp only [paramWeight_coordToDNNNSRStateEquiv]
                exact IsDefinableFun.proj (IsDefinable.univ D _) _)))
  have hcouple : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
      let ξ := coordToDNNNSRStateEquiv l n d x
      smoothCoupling l d act Ω X hdim lam μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd) := by
    have hsq_vec : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)),
        ‖u - v‖ ^ 2 = ∑ r : Fin k, (u r - v r) ^ 2 := fun u v ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    simp only [smoothCoupling_def, hsq_vec, norm_sq_sub_weight_slack]
    refine (hloss.add (isDefinableFun_finset_sum Finset.univ fun q _ ↦
      isDefinableFun_finset_sum Finset.univ fun i _ ↦
        (IsDefinableFun.const (IsDefinable.univ D _) (1 / (2 * μ_h i))).mul
          (isDefinableFun_finset_sum Finset.univ fun r _ ↦ by
            have h1 : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
                hiddenOutput l d act (coordToDNNNSRStateEquiv l n d x).snd.snd
                  (colVec X q) i r) := by
              simpa only [hiddenOutput_def] using
                isDefinableFun_layerOutput_coord hact X q i.castSucc.succ r
            have h2 : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
                (coordToDNNNSRStateEquiv l n d x).fst q i r) := by
              simp only [fst_coordToDNNNSRStateEquiv]
              exact IsDefinableFun.proj (IsDefinable.univ D _) _
            exact isDefinableFun_sq (h1.sub h2)))).add
      (isDefinableFun_finset_sum Finset.univ fun j _ ↦
        (IsDefinableFun.const (IsDefinable.univ D _) (1 / (2 * μ_v j))).mul
          (isDefinableFun_finset_sum Finset.univ fun r _ ↦
            isDefinableFun_finset_sum Finset.univ fun c _ ↦ by
              have h1 : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
                  paramWeight (coordToDNNNSRStateEquiv l n d x).snd.snd j r c) := by
                simp only [paramWeight_coordToDNNNSRStateEquiv]
                exact IsDefinableFun.proj (IsDefinable.univ D _) _
              have h2 : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
                  slackMatrix (coordToDNNNSRStateEquiv l n d x).snd.fst j r c) := by
                simp only [slackMatrix_coordToDNNNSRStateEquiv]
                exact IsDefinableFun.proj (IsDefinable.univ D _) _
              exact isDefinableFun_sq (h1.sub h2)))
  have hrH : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
      ∑ q : Fin n, ∑ i : Fin l, rH α i ((coordToDNNNSRStateEquiv l n d x).fst q i)) := by
    refine isDefinableFun_finset_sum Finset.univ fun q _ ↦
      isDefinableFun_finset_sum Finset.univ fun i _ ↦ ?_
    simp only [rH_def, Optimization.weightedL1_def]
    refine (IsDefinableFun.const (IsDefinable.univ D _) (α i)).mul
      (isDefinableFun_finset_sum Finset.univ fun r _ ↦ IsDefinableFun.abs (by
        simp only [fst_coordToDNNNSRStateEquiv]
        exact IsDefinableFun.proj (IsDefinable.univ D _) _))
  have hrV : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦
      ∑ j : Fin (l + 1), rV β j (slackMatrix (coordToDNNNSRStateEquiv l n d x).snd.fst j)) := by
    refine isDefinableFun_finset_sum Finset.univ fun j _ ↦ ?_
    simp only [rV_def]
    refine (IsDefinableFun.const (IsDefinable.univ D _) (β j)).mul ?_
    have hmap : D.IsDefinableMap Set.univ (fun x : Fin N → ℝ ↦
        fun a : Fin (d j.succ * d j.castSucc) ↦
          slackMatrix (coordToDNNNSRStateEquiv l n d x).snd.fst j
            (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) := by
      refine ⟨IsDefinable.univ D N, fun a ↦ ?_⟩
      simp only [slackMatrix_coordToDNNNSRStateEquiv]
      exact IsDefinableFun.proj (IsDefinable.univ D N) _
    have hcomp := (isDefinableFun_nuclearNorm (d j.succ) (d j.castSucc)).comp_map
      hmap (fun _ _ ↦ trivial)
    refine hcomp.congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ext r c
    simp
  simp only [totalObjectiveReal_def]
  exact (hcouple.add hrH).add hrV

private lemma isSemialgebraicEReal_of_isDefinableFun {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
  refine hf.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, EReal.coe_eq_coe_iff, eq_comm]

private lemma isSemialgebraic_paramsLinfBall_comp {l n : ℕ} {d : Fin (l + 2) → ℕ} (M : ℝ) :
    TauCeti.IsSemialgebraic
      {x : Fin (dnnnsrStateDim l n d) → ℝ |
        paramsLinfNorm (coordToDNNNSRStateEquiv l n d x).snd.snd ≤ M} := by
  by_cases hM : 0 ≤ M
  · rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
    change Real.semialgebraicOMinimalStructure.IsDefinable
      {x : Fin (dnnnsrStateDim l n d) → ℝ |
        paramsLinfNorm (coordToDNNNSRStateEquiv l n d x).snd.snd ≤ M}
    have hS : {x : Fin (dnnnsrStateDim l n d) → ℝ |
        paramsLinfNorm (coordToDNNNSRStateEquiv l n d x).snd.snd ≤ M} =
        (⋂ (j : Fin (l + 1)) (r : Fin (d j.succ)) (c : Fin (d j.castSucc)),
          {x : Fin (dnnnsrStateDim l n d) → ℝ |
            -M ≤ x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inl (r, c)⟩)))} ∩
          {x : Fin (dnnnsrStateDim l n d) → ℝ |
            x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inl (r, c)⟩))) ≤ M}) ∩
        (⋂ (j : Fin (l + 1)) (r : Fin (d j.succ)),
          {x : Fin (dnnnsrStateDim l n d) → ℝ |
            -M ≤ x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inr r⟩)))} ∩
          {x : Fin (dnnnsrStateDim l n d) → ℝ |
            x (dnnnsrStateFinEquiv l n d (Sum.inr (Sum.inr ⟨j, Sum.inr r⟩))) ≤ M}) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, paramsLinfNorm_le_iff _ hM,
        paramWeight_coordToDNNNSRStateEquiv, paramBias_coordToDNNNSRStateEquiv, abs_le]
    rw [hS]
    refine (IsDefinable.iInter_fin fun j ↦ IsDefinable.iInter_fin fun r ↦
      IsDefinable.iInter_fin fun c ↦ ?_).inter
      (IsDefinable.iInter_fin fun j ↦ IsDefinable.iInter_fin fun r ↦ ?_)
    · exact (IsDefinable.const_le_coord Real.semialgebraicOMinimalStructure (-M) _).inter
        (IsDefinable.coord_le_const Real.semialgebraicOMinimalStructure _ M)
    · exact (IsDefinable.const_le_coord Real.semialgebraicOMinimalStructure (-M) _).inter
        (IsDefinable.coord_le_const Real.semialgebraicOMinimalStructure _ M)
  · have hS : {x : Fin (dnnnsrStateDim l n d) → ℝ |
        paramsLinfNorm (coordToDNNNSRStateEquiv l n d x).snd.snd ≤ M} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hle ↦ hM ((paramsLinfNorm_nonneg _).trans hle)
    rw [hS]
    exact TauCeti.isSemialgebraic_empty

private lemma isSemialgebraicEReal_congr {N : ℕ} {φ ψ : (Fin N → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsSemialgebraicEReal φ) (h : ∀ x, φ x = ψ x) :
    VariationalAnalysis.IsSemialgebraicEReal ψ :=
  (funext h) ▸ hφ

/-- If every activation `act j` is univariate semialgebraic (`TauCeti.IsUnarySemialgebraic`), then
the coordinate pullback `totalObjectiveEReal ... ∘ coordToDNNNSRStateEquiv l n d` is semialgebraic
as an extended-real functional (`VariationalAnalysis.IsSemialgebraicEReal`). -/
theorem isSemialgebraicEReal_totalObjectiveEReal_comp
    (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ)
    (hact : ∀ j, TauCeti.IsUnarySemialgebraic (act j)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ∘
        coordToDNNNSRStateEquiv l n d) := by
  have hreal := isSemialgebraicEReal_of_isDefinableFun
    (isDefinableFun_totalObjectiveReal_comp hact Ω X hdim lam α β μ_h μ_v)
  have hind := VariationalAnalysis.isSemialgebraicEReal_charIndicator
    (isSemialgebraic_paramsLinfBall_comp (l := l) (n := n) (d := d) M)
  refine isSemialgebraicEReal_congr (VariationalAnalysis.isSemialgebraicEReal_add hreal hind) ?_
  intro x
  dsimp only [Function.comp_apply]
  rw [totalObjectiveEReal_def, rTheta_eq_charIndicator]
  congr 1
  by_cases hx : paramsLinfNorm (coordToDNNNSRStateEquiv l n d x).snd.snd ≤ M
  · simp [VariationalAnalysis.charIndicator_of_mem, hx]
  · simp [VariationalAnalysis.charIndicator_of_notMem, hx]

/-- **Repaired Proposition 4 (`arXiv:2403.10232v1`, Section IV.A)**: if every layer activation
`act j` is univariate semialgebraic (`TauCeti.IsUnarySemialgebraic`), then `totalObjectiveEReal`
satisfies the subdifferential Kurdyka–Łojasiewicz property (`VariationalAnalysis.IsSubdiffKLFun`).
-/
theorem proposition_4_isSubdiffKLFun_totalObjectiveEReal
    (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ)
    (hact : ∀ j, TauCeti.IsUnarySemialgebraic (act j)) :
    VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (coordToDNNNSRStateEquiv l n d)
    (isSemialgebraicEReal_totalObjectiveEReal_comp l d act Ω X hdim lam α β μ_h μ_v M hact)

/-- **General semialgebraic Proposition 4**: whenever `totalObjectiveEReal` pulls back to an
`IsSemialgebraicEReal` functional along any continuous linear equivalence from `Fin k → ℝ`, it is a
subdifferential KL function (`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem proposition_4_isSubdiffKLFun_of_isSemialgebraicEReal_comp
    {k l : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {n : ℕ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    (e : (Fin k → ℝ) ≃L[ℝ] DNNNSRState l n d)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ∘ e)) :
    VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hsa

end PositiveSemialgebraic

/-! ### 3. Concrete Smooth Semialgebraic Activation Witness (`rationalSigmoid`) -/

section RationalSigmoidWitness

/-- Smooth semialgebraic sigmoid-type activation `x ↦ x / √(1 + x ^ 2)`. -/
noncomputable def rationalSigmoid (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2)

/-- Definitional expansion of `rationalSigmoid`. -/
theorem rationalSigmoid_def (x : ℝ) :
    rationalSigmoid x = x / Real.sqrt (1 + x ^ 2) := by rfl

/-- `rationalSigmoid` is smooth (`ContDiff ℝ ⊤`, and hence `C^∞` and `C^2`) on `ℝ`. -/
theorem contDiff_rationalSigmoid : ContDiff ℝ ⊤ rationalSigmoid := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2))
  exact contDiff_id.div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity)
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- `rationalSigmoid` is twice continuously differentiable (`ContDiff ℝ 2`) on `ℝ`. -/
theorem contDiff_two_rationalSigmoid : ContDiff ℝ 2 rationalSigmoid :=
  contDiff_rationalSigmoid.of_le le_top

/-- `rationalSigmoid` is univariate semialgebraic (`TauCeti.IsUnarySemialgebraic`). -/
theorem isUnarySemialgebraic_rationalSigmoid : TauCeti.IsUnarySemialgebraic rationalSigmoid := by
  change TauCeti.IsUnarySemialgebraic (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2))
  exact TauCeti.isUnarySemialgebraic_id.div
    ((TauCeti.isUnarySemialgebraic_const 1).add (TauCeti.isUnarySemialgebraic_id.pow 2)).sqrt

/-- With `act = fun _ ↦ rationalSigmoid`, the total objective `totalObjectiveEReal` simultaneously
has `C^2` activations and satisfies `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_totalObjectiveEReal_rationalSigmoid
    (l : ℕ) (d : Fin (l + 2) → ℕ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ) :
    (∀ j : Fin (l + 1), ContDiff ℝ 2 ((fun _ : Fin (l + 1) ↦ rationalSigmoid) j)) ∧
      VariationalAnalysis.IsSubdiffKLFun
        (totalObjectiveEReal l d (fun _ ↦ rationalSigmoid) Ω X hdim lam α β μ_h μ_v M) :=
  ⟨fun _ ↦ contDiff_two_rationalSigmoid,
    proposition_4_isSubdiffKLFun_totalObjectiveEReal l d (fun _ ↦ rationalSigmoid) Ω X hdim
      lam α β μ_h μ_v M fun _ ↦ isUnarySemialgebraic_rationalSigmoid⟩

end RationalSigmoidWitness

end Papers.arxiv_2403_10232
