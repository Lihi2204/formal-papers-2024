module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaan Ozkara, Can Karakus, Parameswaran
   Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher, "MADA: Meta-Adaptive
   Optimizers through hyper-gradient Descent", arXiv:2401.08893 (v3),
   https://arxiv.org/abs/2401.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08893.MomentumTrajectory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Approximate Descent Inequality for AVGrad with Momentum

This module formalizes the one-step approximate descent lemma for AVGrad with first-order momentum
($\beta_1 \in [0, 1)$) from Appendix B.2 (Lemma 3) of *MADA: Meta-Adaptive Optimizers through
hyper-gradient Descent* (`arXiv:2401.08893v3`), together with a concrete two-point stochastic
counterexample demonstrating that $\sqrt{1 - \beta_2}$ must appear in the denominator rather than
the numerator of the gradient-square remainder term, proved under standard Lean axioms. See
`README.md` (`## Formalization Notes`) for notes on Lemma 3.

## Main declarations

- `Papers.arxiv_2401_08893.exists_lemma3_beta2_num_counterexample`: concrete 1D bounded-below
  smooth counterexample ($F(x) = \frac{1}{10}(1 + \sin x_0) \ge 0$, $L = 1/10 > 0$, $t = 1$,
  $\beta_1 = 3/4 \in (0, 1)$, $R = 1$, $\epsilon = 1/100$, $\beta_2 = 1 - 10^{-6} \in (0, 1)$)
  where placing $\sqrt{1 - \beta_2}$ in the numerator of the $\|U_{t-k}\|^2$ remainder fails
  strictly.
- `Papers.arxiv_2401_08893.lemma3_approx_descent_repaired`: repaired momentum approximate descent
  inequality valid for all $\beta_1, \beta_2 \in [0, 1)$ with remainder coefficient
  $\frac{3 R}{\sqrt{1 - \beta_2}\sqrt{1 - \beta_1}}$.

## Source correspondence

- Appendix B.2 (Lemma 3):
  `exists_lemma3_beta2_num_counterexample`, `lemma3_approx_descent_repaired`.
-/

public section

namespace Papers.arxiv_2401_08893

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Concrete bounded-below smooth counterexample showing that a numerator factor $\sqrt{1-\beta_2}$
  on the $\|U_{t-k}\|^2$ remainder term of the momentum approximate descent inequality fails as
  $\beta_2 \to 1^-$: for $d = 1$, $t = 1$, $F(x) = \frac{1}{10}(1 + \sin x_0) \ge 0$,
  $L = 1/10 > 0$, $R = 1$, $\epsilon = 1/100$, $\beta_1 = 3/4 \in (0, 1)$,
  $\beta_2 = 1 - 10^{-6} \in (0, 1)$, and a two-point stochastic gradient taking values
  $\frac{1}{10}\cos x_0 + \frac{9}{10}$ (probability $1/4$) and
  $\frac{1}{10}\cos x_0 - \frac{3}{10}$ (probability $3/4$), all standing assumptions hold while the
  unadjusted right-hand side strictly exceeds the left-hand side at $x_0 = 0$. -/
theorem exists_lemma3_beta2_num_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradf : Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (F_inf α ε β₁ β₂ R L : ℝ) (ξ₀ : ℕ → Bool),
      TauCeti.HasLipschitzGrad L F gradF ∧
      (∀ x, F_inf ≤ F x) ∧
      0 < α ∧ 0 < ε ∧ 0 < R ∧ 0 < L ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      (∀ i, Measurable (fun p : Bool × (Fin 1 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i)) ∧
      (∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i) ∧
      (∀ ω x i, |gradf ω x i| ≤ R) ∧
      (∑ i : Fin 1, avgradMomExpect μ 1 (fun ξ ↦
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf 0 ξ) i *
            avgradMomSmallU x₀ α ε β₁ β₂ gradf 1 ξ i) ξ₀ <
        (1 / 2) * ∑ i : Fin 1, avgradMomExpect μ 1 (fun ξ ↦
          (gradF (avgradMomX x₀ α ε β₁ β₂ gradf 0 ξ) i) ^ 2 /
            Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf 1 1 ξ i)) ξ₀ -
          (3 * R * Real.sqrt (1 - β₂) / Real.sqrt (1 - β₁)) *
            avgradMomExpect μ 1 (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf 1 ξ‖ ^ 2) ξ₀) := by
  let μ : Measure Bool := bernoulliMeasure (1 / 4) (3 / 4)
  have h14_ne : (1 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h34_ne : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliMeasure (by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 10 : ℝ) * (1 + Real.sin (x 0))
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ) * Real.cos (x 0))
  let gradf : Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun b x ↦ WithLp.toLp 2
      (fun _ ↦ (1 / 10 : ℝ) * Real.cos (x 0) + (if b then (9 / 10 : ℝ) else -3 / 10))
  have hL : TauCeti.HasLipschitzGrad (1 / 10) F gradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · set e₀ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
      have he₀ : ∀ y : EuclideanSpace ℝ (Fin 1), innerSL ℝ e₀ y = y 0 := fun y ↦ by
        simp [e₀, PiLp.inner_apply]
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) x := by
        have h := (innerSL ℝ e₀).hasFDerivAt (x := x)
        rwa [show ⇑(innerSL ℝ e₀) = fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 from funext he₀] at h
      have htrig : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (1 + Real.sin s))
          ((1 / 10 : ℝ) * Real.cos (x 0)) (x 0) := by
        simpa using ((Real.hasDerivAt_sin (x 0)).const_add (1 : ℝ)).const_mul (1 / 10 : ℝ)
      refine (htrig.comp_hasFDerivAt x hproj).congr_fderiv ?_
      ext v; simp [gradF, e₀, PiLp.inner_apply, mul_comm]
    · rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |(1 / 10 : ℝ) * Real.cos (x 0) - (1 / 10 : ℝ) * Real.cos (y 0)| ≤
        (1 / 10 : ℝ) * |x 0 - y 0|
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le (x 0) (y 0)) (by norm_num)
  refine ⟨μ, hprob, x₀, F, gradF, gradf, 0, 1, 1 / 100, 3 / 4, 1 - 1 / 1000000, 1, 1 / 10,
    fun _ ↦ true, hL,
    fun x ↦ by
      dsimp [F]
      have hsin : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
      linarith,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun i ↦ ?_,
    fun x i ↦ by
      rw [integral_bernoulliMeasure (1 / 4) (3 / 4) h14_ne h34_ne,
        show (1 / 4 : ℝ≥0∞).toReal = 1 / 4 by norm_num,
        show (3 / 4 : ℝ≥0∞).toReal = 3 / 4 by norm_num]
      simp only [gradf, gradF, ↓reduceIte, Bool.false_eq_true]
      ring,
    fun ω x i ↦ ?_, ?_⟩
  · have : (fun p : Bool × (Fin 1 → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i) =
        fun p : Bool × (Fin 1 → ℝ) ↦
          (1 / 10 : ℝ) * Real.cos (p.2 0) +
            ((fun b : Bool ↦ if b then (9 / 10 : ℝ) else -3 / 10) ∘ Prod.fst) p := by rfl
    rw [this]
    exact (measurable_const.mul
      (Real.continuous_cos.comp ((continuous_apply 0).comp continuous_snd)).measurable).add
      (continuous_of_discreteTopology.comp continuous_fst).measurable
  · have hcos : |Real.cos (x 0)| ≤ 1 := Real.abs_cos_le_one (x 0)
    have h10 : |(1 / 10 : ℝ) * Real.cos (x 0)| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; linarith
    cases ω
    · simp only [gradf, Bool.false_eq_true, ↓reduceIte]
      have htri := abs_add_le ((1 / 10 : ℝ) * Real.cos (x 0)) (-3 / 10 : ℝ)
      have h3 : |(-3 / 10 : ℝ)| = 3 / 10 := by norm_num
      linarith
    · simp only [gradf, ↓reduceIte]
      have htri := abs_add_le ((1 / 10 : ℝ) * Real.cos (x 0)) (9 / 10 : ℝ)
      have h9 : |(9 / 10 : ℝ)| = 9 / 10 := by norm_num
      linarith
  · simp only [Fin.sum_univ_one, avgradMomExpect_def, avgradMomCondExpAfter_succ,
      avgradMomCondExpAfter_zero, zero_add]
    rw [integral_bernoulliMeasure (1 / 4) (3 / 4) h14_ne h34_ne,
      integral_bernoulliMeasure (1 / 4) (3 / 4) h14_ne h34_ne,
      integral_bernoulliMeasure (1 / 4) (3 / 4) h14_ne h34_ne]
    have hvt : ∀ ξ : ℕ → Bool,
        avgradMomVTildeSum μ x₀ 1 (1 / 100) (3 / 4) (1 - 1 / 1000000) gradf 1 1 ξ 0 = 7 / 25 :=
      fun ξ ↦ by
        rw [avgradMomVTildeSum_def, avgradMomCondExpAfter_succ, avgradMomCondExpAfter_zero,
          Nat.sub_self, zero_add]
        rw [integral_bernoulliMeasure (1 / 4) (3 / 4) h14_ne h34_ne]
        simp [avgradMomVSum_def, cumEmaSum_def, emaSum_def, gradf, x₀]; norm_num
    simp only [hvt, avgradMomSmallU_apply, avgradMomBigU_apply, avgradMomM_def, avgradMomVSum_def,
      cumEmaSum_def, emaSum_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul, avgradMomGrad_succ, avgradMomX_zero, Function.update_self, gradF, gradf, x₀,
      PiLp.zero_apply, Real.cos_zero, mul_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      ite_true, Bool.false_eq_true, ite_false]
    rw [show (1 / 4 : ℝ≥0∞).toReal = 1 / 4 by norm_num,
      show (3 / 4 : ℝ≥0∞).toReal = 3 / 4 by norm_num,
      show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num,
      show (1 / 10 : ℝ) + -3 / 10 = -1 / 5 by norm_num]
    have hs101 : (1 : ℝ) ≤ Real.sqrt (1 / 100 + 1 ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hs5 : Real.sqrt (1 / 100 + (-1 / 5 : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs29 : Real.sqrt (1 / 100 + (7 / 25 : ℝ)) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hs_b2 : Real.sqrt (1 - (1 - 1 / 1000000 : ℝ)) = 1 / 1000 := by
      rw [show (1 - (1 - 1 / 1000000 : ℝ)) = (1 / 1000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs_b1 : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
      rw [show (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlhs1 : (1 : ℝ) / Real.sqrt (1 / 100 + 1 ^ 2) ≤ 1 :=
      div_le_one_of_le₀ hs101 (by positivity)
    have hlhs2 : (-1 / 5 : ℝ) / Real.sqrt (1 / 100 + (-1 / 5 : ℝ) ^ 2) ≤ -2 / 5 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hrhs1 : (1 / 100 : ℝ) ≤ (1 / 10 : ℝ) ^ 2 / Real.sqrt (1 / 100 + (7 / 25 : ℝ)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hu1 : (1 / Real.sqrt (1 / 100 + 1 ^ 2)) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg (zero_le_one' ℝ) (Real.sqrt_nonneg (1 / 100 + 1 ^ 2))]
    have hu2 : ((-1 / 5 : ℝ) / Real.sqrt (1 / 100 + (-1 / 5 : ℝ) ^ 2)) ^ 2 ≤ 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hs_b2, hs_b1]; linarith

/-! ### Repaired Lemma 3: Approximate Descent Direction with Momentum -/

private theorem emaSum_eq_sum_range (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    emaSum β a t = ∑ k ∈ Finset.range t, β ^ k * a (t - k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [emaSum_succ, ih, Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ, pow_succ']; ring

private theorem sum_range_sum_Icc_swap (f g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k * (∑ l ∈ Finset.Icc 1 k, g l) =
      ∑ l ∈ Finset.Icc 1 m, g l * (∑ k ∈ Finset.Icc l m, f k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m),
      mul_add, Finset.mul_sum, Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.Icc_self,
      Finset.sum_singleton, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_Icc_succ_top ((Finset.mem_Icc.mp hl).2.trans (Nat.le_succ m))]; ring
    · ring

private theorem lemma3_real_pointwise_ge
    (G g : ℝ) {v vtilde a1 a2 ε β₁ β₂ R K δ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hβ₂₁ : β₂ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (ha2_0 : 0 ≤ a2) (ha2_v : a2 ≤ v)
    (ha1_0 : 0 ≤ a1) (ha1_vt : a1 ≤ vtilde)
    (hdiff : vtilde - v = a1 - a2)
    (ha1_le : a1 ≤ K * R ^ 2 / (1 - β₂)) :
    G * g / Real.sqrt (ε + vtilde) - G ^ 2 / (4 * Real.sqrt (ε + vtilde)) -
        G ^ 2 / (4 * (a1 + δ) * Real.sqrt (ε + vtilde)) * a2 -
        (2 * R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
          δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * (g ^ 2 / (ε + v)) ≤
      G * g / Real.sqrt (ε + v) := by
  have hv_0 : 0 ≤ v := ha2_0.trans ha2_v
  have hvt_0 : 0 ≤ vtilde := ha1_0.trans ha1_vt
  have hεv : 0 < ε + v := by linarith
  have hεvt : 0 < ε + vtilde := by linarith
  have hsv : 0 < Real.sqrt (ε + v) := Real.sqrt_pos.mpr hεv
  have hsvt : 0 < Real.sqrt (ε + vtilde) := Real.sqrt_pos.mpr hεvt
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hs1β₁_le : Real.sqrt (1 - β₁) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hrem_abs : |G * g / Real.sqrt (ε + v) - G * g / Real.sqrt (ε + vtilde)| ≤
      |G * g| * a1 / (Real.sqrt (ε + v) * (ε + vtilde)) +
        |G * g| * a2 / ((ε + v) * Real.sqrt (ε + vtilde)) := by
    have hrat : G * g / Real.sqrt (ε + v) - G * g / Real.sqrt (ε + vtilde) =
        G * g * (a1 - a2) /
          (Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde))) := by
      have hsq_diff : (Real.sqrt (ε + vtilde) - Real.sqrt (ε + v)) *
          (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde)) = a1 - a2 := by
        have h1 : (Real.sqrt (ε + vtilde) - Real.sqrt (ε + v)) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde)) =
            Real.sqrt (ε + vtilde) ^ 2 - Real.sqrt (ε + v) ^ 2 := by ring
        rw [h1, Real.sq_sqrt hεvt.le, Real.sq_sqrt hεv.le]; linarith
      rw [div_sub_div _ _ hsv.ne' hsvt.ne', ← hsq_diff]; field_simp
    rw [hrat, abs_div, abs_mul,
      abs_of_pos (mul_pos (mul_pos hsv hsvt) (add_pos hsv hsvt))]
    have htri : |a1 - a2| ≤ a1 + a2 := by
      refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg ha1_0, abs_of_nonneg ha2_0]
    have hstep1 : |G * g| * |a1 - a2| /
        (Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
          (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde))) ≤
        |G * g| * a1 /
          (Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde))) +
        |G * g| * a2 /
          (Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde))) := by
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
        (by positivity)
    refine hstep1.trans (add_le_add ?_ ?_)
    · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc Real.sqrt (ε + v) * (ε + vtilde)
          = Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) * Real.sqrt (ε + vtilde) := by
            rw [mul_assoc, Real.mul_self_sqrt hεvt.le]
        _ ≤ Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsv.le) (by positivity)
    · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (ε + v) * Real.sqrt (ε + vtilde)
          = Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) * Real.sqrt (ε + v) := by
            have hsqv : ε + v = Real.sqrt (ε + v) * Real.sqrt (ε + v) :=
              (Real.mul_self_sqrt hεv.le).symm
            conv_lhs => rw [hsqv]
            ring
        _ ≤ Real.sqrt (ε + v) * Real.sqrt (ε + vtilde) *
            (Real.sqrt (ε + v) + Real.sqrt (ε + vtilde)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsvt.le) (by positivity)
  have ha1_div_vt : a1 / Real.sqrt (ε + vtilde) ≤ R * Real.sqrt K / Real.sqrt (1 - β₂) := by
    have hsq : (a1 / Real.sqrt (ε + vtilde)) ^ 2 ≤ (R * Real.sqrt K / Real.sqrt (1 - β₂)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hεvt.le, div_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt h1β₂.le]
      have h2 : a1 / (ε + vtilde) ≤ 1 := div_le_one_of_le₀ (by linarith) hεvt.le
      have h3 := mul_le_mul h2 ha1_le ha1_0 zero_le_one
      linarith [show a1 ^ 2 / (ε + vtilde) = (a1 / (ε + vtilde)) * a1 by ring,
        show 1 * (K * R ^ 2 / (1 - β₂)) = R ^ 2 * K / (1 - β₂) by ring]
    exact le_of_sq_le_sq hsq (by positivity)
  have hC1 : |G * g| * a1 / (Real.sqrt (ε + v) * (ε + vtilde)) ≤
      G ^ 2 / (4 * Real.sqrt (ε + vtilde)) +
        (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) * (g ^ 2 / (ε + v)) := by
    let lam1 : ℝ := Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / 2
    have hyoung := mul_le_half_mul_sq_add_div (by positivity : 0 < lam1)
      (|G| / Real.sqrt (ε + vtilde)) (|g| * a1 / (Real.sqrt (ε + vtilde) * Real.sqrt (ε + v)))
    have hlhs_eq : (|G| / Real.sqrt (ε + vtilde)) *
        (|g| * a1 / (Real.sqrt (ε + vtilde) * Real.sqrt (ε + v))) =
        |G * g| * a1 / (Real.sqrt (ε + v) * (ε + vtilde)) := by
      rw [abs_mul, div_mul_div_comm]
      calc |G| * (|g| * a1) /
            (Real.sqrt (ε + vtilde) * (Real.sqrt (ε + vtilde) * Real.sqrt (ε + v)))
          = |G| * |g| * a1 /
              (Real.sqrt (ε + v) * (Real.sqrt (ε + vtilde) * Real.sqrt (ε + vtilde))) := by ring
        _ = |G| * |g| * a1 / (Real.sqrt (ε + v) * (ε + vtilde)) := by
            rw [Real.mul_self_sqrt hεvt.le]
    have hrhs1 : lam1 * (|G| / Real.sqrt (ε + vtilde)) ^ 2 / 2 ≤
        G ^ 2 / (4 * Real.sqrt (ε + vtilde)) := by
      dsimp [lam1]; rw [div_pow, sq_abs]
      have hsimpl : Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / 2 *
          (G ^ 2 / Real.sqrt (ε + vtilde) ^ 2) / 2 =
          Real.sqrt (1 - β₁) * (G ^ 2 / (4 * Real.sqrt (ε + vtilde))) := by field_simp; ring
      rw [hsimpl]; exact mul_le_of_le_one_left (by positivity) hs1β₁_le
    have hrhs2 : (|g| * a1 / (Real.sqrt (ε + vtilde) * Real.sqrt (ε + v))) ^ 2 / (2 * lam1) ≤
        (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) * (g ^ 2 / (ε + v)) := by
      dsimp [lam1]
      rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hεvt.le, Real.sq_sqrt hεv.le]
      have hsimpl : g ^ 2 * a1 ^ 2 / ((ε + vtilde) * (ε + v)) /
          (2 * (Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / 2)) =
          ((a1 / Real.sqrt (ε + vtilde)) / Real.sqrt (1 - β₁)) *
            (a1 / (ε + vtilde)) * (g ^ 2 / (ε + v)) := by field_simp
      rw [hsimpl]
      have hfrac1 : a1 / (ε + vtilde) ≤ 1 := div_le_one_of_le₀ (by linarith) hεvt.le
      have hfrac2 : (a1 / Real.sqrt (ε + vtilde)) / Real.sqrt (1 - β₁) ≤
          R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) := by
        rw [← div_div]; exact div_le_div_of_nonneg_right ha1_div_vt (by positivity)
      have hmul1 := mul_le_mul hfrac2 hfrac1 (by positivity) (by positivity)
      rw [mul_one] at hmul1; exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
    linarith
  have hC2 : |G * g| * a2 / ((ε + v) * Real.sqrt (ε + vtilde)) ≤
      G ^ 2 / (4 * (a1 + δ) * Real.sqrt (ε + vtilde)) * a2 +
        (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
          δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * (g ^ 2 / (ε + v)) := by
    let lam2 : ℝ := Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / (2 * (a1 + δ))
    have hyoung := mul_le_half_mul_sq_add_div (by positivity : 0 < lam2)
      (|G| * Real.sqrt a2 / Real.sqrt (ε + vtilde)) (|g| * Real.sqrt a2 / (ε + v))
    have hlhs_eq : (|G| * Real.sqrt a2 / Real.sqrt (ε + vtilde)) *
        (|g| * Real.sqrt a2 / (ε + v)) =
        |G * g| * a2 / ((ε + v) * Real.sqrt (ε + vtilde)) := by
      rw [abs_mul, div_mul_div_comm]
      calc |G| * Real.sqrt a2 * (|g| * Real.sqrt a2) / (Real.sqrt (ε + vtilde) * (ε + v))
          = |G| * |g| * (Real.sqrt a2 * Real.sqrt a2) /
              ((ε + v) * Real.sqrt (ε + vtilde)) := by ring
        _ = |G| * |g| * a2 / ((ε + v) * Real.sqrt (ε + vtilde)) := by rw [Real.mul_self_sqrt ha2_0]
    have hrhs1 : lam2 * (|G| * Real.sqrt a2 / Real.sqrt (ε + vtilde)) ^ 2 / 2 ≤
        G ^ 2 / (4 * (a1 + δ) * Real.sqrt (ε + vtilde)) * a2 := by
      dsimp [lam2]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt ha2_0]
      have hsimpl : Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / (2 * (a1 + δ)) *
          (G ^ 2 * a2 / Real.sqrt (ε + vtilde) ^ 2) / 2 =
          Real.sqrt (1 - β₁) * (G ^ 2 / (4 * (a1 + δ) * Real.sqrt (ε + vtilde)) * a2) := by
        field_simp; ring
      rw [hsimpl]; exact mul_le_of_le_one_left (by positivity) hs1β₁_le
    have hrhs2 : (|g| * Real.sqrt a2 / (ε + v)) ^ 2 / (2 * lam2) ≤
        (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
          δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * (g ^ 2 / (ε + v)) := by
      dsimp [lam2]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt ha2_0]
      have hsimpl : g ^ 2 * a2 / (ε + v) ^ 2 /
          (2 * (Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde) / (2 * (a1 + δ)))) =
          (((a1 / Real.sqrt (ε + vtilde)) / Real.sqrt (1 - β₁) +
            δ / (Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde))) *
            (a2 / (ε + v))) * (g ^ 2 / (ε + v)) := by field_simp
      rw [hsimpl]
      have hfrac1 : a2 / (ε + v) ≤ 1 := div_le_one_of_le₀ (by linarith) hεv.le
      have hfrac2 : (a1 / Real.sqrt (ε + vtilde)) / Real.sqrt (1 - β₁) ≤
          R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) := by
        rw [← div_div]; exact div_le_div_of_nonneg_right ha1_div_vt (by positivity)
      have hfrac3 : δ / (Real.sqrt (1 - β₁) * Real.sqrt (ε + vtilde)) ≤
          δ / (Real.sqrt (1 - β₁) * Real.sqrt ε) :=
        div_le_div_of_nonneg_left hδ.le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
      have hmul1 := mul_le_mul (add_le_add hfrac2 hfrac3) hfrac1 (by positivity) (by positivity)
      rw [mul_one] at hmul1; exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
    linarith
  have h2R : (2 * R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
      δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * (g ^ 2 / (ε + v)) =
      (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) * (g ^ 2 / (ε + v)) +
        (R * Real.sqrt K / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
          δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * (g ^ 2 / (ε + v)) := by ring
  linarith [neg_abs_le (G * g / Real.sqrt (ε + v) - G * g / Real.sqrt (ε + vtilde))]

private theorem cumEmaSum_add_sub_le {β₂ R : ℝ} {a : ℕ → ℝ}
    (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (ha : ∀ j, a j ≤ R ^ 2) (s m : ℕ) :
    cumEmaSum β₂ a (s + m) - cumEmaSum β₂ a s ≤ (m : ℝ) * R ^ 2 / (1 - β₂) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : cumEmaSum β₂ a (s + (m + 1)) - cumEmaSum β₂ a s =
        (cumEmaSum β₂ a (s + m) - cumEmaSum β₂ a s) + emaSum β₂ a (s + m + 1) := by
      rw [← Nat.add_assoc, cumEmaSum_succ]; ring
    have hema := emaSum_le_div hβ₀ hβ₁ (s + m + 1) (fun j _ ↦ ha j)
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith [show ((m : ℝ) + 1) * R ^ 2 / (1 - β₂) =
      (m : ℝ) * R ^ 2 / (1 - β₂) + R ^ 2 / (1 - β₂) by ring]

private theorem le_of_forall_pos_sub_le {X Y Z W : ℝ}
    (h : ∀ δ > 0, X - (Z + δ * W) ≤ Y) : X - Z ≤ Y := by
  by_contra hlt; push Not at hlt
  by_cases hW : W ≤ 0
  · linarith [h 1 zero_lt_one]
  · push Not at hW
    have h2 := h ((X - Z - Y) / (2 * W)) (div_pos (by linarith) (by positivity))
    have hcancel : ((X - Z - Y) / (2 * W)) * W = (X - Z - Y) / 2 := by field_simp
    linarith

private theorem condExpAfter_avgradMomGrad_eq_gradF {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (s k : ℕ) (i : Fin d) :
    avgradMomCondExpAfter μ s (k + 1)
      (fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf (s + 1) ξ i) =
      fun ξ ↦ gradF (avgradMomX x₀ α ε β₁ β₂ gradf s ξ) i := by
  rw [show k + 1 = 1 + k by omega, avgradMomCondExpAfter_add]
  rw [(dependsUpTo_avgradMomGrad x₀ α ε β₁ β₂ gradf (s + 1) i).condExpAfter_eq_self k]
  ext ξ; simp only [avgradMomCondExpAfter_succ, avgradMomCondExpAfter_zero, avgradMomGrad_succ,
    Function.update_self]
  have hx_eq : ∀ ω : Ξ, avgradMomX x₀ α ε β₁ β₂ gradf s (Function.update ξ (s + 1) ω) =
      avgradMomX x₀ α ε β₁ β₂ gradf s ξ := fun ω ↦
    avgradMomX_eq_of_agree x₀ α ε β₁ β₂ gradf s fun j hj ↦ Function.update_of_ne (by omega) _ _
  simp_rw [hx_eq]; exact hgradf_unbiased (avgradMomX x₀ α ε β₁ β₂ gradf s ξ) i

private theorem lemma3_termA_single_ge {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α ε β₁ β₂ R L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hε : 0 < ε) (hR : 0 < R)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R)
    {t k : ℕ} (hkt : k < t) (i : Fin d) (ξ₀ : ℕ → Ξ) :
    (1 / 2) * avgradMomExpect μ t (fun ξ ↦
        (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 /
          Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i)) ξ₀ -
      (2 * R * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
        avgradMomExpect μ t (fun ξ ↦ (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2) ξ₀ ≤
      avgradMomExpect μ t (fun ξ ↦
        gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i *
          (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
            Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) ξ₀ := by
  let s : ℕ := t - 1 - k
  have hst : s + (k + 1) = t := by omega
  have htk : t - k = s + 1 := by omega
  have htk1 : t - (k + 1) = s := by omega
  let G : (ℕ → Ξ) → ℝ := fun ξ ↦ gradF (avgradMomX x₀ α ε β₁ β₂ gradf s ξ) i
  let g : (ℕ → Ξ) → ℝ := fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i
  let v : (ℕ → Ξ) → ℝ := fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i
  let vs : (ℕ → Ξ) → ℝ := fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf s ξ i
  let vtilde : (ℕ → Ξ) → ℝ := fun ξ ↦ avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i
  let a2 : (ℕ → Ξ) → ℝ := fun ξ ↦ v ξ - vs ξ
  let a1 : (ℕ → Ξ) → ℝ := avgradMomCondExpAfter μ s (k + 1) a2
  let Usq : (ℕ → Ξ) → ℝ := fun ξ ↦ (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2
  have hG_dep : DependsUpTo s G := dependsUpTo_gradF_avgradMomX x₀ α ε β₁ β₂ gradF gradf s i
  have hvs_dep : DependsUpTo s vs := dependsUpTo_avgradMomVSum x₀ α ε β₁ β₂ gradf s i
  have hv_dep : DependsUpTo (s + (k + 1)) v := by
    rw [hst]; exact dependsUpTo_avgradMomVSum x₀ α ε β₁ β₂ gradf t i
  have hvt_eq : vtilde = avgradMomCondExpAfter μ s (k + 1) v := by
    ext ξ; dsimp [vtilde, v]; rw [avgradMomVTildeSum_def, htk1]
  have hvt_dep : DependsUpTo s vtilde := by rw [hvt_eq]; exact hv_dep.condExpAfter_reduce μ
  have ha1_dep : DependsUpTo s a1 :=
    (hv_dep.sub (hvs_dep.mono (by omega))).condExpAfter_reduce μ
  have hG_bm : IsBddMeas G :=
    isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound s i
  have hg_bm : IsBddMeas g :=
    isBddMeas_avgradMomGrad x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound (t - k) i
  have hv_bm : IsBddMeas v :=
    (isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t).2.2.2 i
  have hvs_bm : IsBddMeas vs :=
    (isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound s).2.2.2 i
  have hvt_bm : IsBddMeas vtilde := by rw [hvt_eq]; exact hv_bm.condExpAfter s (k + 1)
  have ha2_bm : IsBddMeas a2 := hv_bm.sub hvs_bm
  have ha1_bm : IsBddMeas a1 := ha2_bm.condExpAfter s (k + 1)
  have hUsq_bm : IsBddMeas Usq :=
    (isBddMeas_avgradMomBigU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound (t - k) i).sq
  have hvs_nonneg : ∀ ξ, 0 ≤ vs ξ := fun ξ ↦ avgradMomVSum_nonneg hβ₂₀ s ξ i
  have hv_nonneg : ∀ ξ, 0 ≤ v ξ := fun ξ ↦ avgradMomVSum_nonneg hβ₂₀ t ξ i
  have ha2_nonneg : ∀ ξ, 0 ≤ a2 ξ := fun ξ ↦
    sub_nonneg.mpr (avgradMomVSum_mono hβ₂₀ ξ i (by omega))
  have ha2_le_v : ∀ ξ, a2 ξ ≤ v ξ := fun ξ ↦ sub_le_self _ (hvs_nonneg ξ)
  have ha1_nonneg : ∀ ξ, 0 ≤ a1 ξ := condExpAfter_nonneg s (k + 1) ha2_bm ha2_nonneg
  have hvt_split : ∀ ξ, vtilde ξ = vs ξ + a1 ξ := fun ξ ↦ by
    have hv_add : v = fun ξ' ↦ vs ξ' + a2 ξ' := by ext ξ'; dsimp [a2]; ring
    have h1 := congrFun (condExpAfter_add_fn (μ := μ) s (k + 1) hvs_bm ha2_bm) ξ
    rw [← hv_add, ← hvt_eq, hvs_dep.condExpAfter_eq_self (k + 1)] at h1; exact h1
  have ha1_le_vt : ∀ ξ, a1 ξ ≤ vtilde ξ := fun ξ ↦ by rw [hvt_split ξ]; linarith [hvs_nonneg ξ]
  have hvt_nonneg : ∀ ξ, 0 ≤ vtilde ξ := fun ξ ↦ (ha1_nonneg ξ).trans (ha1_le_vt ξ)
  have ha2_upper : ∀ ξ, a2 ξ ≤ ((k : ℝ) + 1) * R ^ 2 / (1 - β₂) := fun ξ ↦ by
    dsimp [a2, v, vs]; rw [avgradMomVSum_def, avgradMomVSum_def, ← hst]
    have hsq_le : ∀ j, (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2 ≤ R ^ 2 := fun j ↦ by
      cases j with
      | zero => simp only [avgradMomGrad_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]; positivity
      | succ j =>
        rw [avgradMomGrad_succ, ← sq_abs (gradf _ _ _), sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound _ _ _)
    simpa [Nat.cast_add, Nat.cast_one] using cumEmaSum_add_sub_le hβ₂₀ hβ₂₁ hsq_le s (k + 1)
  have ha1_upper : ∀ ξ, a1 ξ ≤ ((k : ℝ) + 1) * R ^ 2 / (1 - β₂) := fun ξ ↦ by
    have hle := condExpAfter_mono (μ := μ) s (k + 1) ha2_bm
      (IsBddMeas.const (((k : ℝ) + 1) * R ^ 2 / (1 - β₂))) ha2_upper ξ
    rwa [condExpAfter_const] at hle
  have hg_div_le_Usq : ∀ ξ, g ξ ^ 2 / (ε + v ξ) ≤ Usq ξ := fun ξ ↦ by
    have hvtk : 0 ≤ avgradMomVSum x₀ α ε β₁ β₂ gradf (t - k) ξ i :=
      avgradMomVSum_nonneg hβ₂₀ (t - k) ξ i
    dsimp [Usq, g, v]
    rw [avgradMomBigU_apply, div_pow, Real.sq_sqrt (by linarith)]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) ?_
    exact add_le_add_right (avgradMomVSum_mono hβ₂₀ ξ i (show t - k ≤ t by omega)) ε
  refine le_of_forall_pos_sub_le (W := (1 / (Real.sqrt (1 - β₁) * Real.sqrt ε)) *
      avgradMomExpect μ t Usq ξ₀) fun δ hδ ↦ ?_
  let Cδ : ℝ := 2 * R * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
    δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)
  have hCδ_nonneg : 0 ≤ Cδ := by
    have : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
    dsimp [Cδ]; positivity
  let F1 : (ℕ → Ξ) → ℝ := fun ξ ↦ (G ξ / Real.sqrt (ε + vtilde ξ)) * g ξ
  let F2 : (ℕ → Ξ) → ℝ := fun ξ ↦ G ξ ^ 2 / (4 * Real.sqrt (ε + vtilde ξ))
  let F3 : (ℕ → Ξ) → ℝ := fun ξ ↦ (G ξ ^ 2 / (4 * (a1 ξ + δ) * Real.sqrt (ε + vtilde ξ))) * a2 ξ
  let RHS_fn : (ℕ → Ξ) → ℝ := fun ξ ↦ G ξ * (g ξ / Real.sqrt (ε + v ξ))
  have hF1_bm : IsBddMeas F1 := by
    refine (hG_bm.div_of_ge_pos ?_ (Real.sqrt_pos.mpr hε) fun ξ ↦
      Real.sqrt_le_sqrt (by linarith [hvt_nonneg ξ])).mul hg_bm
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add hvt_bm.measurable)
  have hF2_bm : IsBddMeas F2 := by
    refine hG_bm.sq.div_of_ge_pos ?_ (by positivity : 0 < 4 * Real.sqrt ε) fun ξ ↦
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hvt_nonneg ξ])) (by norm_num)
    exact measurable_const.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.add hvt_bm.measurable))
  have hF3_bm : IsBddMeas F3 := by
    refine (hG_bm.sq.div_of_ge_pos ?_ (by positivity : 0 < 4 * δ * Real.sqrt ε) fun ξ ↦ ?_).mul
      ha2_bm
    · exact (measurable_const.mul (ha1_bm.measurable.add measurable_const)).mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.add hvt_bm.measurable))
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [ha1_nonneg ξ]) (by norm_num))
        (Real.sqrt_le_sqrt (by linarith [hvt_nonneg ξ])) (by positivity)
        (by linarith [ha1_nonneg ξ])
  have hRHS_bm : IsBddMeas RHS_fn := by
    refine hG_bm.mul (hg_bm.div_of_ge_pos ?_ (Real.sqrt_pos.mpr hε) fun ξ ↦
      Real.sqrt_le_sqrt (by linarith [hv_nonneg ξ]))
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add hv_bm.measurable)
  have hpt : ∀ ξ, F1 ξ - F2 ξ - F3 ξ - Cδ * Usq ξ ≤ RHS_fn ξ := fun ξ ↦ by
    have h1 := lemma3_real_pointwise_ge (G ξ) (g ξ) hε hR hβ₁₀ hβ₁₁ hβ₂₁
      (by positivity : 0 ≤ (k : ℝ) + 1) hδ (ha2_nonneg ξ) (ha2_le_v ξ)
      (ha1_nonneg ξ) (ha1_le_vt ξ) (by linarith [hvt_split ξ]) (ha1_upper ξ)
    have h2 : Cδ * (g ξ ^ 2 / (ε + v ξ)) ≤ Cδ * Usq ξ :=
      mul_le_mul_of_nonneg_left (hg_div_le_Usq ξ) hCδ_nonneg
    dsimp only [Cδ] at h2
    dsimp only [F1, F2, F3, RHS_fn, Cδ]
    linarith [show (G ξ / Real.sqrt (ε + vtilde ξ)) * g ξ =
      G ξ * g ξ / Real.sqrt (ε + vtilde ξ) by ring,
      show G ξ * (g ξ / Real.sqrt (ε + v ξ)) = G ξ * g ξ / Real.sqrt (ε + v ξ) by ring]
  have hcond_F1 : avgradMomCondExpAfter μ s (k + 1) F1 =
      fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ) := by
    dsimp only [F1]
    rw [(hG_dep.div ((DependsUpTo.const s ε).add hvt_dep |>.comp Real.sqrt)).condExpAfter_mul_left]
    have hg_eq : g = fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf (s + 1) ξ i := by
      ext ξ; dsimp only [g]; rw [htk]
    rw [hg_eq, condExpAfter_avgradMomGrad_eq_gradF μ x₀ α ε β₁ β₂ hgradf_unbiased s k i]
    ext ξ; dsimp only [G]; ring
  have hF2_dep : DependsUpTo s F2 :=
    (hG_dep.comp (fun x ↦ x ^ 2)).div
      ((DependsUpTo.const s 4).mul (((DependsUpTo.const s ε).add hvt_dep).comp Real.sqrt))
  have hF3_coeff_dep :
      DependsUpTo s (fun ξ ↦ G ξ ^ 2 / (4 * (a1 ξ + δ) * Real.sqrt (ε + vtilde ξ))) :=
    (hG_dep.comp (fun x ↦ x ^ 2)).div
      (((DependsUpTo.const s 4).mul (ha1_dep.add (DependsUpTo.const s δ))).mul
        (((DependsUpTo.const s ε).add hvt_dep).comp Real.sqrt))
  have hcond_F3 : ∀ ξ, avgradMomCondExpAfter μ s (k + 1) F3 ξ ≤ F2 ξ := fun ξ ↦ by
    have hmul := congrFun (hF3_coeff_dep.condExpAfter_mul_left (k + 1) (H := a2) μ) ξ
    dsimp only [F3] at hmul ⊢; rw [hmul]
    change (G ξ ^ 2 / (4 * (a1 ξ + δ) * Real.sqrt (ε + vtilde ξ))) * a1 ξ ≤
      G ξ ^ 2 / (4 * Real.sqrt (ε + vtilde ξ))
    have h1 : G ξ ^ 2 / (4 * (a1 ξ + δ) * Real.sqrt (ε + vtilde ξ)) * a1 ξ =
        (G ξ ^ 2 / (4 * Real.sqrt (ε + vtilde ξ))) * (a1 ξ / (a1 ξ + δ)) := by
      have : 4 * (a1 ξ + δ) * Real.sqrt (ε + vtilde ξ) =
        (4 * Real.sqrt (ε + vtilde ξ)) * (a1 ξ + δ) := by ring
      rw [this, div_mul_eq_div_div, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [h1]
    refine mul_le_of_le_one_right ?_ (div_le_one_of_le₀ (by linarith) (by linarith [ha1_nonneg ξ]))
    have := hvt_nonneg ξ; positivity
  let H_lhs : (ℕ → Ξ) → ℝ := fun ξ ↦
    (1 / 2) * (G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) -
      Cδ * avgradMomCondExpAfter μ s (k + 1) Usq ξ
  have hH_lhs_le : ∀ ξ, H_lhs ξ ≤ avgradMomCondExpAfter μ s (k + 1) RHS_fn ξ := fun ξ ↦ by
    have hmono := condExpAfter_mono (μ := μ) s (k + 1)
      (((hF1_bm.sub hF2_bm).sub hF3_bm).sub (hUsq_bm.const_mul Cδ)) hRHS_bm hpt ξ
    rw [condExpAfter_sub_fn s (k + 1) ((hF1_bm.sub hF2_bm).sub hF3_bm) (hUsq_bm.const_mul Cδ),
      condExpAfter_sub_fn s (k + 1) (hF1_bm.sub hF2_bm) hF3_bm,
      condExpAfter_sub_fn s (k + 1) hF1_bm hF2_bm,
      condExpAfter_const_mul, hcond_F1, hF2_dep.condExpAfter_eq_self (k + 1)] at hmono
    have h3 := hcond_F3 ξ
    dsimp [H_lhs, F2] at h3 hmono ⊢
    have hhalf : G ξ ^ 2 / Real.sqrt (ε + vtilde ξ) -
        G ξ ^ 2 / (4 * Real.sqrt (ε + vtilde ξ)) -
        G ξ ^ 2 / (4 * Real.sqrt (ε + vtilde ξ)) =
        1 / 2 * (G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) := by ring
    linarith
  have hG2_bm : IsBddMeas (fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) := by
    have h1 : (fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) = fun ξ ↦ 4 * F2 ξ := by
      ext ξ; dsimp [F2]; ring
    rw [h1]; exact hF2_bm.const_mul 4
  have hG2_dep : DependsUpTo s (fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) :=
    (hG_dep.comp (fun x ↦ x ^ 2)).div (((DependsUpTo.const s ε).add hvt_dep).comp Real.sqrt)
  have houter := condExpAfter_mono (μ := μ) 0 s
    ((hG2_bm.const_mul (1 / 2)).sub ((hUsq_bm.condExpAfter s (k + 1)).const_mul Cδ))
    (hRHS_bm.condExpAfter s (k + 1)) hH_lhs_le ξ₀
  rw [condExpAfter_sub_fn 0 s (hG2_bm.const_mul (1 / 2))
      ((hUsq_bm.condExpAfter s (k + 1)).const_mul Cδ),
    condExpAfter_const_mul, condExpAfter_const_mul] at houter
  dsimp only at houter
  have htower_U : avgradMomCondExpAfter μ 0 s (avgradMomCondExpAfter μ s (k + 1) Usq) ξ₀ =
      avgradMomExpect μ t Usq ξ₀ := by
    rw [avgradMomExpect_def, ← hst, avgradMomCondExpAfter_add μ 0 s (k + 1), Nat.zero_add]
  have htower_R : avgradMomCondExpAfter μ 0 s (avgradMomCondExpAfter μ s (k + 1) RHS_fn) ξ₀ =
      avgradMomExpect μ t RHS_fn ξ₀ := by
    rw [avgradMomExpect_def, ← hst, avgradMomCondExpAfter_add μ 0 s (k + 1), Nat.zero_add]
  have htower_G : avgradMomCondExpAfter μ 0 s (fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) ξ₀ =
      avgradMomExpect μ t (fun ξ ↦ G ξ ^ 2 / Real.sqrt (ε + vtilde ξ)) ξ₀ := by
    rw [avgradMomExpect_def, ← hst, avgradMomCondExpAfter_add μ 0 s (k + 1), Nat.zero_add,
      hG2_dep.condExpAfter_eq_self (k + 1)]
  rw [htower_U, htower_R, htower_G] at houter
  dsimp [Cδ] at houter
  linarith [show (2 * R * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) +
      δ / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * avgradMomExpect μ t Usq ξ₀ =
    (2 * R * Real.sqrt ((k : ℝ) + 1) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
      avgradMomExpect μ t Usq ξ₀ +
      δ * ((1 / (Real.sqrt (1 - β₁) * Real.sqrt ε)) * avgradMomExpect μ t Usq ξ₀) by ring]

private theorem norm_avgradMomX_sub_le {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (ξ : ℕ → Ξ) :
    ∀ k ≤ s, ‖avgradMomX x₀ α ε β₁ β₂ gradf s ξ - avgradMomX x₀ α ε β₁ β₂ gradf (s - k) ξ‖ ≤
      |α| * ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (s + 1 - l) ξ‖ := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hstep_eq : avgradMomX x₀ α ε β₁ β₂ gradf (s - k) ξ -
        avgradMomX x₀ α ε β₁ β₂ gradf (s - (k + 1)) ξ =
        -(α • avgradMomSmallU x₀ α ε β₁ β₂ gradf (s + 1 - (k + 1)) ξ) := by
      have hidx : s - k = (s - (k + 1)) + 1 := by omega
      have hidx2 : (s - (k + 1)) + 1 = s + 1 - (k + 1) := by omega
      rw [hidx, avgradMomX_succ, hidx2, sub_sub_cancel_left]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (avgradMomX x₀ α ε β₁ β₂ gradf s ξ)
      (avgradMomX x₀ α ε β₁ β₂ gradf (s - k) ξ)
      (avgradMomX x₀ α ε β₁ β₂ gradf (s - (k + 1)) ξ)
    rw [hstep_eq, norm_neg, norm_smul, Real.norm_eq_abs] at htri
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add]
    linarith [ih (by omega)]

private theorem norm_sq_gradF_sub_le {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₁ β₂ L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    {t k : ℕ} (hkt : k < t) (ξ : ℕ → Ξ) :
    ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) -
      gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)‖ ^ 2 ≤
      α ^ 2 * L ^ 2 * (k : ℝ) *
        ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2 := by
  have h1 := hL.lipschitz
    (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ)
    (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)
  have h2 := norm_avgradMomX_sub_le x₀ α ε β₁ β₂ gradf (t - 1) ξ k (by omega)
  simp_rw [show t - 1 + 1 = t by omega] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hL.nonneg)
  have hsq : ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) -
      gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)‖ ^ 2 ≤
      (L * (|α| * ∑ l ∈ Finset.Icc 1 k,
        ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖)) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) h3
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k) (fun _ ↦ (1 : ℝ))
    (fun l ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖)
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hcs
  have hpow : (L * (|α| * ∑ l ∈ Finset.Icc 1 k,
      ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖)) ^ 2 =
      α ^ 2 * L ^ 2 * (∑ l ∈ Finset.Icc 1 k,
        ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [hpow] at hsq
  exact hsq.trans (by
    rw [mul_assoc (α ^ 2 * L ^ 2)]
    exact mul_le_mul_of_nonneg_left hcs (by positivity))

private theorem lemma3_termB_pointwise_le {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₁ β₂ R L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hε : 0 < ε) (hR : 0 < R)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ξ : ℕ → Ξ) :
    ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
        ((gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) *
          (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
            Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) ≤
      (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
        ∑ l ∈ Finset.Icc 1 (t - 1),
          ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2 *
            (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) +
      (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
        ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
          ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2 := by
  rw [Finset.sum_comm]
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hs1β₂_le : Real.sqrt (1 - β₂) ≤ 1 / Real.sqrt (1 - β₂) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1β₂), Real.mul_self_sqrt h1β₂.le]; linarith
  have hk_bound : ∀ k ∈ Finset.range t,
      ∑ i : Fin d, β₁ ^ k *
        ((gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) *
          (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
            Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) ≤
      (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
        (β₁ ^ k * Real.sqrt (k : ℝ) *
          ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) +
      (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
        (Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
          ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) := by
    intro k hk
    rw [← Finset.mul_sum]
    have hkt : k < t := Finset.mem_range.mp hk
    let lam : ℝ := Real.sqrt (1 - β₁) / (2 * R * Real.sqrt (1 - β₂) * Real.sqrt ((k : ℝ) + 1))
    have hlam : 0 < lam := by positivity
    have hcoord : ∀ i : Fin d,
        (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) *
          (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
            Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)) ≤
        (lam / 2) * (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 +
        (1 / (2 * lam)) * (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2 := fun i ↦ by
      have hy := (le_abs_self _).trans (abs_mul_le_half_mul_sq_add_div hlam
        (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i)
        (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)))
      have hu_le : (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)) ^ 2 ≤
          (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2 := by
        rw [avgradMomBigU_apply, div_pow, div_pow,
          Real.sq_sqrt (add_nonneg hε.le (avgradMomVSum_nonneg hβ₂₀ t ξ i)),
          Real.sq_sqrt (add_nonneg hε.le (avgradMomVSum_nonneg hβ₂₀ (t - k) ξ i))]
        refine div_le_div_of_nonneg_left (sq_nonneg _)
          (add_pos_of_pos_of_nonneg hε (avgradMomVSum_nonneg hβ₂₀ (t - k) ξ i)) ?_
        exact add_le_add_right (avgradMomVSum_mono hβ₂₀ ξ i (show t - k ≤ t by omega)) ε
      have hdiv_le : (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)) ^ 2 / (2 * lam) ≤
          (1 / (2 * lam)) * (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2 := by
        rw [div_eq_inv_mul, one_div]; exact mul_le_mul_of_nonneg_left hu_le (by positivity)
      linarith [show lam * (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) ^ 2 / 2 =
        (lam / 2) * (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 by ring]
    have hsum_i : ∑ i : Fin d,
        ((gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) *
          (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
            Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) ≤
        (lam / 2) * ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) -
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)‖ ^ 2 +
        (1 / (2 * lam)) * ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact le_rfl
    have hk_div : (k : ℝ) / Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (k : ℝ) ^ 2 ≤ (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact le_of_sq_le_sq hsq (by positivity)
    have hpart1 : (lam / 2) * ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) -
        gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ)‖ ^ 2 ≤
        (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
          (Real.sqrt (k : ℝ) *
            ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_left
        (norm_sq_gradF_sub_le x₀ gradf hL hkt ξ) (by positivity : 0 ≤ lam / 2)).trans ?_
      dsimp [lam]
      have hrew : Real.sqrt (1 - β₁) / (2 * R * Real.sqrt (1 - β₂) * Real.sqrt ((k : ℝ) + 1)) / 2 *
          (α ^ 2 * L ^ 2 * (k : ℝ) *
            ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) =
          (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
            (((k : ℝ) / Real.sqrt ((k : ℝ) + 1)) *
              ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (by positivity)
    have hpart2 : (1 / (2 * lam)) * ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2 ≤
        (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          (Real.sqrt ((k : ℝ) + 1) * ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) := by
      dsimp [lam]
      have hrew : 1 / (2 * (Real.sqrt (1 - β₁) /
          (2 * R * Real.sqrt (1 - β₂) * Real.sqrt ((k : ℝ) + 1)))) =
          (R * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (1 - β₁)) * Real.sqrt (1 - β₂) := by field_simp
      rw [hrew]
      have hle1 : (R * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (1 - β₁)) * Real.sqrt (1 - β₂) ≤
          (R * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (1 - β₁)) * (1 / Real.sqrt (1 - β₂)) :=
        mul_le_mul_of_nonneg_left hs1β₂_le (by positivity)
      have hrew2 : (R * Real.sqrt ((k : ℝ) + 1) / Real.sqrt (1 - β₁)) * (1 / Real.sqrt (1 - β₂)) *
          ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2 =
          (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
            (Real.sqrt ((k : ℝ) + 1) * ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) := by ring
      rw [← hrew2]; exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
    have htot := mul_le_mul_of_nonneg_left
      (hsum_i.trans (add_le_add hpart1 hpart2)) (pow_nonneg hβ₁₀ k)
    linarith [show β₁ ^ k * ((α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
        (Real.sqrt (k : ℝ) *
          ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) +
        (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          (Real.sqrt ((k : ℝ) + 1) * ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2)) =
      (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
        (β₁ ^ k * Real.sqrt (k : ℝ) *
          ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) +
      (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
        (Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
          ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) by ring]
  have hsum_k := Finset.sum_le_sum hk_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
  have hswap : ∑ k ∈ Finset.range t,
      β₁ ^ k * Real.sqrt (k : ℝ) *
        ∑ l ∈ Finset.Icc 1 k, ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2 =
      ∑ l ∈ Finset.Icc 1 (t - 1),
        ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2 *
          (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) := by
    have hrange : Finset.range t = Finset.range ((t - 1) + 1) := by congr 1; omega
    rw [hrange]
    exact sum_range_sum_Icc_swap (fun k ↦ β₁ ^ k * Real.sqrt (k : ℝ))
      (fun l ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) (t - 1)
  rwa [hswap] at hsum_k

/-- Approximate descent direction inequality for AVGrad with momentum $\beta_1 \in [0, 1)$ and
  second-moment parameter $\beta_2 \in [0, 1)$, with denominator factor $\sqrt{1-\beta_2}$: for
  every step $t \ge 1$,
  $$\sum_{i \in [d]} \mathbb{E}\left[\nabla_i F(x_{t-1}) u_{t,i}\right] \ge
    \frac{1}{2} \sum_{i \in [d]} \sum_{k=0}^{t-1} \beta_1^k
      \mathbb{E}\left[\frac{\nabla_i F(x_{t-k-1})^2}{\sqrt{\epsilon +
        \tilde{v}_{t,k+1,i}^{(sum)}}}\right]
    - \frac{\alpha^2 L^2 \sqrt{1-\beta_1}}{4 R \sqrt{1-\beta_2}}
      \sum_{l=1}^{t-1} \mathbb{E}\left[\|u_{t-l}\|^2\right] \sum_{k=l}^{t-1} \beta_1^k \sqrt{k}
    - \frac{3 R}{\sqrt{1-\beta_2}\sqrt{1-\beta_1}}
      \sum_{k=0}^{t-1} \sqrt{k+1} \beta_1^k \mathbb{E}\left[\|U_{t-k}\|^2\right].$$ -/
theorem lemma3_approx_descent_repaired {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε β₁ β₂ R L : ℝ} (α : ℝ)
    (hL : TauCeti.HasLipschitzGrad L F gradF)
    (hε : 0 < ε) (hR : 0 < R)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hgradf_unbiased : ∀ x i, ∫ ω, gradf ω x i ∂μ = gradF x i)
    (hgradf_bound : ∀ ω x i, |gradf ω x i| ≤ R)
    {t : ℕ} (ht : 1 ≤ t) (ξ₀ : ℕ → Ξ) :
    (1 / 2) * ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦
          (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 /
            Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i)) ξ₀ -
      (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
        ∑ l ∈ Finset.Icc 1 (t - 1),
          avgradMomExpect μ t (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) ξ₀ *
            (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) -
      (3 * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
        ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
          avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ ≤
    ∑ i : Fin d, avgradMomExpect μ t (fun ξ ↦
      gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
        avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ξ₀ := by
  let TermA_fn : (ℕ → Ξ) → ℝ := fun ξ ↦
    ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
      (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i *
        (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)))
  let TermB_neg_fn : (ℕ → Ξ) → ℝ := fun ξ ↦
    ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
      ((gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i -
        gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i) *
        (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)))
  let LHS_fn : (ℕ → Ξ) → ℝ := fun ξ ↦
    ∑ i : Fin d, gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
      avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i
  have hdecomp : ∀ ξ, TermA_fn ξ - TermB_neg_fn ξ = LHS_fn ξ := fun ξ ↦ by
    dsimp [TermA_fn, TermB_neg_fn, LHS_fn]
    simp_rw [avgradMomSmallU_apply, avgradMomM_def]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [emaSum_eq_sum_range, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hgv_bm : ∀ k i, IsBddMeas (fun ξ ↦
      avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
        Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)) := fun k i ↦ by
    refine (isBddMeas_avgradMomGrad x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound
      (t - k) i).div_of_ge_pos ?_ (Real.sqrt_pos.mpr hε) fun ξ ↦
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (avgradMomVSum_nonneg hβ₂₀ t ξ i))
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add
      ((isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t).2.2.2 i).measurable)
  have hTermA_item_bm : ∀ i (k : ℕ), IsBddMeas (fun ξ ↦
      gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i *
        (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
          Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) := fun i k ↦
    (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound (t - 1 - k) i).mul
      (hgv_bm k i)
  have hTermA_bm : IsBddMeas TermA_fn :=
    IsBddMeas.sum Finset.univ fun i _ ↦
      IsBddMeas.sum (Finset.range t) fun k _ ↦ (hTermA_item_bm i k).const_mul (β₁ ^ k)
  have hTermB_neg_bm : IsBddMeas TermB_neg_fn :=
    IsBddMeas.sum Finset.univ fun i _ ↦
      IsBddMeas.sum (Finset.range t) fun k _ ↦
        (((isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound
            (t - 1 - k) i).sub
          (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound
            (t - 1) i)).mul (hgv_bm k i)).const_mul (β₁ ^ k)
  have hLHS_exp : avgradMomExpect μ t LHS_fn ξ₀ =
      ∑ i : Fin d, avgradMomExpect μ t (fun ξ ↦
        gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i *
          avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) ξ₀ := by
    dsimp [LHS_fn]
    rw [avgradMomExpect_def, condExpAfter_sum 0 t Finset.univ fun i _ ↦
      (isBddMeas_gradF_avgradMomX x₀ α β₁ hL hε hβ₂₀ hgradf_meas hgradf_bound (t - 1) i).mul
        (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound t i)]
    exact Finset.sum_congr rfl fun i _ ↦ (avgradMomExpect_def _ _ _ _).symm
  have hexp_decomp : avgradMomExpect μ t TermA_fn ξ₀ - avgradMomExpect μ t TermB_neg_fn ξ₀ =
      avgradMomExpect μ t LHS_fn ξ₀ := by
    have hfun : LHS_fn = fun ξ ↦ TermA_fn ξ - TermB_neg_fn ξ := by ext ξ; exact (hdecomp ξ).symm
    rw [avgradMomExpect_def, avgradMomExpect_def, avgradMomExpect_def, hfun,
      condExpAfter_sub_fn 0 t hTermA_bm hTermB_neg_bm]
  have hTermA_exp : avgradMomExpect μ t TermA_fn ξ₀ =
      ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦
          gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i *
            (avgradMomGrad x₀ α ε β₁ β₂ gradf (t - k) ξ i /
              Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))) ξ₀ := by
    dsimp [TermA_fn]
    rw [avgradMomExpect_def, condExpAfter_sum 0 t Finset.univ fun i _ ↦
      IsBddMeas.sum (Finset.range t) fun k _ ↦ (hTermA_item_bm i k).const_mul (β₁ ^ k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condExpAfter_sum 0 t (Finset.range t) fun k _ ↦ (hTermA_item_bm i k).const_mul (β₁ ^ k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [condExpAfter_const_mul]; rfl
  have hU_norm_bm : ∀ m,
      IsBddMeas (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) := fun m ↦ by
    have : (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin d, (avgradMomBigU x₀ α ε β₁ β₂ gradf m ξ i) ^ 2 := by
      ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_avgradMomBigU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound m i).sq
  have hu_norm_bm : ∀ m,
      IsBddMeas (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) := fun m ↦ by
    have : (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin d, (avgradMomSmallU x₀ α ε β₁ β₂ gradf m ξ i) ^ 2 := by
      ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this]; exact IsBddMeas.sum Finset.univ fun i _ ↦
      (isBddMeas_avgradMomSmallU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound m i).sq
  have hU_exp_sum : ∀ k,
      ∑ i : Fin d, avgradMomExpect μ t
        (fun ξ ↦ (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2) ξ₀ =
      avgradMomExpect μ t
        (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ := fun k ↦ by
    have : (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) =
        fun ξ ↦ ∑ i : Fin d, (avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ i) ^ 2 := by
      ext ξ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [this, avgradMomExpect_def, condExpAfter_sum 0 t Finset.univ fun i _ ↦
      (isBddMeas_avgradMomBigU_apply x₀ α β₁ hε hβ₂₀ hgradf_meas hgradf_bound (t - k) i).sq]; rfl
  have hA_bound :
      (1 / 2) * ∑ i : Fin d, ∑ k ∈ Finset.range t, β₁ ^ k *
          avgradMomExpect μ t (fun ξ ↦
            (gradF (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1 - k) ξ) i) ^ 2 /
              Real.sqrt (ε + avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t (k + 1) ξ i)) ξ₀ -
        (2 * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
            avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ ≤
      avgradMomExpect μ t TermA_fn ξ₀ := by
    rw [hTermA_exp]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun k (hk : k ∈ Finset.range t) ↦
        mul_le_mul_of_nonneg_left
          (lemma3_termA_single_ge μ x₀ (α := α) hL hε hR hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁
            hgradf_meas hgradf_unbiased hgradf_bound (Finset.mem_range.mp hk) i ξ₀)
          (pow_nonneg hβ₁₀ k)
    refine le_trans ?_ hsum
    simp_rw [← hU_exp_sum, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm (s := Finset.range t), ← Finset.sum_sub_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hB_bound :
      avgradMomExpect μ t TermB_neg_fn ξ₀ ≤
        (α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))) *
          ∑ l ∈ Finset.Icc 1 (t - 1),
            avgradMomExpect μ t (fun ξ ↦ ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2) ξ₀ *
              (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) +
        (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
          ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
            avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ := by
    let B_rhs1 : (ℕ → Ξ) → ℝ := fun ξ ↦
      ∑ l ∈ Finset.Icc 1 (t - 1),
        (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) *
          ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2
    let B_rhs2 : (ℕ → Ξ) → ℝ := fun ξ ↦
      ∑ k ∈ Finset.range t, (Real.sqrt ((k : ℝ) + 1) * β₁ ^ k) *
        ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2
    have hB1_bm : IsBddMeas B_rhs1 :=
      IsBddMeas.sum (Finset.Icc 1 (t - 1)) fun l _ ↦ (hu_norm_bm (t - l)).const_mul _
    have hB2_bm : IsBddMeas B_rhs2 :=
      IsBddMeas.sum (Finset.range t) fun k _ ↦ (hU_norm_bm (t - k)).const_mul _
    let c1 : ℝ := α ^ 2 * L ^ 2 * Real.sqrt (1 - β₁) / (4 * R * Real.sqrt (1 - β₂))
    let c2 : ℝ := R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))
    have hpt : ∀ ξ, TermB_neg_fn ξ ≤ c1 * B_rhs1 ξ + c2 * B_rhs2 ξ := fun ξ ↦ by
      have h1 := lemma3_termB_pointwise_le x₀ (α := α) gradf hL hε hR hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ ht ξ
      have heq1 : ∑ l ∈ Finset.Icc 1 (t - 1),
          ‖avgradMomSmallU x₀ α ε β₁ β₂ gradf (t - l) ξ‖ ^ 2 *
            (∑ k ∈ Finset.Icc l (t - 1), β₁ ^ k * Real.sqrt (k : ℝ)) = B_rhs1 ξ :=
        Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [heq1] at h1
      exact h1
    have hmono := condExpAfter_mono (μ := μ) 0 t hTermB_neg_bm
      ((hB1_bm.const_mul c1).add (hB2_bm.const_mul c2)) hpt ξ₀
    rw [condExpAfter_add_fn 0 t (hB1_bm.const_mul c1) (hB2_bm.const_mul c2),
      condExpAfter_const_mul, condExpAfter_const_mul] at hmono
    dsimp only [B_rhs1, B_rhs2] at hmono
    rw [condExpAfter_sum 0 t (Finset.Icc 1 (t - 1)) (fun l _ ↦ (hu_norm_bm (t - l)).const_mul _),
      condExpAfter_sum 0 t (Finset.range t) (fun k _ ↦ (hU_norm_bm (t - k)).const_mul _)] at hmono
    refine hmono.trans (le_of_eq ?_)
    dsimp [c1, c2]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [condExpAfter_const_mul]; exact mul_comm _ _
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [condExpAfter_const_mul]; rfl
  linarith [show (3 * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
      ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ =
    (2 * R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
      ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ +
    (R / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁))) *
      ∑ k ∈ Finset.range t, Real.sqrt ((k : ℝ) + 1) * β₁ ^ k *
        avgradMomExpect μ t (fun ξ ↦ ‖avgradMomBigU x₀ α ε β₁ β₂ gradf (t - k) ξ‖ ^ 2) ξ₀ by ring]


end Papers.arxiv_2401_08893
