module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic
public import Papers.arxiv_2411_19499.ConformalFactorODE
public import Papers.arxiv_2411_19499.MovingFrameCongruence
public import Papers.arxiv_2411_19499.TimelikeAssociate
public import Papers.arxiv_2411_19499.TimelikeExamples
public import Papers.arxiv_2411_19499.TwistTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Classification of Timelike Intrinsic Rotational ZMC Surfaces (`δ = -1, ε = 1`)

Section 3.2.2 of Seher Kaya & Rafael López, *On intrinsic rotational surfaces in the
Lorentz-Minkowski space* (`arXiv:2411.19499v1`, lines 828–913): moving frame and base curves
(witnessing lines 841/843 dropped `e^{Bu}`), Theorem 3.9 (`thm39Case1`–`3`, both `C > 0` branches),
Remark 3.10 (`remark310_secondTimelikeEnneper`, line 908 erratum + line 910 polynomial form),
omitted `C = 0` (`timelikeNegZeroBranchModel`) and `C < 0` (`timelikeNegTrigBranchModel`) models,
complete classification (`thm39_timelike_neg_classification`,
`thm39_timelike_neg_classification_from_tmain`), and `thm39_omitted_branches_counterexample`.
-/

public section
open Matrix PseudoEuclidean
open Real (exp cosh sinh cos sin pi)
open scoped ContDiff Real Topology
namespace Papers.arxiv_2411_19499
private lemma hd_exp_mul (c u : ℝ) : HasDerivAt (fun t ↦ exp (c * t)) (c * exp (c * u)) u := by
  simpa [mul_comm] using ((hasDerivAt_id' u).const_mul c).exp
private lemma exp_two_sq (B u : ℝ) : exp (2 * B * u) = exp (B * u) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring
private lemma exp_add_sub (c u v : ℝ) : exp (c * (u + v)) = exp (c * u) * exp (c * v) ∧
    exp (c * (u - v)) = exp (c * u) * exp (-(c * v)) :=
  ⟨by rw [← Real.exp_add]; congr 1; ring, by rw [← Real.exp_add]; congr 1; ring⟩
private lemma exp_mul_pm (c u v : ℝ) : exp (c * (u + v)) * exp (c * (u - v)) = exp (c * u) ^ 2 := by
  rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
private lemma cd_exp_mul {n : WithTop ℕ∞} (c : ℝ) : ContDiff ℝ n (fun t : ℝ ↦ exp (c * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
private lemma cd_exp0 {n : WithTop ℕ∞} (c : ℝ) : ContDiff ℝ n (fun p : Fin 2 → ℝ ↦ exp (c * p 0)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fin2_proj 0))
private lemma cd_cosh1 {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (fun p : Fin 2 → ℝ ↦ cosh (c * p 1)) := by
  have h1 := contDiff_const (c := c) |>.mul (contDiff_fin2_proj (n := n) 1)
  rw [show (fun p : Fin 2 → ℝ ↦ cosh (c * p 1)) = fun p ↦ (exp (c * p 1) + exp (-(c * p 1))) / 2
    from funext fun _ ↦ Real.cosh_eq _]
  exact ((Real.contDiff_exp.comp h1).add (Real.contDiff_exp.comp h1.neg)).div_const 2
private lemma cd_sinh1 {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (fun p : Fin 2 → ℝ ↦ sinh (c * p 1)) := by
  have h1 := contDiff_const (c := c) |>.mul (contDiff_fin2_proj (n := n) 1)
  rw [show (fun p : Fin 2 → ℝ ↦ sinh (c * p 1)) = fun p ↦ (exp (c * p 1) - exp (-(c * p 1))) / 2
    from funext fun _ ↦ Real.sinh_eq _]
  exact ((Real.contDiff_exp.comp h1).sub (Real.contDiff_exp.comp h1.neg)).div_const 2
private lemma lorentzInner_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    lorentzInner ![a₀, a₁, a₂] ![b₀, b₁, b₂] = a₀ * b₀ + a₁ * b₁ - a₂ * b₂ := by
  rw [lorentzInner_apply]; simp
private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ} (h₀ : HasDerivAt f₀ d₀ x)
    (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t]) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]; intro k; fin_cases k; exacts [h₀, h₁, h₂]
private lemma hasDerivAt_fin3 {f : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ} {x : ℝ}
    (h₀ : HasDerivAt (fun t ↦ f t 0) (d 0) x) (h₁ : HasDerivAt (fun t ↦ f t 1) (d 1) x)
    (h₂ : HasDerivAt (fun t ↦ f t 2) (d 2) x) : HasDerivAt f d x := by
  rw [hasDerivAt_pi]; intro k; fin_cases k; exacts [h₀, h₁, h₂]
private lemma contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun x ↦ ![f₀ x, f₁ x, f₂ x]) := by
  rw [contDiff_pi]; intro k; fin_cases k; exacts [h₀, h₁, h₂]
private lemma contDiffOn_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {s : Set E} {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiffOn ℝ n f₀ s) (h₁ : ContDiffOn ℝ n f₁ s)
    (h₂ : ContDiffOn ℝ n f₂ s) : ContDiffOn ℝ n (fun x ↦ ![f₀ x, f₁ x, f₂ x]) s := by
  rw [contDiffOn_pi]; intro k; fin_cases k; exacts [h₀, h₁, h₂]
/-! ### 1. Moving Frame and Base Curves (Section 3.2.2) -/
section TimelikeNegMovingFrame
/-- First moving frame vector `E₁(u)` (timelike) of Section 3.2.2 (line 850). -/
noncomputable def timelikeNegFrameE1 (A B u : ℝ) : Fin 3 → ℝ :=
  ![2 * A * exp (B * u) / (1 - A ^ 2 * exp (2 * B * u)), 0,
    (-1 - A ^ 2 * exp (2 * B * u)) / (1 - A ^ 2 * exp (2 * B * u))]
/-- Definitional unfolding of `timelikeNegFrameE1`. -/
theorem timelikeNegFrameE1_def (A B u : ℝ) : timelikeNegFrameE1 A B u =
    ![2 * A * exp (B * u) / (1 - A ^ 2 * exp (2 * B * u)), 0,
      (-1 - A ^ 2 * exp (2 * B * u)) / (1 - A ^ 2 * exp (2 * B * u))] := by
  unfold timelikeNegFrameE1; rfl
/-- Constant spacelike second moving frame vector `E₂ = (0, 1, 0)` (line 851). -/
def timelikeNegFrameE2 : Fin 3 → ℝ := ![0, 1, 0]
/-- Definitional unfolding of `timelikeNegFrameE2`. -/
theorem timelikeNegFrameE2_def : timelikeNegFrameE2 = ![0, 1, 0] := by
  unfold timelikeNegFrameE2; rfl
/-- Third moving frame vector `E₃(u)` (spacelike) of Section 3.2.2 (line 852). -/
noncomputable def timelikeNegFrameE3 (A B u : ℝ) : Fin 3 → ℝ :=
  ![(1 + A ^ 2 * exp (2 * B * u)) / (1 - A ^ 2 * exp (2 * B * u)), 0,
    -(2 * A * exp (B * u)) / (1 - A ^ 2 * exp (2 * B * u))]
/-- Definitional unfolding of `timelikeNegFrameE3`. -/
theorem timelikeNegFrameE3_def (A B u : ℝ) : timelikeNegFrameE3 A B u =
    ![(1 + A ^ 2 * exp (2 * B * u)) / (1 - A ^ 2 * exp (2 * B * u)), 0,
      -(2 * A * exp (B * u)) / (1 - A ^ 2 * exp (2 * B * u))] := by unfold timelikeNegFrameE3; rfl
/-- Frame rotation speed `h(u) = e^{2au} / ρ(u) = 2 A B e^{Bu} / (1 - A² e^{2Bu})`. -/
noncomputable def timelikeNegFrameH (A B u : ℝ) : ℝ :=
  2 * A * B * exp (B * u) / (1 - A ^ 2 * exp (2 * B * u))
/-- Definitional unfolding of `timelikeNegFrameH`. -/
theorem timelikeNegFrameH_def (A B u : ℝ) : timelikeNegFrameH A B u =
    2 * A * B * exp (B * u) / (1 - A ^ 2 * exp (2 * B * u)) := by unfold timelikeNegFrameH; rfl
/-- The moving frame `{E₁, E₂, E₃}` of lines 850–852 is Lorentz-orthonormal with causal signature
`(-1, 1, 1)` and satisfies `E₁ ×_L E₂ = E₃` whenever `1 - A² e^{2Bu} ≠ 0`. -/
theorem timelikeNegFrame_orthonormal {A B u : ℝ} (hden : 1 - A ^ 2 * exp (2 * B * u) ≠ 0) :
    lorentzInner (timelikeNegFrameE1 A B u) (timelikeNegFrameE1 A B u) = -1 ∧
      lorentzInner timelikeNegFrameE2 timelikeNegFrameE2 = 1 ∧
      lorentzInner (timelikeNegFrameE3 A B u) (timelikeNegFrameE3 A B u) = 1 ∧
      lorentzInner (timelikeNegFrameE1 A B u) timelikeNegFrameE2 = 0 ∧
      lorentzInner (timelikeNegFrameE1 A B u) (timelikeNegFrameE3 A B u) = 0 ∧
      lorentzInner timelikeNegFrameE2 (timelikeNegFrameE3 A B u) = 0 ∧
      lorentzCross (timelikeNegFrameE1 A B u) timelikeNegFrameE2 = timelikeNegFrameE3 A B u := by
  simp only [timelikeNegFrameE1_def, timelikeNegFrameE2_def, timelikeNegFrameE3_def,
    lorentzInner_vec3]
  refine ⟨by field_simp [hden]; rw [exp_two_sq B u]; ring, by norm_num,
    by field_simp [hden]; rw [exp_two_sq B u]; ring, by ring, by field_simp [hden]; ring, by ring,
    ?_⟩
  ext k; rw [lorentzCross_eq_vec]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    field_simp [hden] <;> ring
private lemma paperConformalFactor_pos_eq {a A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    paperConformalFactor 1 a A B u =
      exp (2 * a * u) * (1 - A ^ 2 * exp (2 * B * u)) / (2 * A * B * exp (B * u)) := by
  rw [paperConformalFactor_def, show exp (-B * u) = (exp (B * u))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring, exp_two_sq B u]
  field_simp [hA, hB, (Real.exp_pos (B * u)).ne']; ring
/-- Identification `e^{2au} / ρ(u) = 2 A B e^{Bu} / (1 - A² e^{2Bu})` for `ε = 1`. -/
theorem timelikeNegFrameH_eq_div_rho {a A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : 1 - A ^ 2 * exp (2 * B * u) ≠ 0) :
    exp (2 * a * u) / paperConformalFactor 1 a A B u = timelikeNegFrameH A B u := by
  rw [paperConformalFactor_pos_eq hA hB u, timelikeNegFrameH_def]
  have h2AB : 2 * A * B * exp (B * u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hB) (Real.exp_pos _).ne'
  rw [div_eq_iff (div_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hden) h2AB), div_mul_div_comm,
    mul_comm (2 * A * B * exp (B * u)), mul_div_mul_right _ _ h2AB, mul_div_cancel_right₀ _ hden]
/-- Witness that lines 841/843 of the paper dropped the factor `e^{Bu}` in `ρ λ₁`. -/
theorem timelikeNegFrameH_ne_printed :
    timelikeNegFrameH 1 1 1 ≠ 2 * 1 * 1 / (1 - 1 ^ 2 * exp (2 * 1 * 1)) := by
  rw [timelikeNegFrameH_def]
  have h1lt : (1 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hden : 1 - 1 ^ 2 * exp (2 * 1 * 1) ≠ 0 := by
    have : exp (2 * 1 * 1) = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  intro h; have hmul := (div_left_inj₀ hden).mp h; norm_num at hmul
/-- Moving-frame differential system of Section 3.2.2: `E₁' = h E₃`, `E₂' = 0`, `E₃' = h E₁`. -/
theorem timelikeNegFrame_ode {A B u : ℝ} (hden : 1 - A ^ 2 * exp (2 * B * u) ≠ 0) :
    HasDerivAt (timelikeNegFrameE1 A B) (timelikeNegFrameH A B u • timelikeNegFrameE3 A B u) u ∧
      HasDerivAt (fun _ : ℝ ↦ timelikeNegFrameE2) 0 u ∧
      HasDerivAt (timelikeNegFrameE3 A B)
        (timelikeNegFrameH A B u • timelikeNegFrameE1 A B u) u := by
  have hd_den : HasDerivAt (fun t ↦ 1 - A ^ 2 * exp (2 * B * t))
      (-(2 * A ^ 2 * B * exp (2 * B * u))) u := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hd_exp_mul (2 * B) u).const_mul (A ^ 2)).const_sub 1
  have hd_s : HasDerivAt (fun t ↦ 2 * A * exp (B * t) / (1 - A ^ 2 * exp (2 * B * t)))
      (timelikeNegFrameH A B u *
        ((1 + A ^ 2 * exp (2 * B * u)) / (1 - A ^ 2 * exp (2 * B * u)))) u :=
    (((hd_exp_mul B u).const_mul (2 * A)).div hd_den hden).congr_deriv
      (by rw [timelikeNegFrameH_def]; field_simp [hden]; ring)
  have hd_c : HasDerivAt (fun t ↦ (1 + A ^ 2 * exp (2 * B * t)) / (1 - A ^ 2 * exp (2 * B * t)))
      (timelikeNegFrameH A B u * (2 * A * exp (B * u) / (1 - A ^ 2 * exp (2 * B * u)))) u :=
    ((((hd_exp_mul (2 * B) u).const_mul (A ^ 2)).const_add 1).div hd_den hden).congr_deriv
      (by rw [timelikeNegFrameH_def]; field_simp [hden]; rw [exp_two_sq]; ring)
  refine ⟨?_, hasDerivAt_const u timelikeNegFrameE2, ?_⟩ <;>
    simp only [funext (timelikeNegFrameE1_def A B), funext (timelikeNegFrameE3_def A B),
      Matrix.smul_vec3, smul_eq_mul, mul_zero]
  · exact hasDerivAt_vec3 hd_s (hasDerivAt_const u 0)
      ((hd_c.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.neg_apply]; ring)).congr_deriv (by ring))
  · exact hasDerivAt_vec3 hd_c (hasDerivAt_const u 0)
      ((hd_s.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.neg_apply]; ring)).congr_deriv (by ring))
/-- Base curve `c(u) = X(u, 0)` of Section 3.2.2 in the generic case `B ≠ ±2a` (line 856). -/
noncomputable def timelikeNegBaseCurveGen (A B a u : ℝ) : Fin 3 → ℝ :=
  ![exp (2 * a * u) / (2 * a * B), 0,
    -(A * exp ((2 * a + B) * u)) / (2 * B * (2 * a + B)) -
      exp ((2 * a - B) * u) / (2 * A * B * (2 * a - B))]
/-- Definitional unfolding of `timelikeNegBaseCurveGen`. -/
theorem timelikeNegBaseCurveGen_def (A B a u : ℝ) : timelikeNegBaseCurveGen A B a u =
    ![exp (2 * a * u) / (2 * a * B), 0,
      -(A * exp ((2 * a + B) * u)) / (2 * B * (2 * a + B)) -
        exp ((2 * a - B) * u) / (2 * A * B * (2 * a - B))] := by unfold timelikeNegBaseCurveGen; rfl
/-- Base curve `c(u) = X(u, 0)` of Section 3.2.2 in the resonant case `B = 2a` (line 857). -/
noncomputable def timelikeNegBaseCurvePos (A a u : ℝ) : Fin 3 → ℝ :=
  ![exp (2 * a * u) / (4 * a ^ 2), 0, -(A * exp (4 * a * u)) / (16 * a ^ 2) - u / (4 * A * a)]
/-- Definitional unfolding of `timelikeNegBaseCurvePos`. -/
theorem timelikeNegBaseCurvePos_def (A a u : ℝ) : timelikeNegBaseCurvePos A a u =
    ![exp (2 * a * u) / (4 * a ^ 2), 0, -(A * exp (4 * a * u)) / (16 * a ^ 2) - u / (4 * A * a)] :=
  by unfold timelikeNegBaseCurvePos; rfl
/-- Base curve `c(u) = X(u, 0)` of Section 3.2.2 in the resonant case `B = -2a` (line 858). -/
noncomputable def timelikeNegBaseCurveNeg (A a u : ℝ) : Fin 3 → ℝ :=
  ![-(exp (2 * a * u) / (4 * a ^ 2)), 0, exp (4 * a * u) / (16 * a ^ 2 * A) + A * u / (4 * a)]
/-- Definitional unfolding of `timelikeNegBaseCurveNeg`. -/
theorem timelikeNegBaseCurveNeg_def (A a u : ℝ) : timelikeNegBaseCurveNeg A a u =
    ![-(exp (2 * a * u) / (4 * a ^ 2)), 0, exp (4 * a * u) / (16 * a ^ 2 * A) + A * u / (4 * a)] :=
  by unfold timelikeNegBaseCurveNeg; rfl
private lemma rho_smul_timelikeNegFrameE1 {a A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : 1 - A ^ 2 * exp (2 * B * u) ≠ 0) :
    paperConformalFactor 1 a A B u • timelikeNegFrameE1 A B u =
      ![exp (2 * a * u) / B, 0,
        -(A * exp ((2 * a + B) * u)) / (2 * B) - exp ((2 * a - B) * u) / (2 * A * B)] := by
  have heB : exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
  ext k; rw [Pi.smul_apply, smul_eq_mul, paperConformalFactor_pos_eq hA hB u]
  rw [timelikeNegFrameE1_def]; fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp [hA, hB, heB, hden]
    exact div_self (by rwa [show 2 * u * B = 2 * B * u by ring])
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show exp ((2 * a + B) * u) = exp (2 * a * u) * exp (B * u) by
        rw [← Real.exp_add]; congr 1; ring,
      show exp ((2 * a - B) * u) = exp (2 * a * u) * (exp (B * u))⁻¹ by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring, exp_two_sq B u]
    have hden' : 1 - A ^ 2 * exp (u * B) ^ 2 ≠ 0 := by
      rw [show u * B = B * u by ring, ← exp_two_sq B u]; exact hden
    field_simp [hA, hB, heB, hden']; ring
/-- Base-curve derivative `c'(u) = ρ(u) E₁(u)` in all three regimes of Section 3.2.2. -/
theorem timelikeNegBaseCurve_deriv {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (u : ℝ) :
    (∀ {B : ℝ}, B ≠ 0 → B ≠ 2 * a → B ≠ -2 * a → 1 - A ^ 2 * exp (2 * B * u) ≠ 0 →
      HasDerivAt (timelikeNegBaseCurveGen A B a)
        (paperConformalFactor 1 a A B u • timelikeNegFrameE1 A B u) u) ∧
    (1 - A ^ 2 * exp (2 * (2 * a) * u) ≠ 0 →
      HasDerivAt (timelikeNegBaseCurvePos A a)
        (paperConformalFactor 1 a A (2 * a) u • timelikeNegFrameE1 A (2 * a) u) u) ∧
    (1 - A ^ 2 * exp (2 * (-2 * a) * u) ≠ 0 →
      HasDerivAt (timelikeNegBaseCurveNeg A a)
        (paperConformalFactor 1 a A (-2 * a) u • timelikeNegFrameE1 A (-2 * a) u) u) := by
  refine ⟨fun {B} hB hBpos hBneg hden ↦ ?_, fun hden ↦ ?_, fun hden ↦ ?_⟩
  · have hp : 2 * a + B ≠ 0 := fun h ↦ hBneg (by linarith)
    have hm : 2 * a - B ≠ 0 := fun h ↦ hBpos (by linarith)
    rw [rho_smul_timelikeNegFrameE1 hA hB hden, funext (timelikeNegBaseCurveGen_def A B a)]
    exact hasDerivAt_vec3
      (((hd_exp_mul (2 * a) u).div_const _).congr_deriv (by field_simp [ha, hB]))
      (hasDerivAt_const u 0) ((((((hd_exp_mul (2 * a + B) u).const_mul A).neg).div_const _).sub
        ((hd_exp_mul (2 * a - B) u).div_const _)).congr_deriv (by field_simp [hA, hB, hp, hm]))
  · rw [rho_smul_timelikeNegFrameE1 hA (mul_ne_zero two_ne_zero ha) hden,
      funext (timelikeNegBaseCurvePos_def A a)]
    exact hasDerivAt_vec3
      (((hd_exp_mul (2 * a) u).div_const _).congr_deriv (by field_simp [ha]; ring))
      (hasDerivAt_const u 0) ((((((hd_exp_mul (4 * a) u).const_mul A).neg).div_const _).sub
        ((hasDerivAt_id u).div_const _)).congr_deriv (by
          rw [show (2 * a + 2 * a) * u = 4 * a * u by ring, show (2 * a - 2 * a) * u = 0 by ring,
            Real.exp_zero]; field_simp [hA, ha]; ring))
  · rw [rho_smul_timelikeNegFrameE1 hA (mul_ne_zero (by norm_num) ha) hden,
      funext (timelikeNegBaseCurveNeg_def A a)]
    exact hasDerivAt_vec3
      ((((hd_exp_mul (2 * a) u).div_const _).neg).congr_deriv (by field_simp [ha]; ring))
      (hasDerivAt_const u 0) ((((hd_exp_mul (4 * a) u).div_const _).add
        (((hasDerivAt_id u).const_mul A).div_const _)).congr_deriv (by
          rw [show (2 * a + -2 * a) * u = 0 by ring, show (2 * a - -2 * a) * u = 4 * a * u by ring,
            Real.exp_zero]; field_simp [hA, ha]; ring))
end TimelikeNegMovingFrame

/-! ### 2. Theorem 3.9: Explicit `C > 0` Parametrizations & Remark 3.10 -/
section Theorem39Models
/-- Theorem 3.9 Case 1 (`B ≠ ±2a`, lines 868–872). -/
noncomputable def thm39Case1 (A B a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![exp (2 * a * p 0) * cosh (2 * a * p 1) / (2 * a * B),
    -(exp ((2 * a - B) * p 0) *
        (A ^ 2 * (2 * a - B) * exp (2 * B * p 0) * sinh ((2 * a + B) * p 1) -
          (2 * a + B) * sinh ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2))),
    -(exp ((2 * a - B) * p 0) * ((2 * a + B) * cosh ((2 * a - B) * p 1) +
        A ^ 2 * (2 * a - B) * exp (2 * B * p 0) * cosh ((2 * a + B) * p 1)) /
      (2 * A * B * (4 * a ^ 2 - B ^ 2)))]
/-- Definitional unfolding of `thm39Case1`. -/
theorem thm39Case1_def (A B a : ℝ) (p : Fin 2 → ℝ) : thm39Case1 A B a p =
    ![exp (2 * a * p 0) * cosh (2 * a * p 1) / (2 * a * B),
      -(exp ((2 * a - B) * p 0) *
          (A ^ 2 * (2 * a - B) * exp (2 * B * p 0) * sinh ((2 * a + B) * p 1) -
            (2 * a + B) * sinh ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2))),
      -(exp ((2 * a - B) * p 0) * ((2 * a + B) * cosh ((2 * a - B) * p 1) +
          A ^ 2 * (2 * a - B) * exp (2 * B * p 0) * cosh ((2 * a + B) * p 1)) /
        (2 * A * B * (4 * a ^ 2 - B ^ 2)))] := by unfold thm39Case1; rfl
/-- Theorem 3.9 Case 2 (`B = 2a`, lines 878–881). -/
noncomputable def thm39Case2 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![exp (2 * a * p 0) * cosh (2 * a * p 1) / (4 * a ^ 2),
    (4 * a * p 1 - A ^ 2 * exp (4 * a * p 0) * sinh (4 * a * p 1)) / (16 * a ^ 2 * A),
    -((A ^ 2 * exp (4 * a * p 0) * cosh (4 * a * p 1) + 4 * a * p 0) / (16 * a ^ 2 * A))]
/-- Definitional unfolding of `thm39Case2`. -/
theorem thm39Case2_def (A a : ℝ) (p : Fin 2 → ℝ) : thm39Case2 A a p =
    ![exp (2 * a * p 0) * cosh (2 * a * p 1) / (4 * a ^ 2),
      (4 * a * p 1 - A ^ 2 * exp (4 * a * p 0) * sinh (4 * a * p 1)) / (16 * a ^ 2 * A),
      -((A ^ 2 * exp (4 * a * p 0) * cosh (4 * a * p 1) + 4 * a * p 0) / (16 * a ^ 2 * A))] := by
  unfold thm39Case2; rfl
/-- Theorem 3.9 Case 3 (`B = -2a`, lines 888–890). -/
noncomputable def thm39Case3 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(exp (2 * a * p 0) * cosh (2 * a * p 1) / (4 * a ^ 2)),
    (4 * a * A ^ 2 * p 1 - exp (4 * a * p 0) * sinh (4 * a * p 1)) / (16 * a ^ 2 * A),
    (4 * a * A ^ 2 * p 0 + exp (4 * a * p 0) * cosh (4 * a * p 1)) / (16 * a ^ 2 * A)]
/-- Definitional unfolding of `thm39Case3`. -/
theorem thm39Case3_def (A a : ℝ) (p : Fin 2 → ℝ) : thm39Case3 A a p =
    ![-(exp (2 * a * p 0) * cosh (2 * a * p 1) / (4 * a ^ 2)),
      (4 * a * A ^ 2 * p 1 - exp (4 * a * p 0) * sinh (4 * a * p 1)) / (16 * a ^ 2 * A),
      (4 * a * A ^ 2 * p 0 + exp (4 * a * p 0) * cosh (4 * a * p 1)) / (16 * a ^ 2 * A)] := by
  unfold thm39Case3; rfl

private lemma dalembert_deriv {γ₁ γ₂ γ₁' γ₂' : ℝ → Fin 3 → ℝ} (c : ℝ)
    (h1 : ∀ t, HasDerivAt γ₁ (γ₁' t) t) (h2 : ∀ t, HasDerivAt γ₂ (γ₂' t) t) (p : Fin 2 → ℝ) :
    coordPartial 0 (fun q : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • (γ₁ (q 0 + q 1) + c • γ₂ (q 0 - q 1))) p =
      (1 / 2 : ℝ) • (γ₁' (p 0 + p 1) + c • γ₂' (p 0 - p 1)) ∧
    coordPartial 1 (fun q : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • (γ₁ (q 0 + q 1) + c • γ₂ (q 0 - q 1))) p =
      (1 / 2 : ℝ) • (γ₁' (p 0 + p 1) + (-c) • γ₂' (p 0 - p 1)) := by
  rw [show p = uvVec (p 0) (p 1) by ext i; fin_cases i <;> rfl]
  refine ⟨hasDerivAt_uvVec_zero_coordPartial (hasDerivAt_pi.mpr fun k ↦
      (((((hasDerivAt_pi.mp (h1 _) k).comp (p 0) ((hasDerivAt_id' (p 0)).add_const (p 1))).add
        (((hasDerivAt_pi.mp (h2 _) k).comp (p 0) ((hasDerivAt_id' (p 0)).sub_const (p 1))).const_mul
          c)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)),
    hasDerivAt_uvVec_one_coordPartial (hasDerivAt_pi.mpr fun k ↦
      (((((hasDerivAt_pi.mp (h1 _) k).comp (p 1) ((hasDerivAt_id' (p 1)).const_add (p 0))).add
        (((hasDerivAt_pi.mp (h2 _) k).comp (p 1) ((hasDerivAt_id' (p 1)).const_sub (p 0))).const_mul
          c)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp))⟩
private lemma dalembert_firstFundForm {γ₁ γ₂ γ₁' γ₂' : ℝ → Fin 3 → ℝ} {ρ : ℝ → ℝ}
    (hγ₁' : ∀ t, HasDerivAt γ₁ (γ₁' t) t) (hγ₂' : ∀ t, HasDerivAt γ₂ (γ₂' t) t)
    (hnull1 : ∀ t, lorentzInner (γ₁' t) (γ₁' t) = 0)
    (hnull2 : ∀ t, lorentzInner (γ₂' t) (γ₂' t) = 0)
    {p : Fin 2 → ℝ} (hcross : lorentzInner (γ₁' (p 0 + p 1)) (γ₂' (p 0 - p 1)) = -2 * ρ (p 0) ^ 2) :
    firstFundForm minkowski3Sign (fun q ↦ (1 / 2 : ℝ) • (γ₁ (q 0 + q 1) + γ₂ (q 0 - q 1))) p =
      ρ (p 0) ^ 2 • Matrix.diagonal ![-1, 1] := by
  obtain ⟨hcp0, hcp1⟩ := dalembert_deriv 1 hγ₁' hγ₂' p; simp only [one_smul, neg_smul] at hcp0 hcp1
  have hcr' : lorentzInner (γ₂' (p 0 - p 1)) (γ₁' (p 0 + p 1)) = -2 * ρ (p 0) ^ 2 := by
    rw [lorentzInner_comm, hcross]
  ext i j; rw [firstFundForm_apply, ← lorentzInner_def, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hcp0, hcp1,
    lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_add_left, lorentzInner_neg_left,
    lorentzInner_add_right, lorentzInner_neg_right, hnull1, hnull2, hcross, hcr',
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
private lemma dalembert_hasTwistOn_neg {γ γ' γ'' : ℝ → ℝ → Fin 3 → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {a : ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hγ_cd : ∀ ε₁, ContDiff ℝ 3 (γ ε₁)) (hγ' : ∀ ε₁ t, HasDerivAt (γ ε₁) (γ' ε₁ t) t)
    (hγ'' : ∀ ε₁ t, HasDerivAt (γ' ε₁) (γ'' ε₁ t) t) (hρ_cd : ContDiffOn ℝ 2 ρ I)
    (hρ_pos : ∀ u ∈ I, 0 < ρ u) (hN_cd : ContDiffOn ℝ 2 N (rectDomain I J))
    (hnull : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ t, lorentzInner (γ' ε₁ t) (γ' ε₁ t) = 0)
    (hcross : ∀ u ∈ I, ∀ v ∈ J, lorentzInner (γ' 1 (u + v)) (γ' (-1) (u - v)) = -2 * ρ u ^ 2)
    (hN_unit : ∀ u ∈ I, ∀ v ∈ J, lorentzInner (N (uvVec u v)) (N (uvVec u v)) = 1)
    (hN_orth : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u ∈ I, ∀ v,
      lorentzInner (γ' ε₁ (u + ε₁ * v)) (N (uvVec u v)) = 0)
    (hII : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u ∈ I, ∀ v,
      lorentzInner (γ'' ε₁ (u + ε₁ * v)) (N (uvVec u v)) = -exp (2 * a * (u + ε₁ * v))) :
    let X : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1))
    HasTwistOn X N I J ρ (-1) 1 (fun v ↦ a * v)
      (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0 := by
  intro X
  have hcp0 : coordPartial 0 X =
      fun p ↦ (1 / 2 : ℝ) • (γ' 1 (p 0 + p 1) + (1 : ℝ) • γ' (-1) (p 0 - p 1)) :=
    funext fun p ↦ by simpa [X] using (dalembert_deriv 1 (hγ' 1) (hγ' (-1)) p).1
  have hcp1 : coordPartial 1 X =
      fun p ↦ (1 / 2 : ℝ) • (γ' 1 (p 0 + p 1) + (-1 : ℝ) • γ' (-1) (p 0 - p 1)) :=
    funext fun p ↦ by simpa [X] using (dalembert_deriv 1 (hγ' 1) (hγ' (-1)) p).2
  have hrot : IsIntrinsicRotationalOn X I J ρ (-1) 1 :=
    ⟨hI, hJ, ((contDiff_const (c := (1 / 2 : ℝ))).smul
      (((hγ_cd 1).comp ((contDiff_fin2_proj 0).add (contDiff_fin2_proj 1))).add
        ((hγ_cd (-1)).comp ((contDiff_fin2_proj 0).sub (contDiff_fin2_proj 1))))).contDiffOn,
      hρ_cd, hρ_pos, by norm_num, by norm_num, by norm_num,
      fun p hp ↦ dalembert_firstFundForm (hγ' 1) (hγ' (-1)) (hnull 1 (by norm_num))
        (hnull (-1) (by norm_num)) (hcross (p 0) hp.1 (p 1) hp.2)⟩
  have huv : ∀ p : Fin 2 → ℝ, p = uvVec (p 0) (p 1) := fun p ↦ by ext i; fin_cases i <;> rfl
  have htw : HasTwistOn X N I J ρ (-1) 1 (fun v ↦ a * v)
      (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) := by
    refine ⟨hrot, fun p hp ↦ ?_, hN_cd, contDiff_const.mul contDiff_id, fun p hp ↦ ?_⟩
    · have ho1 : lorentzInner (γ' 1 (p 0 + p 1)) (N p) = 0 :=
        huv p ▸ (by simpa using hN_orth 1 (by norm_num) (p 0) hp.1 (p 1))
      have ho2 : lorentzInner (γ' (-1) (p 0 - p 1)) (N p) = 0 :=
        huv p ▸ (by simpa [sub_eq_add_neg] using hN_orth (-1) (by norm_num) (p 0) hp.1 (p 1))
      refine ⟨by rw [← lorentzInner_def, huv p, hN_unit (p 0) hp.1 (p 1) hp.2]; norm_num,
        fun i ↦ ?_⟩
      rw [← lorentzInner_def]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hcp0, hcp1,
        lorentzInner_smul_left, lorentzInner_add_left, ho1, ho2] <;> ring
    · have h1 : lorentzInner (γ'' 1 (p 0 + p 1)) (N p) = -exp (2 * a * (p 0 + p 1)) :=
        huv p ▸ (by simpa using hII 1 (by norm_num) (p 0) hp.1 (p 1))
      have h2 : lorentzInner (γ'' (-1) (p 0 - p 1)) (N p) = -exp (2 * a * (p 0 - p 1)) :=
        huv p ▸ (by simpa [sub_eq_add_neg] using hII (-1) (by norm_num) (p 0) hp.1 (p 1))
      have hsp0 := dalembert_deriv 1 (hγ'' 1) (hγ'' (-1)) p
      have hsp1 := dalembert_deriv (-1) (hγ'' 1) (hγ'' (-1)) p
      have hch2 : cosh (a * p 1) ^ 2 + sinh (a * p 1) ^ 2 = cosh (2 * a * p 1) := by
        rw [show 2 * a * p 1 = a * p 1 + a * p 1 by ring, Real.cosh_add]; ring
      have hII_mat : secondFundForm minkowski3Sign X N p =
          Matrix.of ![![-(exp (2 * a * p 0) * cosh (2 * a * p 1)),
              -(exp (2 * a * p 0) * sinh (2 * a * p 1))],
            ![-(exp (2 * a * p 0) * sinh (2 * a * p 1)),
              -(exp (2 * a * p 0) * cosh (2 * a * p 1))]] := by
        ext i j; rw [secondFundForm_apply, ← lorentzInner_def, secondPartial_def]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hcp0, hcp1, hsp0.1,
          hsp0.2, hsp1.1, hsp1.2, lorentzInner_smul_left, lorentzInner_add_left, h1, h2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cosh_eq, Real.sinh_eq,
          (exp_add_sub (2 * a) (p 0) (p 1)).1, (exp_add_sub (2 * a) (p 0) (p 1)).2] <;> ring
      rw [shapeOp_def, hrot.firstFundForm_inv hp, hII_mat,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)), hypRotMatrix_conj_diag]
      ext i j; rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, show 2 * (a * p 1) = 2 * a * p 1 by ring,
        ← hch2] <;> ring
  exact ⟨htw, fun p hp ↦ by rw [htw.meanCurv_eq hp]; ring⟩
private noncomputable def thm39CposNormal (A B : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let d := 1 - A ^ 2 * exp (2 * B * p 0)
  ![-(1 + A ^ 2 * exp (2 * B * p 0)) / d, 2 * A * exp (B * p 0) * sinh (B * p 1) / d,
    2 * A * exp (B * p 0) * cosh (B * p 1) / d]
private noncomputable def thm39CposGamma' (A B a ε₁ t : ℝ) : Fin 3 → ℝ :=
  (exp (2 * a * t) / (2 * A * B)) •
    ![2 * A, ε₁ * (exp (-B * t) - A ^ 2 * exp (B * t)), -(exp (-B * t) + A ^ 2 * exp (B * t))]
private lemma thm39_cpos_dalembert {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {γ : ℝ → ℝ → Fin 3 → ℝ}
    {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hXeq : ∀ p, X p = (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)))
    (hγ_cd : ∀ ε₁, ContDiff ℝ 3 (γ ε₁))
    (hγ' : ∀ ε₁ t, HasDerivAt (γ ε₁) (thm39CposGamma' A B a ε₁ t) t) :
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign X p =
      paperConformalFactor 1 a A B (p 0) ^ 2 • Matrix.diagonal ![-1, 1]) ∧
    ∀ {I J : Set ℝ} {s : ℝ}, s ^ 2 = 1 → IsOpenInterval I → IsOpenInterval J →
      (∀ u ∈ I, 0 < s * paperConformalFactor 1 a A B u) →
      let ρ : ℝ → ℝ := fun u ↦ s * paperConformalFactor 1 a A B u
      HasTwistOn X (thm39CposNormal A B) I J ρ (-1) 1 (fun v ↦ a * v)
        (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X (thm39CposNormal A B) p = 0 := by
  let γ'' : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦ (2 * a) • thm39CposGamma' A B a ε₁ t +
    (exp (2 * a * t) / (2 * A)) •
      ![0, ε₁ * (-exp (-B * t) - A ^ 2 * exp (B * t)), exp (-B * t) - A ^ 2 * exp (B * t)]
  have hγ'' : ∀ ε₁ t, HasDerivAt (thm39CposGamma' A B a ε₁) (γ'' ε₁ t) t := fun ε₁ t ↦
    hasDerivAt_fin3 ((((hd_exp_mul (2 * a) t).div_const _).mul_const (2 * A)).congr_deriv
        (by dsimp [γ'', thm39CposGamma']; ring))
      ((((hd_exp_mul (2 * a) t).div_const _).mul
        (((hd_exp_mul (-B) t).sub ((hd_exp_mul B t).const_mul (A ^ 2))).const_mul ε₁)).congr_deriv
        (by dsimp [γ'', thm39CposGamma']; field_simp [hA, hB]))
      ((((hd_exp_mul (2 * a) t).div_const _).mul
        (((hd_exp_mul (-B) t).add ((hd_exp_mul B t).const_mul (A ^ 2))).neg)).congr_deriv
        (by dsimp [γ'', thm39CposGamma']; field_simp [hA, hB]; ring))
  have heB_mul : ∀ t : ℝ, exp (-B * t) * exp (B * t) = 1 := fun t ↦ by
    rw [← Real.exp_add, show -B * t + B * t = 0 by ring, Real.exp_zero]
  have hnull : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ t,
      lorentzInner (thm39CposGamma' A B a ε₁ t) (thm39CposGamma' A B a ε₁ t) = 0 := fun ε₁ hε t ↦ by
    dsimp only [thm39CposGamma']; rw [lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_vec3]
    linear_combination (exp (2 * a * t) / (2 * A * B)) ^ 2 *
      ((exp (-B * t) - A ^ 2 * exp (B * t)) ^ 2 * hε - 4 * A ^ 2 * heB_mul t)
  have hcr : ∀ u v, lorentzInner (thm39CposGamma' A B a 1 (u + v))
      (thm39CposGamma' A B a (-1) (u - v)) = -2 * paperConformalFactor 1 a A B u ^ 2 := fun u v ↦ by
    dsimp only [thm39CposGamma']; rw [lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_vec3, paperConformalFactor_def]
    rw [show 2 * A * (2 * A) + 1 * (exp (-B * (u + v)) - A ^ 2 * exp (B * (u + v))) *
            (-1 * (exp (-B * (u - v)) - A ^ 2 * exp (B * (u - v)))) -
          -(exp (-B * (u + v)) + A ^ 2 * exp (B * (u + v))) *
            -(exp (-B * (u - v)) + A ^ 2 * exp (B * (u - v))) =
          -2 * (exp (-B * u) - A ^ 2 * exp (B * u)) ^ 2 by
        linear_combination -2 * exp_mul_pm (-B) u v - 2 * A ^ 4 * exp_mul_pm B u v -
          4 * A ^ 2 * heB_mul u,
      show exp (2 * a * (u + v)) / (2 * A * B) * (exp (2 * a * (u - v)) / (2 * A * B) *
            (-2 * (exp (-B * u) - A ^ 2 * exp (B * u)) ^ 2)) =
          exp (2 * a * (u + v)) * exp (2 * a * (u - v)) *
            (-2 * (exp (-B * u) - A ^ 2 * exp (B * u)) ^ 2) / (2 * A * B) ^ 2 by ring,
      exp_mul_pm (2 * a) u v]; field_simp [hA, hB]; ring
  refine ⟨fun p ↦ ?_, fun {I J s} hs hI hJ hρ_pos ↦ ?_⟩
  · rw [funext hXeq]
    exact dalembert_firstFundForm (hγ' 1) (hγ' (-1)) (hnull 1 (by norm_num))
      (hnull (-1) (by norm_num)) (hcr (p 0) (p 1))
  · intro ρ
    have hden : ∀ u ∈ I, 1 - A ^ 2 * exp (2 * B * u) ≠ 0 := fun u hu h0 ↦ by
      have h1 := hρ_pos u hu; rw [paperConformalFactor_pos_eq hA hB u, h0] at h1; simp at h1
    have hN_cd : ContDiffOn ℝ 2 (thm39CposNormal A B) (rectDomain I J) := by
      have hd : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ 1 - A ^ 2 * exp (2 * B * p 0))
          (rectDomain I J) := contDiffOn_const.sub (contDiffOn_const.mul (cd_exp0 _).contDiffOn)
      exact contDiffOn_vec3
        (((contDiffOn_const.add (contDiffOn_const.mul (cd_exp0 _).contDiffOn)).neg).div hd
          fun p hp ↦ hden (p 0) hp.1)
        (((contDiffOn_const.mul (cd_exp0 B).contDiffOn).mul (cd_sinh1 B).contDiffOn).div hd
          fun p hp ↦ hden (p 0) hp.1)
        (((contDiffOn_const.mul (cd_exp0 B).contDiffOn).mul (cd_cosh1 B).contDiffOn).div hd
          fun p hp ↦ hden (p 0) hp.1)
    have hpm : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u v : ℝ,
        exp (B * u) * exp (-B * (u + ε₁ * v)) * (cosh (B * v) + ε₁ * sinh (B * v)) = 1 ∧
        exp (B * u) * exp (B * (u + ε₁ * v)) * (cosh (B * v) - ε₁ * sinh (B * v)) =
          exp (2 * B * u) := fun ε₁ hε u v ↦ by
      have hcs : cosh (B * v) + ε₁ * sinh (B * v) = exp (ε₁ * (B * v)) ∧
          cosh (B * v) - ε₁ * sinh (B * v) = exp (-(ε₁ * (B * v))) := by
        rcases sq_eq_one_iff.mp hε with rfl | rfl <;> rw [Real.cosh_eq, Real.sinh_eq] <;>
          exact ⟨by simp only [one_mul, neg_mul]; ring, by simp only [one_mul, neg_mul]; ring⟩
      rw [hcs.1, hcs.2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact ⟨by rw [show B * u + -B * (u + ε₁ * v) + ε₁ * (B * v) = 0 by ring, Real.exp_zero],
        by congr 1; ring⟩
    have horth : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u ∈ I, ∀ v,
        lorentzInner (thm39CposGamma' A B a ε₁ (u + ε₁ * v))
          (thm39CposNormal A B (uvVec u v)) = 0 := fun ε₁ hε u hu v ↦ by
        obtain ⟨hp, hm⟩ := hpm ε₁ hε u v
        dsimp only [thm39CposGamma', thm39CposNormal]; rw [lorentzInner_smul_left, uvVec_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
        rw [mul_eq_zero]; right; rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div,
          ← sub_div, div_eq_zero_iff]; left; linear_combination 2 * A * hp + 2 * A ^ 3 * hm
    have hmain := dalembert_hasTwistOn_neg (ρ := ρ) (a := a) hI hJ hγ_cd hγ' hγ''
      ((contDiff_const.mul (contDiff_paperConformalFactor 1 a A B)).of_le (by simp)).contDiffOn
      hρ_pos hN_cd hnull (fun u _ v _ ↦ by rw [hcr u v]; dsimp only [ρ]; rw [mul_pow, hs, one_mul])
      (fun u hu v _ ↦ by
        rw [thm39CposNormal, uvVec_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          lorentzInner_vec3, ← sq, div_pow, ← add_div, ← sub_div]
        rw [show (-(1 + A ^ 2 * exp (2 * B * u))) ^ 2 + (2 * A * exp (B * u) * sinh (B * v)) ^ 2 -
            (2 * A * exp (B * u) * cosh (B * v)) ^ 2 = (1 - A ^ 2 * exp (2 * B * u)) ^ 2 by
          rw [exp_two_sq B u]
          linear_combination -4 * A ^ 2 * exp (B * u) ^ 2 * Real.cosh_sq_sub_sinh_sq (B * v),
          div_self (pow_ne_zero 2 (hden u hu))])
      horth (fun ε₁ hε u hu v ↦ by
        obtain ⟨hp, hm⟩ := hpm ε₁ hε u v
        dsimp only [γ'']; rw [lorentzInner_add_left, lorentzInner_smul_left, horth ε₁ hε u hu v,
          mul_zero, zero_add, lorentzInner_smul_left, thm39CposNormal, uvVec_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3, zero_mul, zero_add]
        rw [mul_div_assoc', mul_div_assoc', ← sub_div,
          show ε₁ * (-exp (-B * (u + ε₁ * v)) - A ^ 2 * exp (B * (u + ε₁ * v))) *
              (2 * A * exp (B * u) * sinh (B * v)) -
              (exp (-B * (u + ε₁ * v)) - A ^ 2 * exp (B * (u + ε₁ * v))) *
                (2 * A * exp (B * u) * cosh (B * v)) = -(2 * A) * (1 - A ^ 2 * exp (2 * B * u)) by
            linear_combination -2 * A * hp + 2 * A ^ 3 * hm,
          mul_div_cancel_right₀ _ (hden u hu)]; field_simp [hA])
    rwa [(funext hXeq).symm] at hmain
private lemma paperConformalFactor_sq_gen {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    paperConformalFactor 1 a A B u ^ 2 =
      exp ((4 * a - 2 * B) * u) * (A ^ 2 * exp (2 * B * u) - 1) ^ 2 / (4 * A ^ 2 * B ^ 2) := by
  rw [paperConformalFactor_pos_eq hA hB u,
    show exp ((4 * a - 2 * B) * u) = exp (2 * a * u) ^ 2 * (exp (B * u) ^ 2)⁻¹ by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
  field_simp [hA, hB, (Real.exp_pos (B * u)).ne']; ring
private lemma paperConformalFactor_sq_pos {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (u : ℝ) :
    paperConformalFactor 1 a A (2 * a) u ^ 2 =
      (A ^ 2 * exp (4 * a * u) - 1) ^ 2 / (16 * a ^ 2 * A ^ 2) := by
  rw [paperConformalFactor_sq_gen hA (mul_ne_zero two_ne_zero ha) u,
    show (4 * a - 2 * (2 * a)) * u = 0 by ring, Real.exp_zero, show 2 * (2 * a) * u = 4 * a * u by
      ring]; ring
private lemma paperConformalFactor_sq_neg {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (u : ℝ) :
    paperConformalFactor 1 a A (-2 * a) u ^ 2 =
      (A ^ 2 - exp (4 * a * u)) ^ 2 / (16 * a ^ 2 * A ^ 2) := by
  rw [paperConformalFactor_sq_gen hA (mul_ne_zero (by norm_num) ha) u,
    show (4 * a - 2 * (-2 * a)) * u = 2 * (4 * a) * u by ring,
    show 2 * (-2 * a) * u = -(4 * a * u) by ring, Real.exp_neg, exp_two_sq (4 * a) u]
  field_simp [(Real.exp_pos (4 * a * u)).ne']; ring
/-- Theorem 3.9 Case 1 (`B ≠ ±2a`): base curve match, global first fundamental form (line 874),
`HasTwistOn`, and zero mean curvature on both `C > 0` branches (`s = ±1`). -/
theorem thm39Case1_properties {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0)
    (hBpos : B ≠ 2 * a) (hBneg : B ≠ -2 * a) :
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
      let d := 1 - A ^ 2 * exp (2 * B * p 0)
      ![-(1 + A ^ 2 * exp (2 * B * p 0)) / d, 2 * A * exp (B * p 0) * sinh (B * p 1) / d,
        2 * A * exp (B * p 0) * cosh (B * p 1) / d]
    (∀ u : ℝ, thm39Case1 A B a (uvVec u 0) = timelikeNegBaseCurveGen A B a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm39Case1 A B a) p =
      (exp ((4 * a - 2 * B) * p 0) * (A ^ 2 * exp (2 * B * p 0) - 1) ^ 2 / (4 * A ^ 2 * B ^ 2)) •
        Matrix.diagonal ![-1, 1]) ∧
    ∀ {I J : Set ℝ} {s : ℝ}, s ^ 2 = 1 → IsOpenInterval I → IsOpenInterval J →
      (∀ u ∈ I, 0 < s * paperConformalFactor 1 a A B u) →
      let ρ : ℝ → ℝ := fun u ↦ s * paperConformalFactor 1 a A B u
      HasTwistOn (thm39Case1 A B a) N I J ρ (-1) 1 (fun v ↦ a * v)
        (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm39Case1 A B a) N p = 0 := by
  have h2aB : 2 * a + B ≠ 0 := fun h ↦ hBneg (by linarith)
  have h2amB : 2 * a - B ≠ 0 := fun h ↦ hBpos (by linarith)
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    ![exp (2 * a * t) / (2 * a * B),
      ε₁ * (exp ((2 * a - B) * t) / (2 * A * B * (2 * a - B)) -
        A ^ 2 * exp ((2 * a + B) * t) / (2 * A * B * (2 * a + B))),
      -(exp ((2 * a - B) * t) / (2 * A * B * (2 * a - B)) +
        A ^ 2 * exp ((2 * a + B) * t) / (2 * A * B * (2 * a + B)))]
  have hXeq : ∀ p, thm39Case1 A B a p = (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)) := by
    intro p; ext k; rw [thm39Case1_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h2B : exp ((2 * a - B) * p 0) * exp (2 * B * p 0) = exp ((2 * a + B) * p 0) := by
      rw [← Real.exp_add]; congr 1; ring
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, γ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.cosh_eq,
        Real.sinh_eq, (exp_add_sub _ (p 0) (p 1)).1, (exp_add_sub _ (p 0) (p 1)).2,
        show 4 * a ^ 2 - B ^ 2 = (2 * a - B) * (2 * a + B) by ring, ← h2B] <;>
      field_simp [hA, hB, ha, h2aB, h2amB] <;> ring
  obtain ⟨hff, htw⟩ := thm39_cpos_dalembert (A := A) (B := B) (a := a) hA hB hXeq
    (fun _ ↦ contDiff_vec3 ((cd_exp_mul _).div_const _) (contDiff_const.mul
      (((cd_exp_mul _).div_const _).sub ((contDiff_const.mul (cd_exp_mul _)).div_const _)))
      ((((cd_exp_mul _).div_const _).add ((contDiff_const.mul (cd_exp_mul _)).div_const _)).neg))
    (fun ε₁ t ↦ by
      have haB : exp ((2 * a + B) * t) = exp (2 * a * t) * exp (B * t) ∧
          exp ((2 * a - B) * t) = exp (2 * a * t) * exp (-B * t) :=
        ⟨by rw [← Real.exp_add]; congr 1; ring, by rw [← Real.exp_add]; congr 1; ring⟩
      exact hasDerivAt_fin3 (((hd_exp_mul (2 * a) t).div_const _).congr_deriv
          (by dsimp [thm39CposGamma']; field_simp [hA, hB, ha]))
        (((((hd_exp_mul (2 * a - B) t).div_const _).sub
          (((hd_exp_mul (2 * a + B) t).const_mul (A ^ 2)).div_const _)).const_mul ε₁).congr_deriv
          (by dsimp [thm39CposGamma']; rw [haB.1, haB.2]; field_simp [hA, hB, h2aB, h2amB]))
        (((((hd_exp_mul (2 * a - B) t).div_const _).add
          (((hd_exp_mul (2 * a + B) t).const_mul (A ^ 2)).div_const _)).neg).congr_deriv
          (by dsimp [thm39CposGamma']; rw [haB.1, haB.2]; field_simp [hA, hB, h2aB, h2amB])))
  refine ⟨fun u ↦ ?_, fun p ↦ by rw [hff p, paperConformalFactor_sq_gen hA hB (p 0)], htw⟩
  ext k; rw [hXeq, timelikeNegBaseCurveGen_def, uvVec_def]; fin_cases k <;> simp only [γ,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_zero, sub_zero] <;> field_simp [hA, hB, h2aB, h2amB] <;> ring
/-- Theorem 3.9 Case 2 (`B = 2a`): base curve match, global first fundamental form (line 883),
`HasTwistOn`, and zero mean curvature on both `C > 0` branches (`s = ±1`). -/
theorem thm39Case2_properties {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) :
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
      let d := 1 - A ^ 2 * exp (2 * (2 * a) * p 0)
      ![-(1 + A ^ 2 * exp (2 * (2 * a) * p 0)) / d,
        2 * A * exp (2 * a * p 0) * sinh (2 * a * p 1) / d,
        2 * A * exp (2 * a * p 0) * cosh (2 * a * p 1) / d]
    (∀ u : ℝ, thm39Case2 A a (uvVec u 0) = timelikeNegBaseCurvePos A a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm39Case2 A a) p =
      ((A ^ 2 * exp (4 * a * p 0) - 1) ^ 2 / (16 * a ^ 2 * A ^ 2)) • Matrix.diagonal ![-1, 1]) ∧
    ∀ {I J : Set ℝ} {s : ℝ}, s ^ 2 = 1 → IsOpenInterval I → IsOpenInterval J →
      (∀ u ∈ I, 0 < s * paperConformalFactor 1 a A (2 * a) u) →
      let ρ : ℝ → ℝ := fun u ↦ s * paperConformalFactor 1 a A (2 * a) u
      HasTwistOn (thm39Case2 A a) N I J ρ (-1) 1 (fun v ↦ a * v)
        (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm39Case2 A a) N p = 0 := by
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    ![exp (2 * a * t) / (4 * a ^ 2), ε₁ * (4 * a * t - A ^ 2 * exp (4 * a * t)) / (16 * a ^ 2 * A),
      -((A ^ 2 * exp (4 * a * t) + 4 * a * t) / (16 * a ^ 2 * A))]
  have hXeq : ∀ p, thm39Case2 A a p = (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)) := by
    intro p; ext k; rw [thm39Case2_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, γ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.cosh_eq,
        Real.sinh_eq, (exp_add_sub _ (p 0) (p 1)).1, (exp_add_sub _ (p 0) (p 1)).2] <;>
      field_simp [hA, ha] <;> ring
  obtain ⟨hff, htw⟩ := thm39_cpos_dalembert (A := A) (B := 2 * a) (a := a) hA
    (mul_ne_zero two_ne_zero ha) hXeq (fun _ ↦ contDiff_vec3 ((cd_exp_mul _).div_const _)
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
        (contDiff_const.mul (cd_exp_mul _)))).div_const _)
      ((((contDiff_const.mul (cd_exp_mul _)).add
        (contDiff_const.mul contDiff_id)).div_const _).neg))
    (fun ε₁ t ↦ by
      have h4 : exp (4 * a * t) = exp (2 * a * t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h0 : exp (-(2 * a) * t) = (exp (2 * a * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      have he : exp (2 * a * t) ≠ 0 := (Real.exp_pos _).ne'
      exact hasDerivAt_fin3 (((hd_exp_mul (2 * a) t).div_const _).congr_deriv
          (by dsimp [thm39CposGamma']; field_simp [hA, ha]; ring))
        ((((((hasDerivAt_id' t).const_mul (4 * a)).sub
          ((hd_exp_mul (4 * a) t).const_mul (A ^ 2))).const_mul ε₁).div_const _).congr_deriv
          (by dsimp [thm39CposGamma']; rw [h4, h0]; field_simp [hA, ha, he]; ring))
        ((((((hd_exp_mul (4 * a) t).const_mul (A ^ 2)).add
          ((hasDerivAt_id' t).const_mul (4 * a))).div_const _).neg).congr_deriv
          (by dsimp [thm39CposGamma']; rw [h4, h0]; field_simp [hA, ha, he]; ring)))
  refine ⟨fun u ↦ ?_, fun p ↦ by rw [hff p, paperConformalFactor_sq_pos hA ha (p 0)], htw⟩
  ext k; rw [hXeq, timelikeNegBaseCurvePos_def, uvVec_def]; fin_cases k <;> simp only [γ,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_zero, sub_zero] <;> field_simp [hA, ha] <;> ring

/-- Theorem 3.9 Case 3 (`B = -2a`): base curve match, global first fundamental form (line 892),
`HasTwistOn`, and zero mean curvature on both `C > 0` branches (`s = ±1`). -/
theorem thm39Case3_properties {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) :
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
      let d := 1 - A ^ 2 * exp (2 * (-2 * a) * p 0)
      ![-(1 + A ^ 2 * exp (2 * (-2 * a) * p 0)) / d,
        2 * A * exp (-2 * a * p 0) * sinh (-2 * a * p 1) / d,
        2 * A * exp (-2 * a * p 0) * cosh (-2 * a * p 1) / d]
    (∀ u : ℝ, thm39Case3 A a (uvVec u 0) = timelikeNegBaseCurveNeg A a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm39Case3 A a) p =
      ((A ^ 2 - exp (4 * a * p 0)) ^ 2 / (16 * a ^ 2 * A ^ 2)) • Matrix.diagonal ![-1, 1]) ∧
    ∀ {I J : Set ℝ} {s : ℝ}, s ^ 2 = 1 → IsOpenInterval I → IsOpenInterval J →
      (∀ u ∈ I, 0 < s * paperConformalFactor 1 a A (-2 * a) u) →
      let ρ : ℝ → ℝ := fun u ↦ s * paperConformalFactor 1 a A (-2 * a) u
      HasTwistOn (thm39Case3 A a) N I J ρ (-1) 1 (fun v ↦ a * v)
        (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm39Case3 A a) N p = 0 := by
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    ![-(exp (2 * a * t) / (4 * a ^ 2)),
      ε₁ * (4 * a * A ^ 2 * t - exp (4 * a * t)) / (16 * a ^ 2 * A),
      (4 * a * A ^ 2 * t + exp (4 * a * t)) / (16 * a ^ 2 * A)]
  have hXeq : ∀ p, thm39Case3 A a p = (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)) := by
    intro p; ext k; rw [thm39Case3_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, γ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.cosh_eq,
        Real.sinh_eq, (exp_add_sub _ (p 0) (p 1)).1, (exp_add_sub _ (p 0) (p 1)).2] <;>
      field_simp [hA, ha] <;> ring
  obtain ⟨hff, htw⟩ := thm39_cpos_dalembert (A := A) (B := -2 * a) (a := a) hA
    (mul_ne_zero (by norm_num) ha) hXeq (fun _ ↦ contDiff_vec3 (((cd_exp_mul _).div_const _).neg)
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub (cd_exp_mul _))).div_const _)
      (((contDiff_const.mul contDiff_id).add (cd_exp_mul _)).div_const _))
    (fun ε₁ t ↦ by
      have h4 : exp (4 * a * t) = exp (2 * a * t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hneg : exp (-2 * a * t) = (exp (2 * a * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      have hpos : exp (-(-2 * a) * t) = exp (2 * a * t) := by congr 1; ring
      have he : exp (2 * a * t) ≠ 0 := (Real.exp_pos _).ne'
      exact hasDerivAt_fin3 ((((hd_exp_mul (2 * a) t).div_const _).neg).congr_deriv
          (by dsimp [thm39CposGamma']; field_simp [hA, ha]; ring))
        ((((((hasDerivAt_id' t).const_mul (4 * a * A ^ 2)).sub (hd_exp_mul (4 * a) t)).const_mul
          ε₁).div_const _).congr_deriv
          (by dsimp [thm39CposGamma']; rw [h4, hneg, hpos]; field_simp [hA, ha, he]; ring))
        (((((hasDerivAt_id' t).const_mul (4 * a * A ^ 2)).add (hd_exp_mul (4 * a) t)).div_const
          _).congr_deriv
          (by dsimp [thm39CposGamma']; rw [h4, hneg, hpos]; field_simp [hA, ha, he]; ring)))
  refine ⟨fun u ↦ ?_, fun p ↦ by rw [hff p, paperConformalFactor_sq_neg hA ha (p 0)], htw⟩
  ext k; rw [hXeq, timelikeNegBaseCurveNeg_def, uvVec_def]; fin_cases k <;> simp only [γ,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_zero, sub_zero] <;> field_simp [hA, ha] <;> ring
/-- Remark 3.10 (`\label{ent2}`, second timelike Enneper surface): matches
`secondTimelikeEnneperFormula` (lines 901–905), verifies its first fundamental form, witnesses the
line 908 squared conformal factor erratum, and establishes the line 910 polynomial form. -/
theorem remark310_secondTimelikeEnneper :
    (∀ u v : ℝ, thm39Case1 1 1 1 (uvVec u v) = secondTimelikeEnneperFormula u v) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm39Case1 1 1 1) p =
      ((1 / 4 : ℝ) * exp (2 * p 0) * (exp (2 * p 0) - 1) ^ 2) • Matrix.diagonal ![-1, 1]) ∧
    firstFundForm minkowski3Sign (thm39Case1 1 1 1) (uvVec 1 0) 0 0 ≠
      -((1 / 16 : ℝ) * exp (4 * 1) * (exp (2 * 1) - 1) ^ 4) ∧
    (∀ u v : ℝ, let U : ℝ := exp u * cosh v; let V : ℝ := exp u * sinh v
      thm39Case1 1 1 1 (uvVec u v) =
        (1 / 2 : ℝ) • ![U ^ 2 + V ^ 2, -(1 / 3 : ℝ) * V * (3 * U ^ 2 + V ^ 2 - 3),
          -(1 / 3 : ℝ) * U * (U ^ 2 + 3 * V ^ 2 + 3)]) := by
  have hprop := thm39Case1_properties (A := 1) (B := 1) (a := 1) one_ne_zero one_ne_zero one_ne_zero
    (by norm_num) (by norm_num)
  have hff : ∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm39Case1 1 1 1) p =
      ((1 / 4 : ℝ) * exp (2 * p 0) * (exp (2 * p 0) - 1) ^ 2) • Matrix.diagonal ![-1, 1] := by
    intro p; rw [hprop.2.1 p]; congr 1
    rw [show (4 * (1 : ℝ) - 2 * 1) * p 0 = 2 * p 0 by ring, show 2 * (1 : ℝ) * p 0 = 2 * p 0 by
      ring]; ring
  have hsimp : ∀ u v : ℝ, thm39Case1 1 1 1 (uvVec u v) = secondTimelikeEnneperFormula u v := by
    intro u v; ext k; rw [thm39Case1_def, secondTimelikeEnneperFormula_def, uvVec_def]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      show (2 * (1 : ℝ) - 1) * u = u by ring, show (2 * (1 : ℝ) - 1) * v = v by ring,
      show 2 * (1 : ℝ) * u = 2 * u by ring, show 2 * (1 : ℝ) * v = 2 * v by ring,
      show (2 * (1 : ℝ) + 1) * v = 3 * v by ring] <;> ring
  refine ⟨hsimp, hff, ?_, fun u v ↦ ?_⟩
  · rw [hff (uvVec 1 0)]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, uvVec_def, mul_neg, mul_one]
    have h1lt : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2gt : (4 : ℝ) < exp 2 := by
      have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [show exp 4 = exp 2 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]; intro h
    have hx : (1 / 4 : ℝ) * exp 2 * (exp 2 - 1) ^ 2 > 1 := by nlinarith
    nlinarith
  · intro U V; rw [hsimp u v]
    have hch2 : cosh (2 * v) = cosh v ^ 2 + sinh v ^ 2 := by rw [two_mul, Real.cosh_add]; ring
    have hsh2 : sinh (2 * v) = 2 * sinh v * cosh v := by rw [two_mul, Real.sinh_add]; ring
    have hsh3 : sinh (3 * v) = sinh v * (3 * cosh v ^ 2 + sinh v ^ 2) := by
      rw [show (3 : ℝ) * v = 2 * v + v by ring, Real.sinh_add, hsh2, hch2]; ring
    have hch3 : cosh (3 * v) = cosh v * (cosh v ^ 2 + 3 * sinh v ^ 2) := by
      rw [show (3 : ℝ) * v = 2 * v + v by ring, Real.cosh_add, hsh2, hch2]; ring
    have he2 : exp (2 * u) = exp u ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    ext k; rw [secondTimelikeEnneperFormula_def, Pi.smul_apply, smul_eq_mul]; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        U, V, hch2, hsh3, hch3, he2] <;> ring
end Theorem39Models
/-! ### 3. Omitted `C = 0` and `C < 0` Timelike `(-1, 1)` ZMC Models -/
section OmittedBranches
/-- Explicit `C = 0` omitted-branch timelike `(-1, 1)` ZMC surface (`ρ(u) = e^{2au} (s u + c₀)`). -/
noncomputable def timelikeNegZeroBranchModel (a s c₀ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    let q := s * t + c₀; let e := exp (2 * a * t)
    let p0 := e / (2 * a); let p1 := (2 * a * q - s) / (4 * a ^ 2) * e
    let p2 := (2 * a ^ 2 * q ^ 2 - 2 * a * s * q + 1) / (4 * a ^ 3) * e
    (s / 2 : ℝ) • ![p0 - p2, ε₁ * (2 * p1), p0 + p2]
  (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1))
/-- Definitional unfolding of `timelikeNegZeroBranchModel`. -/
theorem timelikeNegZeroBranchModel_def (a s c₀ : ℝ) (p : Fin 2 → ℝ) :
    timelikeNegZeroBranchModel a s c₀ p =
      let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
        let q := s * t + c₀; let e := exp (2 * a * t)
        let p0 := e / (2 * a); let p1 := (2 * a * q - s) / (4 * a ^ 2) * e
        let p2 := (2 * a ^ 2 * q ^ 2 - 2 * a * s * q + 1) / (4 * a ^ 3) * e
        (s / 2 : ℝ) • ![p0 - p2, ε₁ * (2 * p1), p0 + p2]
      (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)) := by
  unfold timelikeNegZeroBranchModel; rfl
/-- Explicit smooth spacelike unit normal of `timelikeNegZeroBranchModel` on `{s u + c₀ > 0}`. -/
noncomputable def timelikeNegZeroBranchNormal (s c₀ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r := s * p 0 + c₀
  ![(1 + r ^ 2 - p 1 ^ 2) / (2 * r), s * p 1 / r, (1 - r ^ 2 + p 1 ^ 2) / (2 * r)]
/-- Definitional unfolding of `timelikeNegZeroBranchNormal`. -/
theorem timelikeNegZeroBranchNormal_def (s c₀ : ℝ) (p : Fin 2 → ℝ) :
    timelikeNegZeroBranchNormal s c₀ p = let r := s * p 0 + c₀
      ![(1 + r ^ 2 - p 1 ^ 2) / (2 * r), s * p 1 / r, (1 - r ^ 2 + p 1 ^ 2) / (2 * r)] := by
  unfold timelikeNegZeroBranchNormal; rfl
/-- The `C = 0` model `timelikeNegZeroBranchModel a s c₀` is a timelike `(-1, 1)` intrinsic
rotational ZMC surface with twist `α(v) = a v` and conformal factor `ρ(u) = e^{2au} (s u + c₀)`
on every rectangle `I × J` where `0 < s u + c₀`. -/
theorem timelikeNegZeroBranchModel_hasTwistOn {a s c₀ : ℝ} (ha : a ≠ 0) (hs : s ^ 2 = 1)
    {I J : Set ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hpos : ∀ u ∈ I, 0 < s * u + c₀) :
    let ρ : ℝ → ℝ := fun u ↦ exp (2 * a * u) * (s * u + c₀)
    HasTwistOn (timelikeNegZeroBranchModel a s c₀) (timelikeNegZeroBranchNormal s c₀)
      I J ρ (-1) 1 (fun v ↦ a * v)
      (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (timelikeNegZeroBranchModel a s c₀)
        (timelikeNegZeroBranchNormal s c₀) p = 0 := by
  intro ρ
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    let q := s * t + c₀; let e := exp (2 * a * t)
    (s / 2 : ℝ) • ![e / (2 * a) - (2 * a ^ 2 * q ^ 2 - 2 * a * s * q + 1) / (4 * a ^ 3) * e,
      ε₁ * (2 * ((2 * a * q - s) / (4 * a ^ 2) * e)),
      e / (2 * a) + (2 * a ^ 2 * q ^ 2 - 2 * a * s * q + 1) / (4 * a ^ 3) * e]
  let γ' : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦ (s / 2 * exp (2 * a * t)) •
    ![1 - (s * t + c₀) ^ 2, ε₁ * (2 * (s * t + c₀)), 1 + (s * t + c₀) ^ 2]
  let γ'' : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    (2 * a) • γ' ε₁ t + exp (2 * a * t) • ![-(s * t + c₀), ε₁, s * t + c₀]
  have hd_q : ∀ t : ℝ, HasDerivAt (fun x ↦ s * x + c₀) s t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).const_mul s).add_const c₀
  have hγ_cd : ∀ ε₁, ContDiff ℝ 3 (γ ε₁) := fun ε₁ ↦ by
    have hq : ContDiff ℝ 3 (fun t : ℝ ↦ s * t + c₀) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    have hp0 : ContDiff ℝ 3 (fun t : ℝ ↦ exp (2 * a * t) / (2 * a)) :=
      (cd_exp_mul (2 * a)).div_const _
    have hp1 : ContDiff ℝ 3 (fun t : ℝ ↦
        (2 * a * (s * t + c₀) - s) / (4 * a ^ 2) * exp (2 * a * t)) :=
      ((((contDiff_const.mul hq).sub contDiff_const).div_const _).mul (cd_exp_mul _))
    have hp2 : ContDiff ℝ 3 (fun t : ℝ ↦
        (2 * a ^ 2 * (s * t + c₀) ^ 2 - 2 * a * s * (s * t + c₀) + 1) / (4 * a ^ 3) *
          exp (2 * a * t)) :=
      (((((contDiff_const.mul (hq.pow 2)).sub (contDiff_const.mul hq)).add contDiff_const).div_const
        _).mul (cd_exp_mul _))
    exact (contDiff_const (c := (s / 2 : ℝ))).smul
      (contDiff_vec3 (hp0.sub hp2) (contDiff_const.mul (contDiff_const.mul hp1)) (hp0.add hp2))
  have hγ' : ∀ ε₁ t, HasDerivAt (γ ε₁) (γ' ε₁ t) t := fun ε₁ t ↦ by
    have hd_p0 := ((hd_exp_mul (2 * a) t).div_const (2 * a)).congr_deriv
      (show 2 * a * exp (2 * a * t) / (2 * a) = exp (2 * a * t) by field_simp [ha])
    have hd_p1 := (((((hd_q t).const_mul (2 * a)).sub_const s).div_const (4 * a ^ 2)).mul
      (hd_exp_mul (2 * a) t)).congr_deriv
      (show _ = (s * t + c₀) * exp (2 * a * t) by field_simp [ha]; ring)
    have hsq : HasDerivAt (fun x ↦ (s * x + c₀) ^ 2) (2 * (s * t + c₀) * s) t :=
      (((hd_q t).mul (hd_q t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ sq (s * x + c₀))).congr_deriv (by ring)
    have hd_p2 := (((((hsq.const_mul (2 * a ^ 2)).sub ((hd_q t).const_mul (2 * a * s))).add_const
      1).div_const (4 * a ^ 3)).mul (hd_exp_mul (2 * a) t)).congr_deriv
      (show _ = (s * t + c₀) ^ 2 * exp (2 * a * t) by
        dsimp only [Pi.sub_apply]; field_simp [ha]; linear_combination -2 * hs)
    exact hasDerivAt_fin3 (((hd_p0.sub hd_p2).const_mul (s / 2)).congr_deriv (by dsimp [γ']; ring))
      ((((hd_p1.const_mul 2).const_mul ε₁).const_mul (s / 2)).congr_deriv (by dsimp [γ']; ring))
      (((hd_p0.add hd_p2).const_mul (s / 2)).congr_deriv (by dsimp [γ']; ring))
  have hγ'' : ∀ ε₁ t, HasDerivAt (γ' ε₁) (γ'' ε₁ t) t := fun ε₁ t ↦ hasDerivAt_fin3
    ((((hd_exp_mul (2 * a) t).const_mul (s / 2)).mul (((hd_q t).pow 2).const_sub 1)).congr_deriv
      (by dsimp [γ'', γ']; linear_combination -(s * t + c₀) * exp (2 * a * t) * hs))
    ((((hd_exp_mul (2 * a) t).const_mul (s / 2)).mul (((hd_q t).const_mul 2).const_mul
      ε₁)).congr_deriv (by dsimp [γ'', γ']; linear_combination ε₁ * exp (2 * a * t) * hs))
    ((((hd_exp_mul (2 * a) t).const_mul (s / 2)).mul (((hd_q t).pow 2).const_add 1)).congr_deriv
      (by dsimp [γ'', γ']; linear_combination (s * t + c₀) * exp (2 * a * t) * hs))
  have hN_cd : ContDiffOn ℝ 2 (timelikeNegZeroBranchNormal s c₀) (rectDomain I J) := by
    have hr : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ s * p 0 + c₀) (rectDomain I J) :=
      ((contDiff_const.mul (contDiff_fin2_proj 0)).add contDiff_const).contDiffOn
    have hv := (contDiff_fin2_proj (n := 2) 1).contDiffOn (s := rectDomain I J)
    rw [funext (timelikeNegZeroBranchNormal_def s c₀)]
    exact contDiffOn_vec3 (((contDiffOn_const.add (hr.pow 2)).sub (hv.pow 2)).div
        (contDiffOn_const.mul hr) fun p hp ↦ mul_ne_zero two_ne_zero (hpos (p 0) hp.1).ne')
      ((contDiffOn_const.mul hv).div hr fun p hp ↦ (hpos (p 0) hp.1).ne')
      (((contDiffOn_const.sub (hr.pow 2)).add (hv.pow 2)).div (contDiffOn_const.mul hr)
        fun p hp ↦ mul_ne_zero two_ne_zero (hpos (p 0) hp.1).ne')
  have horth : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u ∈ I, ∀ v,
      lorentzInner (γ' ε₁ (u + ε₁ * v)) (timelikeNegZeroBranchNormal s c₀ (uvVec u v)) = 0 :=
    fun ε₁ hε u hu v ↦ by
      dsimp only [γ']; rw [lorentzInner_smul_left, timelikeNegZeroBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      rw [mul_eq_zero]; right; field_simp [(hpos u hu).ne']
      linear_combination 2 * v ^ 2 * (s ^ 2 * hε + hs)
  have hmain := dalembert_hasTwistOn_neg (ρ := ρ) (a := a) hI hJ hγ_cd hγ' hγ''
    ((cd_exp_mul (2 * a)).mul ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
    (fun u hu ↦ mul_pos (Real.exp_pos _) (hpos u hu)) hN_cd
    (fun ε₁ hε t ↦ by
      dsimp only [γ']; rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_vec3]
      linear_combination (s / 2 * exp (2 * a * t)) ^ 2 * 4 * (s * t + c₀) ^ 2 * hε)
    (fun u _ v _ ↦ by
      dsimp only [γ', ρ]; rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_vec3]
      linear_combination -2 * (s * u + c₀) ^ 2 * exp_mul_pm (2 * a) u v -
        2 * exp (2 * a * (u + v)) * exp (2 * a * (u - v)) * (s * u + c₀) ^ 2 * hs)
    (fun u hu v _ ↦ by
      rw [timelikeNegZeroBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      field_simp [(hpos u hu).ne']; linear_combination 4 * v ^ 2 * hs)
    horth (fun ε₁ hε u hu v ↦ by
      dsimp only [γ'']; rw [lorentzInner_add_left, lorentzInner_smul_left, horth ε₁ hε u hu v,
        mul_zero, zero_add, lorentzInner_smul_left, timelikeNegZeroBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      rw [show -(s * (u + ε₁ * v) + c₀) * ((1 + (s * u + c₀) ^ 2 - v ^ 2) / (2 * (s * u + c₀))) +
          ε₁ * (s * v / (s * u + c₀)) -
          (s * (u + ε₁ * v) + c₀) * ((1 - (s * u + c₀) ^ 2 + v ^ 2) / (2 * (s * u + c₀))) = -1 by
        field_simp [(hpos u hu).ne']; ring]; ring)
  rwa [(funext (timelikeNegZeroBranchModel_def a s c₀)).symm] at hmain
/-- Explicit `C < 0` omitted-branch timelike `(-1, 1)` ZMC surface (`ρ = e^{2au} cos(μu-φ)/μ`). -/
noncomputable def timelikeNegTrigBranchModel (a μ φ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    let D := μ * (4 * a ^ 2 + μ ^ 2); let e := exp (2 * a * t)
    ![-(e * (2 * a * sin (μ * t - φ) - μ * cos (μ * t - φ)) / D),
      -(ε₁ * (e * (2 * a * cos (μ * t - φ) + μ * sin (μ * t - φ)) / D)), -(e / (2 * a * μ))]
  (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1))
/-- Definitional unfolding of `timelikeNegTrigBranchModel`. -/
theorem timelikeNegTrigBranchModel_def (a μ φ : ℝ) (p : Fin 2 → ℝ) :
    timelikeNegTrigBranchModel a μ φ p =
      let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
        let D := μ * (4 * a ^ 2 + μ ^ 2); let e := exp (2 * a * t)
        ![-(e * (2 * a * sin (μ * t - φ) - μ * cos (μ * t - φ)) / D),
          -(ε₁ * (e * (2 * a * cos (μ * t - φ) + μ * sin (μ * t - φ)) / D)), -(e / (2 * a * μ))]
      (1 / 2 : ℝ) • (γ 1 (p 0 + p 1) + γ (-1) (p 0 - p 1)) := by
  unfold timelikeNegTrigBranchModel; rfl
/-- Explicit smooth spacelike unit normal of `timelikeNegTrigBranchModel` on `{cos(μu-φ) > 0}`. -/
noncomputable def timelikeNegTrigBranchNormal (μ φ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let c := cos (μ * p 0 - φ); ![cos (μ * p 1) / c, -(sin (μ * p 1)) / c, sin (μ * p 0 - φ) / c]
/-- Definitional unfolding of `timelikeNegTrigBranchNormal`. -/
theorem timelikeNegTrigBranchNormal_def (μ φ : ℝ) (p : Fin 2 → ℝ) :
    timelikeNegTrigBranchNormal μ φ p = let c := cos (μ * p 0 - φ)
      ![cos (μ * p 1) / c, -(sin (μ * p 1)) / c, sin (μ * p 0 - φ) / c] := by
  unfold timelikeNegTrigBranchNormal; rfl
/-- The `C < 0` model `timelikeNegTrigBranchModel a μ φ` is a timelike `(-1, 1)` intrinsic
rotational ZMC surface with twist `α(v) = a v` and conformal factor `ρ(u) = e^{2au} cos(μu-φ)/μ`
on every rectangle `I × J` where `0 < cos(μ u - φ)`. -/
theorem timelikeNegTrigBranchModel_hasTwistOn {a μ φ : ℝ} (ha : a ≠ 0) (hμ : 0 < μ)
    {I J : Set ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hpos : ∀ u ∈ I, 0 < cos (μ * u - φ)) :
    let ρ : ℝ → ℝ := fun u ↦ exp (2 * a * u) * cos (μ * u - φ) / μ
    HasTwistOn (timelikeNegTrigBranchModel a μ φ) (timelikeNegTrigBranchNormal μ φ)
      I J ρ (-1) 1 (fun v ↦ a * v)
      (fun u ↦ exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (timelikeNegTrigBranchModel a μ φ)
        (timelikeNegTrigBranchNormal μ φ) p = 0 := by
  intro ρ
  let γ : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    let D := μ * (4 * a ^ 2 + μ ^ 2); let e := exp (2 * a * t)
    ![-(e * (2 * a * sin (μ * t - φ) - μ * cos (μ * t - φ)) / D),
      -(ε₁ * (e * (2 * a * cos (μ * t - φ) + μ * sin (μ * t - φ)) / D)), -(e / (2 * a * μ))]
  let γ' : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦
    (exp (2 * a * t) / μ) • ![-sin (μ * t - φ), -(ε₁ * cos (μ * t - φ)), -1]
  let γ'' : ℝ → ℝ → Fin 3 → ℝ := fun ε₁ t ↦ (2 * a) • γ' ε₁ t +
    exp (2 * a * t) • ![-cos (μ * t - φ), ε₁ * sin (μ * t - φ), 0]
  have hD : 4 * a ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have hd_sin : ∀ t : ℝ, HasDerivAt (fun x ↦ sin (μ * x - φ)) (μ * cos (μ * t - φ)) t := fun t ↦
    ((((hasDerivAt_id' t).const_mul μ).sub_const φ).sin).congr_deriv (by ring)
  have hd_cos : ∀ t : ℝ, HasDerivAt (fun x ↦ cos (μ * x - φ)) (-(μ * sin (μ * t - φ))) t :=
    fun t ↦ ((((hasDerivAt_id' t).const_mul μ).sub_const φ).cos).congr_deriv (by ring)
  have hγ_cd : ∀ ε₁, ContDiff ℝ 3 (γ ε₁) := fun ε₁ ↦ by
    have hl : ContDiff ℝ 3 (fun t : ℝ ↦ μ * t - φ) := (contDiff_const.mul contDiff_id).sub
      contDiff_const
    have hs := Real.contDiff_sin.comp hl; have hc := Real.contDiff_cos.comp hl
    exact contDiff_vec3
      (((cd_exp_mul _).mul ((contDiff_const.mul hs).sub (contDiff_const.mul hc))).div_const _).neg
      (contDiff_const.mul (((cd_exp_mul _).mul
        ((contDiff_const.mul hc).add (contDiff_const.mul hs))).div_const _)).neg
      ((cd_exp_mul _).div_const _).neg
  have hγ' : ∀ ε₁ t, HasDerivAt (γ ε₁) (γ' ε₁ t) t := fun ε₁ t ↦ hasDerivAt_fin3
    (((((hd_exp_mul (2 * a) t).mul (((hd_sin t).const_mul (2 * a)).sub
      ((hd_cos t).const_mul μ))).div_const _).neg).congr_deriv
      (by dsimp [γ']; field_simp [hμ.ne', hD]; ring))
    ((((((hd_exp_mul (2 * a) t).mul (((hd_cos t).const_mul (2 * a)).add
      ((hd_sin t).const_mul μ))).div_const _).const_mul ε₁).neg).congr_deriv
      (by dsimp [γ']; field_simp [hμ.ne', hD]; ring))
    ((((hd_exp_mul (2 * a) t).div_const _).neg).congr_deriv
      (by dsimp [γ']; field_simp [ha, hμ.ne']))
  have hγ'' : ∀ ε₁ t, HasDerivAt (γ' ε₁) (γ'' ε₁ t) t := fun ε₁ t ↦ hasDerivAt_fin3
    ((((hd_exp_mul (2 * a) t).div_const μ).mul (hd_sin t).neg).congr_deriv
      (by dsimp [γ'', γ']; field_simp [hμ.ne']))
    ((((hd_exp_mul (2 * a) t).div_const μ).mul ((hd_cos t).const_mul ε₁).neg).congr_deriv
      (by dsimp [γ'', γ']; field_simp [hμ.ne']))
    ((((hd_exp_mul (2 * a) t).div_const μ).mul_const (-1 : ℝ)).congr_deriv
      (by dsimp [γ'', γ']; ring))
  have hN_cd : ContDiffOn ℝ 2 (timelikeNegTrigBranchNormal μ φ) (rectDomain I J) := by
    have hl : ContDiff ℝ 2 (fun p : Fin 2 → ℝ ↦ μ * p 0 - φ) :=
      (contDiff_const.mul (contDiff_fin2_proj 0)).sub contDiff_const
    have hc := (Real.contDiff_cos.comp hl).contDiffOn (s := rectDomain I J)
    rw [funext (timelikeNegTrigBranchNormal_def μ φ)]
    exact contDiffOn_vec3
      ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_fin2_proj 1))).contDiffOn.div hc
        fun p hp ↦ (hpos (p 0) hp.1).ne')
      ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_fin2_proj 1))).contDiffOn.neg.div hc
        fun p hp ↦ (hpos (p 0) hp.1).ne')
      ((Real.contDiff_sin.comp hl).contDiffOn.div hc fun p hp ↦ (hpos (p 0) hp.1).ne')
  have horth : ∀ ε₁, ε₁ ^ 2 = 1 → ∀ u ∈ I, ∀ v,
      lorentzInner (γ' ε₁ (u + ε₁ * v)) (timelikeNegTrigBranchNormal μ φ (uvVec u v)) = 0 :=
    fun ε₁ hε u hu v ↦ by
      dsimp only [γ']; rw [lorentzInner_smul_left, timelikeNegTrigBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      rw [mul_eq_zero]; right; field_simp [(hpos u hu).ne']
      rcases sq_eq_one_iff.mp hε with rfl | rfl
      · have h := Real.sin_sub (μ * (u + 1 * v) - φ) (μ * v)
        rw [show (μ * (u + 1 * v) - φ) - μ * v = μ * u - φ by ring] at h; linear_combination h
      · have h := Real.sin_add (μ * (u + -1 * v) - φ) (μ * v)
        rw [show (μ * (u + -1 * v) - φ) + μ * v = μ * u - φ by ring] at h; linear_combination h
  have hmain := dalembert_hasTwistOn_neg (ρ := ρ) (a := a) hI hJ hγ_cd hγ' hγ''
    (((cd_exp_mul (2 * a)).mul (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const μ).contDiffOn
    (fun u hu ↦ div_pos (mul_pos (Real.exp_pos _) (hpos u hu)) hμ) hN_cd
    (fun ε₁ hε t ↦ by
      dsimp only [γ']; rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_vec3]
      linear_combination (exp (2 * a * t) / μ) ^ 2 *
        (Real.sin_sq_add_cos_sq (μ * t - φ) + cos (μ * t - φ) ^ 2 * hε))
    (fun u _ v _ ↦ by
      dsimp only [γ', ρ]; rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_vec3]
      have hadd := Real.cos_add (μ * (u + v) - φ) (μ * (u - v) - φ)
      rw [show (μ * (u + v) - φ) + (μ * (u - v) - φ) = 2 * (μ * u - φ) by ring,
        Real.cos_two_mul] at hadd
      rw [show (-sin (μ * (u + v) - φ) * -sin (μ * (u - v) - φ) +
          -(1 * cos (μ * (u + v) - φ)) * -(-1 * cos (μ * (u - v) - φ)) - -1 * -1) =
          -2 * cos (μ * u - φ) ^ 2 by linear_combination hadd]
      field_simp [hμ.ne']; linear_combination -cos (u * μ - φ) ^ 2 * exp_mul_pm (2 * a) u v)
    (fun u hu v _ ↦ by
      rw [timelikeNegTrigBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      field_simp [(hpos u hu).ne']
      linear_combination Real.cos_sq_add_sin_sq (μ * v) - Real.sin_sq_add_cos_sq (μ * u - φ))
    horth (fun ε₁ hε u hu v ↦ by
      dsimp only [γ'']; rw [lorentzInner_add_left, lorentzInner_smul_left, horth ε₁ hε u hu v,
        mul_zero, zero_add, lorentzInner_smul_left, timelikeNegTrigBranchNormal_def, uvVec_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lorentzInner_vec3]
      rw [show -cos (μ * (u + ε₁ * v) - φ) * (cos (μ * v) / cos (μ * u - φ)) +
          ε₁ * sin (μ * (u + ε₁ * v) - φ) * (-sin (μ * v) / cos (μ * u - φ)) -
          0 * (sin (μ * u - φ) / cos (μ * u - φ)) = -1 by
        field_simp [(hpos u hu).ne']; rcases sq_eq_one_iff.mp hε with rfl | rfl
        · have h := Real.cos_sub (μ * (u + 1 * v) - φ) (μ * v)
          rw [show (μ * (u + 1 * v) - φ) - μ * v = μ * u - φ by ring] at h; linear_combination h
        · have h := Real.cos_add (μ * (u + -1 * v) - φ) (μ * v)
          rw [show (μ * (u + -1 * v) - φ) + μ * v = μ * u - φ by ring] at h; linear_combination h]
      ring)
  rwa [(funext (timelikeNegTrigBranchModel_def a μ φ)).symm] at hmain
end OmittedBranches
/-! ### 4. Complete Classification & Erratum Counterexample (Theorem 3.9) -/
section Theorem39Classification
private lemma hasTwistOn_congr_data_neg {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ₁ ρ₂ α₁ α₂ l₁ l₁' l₂ l₂' : ℝ → ℝ} {δ ε : ℝ} (h : HasTwistOn X N I J ρ₁ δ ε α₁ l₁ l₂)
    (hρ_cd : ContDiffOn ℝ 2 ρ₂ I) (hρ_eq : ∀ u ∈ I, ρ₁ u = ρ₂ u)
    (hα_cd : ContDiff ℝ ∞ α₂) (hα_eq : ∀ v ∈ J, α₁ v = α₂ v)
    (hl1_eq : ∀ u ∈ I, l₁ u = l₁' u) (hl2_eq : ∀ u ∈ I, l₂ u = l₂' u) :
    HasTwistOn X N I J ρ₂ δ ε α₂ l₁' l₂' :=
  let hr := h.isIntrinsicRotational
  ⟨⟨hr.isOpenInterval_left, hr.isOpenInterval_right, hr.contDiffOn_X, hρ_cd,
      fun u hu ↦ by rw [← hρ_eq u hu]; exact hr.rho_pos hu, hr.delta_sq_eq_one, hr.eps_sq_eq_one,
      hr.not_both_neg_one, fun p hp ↦ by rw [← hρ_eq (p 0) hp.1]; exact hr.firstFundForm_eq hp⟩,
    fun p hp ↦ h.isUnitNormalAt hp, h.contDiffOn_N, hα_cd,
    fun p hp ↦ by rw [h.shapeOp_eq hp, hα_eq (p 1) hp.2, hl1_eq (p 0) hp.1, hl2_eq (p 0) hp.1]⟩
/-- Complete classification of ALL timelike `(-1, 1)` intrinsic rotational ZMC surfaces with linear
twist `α(v) = a v` (`a ≠ 0`) and no open umbilic set, repairing Theorem 3.9 by including BOTH
`C > 0` branches (`thm39Case1`–`3`) as well as the omitted `C = 0` (`timelikeNegZeroBranchModel`)
and `C < 0` (`timelikeNegTrigBranchModel`) families. -/
theorem thm39_timelike_neg_classification {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : HasTwistOn X N I J ρ (-1) 1 (fun v ↦ a * v) lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ s : ℝ, 0 < s ∧ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
      ((∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
          ((B ≠ 2 * a ∧ B ≠ -2 * a ∧
              ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm39Case1 A B a p) + c₀) ∨
            (B = 2 * a ∧ ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm39Case2 A a p) + c₀) ∨
            (B = -2 * a ∧ ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm39Case3 A a p) + c₀))) ∨
        (∃ σ : ℝ, σ ^ 2 = 1 ∧ ∃ c_lin : ℝ, (∀ u ∈ I, 0 < σ * u + c_lin) ∧
          ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (timelikeNegZeroBranchModel a σ c_lin p) + c₀) ∨
        (∃ μ : ℝ, 0 < μ ∧ ∃ φ : ℝ, (∀ u ∈ I, 0 < cos (μ * u - φ)) ∧
          ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (timelikeNegTrigBranchModel a μ φ p) + c₀)) := by
  obtain ⟨b, hb_ne, hlam1, hlam2, hode⟩ :=
    corollary_principalCurv_and_conformalODE_of_cmc_linear h humb (H := 0) (a := a) (c := 0) hH
      (fun v _ ↦ by ring)
  have htw₁ : HasTwistOn X (if 0 < b then N else -N) I J ρ (-1) 1 (fun v ↦ a * v)
      (fun u ↦ |b| / ρ u ^ 2 * exp (2 * a * u)) (fun u ↦ -(|b| / ρ u ^ 2 * exp (2 * a * u))) := by
    by_cases hbp : 0 < b
    · rw [ite_eq_left hbp, abs_of_pos hbp]
      exact hasTwistOn_congr_data_neg h h.isIntrinsicRotational.contDiffOn_rho (fun _ _ ↦ rfl)
        h.contDiff_alpha (fun _ _ ↦ rfl) (fun u hu ↦ by rw [hlam1 u hu]; ring)
        (fun u hu ↦ by rw [hlam2 u hu]; ring)
    · rw [ite_eq_right hbp, abs_of_neg (lt_of_le_of_ne (not_lt.mp hbp) hb_ne)]
      exact hasTwistOn_congr_data_neg h.neg_normal h.isIntrinsicRotational.contDiffOn_rho
        (fun _ _ ↦ rfl) h.contDiff_alpha (fun _ _ ↦ rfl)
        (fun u hu ↦ by rw [hlam1 u hu]; ring) (fun u hu ↦ by rw [hlam2 u hu]; ring)
  have habs_pos : 0 < |b| := abs_pos.mpr hb_ne
  have hs_pos : 0 < |b|⁻¹ := inv_pos.mpr habs_pos
  have htw_s := htw₁.homothety hs_pos; let ρs : ℝ → ℝ := fun u ↦ |b|⁻¹ * ρ u
  have hode_s : IsConformalFactorODESolOn 1 a ρs I :=
    ⟨contDiffOn_const.mul h.isIntrinsicRotational.contDiffOn_rho,
      fun u hu ↦ mul_pos hs_pos (h.isIntrinsicRotational.rho_pos hu), fun u hu ↦ by
        rw [show deriv ρs = fun x ↦ |b|⁻¹ * deriv ρ x from funext fun _ ↦ deriv_const_mul_field _,
          deriv_const_mul_field |b|⁻¹]
        linear_combination (|b|⁻¹) ^ 2 * hode u hu - exp (4 * a * u) *
          (by rw [inv_pow, ← sq_abs b, inv_mul_cancel₀ (pow_ne_zero 2 habs_pos.ne')] :
            (|b|⁻¹) ^ 2 * b ^ 2 = 1)⟩
  have hI := h.isIntrinsicRotational.isOpenInterval_left
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  have hmatch : ∀ {M NM : (Fin 2 → ℝ) → Fin 3 → ℝ} {ρm : ℝ → ℝ}, ContDiffOn ℝ 2 ρm I →
      (∀ u ∈ I, ρs u = ρm u) → HasTwistOn M NM I J ρm (-1) 1 (fun v ↦ a * v)
        (fun u ↦ exp (2 * a * u) / ρm u ^ 2) (fun u ↦ -(exp (2 * a * u) / ρm u ^ 2)) →
      ∃ Q c₀, IsLorentzOrthogonal Q ∧
        ∀ p ∈ rectDomain I J, X p = |b| • Q.mulVec (M p) + c₀ := fun {M NM ρm} hcd heq hM ↦ by
    have hinv : ∀ u ∈ I, |b|⁻¹⁻¹ * (|b| / ρ u ^ 2 * exp (2 * a * u)) =
        exp (2 * a * u) / ρm u ^ 2 := fun u hu ↦ by
      rw [← heq u hu]; dsimp only [ρs]; field_simp [habs_pos.ne',
        (h.isIntrinsicRotational.rho_pos hu).ne']
    obtain ⟨Q, c₀, hQ, hYX, _⟩ := hasTwistOn_congruence hM (hasTwistOn_congr_data_neg htw_s hcd heq
      htw_s.contDiff_alpha (fun _ _ ↦ rfl) hinv (fun u hu ↦ by rw [← hinv u hu]; ring))
    exact ⟨Q, |b| • c₀, hQ, fun p hp ↦ by
      simpa [smul_smul, mul_inv_cancel₀ habs_pos.ne', smul_add] using
        congrArg (fun v ↦ |b| • v) (hYX p hp)⟩
  have hCpos : ∀ {A B σ : ℝ}, 0 < A → 0 < B → σ ^ 2 = 1 →
      (∀ u ∈ I, ρs u = σ * paperConformalFactor 1 a A B u) →
      ∃ Q c₀, IsLorentzOrthogonal Q ∧
        ((B ≠ 2 * a ∧ B ≠ -2 * a ∧
            ∀ p ∈ rectDomain I J, X p = |b| • Q.mulVec (thm39Case1 A B a p) + c₀) ∨
          (B = 2 * a ∧ ∀ p ∈ rectDomain I J, X p = |b| • Q.mulVec (thm39Case2 A a p) + c₀) ∨
          (B = -2 * a ∧ ∀ p ∈ rectDomain I J, X p = |b| • Q.mulVec (thm39Case3 A a p) + c₀)) := by
    intro A B σ hA hB hσ hρeq
    have hρ_pos : ∀ u ∈ I, 0 < σ * paperConformalFactor 1 a A B u := fun u hu ↦
      hρeq u hu ▸ hode_s.2.1 u hu
    have hcd : ContDiffOn ℝ 2 (fun u ↦ σ * paperConformalFactor 1 a A B u) I :=
      ((contDiff_const.mul (contDiff_paperConformalFactor 1 a A B)).of_le (by simp)).contDiffOn
    by_cases hBpos : B = 2 * a
    · subst hBpos; obtain ⟨Q, c₀, hQ, hX⟩ := hmatch hcd hρeq
        ((thm39Case2_properties hA.ne' ha).2.2 hσ hI hJ hρ_pos).1
      exact ⟨Q, c₀, hQ, Or.inr (Or.inl ⟨rfl, hX⟩)⟩
    · by_cases hBneg : B = -2 * a
      · subst hBneg; obtain ⟨Q, c₀, hQ, hX⟩ := hmatch hcd hρeq
          ((thm39Case3_properties hA.ne' ha).2.2 hσ hI hJ hρ_pos).1
        exact ⟨Q, c₀, hQ, Or.inr (Or.inr ⟨rfl, hX⟩)⟩
      · obtain ⟨Q, c₀, hQ, hX⟩ := hmatch hcd hρeq
          ((thm39Case1_properties hA.ne' hB.ne' ha hBpos hBneg).2.2 hσ hI hJ hρ_pos).1
        exact ⟨Q, c₀, hQ, Or.inl ⟨hBpos, hBneg, hX⟩⟩
  rcases hI.conformalFactorODE_pos_classification hode_s with
    ⟨A, hA, B, hB, hρeq⟩ | ⟨A, hA, B, hB, hρeq⟩ | ⟨σ, hσ, c_lin, hρeq⟩ | ⟨μ, hμ, c₁, c₂, hc12, hρeq⟩
  · obtain ⟨Q, c₀, hQ, hc⟩ := hCpos (σ := 1) hA hB (by norm_num) (fun u hu ↦ by
      rw [one_mul]; exact hρeq u hu)
    exact ⟨|b|, habs_pos, Q, c₀, hQ, Or.inl ⟨A, hA, B, hB, hc⟩⟩
  · obtain ⟨Q, c₀, hQ, hc⟩ := hCpos (σ := -1) hA hB (by norm_num) (fun u hu ↦ by
      rw [hρeq u hu, paperConformalFactor_def]; ring)
    exact ⟨|b|, habs_pos, Q, c₀, hQ, Or.inl ⟨A, hA, B, hB, hc⟩⟩
  · have hpos : ∀ u ∈ I, 0 < σ * u + c_lin := fun u hu ↦
      pos_of_mul_pos_right (hρeq u hu ▸ hode_s.2.1 u hu) (Real.exp_pos _).le
    obtain ⟨Q, c₀, hQ, hX⟩ := hmatch ((cd_exp_mul (2 * a)).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn hρeq
      (timelikeNegZeroBranchModel_hasTwistOn ha hσ hI hJ hpos).1
    exact ⟨|b|, habs_pos, Q, c₀, hQ, Or.inr (Or.inl ⟨σ, hσ, c_lin, hpos, hX⟩)⟩
  · have hunit : (μ * c₁) ^ 2 + (μ * c₂) ^ 2 = 1 := by
      rw [show (μ * c₁) ^ 2 + (μ * c₂) ^ 2 = μ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) by ring, hc12, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 hμ.ne')]
    obtain ⟨φ, hcos, hsin⟩ : ∃ φ : ℝ, cos φ = μ * c₁ ∧ sin φ = μ * c₂ := by
      have hx1 : -1 ≤ μ * c₁ := by nlinarith [sq_nonneg (μ * c₂)]
      have hx2 : μ * c₁ ≤ 1 := by nlinarith [sq_nonneg (μ * c₂)]
      have hsq : 1 - (μ * c₁) ^ 2 = (μ * c₂) ^ 2 := by linarith
      by_cases hy : 0 ≤ μ * c₂
      · exact ⟨Real.arccos (μ * c₁), Real.cos_arccos hx1 hx2, by
          rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]⟩
      · exact ⟨-Real.arccos (μ * c₁), by rw [Real.cos_neg, Real.cos_arccos hx1 hx2], by
          rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hy),
            neg_neg]⟩
    have hρ_trig : ∀ u ∈ I, ρs u = exp (2 * a * u) * cos (μ * u - φ) / μ := fun u hu ↦ by
      rw [hρeq u hu, Real.cos_sub, hcos, hsin]; field_simp [hμ.ne']
    have hpos : ∀ u ∈ I, 0 < cos (μ * u - φ) := fun u hu ↦
      pos_of_mul_pos_right ((div_pos_iff_of_pos_right hμ).mp (hρ_trig u hu ▸ hode_s.2.1 u hu))
        (Real.exp_pos _).le
    obtain ⟨Q, c₀, hQ, hX⟩ := hmatch (((cd_exp_mul (2 * a)).mul (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const μ).contDiffOn hρ_trig
      (timelikeNegTrigBranchModel_hasTwistOn ha hμ hI hJ hpos).1
    exact ⟨|b|, habs_pos, Q, c₀, hQ, Or.inr (Or.inr ⟨μ, hμ, φ, hpos, hX⟩)⟩
/-- Full Theorem 3.9 classification starting from an arbitrary smooth non-constant twist function
`α`: via `main_twist_cmc_and_linear` and `exists_associateTimelike_zero_shift`, `α(v) = a v + c`
with `a ≠ 0`, and the zero-shift timelike associate surface `Y` belongs to one of the five
complete families (`thm39Case1`–`3`, `timelikeNegZeroBranchModel`, `timelikeNegTrigBranchModel`). -/
theorem thm39_timelike_neg_classification_from_tmain {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} (h : HasTwistOn X N I J ρ (-1) 1 α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hα_nonconst : ¬∃ c : ℝ, ∀ v ∈ J, α v = c) :
    ∃ a c : ℝ, a ≠ 0 ∧ (∀ v ∈ J, α v = a * v + c) ∧
      ∃ (Xstar Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
        let Y := associateTimelike X Xstar (-2 * c)
        ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J, coordPartial 0 Xstar p = coordPartial 1 X p ∧
          coordPartial 1 Xstar p = coordPartial 0 X p) ∧
        ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J, coordPartial 0 Ystar p = coordPartial 1 Y p ∧
          coordPartial 1 Ystar p = coordPartial 0 Y p) ∧
        X = associateTimelike Y Ystar (2 * c) ∧
        ∃ s : ℝ, 0 < s ∧ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
          ((∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
              ((B ≠ 2 * a ∧ B ≠ -2 * a ∧
                  ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm39Case1 A B a p) + c₀) ∨
                (B = 2 * a ∧ ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm39Case2 A a p) + c₀) ∨
                (B = -2 * a ∧ ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm39Case3 A a p) + c₀))) ∨
            (∃ σ : ℝ, σ ^ 2 = 1 ∧ ∃ c_lin : ℝ, (∀ u ∈ I, 0 < σ * u + c_lin) ∧
              ∀ p ∈ rectDomain I J,
                Y p = s • Q.mulVec (timelikeNegZeroBranchModel a σ c_lin p) + c₀) ∨
            (∃ μ : ℝ, 0 < μ ∧ ∃ φ : ℝ, (∀ u ∈ I, 0 < cos (μ * u - φ)) ∧
              ∀ p ∈ rectDomain I J,
                Y p = s • Q.mulVec (timelikeNegTrigBranchModel a μ φ p) + c₀)) := by
  have hα_nz : ∃ v ∈ J, α v ≠ 0 := by by_contra hall; push Not at hall; exact hα_nonconst ⟨0, hall⟩
  obtain ⟨_, a, c, hα_lin⟩ := main_twist_cmc_and_linear h humb hα_nz (by norm_num)
  have ha : a ≠ 0 := fun h0 ↦ hα_nonconst ⟨c, fun v hv ↦ by simpa [h0] using hα_lin v hv⟩
  obtain ⟨Xstar, Ystar, hXs_cd, hXcr, hY_tw, hY_H, hYs_cd, hYcr, hXY⟩ :=
    exists_associateTimelike_zero_shift (by norm_num : (-1 : ℝ) * 1 = -1)
      (hasTwistOn_congr_data_neg h h.isIntrinsicRotational.contDiffOn_rho (fun _ _ ↦ rfl)
        ((contDiff_const.mul contDiff_id).add contDiff_const) hα_lin (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)) hH
  obtain ⟨s, hs, Q, c₀, hQ, hcases⟩ := thm39_timelike_neg_classification ha hY_tw hY_H humb
  exact ⟨a, c, ha, hα_lin, Xstar, Ystar, hXs_cd, hXcr, hYs_cd, hYcr, hXY, s, hs, Q, c₀, hQ, hcases⟩
private lemma not_congruent_to_thm39_of_y_d2_nonpos {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I : Set ℝ}
    {y : ℝ → ℝ} {u₀ : ℝ} (hI : IsOpenInterval I) (hu₀ : u₀ ∈ I) (hy_pos : ∀ u ∈ I, 0 < y u)
    (hy_d2 : deriv (deriv y) u₀ ≤ 0)
    (hX_ff : ∀ p ∈ rectDomain I Set.univ,
      firstFundForm minkowski3Sign X p = (exp (2 * p 0) * y (p 0)) ^ 2 • Matrix.diagonal ![-1, 1]) :
    ¬∃ (s : ℝ), 0 < s ∧ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
      ((∃ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ B ≠ 2 ∧ B ≠ -2 ∧
          ∀ p ∈ rectDomain I Set.univ, X p = s • Q.mulVec (thm39Case1 A B 1 p) + c₀) ∨
        (∃ A : ℝ, A ≠ 0 ∧
          ∀ p ∈ rectDomain I Set.univ, X p = s • Q.mulVec (thm39Case2 A 1 p) + c₀) ∨
        (∃ A : ℝ, A ≠ 0 ∧
          ∀ p ∈ rectDomain I Set.univ, X p = s • Q.mulVec (thm39Case3 A 1 p) + c₀)) := by
  rintro ⟨s, hs, Q, c₀, hQ, hcases⟩
  have hY_core : ∀ (M : (Fin 2 → ℝ) → Fin 3 → ℝ) (A B : ℝ), B ≠ 0 → ContDiff ℝ 2 M →
      (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign M p =
        paperConformalFactor 1 1 A B (p 0) ^ 2 • Matrix.diagonal ![-1, 1]) →
      (∀ p ∈ rectDomain I Set.univ, X p = s • Q.mulVec (M p) + c₀) → False := by
    intro M A B hB hM_cd hM_ff hXeq
    let yM : ℝ → ℝ := fun u ↦ s * ((-A * exp (B * u) + A⁻¹ * exp (-B * u)) / (2 * B))
    have hyM_sq : ∀ u ∈ I, y u ^ 2 = yM u ^ 2 := fun u hu ↦ by
      have hp : uvVec u 0 ∈ rectDomain I Set.univ := ⟨hu, Set.mem_univ _⟩
      have hloc : X =ᶠ[nhds (uvVec u 0)] fun q ↦ Q.mulVec (s • M q) + c₀ := by
        filter_upwards [(isOpen_rectDomain hI.isOpen isOpen_univ).mem_nhds hp] with q hq
        rw [hXeq q hq, Matrix.mulVec_smul]
      have h00 := congrArg (fun Mat : Matrix (Fin 2) (Fin 2) ℝ ↦ Mat 0 0) (by
        ext i j; rw [firstFundForm_apply, firstFundForm_apply, coordPartial_congr_of_nhds hloc,
          coordPartial_congr_of_nhds hloc] : firstFundForm minkowski3Sign X (uvVec u 0) =
          firstFundForm minkowski3Sign (fun q ↦ Q.mulVec (s • M q) + c₀) (uvVec u 0))
      rw [(rigidMotion_invariants hQ c₀ isOpen_univ (hM_cd.const_smul s).contDiffOn
          (Set.mem_univ (uvVec u 0)) (N := fun _ ↦ 0)).1,
        (homothety_invariants hs.ne' (uvVec u 0) (X := M) (N := fun _ ↦ 0)).1,
        hM_ff (uvVec u 0), hX_ff (uvVec u 0) hp] at h00
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        uvVec_def] at h00
      have h1 : (exp (2 * u) * y u) ^ 2 = (exp (2 * u) * yM u) ^ 2 := by
        rw [← show s * paperConformalFactor 1 1 A B u = exp (2 * u) * yM u by
          dsimp only [yM]; rw [paperConformalFactor_def]; ring]; linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 (Real.exp_pos _).ne') (by linear_combination h1)
    have hyM_d1 : ∀ u : ℝ, HasDerivAt yM (s * ((-A * exp (B * u) - A⁻¹ * exp (-B * u)) / 2)) u :=
      fun u ↦ ((((hd_exp_mul B u).const_mul (-A)).add ((hd_exp_mul (-B) u).const_mul A⁻¹)).div_const
        (2 * B) |>.const_mul s).congr_deriv (by field_simp [hB]; ring)
    have hyM_d2 : HasDerivAt (deriv yM) (B ^ 2 * yM u₀) u₀ := by
      rw [show deriv yM = fun x ↦ s * ((-A * exp (B * x) - A⁻¹ * exp (-B * x)) / 2)
        from funext fun x ↦ (hyM_d1 x).deriv]
      exact ((((hd_exp_mul B u₀).const_mul (-A)).sub ((hd_exp_mul (-B) u₀).const_mul A⁻¹)).div_const
        2 |>.const_mul s).congr_deriv (by dsimp only [yM]; field_simp [hB]; ring)
    have hcont : Continuous yM := (show Differentiable ℝ yM from fun x ↦
      (hyM_d1 x).differentiableAt).continuous
    obtain ⟨ε, hev⟩ : ∃ ε : ℝ, y =ᶠ[nhds u₀] fun x ↦ ε * yM x := by
      rcases lt_or_gt_of_ne (fun h0 ↦ by
        have := hyM_sq u₀ hu₀; rw [h0] at this; nlinarith [hy_pos u₀ hu₀] : yM u₀ ≠ 0) with h | h
      · refine ⟨-1, ?_⟩
        filter_upwards [hI.isOpen.mem_nhds hu₀, (isOpen_lt hcont continuous_const).mem_nhds h]
          with u hu hM
        nlinarith [hyM_sq u hu, hy_pos u hu]
      · refine ⟨1, ?_⟩
        filter_upwards [hI.isOpen.mem_nhds hu₀, (isOpen_lt continuous_const hcont).mem_nhds h]
          with u hu hM
        nlinarith [hyM_sq u hu, hy_pos u hu]
    have hd1 : deriv y =ᶠ[nhds u₀] fun x ↦ ε * deriv yM x := by
      filter_upwards [hev.deriv] with x hx
      rw [hx, ((hyM_d1 x).const_mul ε).deriv, (hyM_d1 x).deriv]
    have hB2_eq : deriv (deriv y) u₀ = B ^ 2 * y u₀ := by
      rw [hd1.deriv.eq_of_nhds, (hyM_d2.const_mul ε).deriv, hev.eq_of_nhds]; ring
    linarith [mul_pos (sq_pos_of_ne_zero hB) (hy_pos u₀ hu₀)]
  rcases hcases with ⟨A, B, hA, hB, hB2, hBm2, hXeq⟩ | ⟨A, hA, hXeq⟩ | ⟨A, hA, hXeq⟩
  · refine hY_core (thm39Case1 A B 1) A B hB ?_ (fun p ↦ by
      rw [(thm39Case1_properties (a := 1) hA hB one_ne_zero (by simpa) (by simpa)).2.1 p,
        paperConformalFactor_sq_gen hA hB (p 0)]) hXeq
    rw [funext (thm39Case1_def A B 1)]
    exact contDiff_vec3 (((cd_exp0 _).mul (cd_cosh1 _)).div_const _)
      ((((cd_exp0 _).mul (((contDiff_const.mul (cd_exp0 _)).mul (cd_sinh1 _)).sub
        (contDiff_const.mul (cd_sinh1 _)))).div_const _).neg)
      ((((cd_exp0 _).mul ((contDiff_const.mul (cd_cosh1 _)).add
        ((contDiff_const.mul (cd_exp0 _)).mul (cd_cosh1 _)))).div_const _).neg)
  · refine hY_core (thm39Case2 A 1) A 2 two_ne_zero ?_ (fun p ↦ by
      rw [(thm39Case2_properties (a := 1) hA one_ne_zero).2.1 p,
        show (2 : ℝ) = 2 * 1 by ring, paperConformalFactor_sq_pos hA one_ne_zero (p 0)]) hXeq
    rw [funext (thm39Case2_def A 1)]
    exact contDiff_vec3 (((cd_exp0 _).mul (cd_cosh1 _)).div_const _)
      (((contDiff_const.mul (contDiff_fin2_proj 1)).sub ((contDiff_const.mul (cd_exp0 _)).mul
        (cd_sinh1 _))).div_const _) (((((contDiff_const.mul (cd_exp0 _)).mul (cd_cosh1 _)).add
        (contDiff_const.mul (contDiff_fin2_proj 0))).div_const _).neg)
  · refine hY_core (thm39Case3 A 1) A (-2) (by norm_num) ?_ (fun p ↦ by
      rw [(thm39Case3_properties (a := 1) hA one_ne_zero).2.1 p,
        show (-2 : ℝ) = -2 * 1 by ring, paperConformalFactor_sq_neg hA one_ne_zero (p 0)]) hXeq
    rw [funext (thm39Case3_def A 1)]
    exact contDiff_vec3 ((((cd_exp0 _).mul (cd_cosh1 _)).div_const _).neg)
      (((contDiff_const.mul (contDiff_fin2_proj 1)).sub ((cd_exp0 _).mul (cd_sinh1 _))).div_const _)
      (((contDiff_const.mul (contDiff_fin2_proj 0)).add ((cd_exp0 _).mul (cd_cosh1 _))).div_const _)
/-- Verified erratum counterexample for Theorem 3.9: for `a = 1`, both the `C = 0`
model `timelikeNegZeroBranchModel 1 1 0` on `(0, ∞) × ℝ` and the `C < 0` model
`timelikeNegTrigBranchModel 1 1 0` on `(-π/2, π/2) × ℝ` satisfy every hypothesis of Theorem 3.9
(timelike `(-1, 1)` intrinsic rotational ZMC surface with twist `α(v) = v` and no open umbilic
set), yet neither is homothetically Lorentz-congruent to `thm39Case1 A B 1`, `thm39Case2 A 1`, or
`thm39Case3 A 1` for any `A ≠ 0, B ≠ 0`. -/
theorem thm39_omitted_branches_counterexample :
    let X₀ := timelikeNegZeroBranchModel 1 1 0; let N₀ := timelikeNegZeroBranchNormal 1 0
    let ρ₀ : ℝ → ℝ := fun u ↦ exp (2 * 1 * u) * (1 * u + 0)
    let Xt := timelikeNegTrigBranchModel 1 1 0; let Nt := timelikeNegTrigBranchNormal 1 0
    let ρt : ℝ → ℝ := fun u ↦ exp (2 * 1 * u) * cos (1 * u - 0) / 1
    (HasTwistOn X₀ N₀ (Set.Ioi 0) Set.univ ρ₀ (-1) 1 (fun v ↦ 1 * v)
        (fun u ↦ exp (2 * 1 * u) / ρ₀ u ^ 2) (fun u ↦ -(exp (2 * 1 * u) / ρ₀ u ^ 2)) ∧
      (∀ p ∈ rectDomain (Set.Ioi 0) Set.univ, meanCurv minkowski3Sign X₀ N₀ p = 0) ∧
      HasNoOpenUmbilicSet (Set.Ioi 0)
        (fun u ↦ exp (2 * 1 * u) / ρ₀ u ^ 2) (fun u ↦ -(exp (2 * 1 * u) / ρ₀ u ^ 2)) ∧
      ¬∃ (s : ℝ), 0 < s ∧ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
        ((∃ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ B ≠ 2 ∧ B ≠ -2 ∧
            ∀ p ∈ rectDomain (Set.Ioi 0) Set.univ, X₀ p = s • Q.mulVec (thm39Case1 A B 1 p) + c₀) ∨
          (∃ A : ℝ, A ≠ 0 ∧
            ∀ p ∈ rectDomain (Set.Ioi 0) Set.univ, X₀ p = s • Q.mulVec (thm39Case2 A 1 p) + c₀) ∨
          (∃ A : ℝ, A ≠ 0 ∧
            ∀ p ∈ rectDomain (Set.Ioi 0) Set.univ, X₀ p = s • Q.mulVec (thm39Case3 A 1 p) + c₀))) ∧
    (HasTwistOn Xt Nt (Set.Ioo (-pi / 2) (pi / 2)) Set.univ ρt (-1) 1 (fun v ↦ 1 * v)
        (fun u ↦ exp (2 * 1 * u) / ρt u ^ 2) (fun u ↦ -(exp (2 * 1 * u) / ρt u ^ 2)) ∧
      (∀ p ∈ rectDomain (Set.Ioo (-pi / 2) (pi / 2)) Set.univ,
        meanCurv minkowski3Sign Xt Nt p = 0) ∧
      HasNoOpenUmbilicSet (Set.Ioo (-pi / 2) (pi / 2))
        (fun u ↦ exp (2 * 1 * u) / ρt u ^ 2) (fun u ↦ -(exp (2 * 1 * u) / ρt u ^ 2)) ∧
      ¬∃ (s : ℝ), 0 < s ∧ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
        ((∃ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ B ≠ 2 ∧ B ≠ -2 ∧
            ∀ p ∈ rectDomain (Set.Ioo (-pi / 2) (pi / 2)) Set.univ,
              Xt p = s • Q.mulVec (thm39Case1 A B 1 p) + c₀) ∨
          (∃ A : ℝ, A ≠ 0 ∧
            ∀ p ∈ rectDomain (Set.Ioo (-pi / 2) (pi / 2)) Set.univ,
              Xt p = s • Q.mulVec (thm39Case2 A 1 p) + c₀) ∨
          (∃ A : ℝ, A ≠ 0 ∧
            ∀ p ∈ rectDomain (Set.Ioo (-pi / 2) (pi / 2)) Set.univ,
              Xt p = s • Q.mulVec (thm39Case3 A 1 p) + c₀))) := by
  intro X₀ N₀ ρ₀ Xt Nt ρt
  have h0 := timelikeNegZeroBranchModel_hasTwistOn (a := 1) (s := 1) (c₀ := 0) one_ne_zero
    (by norm_num) (isOpenInterval_Ioi 0) isOpenInterval_univ (fun u hu ↦ by simpa using hu)
  have hpi : -pi / 2 < pi / 2 := by linarith [Real.pi_pos]
  have hcos_pos : ∀ u ∈ Set.Ioo (-pi / 2) (pi / 2), 0 < cos u := fun u hu ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
  have ht := timelikeNegTrigBranchModel_hasTwistOn (a := 1) (μ := 1) (φ := 0) one_ne_zero
    zero_lt_one (isOpenInterval_Ioo hpi) isOpenInterval_univ
    (fun u hu ↦ by simpa using hcos_pos u hu)
  have humb_of_pos : ∀ {I : Set ℝ} {ρ : ℝ → ℝ}, (∀ u ∈ I, 0 < ρ u) →
      HasNoOpenUmbilicSet I (fun u ↦ exp (2 * 1 * u) / ρ u ^ 2)
        (fun u ↦ -(exp (2 * 1 * u) / ρ u ^ 2)) := fun hpos ↦ by
    rw [hasNoOpenUmbilicSet_def]; intro U _ ⟨u, huU⟩ hUI; refine ⟨u, huU, ?_⟩
    linarith [div_pos (Real.exp_pos (2 * 1 * u)) (sq_pos_of_pos (hpos u (hUI huU)))]
  refine ⟨⟨h0.1, h0.2, humb_of_pos (fun _ hu ↦ h0.1.isIntrinsicRotational.rho_pos hu), ?_⟩,
    ⟨ht.1, ht.2, humb_of_pos (fun _ hu ↦ ht.1.isIntrinsicRotational.rho_pos hu), ?_⟩⟩
  · refine not_congruent_to_thm39_of_y_d2_nonpos (y := id) (u₀ := 1) (isOpenInterval_Ioi 0)
      (by norm_num) (fun _ hu ↦ hu) ?_
      (fun p hp ↦ by rw [h0.1.isIntrinsicRotational.firstFundForm_eq hp]; congr 1; dsimp [ρ₀]; ring)
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext fun x ↦ (hasDerivAt_id x).deriv,
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).deriv]
  · refine not_congruent_to_thm39_of_y_d2_nonpos (y := cos) (u₀ := 0) (isOpenInterval_Ioo hpi)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_pos ?_
      (fun p hp ↦ by rw [ht.1.isIntrinsicRotational.firstFundForm_eq hp]; congr 1; simp)
    rw [show deriv cos = -sin from funext fun x ↦ (Real.hasDerivAt_cos x).deriv,
      (Real.hasDerivAt_sin 0).neg.deriv, Real.cos_zero]; norm_num
end Theorem39Classification
end Papers.arxiv_2411_19499
