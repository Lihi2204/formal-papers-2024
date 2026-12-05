module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01979.ADMM
public import Papers.arxiv_2410_01979.Basic
public import Papers.arxiv_2410_01979.AveragingAndStepsize

/-!
# Adaptive AC-ADMM, `K`-Only Complexity, and Guess-and-Check

Formalization of the adaptive stepsize analysis, `K`-only iteration complexity, and parameter-free
guess-and-check procedure of Section 3 of Lan and Li (`arXiv:2410.01979v1`):

1. **Running `K`-only estimator and adaptive policy**: `acAdmmMaxOpEst` (independent of `B`),
   `IsAcAdmmAdaptiveParam`, and verification `acAdmm_adaptive_satisfies_stepCond` that the adaptive
   policy satisfies `IsAcAdmmStepCond`.
2. **Adaptive stepsize and ergodic convergence guarantees**: `acAdmm_adaptive_eta_lower_bound`,
   `acAdmm_adaptive_bounds` (both the sharper `- η 2 / η₁` and looser `- η 2 / (2 * η₁)` brackets,
   guarded with `max (...) 0`), `acAdmm_adaptive_bounds_of_nonneg`, and
   `acAdmm_adaptive_bounds_of_init`.
3. **`K`-only `(ε₁, ε₂)` complexity**: `acAdmm_complexity` and balanced specialization
   `acAdmm_complexity_balanced` achieving `O(‖K‖ D_x D_y / ε)` independently of `‖B‖`.
4. **Guess-and-Check procedure for AC-ADMM**: schedule `acAdmmGuessDHat` / `acAdmmGuessMu`,
   `K`-only certificates `acAdmmCert₁` / `acAdmmCert₂`, soundness (`acAdmm_guess_soundness`),
   continuation certificate implication (`acAdmm_guess_continue_implies_lt`), finite inner-loop
   termination (`acAdmm_guess_inner_terminates`), and outer-loop termination with total `K`-only
   iteration complexity (`acAdmm_guess_outer_terminates_and_complexity`).

## Source correspondence

- Corollary 3.3 and adaptive stepsize policy: `\label{main_corollary_admm}`,
  `\label{constraint_violation_admm}`.
- `K`-only iteration complexity and balanced regime: Section 3 remarks following
  `\label{main_corollary_admm}`.
- Guess-and-Check procedure for AC-ADMM: `\label{alg:ac_admm_guess}`.

## Formalization Notes

The adaptive ergodic bounds (`acAdmm_adaptive_bounds`) inherit the shifted step-weight sum
`shiftedStepSum η k` and guard the initial bracket with `max (...) 0`, since the unguarded bracket
in `\eqref{optimality_gap_admm}` can be negative while the adaptive lower bound on
`shiftedStepSum η k` reverses inequalities on negative numerators. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Running `K`-Only Operator-Norm Estimator and Adaptive Parameter Predicate -/

section AdaptivePolicy

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Running `K`-only operator-norm estimator along the dual iterates `y`, completely independent
of the second-block linear operator `B`. -/
noncomputable def acAdmmMaxOpEst (K : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) : ℝ :=
  Real.sqrt (μ_d * adaptiveMaxEst β₀ η₁ (acAdmmEstSeq K μ_d y) t)

/-- Defining formula for `acAdmmMaxOpEst`. -/
theorem acAdmmMaxOpEst_def (K : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) :
    acAdmmMaxOpEst K μ_d β₀ η₁ y t =
      Real.sqrt (μ_d * adaptiveMaxEst β₀ η₁ (acAdmmEstSeq K μ_d y) t) := rfl

/-- Nonnegativity of `acAdmmMaxOpEst`. -/
theorem acAdmmMaxOpEst_nonneg (K : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) :
    0 ≤ acAdmmMaxOpEst K μ_d β₀ η₁ y t := Real.sqrt_nonneg _

/-- Exact square identity `(acAdmmMaxOpEst K μ_d β₀ η₁ y t) ^ 2 = μ_d * adaptiveMaxEst ... t`. -/
theorem acAdmmMaxOpEst_sq {K : E →L[ℝ] F} {μ_d β₀ η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    (acAdmmMaxOpEst K μ_d β₀ η₁ y t) ^ 2 =
      μ_d * adaptiveMaxEst β₀ η₁ (acAdmmEstSeq K μ_d y) t :=
  Real.sq_sqrt (mul_nonneg hμ.le (adaptiveMaxEst_pos hβ1 hη₁ _ t).le)

/-- Strict positivity of `acAdmmMaxOpEst` when `0 < μ_d`, `β₀ < 1`, and `0 < η₁`. -/
theorem acAdmmMaxOpEst_pos {K : E →L[ℝ] F} {μ_d β₀ η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    0 < acAdmmMaxOpEst K μ_d β₀ η₁ y t :=
  Real.sqrt_pos.2 (mul_pos hμ (adaptiveMaxEst_pos hβ1 hη₁ _ t))

/-- Initial value `acAdmmMaxOpEst K μ_d β₀ η₁ y 0 = √(μ_d / (4 * (1 - β₀) * η₁))`. -/
@[simp, grind =]
theorem acAdmmMaxOpEst_zero (K : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) :
    acAdmmMaxOpEst K μ_d β₀ η₁ y 0 = Real.sqrt (μ_d / (4 * (1 - β₀) * η₁)) := by
  rw [acAdmmMaxOpEst_def, adaptiveMaxEst_zero, mul_one_div]

/-- Step-`t + 1` recurrence `acAdmmMaxOpEst ... (t + 1) = max (acAdmmMaxOpEst ... t) L_{K, t+1}`. -/
theorem acAdmmMaxOpEst_succ {K : E →L[ℝ] F} {μ_d β₀ η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    acAdmmMaxOpEst K μ_d β₀ η₁ y (t + 1) =
      max (acAdmmMaxOpEst K μ_d β₀ η₁ y t) (localOpNormEst K (y t) (y (t + 1))) := by
  have ha_nn : 0 ≤ acAdmmMaxOpEst K μ_d β₀ η₁ y t := acAdmmMaxOpEst_nonneg _ _ _ _ _ _
  have hb_nn : 0 ≤ localOpNormEst K (y t) (y (t + 1)) := localOpNormEst_nonneg _ _ _
  rw [← Real.sqrt_sq (le_max_of_le_left ha_nn)]
  have hsq_max : (max (acAdmmMaxOpEst K μ_d β₀ η₁ y t) (localOpNormEst K (y t) (y (t + 1)))) ^ 2 =
      max ((acAdmmMaxOpEst K μ_d β₀ η₁ y t) ^ 2) ((localOpNormEst K (y t) (y (t + 1))) ^ 2) := by
    rcases le_total (acAdmmMaxOpEst K μ_d β₀ η₁ y t) (localOpNormEst K (y t) (y (t + 1))) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha_nn h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb_nn h 2)]
  rw [acAdmmMaxOpEst_def, adaptiveMaxEst_succ, mul_max_of_nonneg _ _ hμ.le, hsq_max,
    acAdmmMaxOpEst_sq hμ hβ1 hη₁]
  congr 2
  rw [acAdmmEstSeq_def, Nat.add_sub_cancel]
  exact mul_div_cancel₀ _ hμ.ne'

/-- Explicit running-maximum characterization of `acAdmmMaxOpEst`. -/
theorem acAdmmMaxOpEst_eq_fold_max {K : E →L[ℝ] F} {μ_d β₀ η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    acAdmmMaxOpEst K μ_d β₀ η₁ y t =
      (Finset.Icc 1 t).fold max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁)))
        (fun s ↦ localOpNormEst K (y (s - 1)) (y s)) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [acAdmmMaxOpEst_succ hμ hβ1 hη₁, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.fold_insert (by simp), Nat.add_sub_cancel, max_comm]

/-- Uniform `K`-only upper bound
`acAdmmMaxOpEst K μ_d β₀ η₁ y t ≤ max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖`. -/
theorem acAdmmMaxOpEst_le_max_opNorm {K : E →L[ℝ] F} {μ_d β₀ η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    acAdmmMaxOpEst K μ_d β₀ η₁ y t ≤ max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [acAdmmMaxOpEst_succ hμ hβ1 hη₁]
    exact max_le ih ((localOpNormEst_le_opNorm K (y n) (y (n + 1))).trans (le_max_right _ _))

/-- Adaptive stepsize policy predicate for AC-ADMM: `β`, `η`, `τ` are generated solely from the
local adjoint operator-norm estimators of `K` along the dual trajectory `y`. -/
def IsAcAdmmAdaptiveParam (K : E →L[ℝ] F) (μ_d β₀ α η₁ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) : Prop :=
  0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
    β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
    η = adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) ∧
    τ = adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y)

/-- Defining formula for `IsAcAdmmAdaptiveParam`. -/
theorem isAcAdmmAdaptiveParam_def (K : E →L[ℝ] F) (μ_d β₀ α η₁ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) :
    IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y =
      (0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
        β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        η = adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) ∧
        τ = adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y)) := rfl

/-- Unfolding characterization of `IsAcAdmmAdaptiveParam`. -/
@[simp, grind =]
theorem isAcAdmmAdaptiveParam_iff {K : E →L[ℝ] F} {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {y : ℕ → F} :
    IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
        β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        η = adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) ∧
        τ = adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) := Iff.rfl

/-- The adaptive stepsize policy `IsAcAdmmAdaptiveParam` satisfies `IsAcAdmmStepCond`. -/
theorem acAdmm_adaptive_satisfies_stepCond {K : E →L[ℝ] F} {μ_d β₀ α η₁ : ℝ}
    {β η τ : ℕ → ℝ} {y : ℕ → F}
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y) :
    IsAcAdmmStepCond K μ_d β₀ β η τ y := by
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, hβ_one, hβ_ge, rfl, rfl⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hM : ∀ s, 0 ≤ acAdmmEstSeq K μ_d y s := acAdmmEstSeq_nonneg K hμ y
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  have hsc := adaptive_satisfies_step_conditions hμ hβ_le hα0 hα1 hη₁ hM
  refine ⟨hμ, hβ0, hβ1, hsc.1, hβ_one, hβ_ge, hpos.1, ?_, hsc.2.1, ?_, fun t ht ↦ ?_⟩
  · intro t ht; rcases eq_or_lt_of_le ht with rfl | ht2
    · simp
    · exact hμ.le.trans (hpos.2.1 t ht2).1
  · have hmul := mul_le_mul_of_nonneg_right hsc.2.2.1 hμ.le
    rw [acAdmmEstSeq_def, Nat.sub_self] at hmul
    exact (by field_simp [hμ.ne'] : 4 * (localOpNormEst K (y 0) (y 1)) ^ 2 *
      adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) 2 =
      (4 * ((localOpNormEst K (y 0) (y 1)) ^ 2 / μ_d) *
        adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) 2) * μ_d).trans_le
      (hmul.trans_eq (one_mul μ_d))
  · obtain ⟨hc1, hc2, hc3⟩ := hsc.2.2.2 t ht
    have hτp : 0 < adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (t - 1) :=
      lt_of_lt_of_le hμ (hpos.2.1 (t - 1) (by omega)).1
    have hc2_mul : adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) t *
          adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (t - 1) ≤
        (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (t - 2) + μ_d) *
          adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (t - 1) := by
      have h := mul_le_mul_of_nonneg_right hc2 hτp.le
      refine h.trans_eq ?_
      field_simp [hτp.ne']
    rw [acAdmmEstSeq_def, show t - 1 - 1 = t - 2 by omega] at hc3
    have heq : 4 * μ_d * ((localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2 / μ_d) *
        adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) t =
        4 * (localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2 *
          adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) t := by
      field_simp [hμ.ne']
    exact ⟨hc1, hc2_mul, heq ▸ hc3⟩

/-- Inductive lower bound on the adaptive primal stepsize `η t` (`t ≥ 2`) in terms of the
running `K`-only estimator `acAdmmMaxOpEst`. -/
theorem acAdmm_adaptive_eta_lower_bound {K : E →L[ℝ] F} {μ_d β₀ α η₁ : ℝ}
    {β η τ : ℕ → ℝ} {y : ℕ → F}
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y) {t : ℕ} (ht : 2 ≤ t) :
    ((3 + α * ((t : ℝ) - 3)) * μ_d) / (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y (t - 1)) ^ 2) ≤ η t := by
  obtain ⟨hμ, _, hβ_le, hα0, hα1, hη₁, _, _, rfl, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  rw [acAdmmMaxOpEst_sq hμ hβ1 hη₁]
  refine (adaptiveEta_ge hμ hβ1 hα0 hα1 hη₁ (acAdmmEstSeq_nonneg K hμ y) t ht).trans_eq' ?_
  field_simp [hμ.ne']

end AdaptivePolicy

/-! ### 2. Adaptive Ergodic Convergence Bounds and `K`-Only Complexity -/

section AdaptiveBoundsAndComplexity

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma alpha_mul_sq_le_six_mul_add_admm {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) :
    α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith

/-- Adaptive optimality-gap and constraint-violation bounds for AC-ADMM, giving both the sharper
`- η 2 / η₁` bracket and the looser `- η 2 / (2 * η₁)` bracket (each guarded by `max (...) 0`). -/
theorem acAdmm_adaptive_bounds
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {k : ℕ} (hk : 1 ≤ k) :
    let Lhat := acAdmmMaxOpEst K μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    let B_sharp := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2
    let B_paper := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤
        (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_sharp 0) ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤
        (12 * Lhat ^ 2) / (μ_d * den) * max B_paper 0 ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_paper 0) := by
  intro Lhat den B_sharp B_paper
  have hStep := acAdmm_adaptive_satisfies_stepCond hAdapt
  obtain ⟨_, hgap, hviol⟩ := acAdmm_convergence_bounds hfF hgG hTraj hStep hSaddle hk
  obtain ⟨hμ, _, hβ_le, hα0, hα1, hη₁, _, _, hη_eq, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hη1_val : η 1 = η₁ := by rw [hη_eq, adaptiveEta_one]
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  set R := (shiftedStepSum η k)⁻¹ *
    (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
      ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
        ‖x 1 - x 0‖ ^ 2)
  have hR_eq : R = (shiftedStepSum η k)⁻¹ * ((1 / 2) * B_sharp) := by
    dsimp only [R, B_sharp]; rw [hη1_val]; ring
  have hR_le_div : R ≤ ((1 / 2) * max B_sharp 0) / shiftedStepSum η k := by
    rw [hR_eq, le_div_iff₀ hS_pos, mul_comm _ (shiftedStepSum η k), ← mul_assoc,
      mul_inv_cancel₀ hS_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left B_sharp 0) (by positivity)
  have hR_le_sharp : R ≤ (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 := by
    have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁
      (acAdmmEstSeq_nonneg K hμ y) hk (by positivity : 0 ≤ (1 / 2) * max B_sharp 0)
    rw [← hη_eq] at hdiv
    refine (hR_le_div.trans hdiv).trans_eq ?_
    generalize max B_sharp 0 = MB
    dsimp only [Lhat, den]
    rw [acAdmmMaxOpEst_sq hμ hβ1 hη₁]
    field_simp [hμ.ne']
    ring
  have hden_pos : 0 < den := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hμR_eq : (μ_d / shiftedStepSum η k) *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2) = μ_d * R := by
    dsimp only [R]; ring
  have hμR_le_sharp : max (μ_d * R) 0 ≤ (12 * Lhat ^ 2) / den * max B_sharp 0 := by
    refine max_le ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left hR_le_sharp hμ.le).trans_eq ?_
    field_simp [hμ.ne']
  have hB_le : B_sharp ≤ B_paper := by
    dsimp only [B_sharp, B_paper]
    have hdiff : η 2 / (2 * η₁) ≤ η 2 / η₁ := by
      have : 0 ≤ η 2 / (2 * η₁) := by positivity
      linarith [show η 2 / η₁ = 2 * (η 2 / (2 * η₁)) by field_simp [hη₁.ne']]
    have hmul := mul_le_mul_of_nonneg_right
      (show 5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ ≤
        5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁) by linarith)
      (sq_nonneg ‖x 1 - x 0‖)
    linarith
  have hmax_le : max B_sharp 0 ≤ max B_paper 0 := max_le_max_right 0 hB_le
  have hsharp_gap : fF (ergodicIterate η x k) + gG (ergodicIterate η w k) -
      (fF xStar + gG wStar) ≤ (12 * Lhat ^ 2) / (μ_d * den) * max B_sharp 0 :=
    hgap.trans hR_le_sharp
  have hsharp_viol : ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
      2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * max B_sharp 0) := by
    rw [hμR_eq] at hviol
    have hsq := Real.sqrt_le_sqrt hμR_le_sharp
    linarith
  refine ⟨hsharp_gap, hsharp_viol,
    hsharp_gap.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity)), ?_⟩
  have hsq2 := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ (12 * Lhat ^ 2) / den))
  linarith

/-- Un-guarded adaptive optimality-gap and constraint-violation bounds for AC-ADMM when the
bracketed numerator with `- η 2 / (2 * η₁)` is nonnegative. -/
theorem acAdmm_adaptive_bounds_of_nonneg
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2) :
    let Lhat := acAdmmMaxOpEst K μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    let B_num := ‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤
        (12 * Lhat ^ 2) / (μ_d * den) * B_num ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2) / den * B_num) := by
  intro Lhat den B_num
  have h := acAdmm_adaptive_bounds hfF hgG hTraj hAdapt hSaddle hk
  have hgap := h.2.2.1
  have hviol := h.2.2.2
  rw [max_eq_left hB_nn] at hgap hviol
  exact ⟨hgap, hviol⟩

/-- Simplified adaptive optimality-gap and constraint-violation bounds for AC-ADMM under the
initial stepsize condition `5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d` and initial
primal distance bound `‖x 0 - xStar‖ ≤ D_x`. -/
theorem acAdmm_adaptive_bounds_of_init
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_x : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : 5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) {k : ℕ} (hk : 1 ≤ k) :
    let Lhat := acAdmmMaxOpEst K μ_d β₀ η₁ y k
    let den := 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤
        (12 * Lhat ^ 2 * D_x ^ 2) / (μ_d * β₀ * den) ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt ((12 * Lhat ^ 2 * D_x ^ 2) / (β₀ * den)) := by
  intro Lhat den
  have hStep := acAdmm_adaptive_satisfies_stepCond hAdapt
  have hAdapt_copy := hAdapt
  obtain ⟨hμ, hβ0, _, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt_copy
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hden_pos : 0 < den := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hcoef_nonpos :
      5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ ≤ 0 := by
    have heq : 5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁ =
        η 2 * (5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ - 2 * μ_d) / (2 * μ_d * η₁) := by
      field_simp [hμ.ne', hη₁.ne']
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη2_pos.le (by linarith))
      (by positivity)
  have hB_le : max (‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
        ‖x 1 - x 0‖ ^ 2) 0 ≤ D_x ^ 2 / β₀ := by
    refine max_le ?_ (by positivity)
    have hterm : (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
        ‖x 1 - x 0‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos (sq_nonneg _)
    have hsq : ‖x 0 - xStar‖ ^ 2 / β₀ ≤ D_x ^ 2 / β₀ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx0 2) hβ0.le
    linarith
  obtain ⟨hgap, hviol, _, _⟩ := acAdmm_adaptive_bounds hfF hgG hTraj hAdapt hSaddle hk
  have hgap_eq : (12 * Lhat ^ 2) / (μ_d * den) * (D_x ^ 2 / β₀) =
      (12 * Lhat ^ 2 * D_x ^ 2) / (μ_d * β₀ * den) := by
    field_simp [hμ.ne', hβ0.ne', hden_pos.ne']
  have hviol_eq : (12 * Lhat ^ 2) / den * (D_x ^ 2 / β₀) =
      (12 * Lhat ^ 2 * D_x ^ 2) / (β₀ * den) := by
    field_simp [hβ0.ne', hden_pos.ne']
  refine ⟨(hgap.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))).trans_eq hgap_eq, ?_⟩
  have hsq_le : Real.sqrt ((12 * Lhat ^ 2) / den *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2 / (2 * μ_d) - η 2 / η₁) *
          ‖x 1 - x 0‖ ^ 2) 0) ≤
      Real.sqrt ((12 * Lhat ^ 2 * D_x ^ 2) / (β₀ * den)) :=
    Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq hviol_eq)
  linarith

/-- Explicit `K`-only `(ε₁, ε₂)`-optimality iteration complexity for AC-ADMM with
`μ_d = ε₂ / (4 * D_y)` and initial stepsize condition
`5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d`, independent of `‖B‖`. -/
theorem acAdmm_complexity
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_x D_y ε₁ ε₂ : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : 5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hDy_pos : 0 < D_y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) (hyStar : ‖yStar‖ ≤ D_y)
    (hμ_eq : μ_d = ε₂ / (4 * D_y)) {k : ℕ} (hk : 1 ≤ k)
    (hk_iter : max (2 * Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_x / ε₂)
      (Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_x * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂)) ≤ (k : ℝ)) :
    ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ W ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ ε₁ ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε₂ := by
  have hStep := acAdmm_adaptive_satisfies_stepCond hAdapt
  have hAdapt_copy := hAdapt
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt_copy
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hη_nn : ∀ s ∈ Finset.Icc 1 k, 0 ≤ η (s + 1) :=
    fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hfF.1 hη_nn hS_pos (fun s _ ↦ hTraj.x_mem s)
  have hwHat_mem : ergodicIterate η w k ∈ W :=
    ergodicIterate_mem hgG.1 hη_nn hS_pos (fun s _ ↦ hTraj.w_mem s)
  have hDx_nn : 0 ≤ D_x := (norm_nonneg (x 0 - xStar)).trans hx0
  set Lbound := max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖
  have hLb_nn : 0 ≤ Lbound := le_max_of_le_right (norm_nonneg K)
  have hL_sq : (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 ≤ Lbound ^ 2 :=
    pow_le_pow_left₀ (acAdmmMaxOpEst_nonneg _ _ _ _ _ _)
      (acAdmmMaxOpEst_le_max_opNorm hμ hβ1 hη₁ y k) 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hden_ge : α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) :=
    alpha_mul_sq_le_six_mul_add_admm hα1 k
  have hden_pos : 0 < 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) :=
    six_mul_add_alpha_mul_pos hα0 hα1 hk
  obtain ⟨hgap, hviol⟩ := acAdmm_adaptive_bounds_of_init hfF hgG hTraj hAdapt hSaddle hInit hx0 hk
  have hcore_le : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
      (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
      (12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2) := by
    have hnum : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_sq (by positivity))
          (sq_nonneg D_x)) (by positivity)
    have hden_mul : α * β₀ * (k : ℝ) ^ 2 ≤
        β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) := by nlinarith
    exact hnum.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul)
  refine ⟨hxHat_mem, hwHat_mem, ?_, ?_⟩
  · have hgap1 : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
        (48 * Lbound ^ 2 * D_x ^ 2 * D_y) / (α * β₀ * ε₂ * (k : ℝ) ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hcore_le hμ.le
      have hlhs : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) / μ_d =
          (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) := by
        rw [div_div]; congr 1; ring
      have hrhs : (12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2) / μ_d =
          (48 * Lbound ^ 2 * D_x ^ 2 * D_y) / (α * β₀ * ε₂ * (k : ℝ) ^ 2) := by
        rw [hμ_eq]; field_simp [hDy_pos.ne', hε₂.ne']; ring
      rwa [hlhs, hrhs] at hdiv
    refine (hgap.trans hgap1).trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hk2 : Real.sqrt (48 / (α * β₀)) * Lbound * D_x * Real.sqrt D_y /
        Real.sqrt (ε₁ * ε₂) ≤ (k : ℝ) := (le_max_right _ _).trans hk_iter
    have hmul : Real.sqrt (48 / (α * β₀)) * Lbound * D_x * Real.sqrt D_y ≤
        (k : ℝ) * Real.sqrt (ε₁ * ε₂) := (div_le_iff₀ (by positivity)).1 hk2
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hDy_pos.le, Real.sq_sqrt (by positivity)] at hsq
    have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
    have hlhs_eq : α * β₀ * (48 / (α * β₀) * Lbound ^ 2 * D_x ^ 2 * D_y) =
        48 * Lbound ^ 2 * D_x ^ 2 * D_y := by field_simp [hα0.ne', hβ0.ne']
    linarith [show α * β₀ * ((k : ℝ) ^ 2 * (ε₁ * ε₂)) =
      ε₁ * (α * β₀ * ε₂ * (k : ℝ) ^ 2) by ring]
  · have hfirst : 2 * μ_d * ‖yStar‖ ≤ ε₂ / 2 := by
      refine (mul_le_mul_of_nonneg_left hyStar (by positivity : 0 ≤ 2 * μ_d)).trans_eq ?_
      rw [hμ_eq]; field_simp [hDy_pos.ne']; ring
    have hsecond : 2 * Real.sqrt ((12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) ≤ ε₂ / 2 := by
      have hsq_le : 2 * Real.sqrt ((12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_x ^ 2) /
          (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) ≤
          2 * Real.sqrt ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcore_le) zero_le_two
      refine hsq_le.trans ?_
      have hk1 : 2 * Real.sqrt (48 / (α * β₀)) * Lbound * D_x / ε₂ ≤ (k : ℝ) :=
        (le_max_left _ _).trans hk_iter
      have hmul : 2 * Real.sqrt (48 / (α * β₀)) * Lbound * D_x ≤ (k : ℝ) * ε₂ :=
        (div_le_iff₀ hε₂).1 hk1
      have hsq := pow_le_pow_left₀ (by positivity) hmul 2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hinner : 4 * ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) ≤ (ε₂ / 2) ^ 2 := by
        rw [← mul_div_assoc]
        refine (div_le_iff₀ (by positivity)).2 ?_
        have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
        have hlhs_eq : α * β₀ * (2 ^ 2 * (48 / (α * β₀)) * Lbound ^ 2 * D_x ^ 2) =
            192 * Lbound ^ 2 * D_x ^ 2 := by field_simp [hα0.ne', hβ0.ne']; ring
        have hdiv4 : 4 * (12 * Lbound ^ 2 * D_x ^ 2) ≤ (ε₂ / 2) ^ 2 * (α * β₀ * (k : ℝ) ^ 2) := by
          linarith [show α * β₀ * ((k : ℝ) ^ 2 * ε₂ ^ 2) =
            4 * ((ε₂ / 2) ^ 2 * (α * β₀ * (k : ℝ) ^ 2)) by ring]
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₂ / 2),
        show 2 * Real.sqrt ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2)) =
          Real.sqrt (4 * ((12 * Lbound ^ 2 * D_x ^ 2) / (α * β₀ * (k : ℝ) ^ 2))) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]]
      exact Real.sqrt_le_sqrt hinner
    linarith

/-- Balanced specialization of `acAdmm_complexity` with `ε₁ = ε`, `ε₂ = ε / D_y`, and
`μ_d = ε / (4 * D_y ^ 2)`, achieving `O(‖K‖ * D_x * D_y / ε)` iteration complexity independently
of `‖B‖` whenever `μ_d / (4 * (1 - β₀) * η₁) ≤ c ^ 2 * ‖K‖ ^ 2` (`1 ≤ c`). -/
theorem acAdmm_complexity_balanced
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_x D_y ε c : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : 5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hc : 1 ≤ c) (hInitOp : μ_d / (4 * (1 - β₀) * η₁) ≤ c ^ 2 * ‖K‖ ^ 2)
    (hDy_pos : 0 < D_y) (hε : 0 < ε)
    (hx0 : ‖x 0 - xStar‖ ≤ D_x) (hyStar : ‖yStar‖ ≤ D_y)
    (hμ_eq : μ_d = ε / (4 * D_y ^ 2)) {k : ℕ} (hk : 1 ≤ k)
    (hk_iter : 2 * Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε ≤ (k : ℝ)) :
    ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ W ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ ε ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε / D_y := by
  have hDx_nn : 0 ≤ D_x := (norm_nonneg (x 0 - xStar)).trans hx0
  have hc_nn : 0 ≤ c := zero_le_one.trans hc
  have hLb_le : max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ ≤ c * ‖K‖ := by
    refine max_le ?_ (le_mul_of_one_le_left (norm_nonneg K) hc)
    calc Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))
        ≤ Real.sqrt ((c * ‖K‖) ^ 2) := Real.sqrt_le_sqrt (by linarith [mul_pow c ‖K‖ 2])
      _ = c * ‖K‖ := Real.sqrt_sq (mul_nonneg hc_nn (norm_nonneg K))
  have hμ_eq' : μ_d = (ε / D_y) / (4 * D_y) := by
    rw [hμ_eq]; field_simp [hDy_pos.ne']
  refine acAdmm_complexity hfF hgG hTraj hAdapt hSaddle hInit hDy_pos hε
    (div_pos hε hDy_pos) hx0 hyStar hμ_eq' hk ?_
  refine max_le ?_ ?_
  · have h1 : 2 * Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_x / (ε / D_y) ≤
        2 * Real.sqrt (48 / (α * β₀)) * (c * ‖K‖) * D_x / (ε / D_y) := by gcongr
    exact (h1.trans_eq (by field_simp [hDy_pos.ne', hε.ne'])).trans hk_iter
  · have hsqrt_eq : Real.sqrt (ε * (ε / D_y)) = ε / Real.sqrt D_y := by
      rw [mul_div_assoc', ← sq, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le]
    have h2 : Real.sqrt (48 / (α * β₀)) *
        max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_x * Real.sqrt D_y /
          Real.sqrt (ε * (ε / D_y)) ≤
        Real.sqrt (48 / (α * β₀)) * (c * ‖K‖) * D_x * Real.sqrt D_y /
          Real.sqrt (ε * (ε / D_y)) := by gcongr
    have h2_eq : Real.sqrt (48 / (α * β₀)) * (c * ‖K‖) * D_x * Real.sqrt D_y /
        Real.sqrt (ε * (ε / D_y)) =
        Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε := by
      rw [hsqrt_eq]
      have hsqD : (Real.sqrt D_y) ^ 2 = D_y := Real.sq_sqrt hDy_pos.le
      have hsqD_ne : Real.sqrt D_y ≠ 0 := (Real.sqrt_pos.2 hDy_pos).ne'
      field_simp [hε.ne', hsqD_ne]
      rw [hsqD]
    have hhalf : Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε ≤
        2 * Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε := by
      have hnn : 0 ≤ Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε := by positivity
      linarith [show 2 * Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε =
        2 * (Real.sqrt (48 / (α * β₀)) * c * ‖K‖ * D_x * D_y / ε) by ring]
    exact (h2.trans_eq h2_eq).trans (hhalf.trans hk_iter)

end AdaptiveBoundsAndComplexity

/-! ### 3. Parameter-Free Guess-and-Check Procedure for AC-ADMM -/

section GuessAndCheckSchedule

/-- Doubling dual-multiplier norm estimate `\widehat D^{(i)} = \widehat D^{(0)} * 2 ^ i` in the
AC-ADMM guess-and-check outer loop. -/
def acAdmmGuessDHat (Dhat₀ : ℝ) (i : ℕ) : ℝ := Dhat₀ * (2 : ℝ) ^ i

/-- Defining formula for `acAdmmGuessDHat`. -/
theorem acAdmmGuessDHat_def (Dhat₀ : ℝ) (i : ℕ) :
    acAdmmGuessDHat Dhat₀ i = Dhat₀ * (2 : ℝ) ^ i := rfl

/-- Initial value of `acAdmmGuessDHat` at outer loop `i = 0`. -/
@[simp, grind =]
theorem acAdmmGuessDHat_zero (Dhat₀ : ℝ) : acAdmmGuessDHat Dhat₀ 0 = Dhat₀ := by
  simp [acAdmmGuessDHat_def]

/-- Doubling recurrence for `acAdmmGuessDHat`. -/
@[simp, grind =]
theorem acAdmmGuessDHat_succ (Dhat₀ : ℝ) (i : ℕ) :
    acAdmmGuessDHat Dhat₀ (i + 1) = 2 * acAdmmGuessDHat Dhat₀ i := by
  rw [acAdmmGuessDHat_def, acAdmmGuessDHat_def, pow_succ]; ring

/-- Positivity of `acAdmmGuessDHat Dhat₀ i` when `0 < Dhat₀`. -/
theorem acAdmmGuessDHat_pos {Dhat₀ : ℝ} (hDhat₀ : 0 < Dhat₀) (i : ℕ) :
    0 < acAdmmGuessDHat Dhat₀ i := by
  rw [acAdmmGuessDHat_def]; positivity

/-- Dual regularization weight `\mu^{(i)} = \varepsilon_2 / (4 \widehat D^{(i)})` in the
AC-ADMM guess-and-check outer loop. -/
noncomputable def acAdmmGuessMu (Dhat₀ ε₂ : ℝ) (i : ℕ) : ℝ := ε₂ / (4 * acAdmmGuessDHat Dhat₀ i)

/-- Defining formula for `acAdmmGuessMu`. -/
theorem acAdmmGuessMu_def (Dhat₀ ε₂ : ℝ) (i : ℕ) :
    acAdmmGuessMu Dhat₀ ε₂ i = ε₂ / (4 * acAdmmGuessDHat Dhat₀ i) := rfl

/-- Positivity of `acAdmmGuessMu Dhat₀ ε₂ i` when `0 < Dhat₀` and `0 < ε₂`. -/
theorem acAdmmGuessMu_pos {Dhat₀ ε₂ : ℝ} (hDhat₀ : 0 < Dhat₀) (hε₂ : 0 < ε₂) (i : ℕ) :
    0 < acAdmmGuessMu Dhat₀ ε₂ i := by
  rw [acAdmmGuessMu_def]
  exact div_pos hε₂ (mul_pos (by norm_num) (acAdmmGuessDHat_pos hDhat₀ i))

private lemma geom_sum_sqrt_two_admm (n : ℕ) :
    (Real.sqrt 2 - 1) * ∑ i ∈ Finset.range n, (Real.sqrt 2) ^ i = (Real.sqrt 2) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Explicit `K`-only inner-loop iteration upper bound guaranteeing the AC-ADMM guess-and-check
inner stopping criterion, independent of `‖B‖`. -/
noncomputable def acAdmmGuessInnerBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) : ℕ :=
  max 3 ⌈max (4 * Real.sqrt (12 / (α * β₀)) *
      max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / ε₂)
    (Real.sqrt (12 / (α * β₀)) *
      max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / Real.sqrt (μ_d * ε₁))⌉₊

/-- Defining formula for `acAdmmGuessInnerBound`. -/
theorem acAdmmGuessInnerBound_def {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) :
    acAdmmGuessInnerBound K μ_d β₀ α η₁ D_X ε₁ ε₂ =
      max 3 ⌈max (4 * Real.sqrt (12 / (α * β₀)) *
          max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) *
          max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / Real.sqrt (μ_d * ε₁))⌉₊ := rfl

end GuessAndCheckSchedule

section GuessAndCheck

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Computable `K`-only optimality-gap certificate `\mathcal{E}_1(k)` in the AC-ADMM
guess-and-check inner loop, independent of `B`. -/
noncomputable def acAdmmCert₁ (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) : ℝ :=
  (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
    (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))

/-- Defining formula for `acAdmmCert₁`. -/
theorem acAdmmCert₁_def (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) :
    acAdmmCert₁ K μ_d β₀ α η₁ D_X y k =
      (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
        (μ_d * β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) := rfl

/-- Computable `K`-only constraint-violation certificate `\mathcal{E}_2(k)` in the AC-ADMM
guess-and-check inner loop, independent of `B`. -/
noncomputable def acAdmmCert₂ (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) : ℝ :=
  4 * Real.sqrt ((12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
    (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))))

/-- Defining formula for `acAdmmCert₂`. -/
theorem acAdmmCert₂_def (K : E →L[ℝ] F) (μ_d β₀ α η₁ D_X : ℝ) (y : ℕ → F) (k : ℕ) :
    acAdmmCert₂ K μ_d β₀ α η₁ D_X y k =
      4 * Real.sqrt ((12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y k) ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) := rfl

/-- Inner-loop stopping condition for the guess-and-check AC-ADMM procedure at iterate `k`. -/
def IsAcAdmmGuessInnerStop (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) (η : ℕ → ℝ) (x : ℕ → E) (w : ℕ → G) (y : ℕ → F)
    (k : ℕ) : Prop :=
  3 ≤ k ∧
    acAdmmCert₁ K μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
    min ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖
      (acAdmmCert₂ K μ_d β₀ α η₁ D_X y k) ≤ ε₂

/-- Defining formula for `IsAcAdmmGuessInnerStop`. -/
theorem isAcAdmmGuessInnerStop_def (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ) (η : ℕ → ℝ) (x : ℕ → E) (w : ℕ → G) (y : ℕ → F) (k : ℕ) :
    IsAcAdmmGuessInnerStop K B b μ_d β₀ α η₁ D_X ε₁ ε₂ η x w y k =
      (3 ≤ k ∧
        acAdmmCert₁ K μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
        min ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖
          (acAdmmCert₂ K μ_d β₀ α η₁ D_X y k) ≤ ε₂) := rfl

/-- Unfolding characterization of `IsAcAdmmGuessInnerStop`. -/
@[simp, grind =]
theorem isAcAdmmGuessInnerStop_iff {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ} {η : ℕ → ℝ} {x : ℕ → E} {w : ℕ → G} {y : ℕ → F} {k : ℕ} :
    IsAcAdmmGuessInnerStop K B b μ_d β₀ α η₁ D_X ε₁ ε₂ η x w y k ↔
      3 ≤ k ∧
        acAdmmCert₁ K μ_d β₀ α η₁ D_X y k ≤ ε₁ ∧
        min ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖
          (acAdmmCert₂ K μ_d β₀ α η₁ D_X y k) ≤ ε₂ := Iff.rfl

/-- Soundness of termination in the guess-and-check AC-ADMM procedure: if `acAdmmCert₁ ... ≤ ε₁`
and `‖K x̂_k - B ŵ_k + b‖ ≤ ε₂` on a bounded primal domain `X`, then `(x̂_k, ŵ_k) ∈ X × W` is an
`(ε₁, ε₂)`-optimal solution. -/
theorem acAdmm_guess_soundness
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    {xStar : E} {wStar : G} {yStar : F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : 5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X) {k : ℕ} (hk : 1 ≤ k)
    (hcert₁ : acAdmmCert₁ K μ_d β₀ α η₁ D_X y k ≤ ε₁)
    (hfeas : ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε₂) :
    ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ W ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ ε₁ ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε₂ := by
  have hStep := acAdmm_adaptive_satisfies_stepCond hAdapt
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hη_nn : ∀ s ∈ Finset.Icc 1 k, 0 ≤ η (s + 1) :=
    fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hfF.1 hη_nn hS_pos (fun s _ ↦ hTraj.x_mem s)
  have hwHat_mem : ergodicIterate η w k ∈ W :=
    ergodicIterate_mem hgG.1 hη_nn hS_pos (fun s _ ↦ hTraj.w_mem s)
  have hx0 : ‖x 0 - xStar‖ ≤ D_X := hDX (x 0) (hTraj.x_mem 0) xStar hSaddle.fst_mem
  obtain ⟨hgap, _⟩ := acAdmm_adaptive_bounds_of_init hfF hgG hTraj hAdapt hSaddle hInit hx0 hk
  exact ⟨hxHat_mem, hwHat_mem, hgap.trans hcert₁, hfeas⟩

/-- Continuation certificate implication for AC-ADMM: if `acAdmmCert₂ ... ≤ ε₂` while the constraint
violation strictly exceeds `ε₂`, then `acAdmmGuessDHat Dhat₀ i < ‖yStar‖`. -/
theorem acAdmm_guess_continue_implies_lt
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {β₀ α η₁ D_X Dhat₀ ε₂ : ℝ} {i : ℕ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    {xStar : E} {wStar : G} {yStar : F}
    (hTraj : IsAcAdmmTraj X W fF gG K B b (acAdmmGuessMu Dhat₀ ε₂ i) β η τ x xBar w y)
    (hAdapt : IsAcAdmmAdaptiveParam K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α η₁ β η τ y)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : 5 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * acAdmmGuessMu Dhat₀ ε₂ i)
    (hDhat₀ : 0 < Dhat₀) (hε₂ : 0 < ε₂)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X) {k : ℕ} (hk : 1 ≤ k)
    (hcert₂ : acAdmmCert₂ K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α η₁ D_X y k ≤ ε₂)
    (hviol : ε₂ < ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖) :
    ε₂ / 2 < 2 * acAdmmGuessMu Dhat₀ ε₂ i * ‖yStar‖ ∧ acAdmmGuessDHat Dhat₀ i < ‖yStar‖ := by
  have hx0 : ‖x 0 - xStar‖ ≤ D_X := hDX (x 0) (hTraj.x_mem 0) xStar hSaddle.fst_mem
  obtain ⟨_, hbound⟩ := acAdmm_adaptive_bounds_of_init hfF hgG hTraj hAdapt hSaddle hInit hx0 hk
  rw [acAdmmCert₂_def] at hcert₂
  have hlt1 : ε₂ / 2 < 2 * acAdmmGuessMu Dhat₀ ε₂ i * ‖yStar‖ := by linarith
  refine ⟨hlt1, ?_⟩
  have hDi_pos : 0 < acAdmmGuessDHat Dhat₀ i := acAdmmGuessDHat_pos hDhat₀ i
  have hrhs : 2 * acAdmmGuessMu Dhat₀ ε₂ i * ‖yStar‖ =
      (ε₂ / 2) * (‖yStar‖ / acAdmmGuessDHat Dhat₀ i) := by
    rw [acAdmmGuessMu_def]; field_simp [hDi_pos.ne']; ring
  rw [hrhs] at hlt1
  have hdiv : 1 < ‖yStar‖ / acAdmmGuessDHat Dhat₀ i := by nlinarith [div_pos hε₂ zero_lt_two]
  exact (one_lt_div hDi_pos).1 hdiv

/-- Finite inner-loop termination of the guess-and-check AC-ADMM procedure: for every outer loop
parameter `μ_d > 0`, there exists `k ≥ 3` bounded above by the `K`-only bound
`acAdmmGuessInnerBound` satisfying `IsAcAdmmGuessInnerStop`. -/
theorem acAdmm_guess_inner_terminates {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ : ℝ} (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) (hDX_nn : 0 ≤ D_X) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (η : ℕ → ℝ) (x : ℕ → E) (w : ℕ → G) (y : ℕ → F) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ acAdmmGuessInnerBound K μ_d β₀ α η₁ D_X ε₁ ε₂ ∧
      IsAcAdmmGuessInnerStop K B b μ_d β₀ α η₁ D_X ε₁ ε₂ η x w y k := by
  set kMax := acAdmmGuessInnerBound K μ_d β₀ α η₁ D_X ε₁ ε₂
  have hkMax3 : 3 ≤ kMax := le_max_left 3 _
  have hkMax1 : 1 ≤ kMax := by omega
  have hkMax_pos : (0 : ℝ) < (kMax : ℝ) := by positivity
  set Lbound := max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖
  have hLb_nn : 0 ≤ Lbound := le_max_of_le_right (norm_nonneg K)
  have hL_sq : (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 ≤ Lbound ^ 2 :=
    pow_le_pow_left₀ (acAdmmMaxOpEst_nonneg _ _ _ _ _ _)
      (acAdmmMaxOpEst_le_max_opNorm hμ hβ1 hη₁ y kMax) 2
  have hden_ge : α * (kMax : ℝ) ^ 2 ≤ 6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3) :=
    alpha_mul_sq_le_six_mul_add_admm hα1 kMax
  have hden_pos : 0 < 6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3) :=
    six_mul_add_alpha_mul_pos hα0 hα1 hkMax1
  have hkMax_ge_ceil :
      max (4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁)) ≤ (kMax : ℝ) := by
    have hle : ⌈max (4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂)
        (Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁))⌉₊ ≤ kMax :=
      le_max_right 3 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hcore_le : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 * D_X ^ 2) /
      (β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) ≤
      (12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (kMax : ℝ) ^ 2) := by
    have hnum : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_X ^ 2) /
        (β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_sq (by positivity))
          (sq_nonneg D_X)) (by positivity)
    have hden_mul : α * β₀ * (kMax : ℝ) ^ 2 ≤
        β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3)) := by nlinarith
    exact hnum.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul)
  have hcert₁ : acAdmmCert₁ K μ_d β₀ α η₁ D_X y kMax ≤ ε₁ := by
    rw [acAdmmCert₁_def]
    have hdiv : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 * D_X ^ 2) /
        (μ_d * β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) ≤
        (12 * Lbound ^ 2 * D_X ^ 2) / (μ_d * α * β₀ * (kMax : ℝ) ^ 2) := by
      have h := div_le_div_of_nonneg_right hcore_le hμ.le
      have hl : (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 * D_X ^ 2) /
          (β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) / μ_d =
          (12 * (acAdmmMaxOpEst K μ_d β₀ η₁ y kMax) ^ 2 * D_X ^ 2) /
          (μ_d * β₀ * (6 * (kMax : ℝ) + α * (kMax : ℝ) * ((kMax : ℝ) - 3))) := by
        rw [div_div]; congr 1; ring
      have hr : (12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (kMax : ℝ) ^ 2) / μ_d =
          (12 * Lbound ^ 2 * D_X ^ 2) / (μ_d * α * β₀ * (kMax : ℝ) ^ 2) := by
        rw [div_div]; congr 1; ring
      rwa [hl, hr] at h
    refine hdiv.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hk2 : Real.sqrt (12 / (α * β₀)) * Lbound * D_X / Real.sqrt (μ_d * ε₁) ≤ (kMax : ℝ) :=
      (le_max_right _ _).trans hkMax_ge_ceil
    have hmul : Real.sqrt (12 / (α * β₀)) * Lbound * D_X ≤ (kMax : ℝ) * Real.sqrt (μ_d * ε₁) :=
      (div_le_iff₀ (by positivity)).1 hk2
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at hsq
    have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
    have hlhs_eq : α * β₀ * (12 / (α * β₀) * Lbound ^ 2 * D_X ^ 2) =
        12 * Lbound ^ 2 * D_X ^ 2 := by field_simp [hα0.ne', hβ0.ne']
    linarith [show α * β₀ * ((kMax : ℝ) ^ 2 * (μ_d * ε₁)) =
      ε₁ * (μ_d * α * β₀ * (kMax : ℝ) ^ 2) by ring]
  have hcert₂ : acAdmmCert₂ K μ_d β₀ α η₁ D_X y kMax ≤ ε₂ := by
    rw [acAdmmCert₂_def]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcore_le) (by norm_num)).trans ?_
    have hk1_le : 4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X / ε₂ ≤ (kMax : ℝ) :=
      (le_max_left _ _).trans hkMax_ge_ceil
    have hmul : 4 * Real.sqrt (12 / (α * β₀)) * Lbound * D_X ≤ (kMax : ℝ) * ε₂ :=
      (div_le_iff₀ hε₂).1 hk1_le
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hinner : 16 * ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (kMax : ℝ) ^ 2)) ≤ ε₂ ^ 2 := by
      rw [← mul_div_assoc]
      refine (div_le_iff₀ (by positivity)).2 ?_
      have hmul_ab := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * β₀)
      have hlhs_eq : α * β₀ * (4 ^ 2 * (12 / (α * β₀)) * Lbound ^ 2 * D_X ^ 2) =
          16 * (12 * Lbound ^ 2 * D_X ^ 2) := by field_simp [hα0.ne', hβ0.ne']; ring
      linarith [show α * β₀ * ((kMax : ℝ) ^ 2 * ε₂ ^ 2) =
        ε₂ ^ 2 * (α * β₀ * (kMax : ℝ) ^ 2) by ring]
    rw [← Real.sqrt_sq hε₂.le,
      show 4 * Real.sqrt ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (kMax : ℝ) ^ 2)) =
        Real.sqrt (16 * ((12 * Lbound ^ 2 * D_X ^ 2) / (α * β₀ * (kMax : ℝ) ^ 2))) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
          show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hinner
  exact ⟨kMax, hkMax3, le_rfl, hkMax3, hcert₁, (min_le_right _ _).trans hcert₂⟩

omit [CompleteSpace E] [CompleteSpace F] in
private lemma acAdmmGuessInnerBound_cast_le {K : E →L[ℝ] F}
    {μ_d β₀ α η₁ D_X ε₁ ε₂ L : ℝ} (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hα0 : 0 < α)
    (hDX_nn : 0 ≤ D_X) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL : max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ ≤ L) :
    ((acAdmmGuessInnerBound K μ_d β₀ α η₁ D_X ε₁ ε₂ : ℕ) : ℝ) ≤
      3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂ +
        Real.sqrt (12 / (α * β₀)) * L * D_X / Real.sqrt (μ_d * ε₁) := by
  rw [acAdmmGuessInnerBound_def]
  set a := 4 * Real.sqrt (12 / (α * β₀)) *
    max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / ε₂
  set b' := Real.sqrt (12 / (α * β₀)) *
    max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ * D_X / Real.sqrt (μ_d * ε₁)
  have hLb_nn : 0 ≤ max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖K‖ :=
    le_max_of_le_right (norm_nonneg K)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hb_nn : 0 ≤ b' := by dsimp only [b']; positivity
  have hm_nn : 0 ≤ max a b' := le_max_of_le_left ha_nn
  have hceil : (⌈max a b'⌉₊ : ℝ) ≤ max a b' + 1 := (Nat.ceil_lt_add_one hm_nn).le
  have hmax_ab : max a b' ≤ a + b' :=
    max_le (le_add_of_nonneg_right hb_nn) (le_add_of_nonneg_left ha_nn)
  have hmax_cast : ((max 3 ⌈max a b'⌉₊ : ℕ) : ℝ) ≤ 3 + (a + b') := by
    rw [Nat.cast_max, Nat.cast_ofNat]
    refine max_le (by linarith) ?_
    linarith
  have ha_le : a ≤ 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂ := by dsimp only [a]; gcongr
  have hb_le : b' ≤ Real.sqrt (12 / (α * β₀)) * L * D_X / Real.sqrt (μ_d * ε₁) := by
    dsimp only [b']; gcongr
  linarith

/-- Outer termination, multiplier-norm bound, `(ε₁, ε₂)`-optimality, and total `K`-only iteration
complexity of the guess-and-check AC-ADMM procedure on a bounded primal domain `X`. -/
theorem acAdmm_guess_outer_terminates_and_complexity
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {β₀ α D_X Dhat₀ D_y ε₁ ε₂ L : ℝ} {η₁ : ℕ → ℝ}
    {β η τ : ℕ → ℕ → ℝ} {x xBar : ℕ → ℕ → E} {w : ℕ → ℕ → G} {y : ℕ → ℕ → F}
    {xStar : E} {wStar : G} {yStar : F}
    (hTraj : ∀ i, IsAcAdmmTraj X W fF gG K B b (acAdmmGuessMu Dhat₀ ε₂ i)
      (β i) (η i) (τ i) (x i) (xBar i) (w i) (y i))
    (hAdapt : ∀ i, IsAcAdmmAdaptiveParam K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i)
      (β i) (η i) (τ i) (y i))
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hInit : ∀ i, 5 * (localOpNormEst K (y i 0) (y i 1)) ^ 2 * η₁ i ≤
      2 * acAdmmGuessMu Dhat₀ ε₂ i)
    (hDX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖x₁ - x₂‖ ≤ D_X)
    (hDhat₀_pos : 0 < Dhat₀) (hDhat₀_le : Dhat₀ ≤ ‖yStar‖) (hyStar_le : ‖yStar‖ ≤ D_y)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL : ∀ i, max (Real.sqrt (acAdmmGuessMu Dhat₀ ε₂ i / (4 * (1 - β₀) * η₁ i))) ‖K‖ ≤ L) :
    ∃ iStar : ℕ, ∃ kHat : ℕ → ℕ,
      (∀ i, IsAcAdmmGuessInnerStop K B b (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
          (η i) (x i) (w i) (y i) (kHat i) ∧
        ∀ k, 3 ≤ k → k < kHat i →
          ¬ IsAcAdmmGuessInnerStop K B b (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
            (η i) (x i) (w i) (y i) k) ∧
      (∀ i < iStar, ε₂ < ‖K (ergodicIterate (η i) (x i) (kHat i)) -
        B (ergodicIterate (η i) (w i) (kHat i)) + b‖) ∧
      acAdmmGuessDHat Dhat₀ iStar ≤ 2 * D_y ∧
      (2 : ℝ) ^ iStar ≤ 2 * D_y / Dhat₀ ∧
      ergodicIterate (η iStar) (x iStar) (kHat iStar) ∈ X ∧
      ergodicIterate (η iStar) (w iStar) (kHat iStar) ∈ W ∧
      fF (ergodicIterate (η iStar) (x iStar) (kHat iStar)) +
        gG (ergodicIterate (η iStar) (w iStar) (kHat iStar)) - (fF xStar + gG wStar) ≤ ε₁ ∧
      ‖K (ergodicIterate (η iStar) (x iStar) (kHat iStar)) -
        B (ergodicIterate (η iStar) (w iStar) (kHat iStar)) + b‖ ≤ ε₂ ∧
      ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
        (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) * ((iStar + 1 : ℕ) : ℝ) +
          4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
            Real.sqrt (ε₁ * ε₂) := by
  classical
  obtain ⟨_, hβ0, hβ_le, hα0, hα1, _, _, _, _, _⟩ := hAdapt 0
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hDX_nn : 0 ≤ D_X := by
    simpa only [sub_self, norm_zero] using hDX xStar hSaddle.fst_mem xStar hSaddle.fst_mem
  have hDy_pos : 0 < D_y := lt_of_lt_of_le hDhat₀_pos (hDhat₀_le.trans hyStar_le)
  have hL_nn : 0 ≤ L := (le_max_of_le_right (norm_nonneg K)).trans (hL 0)
  have hinner_ex : ∀ i : ℕ, ∃ k : ℕ,
      IsAcAdmmGuessInnerStop K B b (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
        (η i) (x i) (w i) (y i) k := fun i ↦ by
    obtain ⟨hμi, _, _, _, _, hη₁i, _, _, _, _⟩ := hAdapt i
    obtain ⟨k, _, _, hstop⟩ := acAdmm_guess_inner_terminates (K := K) (B := B) (b := b)
      hμi hβ0 hβ1 hα0 hα1 hη₁i hDX_nn hε₁ hε₂ (η i) (x i) (w i) (y i)
    exact ⟨k, hstop⟩
  let kHat : ℕ → ℕ := fun i ↦ Nat.find (hinner_ex i)
  have hkHat_spec : ∀ i, IsAcAdmmGuessInnerStop K B b (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X
      ε₁ ε₂ (η i) (x i) (w i) (y i) (kHat i) := fun i ↦ Nat.find_spec (hinner_ex i)
  have hkHat_min : ∀ i k, k < kHat i →
      ¬ IsAcAdmmGuessInnerStop K B b (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂
        (η i) (x i) (w i) (y i) k := fun i k hk ↦ Nat.find_min (hinner_ex i) hk
  have hkHat_le_bnd : ∀ i, kHat i ≤
      acAdmmGuessInnerBound K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂ := fun i ↦ by
    obtain ⟨hμi, _, _, _, _, hη₁i, _, _, _, _⟩ := hAdapt i
    obtain ⟨k, _, hk_le, hstop⟩ := acAdmm_guess_inner_terminates (K := K) (B := B) (b := b)
      hμi hβ0 hβ1 hα0 hα1 hη₁i hDX_nn hε₁ hε₂ (η i) (x i) (w i) (y i)
    exact (Nat.find_min' (hinner_ex i) hstop).trans hk_le
  have hcont_lt : ∀ i,
      ε₂ < ‖K (ergodicIterate (η i) (x i) (kHat i)) -
        B (ergodicIterate (η i) (w i) (kHat i)) + b‖ →
      acAdmmGuessDHat Dhat₀ i < ‖yStar‖ := fun i hviol ↦ by
    obtain ⟨hk3, _, hmin⟩ := hkHat_spec i
    have hcert₂ : acAdmmCert₂ K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X (y i) (kHat i) ≤ ε₂ := by
      rcases min_le_iff.1 hmin with hle | hle
      · linarith
      · exact hle
    exact (acAdmm_guess_continue_implies_lt hfF hgG (hTraj i) (hAdapt i) hSaddle (hInit i)
      hDhat₀_pos hε₂ hDX (by omega) hcert₂ hviol).2
  have houter_ex : ∃ i : ℕ,
      ‖K (ergodicIterate (η i) (x i) (kHat i)) -
        B (ergodicIterate (η i) (w i) (kHat i)) + b‖ ≤ ε₂ := by
    obtain ⟨i₀, hi₀⟩ := exists_nat_gt (‖yStar‖ / Dhat₀)
    have hpow : (i₀ : ℝ) ≤ (2 : ℝ) ^ i₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := i₀)).le
    have hge : ‖yStar‖ ≤ acAdmmGuessDHat Dhat₀ i₀ := by
      rw [acAdmmGuessDHat_def]
      have h1 : ‖yStar‖ < Dhat₀ * (i₀ : ℝ) := by
        have := (div_lt_iff₀ hDhat₀_pos).1 hi₀; linarith
      exact h1.le.trans (mul_le_mul_of_nonneg_left hpow hDhat₀_pos.le)
    refine ⟨i₀, ?_⟩
    by_contra hnot
    push Not at hnot
    linarith [hcont_lt i₀ hnot]
  let iStar : ℕ := Nat.find houter_ex
  have hiStar_feas :
      ‖K (ergodicIterate (η iStar) (x iStar) (kHat iStar)) -
        B (ergodicIterate (η iStar) (w iStar) (kHat iStar)) + b‖ ≤ ε₂ :=
    Nat.find_spec houter_ex
  have hiStar_min : ∀ i < iStar,
      ε₂ < ‖K (ergodicIterate (η i) (x i) (kHat i)) -
        B (ergodicIterate (η i) (w i) (kHat i)) + b‖ := by
    intro i hi
    have h := Nat.find_min houter_ex hi
    push Not at h
    exact h
  have hDhat_le_2y : acAdmmGuessDHat Dhat₀ iStar ≤ 2 * ‖yStar‖ := by
    cases hEq : iStar with
    | zero => rw [acAdmmGuessDHat_zero]; linarith [norm_nonneg yStar]
    | succ m =>
      rw [acAdmmGuessDHat_succ]
      have hlt := hcont_lt m (hiStar_min m (by omega))
      linarith
  have hDhat_le_2Dy : acAdmmGuessDHat Dhat₀ iStar ≤ 2 * D_y := hDhat_le_2y.trans (by linarith)
  have hpow_le : (2 : ℝ) ^ iStar ≤ 2 * D_y / Dhat₀ := by
    rw [le_div_iff₀ hDhat₀_pos, mul_comm]; exact hDhat_le_2Dy
  obtain ⟨hxMem, hwMem, hgap, hfeas⟩ := acAdmm_guess_soundness hfF hgG (hTraj iStar) (hAdapt iStar)
    hSaddle (hInit iStar) hDX (by have := (hkHat_spec iStar).1; omega)
    (hkHat_spec iStar).2.1 hiStar_feas
  have hsum_le : ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
      (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) * ((iStar + 1 : ℕ) : ℝ) +
        4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂) := by
    have hterm : ∀ i : ℕ, (kHat i : ℝ) ≤
        (3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) +
          (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
            (Real.sqrt 2) ^ i := fun i ↦ by
      have hcast_le : (kHat i : ℝ) ≤
          ((acAdmmGuessInnerBound K (acAdmmGuessMu Dhat₀ ε₂ i) β₀ α (η₁ i) D_X ε₁ ε₂ : ℕ) : ℝ) :=
        by exact_mod_cast hkHat_le_bnd i
      have hbnd := acAdmmGuessInnerBound_cast_le
        (acAdmmGuessMu_pos hDhat₀_pos hε₂ i) hβ0 hα0 hDX_nn hε₁ hε₂ (hL i)
      refine (hcast_le.trans hbnd).trans_eq ?_
      have hsqrt_mu : Real.sqrt (acAdmmGuessMu Dhat₀ ε₂ i * ε₁) =
          Real.sqrt (ε₁ * ε₂) / (2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i) := by
        have hpos_r : 0 < 2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i := by positivity
        have hsq_eq : (2 * Real.sqrt Dhat₀ * (Real.sqrt 2) ^ i) ^ 2 =
            4 * acAdmmGuessDHat Dhat₀ i := by
          rw [acAdmmGuessDHat_def, mul_pow, mul_pow, Real.sq_sqrt hDhat₀_pos.le,
            ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt zero_le_two]; ring
        rw [acAdmmGuessMu_def, div_mul_eq_mul_div, mul_comm ε₂ ε₁,
          Real.sqrt_div (by positivity), ← hsq_eq, Real.sqrt_sq hpos_r.le]
      rw [hsqrt_mu]
      have h1 : Real.sqrt (ε₁ * ε₂) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hε₁ hε₂)).ne'
      field_simp [h1]
    have hsum1 : ∑ i ∈ Finset.range (iStar + 1), (kHat i : ℝ) ≤
        ∑ i ∈ Finset.range (iStar + 1),
          ((3 + 4 * Real.sqrt (12 / (α * β₀)) * L * D_X / ε₂) +
            (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
              (Real.sqrt 2) ^ i) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm ((iStar + 1 : ℕ) : ℝ), ← Finset.mul_sum] at hsum1
    have hgeom : ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i ≤
        (Real.sqrt 2 + 1) * Real.sqrt 2 * (Real.sqrt 2) ^ iStar := by
      have hmul_id : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
        nlinarith [Real.sq_sqrt zero_le_two]
      have hg := geom_sum_sqrt_two_admm (iStar + 1)
      have hsum_eq : ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i =
          (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (iStar + 1) - 1) := by
        calc ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i
            = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) *
                ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i := by rw [hmul_id, one_mul]
          _ = (Real.sqrt 2 + 1) *
                ((Real.sqrt 2 - 1) * ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i) := by ring
          _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (iStar + 1) - 1) := by rw [hg]
      rw [hsum_eq, pow_succ]
      nlinarith [show 0 < Real.sqrt 2 + 1 by positivity]
    have hsqrt_pow : Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar ≤ Real.sqrt 2 * Real.sqrt D_y := by
      have hsq_lhs : (Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar) ^ 2 =
          acAdmmGuessDHat Dhat₀ iStar := by
        rw [acAdmmGuessDHat_def, mul_pow, Real.sq_sqrt hDhat₀_pos.le,
          ← pow_mul, mul_comm iStar 2, pow_mul, Real.sq_sqrt zero_le_two]
      have hsq_rhs : (Real.sqrt 2 * Real.sqrt D_y) ^ 2 = 2 * D_y := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hDy_pos.le]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt D_y), hsq_lhs, hsq_rhs]
      exact Real.sqrt_le_sqrt hDhat_le_2Dy
    have hgeom_mul :
        (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ / Real.sqrt (ε₁ * ε₂)) *
          ∑ i ∈ Finset.range (iStar + 1), (Real.sqrt 2) ^ i ≤
        4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
          Real.sqrt (ε₁ * ε₂) := by
      have h1 := mul_le_mul_of_nonneg_left hgeom
        (by positivity : 0 ≤ 2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ /
          Real.sqrt (ε₁ * ε₂))
      have h2 : (2 * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt Dhat₀ /
            Real.sqrt (ε₁ * ε₂)) *
            ((Real.sqrt 2 + 1) * Real.sqrt 2 * (Real.sqrt 2) ^ iStar) =
          (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
            Real.sqrt (ε₁ * ε₂)) * (Real.sqrt Dhat₀ * (Real.sqrt 2) ^ iStar) := by ring
      have h3 := mul_le_mul_of_nonneg_left hsqrt_pow
        (by positivity : 0 ≤ 2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) *
          L * D_X / Real.sqrt (ε₁ * ε₂))
      have h4 : (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
            Real.sqrt (ε₁ * ε₂)) * (Real.sqrt 2 * Real.sqrt D_y) =
          4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
            Real.sqrt (ε₁ * ε₂) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc (2 * (Real.sqrt 2 + 1) * Real.sqrt 2 * Real.sqrt (12 / (α * β₀)) * L * D_X /
              Real.sqrt (ε₁ * ε₂)) * (Real.sqrt 2 * Real.sqrt D_y)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 + 1) *
                Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y / Real.sqrt (ε₁ * ε₂) := by
              ring
          _ = 4 * (Real.sqrt 2 + 1) * Real.sqrt (12 / (α * β₀)) * L * D_X * Real.sqrt D_y /
                Real.sqrt (ε₁ * ε₂) := by rw [hsq2]; ring
      exact h1.trans ((h2.trans_le h3).trans_eq h4)
    linarith
  exact ⟨iStar, kHat, fun i ↦ ⟨hkHat_spec i, fun k _ hk ↦ hkHat_min i k hk⟩,
    hiStar_min, hDhat_le_2Dy, hpow_le, hxMem, hwMem, hgap, hfeas, hsum_le⟩

end GuessAndCheck

end Papers.arxiv_2410_01979
