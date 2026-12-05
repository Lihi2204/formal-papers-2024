module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.FirstOrder.HeavyBallFlow
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_05293.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# From Discrete Momentum Gradient Descent to Continuous Momentum Gradient Flow

This module formalizes Section 2 ("From Discrete to Continuous"), Appendix A (central-difference
discretisation), and Section 3 Proposition 2 (Alvarez 2000 least-squares implicit bias of momentum
gradient flow) from Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), built directly on
`Optimization.heavyBallStep`, `Optimization.heavyBallIter`, `Optimization.IsHeavyBallFlow`, and
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 2 (`MGD(γ, β)`, `MGF(λ)`, Proposition 1, Corollary 1)**: `IsMGDTrajectory`,
  `isMGDTrajectory_iff_heavyBallStep`, `IsMGDTrajectory.eq_heavyBallIter`, `IsMGFDiscretisation`,
  `mgfLambda`, `mgfStepSize`, `mgfInitialVelocity`, `prop_discretisation`, `accelGamma`,
  `accelBeta`, `accelBeta_two_sub_sq`, `accelBeta_sub_rpow_isBigO`, `cor_speedup`.
- **Appendix A (central-difference discretisation)**: `IsMGFCentralDiscretisation`,
  `centralMgfLambda`, `isMGFCentralDiscretisation_iff_isMGDTrajectory_of_eps`,
  `isMGFCentralDiscretisation_iff_isMGDTrajectory`, `centralMgfLambda_div_mgfLambda`,
  `tendsto_centralMgfLambda_ratio`.
- **Section 3 Proposition 2 (least-squares MGF convergence & implicit bias)**:
  `leastSquaresMGF_inner_add_smul_deriv_eq`, `leastSquaresMGF_inner_orthogonal_eq`,
  `leastSquaresMGF_bounded`, `prop_alvarez_pythagoras`, `prop_alvarez_least_squares_mgf`.

## Source correspondence

- Section 2, Eq. `\label{mgd}`: `IsMGDTrajectory`, `isMGDTrajectory_iff_heavyBallStep`,
  `IsMGDTrajectory.eq_heavyBallIter`.
- Section 2, Eqs. `\label{mgf:ab}` and `\label{mgf:lambda}`: `Optimization.IsHeavyBallFlowAB`,
  `Optimization.IsHeavyBallFlow`, `Optimization.IsHeavyBallFlowAB.timeRescale`,
  `Optimization.IsHeavyBallFlow.sqrtLambdaRescale`.
- Section 2, Eq. `\label{mgf:discretisation}` and Proposition 1:
  `IsMGFDiscretisation`, `mgfLambda`, `mgfStepSize`, `mgfInitialVelocity`, `prop_discretisation`.
- Section 2, Corollary 1: `accelGamma`, `accelBeta`,
  `accelBeta_two_sub_sq`, `accelBeta_sub_rpow_isBigO`, `cor_speedup`.
- Appendix A (`\label{app:sec:notations}`, lines 39–60): `IsMGFCentralDiscretisation`,
  `centralMgfLambda`, `isMGFCentralDiscretisation_iff_isMGDTrajectory`,
  `centralMgfLambda_div_mgfLambda`, `tendsto_centralMgfLambda_ratio`.
- Section 3 (`\label{mgf_dln}`, lines 11–19), Proposition (\cite{alvarez_convex_heavy_ball}):
  `leastSquaresMGF_inner_add_smul_deriv_eq`, `leastSquaresMGF_bounded`, `prop_alvarez_pythagoras`,
  `prop_alvarez_least_squares_mgf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05293

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Section 2: Momentum Gradient Descent and Finite-Difference Discretisations -/

section Discretisation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Predicate asserting that `w : ℕ → E` follows momentum gradient descent `\ref{mgd}` with
step size `γ`, momentum parameter `β`, and gradient map `gradF`:
$w_{k+1} = w_k - \gamma \nabla F(w_k) + \beta (w_k - w_{k-1})$ for all $k \ge 1$. -/
def IsMGDTrajectory (gradF : E → E) (γ β : ℝ) (w : ℕ → E) : Prop :=
  ∀ k ≥ 1, w (k + 1) = w k - γ • gradF (w k) + β • (w k - w (k - 1))

theorem isMGDTrajectory_def (gradF : E → E) (γ β : ℝ) (w : ℕ → E) :
    IsMGDTrajectory gradF γ β w ↔
      ∀ k ≥ 1, w (k + 1) = w k - γ • gradF (w k) + β • (w k - w (k - 1)) := by rfl

@[simp, grind =]
theorem isMGDTrajectory_iff (gradF : E → E) (γ β : ℝ) (w : ℕ → E) :
    IsMGDTrajectory gradF γ β w ↔
      ∀ k ≥ 1, w (k + 1) = w k - γ • gradF (w k) + β • (w k - w (k - 1)) := by rfl

theorem isMGDTrajectory_iff_heavyBallStep (gradF : E → E) (γ β : ℝ) (w : ℕ → E) :
    IsMGDTrajectory gradF γ β w ↔
      ∀ k ≥ 1, (w (k + 1), w k) = Optimization.heavyBallStep gradF γ β (w k, w (k - 1)) := by
  simp [IsMGDTrajectory, Optimization.heavyBallStep_def]

theorem IsMGDTrajectory.eq_heavyBallIter {gradF : E → E} {γ β : ℝ} {w : ℕ → E}
    (hw : IsMGDTrajectory gradF γ β w) (k : ℕ) :
    w (k + 1) = Optimization.heavyBallIter gradF γ β (w 1) (w 0) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · simpa [Optimization.heavyBallIter_one] using hw 1 le_rfl
    · have hk := hw (m + 2) (by omega)
      rw [Optimization.heavyBallIter_succ_succ, ← ih (m + 1) (by omega), ← ih m (by omega)]
      exact hk

theorem isMGDTrajectory_heavyBallIter (gradF : E → E) (γ β : ℝ) (w₀ w₁ : E) :
    IsMGDTrajectory gradF γ β
      (fun k ↦ match k with
        | 0 => w₀
        | j + 1 => Optimization.heavyBallIter gradF γ β w₁ w₀ j) := by
  intro k hk
  rcases Nat.exists_eq_add_of_le' hk with ⟨_ | m, rfl⟩
  · simp [Optimization.heavyBallIter_one]
  · simp

/-- Second-order central / first-order backward finite-difference discretisation
`\eqref{mgf:discretisation}` of momentum gradient flow `MGF(lam)` with discretisation step `ε`:
$\lambda \frac{w_{k+1} - 2 w_k + w_{k-1}}{\varepsilon^2} + \frac{w_k - w_{k-1}}{\varepsilon}
  + \nabla F(w_k) = 0$ for all $k \ge 1$. -/
def IsMGFDiscretisation (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) : Prop :=
  ∀ k ≥ 1,
    (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
      ε⁻¹ • (w k - w (k - 1)) + gradF (w k) = 0

theorem isMGFDiscretisation_def (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) :
    IsMGFDiscretisation gradF lam ε w ↔
      ∀ k ≥ 1,
        (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
          ε⁻¹ • (w k - w (k - 1)) + gradF (w k) = 0 := by rfl

@[simp, grind =]
theorem isMGFDiscretisation_iff (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) :
    IsMGFDiscretisation gradF lam ε w ↔
      ∀ k ≥ 1,
        (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
          ε⁻¹ • (w k - w (k - 1)) + gradF (w k) = 0 := by rfl

/-- Continuous MGF parameter $\lambda = \frac{\gamma}{(1 - \beta)^2}$. -/
noncomputable def mgfLambda (γ β : ℝ) : ℝ := γ / (1 - β) ^ 2

theorem mgfLambda_def (γ β : ℝ) : mgfLambda γ β = γ / (1 - β) ^ 2 := by rfl

theorem mgfLambda_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : β < 1) : 0 < mgfLambda γ β :=
  div_pos hγ (sq_pos_of_pos (sub_pos.mpr hβ))

/-- Finite-difference discretisation step size $\varepsilon = \frac{\gamma}{1 - \beta}$. -/
noncomputable def mgfStepSize (γ β : ℝ) : ℝ := γ / (1 - β)

theorem mgfStepSize_def (γ β : ℝ) : mgfStepSize γ β = γ / (1 - β) := by rfl

theorem mgfStepSize_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : β < 1) : 0 < mgfStepSize γ β :=
  div_pos hγ (sub_pos.mpr hβ)

/-- Initial velocity $\dot{w}_0 = \frac{w_1 - w_0}{\sqrt{\lambda \gamma}}$ aligning
`MGF(λ)` with two-point MGD initialisation `(w₀, w₁)`. -/
noncomputable def mgfInitialVelocity (γ β : ℝ) (w₀ w₁ : E) : E :=
  (1 / √(mgfLambda γ β * γ)) • (w₁ - w₀)

theorem mgfInitialVelocity_def (γ β : ℝ) (w₀ w₁ : E) :
    mgfInitialVelocity γ β w₀ w₁ = (1 / √(mgfLambda γ β * γ)) • (w₁ - w₀) := by rfl

@[simp, grind =]
theorem mgfInitialVelocity_self (γ β : ℝ) (w₀ : E) : mgfInitialVelocity γ β w₀ w₀ = 0 := by
  simp [mgfInitialVelocity_def]

theorem sqrt_mgfLambda_mul_gamma {γ β : ℝ} (hγ : 0 < γ) (hβ : β < 1) :
    √(mgfLambda γ β * γ) = mgfStepSize γ β := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  have hsq : mgfLambda γ β * γ = (mgfStepSize γ β) ^ 2 := by
    rw [mgfLambda_def, mgfStepSize_def]; field_simp [h1.ne']
  rw [hsq, Real.sqrt_sq (mgfStepSize_pos hγ hβ).le]

theorem mgfInitialVelocity_eq_smul_mgfStepSize {γ β : ℝ} (hγ : 0 < γ) (hβ : β < 1) (w₀ w₁ : E) :
    mgfInitialVelocity γ β w₀ w₁ = (1 / mgfStepSize γ β) • (w₁ - w₀) := by
  rw [mgfInitialVelocity_def, sqrt_mgfLambda_mul_gamma hγ hβ]

private lemma mgfDiscretisation_step_iff {lam ε : ℝ} (hlam : lam ≠ 0) (hε : ε ≠ 0)
    (a b p g : E) :
    (lam / ε ^ 2) • (a - (2 : ℝ) • b + p) + ε⁻¹ • (b - p) + g = 0 ↔
      a = b - (ε ^ 2 / lam) • g + (1 - ε / lam) • (b - p) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hc : lam / ε ^ 2 ≠ 0 := div_ne_zero hlam hε2
  constructor
  · intro h
    have hs := congrArg ((ε ^ 2 / lam) • ·) h
    rw [smul_zero] at hs
    have hrew : (ε ^ 2 / lam) • ((lam / ε ^ 2) • (a - (2 : ℝ) • b + p) +
        ε⁻¹ • (b - p) + g) = a - (b - (ε ^ 2 / lam) • g + (1 - ε / lam) • (b - p)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul,
        show (ε ^ 2 / lam) * (lam / ε ^ 2) = 1 by field_simp [hlam, hε2],
        show (ε ^ 2 / lam) * ε⁻¹ = ε / lam by field_simp [hlam, hε], one_smul]
      module
    rw [hrew, sub_eq_zero] at hs; exact hs
  · intro h
    rw [h]
    have hstep : b - (ε ^ 2 / lam) • g + (1 - ε / lam) • (b - p) - (2 : ℝ) • b + p =
        -(ε ^ 2 / lam) • g - (ε / lam) • (b - p) := by module
    rw [hstep, smul_sub, smul_smul, smul_smul,
      show (lam / ε ^ 2) * -(ε ^ 2 / lam) = -1 by field_simp [hlam, hε2],
      show (lam / ε ^ 2) * (ε / lam) = ε⁻¹ by field_simp [hlam, hε]]
    module

theorem isMGFDiscretisation_iff_isMGDTrajectory_of_eps (gradF : E → E) {lam ε : ℝ}
    (hlam : lam ≠ 0) (hε : ε ≠ 0) (w : ℕ → E) :
    IsMGFDiscretisation gradF lam ε w ↔ IsMGDTrajectory gradF (ε ^ 2 / lam) (1 - ε / lam) w :=
  forall₂_congr fun _ _ ↦ mgfDiscretisation_step_iff hlam hε _ _ _ _

theorem mgfStepSize_sq_div_mgfLambda {γ β : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 1) :
    (mgfStepSize γ β) ^ 2 / mgfLambda γ β = γ := by
  have h1 : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [mgfStepSize_def, mgfLambda_def]; field_simp [hγ, h1]

theorem one_sub_mgfStepSize_div_mgfLambda {γ β : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 1) :
    1 - mgfStepSize γ β / mgfLambda γ β = β := by
  have h1 : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [mgfStepSize_def, mgfLambda_def]; field_simp [hγ, h1]; ring

theorem isMGFDiscretisation_iff_isMGDTrajectory (gradF : E → E) {γ β : ℝ} (hγ : 0 < γ)
    (hβ : β < 1) (w : ℕ → E) :
    IsMGFDiscretisation gradF (mgfLambda γ β) (mgfStepSize γ β) w ↔
      IsMGDTrajectory gradF γ β w := by
  rw [isMGFDiscretisation_iff_isMGDTrajectory_of_eps gradF (mgfLambda_pos hγ hβ).ne'
      (mgfStepSize_pos hγ hβ).ne',
    mgfStepSize_sq_div_mgfLambda hγ.ne' hβ.ne,
    one_sub_mgfStepSize_div_mgfLambda hγ.ne' hβ.ne]

/-- **Proposition 1**: discretising `MGF(λ)` with
`λ = γ / (1 - β)²` and step `ε = √(λγ) = γ / (1 - β)` recovers `MGD(γ, β)`, and aligns a `C²`
heavy-ball trajectory starting at `(w₀, mgfInitialVelocity γ β w₀ w₁)` via `(w₁ - w₀) / ε`. -/
theorem prop_discretisation (gradF : E → E) {γ β : ℝ} (hγ : 0 < γ) (hβ : β < 1)
    (w : ℕ → E) (w₀ w₁ : E) :
    mgfStepSize γ β = √(mgfLambda γ β * γ) ∧
      (mgfStepSize γ β) ^ 2 / mgfLambda γ β = γ ∧
      1 - mgfStepSize γ β / mgfLambda γ β = β ∧
      mgfInitialVelocity γ β w₀ w₁ = (1 / mgfStepSize γ β) • (w₁ - w₀) ∧
      (IsMGFDiscretisation gradF (mgfLambda γ β) (mgfStepSize γ β) w ↔
        IsMGDTrajectory gradF γ β w) :=
  ⟨(sqrt_mgfLambda_mul_gamma hγ hβ).symm, mgfStepSize_sq_div_mgfLambda hγ.ne' hβ.ne,
    one_sub_mgfStepSize_div_mgfLambda hγ.ne' hβ.ne,
    mgfInitialVelocity_eq_smul_mgfStepSize hγ hβ w₀ w₁,
    isMGFDiscretisation_iff_isMGDTrajectory gradF hγ hβ w⟩

/-- Accelerated step size $\hat{\gamma} = \rho^2 \gamma$. -/
def accelGamma (ρ γ : ℝ) : ℝ := ρ ^ 2 * γ

theorem accelGamma_def (ρ γ : ℝ) : accelGamma ρ γ = ρ ^ 2 * γ := by rfl

/-- Accelerated momentum parameter $\hat{\beta} = 1 - \rho (1 - \beta)$. -/
def accelBeta (ρ β : ℝ) : ℝ := 1 - ρ * (1 - β)

theorem accelBeta_def (ρ β : ℝ) : accelBeta ρ β = 1 - ρ * (1 - β) := by rfl

theorem mgfLambda_accel {ρ γ β : ℝ} (hρ : ρ ≠ 0) :
    mgfLambda (accelGamma ρ γ) (accelBeta ρ β) = mgfLambda γ β := by
  rw [mgfLambda_def, mgfLambda_def, accelGamma_def, accelBeta_def]
  have hsub : 1 - (1 - ρ * (1 - β)) = ρ * (1 - β) := by ring
  rw [hsub, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hρ)]

theorem mgfStepSize_accel {ρ γ β : ℝ} (hρ : ρ ≠ 0) :
    mgfStepSize (accelGamma ρ γ) (accelBeta ρ β) = ρ * mgfStepSize γ β := by
  rw [mgfStepSize_def, mgfStepSize_def, accelGamma_def, accelBeta_def]
  have hsub : 1 - (1 - ρ * (1 - β)) = ρ * (1 - β) := by ring
  have hpow : ρ ^ 2 * γ = ρ * (ρ * γ) := by ring
  rw [hsub, hpow, mul_div_mul_left _ _ hρ, mul_div_assoc]

theorem accelBeta_two_sub_sq (β : ℝ) : accelBeta 2 β - β ^ 2 = -(1 - β) ^ 2 := by
  rw [accelBeta_def]; ring

/-- General Taylor-remainder bound from the Corollary 1 footnote:
$1 - \rho(1 - \beta) = \beta^\rho + O((1 - \beta)^2)$ as $\beta \to 1$. -/
theorem accelBeta_sub_rpow_isBigO (ρ : ℝ) :
    (fun β : ℝ ↦ accelBeta ρ β - β ^ ρ) =O[𝓝 1] fun β ↦ (1 - β) ^ 2 := by
  let S : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let g : ℝ → ℝ := fun h ↦ (1 - h) ^ ρ - (1 - ρ * h)
  let g' : ℝ → ℝ := fun h ↦ -ρ * (1 - h) ^ (ρ - 1) + ρ
  let g'' : ℝ → ℝ := fun h ↦ ρ * (ρ - 1) * (1 - h) ^ (ρ - 2)
  have hpos : ∀ h ∈ S, 0 < 1 - h := fun _ hh ↦ by linarith [hh.1, hh.2]
  have hg' : ∀ h ∈ S, HasDerivAt g (g' h) h := fun h hh ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) h :=
      ((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).congr_deriv (by ring)
    have hr := (h1.rpow_const (p := ρ) (Or.inl (hpos h hh).ne')).fun_sub
      ((hasDerivAt_const h (1 : ℝ)).fun_sub ((hasDerivAt_id' h).const_mul ρ))
    refine hr.congr_deriv ?_; dsimp [g']; ring
  have hg'' : ∀ h ∈ S, HasDerivAt g' (g'' h) h := fun h hh ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) h :=
      ((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).congr_deriv (by ring)
    have hr :=
      ((h1.rpow_const (p := ρ - 1) (Or.inl (hpos h hh).ne')).const_mul (-ρ)).add_const ρ
    refine hr.congr_deriv ?_; dsimp [g'']; rw [show ρ - 1 - 1 = ρ - 2 by ring]; ring
  have hg''_cont : ContinuousOn (fun h ↦ |g'' h|) S :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun h hh ↦ Or.inl (hpos h hh).ne')).abs
  obtain ⟨hMax, _, hhMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hg''_cont
  let M : ℝ := |g'' hMax|
  have hM_bd : ∀ h ∈ S, ‖g'' h‖ ≤ M := fun h hh ↦ hhMax hh
  have hg'_bd : ∀ h ∈ S, |g' h| ≤ M * |h| := fun h hh ↦ by
    have hmvt := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg'' s hs).hasDerivWithinAt) hM_bd
      (show (0 : ℝ) ∈ S from ⟨by norm_num, by norm_num⟩) hh
    have hg'0 : g' 0 = 0 := by simp [g']
    simpa [hg'0, Real.norm_eq_abs, sub_zero] using hmvt
  refine IsBigO.of_bound M ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)]
    with β ⟨hβ1, hβ2⟩
  let h : ℝ := 1 - β
  have hhS : h ∈ S := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have h0S : (0 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hsub : accelBeta ρ β - β ^ ρ = -(g h) := by
    rw [accelBeta_def]; dsimp [g, h]; rw [show (1 : ℝ) - (1 - β) = β by ring]; ring
  rw [hsub, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
    show |(1 - β) ^ 2| = (1 - β) ^ 2 from abs_of_nonneg (sq_nonneg _)]
  rcases eq_or_lt_of_le (abs_nonneg h) with h0 | hpos_abs
  · have hh0 : h = 0 := abs_eq_zero.mp h0.symm
    rw [hh0, hg0, abs_zero]; positivity
  · rcases lt_trichotomy 0 h with h_gt | h_eq | h_lt
    · have hmvt := exists_hasDerivAt_eq_slope g g' h_gt
        (fun s hs ↦ (hg' s ⟨h0S.1.trans hs.1, hs.2.trans hhS.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hg' s ⟨h0S.1.trans hs.1.le, hs.2.le.trans hhS.2⟩)
      rcases hmvt with ⟨c, ⟨hc0, hch⟩, hslope⟩
      have hcS : c ∈ S := ⟨h0S.1.trans hc0.le, hch.le.trans hhS.2⟩
      have heq : g h = g' c * h := by
        rw [hg0, sub_zero, sub_zero] at hslope
        rw [hslope, div_mul_cancel₀ _ h_gt.ne']
      calc |g h| = |g' c| * |h| := by rw [heq, abs_mul]
        _ ≤ (M * |c|) * |h| := mul_le_mul_of_nonneg_right (hg'_bd c hcS) (abs_nonneg _)
        _ ≤ (M * |h|) * |h| := by
            have hM0 : 0 ≤ M := abs_nonneg _
            have hch_abs : |c| ≤ |h| := by rw [abs_of_pos hc0, abs_of_pos h_gt]; exact hch.le
            gcongr
        _ = M * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · rw [← h_eq, hg0, abs_zero]; positivity
    · have hmvt := exists_hasDerivAt_eq_slope g g' h_lt
        (fun s hs ↦ (hg' s ⟨hhS.1.trans hs.1, hs.2.trans h0S.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hg' s ⟨hhS.1.trans hs.1.le, hs.2.le.trans h0S.2⟩)
      rcases hmvt with ⟨c, ⟨hhc, hc0⟩, hslope⟩
      have hcS : c ∈ S := ⟨hhS.1.trans hhc.le, hc0.le.trans h0S.2⟩
      have heq : g h = g' c * h := by
        rw [hg0, zero_sub, zero_sub] at hslope
        have : -g h / -h = g h / h := neg_div_neg_eq _ _
        rw [this] at hslope
        rw [hslope, div_mul_cancel₀ _ h_lt.ne]
      calc |g h| = |g' c| * |h| := by rw [heq, abs_mul]
        _ ≤ (M * |c|) * |h| := mul_le_mul_of_nonneg_right (hg'_bd c hcS) (abs_nonneg _)
        _ ≤ (M * |h|) * |h| := by
            have hM0 : 0 ≤ M := abs_nonneg _
            have hch_abs : |c| ≤ |h| := by
              rw [abs_of_neg hc0, abs_of_neg h_lt]; linarith
            gcongr
        _ = M * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Corollary 1 (`\label{cor:speedup}`, Acceleration Rule)**: for `0 < γ`, `β < 1`, and `0 < ρ`,
`(accelGamma ρ γ, accelBeta ρ β)` preserves `mgfLambda`, scales `mgfStepSize` by `ρ`, aligns
`MGD(accelGamma ρ γ, accelBeta ρ β)` with the `ρ * mgfStepSize γ β` discretisation of `MGF(λ)`,
preserves zero initial velocity at `w₀ = w₁`, and satisfies `accelBeta ρ β = β ^ ρ + O((1 - β)^2)`
as `β → 1`. -/
theorem cor_speedup (gradF : E → E) {γ β ρ : ℝ} (hγ : 0 < γ) (hβ : β < 1) (hρ : 0 < ρ)
    (w : ℕ → E) (w₀ : E) :
    mgfLambda (accelGamma ρ γ) (accelBeta ρ β) = mgfLambda γ β ∧
      mgfStepSize (accelGamma ρ γ) (accelBeta ρ β) = ρ * mgfStepSize γ β ∧
      (IsMGDTrajectory gradF (accelGamma ρ γ) (accelBeta ρ β) w ↔
        IsMGFDiscretisation gradF (mgfLambda γ β) (ρ * mgfStepSize γ β) w) ∧
      (mgfInitialVelocity (accelGamma ρ γ) (accelBeta ρ β) w₀ w₀ = 0 ∧
        mgfInitialVelocity γ β w₀ w₀ = 0) ∧
      ((fun b : ℝ ↦ accelBeta ρ b - b ^ ρ) =O[𝓝 1] fun b ↦ (1 - b) ^ 2) := by
  have hγ_acc : 0 < accelGamma ρ γ := mul_pos (sq_pos_of_pos hρ) hγ
  have hβ_acc : accelBeta ρ β < 1 := by
    rw [accelBeta_def]; linarith [mul_pos hρ (sub_pos.mpr hβ)]
  refine ⟨mgfLambda_accel hρ.ne', mgfStepSize_accel hρ.ne', ?_,
    ⟨mgfInitialVelocity_self _ _ w₀, mgfInitialVelocity_self _ _ w₀⟩,
    accelBeta_sub_rpow_isBigO ρ⟩
  rw [← isMGFDiscretisation_iff_isMGDTrajectory gradF hγ_acc hβ_acc w,
    mgfLambda_accel hρ.ne', mgfStepSize_accel hρ.ne']

end Discretisation

/-! ### 2. Appendix A: Central First-Order Difference Discretisation -/

section CentralDiscretisation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Appendix A central first-order difference discretisation of momentum gradient flow:
$\lambda \frac{w_{k+1} - 2 w_k + w_{k-1}}{\varepsilon^2} + \frac{w_{k+1} - w_{k-1}}{2 \varepsilon}
  + \nabla F(w_k) = 0$ for all $k \ge 1$. -/
def IsMGFCentralDiscretisation (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) : Prop :=
  ∀ k ≥ 1,
    (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
      (2 * ε)⁻¹ • (w (k + 1) - w (k - 1)) + gradF (w k) = 0

theorem isMGFCentralDiscretisation_def (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) :
    IsMGFCentralDiscretisation gradF lam ε w ↔
      ∀ k ≥ 1,
        (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
          (2 * ε)⁻¹ • (w (k + 1) - w (k - 1)) + gradF (w k) = 0 := by rfl

@[simp, grind =]
theorem isMGFCentralDiscretisation_iff (gradF : E → E) (lam ε : ℝ) (w : ℕ → E) :
    IsMGFCentralDiscretisation gradF lam ε w ↔
      ∀ k ≥ 1,
        (lam / ε ^ 2) • (w (k + 1) - (2 : ℝ) • w k + w (k - 1)) +
          (2 * ε)⁻¹ • (w (k + 1) - w (k - 1)) + gradF (w k) = 0 := by rfl

/-- Appendix A central-difference parameter
$\lambda_{\mathrm{central}} = \frac{(1 + \beta) \gamma}{2 (1 - \beta)^2}$. -/
noncomputable def centralMgfLambda (γ β : ℝ) : ℝ := (1 + β) * γ / (2 * (1 - β) ^ 2)

theorem centralMgfLambda_def (γ β : ℝ) :
    centralMgfLambda γ β = (1 + β) * γ / (2 * (1 - β) ^ 2) := by rfl

private lemma central_discretisation_step_iff {lam ε : ℝ} (hlam : lam ≠ 0) (hε : ε ≠ 0)
    (hdenom : 1 + ε / (2 * lam) ≠ 0) (a b p g : E) :
    (lam / ε ^ 2) • (a - (2 : ℝ) • b + p) + (2 * ε)⁻¹ • (a - p) + g = 0 ↔
      a = b - (ε ^ 2 / (lam * (1 + ε / (2 * lam)))) • g +
        ((1 - ε / (2 * lam)) / (1 + ε / (2 * lam))) • (b - p) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  set d := ε / (2 * lam)
  have hd_eq : (lam / ε ^ 2) • (a - (2 : ℝ) • b + p) + (2 * ε)⁻¹ • (a - p) + g =
      (lam / ε ^ 2 * (1 + d)) • (a - (b - (ε ^ 2 / (lam * (1 + d))) • g +
        ((1 - d) / (1 + d)) • (b - p))) := by
    have hdl : 2 * lam + ε ≠ 0 := fun hz ↦ hdenom <| by
      calc 1 + ε / (2 * lam) = (2 * lam + ε) / (2 * lam) := by field_simp [hlam]
        _ = 0 := by rw [hz, zero_div]
    have hcoeff1 : (lam / ε ^ 2 * (1 + d)) = lam / ε ^ 2 + (2 * ε)⁻¹ := by
      dsimp [d]; field_simp [hlam, hε, hε2]
    have hcoeff2 : (lam / ε ^ 2 * (1 + d)) * (ε ^ 2 / (lam * (1 + d))) = 1 := by
      field_simp [hlam, hε2, hdenom]
    have hcoeff3 : (lam / ε ^ 2 * (1 + d)) * ((1 - d) / (1 + d)) = lam / ε ^ 2 - (2 * ε)⁻¹ := by
      calc (lam / ε ^ 2 * (1 + d)) * ((1 - d) / (1 + d)) = (lam / ε ^ 2) * (1 - d) := by
            field_simp [hdenom]
        _ = lam / ε ^ 2 - (2 * ε)⁻¹ := by dsimp [d]; field_simp [hlam, hε]
    calc (lam / ε ^ 2) • (a - (2 : ℝ) • b + p) + (2 * ε)⁻¹ • (a - p) + g
        = (lam / ε ^ 2 + (2 * ε)⁻¹) • a - (lam / ε ^ 2 + (2 * ε)⁻¹) • b -
            (lam / ε ^ 2 - (2 * ε)⁻¹) • (b - p) + g := by module
      _ = (lam / ε ^ 2 * (1 + d)) • a -
            ((lam / ε ^ 2 * (1 + d)) • b - g + (lam / ε ^ 2 - (2 * ε)⁻¹) • (b - p)) := by
            rw [hcoeff1]; module
      _ = (lam / ε ^ 2 * (1 + d)) • (a - (b - (ε ^ 2 / (lam * (1 + d))) • g +
            ((1 - d) / (1 + d)) • (b - p))) := by
            simp only [smul_sub, smul_add, smul_smul, hcoeff2, hcoeff3, one_smul]
  rw [hd_eq, smul_eq_zero, or_iff_right (mul_ne_zero (div_ne_zero hlam hε2) hdenom), sub_eq_zero]

theorem isMGFCentralDiscretisation_iff_isMGDTrajectory_of_eps (gradF : E → E) {lam ε : ℝ}
    (hlam : lam ≠ 0) (hε : ε ≠ 0) (hdenom : 1 + ε / (2 * lam) ≠ 0) (w : ℕ → E) :
    IsMGFCentralDiscretisation gradF lam ε w ↔
      IsMGDTrajectory gradF (ε ^ 2 / (lam * (1 + ε / (2 * lam))))
        ((1 - ε / (2 * lam)) / (1 + ε / (2 * lam))) w :=
  forall₂_congr fun _ _ ↦ central_discretisation_step_iff hlam hε hdenom _ _ _ _

theorem isMGFCentralDiscretisation_iff_isMGDTrajectory (gradF : E → E) {γ β : ℝ} (hγ : 0 < γ)
    (hβ_gt : -1 < β) (hβ_lt : β < 1) (w : ℕ → E) :
    IsMGFCentralDiscretisation gradF (centralMgfLambda γ β) (mgfStepSize γ β) w ↔
      IsMGDTrajectory gradF γ β w := by
  have h1sub : 0 < 1 - β := sub_pos.mpr hβ_lt
  have h1add : 0 < 1 + β := by linarith
  have hlam_pos : 0 < centralMgfLambda γ β := by
    rw [centralMgfLambda_def]
    exact div_pos (mul_pos h1add hγ) (mul_pos two_pos (sq_pos_of_pos h1sub))
  have hε_pos : 0 < mgfStepSize γ β := mgfStepSize_pos hγ hβ_lt
  have hdenom_pos : 0 < 1 + mgfStepSize γ β / (2 * centralMgfLambda γ β) := by positivity
  rw [isMGFCentralDiscretisation_iff_isMGDTrajectory_of_eps gradF hlam_pos.ne' hε_pos.ne'
    hdenom_pos.ne']
  have hratio : mgfStepSize γ β / (2 * centralMgfLambda γ β) = (1 - β) / (1 + β) := by
    rw [mgfStepSize_def, centralMgfLambda_def]; field_simp [hγ.ne', h1sub.ne', h1add.ne']
  have hγ_eq : (mgfStepSize γ β) ^ 2 /
      (centralMgfLambda γ β * (1 + mgfStepSize γ β / (2 * centralMgfLambda γ β))) = γ := by
    rw [hratio, mgfStepSize_def, centralMgfLambda_def]
    field_simp [hγ.ne', h1sub.ne', h1add.ne']; ring
  have hβ_eq : (1 - mgfStepSize γ β / (2 * centralMgfLambda γ β)) /
      (1 + mgfStepSize γ β / (2 * centralMgfLambda γ β)) = β := by
    rw [hratio]; field_simp [h1add.ne']; ring
  rw [hγ_eq, hβ_eq]

theorem centralMgfLambda_div_mgfLambda {γ β : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 1) :
    centralMgfLambda γ β / mgfLambda γ β = (1 + β) / 2 := by
  have h1sub : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [centralMgfLambda_def, mgfLambda_def]; field_simp [hγ, h1sub]

theorem tendsto_centralMgfLambda_ratio :
    Tendsto (fun β : ℝ ↦ (1 + β) / 2) (𝓝 1) (𝓝 1) := by
  have hcont : Continuous (fun β : ℝ ↦ (1 + β) / 2) := by fun_prop
  convert hcont.tendsto 1 using 2; norm_num

end CentralDiscretisation

/-! ### 3. Section 3 Proposition 2: Least-Squares MGF Convergence and Implicit Bias -/

section LeastSquaresMGF

private lemma differentiable_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

/-- Conservation along `IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ`: for any
`v ∈ (featureSpan X)ᗮ`, the linear functional `⟪θ t + lam • deriv θ t, v⟫_ℝ` is constant on
`[0, ∞)`. -/
theorem leastSquaresMGF_inner_add_smul_deriv_eq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ : Optimization.IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ (featureSpan X)ᗮ) {t : ℝ} (ht : 0 ≤ t) :
    ⟪θ t + lam • deriv θ t, v⟫_ℝ = ⟪θ 0 + lam • deriv θ 0, v⟫_ℝ := by
  rcases (Optimization.isHeavyBallFlow_iff _ _ _).mp hθ with ⟨hsmooth, hode⟩
  rcases differentiable_of_contDiff_two hsmooth with ⟨hd1, hd2⟩
  let g : ℝ → ℝ := fun s ↦ ⟪θ s + lam • deriv θ s, v⟫_ℝ
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (⟪deriv θ s + lam • deriv (deriv θ) s, v⟫_ℝ) s :=
    fun s ↦ (((hd1 s).hasDerivAt.add ((hd2 s).hasDerivAt.const_smul lam)).inner ℝ
      (hasDerivAt_const s v)).congr_deriv (by simp)
  have hg_zero : ∀ s ≥ 0, deriv g s = 0 := fun s hs ↦ by
    rw [(hg_deriv s).deriv]
    have hode_s : deriv θ s + lam • deriv (deriv θ) s =
        -gradLeastSquaresLoss X y (θ s) := by
      have h0 := hode s hs
      rw [gradient_leastSquaresLoss] at h0
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm (deriv θ s)]; exact h0)
    rw [hode_s, inner_neg_left, neg_eq_zero]
    exact hv _ (gradLeastSquaresLoss_mem_featureSpan X y (θ s))
  have hmvt : g t - g 0 = 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_pos
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_deriv s).deriv ▸ hg_deriv s)
      rw [hg_zero c hc.1.le, eq_comm, div_eq_zero_iff] at hslope
      linarith [hslope.resolve_right (sub_ne_zero.mpr ht_pos.ne')]
  exact Eq.symm (by linarith)

/-- Closed-form evolution on `(featureSpan X)ᗮ` for `lam > 0`: for every `v ∈ (featureSpan X)ᗮ`,
`⟪θ t, v⟫_ℝ = ⟪θ 0, v⟫_ℝ + lam * (1 - Real.exp (-t / lam)) * ⟪deriv θ 0, v⟫_ℝ`. -/
theorem leastSquaresMGF_inner_orthogonal_eq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ : Optimization.IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ (featureSpan X)ᗮ) {t : ℝ} (ht : 0 ≤ t) :
    ⟪θ t, v⟫_ℝ = ⟪θ 0, v⟫_ℝ + lam * (1 - Real.exp (-t / lam)) * ⟪deriv θ 0, v⟫_ℝ := by
  rcases (Optimization.isHeavyBallFlow_iff _ _ _).mp hθ with ⟨hsmooth, hode⟩
  rcases differentiable_of_contDiff_two hsmooth with ⟨hd1, hd2⟩
  let q : ℝ → ℝ := fun s ↦ ⟪θ s, v⟫_ℝ
  let f : ℝ → ℝ := fun s ↦ ⟪deriv θ s, v⟫_ℝ
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (f s) s := fun s ↦
    ((hd1 s).hasDerivAt.inner ℝ (hasDerivAt_const s v)).congr_deriv (by simp [f])
  have hf_deriv : ∀ s : ℝ, HasDerivAt f ⟪deriv (deriv θ) s, v⟫_ℝ s := fun s ↦
    ((hd2 s).hasDerivAt.inner ℝ (hasDerivAt_const s v)).congr_deriv (by simp)
  have hf_deriv' : ∀ s ≥ 0, HasDerivAt f (deriv f s) s := fun s _ ↦
    (hf_deriv s).deriv ▸ hf_deriv s
  have hode_f : ∀ s ≥ 0, lam * deriv f s + f s + (0 : ℝ) = 0 := fun s hs ↦ by
    rw [(hf_deriv s).deriv, add_zero]
    have h0 := hode s hs
    rw [gradient_leastSquaresLoss] at h0
    have hgrad0 : ⟪gradLeastSquaresLoss X y (θ s), v⟫_ℝ = 0 :=
      hv _ (gradLeastSquaresLoss_mem_featureSpan X y (θ s))
    have hin := congrArg (⟪·, v⟫_ℝ) h0
    rw [inner_add_left, inner_add_left, real_inner_smul_left, hgrad0, add_zero,
      inner_zero_left] at hin
    exact hin
  have hconv :=
    Optimization.ode_convolution_integral hlam.ne' hf_deriv' continuousOn_const hode_f ht
  have hf_int : IntervalIntegrable f volume 0 t :=
    (((hd2.continuous).inner continuous_const).intervalIntegrable 0 t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hq_deriv s) hf_int
  have h0int : ∫ s in (0 : ℝ)..t, (0 : ℝ) * (1 - Real.exp (-(t - s) / lam)) = 0 := by simp
  rw [h0int, sub_zero] at hconv
  dsimp [q, f] at hftc hconv
  linarith

private lemma exists_pos_mul_le_norm_featureMap {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ c > 0, ∀ u : featureSpan X,
      c * ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤
        √(∑ i : Fin n, ⟪X i, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
  let V := featureSpan X
  let A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ ⟪X i, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ
      map_add' := fun u v ↦ by ext i; simp [inner_add_right]
      map_smul' := fun r u ↦ by ext i; simp [inner_smul_right] }
  let Ac : V →L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearMap
  have hAc_inj : ∀ u : V, Ac u = 0 → u = 0 := fun u hu ↦ by
    have horth : (u : EuclideanSpace ℝ (Fin d)) ∈ (featureSpan X)ᗮ := by
      rw [mem_orthogonal_featureSpan_iff]
      intro i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hu
      simpa [Ac, A] using hi
    have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
      horth _ u.2
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  by_cases hnt : Nontrivial V
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
    let S : Set V := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨‖u₀‖⁻¹ • u₀, by
      dsimp [S]; rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hu₀ (Subtype.ext h))⟩
    obtain ⟨uMin, huMin_mem, huMin_le⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne Ac.continuous.norm.continuousOn
    have hnorm_uMin : ‖uMin‖ = 1 := by simpa [S] using huMin_mem
    have hc_pos : 0 < ‖Ac uMin‖ :=
      norm_pos_iff.mpr fun h0 ↦ by
        have := hAc_inj uMin h0
        rw [this, norm_zero] at hnorm_uMin
        norm_num at hnorm_uMin
    refine ⟨‖Ac uMin‖, hc_pos, fun u ↦ ?_⟩
    have hnorm_le : ‖Ac uMin‖ * ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤ ‖Ac u‖ := by
      by_cases hu : u = 0
      · subst hu; simp
      · have hnorm_u : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        have hsph : (‖u‖⁻¹ • u) ∈ S := by
          dsimp [S]; rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm_u
        have hmin : ‖Ac uMin‖ ≤ ‖Ac (‖u‖⁻¹ • u)‖ := huMin_le hsph
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu))]
          at hmin
        calc ‖Ac uMin‖ * ‖(u : EuclideanSpace ℝ (Fin d))‖ = ‖Ac uMin‖ * ‖u‖ := rfl
          _ ≤ (‖u‖⁻¹ * ‖Ac u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hmin (norm_nonneg u)
          _ = ‖Ac u‖ := by rw [mul_comm ‖u‖⁻¹, mul_assoc, inv_mul_cancel₀ hnorm_u, mul_one]
    have hnorm_Ac : ‖Ac u‖ = √(∑ i : Fin n, ⟪X i, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
      rw [PiLp.norm_eq_of_L2]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖⟪X i, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
    rwa [← hnorm_Ac]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0; simp

/-- Every heavy-ball flow trajectory of `leastSquaresLoss X y` with `lam > 0` and `0 < n` on a
realizable dataset `(interpolatorSet X y).Nonempty` is uniformly bounded on `[0, ∞)`. -/
theorem leastSquaresMGF_bounded {n d : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ : Optimization.IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ) :
    ∃ R : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ R := by
  rcases hS with ⟨θStar, hStar⟩
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_le_norm_featureMap X
  let V := featureSpan X
  have hgrad : ∀ t ≥ 0, HasGradientAt (leastSquaresLoss X y)
      (gradient (leastSquaresLoss X y) (θ t)) (θ t) := fun t _ ↦ by
    rw [gradient_leastSquaresLoss]; exact hasGradientAt_leastSquaresLoss X y (θ t)
  let E₀ : ℝ := Optimization.heavyBallEnergy (leastSquaresLoss X y) lam θ 0
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp [E₀]; rw [Optimization.heavyBallEnergy_apply]
    exact add_nonneg (leastSquaresLoss_nonneg X y _) (mul_nonneg (by positivity) (sq_nonneg _))
  let Rp : ℝ := √(2 * (n : ℝ) * E₀) / c
  let Rq : ℝ := ‖θ 0‖ + lam * ‖deriv θ 0‖ + ‖θStar‖
  refine ⟨‖θStar‖ + Rp + Rq, fun t ht ↦ ?_⟩
  let z := θ t - θStar
  let p : EuclideanSpace ℝ (Fin d) := V.starProjection z
  let q : EuclideanSpace ℝ (Fin d) := Vᗮ.starProjection z
  have hz_eq : p + q = z := by
    dsimp [p, q]; rw [Submodule.starProjection_orthogonal_val]; abel
  have hp_le : ‖p‖ ≤ Rp := by
    have hE_le : Optimization.heavyBallEnergy (leastSquaresLoss X y) lam θ t ≤ E₀ :=
      hθ.heavyBallEnergy_antitoneOn hgrad le_rfl ht ht
    have hloss_le : leastSquaresLoss X y (θ t) ≤ E₀ := by
      have hkin : 0 ≤ (lam / 2) * ‖deriv θ t‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith [Optimization.heavyBallEnergy_apply (leastSquaresLoss X y) lam θ t]
    have hsum_sq : ∑ i : Fin n, ⟪X i, p⟫_ℝ ^ 2 =
        ∑ i : Fin n, (y i - ⟪X i, θ t⟫_ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hXi_orth : ⟪X i, q⟫_ℝ = 0 :=
        (Vᗮ.starProjection_apply_mem z) (X i) (row_mem_featureSpan X i)
      have hinner : ⟪X i, p⟫_ℝ = ⟪X i, θ t⟫_ℝ - y i := by
        have hz_in : ⟪X i, z⟫_ℝ = ⟪X i, p + q⟫_ℝ := by rw [hz_eq]
        rw [inner_add_right, hXi_orth, add_zero] at hz_in
        rw [← hz_in, inner_sub_right, (mem_interpolatorSet_iff X y θStar).mp hStar i]
      rw [hinner]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hroot : √(∑ i : Fin n, ⟪X i, p⟫_ℝ ^ 2) ≤ √(2 * (n : ℝ) * E₀) := by
      apply Real.sqrt_le_sqrt
      rw [hsum_sq]
      have hloss_eq : leastSquaresLoss X y (θ t) =
          (1 / (2 * (n : ℝ))) * ∑ i, (y i - ⟪X i, θ t⟫_ℝ) ^ 2 := leastSquaresLoss_def X y (θ t)
      have : ∑ i, (y i - ⟪X i, θ t⟫_ℝ) ^ 2 = 2 * (n : ℝ) * leastSquaresLoss X y (θ t) := by
        rw [hloss_eq]; field_simp [hn_pos.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hloss_le (by positivity)
    have hcp : c * ‖p‖ ≤ √(2 * (n : ℝ) * E₀) := by
      calc c * ‖p‖ = c * ‖(V.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin d))‖ := rfl
        _ ≤ √(∑ i : Fin n, ⟪X i, p⟫_ℝ ^ 2) := hc_le (V.orthogonalProjectionOnto z)
        _ ≤ √(2 * (n : ℝ) * E₀) := hroot
    exact (le_div_iff₀ hc_pos).mpr (by simpa [mul_comm] using hcp)
  have hq_le : ‖q‖ ≤ Rq := by
    have hq_sq : ‖q‖ ^ 2 ≤ Rq * ‖q‖ := by
      have hq_mem : q ∈ Vᗮ := Vᗮ.starProjection_apply_mem z
      have hself : ⟪q, q⟫_ℝ = ⟪z, q⟫_ℝ := by
        have hp_orth : ⟪p, q⟫_ℝ = 0 := hq_mem p (V.starProjection_apply_mem z)
        conv_rhs => rw [← hz_eq, inner_add_left, hp_orth, zero_add]
      have hθq := leastSquaresMGF_inner_orthogonal_eq hlam hθ hq_mem ht
      have h1exp : |1 - Real.exp (-t / lam)| ≤ 1 := by
        have hexp_le : Real.exp (-t / lam) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hlam.le)
        have hexp_pos : 0 < Real.exp (-t / lam) := Real.exp_pos _
        rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖q‖ ^ 2 = ⟪q, q⟫_ℝ := (real_inner_self_eq_norm_sq q).symm
        _ = ⟪θ t, q⟫_ℝ - ⟪θStar, q⟫_ℝ := by rw [hself, inner_sub_left]
        _ ≤ |⟪θ t, q⟫_ℝ| + |⟪θStar, q⟫_ℝ| := by
            linarith [le_abs_self ⟪θ t, q⟫_ℝ, neg_le_abs ⟪θStar, q⟫_ℝ]
        _ = |⟪θ 0, q⟫_ℝ + lam * (1 - Real.exp (-t / lam)) * ⟪deriv θ 0, q⟫_ℝ| +
              |⟪θStar, q⟫_ℝ| := by rw [hθq]
        _ ≤ (|⟪θ 0, q⟫_ℝ| + lam * |1 - Real.exp (-t / lam)| * |⟪deriv θ 0, q⟫_ℝ|) +
              |⟪θStar, q⟫_ℝ| := by
            gcongr
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_pos hlam]
        _ ≤ (‖θ 0‖ * ‖q‖ + lam * 1 * (‖deriv θ 0‖ * ‖q‖)) + ‖θStar‖ * ‖q‖ := by
            gcongr
            · exact abs_real_inner_le_norm _ _
            · exact abs_real_inner_le_norm _ _
            · exact abs_real_inner_le_norm _ _
        _ = Rq * ‖q‖ := by dsimp [Rq]; ring
    by_cases hq0 : ‖q‖ = 0
    · rw [hq0]; dsimp [Rq]; positivity
    · exact le_of_mul_le_mul_right (hq_sq.trans_eq' (sq ‖q‖)) (lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm hq0))
  have hθ_eq : θ t = θStar + (p + q) := by rw [hz_eq]; simp [z]
  calc ‖θ t‖ = ‖θStar + (p + q)‖ := by rw [hθ_eq]
    _ ≤ ‖θStar‖ + ‖p + q‖ := norm_add_le _ _
    _ ≤ ‖θStar‖ + (‖p‖ + ‖q‖) := by gcongr; exact norm_add_le _ _
    _ ≤ ‖θStar‖ + (Rp + Rq) := by gcongr
    _ = ‖θStar‖ + Rp + Rq := by ring

theorem prop_alvarez_pythagoras {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ : Optimization.IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ)
    {θInf : EuclideanSpace ℝ (Fin d)} (hθInf : θInf ∈ interpolatorSet X y)
    (hLim : Tendsto θ atTop (𝓝 θInf))
    (hDerivLim : Tendsto (deriv θ) atTop (𝓝 0))
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ interpolatorSet X y) :
    ‖θStar - (θ 0 + lam • deriv θ 0)‖ ^ 2 =
      ‖θStar - θInf‖ ^ 2 + ‖θInf - (θ 0 + lam • deriv θ 0)‖ ^ 2 := by
  let θInit := θ 0 + lam • deriv θ 0
  have hv : θStar - θInf ∈ (featureSpan X)ᗮ :=
    sub_mem_orthogonal_featureSpan_of_mem_interpolatorSet hθStar hθInf
  have hconst : ∀ᶠ t : ℝ in atTop, ⟪θInit, θStar - θInf⟫_ℝ = ⟪θ t + lam • deriv θ t,
      θStar - θInf⟫_ℝ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (leastSquaresMGF_inner_add_smul_deriv_eq hθ hv ht).symm
  have htend : Tendsto (fun t ↦ ⟪θ t + lam • deriv θ t, θStar - θInf⟫_ℝ) atTop
      (𝓝 ⟪θInf, θStar - θInf⟫_ℝ) := by
    have hsum := hLim.add (hDerivLim.const_smul lam)
    rw [smul_zero, add_zero] at hsum
    exact hsum.inner tendsto_const_nhds
  have hproj : ⟪θInf, θStar - θInf⟫_ℝ = ⟪θInit, θStar - θInf⟫_ℝ :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' hconst)
  have horth : ⟪θStar - θInf, θInf - θInit⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left, hproj, sub_self]
  have hdecomp : θStar - θInit = (θStar - θInf) + (θInf - θInit) := by abel
  rw [hdecomp, norm_add_sq_real, horth]; ring

/-- **Proposition 2 (Alvarez 2000, unconditional)**: for `0 < lam`, `0 < n`, and a realizable
dataset `(interpolatorSet X y).Nonempty`, every `MGF(lam)` trajectory `θ` over
`leastSquaresLoss X y` converges to an interpolator `θInf ∈ interpolatorSet X y` with
`deriv θ t → 0`, and `θInf` uniquely minimizes `θStar ↦ ‖θStar - (θ 0 + lam • deriv θ 0)‖` over
`interpolatorSet X y`. -/
theorem prop_alvarez_least_squares_mgf {n d : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ : Optimization.IsHeavyBallFlow (gradient (leastSquaresLoss X y)) lam θ) :
    ∃ θInf ∈ interpolatorSet X y,
      Tendsto θ atTop (𝓝 θInf) ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      ∀ θStar ∈ interpolatorSet X y,
        ‖θInf - (θ 0 + lam • deriv θ 0)‖ ≤ ‖θStar - (θ 0 + lam • deriv θ 0)‖ ∧
        (‖θStar - (θ 0 + lam • deriv θ 0)‖ = ‖θInf - (θ 0 + lam • deriv θ 0)‖ ↔
          θStar = θInf) := by
  rcases hS with ⟨θ₀Star, h₀Star⟩
  have hbdd := leastSquaresMGF_bounded hn hlam ⟨θ₀Star, h₀Star⟩ hθ
  obtain ⟨_, θInf, hgrad0, hLim, hDerivLim⟩ :=
    Optimization.tendsto_heavyBallFlow_of_analyticOnNhd hlam
      (analyticOnNhd_leastSquaresLoss X y) hθ hbdd
  rw [gradient_leastSquaresLoss] at hgrad0
  have hθInf : θInf ∈ interpolatorSet X y :=
    (gradLeastSquaresLoss_eq_zero_iff_mem_interpolatorSet hn h₀Star θInf).mp hgrad0
  refine ⟨θInf, hθInf, hLim, hDerivLim, fun θStar hθStar ↦ ?_⟩
  have hpyth := prop_alvarez_pythagoras hθ hθInf hLim hDerivLim hθStar
  have hsq_le : ‖θInf - (θ 0 + lam • deriv θ 0)‖ ^ 2 ≤
      ‖θStar - (θ 0 + lam • deriv θ 0)‖ ^ 2 := by linarith [sq_nonneg ‖θStar - θInf‖]
  have hle : ‖θInf - (θ 0 + lam • deriv θ 0)‖ ≤ ‖θStar - (θ 0 + lam • deriv θ 0)‖ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  rw [heq] at hpyth
  have hnorm0 : ‖θStar - θInf‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end LeastSquaresMGF

end Papers.arxiv_2403_05293
