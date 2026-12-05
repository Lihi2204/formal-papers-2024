module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Microscopic, Mean-Field, and Controlled Binary Kinetic Collective Dynamics

Lean 4 formalization of Sections 1, 2.1, and 2.3 of Giacomo Albi, Sara Bicego, and Dante Kalise,
*Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic modelling*
(`arXiv:2404.02825v2`, `2025-07-14`), built over canonical Euclidean spaces, block matrices,
derivatives, and Lebesgue/Bochner measure spaces.

## Main declarations

- **Phase space**: `PhaseSpace`.
- **Microscopic $N$-agent dynamics & cost**: `microscopicVelRHS`, `IsMicroscopicTraj`,
  `meanVelocity`, `hasDerivAt_meanVelocity_microscopic`, `meanVelocity_microscopic_eq`,
  `velocityVariance`, `hasDerivAt_velocityVariance_microscopic`,
  `antitone_velocityVariance_microscopic`,
  `microscopicStageCost`, `microscopicCost`, `microscopicStageCost_nonneg`,
  `microscopicCost_nonneg`.
- **Mean-field operators & MFOC**: `meanFieldInteractionOp`, `meanFieldControlOp`,
  `meanFieldInteractionOp_eq_sub`, `integral_meanFieldInteractionOp_eq_zero`,
  `meanFieldStageCost`, `meanFieldCost`, `meanFieldStageCost_nonneg`, `meanFieldCost_nonneg`.
- **Controlled binary & Povzner–Boltzmann operators**: `binaryPostVel`, `binaryStageCost`,
  `binaryCost`, `binaryCost_nonneg`, `boltzmannGain`, `boltzmannLoss`, `boltzmannOp`,
  `weakBoltzmannPairing`, `povznerWeakPairing`,
  `integral_boltzmannOp_mul_eq_weakBoltzmannPairing`, `povznerWeakPairing_const_one`,
  `povznerWeakPairing_cutoff`.
- **Full-state controlled binary dynamics**: `fullStateG1`, `fullStateG2`, `fullStateH`,
  `phaseVecEquiv`, `fullStateDrift`, `fullStateBinaryStep`, `fullStateDrift_add_control_eq`,
  `fullStateBinaryStep_eq`, `fullStateWeakDriftPairing`, `phaseSpaceWeakDriftPairing`,
  `fullStateWeakDriftPairing_eq_phaseSpace`.
- **Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**: `witnessMicroPos`, `witnessMicroVel`,
  `isMicroscopicTraj_witnessMicro`, `meanVelocity_witnessMicro_eq`,
  `velocityVariance_witnessMicro_antitone`, `velocityVariance_witnessMicro_strict_decay`,
  `constBinaryVelEquiv`, `det_fderiv_constBinaryVelEquiv`,
  `integral_boltzmannOp_mul_eq_weakBoltzmannPairing_constKernel`,
  `witness_constBinary_boltzmann_pairing`.

## Source correspondence

In `main.tex`:
- Section 1 (`lines 129–154`, `326–329`): `\eqref{dyn}` (`microscopicVelRHS`,
  `IsMicroscopicTraj`), `\eqref{Cost}` (`microscopicStageCost`, `microscopicCost`),
  `\eqref{operator}` (`meanFieldInteractionOp`), `\eqref{eq:kernelK}` (`meanFieldControlOp`),
  `\eqref{mf}` (`meanFieldStageCost`, `meanFieldCost`).
- Section 2.1 (`lines 204–261`): `\eqref{post_int_dyn}` (`binaryPostVel`), `\eqref{cost}`
  (`binaryStageCost`, `binaryCost`), `\eqref{eq:QBoltz}`–`\eqref{eq:QBoltz-}` (`boltzmannGain`,
  `boltzmannLoss`, `boltzmannOp`), `\eqref{eq:weak_boltz}` (`weakBoltzmannPairing`,
  `integral_boltzmannOp_mul_eq_weakBoltzmannPairing`), `\eqref{eq:QBoltz_Povz}` & cutoff Remark
  (`povznerWeakPairing`, `povznerWeakPairing_const_one`, `povznerWeakPairing_cutoff`).
- Section 2.3 (`lines 333–393`): `\eqref{eq:ABmatrix}` & `\eqref{eq:genbinary}` (`fullStateG1`,
  `fullStateG2`, `fullStateH`, `fullStateDrift`, `fullStateBinaryStep`,
  `fullStateDrift_add_control_eq`), `\eqref{eq:FP_full}` ↔ `\eqref{eq:FP}` equivalence
  (`fullStateWeakDriftPairing`, `phaseSpaceWeakDriftPairing`,
  `fullStateWeakDriftPairing_eq_phaseSpace`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2404_02825

/-- Phase space $\mathbb{R}^d \times \mathbb{R}^d$ for position and velocity `(x, v)`. -/
abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Microscopic $N$-agent second-order dynamics and cost -/

section MicroscopicDynamics
variable {d N : ℕ}

section KernelTraj
variable (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Velocity RHS of `\eqref{dyn}`: $\frac{1}{N}\sum_{j=1}^N P(x_i,x_j)(v_j-v_i)+u_i$. -/
noncomputable def microscopicVelRHS (x v u : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ j : Fin N, P (x i) (x j) • (v j - v i) + u i
/-- Function-level unfolding of `microscopicVelRHS`. -/
theorem microscopicVelRHS_def (x v u : Fin N → EuclideanSpace ℝ (Fin d)) :
    microscopicVelRHS P x v u =
      fun i ↦ (1 / (N : ℝ)) • ∑ j : Fin N, P (x i) (x j) • (v j - v i) + u i := rfl
@[simp, grind =] lemma microscopicVelRHS_apply (x v u : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : microscopicVelRHS P x v u i =
      (1 / (N : ℝ)) • ∑ j : Fin N, P (x i) (x j) • (v j - v i) + u i := rfl

/-- Classical solution predicate on `ℝ` for the second-order $N$-agent system `\eqref{dyn}`. -/
def IsMicroscopicTraj (x v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t i, HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
    HasDerivAt (fun τ ↦ v τ i) (microscopicVelRHS P (x t) (v t) (u t) i) t
/-- Definitional unfolding of `IsMicroscopicTraj`. -/
theorem isMicroscopicTraj_def (x v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMicroscopicTraj P x v u ↔
      ∀ t i, HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
        HasDerivAt (fun τ ↦ v τ i) (microscopicVelRHS P (x t) (v t) (u t) i) t := Iff.rfl
@[simp, grind =] lemma isMicroscopicTraj_iff (x v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMicroscopicTraj P x v u ↔
      ∀ t i, HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
        HasDerivAt (fun τ ↦ v τ i) (microscopicVelRHS P (x t) (v t) (u t) i) t := Iff.rfl
end KernelTraj

/-- Empirical mean velocity $\frac{1}{N} \sum_{i=1}^N v_i$ of an $N$-agent ensemble. -/
noncomputable def meanVelocity (v : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, v i
/-- Function-level unfolding of `meanVelocity`. -/
theorem meanVelocity_def :
    (meanVelocity (d := d) (N := N)) = fun v ↦ (1 / (N : ℝ)) • ∑ i : Fin N, v i := rfl
@[simp, grind =] lemma meanVelocity_apply (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanVelocity v = (1 / (N : ℝ)) • ∑ i : Fin N, v i := rfl

private lemma sum_symm_interaction_eq_zero
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) • (v j - v i)) = 0 := by
  let S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) • (v j - v i)
  have hS : S = -S := calc
    S = ∑ j : Fin N, ∑ i : Fin N, P (x i) (x j) • (v j - v i) := Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N, -(P (x i) (x j) • (v j - v i)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hP (x j) (x i), ← neg_sub (v j) (v i), smul_neg]
    _ = -S := by simp only [S, Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hS]; rw [add_neg_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Momentum conservation derivative: along an uncontrolled trajectory with symmetric `P`,
the time derivative of `meanVelocity (v t)` is `0`. -/
theorem hasDerivAt_meanVelocity_microscopic
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsMicroscopicTraj P x v 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ meanVelocity (v τ)) 0 t := by
  have hterm : ∀ i : Fin N, HasDerivAt (fun τ ↦ v τ i) (microscopicVelRHS P (x t) (v t) 0 i) t :=
    fun i ↦ by simpa only [Pi.zero_apply] using (isMicroscopicTraj_iff P x v 0 |>.mp htraj t i).2
  have hsum_raw := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_fn : (∑ i : Fin N, fun τ ↦ v τ i) = fun τ ↦ ∑ i : Fin N, v τ i :=
    funext fun τ ↦ Finset.sum_apply τ Finset.univ (fun i τ ↦ v τ i)
  rw [hsum_fn] at hsum_raw
  have hscaled := hsum_raw.const_smul (1 / (N : ℝ))
  have hrhs : (1 / (N : ℝ)) • ∑ i : Fin N, microscopicVelRHS P (x t) (v t) 0 i = 0 := by
    simp only [microscopicVelRHS_apply, Pi.zero_apply, add_zero, ← Finset.smul_sum,
      sum_symm_interaction_eq_zero hP, smul_zero]
  have hfn : ((1 / (N : ℝ)) • fun τ ↦ ∑ i : Fin N, v τ i) = fun τ ↦ meanVelocity (v τ) := rfl
  rwa [hfn, hrhs] at hscaled

/-- Momentum conservation: along an uncontrolled trajectory with symmetric `P`,
`meanVelocity (v t) = meanVelocity (v 0)`. -/
theorem meanVelocity_microscopic_eq
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsMicroscopicTraj P x v 0) (t : ℝ) :
    meanVelocity (v t) = meanVelocity (v 0) :=
  is_const_of_deriv_eq_zero
    (fun τ ↦ (hasDerivAt_meanVelocity_microscopic hP htraj τ).differentiableAt)
    (fun τ ↦ (hasDerivAt_meanVelocity_microscopic hP htraj τ).deriv) t 0

/-- Empirical velocity variance $\sum_{i=1}^N \lVert v_i - \bar{v} \rVert^2$. -/
noncomputable def velocityVariance (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ‖v i - meanVelocity v‖ ^ 2
/-- Function-level unfolding of `velocityVariance`. -/
theorem velocityVariance_def :
    (velocityVariance (d := d) (N := N)) = fun v ↦ ∑ i : Fin N, ‖v i - meanVelocity v‖ ^ 2 := rfl
@[simp, grind =] lemma velocityVariance_apply (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    velocityVariance v = ∑ i : Fin N, ‖v i - meanVelocity v‖ ^ 2 := rfl

/-- Exact energy dissipation derivative for `velocityVariance` along an uncontrolled trajectory
with symmetric kernel `P`. -/
theorem hasDerivAt_velocityVariance_microscopic
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsMicroscopicTraj P x v 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ velocityVariance (v τ))
      (-(1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2) t := by
  have hmean := hasDerivAt_meanVelocity_microscopic hP htraj t
  have hterm : ∀ i : Fin N, HasDerivAt (fun τ ↦ ‖v τ i - meanVelocity (v τ)‖ ^ 2)
      (2 * inner ℝ (v t i - meanVelocity (v t)) (microscopicVelRHS P (x t) (v t) 0 i)) t :=
    fun i ↦ by
      have hv : HasDerivAt (fun τ ↦ v τ i) (microscopicVelRHS P (x t) (v t) 0 i) t := by
        simpa only [Pi.zero_apply] using (isMicroscopicTraj_iff P x v 0 |>.mp htraj t i).2
      simpa only [Pi.sub_apply, sub_zero] using (hv.sub hmean).norm_sq
  have hsum_raw := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_fn : (∑ i : Fin N, fun τ ↦ ‖v τ i - meanVelocity (v τ)‖ ^ 2) =
      fun τ ↦ velocityVariance (v τ) :=
    funext fun τ ↦ Finset.sum_apply τ Finset.univ (fun i τ ↦ ‖v τ i - meanVelocity (v τ)‖ ^ 2)
  rw [hsum_fn] at hsum_raw
  have hmean_drop : (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) *
      inner ℝ (meanVelocity (v t)) (v t j - v t i)) = 0 := by
    rw [show (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) *
        inner ℝ (meanVelocity (v t)) (v t j - v t i)) = inner ℝ (meanVelocity (v t))
        (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) • (v t j - v t i)) from by
      simp only [inner_sum, inner_smul_right], sum_symm_interaction_eq_zero hP, inner_zero_right]
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) *
        inner ℝ (v t i - meanVelocity (v t)) (v t j - v t i)) =
      ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t i) (v t j - v t i) := by
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, hmean_drop, sub_zero]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t i) (v t j - v t i)) =
      ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t j) (v t i - v t j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hP (x t j) (x t i)]
  have hsymm : 2 * (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) *
        inner ℝ (v t i) (v t j - v t i)) =
      -∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2 := by
    calc 2 * (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t i) (v t j - v t i))
        = (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t i) (v t j - v t i)) +
            (∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * inner ℝ (v t j) (v t i - v t j)) := by
          rw [two_mul]; nth_rw 2 [hswap]
      _ = ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) *
            (inner ℝ (v t i) (v t j - v t i) + inner ℝ (v t j) (v t i - v t j)) := by
          simp only [← Finset.sum_add_distrib, ← mul_add]
      _ = -∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2 := by
          simp only [← Finset.sum_neg_distrib, ← mul_neg]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
          rw [← neg_sub (v t j) (v t i), inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
            ← neg_sub (v t i) (v t j), inner_neg_right, real_inner_self_eq_norm_sq, neg_neg]
  have hrhs : (∑ i : Fin N, 2 * inner ℝ (v t i - meanVelocity (v t))
        (microscopicVelRHS P (x t) (v t) 0 i)) =
      -(1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2 := by
    have hstep : ∀ i : Fin N,
        2 * inner ℝ (v t i - meanVelocity (v t)) (microscopicVelRHS P (x t) (v t) 0 i) =
          (1 / (N : ℝ)) * (2 * ∑ j : Fin N, P (x t i) (x t j) *
            inner ℝ (v t i - meanVelocity (v t)) (v t j - v t i)) := fun i ↦ by
      simp only [microscopicVelRHS_apply, Pi.zero_apply, add_zero, inner_smul_right, inner_sum]
      ring
    simp_rw [hstep]; rw [← Finset.mul_sum, ← Finset.mul_sum, hsplit, hsymm]; ring
  rwa [hrhs] at hsum_raw

/-- Variance dissipation monotonicity: when `P` is symmetric and nonnegative, `velocityVariance`
is antitone in time along uncontrolled microscopic trajectories. -/
theorem antitone_velocityVariance_microscopic
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) (hP_nn : ∀ a b, 0 ≤ P a b)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (htraj : IsMicroscopicTraj P x v 0) :
    Antitone (fun t ↦ velocityVariance (v t)) := by
  refine antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_velocityVariance_microscopic hP htraj t) fun t ↦ ?_
  change -(1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2 ≤ 0
  have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * ‖v t i - v t j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_nn _ _) (sq_nonneg _)
  have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  nlinarith

section MicroCost
variable (vBar : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Running stage cost of `\eqref{Cost}`. -/
noncomputable def microscopicStageCost (v u : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (‖v i - vBar‖ ^ 2 + γ * ℓ (u i))
/-- Function-level unfolding of `microscopicStageCost`. -/
theorem microscopicStageCost_def : microscopicStageCost (N := N) vBar γ ℓ =
    fun v u ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (‖v i - vBar‖ ^ 2 + γ * ℓ (u i)) := rfl
@[simp, grind =] lemma microscopicStageCost_apply (v u : Fin N → EuclideanSpace ℝ (Fin d)) :
    microscopicStageCost vBar γ ℓ v u =
      (1 / (N : ℝ)) * ∑ i : Fin N, (‖v i - vBar‖ ^ 2 + γ * ℓ (u i)) := rfl

/-- Infinite-horizon microscopic optimal control objective (`\eqref{Cost}`). -/
noncomputable def microscopicCost (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), microscopicStageCost vBar γ ℓ (v t) (u t)
/-- Function-level unfolding of `microscopicCost`. -/
theorem microscopicCost_def : microscopicCost (N := N) vBar γ ℓ =
    fun v u ↦ ∫ t in Set.Ioi (0 : ℝ), microscopicStageCost vBar γ ℓ (v t) (u t) := rfl
@[simp, grind =] lemma microscopicCost_apply (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    microscopicCost vBar γ ℓ v u =
      ∫ t in Set.Ioi (0 : ℝ), microscopicStageCost vBar γ ℓ (v t) (u t) := rfl

/-- Factorization of the $\frac{1}{N}$ prefactor outside the integral in `microscopicCost`. -/
theorem microscopicCost_eq_inv_mul_integral (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    microscopicCost vBar γ ℓ v u =
      (1 / (N : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N, (‖v t i - vBar‖ ^ 2 + γ * ℓ (u t i)) :=
  integral_const_mul (1 / (N : ℝ)) _
end MicroCost

/-- Nonnegativity of `microscopicStageCost` when `0 ≤ γ` and `∀ w, 0 ≤ ℓ w`. -/
lemma microscopicStageCost_nonneg {vBar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : 0 ≤ γ) (hℓ : ∀ w, 0 ≤ ℓ w)
    (v u : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ microscopicStageCost vBar γ ℓ v u := by
  rw [microscopicStageCost_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hγ (hℓ _)))

/-- Nonnegativity of `microscopicCost` when `0 ≤ γ` and `∀ w, 0 ≤ ℓ w`. -/
theorem microscopicCost_nonneg {vBar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : 0 ≤ γ) (hℓ : ∀ w, 0 ≤ ℓ w)
    (v u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ microscopicCost vBar γ ℓ v u :=
  integral_nonneg fun t ↦ microscopicStageCost_nonneg hγ hℓ (v t) (u t)

end MicroscopicDynamics

/-! ### Section 2: Mean-field nonlocal operators and MFOC objective -/

section MeanFieldOperators
variable {d : ℕ}

/-- Nonlocal mean-field alignment force operator (`\eqref{operator}`). -/
noncomputable def meanFieldInteractionOp
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : PhaseSpace d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z : PhaseSpace d, (P x z.1 * f z) • (z.2 - v)
/-- Function-level unfolding of `meanFieldInteractionOp`. -/
theorem meanFieldInteractionOp_def (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : PhaseSpace d → ℝ) :
    meanFieldInteractionOp P f = fun x v ↦ ∫ z : PhaseSpace d, (P x z.1 * f z) • (z.2 - v) := rfl
@[simp, grind =] lemma meanFieldInteractionOp_apply
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : PhaseSpace d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    meanFieldInteractionOp P f x v = ∫ z : PhaseSpace d, (P x z.1 * f z) • (z.2 - v) := rfl

/-- Nonlocal mean-field control operator (`\eqref{eq:kernelK}`). -/
noncomputable def meanFieldControlOp
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : PhaseSpace d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z : PhaseSpace d, f z • u x v z.1 z.2
/-- Function-level unfolding of `meanFieldControlOp`. -/
theorem meanFieldControlOp_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : PhaseSpace d → ℝ) :
    meanFieldControlOp u f = fun x v ↦ ∫ z : PhaseSpace d, f z • u x v z.1 z.2 := rfl
@[simp, grind =] lemma meanFieldControlOp_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : PhaseSpace d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    meanFieldControlOp u f x v = ∫ z : PhaseSpace d, f z • u x v z.1 z.2 := rfl

/-- Factorization of `meanFieldInteractionOp` into weighted velocity moment minus weighted
density times `v`. -/
theorem meanFieldInteractionOp_eq_sub
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : PhaseSpace d → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hMom : Integrable (fun z : PhaseSpace d ↦ (P x z.1 * f z) • z.2))
    (hMass : Integrable (fun z : PhaseSpace d ↦ P x z.1 * f z)) :
    meanFieldInteractionOp P f x v =
      (∫ z : PhaseSpace d, (P x z.1 * f z) • z.2) - (∫ z : PhaseSpace d, P x z.1 * f z) • v := by
  rw [meanFieldInteractionOp_apply]
  have hsub : (fun z : PhaseSpace d ↦ (P x z.1 * f z) • (z.2 - v)) =
      fun z ↦ (P x z.1 * f z) • z.2 - (P x z.1 * f z) • v := by ext z i; simp [smul_sub]
  rw [hsub, integral_sub hMom (hMass.smul_const v), integral_smul_const]

/-- Symmetric momentum cancellation: $\int f(z) \, \mathcal{P}[f](z) \, dz = 0$ when `P` is
symmetric and the two-particle integrand is integrable. -/
theorem integral_meanFieldInteractionOp_eq_zero
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ a b, P a b = P b a) {f : PhaseSpace d → ℝ}
    (hInt : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      (P p.1.1 p.2.1 * f p.1 * f p.2) • (p.2.2 - p.1.2))) :
    (∫ z : PhaseSpace d, f z • meanFieldInteractionOp P f z.1 z.2) = 0 := by
  let F : PhaseSpace d × PhaseSpace d → EuclideanSpace ℝ (Fin d) := fun p ↦
    (P p.1.1 p.2.1 * f p.1 * f p.2) • (p.2.2 - p.1.2)
  have hInt' : Integrable F (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hpush : ∀ z : PhaseSpace d,
      f z • meanFieldInteractionOp P f z.1 z.2 = ∫ z_star : PhaseSpace d, F (z, z_star) :=
    fun z ↦ by
      rw [meanFieldInteractionOp_apply, ← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [F]; rw [smul_smul]; congr 1; ring)
  have hI_prod : (∫ z : PhaseSpace d, f z • meanFieldInteractionOp P f z.1 z.2) =
      ∫ p : PhaseSpace d × PhaseSpace d, F p := by
    simp_rw [hpush]; rw [Measure.volume_eq_prod]; exact (integral_prod F hInt').symm
  have hswap_eq : (∫ p : PhaseSpace d × PhaseSpace d, F p.swap) =
      ∫ p : PhaseSpace d × PhaseSpace d, F p := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding F
  have hneg : (fun p : PhaseSpace d × PhaseSpace d ↦ F p.swap) = fun p ↦ -F p := by
    funext p; dsimp only [F, Prod.fst_swap, Prod.snd_swap]
    rw [hP p.2.1 p.1.1, ← neg_sub p.2.2 p.1.2, smul_neg]; congr 1; congr 1; ring
  have hneg_val : (∫ p : PhaseSpace d × PhaseSpace d, F p) =
      -(∫ p : PhaseSpace d × PhaseSpace d, F p) := by
    calc (∫ p : PhaseSpace d × PhaseSpace d, F p)
        = ∫ p : PhaseSpace d × PhaseSpace d, F p.swap := hswap_eq.symm
      _ = ∫ p : PhaseSpace d × PhaseSpace d, -F p := by rw [hneg]
      _ = -(∫ p : PhaseSpace d × PhaseSpace d, F p) := integral_neg F
  have h2 : (2 : ℝ) • (∫ p : PhaseSpace d × PhaseSpace d, F p) = 0 := by
    rw [two_smul]; nth_rw 2 [hneg_val]; rw [add_neg_cancel]
  rw [hI_prod]; exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

section MFCost
variable (vBar : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Running stage cost for the mean-field optimal control functional (`\eqref{mf}`). -/
noncomputable def meanFieldStageCost (f : PhaseSpace d → ℝ)
    (u : PhaseSpace d → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : PhaseSpace d, (‖z.2 - vBar‖ ^ 2 + γ * ℓ (u z)) * f z
/-- Function-level unfolding of `meanFieldStageCost`. -/
theorem meanFieldStageCost_def : meanFieldStageCost vBar γ ℓ =
    fun f u ↦ ∫ z : PhaseSpace d, (‖z.2 - vBar‖ ^ 2 + γ * ℓ (u z)) * f z := rfl
@[simp, grind =] lemma meanFieldStageCost_apply (f : PhaseSpace d → ℝ)
    (u : PhaseSpace d → EuclideanSpace ℝ (Fin d)) : meanFieldStageCost vBar γ ℓ f u =
      ∫ z : PhaseSpace d, (‖z.2 - vBar‖ ^ 2 + γ * ℓ (u z)) * f z := rfl

/-- Infinite-horizon mean-field optimal control objective functional (`\eqref{mf}`). -/
noncomputable def meanFieldCost (f : ℝ → PhaseSpace d → ℝ)
    (u : ℝ → PhaseSpace d → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), meanFieldStageCost vBar γ ℓ (f t) (u t)
/-- Function-level unfolding of `meanFieldCost`. -/
theorem meanFieldCost_def : meanFieldCost vBar γ ℓ =
    fun f u ↦ ∫ t in Set.Ioi (0 : ℝ), meanFieldStageCost vBar γ ℓ (f t) (u t) := rfl
@[simp, grind =] lemma meanFieldCost_apply (f : ℝ → PhaseSpace d → ℝ)
    (u : ℝ → PhaseSpace d → EuclideanSpace ℝ (Fin d)) : meanFieldCost vBar γ ℓ f u =
      ∫ t in Set.Ioi (0 : ℝ), meanFieldStageCost vBar γ ℓ (f t) (u t) := rfl
end MFCost

/-- Nonnegativity of `meanFieldStageCost` for nonnegative `f`, `0 ≤ γ`, and `∀ w, 0 ≤ ℓ w`. -/
lemma meanFieldStageCost_nonneg {vBar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} {f : PhaseSpace d → ℝ}
    (hγ : 0 ≤ γ) (hℓ : ∀ w, 0 ≤ ℓ w) (hf : ∀ z, 0 ≤ f z)
    (u : PhaseSpace d → EuclideanSpace ℝ (Fin d)) : 0 ≤ meanFieldStageCost vBar γ ℓ f u :=
  integral_nonneg fun z ↦ mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hγ (hℓ _))) (hf z)

/-- Nonnegativity of `meanFieldCost` for nonnegative `f`, `0 ≤ γ`, and `∀ w, 0 ≤ ℓ w`. -/
theorem meanFieldCost_nonneg {vBar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hγ : 0 ≤ γ) (hℓ : ∀ w, 0 ≤ ℓ w) (hf : ∀ t z, 0 ≤ f t z)
    (u : ℝ → PhaseSpace d → EuclideanSpace ℝ (Fin d)) : 0 ≤ meanFieldCost vBar γ ℓ f u :=
  integral_nonneg fun t ↦ meanFieldStageCost_nonneg hγ hℓ (hf t) (u t)

end MeanFieldOperators

/-! ### Section 3: Controlled binary interactions and Povzner–Boltzmann operators -/

section BinaryInteractionsAndBoltzmann
variable {d : ℕ}

section BinaryKin
variable (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) (η : ℝ)

/-- Post-interaction binary velocity (`\eqref{post_int_dyn}`). -/
noncomputable def binaryPostVel (z z_star : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  z.2 + η • (P z.1 z_star.1 • (z_star.2 - z.2) + u z z_star)
/-- Function-level unfolding of `binaryPostVel`. -/
theorem binaryPostVel_def : binaryPostVel P u η =
    fun z z_star ↦ z.2 + η • (P z.1 z_star.1 • (z_star.2 - z.2) + u z z_star) := rfl
@[simp, grind =] lemma binaryPostVel_apply (z z_star : PhaseSpace d) :
    binaryPostVel P u η z z_star =
      z.2 + η • (P z.1 z_star.1 • (z_star.2 - z.2) + u z z_star) := rfl
end BinaryKin

section BinCost
variable (vBar : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (G_cost : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Running stage cost for the two-agent binary optimal control problem (`\eqref{cost}`). -/
noncomputable def binaryStageCost (v v_star u u_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v - vBar‖ ^ 2 + ‖v_star - vBar‖ ^ 2 + γ * (G_cost u + G_cost u_star)
/-- Function-level unfolding of `binaryStageCost`. -/
theorem binaryStageCost_def : binaryStageCost vBar γ G_cost = fun v v_star u u_star ↦
    ‖v - vBar‖ ^ 2 + ‖v_star - vBar‖ ^ 2 + γ * (G_cost u + G_cost u_star) := rfl
@[simp, grind =] lemma binaryStageCost_apply
    (v v_star u u_star : EuclideanSpace ℝ (Fin d)) :
    binaryStageCost vBar γ G_cost v v_star u u_star =
      ‖v - vBar‖ ^ 2 + ‖v_star - vBar‖ ^ 2 + γ * (G_cost u + G_cost u_star) := rfl

/-- Infinite-horizon binary optimal control objective (`\eqref{cost}`). -/
noncomputable def binaryCost (v v_star u u_star : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), binaryStageCost vBar γ G_cost (v t) (v_star t) (u t) (u_star t)
/-- Function-level unfolding of `binaryCost`. -/
theorem binaryCost_def : binaryCost vBar γ G_cost = fun v v_star u u_star ↦
    ∫ t in Set.Ioi (0 : ℝ), binaryStageCost vBar γ G_cost (v t) (v_star t) (u t) (u_star t) := rfl
@[simp, grind =] lemma binaryCost_apply
    (v v_star u u_star : ℝ → EuclideanSpace ℝ (Fin d)) :
    binaryCost vBar γ G_cost v v_star u u_star =
      ∫ t in Set.Ioi (0 : ℝ),
        binaryStageCost vBar γ G_cost (v t) (v_star t) (u t) (u_star t) := rfl
end BinCost

/-- Nonnegativity of `binaryCost` when `0 ≤ γ` and `∀ w, 0 ≤ G_cost w`. -/
theorem binaryCost_nonneg {vBar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    {G_cost : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : 0 ≤ γ) (hG : ∀ w, 0 ≤ G_cost w)
    (v v_star u u_star : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ binaryCost vBar γ G_cost v v_star u u_star :=
  integral_nonneg fun _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg hγ (add_nonneg (hG _) (hG _)))

section BoltzmannOps
variable (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
  (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))

/-- Boltzmann gain operator (`\eqref{eq:QBoltz+}`) built from velocity pair equivalence `Ψ`. -/
noncomputable def boltzmannGain (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  ∫ z_star : PhaseSpace d,
    let pre := (Ψ z.1 z_star.1).symm (z.2, z_star.2)
    |(fderiv ℝ (Ψ z.1 z_star.1) (pre.1, pre.2)).det|⁻¹ * f (z.1, pre.1) * f (z_star.1, pre.2)
/-- Function-level unfolding of `boltzmannGain`. -/
theorem boltzmannGain_def : boltzmannGain Ψ = fun f z ↦ ∫ z_star : PhaseSpace d,
    let pre := (Ψ z.1 z_star.1).symm (z.2, z_star.2)
    |(fderiv ℝ (Ψ z.1 z_star.1) (pre.1, pre.2)).det|⁻¹ * f (z.1, pre.1) * f (z_star.1, pre.2) := rfl
@[simp, grind =] lemma boltzmannGain_apply (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    boltzmannGain Ψ f z = ∫ z_star : PhaseSpace d,
      let pre := (Ψ z.1 z_star.1).symm (z.2, z_star.2)
      |(fderiv ℝ (Ψ z.1 z_star.1) (pre.1, pre.2)).det|⁻¹ * f (z.1, pre.1) * f (z_star.1, pre.2) :=
  rfl

/-- Boltzmann loss operator (`\eqref{eq:QBoltz-}`). -/
noncomputable def boltzmannLoss (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  ∫ z_star : PhaseSpace d, f z * f z_star
/-- Function-level unfolding of `boltzmannLoss`. -/
theorem boltzmannLoss_def :
    (boltzmannLoss (d := d)) = fun f z ↦ ∫ z_star : PhaseSpace d, f z * f z_star := rfl
@[simp, grind =] lemma boltzmannLoss_apply (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    boltzmannLoss f z = ∫ z_star : PhaseSpace d, f z * f z_star := rfl

/-- Total Boltzmann collision operator (`\eqref{eq:QBoltz}`). -/
noncomputable def boltzmannOp (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  boltzmannGain Ψ f z - boltzmannLoss f z
/-- Function-level unfolding of `boltzmannOp`. -/
theorem boltzmannOp_def : boltzmannOp Ψ = fun f z ↦ boltzmannGain Ψ f z - boltzmannLoss f z := rfl
@[simp, grind =] lemma boltzmannOp_apply (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    boltzmannOp Ψ f z = boltzmannGain Ψ f z - boltzmannLoss f z := rfl
end BoltzmannOps

section WeakPairings
variable (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) (η : ℝ)

/-- Weak Boltzmann pairing (`\eqref{eq:weak_boltz}` without frequency $\lambda$). -/
noncomputable def weakBoltzmannPairing (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
    (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star)
/-- Function-level unfolding of `weakBoltzmannPairing`. -/
theorem weakBoltzmannPairing_def : weakBoltzmannPairing P u η = fun f φ ↦
    ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
      (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star) := rfl
@[simp, grind =] lemma weakBoltzmannPairing_apply (f φ : PhaseSpace d → ℝ) :
    weakBoltzmannPairing P u η f φ =
      ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
        (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star) := rfl

/-- Weighted Povzner–Boltzmann weak pairing (`\eqref{eq:QBoltz_Povz}`). -/
noncomputable def povznerWeakPairing (B : PhaseSpace d → PhaseSpace d → ℝ)
    (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
    B z z_star * (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star)
/-- Function-level unfolding of `povznerWeakPairing`. -/
theorem povznerWeakPairing_def (B : PhaseSpace d → PhaseSpace d → ℝ) :
    povznerWeakPairing P u η B = fun f φ ↦ ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
      B z z_star * (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star) := rfl
@[simp, grind =] lemma povznerWeakPairing_apply (B : PhaseSpace d → PhaseSpace d → ℝ)
    (f φ : PhaseSpace d → ℝ) : povznerWeakPairing P u η B f φ =
      ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
        B z z_star * (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star) := rfl

/-- Constant kernel `B ≡ 1` recovers `weakBoltzmannPairing` from `povznerWeakPairing`. -/
theorem povznerWeakPairing_const_one (f φ : PhaseSpace d → ℝ) :
    povznerWeakPairing P u η (fun _ _ ↦ 1) f φ = weakBoltzmannPairing P u η f φ := by
  simp only [povznerWeakPairing_apply, weakBoltzmannPairing_apply, one_mul]

/-- Bounded-velocity cutoff $B(z, z_*) = \chi_{\Omega_v}(v') \chi_{\Omega_v}(v_*')$ restricts
`povznerWeakPairing` to post-interaction velocities inside $\Omega_v$. -/
theorem povznerWeakPairing_cutoff (Ω_v : Set (EuclideanSpace ℝ (Fin d)))
    (f φ : PhaseSpace d → ℝ) :
    povznerWeakPairing P u η
      (fun z z_star ↦
        Ω_v.indicator (fun _ ↦ (1 : ℝ)) (binaryPostVel P u η z z_star) *
          Ω_v.indicator (fun _ ↦ (1 : ℝ)) (binaryPostVel P u η z_star z)) f φ =
      ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d,
        ({z_star : PhaseSpace d |
            binaryPostVel P u η z z_star ∈ Ω_v ∧ binaryPostVel P u η z_star z ∈ Ω_v}).indicator
          (fun z_star ↦ (φ (z.1, binaryPostVel P u η z z_star) - φ z) * (f z * f z_star))
          z_star := by
  classical
  simp only [povznerWeakPairing_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    integral_congr_ae (Filter.Eventually.of_forall fun z_star ↦ ?_))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : binaryPostVel P u η z z_star ∈ Ω_v <;>
    by_cases h2 : binaryPostVel P u η z_star z ∈ Ω_v <;>
    simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, one_mul, zero_mul]
end WeakPairings

private noncomputable def phaseSwapMidMeasEquiv (d : ℕ) :
    (PhaseSpace d × PhaseSpace d) ≃ᵐ
      ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm)).trans
      (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodAssoc)).trans
        ((MeasurableEquiv.prodAssoc.symm).trans
          ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm)))))

private lemma phaseSwapMidMeasEquiv_symm_apply
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (phaseSwapMidMeasEquiv d).symm q = ((q.1.1, q.2.1), (q.1.2, q.2.2)) := rfl

private lemma measurePreserving_phaseSwapMid (d : ℕ) :
    MeasurePreserving (phaseSwapMidMeasEquiv d) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      PhaseSpace d × PhaseSpace d ≃ᵐ
        EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × PhaseSpace d)) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving ((MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d))).prodCongr
      (MeasurableEquiv.prodComm :
        EuclideanSpace ℝ (Fin d) × PhaseSpace d ≃ᵐ PhaseSpace d × EuclideanSpace ℝ (Fin d)))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving ((MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d))).prodCongr
      (MeasurableEquiv.prodAssoc : PhaseSpace d × EuclideanSpace ℝ (Fin d) ≃ᵐ
        EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) volume volume :=
    volume_preserving_prodAssoc.symm
  have h5 : MeasurePreserving
      ((MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).prodCongr
        (MeasurableEquiv.prodComm : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- **Change-of-Variables Equivalence Theorem** (`\eqref{eq:QBoltz}` ↔ `\eqref{eq:weak_boltz}`):
when `Ψ x x_*` is differentiable everywhere with nonzero Jacobian determinant and matches the
forward binary interaction map, testing `boltzmannOp Ψ f` against `φ` equals
`weakBoltzmannPairing P u η f φ`. -/
theorem integral_boltzmannOp_mul_eq_weakBoltzmannPairing
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f φ : PhaseSpace d → ℝ)
    (hDiff : ∀ x x_star p, DifferentiableAt ℝ (Ψ x x_star) p)
    (hDet : ∀ x x_star p, (fderiv ℝ (Ψ x x_star) p).det ≠ 0)
    (hMap : ∀ x x_star p,
      Ψ x x_star p = (binaryPostVel P u η (x, p.1) (x_star, p.2),
        binaryPostVel P u η (x_star, p.2) (x, p.1)))
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ *
        f (p.1.1, pre.1) * f (p.2.1, pre.2) * φ p.1))
    (hWeakGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      φ (p.1.1, binaryPostVel P u η p.1 p.2) * (f p.1 * f p.2)))
    (hLoss : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦ φ p.1 * (f p.1 * f p.2))) :
    (∫ z : PhaseSpace d, boltzmannOp Ψ f z * φ z) = weakBoltzmannPairing P u η f φ := by
  let mp := measurePreserving_phaseSwapMid d
  let G : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦
    let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
    |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2) * φ p.1
  let W : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦
    φ (p.1.1, binaryPostVel P u η p.1 p.2) * (f p.1 * f p.2)
  let L : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦ φ p.1 * (f p.1 * f p.2)
  have hGain' : Integrable G (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hWeakGain' : Integrable W (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hLoss' : Integrable L (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hGain_pt : ∀ z : PhaseSpace d,
      boltzmannGain Ψ f z * φ z = ∫ z_star : PhaseSpace d, G (z, z_star) :=
    fun z ↦ by rw [boltzmannGain_apply, ← integral_mul_const]
  have hLoss_pt : ∀ z : PhaseSpace d,
      boltzmannLoss f z * φ z = ∫ z_star : PhaseSpace d, L (z, z_star) := fun z ↦ by
    rw [boltzmannLoss_apply, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [L]; ring)
  have hLHS_split : (∫ z : PhaseSpace d, boltzmannOp Ψ f z * φ z) =
      (∫ z : PhaseSpace d, boltzmannGain Ψ f z * φ z) -
        ∫ z : PhaseSpace d, boltzmannLoss f z * φ z := by
    have hg : Integrable (fun z ↦ boltzmannGain Ψ f z * φ z) := by
      simp_rw [hGain_pt]; exact hGain'.integral_prod_left
    have hl : Integrable (fun z ↦ boltzmannLoss f z * φ z) := by
      simp_rw [hLoss_pt]; exact hLoss'.integral_prod_left
    simp_rw [boltzmannOp_apply, sub_mul]; exact integral_sub hg hl
  have hG_swap : (∫ p : PhaseSpace d × PhaseSpace d, G p) =
      ∫ q, G ((phaseSwapMidMeasEquiv d).symm q) :=
    (mp.symm.integral_comp (phaseSwapMidMeasEquiv d).symm.measurableEmbedding G).symm
  have hW_swap : (∫ p : PhaseSpace d × PhaseSpace d, W p) =
      ∫ q, W ((phaseSwapMidMeasEquiv d).symm q) :=
    (mp.symm.integral_comp (phaseSwapMidMeasEquiv d).symm.measurableEmbedding W).symm
  have hG_reord :
      Integrable (fun q ↦ G ((phaseSwapMidMeasEquiv d).symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.symm.integrable_comp_emb (phaseSwapMidMeasEquiv d).symm.measurableEmbedding).mpr hGain
  have hW_reord :
      Integrable (fun q ↦ W ((phaseSwapMidMeasEquiv d).symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.symm.integrable_comp_emb (phaseSwapMidMeasEquiv d).symm.measurableEmbedding).mpr
      hWeakGain
  have hCov : ∀ x x_star : EuclideanSpace ℝ (Fin d),
      (∫ qv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        G ((phaseSwapMidMeasEquiv d).symm ((x, x_star), qv))) =
      ∫ pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        W ((phaseSwapMidMeasEquiv d).symm ((x, x_star), pv)) := by
    intro x x_star
    have hHaar : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      MeasurableSet.univ (fun pv _ ↦ (hDiff x x_star pv).hasFDerivAt.hasFDerivWithinAt)
      (Ψ x x_star).injective.injOn (fun qv ↦ G ((phaseSwapMidMeasEquiv d).symm ((x, x_star), qv)))
    rw [Set.image_univ_of_surjective (Ψ x x_star).surjective, setIntegral_univ, setIntegral_univ]
      at hcov
    rw [hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pv ↦ ?_)
    have hpre : (Ψ x x_star).symm (Ψ x x_star pv) = pv := (Ψ x x_star).symm_apply_apply pv
    have hdet_ne : |(fderiv ℝ (Ψ x x_star) pv).det| ≠ 0 := abs_ne_zero.mpr (hDet x x_star pv)
    have hfst : (Ψ x x_star pv).1 = binaryPostVel P u η (x, pv.1) (x_star, pv.2) :=
      congr_arg Prod.fst (hMap x x_star pv)
    dsimp only [G, W]; simp only [smul_eq_mul, phaseSwapMidMeasEquiv_symm_apply, Prod.mk.eta]
    rw [hpre, hfst]
    calc |(fderiv ℝ (Ψ x x_star) pv).det| *
          (|(fderiv ℝ (Ψ x x_star) pv).det|⁻¹ * f (x, pv.1) * f (x_star, pv.2) *
            φ (x, binaryPostVel P u η (x, pv.1) (x_star, pv.2)))
        = (|(fderiv ℝ (Ψ x x_star) pv).det| * |(fderiv ℝ (Ψ x x_star) pv).det|⁻¹) *
            (φ (x, binaryPostVel P u η (x, pv.1) (x_star, pv.2)) *
              (f (x, pv.1) * f (x_star, pv.2))) := by ring
      _ = φ (x, binaryPostVel P u η (x, pv.1) (x_star, pv.2)) *
            (f (x, pv.1) * f (x_star, pv.2)) := by rw [mul_inv_cancel₀ hdet_ne, one_mul]
  have hGain_eq_Weak : (∫ z : PhaseSpace d, boltzmannGain Ψ f z * φ z) =
      ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, W (z, z_star) := by
    simp_rw [hGain_pt]
    rw [← integral_prod G hGain', ← Measure.volume_eq_prod, hG_swap, Measure.volume_eq_prod,
      integral_prod _ hG_reord]
    simp_rw [hCov]
    rw [← integral_prod _ hW_reord, ← Measure.volume_eq_prod, ← hW_swap, Measure.volume_eq_prod,
      integral_prod W hWeakGain']
  have hLoss_eq : (∫ z : PhaseSpace d, boltzmannLoss f z * φ z) =
      ∫ z : PhaseSpace d, ∫ z_star : PhaseSpace d, L (z, z_star) := by simp_rw [hLoss_pt]
  rw [hLHS_split, hGain_eq_Weak, hLoss_eq, ← integral_integral_sub hWeakGain' hLoss',
    weakBoltzmannPairing_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [W, L]; ring))

end BinaryInteractionsAndBoltzmann

/-! ### Section 4: Full-state controlled binary dynamics -/

section FullStateDynamics
variable {d : ℕ}

/-- First block matrix $G_1(P(x, x_*))$ in `\eqref{eq:ABmatrix}`. -/
def fullStateG1 (pVal : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 0 ((-pVal) • (1 : Matrix (Fin d) (Fin d) ℝ))
/-- Function-level unfolding of `fullStateG1`. -/
theorem fullStateG1_def (pVal : ℝ) : fullStateG1 (d := d) pVal =
    Matrix.fromBlocks 0 1 0 ((-pVal) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl
@[simp, grind =] lemma fullStateG1_apply (pVal : ℝ) : fullStateG1 (d := d) pVal =
    Matrix.fromBlocks 0 1 0 ((-pVal) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Second block matrix $G_2(P(x, x_*))$ in `\eqref{eq:ABmatrix}`. -/
def fullStateG2 (pVal : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 0 0 (pVal • (1 : Matrix (Fin d) (Fin d) ℝ))
/-- Function-level unfolding of `fullStateG2`. -/
theorem fullStateG2_def (pVal : ℝ) : fullStateG2 (d := d) pVal =
    Matrix.fromBlocks 0 0 0 (pVal • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl
@[simp, grind =] lemma fullStateG2_apply (pVal : ℝ) : fullStateG2 (d := d) pVal =
    Matrix.fromBlocks 0 0 0 (pVal • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Control input block matrix $H = \begin{pmatrix} 0_d \\ I_d \end{pmatrix}$ in
`\eqref{eq:ABmatrix}`. -/
def fullStateH : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  Matrix.fromRows (0 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Function-level unfolding of `fullStateH`. -/
theorem fullStateH_def (d : ℕ) : fullStateH (d := d) =
    Matrix.fromRows (0 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
@[simp, grind =] lemma fullStateH_apply (d : ℕ) : fullStateH (d := d) =
    Matrix.fromRows (0 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Linear equivalence identifying `PhaseSpace d` with `Fin d ⊕ Fin d → ℝ`. -/
noncomputable def phaseVecEquiv (d : ℕ) : PhaseSpace d ≃ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun s := Sum.elim s.1 s.2
  invFun w := (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr))
  left_inv s := by ext i <;> rfl
  right_inv w := by ext i; cases i <;> rfl
  map_add' s t := by ext i; cases i <;> rfl
  map_smul' c s := by ext i; cases i <;> rfl
@[simp, grind =] lemma phaseVecEquiv_apply (s : PhaseSpace d) :
    phaseVecEquiv d s = Sum.elim s.1 s.2 := rfl
@[simp, grind =] lemma phaseVecEquiv_symm_apply (w : Fin d ⊕ Fin d → ℝ) :
    (phaseVecEquiv d).symm w = (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)) := rfl

section FullStateOps
variable (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Full-state drift operator $G(s, s_*)$ from `\eqref{eq:ABmatrix}`. -/
noncomputable def fullStateDrift (s s_star : PhaseSpace d) : PhaseSpace d :=
  (phaseVecEquiv d).symm (fullStateG1 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s +
    fullStateG2 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s_star)
/-- Function-level unfolding of `fullStateDrift`. -/
theorem fullStateDrift_def : fullStateDrift P = fun s s_star ↦ (phaseVecEquiv d).symm
    (fullStateG1 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s +
      fullStateG2 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s_star) := rfl
@[simp, grind =] lemma fullStateDrift_apply (s s_star : PhaseSpace d) :
    fullStateDrift P s s_star = (phaseVecEquiv d).symm
      (fullStateG1 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s +
        fullStateG2 (P s.1 s_star.1) *ᵥ phaseVecEquiv d s_star) := rfl

/-- Full-state controlled binary update (`\eqref{eq:genbinary}`). -/
noncomputable def fullStateBinaryStep (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (s s_star : PhaseSpace d) : PhaseSpace d :=
  s + η • (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star)))
/-- Function-level unfolding of `fullStateBinaryStep`. -/
theorem fullStateBinaryStep_def (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d))
    (η : ℝ) : fullStateBinaryStep P u η = fun s s_star ↦
      s + η • (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star))) :=
  rfl
@[simp, grind =] lemma fullStateBinaryStep_apply
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (s s_star : PhaseSpace d) : fullStateBinaryStep P u η s s_star =
      s + η • (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star))) :=
  rfl

/-- Exact algebraic block evaluation (`\eqref{eq:ABmatrix}`):
$G(s, s_*) + H u = (v,\; P(x, x_*)(v_* - v) + u)$. -/
theorem fullStateDrift_add_control_eq (s s_star : PhaseSpace d)
    (uVal : EuclideanSpace ℝ (Fin d)) :
    fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ uVal) =
      (s.2, P s.1 s_star.1 • (s_star.2 - s.2) + uVal) := by
  rw [fullStateDrift_apply, ← map_add]; ext i
  · simp only [phaseVecEquiv_symm_apply, phaseVecEquiv_apply, fullStateG1_apply,
      fullStateG2_apply, fullStateH_apply, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, zero_add, add_zero]
    change (Sum.elim (Sum.elim s.1.ofLp s.2.ofLp ∘ Sum.inr)
      ((-P s.1 s_star.1) • (Sum.elim s.1.ofLp s.2.ofLp ∘ Sum.inr)) +
      Sum.elim (0 : Fin d → ℝ) (P s.1 s_star.1 • (Sum.elim s_star.1.ofLp s_star.2.ofLp ∘ Sum.inr)) +
      Sum.elim (0 : Fin d → ℝ) uVal.ofLp) (Sum.inl i) = s.2.ofLp i
    simp only [Pi.add_apply, Sum.elim_inl, Function.comp_apply, Sum.elim_inr, Pi.zero_apply,
      add_zero]
  · simp only [phaseVecEquiv_symm_apply, phaseVecEquiv_apply, fullStateG1_apply,
      fullStateG2_apply, fullStateH_apply, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, zero_add]
    change ((-P s.1 s_star.1) • s.2 i + P s.1 s_star.1 • s_star.2 i) + uVal i =
      P s.1 s_star.1 * (s_star.2 i - s.2 i) + uVal i
    simp only [smul_eq_mul]; ring

/-- Componentwise identification of `fullStateBinaryStep` with free transport in position and
`binaryPostVel` in velocity. -/
theorem fullStateBinaryStep_eq (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (s s_star : PhaseSpace d) :
    fullStateBinaryStep P u η s s_star = (s.1 + η • s.2, binaryPostVel P u η s s_star) := by
  rw [fullStateBinaryStep_apply, fullStateDrift_add_control_eq]; rfl

/-- Weak drift pairing of `\eqref{eq:FP_full}`. -/
noncomputable def fullStateWeakDriftPairing
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ s : PhaseSpace d, f s * fderiv ℝ φ s (∫ s_star : PhaseSpace d,
    f s_star • (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star))))
/-- Function-level unfolding of `fullStateWeakDriftPairing`. -/
theorem fullStateWeakDriftPairing_def
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) :
    fullStateWeakDriftPairing P u = fun f φ ↦
      ∫ s : PhaseSpace d, f s * fderiv ℝ φ s (∫ s_star : PhaseSpace d,
        f s_star • (fullStateDrift P s s_star +
          (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star)))) := rfl
@[simp, grind =] lemma fullStateWeakDriftPairing_apply
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) (f φ : PhaseSpace d → ℝ) :
    fullStateWeakDriftPairing P u f φ =
      ∫ s : PhaseSpace d, f s * fderiv ℝ φ s (∫ s_star : PhaseSpace d,
        f s_star • (fullStateDrift P s s_star +
          (phaseVecEquiv d).symm (fullStateH *ᵥ (u s s_star)))) := rfl

/-- Weak drift pairing of the phase-space mean-field equation (`\eqref{eq:FP}`). -/
noncomputable def phaseSpaceWeakDriftPairing
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ s : PhaseSpace d, f s * (fderiv ℝ (fun x' ↦ φ (x', s.2)) s.1 s.2 +
    fderiv ℝ (fun v' ↦ φ (s.1, v')) s.2
      (meanFieldInteractionOp P f s.1 s.2 + meanFieldControlOp u f s.1 s.2))
/-- Function-level unfolding of `phaseSpaceWeakDriftPairing`. -/
theorem phaseSpaceWeakDriftPairing_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    phaseSpaceWeakDriftPairing P u = fun f φ ↦
      ∫ s : PhaseSpace d, f s * (fderiv ℝ (fun x' ↦ φ (x', s.2)) s.1 s.2 +
        fderiv ℝ (fun v' ↦ φ (s.1, v')) s.2
          (meanFieldInteractionOp P f s.1 s.2 + meanFieldControlOp u f s.1 s.2)) := rfl
@[simp, grind =] lemma phaseSpaceWeakDriftPairing_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f φ : PhaseSpace d → ℝ) :
    phaseSpaceWeakDriftPairing P u f φ =
      ∫ s : PhaseSpace d, f s * (fderiv ℝ (fun x' ↦ φ (x', s.2)) s.1 s.2 +
        fderiv ℝ (fun v' ↦ φ (s.1, v')) s.2
          (meanFieldInteractionOp P f s.1 s.2 + meanFieldControlOp u f s.1 s.2)) := rfl

/-- Equivalence between `\eqref{eq:FP_full}` and `\eqref{eq:FP}` weak drift pairings for a
unit-mass probability density `f` and differentiable test function `φ`. -/
theorem fullStateWeakDriftPairing_eq_phaseSpace
    (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)) {f φ : PhaseSpace d → ℝ}
    (hf_int : Integrable f) (hMass : ∫ s_star : PhaseSpace d, f s_star = 1)
    (hP_int : ∀ s : PhaseSpace d,
      Integrable (fun s_star : PhaseSpace d ↦ (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2)))
    (hu_int : ∀ s : PhaseSpace d, Integrable (fun s_star : PhaseSpace d ↦ f s_star • u s s_star))
    (hφ : ∀ s : PhaseSpace d, DifferentiableAt ℝ φ s) :
    fullStateWeakDriftPairing P u f φ =
      phaseSpaceWeakDriftPairing P (fun x v x_star v_star ↦ u (x, v) (x_star, v_star)) f φ := by
  rw [fullStateWeakDriftPairing_apply, phaseSpaceWeakDriftPairing_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
  have hinner_eq : (∫ s_star : PhaseSpace d, f s_star •
        (fullStateDrift P s s_star + (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star))) =
      (s.2, meanFieldInteractionOp P f s.1 s.2 +
        meanFieldControlOp (fun x v x_star v_star ↦ u (x, v) (x_star, v_star)) f s.1 s.2) := by
    have hpt : (fun s_star : PhaseSpace d ↦ f s_star • (fullStateDrift P s s_star +
          (phaseVecEquiv d).symm (fullStateH *ᵥ u s s_star))) =
        fun s_star : PhaseSpace d ↦ (f s_star • s.2,
          (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2) + f s_star • u s s_star) := by
      funext s_star; rw [fullStateDrift_add_control_eq]; refine Prod.ext rfl ?_
      change f s_star • (P s.1 s_star.1 • (s_star.2 - s.2) + u s s_star) =
        (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2) + f s_star • u s s_star
      rw [smul_add, smul_smul, mul_comm]
    have hpair_int : Integrable (fun s_star : PhaseSpace d ↦
        (f s_star • s.2,
          (P s.1 s_star.1 * f s_star) • (s_star.2 - s.2) + f s_star • u s s_star)) :=
      (hf_int.smul_const s.2).prodMk ((hP_int s).add (hu_int s))
    rw [hpt]
    refine Prod.ext ?_ ?_
    · have hfst := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        hpair_int
      rw [ContinuousLinearMap.coe_fst'] at hfst
      dsimp only at hfst; rw [← hfst, integral_smul_const, hMass, one_smul]
    · have hsnd := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        hpair_int
      rw [ContinuousLinearMap.coe_snd'] at hsnd
      dsimp only at hsnd
      rw [← hsnd, integral_add (hP_int s) (hu_int s), meanFieldInteractionOp_apply,
        meanFieldControlOp_apply]
  rw [hinner_eq]
  have hinl : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ φ (x', s.2))
      ((fderiv ℝ φ s).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) s.1 :=
    (hφ s).hasFDerivAt.comp s.1 ((hasFDerivAt_id s.1).prodMk (hasFDerivAt_const s.2 s.1))
  have hinr : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin d) ↦ φ (s.1, v'))
      ((fderiv ℝ φ s).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) s.2 :=
    (hφ s).hasFDerivAt.comp s.2 ((hasFDerivAt_const s.1 s.2).prodMk (hasFDerivAt_id s.2))
  rw [hinl.fderiv, hinr.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add (fderiv ℝ φ s), Prod.mk_add_mk, add_zero, zero_add]

end FullStateOps
end FullStateDynamics

/-! ### Section 5: Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitnesses

/-- Explicit 3-agent position trajectory in $\mathbb{R}^2$ for the alignment witness. -/
noncomputable def witnessMicroPos (t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  let vBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, -1]]
  t • vBar + (1 - Real.exp (-t)) • w i

/-- Explicit 3-agent velocity trajectory in $\mathbb{R}^2$: $v_i(t) = (1, 2) + e^{-t} w_i$
with $w_0 + w_1 + w_2 = 0$. -/
noncomputable def witnessMicroVel (t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  let vBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, -1]]
  vBar + Real.exp (-t) • w i

private lemma witnessMicro_w_sum :
    (∑ j : Fin 3, (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1],
      WithLp.toLp 2 ![0, -1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) j) = 0 := by
  rw [Fin.sum_univ_three]; ext k; fin_cases k <;> simp

/-- `(witnessMicroPos, witnessMicroVel)` solves the uncontrolled 3-agent ODE `\eqref{dyn}` on
$\mathbb{R}^2$ with unit kernel `P _ _ = 1`. -/
theorem isMicroscopicTraj_witnessMicro :
    IsMicroscopicTraj (fun (_ _ : EuclideanSpace ℝ (Fin 2)) ↦ (1 : ℝ))
      witnessMicroPos witnessMicroVel 0 := by
  rw [isMicroscopicTraj_iff]; intro t i
  let vBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, -1]]
  constructor
  · have hfn : (fun τ ↦ witnessMicroPos τ i) =
        (fun τ ↦ id τ • vBar) + (fun τ ↦ (1 - Real.exp (-τ)) • w i) := funext fun _ ↦ rfl
    have hderiv : (1 : ℝ) • vBar + (0 - Real.exp (-t) * -1) • w i = witnessMicroVel t i := by
      dsimp only [witnessMicroVel]; module
    rw [hfn, ← hderiv]
    exact ((hasDerivAt_id t).smul_const vBar).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).smul_const (w i))
  · have hfn : (fun τ ↦ witnessMicroVel τ i) = (fun _ ↦ vBar) + (fun τ ↦ Real.exp (-τ) • w i) :=
      rfl
    have hw : ∑ j : Fin 3, w j = 0 := witnessMicro_w_sum
    have hdiff : (∑ j : Fin 3, (witnessMicroVel t j - witnessMicroVel t i)) =
        Real.exp (-t) • (-((3 : ℝ) • w i)) := by
      have hpt : ∀ j : Fin 3, witnessMicroVel t j - witnessMicroVel t i =
          Real.exp (-t) • (w j - w i) := fun j ↦ by
        dsimp only [witnessMicroVel]; rw [add_sub_add_left_eq_sub, ← smul_sub]
      simp_rw [hpt, ← Finset.smul_sum, Finset.sum_sub_distrib, hw, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, zero_sub]
      congr 1; rw [show (3 : ℝ) • w i = ((3 : ℕ) : ℝ) • w i by norm_num, Nat.cast_smul_eq_nsmul]
    have hrhs : microscopicVelRHS (fun (_ _ : EuclideanSpace ℝ (Fin 2)) ↦ (1 : ℝ))
        (witnessMicroPos t) (witnessMicroVel t) ((0 : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)) t) i =
        0 + (Real.exp (-t) * -1) • w i := by
      simp only [microscopicVelRHS_apply, Pi.zero_apply, add_zero, one_smul, hdiff]; module
    rw [hfn, hrhs]; exact (hasDerivAt_const t vBar).add ((hasDerivAt_neg t).exp.smul_const (w i))

/-- Momentum conservation witness: `meanVelocity (witnessMicroVel t) = meanVelocity (witnessMicroVel
0) ≠ 0` for all `t : ℝ`. -/
theorem meanVelocity_witnessMicro_eq (t : ℝ) :
    meanVelocity (witnessMicroVel t) = meanVelocity (witnessMicroVel 0) ∧
      meanVelocity (witnessMicroVel 0) ≠ 0 := by
  have hcons := meanVelocity_microscopic_eq (fun _ _ ↦ rfl) isMicroscopicTraj_witnessMicro t
  have hval : meanVelocity (witnessMicroVel 0) = WithLp.toLp 2 ![1, 2] := by
    rw [meanVelocity_apply, Fin.sum_univ_three]
    dsimp only [witnessMicroVel]; simp only [neg_zero, Real.exp_zero, one_smul]
    ext k; fin_cases k <;> simp <;> norm_num
  refine ⟨hcons, fun h0 ↦ ?_⟩
  rw [hval] at h0; have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
  simp at hcoord

/-- Variance dissipation witness: `velocityVariance (witnessMicroVel t)` is antitone in `t`. -/
theorem velocityVariance_witnessMicro_antitone :
    Antitone (fun t ↦ velocityVariance (witnessMicroVel t)) :=
  antitone_velocityVariance_microscopic (fun _ _ ↦ rfl) (fun _ _ ↦ zero_le_one)
    isMicroscopicTraj_witnessMicro

/-- Strict variance decay witness: `velocityVariance (witnessMicroVel 1) < velocityVariance
(witnessMicroVel 0)`. -/
theorem velocityVariance_witnessMicro_strict_decay :
    velocityVariance (witnessMicroVel 1) < velocityVariance (witnessMicroVel 0) := by
  let vBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, -1]]
  have hval : ∀ t : ℝ, velocityVariance (witnessMicroVel t) = 4 * Real.exp (-2 * t) := fun t ↦ by
    have hmean : meanVelocity (witnessMicroVel t) = vBar := by
      rw [(meanVelocity_witnessMicro_eq t).1, meanVelocity_apply, Fin.sum_univ_three]
      dsimp only [witnessMicroVel]; simp only [neg_zero, Real.exp_zero, one_smul]
      ext k; fin_cases k <;> simp [vBar] <;> norm_num
    rw [velocityVariance_apply, hmean, Fin.sum_univ_three]
    have hterm : ∀ j : Fin 3,
        ‖witnessMicroVel t j - vBar‖ ^ 2 = Real.exp (-2 * t) * ‖w j‖ ^ 2 := fun j ↦ by
      dsimp only [witnessMicroVel]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-t) = -2 * t by ring]
    have hnorms : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 = 4 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add, hnorms]; ring
  rw [hval 1, hval 0]
  have hexp : Real.exp (-2 * 1) < Real.exp (-2 * 0) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Linear binary collision velocity equivalence $\Psi_{p, \eta}(v, v_*) =
((1 - \eta p) v + \eta p v_*, \, \eta p v + (1 - \eta p) v_*)$ when $\lvert 1 - 2 \eta p \rvert
\neq 0$. -/
noncomputable def constBinaryVelEquiv {d : ℕ} (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun q := ((1 - η * p) • q.1 + (η * p) • q.2, (η * p) • q.1 + (1 - η * p) • q.2)
  invFun q :=
    let c := 1 - 2 * η * p
    (((1 - η * p) / c) • q.1 - ((η * p) / c) • q.2,
      (-((η * p) / c)) • q.1 + ((1 - η * p) / c) • q.2)
  map_add' u v := Prod.ext
    (by ext i; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring)
    (by ext i; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring)
  map_smul' r q := Prod.ext
    (by ext i; simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; ring)
    (by ext i; simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; ring)
  left_inv q := by
    have hc : 1 - 2 * η * p ≠ 0 := abs_ne_zero.mp h
    set A := (1 - η * p) / (1 - 2 * η * p); set B := (η * p) / (1 - 2 * η * p)
    have h1 : (1 - η * p) * A - (η * p) * B = 1 := by
      rw [show (1 - η * p) * A - (η * p) * B = (1 - 2 * η * p) / (1 - 2 * η * p) by
        dsimp [A, B]; ring, div_self hc]
    have h2 : (1 - η * p) * B - (η * p) * A = 0 := by dsimp [A, B]; ring
    apply Prod.ext <;> ext i <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [show A * ((1 - η * p) * q.1 i + η * p * q.2 i) -
          B * (η * p * q.1 i + (1 - η * p) * q.2 i) =
          ((1 - η * p) * A - (η * p) * B) * q.1 i + ((1 - η * p) * B - (η * p) * A) * q.2 i
          from by ring, h1, h2]; ring
    · rw [show (-B) * ((1 - η * p) * q.1 i + η * p * q.2 i) +
          A * (η * p * q.1 i + (1 - η * p) * q.2 i) =
          ((1 - η * p) * A - (η * p) * B) * q.2 i - ((1 - η * p) * B - (η * p) * A) * q.1 i
          from by ring, h1, h2]; ring
  right_inv q := by
    have hc : 1 - 2 * η * p ≠ 0 := abs_ne_zero.mp h
    set A := (1 - η * p) / (1 - 2 * η * p); set B := (η * p) / (1 - 2 * η * p)
    have h1 : (1 - η * p) * A - (η * p) * B = 1 := by
      rw [show (1 - η * p) * A - (η * p) * B = (1 - 2 * η * p) / (1 - 2 * η * p) by
        dsimp [A, B]; ring, div_self hc]
    have h2 : (1 - η * p) * B - (η * p) * A = 0 := by dsimp [A, B]; ring
    apply Prod.ext <;> ext i <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [show (1 - η * p) * (A * q.1 i - B * q.2 i) + η * p * ((-B) * q.1 i + A * q.2 i) =
          ((1 - η * p) * A - (η * p) * B) * q.1 i - ((1 - η * p) * B - (η * p) * A) * q.2 i
          from by ring, h1, h2]; ring
    · rw [show η * p * (A * q.1 i - B * q.2 i) + (1 - η * p) * ((-B) * q.1 i + A * q.2 i) =
          ((1 - η * p) * A - (η * p) * B) * q.2 i - ((1 - η * p) * B - (η * p) * A) * q.1 i
          from by ring, h1, h2]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] lemma constBinaryVelEquiv_apply {d : ℕ} (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    constBinaryVelEquiv p η h q =
      ((1 - η * p) • q.1 + (η * p) • q.2, (η * p) • q.1 + (1 - η * p) • q.2) := rfl

@[simp, grind =] lemma constBinaryVelEquiv_symm_apply {d : ℕ} (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (constBinaryVelEquiv p η h).symm q =
      (((1 - η * p) / (1 - 2 * η * p)) • q.1 - ((η * p) / (1 - 2 * η * p)) • q.2,
        (-((η * p) / (1 - 2 * η * p))) • q.1 + ((1 - η * p) / (1 - 2 * η * p)) • q.2) := rfl

private lemma constBinaryVelEquiv_eq_binaryPostVel {d : ℕ} (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0)
    (x x_star : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    constBinaryVelEquiv p η h q =
      (binaryPostVel (fun _ _ ↦ p) 0 η (x, q.1) (x_star, q.2),
        binaryPostVel (fun _ _ ↦ p) 0 η (x_star, q.2) (x, q.1)) := by
  simp only [constBinaryVelEquiv_apply, binaryPostVel_apply, Pi.zero_apply, add_zero]
  apply Prod.ext <;>
    · ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact Jacobian determinant of `constBinaryVelEquiv`: $\det D\Psi_{p, \eta} = (1 - 2 \eta p)^d$.
-/
theorem det_fderiv_constBinaryVelEquiv {d : ℕ} (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (constBinaryVelEquiv (d := d) p η h) q).det = (1 - 2 * η * p) ^ d := by
  rw [(constBinaryVelEquiv (d := d) p η h).hasFDerivAt.fderiv]
  let S : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun v ↦ (v.1 + v.2, v.1 - v.2)
      invFun := fun w ↦ ((1 / 2 : ℝ) • (w.1 + w.2), (1 / 2 : ℝ) • (w.1 - w.2))
      map_add' := fun u v ↦ Prod.ext
        (by ext i; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring)
        (by ext i; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.sub_apply]; ring)
      map_smul' := fun c v ↦ Prod.ext (by simp [smul_add]) (by simp [smul_sub])
      left_inv := fun v ↦ Prod.ext
        (by ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring)
        (by ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      right_inv := fun w ↦ Prod.ext
        (by ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring)
        (by ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring) }
  let D : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    LinearMap.prodMap LinearMap.id ((1 - 2 * η * p) • LinearMap.id)
  have hS_apply : ∀ v, S v = (v.1 + v.2, v.1 - v.2) := fun _ ↦ rfl
  have hS_symm : ∀ w, S.symm w = ((1 / 2 : ℝ) • (w.1 + w.2), (1 / 2 : ℝ) • (w.1 - w.2)) :=
    fun _ ↦ rfl
  have hconj : (S : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ∘ₗ
      ((constBinaryVelEquiv (d := d) p η h :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).toLinearMap) ∘ₗ
      (S.symm : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = D := by
    apply LinearMap.ext; rintro ⟨u, w⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, hS_apply, hS_symm, constBinaryVelEquiv_apply, D,
      LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply]
    apply Prod.ext <;> ext i <;>
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj _ S, hconj]
  simp only [D, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
    mul_one, finrank_euclideanSpace_fin]

/-- Specialization of `integral_boltzmannOp_mul_eq_weakBoltzmannPairing` to the constant-`P`
binary diffeomorphism `constBinaryVelEquiv p η h`. -/
theorem integral_boltzmannOp_mul_eq_weakBoltzmannPairing_constKernel {d : ℕ}
    (p η : ℝ) (h : |1 - 2 * η * p| ≠ 0) (f φ : PhaseSpace d → ℝ)
    (hGain : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦
      let pre := (constBinaryVelEquiv p η h).symm (q.1.2, q.2.2)
      |(fderiv ℝ (constBinaryVelEquiv p η h) (pre.1, pre.2)).det|⁻¹ *
        f (q.1.1, pre.1) * f (q.2.1, pre.2) * φ q.1))
    (hWeakGain : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦
      φ (q.1.1, binaryPostVel (fun _ _ ↦ p) 0 η q.1 q.2) * (f q.1 * f q.2)))
    (hLoss : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ φ q.1 * (f q.1 * f q.2))) :
    (∫ z : PhaseSpace d, boltzmannOp (fun _ _ ↦ (constBinaryVelEquiv p η h).toEquiv) f z * φ z) =
      weakBoltzmannPairing (fun _ _ ↦ p) 0 η f φ :=
  integral_boltzmannOp_mul_eq_weakBoltzmannPairing (fun _ _ ↦ p) 0 η
    (fun _ _ ↦ (constBinaryVelEquiv p η h).toEquiv) f φ
    (fun _ _ _ ↦ (constBinaryVelEquiv p η h).differentiableAt)
    (fun _ _ q ↦ by
      change (fderiv ℝ (constBinaryVelEquiv (d := d) p η h) q).det ≠ 0
      rw [det_fderiv_constBinaryVelEquiv]; exact pow_ne_zero d (abs_ne_zero.mp h))
    (fun x x_star q ↦ constBinaryVelEquiv_eq_binaryPostVel p η h x x_star q)
    hGain hWeakGain hLoss

private lemma hasCompactSupport_phase2_box {g : PhaseSpace 2 × PhaseSpace 2 → ℝ}
    (hg : ∀ q : PhaseSpace 2 × PhaseSpace 2,
      (q.1 ∉ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 ∨
        q.2 ∉ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) → g q = 0) :
    HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact
    (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).prod
      ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))) fun q hq ↦ by
    by_contra hnot; apply hq; apply hg q
    simpa only [Set.mem_prod, not_and_or] using hnot

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`p = 1`, `η = 1 / 4`,
`|1 - 2 * η * p| = 1 / 2 ≠ 0`) with compactly supported continuous `f, φ`, matching `boltzmannOp`
with `weakBoltzmannPairing`. -/
theorem witness_constBinary_boltzmann_pairing :
    let p : ℝ := 1
    let η : ℝ := 1 / 4
    have hηp : |1 - 2 * η * p| ≠ 0 := by norm_num
    let Ψ := constBinaryVelEquiv (d := 2) p η hηp
    let f : PhaseSpace 2 → ℝ := fun z ↦ max 0 (1 - ‖z.1‖) * max 0 (1 - ‖z.2‖)
    let φ : PhaseSpace 2 → ℝ := fun z ↦ max 0 (1 - ‖z.1‖) * max 0 (1 - ‖z.2‖)
    (fderiv ℝ Ψ (0, 0)).det = (1 / 4 : ℝ) ∧
      (∫ z : PhaseSpace 2, boltzmannOp (fun _ _ ↦ Ψ.toEquiv) f z * φ z) =
        weakBoltzmannPairing (fun _ _ ↦ p) 0 η f φ := by
  intro p η hηp Ψ f φ
  refine ⟨by rw [det_fderiv_constBinaryVelEquiv]; norm_num [p, η], ?_⟩
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hφ_eq : φ = f := rfl
  have hf_zero : ∀ z : PhaseSpace 2, z ∉ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 →
      f z = 0 := fun z hz ↦ by
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and, not_le] at hz
    by_cases h1 : ‖z.1‖ ≤ 1
    · simp [f, max_eq_left (sub_nonpos.mpr (hz h1).le)]
    · simp [f, max_eq_left (sub_nonpos.mpr (lt_of_not_ge h1).le)]
  have hLoss_cont : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦ φ q.1 * (f q.1 * f q.2)) :=
    (hf_cont.comp continuous_fst).mul
      ((hf_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd))
  have hLoss_supp : HasCompactSupport
      (fun q : PhaseSpace 2 × PhaseSpace 2 ↦ φ q.1 * (f q.1 * f q.2)) :=
    hasCompactSupport_phase2_box fun q hq ↦ hq.elim (fun h1 ↦ by rw [hφ_eq, hf_zero q.1 h1]; ring)
      (fun h2 ↦ by rw [hf_zero q.2 h2]; ring)
  have hWeakGain_cont : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      φ (q.1.1, binaryPostVel (fun _ _ ↦ p) 0 η q.1 q.2) * (f q.1 * f q.2)) := by
    have hpost : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
        binaryPostVel (fun _ _ ↦ p) 0 η q.1 q.2) := by
      simp only [binaryPostVel_apply, Pi.zero_apply, add_zero]; fun_prop
    exact (hf_cont.comp (continuous_fst.fst.prodMk hpost)).mul
      ((hf_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd))
  have hWeakGain_supp : HasCompactSupport (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      φ (q.1.1, binaryPostVel (fun _ _ ↦ p) 0 η q.1 q.2) * (f q.1 * f q.2)) :=
    hasCompactSupport_phase2_box fun q hq ↦ hq.elim (fun h1 ↦ by rw [hf_zero q.1 h1]; ring)
      (fun h2 ↦ by rw [hf_zero q.2 h2]; ring)
  have hGain_eq : (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
        let pre := Ψ.symm (q.1.2, q.2.2)
        |(fderiv ℝ Ψ (pre.1, pre.2)).det|⁻¹ * f (q.1.1, pre.1) * f (q.2.1, pre.2) * φ q.1) =
      fun q : PhaseSpace 2 × PhaseSpace 2 ↦
        4 * f (q.1.1, (Ψ.symm (q.1.2, q.2.2)).1) *
          f (q.2.1, (Ψ.symm (q.1.2, q.2.2)).2) * φ q.1 := by
    funext q; dsimp only; rw [det_fderiv_constBinaryVelEquiv]
    have hnum : |(1 - 2 * η * p) ^ 2|⁻¹ = (4 : ℝ) := by norm_num [p, η]
    rw [hnum]
  have hGain_cont : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      let pre := Ψ.symm (q.1.2, q.2.2)
      |(fderiv ℝ Ψ (pre.1, pre.2)).det|⁻¹ * f (q.1.1, pre.1) * f (q.2.1, pre.2) * φ q.1) := by
    rw [hGain_eq]
    have hsymm : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦ Ψ.symm (q.1.2, q.2.2)) :=
      Ψ.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd.snd)
    exact (((continuous_const.mul
      (hf_cont.comp (continuous_fst.fst.prodMk (continuous_fst.comp hsymm)))).mul
      (hf_cont.comp (continuous_snd.fst.prodMk (continuous_snd.comp hsymm)))).mul
      (hf_cont.comp continuous_fst))
  have hGain_supp : HasCompactSupport (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      let pre := Ψ.symm (q.1.2, q.2.2)
      |(fderiv ℝ Ψ (pre.1, pre.2)).det|⁻¹ * f (q.1.1, pre.1) * f (q.2.1, pre.2) * φ q.1) :=
    hasCompactSupport_phase2_box fun q hq ↦ by
      dsimp only
      by_cases hq1 : q.1 ∈ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
      swap
      · rw [hφ_eq, hf_zero q.1 hq1]; ring
      have hq2 := hq.resolve_left (not_not.mpr hq1)
      by_cases hx2 : q.2.1 ∈ Metric.closedBall 0 1
      swap
      · rw [hf_zero (q.2.1, (Ψ.symm (q.1.2, q.2.2)).2) (fun hm ↦ hx2 hm.1)]; ring
      by_cases hp1 : (Ψ.symm (q.1.2, q.2.2)).1 ∈ Metric.closedBall 0 1
      swap
      · rw [hf_zero (q.1.1, (Ψ.symm (q.1.2, q.2.2)).1) (fun hm ↦ hp1 hm.2)]; ring
      by_cases hp2 : (Ψ.symm (q.1.2, q.2.2)).2 ∈ Metric.closedBall 0 1
      swap
      · rw [hf_zero (q.2.1, (Ψ.symm (q.1.2, q.2.2)).2) (fun hm ↦ hp2 hm.2)]; ring
      exfalso; apply hq2; refine ⟨hx2, ?_⟩
      have happly : Ψ (Ψ.symm (q.1.2, q.2.2)) = (q.1.2, q.2.2) := Ψ.apply_symm_apply _
      have hv2 : q.2.2 =
          (η * p) • (Ψ.symm (q.1.2, q.2.2)).1 + (1 - η * p) • (Ψ.symm (q.1.2, q.2.2)).2 := by
        have hsnd := congr_arg Prod.snd happly
        rw [constBinaryVelEquiv_apply] at hsnd; exact hsnd.symm
      simp only [Metric.mem_closedBall, dist_zero_right] at hp1 hp2 ⊢; rw [hv2]
      calc ‖(η * p) • (Ψ.symm (q.1.2, q.2.2)).1 + (1 - η * p) • (Ψ.symm (q.1.2, q.2.2)).2‖
          ≤ ‖(η * p) • (Ψ.symm (q.1.2, q.2.2)).1‖ +
              ‖(1 - η * p) • (Ψ.symm (q.1.2, q.2.2)).2‖ := norm_add_le _ _
        _ = |η * p| * ‖(Ψ.symm (q.1.2, q.2.2)).1‖ +
              |1 - η * p| * ‖(Ψ.symm (q.1.2, q.2.2)).2‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 / 4 : ℝ) * 1 + (3 / 4 : ℝ) * 1 := by
          have h14 : |η * p| = 1 / 4 := by norm_num [p, η]
          have h34 : |1 - η * p| = 3 / 4 := by norm_num [p, η]
          rw [h14, h34]; gcongr
        _ = 1 := by norm_num
  exact integral_boltzmannOp_mul_eq_weakBoltzmannPairing_constKernel p η hηp f φ
    (hGain_cont.integrable_of_hasCompactSupport hGain_supp)
    (hWeakGain_cont.integrable_of_hasCompactSupport hWeakGain_supp)
    (hLoss_cont.integrable_of_hasCompactSupport hLoss_supp)

end NonVacuityWitnesses

end Papers.arxiv_2404_02825
