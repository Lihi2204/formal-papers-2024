module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2407_07601.CantileverExamples
public import Papers.arxiv_2407_07601.CantileverJacobi
public import Papers.arxiv_2407_07601.JacobiNecessary
public import Papers.arxiv_2407_07601.JacobiSufficient

import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 24D Cantilever Shooting IVP, Conjugate-Point Stability Criteria, and Euler Buckling Witness

Backward `24`-dimensional linearized Hamiltonian shooting existence, reduction to the `3 × 3`
matrix Jacobi terminal-value problem (`jacobiMatrixOp`), fixed-free cantilever stability and
instability criteria via `stabilityMatrix`, and an exact `3D` compressed straight-rod Euler
buckling witness exhibiting both subcritical stability and supercritical conjugate-point
instability for S. P. C. Dhanakoti, *Stability of Cantilever-like Structures with Applications to
Soft Robot Arms*, `arXiv:2407.07601v1` (*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* Shooting reduction & global `24D` IVP existence:
  `cantileverShooting_jacobiMatrix`, `exists_cantilever_shooting_system`.
* Stability & instability criteria via `stabilityMatrix`:
  `cantilever_stabilityMatrix_det_iff_no_conjugatePoint`,
  `cantilever_secondVariation_pos_of_det_ne_zero`,
  `cantilever_secondVariation_neg_of_det_zero_interior`,
  `cantilever_secondVariation_nonpos_of_det_zero`,
  `cantilever_exists_stable_shooting_criteria`.
* Closed-form `3D` compressed cantilever witness (subcritical & buckled regimes):
  `compressedStraightRod_isEquilibrium`, `compressedStraightRod_projectedHessians`,
  `compressedStraightRod_stabilityMatrix_eq`,
  `compressedStraightRod_stable_of_lt_critical`,
  `compressedStraightRod_buckled_of_gt_critical`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), Section 3.2
(`\label{sec:Elastic_rods_Jacobi_condition}`, lines 506–549, `\label{eqn:Jacobi_equations}`–
`\label{eqn:linearized_bcs}`) and the fixed-free stability theorems of Section 2.

## Formalization Notes

All linearized tip boundary conditions in the shooting IVP use the repaired `-2` torque-derivative
form `SatisfiesRepairedLinearizedTipBC` established in `CantileverJacobi.lean`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2407_07601

/-! ### 1. Matrix Jacobi Reduction for 24D Rod Shooting Systems -/

section ShootingReduction

private lemma hasDerivWithinAt_stabilityMatrix_of_sol {l : ℝ}
    {P C U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hU : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt U (U' s) (Icc 0 l) s)
    (hU' : ∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt (fun τ k ↦ U τ k j) (fun k ↦ U' s k j) (Icc 0 l) s)
    {j : Fin 3} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) l) (hud : UniqueDiffOn ℝ (Icc 0 l)) :
    (fun k ↦ jacobiMatrixMomentum l P C U s k j) =
      jacobiMomentum l P C (fun τ k ↦ U τ k j) s := by
  have hd_col := (hU' j s hs).derivWithin (hud s hs)
  have hd_entry : ∀ a : Fin 3, derivWithin U (Icc 0 l) s a j = U' s a j := fun a ↦
    congrFun (congrFun ((hU s hs).derivWithin (hud s hs)) a) j
  ext k
  simp only [jacobiMatrixMomentum_apply, jacobiMomentum_apply, Matrix.add_apply,
    Matrix.mul_apply, mulVec, dotProduct, hd_col, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hd_entry a]

private lemma rodEquilibrium_hessian_regularity {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ}
    {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1) :
    ContDiffOn ℝ 2 q (Icc 0 l) ∧ (∀ s ∈ Icc (0 : ℝ) l, q s ≠ 0) ∧
      ContDiffOn ℝ 1 (projectedPbar (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s)) (Icc 0 l) ∧
      ContDiffOn ℝ 1 (projectedCbar l (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s)
        (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)) (Icc 0 l) ∧
      ContinuousOn (projectedQbar l (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s)
        (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
        (fun s ↦ rodHessianQQ K uHat F (q s) (derivWithin q (Icc 0 l) s) s)) (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, (projectedPbar (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s) s).PosDef) := by
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  have hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F := fun s hs ↦
    internalForce_eq_tipLoad_of_equilibrium hl heq hnat hs
  obtain ⟨hq2, _⟩ := contDiffOn_two_of_isRodHamiltonianEquilibriumOn hl hK huHat hK_ne heq hn
  have hq_ne : ∀ s ∈ Icc (0 : ℝ) l, q s ≠ 0 := fun s hs h0 ↦ by
    have hu := hunit s hs; simp [h0] at hu
  obtain ⟨hP1, hC1, hQ0⟩ := contDiffOn_projectedHessians (F := F) hl hK huHat hq2 hq_ne
  refine ⟨hq2, hq_ne, hP1, hC1, hQ0, fun s hs ↦ ?_⟩
  rw [projectedPbar_def]
  exact projected_strainHessian_posDef K (hunit s hs) s (hK_pos s hs)

private lemma contDiffOn_jacobiMatrixMomentum {l : ℝ} (hl : 0 < l)
    {Pbar Cbar U : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hP1 : ContDiffOn ℝ 1 Pbar (Icc 0 l)) (hC1 : ContDiffOn ℝ 1 Cbar (Icc 0 l))
    (hU2 : ContDiffOn ℝ 2 U (Icc 0 l)) :
    ContDiffOn ℝ 1 (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) := by
  have hud := uniqueDiffOn_Icc hl
  have hU1 : ContDiffOn ℝ 1 U (Icc 0 l) := hU2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hU'1 : ContDiffOn ℝ 1 (derivWithin U (Icc 0 l)) (Icc 0 l) :=
    hU2.derivWithin hud (by norm_num)
  have hmul : ∀ {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      ContDiffOn ℝ 1 A (Icc 0 l) → ContDiffOn ℝ 1 B (Icc 0 l) →
      ContDiffOn ℝ 1 (fun s ↦ A s * B s) (Icc 0 l) := fun hA hB ↦
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ by
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun r _ ↦
        ((contDiffOn_pi.1 (contDiffOn_pi.1 hA i)) r).mul
          ((contDiffOn_pi.1 (contDiffOn_pi.1 hB r)) j)
  have hC1T : ContDiffOn ℝ 1 (fun s ↦ (Cbar s)ᵀ) (Icc 0 l) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦
      (contDiffOn_pi.1 (contDiffOn_pi.1 hC1 j)) i
  rw [show jacobiMatrixMomentum l Pbar Cbar U =
      fun s ↦ Pbar s * derivWithin U (Icc 0 l) s + (Cbar s)ᵀ * U s from
    funext fun s ↦ jacobiMatrixMomentum_apply l Pbar Cbar U s]
  exact (hmul hP1 hU'1).add (hmul hC1T hU1)

/-- Any `24`-dimensional shooting solution `(dq, dμ : Fin 3 → ℝ → Fin 4 → ℝ)` along a unit
Hamiltonian rod equilibrium `(q, μ)` satisfying `dq j l = Bⱼ q(l)` and the repaired linearized
tip BC induces the `3 × 3` matrix Jacobi solution `U(s) = stabilityMatrix q dq s` on `[0, l]`
solving `jacobiMatrixOp l P̄ C̄ Q̄ U = 0`, `U(l) = 1`, and
`SatisfiesMatrixTerminalBC l P̄ C̄ B̄ U`. -/
theorem cantileverShooting_jacobiMatrix {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l)) :
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let Pbar := projectedPbar Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
    let Cbar := projectedCbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
      (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
    let Qbar := projectedQbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
      (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
      (fun s ↦ rodHessianQQ K uHat F (q s) (derivWithin q (Icc 0 l) s) s)
    let Bbar := projectedBbar (Proj l) (rodTipHessianB F Δ (q l))
    let U := stabilityMatrix q dq
    (∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq j s = 0) ∧
      ContDiffOn ℝ 2 U (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l Pbar Cbar Qbar U s = 0) ∧
      U l = 1 ∧ SatisfiesMatrixTerminalBC l Pbar Cbar Bbar U := by
  intro Proj Pbar Cbar Qbar Bbar U
  have hud := uniqueDiffOn_Icc hl
  have hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F := fun s hs ↦
    internalForce_eq_tipLoad_of_equilibrium hl heq hnat hs
  obtain ⟨hq2, hμ2⟩ := contDiffOn_two_of_isRodHamiltonianEquilibriumOn hl hK huHat hK_ne heq hn
  have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hμ1 := hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdq2 : ∀ j : Fin 3, ContDiffOn ℝ 2 (dq j) (Icc 0 l) := fun j ↦
    (contDiffOn_two_of_isLinearizedRodJacobiSolOn hl hK huHat hK_ne hq1 hμ1 (hsol j)).1
  have horth : ∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq j s = 0 := fun j s hs ↦ by
    rw [quat_dot_linearized_const_of_sol hl heq (hsol j) hs ⟨hl.le, le_rfl⟩,
      hql j, dot_quatGen_self]
  have hU2 : ContDiffOn ℝ 2 U (Icc 0 l) := contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ by
    have heqU : (fun s ↦ U s i j) = fun s ↦ (quatGen i *ᵥ q s) ⬝ᵥ dq j s :=
      funext fun s ↦ stabilityMatrix_apply q dq s i j
    rw [heqU]
    refine ContDiffOn.sum fun a _ ↦ ?_
    have hBq_a : ContDiffOn ℝ 2 (fun s ↦ (quatGen i *ᵥ q s) a) (Icc 0 l) := by
      simp only [mulVec, dotProduct]
      exact ContDiffOn.sum fun b _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq2) b)
    exact hBq_a.mul ((contDiffOn_pi.1 (hdq2 j)) a)
  have hcol : ∀ j : Fin 3, (fun τ k ↦ U τ k j) = fun τ ↦ (Proj τ)ᵀ *ᵥ dq j τ :=
    fun j ↦ funext fun τ ↦ funext fun i ↦ by
      simp [U, stabilityMatrix_apply, Proj, tangentBasisMatrix_apply, mulVec, dotProduct]
  have hcol_ext : ∀ j : Fin 3, IsAccessoryExtremalOn l Pbar Cbar Qbar (fun τ k ↦ U τ k j) :=
    fun j ↦ by
      rw [hcol j]
      exact (isAccessoryExtremalOn_tangentProj_of_linearizedRodJacobiSolOn hl hK huHat hK_ne
        heq hn hunit (hsol j) (horth j)).1
  have hcol_l : ∀ j : Fin 3, (fun k ↦ U l k j) = (Proj l)ᵀ *ᵥ dq j l := fun j ↦
    congrFun (hcol j) l
  have hcol_bc : ∀ j : Fin 3,
      jacobiMomentum l Pbar Cbar (fun τ k ↦ U τ k j) l + Bbar *ᵥ (fun k ↦ U l k j) = 0 :=
    fun j ↦ by
      rw [hcol j, hcol_l j]
      exact (satisfiesLinearizedBC_tangentProj_iff_repairedTipBC hl hK huHat hK_ne heq hnat hunit
        (hsol j) (horth j) (satisfiesRepairedLinearizedTipBC_iff.1 (htip j)).2).2 (htip j)
  have hUl : U l = 1 := by
    ext i j
    dsimp only [U]
    rw [stabilityMatrix_apply, hql j, quatGen_mulVec_dot_quatGen_mulVec, hunit l ⟨hl.le, le_rfl⟩]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let U' := derivWithin U (Icc 0 l)
  have hUd : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt U (U' s) (Icc 0 l) s := fun s hs ↦
    (hU2.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hU'col : ∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt (fun τ k ↦ U τ k j) (fun k ↦ U' s k j) (Icc 0 l) s := fun j s hs ↦
    hasDerivWithinAt_pi.2 fun k ↦
      (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hUd s hs) k)) j
  have hMom_col : ∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l,
      (fun k ↦ jacobiMatrixMomentum l Pbar Cbar U s k j) =
        jacobiMomentum l Pbar Cbar (fun τ k ↦ U τ k j) s := fun j s hs ↦
    hasDerivWithinAt_stabilityMatrix_of_sol hUd hU'col hs hud
  obtain ⟨hP1, hC1, _⟩ := contDiffOn_projectedHessians (F := F) hl hK huHat hq2
    (fun s hs h0 ↦ by have hu := hunit s hs; simp [h0] at hu)
  have hMom_cd : ContDiffOn ℝ 1 (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) :=
    contDiffOn_jacobiMatrixMomentum hl hP1 hC1 hU2
  have hOp : ∀ s ∈ Icc (0 : ℝ) l, jacobiMatrixOp l Pbar Cbar Qbar U s = 0 := fun s hs ↦ by
    ext i j
    have hm_d := (hMom_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hm_col_d : HasDerivWithinAt (jacobiMomentum l Pbar Cbar (fun τ k ↦ U τ k j))
        (fun k ↦ derivWithin (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) s k j) (Icc 0 l) s := by
      refine (hasDerivWithinAt_pi.2 fun k ↦
        (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hm_d k)) j).congr
        (fun τ hτ ↦ (hMom_col j τ hτ).symm) (hMom_col j s hs).symm
    have h1 := congrFun ((isAccessoryExtremalOn_iff.1 (hcol_ext j)).2 s hs) i
    have hd_col := (hU'col j s hs).derivWithin (hud s hs)
    have hU'entry : ∀ a : Fin 3, derivWithin U (Icc 0 l) s a j = U' s a j := fun a ↦
      congrFun (congrFun ((hUd s hs).derivWithin (hud s hs)) a) j
    rw [jacobiOp_def, hm_col_d.derivWithin (hud s hs), hd_col] at h1
    simp only [jacobiMatrixOp_def, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.zero_apply]
    simp only [Pi.add_apply, Pi.neg_apply, mulVec, dotProduct, Pi.zero_apply] at h1
    simpa only [hU'entry] using h1
  have hTerm : SatisfiesMatrixTerminalBC l Pbar Cbar Bbar U := by
    rw [satisfiesMatrixTerminalBC_iff]
    ext i j
    have hmom := congrFun (hMom_col j l ⟨hl.le, le_rfl⟩) i
    have hbc := congrFun (hcol_bc j) i
    have hmat : (Pbar l * derivWithin U (Icc 0 l) l) i j + ((Cbar l)ᵀ * U l) i j =
        jacobiMatrixMomentum l Pbar Cbar U l i j := by
      rw [jacobiMatrixMomentum_apply, Matrix.add_apply]
    simp only [Matrix.add_apply, Matrix.zero_apply]
    rw [hmat, hmom]
    simpa only [Pi.add_apply, Pi.zero_apply, jacobiMomentum_apply, Matrix.mul_apply, mulVec,
      dotProduct] using hbc
  exact ⟨horth, hU2, hOp, hUl, hTerm⟩

end ShootingReduction

/-! ### 2. Global Existence of the 24D Shooting IVP -/

section ShootingExistence

private def inlCLM : (Fin 4 → ℝ) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)

private def inrCLM : (Fin 4 → ℝ) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)

private def fstCLM : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)

private def sndCLM : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)

private def basisMat11 (a b : Fin 4) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  inlCLM.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
    (Pi.single b (1 : ℝ))).comp fstCLM)

private def basisMat12 (a b : Fin 4) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  inlCLM.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
    (Pi.single b (1 : ℝ))).comp sndCLM)

private def basisMat21 (a b : Fin 4) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  inrCLM.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
    (Pi.single b (1 : ℝ))).comp fstCLM)

private def basisMat22 (a b : Fin 4) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  inrCLM.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
    (Pi.single b (1 : ℝ))).comp sndCLM)

private lemma rankOne_fin4_sum_apply (u v x : Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, (u a * v b) •
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
        (Pi.single b (1 : ℝ))) x)) = (u ⬝ᵥ x) • v := by
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · simp; ring
  · intro b _ hbc; simp [hbc.symm]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private noncomputable def pairDiagCLM (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  inlCLM.comp ((Matrix.toLin' M).toContinuousLinearMap.comp fstCLM) +
    inrCLM.comp ((Matrix.toLin' M).toContinuousLinearMap.comp sndCLM)

private lemma pairDiagCLM_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    pairDiagCLM M z = (M *ᵥ z.1, M *ᵥ z.2) := by
  ext <;> simp [pairDiagCLM, inlCLM, inrCLM, fstCLM, sndCLM]

private noncomputable def rankOnePairCLM (c : ℝ) (u1 u2 v1 v2 : Fin 4 → ℝ) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    ((c * u1 a * v1 b) • basisMat11 a b + (c * u2 a * v1 b) • basisMat12 a b +
      (c * u1 a * v2 b) • basisMat21 a b + (c * u2 a * v2 b) • basisMat22 a b)

private lemma rankOnePairCLM_apply (c : ℝ) (u1 u2 v1 v2 : Fin 4 → ℝ)
    (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    rankOnePairCLM c u1 u2 v1 v2 z =
      ((c * (u1 ⬝ᵥ z.1 + u2 ⬝ᵥ z.2)) • v1,
       (c * (u1 ⬝ᵥ z.1 + u2 ⬝ᵥ z.2)) • v2) := by
  have hsum1 : ∀ (u v x : Fin 4 → ℝ) (i : Fin 4),
      (∑ a : Fin 4, ∑ b : Fin 4,
        (c * u a * v b) *
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
            (Pi.single b (1 : ℝ) : Fin 4 → ℝ)) x) i) =
        c * ((u ⬝ᵥ x) * v i) := fun u v x i ↦ by
    have h := congrFun (congrArg (c • ·) (rankOne_fin4_sum_apply u v x)) i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum] at h
    simpa only [mul_assoc] using h
  ext i
  · have h1 : (rankOnePairCLM c u1 u2 v1 v2 z).1 i =
        (∑ a : Fin 4, ∑ b : Fin 4,
          (c * u1 a * v1 b) *
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
              (Pi.single b (1 : ℝ) : Fin 4 → ℝ)) z.1) i) +
        (∑ a : Fin 4, ∑ b : Fin 4,
          (c * u2 a * v1 b) *
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
              (Pi.single b (1 : ℝ) : Fin 4 → ℝ)) z.2) i) := by
      simp [rankOnePairCLM, basisMat11, basisMat12, basisMat21, basisMat22, inlCLM, inrCLM,
        fstCLM, sndCLM, Prod.fst_sum, Finset.sum_add_distrib, Finset.sum_apply,
        -ContinuousLinearMap.smulRight_apply, -ContinuousLinearMap.proj_apply]
    rw [h1, hsum1 u1 v1 z.1 i, hsum1 u2 v1 z.2 i]
    simp; ring
  · have h2 : (rankOnePairCLM c u1 u2 v1 v2 z).2 i =
        (∑ a : Fin 4, ∑ b : Fin 4,
          (c * u1 a * v2 b) *
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
              (Pi.single b (1 : ℝ) : Fin 4 → ℝ)) z.1) i) +
        (∑ a : Fin 4, ∑ b : Fin 4,
          (c * u2 a * v2 b) *
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).smulRight
              (Pi.single b (1 : ℝ) : Fin 4 → ℝ)) z.2) i) := by
      simp [rankOnePairCLM, basisMat11, basisMat12, basisMat21, basisMat22, inlCLM, inrCLM,
        fstCLM, sndCLM, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_apply,
        -ContinuousLinearMap.smulRight_apply, -ContinuousLinearMap.proj_apply]
    rw [h2, hsum1 u1 v2 z.1 i, hsum1 u2 v2 z.2 i]
    simp; ring

private noncomputable def rodJacobiLinOp (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q μ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  (∑ j : Fin 3, rodHamOmega K uHat (q s) (μ s) s j • pairDiagCLM (quatGen j)) +
  (∑ j : Fin 3,
    rankOnePairCLM ((1 / 4 : ℝ) * (K s j)⁻¹)
      (-(quatGen j *ᵥ μ s)) (quatGen j *ᵥ q s) (quatGen j *ᵥ q s) (quatGen j *ᵥ μ s)) -
  inrCLM.comp ((Matrix.toLin' (dirGradMat 2 F)).toContinuousLinearMap.comp fstCLM)

private lemma rodJacobiLinOp_apply (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q μ : ℝ → Fin 4 → ℝ) (s : ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    rodJacobiLinOp K uHat F q μ s z =
      (∑ j : Fin 3,
        (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ z.1) +
          rodHamDeltaOmega K (q s) (μ s) z.1 z.2 s j • (quatGen j *ᵥ q s)),
       (∑ j : Fin 3,
        (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ z.2) +
          rodHamDeltaOmega K (q s) (μ s) z.1 z.2 s j • (quatGen j *ᵥ μ s))) -
        dirGradMat 2 F *ᵥ z.1) := by
  have hdelta : ∀ j : Fin 3,
      (1 / 4 : ℝ) * (K s j)⁻¹ * ((-(quatGen j *ᵥ μ s)) ⬝ᵥ z.1 + (quatGen j *ᵥ q s) ⬝ᵥ z.2) =
        rodHamDeltaOmega K (q s) (μ s) z.1 z.2 s j := fun j ↦ by
    rw [rodHamDeltaOmega_def, neg_dotProduct, dotProduct_comm (quatGen j *ᵥ q s) z.2,
      dotProduct_comm (quatGen j *ᵥ μ s) z.1, dotProduct_mulVec, ← mulVec_transpose,
      quatGen_transpose, neg_mulVec, neg_dotProduct, neg_neg,
      dotProduct_comm (quatGen j *ᵥ z.1) (μ s)]
    ring
  simp only [rodJacobiLinOp, sub_apply, add_apply, sum_apply, smul_apply, pairDiagCLM_apply,
    rankOnePairCLM_apply, hdelta, ContinuousLinearMap.comp_apply, inrCLM, fstCLM,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst',
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  ext i <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_apply]

private lemma continuousOn_rodJacobiLinOp {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ}
    {q μ : ℝ → Fin 4 → ℝ} {l : ℝ} (hK : ContinuousOn K (Icc 0 l))
    (huHat : ContinuousOn uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    (hq : ContinuousOn q (Icc 0 l)) (hμ : ContinuousOn μ (Icc 0 l)) :
    ContinuousOn (rodJacobiLinOp K uHat F q μ) (Icc 0 l) := by
  have hKinv : ∀ j : Fin 3, ContinuousOn (fun s ↦ (K s j)⁻¹) (Icc 0 l) := fun j ↦
    ((continuousOn_pi.1 hK) j).inv₀ fun s hs ↦ hK_ne s hs j
  have hmul_q : ∀ j : Fin 3, ContinuousOn (fun s ↦ quatGen j *ᵥ q s) (Icc 0 l) := fun j ↦
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hq) b)
  have hmul_μ : ∀ j : Fin 3, ContinuousOn (fun s ↦ quatGen j *ᵥ μ s) (Icc 0 l) := fun j ↦
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hμ) b)
  have hdot : ∀ {f g : ℝ → Fin 4 → ℝ}, ContinuousOn f (Icc 0 l) → ContinuousOn g (Icc 0 l) →
      ContinuousOn (fun s ↦ f s ⬝ᵥ g s) (Icc 0 l) := fun hf hg ↦
    continuousOn_finsetSum Finset.univ fun a _ ↦
      ((continuousOn_pi.1 hf) a).mul ((continuousOn_pi.1 hg) a)
  have hω : ∀ j : Fin 3, ContinuousOn (fun s ↦ rodHamOmega K uHat (q s) (μ s) s j) (Icc 0 l) :=
    fun j ↦ by
      simp_rw [rodHamOmega_def, hamiltonianMoment_apply]
      exact (((hKinv j).mul (continuousOn_const.mul (hdot hμ (hmul_q j)))).add
        ((continuousOn_pi.1 huHat) j)).mul continuousOn_const
  refine ((continuousOn_finsetSum Finset.univ fun j _ ↦
      (hω j).smul continuousOn_const).add
    (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun a _ ↦
        continuousOn_finsetSum Finset.univ fun b _ ↦ ?_)).sub continuousOn_const
  have hc : ContinuousOn (fun s ↦ (1 / 4 : ℝ) * (K s j)⁻¹) (Icc 0 l) :=
    continuousOn_const.mul (hKinv j)
  have hqa := (continuousOn_pi.1 (hmul_q j)) a
  have hqb := (continuousOn_pi.1 (hmul_q j)) b
  have hμa := (continuousOn_pi.1 (hmul_μ j)) a
  have hμb := (continuousOn_pi.1 (hmul_μ j)) b
  exact ((((hc.mul hμa.neg).mul hqb).smul continuousOn_const).add
      (((hc.mul hqa).mul hqb).smul continuousOn_const)).add
    (((hc.mul hμa.neg).mul hμb).smul continuousOn_const) |>.add
    (((hc.mul hqa).mul hμb).smul continuousOn_const)

/-- **Global existence of the `24`-dimensional shooting IVP**: along any `C¹` equilibrium data
`K, uHat, q, μ` on `[0, l]` (`0 < l`, `q · q = 1`, `SatisfiesRodNaturalBC`), backward integration
from `s = l` yields `3` pairs `(dq j, dμ j)` solving `IsLinearizedRodJacobiSolOn`, with
`dq j l = Bⱼ q(l)`, `SatisfiesRepairedLinearizedTipBC`, `q · dq j = 0`, and `dq j ∈ C²`. -/
theorem exists_cantilever_shooting_system {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1) :
    ∃ dq dμ : Fin 3 → ℝ → Fin 4 → ℝ,
      (∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j)) ∧
      (∀ j : Fin 3, dq j l = quatGen j *ᵥ q l) ∧
      (∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l)) ∧
      (∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq j s = 0) ∧
      (∀ j : Fin 3, ContDiffOn ℝ 2 (dq j) (Icc 0 l)) := by
  have hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F := fun s hs ↦
    internalForce_eq_tipLoad_of_equilibrium hl heq hnat hs
  obtain ⟨hq2, hμ2⟩ := contDiffOn_two_of_isRodHamiltonianEquilibriumOn hl hK huHat hK_ne heq hn
  have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hμ1 := hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hA_cont := continuousOn_rodJacobiLinOp (F := F) hK.continuousOn huHat.continuousOn hK_ne
    hq1.continuousOn hμ1.continuousOn
  have hmaps : MapsTo (fun s : ℝ ↦ l - s) (Icc 0 l) (Icc 0 l) := fun s hs ↦
    ⟨sub_nonneg.2 hs.2, sub_le_self l hs.1⟩
  let A_rev : ℝ → ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    fun τ ↦ -rodJacobiLinOp K uHat F q μ (l - τ)
  have hA_rev : ContinuousOn A_rev (Icc 0 l) :=
    (hA_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  let dq0 : Fin 3 → Fin 4 → ℝ := fun j ↦ quatGen j *ᵥ q l
  let dμ0 : Fin 3 → Fin 4 → ℝ := fun j ↦
    (∑ i : Fin 3,
      (2 * fderiv ℝ (tipTorqueComponent F Δ i) (q l) (dq0 j) -
        μ l ⬝ᵥ (quatGen i *ᵥ dq0 j)) • (quatGen i *ᵥ q l)) -
      (μ l ⬝ᵥ dq0 j) • q l
  have hsolve : ∀ j : Fin 3, ∃ Z : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ),
      Z l = (dq0 j, dμ0 j) ∧
      ∀ s ∈ Icc (0 : ℝ) l,
        HasDerivWithinAt Z (rodJacobiLinOp K uHat F q μ s (Z s)) (Icc 0 l) s := fun j ↦ by
    obtain ⟨Z_rev, hZ0, hZ_d, _⟩ :=
      ODE.exists_hasDerivWithinAt_linear_Icc hl.le hA_rev
        (f := fun _ ↦ (0 : (Fin 4 → ℝ) × (Fin 4 → ℝ))) continuousOn_const (dq0 j, dμ0 j)
    refine ⟨fun s ↦ Z_rev (l - s), by simp [hZ0], fun s hs ↦ ?_⟩
    have hsub : HasDerivWithinAt (fun τ : ℝ ↦ l - τ) (-1 : ℝ) (Icc 0 l) s := by
      simpa using ((hasDerivAt_id s).const_sub l).hasDerivWithinAt
    have hZ' := (hZ_d (l - s) (hmaps hs)).scomp s hsub hmaps
    refine hZ'.congr_deriv ?_
    simp [A_rev, sub_sub_cancel]
  choose Z hZl hZd using hsolve
  let dq : Fin 3 → ℝ → Fin 4 → ℝ := fun j s ↦ (Z j s).1
  let dμ : Fin 3 → ℝ → Fin 4 → ℝ := fun j s ↦ (Z j s).2
  have hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j) := fun j ↦ by
    rw [isLinearizedRodJacobiSolOn_iff]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd := (hZd j s hs).fst
      rwa [rodJacobiLinOp_apply] at hd
    · have hd := (hZd j s hs).snd
      rwa [rodJacobiLinOp_apply] at hd
  have hql : ∀ j : Fin 3, dq j l = dq0 j := fun j ↦ by simp [dq, hZl j]
  have hdμl : ∀ j : Fin 3, dμ j l = dμ0 j := fun j ↦ by simp [dμ, hZl j]
  have htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l) :=
    fun j ↦ by
      rw [satisfiesRepairedLinearizedTipBC_iff, hql j, hdμl j]
      have hql_u : q l ⬝ᵥ q l = 1 := hunit l ⟨hl.le, le_rfl⟩
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hzero : q l ⬝ᵥ (quatGen k *ᵥ q l) = 0 := dot_quatGen_self k (q l)
        simp only [dμ0, sub_dotProduct, sum_dotProduct, smul_dotProduct,
          quatGen_mulVec_dot_quatGen_mulVec, hql_u, hzero, mul_ite, mul_one, mul_zero,
          smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero]
        ring
      · simp only [dμ0, dotProduct_sub, dotProduct_sum, dotProduct_smul, dot_quatGen_self,
          smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_sub, hql_u, mul_one, add_neg_cancel]
  have horth : ∀ j : Fin 3, ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq j s = 0 := fun j s hs ↦ by
    rw [quat_dot_linearized_const_of_sol hl heq (hsol j) hs ⟨hl.le, le_rfl⟩,
      hql j, dot_quatGen_self]
  have hdq2 : ∀ j : Fin 3, ContDiffOn ℝ 2 (dq j) (Icc 0 l) := fun j ↦
    (contDiffOn_two_of_isLinearizedRodJacobiSolOn hl hK huHat hK_ne hq1 hμ1 (hsol j)).1
  exact ⟨dq, dμ, hsol, hql, htip, horth, hdq2⟩

end ShootingExistence

/-! ### 3. Cantilever Stability and Instability Theorems via `stabilityMatrix` -/

section CantileverStabilityCriteria

/-- **Stability-matrix non-conjugacy criterion**: for any `24D` shooting family `(dq, dμ)` along a
unit Hamiltonian rod equilibrium `(q, μ)`, the projected `3 × 3` Jacobi system `(P̄, C̄, Q̄, B̄)`
has no conjugate points in `[0, l]` iff `det (stabilityMatrix q dq s) ≠ 0` for all `s ∈ [0, l]`. -/
theorem cantilever_stabilityMatrix_det_iff_no_conjugatePoint {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l)) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    ¬ HasFreeEndConjugatePointOn l
        (projectedPbar Proj (fun s ↦ rodStrainHessianQPrime K (q s) s))
        (projectedCbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
          (fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s))
        (projectedQbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
          (fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s)
          (fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s))
        (projectedBbar (Proj l) (rodTipHessianB F Δ (q l))) (Icc 0 l) ↔
      ∀ s ∈ Icc (0 : ℝ) l, (stabilityMatrix q dq s).det ≠ 0 := by
  intro q' Proj
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  obtain ⟨_, _, hP1, hC1, hQ0, hP_pos⟩ :=
    rodEquilibrium_hessian_regularity hl hK huHat hK_pos heq hnat hunit
  obtain ⟨_, hU2, hOp, hUl, hTerm⟩ :=
    cantileverShooting_jacobiMatrix hl hK huHat hK_ne heq hnat hunit hsol hql htip
  exact not_hasFreeEndConjugatePointOn_iff_det_ne_zero_of_jacobiMatrix_terminal
    hl hP_pos hP1 hC1 hQ0 hU2 hOp hUl hTerm

/-- **Cantilever sufficient stability theorem**: when `det (stabilityMatrix q dq s) ≠ 0` on
`[0, l]`, every non-trivial `C¹` tangent perturbation `δq(s) = Π(q(s)) Λ(s)` vanishing at `s = 0`
has strictly positive second variation and strictly positive second directional derivative of
`decoupledRodEnergy`. -/
theorem cantilever_secondVariation_pos_of_det_ne_zero {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l))
    (hdet : ∀ s ∈ Icc (0 : ℝ) l, (stabilityMatrix q dq s).det ≠ 0)
    {Λ : ℝ → Fin 3 → ℝ} (hΛ : ContDiffOn ℝ 1 Λ (Icc 0 l)) (hΛ0 : Λ 0 = 0)
    (hΛ_ne : ∃ s ∈ Icc (0 : ℝ) l, Λ s ≠ 0) :
    let q' := derivWithin q (Icc 0 l)
    let δq : ℝ → Fin 4 → ℝ := fun s ↦ tangentBasisMatrix (q s) *ᵥ Λ s
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    0 < secondVariation l P_L C_L Q_L B_L δq ∧
      ∃ φ' : ℝ → ℝ,
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          HasDerivAt (fun τ : ℝ ↦ decoupledRodEnergy K uHat F Δ l (q + τ • δq)) (φ' ε) ε) ∧
        HasDerivAt φ' (2 * secondVariation l P_L C_L Q_L B_L δq) 0 := by
  intro q' δq P_L C_L Q_L B_L
  obtain ⟨hq2, hq_ne, hP1, hC1, hQ0, _⟩ :=
    rodEquilibrium_hessian_regularity hl hK huHat hK_pos heq hnat hunit
  have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hsv_eq, hPbar, hQ_symm, hB_symm⟩ :=
    secondVariation_decoupledRodEnergy_tangentProj hl hq2 hunit hK_pos hΛ
  have h_no_conj := (cantilever_stabilityMatrix_det_iff_no_conjugatePoint hl hK huHat hK_pos
    heq hnat hunit hsol hql htip).2 hdet
  have hpos_proj := secondVariation_pos_of_no_conjugatePoint_of_zero_left hl
    (fun s hs ↦ (hPbar s hs).2) hQ_symm hB_symm hP1 hC1 hQ0 h_no_conj hΛ hΛ0 hΛ_ne
  have hpos : 0 < secondVariation l P_L C_L Q_L B_L δq := by rw [hsv_eq]; exact hpos_proj
  have hδq1 : ContDiffOn ℝ 1 δq (Icc 0 l) := contDiffOn_pi.2 fun a ↦ by
    simp only [δq, mulVec, dotProduct, tangentBasisMatrix_apply]
    exact ContDiffOn.sum fun j _ ↦
      (ContDiffOn.sum fun b _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq1) b)).mul
        ((contDiffOn_pi.1 hΛ) j)
  exact ⟨hpos, hasDerivAt_second_decoupledRodEnergy hl hK.continuousOn huHat.continuousOn hq1
    hδq1 hq_ne⟩

private lemma exists_interior_conjugate_of_stabilityMatrix_det_zero {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l s₀ : ℝ} (hl : 0 < l) (hs₀ : s₀ ∈ Ioo 0 l)
    (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l))
    (hdet0 : (stabilityMatrix q dq s₀).det = 0) :
    HasFreeEndConjugatePointOn l
      (projectedPbar (fun s ↦ tangentBasisMatrix (q s)) (fun s ↦ rodStrainHessianQPrime K (q s) s))
      (projectedCbar l (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s)
        (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s))
      (projectedQbar l (fun s ↦ tangentBasisMatrix (q s))
        (fun s ↦ rodStrainHessianQPrime K (q s) s)
        (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
        (fun s ↦ rodHessianQQ K uHat F (q s) (derivWithin q (Icc 0 l) s) s))
      (projectedBbar (tangentBasisMatrix (q l)) (rodTipHessianB F Δ (q l))) (Ioo 0 l) := by
  set Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
  set Pbar := projectedPbar Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
  set Cbar := projectedCbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
    (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
  set Qbar := projectedQbar l Proj (fun s ↦ rodStrainHessianQPrime K (q s) s)
    (fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s)
    (fun s ↦ rodHessianQQ K uHat F (q s) (derivWithin q (Icc 0 l) s) s)
  set Bbar := projectedBbar (Proj l) (rodTipHessianB F Δ (q l))
  set U := stabilityMatrix q dq
  have hud := uniqueDiffOn_Icc hl
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  obtain ⟨_, _, hP1, hC1, _, _⟩ :=
    rodEquilibrium_hessian_regularity hl hK huHat hK_pos heq hnat hunit
  obtain ⟨_, hU2, hOpU, hUl, hTermU⟩ :=
    cantileverShooting_jacobiMatrix hl hK huHat hK_ne heq hnat hunit hsol hql htip
  obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  let h : ℝ → Fin 3 → ℝ := fun s ↦ U s *ᵥ c
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 l) := by
    rw [contDiffOn_pi]; intro i; simp only [h, mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦
      ((contDiffOn_pi.1 (contDiffOn_pi.1 hU2 i)) j).mul contDiffOn_const
  let U' := derivWithin U (Icc 0 l)
  have hUd : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt U (U' s) (Icc 0 l) s := fun s hs ↦
    (hU2.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hh_d : ∀ s ∈ Icc (0 : ℝ) l, derivWithin h (Icc 0 l) s = U' s *ᵥ c := fun s hs ↦ by
    have hd_ij : ∀ i j : Fin 3, HasDerivWithinAt (fun τ ↦ U τ i j) (U' s i j) (Icc 0 l) s :=
      fun i j ↦ hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hUd s hs) i) j
    have hd_h : HasDerivWithinAt h (U' s *ᵥ c) (Icc 0 l) s := hasDerivWithinAt_pi.2 fun i ↦ by
      simpa only [h, mulVec, dotProduct] using HasDerivWithinAt.fun_sum fun j _ ↦
        (hd_ij i j).mul_const (c j)
    exact hd_h.derivWithin (hud s hs)
  have hh_mom : ∀ s ∈ Icc (0 : ℝ) l,
      jacobiMomentum l Pbar Cbar h s = jacobiMatrixMomentum l Pbar Cbar U s *ᵥ c :=
    fun s hs ↦ by
      rw [jacobiMomentum_apply, hh_d s hs, jacobiMatrixMomentum_apply]
      dsimp only [h, U']
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hMom1 : ContDiffOn ℝ 1 (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) :=
    contDiffOn_jacobiMatrixMomentum hl hP1 hC1 hU2
  have hh_ext : IsAccessoryExtremalOn l Pbar Cbar Qbar h := by
    rw [isAccessoryExtremalOn_iff]; refine ⟨hh2, fun s hs ↦ ?_⟩
    have hMd := (hMom1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hMd_c : derivWithin (jacobiMomentum l Pbar Cbar h) (Icc 0 l) s =
        derivWithin (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) s *ᵥ c := by
      have hd_ij : ∀ i j : Fin 3,
          HasDerivWithinAt (fun τ ↦ jacobiMatrixMomentum l Pbar Cbar U τ i j)
            (derivWithin (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) s i j) (Icc 0 l) s :=
        fun i j ↦ hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hMd i) j
      have hd_mom : HasDerivWithinAt (jacobiMomentum l Pbar Cbar h)
          (derivWithin (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) s *ᵥ c) (Icc 0 l) s := by
        have hd_m : HasDerivWithinAt (fun τ ↦ jacobiMatrixMomentum l Pbar Cbar U τ *ᵥ c)
            (derivWithin (jacobiMatrixMomentum l Pbar Cbar U) (Icc 0 l) s *ᵥ c) (Icc 0 l) s :=
          hasDerivWithinAt_pi.2 fun i ↦ by
            simpa only [mulVec, dotProduct] using HasDerivWithinAt.fun_sum fun j _ ↦
              (hd_ij i j).mul_const (c j)
        exact hd_m.congr (fun τ hτ ↦ hh_mom τ hτ) (hh_mom s hs)
      exact hd_mom.derivWithin (hud s hs)
    rw [jacobiOp_def, hMd_c, hh_d s hs]
    have hop := congrArg (· *ᵥ c) (hOpU s hs)
    dsimp only [Pbar, Cbar, Qbar, Proj, U, U', h] at hop ⊢
    simpa only [jacobiMatrixOp_def, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, Matrix.zero_mulVec] using hop
  have hhl : h l = c := by
    dsimp only [h, U]; rw [hUl, one_mulVec]
  have hh_bc : Pbar l *ᵥ derivWithin h (Icc 0 l) l + (Cbar l)ᵀ *ᵥ h l + Bbar *ᵥ h l = 0 := by
    have ht := congrArg (· *ᵥ c) (satisfiesMatrixTerminalBC_iff.1 hTermU)
    have hhl_d := hh_d l ⟨hl.le, le_rfl⟩
    rw [hhl_d]
    dsimp only [Pbar, Cbar, Bbar, Proj, U, U', h] at ht ⊢
    simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.zero_mulVec] using ht
  exact hasFreeEndConjugatePointOn_iff.2 ⟨s₀, hs₀, isConjugateToFreeEnd_iff.2
    ⟨Ioo_subset_Icc_self hs₀, h, hh_ext, ⟨l, ⟨hl.le, le_rfl⟩, hhl ▸ hc_ne⟩, hc_ker, hh_bc⟩⟩

/-- **Cantilever instability theorem (strictly negative second variation)**: if
`det (stabilityMatrix q dq s₀) = 0` at an interior point `s₀ ∈ (0, l)`, there exists a
non-trivial `C²` tangent perturbation `δq(s) = Π(q(s)) Λ(s)` vanishing at `s = 0` (and
satisfying the linearized natural BC in tangent coordinates) with strictly negative second
variation and strictly negative second directional derivative of `decoupledRodEnergy`. -/
theorem cantilever_secondVariation_neg_of_det_zero_interior {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l s₀ : ℝ} (hl : 0 < l) (hs₀ : s₀ ∈ Ioo 0 l)
    (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l))
    (hdet0 : (stabilityMatrix q dq s₀).det = 0) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    ∃ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 2 Λ (Icc 0 l) ∧
      SatisfiesLinearizedBC l (projectedPbar Proj P_L) (projectedCbar l Proj P_L C_L)
        (projectedBbar (Proj l) B_L) Λ ∧
      (∃ s ∈ Icc (0 : ℝ) l, (Proj s *ᵥ Λ s) ≠ 0) ∧
      ContDiffOn ℝ 2 (fun s ↦ Proj s *ᵥ Λ s) (Icc 0 l) ∧
      (∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ (Proj s *ᵥ Λ s) = 0) ∧
      secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) < 0 ∧
      ∃ φ' : ℝ → ℝ,
        (∀ᶠ ε in 𝓝 (0 : ℝ),
          HasDerivAt (fun τ : ℝ ↦ decoupledRodEnergy K uHat F Δ l
            (q + τ • (fun s ↦ Proj s *ᵥ Λ s))) (φ' ε) ε) ∧
        HasDerivAt φ'
          (2 * secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s)) 0 := by
  intro q' Proj P_L C_L Q_L B_L
  obtain ⟨hq2, hq_ne, hP1, hC1, hQ0, hPbar⟩ :=
    rodEquilibrium_hessian_regularity hl hK huHat hK_pos heq hnat hunit
  have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hconj := exists_interior_conjugate_of_stabilityMatrix_det_zero hl hs₀ hK huHat hK_pos
    heq hnat hunit hsol hql htip hdet0
  obtain ⟨Λ, hΛ2, hΛ_bc, ⟨s₁, hs₁, hs₁_ne⟩, hneg⟩ :=
    exists_secondVariation_neg_of_hasInteriorConjugatePoint hl hPbar hP1 hC1 hQ0 hconj
  have hΛ1 := hΛ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hsv_eq, _, _, _⟩ :=
    secondVariation_decoupledRodEnergy_tangentProj hl hq2 hunit hK_pos hΛ1
  have hδq2 : ContDiffOn ℝ 2 (fun s ↦ Proj s *ᵥ Λ s) (Icc 0 l) := contDiffOn_pi.2 fun a ↦ by
    simp only [Proj, mulVec, dotProduct, tangentBasisMatrix_apply]
    exact ContDiffOn.sum fun j _ ↦
      (ContDiffOn.sum fun b _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq2) b)).mul
        ((contDiffOn_pi.1 hΛ2) j)
  have hδq1 := hδq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hneg' : secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) < 0 := by
    rw [hsv_eq]; exact hneg
  exact ⟨Λ, hΛ2, hΛ_bc,
    ⟨s₁, hs₁, fun h0 ↦ hs₁_ne ((tangent_proj_mulVec_injective (hunit s₁ hs₁)) (by simpa using h0))⟩,
    hδq2, fun s _ ↦ tangentBasisMatrix_mulVec_dot_self (q s) (Λ s), hneg',
    hasDerivAt_second_decoupledRodEnergy hl hK.continuousOn huHat.continuousOn hq1 hδq1 hq_ne⟩

/-- **Cantilever non-positivity theorem**: if `det (stabilityMatrix q dq s₀) = 0` for some
`s₀ ∈ [0, l]`, then there exists a non-trivial `C²` tangent perturbation `δq` with
`SatisfiesLinearizedBC` in tangent coordinates whose second variation is non-positive (`≤ 0`). -/
theorem cantilever_secondVariation_nonpos_of_det_zero {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l s₀ : ℝ} (hl : 0 < l) (hs₀ : s₀ ∈ Icc 0 l)
    (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ q l)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l))
    (hdet0 : (stabilityMatrix q dq s₀).det = 0) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    ∃ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 2 Λ (Icc 0 l) ∧
      SatisfiesLinearizedBC l (projectedPbar Proj P_L) (projectedCbar l Proj P_L C_L)
        (projectedBbar (Proj l) B_L) Λ ∧
      (∃ s ∈ Icc (0 : ℝ) l, (Proj s *ᵥ Λ s) ≠ 0) ∧
      secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) ≤ 0 := by
  intro q' Proj P_L C_L Q_L B_L
  obtain ⟨hq2, _, hP1, hC1, hQ0, hPbar⟩ :=
    rodEquilibrium_hessian_regularity hl hK huHat hK_pos heq hnat hunit
  have hconj : HasFreeEndConjugatePointOn l (projectedPbar Proj P_L)
      (projectedCbar l Proj P_L C_L) (projectedQbar l Proj P_L C_L Q_L)
      (projectedBbar (Proj l) B_L) (Icc 0 l) := by
    by_contra hnone
    have hdet_ne := (cantilever_stabilityMatrix_det_iff_no_conjugatePoint hl hK huHat hK_pos
      heq hnat hunit hsol hql htip).1 hnone s₀ hs₀
    exact hdet_ne hdet0
  obtain ⟨Λ, hΛ2, hΛ_bc, ⟨s₁, hs₁, hs₁_ne⟩, hle⟩ :=
    exists_secondVariation_nonpos_of_hasConjugatePoint hl hPbar hP1 hC1 hQ0 hconj
  have hΛ1 := hΛ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hsv_eq, _, _, _⟩ :=
    secondVariation_decoupledRodEnergy_tangentProj hl hq2 hunit hK_pos hΛ1
  refine ⟨Λ, hΛ2, hΛ_bc,
    ⟨s₁, hs₁, fun h0 ↦ hs₁_ne ((tangent_proj_mulVec_injective (hunit s₁ hs₁)) (by simpa using h0))⟩,
    by rw [hsv_eq]; exact hle⟩

/-- **End-to-end cantilever shooting theorem**: any `C¹` Hamiltonian rod equilibrium `(r, n, q, μ)`
with positive stiffness `K` and `q · q = 1` admits a `24D` backward shooting solution `(dq, dμ)`
whose `3 × 3` `stabilityMatrix` determinant characterizes conjugate points and stability vs.
instability of the decoupled rod energy functional. -/
theorem cantilever_exists_stable_shooting_criteria {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1) :
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      fun s ↦ rodHessianQQPrime K uHat (q s) (derivWithin q (Icc 0 l) s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      fun s ↦ rodHessianQQ K uHat F (q s) (derivWithin q (Icc 0 l) s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    ∃ dq dμ : Fin 3 → ℝ → Fin 4 → ℝ,
      (∀ j : Fin 3, IsLinearizedRodJacobiSolOn K uHat F l q μ (dq j) (dμ j)) ∧
      (∀ j : Fin 3, dq j l = quatGen j *ᵥ q l) ∧
      (∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq j l) (dμ j l)) ∧
      (¬ HasFreeEndConjugatePointOn l (projectedPbar Proj P_L) (projectedCbar l Proj P_L C_L)
        (projectedQbar l Proj P_L C_L Q_L) (projectedBbar (Proj l) B_L) (Icc 0 l) ↔
          ∀ s ∈ Icc (0 : ℝ) l, (stabilityMatrix q dq s).det ≠ 0) ∧
      ((∀ s ∈ Icc (0 : ℝ) l, (stabilityMatrix q dq s).det ≠ 0) →
        ∀ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 1 Λ (Icc 0 l) → Λ 0 = 0 →
          (∃ s ∈ Icc (0 : ℝ) l, Λ s ≠ 0) →
          0 < secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s)) ∧
      ((∃ s₀ ∈ Ioo (0 : ℝ) l, (stabilityMatrix q dq s₀).det = 0) →
        ∃ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 2 Λ (Icc 0 l) ∧
          SatisfiesLinearizedBC l (projectedPbar Proj P_L) (projectedCbar l Proj P_L C_L)
            (projectedBbar (Proj l) B_L) Λ ∧
          (∃ s ∈ Icc (0 : ℝ) l, (Proj s *ᵥ Λ s) ≠ 0) ∧
          secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) < 0) := by
  intro Proj P_L C_L Q_L B_L
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  obtain ⟨dq, dμ, hsol, hql, htip, _, _⟩ :=
    exists_cantilever_shooting_system hl hK huHat hK_ne heq hnat hunit
  refine ⟨dq, dμ, hsol, hql, htip,
    cantilever_stabilityMatrix_det_iff_no_conjugatePoint hl hK huHat hK_pos heq hnat hunit hsol
      hql htip,
    fun hdet Λ hΛ hΛ0 hΛ_ne ↦
      (cantilever_secondVariation_pos_of_det_ne_zero hl hK huHat hK_pos heq hnat hunit hsol hql
        htip hdet hΛ hΛ0 hΛ_ne).1,
    fun ⟨s₀, hs₀, hdet0⟩ ↦ by
      obtain ⟨Λ, hΛ2, hbc, hne, _, _, hneg, _⟩ :=
        cantilever_secondVariation_neg_of_det_zero_interior hl hs₀ hK huHat hK_pos heq hnat hunit
          hsol hql htip hdet0
      exact ⟨Λ, hΛ2, hbc, hne, hneg⟩⟩

end CantileverStabilityCriteria

/-! ### 4. Closed-Form 3D Compressed Straight Cantilever and Euler Buckling Witness -/

section EulerBucklingWitness

/-- Straight cantilever compressed by an axial dead tip load `F = ![0, 0, -P_c]` at arbitrary
clamp angle `θ` (`r(s) = s • e₃`, `q(s) ≡ clampQuat θ`, `μ(s) = (2 * P_c * s) • clampQuat θ`,
`n(s) ≡ F`, `û = 0`, `Δ = 0`) satisfies all `14D` Hamiltonian equilibrium ODEs and clamped/natural
boundary conditions on `[0, l]`. -/
theorem compressedStraightRod_isEquilibrium (EI K3 P_c l θ : ℝ) :
    let K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
    let F : Fin 3 → ℝ := ![0, 0, -P_c]
    let r : ℝ → Fin 3 → ℝ := fun s ↦ s • ![0, 0, 1]
    let n : ℝ → Fin 3 → ℝ := fun _ ↦ F
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
    let μ : ℝ → Fin 4 → ℝ := fun s ↦ (2 * P_c * s) • clampQuat θ
    IsRodHamiltonianEquilibriumOn K 0 l r n q μ ∧
      SatisfiesRodClampedBC (clampQuat θ) r q ∧
      SatisfiesRodNaturalBC F 0 l r n q μ ∧
      (∀ s, q s ⬝ᵥ q s = 1) := by
  intro K F r n q μ
  have hd3 : directorPoly 2 (clampQuat θ) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [directorPoly_two_def, clampQuat_def]
  have hd3J : (director3JacobianMatrix (clampQuat θ))ᵀ *ᵥ F = (-2 * P_c) • clampQuat θ := by
    ext i; fin_cases i <;>
      simp [director3JacobianMatrix_def, clampQuat_def, F, mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · ring
  have hm : ∀ s j, hamiltonianMoment j (q s) (μ s) = 0 := fun s j ↦ by
    simp only [hamiltonianMoment_apply, q, μ, smul_dotProduct, dot_quatGen_self,
      smul_eq_mul, mul_zero]
  have hμ_deriv : ∀ s : ℝ, HasDerivAt μ ((2 * P_c) • clampQuat θ) s := fun s ↦ by
    simpa [μ, smul_smul] using
      (((hasDerivAt_id s).const_mul (2 * P_c)).smul_const (clampQuat θ)).congr_deriv (by
        simp [mul_one])
  have hμ_sum : ∀ s : ℝ, (∑ j : Fin 3,
      (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + (0 : ℝ → Fin 3 → ℝ) s j) * (1 / 2 : ℝ)) •
        (quatGen j *ᵥ μ s)) = 0 := fun s ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hm s j]
    simp
  rw [isRodHamiltonianEquilibriumOn_def, satisfiesRodClampedBC_iff, satisfiesRodNaturalBC_def]
  refine ⟨⟨fun s _ ↦ by
      rw [hd3]
      exact ((hasDerivAt_id s).smul_const (![0, 0, 1] : Fin 3 → ℝ)).hasDerivWithinAt.congr_deriv
        (one_smul _ _),
    fun s _ ↦ (hasDerivAt_const s F).hasDerivWithinAt,
    fun s _ ↦ (hasDerivWithinAt_const s (Icc 0 l) (clampQuat θ)).congr_deriv (by
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      change (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + 0) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ q s) = 0
      rw [hm s j]
      simp),
    fun s _ ↦ (hμ_deriv s).hasDerivWithinAt.congr_deriv (by
      rw [hμ_sum s, hd3J]; ext i; simp)⟩,
    ⟨by simp [r], rfl⟩,
    ⟨by simp [n], fun j ↦ by
      rw [hm l j]
      simp [leverArm_def, crossProduct],
    by
      have hrn : r l ⬝ᵥ n l = -(P_c * l) := by
        simp [r, n, F, dotProduct, Fin.sum_univ_three]; ring
      dsimp only [μ, q]
      rw [smul_dotProduct, smul_eq_mul, clampQuat_dot_self θ, hrn]
      ring⟩,
    fun _ ↦ clampQuat_dot_self θ⟩

/-- Exact closed-form evaluation of the projected `3 × 3` Hessians `(P̄, C̄, Q̄, B̄)` along
`compressedStraightRod` (`Δ = 0`): `P̄ = 4 diag(EI, EI, K3)`, `C̄ = 0`,
`Q̄ = diag(-4 P_c, -4 P_c, 0)`, `B̄ = 0`. -/
theorem compressedStraightRod_projectedHessians (EI K3 P_c l θ : ℝ) :
    let K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
    let F : Fin 3 → ℝ := ![0, 0, -P_c]
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
    (∀ s : ℝ,
      projectedPbar (fun τ ↦ tangentBasisMatrix (q τ))
        (fun τ ↦ rodStrainHessianQPrime K (q τ) τ) s =
        (4 : ℝ) • Matrix.diagonal ![EI, EI, K3]) ∧
      (∀ s ∈ Icc (0 : ℝ) l,
        projectedCbar l (fun τ ↦ tangentBasisMatrix (q τ))
          (fun τ ↦ rodStrainHessianQPrime K (q τ) τ)
          (fun τ ↦ rodHessianQQPrime K 0 (q τ) (derivWithin q (Icc 0 l) τ) τ) s = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) l,
        projectedQbar l (fun τ ↦ tangentBasisMatrix (q τ))
          (fun τ ↦ rodStrainHessianQPrime K (q τ) τ)
          (fun τ ↦ rodHessianQQPrime K 0 (q τ) (derivWithin q (Icc 0 l) τ) τ)
          (fun τ ↦ rodHessianQQ K 0 F (q τ) (derivWithin q (Icc 0 l) τ) τ) s =
          Matrix.diagonal ![-4 * P_c, -4 * P_c, 0]) ∧
      projectedBbar (tangentBasisMatrix (q l)) (rodTipHessianB F 0 (q l)) = 0 := by
  intro K F q
  set q' := derivWithin q (Icc 0 l)
  set Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
  set P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
  set C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K 0 (q s) (q' s) s
  set Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K 0 F (q s) (q' s) s
  set B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F 0 (q l)
  have hunit : clampQuat θ ⬝ᵥ clampQuat θ = 1 := clampQuat_dot_self θ
  have hP : ∀ s : ℝ, projectedPbar Proj P_L s = (4 : ℝ) • Matrix.diagonal ![EI, EI, K3] :=
    fun s ↦ by
      rw [projectedPbar_def]
      exact projected_strainHessian_eq_four_mul_diagonal K hunit s
  have hq'_zero : ∀ s ∈ Icc (0 : ℝ) l, q' s = 0 := fun s _ ↦
    congrFun (derivWithin_const (Icc (0 : ℝ) l) (clampQuat θ)) s
  have hProj'_zero : ∀ s ∈ Icc (0 : ℝ) l, derivWithin Proj (Icc 0 l) s = 0 := fun s _ ↦
    congrFun (derivWithin_const (Icc (0 : ℝ) l) (tangentBasisMatrix (clampQuat θ))) s
  have hgq0 : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, quatStrainGradQ j (q s) (q' s) = 0 :=
    fun s hs j ↦ by simp [quatStrainGradQ_def, quatStrain_apply, hq'_zero s hs]
  have hm0 : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3,
      linearMoment K 0 (fun k ↦ quatStrain k (q s) (q' s)) s j = 0 :=
    fun s hs j ↦ by simp [linearMoment_apply, quatStrain_apply, hq'_zero s hs]
  have hvec0 : ∀ v : Fin 4 → ℝ, vecOuter (0 : Fin 4 → ℝ) v = 0 := fun v ↦ by
    ext a b; simp [vecOuter_apply]
  have hCL_zero : ∀ s ∈ Icc (0 : ℝ) l, C_L s = 0 := fun s hs ↦ by
    dsimp only [C_L]
    rw [rodHessianQQPrime_def]
    simp only [hgq0 s hs, hm0 s hs, hvec0, smul_zero, mul_zero, zero_smul, sub_zero,
      Finset.sum_const_zero]
  have hC : ∀ s ∈ Icc (0 : ℝ) l, projectedCbar l Proj P_L C_L s = 0 := fun s hs ↦ by
    simp [projectedCbar_def, hProj'_zero s hs, hCL_zero s hs]
  have hdm0 : ∀ i : Fin 3, dirGradMat i 0 = 0 := fun i ↦ by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [dirGradMat_zero_def, dirGradMat_one_def, dirGradMat_two_def]
  have hB : projectedBbar (Proj l) B_L = 0 := by
    have hB0 : B_L = 0 := by
      dsimp only [B_L]
      rw [rodTipHessianB_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      ext a b
      simp [dirHessMat_def, hdm0 i]
    simp [projectedBbar_def, hB0]
  have hQ : ∀ s ∈ Icc (0 : ℝ) l,
      projectedQbar l Proj P_L C_L Q_L s = Matrix.diagonal ![-4 * P_c, -4 * P_c, 0] := by
    intro s hs
    have hQL : Q_L s = -dirHessMat 2 F (clampQuat θ) := by
      dsimp only [Q_L]
      rw [rodHessianQQ_def]
      simp only [hgq0 s hs, hm0 s hs, hvec0, smul_zero, zero_smul, add_zero,
        Finset.sum_const_zero, zero_sub, q]
    rw [projectedQbar_def, hProj'_zero s hs, hCL_zero s hs, hQL]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    have hdirF : dirHessMat 2 F (clampQuat θ) = Matrix.diagonal ![4 * P_c, 4 * P_c, 0, 0] := by
      have hd3 : F ⬝ᵥ directorPoly 2 (clampQuat θ) = -P_c := by
        simp [F, directorPoly_two_def, clampQuat_def, dotProduct, Fin.sum_univ_three]
      have hvec : dirGradMat 2 F *ᵥ clampQuat θ = (-2 * P_c) • clampQuat θ := by
        ext a; fin_cases a <;>
          simp [F, dirGradMat_two_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
      have hmat : dirGradMat 2 F = Matrix.diagonal ![2 * P_c, 2 * P_c, -2 * P_c, -2 * P_c] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [F, dirGradMat_two_def]
      rw [dirHessMat_def, hunit, inv_one, one_pow, mul_one, hd3, hvec, hmat]
      ext a b; fin_cases a <;> fin_cases b <;> simp [vecOuter_apply] <;> ring
    rw [hdirF]
    have hB00 : (quatGen 0 *ᵥ clampQuat θ) 0 = Real.cos (θ / 2) := by
      simp [quatGen_zero_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hB01 : (quatGen 0 *ᵥ clampQuat θ) 1 = Real.sin (θ / 2) := by
      simp [quatGen_zero_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hB10 : (quatGen 1 *ᵥ clampQuat θ) 0 = -Real.sin (θ / 2) := by
      simp [quatGen_one_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hB11 : (quatGen 1 *ᵥ clampQuat θ) 1 = Real.cos (θ / 2) := by
      simp [quatGen_one_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hB20 : (quatGen 2 *ᵥ clampQuat θ) 0 = 0 := by
      simp [quatGen_two_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hB21 : (quatGen 2 *ᵥ clampQuat θ) 1 = 0 := by
      simp [quatGen_two_def, clampQuat_def, mulVec, dotProduct, Fin.sum_univ_four]
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have hform : ∀ i j : Fin 3,
        ((Proj s)ᵀ * (-Matrix.diagonal ![4 * P_c, 4 * P_c, 0, 0]) * Proj s) i j =
          -(4 * P_c) * ((quatGen i *ᵥ clampQuat θ) 0 * (quatGen j *ᵥ clampQuat θ) 0 +
            (quatGen i *ᵥ clampQuat θ) 1 * (quatGen j *ᵥ clampQuat θ) 1) := fun i j ↦ by
      simp [Proj, q, Matrix.mul_apply, tangentBasisMatrix_apply, Fin.sum_univ_four]
      ring
    have h3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k := fun P p0 p1 p2 k ↦ by
      fin_cases k <;> assumption
    ext i j
    refine h3 (fun a ↦ ∀ b : Fin 3,
        ((Proj s)ᵀ * (-Matrix.diagonal ![4 * P_c, 4 * P_c, 0, 0]) * Proj s) a b =
          Matrix.diagonal ![-4 * P_c, -4 * P_c, 0] a b)
      (h3 _ ?_ ?_ ?_) (h3 _ ?_ ?_ ?_) (h3 _ ?_ ?_ ?_) i j
    · rw [hform, hB00, hB01, Matrix.diagonal_apply_eq ![-4 * P_c, -4 * P_c, 0] 0]
      simp only [Matrix.cons_val_zero]
      linear_combination (-4 * P_c) * hcs
    · rw [hform, hB00, hB01, hB10, hB11, Matrix.diagonal_apply_ne _ zero_ne_one]; ring
    · rw [hform, hB20, hB21, Matrix.diagonal_apply_ne _ (by decide)]; ring
    · rw [hform, hB10, hB11, hB00, hB01, Matrix.diagonal_apply_ne _ one_ne_zero]; ring
    · rw [hform, hB10, hB11, Matrix.diagonal_apply_eq ![-4 * P_c, -4 * P_c, 0] 1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (-4 * P_c) * hcs
    · rw [hform, hB20, hB21, Matrix.diagonal_apply_ne _ (by decide)]; ring
    · rw [hform, hB20, hB21, Matrix.diagonal_apply_ne _ (by decide)]; ring
    · rw [hform, hB20, hB21, Matrix.diagonal_apply_ne _ (by decide)]; ring
    · rw [hform, hB20, hB21, Matrix.diagonal_apply_eq ![-4 * P_c, -4 * P_c, 0] 2]
      simp [Matrix.cons_val_two]
  exact ⟨hP, hC, hQ, hB⟩

private lemma hd_normed_to_inst_33 {X : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {X' : Matrix (Fin 3) (Fin 3) ℝ} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt X X' S t) :
    @HasDerivWithinAt ℝ _ (Matrix (Fin 3) (Fin 3) ℝ) Matrix.addCommGroup Matrix.module
      instTopologicalSpaceMatrix instContinuousSMulMatrix X X' S t := h

/-- **Exact `stabilityMatrix` formula for the compressed straight cantilever**: along
`compressedStraightRod`, any `24D` shooting solution `(dq, dμ)` has
`stabilityMatrix q dq s = diag(cos(k₀(l - s)), cos(k₀(l - s)), 1)` (`k₀ = √(P_c / EI)`), so
`(stabilityMatrix q dq s).det = Real.cos (Real.sqrt (P_c / EI) * (l - s)) ^ 2`. -/
theorem compressedStraightRod_stabilityMatrix_eq {EI K3 P_c l : ℝ} (hEI : 0 < EI)
    (hK3 : 0 < K3) (hPc : 0 ≤ P_c) (hl : 0 < l) (θ : ℝ) {dq dμ : Fin 3 → ℝ → Fin 4 → ℝ}
    (hsol : ∀ j : Fin 3, IsLinearizedRodJacobiSolOn (fun _ ↦ ![EI, EI, K3]) 0
      ![0, 0, -P_c] l (fun _ ↦ clampQuat θ) (fun s ↦ (2 * P_c * s) • clampQuat θ)
      (dq j) (dμ j))
    (hql : ∀ j : Fin 3, dq j l = quatGen j *ᵥ clampQuat θ)
    (htip : ∀ j : Fin 3, SatisfiesRepairedLinearizedTipBC ![0, 0, -P_c] 0
      (clampQuat θ) ((2 * P_c * l) • clampQuat θ) (dq j l) (dμ j l)) :
    let k₀ := Real.sqrt (P_c / EI)
    ∀ s ∈ Icc (0 : ℝ) l,
      stabilityMatrix (fun _ ↦ clampQuat θ) dq s =
        Matrix.diagonal ![Real.cos (k₀ * (l - s)), Real.cos (k₀ * (l - s)), 1] ∧
      (stabilityMatrix (fun _ ↦ clampQuat θ) dq s).det = Real.cos (k₀ * (l - s)) ^ 2 := by
  intro k₀ s hs
  set K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
  set F : Fin 3 → ℝ := ![0, 0, -P_c]
  set r : ℝ → Fin 3 → ℝ := fun s ↦ s • ![0, 0, 1]
  set n : ℝ → Fin 3 → ℝ := fun _ ↦ F
  set q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
  set μ : ℝ → Fin 4 → ℝ := fun s ↦ (2 * P_c * s) • clampQuat θ
  have ⟨heq, _, hnat, hunit⟩ := compressedStraightRod_isEquilibrium EI K3 P_c l θ
  have hK : ContDiffOn ℝ 1 K (Icc 0 l) := contDiffOn_const
  have hK_pos : ∀ τ ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K τ j := fun _ _ j ↦ by
    fin_cases j <;> simpa [K] using ‹_›
  have hK_ne : ∀ τ ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K τ j ≠ 0 := fun τ hτ j ↦ (hK_pos τ hτ j).ne'
  obtain ⟨_, hU₁2, hOp₁, hU₁l, hTerm₁⟩ :=
    cantileverShooting_jacobiMatrix hl hK contDiffOn_const hK_ne heq hnat
      (fun τ _ ↦ hunit τ) hsol hql htip
  obtain ⟨hPbar, hCbar, hQbar, hBbar⟩ :=
    compressedStraightRod_projectedHessians EI K3 P_c l θ
  set Pbar := projectedPbar (fun s ↦ tangentBasisMatrix (q s))
    (fun s ↦ rodStrainHessianQPrime K (q s) s)
  set Cbar := projectedCbar l (fun s ↦ tangentBasisMatrix (q s))
    (fun s ↦ rodStrainHessianQPrime K (q s) s)
    (fun s ↦ rodHessianQQPrime K 0 (q s) (derivWithin q (Icc 0 l) s) s)
  set Qbar := projectedQbar l (fun s ↦ tangentBasisMatrix (q s))
    (fun s ↦ rodStrainHessianQPrime K (q s) s)
    (fun s ↦ rodHessianQQPrime K 0 (q s) (derivWithin q (Icc 0 l) s) s)
    (fun s ↦ rodHessianQQ K 0 F (q s) (derivWithin q (Icc 0 l) s) s)
  set Bbar := projectedBbar (tangentBasisMatrix (q l)) (rodTipHessianB F 0 (q l))
  have hud := uniqueDiffOn_Icc hl
  let U₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun τ ↦ Matrix.diagonal ![Real.cos (k₀ * (l - τ)), Real.cos (k₀ * (l - τ)), 1]
  have hU₂2 : ContDiffOn ℝ 2 U₂ (Icc 0 l) := contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ by
    have hang : ContDiff ℝ 2 (fun τ : ℝ ↦ k₀ * (l - τ)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    have hc : ContDiffOn ℝ 2 (fun τ ↦ Real.cos (k₀ * (l - τ))) (Icc 0 l) :=
      (Real.contDiff_cos.comp hang).contDiffOn
    fin_cases i <;> fin_cases j <;> simp [U₂, hc, contDiffOn_const]
  have hang_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ k₀ * (l - t)) (-k₀) τ := fun τ ↦ by
    have hsub : HasDerivAt (fun t ↦ l - t) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub l
    exact (hsub.const_mul k₀).congr_deriv (by ring)
  have hcos_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.cos (k₀ * (l - t)))
      (k₀ * Real.sin (k₀ * (l - τ))) τ := fun τ ↦
    (by simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (k₀ * (l - τ))).comp τ (hang_d τ) :
      HasDerivAt (fun t ↦ Real.cos (k₀ * (l - t)))
        (-Real.sin (k₀ * (l - τ)) * (-k₀)) τ).congr_deriv (by ring)
  have hsin_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.sin (k₀ * (l - t)))
      (-k₀ * Real.cos (k₀ * (l - τ))) τ := fun τ ↦
    (by simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (k₀ * (l - τ))).comp τ (hang_d τ) :
      HasDerivAt (fun t ↦ Real.sin (k₀ * (l - t)))
        (Real.cos (k₀ * (l - τ)) * (-k₀)) τ).congr_deriv (by ring)
  let U₂' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun τ ↦ Matrix.diagonal ![k₀ * Real.sin (k₀ * (l - τ)), k₀ * Real.sin (k₀ * (l - τ)), 0]
  have hU₂'_d : ∀ τ ∈ Icc (0 : ℝ) l, derivWithin U₂ (Icc 0 l) τ = U₂' τ := fun τ hτ ↦ by
    have hd : HasDerivAt U₂ (U₂' τ) τ := hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [U₂, U₂', hcos_d τ, hasDerivAt_const]
    exact hd.hasDerivWithinAt.derivWithin (hud τ hτ)
  have hMom₂ : ∀ τ ∈ Icc (0 : ℝ) l,
      jacobiMatrixMomentum l Pbar Cbar U₂ τ =
        Matrix.diagonal ![4 * EI * k₀ * Real.sin (k₀ * (l - τ)),
          4 * EI * k₀ * Real.sin (k₀ * (l - τ)), 0] := fun τ hτ ↦ by
    rw [jacobiMatrixMomentum_apply, hPbar τ, hCbar τ hτ, hU₂'_d τ hτ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₂'] <;> ring
  have hk_sq : EI * k₀ ^ 2 = P_c := by
    rw [show k₀ ^ 2 = P_c / EI from Real.sq_sqrt (div_nonneg hPc hEI.le)]
    field_simp [hEI.ne']
  have hOp₂ : ∀ τ ∈ Icc (0 : ℝ) l, jacobiMatrixOp l Pbar Cbar Qbar U₂ τ = 0 := fun τ hτ ↦ by
    let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      Matrix.diagonal ![4 * EI * k₀ * Real.sin (k₀ * (l - t)),
        4 * EI * k₀ * Real.sin (k₀ * (l - t)), 0]
    let M' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      Matrix.diagonal ![-4 * P_c * Real.cos (k₀ * (l - t)),
        -4 * P_c * Real.cos (k₀ * (l - t)), 0]
    have hMd : HasDerivWithinAt (jacobiMatrixMomentum l Pbar Cbar U₂) (M' τ) (Icc 0 l) τ := by
      have hd : HasDerivAt M (M' τ) τ := hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
        fin_cases i <;> fin_cases j
        · convert (hsin_d τ).const_mul (4 * EI * k₀) using 1
          · ext t; simp [M]
          · simp [M', ← hk_sq]; ring
        · simp [M, M', hasDerivAt_const]
        · simp [M, M', hasDerivAt_const]
        · simp [M, M', hasDerivAt_const]
        · convert (hsin_d τ).const_mul (4 * EI * k₀) using 1
          · ext t; simp [M]
          · simp [M', ← hk_sq]; ring
        · simp [M, M', hasDerivAt_const]
        · simp [M, M', hasDerivAt_const]
        · simp [M, M', hasDerivAt_const]
        · simp [M, M', hasDerivAt_const]
      exact (hd.hasDerivWithinAt).congr hMom₂ (hMom₂ τ hτ)
    have hMd_eq := (hd_normed_to_inst_33 hMd).derivWithin (hud τ hτ)
    rw [jacobiMatrixOp_def]
    erw [hMd_eq]
    rw [hCbar τ hτ, hQbar τ hτ, hU₂'_d τ hτ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M', U₂]
  have hU₂l : U₂ l = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₂]
  have hTerm₂ : SatisfiesMatrixTerminalBC l Pbar Cbar Bbar U₂ := by
    rw [satisfiesMatrixTerminalBC_iff, ← jacobiMatrixMomentum_apply,
      hMom₂ l ⟨hl.le, le_rfl⟩, hBbar]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPpos : ∀ τ ∈ Icc (0 : ℝ) l, (Pbar τ).PosDef := fun τ hτ ↦ by
    dsimp only [Pbar]; rw [projectedPbar_def]
    exact projected_strainHessian_posDef K (hunit τ) τ (hK_pos τ hτ)
  have hq2 : ContDiffOn ℝ 2 q (Icc 0 l) := contDiffOn_const
  obtain ⟨hP1, hC1, hQ0⟩ := contDiffOn_projectedHessians hl hK contDiffOn_const hq2
    (fun τ _ h0 ↦ by have hu := hunit τ; simp [q, h0] at hu)
  have hU_eq := eq_on_of_jacobiMatrix_terminal hl hPpos hP1 hC1 hQ0 hU₁2 hOp₁ hU₁l hTerm₁
    hU₂2 hOp₂ hU₂l hTerm₂ hs
  refine ⟨hU_eq, ?_⟩
  rw [hU_eq, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

/-- **Subcritical stability of the compressed straight 3D cantilever**: when
`√(P_c / EI) * l < π / 2` (`EI, K3, l > 0`, `P_c ≥ 0`), no conjugate points exist on `[0, l]`,
the `stabilityMatrix` determinant is everywhere strictly positive on `[0, l]`, and every
non-trivial `C¹` tangent perturbation vanishing at `0` yields strictly positive second variation
and second directional derivative of `decoupledRodEnergy`. -/
theorem compressedStraightRod_stable_of_lt_critical {EI K3 P_c l : ℝ} (hEI : 0 < EI)
    (hK3 : 0 < K3) (hPc : 0 ≤ P_c) (hl : 0 < l)
    (hlt : Real.sqrt (P_c / EI) * l < Real.pi / 2) (θ : ℝ) :
    let K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
    let F : Fin 3 → ℝ := ![0, 0, -P_c]
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
    let μ : ℝ → Fin 4 → ℝ := fun s ↦ (2 * P_c * s) • clampQuat θ
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K 0 (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K 0 F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F 0 (q l)
    ∃ dq dμ : Fin 3 → ℝ → Fin 4 → ℝ,
      (∀ j : Fin 3, IsLinearizedRodJacobiSolOn K 0 F l q μ (dq j) (dμ j)) ∧
      (∀ s ∈ Icc (0 : ℝ) l, 0 < (stabilityMatrix q dq s).det) ∧
      ∀ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 1 Λ (Icc 0 l) → Λ 0 = 0 →
        (∃ s ∈ Icc (0 : ℝ) l, Λ s ≠ 0) →
        0 < secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) ∧
        ∃ φ' : ℝ → ℝ,
          (∀ᶠ ε in 𝓝 (0 : ℝ),
            HasDerivAt (fun τ : ℝ ↦ decoupledRodEnergy K 0 F 0 l
              (q + τ • (fun s ↦ Proj s *ᵥ Λ s))) (φ' ε) ε) ∧
          HasDerivAt φ' (2 * secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s)) 0 := by
  intro K F q μ q' Proj P_L C_L Q_L B_L
  obtain ⟨heq, _, hnat, hunit⟩ := compressedStraightRod_isEquilibrium EI K3 P_c l θ
  have hK : ContDiffOn ℝ 1 K (Icc 0 l) := contDiffOn_const
  have hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j := fun _ _ j ↦ by
    fin_cases j <;> simpa [K] using ‹_›
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  obtain ⟨dq, dμ, hsol, hql, htip, _, _⟩ :=
    exists_cantilever_shooting_system hl hK contDiffOn_const hK_ne heq hnat (fun s _ ↦ hunit s)
  have hdet_pos : ∀ s ∈ Icc (0 : ℝ) l, 0 < (stabilityMatrix q dq s).det := fun s hs ↦ by
    rw [(compressedStraightRod_stabilityMatrix_eq hEI hK3 hPc hl θ hsol hql htip s hs).2]
    have hk_nn : 0 ≤ Real.sqrt (P_c / EI) := Real.sqrt_nonneg _
    have hlo : -(Real.pi / 2) < Real.sqrt (P_c / EI) * (l - s) := by
      have h0 : 0 ≤ Real.sqrt (P_c / EI) * (l - s) := mul_nonneg hk_nn (sub_nonneg.2 hs.2)
      linarith [Real.pi_pos]
    have hhi : Real.sqrt (P_c / EI) * (l - s) < Real.pi / 2 := by
      have hle : Real.sqrt (P_c / EI) * (l - s) ≤ Real.sqrt (P_c / EI) * l :=
        mul_le_mul_of_nonneg_left (sub_le_self l hs.1) hk_nn
      exact hle.trans_lt hlt
    exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩)
  exact ⟨dq, dμ, hsol, hdet_pos, fun Λ hΛ hΛ0 hΛ_ne ↦
    cantilever_secondVariation_pos_of_det_ne_zero hl hK contDiffOn_const hK_pos heq hnat
      (fun s _ ↦ hunit s) hsol hql htip (fun s hs ↦ (hdet_pos s hs).ne') hΛ hΛ0 hΛ_ne⟩

/-- **Supercritical Euler buckling instability of the compressed straight 3D cantilever**: when
`π / 2 < √(P_c / EI) * l` (`EI, K3, P_c, l > 0`), the critical point
`s₀ = l - π / (2 √(P_c / EI)) ∈ (0, l)` is conjugate to the free end (`det (stabilityMatrix) = 0`),
yielding a non-trivial `C²` tangent perturbation `δq` vanishing at `s = 0` with strictly negative
second variation and strictly negative second directional derivative of `decoupledRodEnergy`. -/
theorem compressedStraightRod_buckled_of_gt_critical {EI K3 P_c l : ℝ} (hEI : 0 < EI)
    (hK3 : 0 < K3) (hPc : 0 < P_c) (hl : 0 < l)
    (hgt : Real.pi / 2 < Real.sqrt (P_c / EI) * l) (θ : ℝ) :
    let K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
    let F : Fin 3 → ℝ := ![0, 0, -P_c]
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
    let μ : ℝ → Fin 4 → ℝ := fun s ↦ (2 * P_c * s) • clampQuat θ
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K 0 (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K 0 F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F 0 (q l)
    let s₀ : ℝ := l - Real.pi / (2 * Real.sqrt (P_c / EI))
    ∃ dq dμ : Fin 3 → ℝ → Fin 4 → ℝ,
      (∀ j : Fin 3, IsLinearizedRodJacobiSolOn K 0 F l q μ (dq j) (dμ j)) ∧
      s₀ ∈ Ioo 0 l ∧ (stabilityMatrix q dq s₀).det = 0 ∧
      ∃ Λ : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 2 Λ (Icc 0 l) ∧
        SatisfiesLinearizedBC l (projectedPbar Proj P_L) (projectedCbar l Proj P_L C_L)
          (projectedBbar (Proj l) B_L) Λ ∧
        (∃ s ∈ Icc (0 : ℝ) l, (Proj s *ᵥ Λ s) ≠ 0) ∧
        secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) < 0 ∧
        ∃ φ' : ℝ → ℝ,
          (∀ᶠ ε in 𝓝 (0 : ℝ),
            HasDerivAt (fun τ : ℝ ↦ decoupledRodEnergy K 0 F 0 l
              (q + τ • (fun s ↦ Proj s *ᵥ Λ s))) (φ' ε) ε) ∧
          HasDerivAt φ' (2 * secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s)) 0 := by
  intro K F q μ q' Proj P_L C_L Q_L B_L s₀
  obtain ⟨heq, _, hnat, hunit⟩ := compressedStraightRod_isEquilibrium EI K3 P_c l θ
  have hK : ContDiffOn ℝ 1 K (Icc 0 l) := contDiffOn_const
  have hK_pos : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, 0 < K s j := fun _ _ j ↦ by
    fin_cases j <;> simpa [K] using ‹_›
  have hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0 := fun s hs j ↦ (hK_pos s hs j).ne'
  obtain ⟨dq, dμ, hsol, hql, htip, _, _⟩ :=
    exists_cantilever_shooting_system hl hK contDiffOn_const hK_ne heq hnat (fun s _ ↦ hunit s)
  have hk_pos : 0 < Real.sqrt (P_c / EI) := Real.sqrt_pos.2 (div_pos hPc hEI)
  have hs₀ : s₀ ∈ Ioo 0 l := by
    refine ⟨?_, ?_⟩
    · dsimp only [s₀]
      rw [sub_pos, div_lt_iff₀ (mul_pos two_pos hk_pos)]
      linarith
    · dsimp only [s₀]
      exact sub_lt_self l (div_pos Real.pi_pos (mul_pos two_pos hk_pos))
  have hdet0 : (stabilityMatrix q dq s₀).det = 0 := by
    rw [(compressedStraightRod_stabilityMatrix_eq hEI hK3 hPc.le hl θ hsol hql htip s₀
      (Ioo_subset_Icc_self hs₀)).2]
    have harg : Real.sqrt (P_c / EI) * (l - s₀) = Real.pi / 2 := by
      dsimp only [s₀]; field_simp [hk_pos.ne']; ring
    rw [harg, Real.cos_pi_div_two, zero_pow two_ne_zero]
  obtain ⟨Λ, hΛ2, hbc, hne, _, _, hneg, hderiv⟩ :=
    cantilever_secondVariation_neg_of_det_zero_interior hl hs₀ hK contDiffOn_const hK_pos
      heq hnat (fun s _ ↦ hunit s) hsol hql htip hdet0
  exact ⟨dq, dμ, hsol, hs₀, hdet0, Λ, hΛ2, hbc, hne, hneg, hderiv⟩

end EulerBucklingWitness

end Papers.arxiv_2407_07601
