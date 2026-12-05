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
public import Papers.arxiv_2407_07601.CantileverHessians

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linearized Kirchhoff Rod Jacobi System, Tip-BC Erratum, and Tangent Projection Reduction

Exact derivation of the linearized `8`-dimensional Hamiltonian Kirchhoff rod Jacobi ODEs, exact
resolution and counterexample witness for the linearized tip boundary condition erratum (`-2` vs
printed `+1` tip-torque derivative coefficient), `C²` smoothness bootstrapping on `[0, l]`, and
reduction of linearized Hamiltonian solutions in tangent coordinates `Λ(s) = Π(q(s))ᵀ δq(s)` to
`3 × 3` accessory extremals of the projected Jacobi system `(P̄, C̄, Q̄, B̄)` for S. P. C.
Dhanakoti, *Stability of Cantilever-like Structures with Applications to Soft Robot Arms*,
`arXiv:2407.07601v1` (*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* Tip-BC erratum & repaired tip Hessian relation:
  `rodTipGradB_dot_quatGen`, `rodTipGradB_dot_self`, `rodTipGradB_eq_of_naturalBC`,
  `projected_tipHessian_eq_repaired_torque`,
  `not_satisfiesRepairedLinearizedTipBC_of_satisfiesLinearizedTipBC`,
  `linearizedTipBC_erratum_witness`.
* Linearized rod Jacobi ODEs & regularity:
  `rodHamOmega`, `rodHamDeltaOmega`, `IsLinearizedRodJacobiSolOn`,
  `quat_dot_linearized_const_of_sol`, `contDiffOn_two_of_isRodHamiltonianEquilibriumOn`,
  `contDiffOn_two_of_isLinearizedRodJacobiSolOn`, `contDiffOn_projectedHessians`.
* Tangent-projection Jacobi reduction:
  `isAccessoryExtremalOn_tangentProj_of_linearizedRodJacobiSolOn`,
  `projected_momentum_terminal_eq_repairedTipBC`,
  `satisfiesLinearizedBC_tangentProj_iff_repairedTipBC`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), Section 3.2
(`\label{sec:Elastic_rods_Jacobi_condition}`, lines 470–549).

## Formalization Notes

See `README.md#formalization-notes`: `Arxiv.tex` line 535
omits the factor `-2` (printing `+1`) in front of `∂/∂q (Υ(l) × F)ᵢ δq(l)` relative to the
exact differentiation of `(1/2)(μ(l) · Bᵢ q(l)) - (Υ(q(l)) × F) · dᵢ(q(l)) = 0`
(`projected_tipHessian_eq_repaired_torque`, `linearizedTipBC_erratum_witness`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2407_07601

/-! ### 1. Tip Boundary Hessian Identity and Linearized Tip-BC Erratum -/

section LinearizedTipErratum

private lemma dot_cross_cyclic (a b c : Fin 3 → ℝ) :
    a ⬝ᵥ crossProduct b c = crossProduct c a ⬝ᵥ b := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

/-- Pairing `rodTipGradB F Δ q` with `Bₖ q` recovers `-2 * tipTorqueComponent F Δ k q` whenever
`q ≠ 0`. -/
theorem rodTipGradB_dot_quatGen (F Δ : Fin 3 → ℝ) (k : Fin 3) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    rodTipGradB F Δ q ⬝ᵥ (quatGen k *ᵥ q) = -2 * tipTorqueComponent F Δ k q := by
  rw [rodTipGradB_def, sum_dotProduct, tipTorqueComponent_apply, leverArm_def, map_sum,
    LinearMap.sum_apply, sum_dotProduct, Finset.mul_sum]
  simp only [dirGradVec_dot_quatGen _ hq, smul_dotProduct, smul_eq_mul,
    map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dot_cross_cyclic]
  ring

/-- The tip gradient `rodTipGradB F Δ q` is always orthogonal to `q` for `q ≠ 0`. -/
theorem rodTipGradB_dot_self (F Δ : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    rodTipGradB F Δ q ⬝ᵥ q = 0 := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero_of_ne hq
  rw [rodTipGradB_def, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [dirGradVec_def, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hquad : (dirGradMat i ((-Δ i) • F) *ᵥ q) ⬝ᵥ q =
      2 * ((-Δ i) • F ⬝ᵥ directorPoly i q) := by
    rw [dotProduct_comm, dot_directorPoly_eq_half_quad]; ring
  rw [hquad]
  field_simp [hq2]
  ring

/-- At a unit quaternion `q · q = 1` satisfying `SatisfiesRodNaturalBC F Δ l r n q_fn μ_fn`
(with `q = q_fn l`, `μ = μ_fn l`), `rodTipGradB F Δ q = -(μ - (μ · q) • q)`. -/
theorem rodTipGradB_eq_of_naturalBC {F Δ : Fin 3 → ℝ} {l : ℝ} {r n : ℝ → Fin 3 → ℝ}
    {q μ : ℝ → Fin 4 → ℝ} (hq : q l ⬝ᵥ q l = 1) (hnat : SatisfiesRodNaturalBC F Δ l r n q μ) :
    rodTipGradB F Δ (q l) = -(μ l - (μ l ⬝ᵥ q l) • q l) := by
  have hq_ne : q l ≠ 0 := fun h0 ↦ by simp [h0] at hq
  rw [satisfiesRodNaturalBC_def] at hnat
  have hdecomp_g := orthogonal_decomp_unit_quat hq (rodTipGradB F Δ (q l))
  have hdecomp_μ := orthogonal_decomp_unit_quat hq (μ l)
  rw [dotProduct_comm (q l) _, rodTipGradB_dot_self F Δ hq_ne, zero_smul, zero_add] at hdecomp_g
  rw [← hdecomp_g]
  have hcomp : ∀ i : Fin 3,
      ((quatGen i *ᵥ q l) ⬝ᵥ rodTipGradB F Δ (q l)) = -((quatGen i *ᵥ q l) ⬝ᵥ μ l) := fun i ↦ by
    have hm := hnat.2.1 i
    rw [hamiltonianMoment_apply] at hm
    rw [dotProduct_comm, rodTipGradB_dot_quatGen F Δ i hq_ne, tipTorqueComponent_apply,
      dotProduct_comm (quatGen i *ᵥ q l)]
    linarith
  simp_rw [hcomp, neg_smul, Finset.sum_neg_distrib]
  ext k
  have hk := congrFun hdecomp_μ k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply] at hk ⊢
  rw [dotProduct_comm (μ l) (q l)]
  linarith

private lemma quatGen_mulVec_dot_skew (i : Fin 3) (u v : Fin 4 → ℝ) :
    u ⬝ᵥ (quatGen i *ᵥ v) = -((quatGen i *ᵥ u) ⬝ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, quatGen_transpose, neg_mulVec, neg_dotProduct]

/-- Exact differentiation of the tip moment relation at a unit quaternion `q_l` satisfying
`SatisfiesRodNaturalBC F Δ l`:
`Bᵢ q_l · (B_L dq_l) = (μ_l · Bᵢ dq_l) + (μ_l · q_l) (Bᵢ q_l · dq_l) - 2 D_q τᵢ(q_l)(dq_l)`. -/
theorem projected_tipHessian_eq_repaired_torque {F Δ : Fin 3 → ℝ} {l : ℝ}
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ} (hq : q l ⬝ᵥ q l = 1)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ) (i : Fin 3) (dq_l : Fin 4 → ℝ) :
    (quatGen i *ᵥ q l) ⬝ᵥ (rodTipHessianB F Δ (q l) *ᵥ dq_l) =
      (μ l ⬝ᵥ (quatGen i *ᵥ dq_l)) + (μ l ⬝ᵥ q l) * ((quatGen i *ᵥ q l) ⬝ᵥ dq_l) -
        2 * fderiv ℝ (tipTorqueComponent F Δ i) (q l) dq_l := by
  have hq_ne : q l ≠ 0 := fun h0 ↦ by simp [h0] at hq
  have hg := hasFDerivAt_rodTipGradB F Δ hq_ne
  let Bmat : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.toLin' (quatGen i)).toContinuousLinearMap
  have hBmat : HasFDerivAt (fun x : Fin 4 → ℝ ↦ quatGen i *ᵥ x) Bmat (q l) := Bmat.hasFDerivAt
  have hc : ∀ a : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ rodTipGradB F Δ x a * (quatGen i *ᵥ x) a)
        ((quatGen i *ᵥ q l) a •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp
              (mulVecCLM (rodTipHessianB F Δ (q l))) +
          rodTipGradB F Δ (q l) a •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp Bmat)
        (q l) := fun a ↦ by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).hasFDerivAt.comp
      (q l) hg
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).hasFDerivAt.comp
      (q l) hBmat
    exact (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ by simp [smul_eq_mul]; ring)
  have hsum := (hc 0).add ((hc 1).add ((hc 2).add (hc 3)))
  let L_rhs : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    dotProductCLM (rodTipHessianB F Δ (q l) *ᵥ (quatGen i *ᵥ q l) -
      quatGen i *ᵥ rodTipGradB F Δ (q l))
  have hL : HasFDerivAt (fun x : Fin 4 → ℝ ↦ rodTipGradB F Δ x ⬝ᵥ (quatGen i *ᵥ x))
      ((dotProductCLM (quatGen i *ᵥ q l)).comp (mulVecCLM (rodTipHessianB F Δ (q l))) +
        (dotProductCLM (rodTipGradB F Δ (q l))).comp Bmat) (q l) := by
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ ?_)
    · simp [dotProduct, Fin.sum_univ_four, add_assoc]
    · simp [Bmat, dotProduct, Fin.sum_univ_four]; ring
  have htorq : HasFDerivAt (tipTorqueComponent F Δ i)
      ((-2 : ℝ)⁻¹ • ((dotProductCLM (quatGen i *ᵥ q l)).comp
        (mulVecCLM (rodTipHessianB F Δ (q l))) +
        (dotProductCLM (rodTipGradB F Δ (q l))).comp Bmat)) (q l) := by
    refine (hL.const_mul (-2 : ℝ)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hq_ne] with x hx
    simp only [rodTipGradB_dot_quatGen F Δ i hx]
    ring
  have hf := congrArg (· dq_l) htorq.fderiv
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply,
    mulVecCLM_apply, Bmat, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    smul_eq_mul] at hf
  have hgrad := rodTipGradB_eq_of_naturalBC hq hnat
  have hgrad_dot : rodTipGradB F Δ (q l) ⬝ᵥ (quatGen i *ᵥ dq_l) =
      -(μ l ⬝ᵥ (quatGen i *ᵥ dq_l)) - (μ l ⬝ᵥ q l) * ((quatGen i *ᵥ q l) ⬝ᵥ dq_l) := by
    rw [hgrad, neg_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      quatGen_mulVec_dot_skew i (q l) dq_l]
    ring
  rw [hgrad_dot] at hf
  linarith

/-- Whenever `fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l ≠ 0` for some `i`, a tuple satisfying
the printed `SatisfiesLinearizedTipBC` (`+1` torque coefficient) cannot satisfy
`SatisfiesRepairedLinearizedTipBC` (`-2` torque coefficient). -/
theorem not_satisfiesRepairedLinearizedTipBC_of_satisfiesLinearizedTipBC
    {F Δ : Fin 3 → ℝ} {q_l μ_l dq_l dμ_l : Fin 4 → ℝ}
    (hlin : SatisfiesLinearizedTipBC F Δ q_l μ_l dq_l dμ_l)
    (htorq : ∃ i : Fin 3, fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l ≠ 0) :
    ¬ SatisfiesRepairedLinearizedTipBC F Δ q_l μ_l dq_l dμ_l := by
  intro hrep
  obtain ⟨i, hi⟩ := htorq
  have h1 := (satisfiesLinearizedTipBC_iff.1 hlin).1 i
  have h2 := (satisfiesRepairedLinearizedTipBC_iff.1 hrep).1 i
  exact hi (by linarith)

/-- Concrete genuine-carrier counterexample showing the `README.md#formalization-notes` discrepancy
between the
printed `SatisfiesLinearizedTipBC` and the exact `SatisfiesRepairedLinearizedTipBC` at a genuine
unit-quaternion equilibrium tip `(q_l, μ_l)` satisfying `SatisfiesRodNaturalBC`. -/
theorem linearizedTipBC_erratum_witness :
    let F : Fin 3 → ℝ := ![0, -1, 0]
    let Δ : Fin 3 → ℝ := ![1, 0, 0]
    let q_l : Fin 4 → ℝ := ![0, 0, 0, 1]
    let μ_l : Fin 4 → ℝ := ![0, 0, -2, 0]
    let dq_l : Fin 4 → ℝ := quatGen 0 *ᵥ q_l
    let dμ_printed : Fin 4 → ℝ := ![0, 4, 0, 0]
    let dμ_repaired : Fin 4 → ℝ := ![0, -2, 0, 0]
    q_l ⬝ᵥ q_l = 1 ∧
      SatisfiesRodNaturalBC F Δ 1 (fun _ ↦ 0) (fun _ ↦ F) (fun _ ↦ q_l) (fun _ ↦ μ_l) ∧
      q_l ⬝ᵥ dq_l = 0 ∧
      fderiv ℝ (tipTorqueComponent F Δ 1) q_l dq_l = -2 ∧
      SatisfiesLinearizedTipBC F Δ q_l μ_l dq_l dμ_printed ∧
      ¬ SatisfiesRepairedLinearizedTipBC F Δ q_l μ_l dq_l dμ_printed ∧
      SatisfiesRepairedLinearizedTipBC F Δ q_l μ_l dq_l dμ_repaired ∧
      ¬ SatisfiesLinearizedTipBC F Δ q_l μ_l dq_l dμ_repaired := by
  intro F Δ q_l μ_l dq_l dμ_printed dμ_repaired
  have hq : q_l ⬝ᵥ q_l = 1 := by simp [q_l, dotProduct, Fin.sum_univ_four]
  have hdq : dq_l = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [dq_l, q_l, quatGen_zero_def]
  have hnat : SatisfiesRodNaturalBC F Δ 1 (fun _ ↦ 0) (fun _ ↦ F) (fun _ ↦ q_l) (fun _ ↦ μ_l) := by
    rw [satisfiesRodNaturalBC_def]
    refine ⟨by simp, fun i ↦ ?_, by simp [q_l, μ_l, dotProduct, Fin.sum_univ_four]⟩
    have hd0 : director 0 q_l = ![1, 0, 0] := by
      ext k; fin_cases k <;> simp [director_def, directorPoly_zero_def, q_l, dotProduct,
        Fin.sum_univ_four]
    have hlev : leverArm Δ q_l = ![1, 0, 0] := by
      rw [leverArm_def, Fin.sum_univ_three, hd0]; ext k; fin_cases k <;> simp [Δ]
    have hcross : crossProduct (leverArm Δ q_l) F = ![0, 0, -1] := by
      rw [hlev]; ext k; fin_cases k <;> simp [F, crossProduct]
    fin_cases i
    · simp [hamiltonianMoment_apply, hcross, quatGen_zero_def, director_def, directorPoly_zero_def,
        q_l, μ_l, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    · simp [hamiltonianMoment_apply, hcross, quatGen_one_def, director_def, directorPoly_one_def,
        q_l, μ_l, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    · simp [hamiltonianMoment_apply, hcross, quatGen_two_def, director_def, directorPoly_two_def,
        q_l, μ_l, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  have hB : rodTipHessianB F Δ q_l *ᵥ dq_l = ![0, 2, 0, 0] := by
    have hw0 : (-Δ 0) • F = ![0, 1, 0] := by ext k; fin_cases k <;> simp [Δ, F]
    have hw1 : (-Δ 1) • F = 0 := by ext k; fin_cases k <;> simp [Δ, F]
    have hw2 : (-Δ 2) • F = 0 := by ext k; fin_cases k <;> simp [Δ, F]
    have hdm : ∀ i w, w = (0 : Fin 3 → ℝ) → dirGradMat i w = 0 := fun i w hw ↦ by
      subst hw; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [dirGradMat_zero_def, dirGradMat_one_def, dirGradMat_two_def]
    rw [rodTipHessianB_def, Fin.sum_univ_three, hw0, hw1, hw2]
    have hz1 : dirHessMat 1 0 q_l = 0 := by
      ext a b; simp [dirHessMat_def, hdm 1 0 rfl, vecOuter_apply]
    have hz2 : dirHessMat 2 0 q_l = 0 := by
      ext a b; simp [dirHessMat_def, hdm 2 0 rfl, vecOuter_apply]
    rw [hz1, hz2, add_zero, add_zero]
    ext k; fin_cases k <;>
      simp [dirHessMat_def, dirGradMat_zero_def, directorPoly_zero_def, q_l, hdq, mulVec,
        dotProduct, vecOuter_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  have hfd : ∀ i : Fin 3, fderiv ℝ (tipTorqueComponent F Δ i) q_l dq_l = ![0, -2, 0] i := fun i ↦ by
    have hrep := projected_tipHessian_eq_repaired_torque hq hnat i dq_l
    rw [hB] at hrep
    have hBlhs : (quatGen i *ᵥ q_l) ⬝ᵥ ![0, 2, 0, 0] = (![0, 2, 0] : Fin 3 → ℝ) i := by
      fin_cases i <;> simp [q_l, quatGen_zero_def, quatGen_one_def, quatGen_two_def, dotProduct,
        mulVec, Fin.sum_univ_four]
    have hμq : μ_l ⬝ᵥ q_l = 0 := by simp [μ_l, q_l, dotProduct, Fin.sum_univ_four]
    have hμdq : μ_l ⬝ᵥ (quatGen i *ᵥ dq_l) = (![0, -2, 0] : Fin 3 → ℝ) i := by
      fin_cases i <;>
        (dsimp; simp [μ_l, hdq, quatGen_zero_def, quatGen_one_def, quatGen_two_def, mulVec,
          dotProduct, Fin.sum_univ_four])
    rw [hBlhs, hμq, zero_mul, add_zero, hμdq] at hrep
    fin_cases i <;> (dsimp at hrep ⊢; linarith)
  have hpr : SatisfiesLinearizedTipBC F Δ q_l μ_l dq_l dμ_printed := by
    rw [satisfiesLinearizedTipBC_iff]
    refine ⟨fun i ↦ ?_, by simp [μ_l, q_l, hdq, dμ_printed, dotProduct, Fin.sum_univ_four]⟩
    rw [hfd i]
    fin_cases i
    · dsimp
      simp [q_l, μ_l, hdq, dμ_printed, quatGen_zero_def, mulVec, dotProduct, Fin.sum_univ_four]
    · dsimp
      simp [q_l, μ_l, hdq, dμ_printed, quatGen_one_def, mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
    · dsimp
      simp [q_l, μ_l, hdq, dμ_printed, quatGen_two_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hrp : SatisfiesRepairedLinearizedTipBC F Δ q_l μ_l dq_l dμ_repaired := by
    rw [satisfiesRepairedLinearizedTipBC_iff]
    refine ⟨fun i ↦ ?_, by simp [μ_l, q_l, hdq, dμ_repaired, dotProduct, Fin.sum_univ_four]⟩
    rw [hfd i]
    fin_cases i
    · dsimp
      simp [q_l, μ_l, hdq, dμ_repaired, quatGen_zero_def, mulVec, dotProduct, Fin.sum_univ_four]
    · dsimp
      simp [q_l, μ_l, hdq, dμ_repaired, quatGen_one_def, mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
    · dsimp
      simp [q_l, μ_l, hdq, dμ_repaired, quatGen_two_def, mulVec, dotProduct, Fin.sum_univ_four]
  have h1ne : fderiv ℝ (tipTorqueComponent F Δ 1) q_l dq_l ≠ 0 := by rw [hfd 1]; norm_num
  refine ⟨hq, hnat, by simp [dq_l], by rw [hfd 1]; rfl, hpr,
    not_satisfiesRepairedLinearizedTipBC_of_satisfiesLinearizedTipBC hpr ⟨1, h1ne⟩,
    hrp, fun hlin ↦
      not_satisfiesRepairedLinearizedTipBC_of_satisfiesLinearizedTipBC hlin ⟨1, h1ne⟩ hrp⟩

end LinearizedTipErratum

/-! ### 2. Linearized Hamiltonian Rod Jacobi ODEs and `C²` Regularity -/

section LinearizedRodJacobi

/-- Angular-velocity coefficient `ωⱼ(q, μ; s) = ((Kⱼ(s))⁻¹ mⱼ(q, μ) + ûⱼ(s)) / 2` in the
canonical Kirchhoff Hamiltonian ODEs. -/
def rodHamOmega (K uHat : ℝ → Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) (j : Fin 3) : ℝ :=
  ((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ)

theorem rodHamOmega_def (K uHat : ℝ → Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) (j : Fin 3) :
    rodHamOmega K uHat q μ s j =
      ((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ) := by rfl

/-- Linearized angular-velocity perturbation
`δωⱼ(q, μ, δq, δμ; s) = (1 / 4) (Kⱼ(s))⁻¹ (δμ · Bⱼ q + μ · Bⱼ δq)`. -/
def rodHamDeltaOmega (K : ℝ → Fin 3 → ℝ) (q μ dq dμ : Fin 4 → ℝ) (s : ℝ) (j : Fin 3) : ℝ :=
  (1 / 4 : ℝ) * (K s j)⁻¹ * ((dμ ⬝ᵥ (quatGen j *ᵥ q)) + (μ ⬝ᵥ (quatGen j *ᵥ dq)))

theorem rodHamDeltaOmega_def (K : ℝ → Fin 3 → ℝ) (q μ dq dμ : Fin 4 → ℝ) (s : ℝ) (j : Fin 3) :
    rodHamDeltaOmega K q μ dq dμ s j =
      (1 / 4 : ℝ) * (K s j)⁻¹ * ((dμ ⬝ᵥ (quatGen j *ᵥ q)) + (μ ⬝ᵥ (quatGen j *ᵥ dq))) := by rfl

/-- Canonical `8`-dimensional linearized Kirchhoff rod Hamiltonian Jacobi system on `[0, l]`
(`Arxiv.tex` Eq. 27). -/
def IsLinearizedRodJacobiSolOn (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ) (l : ℝ)
    (q μ dq dμ : ℝ → Fin 4 → ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dq
    (∑ j : Fin 3,
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dq s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ q s))) (Icc 0 l) s) ∧
  (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dμ
    ((∑ j : Fin 3,
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dμ s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ μ s))) -
      dirGradMat 2 F *ᵥ dq s) (Icc 0 l) s)

theorem isLinearizedRodJacobiSolOn_def (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ) (l : ℝ)
    (q μ dq dμ : ℝ → Fin 4 → ℝ) :
    IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ =
      ((∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dq
        (∑ j : Fin 3,
          (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dq s) +
            rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ q s)))
          (Icc 0 l) s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dμ
        ((∑ j : Fin 3,
          (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dμ s) +
            rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ μ s))) -
          dirGradMat 2 F *ᵥ dq s) (Icc 0 l) s)) := by rfl

@[simp]
theorem isLinearizedRodJacobiSolOn_iff {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ} {l : ℝ}
    {q μ dq dμ : ℝ → Fin 4 → ℝ} :
    IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ ↔
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dq
        (∑ j : Fin 3,
          (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dq s) +
            rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ q s)))
          (Icc 0 l) s) ∧
      (∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt dμ
        ((∑ j : Fin 3,
          (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dμ s) +
            rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ μ s))) -
          dirGradMat 2 F *ᵥ dq s) (Icc 0 l) s) := by rfl

private lemma hasDerivWithinAt_dot_fin4 {a b : ℝ → Fin 4 → ℝ} {a' b' : Fin 4 → ℝ}
    {S : Set ℝ} {s : ℝ} (ha : HasDerivWithinAt a a' S s) (hb : HasDerivWithinAt b b' S s) :
    HasDerivWithinAt (fun τ ↦ a τ ⬝ᵥ b τ) (a' ⬝ᵥ b s + a s ⬝ᵥ b') S s := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun j _ ↦
      ((hasDerivWithinAt_pi.1 ha) j).mul ((hasDerivWithinAt_pi.1 hb) j) :
      HasDerivWithinAt (fun τ ↦ ∑ j : Fin 4, a τ j * b τ j)
        (∑ j : Fin 4, (a' j * b s j + a s j * b' j)) S s)

private lemma eq_of_hasDerivWithinAt_zero_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 < l) {f : ℝ → E}
    (hf : ∀ t ∈ Icc (0 : ℝ) l, HasDerivWithinAt f 0 (Icc 0 l) t)
    {s t₀ : ℝ} (hs : s ∈ Icc 0 l) (ht₀ : t₀ ∈ Icc 0 l) : f s = f t₀ := by
  have hud := uniqueDiffOn_Icc hl
  have hdiff : DifferentiableOn ℝ f (Icc 0 l) := fun t ht ↦ (hf t ht).differentiableWithinAt
  refine (convex_Icc (0 : ℝ) l).is_const_of_fderivWithin_eq_zero hdiff (fun t ht ↦ ?_) hs ht₀
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : fderivWithin ℝ f (Icc 0 l) t 1 = 0 := by
    rw [fderivWithin_derivWithin]; exact (hf t ht).derivWithin (hud t ht)
  rw [zero_apply, ← mul_one x, ← smul_eq_mul, map_smul, h1, smul_zero]

/-- Along any equilibrium `(q, μ)` and linearized Jacobi solution `(dq, dμ)`, the radial inner
product `q(s) · dq(s)` is conserved across `[0, l]`. -/
theorem quat_dot_linearized_const_of_sol {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ} {l : ℝ}
    (hl : 0 < l) {r n : ℝ → Fin 3 → ℝ} {q μ dq dμ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    {s s₀ : ℝ} (hs : s ∈ Icc (0 : ℝ) l) (hs₀ : s₀ ∈ Icc (0 : ℝ) l) :
    q s ⬝ᵥ dq s = q s₀ ⬝ᵥ dq s₀ := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  obtain ⟨_, _, hqt, _⟩ := heq
  obtain ⟨hdq, _⟩ := hsol
  refine eq_of_hasDerivWithinAt_zero_Icc hl (E := ℝ) (f := fun t ↦ q t ⬝ᵥ dq t)
    (fun t ht ↦ ?_) hs hs₀
  refine (hasDerivWithinAt_dot_fin4 (hqt t ht) (hdq t ht)).congr_deriv ?_
  rw [sum_dotProduct, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, dot_quatGen_self,
    smul_zero, add_zero, quatGen_mulVec_dot_skew j (q t) (dq t)]
  dsimp only [rodHamOmega]; ring

private lemma contDiffOn_dot_fin4 {k : WithTop ℕ∞} {f g : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S) :
    ContDiffOn ℝ k (fun s ↦ f s ⬝ᵥ g s) S :=
  ContDiffOn.sum fun a _ ↦ ((contDiffOn_pi.1 hf) a).mul ((contDiffOn_pi.1 hg) a)

private lemma contDiffOn_mulVec_const_fin4 {k : WithTop ℕ∞} (M : Matrix (Fin 4) (Fin 4) ℝ)
    {f : ℝ → Fin 4 → ℝ} {S : Set ℝ} (hf : ContDiffOn ℝ k f S) :
    ContDiffOn ℝ k (fun s ↦ M *ᵥ f s) S :=
  contDiffOn_pi.2 fun a ↦ by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun b _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hf) b)

private lemma contDiffOn_hamOmega {k : WithTop ℕ∞} {K uHat : ℝ → Fin 3 → ℝ}
    {q μ : ℝ → Fin 4 → ℝ} {l : ℝ} (hK : ContDiffOn ℝ k K (Icc 0 l))
    (huHat : ContDiffOn ℝ k uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    (hq : ContDiffOn ℝ k q (Icc 0 l)) (hμ : ContDiffOn ℝ k μ (Icc 0 l)) (j : Fin 3) :
    ContDiffOn ℝ k (fun s ↦ rodHamOmega K uHat (q s) (μ s) s j) (Icc 0 l) := by
  have hm : ContDiffOn ℝ k (fun s ↦ hamiltonianMoment j (q s) (μ s)) (Icc 0 l) := by
    simp_rw [hamiltonianMoment_apply]
    exact contDiffOn_const.mul
      (contDiffOn_dot_fin4 hμ (contDiffOn_mulVec_const_fin4 (quatGen j) hq))
  have hKinv : ContDiffOn ℝ k (fun s ↦ (K s j)⁻¹) (Icc 0 l) :=
    ((contDiffOn_pi.1 hK) j).inv fun s hs ↦ hK_ne s hs j
  simpa only [rodHamOmega_def] using
    ((hKinv.mul hm).add ((contDiffOn_pi.1 huHat) j)).mul contDiffOn_const

private lemma contDiffOn_hamDeltaOmega {k : WithTop ℕ∞} {K : ℝ → Fin 3 → ℝ}
    {q μ dq dμ : ℝ → Fin 4 → ℝ} {l : ℝ} (hK : ContDiffOn ℝ k K (Icc 0 l))
    (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    (hq : ContDiffOn ℝ k q (Icc 0 l)) (hμ : ContDiffOn ℝ k μ (Icc 0 l))
    (hdq : ContDiffOn ℝ k dq (Icc 0 l)) (hdμ : ContDiffOn ℝ k dμ (Icc 0 l)) (j : Fin 3) :
    ContDiffOn ℝ k (fun s ↦ rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j) (Icc 0 l) := by
  have hKinv : ContDiffOn ℝ k (fun s ↦ (K s j)⁻¹) (Icc 0 l) :=
    ((contDiffOn_pi.1 hK) j).inv fun s hs ↦ hK_ne s hs j
  have hd1 := contDiffOn_dot_fin4 hdμ (contDiffOn_mulVec_const_fin4 (quatGen j) hq)
  have hd2 := contDiffOn_dot_fin4 hμ (contDiffOn_mulVec_const_fin4 (quatGen j) hdq)
  simpa only [rodHamDeltaOmega_def] using (contDiffOn_const.mul hKinv).mul (hd1.add hd2)

private lemma contDiffOn_ham_rhs {k : WithTop ℕ∞} (hk : k ≤ 1) {K uHat : ℝ → Fin 3 → ℝ}
    {F : Fin 3 → ℝ} {l : ℝ} (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {q μ : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ k q (Icc 0 l)) (hμ : ContDiffOn ℝ k μ (Icc 0 l)) :
    ContDiffOn ℝ k (fun s ↦ ∑ j : Fin 3,
      rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ q s)) (Icc 0 l) ∧
    ContDiffOn ℝ k (fun s ↦ (∑ j : Fin 3,
      rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ μ s)) - dirGradMat 2 F *ᵥ q s)
      (Icc 0 l) := by
  have hω := contDiffOn_hamOmega (hK.of_le hk) (huHat.of_le hk) hK_ne hq hμ
  exact ⟨ContDiffOn.sum fun j _ ↦ (hω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hq),
    (ContDiffOn.sum fun j _ ↦ (hω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hμ)).sub
      (contDiffOn_mulVec_const_fin4 (dirGradMat 2 F) hq)⟩

/-- Any Hamiltonian rod equilibrium `(q, μ)` on `[0, l]` (`0 < l`) with `C¹` nonvanishing
stiffness `K`, `C¹` intrinsic curvature `uHat`, and constant internal force `n ≡ F` is `C²` on
`[0, l]`. -/
theorem contDiffOn_two_of_isRodHamiltonianEquilibriumOn {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ}
    {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F) :
    ContDiffOn ℝ 2 q (Icc 0 l) ∧ ContDiffOn ℝ 2 μ (Icc 0 l) := by
  have hud := uniqueDiffOn_Icc hl
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  obtain ⟨_, _, hqt, hμt⟩ := heq
  let rhsQ : ℝ → Fin 4 → ℝ := fun s ↦ ∑ j : Fin 3,
    rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ q s)
  let rhsMu : ℝ → Fin 4 → ℝ := fun s ↦ (∑ j : Fin 3,
    rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ μ s)) - dirGradMat 2 F *ᵥ q s
  have hqd_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin q (Icc 0 l) s = rhsQ s := fun s hs ↦
    (hqt s hs).derivWithin (hud s hs)
  have hμd_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin μ (Icc 0 l) s = rhsMu s := fun s hs ↦ by
    have h1 := (hμt s hs).derivWithin (hud s hs)
    simpa only [rhsMu, rodHamOmega_def, hn s hs, dirGradMat_two_mulVec] using h1
  have h0 := contDiffOn_ham_rhs (k := 0) (F := F) zero_le_one hK huHat hK_ne
    (contDiffOn_zero.2 fun s hs ↦ (hqt s hs).continuousWithinAt)
    (contDiffOn_zero.2 fun s hs ↦ (hμt s hs).continuousWithinAt)
  have hq1 : ContDiffOn ℝ 1 q (Icc 0 l) := (contDiffOn_one_iff_derivWithin hud).2
    ⟨fun s hs ↦ (hqt s hs).differentiableWithinAt,
      (contDiffOn_zero.1 h0.1).congr fun s hs ↦ hqd_eq s hs⟩
  have hμ1 : ContDiffOn ℝ 1 μ (Icc 0 l) := (contDiffOn_one_iff_derivWithin hud).2
    ⟨fun s hs ↦ (hμt s hs).differentiableWithinAt,
      (contDiffOn_zero.1 h0.2).congr fun s hs ↦ hμd_eq s hs⟩
  have h1 := contDiffOn_ham_rhs (k := 1) (F := F) le_rfl hK huHat hK_ne hq1 hμ1
  exact ⟨(contDiffOn_succ_iff_derivWithin hud).2
      ⟨hq1.differentiableOn one_ne_zero, by simp, h1.1.congr hqd_eq⟩,
    (contDiffOn_succ_iff_derivWithin hud).2
      ⟨hμ1.differentiableOn one_ne_zero, by simp, h1.2.congr hμd_eq⟩⟩

private lemma contDiffOn_jacobi_rhs {k : WithTop ℕ∞} (hk : k ≤ 1) {K uHat : ℝ → Fin 3 → ℝ}
    {F : Fin 3 → ℝ} {l : ℝ} (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {q μ dq dμ : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 l))
    (hμ : ContDiffOn ℝ 1 μ (Icc 0 l)) (hdq : ContDiffOn ℝ k dq (Icc 0 l))
    (hdμ : ContDiffOn ℝ k dμ (Icc 0 l)) :
    ContDiffOn ℝ k (fun s ↦ ∑ j : Fin 3,
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dq s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ q s))) (Icc 0 l) ∧
    ContDiffOn ℝ k (fun s ↦ (∑ j : Fin 3,
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dμ s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ μ s))) -
      dirGradMat 2 F *ᵥ dq s) (Icc 0 l) := by
  have hqk := hq.of_le hk; have hμk := hμ.of_le hk
  have hω := contDiffOn_hamOmega (hK.of_le hk) (huHat.of_le hk) hK_ne hqk hμk
  have hδω := contDiffOn_hamDeltaOmega (hK.of_le hk) hK_ne hqk hμk hdq hdμ
  refine ⟨ContDiffOn.sum fun j _ ↦
      ((hω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hdq)).add
        ((hδω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hqk)),
    (ContDiffOn.sum fun j _ ↦
      ((hω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hdμ)).add
        ((hδω j).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hμk))).sub
      (contDiffOn_mulVec_const_fin4 (dirGradMat 2 F) hdq)⟩

/-- Any linearized rod Jacobi solution `(dq, dμ)` along a `C¹` reference curve `(q, μ)` on
`[0, l]` (`0 < l`) with `C¹` nonvanishing `K` and `C¹` `uHat` is `C²` on `[0, l]`. -/
theorem contDiffOn_two_of_isLinearizedRodJacobiSolOn {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ}
    {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {q μ dq dμ : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 l))
    (hμ : ContDiffOn ℝ 1 μ (Icc 0 l)) (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ) :
    ContDiffOn ℝ 2 dq (Icc 0 l) ∧ ContDiffOn ℝ 2 dμ (Icc 0 l) := by
  have hud := uniqueDiffOn_Icc hl
  obtain ⟨hdq, hdμ⟩ := hsol
  have hdq_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin dq (Icc 0 l) s = _ := fun s hs ↦
    (hdq s hs).derivWithin (hud s hs)
  have hdμ_eq : ∀ s ∈ Icc (0 : ℝ) l, derivWithin dμ (Icc 0 l) s = _ := fun s hs ↦
    (hdμ s hs).derivWithin (hud s hs)
  have h0 := contDiffOn_jacobi_rhs (k := 0) (F := F) zero_le_one hK huHat hK_ne hq hμ
    (contDiffOn_zero.2 fun s hs ↦ (hdq s hs).continuousWithinAt)
    (contDiffOn_zero.2 fun s hs ↦ (hdμ s hs).continuousWithinAt)
  have hdq1 : ContDiffOn ℝ 1 dq (Icc 0 l) := (contDiffOn_one_iff_derivWithin hud).2
    ⟨fun s hs ↦ (hdq s hs).differentiableWithinAt,
      (contDiffOn_zero.1 h0.1).congr fun s hs ↦ hdq_eq s hs⟩
  have hdμ1 : ContDiffOn ℝ 1 dμ (Icc 0 l) := (contDiffOn_one_iff_derivWithin hud).2
    ⟨fun s hs ↦ (hdμ s hs).differentiableWithinAt,
      (contDiffOn_zero.1 h0.2).congr fun s hs ↦ hdμ_eq s hs⟩
  have h1 := contDiffOn_jacobi_rhs (k := 1) (F := F) le_rfl hK huHat hK_ne hq hμ hdq1 hdμ1
  exact ⟨(contDiffOn_succ_iff_derivWithin hud).2
      ⟨hdq1.differentiableOn one_ne_zero, by simp, h1.1.congr hdq_eq⟩,
    (contDiffOn_succ_iff_derivWithin hud).2
      ⟨hdμ1.differentiableOn one_ne_zero, by simp, h1.2.congr hdμ_eq⟩⟩

private lemma contDiffOn_matrix_iff' {m n : Type*} [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} {A : ℝ → Matrix m n ℝ} {S : Set ℝ} :
    ContDiffOn ℝ k A S ↔ ∀ i j, ContDiffOn ℝ k (fun s ↦ A s i j) S := by
  change ContDiffOn ℝ k (fun s (i : m) (j : n) ↦ A s i j) S ↔ _
  exact ⟨fun h i j ↦ (contDiffOn_pi.1 (contDiffOn_pi.1 h i)) j,
    fun h ↦ contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ h i j⟩

private lemma contDiffOn_vecOuter' {m n : Type*} [Fintype m] [Fintype n] {k : WithTop ℕ∞}
    {a : ℝ → m → ℝ} {b : ℝ → n → ℝ} {S : Set ℝ}
    (ha : ContDiffOn ℝ k a S) (hb : ContDiffOn ℝ k b S) :
    ContDiffOn ℝ k (fun s ↦ vecOuter (a s) (b s)) S :=
  contDiffOn_matrix_iff'.2 fun i j ↦ by
    simp only [vecOuter_apply]
    exact ((contDiffOn_pi.1 ha) i).mul ((contDiffOn_pi.1 hb) j)

private lemma contDiffOn_matrix_mul' {l' m' n' : Type*} [Fintype l'] [Fintype m'] [Fintype n']
    {k : WithTop ℕ∞} {A : ℝ → Matrix l' m' ℝ} {B : ℝ → Matrix m' n' ℝ} {S : Set ℝ}
    (hA : ContDiffOn ℝ k A S) (hB : ContDiffOn ℝ k B S) :
    ContDiffOn ℝ k (fun s ↦ A s * B s) S :=
  contDiffOn_matrix_iff'.2 fun i j ↦ ContDiffOn.sum fun r _ ↦
    ((contDiffOn_matrix_iff'.1 hA) i r).mul ((contDiffOn_matrix_iff'.1 hB) r j)

private lemma contDiffOn_matrix_transpose' {m' n' : Type*} [Fintype m'] [Fintype n']
    {k : WithTop ℕ∞} {A : ℝ → Matrix m' n' ℝ} {S : Set ℝ} (hA : ContDiffOn ℝ k A S) :
    ContDiffOn ℝ k (fun s ↦ (A s)ᵀ) S :=
  contDiffOn_matrix_iff'.2 fun i j ↦ (contDiffOn_matrix_iff'.1 hA) j i

/-- Smoothness of the projected `3 × 3` Hessian coefficients `(P̄, C̄, Q̄)` along any `C²`
nonvanishing curve `q` on `[0, l]` (`0 < l`) with `C¹` `K` and `uHat`: `P̄` and `C̄` are `C¹` and
`Q̄` is continuous on `[0, l]`. -/
theorem contDiffOn_projectedHessians {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l)) (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l))
    {q : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ 2 q (Icc 0 l)) (hq_ne : ∀ s ∈ Icc (0 : ℝ) l, q s ≠ 0) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    ContDiffOn ℝ 1 (projectedPbar Proj P_L) (Icc 0 l) ∧
      ContDiffOn ℝ 1 (projectedCbar l Proj P_L C_L) (Icc 0 l) ∧
      ContinuousOn (projectedQbar l Proj P_L C_L Q_L) (Icc 0 l) := by
  intro q' Proj P_L C_L Q_L
  have hud := uniqueDiffOn_Icc hl
  have hq1 : ContDiffOn ℝ 1 q (Icc 0 l) := hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hq'1 : ContDiffOn ℝ 1 q' (Icc 0 l) := hq.derivWithin hud (by norm_num)
  have hProj2 : ContDiffOn ℝ 2 Proj (Icc 0 l) := contDiffOn_matrix_iff'.2 fun a j ↦ by
    simp only [Proj, tangentBasisMatrix_apply, mulVec, dotProduct]
    exact ContDiffOn.sum fun c _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq) c)
  have hProj1 : ContDiffOn ℝ 1 Proj (Icc 0 l) := hProj2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hProj'1 : ContDiffOn ℝ 1 (derivWithin Proj (Icc 0 l)) (Icc 0 l) :=
    hProj2.derivWithin hud (by norm_num)
  have hinv : ContDiffOn ℝ 1 (fun s ↦ (q s ⬝ᵥ q s)⁻¹) (Icc 0 l) :=
    (contDiffOn_dot_fin4 hq1 hq1).inv fun s hs ↦ dot_self_ne_zero_of_ne (hq_ne s hs)
  have hstrain : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun s ↦ quatStrain j (q s) (q' s)) (Icc 0 l) :=
    fun j ↦ by
      simpa only [quatStrain_apply, div_eq_mul_inv] using
        (contDiffOn_const.mul hinv).mul
          (contDiffOn_dot_fin4 (contDiffOn_mulVec_const_fin4 (quatGen j) hq1) hq'1)
  have hgV : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun s ↦ quatStrainGradV j (q s)) (Icc 0 l) :=
    fun j ↦ by
      have heq : (fun s ↦ quatStrainGradV j (q s)) =
          (fun s ↦ 2 * (q s ⬝ᵥ q s)⁻¹) • (fun s ↦ quatGen j *ᵥ q s) :=
        funext fun s ↦ quatStrainGradV_def j (q s)
      rw [heq]
      exact (contDiffOn_const.mul hinv).smul (contDiffOn_mulVec_const_fin4 (quatGen j) hq1)
  have hgQ : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun s ↦ quatStrainGradQ j (q s) (q' s)) (Icc 0 l) :=
    fun j ↦ by
      have heq : (fun s ↦ quatStrainGradQ j (q s) (q' s)) =
          -((fun s ↦ 2 * (q s ⬝ᵥ q s)⁻¹) • (fun s ↦ quatGen j *ᵥ q' s)) -
            (fun s ↦ 2 * (q s ⬝ᵥ q s)⁻¹ * quatStrain j (q s) (q' s)) • q :=
        funext fun s ↦ quatStrainGradQ_def j (q s) (q' s)
      rw [heq]
      exact (((contDiffOn_const.mul hinv).smul
        (contDiffOn_mulVec_const_fin4 (quatGen j) hq'1)).neg).sub
          (((contDiffOn_const.mul hinv).mul (hstrain j)).smul hq1)
  have hmom : ∀ j : Fin 3, ContDiffOn ℝ 1
      (fun s ↦ linearMoment K uHat (fun k ↦ quatStrain k (q s) (q' s)) s j) (Icc 0 l) := fun j ↦ by
    simpa only [linearMoment_apply] using
      ((contDiffOn_pi.1 hK) j).mul ((hstrain j).sub ((contDiffOn_pi.1 huHat) j))
  have hP1 : ContDiffOn ℝ 1 P_L (Icc 0 l) := contDiffOn_matrix_iff'.2 fun a b ↦ by
    simp only [P_L, rodStrainHessianQPrime_apply, div_eq_mul_inv]
    have hinv2 : ContDiffOn ℝ 1 (fun s ↦ ((q s ⬝ᵥ q s) ^ 2)⁻¹) (Icc 0 l) :=
      ((contDiffOn_dot_fin4 hq1 hq1).pow 2).inv
        fun s hs ↦ pow_ne_zero 2 (dot_self_ne_zero_of_ne (hq_ne s hs))
    exact ContDiffOn.sum fun j _ ↦
      ((((contDiffOn_const (c := (4 : ℝ))).mul hinv2).mul ((contDiffOn_pi.1 hK) j)).mul
        ((contDiffOn_pi.1 (contDiffOn_mulVec_const_fin4 (quatGen j) hq1)) a)).mul
        ((contDiffOn_pi.1 (contDiffOn_mulVec_const_fin4 (quatGen j) hq1)) b)
  have hC1 : ContDiffOn ℝ 1 C_L (Icc 0 l) := by
    have heq : C_L = fun s ↦ ∑ j : Fin 3,
        (((K s j) • vecOuter (quatStrainGradQ j (q s) (q' s)) (quatStrainGradV j (q s)) -
          (2 * (q s ⬝ᵥ q s)⁻¹ *
            linearMoment K uHat (fun k ↦ quatStrain k (q s) (q' s)) s j) • quatGen j) -
          (2 * (q s ⬝ᵥ q s)⁻¹ *
            linearMoment K uHat (fun k ↦ quatStrain k (q s) (q' s)) s j) •
            vecOuter (q s) (quatStrainGradV j (q s))) := funext fun s ↦ rodHessianQQPrime_def ..
    rw [heq]
    exact ContDiffOn.sum fun j _ ↦
      ((((contDiffOn_pi.1 hK) j).smul (contDiffOn_vecOuter' (hgQ j) (hgV j))).sub
        (((contDiffOn_const.mul hinv).mul (hmom j)).smul contDiffOn_const)).sub
        (((contDiffOn_const.mul hinv).mul (hmom j)).smul (contDiffOn_vecOuter' hq1 (hgV j)))
  have hQ1 : ContDiffOn ℝ 1 Q_L (Icc 0 l) := by
    have hqsh : ∀ j : Fin 3,
        ContDiffOn ℝ 1 (fun s ↦ quatStrainHessianQQ j (q s) (q' s)) (Icc 0 l) := fun j ↦ by
      have heq : (fun s ↦ quatStrainHessianQQ j (q s) (q' s)) = fun s ↦
          (4 * (q s ⬝ᵥ q s)⁻¹ ^ 2) •
            (vecOuter (quatGen j *ᵥ q' s) (q s) + vecOuter (q s) (quatGen j *ᵥ q' s)) +
            (8 * (q s ⬝ᵥ q s)⁻¹ ^ 2 * quatStrain j (q s) (q' s)) • vecOuter (q s) (q s) -
            (2 * (q s ⬝ᵥ q s)⁻¹ * quatStrain j (q s) (q' s)) •
              (1 : Matrix (Fin 4) (Fin 4) ℝ) := funext fun s ↦ quatStrainHessianQQ_def ..
      rw [heq]
      have hBq' := contDiffOn_mulVec_const_fin4 (quatGen j) hq'1
      exact (((contDiffOn_const.mul (hinv.pow 2)).smul
        ((contDiffOn_vecOuter' hBq' hq1).add (contDiffOn_vecOuter' hq1 hBq'))).add
        (((contDiffOn_const.mul (hinv.pow 2)).mul (hstrain j)).smul
          (contDiffOn_vecOuter' hq1 hq1))).sub
        (((contDiffOn_const.mul hinv).mul (hstrain j)).smul contDiffOn_const)
    have hdir : ContDiffOn ℝ 1 (fun s ↦ dirHessMat 2 F (q s)) (Icc 0 l) := by
      have hp : ContDiffOn ℝ 1 (fun s ↦ F ⬝ᵥ directorPoly 2 (q s)) (Icc 0 l) := by
        simp_rw [dot_directorPoly_eq_half_quad]
        exact contDiffOn_const.mul
          (contDiffOn_dot_fin4 hq1 (contDiffOn_mulVec_const_fin4 (dirGradMat 2 F) hq1))
      have hAq := contDiffOn_mulVec_const_fin4 (dirGradMat 2 F) hq1
      have heq : (fun s ↦ dirHessMat 2 F (q s)) = fun s ↦
          (q s ⬝ᵥ q s)⁻¹ • dirGradMat 2 F -
            (2 * (q s ⬝ᵥ q s)⁻¹ ^ 2) • (vecOuter (dirGradMat 2 F *ᵥ q s) (q s) +
              vecOuter (q s) (dirGradMat 2 F *ᵥ q s)) -
            (2 * (q s ⬝ᵥ q s)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 (q s))) •
              (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            (8 * (q s ⬝ᵥ q s)⁻¹ ^ 3 * (F ⬝ᵥ directorPoly 2 (q s))) •
              vecOuter (q s) (q s) := funext fun s ↦ dirHessMat_def ..
      rw [heq]
      exact (((hinv.smul contDiffOn_const).sub ((contDiffOn_const.mul (hinv.pow 2)).smul
        ((contDiffOn_vecOuter' hAq hq1).add (contDiffOn_vecOuter' hq1 hAq)))).sub
        (((contDiffOn_const.mul (hinv.pow 2)).mul hp).smul contDiffOn_const)).add
        (((contDiffOn_const.mul (hinv.pow 3)).mul hp).smul (contDiffOn_vecOuter' hq1 hq1))
    have heq : Q_L = fun s ↦ (∑ j : Fin 3,
        (K s j • vecOuter (quatStrainGradQ j (q s) (q' s)) (quatStrainGradQ j (q s) (q' s)) +
          linearMoment K uHat (fun k ↦ quatStrain k (q s) (q' s)) s j •
            quatStrainHessianQQ j (q s) (q' s))) - dirHessMat 2 F (q s) :=
      funext fun s ↦ rodHessianQQ_def ..
    rw [heq]
    exact (ContDiffOn.sum fun j _ ↦
      (((contDiffOn_pi.1 hK) j).smul (contDiffOn_vecOuter' (hgQ j) (hgQ j))).add
        ((hmom j).smul (hqsh j))).sub hdir
  have hPbar : ContDiffOn ℝ 1 (projectedPbar Proj P_L) (Icc 0 l) := by
    rw [funext (projectedPbar_def Proj P_L)]
    exact contDiffOn_matrix_mul'
      (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj1) hP1) hProj1
  have hCbar : ContDiffOn ℝ 1 (projectedCbar l Proj P_L C_L) (Icc 0 l) := by
    rw [funext (projectedCbar_def l Proj P_L C_L)]
    exact (contDiffOn_matrix_mul'
      (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj'1) hP1) hProj1).add
      (contDiffOn_matrix_mul'
        (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj1) hC1) hProj1)
  have hQbar : ContDiffOn ℝ 1 (projectedQbar l Proj P_L C_L Q_L) (Icc 0 l) := by
    rw [funext (projectedQbar_def l Proj P_L C_L Q_L)]
    exact (((contDiffOn_matrix_mul'
      (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj'1) hP1) hProj'1).add
      (contDiffOn_matrix_mul' (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj'1)
        (contDiffOn_matrix_transpose' hC1)) hProj1)).add
      (contDiffOn_matrix_mul'
        (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj1) hC1) hProj'1)).add
      (contDiffOn_matrix_mul'
        (contDiffOn_matrix_mul' (contDiffOn_matrix_transpose' hProj1) hQ1) hProj1)
  exact ⟨hPbar, hCbar, hQbar.continuousOn⟩

end LinearizedRodJacobi

/-! ### 3. Exact Tangent-Projection Reduction to the `3 × 3` Jacobi System -/

section TangentProjectionReduction

private def hamQ (K uHat : ℝ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ x)

private def hamMu (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ y)) - dirGradMat 2 F *ᵥ x

private lemma rodLagrangianGradV_hamQ {K uHat : ℝ → Fin 3 → ℝ} {x y : Fin 4 → ℝ}
    (hx : x ≠ 0) {s : ℝ} (hK : ∀ j : Fin 3, K s j ≠ 0) :
    rodLagrangianGradV K uHat x (hamQ K uHat x y s) s = y - ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • x := by
  have hx2 : x ⬝ᵥ x ≠ 0 := dot_self_ne_zero_of_ne hx
  have hstr : ∀ k : Fin 3,
      quatStrain k x (hamQ K uHat x y s) = (K s k)⁻¹ * hamiltonianMoment k x y + uHat s k :=
    fun k ↦ by
      rw [quatStrain_apply, hamQ, dotProduct_sum, Finset.sum_eq_single k]
      · simp only [dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, ↓reduceIte,
          rodHamOmega_def, smul_eq_mul]
        field_simp [hx2]
      · intro j _ hjk
        simp [dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, hjk.symm]
      · intro hm; exact absurd (Finset.mem_univ k) hm
  have hm : ∀ j : Fin 3,
      linearMoment K uHat (fun k ↦ quatStrain k x (hamQ K uHat x y s)) s j =
        hamiltonianMoment j x y := fun j ↦ by
    rw [linearMoment_apply, hstr j]
    field_simp [hK j]
    ring
  have hdec := orthogonal_decomp_quat hx y
  rw [rodLagrangianGradV_def]
  simp_rw [hm, quatStrainGradV_def, hamiltonianMoment_apply, smul_smul]
  have hsum : (∑ j : Fin 3,
      ((1 / 2 : ℝ) * (y ⬝ᵥ (quatGen j *ᵥ x)) * (2 * (x ⬝ᵥ x)⁻¹)) • (quatGen j *ᵥ x)) =
      ∑ j : Fin 3, (((quatGen j *ᵥ x) ⬝ᵥ y) / (x ⬝ᵥ x)) • (quatGen j *ᵥ x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_comm y (quatGen j *ᵥ x)]
    congr 1; ring
  rw [hsum]
  exact eq_sub_of_add_eq' hdec.symm

private lemma quat_euler_ham_poly_id (x y : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    let v := ∑ j : Fin 3, w j • (quatGen j *ᵥ x)
    (∑ j : Fin 3, (y ⬝ᵥ (quatGen j *ᵥ x)) • (quatGen j *ᵥ v)) + (2 * (y ⬝ᵥ v)) • x =
      -((x ⬝ᵥ x) • (∑ j : Fin 3, w j • (quatGen j *ᵥ y))) + (x ⬝ᵥ y) • v := by
  ext a; fin_cases a <;>
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      quatGen_zero_def, quatGen_one_def, quatGen_two_def, dotProduct, mulVec, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

private lemma rodLagrangianGradQ_hamQ {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ}
    {x y : Fin 4 → ℝ} (hx : x ≠ 0) {s : ℝ} (hK : ∀ j : Fin 3, K s j ≠ 0) :
    rodLagrangianGradQ K uHat F x (hamQ K uHat x y s) s =
      hamMu K uHat F x y s - ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • hamQ K uHat x y s +
        (1 - (x ⬝ᵥ x)⁻¹) • (dirGradMat 2 F *ᵥ x) +
        (2 * (x ⬝ᵥ x)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 x)) • x := by
  have hx2 : x ⬝ᵥ x ≠ 0 := dot_self_ne_zero_of_ne hx
  set v := hamQ K uHat x y s
  have hstr : ∀ j : Fin 3,
      quatStrain j x v = (K s j)⁻¹ * hamiltonianMoment j x y + uHat s j := fun j ↦ by
    rw [quatStrain_apply]; dsimp only [v]; rw [hamQ, dotProduct_sum, Finset.sum_eq_single j]
    · simp only [dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, ↓reduceIte,
        rodHamOmega_def, smul_eq_mul]
      field_simp [hx2]
    · intro k _ hkj
      simp [dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, hkj.symm]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hm : ∀ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k x v) s j =
      hamiltonianMoment j x y := fun j ↦ by rw [linearMoment_apply, hstr j]; field_simp [hK j]; ring
  have hω : ∀ j : Fin 3,
      quatStrain j x v = 2 * rodHamOmega K uHat x y s j := fun j ↦ by
    rw [hstr j, rodHamOmega_def]; ring
  have hv_dot : y ⬝ᵥ v = ∑ j : Fin 3, rodHamOmega K uHat x y s j * (y ⬝ᵥ (quatGen j *ᵥ x)) := by
    simp [v, hamQ, dotProduct_sum, dotProduct_smul]
  have hsum_id : (∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k x v) s j •
      quatStrainGradQ j x v) =
      (∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ y)) -
        ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • v := by
    have hpoly := congrArg (-(x ⬝ᵥ x)⁻¹ • ·)
      (quat_euler_ham_poly_id x y (fun j ↦ rodHamOmega K uHat x y s j))
    have hrhs : -(x ⬝ᵥ x)⁻¹ •
        (-((x ⬝ᵥ x) • (∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ y))) +
          (x ⬝ᵥ y) • v) =
        (∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ y)) -
          ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • v := by
      ext a; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hx2]; ring
    rw [← hpoly.trans hrhs]
    have hv_dot' : y ⬝ᵥ (∑ j : Fin 3, rodHamOmega K uHat x y s j • (quatGen j *ᵥ x)) =
        ∑ j : Fin 3, rodHamOmega K uHat x y s j * (y ⬝ᵥ (quatGen j *ᵥ x)) := hv_dot
    simp_rw [hm, hamiltonianMoment_apply, quatStrainGradQ_def, hω, hv_dot']
    dsimp only [v, hamQ]
    ext a
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [rodLagrangianGradQ_def, hsum_id, hamMu, dirGradVec_def]
  ext a
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_dot_fin4 {a b : ℝ → Fin 4 → ℝ} {a' b' : Fin 4 → ℝ} {s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ a τ ⬝ᵥ b τ) (a' ⬝ᵥ b s + a s ⬝ᵥ b') s := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.1 ha) j).mul ((hasDerivAt_pi.1 hb) j) :
      HasDerivAt (fun τ ↦ ∑ j : Fin 4, a τ j * b τ j)
        (∑ j : Fin 4, (a' j * b s j + a s j * b' j)) s)

private lemma hasDerivAt_hamOmega {K uHat : ℝ → Fin 3 → ℝ} (q μ dq dμ : Fin 4 → ℝ) (s : ℝ)
    (j : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ rodHamOmega K uHat (q + ε • dq) (μ + ε • dμ) s j)
      (rodHamDeltaOmega K q μ dq dμ s j) 0 := by
  have hq_line : HasDerivAt (fun ε : ℝ ↦ q + ε • dq) dq 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dq).const_add q
  have hμ_line : HasDerivAt (fun ε : ℝ ↦ μ + ε • dμ) dμ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dμ).const_add μ
  have hBq := (Matrix.toLin' (quatGen j)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    hq_line
  have hdot := hasDerivAt_dot_fin4 hμ_line hBq
  simp only [zero_smul, add_zero, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply] at hdot
  have hom := (((hdot.const_mul (1 / 2 : ℝ)).const_mul (K s j)⁻¹).add_const (uHat s j)).mul_const
    (1 / 2 : ℝ)
  refine (hom.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp [rodHamOmega_def, hamiltonianMoment_apply]
  · rw [rodHamDeltaOmega_def]; ring

private lemma hasDerivAt_hamQ {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ} {l s : ℝ}
    {q μ dq dμ : ℝ → Fin 4 → ℝ} (hs : s ∈ Icc (0 : ℝ) l)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (hud : UniqueDiffOn ℝ (Icc (0 : ℝ) l)) :
    HasDerivAt (fun ε : ℝ ↦ hamQ K uHat (q s + ε • dq s) (μ s + ε • dμ s) s)
      (derivWithin dq (Icc 0 l) s) 0 := by
  have hq_line : HasDerivAt (fun ε : ℝ ↦ q s + ε • dq s) (dq s) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (dq s)).const_add (q s)).congr_deriv (one_smul ℝ (dq s))
  have hterm : ∀ j : Fin 3, HasDerivAt
      (fun ε : ℝ ↦ rodHamOmega K uHat (q s + ε • dq s) (μ s + ε • dμ s) s j •
        (quatGen j *ᵥ (q s + ε • dq s)))
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dq s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ q s)) 0 := fun j ↦ by
    have hBq := (Matrix.toLin' (quatGen j)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      hq_line
    have hsm := (hasDerivAt_hamOmega (K := K) (uHat := uHat) (q s) (μ s) (dq s) (dμ s) s j).fun_smul
      hBq
    refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · rfl
    · simp only [zero_smul, add_zero, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply]
  rw [(hsol.1 s hs).derivWithin (hud s hs)]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by rfl)

private lemma hasDerivAt_hamMu {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ} {l s : ℝ}
    {q μ dq dμ : ℝ → Fin 4 → ℝ} (hs : s ∈ Icc (0 : ℝ) l)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (hud : UniqueDiffOn ℝ (Icc (0 : ℝ) l)) :
    HasDerivAt (fun ε : ℝ ↦ hamMu K uHat F (q s + ε • dq s) (μ s + ε • dμ s) s)
      (derivWithin dμ (Icc 0 l) s) 0 := by
  have hμ_line : HasDerivAt (fun ε : ℝ ↦ μ s + ε • dμ s) (dμ s) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (dμ s)).const_add (μ s)).congr_deriv (one_smul ℝ (dμ s))
  have hterm : ∀ j : Fin 3, HasDerivAt
      (fun ε : ℝ ↦ rodHamOmega K uHat (q s + ε • dq s) (μ s + ε • dμ s) s j •
        (quatGen j *ᵥ (μ s + ε • dμ s)))
      (rodHamOmega K uHat (q s) (μ s) s j • (quatGen j *ᵥ dμ s) +
        rodHamDeltaOmega K (q s) (μ s) (dq s) (dμ s) s j • (quatGen j *ᵥ μ s)) 0 := fun j ↦ by
    have hBμ := (Matrix.toLin' (quatGen j)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      hμ_line
    have hsm := (hasDerivAt_hamOmega (K := K) (uHat := uHat) (q s) (μ s) (dq s) (dμ s) s j).fun_smul
      hBμ
    refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · rfl
    · simp only [zero_smul, add_zero, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply]
  have hq_line : HasDerivAt (fun ε : ℝ ↦ q s + ε • dq s) (dq s) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (dq s)).const_add (q s)).congr_deriv (one_smul ℝ (dq s))
  have hAq := (Matrix.toLin' (dirGradMat 2 F)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    hq_line
  rw [(hsol.2 s hs).derivWithin (hud s hs)]
  refine (((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).fun_sub
      hAq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp [hamMu]
  · simp

private lemma hasDerivWithinAt_eta_of_equilibrium {K uHat : ℝ → Fin 3 → ℝ} {F : Fin 3 → ℝ}
    {l : ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ) (hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) l) :
    HasDerivWithinAt (fun τ ↦ μ τ ⬝ᵥ q τ) (-2 * (F ⬝ᵥ directorPoly 2 (q s))) (Icc 0 l) s := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  obtain ⟨_, _, hqt, hμt⟩ := heq
  refine (hasDerivWithinAt_dot_fin4 (hμt s hs) (hqt s hs)).congr_deriv ?_
  have hskew : (∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) *
      (1 / 2 : ℝ)) • (quatGen j *ᵥ μ s)) ⬝ᵥ q s +
      μ s ⬝ᵥ (∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) *
        (1 / 2 : ℝ)) • (quatGen j *ᵥ q s)) = 0 := by
    rw [sum_dotProduct, dotProduct_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, dotProduct_smul, dotProduct_comm (quatGen j *ᵥ μ s) (q s),
      quatGen_mulVec_dot_skew j (q s) (μ s), dotProduct_comm (μ s) (quatGen j *ᵥ q s)]
    simp only [smul_eq_mul]; ring
  have hquad :
      ((director3JacobianMatrix (q s))ᵀ *ᵥ F) ⬝ᵥ q s = 2 * (F ⬝ᵥ directorPoly 2 (q s)) := by
    rw [← dirGradMat_two_mulVec, dotProduct_comm, dot_directorPoly_eq_half_quad]
    ring
  rw [hn s hs, sub_dotProduct, hquad]
  linarith [hskew]

private lemma linear_hessian_eq_of_equilibrium_and_jacobiSol {K uHat : ℝ → Fin 3 → ℝ}
    {F : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ dq dμ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (horth : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq s = 0) :
    let q' := derivWithin q (Icc 0 l)
    let dq' := derivWithin dq (Icc 0 l)
    let η : ℝ → ℝ := fun s ↦ μ s ⬝ᵥ q s
    let α : ℝ → ℝ := fun s ↦ dq s ⬝ᵥ μ s + q s ⬝ᵥ dμ s
    let m4 : ℝ → Fin 4 → ℝ := fun s ↦ dμ s - η s • dq s - α s • q s
    (∀ s ∈ Icc (0 : ℝ) l, rodStrainHessianQPrime K (q s) s *ᵥ dq' s +
      (rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s = m4 s) ∧
    (∀ s ∈ Icc (0 : ℝ) l, ∃ c : ℝ,
      -derivWithin m4 (Icc 0 l) s + rodHessianQQPrime K uHat (q s) (q' s) s *ᵥ dq' s +
        rodHessianQQ K uHat F (q s) (q' s) s *ᵥ dq s = c • q s) := by
  intro q' dq' η α m4
  have hud := uniqueDiffOn_Icc hl
  have heq' := heq; rw [isRodHamiltonianEquilibriumOn_def] at heq'
  obtain ⟨hq2, hμ2⟩ := contDiffOn_two_of_isRodHamiltonianEquilibriumOn hl hK huHat hK_ne heq hn
  obtain ⟨hdq2, hdμ2⟩ := contDiffOn_two_of_isLinearizedRodJacobiSolOn hl hK huHat hK_ne
    (hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hsol
  have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hμ1 := hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdq1 := hdq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdμ1 := hdμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hq_ne : ∀ s ∈ Icc (0 : ℝ) l, q s ≠ 0 := fun s hs h0 ↦ by
    have hu := hunit s hs; simp [h0] at hu
  have hq'_eq : ∀ s ∈ Icc (0 : ℝ) l, hamQ K uHat (q s) (μ s) s = q' s := fun s hs ↦
    ((heq'.2.2.1 s hs).derivWithin (hud s hs)).symm
  have hpair : ∀ s ∈ Icc (0 : ℝ) l,
      rodStrainHessianQPrime K (q s) s *ᵥ dq' s +
          (rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s = m4 s ∧
        ∃ c : ℝ,
          rodHessianQQPrime K uHat (q s) (q' s) s *ᵥ dq' s +
            rodHessianQQ K uHat F (q s) (q' s) s *ᵥ dq s =
          derivWithin dμ (Icc 0 l) s - α s • q' s - η s • dq' s +
            (2 * (F ⬝ᵥ directorPoly 2 (q s))) • dq s + c • q s := fun s hs ↦ by
    have hqs_ne := hq_ne s hs
    let x : ℝ → Fin 4 → ℝ := fun ε ↦ q s + ε • dq s
    let y : ℝ → Fin 4 → ℝ := fun ε ↦ μ s + ε • dμ s
    let v : ℝ → Fin 4 → ℝ := fun ε ↦ hamQ K uHat (x ε) (y ε) s
    have hx0 : x 0 = q s := by simp [x]
    have hy0 : y 0 = μ s := by simp [y]
    have hv0 : v 0 = q' s := by simp [v, hx0, hy0, hq'_eq s hs]
    have hx_d : HasDerivAt x (dq s) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (dq s)).const_add (q s)).congr_deriv (one_smul ℝ (dq s))
    have hy_d : HasDerivAt y (dμ s) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (dμ s)).const_add (μ s)).congr_deriv (one_smul ℝ (dμ s))
    have hv_d : HasDerivAt v (dq' s) 0 := hasDerivAt_hamQ hs hsol hud
    have hxx : HasDerivAt (fun ε ↦ x ε ⬝ᵥ x ε) 0 0 := by
      refine (hasDerivAt_dot_fin4 hx_d hx_d).congr_deriv ?_
      rw [hx0, dotProduct_comm (dq s) (q s), horth s hs, add_zero]
    have hxinv : HasDerivAt (fun ε ↦ (x ε ⬝ᵥ x ε)⁻¹) 0 0 := by
      convert hxx.inv (by simp [hx0, hunit s hs]) using 1; simp
    have hxy : HasDerivAt (fun ε ↦ x ε ⬝ᵥ y ε) (α s) 0 := by
      refine (hasDerivAt_dot_fin4 hx_d hy_d).congr_deriv ?_
      rw [hx0, hy0]
    have hfrac : HasDerivAt (fun ε ↦ (x ε ⬝ᵥ y ε) / (x ε ⬝ᵥ x ε)) (α s) 0 := by
      have hd := hxy.fun_mul hxinv
      simp only [hx0, hy0, hunit s hs, inv_one, mul_zero, add_zero, mul_one] at hd
      convert hd using 1; ext ε; rw [div_eq_mul_inv]
    have hx_ne : ∀ᶠ ε in 𝓝 (0 : ℝ), x ε ≠ 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
        (by simpa [x] using hqs_ne)
    have hgradV_lhs : HasDerivAt (fun ε ↦ rodLagrangianGradV K uHat (x ε) (v ε) s)
        ((rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s +
          rodStrainHessianQPrime K (q s) s *ᵥ dq' s) 0 :=
      ((hasFDerivAt_rodLagrangianGradV K uHat s hqs_ne (q' s)).comp_hasDerivAt_of_eq 0
        (hx_d.prodMk hv_d) (by simp [hx0, hv0])).congr_deriv
          (by simp [coprod_apply, mulVecCLM_apply])
    have hgradV_rhs : HasDerivAt (fun ε ↦ rodLagrangianGradV K uHat (x ε) (v ε) s)
        (dμ s - (α s • q s + η s • dq s)) 0 := by
      have hr : HasDerivAt (fun ε ↦ y ε - ((x ε ⬝ᵥ y ε) / (x ε ⬝ᵥ x ε)) • x ε)
          (dμ s - (α s • q s + η s • dq s)) 0 := by
        convert hy_d.fun_sub (hfrac.fun_smul hx_d) using 1
        simp only [hx0, hy0, hunit s hs, div_one, η, dotProduct_comm (q s) (μ s), add_comm]
      refine hr.congr_of_eventuallyEq (hx_ne.mono fun ε hε ↦ ?_)
      dsimp only [v]
      exact rodLagrangianGradV_hamQ hε (hK_ne s hs)
    have hV_eq : rodStrainHessianQPrime K (q s) s *ᵥ dq' s +
        (rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s = m4 s := by
      have huniq := hgradV_lhs.unique hgradV_rhs
      ext a; have ha := congrFun huniq a
      simp only [m4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
      linarith
    have hgradQ_lhs : HasDerivAt (fun ε ↦ rodLagrangianGradQ K uHat F (x ε) (v ε) s)
        (rodHessianQQ K uHat F (q s) (q' s) s *ᵥ dq s +
          rodHessianQQPrime K uHat (q s) (q' s) s *ᵥ dq' s) 0 :=
      ((hasFDerivAt_rodLagrangianGradQ K uHat F s hqs_ne (q' s)).comp_hasDerivAt_of_eq 0
        (hx_d.prodMk hv_d) (by simp [hx0, hv0])).congr_deriv
          (by simp [coprod_apply, mulVecCLM_apply])
    have hμ_d := hasDerivAt_hamMu hs hsol hud
    have h0_term : HasDerivAt (fun ε ↦ (1 - (x ε ⬝ᵥ x ε)⁻¹) • (dirGradMat 2 F *ᵥ x ε)) 0 0 := by
      have h1 : HasDerivAt (fun ε ↦ 1 - (x ε ⬝ᵥ x ε)⁻¹) 0 0 := by
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hxinv using 1
        simp
      have h2 : HasDerivAt (fun ε ↦ dirGradMat 2 F *ᵥ x ε) (dirGradMat 2 F *ᵥ dq s) 0 :=
        (Matrix.toLin' (dirGradMat 2 F)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hx_d
      convert h1.fun_smul h2 using 1
      simp [hx0, hunit s hs]
    have hp_d : HasDerivAt (fun ε ↦ 2 * (x ε ⬝ᵥ x ε)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 (x ε)))
        (deriv (fun ε ↦ 2 * (x ε ⬝ᵥ x ε)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 (x ε))) 0) 0 := by
      have hdp := ((hasFDerivAt_dot_directorPoly 2 F (x 0)).comp_hasDerivAt 0 hx_d)
      exact (((hxinv.pow 2).const_mul 2).fun_mul hdp).differentiableAt.hasDerivAt
    let c1 := deriv (fun ε ↦ 2 * (x ε ⬝ᵥ x ε)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 (x ε))) 0
    have hc_term : HasDerivAt
        (fun ε ↦ (2 * (x ε ⬝ᵥ x ε)⁻¹ ^ 2 * (F ⬝ᵥ directorPoly 2 (x ε))) • x ε)
        (c1 • q s + (2 * (F ⬝ᵥ directorPoly 2 (q s))) • dq s) 0 := by
      convert hp_d.fun_smul hx_d using 1
      dsimp only [c1]
      rw [hx0, hunit s hs, inv_one, one_pow, mul_one, add_comm]
    have hgradQ_rhs : HasDerivAt (fun ε ↦ rodLagrangianGradQ K uHat F (x ε) (v ε) s)
        (derivWithin dμ (Icc 0 l) s - (α s • q' s + η s • dq' s) + 0 +
          (c1 • q s + (2 * (F ⬝ᵥ directorPoly 2 (q s))) • dq s)) 0 := by
      have hr := ((hμ_d.fun_sub (hfrac.fun_smul hv_d)).fun_add h0_term).fun_add hc_term
      refine (hr.congr_deriv ?_).congr_of_eventuallyEq (hx_ne.mono fun ε hε ↦ ?_)
      · simp only [hx0, hy0, hv0, hunit s hs, div_one, η, dotProduct_comm (q s) (μ s)]
        rw [add_comm ((μ s ⬝ᵥ q s) • dq' s) (α s • q' s)]
      · dsimp only [v]; exact rodLagrangianGradQ_hamQ hε (hK_ne s hs)
    have hQ_eq := hgradQ_lhs.unique hgradQ_rhs
    refine ⟨hV_eq, c1, ?_⟩
    ext a; have ha := congrFun hQ_eq a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ha ⊢
    linarith
  refine ⟨fun s hs ↦ (hpair s hs).1, fun s hs ↦ ?_⟩
  obtain ⟨_, c1, hQ_eq⟩ := hpair s hs
  have hη_d := hasDerivWithinAt_eta_of_equilibrium heq hn hs
  have hα_d : HasDerivWithinAt α (derivWithin α (Icc 0 l) s) (Icc 0 l) s := by
    have hcd : ContDiffOn ℝ 1 α (Icc 0 l) :=
      (contDiffOn_dot_fin4 hdq1 hμ1).add (contDiffOn_dot_fin4 hq1 hdμ1)
    exact (hcd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hm4_d : HasDerivWithinAt m4
      (derivWithin dμ (Icc 0 l) s -
        ((-2 * (F ⬝ᵥ directorPoly 2 (q s))) • dq s + η s • dq' s) -
        (derivWithin α (Icc 0 l) s • q s + α s • q' s)) (Icc 0 l) s := by
    convert ((hdμ1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.fun_sub
      (hη_d.fun_smul (hdq1.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).fun_sub
      (hα_d.fun_smul (hq1.differentiableOn one_ne_zero s hs).hasDerivWithinAt) using 1
    simp only [η, dq', q', add_comm]
  refine ⟨c1 + derivWithin α (Icc 0 l) s, ?_⟩
  rw [add_assoc, hQ_eq, hm4_d.derivWithin (hud s hs)]
  ext a
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivWithinAt_mat_mulVec_43 {A : ℝ → Matrix (Fin 4) (Fin 3) ℝ}
    {A' : Matrix (Fin 4) (Fin 3) ℝ} {x : ℝ → Fin 3 → ℝ} {x' : Fin 3 → ℝ}
    {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) (hx : HasDerivWithinAt x x' S s) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ x τ) (A' *ᵥ x s + A s *ᵥ x') S s := by
  have hAij : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) S s := fun i j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
      (HasFDerivAt.comp_hasDerivWithinAt s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 3 → ℝ) i).hasFDerivAt hA)
  have hxj : ∀ j, HasDerivWithinAt (fun τ ↦ x τ j) (x' j) S s := fun j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt hx
  refine hasDerivWithinAt_pi.2 fun i ↦ ?_
  simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hAij i j).mul (hxj j) :
      HasDerivWithinAt (fun τ ↦ ∑ j : Fin 3, A τ i j * x τ j)
        (∑ j : Fin 3, (A' i j * x s j + A s i j * x' j)) S s)

private lemma hasDerivWithinAt_mat_mulVec_34 {A : ℝ → Matrix (Fin 3) (Fin 4) ℝ}
    {A' : Matrix (Fin 3) (Fin 4) ℝ} {x : ℝ → Fin 4 → ℝ} {x' : Fin 4 → ℝ}
    {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) (hx : HasDerivWithinAt x x' S s) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ x τ) (A' *ᵥ x s + A s *ᵥ x') S s := by
  have hAij : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) S s := fun i j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt
      (HasFDerivAt.comp_hasDerivWithinAt s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 4 → ℝ) i).hasFDerivAt hA)
  have hxj : ∀ j, HasDerivWithinAt (fun τ ↦ x τ j) (x' j) S s := fun j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt hx
  refine hasDerivWithinAt_pi.2 fun i ↦ ?_
  simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hAij i j).mul (hxj j) :
      HasDerivWithinAt (fun τ ↦ ∑ j : Fin 4, A τ i j * x τ j)
        (∑ j : Fin 4, (A' i j * x s j + A s i j * x' j)) S s)

private lemma hasDerivWithinAt_transpose_43 {A : ℝ → Matrix (Fin 4) (Fin 3) ℝ}
    {A' : Matrix (Fin 4) (Fin 3) ℝ} {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) :
    HasDerivWithinAt (fun τ ↦ (A τ)ᵀ) A'ᵀ S s := by
  refine hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_pi.2 fun j ↦ ?_
  exact HasFDerivAt.comp_hasDerivWithinAt s
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
    (HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 3 → ℝ) j).hasFDerivAt hA)

/-- Along any equilibrium `(q, μ)` (`q · q = 1`, `n ≡ F`) and linearized rod Jacobi solution
`(dq, dμ)` satisfying `q · dq = 0`, the projected tangent coordinate `Λ(s) = Π(q(s))ᵀ dq(s)` is a
`C²` accessory extremal of the `3 × 3` projected Jacobi system `(P̄, C̄, Q̄)` on `[0, l]`, with
projected momentum `Π(q(s))ᵀ (δμ - η δq - α q)`. -/
theorem isAccessoryExtremalOn_tangentProj_of_linearizedRodJacobiSolOn {K uHat : ℝ → Fin 3 → ℝ}
    {F : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ dq dμ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F) (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (horth : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq s = 0) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let Pbar := projectedPbar Proj P_L
    let Cbar := projectedCbar l Proj P_L C_L
    let Qbar := projectedQbar l Proj P_L C_L Q_L
    let Λ : ℝ → Fin 3 → ℝ := fun s ↦ (Proj s)ᵀ *ᵥ dq s
    let m4 : ℝ → Fin 4 → ℝ := fun s ↦
      dμ s - (μ s ⬝ᵥ q s) • dq s - (dq s ⬝ᵥ μ s + q s ⬝ᵥ dμ s) • q s
    IsAccessoryExtremalOn l Pbar Cbar Qbar Λ ∧
      (∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l Pbar Cbar Λ s = (Proj s)ᵀ *ᵥ m4 s) := by
  intro q' Proj P_L C_L Q_L Pbar Cbar Qbar Λ m4
  have hud := uniqueDiffOn_Icc hl
  obtain ⟨hq2, hμ2⟩ := contDiffOn_two_of_isRodHamiltonianEquilibriumOn hl hK huHat hK_ne heq hn
  obtain ⟨hdq2, hdμ2⟩ := contDiffOn_two_of_isLinearizedRodJacobiSolOn hl hK huHat hK_ne
    (hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hsol
  have hProj2 : ContDiffOn ℝ 2 Proj (Icc 0 l) := contDiffOn_matrix_iff'.2 fun a j ↦ by
    simp only [Proj, tangentBasisMatrix_apply, mulVec, dotProduct]
    exact ContDiffOn.sum fun c _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq2) c)
  have hΛ2 : ContDiffOn ℝ 2 Λ (Icc 0 l) := contDiffOn_pi.2 fun j ↦ by
    simp only [Λ, mulVec, dotProduct, Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ ↦
      ((contDiffOn_matrix_iff'.1 hProj2) a j).mul ((contDiffOn_pi.1 hdq2) a)
  have hProj1 := hProj2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hProj'1 : ContDiffOn ℝ 1 (derivWithin Proj (Icc 0 l)) (Icc 0 l) :=
    hProj2.derivWithin hud (by norm_num)
  have hΛ1 := hΛ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hP_symm : ∀ s ∈ Icc (0 : ℝ) l, (P_L s).IsSymm := fun s _ ↦ by
    rw [Matrix.IsSymm]; ext a b
    simp only [Matrix.transpose_apply, P_L, rodStrainHessianQPrime_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h_dq_rep : ∀ s ∈ Icc (0 : ℝ) l, dq s = Proj s *ᵥ Λ s := fun s hs ↦
    (orthogonal_tangent_proj_eq (hunit s hs) (horth s hs)).symm
  have h_dq'_rep : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin dq (Icc 0 l) s =
        derivWithin Proj (Icc 0 l) s *ᵥ Λ s + Proj s *ᵥ derivWithin Λ (Icc 0 l) s :=
    fun s hs ↦ by
      have hd := hasDerivWithinAt_mat_mulVec_43
        (hProj1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
        (hΛ1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      have heq_f : ∀ τ ∈ Icc (0 : ℝ) l, dq τ = (fun x ↦ Proj x *ᵥ Λ x) τ := fun τ hτ ↦
        h_dq_rep τ hτ
      exact (hd.congr heq_f (heq_f s hs)).derivWithin (hud s hs)
  obtain ⟨hm4_eq, hm4_op⟩ :=
    linear_hessian_eq_of_equilibrium_and_jacobiSol hl hK huHat hK_ne heq hn hunit hsol horth
  have hmom_eq : ∀ s ∈ Icc (0 : ℝ) l, jacobiMomentum l Pbar Cbar Λ s = (Proj s)ᵀ *ᵥ m4 s :=
    fun s hs ↦ by
      rw [jacobiMomentum_apply]
      dsimp only [Pbar, Cbar]
      have hm4s : rodStrainHessianQPrime K (q s) s *ᵥ derivWithin dq (Icc 0 l) s +
          (rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s = m4 s := hm4_eq s hs
      rw [projectedPbar_def, projectedCbar_def, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, (hP_symm s hs).eq,
        ← hm4s, h_dq'_rep s hs]
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← h_dq_rep s hs]
      abel
  have hm4_cd : ContDiffOn ℝ 1 m4 (Icc 0 l) := by
    have hq1 := hq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hμ1 := hμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hdq1 := hdq2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hdμ1 := hdμ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (hdμ1.sub ((contDiffOn_dot_fin4 hμ1 hq1).smul hdq1)).sub
      (((contDiffOn_dot_fin4 hdq1 hμ1).add (contDiffOn_dot_fin4 hq1 hdμ1)).smul hq1)
  have hOp : ∀ s ∈ Icc (0 : ℝ) l, jacobiOp l Pbar Cbar Qbar Λ s = 0 := fun s hs ↦ by
    have hmom_d := hasDerivWithinAt_mat_mulVec_34
      (hasDerivWithinAt_transpose_43 (hProj1.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (hm4_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hmom_deriv : derivWithin (jacobiMomentum l Pbar Cbar Λ) (Icc 0 l) s =
        (derivWithin Proj (Icc 0 l) s)ᵀ *ᵥ m4 s + (Proj s)ᵀ *ᵥ derivWithin m4 (Icc 0 l) s := by
      exact (hmom_d.congr hmom_eq (hmom_eq s hs)).derivWithin (hud s hs)
    have hCQ_eq : Cbar s *ᵥ derivWithin Λ (Icc 0 l) s + Qbar s *ᵥ Λ s =
        (derivWithin Proj (Icc 0 l) s)ᵀ *ᵥ m4 s +
          (Proj s)ᵀ *ᵥ (C_L s *ᵥ derivWithin dq (Icc 0 l) s + Q_L s *ᵥ dq s) := by
      dsimp only [Cbar, Qbar]
      have hm4s : rodStrainHessianQPrime K (q s) s *ᵥ derivWithin dq (Icc 0 l) s +
          (rodHessianQQPrime K uHat (q s) (q' s) s)ᵀ *ᵥ dq s = m4 s := hm4_eq s hs
      rw [projectedCbar_def, projectedQbar_def, ← hm4s, h_dq'_rep s hs]
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← h_dq_rep s hs]
      abel
    obtain ⟨c, hc⟩ := hm4_op s hs
    have hProj_q : (Proj s)ᵀ *ᵥ q s = 0 := by
      ext i
      have hcomm : (quatGen i *ᵥ q s) ⬝ᵥ q s = 0 := by
        rw [dotProduct_comm]; exact dot_quatGen_self i (q s)
      simpa [Proj, tangentBasisMatrix_apply, mulVec, dotProduct] using hcomm
    rw [jacobiOp_def, hmom_deriv, add_assoc, hCQ_eq]
    calc -((derivWithin Proj (Icc 0 l) s)ᵀ *ᵥ m4 s + (Proj s)ᵀ *ᵥ derivWithin m4 (Icc 0 l) s) +
          ((derivWithin Proj (Icc 0 l) s)ᵀ *ᵥ m4 s +
            (Proj s)ᵀ *ᵥ (C_L s *ᵥ derivWithin dq (Icc 0 l) s + Q_L s *ᵥ dq s))
        = -((Proj s)ᵀ *ᵥ derivWithin m4 (Icc 0 l) s) +
            (Proj s)ᵀ *ᵥ (C_L s *ᵥ derivWithin dq (Icc 0 l) s + Q_L s *ᵥ dq s) := by
          rw [neg_add]; abel
      _ = (Proj s)ᵀ *ᵥ (-derivWithin m4 (Icc 0 l) s +
            C_L s *ᵥ derivWithin dq (Icc 0 l) s + Q_L s *ᵥ dq s) := by
          rw [← Matrix.mulVec_neg, ← Matrix.mulVec_add, add_assoc]
      _ = (Proj s)ᵀ *ᵥ (c • q s) := by rw [hc]
      _ = c • ((Proj s)ᵀ *ᵥ q s) := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hProj_q, smul_zero]
  exact ⟨isAccessoryExtremalOn_iff.2 ⟨hΛ2, hOp⟩, hmom_eq⟩

/-- Evaluation of the projected terminal boundary residual `jacobiMomentum l P̄ C̄ Λ l + B̄ *ᵥ Λ l`
equals the repaired linearized tip-moment vector at `s = l`. -/
theorem projected_momentum_terminal_eq_repairedTipBC {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ dq dμ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (horth : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq s = 0) (i : Fin 3) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    let Pbar := projectedPbar Proj P_L
    let Cbar := projectedCbar l Proj P_L C_L
    let Bbar := projectedBbar (Proj l) B_L
    let Λ : ℝ → Fin 3 → ℝ := fun s ↦ (Proj s)ᵀ *ᵥ dq s
    (jacobiMomentum l Pbar Cbar Λ l + Bbar *ᵥ Λ l) i =
      (dμ l ⬝ᵥ (quatGen i *ᵥ q l)) + (μ l ⬝ᵥ (quatGen i *ᵥ dq l)) -
        2 * fderiv ℝ (tipTorqueComponent F Δ i) (q l) (dq l) := by
  intro q' Proj P_L C_L B_L Pbar Cbar Bbar Λ
  have hn : ∀ s ∈ Icc (0 : ℝ) l, n s = F := fun s hs ↦
    internalForce_eq_tipLoad_of_equilibrium hl heq hnat hs
  have hmom := (isAccessoryExtremalOn_tangentProj_of_linearizedRodJacobiSolOn hl hK huHat hK_ne
    heq hn hunit hsol horth).2 l ⟨hl.le, le_rfl⟩
  have hdq_l : Proj l *ᵥ Λ l = dq l :=
    orthogonal_tangent_proj_eq (hunit l ⟨hl.le, le_rfl⟩) (horth l ⟨hl.le, le_rfl⟩)
  have hBbar : Bbar *ᵥ Λ l = (Proj l)ᵀ *ᵥ (B_L *ᵥ dq l) := by
    dsimp only [Bbar]
    rw [projectedBbar_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdq_l]
  rw [hmom, hBbar]
  change ((Proj l)ᵀ *ᵥ (dμ l - (μ l ⬝ᵥ q l) • dq l - (dq l ⬝ᵥ μ l + q l ⬝ᵥ dμ l) • q l) +
      (Proj l)ᵀ *ᵥ (B_L *ᵥ dq l)) i = _
  rw [← Matrix.mulVec_add]
  change ((Proj l)ᵀ *ᵥ (dμ l - (μ l ⬝ᵥ q l) • dq l - (dq l ⬝ᵥ μ l + q l ⬝ᵥ dμ l) • q l +
      B_L *ᵥ dq l)) i = _
  have hdot : ((Proj l)ᵀ *ᵥ (dμ l - (μ l ⬝ᵥ q l) • dq l - (dq l ⬝ᵥ μ l + q l ⬝ᵥ dμ l) • q l +
      B_L *ᵥ dq l)) i =
      (quatGen i *ᵥ q l) ⬝ᵥ (dμ l - (μ l ⬝ᵥ q l) • dq l -
        (dq l ⬝ᵥ μ l + q l ⬝ᵥ dμ l) • q l + B_L *ᵥ dq l) := by
    simp [Proj, tangentBasisMatrix_apply, mulVec, dotProduct]
  rw [hdot, dotProduct_add, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (quatGen i *ᵥ q l) (q l), dot_quatGen_self, smul_zero, sub_zero,
    dotProduct_comm (quatGen i *ᵥ q l) (dμ l),
    projected_tipHessian_eq_repaired_torque (hunit l ⟨hl.le, le_rfl⟩) hnat i (dq l)]
  simp only [smul_eq_mul]
  ring

/-- Terminal boundary condition equivalence: when `μ(l) · dq(l) + q(l) · dμ(l) = 0`, the projected
`3 × 3` terminal boundary condition `P̄(l) Λ'(l) + C̄(l)ᵀ Λ(l) + B̄ Λ(l) = 0` holds iff
`SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq l) (dμ l)`. -/
theorem satisfiesLinearizedBC_tangentProj_iff_repairedTipBC {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (hK : ContDiffOn ℝ 1 K (Icc 0 l))
    (huHat : ContDiffOn ℝ 1 uHat (Icc 0 l)) (hK_ne : ∀ s ∈ Icc (0 : ℝ) l, ∀ j : Fin 3, K s j ≠ 0)
    {r n : ℝ → Fin 3 → ℝ} {q μ dq dμ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1)
    (hsol : IsLinearizedRodJacobiSolOn K uHat F l q μ dq dμ)
    (horth : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ dq s = 0)
    (hgauge : (μ l ⬝ᵥ dq l) + (q l ⬝ᵥ dμ l) = 0) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    let Pbar := projectedPbar Proj P_L
    let Cbar := projectedCbar l Proj P_L C_L
    let Bbar := projectedBbar (Proj l) B_L
    let Λ : ℝ → Fin 3 → ℝ := fun s ↦ (Proj s)ᵀ *ᵥ dq s
    jacobiMomentum l Pbar Cbar Λ l + Bbar *ᵥ Λ l = 0 ↔
      SatisfiesRepairedLinearizedTipBC F Δ (q l) (μ l) (dq l) (dμ l) := by
  intro q' Proj P_L C_L B_L Pbar Cbar Bbar Λ
  rw [satisfiesRepairedLinearizedTipBC_iff, and_iff_left hgauge]
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun h i
    rwa [projected_momentum_terminal_eq_repairedTipBC hl hK huHat hK_ne heq hnat hunit hsol horth i]
      at hi
  · rw [projected_momentum_terminal_eq_repairedTipBC hl hK huHat hK_ne heq hnat hunit hsol horth i,
      Pi.zero_apply]
    exact h i

end TangentProjectionReduction

end Papers.arxiv_2407_07601
