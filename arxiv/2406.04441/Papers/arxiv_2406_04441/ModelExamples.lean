module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04441.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Degenerate Schrödinger Model Examples

This module formalizes the three concrete Section 1 PDE examples—Ornstein–Uhlenbeck, degenerate
Kolmogorov, and Kramers—from Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and
the Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `Papers.«arxiv-2406.04441».trace_neg_one`, `covMatrix_ornsteinUhlenbeck`,
  `det_covMatrix_ornsteinUhlenbeck`, `hormanderCondition_ornsteinUhlenbeck`: the
  Ornstein–Uhlenbeck Schrödinger model (`Q = I_m`, `B = -I_m`, `\eqref{OU}`).
* `Papers.«arxiv-2406.04441».kolmogorovQ`, `kolmogorovB`, `kolmogorovQ_def`, `kolmogorovB_def`,
  `kolmogorovB_sq`, `trace_kolmogorovB`, `exp_smul_kolmogorovB`, `covMatrix_kolmogorov`,
  `det_covMatrix_kolmogorov`, `hormanderCondition_kolmogorov`: the degenerate Kolmogorov equation
  in `ℝ^{2n}` (`\eqref{K}`, `\eqref{QK}`, `\eqref{Skol}`).
* `Papers.«arxiv-2406.04441».kramersQ`, `kramersB`, `kramersQ_def`, `kramersB_def`,
  `kramersB_sq`, `trace_kramersB`, `exp_smul_kramersB`, `covMatrix_kramers`,
  `det_covMatrix_kramers`, `hormanderCondition_kramers`, `det_covMatrix_kramers_ne_pi_sq_mul`:
  the Kramers equation in `ℝ^2` (`\eqref{Bri}`).

## Source correspondence

* `main.tex` (`arXiv:2406.04441v1`):
  * Section 1 (`\eqref{K}`, `\eqref{QK}`, `\eqref{Skol}`, `main.tex:383-399`): `kolmogorovQ`,
    `kolmogorovB`, `kolmogorovB_sq`, `trace_kolmogorovB`, `exp_smul_kolmogorovB`,
    `covMatrix_kolmogorov`, `det_covMatrix_kolmogorov`, `hormanderCondition_kolmogorov`.
  * Section 1 (`\eqref{OU}`, `main.tex:407-420`): `trace_neg_one`,
    `covMatrix_ornsteinUhlenbeck`, `det_covMatrix_ornsteinUhlenbeck`,
    `hormanderCondition_ornsteinUhlenbeck`.
  * Section 1 (`\eqref{Bri}`, `main.tex:423-432`): `kramersQ`, `kramersB`, `kramersB_sq`,
    `trace_kramersB`, `exp_smul_kramersB`, `covMatrix_kramers`, `det_covMatrix_kramers`,
    `hormanderCondition_kramers`, `det_covMatrix_kramers_ne_pi_sq_mul`.

## Formalization notes

* `det_covMatrix_kramers`, `det_covMatrix_kramers_ne_pi_sq_mul`, and
  `det_covMatrix_kramers_ne_pi_sq_mul_of_pos`: document and refute the extra `π²` prefactor
  printed in the Section 1 Kramers determinant formula (`main.tex:429`); see
  `Papers/arxiv-2406.04441/README.md`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

section ExponentialHelpers

private theorem exp_smul_transpose_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) := by
  rw [← Matrix.exp_transpose]
  simp

end ExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

private theorem exp_smul_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
  exp_smul_transpose_raw B s

private theorem hasDerivAt_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (t • B)) t := by
  have hcomm : Commute (NormedSpace.exp (t • B)) B :=
    ((Commute.refl B).smul_left t).exp_left
  exact hcomm.eq ▸ hasDerivAt_exp_smul_const B t

private theorem hasDerivAt_exp_neg_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • B))
      (-B * NormedSpace.exp ((-t) • B)) t := by
  have hf : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
      (B * NormedSpace.exp ((-t) • B)) (-t) := hasDerivAt_exp_smul B (-t)
  have hg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := hasDerivAt_neg t
  convert hf.scomp t hg using 1
  · ext s; simp [neg_smul]
  · simp [neg_smul]

private noncomputable def scalarMatCLM (m : ℕ) :
    ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ r • (1 : Matrix (Fin m) (Fin m) ℝ)
      map_add' := fun r s ↦ add_smul r s 1
      map_smul' := fun c r ↦ by simp [smul_smul] }

private noncomputable def matBasisSMulCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ r • M
      map_add' := fun r s ↦ add_smul r s M
      map_smul' := fun c r ↦ by simp [smul_smul] }

private noncomputable def matEntryCLM {m : ℕ} (i j : Fin m) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
private theorem matEntryCLM_apply {m : ℕ} (i j : Fin m) (M : Matrix (Fin m) (Fin m) ℝ) :
    matEntryCLM i j M = M i j :=
  rfl

end Helpers

section OrnsteinUhlenbeck

/-- Trace of the Ornstein–Uhlenbeck drift matrix `B = -I_m`: `tr (-I_m) = -m`. -/
theorem trace_neg_one (m : ℕ) :
    (-(1 : Matrix (Fin m) (Fin m) ℝ)).trace = -(m : ℝ) := by
  simp

/-- Covariance matrix for the Ornstein–Uhlenbeck Schrödinger equation `\eqref{OU}` (`Q = I_m`,
`B = -I_m`): `Q(t) = ((1 - e^{-2t}) / 2) I_m`. -/
theorem covMatrix_ornsteinUhlenbeck (m : ℕ) (t : ℝ) :
    covMatrix (1 : Matrix (Fin m) (Fin m) ℝ) (-1) t =
      ((1 - Real.exp (-2 * t)) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hexp (s : ℝ) :
      NormedSpace.exp (s • (-(1 : Matrix (Fin m) (Fin m) ℝ))) =
        Real.exp (-s) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    let g : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u ↦ Real.exp (-u) • 1
    let h : ℝ → Matrix (Fin m) (Fin m) ℝ :=
      fun u ↦ NormedSpace.exp (u • (1 : Matrix (Fin m) (Fin m) ℝ)) * g u
    have hg : ∀ u : ℝ, HasDerivAt g (-(1 : Matrix (Fin m) (Fin m) ℝ) * g u) u := by
      intro u
      have hd := (scalarMatCLM m).hasFDerivAt.comp_hasDerivAt u
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
      convert hd using 1
      · rfl
      · dsimp only [g]
        rw [neg_mul, one_mul]
        change -(Real.exp (-u) • (1 : Matrix (Fin m) (Fin m) ℝ)) =
          (Real.exp (-u) * -1) • (1 : Matrix (Fin m) (Fin m) ℝ)
        rw [mul_neg, mul_one, neg_smul]
    have hh : ∀ u : ℝ, HasDerivAt h 0 u := by
      intro u
      have hd := (hasDerivAt_exp_smul (1 : Matrix (Fin m) (Fin m) ℝ) u).mul (hg u)
      convert hd using 1
      dsimp only [g]
      rw [one_mul, neg_mul, one_mul, mul_neg]
      exact (add_neg_cancel
        (NormedSpace.exp (u • (1 : Matrix (Fin m) (Fin m) ℝ)) * (Real.exp (-u) • 1))).symm
    have hconst : h s = h 0 :=
      is_const_of_deriv_eq_zero (fun u ↦ (hh u).differentiableAt) (fun u ↦ (hh u).deriv) s 0
    have hh0 : h 0 = 1 := by simp [h, g]
    rw [hh0] at hconst
    have hmul_left := congrArg
      (fun M ↦ NormedSpace.exp ((-s) • (1 : Matrix (Fin m) (Fin m) ℝ)) * M) hconst
    have hcancel : NormedSpace.exp ((-s) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
        NormedSpace.exp (s • (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_neg_mul_exp (s • (1 : Matrix (Fin m) (Fin m) ℝ))
    calc NormedSpace.exp (s • (-(1 : Matrix (Fin m) (Fin m) ℝ)))
        = NormedSpace.exp ((-s) • (1 : Matrix (Fin m) (Fin m) ℝ)) * 1 := by
            rw [smul_neg, neg_smul, mul_one]
      _ = (NormedSpace.exp ((-s) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
            NormedSpace.exp (s • (1 : Matrix (Fin m) (Fin m) ℝ))) * g s := by
            simpa [h, mul_assoc] using hmul_left.symm
      _ = g s := by rw [hcancel, one_mul]
  have hint :
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • (-(1 : Matrix (Fin m) (Fin m) ℝ))) * 1 *
          NormedSpace.exp (s • (-(1 : Matrix (Fin m) (Fin m) ℝ))ᵀ)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.transpose_neg, Matrix.transpose_one, hexp s, mul_one, smul_mul_smul,
      one_mul, ← Real.exp_add]
    ring_nf
  rw [covMatrix_apply, hint]
  have hcomm :
      (∫ s in (0 : ℝ)..t, Real.exp (-2 * s) • (1 : Matrix (Fin m) (Fin m) ℝ)) =
        (∫ s in (0 : ℝ)..t, Real.exp (-2 * s)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    change (∫ s in (0 : ℝ)..t, scalarMatCLM m (Real.exp (-2 * s))) =
      scalarMatCLM m (∫ s in (0 : ℝ)..t, Real.exp (-2 * s))
    exact (scalarMatCLM m).intervalIntegral_comp_comm
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  rw [hcomm]
  congr 1
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-2 * u) / 2) (Real.exp (-2 * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    convert (((Real.hasDerivAt_exp (-2 * s)).comp s h1).neg.div_const (2 : ℝ)) using 1
    · ext u; rfl
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  have h0 : -Real.exp (-2 * (0 : ℝ)) / 2 = -1 / 2 := by simp
  rw [h0]
  ring

/-- Determinant of the Ornstein–Uhlenbeck covariance matrix:
`det Q(t) = ((1 - e^{-2t}) / 2)^m`. -/
theorem det_covMatrix_ornsteinUhlenbeck (m : ℕ) (t : ℝ) :
    (covMatrix (1 : Matrix (Fin m) (Fin m) ℝ) (-1) t).det =
      ((1 - Real.exp (-2 * t)) / 2) ^ m := by
  rw [covMatrix_ornsteinUhlenbeck, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- The Ornstein–Uhlenbeck Schrödinger operator (`Q = I_m`, `B = -I_m`) satisfies the Hörmander
hypoellipticity condition for every `m : ℕ`. -/
theorem hormanderCondition_ornsteinUhlenbeck (m : ℕ) :
    HormanderCondition (1 : Matrix (Fin m) (Fin m) ℝ) (-1) := by
  intro t ht
  rw [covMatrix_ornsteinUhlenbeck]
  have hexp : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : 0 < (1 - Real.exp (-2 * t)) / 2 := by linarith
  exact Matrix.PosDef.smul Matrix.PosDef.one hc

end OrnsteinUhlenbeck

section Kolmogorov

/-- Diffusion matrix `Q = diag(I_n, 0)` for the degenerate Kolmogorov equation `\eqref{K}` in
`ℝ^{2n}`. -/
@[expose]
def kolmogorovQ (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 0)

/-- Definitional expansion of `kolmogorovQ`. -/
theorem kolmogorovQ_def (n : ℕ) :
    kolmogorovQ n =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 0) :=
  rfl

/-- Drift matrix `B = [[0, 0], [I_n, 0]]` for the degenerate Kolmogorov equation `\eqref{K}` in
`ℝ^{2n}`. -/
@[expose]
def kolmogorovB (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 1 0)

/-- Definitional expansion of `kolmogorovB`. -/
theorem kolmogorovB_def (n : ℕ) :
    kolmogorovB n =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 1 0) :=
  rfl

/-- The Kolmogorov drift matrix is nilpotent of index `2`: `B^2 = 0`. -/
theorem kolmogorovB_sq (n : ℕ) : kolmogorovB n ^ 2 = 0 := by
  rw [sq, kolmogorovB]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

/-- Trace of the Kolmogorov drift matrix: `tr(kolmogorovB n) = 0`. -/
@[simp]
theorem trace_kolmogorovB (n : ℕ) : (kolmogorovB n).trace = 0 := by
  rw [kolmogorovB, Matrix.trace, ← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]

/-- Matrix exponential of `s • kolmogorovB n`: `e^{sB} = I_{2n} + s B`. -/
theorem exp_smul_kolmogorovB (n : ℕ) (s : ℝ) :
    NormedSpace.exp (s • kolmogorovB n) = 1 + s • kolmogorovB n := by
  have hsq : (s • kolmogorovB n) ^ 2 = 0 := by
    rw [smul_pow, kolmogorovB_sq, smul_zero]
  have hpow : ∀ k : ℕ, 2 ≤ k → (s • kolmogorovB n) ^ k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hsq, zero_mul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (s • kolmogorovB n) ^ k)
      (∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹) • (s • kolmogorovB n) ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [hpow k hk, smul_zero]
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Explicit block formula `\eqref{QK}` for the Kolmogorov covariance matrix:
`Q(t) = [[t I_n, (t^2 / 2) I_n], [(t^2 / 2) I_n, (t^3 / 3) I_n]]`. -/
theorem covMatrix_kolmogorov (n : ℕ) (t : ℝ) :
    covMatrix (kolmogorovQ n) (kolmogorovB n) t =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
          ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
          ((t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hint_cont : IntervalIntegrable
      (fun s : ℝ ↦
        NormedSpace.exp (s • kolmogorovB n) * kolmogorovQ n *
          NormedSpace.exp (s • (kolmogorovB n)ᵀ))
      volume 0 t := by
    refine (((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul (kolmogorovB n) s).continuousAt).mul continuous_const).mul
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_exp_smul (kolmogorovB n)ᵀ s).continuousAt)).intervalIntegrable 0 t
  have h1 (s : ℝ) : (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) + s • kolmogorovB n =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (s • 1) 1) := by
    ext i j
    simp only [kolmogorovB, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
    rcases hk1 : finSumFinEquiv.symm i with i' | i' <;>
      rcases hk2 : finSumFinEquiv.symm j with j' | j'
    · have hi := finSumFinEquiv.symm_apply_eq.mp hk1
      have hj := finSumFinEquiv.symm_apply_eq.mp hk2
      subst hi; subst hj; simp [Matrix.one_apply]
    · have hi := finSumFinEquiv.symm_apply_eq.mp hk1
      have hj := finSumFinEquiv.symm_apply_eq.mp hk2
      subst hi; subst hj
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, add_zero, ite_eq_right_iff,
        one_ne_zero, imp_false, ne_eq]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · have hi := finSumFinEquiv.symm_apply_eq.mp hk1
      have hj := finSumFinEquiv.symm_apply_eq.mp hk2
      subst hi; subst hj
      simp only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, add_eq_right,
        ite_eq_right_iff, one_ne_zero, imp_false, ne_eq]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · have hi := finSumFinEquiv.symm_apply_eq.mp hk1
      have hj := finSumFinEquiv.symm_apply_eq.mp hk2
      subst hi; subst hj; simp [Matrix.one_apply]
  have h2 (s : ℝ) : ((1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) + s • kolmogorovB n)ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (s • 1) 0 1) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ ↦ M j i) (h1 s)
    simp only [Matrix.transpose_apply, hij, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i' | i' <;>
      rcases finSumFinEquiv.symm j with j' | j' <;> simp [Matrix.one_apply, eq_comm]
  have hprod (s : ℝ) :
      NormedSpace.exp (s • kolmogorovB n) * kolmogorovQ n *
        NormedSpace.exp (s • (kolmogorovB n)ᵀ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (s • 1) (s • 1) ((s ^ 2) • 1)) := by
    rw [← exp_smul_transpose (kolmogorovB n) s, exp_smul_kolmogorovB, h2 s, h1 s, kolmogorovQ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp_rw [← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
      simp [sq, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have hint_id : (∫ s in (0 : ℝ)..t, s) = t ^ 2 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      intro s _
      convert (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const (2 : ℝ)) using 1
      · ext u; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)]
    ring
  have hint_sq : (∫ s in (0 : ℝ)..t, s ^ 2) = t ^ 3 / 3 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
      intro s _
      convert ((((hasDerivAt_id s).mul (hasDerivAt_id s)).mul (hasDerivAt_id s)).div_const
        (3 : ℝ)) using 1
      · ext u; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [Pi.mul_apply, id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 t)]
    ring
  ext i j
  change matEntryCLM i j (covMatrix (kolmogorovQ n) (kolmogorovB n) t) = _
  rw [covMatrix_apply, ← (matEntryCLM i j).intervalIntegral_comp_comm hint_cont]
  simp only [matEntryCLM_apply]
  simp_rw [hprod]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij, hint_id]
  · by_cases hij : i = j <;> simp [hij, hint_id]
  · by_cases hij : i = j <;> simp [hij, hint_sq]

/-- Determinant of the Kolmogorov covariance matrix `\eqref{QK}`:
`det Q(t) = (t^4 / 12)^n`. -/
theorem det_covMatrix_kolmogorov (n : ℕ) (t : ℝ) :
    (covMatrix (kolmogorovQ n) (kolmogorovB n) t).det = (t ^ 4 / 12) ^ n := by
  rw [covMatrix_kolmogorov, Matrix.det_reindex_self]
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 0 ((-(t / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      0
      ((t ^ 3 / 12) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hLM : L * M = U := by
    dsimp only [L, M, U]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> simp <;> ring
  have hL_det : L.det = 1 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hU_det : U.det = (t ^ 4 / 12) ^ n := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, mul_one, ← mul_pow]
    congr 1
    ring
  calc M.det = 1 * M.det := (one_mul _).symm
    _ = L.det * M.det := by rw [hL_det]
    _ = (L * M).det := (Matrix.det_mul L M).symm
    _ = U.det := by rw [hLM]
    _ = (t ^ 4 / 12) ^ n := hU_det

/-- The degenerate Kolmogorov operator `\eqref{Skol}` satisfies the Hörmander hypoellipticity
condition for every `n : ℕ`. -/
theorem hormanderCondition_kolmogorov (n : ℕ) :
    HormanderCondition (kolmogorovQ n) (kolmogorovB n) := by
  intro t ht
  have hQ_herm : (kolmogorovQ n).IsHermitian := by
    ext i j
    simp only [kolmogorovQ, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, star_trivial]
    rcases finSumFinEquiv.symm i with i | i <;>
      rcases finSumFinEquiv.symm j with j | j <;> simp [Matrix.one_apply, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (covMatrix_isHermitian hQ_herm t) fun v hv ↦ ?_
  rw [covMatrix_kolmogorov]
  let x : Fin n → ℝ := fun i ↦ v (finSumFinEquiv (Sum.inl i))
  let y : Fin n → ℝ := fun i ↦ v (finSumFinEquiv (Sum.inr i))
  have hquad :
      star v ⬝ᵥ
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
            ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
            ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
            ((t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ)))).mulVec v =
      ∑ i : Fin n, (t * (x i + t / 2 * y i) ^ 2 + t ^ 3 / 12 * y i ^ 2) := by
    have hsum :
        star v ⬝ᵥ
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (t • (1 : Matrix (Fin n) (Fin n) ℝ))
              ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
              ((t ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
              ((t ^ 3 / 3) • (1 : Matrix (Fin n) (Fin n) ℝ)))).mulVec v =
        ∑ i : Fin n, (t * x i ^ 2 + t ^ 2 * x i * y i + t ^ 3 / 3 * y i ^ 2) := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp_rw [← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [x, y]
      ring
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ t * (x i + t / 2 * y i) ^ 2 + t ^ 3 / 12 * y i ^ 2 := by
    intro i _
    positivity
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      0 < t * (x i + t / 2 * y i) ^ 2 + t ^ 3 / 12 * y i ^ 2 := by
    have ht12 : 0 < t ^ 3 / 12 := by positivity
    by_contra hno
    push Not at hno
    have hi0 (i : Fin n) : t * (x i + t / 2 * y i) ^ 2 = 0 ∧ t ^ 3 / 12 * y i ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp
        (le_antisymm (hno i (Finset.mem_univ i)) (hnonneg i (Finset.mem_univ i)))
    have hy0 (i : Fin n) : y i = 0 := by
      rcases mul_eq_zero.mp (hi0 i).2 with h1 | h2
      · linarith
      · exact sq_eq_zero_iff.mp h2
    have hx0 (i : Fin n) : x i = 0 := by
      rcases mul_eq_zero.mp (hi0 i).1 with h1 | h2
      · linarith
      · have hxy := sq_eq_zero_iff.mp h2
        rw [hy0 i, mul_zero, add_zero] at hxy
        exact hxy
    apply hv
    ext k
    rcases hk : finSumFinEquiv.symm k with i | i
    · rw [finSumFinEquiv.symm_apply_eq.mp hk]
      exact hx0 i
    · rw [finSumFinEquiv.symm_apply_eq.mp hk]
      exact hy0 i
  exact Finset.sum_pos' hnonneg hex

end Kolmogorov

section Kramers

/-- Diffusion matrix `Q = [[1, 0], [0, 0]]` for the Kramers equation `\eqref{Bri}` in `ℝ^2`. -/
@[expose]
def kramersQ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]

/-- Definitional expansion of `kramersQ`. -/
theorem kramersQ_def : kramersQ = !![(1 : ℝ), 0; 0, 0] := rfl

/-- Drift matrix `B = [[0, -1], [1, 0]]` for the Kramers equation `\eqref{Bri}` in `ℝ^2`. -/
@[expose]
def kramersB : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]

/-- Definitional expansion of `kramersB`. -/
theorem kramersB_def : kramersB = !![(0 : ℝ), -1; 1, 0] := rfl

/-- Complex-structure relation `kramersB^2 = -I_2`. -/
theorem kramersB_sq : kramersB ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sq, kramersB]

/-- Trace of the Kramers drift matrix: `tr(kramersB) = 0`. -/
@[simp]
theorem trace_kramersB : kramersB.trace = 0 := by
  simp [kramersB, Matrix.trace]

/-- Matrix exponential of `s • kramersB`: `e^{sB} = cos(s) I_2 + sin(s) B`. -/
theorem exp_smul_kramersB (s : ℝ) :
    NormedSpace.exp (s • kramersB) = Real.cos s • 1 + Real.sin s • kramersB := by
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Real.cos u • 1 + Real.sin u • kramersB
  let h : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ NormedSpace.exp ((-u) • kramersB) * g u
  have hg : ∀ u : ℝ, HasDerivAt g (kramersB * g u) u := by
    intro u
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((-Real.sin u) • 1) u := by
      change HasDerivAt (fun r : ℝ ↦ scalarMatCLM 2 (Real.cos r))
        (scalarMatCLM 2 (-Real.sin u)) u
      exact (scalarMatCLM 2).hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_cos u)
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin r • kramersB) (Real.cos u • kramersB) u := by
      change HasDerivAt (fun r : ℝ ↦ matBasisSMulCLM kramersB (Real.sin r))
        (matBasisSMulCLM kramersB (Real.cos u)) u
      exact (matBasisSMulCLM kramersB).hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_sin u)
    convert hcos.add hsin using 1
    have hmul : kramersB * g u = (-Real.sin u) • 1 + Real.cos u • kramersB := by
      dsimp only [g]
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, kramersB_sq]
      simp [add_comm]
    exact hmul
  have hh : ∀ u : ℝ, HasDerivAt h 0 u := by
    intro u
    have hd := (hasDerivAt_exp_neg_smul kramersB u).mul (hg u)
    convert hd using 1
    have hcomm : Commute (NormedSpace.exp ((-u) • kramersB)) kramersB :=
      ((Commute.refl kramersB).smul_left (-u)).exp_left
    rw [neg_mul, ← hcomm.eq, neg_mul, ← mul_assoc]
    exact (neg_add_cancel ((NormedSpace.exp ((-u) • kramersB) * kramersB) * g u)).symm
  have hconst : h s = h 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hh u).differentiableAt) (fun u ↦ (hh u).deriv) s 0
  have hh0 : h 0 = 1 := by
    simp [h, g]
  rw [hh0] at hconst
  have hmul_left := congrArg (fun M ↦ NormedSpace.exp (s • kramersB) * M) hconst
  have hcancel : NormedSpace.exp (s • kramersB) * NormedSpace.exp ((-s) • kramersB) = 1 := by
    rw [neg_smul]
    exact Matrix.exp_mul_exp_neg (s • kramersB)
  calc NormedSpace.exp (s • kramersB)
      = NormedSpace.exp (s • kramersB) * 1 := (mul_one _).symm
    _ = (NormedSpace.exp (s • kramersB) * NormedSpace.exp ((-s) • kramersB)) * g s := by
        simpa [h, mul_assoc] using hmul_left.symm
    _ = g s := by rw [hcancel, one_mul]

/-- Explicit covariance matrix for the Kramers equation `\eqref{Bri}`:
`Q(t) = [[t/2 + sin(2t)/4, (1 - cos(2t))/4], [(1 - cos(2t))/4, t/2 - sin(2t)/4]]`. -/
theorem covMatrix_kramers (t : ℝ) :
    covMatrix kramersQ kramersB t =
      !![t / 2 + Real.sin (2 * t) / 4, (1 - Real.cos (2 * t)) / 4;
         (1 - Real.cos (2 * t)) / 4, t / 2 - Real.sin (2 * t) / 4] := by
  have hint_cont : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (s • kramersB) * kramersQ * NormedSpace.exp (s • kramersBᵀ))
      volume 0 t := by
    refine (((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul kramersB s).continuousAt).mul continuous_const).mul
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_exp_smul kramersBᵀ s).continuousAt)).intervalIntegrable 0 t
  have h2 (u : ℝ) : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hint_cs : (∫ s in (0 : ℝ)..t, Real.cos s * Real.sin s) = (1 - Real.cos (2 * t)) / 4 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -Real.cos (2 * u) / 4) (Real.cos s * Real.sin s) s := by
      intro s _
      convert (((Real.hasDerivAt_cos (2 * s)).comp s (h2 s)).neg.div_const 4) using 1
      · ext u; simp only [Pi.neg_apply, Function.comp_apply]
      · rw [Real.sin_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable 0 t)]
    simp; ring
  have hker (s : ℝ) :
      NormedSpace.exp (s • kramersB) * kramersQ * NormedSpace.exp (s • kramersBᵀ) =
        !![Real.cos s ^ 2, Real.cos s * Real.sin s;
           Real.cos s * Real.sin s, Real.sin s ^ 2] := by
    rw [← exp_smul_transpose kramersB s, exp_smul_kramersB]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [kramersQ, kramersB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  ext i j
  change matEntryCLM i j (covMatrix kramersQ kramersB t) = _
  rw [covMatrix_apply, ← (matEntryCLM i j).intervalIntegral_comp_comm hint_cont]
  simp only [matEntryCLM_apply]
  simp_rw [hker]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ u / 2 + Real.sin (2 * u) / 4) (Real.cos s ^ 2) s := by
      intro s _
      convert ((hasDerivAt_id s).div_const 2).add
        (((Real.hasDerivAt_sin (2 * s)).comp s (h2 s)).div_const 4) using 1
      · ext u; simp only [Pi.add_apply, Function.comp_apply, id_eq]
      · rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.pow 2).intervalIntegrable 0 t)]
    simp
  · exact hint_cs
  · exact hint_cs
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ u / 2 - Real.sin (2 * u) / 4) (Real.sin s ^ 2) s := by
      intro s _
      convert ((hasDerivAt_id s).div_const 2).sub
        (((Real.hasDerivAt_sin (2 * s)).comp s (h2 s)).div_const 4) using 1
      · ext u; simp only [Pi.sub_apply, Function.comp_apply, id_eq]
      · rw [Real.cos_two_mul]
        have hsc := Real.sin_sq_add_cos_sq s
        linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.pow 2).intervalIntegrable 0 t)]
    simp

/-- Determinant of the Kramers covariance matrix `\eqref{Bri}`:
`det Q(t) = t^2 / 4 + (cos(2t) - 1) / 8`. -/
theorem det_covMatrix_kramers (t : ℝ) :
    (covMatrix kramersQ kramersB t).det = t ^ 2 / 4 + (Real.cos (2 * t) - 1) / 8 := by
  rw [covMatrix_kramers, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have htrig : Real.sin (2 * t) ^ 2 = 1 - Real.cos (2 * t) ^ 2 := Real.sin_sq (2 * t)
  linear_combination -htrig / 16

/-- The Kramers operator `\eqref{Bri}` satisfies the Hörmander hypoellipticity condition,
since `det Q(t) = (t^2 - sin^2 t) / 4 > 0` for all `t > 0`. -/
theorem hormanderCondition_kramers : HormanderCondition kramersQ kramersB := by
  intro t ht
  have hQ_herm : kramersQ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kramersQ]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (covMatrix_isHermitian hQ_herm t) fun x hx ↦ ?_
  have hdet_pos : 0 < (covMatrix kramersQ kramersB t).det := by
    rw [det_covMatrix_kramers, Real.cos_two_mul']
    have hsin_upper : Real.sin t < t := Real.sin_lt ht
    have hsin_lower : -t < Real.sin t := by
      by_cases ht1 : t ≤ 1
      · have hpos : 0 < Real.sin t :=
          Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.two_le_pi])
        linarith
      · have hge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
        linarith
    have hsin_sq : Real.sin t ^ 2 < t ^ 2 := by
      nlinarith
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linarith
  rw [covMatrix_kramers]
  set a := t / 2 + Real.sin (2 * t) / 4
  set b := (1 - Real.cos (2 * t)) / 4
  set d := t / 2 - Real.sin (2 * t) / 4
  have had_b : a * d - b ^ 2 = (covMatrix kramersQ kramersB t).det := by
    rw [det_covMatrix_kramers]
    have htrig : Real.sin (2 * t) ^ 2 = 1 - Real.cos (2 * t) ^ 2 := Real.sin_sq (2 * t)
    dsimp only [a, b, d]
    linear_combination -htrig / 16
  have had_b_pos : 0 < a * d - b ^ 2 := had_b.symm ▸ hdet_pos
  have ha_pos : 0 < a := by
    have had : 0 < a * d := by nlinarith [sq_nonneg b]
    have hsum : 0 < a + d := by dsimp only [a, d]; linarith
    nlinarith
  have hquad :
      star x ⬝ᵥ !![a, b; b, d].mulVec x = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  have hid :
      a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
    ring
  have hrhs_pos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      rw [hx1]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have h1 : 0 ≤ (a * x 0 + b * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (a * d - b ^ 2) * x 1 ^ 2 := by positivity
      linarith
  nlinarith

/-- Explicit evaluation at `t = 1` disproving the prefactor `π²` printed in the Kramers
determinant formula in Section 1 of the source paper:
`det Q(1) = 1/4 + (cos 2 - 1)/8 ≠ π² (1/4 + (cos 2 - 1)/8)`. -/
theorem det_covMatrix_kramers_ne_pi_sq_mul :
    (covMatrix kramersQ kramersB 1).det ≠
      Real.pi ^ 2 * (1 ^ 2 / 4 + (Real.cos (2 * 1) - 1) / 8) := by
  have hpos : 0 < (covMatrix kramersQ kramersB 1).det :=
    (hormanderCondition_kramers 1 zero_lt_one).det_pos
  rw [det_covMatrix_kramers] at hpos ⊢
  have hpi : 1 < Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith

/-- Explicit evaluation for every `t > 0` disproving the prefactor `π²` printed in the Kramers
determinant formula in Section 1 of the source paper (`main.tex:429`):
`det Q(t) ≠ π² (t² / 4 + (cos(2t) - 1) / 8)` for all `t > 0`. -/
theorem det_covMatrix_kramers_ne_pi_sq_mul_of_pos {t : ℝ} (ht : 0 < t) :
    (covMatrix kramersQ kramersB t).det ≠
      Real.pi ^ 2 * (t ^ 2 / 4 + (Real.cos (2 * t) - 1) / 8) := by
  have hpos : 0 < (covMatrix kramersQ kramersB t).det :=
    (hormanderCondition_kramers t ht).det_pos
  rw [det_covMatrix_kramers] at hpos ⊢
  have hpi : 1 < Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith

end Kramers

end Papers.arxiv_2406_04441
