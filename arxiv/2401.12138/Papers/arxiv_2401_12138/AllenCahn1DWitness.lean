/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.AllenCahn1DModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.3.1 1D Allen–Cahn Intended-Domain Witness

Concrete intended-domain trajectory witness on `ZMod 3` for the 1D Allen–Cahn gradient-flow
system of Section 5.3.1 (`\label{sec:1DAC}`, lines 1555–1666) of Yuwei Geng, Jasdeep Singh,
Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven
Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Concrete intended-domain witness (`ZMod 3`)**:
  `Papers.«arxiv-2401.12138».ac1D_intended_domain_witness_zmod_three`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:1DAC}`
  (lines 1555–1666, `arXiv:2401.12138`), strictly before `\end{document}`:
  - Closed-form dissipative FOM, orthonormal *SP-G* ROM, and non-symmetric negative-definite
    *GP-OpInf* ROM trajectories on `ZMod 3` verifying strict Lyapunov decay and exact integral
    dissipation balance for `\eqref{eq:ac-r}` (L1568–1581).
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Concrete Intended-Domain Witness (`n = 3`) -/

section Witnesses

private lemma hasDerivAt_bernoulli_mode {c a k b t : ℝ} (hc : c ≠ 0)
    (hg : 0 < a * Real.exp (k * t) - b) :
    let y : ℝ → ℝ := fun τ ↦ c / Real.sqrt (a * Real.exp (k * τ) - b)
    HasDerivAt y (-(k / 2) * y t - (k * b / (2 * c ^ 2)) * y t ^ 3) t := by
  intro y
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (k * τ)) (Real.exp (k * t) * k) t :=
    (Real.hasDerivAt_exp (k * t)).comp t
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul k)
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (a * Real.exp (k * τ) - b))
      (a * (Real.exp (k * t) * k) / (2 * Real.sqrt (a * Real.exp (k * t) - b))) t :=
    ((hexp.const_mul a).sub_const b).sqrt hg.ne'
  have hne : Real.sqrt (a * Real.exp (k * t) - b) ≠ 0 := Real.sqrt_ne_zero'.mpr hg
  have hsq : Real.sqrt (a * Real.exp (k * t) - b) ^ 2 = a * Real.exp (k * t) - b :=
    Real.sq_sqrt hg.le
  refine ((hsqrt.inv hne).const_mul c).congr_deriv ?_
  dsimp only [y]
  field_simp [hne, hc]
  rw [hsq]
  ring

private lemma zmod3_sum (f : ZMod 3 → ℝ) :
    ∑ j : ZMod 3, f j = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma zmod3_arith :
    ((1 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 1) ∧
      ((0 : ZMod 3) + 1 = 1) ∧ ((1 : ZMod 3) + 1 = 2) ∧ ((2 : ZMod 3) + 1 = 0) ∧
      ((0 : ZMod 3) - 1 = 2) ∧ ((1 : ZMod 3) - 1 = 0) ∧ ((2 : ZMod 3) - 1 = 1) := by
  decide

private lemma zmod3_ext {f g : ZMod 3 → ℝ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma isNegDef_ac1D_opinf_mat :
    IsNegDef (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -(1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0) := by
  rw [isNegDef_iff]
  intro v hv
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
  have hquad : v ⬝ᵥ (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -(1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0) *ᵥ v =
      -((1 / 2 : ℝ) * (v 0 - v 1) ^ 2 + (3 / 2 : ℝ) * v 1 ^ 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  rcases hvne with h0 | h1
  · by_cases h1' : v 1 = 0
    · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (v 0 - v 1), sq_pos_of_ne_zero h1']
  · nlinarith [sq_nonneg (v 0 - v 1), sq_pos_of_ne_zero h1]

private lemma zmod3_mode_mulVec_laplacian :
    let v : ZMod 3 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -1 else 0
    Matrix.periodicLaplacian 3 *ᵥ v = (3 : ℝ) • v := by
  intro v
  refine zmod3_ext ?_ ?_ ?_ <;>
    (simp only [Matrix.periodicLaplacian_mulVec, v, Pi.smul_apply, smul_eq_mul, zmod3_arith,
      ite_true, ite_false]; norm_num)

/-- Non-degenerate 1D Allen–Cahn witness on `ZMod 3` with `eps = 1/100`, `dx = 1/100`:
- non-constant periodic state `v = (1, -1, 0)` with `ac1DGradH eps dx 3 v ≠ 0`;
- exact closed-form FOM trajectory on `[0, 1]` satisfying strict energy decay and exact
  integral dissipation balance;
- orthonormal 2-mode basis `Phi`, exact *SP-G* trajectory with `reducedOperator Phi (-1) = -1`,
  and non-symmetric `2 × 2` negative-definite *GP-OpInf* operator `Dr` (`Drᵀ ≠ Dr`, `IsNegDef Dr`,
  `Dr ≠ reducedOperator Phi (-1)`) with exact *GP-OpInf* trajectory and strict Lyapunov decay. -/
theorem ac1D_intended_domain_witness_zmod_three :
    let eps : ℝ := 1 / 100
    let dx : ℝ := 1 / 100
    let v : ZMod 3 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -1 else 0
    let Phi : Matrix (ZMod 3) (Fin 2) ℝ := Matrix.of fun j k ↦
      if k = 0 then v j / Real.sqrt 2 else 1 / Real.sqrt 3
    let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -(1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0
    let uFOM : ℝ → ZMod 3 → ℝ := fun t ↦
      (Real.sqrt 2 / Real.sqrt (3 * Real.exp (4 * t) - 1)) • v
    let uSPG : ℝ → Fin 2 → ℝ := fun t ↦
      ![2 / Real.sqrt (3 * Real.exp (4 * t) - 1), 0]
    let uOpInf : ℝ → Fin 2 → ℝ := fun t ↦
      ![2 / Real.sqrt (3 * Real.exp (2 * t) - 1), 0]
    v 0 ≠ v 1 ∧
      ac1DGradH eps dx 3 v ≠ 0 ∧
      Matrix.IsQOrthonormal (1 : Matrix (ZMod 3) (ZMod 3) ℝ) Phi ∧
      Drᵀ ≠ Dr ∧
      IsNegDef Dr ∧
      Dr ≠ reducedOperator Phi (-1) ∧
      IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx 3) uFOM (Set.Icc 0 1) ∧
      ac1DH eps dx 3 (uFOM 1) < ac1DH eps dx 3 (uFOM 0) ∧
      ac1DH eps dx 3 (uFOM 1) - ac1DH eps dx 3 (uFOM 0) =
        -∫ t in (0 : ℝ)..1,
          Matrix.qNormSq (1 : Matrix (ZMod 3) (ZMod 3) ℝ) (ac1DGradH eps dx 3 (uFOM t)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
        (reducedGradH (ac1DGradH eps dx 3) Phi) uSPG (Set.Icc 0 1) ∧
      reducedH (ac1DH eps dx 3) Phi (uSPG 1) < reducedH (ac1DH eps dx 3) Phi (uSPG 0) ∧
      IsGPOpInfTrajectoryOn Dr (ac1DGradH eps dx 3) Phi uOpInf (Set.Icc 0 1) ∧
      reducedH (ac1DH eps dx 3) Phi (uOpInf 1) < reducedH (ac1DH eps dx 3) Phi (uOpInf 0) := by
  dsimp only
  let eps : ℝ := 1 / 100
  let dx : ℝ := 1 / 100
  let v : ZMod 3 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -1 else 0
  let Phi : Matrix (ZMod 3) (Fin 2) ℝ := Matrix.of fun j k ↦
    if k = 0 then v j / Real.sqrt 2 else 1 / Real.sqrt 3
  let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -(1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then -2 else 0
  let uFOM : ℝ → ZMod 3 → ℝ := fun t ↦
    (Real.sqrt 2 / Real.sqrt (3 * Real.exp (4 * t) - 1)) • v
  let uSPG : ℝ → Fin 2 → ℝ := fun t ↦ ![2 / Real.sqrt (3 * Real.exp (4 * t) - 1), 0]
  let uOpInf : ℝ → Fin 2 → ℝ := fun t ↦ ![2 / Real.sqrt (3 * Real.exp (2 * t) - 1), 0]
  have hv01 : v 0 ≠ v 1 := by simp [v]; norm_num
  have hgrad_smul : ∀ a : ℝ, ac1DGradH eps dx 3 (a • v) = (2 * a + a ^ 3) • v := fun a ↦ by
    have heps : eps ^ 2 / dx ^ 2 = 1 := by norm_num [eps, dx]
    have hL : ac1DMat eps dx 3 *ᵥ (a • v) = -(3 * a) • v := by
      rw [ac1DMat_def, heps, one_smul, Matrix.neg_mulVec, Matrix.mulVec_smul,
        zmod3_mode_mulVec_laplacian, smul_smul, neg_smul, mul_comm]
    have hcub : (fun j : ZMod 3 ↦ (a • v) j ^ 3) = (a ^ 3) • v :=
      zmod3_ext
        (by simp [v])
        (by simp [v]; ring)
        (by simp [v, zmod3_arith])
    rw [ac1DGradH_def, hL, hcub]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgrad_ne : ac1DGradH eps dx 3 v ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (hgrad_smul 1) 0
    rw [one_smul, h0] at h1
    simp [v] at h1
    norm_num at h1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod 3) (ZMod 3) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j
    revert i j
    refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [Matrix.mul_apply, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        Matrix.one_apply, v, zmod3_arith, ite_true, ite_false]
      norm_num; field_simp [hne2]; linarith [hsq2]
    · simp only [Matrix.mul_apply, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        Matrix.one_apply, v, zmod3_arith, ite_true, ite_false]
      norm_num; ring
    · simp only [Matrix.mul_apply, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        Matrix.one_apply, v, zmod3_arith, ite_true, ite_false]
      norm_num; ring
    · simp only [Matrix.mul_apply, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        Matrix.one_apply, v, zmod3_arith, ite_true, ite_false]
      norm_num; field_simp [hne3]; linarith [hsq3]
  have hDr_nonsym : Drᵀ ≠ Dr := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [Dr] at h01
  have hDr_neg : IsNegDef Dr := isNegDef_ac1D_opinf_mat
  have hDr_ne_spg : Dr ≠ reducedOperator Phi (-1) := fun h ↦ by
    rw [reducedOperator_neg_one_of_isQOrthonormal hPhi] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Dr] at h00
  have hPhi_v : Phiᵀ *ᵥ v = ![Real.sqrt 2, 0] := by
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [mulVec, dotProduct, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        v, zmod3_arith, ite_true, ite_false, Matrix.cons_val_zero]
      norm_num; field_simp [hne2]; linarith [hsq2]
    · simp only [mulVec, dotProduct, zmod3_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        v, zmod3_arith, ite_true, ite_false, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hPhi_mul : ∀ s : ℝ, Phi *ᵥ ![s, 0] = (s / Real.sqrt 2) • v := fun s ↦
    zmod3_ext
      (by simp [mulVec, dotProduct, Phi, v, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v, Fin.sum_univ_two, zmod3_arith])
  have hred_grad : ∀ s : ℝ,
      reducedGradH (ac1DGradH eps dx 3) Phi ![s, 0] = ![2 * s + s ^ 3 / 2, 0] := fun s ↦ by
    rw [reducedGradH_def, hPhi_mul, hgrad_smul, Matrix.mulVec_smul, hPhi_v]
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hne2]
      rw [hsq2]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero]
  have hg4 : ∀ t : ℝ, 0 ≤ t → 0 < 3 * Real.exp (4 * t) - 1 := fun t ht ↦ by
    linarith [Real.one_le_exp (show 0 ≤ 4 * t by linarith)]
  have hg2 : ∀ t : ℝ, 0 ≤ t → 0 < 3 * Real.exp (2 * t) - 1 := fun t ht ↦ by
    linarith [Real.one_le_exp (show 0 ≤ 2 * t by linarith)]
  have htrajFOM : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx 3) uFOM (Set.Icc 0 1) := by
    rw [isGradientFOMTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode hne2 (hg4 t ht.1)
    have hrhs : (-1 : Matrix (ZMod 3) (ZMod 3) ℝ) *ᵥ ac1DGradH eps dx 3 (uFOM t) =
        (-(4 / 2) * (Real.sqrt 2 / Real.sqrt (3 * Real.exp (4 * t) - 1)) -
          (4 * 1 / (2 * Real.sqrt 2 ^ 2)) *
            (Real.sqrt 2 / Real.sqrt (3 * Real.exp (4 * t) - 1)) ^ 3) • v := by
      dsimp only [uFOM]
      rw [hgrad_smul, Matrix.neg_mulVec, Matrix.one_mulVec, ← neg_smul, hsq2]
      congr 1; ring
    rw [hrhs]
    exact hda.smul_const v
  have hFOM_dec : ac1DH eps dx 3 (uFOM 1) < ac1DH eps dx 3 (uFOM 0) := by
    refine ac1D_H_lt_H_fom_of_exists_ne_zero eps dx 3 zero_lt_one htrajFOM
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    have hu0 : uFOM 0 = v := by
      simp [uFOM, Real.exp_zero, show (3 : ℝ) - 1 = 2 by norm_num]
    rwa [hu0]
  have hFOM_bal := ac1D_H_sub_H_eq_integral_fom eps dx 3 zero_le_one htrajFOM
  have htrajSPG : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac1DGradH eps dx 3) Phi) uSPG (Set.Icc 0 1) := by
    rw [isGradientFOMTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode (two_ne_zero (α := ℝ)) (hg4 t ht.1)
    rw [reducedOperator_neg_one_of_isQOrthonormal hPhi, hasDerivAt_pi, Fin.forall_fin_two]
    dsimp only [uSPG]
    rw [hred_grad, Matrix.neg_mulVec, Matrix.one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.neg_apply, neg_zero]
    exact ⟨hda.congr_deriv (by ring), hasDerivAt_const t (0 : ℝ)⟩
  have hSPG_dec : reducedH (ac1DH eps dx 3) Phi (uSPG 1) <
      reducedH (ac1DH eps dx 3) Phi (uSPG 0) := by
    refine ac1D_spg_H_lt_H_of_isQOrthonormal eps dx 3 hPhi zero_lt_one htrajSPG
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun h0 ↦ ?_⟩
    have hc := congrFun h0 0
    dsimp only [uSPG] at hc
    rw [hred_grad] at hc
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_zero, Real.exp_zero] at hc
    have hpos : 0 < 2 / Real.sqrt (3 * (1 : ℝ) - 1) := by positivity
    nlinarith [pow_pos hpos 3]
  have htrajOpInf : IsGPOpInfTrajectoryOn Dr (ac1DGradH eps dx 3) Phi uOpInf (Set.Icc 0 1) := by
    rw [isGPOpInfTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode (two_ne_zero (α := ℝ)) (hg2 t ht.1)
    rw [gpOpInfRhs_def, hasDerivAt_pi, Fin.forall_fin_two]
    dsimp only [uOpInf]
    rw [hred_grad]
    have h0 : (Dr *ᵥ ![2 * (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) +
        (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) ^ 3 / 2, 0]) 0 =
        -(2 / 2) * (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) -
          2 * 1 / (2 * 2 ^ 2) * (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) ^ 3 := by
      simp only [mulVec, dotProduct, Dr, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring
    have h1 : (Dr *ᵥ ![2 * (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) +
        (2 / Real.sqrt (3 * Real.exp (2 * t) - 1)) ^ 3 / 2, 0]) 1 = 0 := by
      simp only [mulVec, dotProduct, Dr, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    exact ⟨by rw [h0]; exact hda, by rw [h1]; exact hasDerivAt_const t (0 : ℝ)⟩
  have hOpInf_dec : reducedH (ac1DH eps dx 3) Phi (uOpInf 1) <
      reducedH (ac1DH eps dx 3) Phi (uOpInf 0) := by
    refine ac1D_gpOpInf_H_lt_H eps dx 3 hDr_neg Phi zero_lt_one htrajOpInf
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun h0 ↦ ?_⟩
    have hc := congrFun h0 0
    dsimp only [uOpInf] at hc
    rw [hred_grad] at hc
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_zero, Real.exp_zero] at hc
    have hpos : 0 < 2 / Real.sqrt (3 * (1 : ℝ) - 1) := by positivity
    nlinarith [pow_pos hpos 3]
  exact ⟨hv01, hgrad_ne, hPhi, hDr_nonsym, hDr_neg, hDr_ne_spg, htrajFOM, hFOM_dec, hFOM_bal,
    htrajSPG, hSPG_dec, htrajOpInf, hOpInf_dec⟩

end Witnesses

end Papers.arxiv_2401_12138
