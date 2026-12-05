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

public import Papers.arxiv_2401_12138.AllenCahn2DModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.3.2 Two-Dimensional Allen--Cahn Intended-Domain Witness

Concrete non-degenerate intended-domain witness on `ZMod 3 × ZMod 3` for the 2D Allen--Cahn
full-order model, intrusive *SP-G* ROM, and non-symmetric negative-definite *GP-OpInf* ROM in
Section 5.3.2 (lines 1671--1763) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu
Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with
Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Concrete intended-domain witness (`n = 3`)**:
  `Papers.«arxiv-2401.12138».ac2D_intended_domain_witness_zmod_three`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.3.2 (lines 1671--1763,
  `arXiv:2401.12138`): non-vacuity witness for the 2D Kronecker-sum Laplacian, discrete Lyapunov
  gradient, twin-disk initial condition, and strict FOM/*SP-G*/*GP-OpInf* dissipation laws.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Concrete Intended-Domain Witness (`n = 3`) -/

section Witnesses

private lemma reducedOperator_neg_one_of_isQOrthonormal_witness {m r : Type*} [Fintype m]
    [DecidableEq m] [DecidableEq r] {Phi : Matrix m r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Phi) :
    reducedOperator Phi (-1 : Matrix m m ℝ) = (-1 : Matrix r r ℝ) := by
  rw [reducedOperator_def, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  have h1 : Phiᵀ * (1 : Matrix m m ℝ) * Phi = 1 :=
    (Matrix.isQOrthonormal_def (1 : Matrix m m ℝ) Phi).mp hPhi
  rw [Matrix.mul_one] at h1
  rw [h1]

private lemma hasDerivAt_bernoulli_mode_2d {c a k b t : ℝ} (hc : c ≠ 0)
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

private lemma zmod3_2d_sum (f : ZMod 3 × ZMod 3 → ℝ) :
    ∑ p : ZMod 3 × ZMod 3, f p =
      (f (0, 0) + f (0, 1) + f (0, 2)) +
        (f (1, 0) + f (1, 1) + f (1, 2)) +
        (f (2, 0) + f (2, 1) + f (2, 2)) := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3, f (i, j)) = _
  simp only [Fin.sum_univ_three]
  rfl

private lemma zmod3_arith_2d :
    ((1 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 0) ∧ ((2 : ZMod 3) ≠ 1) ∧
      ((0 : ZMod 3) + 1 = 1) ∧ ((1 : ZMod 3) + 1 = 2) ∧ ((2 : ZMod 3) + 1 = 0) ∧
      ((0 : ZMod 3) - 1 = 2) ∧ ((1 : ZMod 3) - 1 = 0) ∧ ((2 : ZMod 3) - 1 = 1) := by
  decide

private lemma zmod3_2d_ext {f g : ZMod 3 × ZMod 3 → ℝ}
    (h00 : f (0, 0) = g (0, 0)) (h01 : f (0, 1) = g (0, 1)) (h02 : f (0, 2) = g (0, 2))
    (h10 : f (1, 0) = g (1, 0)) (h11 : f (1, 1) = g (1, 1)) (h12 : f (1, 2) = g (1, 2))
    (h20 : f (2, 0) = g (2, 0)) (h21 : f (2, 1) = g (2, 1)) (h22 : f (2, 2) = g (2, 2)) :
    f = g := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

private lemma isNegDef_ac2D_opinf_mat :
    IsNegDef (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -(1 / 5 : ℝ) else if i = 0 ∧ j = 1 then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 1 then -2 else 0) := by
  rw [isNegDef_iff]
  intro v hv
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
  have hquad : v ⬝ᵥ (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -(1 / 5 : ℝ) else if i = 0 ∧ j = 1 then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 1 then -2 else 0) *ᵥ v =
      -((1 / 5 : ℝ) * (v 0 - (5 / 4 : ℝ) * v 1) ^ 2 + (27 / 16 : ℝ) * v 1 ^ 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  rcases hvne with h0 | h1
  · by_cases h1' : v 1 = 0
    · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (v 0 - (5 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1']
  · nlinarith [sq_nonneg (v 0 - (5 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1]

private lemma zmod3_2d_mode_mulVec_laplacian :
    let v₂ : ZMod 3 × ZMod 3 → ℝ := fun p ↦
      (if p.1 = 0 then (1 : ℝ) else if p.1 = 1 then -1 else 0) *
        (if p.2 = 0 then 1 else if p.2 = 1 then -1 else 0)
    Matrix.periodicLaplacian2D 3 *ᵥ v₂ = (6 : ℝ) • v₂ := by
  intro v₂
  refine zmod3_2d_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.periodicLaplacian2D_mulVec, v₂, Pi.smul_apply, smul_eq_mul,
      zmod3_arith_2d, ite_true, ite_false]; norm_num)

/-- Non-degenerate 2D Allen--Cahn witness on `ZMod 3 × ZMod 3` with `eps = 1/100`,
`dx = dy = 1/100`:
- agreement `ac2DLaplacian dx dy 3 = -(1 / dx^2) • Matrix.periodicLaplacian2D 3`;
- non-constant spatial mode `v₂` with exact `HasFDerivAt` and `ac2DGradH eps dx dy 3 v₂ ≠ 0`;
- phase-field initial condition bound `ac2DInitialU (1/5) (1/50) 0 0 (17/100) ∈ Set.Ioo (-1) 1`;
- orthonormal 2-mode basis `Phi`, exact FOM and *SP-G* trajectories, and non-symmetric `2 × 2`
  negative-definite *GP-OpInf* operator `Dr` with strict Lyapunov decay. -/
theorem ac2D_intended_domain_witness_zmod_three :
    let eps : ℝ := 1 / 100
    let dx : ℝ := 1 / 100
    let dy : ℝ := 1 / 100
    let v₂ : ZMod 3 × ZMod 3 → ℝ := fun p ↦
      (if p.1 = 0 then (1 : ℝ) else if p.1 = 1 then -1 else 0) *
        (if p.2 = 0 then 1 else if p.2 = 1 then -1 else 0)
    let Phi : Matrix (ZMod 3 × ZMod 3) (Fin 2) ℝ := Matrix.of fun p k ↦
      if k = 0 then v₂ p / 2 else 1 / 3
    let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -(1 / 5 : ℝ) else if i = 0 ∧ j = 1 then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 1 then -2 else 0
    let uFOM : ℝ → ZMod 3 × ZMod 3 → ℝ := fun t ↦
      (Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1)) • v₂
    let uSPG : ℝ → Fin 2 → ℝ := fun t ↦
      ![2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1), 0]
    let uOpInf : ℝ → Fin 2 → ℝ := fun t ↦
      ![2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1), 0]
    ac2DLaplacian dx dy 3 = -(1 / dx ^ 2) • Matrix.periodicLaplacian2D 3 ∧
      HasFDerivAt (ac2DH eps dx dy 3) (Dynamics.dotProductCLM (ac2DGradH eps dx dy 3 v₂)) v₂ ∧
      ac2DGradH eps dx dy 3 v₂ ≠ 0 ∧
      ac2DInitialU (1 / 5) (1 / 50) 0 0 (17 / 100) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Matrix.IsQOrthonormal (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) Phi ∧
      Drᵀ ≠ Dr ∧
      IsNegDef Dr ∧
      Dr ≠ reducedOperator Phi (-1) ∧
      IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy 3) uFOM (Set.Icc 0 1) ∧
      ac2DH eps dx dy 3 (uFOM 1) < ac2DH eps dx dy 3 (uFOM 0) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
        (reducedGradH (ac2DGradH eps dx dy 3) Phi) uSPG (Set.Icc 0 1) ∧
      reducedH (ac2DH eps dx dy 3) Phi (uSPG 1) < reducedH (ac2DH eps dx dy 3) Phi (uSPG 0) ∧
      IsGPOpInfTrajectoryOn Dr (ac2DGradH eps dx dy 3) Phi uOpInf (Set.Icc 0 1) ∧
      reducedH (ac2DH eps dx dy 3) Phi (uOpInf 1) <
        reducedH (ac2DH eps dx dy 3) Phi (uOpInf 0) := by
  dsimp only
  let eps : ℝ := 1 / 100
  let dx : ℝ := 1 / 100
  let dy : ℝ := 1 / 100
  let v₂ : ZMod 3 × ZMod 3 → ℝ := fun p ↦
    (if p.1 = 0 then (1 : ℝ) else if p.1 = 1 then -1 else 0) *
      (if p.2 = 0 then 1 else if p.2 = 1 then -1 else 0)
  let Phi : Matrix (ZMod 3 × ZMod 3) (Fin 2) ℝ := Matrix.of fun p k ↦
    if k = 0 then v₂ p / 2 else 1 / 3
  let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -(1 / 5 : ℝ) else if i = 0 ∧ j = 1 then (1 / 2 : ℝ)
    else if i = 1 ∧ j = 1 then -2 else 0
  let uFOM : ℝ → ZMod 3 × ZMod 3 → ℝ := fun t ↦
    (Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1)) • v₂
  let uSPG : ℝ → Fin 2 → ℝ := fun t ↦
    ![2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1), 0]
  let uOpInf : ℝ → Fin 2 → ℝ := fun t ↦
    ![2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1), 0]
  have hlap := ac2DLaplacian_eq_neg_smul_periodicLaplacian2D dx 3
  have hfderiv := hasFDerivAt_ac2DH eps dx dy 3 v₂
  have hgrad_smul : ∀ a : ℝ, ac2DGradH eps dx dy 3 (a • v₂) = (5 * a + a ^ 3) • v₂ := fun a ↦ by
    have hL : eps ^ 2 • (ac2DLaplacian dx dy 3 *ᵥ (a • v₂)) = -(6 * a) • v₂ := by
      rw [show dy = dx from rfl, hlap, Matrix.mulVec_smul, Matrix.smul_mulVec,
        zmod3_2d_mode_mulVec_laplacian, smul_smul, smul_smul, smul_smul]
      congr 1; dsimp only [eps, dx]; ring
    have hcub : (fun p : ZMod 3 × ZMod 3 ↦ (a • v₂) p ^ 3) = (a ^ 3) • v₂ :=
      zmod3_2d_ext
        (by simp [v₂]) (by simp [v₂]; ring)
        (by simp [v₂, zmod3_arith_2d]) (by simp [v₂]; ring)
        (by simp [v₂]) (by simp [v₂, zmod3_arith_2d])
        (by simp [v₂, zmod3_arith_2d]) (by simp [v₂, zmod3_arith_2d])
        (by simp [v₂, zmod3_arith_2d])
    rw [ac2DGradH_def, hL, hcub]
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgrad_ne : ac2DGradH eps dx dy 3 v₂ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (hgrad_smul 1) (0, 0)
    rw [one_smul, h0] at h1
    simp [v₂] at h1
    norm_num at h1
  have hinit_mem : ac2DInitialU (1 / 5) (1 / 50) 0 0 (17 / 100) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨neg_one_lt_ac2DInitialU _ _ _ _ _, ac2DInitialU_lt_one _ _ _ _ _⟩
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j
    revert i j
    refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      (simp only [Matrix.mul_apply, zmod3_2d_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        Matrix.one_apply, v₂, zmod3_arith_2d, ite_true, ite_false]; norm_num)
  have hDr_nonsym : Drᵀ ≠ Dr := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [Dr] at h01
  have hDr_neg : IsNegDef Dr := isNegDef_ac2D_opinf_mat
  have hDr_ne_spg : Dr ≠ reducedOperator Phi (-1) := fun h ↦ by
    rw [reducedOperator_neg_one_of_isQOrthonormal_witness hPhi] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Dr] at h00
  have hPhi_v : Phiᵀ *ᵥ v₂ = ![2, 0] := by
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      (simp only [mulVec, dotProduct, zmod3_2d_sum, Matrix.transpose_apply, Phi, Matrix.of_apply,
        v₂, zmod3_arith_2d, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; norm_num)
  have hPhi_mul : ∀ s : ℝ, Phi *ᵥ ![s, 0] = (s / 2) • v₂ := fun s ↦
    zmod3_2d_ext
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two, zmod3_arith_2d])
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two]; ring)
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two, zmod3_arith_2d])
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two, zmod3_arith_2d])
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two, zmod3_arith_2d])
      (by simp [mulVec, dotProduct, Phi, v₂, Fin.sum_univ_two, zmod3_arith_2d])
  have hred_grad : ∀ s : ℝ,
      reducedGradH (ac2DGradH eps dx dy 3) Phi ![s, 0] = ![5 * s + s ^ 3 / 4, 0] := fun s ↦ by
    rw [reducedGradH_def, hPhi_mul, hgrad_smul, Matrix.mulVec_smul, hPhi_v]
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero]
  have hg10 : ∀ t : ℝ, 0 ≤ t → 0 < 6 * Real.exp (10 * t) - 1 := fun t ht ↦ by
    linarith [Real.one_le_exp (show 0 ≤ 10 * t by linarith)]
  have hg2 : ∀ t : ℝ, 0 ≤ t → 0 < 6 * Real.exp (2 * t) - 1 := fun t ht ↦ by
    linarith [Real.one_le_exp (show 0 ≤ 2 * t by linarith)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hne25 : 2 * Real.sqrt 5 ≠ 0 := mul_ne_zero two_ne_zero hne5
  have htrajFOM : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy 3) uFOM (Set.Icc 0 1) := by
    rw [isGradientFOMTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode_2d hne5 (hg10 t ht.1)
    have hrhs : (-1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) *ᵥ
        ac2DGradH eps dx dy 3 (uFOM t) =
        (-(10 / 2) * (Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1)) -
          (10 * 1 / (2 * Real.sqrt 5 ^ 2)) *
            (Real.sqrt 5 / Real.sqrt (6 * Real.exp (10 * t) - 1)) ^ 3) • v₂ := by
      dsimp only [uFOM]
      rw [hgrad_smul, Matrix.neg_mulVec, Matrix.one_mulVec, ← neg_smul, hsq5]
      congr 1; ring
    rw [hrhs]
    exact hda.smul_const v₂
  have hFOM_dec : ac2DH eps dx dy 3 (uFOM 1) < ac2DH eps dx dy 3 (uFOM 0) := by
    refine ac2D_H_lt_H_fom_of_exists_ne_zero eps dx dy 3 zero_lt_one htrajFOM
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    have hu0 : uFOM 0 = v₂ := by
      simp [uFOM, Real.exp_zero, show (6 : ℝ) - 1 = 5 by norm_num]
    rwa [hu0]
  have htrajSPG : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac2DGradH eps dx dy 3) Phi) uSPG (Set.Icc 0 1) := by
    rw [isGradientFOMTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode_2d hne25 (hg10 t ht.1)
    rw [reducedOperator_neg_one_of_isQOrthonormal_witness hPhi, hasDerivAt_pi, Fin.forall_fin_two]
    dsimp only [uSPG]
    rw [hred_grad, Matrix.neg_mulVec, Matrix.one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.neg_apply, neg_zero]
    exact ⟨hda.congr_deriv (by rw [mul_pow, hsq5]; ring), hasDerivAt_const t (0 : ℝ)⟩
  have hSPG_dec : reducedH (ac2DH eps dx dy 3) Phi (uSPG 1) <
      reducedH (ac2DH eps dx dy 3) Phi (uSPG 0) := by
    refine ac2D_spg_H_lt_H_of_isQOrthonormal eps dx dy 3 hPhi zero_lt_one htrajSPG
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun h0 ↦ ?_⟩
    have hc := congrFun h0 0
    dsimp only [uSPG] at hc
    rw [hred_grad] at hc
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_zero, Real.exp_zero] at hc
    have hpos : 0 < 2 * Real.sqrt 5 / Real.sqrt (6 * (1 : ℝ) - 1) := by positivity
    nlinarith [pow_pos hpos 3]
  have htrajOpInf : IsGPOpInfTrajectoryOn Dr (ac2DGradH eps dx dy 3) Phi uOpInf (Set.Icc 0 1) := by
    rw [isGPOpInfTrajectoryOn_iff]
    intro t ht
    have hda := hasDerivAt_bernoulli_mode_2d hne25 (hg2 t ht.1)
    rw [gpOpInfRhs_def, hasDerivAt_pi, Fin.forall_fin_two]
    dsimp only [uOpInf]
    rw [hred_grad]
    have h0 : (Dr *ᵥ ![5 * (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) +
        (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) ^ 3 / 4, 0]) 0 =
        -(2 / 2) * (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) -
          2 * 1 / (2 * (2 * Real.sqrt 5) ^ 2) *
            (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) ^ 3 := by
      simp only [mulVec, dotProduct, Dr, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_pow, hsq5]; norm_num; ring
    have h1 : (Dr *ᵥ ![5 * (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) +
        (2 * Real.sqrt 5 / Real.sqrt (6 * Real.exp (2 * t) - 1)) ^ 3 / 4, 0]) 1 = 0 := by
      simp only [mulVec, dotProduct, Dr, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    exact ⟨by rw [h0]; exact hda, by rw [h1]; exact hasDerivAt_const t (0 : ℝ)⟩
  have hOpInf_dec : reducedH (ac2DH eps dx dy 3) Phi (uOpInf 1) <
      reducedH (ac2DH eps dx dy 3) Phi (uOpInf 0) := by
    refine ac2D_gpOpInf_H_lt_H eps dx dy 3 hDr_neg Phi zero_lt_one htrajOpInf
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun h0 ↦ ?_⟩
    have hc := congrFun h0 0
    dsimp only [uOpInf] at hc
    rw [hred_grad] at hc
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_zero, Real.exp_zero] at hc
    have hpos : 0 < 2 * Real.sqrt 5 / Real.sqrt (6 * (1 : ℝ) - 1) := by positivity
    nlinarith [pow_pos hpos 3]
  exact ⟨hlap, hfderiv, hgrad_ne, hinit_mem, hPhi, hDr_nonsym, hDr_neg, hDr_ne_spg, htrajFOM,
    hFOM_dec, htrajSPG, hSPG_dec, htrajOpInf, hOpInf_dec⟩

end Witnesses

end Papers.arxiv_2401_12138
