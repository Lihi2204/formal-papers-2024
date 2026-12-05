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

public import Papers.arxiv_2401_12138.KdVModels

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5.2.2 KdV Trajectory Witness and Discrete Energy Counterexample

Intended-domain conservative trajectory witness on `ZMod 4` and discrete energy consistency
counterexample on `ZMod 3` for Section 5.2.2 (`\label{sec: kdv}`, lines 1299–1425) of Yuwei Geng,
Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference:
Data-Driven Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Non-degenerate conservative trajectory witness (`ZMod 4`)**:
  `Papers.«arxiv-2401.12138».kdv_fom_spg_gpOpInf_witness_zmod_four`.
- **Literal L1312 discrete Hamiltonian erratum counterexample (`ZMod 3`)**:
  `Papers.«arxiv-2401.12138».kdv_literal_H_gradient_mismatch_zmod_three`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.2.2 (`\label{sec: kdv}`,
  L1299–1425), strictly before `\end{document}`:
  - L1312–1318 (`\eqref{eq: kdv_fom1}`): conservative FOM and *SP-G* ROM trajectory witness
    `kdv_fom_spg_gpOpInf_witness_zmod_four` and discrete energy consistency counterexample
    `kdv_literal_H_gradient_mismatch_zmod_three`.

## Formalization notes

- **Missing `1 / \Delta x^2` factor in discrete KdV Hamiltonian (`manuscript_R1.tex`, L1312)**:
  On `ZMod 3` with $\alpha = -6, \nu = -1, \Delta x = 1/100$,
  `Papers.«arxiv-2401.12138».kdv_literal_H_gradient_mismatch_zmod_three` exhibits
  `u₀ = ![1, 2, 0]` where `\eqref{eq: kdv_fom1}` drives a nonzero time derivative
  (`8999100 ≠ 0`) of `Papers.«arxiv-2401.12138».kdvHLiteral` and prevents conservation along
  any trajectory starting at `u₀`, whereas `Papers.«arxiv-2401.12138».kdvH` has exact gradient
  `Papers.«arxiv-2401.12138».kdvGradH` and `0` time derivative.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Non-Degenerate KdV Witness and Discrete Energy Consistency Counterexample -/

section Witnesses

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-(c * Real.sin (c * t))) t := by
  rw [show -(c * Real.sin (c * t)) = -Real.sin (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_cos (c * t)).comp t hlin

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (c * τ)) (c * Real.cos (c * t)) t := by
  rw [show c * Real.cos (c * t) = Real.cos (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_sin (c * t)).comp t hlin

private def zmod3Vec (a b c : ℝ) : ZMod 3 → ℝ :=
  fun i ↦ match i.val with | 0 => a | 1 => b | _ => c

private def zmod4Vec (a b c d : ℝ) : ZMod 4 → ℝ :=
  fun i ↦ match i.val with | 0 => a | 1 => b | 2 => c | _ => d

private lemma zmod3_ext {f g : ZMod 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma zmod4_ext {f g : ZMod 4 → ℝ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma sum_zmod3 (f : ZMod 3 → ℝ) : ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma sum_zmod4 (f : ZMod 4 → ℝ) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private lemma zmod3_periodicLaplacianNeg (a b c : ℝ) :
    periodicLaplacianNeg 3 *ᵥ zmod3Vec a b c =
      zmod3Vec (b - 2 * a + c) (c - 2 * b + a) (a - 2 * c + b) := by
  apply zmod3_ext <;> rw [periodicLaplacianNeg_mulVec]
  · rw [show (0 : ZMod 3) + 1 = 1 from by decide, show (0 : ZMod 3) - 1 = 2 from by decide]; rfl
  · rw [show (1 : ZMod 3) + 1 = 2 from by decide, show (1 : ZMod 3) - 1 = 0 from by decide]; rfl
  · rw [show (2 : ZMod 3) + 1 = 0 from by decide, show (2 : ZMod 3) - 1 = 1 from by decide]; rfl

private lemma zmod3_periodicSkewDiff (a b c : ℝ) :
    periodicSkewDiff 3 *ᵥ zmod3Vec a b c = zmod3Vec (b - c) (c - a) (a - b) := by
  apply zmod3_ext <;> rw [periodicSkewDiff_mulVec]
  · rw [show (0 : ZMod 3) + 1 = 1 from by decide, show (0 : ZMod 3) - 1 = 2 from by decide]; rfl
  · rw [show (1 : ZMod 3) + 1 = 2 from by decide, show (1 : ZMod 3) - 1 = 0 from by decide]; rfl
  · rw [show (2 : ZMod 3) + 1 = 0 from by decide, show (2 : ZMod 3) - 1 = 1 from by decide]; rfl

private lemma zmod4_periodicLaplacianNeg (a b c d : ℝ) :
    periodicLaplacianNeg 4 *ᵥ zmod4Vec a b c d =
      zmod4Vec (b - 2 * a + d) (c - 2 * b + a) (d - 2 * c + b) (a - 2 * d + c) := by
  apply zmod4_ext <;> rw [periodicLaplacianNeg_mulVec]
  · rw [show (0 : ZMod 4) + 1 = 1 from by decide, show (0 : ZMod 4) - 1 = 3 from by decide]; rfl
  · rw [show (1 : ZMod 4) + 1 = 2 from by decide, show (1 : ZMod 4) - 1 = 0 from by decide]; rfl
  · rw [show (2 : ZMod 4) + 1 = 3 from by decide, show (2 : ZMod 4) - 1 = 1 from by decide]; rfl
  · rw [show (3 : ZMod 4) + 1 = 0 from by decide, show (3 : ZMod 4) - 1 = 2 from by decide]; rfl

private lemma zmod4_periodicSkewDiff (a b c d : ℝ) :
    periodicSkewDiff 4 *ᵥ zmod4Vec a b c d = zmod4Vec (b - d) (c - a) (d - b) (a - c) := by
  apply zmod4_ext <;> rw [periodicSkewDiff_mulVec]
  · rw [show (0 : ZMod 4) + 1 = 1 from by decide, show (0 : ZMod 4) - 1 = 3 from by decide]; rfl
  · rw [show (1 : ZMod 4) + 1 = 2 from by decide, show (1 : ZMod 4) - 1 = 0 from by decide]; rfl
  · rw [show (2 : ZMod 4) + 1 = 3 from by decide, show (2 : ZMod 4) - 1 = 1 from by decide]; rfl
  · rw [show (3 : ZMod 4) + 1 = 0 from by decide, show (3 : ZMod 4) - 1 = 2 from by decide]; rfl

private lemma zmod4Vec_smul (s a b c d : ℝ) :
    s • zmod4Vec a b c d = zmod4Vec (s * a) (s * b) (s * c) (s * d) := by
  apply zmod4_ext <;> rfl

private lemma zmod3Vec_smul (s a b c : ℝ) :
    s • zmod3Vec a b c = zmod3Vec (s * a) (s * b) (s * c) := by
  apply zmod3_ext <;> rfl

private lemma zmod4_eq_0123 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod3Vec_eval (a b c : ℝ) :
    zmod3Vec a b c 0 = a ∧ zmod3Vec a b c 1 = b ∧ zmod3Vec a b c 2 = c := by
  exact ⟨rfl, rfl, rfl⟩

private lemma zmod4Vec_eval (a b c d : ℝ) :
    zmod4Vec a b c d 0 = a ∧ zmod4Vec a b c d 1 = b ∧
      zmod4Vec a b c d 2 = c ∧ zmod4Vec a b c d 3 = d := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Non-degenerate `ZMod 4` witness for the semi-discrete KdV equation with parameters
`α = -6, ν = -1, Δx = 1/100`, exhibiting an explicit non-constant oscillating FOM
trajectory and a rank-2 orthonormal *SP-G* ROM trajectory conserving `kdvH` and `kdvScaledH`. -/
theorem kdv_fom_spg_gpOpInf_witness_zmod_four :
    let alpha : ℝ := -6
    let nu : ℝ := -1
    let dx : ℝ := 1 / 100
    let omega : ℝ := 2 * nu / dx ^ 3
    let col0 : ZMod 4 → ℝ := fun i ↦
      if i = 0 then 1 / Real.sqrt 2 else if i = 2 then -(1 / Real.sqrt 2) else 0
    let col1 : ZMod 4 → ℝ := fun i ↦
      if i = 1 then 1 / Real.sqrt 2 else if i = 3 then -(1 / Real.sqrt 2) else 0
    let Phi : Matrix (ZMod 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then col0 i else col1 i
    let u : ℝ → ZMod 4 → ℝ := fun t i ↦
      if i = 0 then Real.cos (omega * t)
      else if i = 1 then Real.sin (omega * t)
      else if i = 2 then -Real.cos (omega * t)
      else -Real.sin (omega * t)
    let ur : ℝ → Fin 2 → ℝ :=
      fun t ↦ ![Real.sqrt 2 * Real.cos (omega * t), Real.sqrt 2 * Real.sin (omega * t)]
    Matrix.IsQOrthonormal (1 : Matrix (ZMod 4) (ZMod 4) ℝ) Phi ∧
      IsGradientFOMTrajectoryOn (kdvA dx 4) (kdvGradH alpha nu dx 4) u Set.univ ∧
      (∀ t : ℝ, kdvH alpha nu dx 4 (u t) = kdvH alpha nu dx 4 (u 0)) ∧
      (∀ t : ℝ, kdvScaledH alpha nu dx 4 (u t) = kdvScaledH alpha nu dx 4 (u 0)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi (kdvA dx 4))
        (reducedGradH (kdvGradH alpha nu dx 4) Phi) ur Set.univ ∧
      (∀ t : ℝ, reducedH (kdvH alpha nu dx 4) Phi (ur t) =
        reducedH (kdvH alpha nu dx 4) Phi (ur 0)) := by
  dsimp only
  let alpha : ℝ := -6
  let nu : ℝ := -1
  let dx : ℝ := 1 / 100
  let omega : ℝ := 2 * nu / dx ^ 3
  let col0 : ZMod 4 → ℝ := fun i ↦
    if i = 0 then 1 / Real.sqrt 2 else if i = 2 then -(1 / Real.sqrt 2) else 0
  let col1 : ZMod 4 → ℝ := fun i ↦
    if i = 1 then 1 / Real.sqrt 2 else if i = 3 then -(1 / Real.sqrt 2) else 0
  let Phi : Matrix (ZMod 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then col0 i else col1 i
  let u : ℝ → ZMod 4 → ℝ := fun t i ↦
    if i = 0 then Real.cos (omega * t)
    else if i = 1 then Real.sin (omega * t)
    else if i = 2 then -Real.cos (omega * t)
    else -Real.sin (omega * t)
  let ur : ℝ → Fin 2 → ℝ :=
    fun t ↦ ![Real.sqrt 2 * Real.cos (omega * t), Real.sqrt 2 * Real.sin (omega * t)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hhalf : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    field_simp [hne2]; linarith [hsq2]
  have hcol0 : col0 = zmod4Vec (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) 0 := by
    apply zmod4_ext
    · simp [col0, zmod4Vec]
    · simp only [col0, zmod4Vec_eval, show (1 : ZMod 4) ≠ 0 from by decide,
        show (1 : ZMod 4) ≠ 2 from by decide, ite_false]
    · simp only [col0, zmod4Vec_eval, show (2 : ZMod 4) ≠ 0 from by decide, ite_false, ite_true]
    · simp only [col0, zmod4Vec_eval, show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 2 from by decide, ite_false]
  have hcol1 : col1 = zmod4Vec 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) := by
    apply zmod4_ext
    · simp only [col1, zmod4Vec_eval, show (0 : ZMod 4) ≠ 1 from by decide,
        show (0 : ZMod 4) ≠ 3 from by decide, ite_false]
    · simp only [col1, zmod4Vec_eval, ite_true]
    · simp only [col1, zmod4Vec_eval, show (2 : ZMod 4) ≠ 1 from by decide,
        show (2 : ZMod 4) ≠ 3 from by decide, ite_false]
    · simp only [col1, zmod4Vec_eval, show (3 : ZMod 4) ≠ 1 from by decide, ite_false, ite_true]
  have hu_eq : ∀ t : ℝ, u t =
      zmod4Vec (Real.cos (omega * t)) (Real.sin (omega * t))
        (-Real.cos (omega * t)) (-Real.sin (omega * t)) := fun t ↦ by
    apply zmod4_ext
    · simp [u, zmod4Vec]
    · simp only [u, zmod4Vec_eval, show (1 : ZMod 4) ≠ 0 from by decide, ite_false, ite_true]
    · simp only [u, zmod4Vec_eval, show (2 : ZMod 4) ≠ 0 from by decide,
        show (2 : ZMod 4) ≠ 1 from by decide, ite_false, ite_true]
    · simp only [u, zmod4Vec_eval, show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide, ite_false]
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod 4) (ZMod 4) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, Phi, Matrix.of_apply, hcol0, hcol1]
    rw [sum_zmod4]
    fin_cases i <;> fin_cases j <;>
      simp only [zmod4Vec_eval]
    · norm_num [hhalf]
    · norm_num
    · norm_num
    · norm_num [hhalf]
  have hBu : ∀ t : ℝ, kdvB dx 4 *ᵥ u t =
      zmod4Vec (-(2 / dx ^ 2) * Real.cos (omega * t)) (-(2 / dx ^ 2) * Real.sin (omega * t))
        ((2 / dx ^ 2) * Real.cos (omega * t)) ((2 / dx ^ 2) * Real.sin (omega * t)) := fun t ↦ by
    rw [hu_eq t, kdvB_def, smul_mulVec, zmod4_periodicLaplacianNeg, zmod4Vec_smul]
    congr 1 <;> ring
  have hgradU : ∀ t : ℝ, kdvGradH alpha nu dx 4 (u t) =
      zmod4Vec ((alpha / 2) * Real.cos (omega * t) ^ 2 - nu * (2 / dx ^ 2) * Real.cos (omega * t))
        ((alpha / 2) * Real.sin (omega * t) ^ 2 - nu * (2 / dx ^ 2) * Real.sin (omega * t))
        ((alpha / 2) * Real.cos (omega * t) ^ 2 + nu * (2 / dx ^ 2) * Real.cos (omega * t))
        ((alpha / 2) * Real.sin (omega * t) ^ 2 + nu * (2 / dx ^ 2) * Real.sin (omega * t)) :=
    fun t ↦ by
      apply zmod4_ext <;> rw [kdvGradH_apply, hBu t, hu_eq t] <;>
        simp only [zmod4Vec_eval] <;> ring
  have htrajU : IsGradientFOMTrajectoryOn (kdvA dx 4) (kdvGradH alpha nu dx 4) u Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    rw [hgradU t, kdvA_def, smul_mulVec, zmod4_periodicSkewDiff, zmod4Vec_smul, hasDerivAt_pi]
    intro i
    rcases zmod4_eq_0123 i with rfl | rfl | rfl | rfl
    · rw [show zmod4Vec _ _ _ _ 0 = -(omega * Real.sin (omega * t)) by
        change (1 / (2 * dx)) * _ = _; simp [omega, dx, nu]; ring]
      simpa [u] using hasDerivAt_cos_mul omega t
    · rw [show zmod4Vec _ _ _ _ 1 = omega * Real.cos (omega * t) by
        change (1 / (2 * dx)) * _ = _; simp [omega, dx, nu]; ring]
      have hu1 : (fun τ ↦ u τ 1) = fun τ ↦ Real.sin (omega * τ) := by
        ext τ; rw [hu_eq τ]; rfl
      rw [hu1]; exact hasDerivAt_sin_mul omega t
    · rw [show zmod4Vec _ _ _ _ 2 = omega * Real.sin (omega * t) by
        change (1 / (2 * dx)) * _ = _; simp [omega, dx, nu]; ring]
      have hu2 : (fun τ ↦ u τ 2) = fun τ ↦ -Real.cos (omega * τ) := by
        ext τ; rw [hu_eq τ]; rfl
      rw [hu2]
      exact (hasDerivAt_cos_mul omega t).neg.congr_deriv (by ring)
    · rw [show zmod4Vec _ _ _ _ 3 = -(omega * Real.cos (omega * t)) by
        change (1 / (2 * dx)) * _ = _; simp [omega, dx, nu]; ring]
      have hu3 : (fun τ ↦ u τ 3) = fun τ ↦ -Real.sin (omega * τ) := by
        ext τ; rw [hu_eq τ]; rfl
      rw [hu3]; exact (hasDerivAt_sin_mul omega t).neg
  have hconsU : ∀ t : ℝ, kdvH alpha nu dx 4 (u t) = kdvH alpha nu dx 4 (u 0) :=
    fun t ↦ kdv_fom_conserves_H alpha nu dx 4 (htrajU.mono (Set.subset_univ _))
  have hconsScaledU : ∀ t : ℝ, kdvScaledH alpha nu dx 4 (u t) = kdvScaledH alpha nu dx 4 (u 0) :=
    fun t ↦ kdv_fom_conserves_scaledH alpha nu dx 4 (htrajU.mono (Set.subset_univ _))
  have hPhi_vec : ∀ a b : ℝ, Phi *ᵥ ![a, b] = zmod4Vec (a / Real.sqrt 2) (b / Real.sqrt 2)
      (-(a / Real.sqrt 2)) (-(b / Real.sqrt 2)) := fun a b ↦ by
    apply zmod4_ext <;>
      simp only [mulVec, dotProduct, Phi, Matrix.of_apply, hcol0, hcol1, Fin.sum_univ_two,
        Fin.isValue, zmod4Vec_eval, ite_true, ite_false, show (1 : Fin 2) ≠ 0 from by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hPhi_adj : ∀ a b c d : ℝ, Phiᵀ *ᵥ zmod4Vec a b c d =
      ![(a - c) / Real.sqrt 2, (b - d) / Real.sqrt 2] := fun a b c d ↦ by
    ext j
    simp only [mulVec, dotProduct, transpose_apply, Phi, Matrix.of_apply, hcol0, hcol1]
    rw [sum_zmod4]
    fin_cases j <;> simp only [zmod4Vec_eval]
    · change (1 / Real.sqrt 2) * a + 0 * b + (-(1 / Real.sqrt 2)) * c + 0 * d =
        (a - c) / Real.sqrt 2
      ring
    · change 0 * a + (1 / Real.sqrt 2) * b + 0 * c + (-(1 / Real.sqrt 2)) * d =
        (b - d) / Real.sqrt 2
      ring
  have hPhi_ur : ∀ t : ℝ, Phi *ᵥ ur t = u t := fun t ↦ by
    rw [show ur t = ![Real.sqrt 2 * Real.cos (omega * t), Real.sqrt 2 * Real.sin (omega * t)] from
      rfl, hPhi_vec, hu_eq t]
    apply zmod4_ext <;> simp only [zmod4Vec_eval] <;>
      simp only [mul_div_cancel_left₀ _ hne2]
  have htrajUr : IsGradientFOMTrajectoryOn (reducedOperator Phi (kdvA dx 4))
      (reducedGradH (kdvGradH alpha nu dx 4) Phi) ur Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    have hgradr : reducedGradH (kdvGradH alpha nu dx 4) Phi (ur t) =
        ![-(2 * nu / dx ^ 2) * (Real.sqrt 2 * Real.cos (omega * t)),
          -(2 * nu / dx ^ 2) * (Real.sqrt 2 * Real.sin (omega * t))] := by
      rw [reducedGradH_def, hPhi_ur t, hgradU t, hPhi_adj]
      ext j; fin_cases j <;> simp <;> field_simp [hne2] <;> rw [hsq2] <;> ring
    have hred_act : ∀ v : Fin 2 → ℝ, reducedOperator Phi (kdvA dx 4) *ᵥ v =
        ![(1 / dx) * v 1, -(1 / dx) * v 0] := fun v ↦ by
      rw [reducedOperator_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show v = ![v 0, v 1] from by ext j; fin_cases j <;> rfl, hPhi_vec,
        kdvA_def, smul_mulVec, zmod4_periodicSkewDiff, zmod4Vec_smul, hPhi_adj]
      ext j; fin_cases j <;> simp <;> field_simp [hne2] <;> rw [hsq2] <;> ring
    rw [hred_act, hgradr, hasDerivAt_pi, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · exact ((hasDerivAt_cos_mul omega t).const_mul (Real.sqrt 2)).congr_deriv (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          omega, nu, dx]
        ring)
    · exact ((hasDerivAt_sin_mul omega t).const_mul (Real.sqrt 2)).congr_deriv (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          omega, nu, dx]
        ring)
  have hconsUr : ∀ t : ℝ, reducedH (kdvH alpha nu dx 4) Phi (ur t) =
      reducedH (kdvH alpha nu dx 4) Phi (ur 0) :=
    fun t ↦ kdv_spg_conserves_H alpha nu dx 4 Phi (htrajUr.mono (Set.subset_univ _))
  exact ⟨hPhi, htrajU, hconsU, hconsScaledU, htrajUr, hconsUr⟩

/-- Concrete `ZMod 3` counterexample for the unscaled discrete functional `kdvHLiteral` at
`α = -6, ν = -1, Δx = 1/100`: at `u₀` with entries `(1, 2, 0)`, the gradient of `kdvHLiteral`
disagrees with `kdvGradH`, yielding nonzero time derivative `8999100 ≠ 0` along the KdV FOM
flow and preventing conservation of `kdvHLiteral` along any trajectory starting at `u₀`, whereas
`kdvH` has exact gradient `kdvGradH` and `0` time derivative. -/
theorem kdv_literal_H_gradient_mismatch_zmod_three :
    let alpha : ℝ := -6
    let nu : ℝ := -1
    let dx : ℝ := 1 / 100
    let u₀ : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
    let v₀ : ZMod 3 → ℝ := fomRhs (kdvA dx 3) (kdvGradH alpha nu dx 3) u₀
    HasFDerivAt (kdvH alpha nu dx 3) (Dynamics.dotProductCLM (kdvGradH alpha nu dx 3 u₀)) u₀ ∧
      ¬ HasFDerivAt (kdvHLiteral alpha nu 3)
          (Dynamics.dotProductCLM (kdvGradH alpha nu dx 3 u₀)) u₀ ∧
      kdvGradHLiteral alpha nu 3 u₀ ⬝ᵥ v₀ = 8999100 ∧
      kdvGradH alpha nu dx 3 u₀ ⬝ᵥ v₀ = 0 ∧
      HasDerivAt (fun t : ℝ ↦ kdvHLiteral alpha nu 3 (u₀ + t • v₀)) 8999100 0 ∧
      HasDerivAt (fun t : ℝ ↦ kdvH alpha nu dx 3 (u₀ + t • v₀)) 0 0 ∧
      ∀ {T : ℝ}, 0 < T → ∀ u : ℝ → ZMod 3 → ℝ, u 0 = u₀ →
        IsGradientFOMTrajectoryOn (kdvA dx 3) (kdvGradH alpha nu dx 3) u (Set.Icc 0 T) →
        ¬ (∀ t ∈ Set.Icc 0 T, kdvHLiteral alpha nu 3 (u t) = kdvHLiteral alpha nu 3 (u 0)) := by
  dsimp only
  let alpha : ℝ := -6
  let nu : ℝ := -1
  let dx : ℝ := 1 / 100
  let u₀ : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
  let v₀ : ZMod 3 → ℝ := fomRhs (kdvA dx 3) (kdvGradH alpha nu dx 3) u₀
  have hu₀_eq : u₀ = zmod3Vec 1 2 0 := by
    apply zmod3_ext
    · simp [u₀, zmod3Vec]
    · simp only [u₀, zmod3Vec_eval, show (1 : ZMod 3) ≠ 0 from by decide, ite_false, ite_true]
    · simp only [u₀, zmod3Vec_eval, show (2 : ZMod 3) ≠ 0 from by decide,
        show (2 : ZMod 3) ≠ 1 from by decide, ite_false]
  have hv₀_val : kdvGradHLiteral alpha nu 3 u₀ ⬝ᵥ v₀ = 8999100 := by
    have hL : periodicLaplacianNeg 3 *ᵥ u₀ = zmod3Vec 0 (-3) 3 := by
      rw [hu₀_eq, zmod3_periodicLaplacianNeg]
      congr 1 <;> norm_num
    have hB : kdvB dx 3 *ᵥ u₀ = zmod3Vec 0 (-30000) 30000 := by
      rw [kdvB_def, smul_mulVec, hL, zmod3Vec_smul]
      congr 1 <;> norm_num [dx]
    have hgc : kdvGradH alpha nu dx 3 u₀ = zmod3Vec (-3) 29988 (-30000) := by
      apply zmod3_ext <;> rw [kdvGradH_apply, hB, hu₀_eq] <;>
        simp only [zmod3Vec_eval] <;> norm_num [alpha, nu]
    have hgl : kdvGradHLiteral alpha nu 3 u₀ = zmod3Vec (-3) (-9) (-3) := by
      apply zmod3_ext <;> rw [kdvGradHLiteral_apply, hL, hu₀_eq] <;>
        simp only [zmod3Vec_eval] <;> norm_num [alpha, nu]
    have hv : v₀ = zmod3Vec 2999400 (-1499850) (-1499550) := by
      rw [show v₀ = kdvA dx 3 *ᵥ kdvGradH alpha nu dx 3 u₀ from fomRhs_def _ _ _,
        kdvA_def, smul_mulVec, hgc, zmod3_periodicSkewDiff, zmod3Vec_smul]
      congr 1 <;> norm_num [dx]
    rw [hgl, hv, dotProduct, sum_zmod3]
    simp only [zmod3Vec_eval]
    norm_num
  have hcons0 : kdvGradH alpha nu dx 3 u₀ ⬝ᵥ v₀ = 0 := by
    rw [show v₀ = kdvA dx 3 *ᵥ kdvGradH alpha nu dx 3 u₀ from fomRhs_def _ _ _]
    exact dotProduct_mulVec_skewSymm_eq_zero (kdvA_skewSymm dx 3) _
  have hline : HasDerivAt (fun t : ℝ ↦ u₀ + t • v₀) v₀ 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • v₀) ((1 : ℝ) • v₀) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v₀
    simpa only [one_smul] using hsm.const_add u₀
  have hderivLit : HasDerivAt (fun t : ℝ ↦ kdvHLiteral alpha nu 3 (u₀ + t • v₀)) 8999100 0 := by
    have h0 : u₀ + (0 : ℝ) • v₀ = u₀ := by rw [zero_smul, add_zero]
    have hc := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hline
      (by rw [h0]; exact hasFDerivAt_kdvHLiteral alpha nu 3 u₀)
    rwa [h0, hv₀_val] at hc
  have hderivCorr : HasDerivAt (fun t : ℝ ↦ kdvH alpha nu dx 3 (u₀ + t • v₀)) 0 0 := by
    have h0 : u₀ + (0 : ℝ) • v₀ = u₀ := by rw [zero_smul, add_zero]
    have hc := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hline
      (by rw [h0]; exact hasFDerivAt_kdvH alpha nu dx 3 u₀)
    rwa [h0, hcons0] at hc
  have hnotFDeriv : ¬ HasFDerivAt (kdvHLiteral alpha nu 3)
      (Dynamics.dotProductCLM (kdvGradH alpha nu dx 3 u₀)) u₀ := fun hf ↦ by
    have heq := (hasFDerivAt_kdvHLiteral alpha nu 3 u₀).unique hf
    have hval := congrArg (fun L : (ZMod 3 → ℝ) →L[ℝ] ℝ ↦ L v₀) heq
    simp only [Dynamics.dotProductCLM_apply] at hval
    linarith [hv₀_val, hcons0]
  refine ⟨hasFDerivAt_kdvH alpha nu dx 3 u₀, hnotFDeriv, hv₀_val, hcons0, hderivLit,
    hderivCorr, ?_⟩
  intro T hT u hu0 htraj hconst
  rw [isGradientFOMTrajectoryOn_iff] at htraj
  have hcomp : HasDerivAt (fun t : ℝ ↦ kdvHLiteral alpha nu 3 (u t)) 8999100 0 := by
    have hu_d : HasDerivAt u v₀ 0 := by
      have ht0 := htraj 0 (Set.left_mem_Icc.mpr hT.le)
      simpa only [v₀, fomRhs_def, hu0] using ht0
    have hc := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hu_d
      (by rw [hu0]; exact hasFDerivAt_kdvHLiteral alpha nu 3 u₀)
    rwa [hu0, hv₀_val] at hc
  have hzero : HasDerivWithinAt (fun t : ℝ ↦ kdvHLiteral alpha nu 3 (u t)) 0 (Set.Icc 0 T) 0 := by
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ kdvHLiteral alpha nu 3 (u 0)) 0 (Set.Icc 0 T) 0 :=
      (hasDerivAt_const 0 _).hasDerivWithinAt
    exact hc.congr (fun t ht ↦ hconst t ht) rfl
  have huniq := (uniqueDiffOn_Icc hT 0 (Set.left_mem_Icc.mpr hT.le)).eq_deriv _
    hcomp.hasDerivWithinAt hzero
  norm_num at huniq

end Witnesses

end Papers.arxiv_2401_12138
