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

public import Papers.arxiv_2401_12138.IntrusiveSPGROM

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2 Witnesses and Sharpness Counterexamples

Intended-domain non-vacuity witnesses and sharpness counterexamples for Section 2
(`\label{sec:rom}`, lines 322–441) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and
Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations
with Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Intended-domain witnesses & sharpness**:
  `Papers.«arxiv-2401.12138».canonical_hamiltonian_spg_witness_fin_four`,
  `Papers.«arxiv-2401.12138».dissipative_gradient_flow_spg_witness_fin_two`,
  `Papers.«arxiv-2401.12138».isNegSemidef_not_isNegDef_witness_fin_two`,
  `Papers.«arxiv-2401.12138».not_strictAnti_of_isNegDef_at_equilibrium_fin_two`,
  `Papers.«arxiv-2401.12138».snapshotMatrix_parametric_witness_fin_three`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:rom}` (lines 322–441):
  intended-domain witnesses for canonical Hamiltonian and dissipative gradient-flow FOM/*SP-G* ROM
  laws, parametric snapshot concatenation, and equilibrium sharpness at line 365.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Intended-Domain Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma hasDerivAt_const_mul_id (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul c

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-(c * Real.sin (c * t))) t := by
  rw [show -(c * Real.sin (c * t)) = -Real.sin (c * t) * c by ring]
  exact (Real.hasDerivAt_cos (c * t)).comp t (hasDerivAt_const_mul_id c t)

private lemma hasDerivAt_neg_mul_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ -(c * Real.sin (c * τ))) (-(c * c) * Real.cos (c * t)) t := by
  rw [show -(c * c) * Real.cos (c * t) = -(c * (Real.cos (c * t) * c)) by ring]
  exact (((Real.hasDerivAt_sin (c * t)).comp t (hasDerivAt_const_mul_id c t)).const_mul c).neg

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  rw [show c * Real.exp (c * t) = Real.exp (c * t) * c by ring]
  exact (Real.hasDerivAt_exp (c * t)).comp t (hasDerivAt_const_mul_id c t)

private lemma isNegDef_asym_fin_two :
    IsNegDef (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0) :=
  isNegDef_iff.mpr fun v hv ↦ by
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
    have hquad : v ⬝ᵥ (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 ∧ j = 0 then (-1 : ℝ) else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then -2 else 0) *ᵥ v =
        -((v 0 - (1 / 2 : ℝ) * v 1) ^ 2 + (7 / 4 : ℝ) * v 1 ^ 2) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    rcases hvne with h0 | h1
    · by_cases h1' : v 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1), sq_pos_of_ne_zero h1']
    · nlinarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * v 1), sq_pos_of_ne_zero h1]

private lemma hasFDerivAt_half_normSq_fin2 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y))
      (Dynamics.dotProductCLM x) x := by
  simpa only [one_mulVec] using
    Dynamics.hasFDerivAt_quadraticForm (Q := (1 : Matrix (Fin 2) (Fin 2) ℝ)) transpose_one x

/-- Non-degenerate 4D (`Fin 2 ⊕ Fin 2`) canonical Hamiltonian FOM reduced via a block cotangent-lift
orthonormal basis to a 2D (`Fin 1 ⊕ Fin 1`) canonical symplectic *SP-G* ROM, verifying:
- `D = canonicalSymplecticMat (Fin 2)` and non-diagonal SPD stiffness matrix `K`;
- `Matrix.IsQOrthonormal 1 Phi` and exact symplectic preservation
  `reducedOperator Phi D = canonicalSymplecticMat (Fin 1)`;
- explicit FOM and *SP-G* ROM trajectories conserving `H` and `reducedH`;
- nonzero initial energy error when `y₀ ∉ range Phi`, exact initial energy when `y₁ ∈ range Phi`,
  and exact shifted-ansatz initial state `affineAnsatz y₀ Phi 0 = y₀`. -/
theorem canonical_hamiltonian_spg_witness_fin_four :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -1
    let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks K 0 0 1
    let H : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ Q *ᵥ y)
    let gradH : (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) := fun y ↦ Q *ᵥ y
    let D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := canonicalSymplecticMat (Fin 2)
    let phiU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
    let Phi : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks phiU 0 0 phiU
    let y : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun t ↦
      Sum.elim (fun _ ↦ Real.cos (2 * t) / Real.sqrt 2)
        (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2)
    let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
      Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
    let y₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 0]
    let y₁ : Fin 2 ⊕ Fin 2 → ℝ := Phi *ᵥ Sum.elim ![1] ![0]
    Dᵀ = -D ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi ∧
      reducedOperator Phi D = canonicalSymplecticMat (Fin 1) ∧
      IsGradientFOMTrajectoryOn D gradH y Set.univ ∧
      (∀ t : ℝ, H (y t) = H (y 0)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr Set.univ ∧
      (∀ t : ℝ, reducedH H Phi (yr t) = reducedH H Phi (yr 0)) ∧
      reducedH H Phi (Phiᵀ *ᵥ y₀) ≠ H y₀ ∧
      reducedH H Phi (Phiᵀ *ᵥ y₁) = H y₁ ∧
      H (affineAnsatz y₀ Phi 0) = H y₀ := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -1
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks K 0 0 1
  let H : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ Q *ᵥ y)
  let gradH : (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) := fun y ↦ Q *ᵥ y
  let D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := canonicalSymplecticMat (Fin 2)
  let phiU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
  let Phi : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks phiU 0 0 phiU
  let y : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun t ↦
    Sum.elim (fun _ ↦ Real.cos (2 * t) / Real.sqrt 2)
      (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2)
  let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
    Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
  let y₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 0]
  let y₁ : Fin 2 ⊕ Fin 2 → ℝ := Phi *ᵥ Sum.elim ![1] ![0]
  have hQsym : Qᵀ = Q := by
    rw [fromBlocks_transpose, transpose_zero, transpose_one]
    have hKsym : Kᵀ = K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
    rw [hKsym]
  have hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x :=
    fun x ↦ Dynamics.hasFDerivAt_quadraticForm hQsym x
  have hphiU : phiUᵀ * phiU = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, transpose_apply, phiU, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; linarith [hsq]
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    rw [show Phiᵀ = Matrix.fromBlocks phiUᵀ 0 0 phiUᵀ by
      simp [Phi, fromBlocks_transpose]]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hphiU]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hredD : reducedOperator Phi D = canonicalSymplecticMat (Fin 1) := by
    rw [reducedOperator_def]
    dsimp only [D]
    rw [canonicalSymplecticMat_def, canonicalSymplecticMat_def]
    rw [show Phiᵀ = Matrix.fromBlocks phiUᵀ 0 0 phiUᵀ by
      simp [Phi, fromBlocks_transpose]]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_zero, Matrix.zero_mul, hphiU]
  have hKred : phiUᵀ * K * phiU = Matrix.of fun _ _ ↦ (4 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp [phiU, K, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hne]; linarith [hsq]
  have hQred : Phiᵀ * Q * Phi =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (4 : ℝ)) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show Phiᵀ = Matrix.fromBlocks phiUᵀ 0 0 phiUᵀ by simp [Phi, fromBlocks_transpose]]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_zero, Matrix.zero_mul, hphiU, hKred]
  have htrajY : IsGradientFOMTrajectoryOn D gradH y Set.univ :=
    isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ by
      have hgrad : gradH (y t) =
          Sum.elim (K *ᵥ fun _ ↦ Real.cos (2 * t) / Real.sqrt 2)
            (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2) := by
        simp [gradH, Q, y, fromBlocks_mulVec]
      have hRHS : D *ᵥ gradH (y t) =
          Sum.elim (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2)
            (fun _ ↦ -4 * Real.cos (2 * t) / Real.sqrt 2) := by
        rw [hgrad, canonicalSymplecticMat_mulVec]
        ext (i | i)
        · simp
        · fin_cases i <;> simp [K, mulVec, dotProduct] <;> ring
      have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * τ) / Real.sqrt 2)
          (-(2 * Real.sin (2 * t)) / Real.sqrt 2) t :=
        (hasDerivAt_cos_mul 2 t).div_const (Real.sqrt 2)
      have hsin : HasDerivAt (fun τ : ℝ ↦ -(2 * Real.sin (2 * τ)) / Real.sqrt 2)
          (-4 * Real.cos (2 * t) / Real.sqrt 2) t := by
        rw [show (-4 : ℝ) * Real.cos (2 * t) = -(2 * 2) * Real.cos (2 * t) by ring]
        exact (hasDerivAt_neg_mul_sin_mul 2 t).div_const (Real.sqrt 2)
      rw [hRHS, hasDerivAt_pi]
      rintro (i | i)
      · exact hcos
      · exact hsin
  have htrajYr :
      IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr Set.univ :=
    isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ by
      have hgradr : reducedGradH gradH Phi (yr t) =
          Sum.elim (fun _ ↦ 4 * Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t))) := by
        rw [reducedGradH_def]
        change Phiᵀ *ᵥ (Q *ᵥ (Phi *ᵥ yr t)) = _
        rw [mulVec_mulVec, mulVec_mulVec, hQred, fromBlocks_mulVec]
        ext (i | i) <;> simp [yr, mulVec, dotProduct]
      have hRHSr : canonicalSymplecticMat (Fin 1) *ᵥ reducedGradH gradH Phi (yr t) =
          Sum.elim (fun _ ↦ -(2 * Real.sin (2 * t))) (fun _ ↦ -4 * Real.cos (2 * t)) := by
        rw [hgradr, canonicalSymplecticMat_mulVec]
        ext (i | i) <;> simp
      have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * τ)) (-(2 * Real.sin (2 * t))) t :=
        hasDerivAt_cos_mul 2 t
      have hsin : HasDerivAt (fun τ : ℝ ↦ -(2 * Real.sin (2 * τ))) (-4 * Real.cos (2 * t)) t := by
        rw [show (-4 : ℝ) * Real.cos (2 * t) = -(2 * 2) * Real.cos (2 * t) by ring]
        exact hasDerivAt_neg_mul_sin_mul 2 t
      rw [hredD, hRHSr, hasDerivAt_pi]
      rintro (i | i)
      · exact hcos
      · exact hsin
  have hDskew : Dᵀ = -D := canonicalSymplecticMat_transpose (Fin 2)
  have hconsY : ∀ t : ℝ, H (y t) = H (y 0) :=
    fun t ↦ H_eq_H_of_skewSymm hDskew hH (htrajY.mono (Set.subset_univ _))
  have hconsYr : ∀ t : ℝ, reducedH H Phi (yr t) = reducedH H Phi (yr 0) :=
    fun t ↦ spg_H_eq_H_of_skewSymm hDskew Phi hH (htrajYr.mono (Set.subset_univ _))
  have herr : reducedH H Phi (Phiᵀ *ᵥ y₀) ≠ H y₀ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hhalf : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      field_simp [hne]; linarith [hsq]
    have hLHS : reducedH H Phi (Phiᵀ *ᵥ y₀) = 1 := by
      rw [reducedH_proj_initial]
      have hproj : (Phi * Phiᵀ) *ᵥ y₀ =
          Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
        ext (i | i)
        · simp [Phi, phiU, y₀, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hhalf]
        · simp [Phi, phiU, y₀, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hproj]
      simp [H, Q, K, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hRHS : H y₀ = 5 / 2 := by
      simp [H, Q, K, y₀, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hLHS, hRHS]
    norm_num
  have hexact : reducedH H Phi (Phiᵀ *ᵥ y₁) = H y₁ :=
    reducedH_proj_initial_eq_of_mem_range H hPhi ⟨Sum.elim ![1] ![0], rfl⟩
  have hshift : H (affineAnsatz y₀ Phi 0) = H y₀ := by
    rw [affineAnsatz_shifted_initial]
  exact ⟨hDskew, hPhi, hredD, htrajY, hconsY, htrajYr, hconsYr, herr, hexact, hshift⟩

/-- Non-degenerate `Fin 2` asymmetric dissipative gradient-flow and *SP-G* ROM witness:
`D = [[-1, 1], [0, -2]]` is non-scalar and non-symmetric (`Dᵀ ≠ D`), satisfies `IsNegDef D`
(and `(-(D + Dᵀ)).PosDef`), reduces via an orthonormal `Fin 2 × Fin 1` basis `Phi` to a
negative-definite `Fin 1` *SP-G* operator `-29/25`, and produces explicit exponential FOM and
*SP-G* ROM trajectories with strict energy decrease for every `t₁ < t₂`. -/
theorem dissipative_gradient_flow_spg_witness_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then -2 else 0
    let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let Phi : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * Real.exp (-t) - Real.exp (-2 * t), Real.exp (-2 * t)]
    let yr : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.exp (-(29 / 25 : ℝ) * t)]
    Dᵀ ≠ D ∧
      IsNegDef D ∧
      (-(D + Dᵀ)).PosDef ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi ∧
      IsNegDef (reducedOperator Phi D) ∧
      reducedOperator Phi D = (Matrix.of fun _ _ ↦ -(29 / 25 : ℝ)) ∧
      IsGradientFOMTrajectoryOn D gradH y Set.univ ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ → H (y t₂) < H (y t₁)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr Set.univ ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ → reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁)) := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0
  let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  let Phi : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
  let y : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * Real.exp (-t) - Real.exp (-2 * t), Real.exp (-2 * t)]
  let yr : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.exp (-(29 / 25 : ℝ) * t)]
  have hD_nonsym : Dᵀ ≠ D := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [D] at h01
  have hD_negDef : IsNegDef D := isNegDef_asym_fin_two
  have hsymPos : (-(D + Dᵀ)).PosDef := (isNegDef_iff_neg_add_transpose_posDef D).mp hD_negDef
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [Phi, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hredNegDef : IsNegDef (reducedOperator Phi D) :=
    reducedOperator_isNegDef_of_isQOrthonormal hD_negDef hPhi
  have hredEq : reducedOperator Phi D = Matrix.of fun _ _ ↦ -(29 / 25 : ℝ) := by
    rw [reducedOperator_def]
    ext i j; fin_cases i; fin_cases j
    simp [Phi, D, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x :=
    hasFDerivAt_half_normSq_fin2
  have htrajY : IsGradientFOMTrajectoryOn D gradH y Set.univ :=
    isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ by
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        rw [show -Real.exp (-t) = Real.exp (-t) * (-1) by ring]
        exact (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
      have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t :=
        hasDerivAt_exp_mul (-2) t
      refine ⟨?_, ?_⟩
      · have hrhs : (D *ᵥ gradH (y t)) 0 = 2 * (-Real.exp (-t)) - (-2 * Real.exp (-2 * t)) := by
          simp [D, gradH, y, mulVec, dotProduct]; ring
        rw [hrhs]
        exact (h1.const_mul 2).sub h2
      · have hrhs : (D *ᵥ gradH (y t)) 1 = -2 * Real.exp (-2 * t) := by
          simp [D, gradH, y, mulVec, dotProduct]
        rw [hrhs]
        exact h2
  have hdecY : ∀ t₁ t₂ : ℝ, t₁ < t₂ → H (y t₂) < H (y t₁) := by
    intro t₁ t₂ ht
    refine H_lt_H_of_isNegDef hD_negDef ht hH (htrajY.mono (Set.subset_univ _)) fun t _ h0 ↦ ?_
    have hy1 : y t 1 = 0 := congrFun h0 1
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hy1
    exact (Real.exp_pos (-2 * t)).ne' hy1
  have htrajYr :
      IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr Set.univ :=
    isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ by
      rw [hasDerivAt_pi, Fin.forall_fin_one]
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(29 / 25 : ℝ) * τ))
          (-(29 / 25 : ℝ) * Real.exp (-(29 / 25 : ℝ) * t)) t :=
        hasDerivAt_exp_mul (-(29 / 25 : ℝ)) t
      have hPhi_id : Phiᵀ * Phi = 1 := by
        simpa only [Matrix.mul_one] using
          (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi).mp hPhi
      have hgrad : reducedGradH gradH Phi (yr t) = yr t := by
        rw [reducedGradH_def]
        change Phiᵀ *ᵥ (Phi *ᵥ yr t) = yr t
        rw [mulVec_mulVec, hPhi_id, one_mulVec]
      have hrhs : (reducedOperator Phi D *ᵥ reducedGradH gradH Phi (yr t)) 0 =
          -(29 / 25 : ℝ) * Real.exp (-(29 / 25 : ℝ) * t) := by
        rw [hredEq, hgrad]
        simp [yr, mulVec, dotProduct]
      rw [hrhs]
      exact hexp
  have hdecYr : ∀ t₁ t₂ : ℝ, t₁ < t₂ → reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁) := by
    intro t₁ t₂ ht
    refine spg_H_lt_H_of_isNegDef hD_negDef hPhi.mulVec_injective ht hH
      (htrajYr.mono (Set.subset_univ _)) fun t _ h0 ↦ ?_
    have hPhi_id : Phiᵀ * Phi = 1 := by
      simpa only [Matrix.mul_one] using
        (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi).mp hPhi
    have h0' : (Phiᵀ * Phi) *ᵥ yr t = 0 := by
      simpa only [reducedGradH_def, gradH, mulVec_mulVec] using h0
    have hyr0 : yr t 0 = 0 := by
      have h1 : yr t = 0 := by simpa only [hPhi_id, one_mulVec] using h0'
      exact congrFun h1 0
    simp only [yr, Matrix.cons_val_zero] at hyr0
    exact (Real.exp_pos _).ne' hyr0
  exact ⟨hD_nonsym, hD_negDef, hsymPos, hPhi, hredNegDef, hredEq, htrajY, hdecY, htrajYr, hdecYr⟩

/-- Separation witness on `Fin 2`: `diagonal ![-1, 0]` is negative semi-definite without being
negative definite, while `diagonal ![1, -1]` is not negative semi-definite. -/
theorem isNegSemidef_not_isNegDef_witness_fin_two :
    IsNegSemidef (diagonal ![-1, 0]) ∧
      ¬ IsNegDef (diagonal ![-1, 0]) ∧
      ¬ IsNegSemidef (diagonal ![1, -1]) := by
  refine ⟨isNegSemidef_iff.mpr fun v ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0)]
  · have hpos := isNegDef_iff.mp h ![0, 1] (fun h0 ↦ by simpa using congrFun h0 1)
    norm_num [dotProduct, mulVec_diagonal, Fin.sum_univ_two] at hpos
  · have hle := isNegSemidef_iff.mp h ![1, 0]
    norm_num [dotProduct, mulVec_diagonal, Fin.sum_univ_two] at hle

/-- Equilibrium sharpness counterexample on `Fin 2`: even with negative definite `D` and strictly
convex quadratic Hamiltonian `H(y) = (1/2)(y ⬝ᵥ y)`, the equilibrium solution `y(t) = 0`
satisfies `IsGradientFOMTrajectoryOn D gradH y Set.univ`, yet `H (y 1) = H (y 0)`, so `H ∘ y` is
not strictly decreasing. -/
theorem not_strictAnti_of_isNegDef_at_equilibrium_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then -2 else 0
    let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    IsNegDef D ∧
      (∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      IsGradientFOMTrajectoryOn D gradH y Set.univ ∧
      ¬ StrictAnti (fun t ↦ H (y t)) := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then -2 else 0
  let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  have hD_negDef : IsNegDef D := isNegDef_asym_fin_two
  have hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x :=
    hasFDerivAt_half_normSq_fin2
  have htraj : IsGradientFOMTrajectoryOn D gradH y Set.univ :=
    isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ by
      simpa only [y, gradH, mulVec_zero] using hasDerivAt_const t (0 : Fin 2 → ℝ)
  have hnot : ¬ StrictAnti (fun t ↦ H (y t)) := fun hs ↦ by
    have hlt : H (y 1) < H (y 0) := hs zero_lt_one
    simp only [y] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hD_negDef, hH, htraj, hnot⟩

/-- Concrete `Fin 3` witness for non-parametric and parametric snapshot matrices, parameter-block
extraction, and projected snapshot matrix computation. -/
theorem snapshotMatrix_parametric_witness_fin_three :
    let y : Fin 2 → Fin 2 → Fin 3 → ℝ := fun p j ↦
      if p = 0 then (if j = 0 then ![1, 0, 2] else ![0, 3, 1])
      else (if j = 0 then ![2, -1, 0] else ![4, 1, -2])
    let Phi : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
    (parametricSnapshotMatrix y).col (1, 0) = ![2, -1, 0] ∧
      (parametricSnapshotMatrix y).submatrix id (fun j : Fin 2 ↦ (0, j)) =
        snapshotMatrix (y 0) ∧
      (Phiᵀ * parametricSnapshotMatrix y).col (1, 1) = ![4, 1] := by
  dsimp only
  refine ⟨by rw [parametricSnapshotMatrix_col]; rfl, parametricSnapshotMatrix_submatrix_fst _ 0, ?_⟩
  rw [transpose_mul_parametricSnapshotMatrix, parametricSnapshotMatrix_col]
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

end Witnesses

end Papers.arxiv_2401_12138
