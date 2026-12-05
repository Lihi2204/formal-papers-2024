module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# General Compressible Neo-Hooke Models and Radial Rivlin Solutions

Formalization of the general compressible Neo-Hooke hyperelastic energy model and the existence
and uniqueness criterion for radial solutions of Rivlin's cube problem from `arXiv:2408.03821v1`
(Sections 2 and 5).

For a shear modulus `μ > 0` and a volumetric energy function `h : ℝ → ℝ`, the compressible
Neo-Hooke energy density is `W_NH(F) = (μ / 2) * ‖F‖_F ^ 2 + h (det F)` and its normalized
counterpart is `W_NH^M(F) = (1 / 2) * ‖F‖_F ^ 2 + (1 / μ) * h (det F)`. We derive the first
Piola–Kirchhoff stress `S_1^{NH}(F) = F + ((1 / μ) * h'(det F)) • Cof F` as the exact first
variation of `W_NH^M`, define the Biot stress tensor
`T_Biot^{NH}(U) = U + ((1 / μ) * h'(det U) * det U) • U⁻¹`, prove its symmetry and coincidence
with `S_1^{NH}` on positive definite stretches, establish local uniqueness under local strict
Hilbert monotonicity, characterize the stress-free reference configuration `T_Biot^{NH}(I) = 0`,
and prove both directions of the radial Rivlin cube solvability criterion together with a
non-vacuous Ciarlet–Geymonat witness.

## Main declarations

- `Papers.«arxiv-2408.03821».neoHookeEnergy`, `Papers.«arxiv-2408.03821».neoHookeEnergy_def`,
  `Papers.«arxiv-2408.03821».neoHookeEnergy_apply`,
  `Papers.«arxiv-2408.03821».neoHookeEnergy_eq_half_trace_mul_transpose`,
  `Papers.«arxiv-2408.03821».neoHookeEnergy_orthogonal_invariant`,
  `Papers.«arxiv-2408.03821».neoHookeEnergy_specialOrthogonal_invariant`.
- `Papers.«arxiv-2408.03821».neoHookeNormalizedEnergy`,
  `Papers.«arxiv-2408.03821».neoHookeNormalizedEnergy_def`,
  `Papers.«arxiv-2408.03821».neoHookeNormalizedEnergy_apply`,
  `Papers.«arxiv-2408.03821».neoHookeNormalizedEnergy_eq_div`.
- `Papers.«arxiv-2408.03821».neoHookePiolaStress`,
  `Papers.«arxiv-2408.03821».neoHookePiolaStress_def`,
  `Papers.«arxiv-2408.03821».neoHookePiolaStress_apply`,
  `Papers.«arxiv-2408.03821».hasDerivAt_neoHookeNormalizedEnergy`.
- `Papers.«arxiv-2408.03821».neoHookeBiotStress`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_def`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_apply`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_eq_piolaStress_of_posDef`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_isSymm`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_mul_eq`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_smul_one`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_radial_iff`,
  `Papers.«arxiv-2408.03821».eq_of_local_strict_hilbertMonotone`.
- `Papers.«arxiv-2408.03821».neoHookeBiotStress_one_eq_zero_iff`,
  `Papers.«arxiv-2408.03821».neoHookeBiotStress_one_eq_zero_iff_deriv_eq_neg`,
  `Papers.«arxiv-2408.03821».deriv_one_neg_of_stressFree`,
  `Papers.«arxiv-2408.03821».counterexample_stressFree_three_halves`.
- `Papers.«arxiv-2408.03821».radialBiotFun`, `Papers.«arxiv-2408.03821».radialBiotFun_def`,
  `Papers.«arxiv-2408.03821».radialBiotFun_apply`,
  `Papers.«arxiv-2408.03821».radialStretchBiot`, `Papers.«arxiv-2408.03821».radialStretchBiot_def`,
  `Papers.«arxiv-2408.03821».radialStretchBiot_apply`,
  `Papers.«arxiv-2408.03821».radialStretchBiot_eq_radialBiotFun_cube`,
  `Papers.«arxiv-2408.03821».monotoneOn_deriv_of_convexOn_Ioi`,
  `Papers.«arxiv-2408.03821».continuousOn_deriv_of_convexOn_Ioi`.
- `Papers.«arxiv-2408.03821».radialBiotFun_props_of_existsUnique_radial`,
  `Papers.«arxiv-2408.03821».existsUnique_radial_of_deriv_pos`,
  `Papers.«arxiv-2408.03821».witness_radialBiot_ciarletGeymonat`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`):
  - Section 2 (`\label{ine}`, `\label{Tbiot1}`): Neo-Hooke energy density, objectivity and isotropy,
    and Rivlin's cube equation `T_Biot(U) = α • 1`.
  - Section 5 (`\label{Tbiot12}`, `\label{mate}`–`\label{eqNHcl}`, `\label{propNH}`): local
    uniqueness from local strict Hilbert monotonicity, normalized Neo-Hooke energy, first
    Piola–Kirchhoff and Biot stress tensors, stress-free reference condition, and both directions
    of Proposition 5.1 (`\label{propNH}`).

## Formalization notes

- In `arXiv:2408.03821v1`, Section 1 (footnote on `\label{ine}`) states `(3/2) * μ + h'(1) = 0`
  and Section 5 (after `\label{mate}`) states `(3/2) + (1/μ) * h'(1) = 0` as the stress-free
  reference configuration condition `T_Biot^{NH}(I) = 0`. Since
  `T_Biot^{NH}(I) = (1 + (1/μ) * h'(1)) • I`, the exact condition is `1 + (1/μ) * h'(1) = 0`,
  i.e. `h'(1) = -μ`. Both the exact characterization (`neoHookeBiotStress_one_eq_zero_iff`) and
  explicit strictly convex counterexamples (`counterexample_stressFree_three_halves`) are
  established below.
-/

public section

namespace Papers.arxiv_2408_03821

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### General Compressible Neo-Hooke Energy -/

section EnergyAndCofactor

/-- General compressible Neo-Hooke stored energy density
`W_NH(F) = (μ / 2) * ‖F‖_F ^ 2 + h (det F)` for a `3 × 3` deformation gradient `F`. -/
noncomputable def neoHookeEnergy (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (μ / 2) * ‖F‖ ^ 2 + h F.det

theorem neoHookeEnergy_def (μ : ℝ) (h : ℝ → ℝ) :
    neoHookeEnergy μ h = fun F ↦ (μ / 2) * ‖F‖ ^ 2 + h F.det := by rfl

@[simp, grind =]
theorem neoHookeEnergy_apply (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeEnergy μ h F = (μ / 2) * ‖F‖ ^ 2 + h F.det := by rfl

/-- The general compressible Neo-Hooke energy written in terms of the trace of `F * Fᵀ`:
`W_NH(F) = (μ / 2) * tr(F * Fᵀ) + h (det F)`. -/
theorem neoHookeEnergy_eq_half_trace_mul_transpose (μ : ℝ) (h : ℝ → ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeEnergy μ h F = (μ / 2) * (F * Fᵀ).trace + h F.det := by
  have hnorm : ‖F‖ ^ 2 = (Fᵀ * F).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  rw [neoHookeEnergy_apply, hnorm, trace_mul_comm]

/-- Left and right orthogonal invariance of `neoHookeEnergy` when `det Q₁ * det Q₂ = 1`:
`W_NH(Q₁ * F * Q₂) = W_NH(F)`. -/
theorem neoHookeEnergy_orthogonal_invariant (μ : ℝ) (h : ℝ → ℝ)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hdet : Q₁.det * Q₂.det = 1) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeEnergy μ h (Q₁ * F * Q₂) = neoHookeEnergy μ h F := by
  have hQ₁_t : Q₁ᵀ * Q₁ = 1 := (Matrix.mem_orthogonalGroup_iff' (A := Q₁)).mp hQ₁
  have hQ₂_t : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := Q₂)).mp hQ₂
  have htr : ((Q₁ * F * Q₂) * (Q₁ * F * Q₂)ᵀ).trace = (F * Fᵀ).trace := by
    calc ((Q₁ * F * Q₂) * (Q₁ * F * Q₂)ᵀ).trace
        = (Q₁ * (F * (Q₂ * Q₂ᵀ) * Fᵀ) * Q₁ᵀ).trace := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (Q₁ᵀ * (Q₁ * (F * Fᵀ))).trace := by rw [hQ₂_t, Matrix.mul_one, trace_mul_comm]
      _ = (F * Fᵀ).trace := by rw [← Matrix.mul_assoc, hQ₁_t, Matrix.one_mul]
  have hdetF : (Q₁ * F * Q₂).det = F.det := by
    rw [det_mul, det_mul, show Q₁.det * F.det * Q₂.det = (Q₁.det * Q₂.det) * F.det by ring,
      hdet, one_mul]
  rw [neoHookeEnergy_eq_half_trace_mul_transpose, neoHookeEnergy_eq_half_trace_mul_transpose,
    htr, hdetF]

/-- Objectivity (frame indifference) and isotropy of `neoHookeEnergy`:
for all `Q₁, Q₂ ∈ SO(3)`, `W_NH(Q₁ * F * Q₂) = W_NH(F)`. -/
theorem neoHookeEnergy_specialOrthogonal_invariant (μ : ℝ) (h : ℝ → ℝ)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ} (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeEnergy μ h (Q₁ * F * Q₂) = neoHookeEnergy μ h F := by
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hQ₁ with ⟨hO₁, hd₁⟩
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hQ₂ with ⟨hO₂, hd₂⟩
  exact neoHookeEnergy_orthogonal_invariant μ h hO₁ hO₂ (by rw [hd₁, hd₂, mul_one]) F

/-- Normalized (one-parameter) compressible Neo-Hooke energy density
`W_NH^M(F) = (1 / 2) * ‖F‖_F ^ 2 + (1 / μ) * h (det F)`. -/
noncomputable def neoHookeNormalizedEnergy (μ : ℝ) (h : ℝ → ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖F‖ ^ 2 + (1 / μ) * h F.det

theorem neoHookeNormalizedEnergy_def (μ : ℝ) (h : ℝ → ℝ) :
    neoHookeNormalizedEnergy μ h = fun F ↦ (1 / 2 : ℝ) * ‖F‖ ^ 2 + (1 / μ) * h F.det := by rfl

@[simp, grind =]
theorem neoHookeNormalizedEnergy_apply (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeNormalizedEnergy μ h F = (1 / 2 : ℝ) * ‖F‖ ^ 2 + (1 / μ) * h F.det := by rfl

/-- When `μ ≠ 0`, the normalized energy satisfies `W_NH^M(F) = W_NH(F) / μ`. -/
theorem neoHookeNormalizedEnergy_eq_div {μ : ℝ} (hμ : μ ≠ 0) (h : ℝ → ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeNormalizedEnergy μ h F = neoHookeEnergy μ h F / μ := by
  rw [neoHookeNormalizedEnergy_apply, neoHookeEnergy_apply]; field_simp

end EnergyAndCofactor

/-! ### First Piola–Kirchhoff Stress and Biot Stress Tensors -/

section StressTensors

/-- First Piola–Kirchhoff stress tensor for the normalized compressible Neo-Hooke model:
`S_1^{NH}(F) = F + ((1 / μ) * h'(det F)) • Cof F`. -/
noncomputable def neoHookePiolaStress (μ : ℝ) (h : ℝ → ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  F + ((1 / μ) * deriv h F.det) • F.cofactor

theorem neoHookePiolaStress_def (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookePiolaStress μ h F = F + ((1 / μ) * deriv h F.det) • F.cofactor := by rfl

@[simp, grind =]
theorem neoHookePiolaStress_apply (μ : ℝ) (h : ℝ → ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    neoHookePiolaStress μ h F i j = F i j + (1 / μ) * deriv h F.det * F.cofactor i j := by
  simp [neoHookePiolaStress_def]

/-- First variation of the normalized compressible Neo-Hooke energy: if `h` is differentiable at
`det F`, then `d/ds W_NH^M(F + s • H) |_{s = 0} = ⟪S_1^{NH}(F), H⟫_ℝ`. -/
theorem hasDerivAt_neoHookeNormalizedEnergy (μ : ℝ) {h : ℝ → ℝ}
    (F H : Matrix (Fin 3) (Fin 3) ℝ) (hh : DifferentiableAt ℝ h F.det) :
    HasDerivAt (fun s : ℝ ↦ neoHookeNormalizedEnergy μ h (F + s • H))
      ⟪neoHookePiolaStress μ h F, H⟫_ℝ 0 := by
  have hh0 : HasDerivAt h (deriv h F.det) (F + (0 : ℝ) • H).det := by
    simpa only [zero_smul, add_zero] using hh.hasDerivAt
  have h2 := (hh0.comp (0 : ℝ) (Elasticity.hasDerivAt_det_add_smul_fin3 F H)).const_mul (1 / μ)
  rw [show (fun s : ℝ ↦ neoHookeNormalizedEnergy μ h (F + s • H)) =
      fun s : ℝ ↦ Elasticity.neoHookeanEnergy (F + s • H) + (1 / μ) * h (F + s • H).det by
    funext s; rw [neoHookeNormalizedEnergy_apply, Elasticity.neoHookeanEnergy_def]]
  refine ((Elasticity.hasDerivAt_neoHookeanEnergy F H).add h2).congr_deriv ?_
  have hcof : ⟪F.cofactor, H⟫_ℝ = (F.adjugate * H).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      Matrix.cofactor_transpose_eq_adjugate]
  rw [neoHookePiolaStress_def, inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real, hcof]
  ring

/-- Biot stress tensor for the normalized compressible Neo-Hooke model:
`T_Biot^{NH}(U) = U + ((1 / μ) * h'(det U) * det U) • U⁻¹`. -/
noncomputable def neoHookeBiotStress (μ : ℝ) (h : ℝ → ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  U + ((1 / μ) * deriv h U.det * U.det) • U⁻¹

theorem neoHookeBiotStress_def (μ : ℝ) (h : ℝ → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeBiotStress μ h U = U + ((1 / μ) * deriv h U.det * U.det) • U⁻¹ := by rfl

@[simp, grind =]
theorem neoHookeBiotStress_apply (μ : ℝ) (h : ℝ → ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    neoHookeBiotStress μ h U i j = U i j + (1 / μ) * deriv h U.det * U.det * U⁻¹ i j := by
  simp [neoHookeBiotStress_def]

/-- On symmetric positive definite stretches `U`, the Biot stress equals the first
Piola–Kirchhoff stress (`R = 1` in the polar decomposition). -/
theorem neoHookeBiotStress_eq_piolaStress_of_posDef (μ : ℝ) (h : ℝ → ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    neoHookeBiotStress μ h U = neoHookePiolaStress μ h U := by
  have hdet : U.det ≠ 0 := hU.det_pos.ne'
  have hsymm : Uᵀ = U := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hU.isHermitian
  have hinv_symm : U⁻¹ᵀ = U⁻¹ := by rw [transpose_nonsing_inv, hsymm]
  have hcof : U.cofactor = U.det • U⁻¹ := by
    rw [Matrix.cofactor_def,
      adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hdet)),
      transpose_smul, hinv_symm]
  rw [neoHookeBiotStress_def, neoHookePiolaStress_def, hcof, smul_smul]

/-- For a symmetric positive definite stretch `U`, `T_Biot^{NH}(U)` is symmetric. -/
theorem neoHookeBiotStress_isSymm (μ : ℝ) (h : ℝ → ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    (neoHookeBiotStress μ h U).IsSymm := by
  have hsymm : Uᵀ = U := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hU.isHermitian
  have hinv_symm : U⁻¹ᵀ = U⁻¹ := by rw [transpose_nonsing_inv, hsymm]
  rw [IsSymm, neoHookeBiotStress_def, transpose_add, transpose_smul, hsymm, hinv_symm]

/-- Multiplying the Biot stress by a positive definite stretch `U` clears the inverse:
`U * T_Biot^{NH}(U) = U ^ 2 + ((1 / μ) * h'(det U) * det U) • 1`. -/
theorem neoHookeBiotStress_mul_eq (μ : ℝ) (h : ℝ → ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    U * neoHookeBiotStress μ h U = U ^ 2 + ((1 / μ) * deriv h U.det * U.det) • 1 := by
  have hmul : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU.det_pos.ne')
  rw [neoHookeBiotStress_def, mul_add, Matrix.mul_smul, hmul, sq]

/-- Evaluation of `T_Biot^{NH}` on a positive radial stretch `β • 1`. -/
theorem neoHookeBiotStress_smul_one (μ : ℝ) (h : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) :
    neoHookeBiotStress μ h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (β + (1 / μ) * deriv h (β ^ 3) * β ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hβne : β ≠ 0 := hβ.ne'
  have hdet : (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = β ^ 3 := by
    rw [det_smul, Fintype.card_fin, det_one, mul_one]
  have hinv : (β • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = β⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hβne, one_smul]
  rw [neoHookeBiotStress_def, hdet, hinv, smul_smul, ← add_smul]
  congr 1
  field_simp

/-- Characterization of the radial Rivlin cube equation `T_Biot^{NH}(β • 1) = α • 1` for `β > 0`. -/
theorem neoHookeBiotStress_radial_iff (μ : ℝ) (h : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    neoHookeBiotStress μ h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      β + (1 / μ) * deriv h (β ^ 3) * β ^ 2 = α := by
  rw [neoHookeBiotStress_smul_one μ h hβ]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
    congrFun (congrFun heq 0) 0

/-- Local uniqueness of solutions to `T(U') = T(U)` under local strict Hilbert monotonicity:
if `⟪T V - T U, V - U⟫_ℝ > 0` for all positive definite `V ≠ U` in a Frobenius ball of radius `ε`
around `U`, then no distinct positive definite `U'` within distance `ε` can satisfy `T U' = T U`. -/
theorem eq_of_local_strict_hilbertMonotone
    {T : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {U U' : Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ}
    (hmono : ∀ V : Matrix (Fin 3) (Fin 3) ℝ, V.PosDef → ‖V - U‖ < ε → V ≠ U →
      0 < ⟪T V - T U, V - U⟫_ℝ)
    (hU' : U'.PosDef) (hdist : ‖U' - U‖ < ε) (heq : T U' = T U) :
    U' = U := by
  by_contra hne
  have hpos := hmono U' hU' hdist hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

end StressTensors

/-! ### Stress-Free Reference Configuration and Statement Discrepancy Witness -/

section StressFreeReference

/-- Exact stress-free reference configuration condition for the general compressible Neo-Hooke
model: `T_Biot^{NH}(1) = 0 ↔ 1 + (1 / μ) * h'(1) = 0`. -/
@[simp, grind =]
theorem neoHookeBiotStress_one_eq_zero_iff (μ : ℝ) (h : ℝ → ℝ) :
    neoHookeBiotStress μ h 1 = 0 ↔ 1 + (1 / μ) * deriv h 1 = 0 := by
  simpa only [one_smul, zero_smul, one_pow, mul_one] using
    neoHookeBiotStress_radial_iff μ h zero_lt_one 0

/-- Equivalent form of the stress-free reference condition: for `μ ≠ 0`,
`T_Biot^{NH}(1) = 0 ↔ h'(1) = -μ`. -/
theorem neoHookeBiotStress_one_eq_zero_iff_deriv_eq_neg {μ : ℝ} (hμ : μ ≠ 0) (h : ℝ → ℝ) :
    neoHookeBiotStress μ h 1 = 0 ↔ deriv h 1 = -μ := by
  rw [neoHookeBiotStress_one_eq_zero_iff]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]; field_simp; ring⟩
  have hmul : μ * (1 + 1 / μ * deriv h 1) = 0 := by rw [heq, mul_zero]
  have hlin : μ * (1 + 1 / μ * deriv h 1) = μ + deriv h 1 := by field_simp
  linarith

/-- A stress-free reference configuration with `μ > 0` forces `h'(1) < 0`. -/
theorem deriv_one_neg_of_stressFree {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hfree : neoHookeBiotStress μ h 1 = 0) :
    deriv h 1 < 0 := by
  rw [(neoHookeBiotStress_one_eq_zero_iff_deriv_eq_neg hμ.ne' h).mp hfree]
  linarith

private lemma hasDerivAt_log_quad (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -a * Real.log t + b * (t ^ 2 - 2 * Real.log t - 1))
      (-(a + 2 * b) / x + 2 * b * x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h3 := (hlog.const_mul (-a)).add (((hsq.sub (hlog.const_mul 2)).sub_const 1).const_mul b)
  refine h3.congr_deriv ?_
  have hxne : x ≠ 0 := hx.ne'
  simp only [Nat.cast_ofNat]
  field_simp
  ring

private lemma strictConvexOn_log_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ -a * Real.log t + b * (t ^ 2 - 2 * Real.log t - 1)) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx
  have hcont : ContinuousOn (fun t : ℝ ↦ -a * Real.log t + b * (t ^ 2 - 2 * Real.log t - 1))
      (Set.Ioi (0 : ℝ)) :=
    (continuousOn_const.mul hlog).add (continuousOn_const.mul
      (((continuousOn_pow 2).sub (continuousOn_const.mul hlog)).sub continuousOn_const))
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ)) hcont ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_log_quad a b hx).deriv, (hasDerivAt_log_quad a b hy).deriv]
  have hab : 0 < a + 2 * b := by linarith
  have h1 : -(a + 2 * b) / x < -(a + 2 * b) / y := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linarith [mul_lt_mul_of_pos_left (inv_strictAnti₀ hx hxy) hab]
  nlinarith

/-- Concrete counterexamples distinguishing the exact stress-free reference condition
`1 + (1 / μ) * h'(1) = 0` from `3 / 2 + (1 / μ) * h'(1) = 0` at `μ = 1`:
1. `h₁(x) = -log x + (1 / 2) * (x^2 - 2 * log x - 1)` is strictly convex and differentiable on
   `(0, ∞)` and satisfies `T_Biot^{NH}(1) = 0`, yet `3 / 2 + (1 / 1) * h₁'(1) ≠ 0`.
2. `h₂(x) = -(3 / 2) * log x + (1 / 4) * (x^2 - 2 * log x - 1)` is strictly convex and
   differentiable on `(0, ∞)` and satisfies `3 / 2 + (1 / 1) * h₂'(1) = 0`, yet
   `T_Biot^{NH}(1) ≠ 0`. -/
theorem counterexample_stressFree_three_halves :
    (∃ h₁ : ℝ → ℝ, StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) h₁ ∧ DifferentiableOn ℝ h₁ (Set.Ioi (0 : ℝ)) ∧
      neoHookeBiotStress 1 h₁ 1 = 0 ∧ (3 / 2 : ℝ) + (1 / 1) * deriv h₁ 1 ≠ 0) ∧
    (∃ h₂ : ℝ → ℝ, StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) h₂ ∧ DifferentiableOn ℝ h₂ (Set.Ioi (0 : ℝ)) ∧
      (3 / 2 : ℝ) + (1 / 1) * deriv h₂ 1 = 0 ∧ neoHookeBiotStress 1 h₂ 1 ≠ 0) := by
  refine ⟨⟨_, strictConvexOn_log_quad zero_lt_one (by norm_num),
      fun _ hx ↦ (hasDerivAt_log_quad 1 (1 / 2) hx).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩,
    ⟨_, strictConvexOn_log_quad (by norm_num) (by norm_num),
      fun _ hx ↦ (hasDerivAt_log_quad (3 / 2) (1 / 4) hx).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩⟩ <;>
    simp only [ne_eq, neoHookeBiotStress_one_eq_zero_iff,
      (hasDerivAt_log_quad 1 (1 / 2) zero_lt_one).deriv,
      (hasDerivAt_log_quad (3 / 2) (1 / 4) zero_lt_one).deriv] <;> norm_num

end StressFreeReference

/-! ### Convexity-Continuity Helpers and Radial Biot Stress Maps -/

section RadialMaps

/-- Radial Biot stress function in the volume variable `x = β ^ 3 > 0`:
`x ↦ x ^ (1/3) + (1 / μ) * h'(x) * x ^ (2/3)`. -/
noncomputable def radialBiotFun (μ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 3) + (1 / μ) * deriv h x * x ^ ((2 : ℝ) / 3)

theorem radialBiotFun_def (μ : ℝ) (h : ℝ → ℝ) :
    radialBiotFun μ h = fun x ↦ x ^ ((1 : ℝ) / 3) + (1 / μ) * deriv h x * x ^ ((2 : ℝ) / 3) := by
  rfl

@[simp, grind =]
theorem radialBiotFun_apply (μ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    radialBiotFun μ h x = x ^ ((1 : ℝ) / 3) + (1 / μ) * deriv h x * x ^ ((2 : ℝ) / 3) := by rfl

/-- Radial Biot stress function in the principal stretch variable `β > 0`:
`β ↦ β + (1 / μ) * h'(β ^ 3) * β ^ 2`. -/
noncomputable def radialStretchBiot (μ : ℝ) (h : ℝ → ℝ) (β : ℝ) : ℝ :=
  β + (1 / μ) * deriv h (β ^ 3) * β ^ 2

theorem radialStretchBiot_def (μ : ℝ) (h : ℝ → ℝ) :
    radialStretchBiot μ h = fun β ↦ β + (1 / μ) * deriv h (β ^ 3) * β ^ 2 := by rfl

@[simp, grind =]
theorem radialStretchBiot_apply (μ : ℝ) (h : ℝ → ℝ) (β : ℝ) :
    radialStretchBiot μ h β = β + (1 / μ) * deriv h (β ^ 3) * β ^ 2 := by rfl

/-- Reparametrization identity between principal stretch `β > 0` and volume `x = β ^ 3`:
`radialStretchBiot μ h β = radialBiotFun μ h (β ^ 3)`. -/
theorem radialStretchBiot_eq_radialBiotFun_cube (μ : ℝ) (h : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) :
    radialStretchBiot μ h β = radialBiotFun μ h (β ^ 3) := by
  rw [radialStretchBiot_apply, radialBiotFun_apply]
  have h1 : (β ^ 3) ^ ((1 : ℝ) / 3) = β := by
    rw [← Real.rpow_natCast β 3, ← Real.rpow_mul hβ.le]; norm_num
  have h2 : (β ^ 3) ^ ((2 : ℝ) / 3) = β ^ 2 := by
    rw [← Real.rpow_natCast β 3, ← Real.rpow_mul hβ.le]; norm_num
  rw [h1, h2]

/-- The derivative of a convex differentiable function on `(0, ∞)` is monotone on `(0, ∞)`. -/
theorem monotoneOn_deriv_of_convexOn_Ioi {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) h)
    (hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ))) :
    MonotoneOn (deriv h) (Set.Ioi (0 : ℝ)) :=
  hconv.monotoneOn_deriv fun _ hx ↦ hdiff.differentiableAt (isOpen_Ioi.mem_nhds hx)

/-- The derivative of a convex differentiable function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv_of_convexOn_Ioi {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) h) (hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ))) :
    ContinuousOn (deriv h) (Set.Ioi (0 : ℝ)) := by
  have hdiffAt : ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ h z :=
    fun _ hz ↦ hdiff.differentiableAt (isOpen_Ioi.mem_nhds hz)
  intro x hx
  refine (continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hx)).mpr
    (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  have hhas := (hdiffAt x hx).hasDerivAt
  have hev_slope : ∀ᶠ t in 𝓝[≠] x, |slope h x t - deriv h x| < ε / 2 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hhas).eventually
      (Metric.ball_mem_nhds (deriv h x) (half_pos hε))] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_slope) with
    ⟨δ₀, hδ₀, hδ₀_prop⟩
  set r := min (δ₀ / 2) (x / 2)
  have hr : 0 < r := lt_min (half_pos hδ₀) (half_pos hx)
  set w := x - r; set v := x + r
  have hw_pos : 0 < w := by linarith [min_le_right (δ₀ / 2) (x / 2)]
  have hw_lt : w < x := by linarith
  have hv_gt : x < v := by linarith
  have hr_le : r ≤ δ₀ / 2 := min_le_left _ _
  have hw_close : |slope h w x - deriv h x| < ε / 2 := by
    rw [slope_comm]; refine hδ₀_prop ?_ hw_lt.ne
    rw [Real.dist_eq, show w - x = -r by ring, abs_neg, abs_of_pos hr]; linarith
  have hv_close : |slope h x v - deriv h x| < ε / 2 := by
    refine hδ₀_prop ?_ hv_gt.ne'
    rw [Real.dist_eq, show v - x = r by ring, abs_of_pos hr]; linarith
  have hcont_sw : ContinuousAt (fun y ↦ slope h w y) x := by
    rw [show (fun y ↦ slope h w y) = fun y ↦ (y - w)⁻¹ * (h y - h w) by
      funext y; simp [slope_def_field, div_eq_inv_mul]]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hw_lt.ne')).mul
      (hhas.continuousAt.sub continuousAt_const)
  have hcont_sv : ContinuousAt (fun y ↦ slope h y v) x := by
    rw [show (fun y ↦ slope h y v) = fun y ↦ (v - y)⁻¹ * (h v - h y) by
      funext y; simp [slope_def_field, div_eq_inv_mul]]
    exact ((continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr hv_gt.ne')).mul
      (continuousAt_const.sub hhas.continuousAt)
  have hev_y : ∀ᶠ y in 𝓝 x, |y - x| < r ∧ |slope h w y - slope h w x| < ε / 2 ∧
      |slope h y v - slope h x v| < ε / 2 := by
    filter_upwards [Metric.ball_mem_nhds x hr,
      hcont_sw.eventually (Metric.ball_mem_nhds (slope h w x) (half_pos hε)),
      hcont_sv.eventually (Metric.ball_mem_nhds (slope h x v) (half_pos hε))] with y h1 h2 h3
    simpa only [Metric.mem_ball, Real.dist_eq] using ⟨h1, h2, h3⟩
  rcases Metric.eventually_nhds_iff.mp hev_y with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rcases hδ_prop hy with ⟨hy_r, hsw_y, hsv_y⟩
  have hy_w : w < y := by linarith [(abs_lt.mp hy_r).1]
  have hy_v : y < v := by linarith [(abs_lt.mp hy_r).2]
  have hy_pos : 0 < y := hw_pos.trans hy_w
  have hlow := hconv.slope_le_deriv hw_pos hy_pos hy_w (hdiffAt y hy_pos)
  have hhigh := hconv.deriv_le_slope hy_pos (hx.trans hv_gt) hy_v (hdiffAt y hy_pos)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hw_close).1, (abs_lt.mp hsw_y).1],
    by linarith [(abs_lt.mp hv_close).2, (abs_lt.mp hsv_y).2]⟩

private lemma continuousOn_radialBiotFun {μ : ℝ} {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) h)
    (hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ))) :
    ContinuousOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.continuousAt_rpow_const x ((1 : ℝ) / 3) (Or.inl (ne_of_gt hx))).continuousWithinAt
  have h2 : ContinuousOn (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3)) (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.continuousAt_rpow_const x ((2 : ℝ) / 3) (Or.inl (ne_of_gt hx))).continuousWithinAt
  rw [radialBiotFun_def]
  exact h1.add ((continuousOn_const.mul (continuousOn_deriv_of_convexOn_Ioi hconv hdiff)).mul h2)

private lemma existsUnique_radialBiotFun_of_existsUnique_radial {μ : ℝ} {h : ℝ → ℝ}
    (huniq : ∀ α : ℝ, ∃! β : ℝ,
      0 < β ∧ neoHookeBiotStress μ h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = α • 1) :
    ∀ α : ℝ, ∃! x : ℝ, 0 < x ∧ radialBiotFun μ h x = α := by
  intro α
  rcases huniq α with ⟨β, ⟨hβ, hβ_eq⟩, hβ_uniq⟩
  refine ⟨β ^ 3, ⟨pow_pos hβ 3, ?_⟩, ?_⟩
  · rw [← radialStretchBiot_eq_radialBiotFun_cube μ h hβ, radialStretchBiot_apply]
    exact (neoHookeBiotStress_radial_iff μ h hβ α).mp hβ_eq
  · rintro x ⟨hx, hx_eq⟩
    set γ := x ^ ((1 : ℝ) / 3)
    have hγ : 0 < γ := Real.rpow_pos_of_pos hx _
    have hγ_cube : γ ^ 3 = x := by rw [← Real.rpow_natCast γ 3, ← Real.rpow_mul hx.le]; norm_num
    have hγ_eq : neoHookeBiotStress μ h (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = α • 1 := by
      rw [neoHookeBiotStress_radial_iff μ h hγ α, ← radialStretchBiot_apply,
        radialStretchBiot_eq_radialBiotFun_cube μ h hγ, hγ_cube]
      exact hx_eq
    rw [← hγ_cube, hβ_uniq γ ⟨hγ, hγ_eq⟩]

private lemma strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioi {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi (0 : ℝ))) (hinj : Set.InjOn f (Set.Ioi (0 : ℝ))) :
    StrictMonoOn f (Set.Ioi (0 : ℝ)) ∨ StrictAntiOn f (Set.Ioi (0 : ℝ)) := by
  have h_pair : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), x < y →
      (f 1 < f 2 → f x < f y) ∧ (f 2 < f 1 → f y < f x) := fun x hx y _ hxy ↦ by
    set a := min x 1; set b := max y 2
    have hab : a ≤ b :=
      (min_le_right x 1).trans ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right y 2))
    have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ (lt_min hx zero_lt_one).trans_le ht.1
    have h1_mem : (1 : ℝ) ∈ Set.Icc a b :=
      ⟨min_le_right _ _, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)⟩
    have h2_mem : (2 : ℝ) ∈ Set.Icc a b :=
      ⟨(min_le_right _ _).trans (by norm_num : (1 : ℝ) ≤ 2), le_max_right _ _⟩
    have hx_mem : x ∈ Set.Icc a b := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
    have hy_mem : y ∈ Set.Icc a b := ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩
    rcases (hcont.mono hsub).strictMonoOn_of_injOn_Icc' hab (hinj.mono hsub) with hmono | hanti
    · exact ⟨fun _ ↦ hmono hx_mem hy_mem hxy,
        fun hgt ↦ (lt_asymm hgt (hmono h1_mem h2_mem (by norm_num))).elim⟩
    · exact ⟨fun hlt ↦ (lt_asymm hlt (hanti h1_mem h2_mem (by norm_num))).elim,
        fun _ ↦ hanti hx_mem hy_mem hxy⟩
  rcases lt_or_gt_of_ne (fun heq : f 1 = f 2 ↦ by
      have : (1 : ℝ) = 2 :=
        hinj (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num) heq
      norm_num at this) with hlt | hgt
  · exact Or.inl fun x hx y hy hxy ↦ (h_pair x hx y hy hxy).1 hlt
  · exact Or.inr fun x hx y hy hxy ↦ (h_pair x hx y hy hxy).2 hgt

private lemma tendsto_atTop_of_strictMonoOn_surj {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioi (0 : ℝ)))
    (hsurj : ∀ α : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), f x = α) : Tendsto f atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
  rcases hsurj b with ⟨x₀, hx₀, rfl⟩
  exact ⟨x₀, fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ (hmono hx₀ (hx₀.trans_le hx) hlt).le⟩

private lemma tendsto_nhdsGT_zero_atBot_of_strictMonoOn_surj {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioi (0 : ℝ)))
    (hsurj : ∀ α : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), f x = α) : Tendsto f (𝓝[>] (0 : ℝ)) atBot := by
  refine Filter.tendsto_atBot.mpr fun b ↦ ?_
  rcases hsurj b with ⟨x₀, hx₀, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx using (hmono hx.1 hx₀ hx.2).le

private lemma not_strictAntiOn_radialBiotFun {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) h) (hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ)))
    (hsurj : ∀ α : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), radialBiotFun μ h x = α) :
    ¬ StrictAntiOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) := by
  intro hanti
  set M := 1 + (1 / μ) * max (deriv h 1) 0
  rcases hsurj (M + 1) with ⟨x₀, hx₀, hx₀_eq⟩
  set x := min x₀ 1 / 2
  have hmin : 0 < min x₀ 1 := lt_min hx₀ zero_lt_one
  have hx_pos : 0 < x := half_pos hmin
  have hx_lt_one : x < 1 := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hx_gt : M + 1 < radialBiotFun μ h x :=
    hx₀_eq ▸ hanti hx_pos hx₀ ((half_lt_self hmin).trans_le (min_le_left _ _))
  have h1 : x ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hx_pos.le hx_lt_one.le (by norm_num)
  have h2 : x ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hx_pos.le hx_lt_one.le (by norm_num)
  have h2_nonneg : 0 ≤ x ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
  have hh'_le : deriv h x ≤ max (deriv h 1) 0 :=
    (monotoneOn_deriv_of_convexOn_Ioi hconv hdiff hx_pos zero_lt_one hx_lt_one.le).trans
      (le_max_left _ _)
  have hinv_pos : 0 < 1 / μ := one_div_pos.mpr hμ
  have hmax_nonneg : 0 ≤ max (deriv h 1) 0 := le_max_right _ _
  have hmul_le : (1 / μ) * deriv h x * x ^ ((2 : ℝ) / 3) ≤ (1 / μ) * max (deriv h 1) 0 :=
    calc (1 / μ) * deriv h x * x ^ ((2 : ℝ) / 3)
        ≤ (1 / μ) * max (deriv h 1) 0 * x ^ ((2 : ℝ) / 3) := by gcongr
      _ ≤ (1 / μ) * max (deriv h 1) 0 * 1 := by gcongr
      _ = (1 / μ) * max (deriv h 1) 0 := mul_one _
  rw [radialBiotFun_apply] at hx_gt
  linarith

end RadialMaps

/-! ### Existence and Uniqueness Criterion for Radial Rivlin Solutions -/

section RadialCriterion

/-- **Necessity of the radial monotonicity and boundary-limit conditions**: For a compressible
Neo-Hooke model with shear modulus `μ > 0` and convex differentiable volumetric function `h` on
`(0, ∞)`, if the radial Rivlin cube equation `T_Biot^{NH}(β • 1) = α • 1` has a unique positive
solution `β > 0` for every `α ∈ ℝ`, then `radialBiotFun μ h` is strictly increasing on `(0, ∞)`,
has nonnegative derivative everywhere on `(0, ∞)`, tends to `-∞` as `x → 0⁺`, and tends to `+∞`
as `x → +∞`. -/
theorem radialBiotFun_props_of_existsUnique_radial {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) h)
    (hdiff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ)))
    (huniq : ∀ α : ℝ, ∃! β : ℝ,
      0 < β ∧ neoHookeBiotStress μ h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = α • 1) :
    StrictMonoOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) ∧
    (∀ x > 0, 0 ≤ deriv (radialBiotFun μ h) x) ∧
    Tendsto (radialBiotFun μ h) (𝓝[>] (0 : ℝ)) atBot ∧
    Tendsto (radialBiotFun μ h) atTop atTop := by
  have huniq_x := existsUnique_radialBiotFun_of_existsUnique_radial huniq
  have hcont : ContinuousOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) :=
    continuousOn_radialBiotFun hconv hdiff
  have hinj : Set.InjOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy heq
    rcases huniq_x (radialBiotFun μ h y) with ⟨z, _, hz_uniq⟩
    exact (hz_uniq x ⟨hx, heq⟩).trans (hz_uniq y ⟨hy, rfl⟩).symm
  have hsurj : ∀ α : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), radialBiotFun μ h x = α := fun α ↦
    let ⟨x, ⟨hx, hfx⟩, _⟩ := huniq_x α; ⟨x, hx, hfx⟩
  have hmono : StrictMonoOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) :=
    (strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioi hcont hinj).resolve_right
      (not_strictAntiOn_radialBiotFun hμ hconv hdiff hsurj)
  refine ⟨hmono, fun x hx ↦ ?_, tendsto_nhdsGT_zero_atBot_of_strictMonoOn_surj hmono hsurj,
    tendsto_atTop_of_strictMonoOn_surj hmono hsurj⟩
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact hmono.monotoneOn.derivWithin_nonneg

/-- **Sufficiency of positive derivative and boundary limits for unique radial solutions**: If
`radialBiotFun μ h` is differentiable on `(0, ∞)` with strictly positive derivative everywhere on
`(0, ∞)`, tends to `-∞` as `x → 0⁺`, and tends to `+∞` as `x → +∞`, then both `radialBiotFun μ h`
and `radialStretchBiot μ h` are strictly increasing on `(0, ∞)`, and for every `α ∈ ℝ` the radial
Rivlin cube equation `T_Biot^{NH}(β • 1) = α • 1` has a unique positive solution `β > 0`. -/
theorem existsUnique_radial_of_deriv_pos {μ : ℝ} {h : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ (radialBiotFun μ h) (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x > 0, 0 < deriv (radialBiotFun μ h) x)
    (hlim0 : Tendsto (radialBiotFun μ h) (𝓝[>] (0 : ℝ)) atBot)
    (hlimTop : Tendsto (radialBiotFun μ h) atTop atTop) :
    StrictMonoOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) ∧
    StrictMonoOn (radialStretchBiot μ h) (Set.Ioi (0 : ℝ)) ∧
    ∀ α : ℝ, ∃! β : ℝ,
      0 < β ∧ neoHookeBiotStress μ h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = α • 1 := by
  have hcont : ContinuousOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) := hdiff.continuousOn
  have hmono : StrictMonoOn (radialBiotFun μ h) (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcont ?_
    rw [interior_Ioi]; exact hpos
  have hmono_stretch : StrictMonoOn (radialStretchBiot μ h) (Set.Ioi (0 : ℝ)) := by
    intro β₁ hβ₁ β₂ hβ₂ hlt
    rw [radialStretchBiot_eq_radialBiotFun_cube μ h hβ₁,
      radialStretchBiot_eq_radialBiotFun_cube μ h hβ₂]
    exact hmono (pow_pos hβ₁ 3) (pow_pos hβ₂ 3) (pow_lt_pow_left₀ hlt hβ₁.le (by norm_num))
  refine ⟨hmono, hmono_stretch, fun α ↦ ?_⟩
  rcases ((hlim0.eventually (Filter.eventually_le_atBot α)).and self_mem_nhdsWithin).exists with
    ⟨a, ha_le, ha_pos⟩
  rcases ((hlimTop.eventually (Filter.eventually_ge_atTop α)).and
    (Filter.eventually_gt_atTop a)).exists with ⟨b, hb_ge, hab⟩
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ ha_pos.trans_le ht.1
  rcases intermediate_value_Icc hab.le (hcont.mono hsub) ⟨ha_le, hb_ge⟩ with ⟨x, hx_mem, hx_eq⟩
  have hx_pos : 0 < x := hsub hx_mem
  set β := x ^ ((1 : ℝ) / 3)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hx_pos _
  have hβ_cube : β ^ 3 = x := by rw [← Real.rpow_natCast β 3, ← Real.rpow_mul hx_pos.le]; norm_num
  refine ⟨β, ⟨hβ_pos, ?_⟩, ?_⟩
  · rw [neoHookeBiotStress_radial_iff μ h hβ_pos α, ← radialStretchBiot_apply,
      radialStretchBiot_eq_radialBiotFun_cube μ h hβ_pos, hβ_cube]
    exact hx_eq
  · rintro γ ⟨hγ_pos, hγ_eq⟩
    refine hmono_stretch.injOn hγ_pos hβ_pos ?_
    rw [radialStretchBiot_apply, (neoHookeBiotStress_radial_iff μ h hγ_pos α).mp hγ_eq,
      radialStretchBiot_eq_radialBiotFun_cube μ h hβ_pos, hβ_cube, hx_eq]

end RadialCriterion

/-! ### Non-Vacuity Witness (Ciarlet–Geymonat Model) -/

section NonVacuityWitness

private noncomputable def cgWitnessH (x : ℝ) : ℝ :=
  -(1 : ℝ) * Real.log x + (1 / 2 : ℝ) * (x ^ 2 - 2 * Real.log x - 1)

private lemma hasDerivAt_cgWitnessH {x : ℝ} (hx : 0 < x) :
    HasDerivAt cgWitnessH (-(2 : ℝ) / x + x) x :=
  (hasDerivAt_log_quad 1 (1 / 2) hx).congr_deriv (by ring)

private lemma radialBiotFun_cgWitnessH {x : ℝ} (hx : 0 < x) :
    radialBiotFun 1 cgWitnessH x =
      x ^ ((1 : ℝ) / 3) - 2 * x ^ (-(1 : ℝ) / 3) + x ^ ((5 : ℝ) / 3) := by
  rw [radialBiotFun_apply, (hasDerivAt_cgWitnessH hx).deriv, one_div_one, one_mul]
  have hneg : x⁻¹ * x ^ ((2 : ℝ) / 3) = x ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; norm_num
  have hpos : x * x ^ ((2 : ℝ) / 3) = x ^ ((5 : ℝ) / 3) := by
    simpa only [Real.rpow_one, show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] using
      (Real.rpow_add hx 1 ((2 : ℝ) / 3)).symm
  rw [show x ^ ((1 : ℝ) / 3) + (-(2 : ℝ) / x + x) * x ^ ((2 : ℝ) / 3) =
      x ^ ((1 : ℝ) / 3) - 2 * (x⁻¹ * x ^ ((2 : ℝ) / 3)) + x * x ^ ((2 : ℝ) / 3) by
    rw [div_eq_mul_inv]; ring, hneg, hpos]

private lemma hasDerivAt_radialBiotFun_cgWitnessH {x : ℝ} (hx : 0 < x) :
    HasDerivAt (radialBiotFun 1 cgWitnessH)
      ((1 / 3 : ℝ) * x ^ (-(2 : ℝ) / 3) + (2 / 3 : ℝ) * x ^ (-(4 : ℝ) / 3) +
        (5 / 3 : ℝ) * x ^ ((2 : ℝ) / 3)) x := by
  have hcomb := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hx.ne')).sub
    ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hx.ne')).const_mul 2)).add
    (Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 3) (Or.inl hx.ne'))
  have hev : (fun t ↦ radialBiotFun 1 cgWitnessH t) =ᶠ[𝓝 x]
      fun t ↦ t ^ ((1 : ℝ) / 3) - 2 * t ^ (-(1 : ℝ) / 3) + t ^ ((5 : ℝ) / 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using radialBiotFun_cgWitnessH ht
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by norm_num,
    show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num,
    show (5 : ℝ) / 3 - 1 = (2 : ℝ) / 3 by norm_num]
  ring

/-- Non-vacuity witness verifying all hypotheses and conclusions of both directions of the radial
Rivlin solvability criterion on the concrete Ciarlet–Geymonat volumetric function
`h(x) = -log x + (1 / 2) * (x ^ 2 - 2 * log x - 1)` with `μ = 1`. -/
theorem witness_radialBiot_ciarletGeymonat :
    ∃ h : ℝ → ℝ, ConvexOn ℝ (Set.Ioi (0 : ℝ)) h ∧ DifferentiableOn ℝ h (Set.Ioi (0 : ℝ)) ∧
      neoHookeBiotStress 1 h 1 = 0 ∧
      DifferentiableOn ℝ (radialBiotFun 1 h) (Set.Ioi (0 : ℝ)) ∧
      (∀ x > 0, 0 < deriv (radialBiotFun 1 h) x) ∧
      Tendsto (radialBiotFun 1 h) (𝓝[>] (0 : ℝ)) atBot ∧
      Tendsto (radialBiotFun 1 h) atTop atTop ∧
      (∀ α : ℝ, ∃! β : ℝ,
        0 < β ∧ neoHookeBiotStress 1 h (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = α • 1) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) cgWitnessH :=
    (strictConvexOn_log_quad zero_lt_one (by norm_num)).convexOn
  have hdiff_h : DifferentiableOn ℝ cgWitnessH (Set.Ioi (0 : ℝ)) :=
    fun _ hx ↦ (hasDerivAt_cgWitnessH hx).differentiableAt.differentiableWithinAt
  have hfree : neoHookeBiotStress 1 cgWitnessH 1 = 0 := by
    rw [neoHookeBiotStress_one_eq_zero_iff, (hasDerivAt_cgWitnessH zero_lt_one).deriv]; norm_num
  have hdiff_r : DifferentiableOn ℝ (radialBiotFun 1 cgWitnessH) (Set.Ioi (0 : ℝ)) :=
    fun _ hx ↦ (hasDerivAt_radialBiotFun_cgWitnessH hx).differentiableAt.differentiableWithinAt
  have hpos_r : ∀ x > 0, 0 < deriv (radialBiotFun 1 cgWitnessH) x := fun x hx ↦ by
    rw [(hasDerivAt_radialBiotFun_cgWitnessH hx).deriv]
    have := Real.rpow_pos_of_pos hx (-(2 : ℝ) / 3)
    have := Real.rpow_pos_of_pos hx (-(4 : ℝ) / 3)
    have := Real.rpow_pos_of_pos hx ((2 : ℝ) / 3)
    positivity
  have hlim0 : Tendsto (radialBiotFun 1 cgWitnessH) (𝓝[>] (0 : ℝ)) atBot := by
    refine Filter.tendsto_atBot.mpr fun b ↦ ?_
    have hsub : Tendsto (fun x : ℝ ↦ (x ^ ((1 : ℝ) / 3))⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_,
        Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ Real.rpow_pos_of_pos hx _⟩)
      simpa only [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3)
          (Or.inr (by norm_num))).continuousWithinAt.tendsto
    have hlt_inv : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) atTop := by
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [← Real.rpow_neg hx.le]; congr 1; ring
    filter_upwards [hlt_inv.eventually (Filter.eventually_ge_atTop ((2 - b) / 2)),
      Ioo_mem_nhdsGT zero_lt_one] with x hx_ge ⟨hx_pos, hx_lt⟩
    rw [radialBiotFun_cgWitnessH hx_pos]
    linarith [Real.rpow_le_one hx_pos.le hx_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 3),
      Real.rpow_le_one hx_pos.le hx_lt.le (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  have hlimTop : Tendsto (radialBiotFun 1 cgWitnessH) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3)).eventually
      (Filter.eventually_ge_atTop (b + 2)),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx_ge hx_one
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_one
    rw [radialBiotFun_cgWitnessH hx_pos]
    have h2 : x ^ (-(1 : ℝ) / 3) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hx_one (by norm_num : -(1 : ℝ) / 3 ≤ 0)
    linarith [Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 3)]
  exact ⟨cgWitnessH, hconv, hdiff_h, hfree, hdiff_r, hpos_r, hlim0, hlimTop,
    (existsUnique_radial_of_deriv_pos hdiff_r hpos_r hlim0 hlimTop).2.2⟩

end NonVacuityWitness

end Papers.arxiv_2408_03821
