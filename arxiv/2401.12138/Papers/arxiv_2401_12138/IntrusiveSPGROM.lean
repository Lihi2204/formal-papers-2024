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

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2401_12138.FOMAndIntrusiveROM

/-!
# Intrusive Structure-Preserving Galerkin (SP-G) Reduced-Order Models

Formalization of Section 2.2 (`\label{ss:intrusiveROM}`, `\eqref{eq:ham_rom}`, lines 413–441)
of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator
Inference: Data-Driven Reduced-Order Models for Equations with Gradient Structure*
(`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Intrusive *SP-G* ROM (`\eqref{eq:ham_rom}`)**:
  `Papers.«arxiv-2401.12138».reducedOperator`, `Papers.«arxiv-2401.12138».reducedH`,
  `Papers.«arxiv-2401.12138».reducedGradH`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_reducedH`,
  `Papers.«arxiv-2401.12138».continuous_reducedGradH`,
  `Papers.«arxiv-2401.12138».contDiff_reducedH`,
  `Papers.«arxiv-2401.12138».reducedOperator_skewSymm`,
  `Papers.«arxiv-2401.12138».reducedOperator_isNegSemidef`,
  `Papers.«arxiv-2401.12138».reducedOperator_neg_posSemidef`,
  `Papers.«arxiv-2401.12138».reducedOperator_isNegDef`,
  `Papers.«arxiv-2401.12138».reducedOperator_neg_posDef`,
  `Papers.«arxiv-2401.12138».reducedOperator_isNegDef_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».reducedOperator_neg_posDef_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».spg_H_eq_H_of_skewSymm`,
  `Papers.«arxiv-2401.12138».spg_H_antitoneOn_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».spg_H_le_H_of_isNegSemidef`,
  `Papers.«arxiv-2401.12138».spg_H_lt_H_of_isNegDef`,
  `Papers.«arxiv-2401.12138».spg_H_lt_H_of_isNegDef_of_continuous`,
  `Papers.«arxiv-2401.12138».reducedH_proj_initial`,
  `Papers.«arxiv-2401.12138».reducedH_proj_initial_eq_of_mem_range`,
  `Papers.«arxiv-2401.12138».affineAnsatz_shifted_initial`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{ss:intrusiveROM}`,
  `\eqref{eq:ham_rom}` and initial-energy remark (lines 418–436): `reducedOperator`, `reducedH`,
  `reducedGradH`, `hasFDerivAt_reducedH`, `reducedOperator_skewSymm`,
  `reducedOperator_isNegSemidef`, `reducedOperator_isNegDef`, `spg_H_eq_H_of_skewSymm`,
  `spg_H_le_H_of_isNegSemidef`, `spg_H_lt_H_of_isNegDef`, `spg_H_lt_H_of_isNegDef_of_continuous`,
  `reducedH_proj_initial`, `reducedH_proj_initial_eq_of_mem_range`, `affineAnsatz_shifted_initial`.

## Formalization notes

None.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Intrusive SP-G Reduced-Order Model and Structure Preservation -/

/-- Reduced Hamiltonian `H_r(y_r) = H(Φ y_r)`. -/
def reducedH {n r : Type*} [Fintype r] (H : (n → ℝ) → ℝ) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : ℝ :=
  H (Phi *ᵥ yr)

/-- Definitional expansion of `reducedH`. -/
theorem reducedH_def {n r : Type*} [Fintype r] (H : (n → ℝ) → ℝ) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : reducedH H Phi yr = H (Phi *ᵥ yr) := by
  rfl

section IntrusiveSPGROM

variable {n r : Type*} [Fintype n]

/-- Congruence-reduced operator `\widetilde{D}_r = Φᵀ D Φ` of the intrusive *SP-G* ROM. -/
def reducedOperator (Phi : Matrix n r ℝ) (D : Matrix n n ℝ) : Matrix r r ℝ :=
  Phiᵀ * D * Phi

/-- Definitional expansion of `reducedOperator`. -/
theorem reducedOperator_def (Phi : Matrix n r ℝ) (D : Matrix n n ℝ) :
    reducedOperator Phi D = Phiᵀ * D * Phi := by
  rfl

/-- Quadratic-form identity for the congruence-reduced operator:
`zr ⬝ᵥ reducedOperator Phi D *ᵥ wr = (Phi *ᵥ zr) ⬝ᵥ D *ᵥ (Phi *ᵥ wr)`. -/
theorem dotProduct_mulVec_reducedOperator [Fintype r] (Phi : Matrix n r ℝ) (D : Matrix n n ℝ)
    (zr wr : r → ℝ) :
    zr ⬝ᵥ reducedOperator Phi D *ᵥ wr = (Phi *ᵥ zr) ⬝ᵥ D *ᵥ (Phi *ᵥ wr) := by
  rw [reducedOperator_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Reduced gradient `\nabla_{y_r} H_r(y_r) = Φᵀ \nabla_y H(Φ y_r)`. -/
def reducedGradH [Fintype r] (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : r → ℝ :=
  Phiᵀ *ᵥ gradH (Phi *ᵥ yr)

/-- Definitional expansion of `reducedGradH`. -/
theorem reducedGradH_def [Fintype r] (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ)
    (yr : r → ℝ) : reducedGradH gradH Phi yr = Phiᵀ *ᵥ gradH (Phi *ᵥ yr) := by
  rfl

/-- Chain rule for `reducedH`: if `H` has gradient `gradH (Phi *ᵥ yr)` at `Phi *ᵥ yr`, then
`reducedH H Phi` has gradient `reducedGradH gradH Phi yr` at `yr`. -/
theorem hasFDerivAt_reducedH [Fintype r] {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    (Phi : Matrix n r ℝ) (yr : r → ℝ)
    (hH : HasFDerivAt H (Dynamics.dotProductCLM (gradH (Phi *ᵥ yr))) (Phi *ᵥ yr)) :
    HasFDerivAt (reducedH H Phi) (Dynamics.dotProductCLM (reducedGradH gradH Phi yr)) yr :=
  Dynamics.hasFDerivAt_comp_mulVec Phi yr hH

/-- Continuity of the reduced gradient `reducedGradH gradH Phi` when `gradH` is continuous. -/
theorem continuous_reducedGradH [Fintype r] {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Continuous gradH) (Phi : Matrix n r ℝ) :
    Continuous (reducedGradH gradH Phi) :=
  Dynamics.continuous_reduced_gradH hgrad Phi

/-- Preservation of `C^k` smoothness for `reducedH H Phi`. -/
theorem contDiff_reducedH [Fintype r] {k : WithTop ℕ∞} {H : (n → ℝ) → ℝ} (hH : ContDiff ℝ k H)
    (Phi : Matrix n r ℝ) : ContDiff ℝ k (reducedH H Phi) :=
  Dynamics.contDiff_reduced_H hH Phi

/-- Skew-symmetry is preserved by congruence reduction:
if `Dᵀ = -D`, then `(reducedOperator Phi D)ᵀ = -reducedOperator Phi D`. -/
theorem reducedOperator_skewSymm {D : Matrix n n ℝ} (hD : Dᵀ = -D) (Phi : Matrix n r ℝ) :
    (reducedOperator Phi D)ᵀ = -reducedOperator Phi D :=
  Dynamics.congruence_skewSymm hD Phi

/-- Negative semi-definiteness is preserved by congruence reduction for any `Phi`. -/
theorem reducedOperator_isNegSemidef [Fintype r] {D : Matrix n n ℝ} (hD : IsNegSemidef D)
    (Phi : Matrix n r ℝ) : IsNegSemidef (reducedOperator Phi D) :=
  isNegSemidef_iff.mpr fun v ↦ by
    rw [dotProduct_mulVec_reducedOperator]
    exact isNegSemidef_iff.mp hD (Phi *ᵥ v)

/-- Symmetric negative semi-definiteness `(-D).PosSemidef` is preserved by congruence reduction. -/
theorem reducedOperator_neg_posSemidef [Finite r] {D : Matrix n n ℝ} (hD : (-D).PosSemidef)
    (Phi : Matrix n r ℝ) : (-reducedOperator Phi D).PosSemidef := by
  have hneg : -reducedOperator Phi D = Phiᵀ * (-D) * Phi := by
    rw [reducedOperator_def, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact Dynamics.congruence_posSemidef hD Phi

/-- Negative definiteness is preserved by congruence reduction when `Phi` has full column rank
(`Function.Injective Phi.mulVec`). -/
theorem reducedOperator_isNegDef [Fintype r] {D : Matrix n n ℝ} (hD : IsNegDef D)
    {Phi : Matrix n r ℝ} (hPhi : Function.Injective Phi.mulVec) :
    IsNegDef (reducedOperator Phi D) :=
  isNegDef_iff.mpr fun v hv ↦ by
    rw [dotProduct_mulVec_reducedOperator]
    exact isNegDef_iff.mp hD (Phi *ᵥ v) fun hzero ↦
      hv (hPhi (hzero.trans (mulVec_zero Phi).symm))

/-- Symmetric negative definiteness `(-D).PosDef` is preserved by congruence reduction when `Phi`
has full column rank (`Function.Injective Phi.mulVec`). -/
theorem reducedOperator_neg_posDef [Fintype r] {D : Matrix n n ℝ} (hD : (-D).PosDef)
    {Phi : Matrix n r ℝ} (hPhi : Function.Injective Phi.mulVec) :
    (-reducedOperator Phi D).PosDef := by
  have hneg : -reducedOperator Phi D = Phiᵀ * (-D) * Phi := by
    rw [reducedOperator_def, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact Dynamics.congruence_posDef hD hPhi

/-- Negative definiteness is preserved by congruence reduction under an orthonormal basis
`Matrix.IsQOrthonormal 1 Phi`. -/
theorem reducedOperator_isNegDef_of_isQOrthonormal [Fintype r] [DecidableEq n] [DecidableEq r]
    {D : Matrix n n ℝ} (hD : IsNegDef D) {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) :
    IsNegDef (reducedOperator Phi D) :=
  reducedOperator_isNegDef hD hPhi.mulVec_injective

/-- Symmetric negative definiteness `(-D).PosDef` is preserved by congruence reduction under an
orthonormal basis `Matrix.IsQOrthonormal 1 Phi`. -/
theorem reducedOperator_neg_posDef_of_isQOrthonormal [Finite r] [DecidableEq n] [DecidableEq r]
    {D : Matrix n n ℝ} (hD : (-D).PosDef) {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) :
    (-reducedOperator Phi D).PosDef := by
  have := Fintype.ofFinite r
  exact reducedOperator_neg_posDef hD hPhi.mulVec_injective

/-- *SP-G* ROM energy conservation: when `Dᵀ = -D`, any *SP-G* ROM trajectory conserves
`reducedH H Phi`. -/
theorem spg_H_eq_H_of_skewSymm [Fintype r] {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr
      (Set.uIcc t₁ t₂)) :
    reducedH H Phi (yr t₂) = reducedH H Phi (yr t₁) :=
  H_eq_H_of_skewSymm (reducedOperator_skewSymm hD Phi)
    (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z))) htraj

/-- *SP-G* ROM energy monotonicity on convex sets: when `IsNegSemidef D`,
`t ↦ reducedH H Phi (yr t)` is antitone along any *SP-G* ROM trajectory on `s`. -/
theorem spg_H_antitoneOn_of_isNegSemidef [Fintype r] {D : Matrix n n ℝ} (hD : IsNegSemidef D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr s) :
    AntitoneOn (fun t ↦ reducedH H Phi (yr t)) s :=
  H_antitoneOn_of_isNegSemidef (reducedOperator_isNegSemidef hD Phi) hs
    (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z))) htraj

/-- *SP-G* ROM energy decay: when `IsNegSemidef D` and `t₁ ≤ t₂`,
`reducedH H Phi (yr t₂) ≤ reducedH H Phi (yr t₁)`. -/
theorem spg_H_le_H_of_isNegSemidef [Fintype r] {D : Matrix n n ℝ} (hD : IsNegSemidef D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} (Phi : Matrix n r ℝ) {yr : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr
      (Set.Icc t₁ t₂)) :
    reducedH H Phi (yr t₂) ≤ reducedH H Phi (yr t₁) :=
  H_le_H_of_isNegSemidef (reducedOperator_isNegSemidef hD Phi) ht
    (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z))) htraj

/-- *SP-G* ROM strict energy decrease when `IsNegDef D`, `Phi` has injective column action, and
`reducedGradH` does not vanish on `[t₁, t₂]`. -/
theorem spg_H_lt_H_of_isNegDef [Fintype r] {D : Matrix n n ℝ} (hD : IsNegDef D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {Phi : Matrix n r ℝ}
    (hPhi : Function.Injective Phi.mulVec) {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr
      (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, reducedGradH gradH Phi (yr t) ≠ 0) :
    reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁) :=
  H_lt_H_of_isNegDef (reducedOperator_isNegDef hD hPhi) ht
    (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z))) htraj hgrad

/-- *SP-G* ROM strict energy decrease under continuous non-identically-zero reduced gradient. -/
theorem spg_H_lt_H_of_isNegDef_of_continuous [Fintype r] {D : Matrix n n ℝ} (hD : IsNegDef D)
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {Phi : Matrix n r ℝ}
    (hPhi : Function.Injective Phi.mulVec) {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi D) (reducedGradH gradH Phi) yr
      (Set.Icc t₁ t₂))
    (hcont : ContinuousOn (fun t ↦ reducedGradH gradH Phi (yr t)) (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH gradH Phi (yr t) ≠ 0) :
    reducedH H Phi (yr t₂) < reducedH H Phi (yr t₁) :=
  H_lt_H_of_isNegDef_of_continuous (reducedOperator_isNegDef hD hPhi) ht
    (fun z ↦ hasFDerivAt_reducedH Phi z (hH (Phi *ᵥ z))) htraj hcont hne

/-- Initial energy identity for the projected initial condition `yr(t₀) = Φᵀ y₀`:
`reducedH H Phi (Phiᵀ *ᵥ y₀) = H ((Phi * Phiᵀ) *ᵥ y₀)`. -/
theorem reducedH_proj_initial [Fintype r] (H : (n → ℝ) → ℝ) (Phi : Matrix n r ℝ) (y₀ : n → ℝ) :
    reducedH H Phi (Phiᵀ *ᵥ y₀) = H ((Phi * Phiᵀ) *ᵥ y₀) := by
  rw [reducedH_def, mulVec_mulVec]

/-- When `Phi` is orthonormal (`IsQOrthonormal 1 Phi`) and `y₀` lies in `range Phi`,
the projected initial reduced energy matches `H y₀` exactly. -/
theorem reducedH_proj_initial_eq_of_mem_range [Fintype r] [DecidableEq n] [DecidableEq r]
    (H : (n → ℝ) → ℝ) {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) {y₀ : n → ℝ}
    (hrange : ∃ z : r → ℝ, y₀ = Phi *ᵥ z) :
    reducedH H Phi (Phiᵀ *ᵥ y₀) = H y₀ := by
  obtain ⟨z, rfl⟩ := hrange
  have hId : Phiᵀ * Phi = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def (1 : Matrix n n ℝ) Phi).mp hPhi
  rw [reducedH_def, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hId, Matrix.mul_one]

end IntrusiveSPGROM

/-- Using `y₀` as the centering trajectory gives exact initial state recovery
`affineAnsatz y₀ Phi 0 = y₀` (and hence exact initial energy `H (affineAnsatz y₀ Phi 0) = H y₀`). -/
theorem affineAnsatz_shifted_initial {n r : Type*} [Fintype r] (y₀ : n → ℝ)
    (Phi : Matrix n r ℝ) : affineAnsatz y₀ Phi 0 = y₀ :=
  affineAnsatz_zero_right y₀ Phi

end Papers.arxiv_2401_12138
