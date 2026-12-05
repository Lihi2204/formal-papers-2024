module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Kjellqvist, Anders Rantzer, "Output
   Feedback Minimax Adaptive Control", arXiv:2409.04115 (v1), https://arxiv.org/abs/2409.04115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Topology.Instances.Matrix

/-!
# Definitions for Minimax Adaptive Control and Dynamic Programming

Core carriers, quadratic forms, Schur-complement admissibility conditions, the principal minimax
control problem with known linear dynamics and uncertain quadratic objective (`Problem 1`), causal
control policies, information state updates, Bellman operators, and value iteration for
`arXiv:2409.04115v1`.

## Main declarations

- `vecQuadForm`, `quadForm₃`, `schurComplementDD`, `IsAdmissibleHessian`.
- `PrincipalProblem`, `CausalPolicy`, `principalState`, `principalControl`, `infoStep`,
  `infoState`, `principalCost`, `principalWorstCost`, `principalValue`.
- `ValueFun`, `BoundedInfo`, `valueInit`, `bellmanPolicyOp`, `bellmanOp`, `valueIter`,
  `valueLimit`, `feedbackCausalPolicy`.
- `quadForm₃_completion`, `iSup_quadForm₃_eq`, `iSup_quadForm₃_nonneg`,
  `principalState_eq_stateRollout`, `bellmanOp_mono`, `valueInit_le_bellmanPolicyOp`.

## Source correspondence

Corresponds to `tex/notation.tex` and
`tex/known_dynamics.tex` (`\label{prob:known_dynamics}`, equations
`\eqref{eq:known_dynamics:Q_constraints}`–`\eqref{eq:known_dynamics:policy}`). Source
discrepancies: None.
-/

@[expose] public section

open Matrix PaperLib
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

/-! ## Quadratic Forms and Schur Complement Admissibility -/

section VecQuadForm

variable {ι : Type*} [Fintype ι]

/-- Real quadratic form `σ_H(v) = v ⬝ᵥ (H *ᵥ v)` associated with a square matrix `H`. -/
def vecQuadForm (H : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (H *ᵥ v)

theorem vecQuadForm_def (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecQuadForm H v = v ⬝ᵥ (H *ᵥ v) := rfl

@[simp] theorem vecQuadForm_zero (H : Matrix ι ι ℝ) : vecQuadForm H 0 = 0 := by
  simp [vecQuadForm]

@[simp] theorem vecQuadForm_zero_mat (v : ι → ℝ) : vecQuadForm (0 : Matrix ι ι ℝ) v = 0 := by
  simp [vecQuadForm]

@[simp] theorem vecQuadForm_add_mat (H₁ H₂ : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecQuadForm (H₁ + H₂) v = vecQuadForm H₁ v + vecQuadForm H₂ v := by
  simp [vecQuadForm, add_mulVec, dotProduct_add]

@[simp] theorem vecQuadForm_smul_mat (c : ℝ) (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecQuadForm (c • H) v = c * vecQuadForm H v := by
  simp [vecQuadForm, smul_mulVec]

@[simp] theorem vecQuadForm_neg_mat (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecQuadForm (-H) v = -vecQuadForm H v := by
  simp [vecQuadForm, neg_mulVec]

@[simp] theorem vecQuadForm_sub_mat (H₁ H₂ : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecQuadForm (H₁ - H₂) v = vecQuadForm H₁ v - vecQuadForm H₂ v := by
  simp [vecQuadForm, sub_mulVec, dotProduct_sub]

/-- A positive semidefinite matrix induces a nonnegative quadratic form. -/
theorem vecQuadForm_nonneg_of_posSemidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (v : ι → ℝ) :
    0 ≤ vecQuadForm H v := by
  simpa only [vecQuadForm, star_trivial] using hH.dotProduct_mulVec_nonneg v

/-- A positive definite matrix induces a strictly positive quadratic form on nonzero vectors. -/
theorem vecQuadForm_pos_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < vecQuadForm H v := by
  simpa only [vecQuadForm, star_trivial] using hH.dotProduct_mulVec_pos hv

/-- Loewner dominance `H₁ ≼ H₂` implies pointwise dominance of quadratic forms. -/
theorem vecQuadForm_le_of_posSemidef_sub {H₁ H₂ : Matrix ι ι ℝ}
    (hH : (H₂ - H₁).PosSemidef) (v : ι → ℝ) :
    vecQuadForm H₁ v ≤ vecQuadForm H₂ v := by
  have h := vecQuadForm_nonneg_of_posSemidef hH v
  rw [vecQuadForm_sub_mat] at h
  linarith

/-- Congruence identity `σ_{Mᵀ H M}(v) = σ_H(M v)`. -/
theorem vecQuadForm_transpose_mul_mul {κ : Type*} [Fintype κ]
    (M : Matrix κ ι ℝ) (H : Matrix κ κ ℝ) (v : ι → ℝ) :
    vecQuadForm (Mᵀ * H * M) v = vecQuadForm H (M *ᵥ v) := by
  simp only [vecQuadForm, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec v Mᵀ (H *ᵥ (M *ᵥ v)), vecMul_transpose]

/-- Continuity of `H ↦ vecQuadForm H v` for a fixed vector `v`. -/
theorem continuous_vecQuadForm (v : ι → ℝ) :
    Continuous (fun H : Matrix ι ι ℝ ↦ vecQuadForm H v) := by
  unfold vecQuadForm mulVec dotProduct
  fun_prop

/-- Continuity of `v ↦ vecQuadForm H v` for a fixed matrix `H`. -/
theorem continuous_vecQuadForm_vec (H : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ vecQuadForm H v) := by
  unfold vecQuadForm mulVec dotProduct
  fun_prop

end VecQuadForm

section QuadForm₃

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD]

/-- Three-block quadratic form `σ_H(z, u, d)` on `(ιZ ⊕ ιU) ⊕ ιD`. -/
def quadForm₃ (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) : ℝ :=
  vecQuadForm H (Sum.elim (Sum.elim z u) d)

theorem quadForm₃_def (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    quadForm₃ H z u d = vecQuadForm H (Sum.elim (Sum.elim z u) d) := rfl

@[simp] theorem quadForm₃_add_mat
    (H₁ H₂ : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    quadForm₃ (H₁ + H₂) z u d = quadForm₃ H₁ z u d + quadForm₃ H₂ z u d :=
  vecQuadForm_add_mat H₁ H₂ _

@[simp] theorem quadForm₃_smul_mat (c : ℝ)
    (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    quadForm₃ (c • H) z u d = c * quadForm₃ H z u d :=
  vecQuadForm_smul_mat c H _

/-- Continuity of `H ↦ quadForm₃ H z u d` for fixed `(z, u, d)`. -/
theorem continuous_quadForm₃_mat (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    Continuous (fun H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ ↦ quadForm₃ H z u d) :=
  continuous_vecQuadForm _

/-- Joint continuity of `(z, u, d) ↦ quadForm₃ H z u d` for fixed `H`. -/
theorem continuous_quadForm₃_vec (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    Continuous (fun p : (ιZ → ℝ) × (ιU → ℝ) × (ιD → ℝ) ↦ quadForm₃ H p.1 p.2.1 p.2.2) := by
  have hmap : Continuous (fun p : (ιZ → ℝ) × (ιU → ℝ) × (ιD → ℝ) ↦
      Sum.elim (Sum.elim p.1 p.2.1) p.2.2) := by
    refine continuous_pi fun x ↦ ?_
    rcases x with (iz | iu) | id
    · exact (continuous_apply iz).comp continuous_fst
    · exact (continuous_apply iu).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply id).comp (continuous_snd.comp continuous_snd)
  exact (continuous_vecQuadForm_vec H).comp hmap

/-- Block expansion of `quadForm₃ H z u d` along `((ιZ ⊕ ιU) ⊕ ιD)`. -/
theorem quadForm₃_eq_fromBlocks (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    quadForm₃ H z u d =
      Sum.elim z u ⬝ᵥ (H.toBlocks₁₁ *ᵥ Sum.elim z u) +
        Sum.elim z u ⬝ᵥ (H.toBlocks₁₂ *ᵥ d) +
        d ⬝ᵥ (H.toBlocks₂₁ *ᵥ Sum.elim z u) +
        d ⬝ᵥ (H.toBlocks₂₂ *ᵥ d) := by
  simp only [quadForm₃, vecQuadForm]
  have hH : H = fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ :=
    (fromBlocks_toBlocks H).symm
  have helim : ∀ (x₁ x₂ : ιZ ⊕ ιU → ℝ) (y₁ y₂ : ιD → ℝ),
      Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := fun x₁ x₂ y₁ y₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  conv_lhs => rw [hH, fromBlocks_mulVec, helim]
  simp only [dotProduct_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

end QuadForm₃

section SchurHelpers

variable {ιZ ιU ιD : Type*}

private lemma isSymm_toBlocks₂₂ {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : H.IsSymm) : H.toBlocks₂₂.IsSymm := by
  ext i j
  exact hH.apply (Sum.inr i) (Sum.inr j)

private lemma toBlocks₁₂_eq_transpose_toBlocks₂₁
    {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ} (hH : H.IsSymm) :
    H.toBlocks₁₂ = H.toBlocks₂₁ᵀ := by
  ext i j
  exact (hH.apply (Sum.inl i) (Sum.inr j)).symm

end SchurHelpers

section SchurDefs

variable {ιZ ιU ιD : Type*} [Fintype ιD] [DecidableEq ιD]

/-- Schur complement `H / H^{dd}` of the `d`-block in a `(z, u, d)` block matrix `H`. -/
noncomputable def schurComplementDD (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ :=
  H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁

theorem schurComplementDD_def (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    schurComplementDD H = H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁ := rfl

/-- Admissibility conditions (`\eqref{eq:known_dynamics:Q_constraints}`) for a stage-cost Hessian
`H ∈ \mathbb{S}^{n_z + n_u + n_d}`: symmetry, `H^{dd} ≺ 0`, `H / H^{dd} ⪰ 0`, and
`[H / H^{dd}]^{uu} ≻ 0`. -/
structure IsAdmissibleHessian (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) : Prop where
  /-- Symmetry of `H`. -/
  isSymm : H.IsSymm
  /-- Negative definiteness `H^{dd} ≺ 0` of the disturbance block. -/
  dd_negDef : (-H.toBlocks₂₂).PosDef
  /-- Positive semidefiniteness `H / H^{dd} ⪰ 0` of the Schur complement. -/
  schur_posSemidef : (schurComplementDD H).PosSemidef
  /-- Strict positive definiteness `[H / H^{dd}]^{uu} ≻ 0` of the control Schur block. -/
  schur_uu_posDef : (schurComplementDD H).toBlocks₂₂.PosDef

theorem isAdmissibleHessian_iff (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    IsAdmissibleHessian H ↔
      H.IsSymm ∧ (-H.toBlocks₂₂).PosDef ∧ (schurComplementDD H).PosSemidef ∧
        (schurComplementDD H).toBlocks₂₂.PosDef :=
  ⟨fun h ↦ ⟨h.isSymm, h.dd_negDef, h.schur_posSemidef, h.schur_uu_posDef⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end SchurDefs

section SchurCompletion

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- Exact Schur-complement completion of squares in `d` for `quadForm₃ H z u d` when `H` is
symmetric and `H^{dd} ≺ 0`. -/
theorem quadForm₃_completion {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : H.IsSymm) (hdd : (-H.toBlocks₂₂).PosDef)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    let v := Sum.elim z u
    let dStar := -(H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v))
    quadForm₃ H z u d =
      vecQuadForm (schurComplementDD H) v -
        vecQuadForm (-H.toBlocks₂₂) (d - dStar) := by
  intro v dStar
  have hu : IsUnit H.toBlocks₂₂ := by
    have hu' : IsUnit (-H.toBlocks₂₂) := hdd.isUnit
    simpa using hu'.neg
  have hdet : IsUnit H.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hu
  have hinv_mul : H.toBlocks₂₂ * H.toBlocks₂₂⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h12 : H.toBlocks₁₂ = H.toBlocks₂₁ᵀ := toBlocks₁₂_eq_transpose_toBlocks₂₁ hH
  rw [quadForm₃_eq_fromBlocks]
  change v ⬝ᵥ (H.toBlocks₁₁ *ᵥ v) + v ⬝ᵥ (H.toBlocks₁₂ *ᵥ d) +
      d ⬝ᵥ (H.toBlocks₂₁ *ᵥ v) + d ⬝ᵥ (H.toBlocks₂₂ *ᵥ d) =
    vecQuadForm (schurComplementDD H) v - vecQuadForm (-H.toBlocks₂₂) (d - dStar)
  simp only [vecQuadForm, schurComplementDD, sub_mulVec, dotProduct_sub, neg_mulVec,
    dotProduct_neg, dStar, sub_neg_eq_add, mulVec_add, dotProduct_add, add_dotProduct]
  have h1 : v ⬝ᵥ ((H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁) *ᵥ v) =
      (H.toBlocks₂₁ *ᵥ v) ⬝ᵥ (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h12, dotProduct_mulVec,
      vecMul_transpose]
  have h2 : v ⬝ᵥ (H.toBlocks₁₂ *ᵥ d) = d ⬝ᵥ (H.toBlocks₂₁ *ᵥ v) := by
    rw [h12, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h3 : d ⬝ᵥ (H.toBlocks₂₂ *ᵥ (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v))) =
      d ⬝ᵥ (H.toBlocks₂₁ *ᵥ v) := by
    rw [mulVec_mulVec, hinv_mul, one_mulVec]
  have h4 : (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) ⬝ᵥ (H.toBlocks₂₂ *ᵥ d) =
      d ⬝ᵥ (H.toBlocks₂₁ *ᵥ v) := by
    rw [dotProduct_mulVec]
    have hsym : (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) ᵥ* H.toBlocks₂₂ =
        H.toBlocks₂₂ *ᵥ (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) := by
      rw [← mulVec_transpose, (isSymm_toBlocks₂₂ hH).eq]
    rw [hsym, mulVec_mulVec, hinv_mul, one_mulVec, dotProduct_comm]
  have h5 : (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) ⬝ᵥ
      (H.toBlocks₂₂ *ᵥ (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v))) =
      (H.toBlocks₂₁ *ᵥ v) ⬝ᵥ (H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ v)) := by
    rw [mulVec_mulVec (H.toBlocks₂₁ *ᵥ v) H.toBlocks₂₂ H.toBlocks₂₂⁻¹, hinv_mul, one_mulVec,
      dotProduct_comm]
  rw [h1, h2, h3, h4, h5]
  ring

/-- Upper bound `σ_H(z, u, d) ≤ σ_{H / H^{dd}}(z, u)` for any admissible Hessian `H`. -/
theorem quadForm₃_le_schur {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : IsAdmissibleHessian H) (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    quadForm₃ H z u d ≤ vecQuadForm (schurComplementDD H) (Sum.elim z u) := by
  rw [quadForm₃_completion hH.isSymm hH.dd_negDef]
  have hnn := vecQuadForm_nonneg_of_posSemidef hH.dd_negDef.posSemidef
    (d - -(H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ Sum.elim z u)))
  linarith

/-- Attainment of `σ_{H / H^{dd}}(z, u)` at the worst-case disturbance
`d⋆ = -(H^{dd})⁻¹ H^{d,(z,u)} (z, u)`. -/
theorem quadForm₃_at_argmaxD {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : IsAdmissibleHessian H) (z : ιZ → ℝ) (u : ιU → ℝ) :
    quadForm₃ H z u (-(H.toBlocks₂₂⁻¹ *ᵥ (H.toBlocks₂₁ *ᵥ Sum.elim z u))) =
      vecQuadForm (schurComplementDD H) (Sum.elim z u) := by
  rw [quadForm₃_completion hH.isSymm hH.dd_negDef]
  simp

/-- Exact maximization over `d` in `EReal`:
`⨆ d, σ_H(z, u, d) = σ_{H / H^{dd}}(z, u)`. -/
theorem iSup_quadForm₃_eq {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : IsAdmissibleHessian H) (z : ιZ → ℝ) (u : ιU → ℝ) :
    (⨆ d : ιD → ℝ, (quadForm₃ H z u d : EReal)) =
      (vecQuadForm (schurComplementDD H) (Sum.elim z u) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun d ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (quadForm₃_le_schur hH z u d)
  · rw [← quadForm₃_at_argmaxD hH z u]
    exact le_iSup (fun d ↦ (quadForm₃ H z u d : EReal)) _

/-- Nonnegativity `0 ≤ ⨆ d, σ_H(z, u, d)` for any admissible Hessian `H`. -/
theorem iSup_quadForm₃_nonneg {H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ}
    (hH : IsAdmissibleHessian H) (z : ιZ → ℝ) (u : ιU → ℝ) :
    0 ≤ ⨆ d : ιD → ℝ, (quadForm₃ H z u d : EReal) := by
  rw [iSup_quadForm₃_eq hH]
  exact EReal.coe_nonneg.mpr (vecQuadForm_nonneg_of_posSemidef hH.schur_posSemidef _)

end SchurCompletion

/-! ## Principal Problem (Problem 1), Causal Policies, and Value Iteration -/

section TrajectoryInfoState

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD]

/-- Cumulative quadratic cost / information state `r_t(H) = ∑_{s < t} σ_H(z_s, u_s, d_s)` along a
state-control-disturbance trajectory (`\eqref{eq:known_dynamics:r}`). -/
def infoState (z : ℕ → ιZ → ℝ) (u : ℕ → ιU → ℝ) (d : ℕ → ιD → ℝ)
    (t : ℕ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) : ℝ :=
  ∑ s ∈ Finset.range t, quadForm₃ H (z s) (u s) (d s)

theorem infoState_def (z : ℕ → ιZ → ℝ) (u : ℕ → ιU → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ)
    (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    infoState z u d t H = ∑ s ∈ Finset.range t, quadForm₃ H (z s) (u s) (d s) := rfl

@[simp] theorem infoState_zero (z : ℕ → ιZ → ℝ) (u : ℕ → ιU → ℝ) (d : ℕ → ιD → ℝ)
    (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    infoState z u d 0 H = 0 := by
  simp [infoState]

@[simp] theorem infoState_succ (z : ℕ → ιZ → ℝ) (u : ℕ → ιU → ℝ) (d : ℕ → ιD → ℝ)
    (t : ℕ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) :
    infoState z u d (t + 1) H = infoState z u d t H + quadForm₃ H (z t) (u t) (d t) := by
  simp [infoState, Finset.sum_range_succ]

end TrajectoryInfoState

section PrincipalProblem

/-- Principal minimax control problem (`Problem 1` / `\label{prob:known_dynamics}`): known linear
dynamics `z_{t+1} = Â z_t + B̂ u_t + Ĝ d_t` with compact nonempty uncertainty set `M` of
admissible stage-cost Hessians. -/
structure PrincipalProblem (ιZ ιU ιD : Type*) [Fintype ιZ] [Fintype ιU] [Fintype ιD]
    [DecidableEq ιD] where
  /-- Known state matrix `Â`. -/
  Ahat : Matrix ιZ ιZ ℝ
  /-- Known input matrix `B̂`. -/
  Bhat : Matrix ιZ ιU ℝ
  /-- Known disturbance matrix `Ĝ`. -/
  Ghat : Matrix ιZ ιD ℝ
  /-- Compact nonempty set `M` of admissible stage-cost Hessians. -/
  M : Set (Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
  /-- Nonemptiness of the model set `M`. -/
  nonempty_M : M.Nonempty
  /-- Compactness of the model set `M`. -/
  compact_M : IsCompact M
  /-- Every Hessian `H ∈ M` satisfies `\eqref{eq:known_dynamics:Q_constraints}`. -/
  admissible_M : ∀ H ∈ M, IsAdmissibleHessian H

/-- Causal control policy `μ_t(z_0^t, u_0^{t-1}, d_0^{t-1})`
(`\eqref{eq:known_dynamics:control_law}`). -/
abbrev CausalPolicy (ιZ ιU ιD : Type*) :=
  ∀ t : ℕ, (Fin (t + 1) → ιZ → ℝ) → (Fin t → ιU → ℝ) → (Fin t → ιD → ℝ) → (ιU → ℝ)

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- Joint state-control history `(z_0^t, u_0^{t-1})` generated by
`z_{t+1} = Â z_t + B̂ u_t + Ĝ d_t` and causal feedback `u_t = μ_t(z_0^t, u_0^{t-1}, d_0^{t-1})`. -/
def principalStepPair (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) :
    ∀ t : ℕ, (Fin (t + 1) → ιZ → ℝ) × (Fin t → ιU → ℝ)
  | 0 => (fun _ ↦ z₀, Fin.elim0)
  | t + 1 =>
    let prev := principalStepPair P μ z₀ d t
    let ut := μ t prev.1 prev.2 (fun i ↦ d i.1)
    let zNext := P.Ahat *ᵥ prev.1 (Fin.last t) + P.Bhat *ᵥ ut + P.Ghat *ᵥ d t
    (Fin.snoc prev.1 zNext, Fin.snoc prev.2 ut)

/-- State trajectory `z_t` for `Problem 1` generated by policy `μ` from `z₀` under `d`. -/
def principalState (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) : ιZ → ℝ :=
  (principalStepPair P μ z₀ d t).1 (Fin.last t)

/-- Control trajectory `u_t` for `Problem 1` generated by policy `μ` from `z₀` under `d`. -/
def principalControl (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) : ιU → ℝ :=
  (principalStepPair P μ z₀ d (t + 1)).2 (Fin.last t)

private lemma principalStepPair_fst_castSucc (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) (i : Fin (t + 1)) :
    (principalStepPair P μ z₀ d (t + 1)).1 i.castSucc =
      (principalStepPair P μ z₀ d t).1 i := by
  simp [principalStepPair, Fin.snoc_castSucc]

private lemma principalStepPair_snd_castSucc (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) (i : Fin t) :
    (principalStepPair P μ z₀ d (t + 1)).2 i.castSucc =
      (principalStepPair P μ z₀ d t).2 i := by
  simp [principalStepPair, Fin.snoc_castSucc]

private lemma principalStepPair_fst_eq (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) (i : Fin (t + 1)) :
    (principalStepPair P μ z₀ d t).1 i = principalState P μ z₀ d i.1 := by
  induction t with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [principalState]
    · rw [principalStepPair_fst_castSucc, ih j]; rfl

private lemma principalStepPair_snd_eq (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) (i : Fin t) :
    (principalStepPair P μ z₀ d t).2 i = principalControl P μ z₀ d i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [principalControl]
    · rw [principalStepPair_snd_castSucc, ih j]; rfl

@[simp] theorem principalState_zero (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) :
    principalState P μ z₀ d 0 = z₀ := rfl

@[simp] theorem principalState_succ (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) :
    principalState P μ z₀ d (t + 1) =
      P.Ahat *ᵥ principalState P μ z₀ d t +
        P.Bhat *ᵥ principalControl P μ z₀ d t + P.Ghat *ᵥ d t := by
  simp [principalState, principalControl, principalStepPair, Fin.snoc_last]

/-- Unfolding equation for `principalControl` in terms of `principalState` and `principalControl`
histories (`\eqref{eq:known_dynamics:control_law}`). -/
theorem principalControl_eq (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) :
    principalControl P μ z₀ d t =
      μ t (fun i ↦ principalState P μ z₀ d i.1)
          (fun i ↦ principalControl P μ z₀ d i.1)
          (fun i ↦ d i.1) := by
  have h1 : (principalStepPair P μ z₀ d t).1 = fun i ↦ principalState P μ z₀ d i.1 :=
    funext (principalStepPair_fst_eq P μ z₀ d t)
  have h2 : (principalStepPair P μ z₀ d t).2 = fun i ↦ principalControl P μ z₀ d i.1 :=
    funext (principalStepPair_snd_eq P μ z₀ d t)
  simp only [principalControl, principalStepPair, Fin.snoc_last, h1, h2]

/-- Bridge identifying `principalState` with the canonical `Dynamics.stateRollout` carrier. -/
theorem principalState_eq_stateRollout (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) :
    principalState P μ z₀ d =
      Dynamics.stateRollout (fun _ z p ↦ P.Ahat *ᵥ z + P.Bhat *ᵥ p.1 + P.Ghat *ᵥ p.2)
        z₀ (fun t ↦ (principalControl P μ z₀ d t, d t)) := by
  refine (Dynamics.isStateTrajectory_iff_eq_stateRollout _ _ _ _).mp ?_
  exact ⟨principalState_zero P μ z₀ d, fun t ↦ principalState_succ P μ z₀ d t⟩

/-- Strict causality of `(principalState, principalControl)` with respect to the disturbance `d`. -/
theorem principalState_congr_d (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) {d₁ d₂ : ℕ → ιD → ℝ} {t : ℕ} (hd : ∀ s < t, d₁ s = d₂ s) :
    (∀ s ≤ t, principalState P μ z₀ d₁ s = principalState P μ z₀ d₂ s) ∧
      (∀ s < t, principalControl P μ z₀ d₁ s = principalControl P μ z₀ d₂ s) := by
  induction t with
  | zero =>
    refine ⟨fun s hs ↦ ?_, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rfl
  | succ t ih =>
    have hd_t : ∀ s < t, d₁ s = d₂ s := fun s hs ↦ hd s (Nat.lt_succ_of_lt hs)
    obtain ⟨hz_le, hu_lt⟩ := ih hd_t
    have hu_t : principalControl P μ z₀ d₁ t = principalControl P μ z₀ d₂ t := by
      rw [principalControl_eq, principalControl_eq]
      congr 1
      · ext i j; exact congrFun (hz_le i.1 (Nat.lt_succ_iff.mp i.2)) j
      · ext i j; exact congrFun (hu_lt i.1 i.2) j
      · ext i j; exact congrFun (hd i.1 (Nat.lt_succ_of_lt i.2)) j
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rcases Nat.of_le_succ hs with h | rfl
      · exact hz_le s h
      · rw [principalState_succ, principalState_succ, hz_le t le_rfl, hu_t,
          hd t (Nat.lt_succ_self t)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
      · exact hu_lt s h
      · exact hu_t

/-- One-step information-state update `f(r, z, u, d)(H) = r(H) + σ_H(z, u, d)`. -/
def infoStep (P : PrincipalProblem ιZ ιU ιD) (r : P.M → ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) : P.M → ℝ :=
  fun H ↦ r H + quadForm₃ H.1 z u d

theorem infoStep_def (P : PrincipalProblem ιZ ιU ιD) (r : P.M → ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    infoStep P r z u d = fun H ↦ r H + quadForm₃ H.1 z u d := rfl

@[simp] theorem infoStep_apply (P : PrincipalProblem ιZ ιU ιD) (r : P.M → ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) (H : P.M) :
    infoStep P r z u d H = r H + quadForm₃ H.1 z u d := rfl

/-- Finite-horizon objective `\hat J_μ^N(z₀, H, d)` for `Problem 1`
(`\eqref{eq:known_dynamics:cost}`). -/
def principalCost (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (d : ℕ → ιD → ℝ) (N : ℕ) : ℝ :=
  infoState (principalState P μ z₀ d) (principalControl P μ z₀ d) d N H

theorem principalCost_def (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ)
    (d : ℕ → ιD → ℝ) (N : ℕ) :
    principalCost P μ z₀ H d N =
      ∑ t ∈ Finset.range N,
        quadForm₃ H (principalState P μ z₀ d t) (principalControl P μ z₀ d t) (d t) := rfl

@[simp] theorem principalCost_zero (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) (d : ℕ → ιD → ℝ) :
    principalCost P μ z₀ H d 0 = 0 := by
  simp [principalCost]

@[simp] theorem principalCost_succ (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) (d : ℕ → ιD → ℝ) (N : ℕ) :
    principalCost P μ z₀ H d (N + 1) =
      principalCost P μ z₀ H d N +
        quadForm₃ H (principalState P μ z₀ d N) (principalControl P μ z₀ d N) (d N) := by
  simp [principalCost]

/-- Worst-case infinite-horizon objective `\sup_{H ∈ M, d, N} \hat J_μ^N(z₀, H, d)` of a policy
`μ` for `Problem 1`. -/
noncomputable def principalWorstCost (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) : EReal :=
  ⨆ (H : P.M) (d : ℕ → ιD → ℝ) (N : ℕ), (principalCost P μ z₀ H.1 d N : EReal)

theorem principalWorstCost_def (P : PrincipalProblem ιZ ιU ιD) (μ : CausalPolicy ιZ ιU ιD)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P μ z₀ =
      ⨆ (H : P.M) (d : ℕ → ιD → ℝ) (N : ℕ), (principalCost P μ z₀ H.1 d N : EReal) := rfl

/-- Optimal minimax value `\inf_μ \sup_{H ∈ M, d, N} \hat J_μ^N(z₀, H, d)` of `Problem 1`. -/
noncomputable def principalValue (P : PrincipalProblem ιZ ιU ιD) (z₀ : ιZ → ℝ) : EReal :=
  ⨅ μ : CausalPolicy ιZ ιU ιD, principalWorstCost P μ z₀

theorem principalValue_def (P : PrincipalProblem ιZ ιU ιD) (z₀ : ιZ → ℝ) :
    principalValue P z₀ = ⨅ μ : CausalPolicy ιZ ιU ιD, principalWorstCost P μ z₀ := rfl

/-! ## Information-State Value Functions and Bellman Operators -/

/-- Extended-real value function on state-information-state pairs `(z, r)`. -/
abbrev ValueFun (P : PrincipalProblem ιZ ιU ιD) := (ιZ → ℝ) → (P.M → ℝ) → EReal

/-- Boundedness of an information state `r : P.M → ℝ`. -/
def BoundedInfo {P : PrincipalProblem ιZ ιU ιD} (r : P.M → ℝ) : Prop :=
  BddAbove (Set.range r) ∧ BddBelow (Set.range r)

theorem boundedInfo_iff {P : PrincipalProblem ιZ ιU ιD} (r : P.M → ℝ) :
    BoundedInfo r ↔ BddAbove (Set.range r) ∧ BddBelow (Set.range r) := Iff.rfl

/-- The zero information state is bounded. -/
theorem boundedInfo_zero (P : PrincipalProblem ιZ ιU ιD) :
    BoundedInfo (0 : P.M → ℝ) :=
  ⟨⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

/-- Any constant information state is bounded. -/
theorem boundedInfo_const (P : PrincipalProblem ιZ ιU ιD) (c : ℝ) :
    BoundedInfo (fun _ : P.M ↦ c) :=
  ⟨⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

/-- Shifting a bounded information state by a constant preserves boundedness. -/
theorem BoundedInfo.add_const {P : PrincipalProblem ιZ ιU ιD} {r : P.M → ℝ}
    (hr : BoundedInfo r) (c : ℝ) : BoundedInfo (fun H ↦ r H + c) := by
  obtain ⟨⟨u, hu⟩, ⟨l, hl⟩⟩ := hr
  refine ⟨⟨u + c, ?_⟩, ⟨l + c, ?_⟩⟩
  · rintro _ ⟨H, rfl⟩; exact add_le_add_left (hu ⟨H, rfl⟩) c
  · rintro _ ⟨H, rfl⟩; exact add_le_add_left (hl ⟨H, rfl⟩) c

/-- One-step information-state update `infoStep` preserves boundedness via compactness of `P.M`. -/
theorem BoundedInfo.infoStep {P : PrincipalProblem ιZ ιU ιD} {r : P.M → ℝ}
    (hr : BoundedInfo r) (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    BoundedInfo (infoStep P r z u d) := by
  obtain ⟨⟨u_r, hu_r⟩, ⟨l_r, hl_r⟩⟩ := hr
  have hcont : Continuous (fun H : P.M ↦ quadForm₃ H.1 z u d) :=
    (continuous_quadForm₃_mat z u d).comp continuous_subtype_val
  have : CompactSpace P.M := isCompact_iff_compactSpace.mp P.compact_M
  have hb_hi : BddAbove (Set.range fun H : P.M ↦ quadForm₃ H.1 z u d) :=
    (isCompact_range hcont).bddAbove
  have hb_lo : BddBelow (Set.range fun H : P.M ↦ quadForm₃ H.1 z u d) :=
    (isCompact_range hcont).bddBelow
  obtain ⟨u_q, hu_q⟩ := hb_hi
  obtain ⟨l_q, hl_q⟩ := hb_lo
  refine ⟨⟨u_r + u_q, ?_⟩, ⟨l_r + l_q, ?_⟩⟩
  · rintro _ ⟨H, rfl⟩; exact add_le_add (hu_r ⟨H, rfl⟩) (hu_q ⟨H, rfl⟩)
  · rintro _ ⟨H, rfl⟩; exact add_le_add (hl_r ⟨H, rfl⟩) (hl_q ⟨H, rfl⟩)

/-- Over a finite model set `P.M`, every information state `r : P.M → ℝ` is bounded. -/
theorem BoundedInfo.of_finite {P : PrincipalProblem ιZ ιU ιD} [Finite P.M] (r : P.M → ℝ) :
    BoundedInfo r :=
  ⟨Set.Finite.bddAbove (Set.finite_range r), Set.Finite.bddBelow (Set.finite_range r)⟩

/-- Terminal / base value function `V_0(z, r) = \sup_{H ∈ M} r(H)`
(`\eqref{eq:known_dynamics:value_iteration}`). -/
noncomputable def valueInit (P : PrincipalProblem ιZ ιU ιD) : ValueFun P :=
  fun _ r ↦ ⨆ H : P.M, (r H : EReal)

theorem valueInit_def (P : PrincipalProblem ιZ ιU ιD) :
    valueInit P = fun _ r ↦ ⨆ H : P.M, (r H : EReal) := rfl

@[simp] theorem valueInit_apply (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    valueInit P z r = ⨆ H : P.M, (r H : EReal) := rfl

/-- At the zero information state, `valueInit P z 0 = 0`. -/
theorem valueInit_zero (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) :
    valueInit P z 0 = 0 := by
  have : Nonempty P.M := P.nonempty_M.coe_sort
  simp [valueInit]

/-- On any bounded information state `r`, `valueInit P z r` equals the real supremum `⨆ H, r H`. -/
theorem valueInit_real (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) {r : P.M → ℝ}
    (hr : BoundedInfo r) :
    valueInit P z r = ((⨆ H : P.M, r H : ℝ) : EReal) := by
  have : Nonempty P.M := P.nonempty_M.coe_sort
  refine le_antisymm ?_ ?_
  · refine iSup_le fun H ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hr.1 H)
  · cases htop : valueInit P z r with
    | bot =>
      obtain ⟨H₀⟩ := ‹Nonempty P.M›
      have hle : (r H₀ : EReal) ≤ valueInit P z r :=
        le_iSup (fun H : P.M ↦ (r H : EReal)) H₀
      rw [htop] at hle
      exact absurd hle (by simp)
    | top => simp
    | coe y =>
      refine EReal.coe_le_coe_iff.mpr (ciSup_le fun H ↦ ?_)
      have hle : (r H : EReal) ≤ valueInit P z r :=
        le_iSup (fun H' : P.M ↦ (r H' : EReal)) H
      rw [htop] at hle
      exact EReal.coe_le_coe_iff.mp hle

/-- Fixed-action Bellman operator `B_u V(z, r) = \sup_d V(Â z + B̂ u + Ĝ d, f(r, z, u, d))`
(`\eqref{eq:known_dynamics:Bellman_u}`). -/
noncomputable def bellmanPolicyOp (P : PrincipalProblem ιZ ιU ιD)
    (u : ιU → ℝ) (V : ValueFun P) : ValueFun P :=
  fun z r ↦ ⨆ d : ιD → ℝ, V (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d)

theorem bellmanPolicyOp_def (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ) (V : ValueFun P) :
    bellmanPolicyOp P u V =
      fun z r ↦ ⨆ d : ιD → ℝ, V (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d) :=
  rfl

@[simp] theorem bellmanPolicyOp_apply (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ)
    (V : ValueFun P) (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanPolicyOp P u V z r =
      ⨆ d : ιD → ℝ, V (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d) :=
  rfl

/-- Minimax Bellman operator `B V(z, r) = \inf_u B_u V(z, r)`
(`\eqref{eq:known_dynamics:Bellman}`). -/
noncomputable def bellmanOp (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P) : ValueFun P :=
  fun z r ↦ ⨅ u : ιU → ℝ, bellmanPolicyOp P u V z r

theorem bellmanOp_def (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P) :
    bellmanOp P V = fun z r ↦ ⨅ u : ιU → ℝ, bellmanPolicyOp P u V z r := rfl

@[simp] theorem bellmanOp_apply (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P)
    (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanOp P V z r = ⨅ u : ιU → ℝ, bellmanPolicyOp P u V z r := rfl

/-- Value iteration sequence `V_0, V_{k+1} = B V_k`
(`\eqref{eq:known_dynamics:value_iteration}`). -/
noncomputable def valueIter (P : PrincipalProblem ιZ ιU ιD) : ℕ → ValueFun P
  | 0 => valueInit P
  | k + 1 => bellmanOp P (valueIter P k)

theorem valueIter_def (P : PrincipalProblem ιZ ιU ιD) :
    valueIter P = Nat.rec (valueInit P) (fun _ V ↦ bellmanOp P V) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp [valueIter, ih]

@[simp] theorem valueIter_zero (P : PrincipalProblem ιZ ιU ιD) :
    valueIter P 0 = valueInit P := rfl

@[simp] theorem valueIter_succ (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) :
    valueIter P (k + 1) = bellmanOp P (valueIter P k) := rfl

/-- Pointwise supremum / limit `V_⋆(z, r) = \sup_k V_k(z, r)` of value iteration. -/
noncomputable def valueLimit (P : PrincipalProblem ιZ ιU ιD) : ValueFun P :=
  fun z r ↦ ⨆ k : ℕ, valueIter P k z r

theorem valueLimit_def (P : PrincipalProblem ιZ ιU ιD) :
    valueLimit P = fun z r ↦ ⨆ k : ℕ, valueIter P k z r := rfl

@[simp] theorem valueLimit_apply (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    valueLimit P z r = ⨆ k : ℕ, valueIter P k z r := rfl

/-- Feedback policy `u_t = η_t(z_t, r_t)` lifted to a causal policy on histories
(`\eqref{eq:known_dynamics:policy}`). -/
def feedbackCausalPolicy (P : PrincipalProblem ιZ ιU ιD)
    (η : ℕ → (ιZ → ℝ) → (P.M → ℝ) → (ιU → ℝ)) : CausalPolicy ιZ ιU ιD :=
  fun t zHist uHist dHist ↦
    η t (zHist (Fin.last t))
      (fun H ↦ ∑ s : Fin t, quadForm₃ H.1 (zHist s.castSucc) (uHist s) (dHist s))

theorem feedbackCausalPolicy_def (P : PrincipalProblem ιZ ιU ιD)
    (η : ℕ → (ιZ → ℝ) → (P.M → ℝ) → (ιU → ℝ)) :
    feedbackCausalPolicy P η = fun t zHist uHist dHist ↦
      η t (zHist (Fin.last t))
        (fun H ↦ ∑ s : Fin t, quadForm₃ H.1 (zHist s.castSucc) (uHist s) (dHist s)) := rfl

/-- Along trajectories of `feedbackCausalPolicy P η`, the control action at time `t` evaluates
`η t (z_t, r_t)`. -/
theorem principalControl_feedbackCausalPolicy (P : PrincipalProblem ιZ ιU ιD)
    (η : ℕ → (ιZ → ℝ) → (P.M → ℝ) → (ιU → ℝ)) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) :
    principalControl P (feedbackCausalPolicy P η) z₀ d t =
      η t (principalState P (feedbackCausalPolicy P η) z₀ d t)
        (fun H ↦ infoState (principalState P (feedbackCausalPolicy P η) z₀ d)
          (principalControl P (feedbackCausalPolicy P η) z₀ d) d t H.1) := by
  rw [principalControl_eq, feedbackCausalPolicy_def]
  simp only [infoState, Fin.val_castSucc, Fin.val_last]
  congr 1; ext H
  exact Fin.sum_univ_eq_sum_range (fun s ↦ quadForm₃ H.1
    (principalState P (feedbackCausalPolicy P η) z₀ d s)
    (principalControl P (feedbackCausalPolicy P η) z₀ d s) (d s)) t

/-- Monotonicity of `bellmanPolicyOp`. -/
theorem bellmanPolicyOp_mono (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ)
    {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    bellmanPolicyOp P u V₁ ≤ bellmanPolicyOp P u V₂ :=
  fun z r ↦ iSup_mono fun d ↦ hV (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d)

/-- Monotonicity of `bellmanOp` (`\label{thm:known_dynamics}`, item 1). -/
theorem bellmanOp_mono (P : PrincipalProblem ιZ ιU ιD) {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    bellmanOp P V₁ ≤ bellmanOp P V₂ :=
  fun z r ↦ iInf_mono fun u ↦ bellmanPolicyOp_mono P u hV z r

/-- Every policy step preserves or increases `valueInit`: `V_0 ≤ B_u V_0`. -/
theorem valueInit_le_bellmanPolicyOp (P : PrincipalProblem ιZ ιU ιD)
    (u : ιU → ℝ) (z : ιZ → ℝ) (r : P.M → ℝ) :
    valueInit P z r ≤ bellmanPolicyOp P u (valueInit P) z r := by
  simp only [bellmanPolicyOp_apply, valueInit_apply, infoStep_apply]
  refine iSup_le fun H ↦ ?_
  have hH := P.admissible_M H.1 H.2
  let dStar : ιD → ℝ := -(H.1.toBlocks₂₂⁻¹ *ᵥ (H.1.toBlocks₂₁ *ᵥ Sum.elim z u))
  have hq : 0 ≤ quadForm₃ H.1 z u dStar := by
    rw [quadForm₃_at_argmaxD hH z u]
    exact vecQuadForm_nonneg_of_posSemidef hH.schur_posSemidef _
  calc (r H : EReal)
      ≤ ((r H + quadForm₃ H.1 z u dStar : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right hq)
    _ ≤ ⨆ H' : P.M, ((r H' + quadForm₃ H'.1 z u dStar : ℝ) : EReal) :=
        le_iSup (fun H' : P.M ↦ ((r H' + quadForm₃ H'.1 z u dStar : ℝ) : EReal)) H
    _ ≤ ⨆ d : ιD → ℝ, ⨆ H' : P.M, ((r H' + quadForm₃ H'.1 z u d : ℝ) : EReal) :=
        le_iSup (fun d : ιD → ℝ ↦ ⨆ H' : P.M, ((r H' + quadForm₃ H'.1 z u d : ℝ) : EReal)) dStar

end PrincipalProblem

end Papers.arxiv_2409_04115
