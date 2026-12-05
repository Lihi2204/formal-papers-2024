/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2411_18219.Defs

import Mathlib.Tactic.Ring

/-!
# Supply Rate Matrices and Linear Matrix Inequalities for Open Optimization

This module defines the quadratic supply rate matrices (strong monotonicity, firm
nonexpansiveness, Lipschitz continuity, cocoercivity, incremental `ℓ²` gain, and strict
incremental passivity) and the LMI matrix operators (`dissipativityLMI`, `expDissipativityLMI`,
`openAlgorithmLMI`, `bigRobustnessLMI`) from `arXiv:2411.18219`, together with closed-form
quadratic-form evaluation identities.

## Main declarations

* **Supply rate matrices**: `strongMonotoneSupplyMatrix`, `firmlyNonexpansiveSupplyMatrix`,
  `lipschitzSupplyMatrix`, `cocoerciveSectorSupplyMatrix`, `l2GainSupplyMatrix`,
  `passivitySupplyMatrix`.
* **LMI operators**: `dissipativityLMI`, `expDissipativityLMI`, `openAlgorithmLMI`,
  `bigRobustnessLMI`.
* **Evaluation identities**: `quadSupply_strongMonotoneSupplyMatrix`,
  `quadSupply_firmlyNonexpansiveSupplyMatrix`, `quadSupply_lipschitzSupplyMatrix`,
  `quadSupply_cocoerciveSectorSupplyMatrix`, `quadSupply_l2GainSupplyMatrix`,
  `quadSupply_passivitySupplyMatrix`, `quadForm_dissipativityLMI`,
  `quadForm_expDissipativityLMI`, `quadForm_openAlgorithmLMI`, `quadForm_bigRobustnessLMI`,
  `bigRobustnessLMI_eq_block`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 4.1: `strongMonotoneSupplyMatrix`,
  `firmlyNonexpansiveSupplyMatrix`, `lipschitzSupplyMatrix`.
* Section 4.2: `dissipativityLMI`,
  `expDissipativityLMI`.
* Section 5: `openAlgorithmLMI`, `bigRobustnessLMI`,
  `l2GainSupplyMatrix`.
* Section 6: `cocoerciveSectorSupplyMatrix`,
  `passivitySupplyMatrix`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2411_18219

section SupplyMatrices

private lemma dotProduct_one_mulVec_eq_norm_sq {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp = ‖v‖ ^ 2 := by
  simpa only [quadForm_apply] using quadForm_one v

private lemma dotProduct_ofLp_eq_inner {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Quadratic supply matrix `[[2μ I, -I], [-I, 0]]` (`\eqref{eq:mu str mon in quad form}`)
characterizing `μ`-strong monotonicity via `quadSupply S Δy Δu ≤ 0`. -/
noncomputable def strongMonotoneSupplyMatrix (q : ℕ) (μ : ℝ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks ((2 * μ) • (1 : Matrix (Fin q) (Fin q) ℝ))
    (-(1 : Matrix (Fin q) (Fin q) ℝ)) (-(1 : Matrix (Fin q) (Fin q) ℝ)) 0

/-- Defining formula for `strongMonotoneSupplyMatrix`. -/
theorem strongMonotoneSupplyMatrix_def (q : ℕ) (μ : ℝ) :
    strongMonotoneSupplyMatrix q μ =
      Matrix.fromBlocks ((2 * μ) • (1 : Matrix (Fin q) (Fin q) ℝ))
        (-(1 : Matrix (Fin q) (Fin q) ℝ)) (-(1 : Matrix (Fin q) (Fin q) ℝ)) 0 := by rfl

/-- Quadratic supply evaluation for `strongMonotoneSupplyMatrix`. -/
theorem quadSupply_strongMonotoneSupplyMatrix {q : ℕ} (μ : ℝ)
    (Δy Δu : EuclideanSpace ℝ (Fin q)) :
    quadSupply (strongMonotoneSupplyMatrix q μ) Δy Δu =
      2 * μ * ‖Δy‖ ^ 2 - 2 * ⟪Δu, Δy⟫_ℝ := by
  rw [quadSupply_def, strongMonotoneSupplyMatrix_def, quadForm_fromBlocks]
  simp only [smul_mulVec, neg_mulVec, dotProduct_smul, dotProduct_neg, zero_mulVec,
    dotProduct_zero, smul_eq_mul, add_zero]
  rw [dotProduct_one_mulVec_eq_norm_sq, one_mulVec, one_mulVec, dotProduct_ofLp_eq_inner,
    dotProduct_ofLp_eq_inner, real_inner_comm Δy Δu]
  ring

/-- Quadratic supply matrix `[[0, -I], [-I, 2I]]` characterizing firm nonexpansiveness
via `quadSupply S Δy Δu ≤ 0`. -/
noncomputable def firmlyNonexpansiveSupplyMatrix (q : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 0 (-(1 : Matrix (Fin q) (Fin q) ℝ))
    (-(1 : Matrix (Fin q) (Fin q) ℝ)) ((2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ))

/-- Defining formula for `firmlyNonexpansiveSupplyMatrix`. -/
theorem firmlyNonexpansiveSupplyMatrix_def (q : ℕ) :
    firmlyNonexpansiveSupplyMatrix q =
      Matrix.fromBlocks 0 (-(1 : Matrix (Fin q) (Fin q) ℝ))
        (-(1 : Matrix (Fin q) (Fin q) ℝ))
        ((2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by rfl

/-- Quadratic supply evaluation for `firmlyNonexpansiveSupplyMatrix`. -/
theorem quadSupply_firmlyNonexpansiveSupplyMatrix {q : ℕ}
    (Δy Δu : EuclideanSpace ℝ (Fin q)) :
    quadSupply (firmlyNonexpansiveSupplyMatrix q) Δy Δu =
      2 * ‖Δu‖ ^ 2 - 2 * ⟪Δu, Δy⟫_ℝ := by
  rw [quadSupply_def, firmlyNonexpansiveSupplyMatrix_def, quadForm_fromBlocks]
  simp only [zero_mulVec, dotProduct_zero, neg_mulVec, smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, zero_add]
  rw [dotProduct_one_mulVec_eq_norm_sq, one_mulVec, one_mulVec, dotProduct_ofLp_eq_inner,
    dotProduct_ofLp_eq_inner, real_inner_comm Δy Δu]
  ring

/-- Quadratic supply matrix `[[-L² I, 0], [0, I]]` characterizing `L`-Lipschitz continuity
via `quadSupply S Δy Δu ≤ 0`. -/
noncomputable def lipschitzSupplyMatrix (q p : ℕ) (L : ℝ) :
    Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ :=
  Matrix.fromBlocks ((-(L ^ 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 0 0 1

/-- Defining formula for `lipschitzSupplyMatrix`. -/
theorem lipschitzSupplyMatrix_def (q p : ℕ) (L : ℝ) :
    lipschitzSupplyMatrix q p L =
      Matrix.fromBlocks ((-(L ^ 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 0 0 1 := by rfl

/-- Quadratic supply evaluation for `lipschitzSupplyMatrix`. -/
theorem quadSupply_lipschitzSupplyMatrix {q p : ℕ} (L : ℝ)
    (Δy : EuclideanSpace ℝ (Fin q)) (Δu : EuclideanSpace ℝ (Fin p)) :
    quadSupply (lipschitzSupplyMatrix q p L) Δy Δu = -(L ^ 2) * ‖Δy‖ ^ 2 + ‖Δu‖ ^ 2 := by
  rw [quadSupply_def, lipschitzSupplyMatrix_def, quadForm_fromBlocks]
  simp only [smul_mulVec, dotProduct_smul, zero_mulVec, dotProduct_zero, smul_eq_mul, add_zero]
  rw [dotProduct_one_mulVec_eq_norm_sq, dotProduct_one_mulVec_eq_norm_sq]

/-- Quadratic supply matrix `[[m L I, -(m+L)/2 I], [-(m+L)/2 I, I]]` (Section 6) for
`m`-strongly convex functions with `L`-Lipschitz gradients. -/
noncomputable def cocoerciveSectorSupplyMatrix (q : ℕ) (m L : ℝ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks ((m * L) • (1 : Matrix (Fin q) (Fin q) ℝ))
    ((-((m + L) / 2)) • (1 : Matrix (Fin q) (Fin q) ℝ))
    ((-((m + L) / 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 1

/-- Defining formula for `cocoerciveSectorSupplyMatrix`. -/
theorem cocoerciveSectorSupplyMatrix_def (q : ℕ) (m L : ℝ) :
    cocoerciveSectorSupplyMatrix q m L =
      Matrix.fromBlocks ((m * L) • (1 : Matrix (Fin q) (Fin q) ℝ))
        ((-((m + L) / 2)) • (1 : Matrix (Fin q) (Fin q) ℝ))
        ((-((m + L) / 2)) • (1 : Matrix (Fin q) (Fin q) ℝ)) 1 := by rfl

/-- Quadratic supply evaluation for `cocoerciveSectorSupplyMatrix`. -/
theorem quadSupply_cocoerciveSectorSupplyMatrix {q : ℕ} (m L : ℝ)
    (Δy Δu : EuclideanSpace ℝ (Fin q)) :
    quadSupply (cocoerciveSectorSupplyMatrix q m L) Δy Δu =
      m * L * ‖Δy‖ ^ 2 - (m + L) * ⟪Δu, Δy⟫_ℝ + ‖Δu‖ ^ 2 := by
  rw [quadSupply_def, cocoerciveSectorSupplyMatrix_def, quadForm_fromBlocks]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_one_mulVec_eq_norm_sq, dotProduct_one_mulVec_eq_norm_sq, one_mulVec, one_mulVec,
    dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner, real_inner_comm Δy Δu]
  ring

/-- Incremental `ℓ²`-gain supply matrix `[[-I, 0], [0, μ² I]]` (`s_ℓ` in Section 5.2). -/
noncomputable def l2GainSupplyMatrix (p_z m_d : ℕ) (μ : ℝ) :
    Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ :=
  Matrix.fromBlocks (-(1 : Matrix (Fin p_z) (Fin p_z) ℝ)) 0 0
    ((μ ^ 2) • (1 : Matrix (Fin m_d) (Fin m_d) ℝ))

/-- Defining formula for `l2GainSupplyMatrix`. -/
theorem l2GainSupplyMatrix_def (p_z m_d : ℕ) (μ : ℝ) :
    l2GainSupplyMatrix p_z m_d μ =
      Matrix.fromBlocks (-(1 : Matrix (Fin p_z) (Fin p_z) ℝ)) 0 0
        ((μ ^ 2) • (1 : Matrix (Fin m_d) (Fin m_d) ℝ)) := by rfl

/-- Evaluation of `quadSupply (l2GainSupplyMatrix p_z m_d μ) Δz Δd`. -/
@[simp]
theorem quadSupply_l2GainSupplyMatrix {p_z m_d : ℕ} (μ : ℝ)
    (Δz : EuclideanSpace ℝ (Fin p_z)) (Δd : EuclideanSpace ℝ (Fin m_d)) :
    quadSupply (l2GainSupplyMatrix p_z m_d μ) Δz Δd = -‖Δz‖ ^ 2 + μ ^ 2 * ‖Δd‖ ^ 2 := by
  rw [quadSupply_def, l2GainSupplyMatrix_def, quadForm_fromBlocks]
  simp only [neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, zero_mulVec,
    dotProduct_zero, smul_eq_mul, add_zero]
  rw [dotProduct_one_mulVec_eq_norm_sq, dotProduct_one_mulVec_eq_norm_sq]

/-- Strict incremental passivity supply matrix `[[ρ I, -I], [-I, ρ I]]`
(`\eqref{eq:strict-inc-passive}`). -/
noncomputable def passivitySupplyMatrix (p : ℕ) (ρ : ℝ) :
    Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (ρ • (1 : Matrix (Fin p) (Fin p) ℝ))
    (-(1 : Matrix (Fin p) (Fin p) ℝ)) (-(1 : Matrix (Fin p) (Fin p) ℝ))
    (ρ • (1 : Matrix (Fin p) (Fin p) ℝ))

/-- Defining formula for `passivitySupplyMatrix`. -/
theorem passivitySupplyMatrix_def (p : ℕ) (ρ : ℝ) :
    passivitySupplyMatrix p ρ =
      Matrix.fromBlocks (ρ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(1 : Matrix (Fin p) (Fin p) ℝ)) (-(1 : Matrix (Fin p) (Fin p) ℝ))
        (ρ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rfl

/-- Evaluation of `quadSupply (passivitySupplyMatrix p ρ) Δz Δd`. -/
theorem quadSupply_passivitySupplyMatrix {p : ℕ} (ρ : ℝ)
    (Δz Δd : EuclideanSpace ℝ (Fin p)) :
    quadSupply (passivitySupplyMatrix p ρ) Δz Δd =
      ρ * ‖Δz‖ ^ 2 - 2 * ⟪Δz, Δd⟫_ℝ + ρ * ‖Δd‖ ^ 2 := by
  rw [quadSupply_def, passivitySupplyMatrix_def, quadForm_fromBlocks]
  simp only [smul_mulVec, neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul]
  rw [dotProduct_one_mulVec_eq_norm_sq, dotProduct_one_mulVec_eq_norm_sq, one_mulVec,
    one_mulVec, dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner, real_inner_comm Δd Δz]
  ring

end SupplyMatrices

section LMIOperators

/-- The left-hand side LMI matrix of Lemma `\ref{lem:LMI}`:
`[I 0; A B]ᵀ [P 0; 0 -P] [I 0; A B] + [C D; 0 I]ᵀ S [C D; 0 I]`. -/
noncomputable def dissipativityLMI {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (P : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 sys.A sys.B
  let M₂ : Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks sys.C sys.D 0 1
  M₁ᵀ * Matrix.fromBlocks P 0 0 (-P) * M₁ + M₂ᵀ * S * M₂

/-- Quadratic evaluation of `dissipativityLMI`. -/
theorem quadForm_dissipativityLMI {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (P : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadForm (dissipativityLMI sys P S) (stackVec Δx Δu) =
      quadStorage P Δx -
        quadStorage P (WithLp.toLp 2 (sys.A *ᵥ Δx.ofLp + sys.B *ᵥ Δu.ofLp)) +
      quadSupply S (WithLp.toLp 2 (sys.C *ᵥ Δx.ofLp + sys.D *ᵥ Δu.ofLp)) Δu := by
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 sys.A sys.B
  let M₂ : Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks sys.C sys.D 0 1
  change quadForm (M₁ᵀ * Matrix.fromBlocks P 0 0 (-P) * M₁ + M₂ᵀ * S * M₂) (stackVec Δx Δu) = _
  rw [quadForm_add, quadForm_conj_mulVec, quadForm_conj_mulVec]
  have h₁ : WithLp.toLp 2 (M₁ *ᵥ (stackVec Δx Δu).ofLp) =
      stackVec Δx (WithLp.toLp 2 (sys.A *ᵥ Δx.ofLp + sys.B *ᵥ Δu.ofLp)) := by
    apply WithLp.ofLp_injective 2
    simp only [M₁, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, add_zero]
  have h₂ : WithLp.toLp 2 (M₂ *ᵥ (stackVec Δx Δu).ofLp) =
      stackVec (WithLp.toLp 2 (sys.C *ᵥ Δx.ofLp + sys.D *ᵥ Δu.ofLp)) Δu := by
    apply WithLp.ofLp_injective 2
    simp only [M₂, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, one_mulVec, zero_add]
  rw [h₁, h₂, quadForm_fromBlocks]
  simp only [quadStorage_apply, quadSupply_def, quadForm_apply, ofLp_stackVec, zero_mulVec,
    dotProduct_zero, neg_mulVec, dotProduct_neg, add_zero]
  ring

/-- The `γ`-exponential variant of the LMI matrix in Lemma `\ref{lem:LMI}`
(`\eqref{eq:dissipation-exp}`):
`[I 0; A B]ᵀ [γ P 0; 0 -P] [I 0; A B] + [C D; 0 I]ᵀ S [C D; 0 I]`. -/
noncomputable def expDissipativityLMI {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (P : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (γ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 sys.A sys.B
  let M₂ : Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks sys.C sys.D 0 1
  M₁ᵀ * Matrix.fromBlocks (γ • P) 0 0 (-P) * M₁ + M₂ᵀ * S * M₂

/-- Quadratic evaluation of `expDissipativityLMI`. -/
theorem quadForm_expDissipativityLMI {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (P : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (γ : ℝ) (Δx : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadForm (expDissipativityLMI sys P S γ) (stackVec Δx Δu) =
      γ * quadStorage P Δx -
        quadStorage P (WithLp.toLp 2 (sys.A *ᵥ Δx.ofLp + sys.B *ᵥ Δu.ofLp)) +
      quadSupply S (WithLp.toLp 2 (sys.C *ᵥ Δx.ofLp + sys.D *ᵥ Δu.ofLp)) Δu := by
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 sys.A sys.B
  let M₂ : Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks sys.C sys.D 0 1
  change quadForm
    (M₁ᵀ * Matrix.fromBlocks (γ • P) 0 0 (-P) * M₁ + M₂ᵀ * S * M₂) (stackVec Δx Δu) = _
  rw [quadForm_add, quadForm_conj_mulVec, quadForm_conj_mulVec]
  have h₁ : WithLp.toLp 2 (M₁ *ᵥ (stackVec Δx Δu).ofLp) =
      stackVec Δx (WithLp.toLp 2 (sys.A *ᵥ Δx.ofLp + sys.B *ᵥ Δu.ofLp)) := by
    apply WithLp.ofLp_injective 2
    simp only [M₁, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, add_zero]
  have h₂ : WithLp.toLp 2 (M₂ *ᵥ (stackVec Δx Δu).ofLp) =
      stackVec (WithLp.toLp 2 (sys.C *ᵥ Δx.ofLp + sys.D *ᵥ Δu.ofLp)) Δu := by
    apply WithLp.ofLp_injective 2
    simp only [M₂, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, one_mulVec, zero_add]
  rw [h₁, h₂, quadForm_fromBlocks]
  simp only [quadStorage_apply, quadSupply_def, quadForm_apply, ofLp_stackVec, zero_mulVec,
    dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mulVec, dotProduct_neg,
    add_zero]
  ring

/-- General open-algorithm LMI matrix for Section 5 (Steps 1–4) with oracle supply `λ S_φ`
and external supply `S_ext`, parameterized by contraction factor `γ` (`γ = 1` gives
`\eqref{eq:diss open opt}`). -/
noncomputable def openAlgorithmLMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (S_ext : Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ)
    (γ lam : ℝ) :
    Matrix (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
  let B : Matrix (Fin n) (Fin m_u ⊕ Fin m_d) ℝ := Matrix.fromCols sys.B₁ sys.B₂
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks 1 0 sys.A B
  let C₁₂ : Matrix (Fin p_y ⊕ Fin m_u) (Fin n) ℝ := Matrix.fromRows sys.C₁ 0
  let D₁₂ : Matrix (Fin p_y ⊕ Fin m_u) (Fin m_u ⊕ Fin m_d) ℝ :=
    Matrix.fromBlocks sys.D₁₁ sys.D₁₂ 1 0
  let C₃₄ : Matrix (Fin p_z ⊕ Fin m_d) (Fin n) ℝ := Matrix.fromRows sys.C₂ 0
  let D₃₄ : Matrix (Fin p_z ⊕ Fin m_d) (Fin m_u ⊕ Fin m_d) ℝ :=
    Matrix.fromBlocks sys.D₂₁ sys.D₂₂ 0 1
  let W : Matrix ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d))
      (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks C₁₂ D₁₂ C₃₄ D₃₄
  let S_tot : Matrix ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d))
      ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks (lam • S_φ) 0 0 S_ext
  M₁ᵀ * Matrix.fromBlocks (γ • P) 0 0 (-P) * M₁ + Wᵀ * S_tot * W

/-- Quadratic evaluation of `openAlgorithmLMI`. -/
theorem quadForm_openAlgorithmLMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (S_ext : Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ)
    (γ lam : ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m_u))
    (Δd : EuclideanSpace ℝ (Fin m_d)) :
    quadForm (openAlgorithmLMI sys P S_φ S_ext γ lam) (stackVec Δx (stackVec Δu Δd)) =
      γ * quadStorage P Δx -
        quadStorage P (WithLp.toLp 2
          (sys.A *ᵥ Δx.ofLp + sys.B₁ *ᵥ Δu.ofLp + sys.B₂ *ᵥ Δd.ofLp)) +
      lam * quadSupply S_φ (WithLp.toLp 2
        (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp)) Δu +
      quadSupply S_ext (WithLp.toLp 2
        (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp)) Δd := by
  let B : Matrix (Fin n) (Fin m_u ⊕ Fin m_d) ℝ := Matrix.fromCols sys.B₁ sys.B₂
  let M₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks 1 0 sys.A B
  let C₁₂ : Matrix (Fin p_y ⊕ Fin m_u) (Fin n) ℝ := Matrix.fromRows sys.C₁ 0
  let D₁₂ : Matrix (Fin p_y ⊕ Fin m_u) (Fin m_u ⊕ Fin m_d) ℝ :=
    Matrix.fromBlocks sys.D₁₁ sys.D₁₂ 1 0
  let C₃₄ : Matrix (Fin p_z ⊕ Fin m_d) (Fin n) ℝ := Matrix.fromRows sys.C₂ 0
  let D₃₄ : Matrix (Fin p_z ⊕ Fin m_d) (Fin m_u ⊕ Fin m_d) ℝ :=
    Matrix.fromBlocks sys.D₂₁ sys.D₂₂ 0 1
  let W : Matrix ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d))
      (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks C₁₂ D₁₂ C₃₄ D₃₄
  let S_tot : Matrix ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d))
      ((Fin p_y ⊕ Fin m_u) ⊕ (Fin p_z ⊕ Fin m_d)) ℝ :=
    Matrix.fromBlocks (lam • S_φ) 0 0 S_ext
  change quadForm (M₁ᵀ * Matrix.fromBlocks (γ • P) 0 0 (-P) * M₁ + Wᵀ * S_tot * W)
    (stackVec Δx (stackVec Δu Δd)) = _
  rw [quadForm_add, quadForm_conj_mulVec, quadForm_conj_mulVec]
  have hB : B *ᵥ Sum.elim Δu.ofLp Δd.ofLp = sys.B₁ *ᵥ Δu.ofLp + sys.B₂ *ᵥ Δd.ofLp := by
    simp [B, Matrix.fromCols_mulVec]
  have hM₁ : WithLp.toLp 2 (M₁ *ᵥ (stackVec Δx (stackVec Δu Δd)).ofLp) =
      stackVec Δx (WithLp.toLp 2
        (sys.A *ᵥ Δx.ofLp + sys.B₁ *ᵥ Δu.ofLp + sys.B₂ *ᵥ Δd.ofLp)) := by
    apply WithLp.ofLp_injective 2
    simp only [M₁, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, add_zero]
    rw [WithLp.ofLp_toLp, hB, add_assoc]
  have hW₁ : C₁₂ *ᵥ Δx.ofLp + D₁₂ *ᵥ Sum.elim Δu.ofLp Δd.ofLp =
      Sum.elim (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp) Δu.ofLp := by
    ext i
    rcases i with i | j <;>
      simp [C₁₂, D₁₂, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, add_assoc]
  have hW₂ : C₃₄ *ᵥ Δx.ofLp + D₃₄ *ᵥ Sum.elim Δu.ofLp Δd.ofLp =
      Sum.elim (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp) Δd.ofLp := by
    ext i
    rcases i with i | j <;>
      simp [C₃₄, D₃₄, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, add_assoc]
  have hW : WithLp.toLp 2 (W *ᵥ (stackVec Δx (stackVec Δu Δd)).ofLp) =
      stackVec
        (stackVec (WithLp.toLp 2
          (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp)) Δu)
        (stackVec (WithLp.toLp 2
          (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp)) Δd) := by
    apply WithLp.ofLp_injective 2
    simp only [W, ofLp_stackVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [WithLp.ofLp_toLp, hW₁, hW₂]
  have hS : quadForm S_tot
      (stackVec
        (stackVec (WithLp.toLp 2
          (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp)) Δu)
        (stackVec (WithLp.toLp 2
          (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp)) Δd)) =
      lam * quadSupply S_φ (WithLp.toLp 2
        (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp)) Δu +
      quadSupply S_ext (WithLp.toLp 2
        (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp)) Δd := by
    rw [quadForm_fromBlocks]
    simp only [quadSupply_def, quadForm_apply, ofLp_stackVec, zero_mulVec, dotProduct_zero,
      smul_mulVec, dotProduct_smul, smul_eq_mul, add_zero]
  rw [hM₁, hW, hS, quadForm_fromBlocks]
  simp only [quadStorage_apply, zero_mulVec, dotProduct_zero, smul_mulVec,
    dotProduct_smul, smul_eq_mul, neg_mulVec, dotProduct_neg, add_zero]
  ring

/-- The robustness LMI matrix of `\eqref{eq:big LMI}` for an `OpenLinearSystem`:
`[I Aᵀ; 0 B₁ᵀ; 0 B₂ᵀ] [γ P 0; 0 -P] [I Aᵀ; 0 B₁ᵀ; 0 B₂ᵀ]ᵀ + Wᵀ diag(λ S_φ, -I, μ² I) W`. -/
noncomputable def bigRobustnessLMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (γ lam μ : ℝ) :
    Matrix (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) (Fin n ⊕ (Fin m_u ⊕ Fin m_d)) ℝ :=
  openAlgorithmLMI sys P S_φ (l2GainSupplyMatrix p_z m_d μ) γ lam

/-- Defining formula relating `bigRobustnessLMI` to `openAlgorithmLMI`. -/
theorem bigRobustnessLMI_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (γ lam μ : ℝ) :
    bigRobustnessLMI sys P S_φ γ lam μ =
      openAlgorithmLMI sys P S_φ (l2GainSupplyMatrix p_z m_d μ) γ lam := by rfl

/-- Explicit block-matrix identity matching `\eqref{eq:big LMI}` in the paper. -/
theorem bigRobustnessLMI_eq_block {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (γ lam μ : ℝ) :
    bigRobustnessLMI sys P S_φ γ lam μ =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) sys.Aᵀ
          0 (Matrix.fromRows sys.B₁ᵀ sys.B₂ᵀ)) *
        Matrix.fromBlocks (γ • P) 0 0 (-P) *
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) sys.Aᵀ
          0 (Matrix.fromRows sys.B₁ᵀ sys.B₂ᵀ))ᵀ +
      (Matrix.fromBlocks (Matrix.fromRows sys.C₁ 0) (Matrix.fromBlocks sys.D₁₁ sys.D₁₂ 1 0)
        (Matrix.fromRows sys.C₂ 0) (Matrix.fromBlocks sys.D₂₁ sys.D₂₂ 0 1))ᵀ *
        Matrix.fromBlocks (lam • S_φ) 0 0 (l2GainSupplyMatrix p_z m_d μ) *
        (Matrix.fromBlocks (Matrix.fromRows sys.C₁ 0) (Matrix.fromBlocks sys.D₁₁ sys.D₁₂ 1 0)
          (Matrix.fromRows sys.C₂ 0) (Matrix.fromBlocks sys.D₂₁ sys.D₂₂ 0 1)) := by
  have hCols : (Matrix.fromCols sys.B₁ sys.B₂)ᵀ = Matrix.fromRows sys.B₁ᵀ sys.B₂ᵀ := by
    ext i j
    rcases i with i | i <;> rfl
  have hT : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 sys.A
      (Matrix.fromCols sys.B₁ sys.B₂))ᵀ =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) sys.Aᵀ
        0 (Matrix.fromRows sys.B₁ᵀ sys.B₂ᵀ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, hCols]
  have hM₁ : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 sys.A
      (Matrix.fromCols sys.B₁ sys.B₂) =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) sys.Aᵀ
        0 (Matrix.fromRows sys.B₁ᵀ sys.B₂ᵀ))ᵀ := by
    rw [← hT, Matrix.transpose_transpose]
  rw [bigRobustnessLMI_def, openAlgorithmLMI]
  rw [hT, hM₁]

/-- Quadratic evaluation of `bigRobustnessLMI`. -/
theorem quadForm_bigRobustnessLMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ)
    (γ lam μ : ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m_u))
    (Δd : EuclideanSpace ℝ (Fin m_d)) :
    quadForm (bigRobustnessLMI sys P S_φ γ lam μ) (stackVec Δx (stackVec Δu Δd)) =
      γ * quadStorage P Δx -
        quadStorage P (WithLp.toLp 2
          (sys.A *ᵥ Δx.ofLp + sys.B₁ *ᵥ Δu.ofLp + sys.B₂ *ᵥ Δd.ofLp)) +
      lam * quadSupply S_φ (WithLp.toLp 2
        (sys.C₁ *ᵥ Δx.ofLp + sys.D₁₁ *ᵥ Δu.ofLp + sys.D₁₂ *ᵥ Δd.ofLp)) Δu -
      ‖WithLp.toLp 2 (sys.C₂ *ᵥ Δx.ofLp + sys.D₂₁ *ᵥ Δu.ofLp + sys.D₂₂ *ᵥ Δd.ofLp)‖ ^ 2 +
      μ ^ 2 * ‖Δd‖ ^ 2 := by
  rw [bigRobustnessLMI_def, quadForm_openAlgorithmLMI, quadSupply_l2GainSupplyMatrix]
  ring

end LMIOperators

end Papers.arxiv_2411_18219
