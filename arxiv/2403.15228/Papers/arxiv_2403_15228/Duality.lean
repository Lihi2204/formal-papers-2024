module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Sheng Gao, Hao Zhang,
   Carsten W. Scherer, Christian Ebenbauer, "On moment relaxations for linear state feedback
   controller synthesis with non-convex quadratic costs and constraints", arXiv:2403.15228,
   https://arxiv.org/abs/2403.15228. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15228.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# Moment Matrix Perspective and Quadratic Stabilization Duality

This module formalizes Section 5 of Gramlich–Gao–Zhang–Scherer–Ebenbauer (`arXiv:2403.15228`):

* **Dualization lemma** (`lem:dualizationLemma`, Lemma 5.1): equivalence between non-strict
  primal and dual quadratic matrix inequalities for real symmetric nonsingular block matrices.
* **Primal and dual quadratic stabilization** (`eq:oldPrimal`, `eq:oldDual`): equivalence of
  Lyapunov stabilization inequalities under `Ptilde = P⁻¹`.
* **Reshaped dual matrix inequality** (`eq:reshapedDualMI`): convexifying change of variables
  `Ktilde = K * Ptilde` and identification with the moment residual operator
  `momentOperator f A B (momentLift Ptilde Ktilde) (momentLift Ptilde Ktilde) 0`.
* **Variable transform equivalence and errata counterexample** (`eq:variableTransform`):
  counterexample refuting the literal minus signs printed in `eq:variableTransform`, followed by
  the repaired feasibility equivalence between `eq:reshapedDualMI` and `F̃(S, S, 0) ⪰ 0` with
  `S ⪰ 0` and `S.toBlocks₁₁ ≻ 0`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2403_15228

open Matrix

public section

variable {n m : Type*}

/-! ### Private matrix-algebra helpers -/

private theorem dotProduct_mulVec_transpose {p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) :
    (Bᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v) := by
  rw [mulVec_transpose, ← dotProduct_mulVec]

private theorem isUnit_of_mul_right_eq_one {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℝ} (h : A * B = 1) : IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr <|
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← det_mul, h, det_one]))

private theorem posDef_mul_inv {p : Type*} [Fintype p] [DecidableEq p]
    {P : Matrix p p ℝ} (hP : P.PosDef) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')

private theorem posDef_inv_mul {p : Type*} [Fintype p] [DecidableEq p]
    {P : Matrix p p ℝ} (hP : P.PosDef) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')

private theorem isSymm_inv {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, hM.eq]

private theorem isSymm_toBlocks₁₁ {p q : Type*} {M : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hM : M.IsSymm) : M.toBlocks₁₁.IsSymm := by
  ext i j; exact congr_fun (congr_fun hM.eq (Sum.inl i)) (Sum.inl j)

private theorem isSymm_toBlocks₂₂ {p q : Type*} {M : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hM : M.IsSymm) : M.toBlocks₂₂.IsSymm := by
  ext i j; exact congr_fun (congr_fun hM.eq (Sum.inr i)) (Sum.inr j)

private theorem isSymm_toBlocks₂₁ {p q : Type*} {M : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hM : M.IsSymm) : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
  ext j i; exact (congr_fun (congr_fun hM.eq (Sum.inr j)) (Sum.inl i)).symm

private theorem noiseBlock_zero : noiseBlock (0 : Matrix n n ℝ) = 0 := by
  ext a b; cases a <;> cases b <;> simp

private theorem fromRows_transpose_mul_fromBlocks_diag {α β γ : Type*} [Fintype α] [Fintype β]
    (X : Matrix α γ ℝ) (Y : Matrix β γ ℝ) (P : Matrix α α ℝ) (Q : Matrix β β ℝ) :
    (Matrix.fromRows X Y)ᵀ * Matrix.fromBlocks P 0 0 Q * Matrix.fromRows X Y =
      Xᵀ * P * X + Yᵀ * Q * Y := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

private theorem transpose_fromCols_mul_mul_fromCols {l p q : Type*} [Fintype l]
    (A : Matrix l p ℝ) (B : Matrix l q ℝ) (P : Matrix l l ℝ) :
    (fromCols A B)ᵀ * P * fromCols A B =
      fromBlocks (Aᵀ * P * A) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := by
  rw [transpose_fromCols, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
  simp only [Matrix.mul_assoc]

private theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {p : Type*} [Fintype p]
    {A : Matrix p p ℝ} (hA : A.PosSemidef) {u : p → ℝ} (hu : u ⬝ᵥ (A *ᵥ u) = 0) :
    A *ᵥ u = 0 := by
  have hsymm : A.IsSymm := hA.isHermitian
  let w : p → ℝ := A *ᵥ u
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := fun t => by
    have hnn : 0 ≤ (u + t • w) ⬝ᵥ (A *ᵥ (u + t • w)) := by
      simpa using hA.dotProduct_mulVec_nonneg (u + t • w)
    have huw : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ w := by rw [← dotProduct_mulVec_transpose, hsymm.eq]
    have hexp :
        (u + t • w) ⬝ᵥ (A *ᵥ (u + t • w)) = 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hu, huw]; dsimp only [w]; ring
    linarith
  have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hc_nn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by simpa using hA.dotProduct_mulVec_nonneg w
  have hww : w ⬝ᵥ w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hww_nn (Ne.symm hne)
    have hden : 0 < w ⬝ᵥ (A *ᵥ w) + 1 := by linarith
    have ht := hquad (-(w ⬝ᵥ w) / (w ⬝ᵥ (A *ᵥ w) + 1))
    have hcalc : 2 * (-(w ⬝ᵥ w) / (w ⬝ᵥ (A *ᵥ w) + 1)) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / (w ⬝ᵥ (A *ᵥ w) + 1)) ^ 2 * (w ⬝ᵥ (A *ᵥ w)) =
        -((w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (A *ᵥ w) + 2)) / (w ⬝ᵥ (A *ᵥ w) + 1) ^ 2 := by
      field_simp [hden.ne']; ring
    have hneg : -((w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (A *ᵥ w) + 2)) / (w ⬝ᵥ (A *ᵥ w) + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hpos) (by linarith)))
        (sq_pos_of_pos hden)
    linarith
  ext i
  exact mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (w j)).mp hww i (Finset.mem_univ i)

private theorem dualization_zero_forward {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {L : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hL : L.IsSymm) (hLu : IsUnit L)
    (h1 : (-L.toBlocks₁₁).PosSemidef) (h2 : L.toBlocks₂₂.PosDef) :
    L⁻¹.toBlocks₂₂.PosSemidef ∧ (-L⁻¹.toBlocks₁₁).PosDef := by
  have hLinv_symm : L⁻¹.IsSymm := isSymm_inv hL
  have hmul : L * L⁻¹ = 1 := mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp hLu)
  have hsplit : ∀ z : p ⊕ q → ℝ,
      L *ᵥ z = Sum.elim (L.toBlocks₁₁ *ᵥ (z ∘ Sum.inl) + L.toBlocks₁₂ *ᵥ (z ∘ Sum.inr))
        (L.toBlocks₁₂ᵀ *ᵥ (z ∘ Sum.inl) + L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr)) := fun z => by
    conv_lhs => rw [← fromBlocks_toBlocks L, isSymm_toBlocks₂₁ hL]
    exact fromBlocks_mulVec _ _ _ _ z
  constructor
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_toBlocks₂₂ hLinv_symm, fun y => ?_⟩
    let z := L⁻¹ *ᵥ Sum.elim (0 : p → ℝ) y
    have hv_eq : L⁻¹.toBlocks₂₂ *ᵥ y = z ∘ Sum.inr := by
      ext j; simp [z, mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₂₂]
    have hLz := hsplit z
    rw [show L *ᵥ z = Sum.elim (0 : p → ℝ) y from by
      dsimp only [z]; rw [mulVec_mulVec, hmul, one_mulVec]] at hLz
    have hu_eq : L.toBlocks₁₁ *ᵥ (z ∘ Sum.inl) + L.toBlocks₁₂ *ᵥ (z ∘ Sum.inr) = 0 := by
      ext i; simpa using (congr_fun hLz (Sum.inl i)).symm
    have hy_eq : L.toBlocks₁₂ᵀ *ᵥ (z ∘ Sum.inl) + L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr) = y := by
      ext j; simpa using (congr_fun hLz (Sum.inr j)).symm
    have hval : y ⬝ᵥ (L⁻¹.toBlocks₂₂ *ᵥ y) =
        (z ∘ Sum.inl) ⬝ᵥ ((-L.toBlocks₁₁) *ᵥ (z ∘ Sum.inl)) +
          (z ∘ Sum.inr) ⬝ᵥ (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr)) := by
      rw [hv_eq, ← hy_eq, add_dotProduct, dotProduct_mulVec_transpose,
        show L.toBlocks₁₂ *ᵥ (z ∘ Sum.inr) = (-L.toBlocks₁₁) *ᵥ (z ∘ Sum.inl) from by
          rw [neg_mulVec]; exact eq_neg_of_add_eq_zero_right hu_eq,
        dotProduct_comm (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr))]
    simpa [star_trivial, hval] using add_nonneg
      (by simpa using h1.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (by simpa using h2.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨(isSymm_toBlocks₁₁ hLinv_symm).neg, fun x hx => ?_⟩
    let z := L⁻¹ *ᵥ Sum.elim x (0 : q → ℝ)
    have hu_eq : L⁻¹.toBlocks₁₁ *ᵥ x = z ∘ Sum.inl := by
      ext i; simp [z, mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₁]
    have hLz := hsplit z
    rw [show L *ᵥ z = Sum.elim x (0 : q → ℝ) from by
      dsimp only [z]; rw [mulVec_mulVec, hmul, one_mulVec]] at hLz
    have hx_eq : L.toBlocks₁₁ *ᵥ (z ∘ Sum.inl) + L.toBlocks₁₂ *ᵥ (z ∘ Sum.inr) = x := by
      ext i; simpa using (congr_fun hLz (Sum.inl i)).symm
    have hv_eq : L.toBlocks₁₂ᵀ *ᵥ (z ∘ Sum.inl) + L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr) = 0 := by
      ext j; simpa using (congr_fun hLz (Sum.inr j)).symm
    have hcross : (L.toBlocks₁₂ *ᵥ (z ∘ Sum.inr)) ⬝ᵥ (z ∘ Sum.inl) =
        -((z ∘ Sum.inr) ⬝ᵥ (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr))) := by
      rw [dotProduct_comm, ← dotProduct_mulVec_transpose, eq_neg_of_add_eq_zero_left hv_eq,
        neg_dotProduct, dotProduct_comm]
    have hval : x ⬝ᵥ ((-L⁻¹.toBlocks₁₁) *ᵥ x) =
        (z ∘ Sum.inl) ⬝ᵥ ((-L.toBlocks₁₁) *ᵥ (z ∘ Sum.inl)) +
          (z ∘ Sum.inr) ⬝ᵥ (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr)) := by
      rw [neg_mulVec, dotProduct_neg, hu_eq, ← hx_eq, add_dotProduct, hcross,
        dotProduct_comm (L.toBlocks₁₁ *ᵥ (z ∘ Sum.inl)), neg_mulVec, dotProduct_neg]; ring
    have ht1_nn : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ ((-L.toBlocks₁₁) *ᵥ (z ∘ Sum.inl)) := by
      simpa using h1.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have ht2_nn : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr)) := by
      simpa using h2.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    simp only [star_trivial, hval]
    by_contra hle; push Not at hle
    have hv0 : z ∘ Sum.inr = 0 := by
      by_contra hvne
      have hpos : 0 < (z ∘ Sum.inr) ⬝ᵥ (L.toBlocks₂₂ *ᵥ (z ∘ Sum.inr)) := by
        simpa using h2.dotProduct_mulVec_pos hvne
      linarith
    have hAu0 : L.toBlocks₁₁ *ᵥ (z ∘ Sum.inl) = 0 := by
      have hneg := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero h1 (by linarith)
      rwa [neg_mulVec, neg_eq_zero] at hneg
    exact hx (by rw [← hx_eq, hAu0, hv0, mulVec_zero, add_zero])

private theorem dualization_zero_backward {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {N : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hN : N.IsSymm) (hNu : IsUnit N)
    (h1 : N.toBlocks₂₂.PosSemidef) (h2 : (-N.toBlocks₁₁).PosDef) :
    (-N⁻¹.toBlocks₁₁).PosSemidef ∧ N⁻¹.toBlocks₂₂.PosDef := by
  let L : Matrix (q ⊕ p) (q ⊕ p) ℝ :=
    fromBlocks (-N.toBlocks₂₂) (-N.toBlocks₂₁) (-N.toBlocks₁₂) (-N.toBlocks₁₁)
  let Linv : Matrix (q ⊕ p) (q ⊕ p) ℝ :=
    fromBlocks (-N⁻¹.toBlocks₂₂) (-N⁻¹.toBlocks₂₁) (-N⁻¹.toBlocks₁₂) (-N⁻¹.toBlocks₁₁)
  have hblk :
      fromBlocks (N.toBlocks₁₁ * N⁻¹.toBlocks₁₁ + N.toBlocks₁₂ * N⁻¹.toBlocks₂₁)
        (N.toBlocks₁₁ * N⁻¹.toBlocks₁₂ + N.toBlocks₁₂ * N⁻¹.toBlocks₂₂)
        (N.toBlocks₂₁ * N⁻¹.toBlocks₁₁ + N.toBlocks₂₂ * N⁻¹.toBlocks₂₁)
        (N.toBlocks₂₁ * N⁻¹.toBlocks₁₂ + N.toBlocks₂₂ * N⁻¹.toBlocks₂₂) =
      fromBlocks (1 : Matrix p p ℝ) 0 0 (1 : Matrix q q ℝ) := by
    rw [← fromBlocks_multiply, fromBlocks_toBlocks, fromBlocks_toBlocks,
      mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hNu), fromBlocks_one]
  rw [fromBlocks_inj] at hblk
  rcases hblk with ⟨h11, h12, h21, h22⟩
  have hLLinv : L * Linv = 1 := by
    dsimp only [L, Linv]; rw [fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    congr 1 <;> rw [add_comm]
    exacts [h22, h21, h12, h11]
  have hL_symm : L.IsSymm := by
    dsimp only [L]
    rw [IsSymm, fromBlocks_transpose, transpose_neg, transpose_neg, transpose_neg, transpose_neg,
      (isSymm_toBlocks₂₂ hN).eq, (isSymm_toBlocks₁₁ hN).eq, isSymm_toBlocks₂₁ hN,
      transpose_transpose]
  obtain ⟨ha, hb⟩ := dualization_zero_forward hL_symm (isUnit_of_mul_right_eq_one hLLinv)
    (by simpa [L] using h1) (by simpa [L] using h2)
  rw [inv_eq_right_inv hLLinv] at ha hb
  exact ⟨by simpa [Linv] using ha, by simpa [Linv] using hb⟩

/-! ### Dualization lemma (`lem:dualizationLemma`, Lemma 5.1) -/

/-- Real symmetric nonsingular dualization lemma: the non-strict primal quadratic matrix
inequality and strict lower-right positivity condition hold for `M` and `W` if and only if the
non-strict dual inequality and strict upper-left negativity condition hold for `M⁻¹` and `W`. -/
theorem dualizationLemma {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    {M : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hM : M.IsSymm) (hMu : IsUnit M) (W : Matrix q p ℝ) :
    (-((Matrix.fromRows (1 : Matrix p p ℝ) W)ᵀ * M *
        Matrix.fromRows (1 : Matrix p p ℝ) W)).PosSemidef ∧
      ((Matrix.fromRows (0 : Matrix p q ℝ) (1 : Matrix q q ℝ))ᵀ * M *
        Matrix.fromRows (0 : Matrix p q ℝ) (1 : Matrix q q ℝ)).PosDef ↔
    ((Matrix.fromRows Wᵀ (-1 : Matrix q q ℝ))ᵀ * M⁻¹ *
        Matrix.fromRows Wᵀ (-1 : Matrix q q ℝ)).PosSemidef ∧
      (-((Matrix.fromRows (1 : Matrix p p ℝ) (0 : Matrix q p ℝ))ᵀ * M⁻¹ *
        Matrix.fromRows (1 : Matrix p p ℝ) (0 : Matrix q p ℝ))).PosDef := by
  let T : Matrix (p ⊕ q) (p ⊕ q) ℝ := fromBlocks (1 : Matrix p p ℝ) 0 W (1 : Matrix q q ℝ)
  let Tinv : Matrix (p ⊕ q) (p ⊕ q) ℝ := fromBlocks (1 : Matrix p p ℝ) 0 (-W) (1 : Matrix q q ℝ)
  let L : Matrix (p ⊕ q) (p ⊕ q) ℝ := Tᵀ * M * T
  let N : Matrix (p ⊕ q) (p ⊕ q) ℝ := Tinv * M⁻¹ * Tinvᵀ
  have hTTinv : T * Tinv = 1 := by simp [T, Tinv, fromBlocks_multiply, fromBlocks_one]
  have hTinvT : Tinv * T = 1 := by simp [T, Tinv, fromBlocks_multiply, fromBlocks_one]
  have hLN : L * N = 1 := by
    calc
      L * N = Tᵀ * M * (T * Tinv) * M⁻¹ * Tinvᵀ := by simp only [L, N, Matrix.mul_assoc]
      _ = Tᵀ * (M * M⁻¹) * Tinvᵀ := by rw [hTTinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Tᵀ * Tinvᵀ := by
        rw [mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hMu), Matrix.mul_one]
      _ = 1 := by rw [← transpose_mul, hTinvT, transpose_one]
  have hNL : N * L = 1 := by
    calc
      N * L = Tinv * M⁻¹ * (Tinvᵀ * Tᵀ) * M * T := by simp only [L, N, Matrix.mul_assoc]
      _ = Tinv * (M⁻¹ * M) * T := by
        rw [← transpose_mul, hTTinv, transpose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Tinv * T := by
        rw [nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hMu), Matrix.mul_one]
      _ = 1 := hTinvT
  have hL_symm : L.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, ← Matrix.mul_assoc]
  have hN_symm : N.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (isSymm_inv hM).eq,
      ← Matrix.mul_assoc]
  have hL_blk : L = fromBlocks ((fromRows (1 : Matrix p p ℝ) W)ᵀ * M * fromRows 1 W)
      ((fromRows (1 : Matrix p p ℝ) W)ᵀ * M * fromRows 0 1)
      ((fromRows (0 : Matrix p q ℝ) 1)ᵀ * M * fromRows 1 W)
      ((fromRows (0 : Matrix p q ℝ) 1)ᵀ * M * fromRows 0 1) := by
    dsimp only [L]
    rw [show T = fromCols (fromRows (1 : Matrix p p ℝ) W) (fromRows 0 1) from by
      ext a b; cases a <;> cases b <;> simp [T], transpose_fromCols_mul_mul_fromCols]
  have hN_blk : N = fromBlocks ((fromRows (1 : Matrix p p ℝ) 0)ᵀ * M⁻¹ * fromRows 1 0)
      ((fromRows (1 : Matrix p p ℝ) 0)ᵀ * M⁻¹ * (-fromRows Wᵀ (-1 : Matrix q q ℝ)))
      ((-fromRows Wᵀ (-1 : Matrix q q ℝ))ᵀ * M⁻¹ * fromRows 1 0)
      ((fromRows Wᵀ (-1 : Matrix q q ℝ))ᵀ * M⁻¹ * fromRows Wᵀ (-1)) := by
    rw [show N = (Tinvᵀ)ᵀ * M⁻¹ * Tinvᵀ from by simp [N],
      show Tinvᵀ = fromCols (fromRows (1 : Matrix p p ℝ) 0) (-fromRows Wᵀ (-1 : Matrix q q ℝ))
        from by ext a b; cases a <;> cases b <;> simp [Tinv, Matrix.one_apply, eq_comm],
      transpose_fromCols_mul_mul_fromCols]
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ha, hb⟩ := dualization_zero_forward hL_symm (isUnit_of_mul_right_eq_one hLN)
      (by rwa [hL_blk, toBlocks_fromBlocks₁₁]) (by rwa [hL_blk, toBlocks_fromBlocks₂₂])
    rw [inv_eq_right_inv hLN, hN_blk, toBlocks_fromBlocks₂₂] at ha
    rw [inv_eq_right_inv hLN, hN_blk, toBlocks_fromBlocks₁₁] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨ha, hb⟩ := dualization_zero_backward hN_symm (isUnit_of_mul_right_eq_one hNL)
      (by rwa [hN_blk, toBlocks_fromBlocks₂₂]) (by rwa [hN_blk, toBlocks_fromBlocks₁₁])
    rw [inv_eq_right_inv hNL, hL_blk, toBlocks_fromBlocks₁₁] at ha
    rw [inv_eq_right_inv hNL, hL_blk, toBlocks_fromBlocks₂₂] at hb
    exact ⟨ha, hb⟩

/-! ### Primal and dual quadratic stabilization inequalities -/

/-- Primal quadratic stabilization matrix `(1, G(fK, AK))ᵀ diag(-P, P) (1, G(fK, AK))`. -/
def primalStabilizationMatrix [Fintype n] [DecidableEq n]
    (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (closedLoopMatrix fK AK))ᵀ *
    Matrix.fromBlocks (-P) 0 0 P *
    Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (closedLoopMatrix fK AK)

theorem primalStabilizationMatrix_def [Fintype n] [DecidableEq n]
    (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    primalStabilizationMatrix P fK AK =
      (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (closedLoopMatrix fK AK))ᵀ *
        Matrix.fromBlocks (-P) 0 0 P *
        Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (closedLoopMatrix fK AK) := by rfl

/-- Dual quadratic stabilization matrix `(G(fK, AK)ᵀ, 1)ᵀ diag(-Ptilde, Ptilde) (G(fK, AK)ᵀ, 1)`. -/
def dualStabilizationMatrix [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  (Matrix.fromRows (closedLoopMatrix fK AK)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ *
    Matrix.fromBlocks (-Ptilde) 0 0 Ptilde *
    Matrix.fromRows (closedLoopMatrix fK AK)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)

theorem dualStabilizationMatrix_def [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    dualStabilizationMatrix Ptilde fK AK =
      (Matrix.fromRows (closedLoopMatrix fK AK)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ *
        Matrix.fromBlocks (-Ptilde) 0 0 Ptilde *
        Matrix.fromRows (closedLoopMatrix fK AK)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) := by rfl

/-- Expanded form of the primal quadratic stabilization matrix. -/
theorem primalStabilizationMatrix_eq [Fintype n] [DecidableEq n]
    (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    primalStabilizationMatrix P fK AK =
      (closedLoopMatrix fK AK)ᵀ * P * closedLoopMatrix fK AK - P := by
  rw [primalStabilizationMatrix_def, fromRows_transpose_mul_fromBlocks_diag]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]; abel

/-- Expanded form of the dual quadratic stabilization matrix. -/
theorem dualStabilizationMatrix_eq [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    dualStabilizationMatrix Ptilde fK AK =
      Ptilde - closedLoopMatrix fK AK * Ptilde * (closedLoopMatrix fK AK)ᵀ := by
  rw [dualStabilizationMatrix_def, fromRows_transpose_mul_fromBlocks_diag]
  simp only [transpose_transpose, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul]; abel

/-- Equivalence between primal quadratic stabilization with `P ≻ 0` and dual quadratic
stabilization with `P⁻¹`, obtained directly from `dualizationLemma`. -/
theorem primal_iff_dual_stabilization [Fintype n] [DecidableEq n]
    {P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hP : P.PosDef) (fK : n → ℝ) (AK : Matrix n n ℝ) :
    (-primalStabilizationMatrix P fK AK).PosSemidef ↔
      (dualStabilizationMatrix P⁻¹ fK AK).PosSemidef := by
  let M : Matrix ((Unit ⊕ n) ⊕ (Unit ⊕ n)) ((Unit ⊕ n) ⊕ (Unit ⊕ n)) ℝ := fromBlocks (-P) 0 0 P
  let Minv : Matrix ((Unit ⊕ n) ⊕ (Unit ⊕ n)) ((Unit ⊕ n) ⊕ (Unit ⊕ n)) ℝ :=
    fromBlocks (-P⁻¹) 0 0 P⁻¹
  have hPsymm : P.IsSymm := hP.isHermitian
  have hM_symm : M.IsSymm := by
    dsimp only [M]; rw [IsSymm, fromBlocks_transpose, transpose_neg, transpose_zero, hPsymm.eq]
  have hMMinv : M * Minv = 1 := by
    dsimp only [M, Minv]; rw [fromBlocks_multiply, ← fromBlocks_one]; simp [posDef_mul_inv hP]
  have hMinv_eq : M⁻¹ = Minv := inv_eq_right_inv hMMinv
  have hdual := dualizationLemma hM_symm (isUnit_of_mul_right_eq_one hMMinv)
    (closedLoopMatrix fK AK)
  have hprimal_pos :
      ((fromRows (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 1)ᵀ * M * fromRows 0 1).PosDef := by
    dsimp only [M]; rw [fromRows_transpose_mul_fromBlocks_diag]; simpa using hP
  have hdual_pos :
      (-((fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)
          (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ * M⁻¹ *
        fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)
          (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))).PosDef := by
    rw [hMinv_eq]; dsimp only [Minv]; rw [fromRows_transpose_mul_fromBlocks_diag]
    simpa using hP.inv
  have hdual_eq :
      (fromRows (closedLoopMatrix fK AK)ᵀ (-1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ * M⁻¹ *
          fromRows (closedLoopMatrix fK AK)ᵀ (-1) =
        dualStabilizationMatrix P⁻¹ fK AK := by
    rw [hMinv_eq, dualStabilizationMatrix_eq]; dsimp only [Minv]
    rw [fromRows_transpose_mul_fromBlocks_diag]
    simp only [transpose_transpose, transpose_neg, transpose_one, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, neg_neg]; abel
  rw [hdual_eq] at hdual
  exact ⟨fun hp => (hdual.mp ⟨hp, hprimal_pos⟩).1, fun hd => (hdual.mpr ⟨hd, hdual_pos⟩).1⟩

/-- Existence of a positive definite primal Lyapunov matrix is equivalent to existence of a
positive definite dual Lyapunov matrix. -/
theorem exists_primal_stabilization_iff_exists_dual_stabilization [Fintype n] [DecidableEq n]
    (fK : n → ℝ) (AK : Matrix n n ℝ) :
    (∃ P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ,
      P.PosDef ∧ (-primalStabilizationMatrix P fK AK).PosSemidef) ↔
    (∃ Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ,
      Ptilde.PosDef ∧ (dualStabilizationMatrix Ptilde fK AK).PosSemidef) := by
  constructor
  · rintro ⟨P, hP, hstab⟩
    exact ⟨P⁻¹, hP.inv, (primal_iff_dual_stabilization hP fK AK).mp hstab⟩
  · rintro ⟨Ptilde, hPtilde, hstab⟩
    refine ⟨Ptilde⁻¹, hPtilde.inv, ?_⟩
    rw [primal_iff_dual_stabilization hPtilde.inv fK AK, inv_eq_right_inv (posDef_inv_mul hPtilde)]
    exact hstab

/-! ### Moment lift and reshaped dual matrix inequality -/

/-- Rank-lifting map embedding `(Ptilde, Ktilde)` into a block moment matrix
`[[Ptilde, Ktildeᵀ], [Ktilde, Ktilde * Ptilde⁻¹ * Ktildeᵀ]]`. -/
noncomputable def momentLift [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromBlocks Ptilde Ktildeᵀ Ktilde (Ktilde * Ptilde⁻¹ * Ktildeᵀ)

theorem momentLift_def [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    momentLift Ptilde Ktilde =
      Matrix.fromBlocks Ptilde Ktildeᵀ Ktilde (Ktilde * Ptilde⁻¹ * Ktildeᵀ) := by rfl

@[simp]
theorem momentLift_toBlocks₁₁ [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    (momentLift Ptilde Ktilde).toBlocks₁₁ = Ptilde := by
  rw [momentLift_def, toBlocks_fromBlocks₁₁]

@[simp]
theorem momentLift_toBlocks₁₂ [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    (momentLift Ptilde Ktilde).toBlocks₁₂ = Ktildeᵀ := by
  rw [momentLift_def, toBlocks_fromBlocks₁₂]

@[simp]
theorem momentLift_toBlocks₂₁ [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    (momentLift Ptilde Ktilde).toBlocks₂₁ = Ktilde := by
  rw [momentLift_def, toBlocks_fromBlocks₂₁]

@[simp]
theorem momentLift_toBlocks₂₂ [Fintype n] [DecidableEq n]
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    (momentLift Ptilde Ktilde).toBlocks₂₂ = Ktilde * Ptilde⁻¹ * Ktildeᵀ := by
  rw [momentLift_def, toBlocks_fromBlocks₂₂]

/-- Congruence factorization of `momentLift Ptilde Ktilde` for positive definite `Ptilde`. -/
theorem momentLift_eq_mul_transpose [Fintype n] [DecidableEq n]
    {Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hP : Ptilde.PosDef)
    (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    momentLift Ptilde Ktilde =
      Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde * Ptilde⁻¹) * Ptilde *
        (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde * Ptilde⁻¹))ᵀ := by
  have hPinv_symm : Ptilde⁻¹.IsSymm := isSymm_inv hP.isHermitian
  rw [momentLift_def, transpose_fromRows, transpose_one, fromRows_mul, fromRows_mul_fromCols]
  simp only [Matrix.one_mul, Matrix.mul_one, transpose_mul, hPinv_symm.eq]
  congr 1
  · rw [← Matrix.mul_assoc, posDef_mul_inv hP, Matrix.one_mul]
  · rw [Matrix.mul_assoc, posDef_inv_mul hP, Matrix.mul_one]
  · rw [Matrix.mul_assoc Ktilde Ptilde⁻¹ Ptilde, posDef_inv_mul hP, Matrix.mul_one,
      Matrix.mul_assoc]

/-- The lifted moment matrix `momentLift Ptilde Ktilde` is positive semidefinite whenever
`Ptilde ≻ 0`. -/
theorem momentLift_posSemidef [Fintype n] [Finite m] [DecidableEq n]
    {Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hP : Ptilde.PosDef)
    (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    (momentLift Ptilde Ktilde).PosSemidef := by
  rw [momentLift_eq_mul_transpose hP Ktilde]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hP.posSemidef.mul_mul_conjTranspose_same
      (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde * Ptilde⁻¹))

/-- Reshaped dual stabilization matrix in the convexifying variables `(Ptilde, Ktilde)`. -/
noncomputable def reshapedDualMatrix [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  (Matrix.fromRows (dynamicsMatrix f A B)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ *
    Matrix.fromBlocks (-momentLift Ptilde Ktilde) 0 0 Ptilde *
    Matrix.fromRows (dynamicsMatrix f A B)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ)

theorem reshapedDualMatrix_def [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    reshapedDualMatrix f A B Ptilde Ktilde =
      (Matrix.fromRows (dynamicsMatrix f A B)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ))ᵀ *
        Matrix.fromBlocks (-momentLift Ptilde Ktilde) 0 0 Ptilde *
        Matrix.fromRows (dynamicsMatrix f A B)ᵀ (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) := by rfl

/-- Identification of the reshaped dual matrix with the moment residual operator evaluated at
`momentLift Ptilde Ktilde` with zero disturbance covariance. -/
theorem reshapedDualMatrix_eq_momentOperator [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ) :
    reshapedDualMatrix f A B Ptilde Ktilde =
      momentOperator f A B (momentLift Ptilde Ktilde) (momentLift Ptilde Ktilde) 0 := by
  rw [reshapedDualMatrix_def, fromRows_transpose_mul_fromBlocks_diag, momentOperator_def,
    momentLift_toBlocks₁₁, noiseBlock_zero, sub_zero]
  simp only [transpose_transpose, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul]; abel

/-- Under the convexifying change of variables `Ktilde = [k¹, K²] * Ptilde` with `Ptilde ≻ 0`,
the reshaped dual matrix equals the dual quadratic stabilization matrix of the closed loop
`(f + B *ᵥ k¹, A + B * K²)`. -/
theorem reshapedDualMatrix_eq_dualStabilizationMatrix [Fintype n] [Fintype m] [DecidableEq n]
    (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hP : Ptilde.PosDef)
    {k1 : m → ℝ} {K2 : Matrix m n ℝ} {Ktilde : Matrix m (Unit ⊕ n) ℝ}
    (hK : Ktilde = gainMatrix k1 K2 * Ptilde) :
    reshapedDualMatrix f A B Ptilde Ktilde =
      dualStabilizationMatrix Ptilde (f + B *ᵥ k1) (A + B * K2) := by
  have hKinv : Ktilde * Ptilde⁻¹ = gainMatrix k1 K2 := by
    rw [hK, Matrix.mul_assoc, posDef_mul_inv hP, Matrix.mul_one]
  rw [reshapedDualMatrix_eq_momentOperator, momentOperator_def, momentLift_toBlocks₁₁,
    dualStabilizationMatrix_eq, momentLift_eq_mul_transpose hP Ktilde, hKinv, noiseBlock_zero,
    sub_zero]
  congr 1
  rw [← dynamicsMatrix_mul_fromRows_one_gain f A B k1 K2, transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Variable transform equivalence and sign errata counterexample -/

/-- Counterexample showing that the literal minus signs printed in the variable transform produce
a matrix `S_lit := -momentLift Ptilde Ktilde` that violates both `S_lit ⪰ 0` and
`F̃(S_lit, S_lit, 0) ⪰ 0` for a feasible pair `(Ptilde, Ktilde)` with `Ptilde ≻ 0`. -/
theorem variableTransform_literal_minus_sign_counterexample :
    let f : Fin 1 → ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Ptilde : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := 1
    let Ktilde : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := 0
    let S_lit : Matrix ((Unit ⊕ Fin 1) ⊕ Fin 1) ((Unit ⊕ Fin 1) ⊕ Fin 1) ℝ :=
      -momentLift Ptilde Ktilde
    Ptilde.PosDef ∧
      (reshapedDualMatrix f A B Ptilde Ktilde).PosSemidef ∧
      ¬ S_lit.PosSemidef ∧
      ¬ (momentOperator f A B S_lit S_lit 0).PosSemidef := by
  intro f A B Ptilde Ktilde S_lit
  have hP : Ptilde.PosDef := Matrix.PosDef.one
  have hR_eq : reshapedDualMatrix f A B Ptilde Ktilde =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have hK : Ktilde = gainMatrix (0 : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) * Ptilde := by
      ext j a; cases a <;> simp [Ktilde, Ptilde]
    rw [reshapedDualMatrix_eq_dualStabilizationMatrix f A B hP hK, dualStabilizationMatrix_eq]
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp [Ptilde, f, A, B, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Ptilde, f, A, B, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Ptilde, f, A, B, Matrix.mul_apply, Fintype.sum_sum_type]
    · fin_cases i; fin_cases j
      simp [Ptilde, f, A, B, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hR_psd : (reshapedDualMatrix f A B Ptilde Ktilde).PosSemidef := by
    rw [hR_eq, posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]; simp,
      fun v => ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_mul, zero_add, add_zero]
    nlinarith [sq_nonneg (v (Sum.inr default))]
  have hSlit_not_psd : ¬ S_lit.PosSemidef := fun hpsd => by
    have hnn : 0 ≤ S_lit (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inl ())) := hpsd.diag_nonneg
    simp [S_lit, momentLift_def, Ptilde] at hnn
    linarith
  have hF_not_psd : ¬ (momentOperator f A B S_lit S_lit 0).PosSemidef := fun hpsd => by
    have hF_eq : momentOperator f A B S_lit S_lit 0 = -reshapedDualMatrix f A B Ptilde Ktilde := by
      rw [reshapedDualMatrix_eq_momentOperator, momentOperator_def, momentOperator_def,
        noiseBlock_zero, sub_zero, sub_zero,
        show S_lit.toBlocks₁₁ = -(momentLift Ptilde Ktilde).toBlocks₁₁ from by
          ext a b; simp [S_lit, toBlocks₁₁]]
      simp only [S_lit, Matrix.mul_neg, Matrix.neg_mul]; abel
    have hnn : 0 ≤ momentOperator f A B S_lit S_lit 0 (Sum.inr 0) (Sum.inr 0) := hpsd.diag_nonneg
    rw [hF_eq, hR_eq] at hnn
    simp only [Matrix.neg_apply, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hnn
    linarith
  exact ⟨hP, hR_psd, hSlit_not_psd, hF_not_psd⟩

/-- Repaired feasibility equivalence between the reshaped dual matrix inequality (with `Ptilde ≻ 0`)
and the moment residual inequality `F̃(S, S, 0) ⪰ 0` (with `S ⪰ 0` and `S.toBlocks₁₁ ≻ 0`). -/
theorem reshapedDualMI_feasible_iff_momentOperator_feasible [Fintype n] [Fintype m]
    [DecidableEq n] (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∃ (Ptilde : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (Ktilde : Matrix m (Unit ⊕ n) ℝ),
      Ptilde.PosDef ∧ (reshapedDualMatrix f A B Ptilde Ktilde).PosSemidef) ↔
    (∃ S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ,
      S.PosSemidef ∧ S.toBlocks₁₁.PosDef ∧ (momentOperator f A B S S 0).PosSemidef) := by
  constructor
  · rintro ⟨Ptilde, Ktilde, hP, hR⟩
    exact ⟨momentLift Ptilde Ktilde, momentLift_posSemidef hP Ktilde, by simpa using hP,
      by rwa [← reshapedDualMatrix_eq_momentOperator]⟩
  · rintro ⟨S, hS, hS11, hF⟩
    classical
    let Ptilde := S.toBlocks₁₁
    let Ktilde := S.toBlocks₂₁
    let S' := momentLift Ptilde Ktilde
    let Sv := S.toBlocks₂₂ - Ktilde * Ptilde⁻¹ * Ktildeᵀ
    let E : Matrix ((Unit ⊕ n) ⊕ m) m ℝ := fromRows (0 : Matrix (Unit ⊕ n) m ℝ) 1
    let X : Matrix ((Unit ⊕ n) ⊕ m) m ℝ := fromRows (-(Ptilde⁻¹ * Ktildeᵀ)) 1
    have hPinv_symm : Ptilde⁻¹.IsSymm := isSymm_inv hS11.isHermitian
    have hSsymm : S.IsSymm := hS.isHermitian
    have h12 : S.toBlocks₁₂ = Ktildeᵀ := by
      rw [show Ktilde = S.toBlocks₂₁ from rfl, isSymm_toBlocks₂₁ hSsymm, transpose_transpose]
    have hSv_psd : Sv.PosSemidef := by
      have hSv_eq : Sv = Xᵀ * S * X := by
        conv_rhs => rw [← fromBlocks_toBlocks S]
        rw [show X = fromRows (-(Ptilde⁻¹ * Ktildeᵀ)) 1 from rfl, transpose_fromRows,
          transpose_neg, transpose_mul, transpose_transpose, hPinv_symm.eq, transpose_one,
          fromCols_mul_fromBlocks, fromCols_mul_fromRows]
        simp only [show S.toBlocks₁₁ = Ptilde from rfl, show S.toBlocks₂₁ = Ktilde from rfl, h12,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ptilde⁻¹ Ptilde _, posDef_inv_mul hS11, Matrix.one_mul]
        dsimp only [Sv]; rw [Matrix.mul_assoc]; abel
      rw [hSv_eq]
      simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same X
    have hS_decomp : S = S' + E * Sv * Eᵀ := by
      have hdiag : E * Sv * Eᵀ = fromBlocks (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 0 0 Sv := by
        dsimp only [E]
        rw [transpose_fromRows, transpose_zero, transpose_one, fromRows_mul, fromRows_mul_fromCols]
        simp
      rw [hdiag]
      conv_lhs => rw [← fromBlocks_toBlocks S]
      rw [show S' = fromBlocks Ptilde Ktildeᵀ Ktilde (Ktilde * Ptilde⁻¹ * Ktildeᵀ) from
        momentLift_def Ptilde Ktilde, fromBlocks_add]
      simp [Ptilde, Ktilde, h12, Sv]
    have hpert_psd :
        (dynamicsMatrix f A B * (E * Sv * Eᵀ) * (dynamicsMatrix f A B)ᵀ).PosSemidef := by
      have hfac : dynamicsMatrix f A B * (E * Sv * Eᵀ) * (dynamicsMatrix f A B)ᵀ =
          (dynamicsMatrix f A B * E) * Sv * (dynamicsMatrix f A B * E)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hfac]
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hSv_psd.mul_mul_conjTranspose_same (dynamicsMatrix f A B * E)
    have hF'_eq : momentOperator f A B S' S' 0 =
        momentOperator f A B S S 0 +
          dynamicsMatrix f A B * (E * Sv * Eᵀ) * (dynamicsMatrix f A B)ᵀ := by
      rw [momentOperator_def, momentOperator_def, show S'.toBlocks₁₁ = S.toBlocks₁₁ from by
        simp [S', Ptilde], hS_decomp, Matrix.mul_add, Matrix.add_mul,
        show (S' + E * Sv * Eᵀ).toBlocks₁₁ = S'.toBlocks₁₁ from by
          ext a b; simp [E, toBlocks₁₁]]
      abel
    refine ⟨Ptilde, Ktilde, hS11, ?_⟩
    rw [reshapedDualMatrix_eq_momentOperator, show momentLift Ptilde Ktilde = S' from rfl, hF'_eq]
    exact hF.add hpert_psd

/-- End-to-end equivalence between existence of a quadratically stabilizing affine state-feedback
controller and feasibility of the moment operator inequality `F̃(S, S, 0) ⪰ 0` with `S ⪰ 0` and
`S.toBlocks₁₁ ≻ 0`. -/
theorem exists_stabilizing_controller_iff_momentOperator_feasible [Fintype n] [Fintype m]
    [DecidableEq n] (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∃ (k1 : m → ℝ) (K2 : Matrix m n ℝ) (P : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ),
      P.PosDef ∧ (-primalStabilizationMatrix P (f + B *ᵥ k1) (A + B * K2)).PosSemidef) ↔
    (∃ S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ,
      S.PosSemidef ∧ S.toBlocks₁₁.PosDef ∧ (momentOperator f A B S S 0).PosSemidef) := by
  rw [← reshapedDualMI_feasible_iff_momentOperator_feasible f A B]
  constructor
  · rintro ⟨k1, K2, P, hP, hstab⟩
    obtain ⟨Ptilde, hPtilde, hdual⟩ :=
      (exists_primal_stabilization_iff_exists_dual_stabilization (f + B *ᵥ k1) (A + B * K2)).mp
        ⟨P, hP, hstab⟩
    exact ⟨Ptilde, gainMatrix k1 K2 * Ptilde, hPtilde, by
      rwa [reshapedDualMatrix_eq_dualStabilizationMatrix f A B hPtilde rfl]⟩
  · rintro ⟨Ptilde, Ktilde, hPtilde, hR⟩
    let K := Ktilde * Ptilde⁻¹
    let k1 : m → ℝ := fun j => K j (Sum.inl ())
    let K2 : Matrix m n ℝ := Matrix.of fun j i => K j (Sum.inr i)
    have hK : Ktilde = gainMatrix k1 K2 * Ptilde := by
      rw [show gainMatrix k1 K2 = K from by ext j a; rcases a with ⟨⟩ | i <;> simp [k1, K2]]
      dsimp only [K]; rw [Matrix.mul_assoc, posDef_inv_mul hPtilde, Matrix.mul_one]
    rw [reshapedDualMatrix_eq_dualStabilizationMatrix f A B hPtilde hK] at hR
    obtain ⟨P, hP, hstab⟩ :=
      (exists_primal_stabilization_iff_exists_dual_stabilization (f + B *ᵥ k1) (A + B * K2)).mpr
        ⟨Ptilde, hPtilde, hR⟩
    exact ⟨k1, K2, P, hP, hstab⟩

end

end Papers.arxiv_2403_15228
