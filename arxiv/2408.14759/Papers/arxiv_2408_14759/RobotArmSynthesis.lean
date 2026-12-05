module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14759.Stability
public import Papers.arxiv_2408_14759.RobotArmExample

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2408_14759.Lemma4Analysis

/-!
# Explicit DPO-MPC Offline OP2 and OP3 Synthesis for the Section 5 Robot Arm System

This module constructs explicit, zero-`sorry`, standard-Lean-axioms offline **OP2** and **OP3**
witnesses and proofs on the Section 5 single-link robot arm benchmark `robotArmFMJS` (`N = 4` modes,
`t = 2` plant rules, `v = 2` controller rules, `n_x = 2`, `n_u = 1`) using the paper's exact
feedback gains `robotArmK`, cost weights `robotArmS`, `robotArmR`, constraint matrix `robotArmPhi`,
and hard bounds `robotArmUMax`, `robotArmXMax`.

## Main declarations

* `intToRealMat`, `det2Int`, `adj2Int`, `isPosDef2Int`, `isPosDef4BlocksInt`,
  `posDef_intToRealMat_of_isPosDef2Int`, `posDef_sqMat2_of_isPosDef2Int`,
  `posDef_neg_fromBlocks₁₁`, `posDef_neg_fromBlocks₂₂`, `posDef_augMat2_of_blocks`,
  `convex_sub_congruence_posDef`, `transpose_eq_of_posDef`: Exact integer/rational matrix
  mirrors and Schur-complement positive-definiteness helpers.
* `robotArmPInt`, `robotArmAInt`, `robotArmBInt`, `robotArmKInt`, `robotArmAclInt`,
  `robotArmP_eq_int`, `robotArmB_eq_int`, `robotArmK_eq_int`, `robotArmBeta_t_bounds`,
  `robotArmAcl_rule0_eq_int`, `robotArmAcl_rule1_eq_conv`: Exact integer system mirrors for
  `robotArmFMJS` and `robotArmK`.
* `robotArmSigma`, `robotArmW`, `robotArmGMat`, `robotArmKTilde`, `robotArmUMat`, `robotArmXMat`,
  `robotArm_recoveredGain`, `robotArmOP2`: Explicit offline **OP2** solution and feasibility proof.
* `robotArmLInt`, `robotArmMInt`, `robotArmFInt`, `robotArmXInt`, `robotArmYInt`, `robotArmDF`,
  `robotArmM`, `robotArmLMat`, `robotArmE`, `robotArmF`, `robotArmX`, `robotArmY`, `robotArmUBold`,
  `robotArmXBold`, `robotArmController`, `robotArmController_nonzero`, `robotArmOP3`: Explicit
  offline **OP3** solution, nonzero dynamic controller `robotArmController`, and feasibility proof.
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Exact Integer/Rational Helpers and PosDef / Convexity Infrastructure -/

/-- Real matrix cast of an integer matrix entrywise. -/
def intToRealMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  M.map ((↑) : ℤ → ℝ)

theorem intToRealMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (r : Fin m)
    (c : Fin n) : intToRealMat M r c = (M r c : ℝ) := rfl

theorem intToRealMat_one {n : ℕ} :
    intToRealMat (1 : Matrix (Fin n) (Fin n) ℤ) = (1 : SqMat n) := by
  ext r c; by_cases h : r = c <;> simp [intToRealMat, Matrix.one_apply, h]

theorem intToRealMat_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (A * B) = intToRealMat A * intToRealMat B := by
  ext r c; simp [intToRealMat, Matrix.mul_apply]

theorem intToRealMat_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (A + B) = intToRealMat A + intToRealMat B := by
  ext r c; simp [intToRealMat]

theorem intToRealMat_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (A - B) = intToRealMat A - intToRealMat B := by
  ext r c; simp [intToRealMat]

theorem intToRealMat_smul {m n : ℕ} (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (k • A) = (k : ℝ) • intToRealMat A := by
  ext r c; simp [intToRealMat]

private theorem intToRealMat_nsmul {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (k • A) = (k : ℝ) • intToRealMat A := by
  ext r c; simp [intToRealMat]

theorem intToRealMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat Aᵀ = (intToRealMat A)ᵀ := by
  ext r c; rfl

theorem intToRealMat_sum {ι : Type*} [Fintype ι] {m n : ℕ}
    (A : ι → Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (∑ i : ι, A i) = ∑ i : ι, intToRealMat (A i) := by
  ext r c; simp [intToRealMat, Matrix.sum_apply]

theorem transpose_eq_of_posDef {n : Type*} {A : Matrix n n ℝ}
    (hA : A.PosDef) : Aᵀ = A := by
  have h := hA.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h

private theorem transpose_eq_of_posSemidef {n : Type*} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  have h := hA.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Exact integer determinant of a $2 \times 2$ matrix. -/
def det2Int (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Exact integer adjugate of a $2 \times 2$ matrix. -/
def adj2Int (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]

/-- Decidable Sylvester positive-definiteness check for a $2 \times 2$ integer matrix. -/
def isPosDef2Int (M : Matrix (Fin 2) (Fin 2) ℤ) : Bool :=
  decide (M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 < det2Int M)

/-- Decidable Schur-complement positive-definiteness check for a $2 \times 2$ block integer
matrix. -/
def isPosDef4BlocksInt (M11 M12 M22 : Matrix (Fin 2) (Fin 2) ℤ) : Bool :=
  isPosDef2Int M11 && isPosDef2Int (det2Int M11 • M22 - M12ᵀ * adj2Int M11 * M12)

private theorem posDef_of_two_by_two {A : SqMat 2} (h_symm : A 0 1 = A 1 0) (h00 : 0 < A 0 0)
    (hdet : 0 < A 0 0 * A 1 1 - A 0 1 * A 0 1) : A.PosDef := by
  have h_herm : A.IsHermitian := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [h_symm]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x hx => ?_⟩
  have h_id : A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) =
      (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 * A 0 1) * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h_symm]; ring
  have h_pos : 0 < A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [h_id]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i <;> assumption)
      have hsq : 0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 := by
        rw [hx1, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      positivity
    · have hsq : 0 < (A 0 0 * A 1 1 - A 0 1 * A 0 1) * x 1 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      positivity
  exact pos_of_mul_pos_right h_pos h00.le

theorem posDef_intToRealMat_of_isPosDef2Int {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : isPosDef2Int M = true) : (intToRealMat M).PosDef := by
  simp only [isPosDef2Int, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h01, h00, hdet⟩
  rw [det2Int] at hdet
  refine posDef_of_two_by_two ?_ ?_ ?_ <;> simp only [intToRealMat_apply]
  · exact_mod_cast h01
  · exact_mod_cast h00
  · exact_mod_cast (h01.symm ▸ hdet)

theorem posDef_sqMat2_of_isPosDef2Int {A : SqMat 2} {M : Matrix (Fin 2) (Fin 2) ℤ}
    {scale : ℝ} (hs : 0 < scale) (h_eq : scale • A = intToRealMat M)
    (h : isPosDef2Int M = true) : A.PosDef := by
  have h_inv : A = scale⁻¹ • intToRealMat M := by
    rw [← h_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [h_inv]; exact (posDef_intToRealMat_of_isPosDef2Int h).smul (inv_pos.mpr hs)

private theorem sqMat2_inv_eq_adj {A : SqMat 2} {M : Matrix (Fin 2) (Fin 2) ℤ} {c : ℝ}
    (hc : c ≠ 0) (hd : det2Int M ≠ 0) (hA : A = c • intToRealMat M) :
    A⁻¹ = (c * (det2Int M : ℝ))⁻¹ • intToRealMat (adj2Int M) := by
  have hdr : (det2Int M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine Matrix.inv_eq_right_inv ?_
  have hm : M * adj2Int M = det2Int M • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [adj2Int, det2Int, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hm' := congr_arg intToRealMat hm
  rw [intToRealMat_mul, intToRealMat_smul, intToRealMat_one] at hm'
  rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm', smul_smul]
  rw [show c * (c * (det2Int M : ℝ))⁻¹ * (det2Int M : ℝ) = 1 by field_simp [hc, hdr], one_smul]

theorem posDef_neg_fromBlocks₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n m ℝ} {D : Matrix n n ℝ}
    (hD : D.PosDef) (hS : (A - Bᵀ * D⁻¹ * B).PosDef) :
    (-Matrix.fromBlocks (-A) Bᵀ B (-D)).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  have hB_herm : (Bᵀ * D⁻¹ * B).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul B hD.inv.isHermitian
  have hA_herm : A.IsHermitian := by
    have h := hS.isHermitian.add hB_herm; rwa [sub_add_cancel] at h
  have h_eq : -Matrix.fromBlocks (-A) Bᵀ B (-D) = Matrix.fromBlocks A (-Bᵀ) (-B) D := by
    ext (r | r) (c | c) <;> simp
  have h_herm : (-Matrix.fromBlocks (-A) Bᵀ B (-D)).IsHermitian := by
    rw [h_eq, isHermitian_fromBlocks_iff]
    exact ⟨hA_herm, by simp [conjTranspose_eq_transpose_of_trivial],
      by simp [conjTranspose_eq_transpose_of_trivial], hD.isHermitian⟩
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z hz => ?_⟩
  let x : m → ℝ := z ∘ Sum.inl; let y : n → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by ext (r | r) <;> rfl
  have hD_unit : IsUnit D.det := (isUnit_iff_isUnit_det _).mp hD.isUnit
  have hDT := transpose_eq_of_posDef hD
  let w : n → ℝ := y - D⁻¹ *ᵥ (B *ᵥ x)
  have h_w : w ⬝ᵥ (D *ᵥ w) =
      y ⬝ᵥ (D *ᵥ y) - 2 * (y ⬝ᵥ (B *ᵥ x)) + x ⬝ᵥ ((Bᵀ * D⁻¹ * B) *ᵥ x) := by
    have hD_cancel : D *ᵥ (D⁻¹ *ᵥ (B *ᵥ x)) = B *ᵥ x := by
      rw [mulVec_mulVec, mul_nonsing_inv D hD_unit, one_mulVec]
    have h1 : (D⁻¹ *ᵥ (B *ᵥ x)) ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
      rw [dotProduct_mulVec,
        show (D⁻¹ *ᵥ (B *ᵥ x)) ᵥ* D = (D⁻¹ *ᵥ (B *ᵥ x)) ᵥ* Dᵀ from congr_arg _ hDT.symm,
        vecMul_transpose, hD_cancel, dotProduct_comm]
    have h2 : y ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ (B *ᵥ x))) = y ⬝ᵥ (B *ᵥ x) := by rw [hD_cancel]
    have h3 : (D⁻¹ *ᵥ (B *ᵥ x)) ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ (B *ᵥ x))) =
        x ⬝ᵥ ((Bᵀ * D⁻¹ * B) *ᵥ x) := by
      rw [hD_cancel, dotProduct_comm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x Bᵀ, vecMul_transpose]
    dsimp only [w]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]; ring
  have h_cross : x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h_eval : star z ⬝ᵥ ((-Matrix.fromBlocks (-A) Bᵀ B (-D)) *ᵥ z) =
      x ⬝ᵥ ((A - Bᵀ * D⁻¹ * B) *ᵥ x) + w ⬝ᵥ (D *ᵥ w) := by
    rw [star_trivial, hz_eq, h_eq, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, dotProduct_add, dotProduct_neg,
      h_cross, sub_mulVec, dotProduct_sub, h_w]; ring
  rw [h_eval]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => hz (by rw [hz_eq, hx, hy]; ext (r | r) <;> rfl)
    have hwy : w = y := by simp [w, hx]
    rw [hx, mulVec_zero, dotProduct_zero, zero_add, hwy]
    simpa using (posDef_iff_dotProduct_mulVec.mp hD).2 hy
  · have h1 : 0 < x ⬝ᵥ ((A - Bᵀ * D⁻¹ * B) *ᵥ x) := by
      simpa using (posDef_iff_dotProduct_mulVec.mp hS).2 hx
    have h2 : 0 ≤ w ⬝ᵥ (D *ᵥ w) := by
      simpa using (posSemidef_iff_dotProduct_mulVec.mp hD.posSemidef).2 w
    linarith

theorem posDef_neg_fromBlocks₁₁ {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {U : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hU : U.PosDef) (hS : (D - Bᵀ * U⁻¹ * B).PosDef) :
    (-Matrix.fromBlocks (-U) B Bᵀ (-D)).PosDef := by
  classical
  let _ := Fintype.ofFinite n
  have h22 := posDef_neg_fromBlocks₂₂ hU hS
  have h_herm : (-Matrix.fromBlocks (-U) B Bᵀ (-D)).IsHermitian := by
    have h := h22.isHermitian
    rw [isHermitian_neg_iff, isHermitian_fromBlocks_iff] at h ⊢
    exact ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z hz => ?_⟩
  let z' : n ⊕ m → ℝ := z ∘ Sum.swap
  have hz' : z' ≠ 0 := fun h0 => hz (funext fun i => by
    cases i with
    | inl r => exact congr_fun h0 (Sum.inr r)
    | inr r => exact congr_fun h0 (Sum.inl r))
  convert (posDef_iff_dotProduct_mulVec.mp h22).2 hz' using 1
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, z']
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_ <;> congr 1 <;> rw [add_comm] <;>
    simp [Matrix.fromBlocks, Sum.swap]

theorem posDef_augMat2_of_blocks {A11 A12 A21 A22 : SqMat 2}
    {M11 M12 M22 : Matrix (Fin 2) (Fin 2) ℤ} {scale : ℝ} (hs : 0 < scale)
    (h21 : A21 = A12ᵀ) (h11 : scale • A11 = intToRealMat M11)
    (h12 : scale • A12 = intToRealMat M12) (h22 : scale • A22 = intToRealMat M22)
    (h : isPosDef4BlocksInt M11 M12 M22 = true) :
    (Matrix.fromBlocks A11 A12 A21 A22).PosDef := by
  simp only [isPosDef4BlocksInt, Bool.and_eq_true] at h
  rcases h with ⟨h11_pd, hS22_pd⟩
  have h11_int := h11_pd
  simp only [isPosDef2Int, decide_eq_true_eq] at h11_int
  have hd11_r : (0 : ℝ) < (det2Int M11 : ℝ) := by exact_mod_cast h11_int.2.2
  have hA11_pd : A11.PosDef := posDef_sqMat2_of_isPosDef2Int hs h11 h11_pd
  have hA11_eq : A11 = scale⁻¹ • intToRealMat M11 := by
    rw [← h11, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hA11_inv : A11⁻¹ = (scale / (det2Int M11 : ℝ)) • intToRealMat (adj2Int M11) := by
    rw [sqMat2_inv_eq_adj (inv_ne_zero hs.ne') h11_int.2.2.ne' hA11_eq]
    congr 1; field_simp [hs.ne', hd11_r.ne']
  have hS22 : (A22 - A12ᵀ * A11⁻¹ * A12).PosDef := by
    refine posDef_sqMat2_of_isPosDef2Int (scale := scale * (det2Int M11 : ℝ))
      (mul_pos hs hd11_r) ?_ hS22_pd
    rw [intToRealMat_sub, intToRealMat_smul, intToRealMat_mul, intToRealMat_mul,
      intToRealMat_transpose, smul_sub]
    congr 1
    · rw [← h22, smul_smul, mul_comm]
    · have hA12 : A12 = scale⁻¹ • intToRealMat M12 := by
        rw [← h12, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [hA12, hA11_inv]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine (congr_arg (· • ((intToRealMat M12)ᵀ * intToRealMat (adj2Int M11) *
        intToRealMat M12)) (by field_simp [hs.ne', hd11_r.ne'] : _ = (1 : ℝ))).trans
        (one_smul _ _)
  rw [show Matrix.fromBlocks A11 A12 A21 A22 =
    -Matrix.fromBlocks (-A11) (-A12) (-A12)ᵀ (-A22) by
    rw [h21]; ext (r | r) (c | c) <;> simp]
  exact posDef_neg_fromBlocks₁₁ hA11_pd (by simpa using hS22)

theorem convex_sub_congruence_posDef {m n : Type*} [Finite m] [Fintype n]
    {M₀ : Matrix m m ℝ} {Q : Matrix n n ℝ} {B₀ B₁ : Matrix n m ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hQ : Q.PosSemidef)
    (h₀ : (M₀ - B₀ᵀ * Q * B₀).PosDef) (h₁ : (M₀ - B₁ᵀ * Q * B₁).PosDef) :
    (M₀ - ((1 - t) • B₀ + t • B₁)ᵀ * Q * ((1 - t) • B₀ + t • B₁)).PosDef := by
  let _ := Fintype.ofFinite m
  let B := (1 - t) • B₀ + t • B₁
  have hQ_herm := hQ.isHermitian
  have hB₀_herm : (B₀ᵀ * Q * B₀).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul B₀ hQ_herm
  have hM₀_herm : M₀.IsHermitian := by
    have h := h₀.isHermitian.add hB₀_herm; rwa [sub_add_cancel] at h
  have hB_herm : (Bᵀ * Q * B).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul B hQ_herm
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨hM₀_herm.sub hB_herm, fun x hx => ?_⟩
  let y₀ : n → ℝ := B₀ *ᵥ x; let y₁ : n → ℝ := B₁ *ᵥ x; let y_t : n → ℝ := B *ᵥ x
  have hy_t : y_t = (1 - t) • y₀ + t • y₁ := by
    simp only [y_t, y₀, y₁, B, add_mulVec, smul_mulVec]
  have hQT := transpose_eq_of_posSemidef hQ
  have h_symm : y₁ ⬝ᵥ (Q *ᵥ y₀) = y₀ ⬝ᵥ (Q *ᵥ y₁) := by
    rw [dotProduct_mulVec, show y₁ ᵥ* Q = y₁ ᵥ* Qᵀ from congr_arg _ hQT.symm, vecMul_transpose,
      dotProduct_comm]
  have h_diff_nn : 0 ≤ (y₀ - y₁) ⬝ᵥ (Q *ᵥ (y₀ - y₁)) := by
    simpa using (posSemidef_iff_dotProduct_mulVec.mp hQ).2 (y₀ - y₁)
  have h_jensen :
      y_t ⬝ᵥ (Q *ᵥ y_t) ≤ (1 - t) * (y₀ ⬝ᵥ (Q *ᵥ y₀)) + t * (y₁ ⬝ᵥ (Q *ᵥ y₁)) := by
    have h_id :
        (1 - t) * (y₀ ⬝ᵥ (Q *ᵥ y₀)) + t * (y₁ ⬝ᵥ (Q *ᵥ y₁)) - y_t ⬝ᵥ (Q *ᵥ y_t) =
          t * (1 - t) * ((y₀ - y₁) ⬝ᵥ (Q *ᵥ (y₀ - y₁))) := by
      simp only [hy_t, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, mulVec_sub, sub_dotProduct, dotProduct_sub, smul_eq_mul, h_symm]
      ring
    have h_nn : 0 ≤ t * (1 - t) * ((y₀ - y₁) ⬝ᵥ (Q *ᵥ (y₀ - y₁))) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) h_diff_nn
    linarith
  have h_eval : ∀ C : Matrix n m ℝ,
      x ⬝ᵥ ((M₀ - Cᵀ * Q * C) *ᵥ x) = x ⬝ᵥ (M₀ *ᵥ x) - (C *ᵥ x) ⬝ᵥ (Q *ᵥ (C *ᵥ x)) := fun C => by
    rw [sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    rw [dotProduct_mulVec x Cᵀ, vecMul_transpose]
  have h0_pos : 0 < x ⬝ᵥ (M₀ *ᵥ x) - y₀ ⬝ᵥ (Q *ᵥ y₀) := by
    rw [← h_eval B₀]; simpa using (posDef_iff_dotProduct_mulVec.mp h₀).2 hx
  have h1_pos : 0 < x ⬝ᵥ (M₀ *ᵥ x) - y₁ ⬝ᵥ (Q *ᵥ y₁) := by
    rw [← h_eval B₁]; simpa using (posDef_iff_dotProduct_mulVec.mp h₁).2 hx
  rw [star_trivial, h_eval B]
  have h_comb :
      0 < (1 - t) * (x ⬝ᵥ (M₀ *ᵥ x) - y₀ ⬝ᵥ (Q *ᵥ y₀)) +
          t * (x ⬝ᵥ (M₀ *ᵥ x) - y₁ ⬝ᵥ (Q *ᵥ y₁)) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using h0_pos
    · have h_a : 0 ≤ (1 - t) * (x ⬝ᵥ (M₀ *ᵥ x) - y₀ ⬝ᵥ (Q *ᵥ y₀)) :=
        mul_nonneg (sub_nonneg.mpr ht1) h0_pos.le
      have h_b : 0 < t * (x ⬝ᵥ (M₀ *ᵥ x) - y₁ ⬝ᵥ (Q *ᵥ y₁)) := mul_pos ht_pos h1_pos
      linarith
  dsimp only [y₀, y₁, y_t] at h_jensen ⊢; linarith

/-! ### 2. Exact Integer System Mirrors -/

/-- Integer mirror ($100\mathbb{P}$) of the Section 5 Markov transition matrix. -/
def robotArmPInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![20, 25, 40, 15], ![10, 20, 30, 40], ![30, 20, 40, 10], ![40, 20, 20, 20]]

/-- Integer mirror of the Section 5 plant matrices $A_{\imath,\hbar}$ (endpoint-indexed for
$\hbar = 1$). -/
def robotArmAInt (bHi : Bool) (i : Fin 4) (ħ : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  let d2 := (![240, 288, 294, 296] : Fin 4 → ℤ) i
  if ħ = 0 then Matrix.of ![![3000000, 300000], ![-(1471500), 10000 * d2]]
  else if bHi then Matrix.of ![![3000000, 300000], ![-(4905), 10000 * d2]]
  else Matrix.of ![![3000000, 300000], ![0, 10000 * d2]]

/-- Integer mirror ($300 B_{\imath}$) of the Section 5 input matrices. -/
def robotArmBInt : Fin 4 → Matrix (Fin 2) (Fin 1) ℤ
  | 0 => Matrix.of ![![0], ![30]]
  | 1 => Matrix.of ![![0], ![6]]
  | 2 => Matrix.of ![![0], ![3]]
  | 3 => Matrix.of ![![0], ![2]]

/-- Integer mirror ($10000 K_{\imath,\upsilon}$) of the Section 5 offline terminal gains. -/
def robotArmKInt : Fin 4 → Fin 2 → Matrix (Fin 1) (Fin 2) ℤ
  | 0, 0 => Matrix.of ![![-81860, -87263]]
  | 0, 1 => Matrix.of ![![-82532, -90878]]
  | 1, 0 => Matrix.of ![![-217988, -256431]]
  | 1, 1 => Matrix.of ![![-238203, -315950]]
  | 2, 0 => Matrix.of ![![-207920, -171278]]
  | 2, 1 => Matrix.of ![![-162692, -212610]]
  | 3, 0 => Matrix.of ![![-171860, -122843]]
  | 3, 1 => Matrix.of ![![-109302, -139034]]

/-- Integer mirror of the closed-loop terminal matrix
$A_{\imath,\hbar} + B_\imath K_{\imath,\upsilon}$. -/
def robotArmAclInt (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  robotArmAInt bHi i ħ + robotArmBInt i * robotArmKInt i υ

theorem robotArmP_eq_int :
    robotArmP = (1 / 100 : ℝ) • intToRealMat robotArmPInt := by
  ext r c; rw [robotArmP_def]
  fin_cases r <;> fin_cases c <;> simp [intToRealMat, robotArmPInt] <;> norm_num

theorem robotArmB_eq_int (i : Fin 4) (ħ : Fin 2) :
    robotArmB i ħ = (1 / 300 : ℝ) • intToRealMat (robotArmBInt i) := by
  ext r c; rw [robotArmB_def, robotArmT_def, robotArmInertia_def]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [intToRealMat, robotArmBInt] <;> norm_num

theorem robotArmK_eq_int (i : Fin 4) (υ : Fin 2) :
    robotArmK i υ = (1 / 10000 : ℝ) • intToRealMat (robotArmKInt i υ) := by
  ext r c; rw [robotArmK_def]
  fin_cases i <;> fin_cases υ <;> fin_cases r <;> fin_cases c <;>
    simp [intToRealMat, robotArmKInt] <;> norm_num

theorem robotArmBeta_t_bounds : 0 ≤ 300 * robotArmBeta ∧ 300 * robotArmBeta ≤ 1 := by
  have hlt : robotArmBeta < (1e-2 : ℝ) / 3.14 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d2
  exact ⟨by linarith [robotArmBeta_pos], by linarith⟩

theorem robotArmAcl_rule0_eq_int (i : Fin 4) (υ : Fin 2) :
    robotArmFMJS.tildePi robotArmK i 0 υ =
      (1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt false i 0 υ) := by
  ext r c; rw [FMJS.tildePi_def]
  change (robotArmA i 0 + robotArmB i 0 * robotArmK i υ) r c = _
  rw [robotArmA_def, robotArmB_def, robotArmK_def, robotArmT_def, robotArmMass_def, robotArmG_def,
    robotArmL_def, robotArmViscousR_def, robotArmInertia_def]
  fin_cases i <;> fin_cases υ <;> fin_cases r <;> fin_cases c <;>
    simp [intToRealMat, robotArmAclInt, robotArmAInt, robotArmBInt, robotArmKInt] <;> norm_num

theorem robotArmAcl_rule1_eq_conv (i : Fin 4) (υ : Fin 2) :
    robotArmFMJS.tildePi robotArmK i 1 υ =
      (1 - 300 * robotArmBeta) • ((1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt false i 1 υ)) +
        (300 * robotArmBeta) • ((1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt true i 1 υ)) := by
  ext r c; rw [FMJS.tildePi_def]
  change (robotArmA i 1 + robotArmB i 1 * robotArmK i υ) r c = _
  rw [robotArmA_def, robotArmB_def, robotArmK_def, robotArmT_def, robotArmMass_def, robotArmG_def,
    robotArmL_def, robotArmViscousR_def, robotArmInertia_def]
  fin_cases i <;> fin_cases υ <;> fin_cases r <;> fin_cases c <;>
    simp [intToRealMat, robotArmAclInt, robotArmAInt, robotArmBInt, robotArmKInt] <;> ring

/-! ### 3. Offline OP2 Witness (`robotArmOP2`) -/

private def robotArmWInt : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![33, -56], ![-56, 370]]
  | 1 => Matrix.of ![![28, -36], ![-36, 159]]
  | 2 => Matrix.of ![![29, -27], ![-27, 117]]
  | 3 => Matrix.of ![![27, -27], ![-27, 120]]

private def robotArmDW : Fin 4 → ℤ := fun i => det2Int (robotArmWInt i)
private def robotArmDWProd : ℤ := ∏ j : Fin 4, robotArmDW j
private def robotArmDWOthers (j : Fin 4) : ℤ := ∏ k ∈ Finset.univ.erase j, robotArmDW k

/-- Terminal level parameter $\sigma = 1000$ for the Section 5 robot arm **OP2** synthesis. -/
def robotArmSigma : ℝ := 1000

/-- Offline terminal Lyapunov slack matrices $W_{\imath, \hbar}$ for `robotArmFMJS`. -/
noncomputable def robotArmW (i : Fin 4) (_ħ : Fin 2) : SqMat 2 :=
  (1 / 100 : ℝ) • intToRealMat (match i with
    | 0 => Matrix.of ![![33, -56], ![-56, 370]]
    | 1 => Matrix.of ![![28, -36], ![-36, 159]]
    | 2 => Matrix.of ![![29, -27], ![-27, 117]]
    | 3 => Matrix.of ![![27, -27], ![-27, 120]])

/-- Offline slack matrices $G_{\imath, \upsilon} = W_{\imath, 0}$ for `robotArmFMJS`. -/
noncomputable def robotArmGMat (i : Fin 4) (_υ : Fin 2) : SqMat 2 := robotArmW i 0

private theorem robotArmW_eq_int (i : Fin 4) (ħ : Fin 2) :
    robotArmW i ħ = (1 / 100 : ℝ) • intToRealMat (robotArmWInt i) := by
  fin_cases i <;> rfl

private theorem robotArmGMat_eq_int (i : Fin 4) (υ : Fin 2) :
    robotArmGMat i υ = (1 / 100 : ℝ) • intToRealMat (robotArmWInt i) :=
  robotArmW_eq_int i 0

/-- Pre-multiplied feedback variables $\tilde{K}_{\imath, \upsilon} = K_{\imath, \upsilon}
G_{\imath, \upsilon}$ for `robotArmFMJS`. -/
noncomputable def robotArmKTilde (i : Fin 4) (υ : Fin 2) : Matrix (Fin 1) (Fin 2) ℝ :=
  robotArmK i υ * robotArmGMat i υ

/-- Terminal input constraint slack matrix $\mathcal{U} = 1600 I_1$. -/
noncomputable def robotArmUMat : SqMat 1 := (1600 : ℝ) • 1

/-- Terminal state constraint slack matrix $\mathcal{X} = \mathrm{diag}(9, 1)$. -/
def robotArmXMat : SqMat 2 := Matrix.diagonal ![9, 1]

theorem robotArmW_posDef (i : Fin 4) (ħ : Fin 2) : (robotArmW i ħ).PosDef := by
  rw [robotArmW_eq_int]
  refine (posDef_intToRealMat_of_isPosDef2Int ?_).smul (by norm_num)
  fin_cases i <;> decide

private theorem robotArmW_inv_eq (i : Fin 4) (ħ : Fin 2) :
    (robotArmW i ħ)⁻¹ = (100 / (robotArmDW i : ℝ)) • intToRealMat (adj2Int (robotArmWInt i)) := by
  have hd : det2Int (robotArmWInt i) ≠ 0 := by fin_cases i <;> decide
  rw [sqMat2_inv_eq_adj (c := (1 / 100 : ℝ)) (by norm_num) hd (robotArmW_eq_int i ħ)]
  congr 1; simp [robotArmDW]; ring

/-- Exact gain recovery identity $\tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1} =
K_{\imath, \upsilon}$ for the Section 5 robot arm system. -/
theorem robotArm_recoveredGain : recoveredGain robotArmKTilde robotArmGMat = robotArmK := by
  ext i υ r c; rw [recoveredGain_def, robotArmKTilde, Matrix.mul_assoc]
  rw [show robotArmGMat i υ = robotArmW i 0 from rfl,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (robotArmW_posDef i 0).isUnit),
    Matrix.mul_one]

private def op2ExpectedQInvInt (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ∑ j : Fin 4, (robotArmPInt i j * robotArmDWOthers j) • adj2Int (robotArmWInt j)

private def op2SchurInt (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  let W := robotArmWInt i; let Kt := robotArmKInt i υ * W
  let Pi := robotArmAclInt bHi i ħ υ * W
  (90000000000000000 * robotArmDWProd : ℤ) • W -
    (900000000000 * robotArmDWProd : ℤ) • (Wᵀ * W) -
    (90 * robotArmDWProd : ℤ) • (Ktᵀ * Kt) - (100 : ℤ) • (Piᵀ * op2ExpectedQInvInt i * Pi)

private theorem op2SchurInt_posDef (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) :
    isPosDef2Int (op2SchurInt bHi i ħ υ) = true := by
  fin_cases bHi <;> fin_cases i <;> fin_cases ħ <;> fin_cases υ <;> decide

private theorem op2_schur_posDef (i : Fin 4) (ħ υ : Fin 2) :
    let W0 := robotArmW i 0
    let M0 := W0 - (1 / 1000 : ℝ) • (W0ᵀ * W0) -
      (1 / 1000 : ℝ) • ((robotArmKTilde i υ)ᵀ * robotArmR * robotArmKTilde i υ)
    let Q := ∑ j : Fin 4, robotArmP i j • (robotArmW j 0)⁻¹
    let Pi := robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ
    (M0 - Piᵀ * Q * Pi).PosDef := by
  intro W0 M0 Q Pi
  have h_dw : ∀ j : Fin 4, robotArmDWProd = robotArmDW j * robotArmDWOthers j := by
    intro j; fin_cases j <;> decide
  have h_dw_ne : ∀ j : Fin 4, (robotArmDW j : ℝ) ≠ 0 := by
    intro j; exact_mod_cast (by fin_cases j <;> decide : robotArmDW j ≠ 0)
  have hQ_eq : (robotArmDWProd : ℝ) • Q = intToRealMat (op2ExpectedQInvInt i) := by
    rw [op2ExpectedQInvInt, intToRealMat_sum]
    simp only [Q, robotArmP_eq_int, robotArmW_inv_eq, Finset.smul_sum, Matrix.smul_apply,
      smul_eq_mul, intToRealMat_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intToRealMat_smul, smul_smul, smul_smul]
    congr 1; push_cast; rw [h_dw j]; push_cast; field_simp [h_dw_ne j]
  have hQ_psd : Q.PosSemidef :=
    posSemidef_sum Finset.univ fun j _ => (robotArmW_posDef j 0).inv.posSemidef.smul
      (robotArmP_mem_rowStochastic.1 i j)
  have h_pt : ∀ bHi : Bool, ∀ ħ' : Fin 2,
      let Pi_b := (1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ * robotArmWInt i)
      (M0 - Pi_bᵀ * Q * Pi_b).PosDef := by
    intro bHi ħ' Pi_b
    have hdp_pos : (0 : ℝ) < robotArmDWProd := by
      exact_mod_cast (by decide : (0 : ℤ) < robotArmDWProd)
    refine posDef_sqMat2_of_isPosDef2Int
      (scale := (9000000000000000000 : ℝ) * (robotArmDWProd : ℝ))
      (mul_pos (by norm_num) hdp_pos) ?_ (op2SchurInt_posDef bHi i ħ' υ)
    have hPi_b : (300000000 : ℝ) • Pi_b =
        intToRealMat (robotArmAclInt bHi i ħ' υ * robotArmWInt i) := by
      rw [smul_smul]; norm_num
    have hW0 : (100 : ℝ) • W0 = intToRealMat (robotArmWInt i) := by
      dsimp [W0]; rw [robotArmW_eq_int, smul_smul]; norm_num
    have hKt : (1000000 : ℝ) • robotArmKTilde i υ =
        intToRealMat (robotArmKInt i υ * robotArmWInt i) := by
      dsimp [robotArmKTilde]
      rw [robotArmK_eq_int, robotArmGMat_eq_int, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul, intToRealMat_mul]; norm_num
    simp only [op2SchurInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
      intToRealMat_transpose]
    rw [← intToRealMat_mul (robotArmKInt i υ) (robotArmWInt i),
      ← intToRealMat_mul (robotArmAclInt bHi i ħ' υ) (robotArmWInt i),
      ← hW0, ← hKt, ← hPi_b, ← hQ_eq]
    dsimp [M0]
    rw [robotArmR_def]
    simp only [smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    push_cast; congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have hPi_eq : Pi = robotArmFMJS.tildePi robotArmK i ħ υ * W0 := by
    dsimp [Pi, W0]; rw [FMJS.matrixPi_def, FMJS.tildePi_def, Matrix.add_mul, Matrix.mul_assoc]; rfl
  rcases (by fin_cases ħ <;> simp : ħ = 0 ∨ ħ = 1) with rfl | rfl
  · have h_eq : Pi =
        (1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt false i 0 υ * robotArmWInt i) := by
      rw [hPi_eq, robotArmAcl_rule0_eq_int]
      dsimp only [W0]
      rw [robotArmW_eq_int, Matrix.smul_mul, Matrix.mul_smul, smul_smul, intToRealMat_mul]
      norm_num
    rw [h_eq]; exact h_pt false 0
  · have h_conv : Pi =
        (1 - 300 * robotArmBeta) •
          ((1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt false i 1 υ * robotArmWInt i)) +
        (300 * robotArmBeta) •
          ((1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt true i 1 υ * robotArmWInt i)) := by
      rw [hPi_eq, robotArmAcl_rule1_eq_conv]
      dsimp only [W0]
      rw [robotArmW_eq_int]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
        intToRealMat_mul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [h_conv]
    exact convex_sub_congruence_posDef robotArmBeta_t_bounds.1 robotArmBeta_t_bounds.2 hQ_psd
      (h_pt false 1) (h_pt true 1)

private theorem op2_lemma1_lmi (i : Fin 4) (ħ υ lam : Fin 2) :
    (-lemma1RepairedLMI robotArmFMJS robotArmW robotArmS robotArmR robotArmSigma robotArmGMat
      robotArmKTilde i ħ υ lam).PosDef := by
  let B := lemma1RepairedBottomLeft robotArmFMJS robotArmGMat robotArmKTilde robotArmS
    robotArmR i ħ υ
  let D := terminalLMIDiagBlock robotArmW robotArmS robotArmR robotArmSigma lam
  let D_inv : Matrix (TerminalLMITailIdx 4 2 1) (TerminalLMITailIdx 4 2 1) ℝ :=
    Matrix.fromBlocks (modeDiagBlock (fun j l => (robotArmW j l)⁻¹) lam) 0 0
      (Matrix.fromBlocks ((1 / 1000 : ℝ) • (1 : SqMat 2)) 0 0 ((1 / 10 : ℝ) • (1 : SqMat 1)))
  have hW_symm : ∀ j ħ', (robotArmW j ħ')ᵀ = robotArmW j ħ' :=
    fun j ħ' => transpose_eq_of_posDef (robotArmW_posDef j ħ')
  have hD_pos : D.PosDef := by
    have hD_herm : D.IsHermitian := by
      dsimp only [D]; rw [terminalLMIDiagBlock_def, isHermitian_fromBlocks_iff]
      refine ⟨?_, by simp, by simp, isHermitian_fromBlocks_iff.mpr
        ⟨robotArmS_posDef.isHermitian.smul (by simp [robotArmSigma]), by simp, by simp,
          robotArmR_posDef.isHermitian.smul (by simp [robotArmSigma])⟩⟩
      ext ⟨j1, r1⟩ ⟨j2, r2⟩
      rw [conjTranspose_apply, star_trivial, modeDiagBlock_apply, modeDiagBlock_apply]
      by_cases hj : j1 = j2
      · subst hj
        have hs := congr_fun (congr_fun (hW_symm j1 lam) r1) r2
        simp only [Matrix.transpose_apply] at hs
        simp [hs]
      · simp [hj, Ne.symm hj]
    rw [posDef_iff_dotProduct_mulVec]; refine ⟨hD_herm, fun v hv => ?_⟩
    let y1 : Fin 4 × Fin 2 → ℝ := v ∘ Sum.inl
    let y2 : Fin 2 → ℝ := fun r => v (Sum.inr (Sum.inl r))
    let y3 : Fin 1 → ℝ := fun e => v (Sum.inr (Sum.inr e))
    have hv_eq : v = Sum.elim y1 (Sum.elim y2 y3) := by ext (⟨j, r⟩ | (r | e)) <;> rfl
    rw [star_trivial, hv_eq, dotProduct_terminalLMIDiagBlock_mulVec]
    have h1_nn : ∀ j : Fin 4,
        0 ≤ (fun r => y1 (j, r)) ⬝ᵥ (robotArmW j lam *ᵥ fun r => y1 (j, r)) := fun j =>
      (posSemidef_iff_dotProduct_mulVec.mp (robotArmW_posDef j lam).posSemidef).2 _
    have h2_nn : 0 ≤ robotArmSigma * (y2 ⬝ᵥ (robotArmS *ᵥ y2)) :=
      mul_nonneg (by norm_num [robotArmSigma])
        ((posSemidef_iff_dotProduct_mulVec.mp robotArmS_posDef.posSemidef).2 y2)
    have h3_nn : 0 ≤ robotArmSigma * (y3 ⬝ᵥ (robotArmR *ᵥ y3)) :=
      mul_nonneg (by norm_num [robotArmSigma])
        ((posSemidef_iff_dotProduct_mulVec.mp robotArmR_posDef.posSemidef).2 y3)
    have h_nz : (∃ j : Fin 4, (fun r => y1 (j, r)) ≠ 0) ∨ y2 ≠ 0 ∨ y3 ≠ 0 := by
      by_contra h_all; push Not at h_all; apply hv
      ext (⟨j, r⟩ | (r | e))
      · exact congr_fun (h_all.1 j) r
      · exact congr_fun h_all.2.1 r
      · exact congr_fun h_all.2.2 e
    rcases h_nz with ⟨j0, hj0⟩ | hy2 | hy3
    · have hj0_pos : 0 < (fun r => y1 (j0, r)) ⬝ᵥ (robotArmW j0 lam *ᵥ fun r => y1 (j0, r)) := by
        simpa using (posDef_iff_dotProduct_mulVec.mp (robotArmW_posDef j0 lam)).2 hj0
      have := lt_of_lt_of_le hj0_pos
        (Finset.single_le_sum (fun j _ => h1_nn j) (Finset.mem_univ j0))
      linarith
    · have := mul_pos (by norm_num [robotArmSigma] : 0 < robotArmSigma)
        (by have h := (posDef_iff_dotProduct_mulVec.mp robotArmS_posDef).2 hy2
            rwa [star_trivial] at h)
      have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => h1_nn j); linarith
    · have := mul_pos (by norm_num [robotArmSigma] : 0 < robotArmSigma)
        (by have h := (posDef_iff_dotProduct_mulVec.mp robotArmR_posDef).2 hy3
            rwa [star_trivial] at h)
      have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => h1_nn j); linarith
  have hD_inv : D⁻¹ = D_inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext (⟨j1, r1⟩ | (r1 | e1)) (⟨j2, r2⟩ | (r2 | e2))
    all_goals (dsimp only [D, D_inv]; rw [terminalLMIDiagBlock_def])
    all_goals simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      modeDiagBlock_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    · by_cases hj : j1 = j2
      · subst hj
        have hW_u : IsUnit (robotArmW j1 lam).det :=
          (isUnit_iff_isUnit_det _).mp (robotArmW_posDef j1 lam).isUnit
        have hmul := congr_fun (congr_fun (mul_nonsing_inv (robotArmW j1 lam) hW_u) r1) r2
        rw [Matrix.mul_apply] at hmul
        simp only [Matrix.one_apply, Sum.inl.injEq, Prod.mk.injEq, true_and] at hmul ⊢
        rw [← hmul, Finset.sum_eq_single j1] <;> simp +contextual [eq_comm]
      · simp [hj]
    · simp
    · simp
    · simp
    · rw [robotArmSigma, robotArmS_def]
      fin_cases r1 <;> fin_cases r2 <;> simp [Matrix.one_apply]
    · simp
    · simp
    · simp
    · rw [robotArmSigma, robotArmR_def]
      fin_cases e1; fin_cases e2; simp [Matrix.one_apply]; norm_num
  have hG : matrixG (robotArmGMat i υ) (robotArmW i ħ) = robotArmW i 0 := by
    rw [matrixG_def]; change (robotArmW i 0)ᵀ + robotArmW i 0 - robotArmW i 0 = robotArmW i 0
    rw [hW_symm i 0]; abel
  have h_schur_eq :
      matrixG (robotArmGMat i υ) (robotArmW i ħ) - Bᵀ * D⁻¹ * B =
        robotArmW i 0 - (1 / 1000 : ℝ) • ((robotArmW i 0)ᵀ * robotArmW i 0) -
          (1 / 1000 : ℝ) • ((robotArmKTilde i υ)ᵀ * robotArmR * robotArmKTilde i υ) -
          (robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ)ᵀ *
            (∑ j : Fin 4, robotArmP i j • (robotArmW j 0)⁻¹) *
            robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ := by
    rw [hG, hD_inv]; ext r c
    have hsq : ∀ j : Fin 4, Real.sqrt (robotArmP i j) * Real.sqrt (robotArmP i j) =
        robotArmP i j := fun j => Real.mul_self_sqrt (robotArmP_mem_rowStochastic.1 i j)
    have hP_eq : robotArmFMJS.P = robotArmP := rfl
    dsimp only [B, D_inv]
    rw [robotArmS_def, robotArmR_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Fintype.sum_sum_type, Fintype.sum_prod_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      modeDiagBlock_apply, lemma1RepairedBottomLeft_apply_inl,
      lemma1RepairedBottomLeft_apply_inr_inl, lemma1RepairedBottomLeft_apply_inr_inr,
      Matrix.zero_apply, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, robotArmGMat, hP_eq]
    have h_p1 :
        (∑ j : Fin 4, ∑ y : Fin 2,
          (∑ x_2 : Fin 4, ∑ x_3 : Fin 2,
            (Real.sqrt (robotArmP i x_2) *
                robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x_3 r) *
              (if x_2 = j then (robotArmW x_2 lam)⁻¹ x_3 y else 0)) *
            (Real.sqrt (robotArmP i j) *
              robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ y c)) =
          ∑ j : Fin 4, robotArmP i j * ∑ x : Fin 2, ∑ y : Fin 2,
            robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x r *
              ((robotArmW j 0)⁻¹ x y *
                robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ y c) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_col : ∀ y : Fin 2,
          (∑ x_2 : Fin 4, ∑ x_3 : Fin 2,
            (Real.sqrt (robotArmP i x_2) *
                robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x_3 r) *
              (if x_2 = j then (robotArmW x_2 lam)⁻¹ x_3 y else 0)) =
            ∑ x_3 : Fin 2,
              (Real.sqrt (robotArmP i j) *
                  robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x_3 r) *
                (robotArmW j 0)⁻¹ x_3 y := fun y => by
        rw [Finset.sum_eq_single j]
        · simp [show robotArmW j lam = robotArmW j 0 from rfl]
        · intro j' _ hj'; simp [hj']
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      simp_rw [h_col, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc (Real.sqrt (robotArmP i j) *
              robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x r) *
            (robotArmW j 0)⁻¹ x y *
            (Real.sqrt (robotArmP i j) *
              robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ y c)
          = (Real.sqrt (robotArmP i j) * Real.sqrt (robotArmP i j)) *
              (robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x r *
                ((robotArmW j 0)⁻¹ x y *
                  robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ y c)) := by ring
        _ = robotArmP i j *
              (robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ x r *
                ((robotArmW j 0)⁻¹ x y *
                  robotArmFMJS.matrixPi robotArmGMat robotArmKTilde i ħ υ y c)) := by rw [hsq j]
    rw [h_p1]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_apply]
    fin_cases r <;> fin_cases c <;> norm_num <;> ring
  change (-Matrix.fromBlocks (-matrixG (robotArmGMat i υ) (robotArmW i ħ)) Bᵀ B (-D)).PosDef
  refine posDef_neg_fromBlocks₂₂ hD_pos ?_
  rw [h_schur_eq]; exact op2_schur_posDef i ħ υ

/-- Explicit offline **OP2** feasibility witness on `robotArmFMJS` with the Section 5 gains
`robotArmK`, weights `robotArmS`, `robotArmR`, output matrix `robotArmPhi`, and hard bounds
`robotArmUMax`, `robotArmXMax`. -/
theorem robotArmOP2 :
    OP2Feasible robotArmFMJS robotArmS robotArmR robotArmPhi robotArmUMax robotArmXMax
      robotArmSigma robotArmW robotArmGMat robotArmKTilde robotArmUMat robotArmXMat := by
  have hU_pd : robotArmUMat.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hX_pd : robotArmXMat.PosDef := by
    refine posDef_intToRealMat_of_isPosDef2Int (M :=
      Matrix.diagonal ![9, 1]) (by decide) |> fun h => ?_
    convert h using 1; ext r c; fin_cases r <;> fin_cases c <;> simp [robotArmXMat, intToRealMat]
  refine
    { hS := robotArmS_posDef, hR := robotArmR_posDef, hσ := by norm_num [robotArmSigma]
      hW := robotArmW_posDef
      hG := fun i _ => (isUnit_iff_isUnit_det _).mp (robotArmW_posDef i 0).isUnit
      hU := hU_pd, hX := hX_pd
      hu_nonneg := fun e => by rw [robotArmUMax_def]; fin_cases e; norm_num
      hx_nonneg := fun f => by rw [robotArmXMax_def]; fin_cases f <;> exact Real.pi_pos.le
      h_lemma1_lmi := op2_lemma1_lmi
      h_input_lmi := ?_, h_input_diag :=
        fun e => by rw [robotArmUMax_def]; fin_cases e; norm_num [robotArmUMat],
      h_state_lmi := ?_, h_state_diag := fun f => by
        have hpi := Real.pi_gt_three
        rw [robotArmXMax_def]; fin_cases f <;> simp [robotArmXMat] <;> nlinarith }
  · intro i ħ υ
    refine (posDef_neg_fromBlocks₁₁ hU_pd ?_).posSemidef
    have hG_eq : matrixG (robotArmGMat i υ) (robotArmW i ħ) = robotArmW i ħ := by
      rw [matrixG_def]
      change (robotArmW i ħ)ᵀ + robotArmW i ħ - robotArmW i ħ = robotArmW i ħ
      rw [transpose_eq_of_posDef (robotArmW_posDef i ħ)]; abel
    rw [hG_eq]
    refine posDef_sqMat2_of_isPosDef2Int (scale := (1600000000000000 : ℝ)) (by norm_num) ?_
      (by fin_cases i <;> fin_cases υ <;> decide :
        isPosDef2Int ((16000000000000 : ℤ) • robotArmWInt i -
          (robotArmKInt i υ * robotArmWInt i)ᵀ * (robotArmKInt i υ * robotArmWInt i)) = true)
    have hU_inv : robotArmUMat⁻¹ = (1 / 1600 : ℝ) • (1 : SqMat 1) := by
      refine Matrix.inv_eq_right_inv ?_; rw [robotArmUMat, smul_mul_smul_comm, mul_one]; norm_num
    have hW_eq : (100 : ℝ) • robotArmW i ħ = intToRealMat (robotArmWInt i) := by
      rw [robotArmW_eq_int, smul_smul]; norm_num
    have hKt : (1000000 : ℝ) • robotArmKTilde i υ =
        intToRealMat (robotArmKInt i υ * robotArmWInt i) := by
      dsimp [robotArmKTilde]
      rw [robotArmK_eq_int, robotArmGMat_eq_int, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul, intToRealMat_mul]; norm_num
    rw [intToRealMat_sub, intToRealMat_smul, intToRealMat_mul, intToRealMat_transpose, ← hW_eq,
      ← hKt, hU_inv]
    simp only [smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    congr 1 <;> norm_num
  · intro i ħ
    refine (posDef_neg_fromBlocks₁₁ hX_pd ?_).posSemidef
    refine posDef_sqMat2_of_isPosDef2Int (scale := (90000 : ℝ)) (by norm_num) ?_
      (by fin_cases i <;> decide :
        isPosDef2Int ((900 : ℤ) • robotArmWInt i -
          (Matrix.diagonal ![1, 0] * robotArmWInt i)ᵀ *
            (Matrix.diagonal ![1, 0] * robotArmWInt i)) = true)
    have hX_inv : (9 : ℝ) • robotArmXMat⁻¹ = intToRealMat (Matrix.diagonal ![1, 9]) := by
      have h_mul : robotArmXMat * ((1 / 9 : ℝ) • intToRealMat (Matrix.diagonal ![1, 9])) = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [robotArmXMat, intToRealMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.inv_eq_right_inv h_mul, smul_smul]; norm_num
    have hPW_int : (100 : ℝ) • (robotArmPhi * robotArmW i ħ) =
        intToRealMat (Matrix.diagonal ![1, 0] * robotArmWInt i) := by
      have hPhi : robotArmPhi = intToRealMat (Matrix.diagonal ![1, 0]) := by
        ext r c; rw [robotArmPhi_def]
        fin_cases r <;> fin_cases c <;> simp [intToRealMat]
      rw [hPhi, robotArmW_eq_int, Matrix.mul_smul, smul_smul, intToRealMat_mul]; norm_num
    have h_diag_sq : (intToRealMat (Matrix.diagonal ![1, 0] * robotArmWInt i))ᵀ *
          intToRealMat (Matrix.diagonal ![1, 9]) *
          intToRealMat (Matrix.diagonal ![1, 0] * robotArmWInt i) =
        (intToRealMat (Matrix.diagonal ![1, 0] * robotArmWInt i))ᵀ *
          intToRealMat (Matrix.diagonal ![1, 0] * robotArmWInt i) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [intToRealMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [intToRealMat_sub, intToRealMat_smul, intToRealMat_mul, intToRealMat_transpose, smul_sub,
      show (90000 : ℝ) • ((robotArmPhi * robotArmW i ħ)ᵀ * robotArmXMat⁻¹ *
        (robotArmPhi * robotArmW i ħ)) =
        ((100 : ℝ) • (robotArmPhi * robotArmW i ħ))ᵀ * ((9 : ℝ) • robotArmXMat⁻¹) *
          ((100 : ℝ) • (robotArmPhi * robotArmW i ħ)) by
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num,
      hPW_int, hX_inv, h_diag_sq]
    rw [robotArmW_eq_int, smul_smul]; push_cast; norm_num

/-! ### 4. Offline OP3 Witness and Nonzero Dynamic Controller (`robotArmOP3`,
  `robotArmController`) -/

/-- Integer mirror ($100 L_{\imath}$) of the **OP3** state-projection matrix. -/
def robotArmLInt : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![262, -513], ![-513, 3011]]
  | 1 => Matrix.of ![![212, -202], ![-202, 482]]
  | 2 => Matrix.of ![![196, -184], ![-184, 633]]
  | 3 => Matrix.of ![![202, -190], ![-190, 608]]

/-- Integer mirror ($100 M_{\imath}$) of the **OP3** perturbation block matrix. -/
def robotArmMInt : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![99, -237], ![-237, 2032]]
  | 1 => Matrix.of ![![83, -78], ![-78, 219]]
  | 2 => Matrix.of ![![79, -70], ![-70, 281]]
  | 3 => Matrix.of ![![82, -76], ![-76, 266]]

/-- Integer mirror ($100 F_{\imath}$) of the **OP3** controller state factorization matrix. -/
def robotArmFInt (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ := robotArmLInt i - robotArmMInt i

/-- Integer mirror ($10000 X_{\imath}$) of the **OP3** controller output matrix. -/
def robotArmXInt : Fin 4 → Matrix (Fin 1) (Fin 2) ℤ
  | 0 => Matrix.of ![![-20, 2126]]
  | 1 => Matrix.of ![![92, 3792]]
  | 2 => Matrix.of ![![1196, 1109]]
  | 3 => Matrix.of ![![370, 620]]

/-- Integer mirror ($100 Y_{\imath}$) of the **OP3** controller dynamics matrix. -/
def robotArmYInt : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![-132, 181], ![158, -441]]
  | 1 => Matrix.of ![![-114, 102], ![145, -272]]
  | 2 => Matrix.of ![![-108, 86], ![134, -347]]
  | 3 => Matrix.of ![![-112, 83], ![146, -355]]

private def robotArmDM : Fin 4 → ℤ := fun i => det2Int (robotArmMInt i)
private def robotArmDMProd : ℤ := ∏ j : Fin 4, robotArmDM j
private def robotArmDMOthers (j : Fin 4) : ℤ := ∏ k ∈ Finset.univ.erase j, robotArmDM k

/-- Integer determinant of `robotArmFInt i` for each mode `i : Fin 4`. -/
def robotArmDF : Fin 4 → ℤ := fun i => det2Int (robotArmFInt i)
private def robotArmDFProd : ℤ := ∏ j : Fin 4, robotArmDF j
private def robotArmDFOthers (j : Fin 4) : ℤ := ∏ k ∈ Finset.univ.erase j, robotArmDF k

/-- Offline **OP3** perturbation block matrices $M_{\imath, \upsilon}$. -/
noncomputable def robotArmM (i : Fin 4) (_υ : Fin 2) : SqMat 2 :=
  (1 / 100 : ℝ) • intToRealMat (robotArmMInt i)

/-- Offline **OP3** projected feasible-region matrices $L_{\imath, \upsilon}$. -/
noncomputable def robotArmLMat (i : Fin 4) (_υ : Fin 2) : SqMat 2 :=
  (1 / 100 : ℝ) • intToRealMat (robotArmLInt i)

/-- Left factorization matrices $E_{\imath, \upsilon} = -I_2$ for `robotArmFMJS`. -/
def robotArmE (_i : Fin 4) (_υ : Fin 2) : SqMat 2 := -1

/-- Right factorization matrices $F_{\imath, \upsilon} = L_{\imath, \upsilon} -
M_{\imath, \upsilon}$. -/
noncomputable def robotArmF (i : Fin 4) (υ : Fin 2) : SqMat 2 :=
  robotArmLMat i υ - robotArmM i υ

/-- Transformed perturbation gain variables $X_{\imath, \upsilon}$ for `robotArmFMJS`. -/
noncomputable def robotArmX (i : Fin 4) (_υ : Fin 2) : Matrix (Fin 1) (Fin 2) ℝ :=
  (1 / 100 : ℝ) • intToRealMat (robotArmXInt i)

/-- Transformed controller transition variables $Y_{\imath\jmath, \upsilon\omega}$ for
`robotArmFMJS`. -/
noncomputable def robotArmY (i _j : Fin 4) (_υ _ω : Fin 2) : SqMat 2 :=
  (1 / 100 : ℝ) • intToRealMat (robotArmYInt i)

/-- Augmented input constraint slack matrix $\mathbf{U} = 1600 I_1$. -/
noncomputable def robotArmUBold : SqMat 1 := (1600 : ℝ) • 1

/-- Augmented state constraint slack matrix $\mathbf{X} = \mathrm{diag}(9, 1)$. -/
def robotArmXBold : SqMat 2 := Matrix.diagonal ![9, 1]

/-- Recovered mode-dependent fuzzy dynamic predictive controller for `robotArmFMJS`. -/
noncomputable def robotArmController : DPOController 4 2 2 1 where
  K := robotArmK
  C := fun i υ => robotArmX i υ * ((robotArmF i υ)⁻¹)ᵀ
  A_eta := fun i υ => -(robotArmY i 0 υ 0 * ((robotArmF i υ)⁻¹)ᵀ)

theorem robotArmM_posDef (i : Fin 4) (υ : Fin 2) : (robotArmM i υ).PosDef :=
  (posDef_intToRealMat_of_isPosDef2Int (by fin_cases i <;> decide)).smul (by norm_num)

theorem robotArmLMat_posDef (i : Fin 4) (υ : Fin 2) : (robotArmLMat i υ).PosDef :=
  (posDef_intToRealMat_of_isPosDef2Int (by fin_cases i <;> decide)).smul (by norm_num)

theorem robotArmF_posDef (i : Fin 4) (υ : Fin 2) : (robotArmF i υ).PosDef := by
  have hF : robotArmF i υ = (1 / 100 : ℝ) • intToRealMat (robotArmFInt i) := by
    rw [robotArmF, robotArmLMat, robotArmM, robotArmFInt, intToRealMat_sub, smul_sub]
  rw [hF]
  exact (posDef_intToRealMat_of_isPosDef2Int (by fin_cases i <;> decide)).smul (by norm_num)

private theorem robotArmM_inv_eq (i : Fin 4) (υ : Fin 2) :
    (robotArmM i υ)⁻¹ = (100 / (robotArmDM i : ℝ)) • intToRealMat (adj2Int (robotArmMInt i)) := by
  have hd : det2Int (robotArmMInt i) ≠ 0 := by fin_cases i <;> decide
  rw [sqMat2_inv_eq_adj (by norm_num) hd (rfl : robotArmM i υ = _)]
  congr 1; simp [robotArmDM]; ring

theorem robotArmF_inv_eq (i : Fin 4) (υ : Fin 2) :
    (robotArmF i υ)⁻¹ = (100 / (robotArmDF i : ℝ)) • intToRealMat (adj2Int (robotArmFInt i)) := by
  have hd : det2Int (robotArmFInt i) ≠ 0 := by fin_cases i <;> decide
  have hF : robotArmF i υ = (1 / 100 : ℝ) • intToRealMat (robotArmFInt i) := by
    rw [robotArmF, robotArmLMat, robotArmM, robotArmFInt, intToRealMat_sub, smul_sub]
  rw [sqMat2_inv_eq_adj (by norm_num) hd hF]
  congr 1; simp [robotArmDF]; ring

theorem robotArmLMat_inv_eq (i : Fin 4) (υ : Fin 2) :
    (robotArmLMat i υ)⁻¹ =
      (100 / (det2Int (robotArmLInt i) : ℝ)) • intToRealMat (adj2Int (robotArmLInt i)) := by
  have hd : det2Int (robotArmLInt i) ≠ 0 := by fin_cases i <;> decide
  rw [sqMat2_inv_eq_adj (by norm_num) hd (rfl : robotArmLMat i υ = _)]
  congr 1; ring

/-- `robotArmController` is genuinely nonzero ($K_{0,0} \ne 0$, $\mathcal{C}_{0,0} \ne 0$,
$\mathcal{A}_{\eta, 0, 0} \ne 0$). -/
theorem robotArmController_nonzero :
    robotArmController.K 0 0 ≠ 0 ∧ robotArmController.C 0 0 ≠ 0 ∧
      robotArmController.A_eta 0 0 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congr_fun (congr_fun h 0) 0
    change robotArmK 0 0 0 0 = 0 at this
    rw [robotArmK_def] at this; norm_num at this
  · have hC : robotArmController.C 0 0 =
        (1 / (robotArmDF 0 : ℝ)) • intToRealMat (robotArmXInt 0 * (adj2Int (robotArmFInt 0))ᵀ) := by
      change robotArmX 0 0 * ((robotArmF 0 0)⁻¹)ᵀ = _
      rw [robotArmX, robotArmF_inv_eq, intToRealMat_mul, intToRealMat_transpose, transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    have h00 := congr_fun (congr_fun h 0) 1
    rw [hC, Matrix.smul_apply, smul_eq_mul, intToRealMat_apply, Matrix.zero_apply] at h00
    have hnz : (robotArmXInt 0 * (adj2Int (robotArmFInt 0))ᵀ) 0 1 ≠ 0 := by decide
    have hdf : (robotArmDF 0 : ℝ) ≠ 0 := by
      norm_num [robotArmDF, det2Int, robotArmFInt, robotArmLInt, robotArmMInt]
    exact absurd h00 (mul_ne_zero (one_div_ne_zero hdf) (Int.cast_ne_zero.mpr hnz))
  · have hA : robotArmController.A_eta 0 0 =
        -(1 / (robotArmDF 0 : ℝ)) • intToRealMat (robotArmYInt 0 * (adj2Int (robotArmFInt 0))ᵀ)
          := by
      change -(robotArmY 0 0 0 0 * ((robotArmF 0 0)⁻¹)ᵀ) = _
      rw [robotArmY, robotArmF_inv_eq, intToRealMat_mul, intToRealMat_transpose, transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_smul]; congr 1; ring
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hA, Matrix.smul_apply, smul_eq_mul, intToRealMat_apply, Matrix.zero_apply] at h00
    have hnz : (robotArmYInt 0 * (adj2Int (robotArmFInt 0))ᵀ) 0 0 ≠ 0 := by decide
    have hdf : (robotArmDF 0 : ℝ) ≠ 0 := by
      norm_num [robotArmDF, det2Int, robotArmFInt, robotArmLInt, robotArmMInt]
    exact absurd h00
      (mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hdf)) (Int.cast_ne_zero.mpr hnz))

private theorem fromBlocks_sub {l m n o α : Type*} [Sub α] (A A' : Matrix n l α)
    (B B' : Matrix n m α) (C C' : Matrix o l α) (D D' : Matrix o m α) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (r | r) (c | c) <;> rfl

private noncomputable def deltaInv (L M : SqMat 2) : AugMat 2 :=
  Matrix.fromBlocks (L - M)⁻¹ (-(L - M)⁻¹) (-(L - M)⁻¹) ((L - M)⁻¹ + M⁻¹)

private theorem matrixDelta_mul_deltaInv {L M : SqMat 2} (hM : M.PosDef) (hF : (L - M).PosDef) :
    matrixDelta L M * deltaInv L M = 1 := by
  have hMu := (isUnit_iff_isUnit_det _).mp hM.isUnit
  have hFu := (isUnit_iff_isUnit_det _).mp hF.isUnit
  rw [matrixDelta_def, deltaInv, fromBlocks_multiply]
  rw [show L * (L - M)⁻¹ + M * -(L - M)⁻¹ = 1 by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← sub_mul, mul_nonsing_inv _ hFu]]
  rw [show L * -(L - M)⁻¹ + M * ((L - M)⁻¹ + M⁻¹) = 0 by
    calc L * -(L - M)⁻¹ + M * ((L - M)⁻¹ + M⁻¹)
        = -((L - M) * (L - M)⁻¹) + M * M⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.mul_add, sub_mul, neg_sub]; abel
      _ = 0 := by rw [mul_nonsing_inv _ hFu, mul_nonsing_inv _ hMu, neg_add_cancel]]
  rw [show M * (L - M)⁻¹ + M * -(L - M)⁻¹ = 0 by rw [Matrix.mul_neg, add_neg_cancel]]
  rw [show M * -(L - M)⁻¹ + M * ((L - M)⁻¹ + M⁻¹) = 1 by
    rw [Matrix.mul_neg, Matrix.mul_add, ← add_assoc, neg_add_cancel, zero_add,
      mul_nonsing_inv _ hMu]]
  exact fromBlocks_one

private theorem gamma_transpose_deltaInv_gamma (G1 G2 Y Finv Minv : SqMat 2) :
    (Matrix.fromBlocks G1 G2 (G1 + Y) G2)ᵀ *
        Matrix.fromBlocks Finv (-Finv) (-Finv) (Finv + Minv) *
        Matrix.fromBlocks G1 G2 (G1 + Y) G2 =
      Matrix.fromBlocks (Yᵀ * Finv * Y) 0 0 0 +
        (rowBlocks (G1 + Y) G2)ᵀ * Minv * (rowBlocks (G1 + Y) G2) := by
  have h_row : (rowBlocks (G1 + Y) G2)ᵀ * Minv * (rowBlocks (G1 + Y) G2) =
      Matrix.fromBlocks ((G1 + Y)ᵀ * Minv * (G1 + Y)) ((G1 + Y)ᵀ * Minv * G2)
        (G2ᵀ * Minv * (G1 + Y)) (G2ᵀ * Minv * G2) := by
    ext (r | r) (c | c) <;> simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h_row, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  have h11 : G1ᵀ * Finv + (G1 + Y)ᵀ * -Finv = -(Yᵀ * Finv) := by
    rw [transpose_add]; noncomm_ring
  have h12 : G1ᵀ * -Finv + (G1 + Y)ᵀ * (Finv + Minv) = Yᵀ * Finv + (G1 + Y)ᵀ * Minv := by
    rw [transpose_add]; noncomm_ring
  have h21 : G2ᵀ * Finv + G2ᵀ * -Finv = 0 := by noncomm_ring
  have h22 : G2ᵀ * -Finv + G2ᵀ * (Finv + Minv) = G2ᵀ * Minv := by noncomm_ring
  rw [h11, h12, h21, h22]; congr 1 <;> noncomm_ring

private def op3QFInt (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ∑ j : Fin 4, (robotArmPInt i j * robotArmDFOthers j) • adj2Int (robotArmFInt j)

private def op3QMInt (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ∑ j : Fin 4, (robotArmPInt i j * robotArmDMOthers j) • adj2Int (robotArmMInt j)

private def op3DynBlocksInt (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  let Acl := robotArmAclInt bHi i ħ υ
  let B1 := Acl * robotArmLInt i + 10000 • (robotArmBInt i * robotArmXInt i) +
    3000000 • robotArmYInt i
  let B2 := Acl * robotArmMInt i
  let QF := op3QFInt i; let QM := op3QMInt i; let Y := robotArmYInt i
  let dfp := robotArmDFProd; let dmp := robotArmDMProd
  let S11 := (900000000000000 * dfp * dmp : ℤ) • robotArmLInt i -
    (9000000000000 * dmp : ℤ) • (Yᵀ * QF * Y) - dfp • (B1ᵀ * QM * B1)
  let S12 := (900000000000000 * dfp * dmp : ℤ) • robotArmMInt i - dfp • (B1ᵀ * QM * B2)
  let S22 := (900000000000000 * dfp * dmp : ℤ) • robotArmMInt i - dfp • (B2ᵀ * QM * B2)
  (S11, S12, S22)

private theorem op3DynInt_posDef (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) :
    let (S11, S12, S22) := op3DynBlocksInt bHi i ħ υ
    isPosDef4BlocksInt S11 S12 S22 = true := by
  fin_cases bHi <;> fin_cases i <;> fin_cases ħ <;> fin_cases υ <;> decide

private theorem op3_dyn_schur_posDef (i : Fin 4) (ħ υ : Fin 2) :
    let L0 := robotArmLMat i υ; let M0 := robotArmM i υ; let Y0 := robotArmY i 0 υ 0
    let QF := ∑ j : Fin 4, robotArmP i j • (robotArmF j 0)⁻¹
    let QM := ∑ j : Fin 4, robotArmP i j • (robotArmM j 0)⁻¹
    let Base := matrixDelta L0 M0 - Matrix.fromBlocks (Y0ᵀ * QF * Y0) 0 0 0
    let G1 := robotArmFMJS.tildePi robotArmK i ħ υ * L0 + robotArmB i ħ * robotArmX i υ
    let G2 := robotArmFMJS.tildePi robotArmK i ħ υ * M0
    let Brow := rowBlocks (G1 + Y0) G2
    (Base - Browᵀ * QM * Brow).PosDef := by
  intro L0 M0 Y0 QF QM Base G1 G2 Brow
  have h_df : ∀ j : Fin 4, robotArmDFProd = robotArmDF j * robotArmDFOthers j := by
    intro j; fin_cases j <;> decide
  have h_df_ne : ∀ j : Fin 4, (robotArmDF j : ℝ) ≠ 0 := by
    intro j; exact_mod_cast (by fin_cases j <;> decide : robotArmDF j ≠ 0)
  have hQF_eq : (robotArmDFProd : ℝ) • QF = intToRealMat (op3QFInt i) := by
    rw [op3QFInt, intToRealMat_sum]
    simp only [QF, robotArmP_eq_int, robotArmF_inv_eq, Finset.smul_sum, Matrix.smul_apply,
      smul_eq_mul, intToRealMat_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intToRealMat_smul, smul_smul, smul_smul]
    congr 1; push_cast; rw [h_df j]; push_cast; field_simp [h_df_ne j]
  have h_dm : ∀ j : Fin 4, robotArmDMProd = robotArmDM j * robotArmDMOthers j := by
    intro j; fin_cases j <;> decide
  have h_dm_ne : ∀ j : Fin 4, (robotArmDM j : ℝ) ≠ 0 := by
    intro j; exact_mod_cast (by fin_cases j <;> decide : robotArmDM j ≠ 0)
  have hQM_eq : (robotArmDMProd : ℝ) • QM = intToRealMat (op3QMInt i) := by
    rw [op3QMInt, intToRealMat_sum]
    simp only [QM, robotArmP_eq_int, robotArmM_inv_eq, Finset.smul_sum, Matrix.smul_apply,
      smul_eq_mul, intToRealMat_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intToRealMat_smul, smul_smul, smul_smul]
    congr 1; push_cast; rw [h_dm j]; push_cast; field_simp [h_dm_ne j]
  have hQM_psd : QM.PosSemidef :=
    posSemidef_sum Finset.univ fun j _ => (robotArmM_posDef j 0).inv.posSemidef.smul
      (robotArmP_mem_rowStochastic.1 i j)
  let mkB1 : Bool → Fin 2 → SqMat 2 := fun bHi ħ' =>
    (1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ * robotArmLInt i +
      10000 • (robotArmBInt i * robotArmXInt i) + 3000000 • robotArmYInt i)
  let mkB2 : Bool → Fin 2 → SqMat 2 := fun bHi ħ' =>
    (1 / 300000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ * robotArmMInt i)
  have h_pt : ∀ bHi : Bool, ∀ ħ' : Fin 2,
      (Base - (rowBlocks (mkB1 bHi ħ') (mkB2 bHi ħ'))ᵀ * QM *
        rowBlocks (mkB1 bHi ħ') (mkB2 bHi ħ')).PosDef := by
    intro bHi ħ'
    have hrow : (rowBlocks (mkB1 bHi ħ') (mkB2 bHi ħ'))ᵀ * QM *
          rowBlocks (mkB1 bHi ħ') (mkB2 bHi ħ') =
        Matrix.fromBlocks ((mkB1 bHi ħ')ᵀ * QM * mkB1 bHi ħ')
          ((mkB1 bHi ħ')ᵀ * QM * mkB2 bHi ħ') ((mkB2 bHi ħ')ᵀ * QM * mkB1 bHi ħ')
          ((mkB2 bHi ħ')ᵀ * QM * mkB2 bHi ħ') := by
      ext (r | r) (c | c) <;> simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrow]; dsimp only [Base]; rw [matrixDelta_def, fromBlocks_sub, fromBlocks_sub]
    have hpd := op3DynInt_posDef bHi i ħ' υ; dsimp only at hpd
    let sc : ℝ := (90000000000000000 : ℝ) * (robotArmDFProd : ℝ) * (robotArmDMProd : ℝ)
    have hsc : 0 < sc := by
      have h1 : (0 : ℝ) < robotArmDFProd := by
        exact_mod_cast (by decide : (0 : ℤ) < robotArmDFProd)
      have h2 : (0 : ℝ) < robotArmDMProd := by
        exact_mod_cast (by decide : (0 : ℤ) < robotArmDMProd)
      positivity
    have hB1_sc : (300000000 : ℝ) • mkB1 bHi ħ' = intToRealMat
        (robotArmAclInt bHi i ħ' υ * robotArmLInt i +
          10000 • (robotArmBInt i * robotArmXInt i) + 3000000 • robotArmYInt i) := by
      dsimp [mkB1]; rw [smul_smul]; norm_num
    have hB2_sc : (300000000 : ℝ) • mkB2 bHi ħ' =
        intToRealMat (robotArmAclInt bHi i ħ' υ * robotArmMInt i) := by
      dsimp [mkB2]; rw [smul_smul]; norm_num
    have h12_21 : M0 - 0 - (mkB2 bHi ħ')ᵀ * QM * mkB1 bHi ħ' =
        (M0 - 0 - (mkB1 bHi ħ')ᵀ * QM * mkB2 bHi ħ')ᵀ := by
      have hM0T := transpose_eq_of_posDef (robotArmM_posDef i υ)
      have hQMT := transpose_eq_of_posSemidef hQM_psd
      dsimp only [M0]
      simp [transpose_sub, transpose_mul, hM0T, hQMT, Matrix.mul_assoc]
    have hL_sc : sc • L0 = intToRealMat ((900000000000000 * robotArmDFProd * robotArmDMProd : ℤ) •
        robotArmLInt i) := by
      dsimp [sc, L0, robotArmLMat]; rw [intToRealMat_smul, smul_smul]; push_cast; ring_nf
    have hM_sc : sc • M0 = intToRealMat ((900000000000000 * robotArmDFProd * robotArmDMProd : ℤ) •
        robotArmMInt i) := by
      dsimp [sc, M0, robotArmM]; rw [intToRealMat_smul, smul_smul]; push_cast; ring_nf
    have hY_sc : (100 : ℝ) • Y0 = intToRealMat (robotArmYInt i) := by
      dsimp [Y0, robotArmY]; rw [smul_smul]; norm_num
    refine posDef_augMat2_of_blocks (scale := sc) hsc h12_21 ?_ ?_ ?_ hpd
    · simp only [op3DynBlocksInt, smul_sub, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_transpose]
      rw [hL_sc, intToRealMat_smul, ← hY_sc, ← hQF_eq, ← hB1_sc, ← hQM_eq]
      congr 1
      · congr 1
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sc]
        push_cast; congr 1; ring
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sc]
        congr 1; ring
    · simp only [op3DynBlocksInt, sub_zero, smul_sub, intToRealMat_sub, intToRealMat_smul,
        intToRealMat_mul, intToRealMat_transpose]
      rw [hM_sc, intToRealMat_smul, ← intToRealMat_mul (robotArmAclInt bHi i ħ' υ) (robotArmMInt i),
        ← hB1_sc, ← hB2_sc, ← hQM_eq]
      congr 1; simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sc]
      congr 1; ring
    · simp only [op3DynBlocksInt, sub_zero, smul_sub, intToRealMat_sub, intToRealMat_smul,
        intToRealMat_mul, intToRealMat_transpose]
      rw [hM_sc, intToRealMat_smul, ← intToRealMat_mul (robotArmAclInt bHi i ħ' υ) (robotArmMInt i),
        ← hB2_sc, ← hQM_eq]
      congr 1; simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sc]
      congr 1; ring
  have hB_eq : ∀ bHi ħ', robotArmFMJS.tildePi robotArmK i ħ' υ =
      (1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ) →
      (robotArmFMJS.tildePi robotArmK i ħ' υ * L0 + robotArmB i ħ' * robotArmX i υ) + Y0 =
        mkB1 bHi ħ' ∧
      robotArmFMJS.tildePi robotArmK i ħ' υ * M0 = mkB2 bHi ħ' := by
    intro bHi ħ' hAcl; constructor
    · dsimp [L0, Y0, mkB1]
      rw [hAcl, robotArmLMat, robotArmB_eq_int, robotArmX, robotArmY, intToRealMat_add,
        intToRealMat_add, intToRealMat_nsmul, intToRealMat_nsmul, intToRealMat_mul,
        intToRealMat_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, smul_add, smul_add, smul_smul, smul_smul]
      push_cast; norm_num
    · dsimp [M0, mkB2]
      rw [hAcl, robotArmM, intToRealMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  rcases (by fin_cases ħ <;> simp : ħ = 0 ∨ ħ = 1) with rfl | rfl
  · obtain ⟨h1, h2⟩ := hB_eq false 0 (robotArmAcl_rule0_eq_int i υ)
    rw [show Brow = rowBlocks (mkB1 false 0) (mkB2 false 0) by
      dsimp [Brow, G1, G2]; rw [h1, h2]]
    exact h_pt false 0
  · have h_conv : Brow = (1 - 300 * robotArmBeta) • rowBlocks (mkB1 false 1) (mkB2 false 1) +
        (300 * robotArmBeta) • rowBlocks (mkB1 true 1) (mkB2 true 1) := by
      have hAcl := robotArmAcl_rule1_eq_conv i υ
      have hG1 : G1 + Y0 = (1 - 300 * robotArmBeta) • mkB1 false 1 +
          (300 * robotArmBeta) • mkB1 true 1 := by
        dsimp [G1, L0, Y0, mkB1]
        rw [hAcl, robotArmLMat, robotArmB_eq_int, robotArmX, robotArmY]
        simp only [intToRealMat_add, intToRealMat_nsmul, intToRealMat_mul, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        ext r c; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hG2 : G2 = (1 - 300 * robotArmBeta) • mkB2 false 1 +
          (300 * robotArmBeta) • mkB2 true 1 := by
        dsimp [G2, M0, mkB2]
        rw [hAcl, robotArmM]
        simp only [intToRealMat_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]
        ext r c; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      dsimp [Brow]; rw [hG1, hG2, rowBlocks_smul, rowBlocks_smul, rowBlocks_add]
    rw [h_conv]
    exact convex_sub_congruence_posDef robotArmBeta_t_bounds.1 robotArmBeta_t_bounds.2 hQM_psd
      (h_pt false 1) (h_pt true 1)

private theorem op3_dyn_lmi (i : Fin 4) (ħ υ ω : Fin 2) :
    (-lemma3DynLMI robotArmFMJS robotArmK robotArmLMat robotArmM robotArmX robotArmY
      i ħ υ ω).PosDef := by
  let Δ : Fin 4 → AugMat 2 := fun j => matrixDelta (robotArmLMat j 0) (robotArmM j 0)
  let Δ_inv : Fin 4 → AugMat 2 := fun j => deltaInv (robotArmLMat j 0) (robotArmM j 0)
  let D : Matrix (ModeAugIdx 4 2) (ModeAugIdx 4 2) ℝ := modeBlockDiag Δ
  let D_inv : Matrix (ModeAugIdx 4 2) (ModeAugIdx 4 2) ℝ := modeBlockDiag Δ_inv
  have hΔ_pd : ∀ j : Fin 4, (Δ j).PosDef :=
    fun j => matrixDelta_posDef (robotArmM_posDef j 0) (robotArmF_posDef j 0)
  have hD_pd : D.PosDef := by
    have hD_herm : D.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, modeBlockDiag_transpose]
      exact congr_arg modeBlockDiag (funext fun j => transpose_eq_of_posDef (hΔ_pd j))
    rw [posDef_iff_dotProduct_mulVec]; refine ⟨hD_herm, fun y hy => ?_⟩
    let yf : Fin 4 → AugVec 2 := fun j r => y (j, r)
    rw [star_trivial]
    change 0 < (fun q : ModeAugIdx 4 2 => yf q.1 q.2) ⬝ᵥ (modeBlockDiag Δ *ᵥ fun q => yf q.1 q.2)
    rw [dotProduct_modeBlockDiag_mulVec]
    have h_nz : ∃ j0 : Fin 4, yf j0 ≠ 0 := by
      by_contra h_all; push Not at h_all; exact hy (by ext ⟨j, r⟩; exact congr_fun (h_all j) r)
    rcases h_nz with ⟨j0, hj0⟩
    exact Finset.sum_pos' (fun j _ => augQuadNormSq_nonneg (hΔ_pd j).posSemidef (yf j))
      ⟨j0, Finset.mem_univ j0, augQuadNormSq_pos (hΔ_pd j0) hj0⟩
  have hD_inv : D⁻¹ = D_inv := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D, D_inv, Δ, Δ_inv]
    rw [modeBlockDiag_mul]
    simp_rw [fun j => matrixDelta_mul_deltaInv (robotArmM_posDef j 0) (robotArmF_posDef j 0)]
    exact modeBlockDiag_one
  let Γ := matrixGamma (robotArmFMJS.tildePi robotArmK i ħ υ) (robotArmB i ħ)
    (robotArmLMat i υ) (robotArmM i υ) (robotArmX i υ) (robotArmY i 0 υ 0)
  let B := modeBlockCol (fun j : Fin 4 => Real.sqrt (robotArmP i j) • Γ)
  have h_lmi_eq : -lemma3DynLMI robotArmFMJS robotArmK robotArmLMat robotArmM robotArmX robotArmY
      i ħ υ ω = -Matrix.fromBlocks (-matrixDelta (robotArmLMat i υ) (robotArmM i υ)) Bᵀ B (-D) := by
    change -(Matrix.fromBlocks (-matrixDelta (robotArmLMat i υ) (robotArmM i υ)) _ _
      (modeBlockDiag (fun j => -Δ j))) = _
    rw [modeBlockDiag_neg]; rfl
  rw [h_lmi_eq]; refine posDef_neg_fromBlocks₂₂ hD_pd ?_
  have hB_mul : Bᵀ * D⁻¹ * B = ∑ j : Fin 4, robotArmP i j • (Γᵀ * Δ_inv j * Γ) := by
    rw [hD_inv, Matrix.mul_assoc]
    have hDB : D_inv * B = modeBlockCol (fun j => Real.sqrt (robotArmP i j) • (Δ_inv j * Γ)) := by
      dsimp [D_inv, B]; rw [modeBlockDiag_mul_modeBlockCol]
      exact congr_arg modeBlockCol (funext fun j => Matrix.mul_smul _ _ _)
    rw [hDB]; ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, modeBlockCol_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq := Real.mul_self_sqrt (robotArmP_mem_rowStochastic.1 i j)
    calc ∑ x : Fin 2 ⊕ Fin 2, Real.sqrt (robotArmP i j) * Γ x r *
            (Real.sqrt (robotArmP i j) * (Δ_inv j * Γ) x c)
        = (Real.sqrt (robotArmP i j) * Real.sqrt (robotArmP i j)) *
            ∑ x : Fin 2 ⊕ Fin 2, Γ x r * (Δ_inv j * Γ) x c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = robotArmP i j * (Γᵀ * Δ_inv j * Γ) r c := by
          rw [hsq, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have h_gamma : ∀ j : Fin 4, Γᵀ * Δ_inv j * Γ =
      Matrix.fromBlocks ((robotArmY i 0 υ 0)ᵀ * (robotArmF j 0)⁻¹ * robotArmY i 0 υ 0) 0 0 0 +
      (rowBlocks (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmLMat i υ +
        robotArmB i ħ * robotArmX i υ + robotArmY i 0 υ 0)
        (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmM i υ))ᵀ *
        (robotArmM j 0)⁻¹ *
      rowBlocks (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmLMat i υ +
        robotArmB i ħ * robotArmX i υ + robotArmY i 0 υ 0)
        (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmM i υ) := fun j => by
    dsimp only [Γ, Δ_inv]
    rw [matrixGamma_def, deltaInv, show robotArmLMat j 0 - robotArmM j 0 = robotArmF j 0 from rfl]
    exact gamma_transpose_deltaInv_gamma _ _ _ (robotArmF j 0)⁻¹ (robotArmM j 0)⁻¹
  have h_schur : matrixDelta (robotArmLMat i υ) (robotArmM i υ) - Bᵀ * D⁻¹ * B =
      (matrixDelta (robotArmLMat i υ) (robotArmM i υ) - Matrix.fromBlocks
        ((robotArmY i 0 υ 0)ᵀ * (∑ j : Fin 4, robotArmP i j • (robotArmF j 0)⁻¹) *
          robotArmY i 0 υ 0) 0 0 0) -
      (rowBlocks (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmLMat i υ +
        robotArmB i ħ * robotArmX i υ + robotArmY i 0 υ 0)
        (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmM i υ))ᵀ *
        (∑ j : Fin 4, robotArmP i j • (robotArmM j 0)⁻¹) *
      rowBlocks (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmLMat i υ +
        robotArmB i ħ * robotArmX i υ + robotArmY i 0 υ 0)
        (robotArmFMJS.tildePi robotArmK i ħ υ * robotArmM i υ) := by
    rw [hB_mul]; simp_rw [h_gamma, smul_add, Finset.sum_add_distrib]
    have h_p1 : (∑ j : Fin 4, robotArmP i j • Matrix.fromBlocks ((robotArmY i 0 υ 0)ᵀ *
          (robotArmF j 0)⁻¹ * robotArmY i 0 υ 0) 0 0 (0 : SqMat 2)) =
        Matrix.fromBlocks ((robotArmY i 0 υ 0)ᵀ *
          (∑ j : Fin 4, robotArmP i j • (robotArmF j 0)⁻¹) * robotArmY i 0 υ 0) 0 0
          (0 : SqMat 2) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext (r | r) (c | c) <;> simp [Matrix.sum_apply]
    have h_p2 : ∀ R_mat : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
        (∑ j : Fin 4, robotArmP i j • (R_matᵀ * (robotArmM j 0)⁻¹ * R_mat)) =
          R_matᵀ * (∑ j : Fin 4, robotArmP i j • (robotArmM j 0)⁻¹) * R_mat := fun R_mat => by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h_p1, h_p2]; abel
  rw [h_schur]; exact op3_dyn_schur_posDef i ħ υ

private def op3InputBlocksInt (i : Fin 4) (υ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  let B1 := robotArmKInt i υ * robotArmLInt i + 10000 • robotArmXInt i
  let B2 := robotArmKInt i υ * robotArmMInt i
  ((16000000000000 : ℤ) • robotArmLInt i - B1ᵀ * B1,
   (16000000000000 : ℤ) • robotArmMInt i - B1ᵀ * B2,
   (16000000000000 : ℤ) • robotArmMInt i - B2ᵀ * B2)

private def op3StateBlocksInt (i : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  let PhiInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, 0]
  let D9 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, 9]
  let B1 := PhiInt * robotArmLInt i; let B2 := PhiInt * robotArmMInt i
  ((900 : ℤ) • robotArmLInt i - B1ᵀ * D9 * B1,
   (900 : ℤ) • robotArmMInt i - B1ᵀ * D9 * B2,
   (900 : ℤ) • robotArmMInt i - B2ᵀ * D9 * B2)

/-- Explicit offline **OP3** feasibility witness on `robotArmFMJS` with the Section 5 gains
`robotArmK`, hard bounds `robotArmUMax`, `robotArmXMax`, and output matrix `robotArmPhi`. -/
theorem robotArmOP3 :
    OP3Feasible robotArmFMJS robotArmK robotArmM robotArmLMat robotArmX robotArmY
      robotArmUBold robotArmUMax robotArmXBold robotArmPhi robotArmXMax := by
  have hUB_pd : robotArmUBold.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hXB_pd : robotArmXBold.PosDef := by
    refine posDef_intToRealMat_of_isPosDef2Int (M :=
      Matrix.diagonal ![9, 1]) (by decide) |> fun h => ?_
    convert h using 1; ext r c; fin_cases r <;> fin_cases c <;> simp [robotArmXBold, intToRealMat]
  refine ⟨robotArmM_posDef, robotArmLMat_posDef, hUB_pd, hXB_pd, op3_dyn_lmi, ?_,
    fun e => by rw [robotArmUMax_def]; fin_cases e; norm_num [robotArmUBold], ?_,
    fun f => by
      have hpi := Real.pi_gt_three
      rw [robotArmXMax_def]; fin_cases f <;> simp [robotArmXBold] <;> nlinarith⟩
  · intro i υ
    refine (posDef_neg_fromBlocks₁₁ hUB_pd ?_).posSemidef
    have hU_inv : robotArmUBold⁻¹ = (1 / 1600 : ℝ) • (1 : SqMat 1) := by
      refine Matrix.inv_eq_right_inv ?_; rw [robotArmUBold, smul_mul_smul_comm, mul_one]; norm_num
    let K1 := robotArmK i υ * robotArmLMat i υ + robotArmX i υ
    let K2 := robotArmK i υ * robotArmM i υ
    have h_row : (rowBlocks K1 K2)ᵀ * robotArmUBold⁻¹ * rowBlocks K1 K2 =
        Matrix.fromBlocks ((1 / 1600 : ℝ) • (K1ᵀ * K1)) ((1 / 1600 : ℝ) • (K1ᵀ * K2))
          ((1 / 1600 : ℝ) • (K2ᵀ * K1)) ((1 / 1600 : ℝ) • (K2ᵀ * K2)) := by
      rw [hU_inv]; ext (r | r) (c | c) <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply] <;> ring
    rw [h_row, matrixDelta_def, fromBlocks_sub]
    have hK1_sc : (1000000 : ℝ) • K1 =
        intToRealMat (robotArmKInt i υ * robotArmLInt i + 10000 • robotArmXInt i) := by
      dsimp [K1]; rw [robotArmK_eq_int, robotArmLMat, robotArmX, intToRealMat_add,
        intToRealMat_nsmul, intToRealMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, smul_smul, smul_smul]; push_cast; norm_num
    have hK2_sc : (1000000 : ℝ) • K2 = intToRealMat (robotArmKInt i υ * robotArmMInt i) := by
      dsimp [K2]; rw [robotArmK_eq_int, robotArmM, intToRealMat_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul]; norm_num
    have h12_21 : robotArmM i υ - (1 / 1600 : ℝ) • (K2ᵀ * K1) =
        (robotArmM i υ - (1 / 1600 : ℝ) • (K1ᵀ * K2))ᵀ := by
      have hMT := transpose_eq_of_posDef (robotArmM_posDef i υ)
      simp [transpose_sub, transpose_smul, transpose_mul, hMT]
    have hpd : isPosDef4BlocksInt (op3InputBlocksInt i υ).1 (op3InputBlocksInt i υ).2.1
        (op3InputBlocksInt i υ).2.2 = true := by fin_cases i <;> fin_cases υ <;> decide
    refine posDef_augMat2_of_blocks (scale :=
      (1600000000000000 : ℝ)) (by norm_num) h12_21 ?_ ?_ ?_ hpd
    · rw [op3InputBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_transpose, ← hK1_sc, smul_sub]
      congr 1
      · dsimp [robotArmLMat]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    · rw [op3InputBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_transpose, ← hK1_sc, ← hK2_sc, smul_sub]
      congr 1
      · dsimp [robotArmM]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    · rw [op3InputBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_transpose, ← hK2_sc, smul_sub]
      congr 1
      · dsimp [robotArmM]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  · intro i υ
    refine (posDef_neg_fromBlocks₁₁ hXB_pd ?_).posSemidef
    have hX_inv : (9 : ℝ) • robotArmXBold⁻¹ = intToRealMat (Matrix.diagonal ![1, 9]) := by
      have h_mul : robotArmXBold * ((1 / 9 : ℝ) • intToRealMat (Matrix.diagonal ![1, 9])) = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [robotArmXBold, intToRealMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.inv_eq_right_inv h_mul, smul_smul]; norm_num
    let P1 := robotArmPhi * robotArmLMat i υ; let P2 := robotArmPhi * robotArmM i υ
    have h_row : (rowBlocks P1 P2)ᵀ * robotArmXBold⁻¹ * rowBlocks P1 P2 =
        Matrix.fromBlocks (P1ᵀ * robotArmXBold⁻¹ * P1) (P1ᵀ * robotArmXBold⁻¹ * P2)
          (P2ᵀ * robotArmXBold⁻¹ * P1) (P2ᵀ * robotArmXBold⁻¹ * P2) := by
      ext (r | r) (c | c) <;> simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h_row, matrixDelta_def, fromBlocks_sub]
    have hPhi_int : robotArmPhi = intToRealMat (Matrix.diagonal ![1, 0]) := by
      ext r c; rw [robotArmPhi_def]
      fin_cases r <;> fin_cases c <;> simp [intToRealMat]
    have hP1_sc : (100 : ℝ) • P1 = intToRealMat (Matrix.diagonal ![1, 0] * robotArmLInt i) := by
      dsimp [P1]; rw [hPhi_int, robotArmLMat, Matrix.mul_smul, smul_smul,
        intToRealMat_mul]; norm_num
    have hP2_sc : (100 : ℝ) • P2 = intToRealMat (Matrix.diagonal ![1, 0] * robotArmMInt i) := by
      dsimp [P2]; rw [hPhi_int, robotArmM, Matrix.mul_smul, smul_smul, intToRealMat_mul]; norm_num
    have h12_21 : robotArmM i υ - P2ᵀ * robotArmXBold⁻¹ * P1 =
        (robotArmM i υ - P1ᵀ * robotArmXBold⁻¹ * P2)ᵀ := by
      have hMT := transpose_eq_of_posDef (robotArmM_posDef i υ)
      have hXT := transpose_eq_of_posDef hXB_pd.inv
      simp [transpose_sub, transpose_mul, hMT, hXT, Matrix.mul_assoc]
    have hpd : isPosDef4BlocksInt (op3StateBlocksInt i).1 (op3StateBlocksInt i).2.1
        (op3StateBlocksInt i).2.2 = true := by fin_cases i <;> decide
    refine posDef_augMat2_of_blocks (scale := (90000 : ℝ)) (by norm_num) h12_21 ?_ ?_ ?_ hpd
    · rw [op3StateBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_mul, intToRealMat_transpose, ← hP1_sc, ← hX_inv, smul_sub]
      congr 1
      · dsimp [robotArmLMat]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    · rw [op3StateBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_mul, intToRealMat_transpose, ← hP1_sc, ← hP2_sc, ← hX_inv, smul_sub]
      congr 1
      · dsimp [robotArmM]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    · rw [op3StateBlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_mul,
        intToRealMat_mul, intToRealMat_transpose, ← hP2_sc, ← hX_inv, smul_sub]
      congr 1
      · dsimp [robotArmM]; rw [smul_smul]; push_cast; norm_num
      · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num

end Papers.arxiv_2408_14759
