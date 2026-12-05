module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.GaussianElimination

/-!
# GECP Pivots and Schur Complement Recurrence (`arXiv:2405.04330`)

Formalizes the GECP pivot definition and Schur complement algebra from Section 5.1 of
Anil Damle, Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`):

- Unpivoted-after-permutation complete pivoting predicate `IsGECPPivot`, with prefix partial
  factorizations `IsGECPPivot.prefixLU`.
- Block factorization `permuted_block_decomp_gecp`.
- Crabtree–Haynsworth Schur quotient identity `partialLU_schur_quotient`, submatrix commutation
  `schur_submatrix_head_eq`, and single-step Schur recurrence `schur_step_eq`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. GECP Predicate and Prefix Partial Factorizations -/

section GECPDefs

/-- A rank-`k` partial LU factorization `F : PartialLU A k` represents a **GECP pivot**
(`§1.2.3`, `§5.1`) if every leading `r × r` minor (`r ≤ k`) of `F.permuted` is nonsingular and, at
each step `r < k`, the `(0, 0)` pivot of the `r`-th Schur complement maximizes `|S_r a b|` over
all remaining entries `(a, b)`. -/
structure IsGECPPivot {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) : Prop where
  /-- Every leading `r × r` submatrix (`r ≤ k`) of `F.permuted` is nonsingular. -/
  hprefix : ∀ (r : ℕ) (hr : r ≤ k),
    IsUnit ((F.permuted.submatrix (headEmb (hr.trans F.hk_m))
      (headEmb (hr.trans F.hk_n))).det)
  /-- At step `r < k`, `(0, 0)` is a maximum-modulus entry of the `r`-th Schur complement. -/
  hpivot : ∀ (r : ℕ) (hr : r < k),
    let Fr : PartialLU A r :=
      ⟨hr.le.trans F.hk_m, hr.le.trans F.hk_n, F.rowPerm, F.colPerm, hprefix r hr.le⟩
    let i0 : Fin (m - r) := ⟨0, Nat.sub_pos_of_lt (hr.trans_le F.hk_m)⟩
    let j0 : Fin (n - r) := ⟨0, Nat.sub_pos_of_lt (hr.trans_le F.hk_n)⟩
    ∀ (a : Fin (m - r)) (b : Fin (n - r)), |Fr.schur a b| ≤ |Fr.schur i0 j0|

/-- Prefix `PartialLU A r` extracted from `IsGECPPivot F` for `hr : r ≤ k`. -/
def IsGECPPivot.prefixLU {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {F : PartialLU A k}
    (hG : IsGECPPivot F) {r : ℕ} (hr : r ≤ k) : PartialLU A r :=
  ⟨hr.trans F.hk_m, hr.trans F.hk_n, F.rowPerm, F.colPerm, hG.hprefix r hr⟩

theorem IsGECPPivot.prefixLU_permuted {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {F : PartialLU A k} (hG : IsGECPPivot F) {r : ℕ} (hr : r ≤ k) :
    (hG.prefixLU hr).permuted = F.permuted :=
  rfl

end GECPDefs

/-! ### 2. Schur Quotient, Submatrix Commutation, and Step Recurrence -/

section SchurStepAlgebra

/-- Additive block LDU-plus-Schur decomposition of `F.permuted`. -/
theorem permuted_block_decomp_gecp {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) :
    F.permuted =
      mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11 * mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12) +
        packBlocks F.hk_m F.hk_n 0 0 0 F.schur := by
  let B := F.A21 * F.A11⁻¹
  let C := F.A11⁻¹ * F.A12
  rw [F.blockLU_eq, packBlocks_mul_packBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hB_eq : B * F.A11 = F.A21 := by
    dsimp [B]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul F.A11 F.hA11_det, Matrix.mul_one]
  have hA12 : F.A11 * C = F.A12 := by
    dsimp [C]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv F.A11 F.hA11_det, Matrix.one_mul]
  have hmul : mergeRows F.hk_m 1 B * F.A11 * mergeCols F.hk_n 1 C =
      mergeRows F.hk_m F.A11 F.A21 * mergeCols F.hk_n 1 C := by
    congr 1
    ext a b
    rcases (splitEquiv F.hk_m).symm.surjective a with ⟨a', rfl⟩
    rw [Matrix.mul_apply]
    cases a' with
    | inl a1 =>
      rw [splitEquiv_symm_inl]
      have hrow : ∀ s, mergeRows F.hk_m 1 B (headEmb F.hk_m a1) s =
          (1 : Matrix (Fin k) (Fin k) ℝ) a1 s := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_m _ B) a1) s
      have hrhs : mergeRows F.hk_m F.A11 F.A21 (headEmb F.hk_m a1) b = F.A11 a1 b :=
        congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_m F.A11 F.A21) a1) b
      simp_rw [hrow]; rw [hrhs, ← Matrix.mul_apply, Matrix.one_mul]
    | inr a2 =>
      rw [splitEquiv_symm_inr]
      have hrow : ∀ s, mergeRows F.hk_m 1 B (tailEmb F.hk_m a2) s = B a2 s := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_m _ B) a2) s
      have hrhs : mergeRows F.hk_m F.A11 F.A21 (tailEmb F.hk_m a2) b = F.A21 a2 b :=
        congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_m F.A11 F.A21) a2) b
      simp_rw [hrow]; rw [hrhs, ← Matrix.mul_apply, hB_eq]
  have hmerge : mergeRows F.hk_m F.A11 F.A21 * mergeCols F.hk_n 1 C =
      packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * C) := by
    rw [mergeRows_mul_mergeCols, Matrix.mul_one, Matrix.mul_one, hA12]
  rw [hmul, hmerge]
  ext a b
  rcases (splitEquiv F.hk_m).symm.surjective a with ⟨a', rfl⟩
  rcases (splitEquiv F.hk_n).symm.surjective b with ⟨b', rfl⟩
  rw [Matrix.add_apply, packBlocks_def, packBlocks_def, packBlocks_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases a' <;> cases b' <;>
    simp [C, Matrix.mul_assoc, Matrix.nonsing_inv_mul F.A11 F.hA11_det]

private lemma packBlocks_submatrix_head_split {m n r u : ℕ} (hru_m : r + u ≤ m) (hru_n : r + u ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    let hrm : r ≤ m := (Nat.le_add_right r u).trans hru_m
    let hrn : r ≤ n := (Nat.le_add_right r u).trans hru_n
    let hru_r : r ≤ r + u := Nat.le_add_right r u
    let M11 := M.submatrix (headEmb hrm) (headEmb hrn)
    let M12 := M.submatrix (headEmb hrm) (tailEmb hrn)
    let M21 := M.submatrix (tailEmb hrm) (headEmb hrn)
    let M22 := M.submatrix (tailEmb hrm) (tailEmb hrn)
    M.submatrix (headEmb hru_m) (headEmb hru_n) =
      packBlocks hru_r hru_r M11
        (M12.submatrix id fun x : Fin (r + u - r) ↦ ⟨x.1, by omega⟩)
        (M21.submatrix (fun x : Fin (r + u - r) ↦ ⟨x.1, by omega⟩) id)
        (M22.submatrix (fun x : Fin (r + u - r) ↦ ⟨x.1, by omega⟩)
          (fun x : Fin (r + u - r) ↦ ⟨x.1, by omega⟩)) := by
  intro hrm hrn hru_r M11 M12 M21 M22
  ext i j
  rw [← (splitEquiv hru_r).symm_apply_apply i, ← (splitEquiv hru_r).symm_apply_apply j]
  rw [packBlocks_def, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  cases splitEquiv hru_r i with
  | inl i1 =>
    cases splitEquiv hru_r j with
    | inl j1 =>
      simp only [splitEquiv_symm_inl, Matrix.fromBlocks_apply₁₁, M11, Matrix.submatrix_apply]; rfl
    | inr j2 =>
      simp only [splitEquiv_symm_inl, splitEquiv_symm_inr, Matrix.fromBlocks_apply₁₂, M12,
        Matrix.submatrix_apply, id_eq]; rfl
  | inr i2 =>
    cases splitEquiv hru_r j with
    | inl j1 =>
      simp only [splitEquiv_symm_inl, splitEquiv_symm_inr, Matrix.fromBlocks_apply₂₁, M21,
        Matrix.submatrix_apply, id_eq]; rfl
    | inr j2 =>
      simp only [splitEquiv_symm_inr, Matrix.fromBlocks_apply₂₂, M22, Matrix.submatrix_apply]; rfl

private lemma det_packBlocks_lower_unit {p q : ℕ} (hp : p ≤ q)
    (C : Matrix (Fin (q - p)) (Fin p) ℝ) :
    (packBlocks hp hp (1 : Matrix (Fin p) (Fin p) ℝ) 0 C 1).det = 1 := by
  have hsub' : (packBlocks hp hp (1 : Matrix (Fin p) (Fin p) ℝ) 0 C 1).submatrix
      (splitEquiv hp).symm (splitEquiv hp).symm =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 C 1 := by
    ext i j; simp [packBlocks_def]
  have heq : (packBlocks hp hp (1 : Matrix (Fin p) (Fin p) ℝ) 0 C 1).det =
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 C 1).det := by
    rw [← hsub', Matrix.det_submatrix_equiv_self]
  rw [heq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

private lemma det_packBlocks_upper_block {p q : ℕ} (hp : p ≤ q)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin (q - p)) ℝ)
    (D : Matrix (Fin (q - p)) (Fin (q - p)) ℝ) :
    (packBlocks hp hp A B 0 D).det = A.det * D.det := by
  have hsub' : (packBlocks hp hp A B 0 D).submatrix (splitEquiv hp).symm (splitEquiv hp).symm =
      Matrix.fromBlocks A B 0 D := by
    ext i j; simp [packBlocks_def]
  have heq : (packBlocks hp hp A B 0 D).det = (Matrix.fromBlocks A B 0 D).det := by
    rw [← hsub', Matrix.det_submatrix_equiv_self]
  rw [heq, Matrix.det_fromBlocks_zero₂₁]

/-- **Crabtree–Haynsworth Schur quotient identity**: if `Fru : PartialLU A (r + u)` and
`Fr : PartialLU A r` share `rowPerm` and `colPerm`, then:
1. `(Fr.schur)[0..u, 0..u]` is nonsingular with `Fru.A11.det = Fr.A11.det * det(...)`;
2. Taking a further `u`-step Schur complement of `Fr.schur` (with unpivoted `PartialLU _ u`)
   yields `Fru.schur`. -/
theorem partialLU_schur_quotient {m n r u : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (Fr : PartialLU A r) (Fru : PartialLU A (r + u))
    (hrow : Fru.rowPerm = Fr.rowPerm) (hcol : Fru.colPerm = Fr.colPerm) :
    let hum : u ≤ m - r := by have := Fru.hk_m; omega
    let hun : u ≤ n - r := by have := Fru.hk_n; omega
    let S_11 := Fr.schur.submatrix (headEmb hum) (headEmb hun)
    (IsUnit S_11.det ∧ Fru.A11.det = Fr.A11.det * S_11.det) ∧
      ∀ (hdet : IsUnit (((1 : Equiv.Perm (Fin (m - r))).permMatrix ℝ * Fr.schur *
          (1 : Equiv.Perm (Fin (n - r))).permMatrix ℝ).submatrix
          (headEmb hum) (headEmb hun)).det),
        let G : PartialLU Fr.schur u := ⟨hum, hun, 1, 1, hdet⟩
        ∀ (a : Fin (m - (r + u))) (b : Fin (n - (r + u))),
          G.schur ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = Fru.schur a b := by
  intro hum hun S_11
  have hperm_eq : Fru.permuted = Fr.permuted := by
    rw [PartialLU.permuted_def, PartialLU.permuted_def, hrow, hcol]
  have hru_r : r ≤ r + u := Nat.le_add_right r u
  have hcard : r + u - r = u := Nat.add_sub_cancel_left r u
  let e_u : Fin (r + u - r) ≃ Fin u := finCongr hcard
  let A11 := Fr.A11
  let X : Matrix (Fin r) (Fin (r + u - r)) ℝ :=
    Fr.A12.submatrix id fun x ↦ ⟨x.1, by omega⟩
  let Y : Matrix (Fin (r + u - r)) (Fin r) ℝ :=
    Fr.A21.submatrix (fun x ↦ ⟨x.1, by omega⟩) id
  let Z : Matrix (Fin (r + u - r)) (Fin (r + u - r)) ℝ :=
    Fr.A22.submatrix (fun x ↦ ⟨x.1, by omega⟩) (fun x ↦ ⟨x.1, by omega⟩)
  have hFru11 : Fru.A11 = packBlocks hru_r hru_r A11 X Y Z := by
    rw [PartialLU.A11_def, hperm_eq]
    exact packBlocks_submatrix_head_split Fru.hk_m Fru.hk_n Fr.permuted
  have hS11_eq : Z - Y * A11⁻¹ * X = S_11.submatrix e_u e_u := by
    ext a b
    simp only [Z, Y, X, S_11, PartialLU.schur_def, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, id_eq, e_u, finCongr_apply, headEmb_apply]
    congr 1
  have hlu : Fru.A11 =
      packBlocks hru_r hru_r 1 0 (Y * A11⁻¹) 1 *
        packBlocks hru_r hru_r A11 X 0 (Z - Y * A11⁻¹ * X) := by
    rw [hFru11, packBlocks_mul_packBlocks]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.mul_assoc Y A11⁻¹ A11, Matrix.nonsing_inv_mul A11 Fr.hA11_det, Matrix.mul_one,
      add_sub_cancel]
  have hdet_eq : Fru.A11.det = Fr.A11.det * S_11.det := by
    rw [hlu, Matrix.det_mul, det_packBlocks_lower_unit, one_mul, det_packBlocks_upper_block,
      hS11_eq, Matrix.det_submatrix_equiv_self]
  have hS11_unit : IsUnit S_11.det := by
    have hunit : IsUnit (Fr.A11.det * S_11.det) := hdet_eq ▸ Fru.hA11_det
    exact isUnit_of_mul_isUnit_right hunit
  refine ⟨⟨hS11_unit, hdet_eq⟩, ?_⟩
  intro hdet G a b
  let a' : Fin (m - r - u) := ⟨a.1, by omega⟩
  let b' : Fin (n - r - u) := ⟨b.1, by omega⟩
  have hGperm : G.permuted = Fr.schur := by
    rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.permMatrix_one,
      Matrix.one_mul, Matrix.mul_one]
  have hG11 : G.A11 = S_11 := by rw [PartialLU.A11_def, hGperm]
  have hGA12 : ∀ i j, G.A12 i j = Fr.schur (headEmb hum i) (tailEmb hun j) := fun i j ↦ by
    rw [PartialLU.A12_def, hGperm, Matrix.submatrix_apply]
  have hGA21 : ∀ i j, G.A21 i j = Fr.schur (tailEmb hum i) (headEmb hun j) := fun i j ↦ by
    rw [PartialLU.A21_def, hGperm, Matrix.submatrix_apply]
  have hGA22 : ∀ i j, G.A22 i j = Fr.schur (tailEmb hum i) (tailEmb hun j) := fun i j ↦ by
    rw [PartialLU.A22_def, hGperm, Matrix.submatrix_apply]
  let c12_top : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun s _ ↦ Fr.A12 s ⟨u + b.1, by omega⟩
  let c12_bot : Matrix (Fin (r + u - r)) (Fin 1) ℝ :=
    Matrix.of fun t _ ↦ Fr.A22 ⟨t.1, by omega⟩ ⟨u + b.1, by omega⟩
  have hc12_eq : Matrix.of (fun (t : Fin (r + u)) (_ : Fin 1) ↦ Fru.A12 t b) =
      mergeRows hru_r c12_top c12_bot := by
    ext t z
    rcases (splitEquiv hru_r).symm.surjective t with ⟨t', rfl⟩
    rw [Matrix.of_apply, PartialLU.A12_def, hperm_eq, Matrix.submatrix_apply]
    cases t' with
    | inl t1 =>
      rw [splitEquiv_symm_inl]
      have h0 : mergeRows hru_r c12_top c12_bot (headEmb hru_r t1) z = c12_top t1 z :=
        congrFun (congrFun (mergeRows_submatrix_headEmb hru_r c12_top c12_bot) t1) z
      rw [h0]
      dsimp only [c12_top, Matrix.of_apply]
      rw [PartialLU.A12_def, Matrix.submatrix_apply]
      congr 1; exact Fin.ext (add_assoc r u b.1)
    | inr t2 =>
      rw [splitEquiv_symm_inr]
      have h0 : mergeRows hru_r c12_top c12_bot (tailEmb hru_r t2) z = c12_bot t2 z :=
        congrFun (congrFun (mergeRows_submatrix_tailEmb hru_r c12_top c12_bot) t2) z
      rw [h0]
      dsimp only [c12_bot, Matrix.of_apply]
      rw [PartialLU.A22_def, Matrix.submatrix_apply]
      congr 1; exact Fin.ext (add_assoc r u b.1)
  let x2' : Matrix (Fin u) (Fin 1) ℝ := G.A11⁻¹ * Matrix.of fun t _ ↦ G.A12 t b'
  let x2 : Matrix (Fin (r + u - r)) (Fin 1) ℝ := x2'.submatrix e_u id
  let x1 : Matrix (Fin r) (Fin 1) ℝ := A11⁻¹ * c12_top - (A11⁻¹ * X) * x2
  let x : Matrix (Fin (r + u)) (Fin 1) ℝ := mergeRows hru_r x1 x2
  have hGx2 : (Z - Y * A11⁻¹ * X) * x2 = c12_bot - Y * A11⁻¹ * c12_top := by
    have hmul_sub : (S_11.submatrix e_u e_u) * (x2'.submatrix e_u id) =
        (S_11 * x2').submatrix e_u id := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact e_u.sum_comp fun s ↦ S_11 (e_u i) s * x2' s j
    rw [hS11_eq, hmul_sub]
    have hS11_inv : S_11 * x2' = Matrix.of fun t _ ↦ G.A12 t b' := by
      dsimp only [x2']
      rw [← hG11, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G.A11 G.hA11_det, Matrix.one_mul]
    rw [hS11_inv]
    ext t z
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.sub_apply, hGA12]
    rw [PartialLU.schur_def Fr, Matrix.sub_apply]
    congr 1
  have hMx : Fru.A11 * x = Matrix.of (fun (t : Fin (r + u)) (_ : Fin 1) ↦ Fru.A12 t b) := by
    rw [hFru11, hc12_eq]
    have hmul_blk : packBlocks hru_r hru_r A11 X Y Z * mergeRows hru_r x1 x2 =
        mergeRows hru_r (A11 * x1 + X * x2) (Y * x1 + Z * x2) := by
      ext i j
      rcases (splitEquiv hru_r).symm.surjective i with ⟨i', rfl⟩
      rw [Matrix.mul_apply, ← (splitEquiv hru_r).symm.sum_comp]
      simp only [Fintype.sum_sum_type, splitEquiv_symm_inl, splitEquiv_symm_inr]
      have hhead : ∀ s, mergeRows hru_r x1 x2 (headEmb hru_r s) j = x1 s j := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_headEmb hru_r x1 x2) s) j
      have htail : ∀ s, mergeRows hru_r x1 x2 (tailEmb hru_r s) j = x2 s j := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_tailEmb hru_r x1 x2) s) j
      simp_rw [hhead, htail]
      cases i' with
      | inl i1 =>
        rw [splitEquiv_symm_inl]
        have h1 : ∀ s, packBlocks hru_r hru_r A11 X Y Z
            (headEmb hru_r i1) (headEmb hru_r s) = A11 i1 s := fun s ↦
          congrFun (congrFun (packBlocks_submatrix_head_head _ _ _ _ _ _) i1) s
        have h2 : ∀ s, packBlocks hru_r hru_r A11 X Y Z
            (headEmb hru_r i1) (tailEmb hru_r s) = X i1 s := fun s ↦
          congrFun (congrFun (packBlocks_submatrix_head_tail _ _ _ _ _ _) i1) s
        have hrhs := congrFun (congrFun (mergeRows_submatrix_headEmb hru_r
          (A11 * x1 + X * x2) (Y * x1 + Z * x2)) i1) j
        rw [Matrix.submatrix_apply, id_eq] at hrhs
        rw [hrhs]
        simp_rw [h1, h2]
        simp [Matrix.mul_apply]
      | inr i2 =>
        rw [splitEquiv_symm_inr]
        have h1 : ∀ s, packBlocks hru_r hru_r A11 X Y Z
            (tailEmb hru_r i2) (headEmb hru_r s) = Y i2 s := fun s ↦
          congrFun (congrFun (packBlocks_submatrix_tail_head _ _ _ _ _ _) i2) s
        have h2 : ∀ s, packBlocks hru_r hru_r A11 X Y Z
            (tailEmb hru_r i2) (tailEmb hru_r s) = Z i2 s := fun s ↦
          congrFun (congrFun (packBlocks_submatrix_tail_tail _ _ _ _ _ _) i2) s
        have hrhs := congrFun (congrFun (mergeRows_submatrix_tailEmb hru_r
          (A11 * x1 + X * x2) (Y * x1 + Z * x2)) i2) j
        rw [Matrix.submatrix_apply, id_eq] at hrhs
        rw [hrhs]
        simp_rw [h1, h2]
        simp [Matrix.mul_apply]
    rw [hmul_blk]
    congr 1
    · dsimp only [x1]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc A11 A11⁻¹ c12_top,
        Matrix.mul_nonsing_inv A11 Fr.hA11_det, Matrix.one_mul,
        ← Matrix.mul_assoc A11 (A11⁻¹ * X) x2, ← Matrix.mul_assoc A11 A11⁻¹ X,
        Matrix.mul_nonsing_inv A11 Fr.hA11_det, Matrix.one_mul, sub_add_cancel]
    · dsimp only [x1]
      have hrearr : Y * (A11⁻¹ * c12_top - A11⁻¹ * X * x2) + Z * x2 =
          (Z - Y * A11⁻¹ * X) * x2 + Y * A11⁻¹ * c12_top := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [hrearr, hGx2, sub_add_cancel]
  have hx_eq : Fru.A11⁻¹ * Matrix.of (fun (t : Fin (r + u)) (_ : Fin 1) ↦ Fru.A12 t b) = x := by
    calc Fru.A11⁻¹ * Matrix.of (fun (t : Fin (r + u)) (_ : Fin 1) ↦ Fru.A12 t b)
        = Fru.A11⁻¹ * (Fru.A11 * x) := by rw [hMx]
      _ = x := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Fru.A11 Fru.hA11_det, Matrix.one_mul]
  let r21_left : Matrix (Fin 1) (Fin r) ℝ :=
    Matrix.of fun _ s ↦ Fr.A21 ⟨u + a.1, by omega⟩ s
  let r21_right : Matrix (Fin 1) (Fin (r + u - r)) ℝ :=
    Matrix.of fun _ t ↦ Fr.A22 ⟨u + a.1, by omega⟩ ⟨t.1, by omega⟩
  have hr21_eq : Matrix.of (fun (_ : Fin 1) t ↦ Fru.A21 a t) =
      mergeCols hru_r r21_left r21_right := by
    ext z t
    rcases (splitEquiv hru_r).symm.surjective t with ⟨t', rfl⟩
    rw [Matrix.of_apply, PartialLU.A21_def, hperm_eq, Matrix.submatrix_apply]
    cases t' with
    | inl t1 =>
      rw [splitEquiv_symm_inl]
      have h0 : mergeCols hru_r r21_left r21_right z (headEmb hru_r t1) = r21_left z t1 :=
        congrFun (congrFun (mergeCols_submatrix_headEmb hru_r r21_left r21_right) z) t1
      rw [h0]
      dsimp only [r21_left, Matrix.of_apply]
      rw [PartialLU.A21_def, Matrix.submatrix_apply]
      congr 1; exact Fin.ext (add_assoc r u a.1)
    | inr t2 =>
      rw [splitEquiv_symm_inr]
      have h0 : mergeCols hru_r r21_left r21_right z (tailEmb hru_r t2) = r21_right z t2 :=
        congrFun (congrFun (mergeCols_submatrix_tailEmb hru_r r21_left r21_right) z) t2
      rw [h0]
      dsimp only [r21_right, Matrix.of_apply]
      rw [PartialLU.A22_def, Matrix.submatrix_apply]
      congr 1; exact Fin.ext (add_assoc r u a.1)
  have hprod_entry : (Fru.A21 * Fru.A11⁻¹ * Fru.A12) a b =
      (r21_left * A11⁻¹ * c12_top + (r21_right - r21_left * A11⁻¹ * X) * x2) 0 0 := by
    have hmul_vec : (Matrix.of (fun (_ : Fin 1) t ↦ Fru.A21 a t) *
        (Fru.A11⁻¹ * Matrix.of (fun (t : Fin (r + u)) (_ : Fin 1) ↦ Fru.A12 t b))) 0 0 =
        (Fru.A21 * Fru.A11⁻¹ * Fru.A12) a b := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply]
      rfl
    rw [← hmul_vec, hx_eq, hr21_eq]
    have hmul_rx : (mergeCols hru_r r21_left r21_right * mergeRows hru_r x1 x2) 0 0 =
        (r21_left * x1 + r21_right * x2) 0 0 := by
      rw [Matrix.mul_apply, ← (splitEquiv hru_r).symm.sum_comp]
      simp only [Fintype.sum_sum_type, splitEquiv_symm_inl, splitEquiv_symm_inr]
      have hL1 : ∀ s, mergeCols hru_r r21_left r21_right 0 (headEmb hru_r s) = r21_left 0 s :=
        fun s ↦ congrFun (congrFun (mergeCols_submatrix_headEmb hru_r _ _) 0) s
      have hL2 : ∀ s, mergeCols hru_r r21_left r21_right 0 (tailEmb hru_r s) = r21_right 0 s :=
        fun s ↦ congrFun (congrFun (mergeCols_submatrix_tailEmb hru_r _ _) 0) s
      have hR1 : ∀ s, mergeRows hru_r x1 x2 (headEmb hru_r s) 0 = x1 s 0 := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_headEmb hru_r _ _) s) 0
      have hR2 : ∀ s, mergeRows hru_r x1 x2 (tailEmb hru_r s) 0 = x2 s 0 := fun s ↦
        congrFun (congrFun (mergeRows_submatrix_tailEmb hru_r _ _) s) 0
      simp_rw [hL1, hL2, hR1, hR2]
      simp [Matrix.mul_apply]
    rw [hmul_rx]
    dsimp only [x1]
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.sub_apply, Matrix.mul_assoc]
    ring
  have h1_sum : (r21_left * A11⁻¹ * c12_top) 0 0 =
      (Fr.A21 * Fr.A11⁻¹ * Fr.A12) ⟨u + a.1, by omega⟩ ⟨u + b.1, by omega⟩ := by
    simp only [Matrix.mul_apply, r21_left, c12_top, Matrix.of_apply, A11]
  have h2_sum : ((r21_right - r21_left * A11⁻¹ * X) * x2) 0 0 =
      (G.A21 * G.A11⁻¹ * G.A12) a' b' := by
    have hG21 : ∀ t : Fin u, G.A21 a' t =
        (r21_right - r21_left * A11⁻¹ * X) 0 (e_u.symm t) := fun t ↦ by
      rw [hGA21 a' t, PartialLU.schur_def Fr, Matrix.sub_apply, Matrix.sub_apply]
      congr 1
    rw [Matrix.mul_apply,
      (e_u.symm.sum_comp fun j ↦ (r21_right - r21_left * A11⁻¹ * X) 0 j * x2 j 0).symm,
      Matrix.mul_assoc G.A21, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hG21 t]
    rfl
  have hA22_eq : G.A22 a' b' =
      Fru.A22 a b - (Fr.A21 * Fr.A11⁻¹ * Fr.A12) ⟨u + a.1, by omega⟩ ⟨u + b.1, by omega⟩ := by
    rw [hGA22 a' b', PartialLU.schur_def Fr, Matrix.sub_apply]
    congr 1
    rw [PartialLU.A22_def, PartialLU.A22_def, hperm_eq, Matrix.submatrix_apply,
      Matrix.submatrix_apply]
    congr 1
    · exact Fin.ext (add_assoc r u a.1).symm
    · exact Fin.ext (add_assoc r u b.1).symm
  change G.schur a' b' = Fru.schur a b
  rw [PartialLU.schur_def G, PartialLU.schur_def Fru, Matrix.sub_apply, Matrix.sub_apply,
    hA22_eq, hprod_entry, Matrix.add_apply, h1_sum, h2_sum]
  ring

/-- Taking a row/column submatrix that keeps the leading `p × p` pivot block intact commutes with
the `p`-step Schur complement. -/
theorem schur_submatrix_head_eq {m n q₁ q₂ p : ℕ} (hp_m : p ≤ m) (hp_n : p ≤ n)
    (hp_q1 : p ≤ q₁) (hp_q2 : p ≤ q₂) (M : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin q₁ ↪ Fin m) (g : Fin q₂ ↪ Fin n)
    (hf_head : ∀ i : Fin p, f (headEmb hp_q1 i) = headEmb hp_m i)
    (hg_head : ∀ j : Fin p, g (headEmb hp_q2 j) = headEmb hp_n j)
    (_h11 : IsUnit (M.submatrix (headEmb hp_m) (headEmb hp_n)).det) :
    let B := M.submatrix f g
    let M11 := M.submatrix (headEmb hp_m) (headEmb hp_n)
    let M12 := M.submatrix (headEmb hp_m) (tailEmb hp_n)
    let M21 := M.submatrix (tailEmb hp_m) (headEmb hp_n)
    let M22 := M.submatrix (tailEmb hp_m) (tailEmb hp_n)
    let S := M22 - M21 * M11⁻¹ * M12
    let B11 := B.submatrix (headEmb hp_q1) (headEmb hp_q2)
    let B12 := B.submatrix (headEmb hp_q1) (tailEmb hp_q2)
    let B21 := B.submatrix (tailEmb hp_q1) (headEmb hp_q2)
    let B22 := B.submatrix (tailEmb hp_q1) (tailEmb hp_q2)
    ∀ (rTail : Fin (q₁ - p) → Fin (m - p)) (cTail : Fin (q₂ - p) → Fin (n - p)),
      (∀ i, f (tailEmb hp_q1 i) = tailEmb hp_m (rTail i)) →
      (∀ j, g (tailEmb hp_q2 j) = tailEmb hp_n (cTail j)) →
      B22 - B21 * B11⁻¹ * B12 = S.submatrix rTail cTail := by
  intro B M11 M12 M21 M22 S B11 B12 B21 B22 rTail cTail hfr hgc
  have hB11 : B11 = M11 := by
    ext i j; simp only [B11, B, M11, Matrix.submatrix_apply, hf_head, hg_head]
  have hB12 : B12 = M12.submatrix id cTail := by
    ext i j; simp only [B12, B, M12, Matrix.submatrix_apply, id_eq, hf_head, hgc]
  have hB21 : B21 = M21.submatrix rTail id := by
    ext i j; simp only [B21, B, M21, Matrix.submatrix_apply, id_eq, hfr, hg_head]
  have hB22 : B22 = M22.submatrix rTail cTail := by
    ext i j; simp only [B22, B, M22, Matrix.submatrix_apply, hfr, hgc]
  rw [hB11, hB12, hB21, hB22]
  ext i j
  simp only [S, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]

/-- The `0`-step Schur complement equals `F.permuted` up to `Fin` index reindexing. -/
theorem partialLU_schur_apply_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A 0) (i : Fin (m - 0)) (j : Fin (n - 0)) :
    F.schur i j = F.permuted ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  rw [PartialLU.schur_def, Matrix.sub_apply, PartialLU.A22_def]
  have h0 : (F.A21 * F.A11⁻¹ * F.A12) i j = 0 := by
    simp [Matrix.mul_apply]
  rw [h0, sub_zero, Matrix.submatrix_apply]
  congr 1
  · exact Fin.ext (zero_add i.1)
  · exact Fin.ext (zero_add j.1)

/-- **Single-step GECP Schur complement recurrence (`§5.1`)**: for `hr : r + 1 ≤ k`, the `(0, 0)`
pivot of `S_r` is nonzero and
`S_{r+1} a b = S_r (a+1) (b+1) - (S_r (a+1) 0 / S_r 0 0) * S_r 0 (b+1)`. -/
theorem schur_step_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {F : PartialLU A k}
    (hG : IsGECPPivot F) {r : ℕ} (hr : r + 1 ≤ k) :
    let Fr := hG.prefixLU (Nat.le_of_succ_le hr)
    let Fr1 := hG.prefixLU hr
    let i0 : Fin (m - r) := ⟨0, by have := F.hk_m; omega⟩
    let j0 : Fin (n - r) := ⟨0, by have := F.hk_n; omega⟩
    Fr.schur i0 j0 ≠ 0 ∧
      ∀ (a : Fin (m - (r + 1))) (b : Fin (n - (r + 1))),
        let a' : Fin (m - r) := ⟨a.1 + 1, by omega⟩
        let b' : Fin (n - r) := ⟨b.1 + 1, by omega⟩
        Fr1.schur a b =
          Fr.schur a' b' - (Fr.schur a' j0 / Fr.schur i0 j0) * Fr.schur i0 b' := by
  intro Fr Fr1 i0 j0
  obtain ⟨⟨hS11_unit, _⟩, hquot⟩ := partialLU_schur_quotient Fr Fr1 rfl rfl
  have hum : 1 ≤ m - r := by have := F.hk_m; omega
  have hun : 1 ≤ n - r := by have := F.hk_n; omega
  have hS11_val : (Fr.schur.submatrix (headEmb hum) (headEmb hun)) 0 0 = Fr.schur i0 j0 := rfl
  have hpivot_ne0 : Fr.schur i0 j0 ≠ 0 := by
    rw [Matrix.det_fin_one, hS11_val] at hS11_unit
    exact hS11_unit.ne_zero
  have hdet1 : IsUnit (((1 : Equiv.Perm (Fin (m - r))).permMatrix ℝ * Fr.schur *
      (1 : Equiv.Perm (Fin (n - r))).permMatrix ℝ).submatrix (headEmb hum) (headEmb hun)).det := by
    simpa [Matrix.permMatrix_one] using hS11_unit
  let G : PartialLU Fr.schur 1 := ⟨hum, hun, 1, 1, hdet1⟩
  have hGperm : G.permuted = Fr.schur := by
    rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.permMatrix_one,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨hpivot_ne0, fun a b ↦ ?_⟩
  have hq := hquot hdet1 a b
  have hGschur : G.schur ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
      Fr.schur ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ -
        (Fr.schur ⟨a.1 + 1, by omega⟩ j0 / Fr.schur i0 j0) * Fr.schur i0 ⟨b.1 + 1, by omega⟩ := by
    rw [PartialLU.schur_def G, Matrix.sub_apply]
    have hA22 : G.A22 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        Fr.schur ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ := by
      rw [PartialLU.A22_def, hGperm, Matrix.submatrix_apply]
      congr 1
      · exact Fin.ext (Nat.add_comm 1 a.1)
      · exact Fin.ext (Nat.add_comm 1 b.1)
    have hA11_inv : G.A11⁻¹ 0 0 = (Fr.schur i0 j0)⁻¹ := by
      have hG11 : G.A11 = Matrix.of fun (_ _ : Fin 1) ↦ Fr.schur i0 j0 := by
        ext x y; fin_cases x; fin_cases y
        rw [PartialLU.A11_def, hGperm]; rfl
      have hinv_mat : (Matrix.of fun (_ _ : Fin 1) ↦ Fr.schur i0 j0)⁻¹ =
          Matrix.of fun (_ _ : Fin 1) ↦ (Fr.schur i0 j0)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        ext x y; fin_cases x; fin_cases y
        simp [Matrix.mul_apply, mul_inv_cancel₀ hpivot_ne0]
      rw [hG11, hinv_mat]; rfl
    have hmul : (G.A21 * G.A11⁻¹ * G.A12) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        (Fr.schur ⟨a.1 + 1, by omega⟩ j0 / Fr.schur i0 j0) * Fr.schur i0 ⟨b.1 + 1, by omega⟩ := by
      simp only [Matrix.mul_apply, Fin.sum_univ_one]
      have hA21 : G.A21 ⟨a.1, by omega⟩ 0 = Fr.schur ⟨a.1 + 1, by omega⟩ j0 := by
        rw [PartialLU.A21_def, hGperm, Matrix.submatrix_apply]
        congr 1; exact Fin.ext (Nat.add_comm 1 a.1)
      have hA12 : G.A12 0 ⟨b.1, by omega⟩ = Fr.schur i0 ⟨b.1 + 1, by omega⟩ := by
        rw [PartialLU.A12_def, hGperm, Matrix.submatrix_apply]
        congr 1; exact Fin.ext (Nat.add_comm 1 b.1)
      rw [hA21, hA11_inv, hA12, div_eq_mul_inv]
    rw [hA22, hmul]
  exact hq.symm.trans hGschur

end SchurStepAlgebra

end Papers.arxiv_2405_04330
