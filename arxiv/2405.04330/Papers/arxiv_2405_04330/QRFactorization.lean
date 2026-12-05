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

public import Papers.arxiv_2405_04330.MiranianGu

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

/-!
# QR Factorization with Local and Near-Local Maximum Volume Pivoting (`arXiv:2405.04330`)

Formalizes the QR-based rank-revealer results from Sections 4 and 5.2 of Anil Damle, Silke Glas,
Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Partial Cholesky / full QR block factorization (`PartialQR.partialCholesky_eq`,
  `eq:PartialCholesky`) and Gram local/near-local maximum volume transfer (`§4`).
- Single-column swap volume ratio formula (`vol_swap_col_ratio_qr_eq`, `eq:UpdateQR`).
- Interpolative and Frobenius product bounds (`interpolativeBoundsQR_of_isNearLocalMaxVol`) and
  rank-revealer sufficiency `sufficientQRnear` (`thm.sufficientQRnear`, `μ = √(1 + 5γ²kn)`) and
  `sufficientQR` (`thm.sufficientQR`, `μ = √(1 + 5kn)`).

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Partial Cholesky Identity and Gram Max-Volume Transfer (`§4`) -/

section PartialCholeskyAndGram

theorem mergeCols_transpose_mul_mergeCols {m r k : ℕ} (hk : k ≤ r)
    (Q1 : Matrix (Fin m) (Fin k) ℝ) (Q2 : Matrix (Fin m) (Fin (r - k)) ℝ)
    (X1 : Matrix (Fin m) (Fin k) ℝ) (X2 : Matrix (Fin m) (Fin (r - k)) ℝ) :
    (mergeCols hk Q1 Q2)ᵀ * mergeCols hk X1 X2 =
      packBlocks hk hk (Q1ᵀ * X1) (Q1ᵀ * X2) (Q2ᵀ * X1) (Q2ᵀ * X2) := by
  ext a b
  rcases (splitEquiv hk).symm.surjective a with ⟨a', rfl⟩
  rcases (splitEquiv hk).symm.surjective b with ⟨b', rfl⟩
  rw [Matrix.mul_apply, packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have hQhead : ∀ t (s : Fin k), mergeCols hk Q1 Q2 t (headEmb hk s) = Q1 t s := fun t s ↦
    congrFun (congrFun (mergeCols_submatrix_headEmb hk Q1 Q2) t) s
  have hQtail : ∀ t (s : Fin (r - k)), mergeCols hk Q1 Q2 t (tailEmb hk s) = Q2 t s := fun t s ↦
    congrFun (congrFun (mergeCols_submatrix_tailEmb hk Q1 Q2) t) s
  have hXhead : ∀ t (s : Fin k), mergeCols hk X1 X2 t (headEmb hk s) = X1 t s := fun t s ↦
    congrFun (congrFun (mergeCols_submatrix_headEmb hk X1 X2) t) s
  have hXtail : ∀ t (s : Fin (r - k)), mergeCols hk X1 X2 t (tailEmb hk s) = X2 t s := fun t s ↦
    congrFun (congrFun (mergeCols_submatrix_tailEmb hk X1 X2) t) s
  cases a' <;> cases b' <;>
    simp only [splitEquiv_symm_inl, splitEquiv_symm_inr, Matrix.transpose_apply, hQhead, hQtail,
      hXhead, hXtail, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]

private lemma mergeCols_isUnitaryCols {m r k : ℕ} (hk : k ≤ r)
    {Q1 : Matrix (Fin m) (Fin k) ℝ} {Q2 : Matrix (Fin m) (Fin (r - k)) ℝ}
    (hQ1 : Q1.IsUnitaryCols) (hQ2 : Q2.IsUnitaryCols) (hQ12 : Q1ᵀ * Q2 = 0) :
    (mergeCols hk Q1 Q2).IsUnitaryCols := by
  have h1 : Q1ᵀ * Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ1
  have h2 : Q2ᵀ * Q2 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ2
  have h21 : Q2ᵀ * Q1 = 0 := by
    rw [← Matrix.transpose_transpose Q1, ← Matrix.transpose_mul, hQ12, Matrix.transpose_zero]
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
    mergeCols_transpose_mul_mergeCols, h1, h2, hQ12, h21]
  ext a b
  rcases (splitEquiv hk).symm.surjective a with ⟨a', rfl⟩
  rcases (splitEquiv hk).symm.surjective b with ⟨b', rfl⟩
  rw [packBlocks_def, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases a' with
  | inl a1 =>
    cases b' with
    | inl b1 => simp [Matrix.one_apply, Fin.ext_iff]
    | inr b2 =>
      have hne : (splitEquiv hk).symm (Sum.inl a1) ≠ (splitEquiv hk).symm (Sum.inr b2) :=
        fun h ↦ by cases ((splitEquiv hk).symm.injective h)
      rw [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne hne]
      rfl
  | inr a2 =>
    cases b' with
    | inl b1 =>
      have hne : (splitEquiv hk).symm (Sum.inr a2) ≠ (splitEquiv hk).symm (Sum.inl b1) :=
        fun h ↦ by cases ((splitEquiv hk).symm.injective h)
      rw [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne hne]
      rfl
    | inr b2 => simp [Matrix.one_apply, Fin.ext_iff]

/-- Partial Cholesky and full QR block identity (`eq:PartialCholesky`): setting
`Q = [Q₁ | Q₂]` and `R = [R₁₁ R₁₂; 0 R₂₂]`, we have `Qᵀ Q = I`, `A P = Q R`,
`Pᵀ (Aᵀ A) P = Rᵀ R`, `σ_j(R) = σ_j(A)`, `σ_j(A - F.approx) = σ_j(R₂₂)`, and
`‖A - F.approx‖₂ = ‖R₂₂‖₂`. -/
theorem PartialQR.partialCholesky_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) :
    let Q := mergeCols F.hk_min F.Q1 F.Q2
    let R := packBlocks F.hk_min F.hk_n F.R11 F.R12 0 F.R22
    Q.IsUnitaryCols ∧
      A * F.colPerm.permMatrix ℝ = Q * R ∧
      (F.colPerm.permMatrix ℝ)ᵀ * (Aᵀ * A) * F.colPerm.permMatrix ℝ = Rᵀ * R ∧
      (∀ j : ℕ, Matrix.matrixSingularValue R j = Matrix.matrixSingularValue A j) ∧
      (∀ j : ℕ, Matrix.matrixSingularValue (A - F.approx) j =
        Matrix.matrixSingularValue F.R22 j) ∧
      l2OpNorm (A - F.approx) = l2OpNorm F.R22 := by
  intro Q R
  have hQ : Q.IsUnitaryCols := mergeCols_isUnitaryCols F.hk_min F.hQ1 F.hQ2 F.hQ12
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hQR : A * F.colPerm.permMatrix ℝ = Q * R := by
    dsimp only [Q, R]
    rw [F.factor_eq, mergeCols_mul_packBlocks, Matrix.mul_zero, add_zero]
  have hChol : (F.colPerm.permMatrix ℝ)ᵀ * (Aᵀ * A) * F.colPerm.permMatrix ℝ = Rᵀ * R := by
    calc (F.colPerm.permMatrix ℝ)ᵀ * (Aᵀ * A) * F.colPerm.permMatrix ℝ
        = (A * F.colPerm.permMatrix ℝ)ᵀ * (A * F.colPerm.permMatrix ℝ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Q * R)ᵀ * (Q * R) := by rw [hQR]
      _ = Rᵀ * (Qᵀ * Q) * R := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQ_orth, Matrix.mul_one]
  have hR_sv : ∀ j : ℕ, Matrix.matrixSingularValue R j = Matrix.matrixSingularValue A j := by
    intro j
    rw [← Matrix.matrixSingularValue_mul_orthogonal A (permMatrix_mem_orthogonalGroup F.colPerm),
      hQR, matrixSingularValue_isUnitaryCols_mul hQ]
  have hres_sv : ∀ j : ℕ,
      Matrix.matrixSingularValue (A - F.approx) j = Matrix.matrixSingularValue F.R22 j := by
    intro j
    have h1 : Matrix.matrixSingularValue (A - F.approx) j =
        Matrix.matrixSingularValue ((A - F.approx) * F.colPerm.permMatrix ℝ) j :=
      (Matrix.matrixSingularValue_mul_orthogonal (A - F.approx)
        (permMatrix_mem_orthogonalGroup F.colPerm) j).symm
    rw [h1, F.sub_approx_mul_perm]
    refine matrixSingularValue_eq_of_gram_packBlocks F.hk_n _ F.R22 ?_ j
    have hQ2_orth : F.Q2ᵀ * F.Q2 = 1 := by
      simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
        using F.hQ2
    have hQR2 : (F.Q2 * F.R22)ᵀ * (F.Q2 * F.R22) = F.R22ᵀ * F.R22 := by
      calc (F.Q2 * F.R22)ᵀ * (F.Q2 * F.R22)
          = F.R22ᵀ * (F.Q2ᵀ * F.Q2) * F.R22 := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = F.R22ᵀ * F.R22 := by rw [hQ2_orth, Matrix.mul_one]
    rw [mergeCols_transpose_mul_mergeCols, hQR2]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero]
  have hres_op : l2OpNorm (A - F.approx) = l2OpNorm F.R22 := by
    rw [l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_eq_matrixSingularValue_zero, hres_sv 0]
  exact ⟨hQ, hQR, hChol, hR_sv, hres_sv, hres_op⟩

private lemma orderEmbOfFin_univ {m : ℕ} (h : (Finset.univ : Finset (Fin m)).card = m) :
    ((Finset.univ : Finset (Fin m)).orderEmbOfFin h : Fin m → Fin m) = id := by
  let f : Fin m → Fin m := (Finset.univ : Finset (Fin m)).orderEmbOfFin h
  have hf : StrictMono f := ((Finset.univ : Finset (Fin m)).orderEmbOfFin h).strictMono
  have hlo : ∀ a (ha : a < m), a ≤ (f ⟨a, ha⟩).1 := fun a ↦ by
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha
      have hlt : f ⟨a, by omega⟩ < f ⟨a + 1, ha⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self a))
      have ih1 := ih (by omega)
      have : (f ⟨a, by omega⟩).1 < (f ⟨a + 1, ha⟩).1 := hlt
      omega
  have hhi : ∀ d a (ha : a < m), m - 1 - a = d → (f ⟨a, ha⟩).1 ≤ a := fun d ↦ by
    induction d with
    | zero =>
      intro a ha _
      have hlt : (f ⟨a, ha⟩).1 < m := (f ⟨a, ha⟩).2
      omega
    | succ d ih =>
      intro a ha _
      have hslt : a + 1 < m := by omega
      have hlt : f ⟨a, ha⟩ < f ⟨a + 1, hslt⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self a))
      have ih1 := ih (a + 1) hslt (by omega)
      have : (f ⟨a, ha⟩).1 < (f ⟨a + 1, hslt⟩).1 := hlt
      omega
  ext i
  exact le_antisymm (hhi (m - 1 - i.1) i.1 i.2 rfl) (hlo i.1 i.2)

/-- Row-full `submatrixOf` simplifies to `A.submatrix id (colEmb)`. -/
theorem submatrixOf_univ_rows {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n m q) (hu : u.1.1 = Finset.univ) :
    submatrixOf A u = A.submatrix id (u.2.1.orderEmbOfFin u.2.2) := by
  ext a b
  simp only [submatrixOf_def, Matrix.submatrix_apply, id_eq]
  have h1 : (u.1.1.orderEmbOfFin u.1.2) a = a := by
    have : ∀ (S : Finset (Fin m)) (hS : S.card = m), S = Finset.univ →
        S.orderEmbOfFin hS a = a := by
      rintro S hS rfl
      exact congrFun (orderEmbOfFin_univ hS) a
    exact this u.1.1 u.1.2 hu
  rw [h1]

/-- Gram transfer of near-local maximum volume (`§4`): if an `m × k` column submatrix `B = A[:, J]`
(`k ≤ m, n`) is `γ`-near-local maximum volume in `A`, then `Bᵀ B` is `γ²`-near-local maximum
volume in `Aᵀ A`. -/
theorem isNearLocalMaxVol_gram_of_cols {m n k : ℕ} (hk_m : k ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Fin k ↪ Fin n) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m)) J) γ) :
    IsNearLocalMaxVolSubmatrix (Aᵀ * A) (nodeOfEmb J J) (γ ^ 2) := by
  let u_col : SubmatrixNode m n m k := nodeOfEmb (Function.Embedding.refl (Fin m)) J
  let u_gram : SubmatrixNode n n k k := nodeOfEmb J J
  have hu_row : u_col.1.1 = Finset.univ := by ext x; simp [u_col, nodeOfEmb_fst_val]
  have hsub_col : submatrixOf A u_col = A.submatrix id (u_col.2.1.orderEmbOfFin u_col.2.2) :=
    submatrixOf_univ_rows A u_col hu_row
  have hsub_gram : submatrixOf (Aᵀ * A) u_gram = (submatrixOf A u_col)ᵀ * submatrixOf A u_col := by
    rw [hsub_col]
    ext a b
    simp only [submatrixOf_def, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      id_eq]
    rfl
  have hvol_gram : Matrix.matrixVolume (submatrixOf (Aᵀ * A) u_gram) =
      Matrix.matrixVolume (submatrixOf A u_col) ^ 2 := by
    rw [hsub_gram, Matrix.matrixVolume_transpose_mul_self hk_m]
  have hpos : 0 < Matrix.matrixVolume (submatrixOf (Aᵀ * A) u_gram) := by
    rw [hvol_gram]; exact pow_pos hmaxvol.1 2
  refine ⟨hpos, fun v hv1 hv2 ↦ ?_⟩
  let X : Matrix (Fin m) (Fin k) ℝ := A.submatrix id (v.1.1.orderEmbOfFin v.1.2)
  let Y : Matrix (Fin m) (Fin k) ℝ := A.submatrix id (v.2.1.orderEmbOfFin v.2.2)
  have hv_gram : submatrixOf (Aᵀ * A) v = Xᵀ * Y := by
    ext a b
    simp only [submatrixOf_def, X, Y, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, id_eq]
  let v₁ : SubmatrixNode m n m k := (u_col.1, v.1)
  let v₂ : SubmatrixNode m n m k := (u_col.1, v.2)
  have hX_eq : X = submatrixOf A v₁ := (submatrixOf_univ_rows A v₁ hu_row).symm
  have hY_eq : Y = submatrixOf A v₂ := (submatrixOf_univ_rows A v₂ hu_row).symm
  have hX_le : Matrix.matrixVolume X ≤ γ * Matrix.matrixVolume (submatrixOf A u_col) := by
    rw [hX_eq]
    exact hmaxvol.2 v₁ (by simp [v₁, u_col]) hv1
  have hY_le : Matrix.matrixVolume Y ≤ γ * Matrix.matrixVolume (submatrixOf A u_col) := by
    rw [hY_eq]
    exact hmaxvol.2 v₂ (by simp [v₂, u_col]) hv2
  rw [hv_gram, hvol_gram]
  calc Matrix.matrixVolume (Xᵀ * Y)
      ≤ Matrix.matrixVolume X * Matrix.matrixVolume Y :=
        Matrix.matrixVolume_transpose_mul_le hk_m X Y
    _ ≤ (γ * Matrix.matrixVolume (submatrixOf A u_col)) *
          (γ * Matrix.matrixVolume (submatrixOf A u_col)) :=
        mul_le_mul hX_le hY_le (Matrix.matrixVolume_nonneg _)
          (mul_nonneg (by linarith [hmaxvol.one_le]) (Matrix.matrixVolume_nonneg _))
    _ = γ ^ 2 * Matrix.matrixVolume (submatrixOf A u_col) ^ 2 := by ring

/-- Gram transfer of local maximum volume (`γ = 1`, `§4`). -/
theorem isLocalMaxVol_gram_of_cols {m n k : ℕ} (hk_m : k ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Fin k ↪ Fin n)
    (hmaxvol : IsLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m)) J)) :
    IsLocalMaxVolSubmatrix (Aᵀ * A) (nodeOfEmb J J) := by
  rw [isLocalMaxVolSubmatrix_def]
  simpa only [one_pow] using isNearLocalMaxVol_gram_of_cols hk_m A J hmaxvol

end PartialCholeskyAndGram

/-! ### 2. Single-Column Swap Volume Ratio Formula (`eq:UpdateQR`) and Sufficiency -/

section QRSwapAndSufficiency

/-- **Column-swap volume ratio formula for QR (`eq:UpdateQR`)**: replacing column `i` of
`F.selectedCols` by column `k + j` of `A * P` scales `vol(F.selectedCols)` by
`√(((R₁₁⁻¹ R₁₂)_{ij})² + ((R₁₁ᵀ R₁₁)⁻¹)_{ii} (R₂₂ᵀ R₂₂)_{jj})`. -/
theorem vol_swap_col_ratio_qr_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) (i : Fin k) (j : Fin (n - k)) :
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) i (tailEmb F.hk_n j)
    let Bhat : Matrix (Fin m) (Fin k) ℝ := (A * F.colPerm.permMatrix ℝ).submatrix id colMap
    Matrix.matrixVolume Bhat / Matrix.matrixVolume F.selectedCols =
      Real.sqrt ((F.R11⁻¹ * F.R12) i j ^ 2 +
        (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j) := by
  intro colMap Bhat
  let R11hat : Matrix (Fin k) (Fin k) ℝ := F.R11.updateCol i (fun r ↦ F.R12 r j)
  let Z : Matrix (Fin (min m n - k)) (Fin k) ℝ :=
    Matrix.of fun r c ↦ if c = i then F.R22 r j else 0
  have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hQ2 : F.Q2ᵀ * F.Q2 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ2
  have hQ21 : F.Q2ᵀ * F.Q1 = 0 := by
    rw [← Matrix.transpose_transpose F.Q1, ← Matrix.transpose_mul, F.hQ12, Matrix.transpose_zero]
  have hBhat_eq : Bhat = F.Q1 * R11hat + F.Q2 * Z := by
    ext a c
    dsimp only [Bhat]
    rw [Matrix.submatrix_apply, id_eq, F.factor_eq, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    by_cases hc : c = i
    · subst hc
      simp only [colMap, Function.update_self]
      have htail := congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n
        (F.Q1 * F.R11) (F.Q1 * F.R12 + F.Q2 * F.R22)) a) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.mul_apply] at htail
      rw [htail]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [R11hat]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Z]
    · simp only [colMap, Function.update_of_ne hc]
      have hhead := congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n
        (F.Q1 * F.R11) (F.Q1 * F.R12 + F.Q2 * F.R22)) a) c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply] at hhead
      rw [hhead]
      have hZ0 : ∑ r : Fin (min m n - k), F.Q2 a r * Z r c = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [Z, hc]
      rw [hZ0, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [R11hat, hc]
  have hZgram : Zᵀ * Z = (F.R22ᵀ * F.R22) j j • Matrix.single i i (1 : ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb
      simp [Z, Matrix.mul_apply]
    · subst ha; simp [Z, hb, Ne.symm hb]
    · subst hb; simp [Z, ha, Ne.symm ha]
    · simp [Z, ha, Ne.symm ha, hb]
  have hGram_hat : Bhatᵀ * Bhat =
      R11hatᵀ * R11hat + (F.R22ᵀ * F.R22) j j • Matrix.single i i (1 : ℝ) := by
    rw [hBhat_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h11 : (F.Q1 * R11hat)ᵀ * (F.Q1 * R11hat) = R11hatᵀ * R11hat := by
      calc (F.Q1 * R11hat)ᵀ * (F.Q1 * R11hat)
          = R11hatᵀ * (F.Q1ᵀ * F.Q1) * R11hat := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R11hatᵀ * R11hat := by rw [hQ1, Matrix.mul_one]
    have h12 : (F.Q1 * R11hat)ᵀ * (F.Q2 * Z) = 0 := by
      calc (F.Q1 * R11hat)ᵀ * (F.Q2 * Z)
          = R11hatᵀ * (F.Q1ᵀ * F.Q2) * Z := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [F.hQ12, Matrix.mul_zero, Matrix.zero_mul]
    have h21 : (F.Q2 * Z)ᵀ * (F.Q1 * R11hat) = 0 := by
      calc (F.Q2 * Z)ᵀ * (F.Q1 * R11hat)
          = Zᵀ * (F.Q2ᵀ * F.Q1) * R11hat := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hQ21, Matrix.mul_zero, Matrix.zero_mul]
    have h22 : (F.Q2 * Z)ᵀ * (F.Q2 * Z) = Zᵀ * Z := by
      calc (F.Q2 * Z)ᵀ * (F.Q2 * Z)
          = Zᵀ * (F.Q2ᵀ * F.Q2) * Z := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Zᵀ * Z := by rw [hQ2, Matrix.mul_one]
    rw [h11, h12, h21, h22, add_zero, zero_add, hZgram]
  have hdet_R11hat : R11hat.det = F.R11.det * (F.R11⁻¹ * F.R12) i j := by
    let Rtop := mergeCols F.hk_n F.R11 F.R12
    have hRtop1 : Rtop.submatrix id (headEmb F.hk_n) = F.R11 :=
      mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12
    have hRtop2 : Rtop.submatrix id colMap = R11hat := by
      ext a c
      rw [Matrix.submatrix_apply, id_eq]
      by_cases hc : c = i
      · subst hc
        simp only [colMap, Function.update_self, R11hat, Matrix.updateCol_self]
        exact congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) a) j
      · simp only [colMap, Function.update_of_ne hc, R11hat, Matrix.updateCol_ne hc]
        exact congrFun (congrFun (mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12) a) c
    have hcram := Matrix.det_mul_inv_mul_submatrix_apply (A := Rtop)
      (S := id) (T := headEmb F.hk_n) (by simpa [hRtop1] using F.hR11_det) i (tailEmb F.hk_n j)
    have h12 : ((Rtop.submatrix id (headEmb F.hk_n))⁻¹ * Rtop.submatrix id id) i
        (tailEmb F.hk_n j) = (F.R11⁻¹ * F.R12) i j := by
      rw [hRtop1, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (F.R11⁻¹ i r * ·) ?_
      exact congrFun (congrFun (mergeCols_submatrix_tailEmb F.hk_n F.R11 F.R12) r) j
    rw [h12, hRtop1, hRtop2] at hcram
    exact hcram.symm
  let G : Matrix (Fin k) (Fin k) ℝ := F.R11ᵀ * F.R11
  have hG_det : G.det = F.R11.det ^ 2 := by
    dsimp only [G]; rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hG_unit : IsUnit G.det := by
    rw [hG_det]; exact F.hR11_det.pow 2
  have hupd_row : (R11hatᵀ * R11hat + (F.R22ᵀ * F.R22) j j • Matrix.single i i (1 : ℝ)) =
      (R11hatᵀ * R11hat).updateRow i
        ((R11hatᵀ * R11hat) i + (F.R22ᵀ * F.R22) j j • Pi.single i 1) := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        Ne.symm ha, Matrix.updateRow_ne ha]
      simp
  have hagree : ∀ a b : Fin k, a ≠ i → b ≠ i →
      (R11hatᵀ * R11hat) a b = G a b := by
    intro a b ha hb
    dsimp only [G]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [R11hat, ha, hb]
  have hdet_upd : ((R11hatᵀ * R11hat).updateRow i (Pi.single i 1)).det = G.det * G⁻¹ i i := by
    rw [det_updateRow_single_eq_updateCol_single G (R11hatᵀ * R11hat) i i hagree]
    have hcram := congrFun (G.det_smul_inv_mulVec_eq_cramer (Pi.single i 1) hG_unit) i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcram
    have hmv : (G⁻¹ *ᵥ Pi.single i 1) i = G⁻¹ i i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmv] at hcram
    exact hcram.symm
  have hdet_hat : (Bhatᵀ * Bhat).det =
      F.R11.det ^ 2 * ((F.R11⁻¹ * F.R12) i j ^ 2 + G⁻¹ i i * (F.R22ᵀ * F.R22) j j) := by
    rw [hGram_hat, hupd_row, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, Matrix.det_mul, Matrix.det_transpose, ← sq, hdet_R11hat, mul_pow,
      hdet_upd, hG_det]
    ring
  have hvol_hat_sq : Matrix.matrixVolume Bhat ^ 2 =
      F.R11.det ^ 2 * ((F.R11⁻¹ * F.R12) i j ^ 2 + G⁻¹ i i * (F.R22ᵀ * F.R22) j j) := by
    rw [Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m Bhat, hdet_hat]
  have hvol_B : Matrix.matrixVolume F.selectedCols = |F.R11.det| := by
    rw [F.selectedCols_eq]
    have hsq : Matrix.matrixVolume (F.Q1 * F.R11) ^ 2 = F.R11.det ^ 2 := by
      rw [Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m]
      have hgr : (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11) = F.R11ᵀ * F.R11 := by
        calc (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11)
            = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * F.R11 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F.R11ᵀ * F.R11 := by rw [hQ1, Matrix.mul_one]
      rw [hgr, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← Real.sqrt_sq (Matrix.matrixVolume_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  have hvol_B_pos : 0 < Matrix.matrixVolume F.selectedCols := by
    rw [hvol_B]; exact abs_pos.mpr F.hR11_det.ne_zero
  have hR11_sq_pos : 0 < F.R11.det ^ 2 := sq_pos_of_ne_zero F.hR11_det.ne_zero
  have hdiv_sq : (Matrix.matrixVolume Bhat / Matrix.matrixVolume F.selectedCols) ^ 2 =
      (F.R11⁻¹ * F.R12) i j ^ 2 + G⁻¹ i i * (F.R22ᵀ * F.R22) j j := by
    rw [div_pow, hvol_hat_sq, hvol_B, sq_abs, mul_div_cancel_left₀ _ hR11_sq_pos.ne']
  rw [← Real.sqrt_sq (div_nonneg (Matrix.matrixVolume_nonneg _) hvol_B_pos.le), hdiv_sq]

private lemma inv_gram_diag_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (_hM : IsUnit M.det) (i : Fin k) :
    0 ≤ (Mᵀ * M)⁻¹ i i ∧
      (Mᵀ * M)⁻¹ i i = ∑ r : Fin k, (M⁻¹ i r) ^ 2 := by
  have hinv : (Mᵀ * M)⁻¹ = M⁻¹ * (M⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hdiag : (Mᵀ * M)⁻¹ i i = ∑ r : Fin k, (M⁻¹ i r) ^ 2 := by
    rw [hinv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, sq]
  exact ⟨hdiag ▸ Finset.sum_nonneg fun r _ ↦ sq_nonneg _, hdiag⟩

private lemma gram_diag_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (j : Fin q) :
    0 ≤ (Mᵀ * M) j j ∧ (Mᵀ * M) j j = ∑ r : Fin p, (M r j) ^ 2 := by
  have hdiag : (Mᵀ * M) j j = ∑ r : Fin p, (M r j) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, sq]
  exact ⟨hdiag ▸ Finset.sum_nonneg fun r _ ↦ sq_nonneg _, hdiag⟩

private lemma matrixVolume_submatrix_col_perm_eq {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : Fin k ↪ Fin n) :
    Matrix.matrixVolume (submatrixOf A (nodeOfEmb (Function.Embedding.refl (Fin m)) f)) =
      Matrix.matrixVolume (A.submatrix id f) := by
  rw [matrixVolume_submatrixOf_nodeOfEmb]
  rfl

private lemma swap_col_ratio_le_of_nearLocalMaxVol {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ)
    (i : Fin k) (j : Fin (n - k)) :
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) i (tailEmb F.hk_n j)
    let Bhat : Matrix (Fin m) (Fin k) ℝ := (A * F.colPerm.permMatrix ℝ).submatrix id colMap
    Matrix.matrixVolume Bhat / Matrix.matrixVolume F.selectedCols ≤ γ := by
  intro colMap Bhat
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 : SubmatrixNode m n m k := nodeOfEmb (Function.Embedding.refl (Fin m)) J0
  have hcol_inj : Function.Injective colMap := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · simp only [ha, Function.update_self, Function.update_of_ne hb, colMap] at hab
      have hv := congrArg Fin.val hab
      simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
    · simp only [hb, Function.update_self, Function.update_of_ne ha, colMap] at hab
      have hv := congrArg Fin.val hab
      simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
    · simp only [colMap, Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact (headEmb F.hk_n).injective hab
  let cEmb : Fin k ↪ Fin n := ⟨fun b ↦ F.colPerm.symm (colMap b),
    F.colPerm.symm.injective.comp hcol_inj⟩
  have hBhat_eq : A.submatrix id cEmb = Bhat := by
    ext a b
    change A a (F.colPerm.symm (colMap b)) = (A * F.colPerm.permMatrix ℝ) a (colMap b)
    have hmul : (A * F.colPerm.permMatrix ℝ) a (colMap b) =
        ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a (colMap b) := by
      rw [Matrix.permMatrix_one, Matrix.one_mul]
    rw [hmul, permMatrix_mul_mul_permMatrix_apply]
    rfl
  have hB_eq : A.submatrix id J0 = F.selectedCols := by
    ext a b
    change A a (F.colPerm.symm (headEmb F.hk_n b)) =
      (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b)
    have hmul : (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b) =
        ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a
          (headEmb F.hk_n b) := by
      rw [Matrix.permMatrix_one, Matrix.one_mul]
    rw [hmul, permMatrix_mul_mul_permMatrix_apply]
    rfl
  have hccard : (Finset.univ.image cEmb \ u0.2.1).card ≤ 1 := by
    refine (Finset.card_le_card (t := {F.colPerm.symm (tailEmb F.hk_n j)}) fun z hz ↦ ?_).trans
      (by simp)
    rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_image.mp hz1 with ⟨b, _, rfl⟩
    by_cases hb : b = i
    · subst hb; simp [cEmb, colMap]
    · exfalso; apply hz2
      simp only [cEmb, colMap, Function.update_of_ne hb, u0, nodeOfEmb_snd_val, Finset.mem_image,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨b, rfl⟩
  have hle := hmaxvol.2 (nodeOfEmb (Function.Embedding.refl (Fin m)) cEmb)
    (by simp [nodeOfEmb_fst_val]) hccard
  rw [matrixVolume_submatrix_col_perm_eq A cEmb, hBhat_eq,
    matrixVolume_submatrix_col_perm_eq A J0, hB_eq] at hle
  have hvol_pos : 0 < Matrix.matrixVolume F.selectedCols := by
    have := hmaxvol.1
    rwa [matrixVolume_submatrix_col_perm_eq A J0, hB_eq] at this
  exact (div_le_iff₀ hvol_pos).mpr hle

/-- **Interpolative and Frobenius product bounds (`§4`, `§5.2`)** for a `γ`-near-local maximum
volume partial QR factorization:
`InterpolativeBoundsQR F γ` (`‖R₁₁⁻¹ R₁₂‖_max ≤ γ`) and
`‖R₂₂‖₂ * ‖R₁₁⁻¹‖₂ ≤ γ √(k(n - k))`. -/
theorem interpolativeBoundsQR_of_isNearLocalMaxVol {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialQR A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    InterpolativeBoundsQR F γ ∧
      l2OpNorm F.R22 * l2OpNorm F.R11⁻¹ ≤ γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hγ0 : 0 ≤ γ := by linarith
  have hbound : ∀ (i : Fin k) (j : Fin (n - k)),
      (F.R11⁻¹ * F.R12) i j ^ 2 + (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j ≤ γ ^ 2 := by
    intro i j
    have hr := swap_col_ratio_le_of_nearLocalMaxVol F hmaxvol i j
    dsimp only at hr
    rw [vol_swap_col_ratio_qr_eq F i j] at hr
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rw [Real.sq_sqrt] at h1
    · exact h1
    · exact add_nonneg (sq_nonneg _)
        (mul_nonneg (inv_gram_diag_nonneg F.R11 F.hR11_det i).1 (gram_diag_nonneg F.R22 j).1)
  have hinterp : InterpolativeBoundsQR F γ := by
    rw [interpolativeBoundsQR_def, Matrix.entryMaxNorm_le_iff]
    refine ⟨hγ0, fun i j ↦ ?_⟩
    have hprod_nn : 0 ≤ (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j :=
      mul_nonneg (inv_gram_diag_nonneg F.R11 F.hR11_det i).1 (gram_diag_nonneg F.R22 j).1
    have hsq : (F.R11⁻¹ * F.R12) i j ^ 2 ≤ γ ^ 2 := by linarith [hbound i j]
    rw [← sq_abs] at hsq
    exact (sq_le_sq₀ (abs_nonneg _) hγ0).mp hsq
  have hfrob : l2OpNorm F.R22 * l2OpNorm F.R11⁻¹ ≤
      γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    have hprod_le : ∀ (i : Fin k) (j : Fin (n - k)),
        (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j ≤ γ ^ 2 := fun i j ↦ by
      linarith [hbound i j, sq_nonneg ((F.R11⁻¹ * F.R12) i j)]
    have hfrob_sq : frobNorm F.R11⁻¹ ^ 2 * frobNorm F.R22 ^ 2 ≤
        (k : ℝ) * ((n - k : ℕ) : ℝ) * γ ^ 2 := by
      have h1 : frobNorm F.R11⁻¹ ^ 2 = ∑ i : Fin k, (F.R11ᵀ * F.R11)⁻¹ i i := by
        rw [frobNorm_sq]
        exact Finset.sum_congr rfl fun i _ ↦ (inv_gram_diag_nonneg F.R11 F.hR11_det i).2.symm
      have h2 : frobNorm F.R22 ^ 2 = ∑ j : Fin (n - k), (F.R22ᵀ * F.R22) j j := by
        rw [frobNorm_sq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (gram_diag_nonneg F.R22 j).2.symm
      rw [h1, h2, Finset.sum_mul_sum]
      calc ∑ i : Fin k, ∑ j : Fin (n - k), (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j
          ≤ ∑ _ : Fin k, ∑ _ : Fin (n - k), γ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hprod_le i j
        _ = (k : ℝ) * ((n - k : ℕ) : ℝ) * γ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hsqrt : frobNorm F.R22 * frobNorm F.R11⁻¹ ≤
        γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
      have hsq : (frobNorm F.R22 * frobNorm F.R11⁻¹) ^ 2 ≤
          (γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        calc frobNorm F.R22 ^ 2 * frobNorm F.R11⁻¹ ^ 2
            = frobNorm F.R11⁻¹ ^ 2 * frobNorm F.R22 ^ 2 := mul_comm _ _
          _ ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) * γ ^ 2 := hfrob_sq
          _ = γ ^ 2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
      exact (sq_le_sq₀ (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (by positivity)).mp hsq
    exact (mul_le_mul (l2OpNorm_le_frobNorm F.R22) (l2OpNorm_le_frobNorm F.R11⁻¹)
      (l2OpNorm_nonneg _) (frobNorm_nonneg _)).trans hsqrt
  exact ⟨hinterp, hfrob⟩

private lemma qr_factor_le (γ : ℝ) (hγ : 1 ≤ γ) (k n : ℕ) (hn : k ≤ n) :
    γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
      Real.sqrt (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
      Real.sqrt (1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0).trans_le hn
    have hnk : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    let t := γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have hsqrt_t : γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) = Real.sqrt t := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ γ), ← Real.sqrt_mul (sq_nonneg γ)]
      congr 1; dsimp [t]; ring
    rw [hsqrt_t]
    have h1 : (Real.sqrt t + Real.sqrt (1 + t)) ^ 2 ≤ 2 + 4 * t := by
      have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_nn
      have hsq_1t : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
      nlinarith [sq_nonneg (Real.sqrt t - Real.sqrt (1 + t)), hsq_t, hsq_1t]
    have h2 : 2 + 4 * t ≤ 1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ) := by
      dsimp [t]
      have hkn : (k : ℝ) * ((n - k : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 := by
        calc (k : ℝ) * ((n - k : ℕ) : ℝ)
            = (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by congr 1; linarith
          _ = (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 := by ring
      have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
      have hk2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hgk1 : 1 ≤ γ ^ 2 * (k : ℝ) ^ 2 := by nlinarith
      have hgk_prod : 0 ≤ γ ^ 2 * (k : ℝ) * (n : ℝ) := by positivity
      calc 2 + 4 * (γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))
          = 2 + 4 * γ ^ 2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
        _ = 2 + 4 * γ ^ 2 * ((k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2) := by rw [hkn]
        _ = 2 + 4 * γ ^ 2 * (k : ℝ) * (n : ℝ) - 4 * (γ ^ 2 * (k : ℝ) ^ 2) := by ring
        _ ≤ 2 + 4 * γ ^ 2 * (k : ℝ) * (n : ℝ) - 1 := by linarith
        _ = 1 + 4 * γ ^ 2 * (k : ℝ) * (n : ℝ) := by ring
        _ ≤ 1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ) := by linarith
    have hsq : (Real.sqrt t + Real.sqrt (1 + t)) ^ 2 ≤
        (Real.sqrt (1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact h1.trans h2
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

/-- **QR with near-local maximum volume pivoting is a rank-revealer (`thm.sufficientQRnear`)**:
any `γ`-near-local maximum volume partial QR factorization satisfies `IsRankRevealerApprox` with
`μ = √(1 + 5γ²kn)` and `InterpolativeBoundsQR F γ`. -/
theorem sufficientQRnear {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    IsRankRevealerApprox A F.approx k (Real.sqrt (1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsQR F γ := by
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨hinterp, hprod⟩ := interpolativeBoundsQR_of_isNearLocalMaxVol F hmaxvol
  let μ := Real.sqrt (1 + 5 * γ ^ 2 * (k : ℝ) * (n : ℝ))
  have hμ : 1 ≤ μ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ 5 * γ ^ 2 * (k : ℝ) * (n : ℝ) by positivity])
  have hμ_pos : 0 < μ := by linarith
  let R := packBlocks F.hk_min F.hk_n F.R11 F.R12 0 F.R22
  have hR_decomp : R =
      mergeRows F.hk_min (1 : Matrix (Fin k) (Fin k) ℝ) 0 * F.R11 *
        mergeCols F.hk_n 1 (F.R11⁻¹ * F.R12) +
        packBlocks F.hk_min F.hk_n 0 0 0 F.R22 := by
    have hL : mergeRows F.hk_min (1 : Matrix (Fin k) (Fin k) ℝ) 0 * F.R11 =
        mergeRows F.hk_min F.R11 0 := by
      ext a b
      rcases (splitEquiv F.hk_min).symm.surjective a with ⟨a', rfl⟩
      rw [Matrix.mul_apply]
      cases a' with
      | inl a1 =>
        rw [splitEquiv_symm_inl]
        have hrow : ∀ s, mergeRows F.hk_min (1 : Matrix (Fin k) (Fin k) ℝ) 0
            (headEmb F.hk_min a1) s = (1 : Matrix (Fin k) (Fin k) ℝ) a1 s := fun s ↦
          congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_min _ _) a1) s
        have hrhs : mergeRows F.hk_min F.R11 0 (headEmb F.hk_min a1) b = F.R11 a1 b :=
          congrFun (congrFun (mergeRows_submatrix_headEmb F.hk_min F.R11 _) a1) b
        simp_rw [hrow]; rw [hrhs, ← Matrix.mul_apply, Matrix.one_mul]
      | inr a2 =>
        rw [splitEquiv_symm_inr]
        have hrow : ∀ s, mergeRows F.hk_min (1 : Matrix (Fin k) (Fin k) ℝ) 0
            (tailEmb F.hk_min a2) s = 0 := fun s ↦
          congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_min _ _) a2) s
        have hrhs : mergeRows F.hk_min F.R11 0 (tailEmb F.hk_min a2) b = 0 :=
          congrFun (congrFun (mergeRows_submatrix_tailEmb F.hk_min F.R11 _) a2) b
        simp_rw [hrow, hrhs, zero_mul, Finset.sum_const_zero]
    rw [hL, mergeRows_mul_mergeCols, Matrix.mul_one, ← Matrix.mul_assoc F.R11,
      Matrix.mul_nonsing_inv F.R11 F.hR11_det, Matrix.one_mul, Matrix.zero_mul,
      Matrix.zero_mul]
    ext a b
    rcases (splitEquiv F.hk_min).symm.surjective a with ⟨a', rfl⟩
    rcases (splitEquiv F.hk_n).symm.surjective b with ⟨b', rfl⟩
    simp only [R, Matrix.add_apply, packBlocks_def, Matrix.submatrix_apply,
      Equiv.apply_symm_apply]
    cases a' <;> cases b' <;> simp
  let C := F.R11⁻¹ * F.R12
  let M_C := Real.sqrt (γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))
  let M_gap := γ * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))
  have hC : l2OpNorm C ≤ M_C := by
    have hC0 : l2OpNorm C ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
      simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
    refine hC0.trans ?_
    refine (mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_comm, ← Real.sqrt_sq hγ0, ← Real.sqrt_mul (sq_nonneg γ)]
    congr 1; ring
  have hB : l2OpNorm (0 : Matrix (Fin (min m n - k)) (Fin k) ℝ) ≤ 0 := by simp
  have hMC_sq : M_C ^ 2 = γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hfac := qr_factor_le γ hγ k n F.hk_n
  obtain ⟨_, _, _, hR_sv, hres_sv, _⟩ := F.partialCholesky_eq
  refine ⟨⟨hμ, F.rank_approx_le, ?_, ?_⟩, hinterp⟩
  · intro j hj
    have hup_R := leading_sv_upper_of_blockSchur F.hk_min F.hk_n R F.R11 F.hR11_det 0 C F.R22
      hR_decomp hprod hB hC hj
    rw [zero_pow two_ne_zero, add_zero, one_mul, hMC_sq, hR_sv j] at hup_R
    have hR11_le_A : Matrix.matrixSingularValue F.R11 j ≤ Matrix.matrixSingularValue A j := by
      rw [← hR_sv j]
      have hR11_sub : R.submatrix (headEmb F.hk_min) (headEmb F.hk_n) = F.R11 :=
        packBlocks_submatrix_head_head F.hk_min F.hk_n F.R11 F.R12 0 F.R22
      conv_lhs => rw [← hR11_sub]
      exact Matrix.matrixSingularValue_submatrix_le R (headEmb F.hk_min).injective
        (headEmb F.hk_n).injective j
    have hR11_le_approx :
        Matrix.matrixSingularValue F.R11 j ≤ Matrix.matrixSingularValue F.approx j := by
      rw [← Matrix.matrixSingularValue_mul_orthogonal F.approx
        (permMatrix_mem_orthogonalGroup F.colPerm), F.approx_mul_perm,
        matrixSingularValue_isUnitaryCols_mul F.hQ1]
      have hsub : (mergeCols F.hk_n F.R11 F.R12).submatrix id (headEmb F.hk_n) = F.R11 :=
        mergeCols_submatrix_headEmb F.hk_n F.R11 F.R12
      conv_lhs => rw [← hsub]
      exact Matrix.matrixSingularValue_submatrix_le _ Function.injective_id
        (headEmb F.hk_n).injective j
    have hlow : (1 / μ) * Matrix.matrixSingularValue A j ≤
        Matrix.matrixSingularValue F.approx j := by
      rw [one_div_mul_eq_div, div_le_iff₀ hμ_pos, mul_comm _ μ]
      have hstep : Matrix.matrixSingularValue A j ≤ μ * Matrix.matrixSingularValue F.R11 j :=
        hup_R.trans (mul_le_mul_of_nonneg_right hfac (Matrix.matrixSingularValue_nonneg _ _))
      exact hstep.trans (mul_le_mul_of_nonneg_left hR11_le_approx hμ_pos.le)
    have hup : Matrix.matrixSingularValue F.approx j ≤ μ * Matrix.matrixSingularValue A j := by
      have hperm : Matrix.matrixSingularValue F.approx j =
          Matrix.matrixSingularValue (F.R11 * mergeCols F.hk_n 1 C) j := by
        have hpc : F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ = 1 := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
        have hfact : F.approx * F.colPerm.permMatrix ℝ =
            F.Q1 * (F.R11 * mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) := by
          rw [F.approx_eq_interpolative]
          calc ((F.Q1 * F.R11) * mergeCols F.hk_n 1 C * F.colPerm⁻¹.permMatrix ℝ) *
                F.colPerm.permMatrix ℝ
              = (F.Q1 * F.R11) * mergeCols F.hk_n 1 C *
                  (F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ) := by
                simp only [Matrix.mul_assoc]
            _ = (F.Q1 * F.R11) * mergeCols F.hk_n 1 C := by rw [hpc, Matrix.mul_one]
            _ = F.Q1 * (F.R11 * mergeCols F.hk_n 1 C) := Matrix.mul_assoc _ _ _
        rw [← Matrix.matrixSingularValue_mul_orthogonal F.approx
          (permMatrix_mem_orthogonalGroup F.colPerm), hfact,
          matrixSingularValue_isUnitaryCols_mul F.hQ1]
      have hRC : l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) ≤
          Real.sqrt (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
        refine (l2OpNorm_mergeCols_one_le F.hk_n C).trans (Real.sqrt_le_sqrt ?_)
        have hC2 := (sq_le_sq₀ (l2OpNorm_nonneg C) (Real.sqrt_nonneg _)).mpr hC
        rw [Real.sq_sqrt (by positivity)] at hC2
        linarith
      have hsqrt_le_μ : Real.sqrt (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) ≤ μ :=
        (le_add_of_nonneg_left (by positivity : 0 ≤ M_gap)).trans hfac
      have hmul := Matrix.matrixSingularValue_mul_le_l2OpNorm_right F.R11
        (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) j
      change _ ≤ _ * l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) at hmul
      rw [hperm]
      exact (hmul.trans (mul_le_mul hR11_le_A (hRC.trans hsqrt_le_μ) (l2OpNorm_nonneg _)
        (Matrix.matrixSingularValue_nonneg _ _))).trans_eq (mul_comm _ μ)
    exact ⟨hlow, hup⟩
  · intro j hj
    refine ⟨trailing_sv_lower_bound_of_rank_le A F.approx F.rank_approx_le hμ j, ?_⟩
    rw [hres_sv j]
    have hjR : j < min (min m n) n - k := by
      simpa only [min_eq_left (min_le_right m n)] using hj
    have hup := trailing_sv_upper_of_blockSchur F.hk_min F.hk_n R F.R11 F.hR11_det 0 C F.R22
      hR_decomp hprod hB hC hjR
    rw [zero_pow two_ne_zero, add_zero, one_mul, hMC_sq, hR_sv (k + j)] at hup
    exact hup.trans (mul_le_mul_of_nonneg_right hfac (Matrix.matrixSingularValue_nonneg _ _))

/-- **QR with local maximum volume pivoting is a rank-revealer (`thm.sufficientQR`)**:
any local maximum volume partial QR factorization (`γ = 1`) satisfies `IsRankRevealerApprox`
with `μ = √(1 + 5kn)` and `InterpolativeBoundsQR F 1`. -/
theorem sufficientQR {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (hmaxvol : IsLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))) :
    IsRankRevealerApprox A F.approx k (Real.sqrt (1 + 5 * (k : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsQR F 1 := by
  have h := sufficientQRnear F hmaxvol
  simpa only [one_pow, mul_one] using h

end QRSwapAndSufficiency

end Papers.arxiv_2405_04330
