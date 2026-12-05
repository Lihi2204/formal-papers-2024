module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_19707.EigenprojectionSpin

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Sharp Stiffness Positivity and Invertibility via Eigenprojections

Quadratic form decompositions in eigenprojection and principal-axes frames, sharp positivity and
invertibility iff criteria in terms of `z_{ij}` and `\overline{g}(\mathcal{Z})` (Section 3.3,
`\eqref{25}`–`\eqref{31}`, `\eqref{eqkorob04}`–`\eqref{eqkorob06}` of `arXiv:2409.19707v1`),
formalized under standard Lean axioms.

## Source correspondence

- Section 3.3 (`pos_cor_1_2509.tex`, `\eqref{25}`–`\eqref{31}`, `\eqref{eqkorob04}`–
  `\eqref{eqkorob06}`): `inner_eigenStiffnessOp_eq_coaxial_add_orthogonal`,
  `conj_transpose_eigenStiffnessOp_apply`, `inner_eigenStiffnessOp_eq_principalAxes`,
  `inner_eigenStiffnessOp_eq_stretchRate_sq_add`, `inner_eigenStiffnessOp_eq_dyad_sum`,
  `isPosDefSym4_eigenStiffnessOp_iff`, `inSym4PosDef_eigenStiffnessOp_iff`,
  `eigenStiffnessOp_eq_zero_iff_forall_ne_zero`, `isPositiveCorotationalOp_eigenStiffnessOp_iff`,
  `isInvertibleCorotationalOp_eigenStiffnessOp_iff`, `characteristicGBar`,
  `eigenZCoeff_ratio_eq`, `isEigenSpinKernel_of_ratio`,
  `isPositiveCorotationalOp_ratio_iff`, `isInvertibleCorotationalOp_ratio_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private def mkSym3 (M : Mat3) (hM : Mᵀ = M) : Sym3 := ⟨M, mem_selfAdjoint_mat3_iff.mpr hM⟩
private lemma frob_smul_left (r : ℝ) (X Y : Mat3) : ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frob_smul_right (r : ℝ) (X Y : Mat3) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frob_smul_left, real_inner_comm]

private lemma conj_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3) * X * (Q : Mat3)ᵀ) * ((Q : Mat3) * Y * (Q : Mat3)ᵀ) =
      (Q : Mat3) * (X * Y) * (Q : Mat3)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3) (Y * (Q : Mat3)ᵀ),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]

private lemma conj_transpose_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3)ᵀ * X * (Q : Mat3)) * ((Q : Mat3)ᵀ * Y * (Q : Mat3)) =
      (Q : Mat3)ᵀ * (X * Y) * (Q : Mat3) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ (Y * (Q : Mat3)),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul]

private lemma conj_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3) * ((Q : Mat3)ᵀ * X * (Q : Mat3)) * (Q : Mat3)ᵀ = X := by
  have hQ := mem_orthogonalGroup_fin3_iff.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma conj_transpose_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3)ᵀ * ((Q : Mat3) * X * (Q : Mat3)ᵀ) * (Q : Mat3) = X := by
  have hQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma sym3_ext_of_conj (Q : Matrix.orthogonalGroup (Fin 3) ℝ) {X Y : Sym3}
    (h : (Q : Mat3)ᵀ * (X : Mat3) * (Q : Mat3) = (Q : Mat3)ᵀ * (Y : Mat3) * (Q : Mat3)) :
    X = Y := Subtype.ext <| by rw [← conj_restore Q (X : Mat3), ← conj_restore Q (Y : Mat3), h]

private lemma conj_diag_mul_left (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ)
    (X : Mat3) :
    (Q : Mat3)ᵀ * (((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ) * X) * (Q : Mat3) =
      Matrix.diagonal w * ((Q : Mat3)ᵀ * X * (Q : Mat3)) := by
  rw [← conj_transpose_mat3_mul, conj_transpose_restore]

private lemma conj_diag_mul_right (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ)
    (X : Mat3) :
    (Q : Mat3)ᵀ * (X * ((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ)) * (Q : Mat3) =
      ((Q : Mat3)ᵀ * X * (Q : Mat3)) * Matrix.diagonal w := by
  rw [← conj_transpose_mat3_mul, conj_transpose_restore]

private lemma conj_transpose_sym3_isSymm (Q : Mat3) (D : Sym3) :
    (Qᵀ * (D : Mat3) * Q)ᵀ = Qᵀ * (D : Mat3) * Q := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    sym3_coe_transpose, Matrix.mul_assoc]

private lemma frobenius_inner_conj_transpose (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X Y : Mat3) :
    ⟪(Q : Mat3)ᵀ * X * (Q : Mat3), (Q : Mat3)ᵀ * Y * (Q : Mat3)⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Q : Mat3)ᵀ, ← Matrix.mul_assoc (Q : Mat3),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul,
    Matrix.mul_assoc Xᵀ (Y * (Q : Mat3)) (Q : Mat3)ᵀ, Matrix.mul_assoc Y (Q : Mat3) (Q : Mat3)ᵀ,
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.mul_one]

private lemma inner_eigenProjection_sandwich_eq_zero (V : Sym3) (X Y : Mat3)
    {k i j : Fin (eigenIndex V)} (hij : i ≠ j) :
    ⟪(eigenProjection V k : Mat3) * X * (eigenProjection V k : Mat3),
      (eigenProjection V i : Mat3) * Y * (eigenProjection V j : Mat3)⟫_ℝ = 0 := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    sym3_coe_transpose]
  by_cases hki : k = i
  · subst hki
    rw [Matrix.trace_mul_comm ((eigenProjection V k : Mat3) * (Xᵀ * (eigenProjection V k : Mat3)))]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eigenProjection V j : Mat3),
      coe_eigenProjection_mul_of_ne V hij.symm, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.trace_zero]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eigenProjection V k : Mat3) (eigenProjection V i : Mat3),
      coe_eigenProjection_mul_of_ne V hki, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.trace_zero]

private lemma inner_sum_coax_offDiag_eq_zero (V : Sym3) (X Y : Mat3)
    (a : Fin (eigenIndex V) → ℝ) (b : Fin (eigenIndex V) → Fin (eigenIndex V) → ℝ) :
    ⟪∑ k : Fin (eigenIndex V), a k • ((eigenProjection V k : Mat3) * X *
        (eigenProjection V k : Mat3)),
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i, b i j •
        ((eigenProjection V i : Mat3) * Y * (eigenProjection V j : Mat3))⟫_ℝ = 0 := by
  rw [sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [frob_smul_left, inner_sum, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [frob_smul_right, inner_eigenProjection_sandwich_eq_zero V _ _ (Finset.mem_erase.mp hj).1.symm,
    mul_zero]

/-! ### Positivity and Invertibility via `z_{ij}` and `\overline{g}(\mathcal{Z})` -/

/-- Orthogonal coaxial-plus-off-diagonal splitting of `⟪𝔸°(B) D, D⟫` in eigenprojections. -/
theorem inner_eigenStiffnessOp_eq_coaxial_add_orthogonal {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let V := leftStretchOfSym3 B
    ⟪(eigenStiffnessOp g B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪∑ k : Fin (eigenIndex V),
            (eigenProjection V k : Mat3) * (D : Mat3) * (eigenProjection V k : Mat3),
          ∑ i : Fin (eigenIndex V),
            (distinctEigenvalue V i ^ 2) •
              ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3))⟫_ℝ +
      ⟪∑ k : Fin (eigenIndex V), ∑ l ∈ Finset.univ.erase k,
          (eigenProjection V k : Mat3) * (D : Mat3) * (eigenProjection V l : Mat3),
        ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
          eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j) •
            ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3))⟫_ℝ := by
  intro V
  have hcross1 := inner_sum_coax_offDiag_eq_zero V (D : Mat3) (D : Mat3)
    (fun i ↦ distinctEigenvalue V i ^ 2) (fun _ _ ↦ 1)
  have hcross2 := inner_sum_coax_offDiag_eq_zero V (D : Mat3) (D : Mat3)
    (fun _ ↦ 1) (fun i j ↦ eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j))
  simp only [one_smul] at hcross1 hcross2
  rw [real_inner_comm] at hcross2
  rw [coe_eigenStiffnessOp_eq_coaxial_add_eigenZCoeff hg hB D]
  have hD_rhs : ⟪(2 : ℝ) • ∑ i, (distinctEigenvalue V i ^ 2) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)),
      (D : Mat3)⟫_ℝ =
      ⟪(2 : ℝ) • ∑ i, (distinctEigenvalue V i ^ 2) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)),
      (∑ k, (eigenProjection V k : Mat3) * (D : Mat3) * (eigenProjection V k : Mat3)) +
        (∑ k, ∑ l ∈ Finset.univ.erase k,
          (eigenProjection V k : Mat3) * (D : Mat3) * (eigenProjection V l : Mat3))⟫_ℝ := by
    congr 1; exact mat3_eq_sum_diag_add_sum_offDiag_eigenProjection V (D : Mat3)
  rw [hD_rhs, inner_add_left, inner_add_right, inner_add_right]
  simp only [frob_smul_left, hcross1, hcross2, mul_zero, add_zero, zero_add]
  rw [real_inner_comm (∑ i, (distinctEigenvalue V i ^ 2) • _) (∑ k, _),
    real_inner_comm (∑ i, ∑ j ∈ Finset.univ.erase i, _) (∑ k, ∑ l ∈ Finset.univ.erase k, _)]

/-- Principal-axes entrywise evaluation of `Qᵀ * (eigenStiffnessOp g B D) * Q` for `B ∈ SymPosDef3`
and antisymmetric `g` on `(0, ∞)²`. -/
theorem conj_transpose_eigenStiffnessOp_apply {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3)
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (leftStretchOfSym3 B : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (D : Sym3) (r c : Fin 3) :
    ((Q : Mat3)ᵀ * (eigenStiffnessOp g B D : Mat3) * (Q : Mat3)) r c =
      eigenZCoeff g (wv r) (wv c) * ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) r c := by
  have hBmat : (B : Mat3) = (Q : Mat3) * Matrix.diagonal (fun k ↦ wv k ^ 2) * (Q : Mat3)ᵀ := by
    rw [← leftStretchOfSym3_sq_of_mem_symPosDef3 hB, sq, hV, conj_mat3_mul,
      Matrix.diagonal_mul_diagonal]
    simp only [sq]
  rw [coe_eigenStiffnessOp_of_antisymm hg hB D, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
    conj_transpose_sum_offDiag_eigenProjection_apply hV (fun x y ↦ g x y * (x ^ 2 - y ^ 2)) D r c]
  have hanti_apply : ((Q : Mat3)ᵀ * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) *
      (Q : Mat3)) r c = (wv r ^ 2 + wv c ^ 2) * ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) r c := by
    rw [hBmat, Matrix.mul_add, Matrix.add_mul,
      conj_diag_mul_left Q (fun k ↦ wv k ^ 2) (D : Mat3),
      conj_diag_mul_right Q (fun k ↦ wv k ^ 2) (D : Mat3),
      Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [hanti_apply]
  by_cases hrc : wv r = wv c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, hrc, eigenZCoeff_self]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, eigenZCoeff_apply]; ring

/-- Principal-axes quadratic form `⟪𝔸°(B) D, D⟫ = 2 ∑_i λ_i² d_{ii}² + ∑_{i ≠ j} z_{ij} d_{ij}²`. -/
theorem inner_eigenStiffnessOp_eq_principalAxes {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3)
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (leftStretchOfSym3 B : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (D : Sym3) :
    let d := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
    ⟪(eigenStiffnessOp g B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ∑ i : Fin 3, wv i ^ 2 * d i i ^ 2 +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, eigenZCoeff g (wv i) (wv j) * d i j ^ 2 := by
  intro d
  set Abar := (Q : Mat3)ᵀ * (eigenStiffnessOp g B D : Mat3) * (Q : Mat3)
  rw [← frobenius_inner_conj_transpose Q, frobenius_inner_mat3_eq_trace_transpose_mul,
    conj_transpose_sym3_isSymm (Q : Mat3) (eigenStiffnessOp g B D), Matrix.trace]
  change ∑ i : Fin 3, ∑ j : Fin 3, Abar i j * d j i = _
  rw [Finset.sum_congr rfl fun i _ ↦
    (Finset.add_sum_erase Finset.univ (fun j ↦ Abar i j * d j i) (Finset.mem_univ i)).symm,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Abar]; rw [conj_transpose_eigenStiffnessOp_apply hg hB hV D i i, eigenZCoeff_self]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hd_sym : d j i = d i j := by
      have hs := congrFun (congrFun (conj_transpose_sym3_isSymm (Q : Mat3) D) j) i
      simpa only [Matrix.transpose_apply] using hs.symm
    dsimp only [Abar]; rw [conj_transpose_eigenStiffnessOp_apply hg hB hV D i j, hd_sym]; ring

/-- Stretch-rate form `2 ∑_i λ̇_i² + ∑_{i ≠ j} z_{ij} d_{ij}²` of the quadratic form. -/
theorem inner_eigenStiffnessOp_eq_stretchRate_sq_add {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3)
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv w_dot : Fin 3 → ℝ}
    (hV : (leftStretchOfSym3 B : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (D : Sym3)
    (hw_dot : ∀ i : Fin 3, w_dot i = wv i * ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) i i) :
    let d := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
    ⟪(eigenStiffnessOp g B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ∑ i : Fin 3, w_dot i ^ 2 +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, eigenZCoeff g (wv i) (wv j) * d i j ^ 2 := by
  intro d; rw [inner_eigenStiffnessOp_eq_principalAxes hg hB hV D]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw_dot i]; ring

private lemma inner_dyad_diag_sum (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    ⟪∑ k : Fin 3, a k • dyad3 (fun r ↦ (Q : Mat3) r k) (fun r ↦ (Q : Mat3) r k),
      ∑ i : Fin 3, b i • dyad3 (fun r ↦ (Q : Mat3) r i) (fun r ↦ (Q : Mat3) r i)⟫_ℝ =
      ∑ i : Fin 3, a i * b i := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frob_smul_left, inner_sum, Finset.sum_eq_single k
    (fun i _ hik ↦ by
      rw [frob_smul_right, frobenius_inner_dyad3_orthogonal_cols Q k k i i]; simp [hik.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk),
    frob_smul_right, frobenius_inner_dyad3_orthogonal_cols Q k k k k]; simp

private lemma inner_dyad_offDiag_sum (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (a b : Fin 3 → Fin 3 → ℝ) :
    ⟪∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
        a k l • dyad3 (fun r ↦ (Q : Mat3) r k) (fun r ↦ (Q : Mat3) r l),
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        b i j • dyad3 (fun r ↦ (Q : Mat3) r i) (fun r ↦ (Q : Mat3) r j)⟫_ℝ =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, a i j * b i j := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_inner]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [frob_smul_left, inner_sum, Finset.sum_eq_single k
    (fun i _ hik ↦ by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [frob_smul_right, frobenius_inner_dyad3_orthogonal_cols Q k l i j]; simp [hik.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk),
    inner_sum, Finset.sum_eq_single l
    (fun j _ hjl ↦ by
      rw [frob_smul_right, frobenius_inner_dyad3_orthogonal_cols Q k l k j]; simp [hjl.symm])
    (fun hmem ↦ absurd hl hmem),
    frob_smul_right, frobenius_inner_dyad3_orthogonal_cols Q k l k l]; simp

/-- Principal-axes dyad contraction representation of `⟪𝔸°(B) D, D⟫`. -/
theorem inner_eigenStiffnessOp_eq_dyad_sum {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3)
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (leftStretchOfSym3 B : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (D : Sym3) :
    let d := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
    let n := fun k r ↦ (Q : Mat3) r k
    ⟪(eigenStiffnessOp g B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪∑ k : Fin 3, d k k • dyad3 (n k) (n k),
            ∑ i : Fin 3, (wv i ^ 2 * d i i) • dyad3 (n i) (n i)⟫_ℝ +
      ⟪∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, d k l • dyad3 (n k) (n l),
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          (eigenZCoeff g (wv i) (wv j) * d i j) • dyad3 (n i) (n j)⟫_ℝ := by
  intro d n
  rw [inner_eigenStiffnessOp_eq_principalAxes hg hB hV D]
  dsimp only [d, n]
  rw [inner_dyad_diag_sum Q, inner_dyad_offDiag_sum Q
    (fun k l ↦ ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) k l)
    (fun i j ↦ eigenZCoeff g (wv i) (wv j) * ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) i j)]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_ortho_principalStretches {B : Sym3} (hB : B ∈ SymPosDef3) :
    ∃ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
      (leftStretchOfSym3 B : Mat3) =
        (Q : Mat3) * Matrix.diagonal (principalStretches B) * (Q : Mat3)ᵀ := by
  obtain ⟨Q_so, hV, _, _, _⟩ := exists_specialOrthogonal_principalStretches hB
  exact ⟨⟨(Q_so : Mat3), (Matrix.mem_specialOrthogonalGroup_iff.mp Q_so.2).1⟩, hV⟩

private def offDiagUnitSym3 (i j : Fin 3) : Sym3 :=
  mkSym3 (Matrix.of fun u v ↦ if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0) (by
    ext u v; simp [Matrix.of_apply, and_comm, or_comm])

private lemma offDiagUnitSym3_conj_spec (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    let Eij := offDiagUnitSym3 i j
    let D := conjSym3 (Q : Mat3) Eij
    (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3) = (Eij : Mat3) ∧ D ≠ 0 := by
  intro Eij D
  have hd : (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3) = (Eij : Mat3) := by
    dsimp only [D]; rw [coe_conjSym3, conj_transpose_restore]
  refine ⟨hd, fun h0 ↦ ?_⟩
  have h1 : (Eij : Mat3) i j = 1 := by simp [Eij, offDiagUnitSym3, mkSym3]
  rw [← hd, h0, AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at h1
  exact one_ne_zero h1.symm

private lemma offDiagUnitSym3_quad_eval (w : Fin 3 → Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j)
    (hsym : w j i = w i j) :
    (∑ r : Fin 3, ∑ c ∈ Finset.univ.erase r, w r c * (offDiagUnitSym3 i j : Mat3) r c ^ 2) =
      2 * w i j := by
  have hdiag0 (r : Fin 3) : ∑ c ∈ Finset.univ.erase r,
      w r c * (offDiagUnitSym3 i j : Mat3) r c ^ 2 =
      (if r = i then w i j else 0) + (if r = j then w j i else 0) := by
    by_cases hri : r = i
    · subst hri
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        add_zero, Finset.sum_eq_single j
        (fun c _ hcj ↦ by simp [offDiagUnitSym3, mkSym3, hcj, hij])
        (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hmem)]
      simp [offDiagUnitSym3, mkSym3]
    · by_cases hrj : r = j
      · subst hrj
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hri, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          zero_add, Finset.sum_eq_single i
          (fun c _ hci ↦ by simp [offDiagUnitSym3, mkSym3, hci, hri])
          (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hmem)]
        simp [offDiagUnitSym3, mkSym3]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hri, ite_eq_right_iff.mpr fun h ↦ absurd h hrj,
          add_zero]
        exact Finset.sum_eq_zero fun c _ ↦ by simp [offDiagUnitSym3, mkSym3, hri, hrj]
  simp_rw [hdiag0, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym]
  ring

/-- Pointwise necessary and sufficient condition `z_{ij} > 0` (`i, j = 1, 2, 3`) for positive
definiteness of `eigenStiffnessOp g B` at a fixed `B ∈ SymPosDef3`. -/
theorem isPosDefSym4_eigenStiffnessOp_iff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) :
    IsPosDefSym4 (eigenStiffnessOp g B) ↔
      ∀ i j : Fin 3, 0 < eigenZCoeff g (principalStretches B i) (principalStretches B j) := by
  obtain ⟨Q, hV⟩ := exists_ortho_principalStretches hB
  refine ⟨fun hpos i j ↦ ?_, fun hz ↦ (isPosDefSym4_iff _).mpr fun D hD ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [eigenZCoeff_self]; positivity [principalStretches_pos_of_mem_symPosDef3 hB i]
    · obtain ⟨hd_eq, hD_ne⟩ := offDiagUnitSym3_conj_spec Q i j
      have hq := (isPosDefSym4_iff _).mp hpos (conjSym3 (Q : Mat3) (offDiagUnitSym3 i j)) hD_ne
      rw [inner_eigenStiffnessOp_eq_principalAxes hg hB hV, hd_eq] at hq
      have hdiag0 : (2 : ℝ) * ∑ k : Fin 3,
          principalStretches B k ^ 2 * (offDiagUnitSym3 i j : Mat3) k k ^ 2 = 0 := by
        rw [mul_eq_zero]; right; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk0 : (offDiagUnitSym3 i j : Mat3) k k = 0 := by
          simp only [offDiagUnitSym3, mkSym3, Matrix.of_apply]
          rw [ite_eq_right_iff]; rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩)
          · exact absurd h1 hij
          · exact absurd h2.symm hij
        rw [hk0]; ring
      have hanti := hg _ (principalStretches_pos_of_mem_symPosDef3 hB i)
        _ (principalStretches_pos_of_mem_symPosDef3 hB j)
      rw [hdiag0, zero_add, offDiagUnitSym3_quad_eval _ hij (eigenZCoeff_symm hanti)] at hq
      linarith
  · rw [inner_eigenStiffnessOp_eq_principalAxes hg hB hV D]
    set d := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
    have hd_ne : ∃ i j : Fin 3, d i j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hD; apply Subtype.ext
      calc (D : Mat3) = (Q : Mat3) * d * (Q : Mat3)ᵀ := (conj_restore Q _).symm
        _ = 0 := by rw [show d = 0 from funext fun i ↦ funext fun j ↦ hall i j,
            Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨i₀, j₀, hij0⟩ := hd_ne
    have hdiag_nn : 0 ≤ 2 * ∑ i : Fin 3, principalStretches B i ^ 2 * d i i ^ 2 :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ by positivity)
    have hoff_nn : 0 ≤ ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        eigenZCoeff g (principalStretches B i) (principalStretches B j) * d i j ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz i j).le (sq_nonneg _)
    by_cases hij : i₀ = j₀
    · subst hij
      have hsum_pos : (0 : ℝ) < ∑ i : Fin 3, principalStretches B i ^ 2 * d i i ^ 2 :=
        lt_of_lt_of_le (mul_pos (sq_pos_of_pos (principalStretches_pos_of_mem_symPosDef3 hB i₀))
          (sq_pos_of_ne_zero hij0))
          (Finset.single_le_sum (f := fun i : Fin 3 ↦ principalStretches B i ^ 2 * d i i ^ 2)
            (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
      linarith
    · have hinner_pos : (0 : ℝ) < ∑ j ∈ Finset.univ.erase i₀,
          eigenZCoeff g (principalStretches B i₀) (principalStretches B j) * d i₀ j ^ 2 :=
        lt_of_lt_of_le (mul_pos (hz i₀ j₀) (sq_pos_of_ne_zero hij0))
          (Finset.single_le_sum
            (f := fun j : Fin 3 ↦
              eigenZCoeff g (principalStretches B i₀) (principalStretches B j) * d i₀ j ^ 2)
            (fun j _ ↦ mul_nonneg (hz i₀ j).le (sq_nonneg _))
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩))
      have hsum_pos : (0 : ℝ) < ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          eigenZCoeff g (principalStretches B i) (principalStretches B j) * d i j ^ 2 :=
        lt_of_lt_of_le hinner_pos
          (Finset.single_le_sum
            (f := fun i : Fin 3 ↦ ∑ j ∈ Finset.univ.erase i,
              eigenZCoeff g (principalStretches B i) (principalStretches B j) * d i j ^ 2)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz i j).le (sq_nonneg _))
            (Finset.mem_univ i₀))
      linarith

/-- Pointwise membership `InSym4PosDef (eigenStiffnessOp g B)` iff `z_{ij} > 0` for all `i, j`. -/
theorem inSym4PosDef_eigenStiffnessOp_iff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (eigenStiffnessOp g B) ↔
      ∀ i j : Fin 3, 0 < eigenZCoeff g (principalStretches B i) (principalStretches B j) := by
  rw [inSym4PosDef_iff, and_iff_right (isMajorSymmetric_eigenStiffnessOp g hB),
    isPosDefSym4_eigenStiffnessOp_iff hg hB]

/-- Pointwise necessary and sufficient condition `z_{ij} ≠ 0` (`i, j = 1, 2, 3`) for trivial kernel
(invertibility on `Sym3`) of `eigenStiffnessOp g B` at `B ∈ SymPosDef3`. -/
theorem eigenStiffnessOp_eq_zero_iff_forall_ne_zero {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) :
    (∀ D : Sym3, eigenStiffnessOp g B D = 0 ↔ D = 0) ↔
      ∀ i j : Fin 3, eigenZCoeff g (principalStretches B i) (principalStretches B j) ≠ 0 := by
  obtain ⟨Q, hV⟩ := exists_ortho_principalStretches hB
  refine ⟨fun hinj i j hzij ↦ ?_, fun hnz D ↦ ⟨fun h0 ↦ ?_, fun hD ↦ by rw [hD, map_zero]⟩⟩
  · by_cases hij : i = j
    · subst hij
      have hpos : 0 < eigenZCoeff g (principalStretches B i) (principalStretches B i) := by
        rw [eigenZCoeff_self]; positivity [principalStretches_pos_of_mem_symPosDef3 hB i]
      exact hpos.ne' hzij
    · obtain ⟨hd_eq, hD_ne⟩ := offDiagUnitSym3_conj_spec Q i j
      set D := conjSym3 (Q : Mat3) (offDiagUnitSym3 i j)
      have hAD0 : eigenStiffnessOp g B D = 0 := sym3_ext_of_conj Q <| by
        rw [AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
        ext r c
        rw [conj_transpose_eigenStiffnessOp_apply hg hB hV D r c, hd_eq, Matrix.zero_apply]
        dsimp only [offDiagUnitSym3, mkSym3]; rw [Matrix.of_apply]
        by_cases h1 : r = i ∧ c = j
        · rcases h1 with ⟨hr, hc⟩
          rw [hr, hc, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h, mul_one]
          exact hzij
        · by_cases h2 : r = j ∧ c = i
          · rcases h2 with ⟨hr, hc⟩
            have hanti := hg _ (principalStretches_pos_of_mem_symPosDef3 hB i)
              _ (principalStretches_pos_of_mem_symPosDef3 hB j)
            rw [hr, hc, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h, mul_one,
              eigenZCoeff_symm hanti]
            exact hzij
          · simp [h1, h2]
      exact hD_ne ((hinj D).mp hAD0)
  · refine sym3_ext_of_conj Q ?_
    rw [AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
    ext r c
    have heq := conj_transpose_eigenStiffnessOp_apply hg hB hV D r c
    rw [h0, AddSubgroup.coe_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (hnz r c)

private lemma exists_symPosDef3_with_principalStretches {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≤ x) :
    ∃ (B : Sym3) (i j : Fin 3), B ∈ SymPosDef3 ∧
      principalStretches B i = x ∧ principalStretches B j = y := by
  let μ : Fin 3 → ℝ := ![x ^ 2, x * y, y ^ 2]
  have hanti : Antitone μ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [μ] at hab ⊢ <;> nlinarith
  have hB : diagSym3 μ ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff μ).mpr fun k ↦ by
    fin_cases k <;> dsimp [μ] <;> positivity
  refine ⟨diagSym3 μ, 0, 2, hB, ?_, ?_⟩
  · rw [principalStretches_apply, principalEigenvalues_diagSym3_of_antitone hanti]
    exact Real.sqrt_sq hx.le
  · rw [principalStretches_apply, principalEigenvalues_diagSym3_of_antitone hanti]
    exact Real.sqrt_sq hy.le

/-- Global necessary and sufficient condition `∀ x > 0, ∀ y > 0, eigenZCoeff g x y > 0` for
positivity `IsPositiveCorotationalOp (eigenStiffnessOp g)` across `SymPosDef3`. -/
theorem isPositiveCorotationalOp_eigenStiffnessOp_iff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) :
    IsPositiveCorotationalOp (eigenStiffnessOp g) ↔ ∀ x > 0, ∀ y > 0, 0 < eigenZCoeff g x y := by
  rw [isPositiveCorotationalOp_iff]
  refine ⟨fun hpos x hx y hy ↦ ?_, fun hz B hB ↦
    (isPosDefSym4_eigenStiffnessOp_iff hg hB).mpr fun i j ↦
      hz _ (principalStretches_pos_of_mem_symPosDef3 hB i)
        _ (principalStretches_pos_of_mem_symPosDef3 hB j)⟩
  rcases le_total y x with hxy | hyx
  · obtain ⟨B, i, j, hB, hi, hj⟩ := exists_symPosDef3_with_principalStretches hx hy hxy
    rw [← hi, ← hj]; exact (isPosDefSym4_eigenStiffnessOp_iff hg hB).mp (hpos B hB) i j
  · obtain ⟨B, i, j, hB, hi, hj⟩ := exists_symPosDef3_with_principalStretches hy hx hyx
    rw [eigenZCoeff_symm (hg y hy x hx), ← hi, ← hj]
    exact (isPosDefSym4_eigenStiffnessOp_iff hg hB).mp (hpos B hB) i j

/-- Global necessary and sufficient condition `∀ x > 0, ∀ y > 0, eigenZCoeff g x y ≠ 0` for
invertibility `IsInvertibleCorotationalOp (eigenStiffnessOp g)` across `SymPosDef3`. -/
theorem isInvertibleCorotationalOp_eigenStiffnessOp_iff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) :
    IsInvertibleCorotationalOp (eigenStiffnessOp g) ↔
      ∀ x > 0, ∀ y > 0, eigenZCoeff g x y ≠ 0 := by
  rw [isInvertibleCorotationalOp_iff]
  refine ⟨fun hinv x hx y hy ↦ ?_, fun hnz B hB ↦
    (eigenStiffnessOp_eq_zero_iff_forall_ne_zero hg hB).mpr fun i j ↦
      hnz _ (principalStretches_pos_of_mem_symPosDef3 hB i)
        _ (principalStretches_pos_of_mem_symPosDef3 hB j)⟩
  rcases le_total y x with hxy | hyx
  · obtain ⟨B, i, j, hB, hi, hj⟩ := exists_symPosDef3_with_principalStretches hx hy hxy
    rw [← hi, ← hj]; exact (eigenStiffnessOp_eq_zero_iff_forall_ne_zero hg hB).mp (hinv B hB) i j
  · obtain ⟨B, i, j, hB, hi, hj⟩ := exists_symPosDef3_with_principalStretches hy hx hyx
    rw [eigenZCoeff_symm (hg y hy x hx), ← hi, ← hj]
    exact (eigenStiffnessOp_eq_zero_iff_forall_ne_zero hg hB).mp (hinv B hB) i j

/-- Characteristic single-ratio stiffness function `\overline{g}(\mathcal{Z}) = \mathcal{Z}² + 1 +
g(\mathcal{Z}) (\mathcal{Z}² - 1)`. -/
def characteristicGBar (gRatio : ℝ → ℝ) (z : ℝ) : ℝ := z ^ 2 + 1 + gRatio z * (z ^ 2 - 1)
/-- Unfolding lemma for `characteristicGBar`. -/
theorem characteristicGBar_def (gRatio : ℝ → ℝ) :
    characteristicGBar gRatio = fun z ↦ z ^ 2 + 1 + gRatio z * (z ^ 2 - 1) := by rfl
/-- Evaluation of `characteristicGBar gRatio z`. -/
@[simp, grind =] theorem characteristicGBar_apply (gRatio : ℝ → ℝ) (z : ℝ) :
    characteristicGBar gRatio z = z ^ 2 + 1 + gRatio z * (z ^ 2 - 1) := by rfl

/-- Factorization `z_{ij} = y² \overline{g}(x / y)` for ratio-form spin kernels `(x, y) ↦ gRatio
(x / y)` with `y ≠ 0`. -/
theorem eigenZCoeff_ratio_eq (gRatio : ℝ → ℝ) {x y : ℝ} (hy : y ≠ 0) :
    eigenZCoeff (fun u v ↦ gRatio (u / v)) x y = y ^ 2 * characteristicGBar gRatio (x / y) := by
  rw [eigenZCoeff_apply, characteristicGBar_apply]; field_simp [hy]

/-- Reciprocal symmetry `gRatio z⁻¹ = -gRatio z` on `(0, ∞)` yields `IsEigenSpinKernel` for the
ratio kernel `(x, y) ↦ gRatio (x / y)`. -/
theorem isEigenSpinKernel_of_ratio {gRatio : ℝ → ℝ} (hg : ∀ z > 0, gRatio z⁻¹ = -gRatio z) :
    IsEigenSpinKernel (fun x y ↦ gRatio (x / y)) := by
  rw [isEigenSpinKernel_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy α hα ↦ ?_⟩
  · rw [show y / x = (x / y)⁻¹ by rw [inv_div], hg (x / y) (div_pos hx hy)]
  · rw [mul_div_mul_left x y hα.ne']

/-- Necessary and sufficient condition `∀ z > 0, 0 < characteristicGBar gRatio z` for positivity of
a ratio-form material-spin corotational rate operator. -/
theorem isPositiveCorotationalOp_ratio_iff {gRatio : ℝ → ℝ}
    (hg : ∀ z > 0, gRatio z⁻¹ = -gRatio z) :
    IsPositiveCorotationalOp (eigenStiffnessOp (fun x y ↦ gRatio (x / y))) ↔
      ∀ z > 0, 0 < characteristicGBar gRatio z := by
  rw [isPositiveCorotationalOp_eigenStiffnessOp_iff
    ((isEigenSpinKernel_iff _).mp (isEigenSpinKernel_of_ratio hg)).1]
  refine ⟨fun h z hz ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have h1 := h z hz 1 zero_lt_one
    rwa [eigenZCoeff_ratio_eq gRatio one_ne_zero, one_pow, one_mul, div_one] at h1
  · rw [eigenZCoeff_ratio_eq gRatio hy.ne']
    exact mul_pos (sq_pos_of_pos hy) (h (x / y) (div_pos hx hy))

/-- Necessary and sufficient condition `∀ z > 0, characteristicGBar gRatio z ≠ 0` for invertibility
of a ratio-form material-spin corotational rate operator. -/
theorem isInvertibleCorotationalOp_ratio_iff {gRatio : ℝ → ℝ}
    (hg : ∀ z > 0, gRatio z⁻¹ = -gRatio z) :
    IsInvertibleCorotationalOp (eigenStiffnessOp (fun x y ↦ gRatio (x / y))) ↔
      ∀ z > 0, characteristicGBar gRatio z ≠ 0 := by
  rw [isInvertibleCorotationalOp_eigenStiffnessOp_iff
    ((isEigenSpinKernel_iff _).mp (isEigenSpinKernel_of_ratio hg)).1]
  refine ⟨fun h z hz ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have h1 := h z hz 1 zero_lt_one
    rwa [eigenZCoeff_ratio_eq gRatio one_ne_zero, one_pow, one_mul, div_one] at h1
  · rw [eigenZCoeff_ratio_eq gRatio hy.ne']
    exact mul_ne_zero (pow_ne_zero 2 hy.ne') (h (x / y) (div_pos hx hy))

end Papers.arxiv_2409_19707
