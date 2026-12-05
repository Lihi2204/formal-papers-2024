module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.InvariantSubspaces

/-!
# Distinct and Repeated Nonzero Imaginary Parts and Real Eigenvalues (`§3.3–§3.5`)

Formalization of Sections `§3.3–§3.5` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
distinct nonzero imaginary parts (`§3.3`), repeated nonzero imaginary parts (`§3.4`), and real
eigenvalues (`§3.5`).

## Main declarations

* `Papers.arxiv_2410_12421.invarianceGroup_skewDiagBlock_subset_diagPair`,
  `Papers.arxiv_2410_12421.mul_rsd_block_of_skewPart_mul_distinct`,
  `Papers.arxiv_2410_12421.rsd_of_skewPart_mul_distinct_full`.
* `Papers.arxiv_2410_12421.invarianceGroup_skewDiagBlock_subset_smul_symplecticJ`,
  `Papers.arxiv_2410_12421.invarianceGroup_smul_symplecticJ_subset_const_diag`,
  `Papers.arxiv_2410_12421.not_invarianceGroup_smul_symplecticJ_subset_nonconst_diag`,
  `Papers.arxiv_2410_12421.exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic`,
  `Papers.arxiv_2410_12421.eq_smul_one_of_symmSkewHamiltonian_const_diag`,
  `Papers.arxiv_2410_12421.mul_const_block_of_skewPart_mul_const_symplectic`,
  `Papers.arxiv_2410_12421.solve_multiplicity_subproblem_of_orthoSymplectic_evd`,
  `Papers.arxiv_2410_12421.solve_multiplicity_subproblem_of_lanczos_tridiag`,
  `Papers.arxiv_2410_12421.exists_subproblem_evd_of_symmSkewHamiltonian`.
* `Papers.arxiv_2410_12421.mul_symm_of_skewPart_mul_eq_zero`,
  `Papers.arxiv_2410_12421.symm_evd_fin_one_trivial`.

## Source correspondence (`ELA9957.tex`)

- `\label{thm:distinct_singular_values}` (`§3.3`): `invarianceGroup_skewDiagBlock_subset_diagPair`,
  `mul_rsd_block_of_skewPart_mul_distinct`, `rsd_of_skewPart_mul_distinct_full`.
- `\label{fig:venn_diagram}` (`§3.4`): `invarianceGroup_skewDiagBlock_subset_smul_symplecticJ`,
  `invarianceGroup_smul_symplecticJ_subset_const_diag`,
  `not_invarianceGroup_smul_symplecticJ_subset_nonconst_diag`.
- `\label{thm:equal_singular_values}` (`§3.4`):
  `exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic`.
- `\label{eq:subproblem_of_multiplicity}`, `\label{eq:skew_hamiltonian}` (`§3.4`):
  `eq_smul_one_of_symmSkewHamiltonian_const_diag`,
  `mul_const_block_of_skewPart_mul_const_symplectic`,
  `solve_multiplicity_subproblem_of_orthoSymplectic_evd`,
  `solve_multiplicity_subproblem_of_lanczos_tridiag`,
  `exists_subproblem_evd_of_symmSkewHamiltonian`.
- `\label{thm:real_eigenvalues}` (`§3.5`): `mul_symm_of_skewPart_mul_eq_zero`,
  `symm_evd_fin_one_trivial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix

/-! ### Private Algebraic, Normality, and Fiber-Block Helpers -/

private lemma mul_t_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ

private lemma t_mul_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ

private lemma t_mem_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by rw [transpose_transpose]; exact t_mul_orth hQ

private lemma reindex_mem_orth {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) :
    Q.submatrix e.symm e.symm ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Q Qᵀ e.symm e.symm e.symm, hQ, submatrix_one_equiv]

private lemma isStarNormal_real_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ :=
  ⟨fun h ↦ by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h.star_comm_self,
   fun h ↦ ⟨by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h⟩⟩

private lemma isStarNormal_conj_orth {n : Type*} [Fintype n] [DecidableEq n]
    {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hA : IsStarNormal A) :
    IsStarNormal (Qᵀ * A * Q) := by
  have hQQT := mul_t_orth hQ
  rw [isStarNormal_real_iff] at hA ⊢
  calc (Qᵀ * A * Q)ᵀ * (Qᵀ * A * Q)
      = Qᵀ * (Aᵀ * (Q * Qᵀ) * A) * Q := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Qᵀ * (Aᵀ * A) * Q := by simp only [hQQT, Matrix.mul_one, Matrix.mul_assoc]
    _ = Qᵀ * (A * Aᵀ) * Q := by rw [hA]
    _ = Qᵀ * (A * (Q * Qᵀ) * Aᵀ) * Q := by simp only [hQQT, Matrix.mul_one, Matrix.mul_assoc]
    _ = (Qᵀ * A * Q) * (Qᵀ * A * Q)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma isStarNormal_submatrix {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {A : Matrix n n ℝ} (hA : IsStarNormal A) : IsStarNormal (A.submatrix e e) := by
  rw [isStarNormal_real_iff] at hA ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Aᵀ A e e e, hA, ← submatrix_mul_equiv A Aᵀ e e e]

private lemma isStarNormal_of_rsd {n : Type*} [Fintype n] [DecidableEq n] {p r : ℕ}
    (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    {a b : Fin p → ℝ} {μ : Fin r → ℝ}
    (hA : A = Q * (realNormalSchurBlock a b μ).submatrix e.symm e.symm * Qᵀ) :
    IsStarNormal A := by
  have h := isStarNormal_conj_orth (t_mem_orth hQ)
    (isStarNormal_submatrix e.symm (realNormalSchurBlock_isStarNormal a b μ))
  simpa [transpose_transpose, ← hA] using h

private lemma skewPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    skewPart M = (2 : ℝ)⁻¹ • (M - Mᵀ) := by ext i j; simp [skewPart_apply]

private lemma symPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := by ext i j; simp [symPart_apply]

private lemma skewPart_t_eq {m : Type*} (M : Matrix m m ℝ) : (skewPart M)ᵀ = -skewPart M := by
  ext i j; simp [skewPart_apply]; ring

private lemma skewPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ)
    (M : Matrix m m ℝ) : skewPart (Q * M * Qᵀ) = Q * skewPart M * Qᵀ := by
  simp only [skewPart_eq_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma symPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ)
    (M : Matrix m m ℝ) : symPart (Q * M * Qᵀ) = Q * symPart M * Qᵀ := by
  simp only [symPart_eq_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma skewPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    skewPart (M.submatrix e e) = (skewPart M).submatrix e e := by ext i j; simp [skewPart_apply]

private lemma symPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    symPart (M.submatrix e e) = (symPart M).submatrix e e := by ext i j; simp [symPart_apply]

private lemma skewPart_fromBlocks_diag {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) :
    skewPart (fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a)) =
      skewDiagBlock b := by
  rw [skewPart_eq_smul, skewDiagBlock_def, fromBlocks_transpose]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij] <;> ring

private lemma skewDiagBlock_t_eq {ι : Type*} [DecidableEq ι] (b : ι → ℝ) :
    (skewDiagBlock b)ᵀ = -skewDiagBlock b := by
  rw [skewDiagBlock_def, fromBlocks_transpose]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]

private lemma transpose_mul_eq_of_isStarNormal_of_mul_eq {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : IsStarNormal A)
    {U : Matrix n k ℝ} {B : Matrix k k ℝ} (hU : Uᵀ * U = 1) (hAU : A * U = U * B) :
    Aᵀ * U = U * Bᵀ := by
  have hAc := isStarNormal_real_iff.mp hA
  let M : Matrix n k ℝ := Aᵀ * U - U * Bᵀ
  have h1 : Uᵀ * A * (Aᵀ * U) = Bᵀ * B := by
    calc Uᵀ * A * (Aᵀ * U) = Uᵀ * (A * Aᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = (A * U)ᵀ * (A * U) := by rw [← hAc]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Uᵀ * U) * B := by rw [hAU, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [hU, Matrix.mul_one]
  have h2 : Uᵀ * A * (U * Bᵀ) = B * Bᵀ := by
    calc Uᵀ * A * (U * Bᵀ) = Uᵀ * (A * U) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * B * Bᵀ := by rw [hAU]; simp only [Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hU, Matrix.one_mul]
  have h3 : B * Uᵀ * (Aᵀ * U) = B * Bᵀ := by
    calc B * Uᵀ * (Aᵀ * U)
        = B * (A * U)ᵀ * U := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B * Bᵀ * (Uᵀ * U) := by rw [hAU, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hU, Matrix.mul_one]
  have h4 : B * Uᵀ * (U * Bᵀ) = B * Bᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have htr : Matrix.trace (Mᵀ * M) = 0 := by
    have hMTM : Mᵀ * M = Uᵀ * A * (Aᵀ * U) - Uᵀ * A * (U * Bᵀ) -
        B * Uᵀ * (Aᵀ * U) + B * Uᵀ * (U * Bᵀ) := by
      simp only [M, transpose_sub, transpose_mul, transpose_transpose]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [hMTM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3, h4,
      Matrix.trace_mul_comm Bᵀ B]; ring
  have hsum : ∑ i : k, ∑ j : n, M j i * M j i = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply] using htr
  refine sub_eq_zero.mp (ext fun j i ↦ mul_self_eq_zero.mp ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (M y x)).mp hsum i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_self_nonneg (M y i)).mp hi j
    (Finset.mem_univ j)

private lemma invarianceGroup_of_skewPart_mul_eq {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : IsStarNormal A) {V : Matrix n k ℝ} (hV : Vᵀ * V = 1)
    {R : Matrix k k ℝ} (hR : R ∈ orthogonalGroup k ℝ) {B K : Matrix k k ℝ}
    (hAVR : A * (V * R) = (V * R) * B) (hskewV : skewPart A * V = V * K) (hK : Kᵀ = -K)
    (hskewB : skewPart B = K) : R ∈ invarianceGroup K := by
  have hVR : (V * R)ᵀ * (V * R) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V R, hV, Matrix.one_mul,
      t_mul_orth hR]
  have hAT := transpose_mul_eq_of_isStarNormal_of_mul_eq hA hVR hAVR
  have hskewVR : skewPart A * (V * R) = (V * R) * K := by
    rw [← hskewB, skewPart_eq_smul, skewPart_eq_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, hAVR, hAT]
  have hVTskew : Vᵀ * skewPart A = K * Vᵀ := by
    have htr := congrArg transpose hskewV
    rw [transpose_mul, transpose_mul, skewPart_t_eq, hK, Matrix.mul_neg, Matrix.neg_mul] at htr
    exact neg_inj.mp htr
  refine mem_invarianceGroup_iff_commute.mpr ⟨hR, ?_⟩
  calc R * K = Vᵀ * ((V * R) * K) := by simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    _ = (Vᵀ * skewPart A) * (V * R) := by rw [← hskewVR, Matrix.mul_assoc]
    _ = K * (Vᵀ * V) * R := by rw [hVTskew]; simp only [Matrix.mul_assoc]
    _ = K * R := by rw [hV, Matrix.mul_one]

private lemma symPart_comm_skewPart_of_isStarNormal {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : IsStarNormal M) : symPart M * skewPart M = skewPart M * symPart M := by
  have hMc := isStarNormal_real_iff.mp hM
  rw [symPart_eq_smul, skewPart_eq_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_add, hMc]
  ext i j; simp; ring

/-! ### 1. Distinct Nonzero Imaginary Parts (`§3.3`, `thm:distinct_singular_values`) -/

section DistinctSingularValues

/-- **Invariance-group inclusion for distinct nonzero imaginary parts (`§3.3`)**: if `b : ι → ℝ`
has nonzero entries with pairwise distinct absolute values, then `ig(skewDiagBlock b)` is contained
in `ig([[diagonal a, 0], [0, diagonal a]])`, and hence in `ig([[diagonal a, -diagonal b],
[diagonal b, diagonal a]])` via `invarianceGroup_inter_subset_add`. -/
theorem invarianceGroup_skewDiagBlock_subset_diagPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {b : ι → ℝ} (hb_ne : ∀ j : ι, b j ≠ 0)
    (hb_abs : Function.Injective fun j ↦ |b j|) :
    invarianceGroup (skewDiagBlock b) ⊆
        invarianceGroup (fromBlocks (diagonal a) 0 0 (diagonal a)) ∧
      invarianceGroup (skewDiagBlock b) ⊆
        invarianceGroup (fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a)) := by
  have hsub : invarianceGroup (skewDiagBlock b) ⊆
      invarianceGroup (fromBlocks (diagonal a) 0 0 (diagonal a)) := by
    intro R hR; have hR_orth := (mem_invarianceGroup_iff.mp hR).1
    rcases (mem_invarianceGroup_skewDiagBlock_iff hb_ne hb_abs).mp hR with ⟨Φ, rfl⟩
    refine mem_invarianceGroup_iff_commute.mpr ⟨hR_orth, ?_⟩
    change rotDiagBlock Φ * fromBlocks (diagonal a) 0 0 (diagonal a) =
      fromBlocks (diagonal a) 0 0 (diagonal a) * rotDiagBlock Φ
    rw [rotDiagBlock_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, diagonal_mul_diagonal]
    congr 1 <;> congr 1 <;> ext j <;> simp [mul_comm]
  refine ⟨hsub, fun R hR ↦ ?_⟩
  have hsum : fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a) =
      fromBlocks (diagonal a) 0 0 (diagonal a) + skewDiagBlock b := by
    rw [skewDiagBlock_def]; ext (i | i) (j | j) <;> simp [diagonal_apply]
  rw [hsum]; exact invarianceGroup_inter_subset_add _ _ ⟨hsub hR, hR⟩

/-- **Theorem `thm:distinct_singular_values` (`§3.3`, general block)**: for a normal matrix `A`
with RSD `(p, r, e, Q, lam, θ, μ)` and partition `ep : Fin m ⊕ Fin k ≃ Fin p` isolating `m`
distinct nonzero imaginary parts `bJ j = lam (ep (inl j)) * sin (θ (ep (inl j)))` disjoint from
`bI`, every `V ∈ St(n, 2m)` satisfying `skewPart A * V = V * skewDiagBlock bJ` satisfies
`A * V = V * S_{2m}`. -/
theorem mul_rsd_block_of_skewPart_mul_distinct {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p) {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hinj : Function.Injective fun j : Fin m ↦
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))))
    (hsep : ∀ (j : Fin m) (i : Fin k),
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) ≠
        lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))))
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V =
      V * skewDiagBlock (fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))))) :
    let aJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j)))
    let bJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j)))
    A * V = V * fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ) := by
  intro aJ bJ
  let S2m := fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)
  obtain ⟨R, hR, hAVR⟩ :=
    exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset e ep hQ hlam hθ hA hsep hV hskew
  have hR_ig_skew : R ∈ invarianceGroup (skewDiagBlock bJ) :=
    invarianceGroup_of_skewPart_mul_eq (isStarNormal_of_rsd e hQ hA) hV hR hAVR hskew
      (skewDiagBlock_t_eq bJ) (skewPart_fromBlocks_diag aJ bJ)
  have hbJ_pos : ∀ j : Fin m, 0 < bJ j := fun j ↦
    mul_pos (hlam (ep (Sum.inl j))) (Real.sin_pos_of_mem_Ioo (hθ (ep (Sum.inl j))))
  have hbJ_abs : Function.Injective fun j ↦ |bJ j| := fun j₁ j₂ hj ↦
    hinj (by simpa [abs_of_pos (hbJ_pos j₁), abs_of_pos (hbJ_pos j₂)] using hj)
  have hR_ig_S2m :=
    (invarianceGroup_skewDiagBlock_subset_diagPair aJ (fun j ↦ (hbJ_pos j).ne') hbJ_abs).2
      hR_ig_skew
  calc A * V = (A * V) * (R * Rᵀ) := by rw [mul_t_orth hR, Matrix.mul_one]
    _ = (A * (V * R)) * Rᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (R * S2m * Rᵀ) := by
        dsimp only [S2m, aJ, bJ] at hAVR ⊢; rw [hAVR]; simp only [Matrix.mul_assoc]
    _ = V * S2m := by rw [(mem_invarianceGroup_iff.mp hR_ig_S2m).2]

/-- **Theorem `thm:distinct_singular_values` (`§3.3`, full-dimension case)**: when
`2 * m = Fintype.card n` via `e_full : Fin m ⊕ Fin m ≃ n` (which forces `r = 0` and `k = 0`), any
`V : Matrix n n ℝ` with `Vᵀ * V = 1` and `skewPart A * V.submatrix id e_full =
V.submatrix id e_full * skewDiagBlock bJ` belongs to `orthogonalGroup n ℝ` and gives
`A = V * S_{2m}.submatrix e_full.symm e_full.symm * Vᵀ`. -/
theorem rsd_of_skewPart_mul_distinct_full {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (hpr : 2 * p + r = Fintype.card n)
    (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) (ep : Fin m ⊕ Fin k ≃ Fin p)
    (e_full : Fin m ⊕ Fin m ≃ n) {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hinj : Function.Injective fun j : Fin m ↦
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))))
    (hsep : ∀ (j : Fin m) (i : Fin k),
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) ≠
        lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))))
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V.submatrix id e_full = V.submatrix id e_full *
      skewDiagBlock (fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))))) :
    let aJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j)))
    let bJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j)))
    r = 0 ∧ k = 0 ∧ V ∈ orthogonalGroup n ℝ ∧
      A = V * (fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)).submatrix
        e_full.symm e_full.symm * Vᵀ := by
  intro aJ bJ
  have hcard_n : Fintype.card n = 2 * m := by
    simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using
      (Fintype.card_congr e_full).symm
  have hcard_p : m + k = p := by
    simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr ep
  have hV_orth : V ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff' _ _).mpr hV
  have hVsub : (V.submatrix id e_full)ᵀ * (V.submatrix id e_full) = 1 := by
    ext i j; simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hV (e_full i)) (e_full j)
  have hmul := mul_rsd_block_of_skewPart_mul_distinct e ep hQ hlam hθ hA hinj hsep hVsub hskew
  have hAV : A * V = V *
      (fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)).submatrix
        e_full.symm e_full.symm := by
    ext i x; have h1 := congrFun (congrFun hmul i) (e_full.symm x)
    have hL : (A * V.submatrix id e_full) i (e_full.symm x) = (A * V) i x := by
      simp [Matrix.mul_apply]
    have hR : (V.submatrix id e_full *
        fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)) i (e_full.symm x) =
        (V * (fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)).submatrix
          e_full.symm e_full.symm) i x := by
      simp only [Matrix.mul_apply, submatrix_apply, id_eq]
      simpa only [Equiv.symm_apply_apply] using e_full.sum_comp fun y ↦ V i y *
        fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)
          (e_full.symm y) (e_full.symm x)
    rw [← hL, ← hR]; dsimp only [aJ, bJ] at h1 ⊢; exact h1
  refine ⟨by omega, by omega, hV_orth, ?_⟩
  rw [← Matrix.mul_one A, ← mul_t_orth hV_orth, ← Matrix.mul_assoc, hAV]

end DistinctSingularValues

/-! ### 2. Repeated Nonzero Imaginary Parts (`§3.4`, `fig:venn_diagram`,
    `thm:equal_singular_values`) -/

section RepeatedSingularValues

/-- **Venn diagram inclusion (`fig:venn_diagram`, inner-to-right)**: for positive pairwise
distinct `σ_vec : ι → ℝ` and nonzero scalar `σ`,
`ig(skewDiagBlock σ_vec) ⊆ ig(σ • [[0, -1], [1, 0]])`. -/
theorem invarianceGroup_skewDiagBlock_subset_smul_symplecticJ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ_vec : ι → ℝ} (hpos : ∀ j : ι, 0 < σ_vec j)
    (hinj : Function.Injective σ_vec) {σ : ℝ} (hσ : σ ≠ 0) :
    invarianceGroup (skewDiagBlock σ_vec) ⊆ invarianceGroup (σ • fromBlocks 0 (-1) 1 0) := by
  intro R hR; have hR_orth := (mem_invarianceGroup_iff.mp hR).1
  have habs : Function.Injective fun j ↦ |σ_vec j| := fun j₁ j₂ hj ↦
    hinj (by simpa [abs_of_pos (hpos j₁), abs_of_pos (hpos j₂)] using hj)
  rcases (mem_invarianceGroup_skewDiagBlock_iff (fun j ↦ (hpos j).ne') habs).mp hR with
    ⟨Φ, rfl⟩
  rw [mem_invarianceGroup_smul_symplecticJ_iff hσ]
  refine ⟨hR_orth, ?_, ?_⟩ <;> ext i j
  · change rotDiagBlock Φ (Sum.inl i) (Sum.inl j) = rotDiagBlock Φ (Sum.inr i) (Sum.inr j); simp
  · change rotDiagBlock Φ (Sum.inr i) (Sum.inl j) =
      -rotDiagBlock Φ (Sum.inl i) (Sum.inr j); simp

/-- **Venn diagram inclusion (`fig:venn_diagram`, scalar `D_m = d₀ I_m`)**: if `d` is constant,
`ig(σ • [[0, -1], [1, 0]]) ⊆ ig([[diagonal d, 0], [0, diagonal d]])`. -/
theorem invarianceGroup_smul_symplecticJ_subset_const_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ d₀ : ℝ) {d : ι → ℝ} (hd : ∀ j : ι, d j = d₀) :
    invarianceGroup (σ • fromBlocks 0 (-1) 1 0) ⊆
      invarianceGroup (fromBlocks (diagonal d) 0 0 (diagonal d)) := by
  have hdiag : fromBlocks (diagonal d) 0 0 (diagonal d) =
      d₀ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij, hd]
  intro R hR; rw [hdiag, invarianceGroup_smul_one d₀]; exact (mem_invarianceGroup_iff.mp hR).1

/-- **Venn diagram non-inclusion (`fig:venn_diagram`, non-scalar `D_m`)**: whenever `d j₁ ≠ d j₂`,
an orthogonal coordinate swap `[[E, 0], [0, E]]` lies in `ig(σ • [[0, -1], [1, 0]])` but not in
`ig([[diagonal d, 0], [0, diagonal d]])`. -/
theorem not_invarianceGroup_smul_symplecticJ_subset_nonconst_diag {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : ℝ) {d : ι → ℝ} (hnonconst : ∃ j₁ j₂ : ι, d j₁ ≠ d j₂) :
    ¬ (invarianceGroup (σ • fromBlocks 0 (-1) 1 0) ⊆
        invarianceGroup (fromBlocks (diagonal d) 0 0 (diagonal d))) := by
  rcases hnonconst with ⟨j₁, j₂, hne⟩
  let sw : ι ≃ ι := Equiv.swap j₁ j₂
  let E : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = sw j then 1 else 0
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks E 0 0 E
  have hE_orth : E ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i k
    simp only [E, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (sw.symm i) (fun x _ hx ↦ by
        simp [show i ≠ sw x from fun eq ↦ hx (sw.symm_apply_eq.mpr eq).symm]) (by simp)]
    by_cases hik : i = k <;> simp [hik, eq_comm]
  have hR_orth : R ∈ orthogonalGroup (ι ⊕ ι) ℝ := by
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp [mul_t_orth hE_orth, fromBlocks_one]
  have hR_symp : R ∈ invarianceGroup (σ • fromBlocks 0 (-1) 1 0) := by
    refine mem_invarianceGroup_iff_commute.mpr ⟨hR_orth, ?_⟩
    change R * (σ • fromBlocks 0 (-1) 1 0) = (σ • fromBlocks 0 (-1) 1 0) * R
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; simp [R, fromBlocks_multiply]
  intro hsub
  have h00 := congrFun (congrFun (mem_invarianceGroup_iff.mp (hsub hR_symp)).2 (Sum.inl j₁))
    (Sum.inl j₁)
  have hblk : R * fromBlocks (diagonal d) 0 0 (diagonal d) * Rᵀ =
      fromBlocks (E * diagonal d * Eᵀ) 0 0 (E * diagonal d * Eᵀ) := by
    simp only [R, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  rw [hblk, fromBlocks_apply₁₁, Matrix.mul_apply] at h00
  simp only [mul_diagonal, transpose_apply, E, Matrix.of_apply,
    fromBlocks_apply₁₁, diagonal_apply_eq] at h00
  rw [Finset.sum_eq_single j₂ (fun y _ hy ↦ by
      simp [show j₁ ≠ sw y from fun eq ↦
        hy (sw.injective (eq.symm.trans (Equiv.swap_apply_right j₁ j₂).symm))])
    (by simp)] at h00
  simp only [sw, Equiv.swap_apply_right, ↓reduceIte, mul_one, one_mul] at h00
  exact hne h00.symm

/-- **Theorem `thm:equal_singular_values` (`§3.4`)**: for a normal matrix `A` with `m` complex
eigenvalues sharing imaginary part `σ > 0`, every `V ∈ St(n, 2m)` satisfying
`skewPart A * V = V * (σ • [[0, -1], [1, 0]])` yields blocks `E, F` with
`fromBlocks E (-F) F E ∈ O(2m)` and symmetric skew-Hamiltonian
`[Htilde, -Ωtilde; Ωtilde, Htilde]` where `Htilde = E * diagonal d * Eᵀ + F * diagonal d * Fᵀ`,
`Ωtilde = F * diagonal d * Eᵀ - E * diagonal d * Fᵀ`, and
`A * V = V * [[Htilde, -Ωtilde - σ I_m], [Ωtilde + σ I_m, Htilde]]`. -/
theorem exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p) {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} {σ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hσ : 0 < σ) (hJ : ∀ j : Fin m, lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))) ≠ σ)
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V = V * (σ • fromBlocks 0 (-1) 1 0)) :
    let d : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j)))
    ∃ E F Htilde Ωtilde : Matrix (Fin m) (Fin m) ℝ,
      fromBlocks E (-F) F E ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ ∧
      Htilde = E * diagonal d * Eᵀ + F * diagonal d * Fᵀ ∧
      Ωtilde = F * diagonal d * Eᵀ - E * diagonal d * Fᵀ ∧
      Htilde.IsSymm ∧ Ωtildeᵀ = -Ωtilde ∧
      IsSymmSkewHamiltonian (fromBlocks Htilde (-Ωtilde) Ωtilde Htilde) ∧
      A * V = V * fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde ∧
      Vᵀ * A * V = fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde := by
  intro d
  obtain ⟨-, R, hR, hAVR⟩ := exists_mem_orthogonalGroup_mul_of_skewPart_mul_const_symplectic
    e ep hQ hlam hθ hA hJ hI hV hskew
  let Jσ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := σ • fromBlocks 0 (-1) 1 0
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fromBlocks (diagonal d) (-(σ • 1)) (σ • 1) (diagonal d)
  have hdiag_σ : σ • (1 : Matrix (Fin m) (Fin m) ℝ) = diagonal (fun _ ↦ σ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hJσ_skew : Jσᵀ = -Jσ := by
    simp only [Jσ, transpose_smul, fromBlocks_transpose, transpose_zero, transpose_neg,
      transpose_one]
    ext (i | i) (j | j) <;> simp
  have hB_skew : skewPart B = Jσ := by
    rw [show B = fromBlocks (diagonal d) (-diagonal fun _ ↦ σ) (diagonal fun _ ↦ σ) (diagonal d)
      by simp [B, hdiag_σ], skewPart_fromBlocks_diag, skewDiagBlock_def, ← hdiag_σ]
    ext (i | i) (j | j) <;> simp [Jσ]
  have hR_ig : R ∈ invarianceGroup Jσ :=
    invarianceGroup_of_skewPart_mul_eq (isStarNormal_of_rsd e hQ hA) hV hR hAVR hskew hJσ_skew
      hB_skew
  rcases (mem_invarianceGroup_smul_symplecticJ_iff hσ.ne').mp hR_ig with ⟨-, h11, h21⟩
  let E : Matrix (Fin m) (Fin m) ℝ := R.toBlocks₁₁
  let F : Matrix (Fin m) (Fin m) ℝ := R.toBlocks₂₁
  have hR_blk : R = fromBlocks E (-F) F E := by
    conv_lhs => rw [← R.fromBlocks_toBlocks]
    rw [← h11, show R.toBlocks₁₂ = -F by simp [F, h21]]
  let Htilde : Matrix (Fin m) (Fin m) ℝ := E * diagonal d * Eᵀ + F * diagonal d * Fᵀ
  let Ωtilde : Matrix (Fin m) (Fin m) ℝ := F * diagonal d * Eᵀ - E * diagonal d * Fᵀ
  have hH_symm : Htilde.IsSymm := by
    rw [IsSymm]; simp only [Htilde, transpose_add, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hΩ_skew : Ωtildeᵀ = -Ωtilde := by
    simp only [Ωtilde, transpose_sub, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc, neg_sub]
  have hconj_sym : R * fromBlocks (diagonal d) 0 0 (diagonal d) * Rᵀ =
      fromBlocks Htilde (-Ωtilde) Ωtilde Htilde := by
    rw [hR_blk, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_neg, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Htilde, Ωtilde]
    congr 1
    · abel
    · rw [add_comm]
  have hB_split : B = fromBlocks (diagonal d) 0 0 (diagonal d) + Jσ := by
    ext (i | i) (j | j) <;> simp [B, Jσ, diagonal_apply]
  have hconj_B : R * B * Rᵀ = fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde := by
    rw [hB_split, Matrix.mul_add, Matrix.add_mul, hconj_sym, (mem_invarianceGroup_iff.mp hR_ig).2]
    ext (i | i) (j | j) <;> simp [Jσ, sub_eq_add_neg]
  have hAV : A * V = V * fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde := by
    calc A * V = (A * V) * (R * Rᵀ) := by rw [mul_t_orth hR, Matrix.mul_one]
      _ = (A * (V * R)) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (R * B * Rᵀ) := by
          dsimp only [B, d] at hAVR ⊢; rw [hAVR]; simp only [Matrix.mul_assoc]
      _ = V * fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde := by rw [hconj_B]
  exact ⟨E, F, Htilde, Ωtilde, hR_blk ▸ hR, rfl, rfl, hH_symm, hΩ_skew,
    isSymmSkewHamiltonian_fromBlocks hH_symm hΩ_skew, hAV,
    by rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul]⟩

/-- **Scalar multiplicity subproblem (`§3.4` Item 1)**: when `D_m = d₀ • 1` and
`fromBlocks E (-F) F E ∈ O(2m)`, we have `Htilde = d₀ • 1` and `Ωtilde = 0`. -/
theorem eq_smul_one_of_symmSkewHamiltonian_const_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E F : Matrix ι ι ℝ} (hR : fromBlocks E (-F) F E ∈ orthogonalGroup (ι ⊕ ι) ℝ)
    {d : ι → ℝ} {d₀ : ℝ} (hd : ∀ j : ι, d j = d₀) :
    E * diagonal d * Eᵀ + F * diagonal d * Fᵀ = d₀ • 1 ∧
      F * diagonal d * Eᵀ - E * diagonal d * Fᵀ = 0 := by
  have hdiag : diagonal d = d₀ • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, hd]
  have hRRT := mul_t_orth hR
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hRRT
  rcases hRRT with ⟨h11, -, h21, -⟩
  simp only [transpose_neg, Matrix.mul_neg, neg_mul, neg_neg] at h11 h21
  refine ⟨?_, ?_⟩
  · simp [hdiag, ← smul_add, h11]
  · simp [hdiag, ← smul_sub,
      show F * Eᵀ - E * Fᵀ = 0 by rw [sub_eq_add_neg]; simpa [add_comm] using h21]

/-- **Scalar multiplicity case of `thm:equal_singular_values` (`R = I_{2m}`)**: when `d j = d₀` is
constant, `A * V = V * [[d₀ I_m, -σ I_m], [σ I_m, d₀ I_m]]` directly with `R = 1`. -/
theorem mul_const_block_of_skewPart_mul_const_symplectic
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p) {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    {σ d₀ : ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hσ : 0 < σ) (hJ : ∀ j : Fin m, lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))) ≠ σ)
    (hd : ∀ j : Fin m, lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j))) = d₀)
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V = V * (σ • fromBlocks 0 (-1) 1 0)) :
    A * V = V * fromBlocks (d₀ • 1) (-(σ • 1)) (σ • 1) (d₀ • 1) ∧
      Vᵀ * A * V = fromBlocks (d₀ • 1) (-(σ • 1)) (σ • 1) (d₀ • 1) := by
  obtain ⟨E, F, Htilde, Ωtilde, hR, hH_eq, hΩ_eq, -, -, -, hAV, hVTAV⟩ :=
    exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic e ep hQ hlam hθ hA hσ hJ hI hV hskew
  rcases eq_smul_one_of_symmSkewHamiltonian_const_diag hR hd with ⟨hH0, hΩ0⟩
  rw [hH_eq, hH0, hΩ_eq, hΩ0, neg_zero, zero_sub, zero_add] at hAV hVTAV; exact ⟨hAV, hVTAV⟩

/-- **Multiplicity subproblem solver (`eq:subproblem_of_multiplicity`)**: given
`Vᵀ * A * V = [[Htilde, -Ωtilde - σ I_m], [Ωtilde + σ I_m, Htilde]]`, any ortho-symplectic
eigenvalue decomposition
`[[Htilde, -Ωtilde], [Ωtilde, Htilde]] = R * [[diagonal d', 0], [0, diagonal d']] * Rᵀ`
solves `Vᵀ * A * V = R * [[diagonal d', -σ I_m], [σ I_m, diagonal d']] * Rᵀ` and
`A * (V * R) = (V * R) * [[diagonal d', -σ I_m], [σ I_m, diagonal d']]`. -/
theorem solve_multiplicity_subproblem_of_orthoSymplectic_evd
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {V : Matrix n (m ⊕ m) ℝ} {R : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    {Htilde Ωtilde : Matrix m m ℝ} {d' : m → ℝ} {σ : ℝ} (hV : Vᵀ * V = 1)
    (hAV : A * V = V * fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde)
    (hR_orth : R ∈ orthogonalGroup (m ⊕ m) ℝ)
    (hR_symp : R * fromBlocks 0 (-1) 1 0 * Rᵀ = fromBlocks 0 (-1) 1 0)
    (hEVD : fromBlocks Htilde (-Ωtilde) Ωtilde Htilde =
      R * fromBlocks (diagonal d') 0 0 (diagonal d') * Rᵀ) :
    Vᵀ * A * V = R * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') * Rᵀ ∧
      A * (V * R) = (V * R) * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') := by
  have hVTAV : Vᵀ * A * V = fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hsum1 : fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde =
      fromBlocks Htilde (-Ωtilde) Ωtilde Htilde + σ • fromBlocks 0 (-1) 1 0 := by
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg]
  have hsum2 : fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') =
      fromBlocks (diagonal d') 0 0 (diagonal d') + σ • fromBlocks 0 (-1) 1 0 := by
    ext (i | i) (j | j) <;> simp [diagonal_apply]
  have hsub : Vᵀ * A * V = R * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') * Rᵀ := by
    rw [hVTAV, hsum1, hEVD, hsum2, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hR_symp]
  refine ⟨hsub, ?_⟩
  calc A * (V * R) = V * (Vᵀ * A * V) * R := by rw [← Matrix.mul_assoc, hAV, hVTAV]
    _ = (V * R) * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') * (Rᵀ * R) := by
        rw [hsub]; simp only [Matrix.mul_assoc]
    _ = (V * R) * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') := by
        rw [t_mul_orth hR_orth, Matrix.mul_one]

/-- **Lanczos tridiagonalization route (`eq:skew_hamiltonian`)**: given a symmetric Lanczos block
reduction `fromBlocks Htilde (-Ωtilde) Ωtilde Htilde = Y * fromBlocks T_m 0 0 T_m * Yᵀ` with
ortho-symplectic `Y` and symmetric `T_m`, solving the `m × m` symmetric EVD
`T_m = Z * diagonal d' * Zᵀ` produces `R = Y * fromBlocks Z 0 0 Z` solving
`eq:subproblem_of_multiplicity`. -/
theorem solve_multiplicity_subproblem_of_lanczos_tridiag
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {V : Matrix n (m ⊕ m) ℝ} {Htilde Ωtilde T_m : Matrix m m ℝ}
    {Y : Matrix (m ⊕ m) (m ⊕ m) ℝ} {σ : ℝ} (hV : Vᵀ * V = 1)
    (hAV : A * V = V * fromBlocks Htilde (-Ωtilde - σ • 1) (Ωtilde + σ • 1) Htilde)
    (hY_orth : Y ∈ orthogonalGroup (m ⊕ m) ℝ)
    (hY_symp : Y * fromBlocks 0 (-1) 1 0 * Yᵀ = fromBlocks 0 (-1) 1 0)
    (hT_symm : T_m.IsSymm)
    (hY_tri : fromBlocks Htilde (-Ωtilde) Ωtilde Htilde = Y * fromBlocks T_m 0 0 T_m * Yᵀ) :
    ∃ Z ∈ orthogonalGroup m ℝ, ∃ d' : m → ℝ,
      let R := Y * fromBlocks Z 0 0 Z
      T_m = Z * diagonal d' * Zᵀ ∧ R ∈ orthogonalGroup (m ⊕ m) ℝ ∧
      R * fromBlocks 0 (-1) 1 0 * Rᵀ = fromBlocks 0 (-1) 1 0 ∧
      Vᵀ * A * V = R * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') * Rᵀ ∧
      A * (V * R) = (V * R) * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') := by
  obtain ⟨Z, hZ_orth, d', hT_evd, hR_orth, hR_symp, hEVD⟩ :=
    exists_orthoSymplectic_evd_of_block_tridiag hY_orth hY_symp hT_symm hY_tri
  obtain ⟨h1, h2⟩ := solve_multiplicity_subproblem_of_orthoSymplectic_evd
    (R := Y * fromBlocks Z 0 0 Z) (Htilde := Htilde) (Ωtilde := Ωtilde)
    hV hAV hR_orth hR_symp hEVD
  exact ⟨Z, hZ_orth, d', hT_evd, hR_orth, hR_symp, h1, h2⟩

/-- **Existence of an ortho-symplectic solution to `eq:subproblem_of_multiplicity`**: combining
`thm:equal_singular_values` with `isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd`. -/
theorem exists_subproblem_evd_of_symmSkewHamiltonian
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p) {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} {σ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hσ : 0 < σ) (hJ : ∀ j : Fin m, lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))) ≠ σ)
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V = V * (σ • fromBlocks 0 (-1) 1 0)) :
    ∃ (Htilde Ωtilde : Matrix (Fin m) (Fin m) ℝ)
      (R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (d' : Fin m → ℝ),
      IsSymmSkewHamiltonian (fromBlocks Htilde (-Ωtilde) Ωtilde Htilde) ∧
      R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ ∧
      R * fromBlocks 0 (-1) 1 0 * Rᵀ = fromBlocks 0 (-1) 1 0 ∧
      Vᵀ * A * V = R * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') * Rᵀ ∧
      A * (V * R) = (V * R) * fromBlocks (diagonal d') (-(σ • 1)) (σ • 1) (diagonal d') := by
  obtain ⟨-, -, Htilde, Ωtilde, -, -, -, -, -, hssh, hAV, -⟩ :=
    exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic
      e ep hQ hlam hθ hA hσ hJ hI hV hskew
  obtain ⟨R, hR_orth, hR_symp, d', hEVD⟩ :=
    isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mp hssh
  obtain ⟨hsub, hAVR⟩ := solve_multiplicity_subproblem_of_orthoSymplectic_evd
    (R := R) (Htilde := Htilde) (Ωtilde := Ωtilde) hV hAV hR_orth hR_symp hEVD
  exact ⟨Htilde, Ωtilde, R, d', hssh, hR_orth, hR_symp, hsub, hAVR⟩

end RepeatedSingularValues

/-! ### 3. The Real Eigenvalues (`§3.5`, `thm:real_eigenvalues`) -/

section RealEigenvalues

/-- **Theorem `thm:real_eigenvalues` (`§3.5`)**: for every normal matrix `A` with RSD
`(p, r, e, Q, lam, θ, μ)` and every `V : Matrix n (Fin r) ℝ` with `Vᵀ * V = 1` and
`skewPart A * V = 0`, the matrix `H := Vᵀ * A * V` is symmetric, satisfies `A * V = V * H`, and
admits `Rbreve ∈ O(r)` with `H = Rbreve * diagonal μ * Rbreveᵀ`. -/
theorem mul_symm_of_skewPart_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q : Matrix n n ℝ}
    {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    {V : Matrix n (Fin r) ℝ} (hV : Vᵀ * V = 1) (hskew : skewPart A * V = 0) :
    ∃ Rbreve ∈ orthogonalGroup (Fin r) ℝ, Vᵀ * A * V = Rbreve * diagonal μ * Rbreveᵀ ∧
      (Vᵀ * A * V).IsSymm ∧ A * V = V * (Vᵀ * A * V) := by
  obtain ⟨Rbreve, hRbreve, hAVR⟩ :=
    exists_mem_orthogonalGroup_mul_diagonal_of_skewPart_mul_eq_zero e hQ hlam hθ hA hV hskew
  have hAV : A * V = V * (Rbreve * diagonal μ * Rbreveᵀ) := by
    calc A * V = (A * V) * (Rbreve * Rbreveᵀ) := by rw [mul_t_orth hRbreve, Matrix.mul_one]
      _ = (A * (V * Rbreve)) * Rbreveᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Rbreve * diagonal μ * Rbreveᵀ) := by rw [hAVR]; simp only [Matrix.mul_assoc]
  have hH_eq : Vᵀ * A * V = Rbreve * diagonal μ * Rbreveᵀ := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hH_symm : (Vᵀ * A * V).IsSymm := by
    rw [IsSymm, hH_eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  exact ⟨Rbreve, hRbreve, hH_eq, hH_symm, by rw [← hH_eq] at hAV; exact hAV⟩

/-- **`r = 1` triviality remark (`§3.6`)**: for `r = 1`, any `H : Matrix (Fin 1) (Fin 1) ℝ` is
already diagonal (`H = 1 * diagonal (fun _ ↦ H 0 0) * 1ᵀ`), so `Rbreve = 1` suffices in Step 7. -/
theorem symm_evd_fin_one_trivial {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {V : Matrix n (Fin 1) ℝ} {H : Matrix (Fin 1) (Fin 1) ℝ} (hAV : A * V = V * H) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ orthogonalGroup (Fin 1) ℝ ∧
      H = (1 : Matrix (Fin 1) (Fin 1) ℝ) * diagonal (fun _ ↦ H 0 0) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ ∧
      A * (V * (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        (V * (1 : Matrix (Fin 1) (Fin 1) ℝ)) * diagonal (fun _ ↦ H 0 0) := by
  have hH : H = diagonal (fun _ ↦ H 0 0) := by ext i j; fin_cases i; fin_cases j; simp
  exact ⟨one_mem _, by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, ← hH],
    by simpa [Matrix.mul_one, ← hH] using hAV⟩

end RealEigenvalues

end Papers.arxiv_2410_12421
