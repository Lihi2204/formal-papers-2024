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

public import Papers.arxiv_2410_12421.NormalSchurAssembly

/-!
# Eigenvalue Decomposition by the Symmetric Part (`§3.7`, Drawbacks 1–4)

Formalization of Section `§3.7` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
general multiplicity-`1` and even-multiplicity theorems (`symPart A`), an explicit `4 × 4`
normal witness with `symPart A = 1` (Drawbacks 1–3), and the strict invariance-group inclusion
`SO(2) ⊊ O(2)` (Drawback 4).

## Main declarations

* `Papers.arxiv_2410_12421.symPart_charpoly_of_realNormalSchur`,
  `Papers.arxiv_2410_12421.symPart_multiplicity_one_is_real_eigenvector`,
  `Papers.arxiv_2410_12421.symPart_drawback_witness_fin4`,
  `Papers.arxiv_2410_12421.invarianceGroup_planarRotScaleBlock_ssubset_symPart`.

## Source correspondence (`ELA9957.tex`, Section `§3.7`)

- Drawbacks 1–4 (`§3.7`): `symPart_charpoly_of_realNormalSchur`,
  `symPart_multiplicity_one_is_real_eigenvector`, `symPart_drawback_witness_fin4`,
  `invarianceGroup_planarRotScaleBlock_ssubset_symPart`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix Polynomial
open scoped Matrix

/-! ### Private Symmetric- and Skew-Part Helpers -/

private lemma t_mul_orth {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ

private lemma isStarNormal_real_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ :=
  ⟨fun h ↦ by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h.star_comm_self,
   fun h ↦ ⟨by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h⟩⟩

private lemma symPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := by ext i j; simp [symPart_apply]

private lemma skewPart_eq_smul {m : Type*} (M : Matrix m m ℝ) :
    skewPart M = (2 : ℝ)⁻¹ • (M - Mᵀ) := by ext i j; simp [skewPart_apply]

private lemma symPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ) (M : Matrix m m ℝ) :
    symPart (Q * M * Qᵀ) = Q * symPart M * Qᵀ := by
  simp only [symPart_eq_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma skewPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ)
    (M : Matrix m m ℝ) : skewPart (Q * M * Qᵀ) = Q * skewPart M * Qᵀ := by
  simp only [skewPart_eq_smul, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private lemma symPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    symPart (M.submatrix e e) = (symPart M).submatrix e e := by ext i j; simp [symPart_apply]

private lemma skewPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    skewPart (M.submatrix e e) = (skewPart M).submatrix e e := by ext i j; simp [skewPart_apply]

/-! ### Eigenvalue Decomposition by the Symmetric Part (`§3.7`, Drawbacks 1–4) -/

section SymmetricPartDrawbacks

/-- **Drawback 3 (`§3.7`)**: for any normal matrix `A` with RSD `(p, r, e, Q, lam, θ, μ)`,
`(symPart A).charpoly = (∏ k, (X - C (μ k))) * ∏ j, (X - C (lam j * cos (θ j))) ^ 2`, so every
complex-pair real part `lam j * cos (θ j)` has multiplicity at least `2` in
`(symPart A).charpoly`. -/
theorem symPart_charpoly_of_realNormalSchur {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    (symPart A).charpoly =
      (∏ k : Fin r, (X - C (μ k))) * ∏ j : Fin p, ((X - C (lam j * Real.cos (θ j))) ^ 2) ∧
    ∀ j : Fin p, 2 ≤ (symPart A).charpoly.roots.count (lam j * Real.cos (θ j)) := by
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  have hsym : symPart A = Q * (realNormalSchurBlock a 0 μ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, symPart_conj_left, symPart_submatrix, realNormalSchurBlock_symPart]
  have hchar : (symPart A).charpoly =
      (∏ k : Fin r, (X - C (μ k))) * ∏ j : Fin p, ((X - C (a j)) ^ 2) := by
    calc (symPart A).charpoly
        = (Q * ((realNormalSchurBlock a 0 μ).submatrix e.symm e.symm * Qᵀ)).charpoly := by
          rw [hsym, Matrix.mul_assoc]
      _ = ((realNormalSchurBlock a 0 μ).submatrix e.symm e.symm * Qᵀ * Q).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = (realNormalSchurBlock a 0 μ).charpoly := by
          rw [Matrix.mul_assoc, t_mul_orth hQ, Matrix.mul_one]
          exact Matrix.charpoly_reindex e (realNormalSchurBlock a 0 μ)
      _ = (∏ k : Fin r, (X - C (μ k))) * ∏ j : Fin p, ((X - C (a j)) ^ 2) := by
          rw [realNormalSchurBlock_charpoly]; simp
  refine ⟨hchar, fun j ↦ ?_⟩
  have hne1 : (∏ k : Fin r, (X - C (μ k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  have hne2 : (∏ i : Fin p, ((X - C (a i)) ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero _)
  have hne_er : (∏ i ∈ Finset.univ.erase j, ((X - C (a i)) ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero _)
  rw [hchar, roots_mul (mul_ne_zero hne1 hne2),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    roots_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero _)) hne_er),
    roots_pow _ 2, roots_X_sub_C]
  change 2 ≤ Multiset.count (a j) _
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton]
  simp; omega

/-- **Drawback 1 exception (`§3.7`)**: if an eigenvalue `ν` of `symPart A` has algebraic
multiplicity `1` in `(symPart A).charpoly`, then `ν` cannot be the real part of any complex
eigenvalue, and every `ν`-eigenvector of `symPart A` satisfies `skewPart A *ᵥ v = 0` and
`A *ᵥ v = ν • v`. -/
theorem symPart_multiplicity_one_is_real_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    {ν : ℝ} (hcnt : (symPart A).charpoly.roots.count ν = 1) :
    (∀ j : Fin p, lam j * Real.cos (θ j) ≠ ν) ∧ (∃! k : Fin r, μ k = ν) ∧
    ∀ v : n → ℝ, symPart A *ᵥ v = ν • v → skewPart A *ᵥ v = 0 ∧ A *ᵥ v = ν • v := by
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  obtain ⟨hchar, htwo⟩ := symPart_charpoly_of_realNormalSchur e hQ hA
  have ha_ne : ∀ j : Fin p, a j ≠ ν := fun j heq ↦ by
    have h2 := htwo j; change lam j * Real.cos (θ j) = ν at heq; rw [heq, hcnt] at h2; omega
  have hprod_ne : (∏ k : Fin r, (X - C (μ k))) * ∏ j : Fin p, ((X - C (a j)) ^ 2) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero _))
  have hroots_right : (∏ j : Fin p, ((X - C (a j)) ^ 2)).roots.count ν = 0 := by
    rw [Multiset.count_eq_zero]; intro hmem
    have hev := isRoot_of_mem_roots hmem
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨j, _, hj⟩
    simp only [eval_pow, eval_sub, eval_X, eval_C] at hj
    exact ha_ne j (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hj)).symm
  have hlin_cnt : (∏ k : Fin r, (X - C (μ k))).roots.count ν = 1 := by
    rwa [hchar, roots_mul hprod_ne, Multiset.count_add, hroots_right, add_zero] at hcnt
  have hlin_roots : (∏ k : Fin r, (X - C (μ k))).roots = Multiset.map μ Finset.univ.val := by
    rw [show (∏ k : Fin r, (X - C (μ k))) = ((Finset.univ.val.map μ).map fun c ↦ X - C c).prod
      from by rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  have hk_uniq : ∃! k : Fin r, μ k = ν := by
    have hcard : (Finset.univ.filter fun k : Fin r ↦ μ k = ν).card = 1 := by
      rw [hlin_roots, Multiset.count_map] at hlin_cnt
      rw [Finset.card_def, Finset.filter_val]
      simpa [eq_comm] using hlin_cnt
    rcases Finset.card_eq_one.mp hcard with ⟨k₀, hk₀⟩
    have hmem : k₀ ∈ Finset.univ.filter (fun k : Fin r ↦ μ k = ν) := by
      rw [hk₀]; exact Finset.mem_singleton_self k₀
    refine ⟨k₀, (Finset.mem_filter.mp hmem).2, fun k hk ↦ ?_⟩
    exact Finset.mem_singleton.mp (hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  refine ⟨ha_ne, hk_uniq, fun v hv ↦ ?_⟩
  have hsym : symPart A = Q * (realNormalSchurBlock a 0 μ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, symPart_conj_left, symPart_submatrix, realNormalSchurBlock_symPart]
  have hskewA : skewPart A = Q * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, skewPart_conj_left, skewPart_submatrix, realNormalSchurBlock_skewPart]
  let w : Fin p ⊕ Fin r ⊕ Fin p → ℝ := fun x ↦ (Qᵀ *ᵥ v) (e x)
  have hsym_w : realNormalSchurBlock a 0 μ *ᵥ w = ν • w := by
    have hv' := congrArg (Qᵀ *ᵥ ·) hv
    rw [mulVec_smul, hsym, Matrix.mul_assoc Q _ Qᵀ, mulVec_mulVec, ← Matrix.mul_assoc Qᵀ Q,
      t_mul_orth hQ, Matrix.one_mul, ← mulVec_mulVec] at hv'
    ext x
    have hsub : ((realNormalSchurBlock a 0 μ).submatrix e.symm e.symm *ᵥ (Qᵀ *ᵥ v)) (e x) =
        (realNormalSchurBlock a 0 μ *ᵥ w) x := by
      simp only [mulVec, dotProduct, submatrix_apply, ← e.sum_comp, Equiv.symm_apply_apply, w]
    rw [← hsub]; exact congrFun hv' (e x)
  have hw_inl : ∀ j : Fin p, w (Sum.inl j) = 0 := fun j ↦ by
    have hx := congrFun hsym_w (Sum.inl j)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, realNormalSchurBlock_inl_inl,
      realNormalSchurBlock_inl_inr_inl, realNormalSchurBlock_inl_inr_inr, diagonal_apply,
      Pi.zero_apply, ite_self, neg_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Pi.smul_apply, smul_eq_mul] at hx
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)] at hx
    simp only [↓reduceIte] at hx
    exact (mul_eq_zero.mp (show (a j - ν) * w (Sum.inl j) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (ha_ne j))
  have hw_inr : ∀ j : Fin p, w (Sum.inr (Sum.inr j)) = 0 := fun j ↦ by
    have hx := congrFun hsym_w (Sum.inr (Sum.inr j))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, realNormalSchurBlock_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply,
      Pi.zero_apply, ite_self, zero_mul, Finset.sum_const_zero, zero_add,
      Pi.smul_apply, smul_eq_mul] at hx
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)] at hx
    simp only [↓reduceIte] at hx
    exact (mul_eq_zero.mp (show (a j - ν) * w (Sum.inr (Sum.inr j)) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (ha_ne j))
  have hskew_w : realNormalSchurBlock 0 b 0 *ᵥ w = 0 := by
    ext (j | k | j) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, hw_inl, hw_inr]
  have hskew_v : skewPart A *ᵥ v = 0 := by
    rw [hskewA, Matrix.mul_assoc Q _ Qᵀ, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [show (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm *ᵥ (Qᵀ *ᵥ v) = 0 from by
      ext y; simpa [mulVec, dotProduct, w, ← e.sum_comp] using congrFun hskew_w (e.symm y),
      mulVec_zero]
  exact ⟨hskew_v, by rw [← symPart_add_skewPart A, add_mulVec, hv, hskew_v, add_zero]⟩

/-- **Drawbacks 1 & 2 (`§3.7`)**: the `4 × 4` normal matrix `A` with real eigenvalues `1, 1` and
complex conjugate eigenvalues `1 ± i` satisfies `symPart A = 1`, so any `V ∈ O(4)` diagonalizes
`symPart A` (e.g., permuting coordinates `1` and `2` leaves `Vᵀ * symPart A * V = 1` while
`Vᵀ * A * V` fails to decouple the real and complex blocks), whereas `ker(skewPart A)` isolates the
`2D` real `1`-eigenspace. -/
theorem symPart_drawback_witness_fin4 :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let V_mix : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
    IsStarNormal A ∧ symPart A = 1 ∧ A.charpoly.roots = {1, 1} ∧
    (A.map Complex.ofReal).charpoly.roots = {1, 1, 1 + Complex.I, 1 - Complex.I} ∧
    V_mix ∈ orthogonalGroup (Fin 4) ℝ ∧ V_mixᵀ * symPart A * V_mix = 1 ∧
    (V_mixᵀ * A * V_mix) 0 2 ≠ 0 ∧
    ∀ v : Fin 4 → ℝ, (skewPart A *ᵥ v = 0 ↔ v 0 = 0 ∧ v 1 = 0) ∧
      (skewPart A *ᵥ v = 0 → A *ᵥ v = (1 : ℝ) • v) := by
  intro A V_mix
  have hnorm : IsStarNormal A := by
    rw [isStarNormal_real_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hsym : symPart A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, symPart_apply] <;> norm_num
  let e4 : Fin 1 ⊕ Fin 2 ⊕ Fin 1 ≃ Fin 4 :=
    { toFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun k ↦ ⟨k.1 + 2, by omega⟩) (fun _ ↦ 1))
      invFun := ![Sum.inl 0, Sum.inr (Sum.inr 0), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1)]
      left_inv := by
        rintro (i | k | i)
        · fin_cases i; rfl
        · fin_cases k <;> rfl
        · fin_cases i; rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  have hA_blk : A = (realNormalSchurBlock (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 2 ↦ 1)).submatrix e4.symm e4.symm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e4]
  have hroots_r : A.charpoly.roots = {1, 1} := by
    rw [show A.charpoly = (realNormalSchurBlock (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 2 ↦ 1)).charpoly from by rw [hA_blk]; exact Matrix.charpoly_reindex e4 _,
      realNormalSchurBlock_roots_eq _ _ _ (fun _ ↦ one_ne_zero)]; rfl
  have hroots_c : (A.map Complex.ofReal).charpoly.roots =
      {1, 1, 1 + Complex.I, 1 - Complex.I} := by
    have hre : A.map Complex.ofReal = reindex e4 e4 ((realNormalSchurBlock (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ 1) (fun _ : Fin 2 ↦ 1)).map Complex.ofReal) := by ext i j; simp [hA_blk]
    rw [hre, Matrix.charpoly_reindex, realNormalSchurBlock_map_ofReal_roots_eq]
    simp [Fin.univ_succ, Multiset.insert_eq_cons]
  have hV_orth : V_mix ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_mix, Matrix.mul_apply, Fin.sum_univ_four]
  have hmix_ne : (V_mixᵀ * A * V_mix) 0 2 ≠ 0 := by
    rw [show (V_mixᵀ * A * V_mix) 0 2 = -1 by simp [V_mix, A, Matrix.mul_apply, Fin.sum_univ_four]]
    norm_num
  have hskew : ∀ v : Fin 4 → ℝ, (skewPart A *ᵥ v = 0 ↔ v 0 = 0 ∧ v 1 = 0) ∧
      (skewPart A *ᵥ v = 0 → A *ᵥ v = (1 : ℝ) • v) := fun v ↦ by
    have hiff : skewPart A *ᵥ v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := ⟨fun hv ↦ by
      have h0 := congrFun hv 0; have h1 := congrFun hv 1
      simp only [A, skewPart_apply, mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
      norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
      fun ⟨hv0, hv1⟩ ↦ by ext i; fin_cases i <;> simp [A, skewPart_apply, mulVec, dotProduct,
        Fin.sum_univ_four, hv0, hv1]⟩
    refine ⟨hiff, fun hv ↦ ?_⟩; rcases hiff.mp hv with ⟨hv0, hv1⟩
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1]
  exact ⟨hnorm, hsym, hroots_r, hroots_c, hV_orth,
    by rw [hsym, Matrix.mul_one, t_mul_orth hV_orth], hmix_ne, hskew⟩

/-- **Drawback 4 (`§3.7`)**: for every `2 × 2` complex real-Schur block
`planarRotScaleBlock lam θ` with `lam * sin θ ≠ 0`, `ig(planarRotScaleBlock lam θ) = SO(2)` is
strictly contained in `O(2) = ig(symPart (planarRotScaleBlock lam θ))`, as witnessed by the
reflection `diag(1, -1) ∈ O(2) \ SO(2)`. -/
theorem invarianceGroup_planarRotScaleBlock_ssubset_symPart {lam θ : ℝ}
    (hb : lam * Real.sin θ ≠ 0) :
    invarianceGroup (planarRotScaleBlock lam θ) =
        (specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
    invarianceGroup (symPart (planarRotScaleBlock lam θ)) =
        (orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
    invarianceGroup (planarRotScaleBlock lam θ) ⊂
        invarianceGroup (symPart (planarRotScaleBlock lam θ)) ∧
    let R_refl : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    R_refl ∈ invarianceGroup (symPart (planarRotScaleBlock lam θ)) ∧
      R_refl ∉ invarianceGroup (planarRotScaleBlock lam θ) := by
  have hsym : symPart (planarRotScaleBlock lam θ) =
      (lam * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symPart_apply] <;> ring
  have hig_l := invarianceGroup_planarRotScaleBlock hb
  have hig_r : invarianceGroup (symPart (planarRotScaleBlock lam θ)) =
      (orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hsym, invarianceGroup_smul_one]
  let R_refl : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
  have hR_orth : R_refl ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_refl, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_not_so :
      R_refl ∉ (specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [SetLike.mem_coe, mem_specialOrthogonalGroup_iff,
      show R_refl.det = -1 by simp [R_refl, det_diagonal, Fin.prod_univ_two]]
    norm_num
  have hsub : invarianceGroup (planarRotScaleBlock lam θ) ⊆
      invarianceGroup (symPart (planarRotScaleBlock lam θ)) := fun Q hQ ↦ by
    rw [hig_l, SetLike.mem_coe, mem_specialOrthogonalGroup_iff] at hQ
    rw [hig_r, SetLike.mem_coe]; exact hQ.1
  exact ⟨hig_l, hig_r,
    ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hR_not_so (hig_l ▸ heq ▸ hig_r.symm ▸ hR_orth)⟩,
    hig_r ▸ hR_orth, hig_l ▸ hR_not_so⟩

end SymmetricPartDrawbacks

end Papers.arxiv_2410_12421
