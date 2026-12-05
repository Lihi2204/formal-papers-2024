module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_06834.ChangeOfBasis
public import Papers.arxiv_2407_06834.GramPerturbation

/-!
# Unitary Gram–Schmidt Representation and Fast Cumulative-Sum Actions

This module formalizes under standard Lean axioms the unitary Gram–Schmidt basis `U(v)`, matrix
factorization, and `O(n)` cumulative-sum matrix-vector actions from Section 4.1 of
Miniguano-Trujillo, Pearson, and Goddard (`arXiv:2407.06834v2`),
uniformly over `[RCLike 𝕜]`:

1. **Gram–Schmidt basis and coordinate determinant recovery**:
   `orthogonalBasisVec`, `det_gsPerturbBase_hermitianBasisMatrix_eq`,
   `star_orthogonalBasisVec_dotProduct_self`, `orthogonalBasisVec_eq_gramSchmidt`, and Euclidean
   normalization `inv_norm_smul_orthogonalBasisVec_eq_unitaryBasisCol`.
2. **Unitary matrix `U(v)` and fast `O(n)` actions**:
   `unitaryBasisCol`, `unitaryVecA`, `unitaryVecB`, `unitaryBasisMatrix`, two-sided unitarity
   `unitaryBasisMatrix_mem_unitaryGroup`, factorization via `upperOnesBlock`, shifted cumulative
   sums `scsUp` and `scsDown`, and fast `O(n)` matrix-vector actions for `U` and `Uᴴ`.

## Main declarations

* `Papers.arxiv_2407_06834.orthogonalBasisVec`, `Papers.arxiv_2407_06834.unitaryBasisCol`,
  `Papers.arxiv_2407_06834.unitaryVecA`, `Papers.arxiv_2407_06834.unitaryVecB`,
  `Papers.arxiv_2407_06834.unitaryBasisMatrix`
* `Papers.arxiv_2407_06834.upperOnesBlock`, `Papers.arxiv_2407_06834.scsUp`,
  `Papers.arxiv_2407_06834.scsDown`

## Source correspondence

* `\label{eq:Det_GS_Part_1}` (`ex_article.tex:930–974`):
  `det_gsPerturbBase_hermitianBasisMatrix_eq`, `orthogonalBasisVec`,
  `orthogonalBasisVec_eq_gramSchmidt`.
* `\label{eq:UnitaryGeneralForm}` (`ex_article.tex:975–1115`): `unitaryBasisMatrix`,
  `conjTranspose_mul_unitaryBasisMatrix`, `unitaryBasisMatrix_mem_unitaryGroup`,
  `unitaryBasisMatrix_eq_factorization`, `upperOnesBlock_mulVec`,
  `conjTranspose_upperOnesBlock_mulVec`, `unitaryBasisMatrix_mulVec`,
  `conjTranspose_unitaryBasisMatrix_mulVec`.

## Formalization Notes

* In `ex_article.tex:1099`, the index range in `SCS_↓(x)` is
  printed as `i ∈ ⟦2, n - 1⟧` rather than `i ∈ ⟦2, n⟧`; the adjoint of `SCS_↑` on `𝔽^n` has `n`
  entries with last entry `∑_{j=1}^{n-1} x_j` (`conjTranspose_upperOnesBlock_mulVec`,
  `scsDown_last`, `scsDown_last_nonzero_witness`).
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2407_06834

private lemma star_dotProduct_self_eq_norm_sq'' {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) :
    star v ⬝ᵥ v = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  rw [← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

private lemma norm_sq_cast_ne_zero'' {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv : v ≠ 0) :
    (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 := by
  have hv_lp : WithLp.toLp 2 v ≠ 0 :=
    fun h ↦ hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv_lp)

private lemma star_single_dotProduct {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (k : Fin n) (x : Fin n → 𝕜) :
    star (Pi.single k (1 : 𝕜)) ⬝ᵥ x = x k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Unnormalized orthogonal Gram–Schmidt vectors `w_i` derived from the columns of
`hermitianBasisMatrix v`. -/
noncomputable def orthogonalBasisVec {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) : Fin (m + 1) → Fin (m + 1) → 𝕜 :=
  Fin.cases v fun j ↦
    ((star (v j.succ) * v 0) / (prefixNormSq v j.1 : 𝕜)) • prefixTrunc v j.1 -
      v 0 • Pi.single j.succ 1

theorem orthogonalBasisVec_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    orthogonalBasisVec v =
      Fin.cases v fun j ↦
        ((star (v j.succ) * v 0) / (prefixNormSq v j.1 : 𝕜)) • prefixTrunc v j.1 -
          v 0 • Pi.single j.succ 1 := by
  rfl

@[simp, grind =]
theorem orthogonalBasisVec_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    orthogonalBasisVec v 0 = v := by
  rfl

@[simp, grind =]
theorem orthogonalBasisVec_succ {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜)
    (j : Fin m) :
    orthogonalBasisVec v j.succ =
      ((star (v j.succ) * v 0) / (prefixNormSq v j.1 : 𝕜)) • prefixTrunc v j.1 -
        v 0 • Pi.single j.succ 1 := by
  rfl

/-- Coordinate-wise formal determinant identity (`G_{i-1} * ‖v‖⁻² * w_i = det(C(q) + r sᵀ)`)
recovering `orthogonalBasisVec v k.succ` from `det_gsPerturbBase_add_rankOne`. -/
theorem det_gsPerturbBase_hermitianBasisMatrix_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0)
    {k : Fin m} (hk : 1 ≤ k.1) (α : Fin (m + 1)) :
    (gsPerturbBase v k (fun b ↦ hermitianBasisMatrix v α ⟨b.1 + 1, by omega⟩) +
        Matrix.vecMulVec (gsPerturbVecR v k) (gsPerturbVecS v k)).det =
      (gramMatrixPrefix v k.castSucc).det * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ *
        orthogonalBasisVec v k.succ α := by
  let k' : Fin m := ⟨k.1 - 1, by omega⟩
  have hcast : k.castSucc = k'.succ := Fin.ext (by simp [k']; omega)
  have hk'1 : k'.1 + 1 = k.1 := by dsimp [k']; omega
  have hG :
      (gramMatrixPrefix v k.castSucc).det * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ =
        v 0 ^ (2 * (k.1 - 1)) * (prefixNormSq v k.1 : 𝕜) := by
    have hnsq_ne : (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 :=
      norm_sq_cast_ne_zero'' (fun h ↦ hv₀ (by simp [h]))
    rw [hcast, ← gramSubmatrix_def, det_gramSubmatrix hv₀ hv_real k', hk'1,
      mul_inv_cancel_right₀ hnsq_ne]
  rw [det_gsPerturbBase_add_rankOne hv₀ hv_real hk, hG]
  have hlast_idx : (⟨(Fin.last k.1).1 + 1, by omega⟩ : Fin (m + 1)) = k.succ := by
    ext; simp
  have hpnsq_ne : (prefixNormSq v k.1 : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNormSq_pos hv₀ k.1).ne'
  refine Fin.cases ?_ (fun i ↦ ?_) α
  · have hcast0 : ∀ b : Fin (k.1 + 1),
        hermitianBasisMatrix v 0 ⟨b.1 + 1, by omega⟩ = star (v ⟨b.1 + 1, by omega⟩) := by
      intro b
      let jb : Fin m := ⟨b.1, by omega⟩
      have hjb : (⟨b.1 + 1, by omega⟩ : Fin (m + 1)) = jb.succ := rfl
      rw [hjb, hermitianBasisMatrix_zero_succ]
    simp only [hcast0, Fin.val_last, orthogonalBasisVec_succ, Pi.sub_apply, Pi.smul_apply,
      prefixTrunc_apply, Fin.val_zero, Nat.zero_le, ↓reduceIte, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, mul_zero, sub_zero]
    have hsum_sq :
        ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * star (v ⟨a.1 + 1, by omega⟩) =
          (prefixNormSq v k.1 : 𝕜) - v 0 ^ 2 := by
      have hv0_sq : v 0 ^ 2 = (‖v 0‖ ^ 2 : 𝕜) := by
        calc
          v 0 ^ 2 = star (v 0) * v 0 := by rw [sq, hv_real]
          _ = (‖v 0‖ ^ 2 : 𝕜) := by rw [RCLike.star_def, RCLike.conj_mul]
      rw [prefixNormSq_def, RCLike.ofReal_sum, hv0_sq]
      let emb : Fin k.1 ↪ Fin (m + 1) :=
        ⟨fun a ↦ ⟨a.1 + 1, by omega⟩, fun a₁ a₂ h ↦ Fin.ext (by
          have h' := congrArg Fin.val h
          exact Nat.succ.inj h')⟩
      have hset :
          Finset.univ.filter (fun x : Fin (m + 1) ↦ x.1 ≤ k.1) =
            insert 0 (Finset.univ.map emb) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, emb]
        refine ⟨fun hi ↦ ?_, ?_⟩
        · rcases eq_or_ne x 0 with rfl | hne
          · exact Or.inl rfl
          · have hpos : 0 < x.1 := Fin.pos_iff_ne_zero.mpr hne
            exact Or.inr ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by change (x.1 - 1) + 1 = x.1; omega)⟩
        · rintro (rfl | ⟨a, ha⟩)
          · exact Nat.zero_le _
          · rw [← ha]
            exact a.2
      have hnot0 : (0 : Fin (m + 1)) ∉ Finset.univ.map emb := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
        intro a h
        exact absurd (congrArg Fin.val h) (Nat.add_one_ne_zero _)
      rw [hset, Finset.sum_insert hnot0, Finset.sum_map]
      simp only [RCLike.ofReal_pow, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change v ⟨a.1 + 1, by omega⟩ * star (v ⟨a.1 + 1, by omega⟩) =
        (‖v ⟨a.1 + 1, by omega⟩‖ ^ 2 : 𝕜)
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul]
    have hsum_cast0 :
        ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * star (v ⟨a.castSucc.1 + 1, by omega⟩) =
          ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * star (v ⟨a.1 + 1, by omega⟩) := rfl
    have hk_eq : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = k.succ := rfl
    rw [hsum_cast0, hsum_sq, div_eq_mul_inv, hk_eq]
    have h0k : hermitianBasisMatrix v 0 k.succ = star (v k.succ) :=
      hermitianBasisMatrix_zero_succ v k
    calc
      v 0 ^ (2 * (k.1 - 1)) *
          ((prefixNormSq v k.1 : 𝕜) * hermitianBasisMatrix v 0 k.succ -
            star (v k.succ) * ((prefixNormSq v k.1 : 𝕜) - v 0 ^ 2))
          = v 0 ^ (2 * (k.1 - 1)) *
              ((prefixNormSq v k.1 : 𝕜) * star (v k.succ) -
                star (v k.succ) * ((prefixNormSq v k.1 : 𝕜) - v 0 ^ 2)) := by rw [h0k]
      _ = v 0 ^ (2 * (k.1 - 1)) * (star (v k.succ) * v 0 ^ 2) := by ring
      _ = v 0 ^ (2 * (k.1 - 1)) * (prefixNormSq v k.1 : 𝕜) *
            (star (v k.succ) * v 0 * (prefixNormSq v k.1 : 𝕜)⁻¹ * v 0) := by
            rw [mul_assoc (v 0 ^ (2 * (k.1 - 1))),
              show (prefixNormSq v k.1 : 𝕜) *
                (star (v k.succ) * v 0 * (prefixNormSq v k.1 : 𝕜)⁻¹ * v 0) =
                ((prefixNormSq v k.1 : 𝕜) * (prefixNormSq v k.1 : 𝕜)⁻¹) *
                  (star (v k.succ) * v 0 ^ 2) by ring,
              mul_inv_cancel₀ hpnsq_ne, one_mul]
  · have hcast_entry : ∀ a : Fin k.1,
        hermitianBasisMatrix v i.succ ⟨a.1 + 1, by omega⟩ =
          if i.1 = a.1 then -v 0 else 0 := fun a ↦ by
      let ja : Fin m := ⟨a.1, by omega⟩
      have hja : (⟨a.1 + 1, by omega⟩ : Fin (m + 1)) = ja.succ := by ext; rfl
      rw [hja, hermitianBasisMatrix_succ_succ]
      simp [ja, Fin.ext_iff]
    simp only [hlast_idx, hermitianBasisMatrix_succ_succ, Fin.val_castSucc, hcast_entry,
      orthogonalBasisVec_succ, Pi.sub_apply, Pi.smul_apply, prefixTrunc_apply, Fin.val_succ,
      smul_eq_mul, Pi.single_apply, Fin.succ_inj]
    by_cases hik : i.1 < k.1
    · have hik_le : i.1 + 1 ≤ k.1 := hik
      have hik_ne : i ≠ k := fun h ↦ (ne_of_lt hik) (congrArg Fin.val h)
      let a₀ : Fin k.1 := ⟨i.1, hik⟩
      have hsum_i :
          ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * (if i.1 = a.1 then -v 0 else 0) =
            -v 0 * v i.succ := by
        rw [Finset.sum_eq_single a₀]
        · have ha₀ : (⟨a₀.1 + 1, by omega⟩ : Fin (m + 1)) = i.succ := by ext; simp [a₀]
          simp [a₀, ha₀, mul_comm]
        · intro a _ hai
          have hne : i.1 ≠ a.1 := fun h ↦ hai (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ a₀) hmem
      rw [hsum_i]
      simp only [hik_ne, ↓reduceIte, hik_le, mul_zero, zero_sub, sub_zero, div_eq_mul_inv]
      calc
        v 0 ^ (2 * (k.1 - 1)) * -(star (v k.succ) * (-v 0 * v i.succ))
            = v 0 ^ (2 * (k.1 - 1)) *
                (((prefixNormSq v k.1 : 𝕜) * (prefixNormSq v k.1 : 𝕜)⁻¹) *
                  (star (v k.succ) * v 0 * v i.succ)) := by
              rw [mul_inv_cancel₀ hpnsq_ne, one_mul]
              ring
        _ = v 0 ^ (2 * (k.1 - 1)) * (prefixNormSq v k.1 : 𝕜) *
              (star (v k.succ) * v 0 * (prefixNormSq v k.1 : 𝕜)⁻¹ * v i.succ) := by ring
    · have hik_not_le : ¬ i.1 + 1 ≤ k.1 := by omega
      have hsum_zero :
          ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * (if i.1 = a.1 then -v 0 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          have hne : i.1 ≠ a.1 := by omega
          simp [hne]
      rw [hsum_zero]
      by_cases heq : i = k
      · subst heq
        simp [hik_not_le]
        ring
      · simp [heq, hik_not_le]

/-- Normalized columns `u_i` of the unitary change-of-basis matrix `U(v)`. -/
noncomputable def unitaryBasisCol {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) : Fin (m + 1) → Fin (m + 1) → 𝕜 :=
  Fin.cases ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ • v) fun j ↦
    (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ •
      (((star (v j.succ) / (prefixNorm v j.1 : 𝕜)) • prefixTrunc v j.1) -
        (prefixNorm v j.1 : 𝕜) • Pi.single j.succ 1)

theorem unitaryBasisCol_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    unitaryBasisCol v =
      Fin.cases ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ • v) fun j ↦
        (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ •
          (((star (v j.succ) / (prefixNorm v j.1 : 𝕜)) • prefixTrunc v j.1) -
            (prefixNorm v j.1 : 𝕜) • Pi.single j.succ 1) := by
  rfl

@[simp, grind =]
theorem unitaryBasisCol_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    unitaryBasisCol v 0 = (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ • v := by
  rfl

@[simp, grind =]
theorem unitaryBasisCol_succ {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) (j : Fin m) :
    unitaryBasisCol v j.succ =
      (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ •
        (((star (v j.succ) / (prefixNorm v j.1 : 𝕜)) • prefixTrunc v j.1) -
          (prefixNorm v j.1 : 𝕜) • Pi.single j.succ 1) := by
  rfl

/-- Diagonal correction vector `a_v = (‖v_{1:i-1}‖ / ‖v_{1:i}‖)_{i=2..n}`. -/
noncomputable def unitaryVecA {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) : Fin m → 𝕜 :=
  fun j ↦ (prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜)⁻¹

theorem unitaryVecA_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    unitaryVecA v = fun j ↦ (prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ := by
  rfl

@[simp, grind =]
theorem unitaryVecA_apply {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) (j : Fin m) :
    unitaryVecA v j = (prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ := by
  rfl

/-- Reciprocal prefix-product vector `b_v = (‖v_{1:i-1}‖ * ‖v_{1:i}‖)⁻¹_{i=2..n}`. -/
noncomputable def unitaryVecB {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) : Fin m → 𝕜 :=
  fun j ↦ ((prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜))⁻¹

theorem unitaryVecB_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    unitaryVecB v = fun j ↦ ((prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜))⁻¹ := by
  rfl

@[simp, grind =]
theorem unitaryVecB_apply {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) (j : Fin m) :
    unitaryVecB v j = ((prefixNorm v j.1 : 𝕜) * (prefixNorm v (j.1 + 1) : 𝕜))⁻¹ := by
  rfl

/-- Explicit unitary change-of-basis matrix `U(v)` on `Fin (m + 1)` whose columns are
`unitaryBasisCol v`. -/
noncomputable def unitaryBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ unitaryBasisCol v j i

theorem unitaryBasisMatrix_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    unitaryBasisMatrix v = Matrix.of fun i j ↦ unitaryBasisCol v j i := by
  rfl

@[simp, grind =]
theorem unitaryBasisMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) (i j : Fin (m + 1)) :
    unitaryBasisMatrix v i j = unitaryBasisCol v j i := by
  rfl

@[grind =]
theorem unitaryBasisMatrix_col_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) (i : Fin (m + 1)) :
    unitaryBasisMatrix v i 0 = (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * v i := by
  rfl

private lemma star_unitaryBasisCol_succ {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) (j : Fin m) :
    star (unitaryBasisCol v j.succ) =
      (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ •
        (((v j.succ / (prefixNorm v j.1 : 𝕜)) • star (prefixTrunc v j.1)) -
          (prefixNorm v j.1 : 𝕜) • star (Pi.single j.succ (1 : 𝕜))) := by
  rw [unitaryBasisCol_succ, star_smul, star_sub, star_smul, star_div₀, star_star, star_smul]
  have h1 : star (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ = (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ := by
    simp [RCLike.star_def, RCLike.conj_ofReal]
  have h2 : star (prefixNorm v j.1 : 𝕜) = (prefixNorm v j.1 : 𝕜) := by
    simp [RCLike.star_def, RCLike.conj_ofReal]
  rw [h1, h2]

/-- Orthonormality `(unitaryBasisMatrix v)ᴴ * unitaryBasisMatrix v = 1` for any `v` with
`v 0 ≠ 0`. -/
theorem conjTranspose_mul_unitaryBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    (unitaryBasisMatrix v)ᴴ * unitaryBasisMatrix v = 1 := by
  have hv_ne : v ≠ 0 := fun h ↦ hv₀ (by simp [h])
  have hnorm_ne : (‖WithLp.toLp 2 v‖ : 𝕜) ≠ 0 := by
    have hv_lp : WithLp.toLp 2 v ≠ 0 :=
      fun h ↦ hv_ne (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
    exact_mod_cast norm_ne_zero_iff.mpr hv_lp
  have hp_ne : ∀ k : ℕ, (prefixNorm v k : 𝕜) ≠ 0 := fun k ↦ by
    exact_mod_cast (prefixNorm_pos hv₀ k).ne'
  have hp_sq : ∀ k : ℕ, (prefixNormSq v k : 𝕜) = (prefixNorm v k : 𝕜) ^ 2 := fun k ↦ by
    rw [← sq_prefixNorm v k, RCLike.ofReal_pow]
  have hpair_lt : ∀ k l : Fin m, k.1 < l.1 →
      star (unitaryBasisCol v k.succ) ⬝ᵥ unitaryBasisCol v l.succ = 0 := by
    intro k l hkl
    have hkl_le : k.1 ≤ l.1 := Nat.le_of_lt hkl
    have hk_succ_le : (k.succ).1 ≤ l.1 := hkl
    have hkl_ne : k.succ ≠ l.succ := fun h ↦ (ne_of_lt hkl) (congrArg Fin.val (Fin.succ_inj.mp h))
    have hl_gt : ¬ (l.succ).1 ≤ k.1 := by simp [Fin.val_succ]; omega
    rw [star_unitaryBasisCol_succ, unitaryBasisCol_succ]
    simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      star_prefixTrunc_dotProduct_prefixTrunc v hkl_le, dotProduct_single_one,
      star_single_dotProduct, prefixTrunc_apply, hk_succ_le, ↓reduceIte, hp_sq k.1, smul_eq_mul]
    have hst1 : (star (prefixTrunc v k.1)) l.succ = 0 := by
      change star (prefixTrunc v k.1 l.succ) = 0
      rw [prefixTrunc_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hl_gt), star_zero]
    have hst2 : (star (Pi.single (M := fun _ ↦ 𝕜) k.succ (1 : 𝕜))) l.succ = 0 := by
      change star (Pi.single (M := fun _ ↦ 𝕜) k.succ (1 : 𝕜) l.succ) = 0
      rw [Pi.single_eq_of_ne hkl_ne.symm, star_zero]
    change
      (prefixNorm v (l.1 + 1) : 𝕜)⁻¹ *
          ((star (v l.succ) / (prefixNorm v l.1 : 𝕜)) *
              ((prefixNorm v (k.1 + 1) : 𝕜)⁻¹ *
                ((v k.succ / (prefixNorm v k.1 : 𝕜)) * (prefixNorm v k.1 : 𝕜) ^ 2 -
                  (prefixNorm v k.1 : 𝕜) * v k.succ)) -
            (prefixNorm v l.1 : 𝕜) *
              ((prefixNorm v (k.1 + 1) : 𝕜)⁻¹ *
                ((v k.succ / (prefixNorm v k.1 : 𝕜)) * (star (prefixTrunc v k.1)) l.succ -
                  (prefixNorm v k.1 : 𝕜) *
                    (star (Pi.single (M := fun _ ↦ 𝕜) k.succ (1 : 𝕜))) l.succ))) = 0
    rw [hst1, hst2]
    have hpk := hp_ne k.1
    have hpl := hp_ne l.1
    field_simp
    ring
  ext a b
  rw [Matrix.mul_apply]
  change star (unitaryBasisCol v a) ⬝ᵥ unitaryBasisCol v b =
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) a b
  refine Fin.cases ?_ (fun j ↦ ?_) a <;> refine Fin.cases ?_ (fun l ↦ ?_) b
  · rw [unitaryBasisCol_zero, star_smul, smul_dotProduct, dotProduct_smul,
      star_dotProduct_self_eq_norm_sq'', RCLike.star_def, RCLike.conj_inv, RCLike.conj_ofReal]
    simp only [smul_eq_mul, Matrix.one_apply_eq]
    field_simp
  · rw [unitaryBasisCol_zero, unitaryBasisCol_succ, star_smul, RCLike.star_def, RCLike.conj_inv,
      RCLike.conj_ofReal]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_sub,
      star_dotProduct_prefixTrunc, dotProduct_single_one, hp_sq l.1, smul_eq_mul,
      Matrix.one_apply_ne (Fin.succ_ne_zero l).symm, ← RCLike.star_def]
    change
      (prefixNorm v (l.1 + 1) : 𝕜)⁻¹ *
          ((star (v l.succ) / (prefixNorm v l.1 : 𝕜)) *
              ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * (prefixNorm v l.1 : 𝕜) ^ 2) -
            (prefixNorm v l.1 : 𝕜) * ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * (star v) l.succ)) = 0
    have hst : (star v) l.succ = star (v l.succ) := rfl
    rw [hst]
    have hpl := hp_ne l.1
    field_simp
    ring
  · have h0j : star (unitaryBasisCol v 0) ⬝ᵥ unitaryBasisCol v j.succ = 0 := by
      rw [unitaryBasisCol_zero, unitaryBasisCol_succ, star_smul, RCLike.star_def,
        RCLike.conj_inv, RCLike.conj_ofReal]
      simp only [smul_dotProduct, dotProduct_smul, dotProduct_sub,
        star_dotProduct_prefixTrunc, dotProduct_single_one, hp_sq j.1, smul_eq_mul,
        ← RCLike.star_def]
      change
        (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ *
            ((star (v j.succ) / (prefixNorm v j.1 : 𝕜)) *
                ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * (prefixNorm v j.1 : 𝕜) ^ 2) -
              (prefixNorm v j.1 : 𝕜) * ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * (star v) j.succ)) = 0
      have hst : (star v) j.succ = star (v j.succ) := rfl
      rw [hst]
      have hpj := hp_ne j.1
      field_simp
      ring
    have hconj := congrArg star h0j
    rw [star_zero] at hconj
    rw [Matrix.one_apply_ne (Fin.succ_ne_zero j)]
    simpa [dotProduct, mul_comm] using hconj
  · rcases lt_trichotomy j.1 l.1 with hlt | heq | hgt
    · have hne : j.succ ≠ l.succ := fun h ↦ (ne_of_lt hlt) (congrArg Fin.val (Fin.succ_inj.mp h))
      rw [Matrix.one_apply_ne hne]
      exact hpair_lt j l hlt
    · have hjl : j = l := Fin.ext heq
      subst hjl
      have hj_gt : ¬ (j.succ).1 ≤ j.1 := by simp [Fin.val_succ]
      rw [Matrix.one_apply_eq, star_unitaryBasisCol_succ, unitaryBasisCol_succ]
      simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
        star_prefixTrunc_dotProduct_prefixTrunc v (le_refl j.1), dotProduct_single_one,
        star_single_dotProduct, prefixTrunc_apply, hj_gt, ↓reduceIte, mul_zero, sub_zero,
        smul_eq_mul]
      have hst1 : (star (prefixTrunc v j.1)) j.succ = 0 := by
        change star (prefixTrunc v j.1 j.succ) = 0
        rw [prefixTrunc_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_gt), star_zero]
      have hst2 : (star (Pi.single (M := fun _ ↦ 𝕜) j.succ (1 : 𝕜))) j.succ = 1 := by
        change star (Pi.single (M := fun _ ↦ 𝕜) j.succ (1 : 𝕜) j.succ) = 1
        rw [Pi.single_eq_same, star_one]
      have hpr_sq : (prefixNormSq v j.1 : 𝕜) = (prefixNorm v j.1 : 𝕜) ^ 2 := hp_sq j.1
      rw [hpr_sq, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hst1, hst2]
      have hsucc : (prefixNorm v (j.1 + 1) : 𝕜) ^ 2 =
          (prefixNormSq v j.1 : 𝕜) + (‖v j.succ‖ ^ 2 : 𝕜) := by
        rw [← hp_sq (j.1 + 1), prefixNormSq_succ, RCLike.ofReal_add, RCLike.ofReal_pow]
      have hvj_sq : v j.succ * star (v j.succ) = (‖v j.succ‖ ^ 2 : 𝕜) := by
        rw [mul_comm, RCLike.star_def, RCLike.conj_mul]
      have hpj := hp_ne j.1
      have hpj1 := hp_ne (j.1 + 1)
      rw [hp_sq j.1] at hsucc
      simp only [smul_eq_mul]
      calc
        (prefixNorm v (j.1 + 1) : 𝕜)⁻¹ *
            ((star (v j.succ) / (prefixNorm v j.1 : 𝕜)) *
                ((prefixNorm v (j.1 + 1) : 𝕜)⁻¹ *
                  ((v j.succ / (prefixNorm v j.1 : 𝕜)) * (prefixNorm v j.1 : 𝕜) ^ 2)) -
              (prefixNorm v j.1 : 𝕜) *
                ((prefixNorm v (j.1 + 1) : 𝕜)⁻¹ *
                  ((v j.succ / (prefixNorm v j.1 : 𝕜)) * 0 - (prefixNorm v j.1 : 𝕜) * 1)))
            = ((prefixNorm v (j.1 + 1) : 𝕜) ^ 2)⁻¹ *
                ((v j.succ * star (v j.succ)) + (prefixNorm v j.1 : 𝕜) ^ 2) := by
              field_simp; ring
        _ = ((prefixNorm v (j.1 + 1) : 𝕜) ^ 2)⁻¹ * (prefixNorm v (j.1 + 1) : 𝕜) ^ 2 := by
              rw [hvj_sq, add_comm (‖v j.succ‖ ^ 2 : 𝕜), ← hsucc]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hpj1)
    · have hne : j.succ ≠ l.succ := fun h ↦ (ne_of_gt hgt) (congrArg Fin.val (Fin.succ_inj.mp h))
      rw [Matrix.one_apply_ne hne]
      have hconj := congrArg star (hpair_lt l j hgt)
      rw [star_zero] at hconj
      simpa [dotProduct, mul_comm] using hconj

/-- Two-sided unitarity `unitaryBasisMatrix v * (unitaryBasisMatrix v)ᴴ = 1` when `v 0 ≠ 0`. -/
theorem unitaryBasisMatrix_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    unitaryBasisMatrix v * (unitaryBasisMatrix v)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_unitaryBasisMatrix hv₀)

/-- `unitaryBasisMatrix v` belongs to `Matrix.unitaryGroup (Fin (m + 1)) 𝕜` whenever `v 0 ≠ 0`. -/
theorem unitaryBasisMatrix_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    unitaryBasisMatrix v ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
  Matrix.mem_unitaryGroup_iff'.mpr (conjTranspose_mul_unitaryBasisMatrix hv₀)

/-- `unitaryBasisMatrix v` is invertible whenever `v 0 ≠ 0`. -/
theorem isUnit_unitaryBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    IsUnit (unitaryBasisMatrix v) :=
  (inv_eq_conjTranspose_of_mem_unitaryGroup (unitaryBasisMatrix_mem_unitaryGroup hv₀)).1

/-- `(unitaryBasisMatrix v)⁻¹ = (unitaryBasisMatrix v)ᴴ` whenever `v 0 ≠ 0`. -/
theorem inv_unitaryBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    (unitaryBasisMatrix v)⁻¹ = (unitaryBasisMatrix v)ᴴ :=
  (inv_eq_conjTranspose_of_mem_unitaryGroup (unitaryBasisMatrix_mem_unitaryGroup hv₀)).2

/-- Upper-ones block matrix `[1_n | Triu_0(1_{n, n-1})]` on `Fin (m + 1)`. -/
def upperOnesBlock {R : Type*} [Zero R] [One R] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun j' ↦ if i.1 ≤ j'.1 then 1 else 0) j

theorem upperOnesBlock_def {R : Type*} [Zero R] [One R] (m : ℕ) :
    upperOnesBlock (R := R) m =
      Matrix.of fun i j ↦ Fin.cases 1 (fun j' ↦ if i.1 ≤ j'.1 then 1 else 0) j := by
  rfl

@[simp, grind =]
theorem upperOnesBlock_col_zero {R : Type*} [Zero R] [One R] (m : ℕ) (i : Fin (m + 1)) :
    upperOnesBlock (R := R) m i 0 = 1 := by
  rfl

@[simp, grind =]
theorem upperOnesBlock_col_succ {R : Type*} [Zero R] [One R] (m : ℕ) (i : Fin (m + 1))
    (j : Fin m) :
    upperOnesBlock (R := R) m i j.succ = if i.1 ≤ j.1 then 1 else 0 := by
  rfl

/-- Exact matrix factorization of `unitaryBasisMatrix v` via `upperOnesBlock m`, `unitaryVecA v`,
and `unitaryVecB v`. -/
theorem unitaryBasisMatrix_eq_factorization {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) :
    unitaryBasisMatrix v =
      Matrix.diagonal v * upperOnesBlock m *
          Matrix.diagonal (Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
            fun j ↦ star (v j.succ) * unitaryVecB v j) -
        Matrix.diagonal (Fin.cases 0 (unitaryVecA v)) := by
  ext i col
  rw [unitaryBasisMatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) col
  · by_cases hi : i = 0
    · subst hi
      simp [mul_comm]
    · simp [hi, mul_comm]
  · simp only [unitaryBasisCol_succ, Pi.sub_apply, Pi.smul_apply, prefixTrunc_apply,
      Pi.single_apply, smul_eq_mul, upperOnesBlock_col_succ, Fin.cases_succ, unitaryVecB_apply,
      mul_inv_rev]
    by_cases hij : i = j.succ
    · subst hij
      have hnot_le : ¬ (j.succ).1 ≤ j.1 := by simp [Fin.val_succ]
      simp [mul_comm]
    · by_cases hle : i.1 ≤ j.1
      · simp [hij, hle, div_eq_mul_inv]
        ring
      · simp [hij, hle]

/-- Translated shifted backwards cumulative sum `SCS_↑(x)`. -/
def scsUp {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) : Fin (m + 1) → R :=
  fun i ↦ x 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ i < k), x k

theorem scsUp_def {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) :
    scsUp x = fun i ↦ x 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ i < k), x k := by
  rfl

@[simp, grind =]
theorem scsUp_apply {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R)
    (i : Fin (m + 1)) :
    scsUp x i = x 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ i < k), x k := by
  rfl

@[grind =]
theorem scsUp_last {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) :
    scsUp x (Fin.last m) = x 0 := by
  rw [scsUp_apply]
  have hempty : Finset.univ.filter (fun k : Fin (m + 1) ↦ Fin.last m < k) = ∅ := by
    ext k
    simp [Fin.le_last k]
  rw [hempty, Finset.sum_empty, add_zero]

/-- Shifted cumulative sum `SCS_↓(x)` on `Fin (m + 1)` (adjoint to `scsUp`). -/
def scsDown {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) : Fin (m + 1) → R :=
  Fin.cases (∑ i : Fin (m + 1), x i) fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1), x i

theorem scsDown_def {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) :
    scsDown x =
      Fin.cases (∑ i : Fin (m + 1), x i) fun j ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1), x i := by
  rfl

@[simp, grind =]
theorem scsDown_zero {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) :
    scsDown x 0 = ∑ i : Fin (m + 1), x i := by
  rfl

@[simp, grind =]
theorem scsDown_succ {R : Type*} [AddCommMonoid R] {m : ℕ} (x : Fin (m + 1) → R) (j : Fin m) :
    scsDown x j.succ = ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1), x i := by
  rfl

/-- For `m ≥ 1` (`n = m + 1 ≥ 2`), the `n`-th component `Fin.last m` (`i = n` in 1-indexed
notation) of `scsDown x` equals `∑_{i=0}^{m-1} x i` (`∑_{j=1}^{n-1} x_j`). -/
theorem scsDown_last {R : Type*} [AddCommMonoid R] {m : ℕ} [NeZero m] (x : Fin (m + 1) → R) :
    scsDown x (Fin.last m) = ∑ i : Fin m, x i.castSucc := by
  let j_last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  have hlast : Fin.last m = j_last.succ := by
    apply Fin.ext
    rw [Fin.val_last, Fin.val_succ]
    have hpos : 0 < m := NeZero.pos m
    dsimp [j_last]
    omega
  rw [hlast, scsDown_succ]
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hfilt :
      Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j_last.1) = Finset.univ.map emb := by
    ext i
    simp only [j_last, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun hi ↦ ⟨⟨i.1, Nat.lt_of_le_of_lt hi (Nat.sub_lt (NeZero.pos m) Nat.one_pos)⟩,
      Fin.ext rfl⟩, ?_⟩
    rintro ⟨a, rfl⟩
    change (Fin.castSucc a).1 ≤ m - 1
    rw [Fin.val_castSucc]
    have ha : a.1 < m := a.2
    omega
  rw [hfilt, Finset.sum_map]
  rfl

/-- Matrix-vector action of `upperOnesBlock m` equals `scsUp`. -/
@[simp, grind =]
theorem upperOnesBlock_mulVec {R : Type*} [Semiring R] {m : ℕ} (x : Fin (m + 1) → R) :
    upperOnesBlock m *ᵥ x = scsUp x := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, upperOnesBlock_col_zero, one_mul, scsUp_apply]
  congr 1
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hfilt :
      Finset.univ.filter (fun k : Fin (m + 1) ↦ i < k) =
        (Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1)).map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp
    · simp only [Fin.lt_def, Fin.val_succ, Fin.succ_inj, exists_eq_right]
      omega
  rw [hfilt, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : i.1 ≤ j.1 <;> simp [hle, emb]

@[simp, grind =]
theorem conjTranspose_upperOnesBlock {R : Type*} [Semiring R] [StarRing R] (m : ℕ) :
    (upperOnesBlock (R := R) m)ᴴ = (upperOnesBlock m)ᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [Matrix.conjTranspose_apply]
  · by_cases hle : j.1 ≤ i'.1 <;> simp [Matrix.conjTranspose_apply, hle]

/-- Transpose matrix-vector action of `upperOnesBlock m` equals `scsDown`. -/
@[simp, grind =]
theorem transpose_upperOnesBlock_mulVec {R : Type*} [Semiring R] {m : ℕ} (x : Fin (m + 1) → R) :
    (upperOnesBlock m)ᵀ *ᵥ x = scsDown x := by
  ext col
  rw [Matrix.mulVec, dotProduct]
  refine Fin.cases ?_ (fun j ↦ ?_) col
  · simp [scsDown_zero]
  · rw [scsDown_succ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : i.1 ≤ j.1 <;> simp [hle]

/-- Conjugate-transpose matrix-vector action of `upperOnesBlock m` equals `scsDown`. -/
@[grind =]
theorem conjTranspose_upperOnesBlock_mulVec {R : Type*} [Semiring R] [StarRing R] {m : ℕ}
    (x : Fin (m + 1) → R) :
    (upperOnesBlock m)ᴴ *ᵥ x = scsDown x := by
  rw [conjTranspose_upperOnesBlock, transpose_upperOnesBlock_mulVec]

/-- Concrete `Fin 3` (`n = 3`) witness confirming that `(upperOnesBlock 2)ᴴ *ᵥ x` has a nonzero
`n`-th entry `∑_{j=1}^{n-1} x_j`, documenting that the index range of `SCS_↓` is `i ∈ ⟦2, n⟧`. -/
theorem scsDown_last_nonzero_witness :
    let x : Fin 3 → ℝ := ![1, 2, 4]
    ((upperOnesBlock 2)ᴴ *ᵥ x) (Fin.last 2) = 3 ∧
      ((upperOnesBlock 2)ᴴ *ᵥ x) (Fin.last 2) ≠ 0 := by
  dsimp
  have h2 : NeZero (2 : ℕ) := ⟨by decide⟩
  rw [conjTranspose_upperOnesBlock_mulVec]
  change scsDown (![1, 2, 4] : Fin 3 → ℝ) (Fin.last 2) = 3 ∧
    scsDown (![1, 2, 4] : Fin 3 → ℝ) (Fin.last 2) ≠ 0
  rw [scsDown_last, Fin.sum_univ_two]
  norm_num

/-- Fast `O(n)` matrix-vector action of `unitaryBasisMatrix v` via `scsUp`. -/
theorem unitaryBasisMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v x : Fin (m + 1) → 𝕜) :
    unitaryBasisMatrix v *ᵥ x =
      v * scsUp (Fin.cases ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * x 0)
        fun j ↦ star (v j.succ) * unitaryVecB v j * x j.succ) -
        Fin.cases 0 (fun j ↦ unitaryVecA v j * x j.succ) := by
  rw [unitaryBasisMatrix_eq_factorization, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have hd1 :
      Matrix.diagonal (Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
        fun j ↦ star (v j.succ) * unitaryVecB v j) *ᵥ x =
        Fin.cases ((‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ * x 0)
          fun j ↦ star (v j.succ) * unitaryVecB v j * x j.succ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Matrix.mulVec_diagonal]
  have hd2 :
      Matrix.diagonal (Fin.cases (0 : 𝕜) (unitaryVecA v)) *ᵥ x =
        Fin.cases 0 (fun j ↦ unitaryVecA v j * x j.succ) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Matrix.mulVec_diagonal]
  rw [hd1, upperOnesBlock_mulVec, hd2]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Fast `O(n)` matrix-vector action of `(unitaryBasisMatrix v)ᴴ` via `scsDown`. -/
theorem conjTranspose_unitaryBasisMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v x : Fin (m + 1) → 𝕜) :
    (unitaryBasisMatrix v)ᴴ *ᵥ x =
      Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ (fun j ↦ v j.succ * unitaryVecB v j) *
          scsDown (star v * x) -
        Fin.cases 0 (fun j ↦ unitaryVecA v j * x j.succ) := by
  rw [unitaryBasisMatrix_eq_factorization, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.sub_mulVec]
  have hstar_v : Matrix.diagonal (star v) *ᵥ x = star v * x := by
    ext i
    simp [Matrix.mulVec_diagonal]
  have hstar_d1 :
      (star fun i : Fin (m + 1) ↦ Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
          (fun j : Fin m ↦ star (v j.succ) * unitaryVecB v j) i) =
        Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ (fun j : Fin m ↦ v j.succ * unitaryVecB v j) := by
    ext i
    refine Fin.cases (motive := fun k ↦ star ((Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
        (fun j : Fin m ↦ star (v j.succ) * unitaryVecB v j) : Fin (m + 1) → 𝕜) k) =
        (Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
        (fun j : Fin m ↦ v j.succ * unitaryVecB v j) : Fin (m + 1) → 𝕜) k) ?_ (fun j ↦ ?_) i
    · simp [RCLike.star_def, RCLike.conj_ofReal]
    · simp [unitaryVecB_apply, RCLike.star_def, RCLike.conj_ofReal]
  have hstar_d2 :
      (star fun i : Fin (m + 1) ↦ Fin.cases (0 : 𝕜) (unitaryVecA v) i) =
        Fin.cases (0 : 𝕜) (unitaryVecA v) := by
    ext i
    refine Fin.cases (motive := fun k ↦ star ((Fin.cases (0 : 𝕜) (unitaryVecA v) :
        Fin (m + 1) → 𝕜) k) =
        (Fin.cases (0 : 𝕜) (unitaryVecA v) : Fin (m + 1) → 𝕜) k) ?_ (fun j ↦ ?_) i
    · simp
    · simp [unitaryVecA_apply, RCLike.star_def, RCLike.conj_ofReal]
  have hmul1 :
      (Matrix.diagonal (star (Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
          fun j : Fin m ↦ star (v j.succ) * unitaryVecB v j)) *
        ((upperOnesBlock m)ᴴ * Matrix.diagonal (star v))) *ᵥ x =
        Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹ (fun j ↦ v j.succ * unitaryVecB v j) *
          scsDown (star v * x) := by
    change (Matrix.diagonal (star fun i ↦ Fin.cases (‖WithLp.toLp 2 v‖ : 𝕜)⁻¹
        (fun j : Fin m ↦ star (v j.succ) * unitaryVecB v j) i) *
      ((upperOnesBlock m)ᴴ * Matrix.diagonal (star v))) *ᵥ x = _
    rw [hstar_d1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstar_v,
      conjTranspose_upperOnesBlock_mulVec]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hmul2 :
      Matrix.diagonal (star (Fin.cases (0 : 𝕜) (unitaryVecA v))) *ᵥ x =
        Fin.cases 0 (fun j ↦ unitaryVecA v j * x j.succ) := by
    change Matrix.diagonal (star fun i ↦ Fin.cases (0 : 𝕜) (unitaryVecA v) i) *ᵥ x = _
    rw [hstar_d2]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Matrix.mulVec_diagonal]
  rw [hmul1, hmul2]

/-- Telescoping step for normalized prefix truncations via `orthogonalBasisVec`. -/
private lemma prefixTrunc_telescope_step {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (k : Fin m) :
    (v 0 / (prefixNormSq v k.1 : 𝕜)) • prefixTrunc v k.1 -
        (v 0 / (prefixNormSq v (k.1 + 1) : 𝕜)) • prefixTrunc v (k.1 + 1) =
      (v k.succ / (prefixNormSq v (k.1 + 1) : 𝕜)) • orthogonalBasisVec v k.succ := by
  have hpk_ne : (prefixNormSq v k.1 : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNormSq_pos hv₀ k.1).ne'
  have hpk1_ne : (prefixNormSq v (k.1 + 1) : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNormSq_pos hv₀ (k.1 + 1)).ne'
  have hsucc : (prefixNormSq v (k.1 + 1) : 𝕜) =
      (prefixNormSq v k.1 : 𝕜) + v k.succ * star (v k.succ) := by
    rw [prefixNormSq_succ, RCLike.ofReal_add, RCLike.ofReal_pow, mul_comm, RCLike.star_def,
      RCLike.conj_mul]
  ext α
  simp only [Pi.sub_apply, Pi.smul_apply, prefixTrunc_apply, orthogonalBasisVec_succ,
    Pi.single_apply, smul_eq_mul]
  by_cases hle : α.1 ≤ k.1
  · have hle1 : α.1 ≤ k.1 + 1 := Nat.le_succ_of_le hle
    have hne : α ≠ k.succ := fun h ↦ by subst h; simp [Fin.val_succ] at hle
    simp only [hle, hle1, ↓reduceIte, hne, mul_zero, sub_zero]
    field_simp
    calc
      v α * ((prefixNormSq v (k.1 + 1) : 𝕜) - (prefixNormSq v k.1 : 𝕜))
          = v α * (v k.succ * star (v k.succ)) := by rw [hsucc, add_sub_cancel_left]
      _ = v α * v k.succ * star (v k.succ) := by ring
  · by_cases heq : α = k.succ
    · subst heq
      have hle1 : (k.succ).1 ≤ k.1 + 1 := by simp [Fin.val_succ]
      simp only [hle1, ↓reduceIte]
      have hnot_le : ¬ (k.succ).1 ≤ k.1 := by simp [Fin.val_succ]
      simp only [hnot_le, ↓reduceIte]
      ring
    · have hnot_le1 : ¬ α.1 ≤ k.1 + 1 := by
        intro h
        apply heq
        ext
        simp [Fin.val_succ]
        omega
      simp [hle, hnot_le1, heq]

/-- Squared Euclidean norm identity
`star w_{j+1} ⬝ᵥ w_{j+1} = v₀² * prefixNormSq(j+1) / prefixNormSq(j)`
for `orthogonalBasisVec`. -/
theorem star_orthogonalBasisVec_dotProduct_self {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) (j : Fin m) :
    star (orthogonalBasisVec v j.succ) ⬝ᵥ orthogonalBasisVec v j.succ =
      v 0 ^ 2 * (prefixNormSq v (j.1 + 1) : 𝕜) / (prefixNormSq v j.1 : 𝕜) := by
  have hpj_ne : (prefixNormSq v j.1 : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNormSq_pos hv₀ j.1).ne'
  have hj_gt : ¬ (j.succ).1 ≤ j.1 := by simp [Fin.val_succ]
  have hsucc : (prefixNormSq v (j.1 + 1) : 𝕜) =
      (prefixNormSq v j.1 : 𝕜) + v j.succ * star (v j.succ) := by
    rw [prefixNormSq_succ, RCLike.ofReal_add, RCLike.ofReal_pow, mul_comm, RCLike.star_def,
      RCLike.conj_mul]
  have hstar_w :
      star (orthogonalBasisVec v j.succ) =
        ((v j.succ * v 0) / (prefixNormSq v j.1 : 𝕜)) • star (prefixTrunc v j.1) -
          v 0 • star (Pi.single (M := fun _ ↦ 𝕜) j.succ (1 : 𝕜)) := by
    rw [orthogonalBasisVec_succ, star_sub, star_smul, star_smul, star_div₀, star_mul', star_star,
      hv_real]
    have hpr : star (prefixNormSq v j.1 : 𝕜) = (prefixNormSq v j.1 : 𝕜) := by
      simp [RCLike.star_def, RCLike.conj_ofReal]
    rw [hpr, mul_comm]
  rw [hstar_w, orthogonalBasisVec_succ]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    star_prefixTrunc_dotProduct_prefixTrunc v (le_refl j.1), dotProduct_single_one,
    star_single_dotProduct, prefixTrunc_apply, hj_gt, ↓reduceIte, mul_zero, sub_zero, smul_eq_mul,
    Pi.smul_apply, Pi.sub_apply]
  have hst1 : (star (prefixTrunc v j.1)) j.succ = 0 := by
    change star (prefixTrunc v j.1 j.succ) = 0
    rw [prefixTrunc_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_gt), star_zero]
  have hst2 : (star (Pi.single (M := fun _ ↦ 𝕜) j.succ (1 : 𝕜))) j.succ = 1 := by
    change star (Pi.single (M := fun _ ↦ 𝕜) j.succ (1 : 𝕜) j.succ) = 1
    rw [Pi.single_eq_same, star_one]
  rw [hst1, hst2]
  field_simp
  calc
    star (v j.succ) * v j.succ - (v j.succ * 0 - (prefixNormSq v j.1 : 𝕜))
        = (prefixNormSq v j.1 : 𝕜) + v j.succ * star (v j.succ) := by ring
    _ = (prefixNormSq v (j.1 + 1) : 𝕜) := hsucc.symm

/-- Exact Gram–Schmidt projection recurrence
`w_{j+1} = q_{j+1} - ∑_{k < j} (⟨q_{j+1}, w_{k+1}⟩ / ⟨w_{k+1}, w_{k+1}⟩) w_{k+1}`
for `orthogonalBasisVec v`. -/
theorem orthogonalBasisVec_eq_gramSchmidt {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) (j : Fin m) :
    orthogonalBasisVec v j.succ =
      (fun α ↦ hermitianBasisMatrix v α j.succ) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
          ((star (orthogonalBasisVec v k.succ) ⬝ᵥ fun α ↦ hermitianBasisMatrix v α j.succ) /
              (star (orthogonalBasisVec v k.succ) ⬝ᵥ orthogonalBasisVec v k.succ)) •
            orthogonalBasisVec v k.succ := by
  have hcoeff : ∀ k : Fin m, k.1 < j.1 →
      (star (orthogonalBasisVec v k.succ) ⬝ᵥ fun α ↦ hermitianBasisMatrix v α j.succ) /
          (star (orthogonalBasisVec v k.succ) ⬝ᵥ orthogonalBasisVec v k.succ) =
        star (v j.succ) * (v k.succ / (prefixNormSq v (k.1 + 1) : 𝕜)) := by
    intro k hkj
    have hkj_ne : k.succ ≠ j.succ := fun h ↦ (ne_of_lt hkj) (congrArg Fin.val (Fin.succ_inj.mp h))
    have hj_not_le : ¬ (j.succ).1 ≤ k.1 := by simp [Fin.val_succ]; omega
    have hnum :
        star (orthogonalBasisVec v k.succ) ⬝ᵥ (fun α ↦ hermitianBasisMatrix v α j.succ) =
          v k.succ * star (v j.succ) * v 0 ^ 2 / (prefixNormSq v k.1 : 𝕜) := by
      rw [hermitianBasisMatrix_col_succ, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_single_one, dotProduct_single_one]
      simp only [orthogonalBasisVec_succ, Pi.star_apply, Pi.sub_apply, Pi.smul_apply,
        prefixTrunc_apply, Fin.val_zero, Nat.zero_le, hj_not_le, ↓reduceIte,
        Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, Pi.single_eq_of_ne hkj_ne.symm,
        smul_eq_mul, mul_zero, sub_zero, star_div₀, star_mul', star_star, hv_real, star_zero]
      have hpr : star (prefixNormSq v k.1 : 𝕜) = (prefixNormSq v k.1 : 𝕜) := by
        simp [RCLike.star_def, RCLike.conj_ofReal]
      rw [hpr]
      ring
    rw [hnum, star_orthogonalBasisVec_dotProduct_self hv₀ hv_real k]
    have hpk_ne : (prefixNormSq v k.1 : 𝕜) ≠ 0 := by
      exact_mod_cast (prefixNormSq_pos hv₀ k.1).ne'
    have hpk1_ne : (prefixNormSq v (k.1 + 1) : 𝕜) ≠ 0 := by
      exact_mod_cast (prefixNormSq_pos hv₀ (k.1 + 1)).ne'
    have hv02_ne : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 hv₀
    field_simp
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
          ((star (orthogonalBasisVec v k.succ) ⬝ᵥ fun α ↦ hermitianBasisMatrix v α j.succ) /
              (star (orthogonalBasisVec v k.succ) ⬝ᵥ orthogonalBasisVec v k.succ)) •
            orthogonalBasisVec v k.succ =
        star (v j.succ) •
          ((v 0 / (prefixNormSq v 0 : 𝕜)) • prefixTrunc v 0 -
            (v 0 / (prefixNormSq v j.1 : 𝕜)) • prefixTrunc v j.1) := by
    have hcongr :
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
            ((star (orthogonalBasisVec v k.succ) ⬝ᵥ fun α ↦ hermitianBasisMatrix v α j.succ) /
                (star (orthogonalBasisVec v k.succ) ⬝ᵥ orthogonalBasisVec v k.succ)) •
              orthogonalBasisVec v k.succ =
          star (v j.succ) •
            ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
              ((v 0 / (prefixNormSq v k.1 : 𝕜)) • prefixTrunc v k.1 -
                (v 0 / (prefixNormSq v (k.1 + 1) : 𝕜)) • prefixTrunc v (k.1 + 1)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcoeff k (Finset.mem_filter.mp hk).2, mul_smul, prefixTrunc_telescope_step hv₀ k]
    rw [hcongr]
    congr 1
    let f : ℕ → Fin (m + 1) → 𝕜 := fun n ↦ (v 0 / (prefixNormSq v n : 𝕜)) • prefixTrunc v n
    change ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), (f k.1 - f (k.1 + 1)) =
      f 0 - f j.1
    let emb : Fin j.1 ↪ Fin m :=
      ⟨fun a ↦ ⟨a.1, lt_trans a.2 j.2⟩, fun a₁ a₂ h ↦ Fin.ext (by
        have h' := congrArg Fin.val h
        simpa using h')⟩
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) = Finset.univ.map emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [hfilt, Finset.sum_map]
    have hrange :
        ∑ a : Fin j.1, (f (emb a).1 - f ((emb a).1 + 1)) =
          ∑ n ∈ Finset.range j.1, (f n - f (n + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ f n - f (n + 1)) j.1]
      rfl
    rw [hrange, Finset.sum_range_sub']
  have hf0 : (v 0 / (prefixNormSq v 0 : 𝕜)) • prefixTrunc v 0 = Pi.single 0 1 := by
    have hv0_sq : (prefixNormSq v 0 : 𝕜) = v 0 ^ 2 := by
      rw [prefixNormSq_zero, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def, hv_real, sq]
    ext α
    refine Fin.cases ?_ (fun i ↦ ?_) α
    · simp only [Pi.smul_apply, prefixTrunc_apply, Fin.val_zero, le_refl, ↓reduceIte,
        smul_eq_mul, Pi.single_eq_same, hv0_sq, sq]
      rw [div_eq_mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hv₀ hv₀)]
    · simp [Fin.val_succ]
  rw [hsum_eq, hf0, hermitianBasisMatrix_col_succ, orthogonalBasisVec_succ]
  ext α
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Columns `j.succ` whose pivot entry `v j.succ` vanishes (the zero-entry set
$\mathcal{I}_{\mathbf{v}}$) reduce directly to `-v 0 • e_{j.succ}` without Gram–Schmidt
projections. -/
theorem orthogonalBasisVec_succ_of_eq_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} {j : Fin m} (hvj : v j.succ = 0) :
    orthogonalBasisVec v j.succ = -(v 0 • Pi.single j.succ 1) := by
  simp [orthogonalBasisVec_succ, hvj]

/-- In the Gram–Schmidt orthogonalization recurrence, columns `k` with `v k.succ = 0` (`k ∈ I_v`)
contribute zero projection, so the sum restricts to `{k | k.1 < j.1 ∧ v k.succ ≠ 0}`. -/
theorem orthogonalBasisVec_eq_gramSchmidt_nonzero_subset {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) (j : Fin m) :
    orthogonalBasisVec v j.succ =
      (fun α ↦ hermitianBasisMatrix v α j.succ) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1 ∧ v k.succ ≠ 0),
          ((star (orthogonalBasisVec v k.succ) ⬝ᵥ fun α ↦ hermitianBasisMatrix v α j.succ) /
              (star (orthogonalBasisVec v k.succ) ⬝ᵥ orthogonalBasisVec v k.succ)) •
            orthogonalBasisVec v k.succ := by
  classical
  rw [orthogonalBasisVec_eq_gramSchmidt hv₀ hv_real j]
  congr 1
  refine (Finset.sum_subset (fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1) ?_).symm
  intro k hk hnot
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk hnot
  have hvk : v k.succ = 0 := hnot hk
  have hkj : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hk
  have hzero :
      star (orthogonalBasisVec v k.succ) ⬝ᵥ (fun α ↦ hermitianBasisMatrix v α j.succ) = 0 := by
    rw [orthogonalBasisVec_succ_of_eq_zero hvk, star_neg, star_smul, neg_dotProduct,
      smul_dotProduct, star_single_dotProduct, hermitianBasisMatrix_succ_succ]
    simp [hkj]
  rw [hzero, zero_div, zero_smul]

/-- Normalization of `orthogonalBasisVec v` via the Gram-determinant square-root factor
`prefixNorm v j.1 / (v 0 * prefixNorm v (j.1 + 1))` recovers `unitaryBasisCol v j.succ`. -/
theorem smul_orthogonalBasisVec_eq_unitaryBasisCol {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (j : Fin m) :
    ((prefixNorm v j.1 : 𝕜) / (v 0 * (prefixNorm v (j.1 + 1) : 𝕜))) •
        orthogonalBasisVec v j.succ =
      unitaryBasisCol v j.succ := by
  have hpj_ne : (prefixNorm v j.1 : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNorm_pos hv₀ j.1).ne'
  have hpj1_ne : (prefixNorm v (j.1 + 1) : 𝕜) ≠ 0 := by
    exact_mod_cast (prefixNorm_pos hv₀ (j.1 + 1)).ne'
  have hp_sq : (prefixNormSq v j.1 : 𝕜) = (prefixNorm v j.1 : 𝕜) ^ 2 := by
    rw [← sq_prefixNorm v j.1, RCLike.ofReal_pow]
  ext α
  simp only [orthogonalBasisVec_succ, unitaryBasisCol_succ, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, hp_sq]
  field_simp

/-- When `v 0` is real and strictly positive (`star (v 0) = v 0` and `0 < RCLike.re (v 0)`),
normalizing every `orthogonalBasisVec v i` by its Euclidean norm produces column `i` of
`unitaryBasisMatrix v`. -/
theorem inv_norm_smul_orthogonalBasisVec_eq_unitaryBasisCol {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv_real : star (v 0) = v 0) (hv_pos : 0 < RCLike.re (v 0))
    (i : Fin (m + 1)) :
    (‖WithLp.toLp 2 (orthogonalBasisVec v i)‖ : 𝕜)⁻¹ • orthogonalBasisVec v i =
      unitaryBasisCol v i := by
  have hv_im : RCLike.im (v 0) = 0 := by
    have him := congrArg RCLike.im hv_real
    rw [RCLike.star_def, RCLike.conj_im] at him
    linarith
  have hv0_eq : v 0 = (RCLike.re (v 0) : 𝕜) := by
    apply RCLike.ext
    · simp
    · simp [hv_im]
  have hv₀ : v 0 ≠ 0 := by
    rw [hv0_eq]
    exact_mod_cast hv_pos.ne'
  have hv0_norm : ‖v 0‖ = RCLike.re (v 0) := by
    conv_lhs => rw [hv0_eq]
    rw [RCLike.norm_ofReal, abs_of_pos hv_pos]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · have hnsq :
        ‖WithLp.toLp 2 (orthogonalBasisVec v j.succ)‖ ^ 2 =
          (‖v 0‖ * prefixNorm v (j.1 + 1) / prefixNorm v j.1) ^ 2 := by
      have hdot := star_orthogonalBasisVec_dotProduct_self hv₀ hv_real j
      rw [star_dotProduct_self_eq_norm_sq''] at hdot
      have hv02 : v 0 ^ 2 = ((‖v 0‖ ^ 2 : ℝ) : 𝕜) := by
        conv_lhs => rw [hv0_eq]
        rw [hv0_norm, RCLike.ofReal_pow]
      rw [hv02, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_div] at hdot
      have hreal : ‖WithLp.toLp 2 (orthogonalBasisVec v j.succ)‖ ^ 2 =
          ‖v 0‖ ^ 2 * prefixNormSq v (j.1 + 1) / prefixNormSq v j.1 :=
        (FaithfulSMul.algebraMap_injective ℝ 𝕜) hdot
      rw [hreal, ← sq_prefixNorm v (j.1 + 1), ← sq_prefixNorm v j.1]
      ring
    have hrhs_nonneg : 0 ≤ ‖v 0‖ * prefixNorm v (j.1 + 1) / prefixNorm v j.1 :=
      div_nonneg (mul_nonneg (norm_nonneg _) (prefixNorm_nonneg _ _)) (prefixNorm_nonneg _ _)
    have hnorm :
        ‖WithLp.toLp 2 (orthogonalBasisVec v j.succ)‖ =
          ‖v 0‖ * prefixNorm v (j.1 + 1) / prefixNorm v j.1 := by
      have hsq := congrArg Real.sqrt hnsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nonneg] at hsq
    have hcast :
        (‖WithLp.toLp 2 (orthogonalBasisVec v j.succ)‖ : 𝕜)⁻¹ =
          (prefixNorm v j.1 : 𝕜) / (v 0 * (prefixNorm v (j.1 + 1) : 𝕜)) := by
      rw [hnorm, hv0_norm, RCLike.ofReal_div, RCLike.ofReal_mul, ← hv0_eq, inv_div]
    rw [hcast, smul_orthogonalBasisVec_eq_unitaryBasisCol hv₀ j]

end Papers.arxiv_2407_06834
