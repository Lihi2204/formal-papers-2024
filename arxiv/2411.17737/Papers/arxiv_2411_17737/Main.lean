module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia yaning, Shengyong Pan, "The Smith
   normal form of the Q-walk matrix of the Dynkin graph $A_n$", arXiv:2411.17737,
   https://arxiv.org/abs/2411.17737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17737.EvenCase
public import Papers.arxiv_2411_17737.OddCase
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Section 4: Concluding Theorems — Rank, Smith Normal Form, and Invariant Factors of `W_Q(A_n)`

Formalization of Section 4 of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`),
unifying the even and odd cases for every `n : ℕ`:

- **Rank formula (`rank_qWalkMatrix_pathGraph`)**: `rank W_Q(A_n) = ⌈n / 2⌉` for all `n : ℕ`.
- **Smith normal form (`exists_gl_equiv_qWalkMatrix_pathGraph_snf`)**: for all `n : ℕ`,
  `W_Q(A_n)` is unimodularly equivalent over `ℤ` (`U * W_Q(A_n) * V = D` with `U, V ∈ SL_n(ℤ)`)
  to `diag(1, 2, ..., 2, 0, ..., 0)` with `⌈n / 2⌉` nonzero entries (`1` once and `2` repeated
  `⌈n / 2⌉ - 1` times).
- **Uniqueness (`snf_qWalkMatrix_pathGraph_unique`)**: any nonnegative divisible diagonal form
  `GL_n(ℤ)`-equivalent to `W_Q(A_n)` equals `snfDiagOneTwos n (halfCeil n)`.
- **Determinant divisors and invariant factors (`detDivisor_qWalkMatrix_pathGraph`,
  `invariantFactor_qWalkMatrix_pathGraph`)**: exact closed forms `D_k = 2^(k - 1)` (`1 ≤ k ≤ r`)
  and `D_k = 0` (`r < k ≤ n`), and `d_1 = 1`, `d_k = 2` (`2 ≤ k ≤ r`), `d_k = 0` (`r < k ≤ n`).
- **Non-vacuity witnesses (`n = 1, 2, 3, 4`)**: explicit verification on concrete Dynkin
  graphs `A_1`, `A_2`, `A_3`, `A_4`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open SimpleGraph Matrix

/-! ### 1. Unified Rank and Smith Normal Form Theorems for All `n : ℕ` -/

section MainResults

/-- **Main Rank Theorem** (`arXiv:2411.17737`, Section 4): for any `n : ℕ`, the rank of the
`Q`-walk matrix `W_Q(A_n)` of the Dynkin graph `A_n` equals `⌈n / 2⌉`. -/
theorem rank_qWalkMatrix_pathGraph (n : ℕ) :
    (qWalkMatrix (pathGraph n) ℝ).rank = halfCeil n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hn : n = 2 * r := by omega
    subst hn
    exact cor_3_3_rank_qWalkMatrix_even r
  · have hr1 : 1 ≤ r + 1 := by omega
    have hn : n = 2 * (r + 1) - 1 := by omega
    subst hn
    exact cor_3_9_rank_qWalkMatrix_odd hr1

/-- **Main Smith Normal Form Theorem** (`arXiv:2411.17737`, Section 4): for any `n : ℕ`, the
`Q`-walk matrix `W_Q(A_n)` is unimodularly equivalent over `ℤ` (`U.det = 1`, `V.det = 1`) to
`diag(1, 2, ..., 2, 0, ..., 0)` with `r = ⌈n / 2⌉` nonzero entries. -/
theorem exists_gl_equiv_qWalkMatrix_pathGraph_snf (n : ℕ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph n) ℤ * V =
          Matrix.diagonal (snfDiagOneTwos n (halfCeil n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, Matrix.det_one, Matrix.det_one, ?_⟩
    ext i
    exact Fin.elim0 i
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr1 : 1 ≤ r := by omega
      have hn2r : n = 2 * r := by omega
      subst hn2r
      exact cor_3_6_snf_even hr1
    · have hr1 : 1 ≤ r + 1 := by omega
      have hn2r : n = 2 * (r + 1) - 1 := by omega
      subst hn2r
      exact cor_3_11_snf_odd hr1

/-- Uniqueness of the Smith normal form of `W_Q(A_n)`: any nonnegative, divisibility-ordered
diagonal matrix `GL_n(ℤ)`-equivalent to `W_Q(A_n)` has diagonal `snfDiagOneTwos n (halfCeil n)`. -/
theorem snf_qWalkMatrix_pathGraph_unique (n : ℕ)
    {L R : Matrix.GeneralLinearGroup (Fin n) ℤ} {d : Fin n → ℤ}
    (hd_nonneg : ∀ i : Fin n, 0 ≤ d i)
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (hLR : (L : Matrix (Fin n) (Fin n) ℤ) * qWalkMatrix (pathGraph n) ℤ *
      (R : Matrix (Fin n) (Fin n) ℤ) = Matrix.diagonal d) :
    d = snfDiagOneTwos n (halfCeil n) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl_equiv_qWalkMatrix_pathGraph_snf n
  have hU_unit : IsUnit U.det := by
    rw [hU]
    exact isUnit_one
  have hV_unit : IsUnit V.det := by
    rw [hV]
    exact isUnit_one
  let Ugl : Matrix.GeneralLinearGroup (Fin n) ℤ := Matrix.GeneralLinearGroup.mk'' U hU_unit
  let Vgl : Matrix.GeneralLinearGroup (Fin n) ℤ := Matrix.GeneralLinearGroup.mk'' V hV_unit
  have hrel : (L * Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) *
      Matrix.diagonal (snfDiagOneTwos n (halfCeil n)) *
      (Vgl⁻¹ * R : Matrix.GeneralLinearGroup (Fin n) ℤ) = Matrix.diagonal d := by
    have hU_coe : (Ugl : Matrix (Fin n) (Fin n) ℤ) = U := rfl
    have hV_coe : (Vgl : Matrix (Fin n) (Fin n) ℤ) = V := rfl
    have hU_inv : ((Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
        U = 1 := by
      rw [← hU_coe, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hV_inv : V *
        ((Vgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      rw [← hV_coe, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      ((L * Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
          Matrix.diagonal (snfDiagOneTwos n (halfCeil n)) *
          ((Vgl⁻¹ * R : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
          = (L : Matrix (Fin n) (Fin n) ℤ) *
              (((Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
                (U * qWalkMatrix (pathGraph n) ℤ * V) *
                ((Vgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) *
              (R : Matrix (Fin n) (Fin n) ℤ) := by
            rw [hUV]
            simp only [Units.val_mul, Matrix.mul_assoc]
      _ = (L : Matrix (Fin n) (Fin n) ℤ) * qWalkMatrix (pathGraph n) ℤ *
            (R : Matrix (Fin n) (Fin n) ℤ) := by
            have hmid :
                ((Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
                  (U * qWalkMatrix (pathGraph n) ℤ * V) *
                  ((Vgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
                qWalkMatrix (pathGraph n) ℤ := by
              calc
                ((Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
                    (U * qWalkMatrix (pathGraph n) ℤ * V) *
                    ((Vgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
                    = (((Ugl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
                          Matrix (Fin n) (Fin n) ℤ) * U) *
                        qWalkMatrix (pathGraph n) ℤ *
                        (V * ((Vgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
                          Matrix (Fin n) (Fin n) ℤ)) := by
                      simp only [Matrix.mul_assoc]
                _ = qWalkMatrix (pathGraph n) ℤ := by
                      rw [hU_inv, hV_inv, Matrix.one_mul, Matrix.mul_one]
            rw [hmid]
      _ = Matrix.diagonal d := hLR
  exact (Matrix.smith_normal_form_unique
    (snfDiagOneTwos_nonneg n (halfCeil n)) hd_nonneg
    (fun i j hij ↦ snfDiagOneTwos_dvd_of_le n (halfCeil n) hij) hd_dvd
    (L * Ugl⁻¹) (Vgl⁻¹ * R) hrel).symm

private lemma detDivisor_dvd_mul_mul {n : ℕ} (M P Q : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    detDivisor M k ∣ detDivisor (P * M * Q) k := by
  rw [detDivisor_def, detDivisor_def]
  refine Finset.dvd_gcd fun p _ ↦ ?_
  exact Matrix.dvd_det_submatrix_mul_mul
    (fun f g ↦ Finset.gcd_dvd (Finset.mem_univ (f, g))) P Q p.1 p.2

private lemma detDivisor_unit_mul_unit {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix.GeneralLinearGroup (Fin n) ℤ) (k : ℕ) :
    detDivisor ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) k =
      detDivisor M k := by
  refine Int.dvd_antisymm (detDivisor_nonneg _ _) (detDivisor_nonneg _ _) ?_
    (detDivisor_dvd_mul_mul M _ _ k)
  have h := detDivisor_dvd_mul_mul
    ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ))
    (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) k
  have hinv : (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
      ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) = M := by
    calc
      (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          ((U : Matrix (Fin n) (Fin n) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
          (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)
          = ((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (U : Matrix (Fin n) (Fin n) ℤ)) * M *
              ((V : Matrix (Fin n) (Fin n) ℤ) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)) := by
            simp only [Matrix.mul_assoc]
      _ = M := by simp
  rwa [hinv] at h

private lemma detDivisor_diagonal_of_dvd {n : ℕ} {c : Fin n → ℤ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → c i ∣ c j)
    {k : ℕ} (hk : k ≤ n) :
    detDivisor (Matrix.diagonal c) k = ∏ j : Fin k, c (Fin.castLE hk j) := by
  have hprod_nonneg : 0 ≤ ∏ j : Fin k, c (Fin.castLE hk j) :=
    Finset.prod_nonneg fun j _ ↦ hc_nonneg _
  refine Int.dvd_antisymm (detDivisor_nonneg _ _) hprod_nonneg ?_ ?_
  · rw [detDivisor_def]
    have hlead : ((Matrix.diagonal c).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
        ∏ j : Fin k, c (Fin.castLE hk j) := by
      rw [Matrix.submatrix_diagonal _ _ (Fin.castLE_injective hk), Matrix.det_diagonal]
      rfl
    exact hlead ▸ Finset.gcd_dvd (Finset.mem_univ (Fin.castLE hk, Fin.castLE hk))
  · rw [detDivisor_def]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    have h1 : ∀ ⦃i j : Fin n⦄, i ≤ j → (1 : Fin n → ℤ) i ∣ (1 : Fin n → ℤ) j :=
      fun _ _ _ ↦ dvd_rfl
    have h := Matrix.prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal
      hc_dvd h1 (1 : Matrix (Fin n) (Fin n) ℤ) hk p.1 p.2
    simpa [Matrix.diagonal_one, Matrix.mul_one] using h

/-- Closed formula for the `k`-th determinant divisor `D_k(W_Q(A_n))` (`k ≤ n`):
- `D_0 = 1`;
- `D_k = 2^(k - 1)` for `1 ≤ k ≤ ⌈n / 2⌉`;
- `D_k = 0` for `⌈n / 2⌉ < k ≤ n`. -/
theorem detDivisor_qWalkMatrix_pathGraph (n k : ℕ) (hk : k ≤ n) :
    detDivisor (qWalkMatrix (pathGraph n) ℤ) k =
      if k = 0 then 1 else if k ≤ halfCeil n then (2 : ℤ) ^ (k - 1) else 0 := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl_equiv_qWalkMatrix_pathGraph_snf n
  let Ugl : Matrix.GeneralLinearGroup (Fin n) ℤ :=
    Matrix.GeneralLinearGroup.mk'' U (hU ▸ isUnit_one)
  let Vgl : Matrix.GeneralLinearGroup (Fin n) ℤ :=
    Matrix.GeneralLinearGroup.mk'' V (hV ▸ isUnit_one)
  have hdet : detDivisor (qWalkMatrix (pathGraph n) ℤ) k =
      detDivisor (Matrix.diagonal (snfDiagOneTwos n (halfCeil n))) k := by
    rw [← hUV]
    exact (detDivisor_unit_mul_unit Ugl (qWalkMatrix (pathGraph n) ℤ) Vgl k).symm
  rw [hdet, detDivisor_diagonal_of_dvd (snfDiagOneTwos_nonneg n (halfCeil n))
    (fun i j hij ↦ snfDiagOneTwos_dvd_of_le n (halfCeil n) hij) hk]
  split_ifs with hk0 hkr
  · subst hk0
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [Fin.prod_univ_succ]
    have h0 : snfDiagOneTwos n (halfCeil n) (Fin.castLE hk 0) = 1 := by
      simp [snfDiagOneTwos_def]
    rw [h0, one_mul]
    have hrest : ∀ j : Fin m,
        snfDiagOneTwos n (halfCeil n) (Fin.castLE hk j.succ) = 2 := by
      intro j
      simp only [snfDiagOneTwos_def, Fin.val_castLE, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hj_lt : (j : ℕ) + 1 < halfCeil n := by omega
      simp [hj_lt]
    simp [hrest]
  · have hmem : (⟨halfCeil n, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ hmem]
    have hzero : snfDiagOneTwos n (halfCeil n) (Fin.castLE hk ⟨halfCeil n, by omega⟩) = 0 := by
      have hpos : 0 < ((Fin.castLE hk ⟨halfCeil n, by omega⟩ : Fin n) : ℕ) := by
        simp only [Fin.val_castLE]
        have : 1 ≤ n := by omega
        have : 1 ≤ halfCeil n := by
          simp only [halfCeil_def]
          omega
        omega
      exact snfDiagOneTwos_apply_ge hpos (le_refl (halfCeil n))
    rw [hzero, zero_mul]

/-- Closed formula for the `(i + 1)`-th invariant factor `d_{i+1}(W_Q(A_n))` (`i + 1 ≤ n`):
`d_1 = 1`, `d_{i+1} = 2` for `1 ≤ i` with `i + 1 ≤ ⌈n / 2⌉`, and `d_{i+1} = 0` for
`⌈n / 2⌉ < i + 1 ≤ n`. -/
theorem invariantFactor_qWalkMatrix_pathGraph (n i : ℕ) (hi : i + 1 ≤ n) :
    invariantFactor (qWalkMatrix (pathGraph n) ℤ) i =
      if i = 0 then 1 else if i + 1 ≤ halfCeil n then 2 else 0 := by
  by_cases hi0 : i = 0
  · subst hi0
    have hr1 : 1 ≤ halfCeil n := by
      simp only [halfCeil_def]
      omega
    rw [invariantFactor_def, detDivisor_qWalkMatrix_pathGraph n 1 hi, detDivisor_zero]
    simp [hr1]
  · by_cases hir : i + 1 ≤ halfCeil n
    · have hi_le : i ≤ halfCeil n := by omega
      rw [invariantFactor_def, detDivisor_qWalkMatrix_pathGraph n (i + 1) hi,
        detDivisor_qWalkMatrix_pathGraph n i (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hir, hi0, hi_le]
      have hpow : (2 : ℤ) ^ (i + 1 - 1) = (2 : ℤ) ^ (i - 1) * 2 := by
        have hexp : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hexp, pow_succ]
      rw [hpow, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))]
    · rw [invariantFactor_def, detDivisor_qWalkMatrix_pathGraph n (i + 1) hi,
        detDivisor_qWalkMatrix_pathGraph n i (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hir, hi0]
      split_ifs <;> simp

end MainResults

/-! ### 2. Non-Vacuity Witnesses on Concrete Dynkin Graphs `A_1`, `A_2`, `A_3`, `A_4` -/

section NonVacuityWitnesses

/-- Concrete evaluation on `A_1`: `W_Q(A_1) = [1]`, rank `1`, and SNF `diag(1)`. -/
theorem nonvacuity_pathGraph_one :
    qWalkMatrix (pathGraph 1) ℤ 0 0 = 1 ∧
      (qWalkMatrix (pathGraph 1) ℝ).rank = 1 ∧
      ∃ U V : Matrix (Fin 1) (Fin 1) ℤ,
        U.det = 1 ∧ V.det = 1 ∧
          U * qWalkMatrix (pathGraph 1) ℤ * V = Matrix.diagonal (snfDiagOneTwos 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [qWalkMatrix_apply]
  · simpa [halfCeil_def] using rank_qWalkMatrix_pathGraph 1
  · simpa [halfCeil_def] using exists_gl_equiv_qWalkMatrix_pathGraph_snf 1

/-- Concrete evaluation on `A_2`: `W_Q(A_2)` has `(0, 1)`-entry `2`, rank `1`, and SNF
`diag(1, 0)`. -/
theorem nonvacuity_pathGraph_two :
    qWalkMatrix (pathGraph 2) ℤ 0 1 = 2 ∧
      (qWalkMatrix (pathGraph 2) ℝ).rank = 1 ∧
      ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,
        U.det = 1 ∧ V.det = 1 ∧
          U * qWalkMatrix (pathGraph 2) ℤ * V = Matrix.diagonal (snfDiagOneTwos 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simpa [halfCeil_def] using rank_qWalkMatrix_pathGraph 2
  · simpa [halfCeil_def] using exists_gl_equiv_qWalkMatrix_pathGraph_snf 2

/-- Concrete evaluation on `A_3`: `W_Q(A_3)` has `(1, 1)`-entry `4`, rank `2`, and SNF
`diag(1, 2, 0)`. -/
theorem nonvacuity_pathGraph_three :
    qWalkMatrix (pathGraph 3) ℤ 1 1 = 4 ∧
      (qWalkMatrix (pathGraph 3) ℝ).rank = 2 ∧
      ∃ U V : Matrix (Fin 3) (Fin 3) ℤ,
        U.det = 1 ∧ V.det = 1 ∧
          U * qWalkMatrix (pathGraph 3) ℤ * V = Matrix.diagonal (snfDiagOneTwos 3 2) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simpa [halfCeil_def] using rank_qWalkMatrix_pathGraph 3
  · simpa [halfCeil_def] using exists_gl_equiv_qWalkMatrix_pathGraph_snf 3

/-- Concrete evaluation on `A_4`: `W_Q(A_4)` has `(1, 1)`-entry `4`, rank `2`, and SNF
`diag(1, 2, 0, 0)`. -/
theorem nonvacuity_pathGraph_four :
    qWalkMatrix (pathGraph 4) ℤ 1 1 = 4 ∧
      (qWalkMatrix (pathGraph 4) ℝ).rank = 2 ∧
      ∃ U V : Matrix (Fin 4) (Fin 4) ℤ,
        U.det = 1 ∧ V.det = 1 ∧
          U * qWalkMatrix (pathGraph 4) ℤ * V = Matrix.diagonal (snfDiagOneTwos 4 2) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simpa [halfCeil_def] using rank_qWalkMatrix_pathGraph 4
  · simpa [halfCeil_def] using exists_gl_equiv_qWalkMatrix_pathGraph_snf 4

end NonVacuityWitnesses

end Papers.arxiv_2411_17737
