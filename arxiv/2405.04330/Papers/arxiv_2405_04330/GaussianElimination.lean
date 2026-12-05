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

/-!
# Gaussian Elimination with Local and Near-Local Maximum Volume Pivoting (`arXiv:2405.04330`)

Formalizes the main rank-revealing theorems for Gaussian elimination from Sections 3 and 5.1.3 of
Anil Damle, Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`):

- Miranian–Gu singular-value bounds `miranianGu_leading_sv_le` (`eq:FirstInequalitynear`) and
  `miranianGu_trailing_sv_le` (`eq:eq2near`) for local and near-local maximum volume GE pivots.
- Sufficiency theorems `sufficientLUnear` (`thm.sufficientLUnear`, `μ = 1 + 5γ²k√(mn)`) and
  `sufficientLU` (`thm.sufficientLU`, `μ = 1 + 5k√(mn)`).

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### Miranian–Gu Bounds and Sufficiency for Local / Near-Local MaxVol GE -/

section SufficientLU

private lemma sqrt_mul_nat_mul_nonneg (a b : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.sqrt ((a : ℝ) * (b : ℝ)) * γ = Real.sqrt (γ ^ 2 * (b : ℝ) * (a : ℝ)) := by
  conv_lhs =>
    rw [mul_comm, ← Real.sqrt_sq hγ, ← Real.sqrt_mul (sq_nonneg γ)]
  congr 1
  ring

private lemma miranianGu_factor_le (γ : ℝ) (hγ : 1 ≤ γ) {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) +
      Real.sqrt ((1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
        (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≤
      1 + 5 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0).trans_le hm
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0).trans_le hn
    have hmk : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
    have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    have hsqrt_mn : Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        Real.sqrt ((m : ℝ) * (n : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul hmk hnk (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    let g := γ ^ 2
    have hg : 1 ≤ g := by dsimp [g]; nlinarith
    have hprod_le : (1 + g * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
        (1 + g * (k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        (1 + 2 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 := by
      have hg2 : g ≤ g ^ 2 := by nlinarith
      have hkm : (k : ℝ) * ((m - k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
        have h1 : (k : ℝ) * ((m - k : ℕ) : ℝ) ≤ (k : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmk (Nat.cast_nonneg _)
        have h2 : 1 ≤ (k : ℝ) * (n : ℝ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) * (m : ℝ))]
      have hkn : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
        have h1 : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg _)
        have h2 : 1 ≤ (k : ℝ) * (m : ℝ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) * (n : ℝ))]
      have hgm : g * (k : ℝ) * ((m - k : ℕ) : ℝ) ≤ g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
        calc g * (k : ℝ) * ((m - k : ℕ) : ℝ)
            = g * ((k : ℝ) * ((m - k : ℕ) : ℝ)) := by ring
          _ ≤ g ^ 2 * ((k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) :=
              mul_le_mul hg2 hkm (by positivity) (by positivity)
          _ = g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by ring
      have hgn : g * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
        calc g * (k : ℝ) * ((n - k : ℕ) : ℝ)
            = g * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
          _ ≤ g ^ 2 * ((k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) :=
              mul_le_mul hg2 hkn (by positivity) (by positivity)
          _ = g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by ring
      have hgmn : g ^ 2 * (k : ℝ) ^ 2 * ((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤
          g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
        calc g ^ 2 * (k : ℝ) ^ 2 * ((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)
            = (g ^ 2 * (k : ℝ) ^ 2) * (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
          _ ≤ (g ^ 2 * (k : ℝ) ^ 2) * ((m : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hmk hnk (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
          _ = g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by ring
      have hlhs : (1 + g * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
          (1 + g * (k : ℝ) * ((n - k : ℕ) : ℝ)) =
          1 + g * (k : ℝ) * ((m - k : ℕ) : ℝ) + g * (k : ℝ) * ((n - k : ℕ) : ℝ) +
            g ^ 2 * (k : ℝ) ^ 2 * ((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by ring
      have hexp : (1 + 2 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 =
          1 + 4 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) +
            4 * (g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) := by
        have hsq : Real.sqrt ((m : ℝ) * (n : ℝ)) ^ 2 = (m : ℝ) * (n : ℝ) :=
          Real.sq_sqrt (by positivity)
        calc (1 + 2 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2
            = 1 + 4 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) +
                4 * g ^ 2 * (k : ℝ) ^ 2 * (Real.sqrt ((m : ℝ) * (n : ℝ)) ^ 2) := by ring
          _ = 1 + 4 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) +
                4 * (g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) := by rw [hsq]; ring
      rw [hlhs, hexp]
      have hsqrt_nn : 0 ≤ 4 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by positivity
      have hB_nn : 0 ≤ g ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by positivity
      linarith
    have hsqrt_prod : Real.sqrt ((1 + g * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
        (1 + g * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≤
        1 + 2 * g * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) :=
      (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [g] at hsqrt_prod
    have hfirst : 2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        2 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_mn (by positivity)
    have hgk_nn : 0 ≤ γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by positivity
    linarith

private lemma permuted_block_decomp {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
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

/-- Miranian–Gu leading singular-value bound (`eq:FirstInequalitynear`) for any `γ`-near-local
maximum volume partial LU pivot: `σ_j(A₁₁) ≤ σ_j(A) ≤ (2γ²k√((m-k)(n-k)) + ...) σ_j(A₁₁)`. -/
theorem miranianGu_leading_sv_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ)
    {j : ℕ} (hj : j < k) :
    Matrix.matrixSingularValue F.A11 j ≤ Matrix.matrixSingularValue A j ∧
      Matrix.matrixSingularValue A j ≤
        (2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) +
          Real.sqrt ((1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
            (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)))) *
          Matrix.matrixSingularValue F.A11 j := by
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨⟨hBmax, hCmax⟩, hinvS⟩ := interpolativeBoundsGE_of_isNearLocalMaxVol F hmaxvol
  have hlow : Matrix.matrixSingularValue F.A11 j ≤ Matrix.matrixSingularValue A j := by
    rw [PartialLU.A11_def, ← Matrix.matrixSingularValue_orthogonal_mul
      (permMatrix_mem_orthogonalGroup F.rowPerm) A, ← Matrix.matrixSingularValue_mul_orthogonal
      _ (permMatrix_mem_orthogonalGroup F.colPerm)]
    exact Matrix.matrixSingularValue_submatrix_le F.permuted (headEmb F.hk_m).injective
      (headEmb F.hk_n).injective j
  have hA_perm : Matrix.matrixSingularValue A j = Matrix.matrixSingularValue F.permuted j := by
    rw [PartialLU.permuted_def,
      Matrix.matrixSingularValue_mul_orthogonal _ (permMatrix_mem_orthogonalGroup F.colPerm),
      Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
  let B := F.A21 * F.A11⁻¹
  let C := F.A11⁻¹ * F.A12
  have hdecomp := permuted_block_decomp F
  let M_B := Real.sqrt (γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ))
  let M_C := Real.sqrt (γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))
  let M_gap := 2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
  have hB0 : l2OpNorm B ≤
      Real.sqrt (((m - k : ℕ) : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm B := by
    simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm B
  have hB : l2OpNorm B ≤ M_B := by
    refine hB0.trans ?_
    refine (mul_le_mul_of_nonneg_left hBmax (Real.sqrt_nonneg _)).trans_eq ?_
    exact sqrt_mul_nat_mul_nonneg (m - k) k hγ0
  have hC0 : l2OpNorm C ≤
      Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
    simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
  have hC : l2OpNorm C ≤ M_C := by
    refine hC0.trans ?_
    refine (mul_le_mul_of_nonneg_left hCmax (Real.sqrt_nonneg _)).trans_eq ?_
    simpa only [mul_comm (k : ℝ) ((n - k : ℕ) : ℝ)] using sqrt_mul_nat_mul_nonneg (n - k) k hγ0
  have hgap : l2OpNorm F.schur * l2OpNorm F.A11⁻¹ ≤ M_gap := by
    have hS : l2OpNorm F.schur ≤ Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
        Matrix.entryMaxNorm F.schur := l2OpNorm_le_sqrt_mul_entryMaxNorm F.schur
    have hI : l2OpNorm F.A11⁻¹ ≤ Real.sqrt ((k : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm F.A11⁻¹ :=
      l2OpNorm_le_sqrt_mul_entryMaxNorm F.A11⁻¹
    have hkk : Real.sqrt ((k : ℝ) * (k : ℝ)) = (k : ℝ) := by
      rw [← sq, Real.sqrt_sq (Nat.cast_nonneg k)]
    rw [hkk] at hI
    have hS_nn : 0 ≤ Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
        Matrix.entryMaxNorm F.schur :=
      mul_nonneg (Real.sqrt_nonneg _) (Matrix.entryMaxNorm_nonneg _)
    calc l2OpNorm F.schur * l2OpNorm F.A11⁻¹
        ≤ (Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm F.schur) *
            ((k : ℝ) * Matrix.entryMaxNorm F.A11⁻¹) :=
          mul_le_mul hS hI (l2OpNorm_nonneg _) hS_nn
      _ = (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
            (Matrix.entryMaxNorm F.A11⁻¹ * Matrix.entryMaxNorm F.schur) := by ring
      _ ≤ (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (γ + γ ^ 2) :=
          mul_le_mul_of_nonneg_left hinvS (by positivity)
      _ ≤ (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (2 * γ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = M_gap := by dsimp [M_gap]; ring
  have hup := leading_sv_upper_of_blockSchur F.hk_m F.hk_n F.permuted F.A11 F.hA11_det B C F.schur
    hdecomp hgap hB hC hj
  have hMB_sq : M_B ^ 2 = γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hMC_sq : M_C ^ 2 = γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [← hA_perm, hMB_sq, hMC_sq] at hup
  exact ⟨hlow, hup⟩

/-- Miranian–Gu trailing singular-value bound (`eq:eq2near`) for any `γ`-near-local maximum volume
partial LU pivot. -/
theorem miranianGu_trailing_sv_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (F : PartialLU A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ)
    {j : ℕ} (hj : j < min m n - k) :
    Matrix.matrixSingularValue A (k + j) ≤ Matrix.matrixSingularValue F.schur j ∧
      Matrix.matrixSingularValue F.schur j ≤
        (2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) +
          Real.sqrt ((1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
            (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)))) *
          Matrix.matrixSingularValue A (k + j) := by
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨⟨hBmax, hCmax⟩, hinvS⟩ := interpolativeBoundsGE_of_isNearLocalMaxVol F hmaxvol
  have hlow : Matrix.matrixSingularValue A (k + j) ≤ Matrix.matrixSingularValue F.schur j := by
    rw [← schurComplement_sv_eq_sub_approx F j]
    exact Matrix.matrixSingularValue_le_matrixSingularValue_sub_of_rank_le A F.rank_approx_le j
  have hA_perm : Matrix.matrixSingularValue A (k + j) =
      Matrix.matrixSingularValue F.permuted (k + j) := by
    rw [PartialLU.permuted_def,
      Matrix.matrixSingularValue_mul_orthogonal _ (permMatrix_mem_orthogonalGroup F.colPerm),
      Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
  let B := F.A21 * F.A11⁻¹
  let C := F.A11⁻¹ * F.A12
  have hdecomp := permuted_block_decomp F
  let M_B := Real.sqrt (γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ))
  let M_C := Real.sqrt (γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))
  let M_gap := 2 * γ ^ 2 * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
  have hB0 : l2OpNorm B ≤
      Real.sqrt (((m - k : ℕ) : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm B := by
    simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm B
  have hB : l2OpNorm B ≤ M_B := by
    refine hB0.trans ?_
    refine (mul_le_mul_of_nonneg_left hBmax (Real.sqrt_nonneg _)).trans_eq ?_
    exact sqrt_mul_nat_mul_nonneg (m - k) k hγ0
  have hC0 : l2OpNorm C ≤
      Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
    simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
  have hC : l2OpNorm C ≤ M_C := by
    refine hC0.trans ?_
    refine (mul_le_mul_of_nonneg_left hCmax (Real.sqrt_nonneg _)).trans_eq ?_
    simpa only [mul_comm (k : ℝ) ((n - k : ℕ) : ℝ)] using sqrt_mul_nat_mul_nonneg (n - k) k hγ0
  have hgap : l2OpNorm F.schur * l2OpNorm F.A11⁻¹ ≤ M_gap := by
    have hS : l2OpNorm F.schur ≤ Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
        Matrix.entryMaxNorm F.schur := l2OpNorm_le_sqrt_mul_entryMaxNorm F.schur
    have hI : l2OpNorm F.A11⁻¹ ≤ Real.sqrt ((k : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm F.A11⁻¹ :=
      l2OpNorm_le_sqrt_mul_entryMaxNorm F.A11⁻¹
    have hkk : Real.sqrt ((k : ℝ) * (k : ℝ)) = (k : ℝ) := by
      rw [← sq, Real.sqrt_sq (Nat.cast_nonneg k)]
    rw [hkk] at hI
    have hS_nn : 0 ≤ Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
        Matrix.entryMaxNorm F.schur :=
      mul_nonneg (Real.sqrt_nonneg _) (Matrix.entryMaxNorm_nonneg _)
    calc l2OpNorm F.schur * l2OpNorm F.A11⁻¹
        ≤ (Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm F.schur) *
            ((k : ℝ) * Matrix.entryMaxNorm F.A11⁻¹) :=
          mul_le_mul hS hI (l2OpNorm_nonneg _) hS_nn
      _ = (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
            (Matrix.entryMaxNorm F.A11⁻¹ * Matrix.entryMaxNorm F.schur) := by ring
      _ ≤ (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (γ + γ ^ 2) :=
          mul_le_mul_of_nonneg_left hinvS (by positivity)
      _ ≤ (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (2 * γ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = M_gap := by dsimp [M_gap]; ring
  have hup := trailing_sv_upper_of_blockSchur F.hk_m F.hk_n F.permuted F.A11 F.hA11_det B C F.schur
    hdecomp hgap hB hC hj
  have hMB_sq : M_B ^ 2 = γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hMC_sq : M_C ^ 2 = γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [← hA_perm, hMB_sq, hMC_sq] at hup
  exact ⟨hlow, hup⟩

/-- **GE with near-local maximum volume pivoting is a rank-revealer (`thm.sufficientLUnear`)**:
any `γ`-near-local maximum volume partial LU factorization satisfies `IsRankRevealerApprox` with
`μ = 1 + 5γ²k√(mn)` and `InterpolativeBoundsGE F γ`. -/
theorem sufficientLUnear {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) {γ : ℝ}
    (hmaxvol : IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)) γ) :
    IsRankRevealerApprox A F.approx k (1 + 5 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsGE F γ := by
  have hγ : 1 ≤ γ := hmaxvol.one_le
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨hinterp, _⟩ := interpolativeBoundsGE_of_isNearLocalMaxVol F hmaxvol
  let μ := 1 + 5 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))
  have hμ : 1 ≤ μ := by
    dsimp [μ]
    have hnn : 0 ≤ 5 * γ ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by positivity
    linarith
  have hμ_pos : 0 < μ := by linarith
  have hfac := miranianGu_factor_le γ hγ F.hk_m F.hk_n
  refine ⟨⟨hμ, F.rank_approx_le, ?_, ?_⟩, hinterp⟩
  · intro j hj
    have hmg := (miranianGu_leading_sv_le F hmaxvol hj).2.trans
      (mul_le_mul_of_nonneg_right hfac (Matrix.matrixSingularValue_nonneg _ _))
    have hsub : Matrix.matrixSingularValue F.A11 j ≤ Matrix.matrixSingularValue F.approx j := by
      have hperm : F.rowPerm.permMatrix ℝ * F.approx * F.colPerm.permMatrix ℝ =
          packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) := by
        rw [PartialLU.approx_def]
        have hr : F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ = 1 := by
          rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
        have hc : F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ = 1 := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
        calc F.rowPerm.permMatrix ℝ * (F.rowPerm⁻¹.permMatrix ℝ *
              packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
              F.colPerm⁻¹.permMatrix ℝ) * F.colPerm.permMatrix ℝ
            = (F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ) *
                packBlocks F.hk_m F.hk_n F.A11 F.A12 F.A21 (F.A21 * F.A11⁻¹ * F.A12) *
                (F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hr, hc, Matrix.one_mul, Matrix.mul_one]
      have hA11 : (F.rowPerm.permMatrix ℝ * F.approx * F.colPerm.permMatrix ℝ).submatrix
          (headEmb F.hk_m) (headEmb F.hk_n) = F.A11 := by
        rw [hperm, packBlocks_submatrix_head_head]
      rw [← hA11, ← Matrix.matrixSingularValue_orthogonal_mul
        (permMatrix_mem_orthogonalGroup F.rowPerm) F.approx,
        ← Matrix.matrixSingularValue_mul_orthogonal _ (permMatrix_mem_orthogonalGroup F.colPerm)]
      exact Matrix.matrixSingularValue_submatrix_le _ (headEmb F.hk_m).injective
        (headEmb F.hk_n).injective j
    have hlow : (1 / μ) * Matrix.matrixSingularValue A j ≤
        Matrix.matrixSingularValue F.approx j := by
      rw [one_div_mul_eq_div, div_le_iff₀ hμ_pos, mul_comm _ μ]
      exact hmg.trans (mul_le_mul_of_nonneg_left hsub hμ_pos.le)
    have hup : Matrix.matrixSingularValue F.approx j ≤ μ * Matrix.matrixSingularValue A j := by
      have hlow_A : Matrix.matrixSingularValue F.A11 j ≤ Matrix.matrixSingularValue A j :=
        (miranianGu_leading_sv_le F hmaxvol hj).1
      have happ_lr : Matrix.matrixSingularValue F.approx j ≤
          Real.sqrt ((1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
            (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
            Matrix.matrixSingularValue F.A11 j := by
        have hperm : F.rowPerm.permMatrix ℝ * F.approx * F.colPerm.permMatrix ℝ =
            mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11 *
              mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12) := by
          rw [F.approx_eq_lowRank]
          have hr : F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ = 1 := by
            rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
          have hc : F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ = 1 := by
            rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
          calc F.rowPerm.permMatrix ℝ * (F.rowPerm⁻¹.permMatrix ℝ *
                mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11 *
                mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12) * F.colPerm⁻¹.permMatrix ℝ) *
                F.colPerm.permMatrix ℝ
              = (F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ) *
                  (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11 *
                    mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12)) *
                  (F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hr, hc, Matrix.one_mul, Matrix.mul_one]
        have hsv : Matrix.matrixSingularValue F.approx j =
            Matrix.matrixSingularValue
              (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11 *
                mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12)) j := by
          rw [← hperm, Matrix.matrixSingularValue_mul_orthogonal _
            (permMatrix_mem_orthogonalGroup F.colPerm),
            Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
        rw [hsv]
        have h1 := Matrix.matrixSingularValue_mul_le_l2OpNorm_right
          (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹) * F.A11)
          (mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12)) j
        have h2 := Matrix.matrixSingularValue_mul_le_l2OpNorm_left
          (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹)) F.A11 j
        change _ ≤ _ * l2OpNorm (mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12)) at h1
        change _ ≤ l2OpNorm (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹)) * _ at h2
        have hLB : l2OpNorm (mergeRows F.hk_m 1 (F.A21 * F.A11⁻¹)) ≤
            Real.sqrt (1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by
          refine (l2OpNorm_mergeRows_one_le F.hk_m _).trans (Real.sqrt_le_sqrt ?_)
          have hB0 : l2OpNorm (F.A21 * F.A11⁻¹) ≤
              Real.sqrt (((m - k : ℕ) : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm (F.A21 * F.A11⁻¹) := by
            simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm (F.A21 * F.A11⁻¹)
          have hB : l2OpNorm (F.A21 * F.A11⁻¹) ≤
              Real.sqrt (γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by
            refine hB0.trans ?_
            refine (mul_le_mul_of_nonneg_left hinterp.1 (Real.sqrt_nonneg _)).trans_eq ?_
            exact sqrt_mul_nat_mul_nonneg (m - k) k hγ0
          have hB2 := (sq_le_sq₀ (l2OpNorm_nonneg _) (Real.sqrt_nonneg _)).mpr hB
          rw [Real.sq_sqrt (by positivity)] at hB2
          linarith
        have hRC : l2OpNorm (mergeCols F.hk_n 1 (F.A11⁻¹ * F.A12)) ≤
            Real.sqrt (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
          refine (l2OpNorm_mergeCols_one_le F.hk_n _).trans (Real.sqrt_le_sqrt ?_)
          have hC0 : l2OpNorm (F.A11⁻¹ * F.A12) ≤
              Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm (F.A11⁻¹ * F.A12) := by
            simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm (F.A11⁻¹ * F.A12)
          have hC : l2OpNorm (F.A11⁻¹ * F.A12) ≤
              Real.sqrt (γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
            refine hC0.trans ?_
            refine (mul_le_mul_of_nonneg_left hinterp.2 (Real.sqrt_nonneg _)).trans_eq ?_
            simpa only [mul_comm (k : ℝ) ((n - k : ℕ) : ℝ)] using
              sqrt_mul_nat_mul_nonneg (n - k) k hγ0
          have hC2 := (sq_le_sq₀ (l2OpNorm_nonneg _) (Real.sqrt_nonneg _)).mpr hC
          rw [Real.sq_sqrt (by positivity)] at hC2
          linarith
        refine (h1.trans (mul_le_mul_of_nonneg_right h2 (l2OpNorm_nonneg _))).trans ?_
        rw [mul_right_comm, Real.sqrt_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hLB hRC (l2OpNorm_nonneg _) (Real.sqrt_nonneg _))
          (Matrix.matrixSingularValue_nonneg _ _)
      have hfac' : Real.sqrt ((1 + γ ^ 2 * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
          (1 + γ ^ 2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≤ μ :=
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * γ ^ 2 * (k : ℝ) *
          Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)))).trans hfac
      exact happ_lr.trans (mul_le_mul hfac' hlow_A (Matrix.matrixSingularValue_nonneg _ _)
        (by positivity))
    exact ⟨hlow, hup⟩
  · intro j hj
    refine ⟨trailing_sv_lower_bound_of_rank_le A F.approx F.rank_approx_le hμ j, ?_⟩
    rw [schurComplement_sv_eq_sub_approx]
    exact (miranianGu_trailing_sv_le F hmaxvol hj).2.trans
      (mul_le_mul_of_nonneg_right hfac (Matrix.matrixSingularValue_nonneg _ _))

/-- **GE with local maximum volume pivoting is a rank-revealer (`thm.sufficientLU`)**:
any local maximum volume partial LU factorization (`γ = 1`) satisfies `IsRankRevealerApprox`
with `μ = 1 + 5k√(mn)` and `InterpolativeBoundsGE F 1`. -/
theorem sufficientLU {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (hmaxvol : IsLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))) :
    IsRankRevealerApprox A F.approx k (1 + 5 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsGE F 1 := by
  have h := sufficientLUnear F hmaxvol
  simpa only [one_pow, mul_one] using h

end SufficientLU

end Papers.arxiv_2405_04330
