module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   Abhishek Pathapati, "On generators of $k$-PSD closures of the positive semidefinite cone",
   arXiv:2405.01208, https://arxiv.org/abs/2405.01208. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01208.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Corank-One Principal Submatrix Structure and Extreme Rays of $\mathcal{S}_+^{n,n-1}$

This module formalizes Propositions 9, 10, 11, Lemma 12, and the sufficiency direction of
Theorem 1(3)(b) from Section 4.4 of `arXiv:2405.01208v1`, establishing how the ranks of
`(n - 1) × (n - 1)` principal submatrices and the sign of `det M` govern extreme rays of
`kPsdClosure n (n - 1)`.

## Main declarations

* `Papers.arxiv_2405_01208.not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt`:
  Proposition 9 — if `M ∈ kPsdClosure n (n - 1)` has `1 < M.toMatrix.rank` and some
  `(n - 1) × (n - 1)` principal submatrix of rank `< n - 2`, then `M` does not span an
  extreme ray of `kPsdClosure n (n - 1)`.
* `Papers.arxiv_2405_01208.not_spansExtremeRay_of_exists_principalSubmatrix_fullRank`:
  Proposition 10 — for `3 ≤ n`, if `M ∈ kPsdClosure n (n - 1)` has all `(n - 1) × (n - 1)`
  principal submatrices of rank `≥ n - 2` and at least one of full rank `n - 1`, then `M`
  does not span an extreme ray of `kPsdClosure n (n - 1)`.
* `Papers.arxiv_2405_01208.exists_linearIndependent_nullVecs_of_add_eq`:
  Proposition 11 — when all `(n - 1) × (n - 1)` principal submatrices of `M ∈ kPsdClosure n (n - 1)`
  have rank `n - 2` and `M.toMatrix.det < 0`, any decomposition `A + B = M` in
  `kPsdClosure n (n - 1)` forces `n` linearly independent supported null vectors annihilating
  `M_{J_i}`, `A_{J_i}`, and `B_{J_i}`, and all diagonal entries of `M` are nonzero.
* `Papers.arxiv_2405_01208.supportGraph_connected_of_det_neg`:
  Lemma 12 — if `M ∈ kPsdClosure n (n - 1)` has `M.toMatrix.det < 0`, then `supportGraph M` is
  connected.
* `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg`:
  Sufficiency of Theorem 1(3)(b) — for `3 ≤ n`, if `M ∈ kPsdClosure n (n - 1)` has all
  `(n - 1) × (n - 1)` principal submatrices of rank `n - 2` and `M.toMatrix.det < 0`, then `M`
  spans an extreme ray of `kPsdClosure n (n - 1)`.

## Source correspondence

* `main.tex` (`arXiv:2405.01208v1`, compiled numbering):
  - Proposition 9 (line 390) ->
    `not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt`
  - Proposition 10 (line 514) ->
    `not_spansExtremeRay_of_exists_principalSubmatrix_fullRank`
  - Proposition 11 (line 662) ->
    `exists_linearIndependent_nullVecs_of_add_eq`
  - Lemma 12 (line 762) -> `supportGraph_connected_of_det_neg`
  - Proof of Theorem 1(3) (line 787) ->
    `spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg`

## Formalization notes

In Proposition 10, the explicit hypothesis `3 ≤ n` reflects the paper's standing `2 ≤ k ≤ n - 1`
convention applied to `k = n - 1`, avoiding the degenerate `n = 2` case.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

/-! ### 1. Rank helpers and PSD matrices of rank `> 1` -/

private lemma finrank_span_singleton_le_one {n : ℕ} (v : Fin n → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

private lemma rank_smul_le {m n : Type*} [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) : (c • A).rank ≤ A.rank := by
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct]
  exact Submodule.finrank_mono hle

private lemma rank_submatrix_equiv {m m' n n' : Type*}
    [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e₁ e₂) ?_
  have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j
    simp
  conv_lhs => rw [← hback]
  exact Matrix.rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

private lemma rank_vecMulVec_le_one {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.vecMulVec v v).rank ≤ 1 := by
  have hle : LinearMap.range (Matrix.vecMulVec v v).mulVecLin ≤
      Submodule.span ℝ ({v} : Set (Fin n → ℝ)) := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) (v ⬝ᵥ x)
      (Submodule.subset_span (Set.mem_singleton v))
  calc (Matrix.vecMulVec v v).rank
    _ = Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec v v).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) := Submodule.finrank_mono hle
    _ ≤ 1 := finrank_span_singleton_le_one v

/-- A positive semidefinite matrix `X` with `1 < X.toMatrix.rank` does not span an extreme ray
of `kPsdClosure n k`. -/
theorem not_spansExtremeRay_of_posSemidef_of_one_lt_rank {n k : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} (hX_psd : X.toMatrix.PosSemidef)
    (hrank : 1 < X.toMatrix.rank) :
    ¬ SpansExtremeRay (kPsdClosure n k) X := by
  intro hex
  have hX_ne : X.toMatrix ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hrank
    omega
  have hex_ij : ∃ i j : Fin n, X.toMatrix i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX_ne (Matrix.ext hall)
  obtain ⟨i₁, j₁, hij₁⟩ := hex_ij
  have hc_ne : X.toMatrix j₁ j₁ ≠ 0 := by
    intro h0
    have h2 : 0 ≤ X.toMatrix j₁ j₁ * X.toMatrix i₁ i₁ - (X.toMatrix j₁ i₁) ^ 2 := by
      have hsub := (hX_psd.submatrix (![j₁, i₁])).det_nonneg
      rw [Matrix.det_fin_two] at hsub
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hsub
      rw [X.toMatrix_apply_comm i₁ j₁] at hsub
      simpa [sq] using hsub
    rw [h0, zero_mul, zero_sub, Left.nonneg_neg_iff] at h2
    have hji : X.toMatrix j₁ i₁ = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    rw [X.toMatrix_apply_comm j₁ i₁] at hji
    exact hij₁ hji
  set c : ℝ := X.toMatrix j₁ j₁
  have hc_pos : 0 < c := lt_of_le_of_ne hX_psd.diag_nonneg (Ne.symm hc_ne)
  let v : Fin n → ℝ := X.toMatrix.col j₁
  let Rraw : Matrix (Fin n) (Fin n) ℝ := c⁻¹ • Matrix.vecMulVec v v
  have hR_symm : Rraw.IsSymm := by
    ext p q
    simp [Rraw, Matrix.vecMulVec_apply, mul_comm]
  let R : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm Rraw hR_symm
  let S : Matrix.SymmFrobenius (Fin n) := X - R
  have hR_psd : R.toMatrix.PosSemidef := by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact (show Matrix.PosSemidef (fun p q ↦ v p * v q) from TauCeti.posSemidef_rankOne v).smul
      (inv_nonneg.mpr hc_pos.le)
  have hS_psd : S.toMatrix.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr S.isSymm_toMatrix, fun y ↦ ?_⟩
    rw [star_trivial]
    let α : ℝ := c⁻¹ * (v ⬝ᵥ y)
    let w : Fin n → ℝ := y - α • Pi.single j₁ 1
    have hq := hX_psd.dotProduct_mulVec_nonneg w
    rw [star_trivial] at hq
    have hXv : X.toMatrix *ᵥ Pi.single j₁ 1 = v := by
      ext p
      simp [v]
    have hv_dot : Pi.single j₁ (1 : ℝ) ⬝ᵥ (X.toMatrix *ᵥ y) = v ⬝ᵥ y := by
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.mulVec, v, Matrix.col_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [X.toMatrix_apply_comm j₁ p]
    have hvv : Pi.single j₁ (1 : ℝ) ⬝ᵥ v = c := by
      simp [v, c]
    have hquad : w ⬝ᵥ (X.toMatrix *ᵥ w) = y ⬝ᵥ (S.toMatrix *ᵥ y) := by
      have hcomm : y ⬝ᵥ v = v ⬝ᵥ y := Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      have h1 : w ⬝ᵥ (X.toMatrix *ᵥ w) =
          y ⬝ᵥ (X.toMatrix *ᵥ y) - α * (v ⬝ᵥ y) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, hXv, hv_dot, hvv, hcomm]
        have hcc : α * c = v ⬝ᵥ y := by
          simp only [α]
          field_simp [hc_pos.ne']
        calc y ⬝ᵥ (X.toMatrix *ᵥ y) - α * (v ⬝ᵥ y) -
              α * (v ⬝ᵥ y - α * c)
          _ = y ⬝ᵥ (X.toMatrix *ᵥ y) - 2 * (α * (v ⬝ᵥ y)) + α * (α * c) := by ring
          _ = y ⬝ᵥ (X.toMatrix *ᵥ y) - 2 * (α * (v ⬝ᵥ y)) + α * (v ⬝ᵥ y) := by rw [hcc]
          _ = y ⬝ᵥ (X.toMatrix *ᵥ y) - α * (v ⬝ᵥ y) := by ring
      have h2 : y ⬝ᵥ (S.toMatrix *ᵥ y) =
          y ⬝ᵥ (X.toMatrix *ᵥ y) - c⁻¹ * (v ⬝ᵥ y) * (y ⬝ᵥ v) := by
        simp only [S, map_sub, Matrix.sub_mulVec, dotProduct_sub, R,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Rraw, Matrix.smul_mulVec,
          Matrix.vecMulVec_mulVec, smul_eq_mul, dotProduct_smul, op_smul_eq_smul, mul_assoc]
      rw [h1, h2, hcomm]
    rwa [← hquad]
  have hR_mem : R ∈ kPsdClosure n k :=
    psdCone_le_kPsdClosure n k (ProperCone.mem_psdCone_iff.mpr hR_psd)
  have hS_mem : S ∈ kPsdClosure n k :=
    psdCone_le_kPsdClosure n k (ProperCone.mem_psdCone_iff.mpr hS_psd)
  obtain ⟨_, _, hdecomp⟩ := spansExtremeRay_iff.mp hex
  obtain ⟨⟨r, _, hr_eq⟩, _⟩ := hdecomp R hR_mem S hS_mem (add_sub_cancel R X)
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_smul] at hr_eq
    have hdiag := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hr_eq) j₁) j₁
    simp only [map_zero, Matrix.zero_apply, R, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Rraw,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, v, Matrix.col_apply, c] at hdiag
    have hmul : c⁻¹ * (c * c) = c := by field_simp [hc_pos.ne']
    rw [hmul] at hdiag
    exact hc_pos.ne' hdiag.symm
  · have hX_eq : X.toMatrix = r⁻¹ • R.toMatrix := by
      have h1 := congrArg Matrix.SymmFrobenius.toMatrix hr_eq
      rw [map_smul] at h1
      rw [← h1, inv_smul_smul₀ hr0]
    have hR_rank : R.toMatrix.rank ≤ 1 := by
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact (rank_smul_le c⁻¹ _).trans (rank_vecMulVec_le_one v)
    have hX_rank : X.toMatrix.rank ≤ 1 := by
      rw [hX_eq]
      exact (rank_smul_le r⁻¹ _).trans hR_rank
    omega

/-! ### 2. Proposition 6: Rank `< n - 2` in an `(n - 1) × (n - 1)` Principal Submatrix -/

/-- **Proposition 6**: if `M ∈ kPsdClosure n (n - 1)` has `1 < M.toMatrix.rank`
and at least one `(n - 1) × (n - 1)` principal submatrix of rank `< n - 2`, then `M` does not
span an extreme ray of `kPsdClosure n (n - 1)`. -/
theorem not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt {n : ℕ}
    {M : Matrix.SymmFrobenius (Fin n)} (hM : M ∈ kPsdClosure n (n - 1))
    (hrank : 1 < M.toMatrix.rank)
    (hex : ∃ i : Fin n, (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))).rank < n - 2) :
    ¬ SpansExtremeRay (kPsdClosure n (n - 1)) M := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hn3 : 3 ≤ n := by
    by_contra hlt
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdet0 : M.toMatrix.det = 0 := by
    rw [Matrix.det_succ_row M.toMatrix i₀]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    suffices hsub_det : (M.toMatrix.submatrix i₀.succAbove j.succAbove).det = 0 by
      simp [hsub_det]
    by_contra hne
    have hfull : (M.toMatrix.submatrix i₀.succAbove j.succAbove).rank = m := by
      have := Matrix.rank_of_det_ne_zero hne
      rwa [Fintype.card_fin] at this
    let J₀ : Finset (Fin (m + 1)) := {i₀}ᶜ
    let W : Submodule ℝ (Fin m → ℝ) :=
      LinearMap.range (M.toMatrix.submatrix i₀.succAbove (Subtype.val : J₀ → Fin (m + 1))).mulVecLin
    have hW_dim : Module.finrank ℝ W < m - 1 := by
      have hcardJ : Fintype.card J₀ = m := by
        simp [J₀]
      let eJ : Fin m ≃ J₀ := (Fintype.equivFinOfCardEq hcardJ).symm
      have hsub_eq :
          (M.toMatrix.submatrix i₀.succAbove (Subtype.val : J₀ → Fin (m + 1))).submatrix
            (Equiv.refl (Fin m)) eJ =
          (principalSubmatrix M.toMatrix J₀).submatrix
            (fun r : Fin m ↦ ⟨i₀.succAbove r, Finset.mem_compl.mpr
              (Finset.notMem_singleton.mpr (Fin.succAbove_ne i₀ r))⟩) eJ := rfl
      have hr1 :
          (M.toMatrix.submatrix i₀.succAbove (Subtype.val : J₀ → Fin (m + 1))).rank ≤
            (principalSubmatrix M.toMatrix J₀).rank := by
        rw [← rank_submatrix_equiv _ (Equiv.refl (Fin m)) eJ, hsub_eq]
        exact Matrix.rank_submatrix_le _ _ _
      have hm2 : m + 1 - 2 = m - 1 := by omega
      rw [hm2] at hi₀
      exact lt_of_le_of_lt hr1 hi₀
    let v₀ : Fin m → ℝ := fun r ↦ M.toMatrix (i₀.succAbove r) i₀
    let S₀ : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ ({v₀} : Set (Fin m → ℝ))
    have hrange_le :
        LinearMap.range (M.toMatrix.submatrix i₀.succAbove j.succAbove).mulVecLin ≤ W ⊔ S₀ := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
      refine Submodule.sum_mem _ fun c _ ↦ ?_
      rw [op_smul_eq_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hc : j.succAbove c = i₀
      · apply Submodule.mem_sup_right
        change (M.toMatrix.submatrix i₀.succAbove j.succAbove).col c ∈ S₀
        have hcol : (M.toMatrix.submatrix i₀.succAbove j.succAbove).col c = v₀ := by
          ext r
          simp [v₀, hc]
        rw [hcol]
        exact Submodule.subset_span (Set.mem_singleton v₀)
      · apply Submodule.mem_sup_left
        have hcJ : j.succAbove c ∈ J₀ :=
          Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hc)
        refine ⟨Pi.single ⟨j.succAbove c, hcJ⟩ 1, ?_⟩
        ext r
        simp
    have hdim_le :
        Module.finrank ℝ
          (LinearMap.range (M.toMatrix.submatrix i₀.succAbove j.succAbove).mulVecLin) ≤
          Module.finrank ℝ (W ⊔ S₀ : Submodule ℝ (Fin m → ℝ)) :=
      Submodule.finrank_mono hrange_le
    have hS₀_le : Module.finrank ℝ S₀ ≤ 1 := finrank_span_singleton_le_one v₀
    have hsup_le :
        Module.finrank ℝ (W ⊔ S₀ : Submodule ℝ (Fin m → ℝ)) ≤ Module.finrank ℝ W + 1 := by
      linarith [Submodule.finrank_sup_add_finrank_inf_eq W S₀, hS₀_le]
    change Module.finrank ℝ
      (LinearMap.range (M.toMatrix.submatrix i₀.succAbove j.succAbove).mulVecLin) = m at hfull
    omega
  have hM_psd : M.toMatrix.PosSemidef := by
    refine posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg M.isSymm_toMatrix
      (fun s hs ↦ ?_) (by rw [hdet0])
    exact mem_kPsdClosure_of_le (Nat.le_pred_of_lt hs) (Nat.pred_le _) hM s rfl
  exact not_spansExtremeRay_of_posSemidef_of_one_lt_rank hM_psd hrank

/-! ### 3. Proposition 7.1: Full-Rank `(n - 1) × (n - 1)` Principal Submatrix -/

private lemma posDef_of_posSemidef_of_rank_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hrank : A.rank = n) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian fun x hx ↦ ?_
  have hmul_ne : A *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have hinj : Function.Injective A.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective A).mp (by rwa [Fintype.card_fin])
    exact hinj (h0.trans (Matrix.mulVec_zero A).symm)
  have hne0 : star x ⬝ᵥ (A *ᵥ x) ≠ 0 := fun h0 ↦ hmul_ne (hA.dotProduct_mulVec_zero_iff.mp h0)
  exact lt_of_le_of_ne (hA.dotProduct_mulVec_nonneg x) (Ne.symm hne0)

/-- **Proposition 7.1**: for `3 ≤ n`, if `M ∈ kPsdClosure n (n - 1)` has all
`(n - 1) × (n - 1)` principal submatrices of rank `≥ n - 2` and at least one of full rank
`n - 1`, then `M` does not span an extreme ray of `kPsdClosure n (n - 1)`. -/
theorem not_spansExtremeRay_of_exists_principalSubmatrix_fullRank {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix.SymmFrobenius (Fin n)} (hM : M ∈ kPsdClosure n (n - 1))
    (hrank_ge : ∀ i : Fin n, n - 2 ≤ (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))).rank)
    (hex : ∃ i : Fin n, (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 1) :
    ¬ SpansExtremeRay (kPsdClosure n (n - 1)) M := by
  by_cases hzero_col : ∃ i₀ : Fin n, M.toMatrix.col i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero_col
    have hdet0 : M.toMatrix.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero i₀ fun r ↦ congrFun hi₀ r
    have hM_psd : M.toMatrix.PosSemidef := by
      refine posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg M.isSymm_toMatrix
        (fun s hs ↦ ?_) (by rw [hdet0])
      exact mem_kPsdClosure_of_le (Nat.le_pred_of_lt hs) (Nat.pred_le _) hM s rfl
    obtain ⟨i₁, hi₁⟩ := hex
    have hrank_ge1 : n - 1 ≤ M.toMatrix.rank := by
      rw [← hi₁]
      exact principalSubmatrix_rank_le M.toMatrix ({i₁}ᶜ)
    exact not_spansExtremeRay_of_posSemidef_of_one_lt_rank hM_psd (by omega)
  · push Not at hzero_col
    have hdiag_pos : ∀ i : Fin n, 0 < M.toMatrix i i := by
      intro i
      have hne : M.toMatrix i i ≠ 0 := fun h0 ↦ hzero_col i (funext fun r ↦ by
        rw [Matrix.col_apply, M.toMatrix_apply_comm r i]
        exact apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (by omega) (by omega) hM h0 r)
      exact lt_of_le_of_ne
        (diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hM i) (Ne.symm hne)
    let ℐ : Finset (Finset (Fin n)) :=
      (Finset.univ.filter fun j : Fin n ↦
        (principalSubmatrix M.toMatrix ({j}ᶜ : Finset (Fin n))).rank = n - 2).image
        (fun j : Fin n ↦ ({j}ᶜ : Finset (Fin n)))
    have hℐ_card : ℐ.card < n := by
      obtain ⟨i₁, hi₁⟩ := hex
      have hnot_mem : i₁ ∉ Finset.univ.filter fun j : Fin n ↦
          (principalSubmatrix M.toMatrix ({j}ᶜ : Finset (Fin n))).rank = n - 2 := by
        simp [hi₁]
        omega
      calc ℐ.card
        _ ≤ (Finset.univ.filter fun j : Fin n ↦
              (principalSubmatrix M.toMatrix ({j}ᶜ : Finset (Fin n))).rank = n - 2).card :=
            Finset.card_image_le
        _ < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card
              ⟨Finset.filter_subset _ _, fun hsub ↦ hnot_mem (hsub (Finset.mem_univ i₁))⟩
        _ = n := Finset.card_fin n
    have hℐ_size : ∀ J ∈ ℐ, J.card = n - 1 := by
      intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨j, _, rfl⟩
      exact card_compl_singleton j
    obtain ⟨k, hk⟩ := inter_compl_singleton_nonempty ℐ hℐ_size hℐ_card
    let K : Finset (Fin n) := {k}ᶜ
    have hK_not_mem : K ∉ ℐ := fun hK ↦
      Finset.notMem_compl.mpr (Finset.mem_singleton_self k) (hk K hK)
    have hK_ne_corank : (principalSubmatrix M.toMatrix K).rank ≠ n - 2 := fun hcor ↦
      hK_not_mem (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcor⟩, rfl⟩)
    have hK_rank : (principalSubmatrix M.toMatrix K).rank = n - 1 := by
      have hge : n - 2 ≤ (principalSubmatrix M.toMatrix K).rank := hrank_ge k
      have hle : (principalSubmatrix M.toMatrix K).rank ≤ n - 1 := by
        simpa [K] using (principalSubmatrix M.toMatrix K).rank_le_card_width
      omega
    have hK_posDef : (principalSubmatrix M.toMatrix K).PosDef := by
      let eK : Fin (n - 1) ≃ K :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_compl_singleton k)).symm
      have hpsdK : (principalSubmatrix M.toMatrix K).PosSemidef := hM K (card_compl_singleton k)
      have hpd : ((principalSubmatrix M.toMatrix K).submatrix eK eK).PosDef :=
        posDef_of_posSemidef_of_rank_eq (hpsdK.submatrix eK)
          (by rw [rank_submatrix_equiv, hK_rank])
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsdK.isHermitian fun x hx ↦ ?_
      have hx' : x ∘ eK ≠ 0 := fun h0 ↦ hx (funext fun y ↦ by
        simpa using congrFun h0 (eK.symm y))
      have hpos := hpd.dotProduct_mulVec_pos hx'
      rw [star_trivial] at hpos ⊢
      convert hpos using 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp eK]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Equiv.sum_comp eK]
      rfl
    let u : Fin n → ℝ := M.toMatrix.col k
    have hu_ne : u ≠ 0 := fun h0 ↦
      (hdiag_pos k).ne' (by simpa [u] using congrFun h0 k)
    let Uraw : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
    have hU_symm : Uraw.IsSymm := by
      ext p q
      simp [Uraw, Matrix.vecMulVec_apply, mul_comm]
    let U : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm Uraw hU_symm
    have hU_ne : U ≠ 0 := by
      intro h0
      have hkk := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) k) k
      simp only [map_zero, Matrix.zero_apply, U, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Uraw,
        Matrix.vecMulVec_apply, u, Matrix.col_apply] at hkk
      exact (hdiag_pos k).ne' (mul_self_eq_zero.mp hkk)
    have hU_mem : U ∈ kPsdClosure n (n - 1) := by
      refine psdCone_le_kPsdClosure n (n - 1) (ProperCone.mem_psdCone_iff.mpr ?_)
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact show Matrix.PosSemidef (fun p q ↦ u p * u q) from TauCeti.posSemidef_rankOne u
    have hH_cases : ∀ H : Finset (Fin n), 1 ≤ H.card → H.card ≤ n - 1 →
        0 < (principalSubmatrix M.toMatrix H).det ∨
          (fun x : H ↦ u x.1) ⬝ᵥ
            (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1)) = 0 := by
      intro H hH1 hHn
      by_cases hkH : k ∈ H
      · let H' : Finset (Fin n) := H.erase k
        have hH'_sub_K : H' ⊆ K := by
          intro x hx
          simp only [H', Finset.mem_erase] at hx
          exact Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hx.1)
        have hH'_card : H'.card = H.card - 1 := Finset.card_erase_of_mem hkH
        have hH'_posDef : (principalSubmatrix M.toMatrix H').PosDef := by
          let emb : H' → K := fun x ↦ ⟨x.1, hH'_sub_K x.2⟩
          have hemb_inj : Function.Injective emb := fun (a b : H') (h : emb a = emb b) ↦
            Subtype.ext (congrArg (Subtype.val : K → Fin n) h)
          have hsub_eq : principalSubmatrix M.toMatrix H' =
              (principalSubmatrix M.toMatrix K).submatrix emb emb := rfl
          rw [hsub_eq]
          exact hK_posDef.submatrix hemb_inj
        let eH' : Fin (H.card - 1) ≃ H' :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hH'_card)).symm
        have hH'_rank : (principalSubmatrix M.toMatrix H').rank = H.card - 1 := by
          have hdet_ne : ((principalSubmatrix M.toMatrix H').submatrix eH' eH').det ≠ 0 :=
            (hH'_posDef.submatrix eH'.injective).det_pos.ne'
          have hr := Matrix.rank_of_det_ne_zero hdet_ne
          rw [rank_submatrix_equiv, Fintype.card_fin] at hr
          exact hr
        let eH : Fin H.card ≃ H :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
        have hMH_psd : (principalSubmatrix M.toMatrix H).PosSemidef :=
          mem_kPsdClosure_of_le hHn (Nat.sub_le _ _) hM H rfl
        have hMH_rank_ge : H.card - 1 ≤ (principalSubmatrix M.toMatrix H).rank := by
          rw [← hH'_rank]
          let emb : H' → H := fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
          have hsub : principalSubmatrix M.toMatrix H' =
              (principalSubmatrix M.toMatrix H).submatrix emb emb := rfl
          rw [hsub]
          exact Matrix.rank_submatrix_le _ _ _
        have hMH_rank_le : (principalSubmatrix M.toMatrix H).rank ≤ H.card := by
          simpa using (principalSubmatrix M.toMatrix H).rank_le_card_width
        rcases eq_or_lt_of_le hMH_rank_le with hfull | hlt_H
        · left
          rw [← Matrix.det_submatrix_equiv_self eH]
          exact (posDef_of_posSemidef_of_rank_eq (hMH_psd.submatrix eH)
            (by rw [rank_submatrix_equiv, hfull])).det_pos
        · right
          have hpred_H : ((principalSubmatrix M.toMatrix H).submatrix eH eH).rank = H.card - 1 := by
            rw [rank_submatrix_equiv]
            omega
          obtain ⟨w, _, hw_adj, hw_null⟩ :=
            exists_vecMulVec_eq_adjugate_of_posSemidef hH1 (hMH_psd.submatrix eH) hpred_H
          let uH : H → ℝ := fun x ↦ u x.1
          let uHe : Fin H.card → ℝ := uH ∘ eH
          have huHe_col : uHe = ((principalSubmatrix M.toMatrix H).submatrix eH eH).col
              (eH.symm ⟨k, hkH⟩) := by
            ext a
            simp [uHe, uH, u]
          have hnull_dot : w ⬝ᵥ uHe = 0 := by
            have hsym : ((principalSubmatrix M.toMatrix H).submatrix eH eH).IsSymm :=
              (principalSubmatrix_isSymm M.isSymm_toMatrix H).submatrix eH
            have h0 := congrFun hw_null (eH.symm ⟨k, hkH⟩)
            simp only [Matrix.mulVec, Pi.zero_apply] at h0
            rw [huHe_col]
            simp only [dotProduct, Matrix.col_apply]
            rw [← h0]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hab := congrFun (congrFun hsym (eH.symm ⟨k, hkH⟩)) a
            change w a * ((principalSubmatrix M.toMatrix H).submatrix eH eH)ᵀ
              (eH.symm ⟨k, hkH⟩) a = _
            rw [hab, mul_comm]
          have hadj_reindex :
              uH ⬝ᵥ (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ uH) =
                uHe ⬝ᵥ (Matrix.adjugate ((principalSubmatrix M.toMatrix H).submatrix eH eH) *ᵥ
                  uHe) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, uHe]
            rw [← Equiv.sum_comp eH]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Equiv.sum_comp eH]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hadj_ab :=
              congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eH
                (principalSubmatrix M.toMatrix H)) a) b
            rw [hadj_ab]
            rfl
          rw [hadj_reindex, hw_adj, Matrix.vecMulVec_mulVec, dotProduct_smul]
          simp [hnull_dot]
      · left
        have hH_sub_K : H ⊆ K := fun x hx ↦
          Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun hxk ↦ hkH (hxk ▸ hx))
        let emb : H → K := fun x ↦ ⟨x.1, hH_sub_K x.2⟩
        have hemb_inj : Function.Injective emb := fun (a b : H) (h : emb a = emb b) ↦
          Subtype.ext (congrArg (Subtype.val : K → Fin n) h)
        have hH_posDef : (principalSubmatrix M.toMatrix H).PosDef := by
          have hsub_eq : principalSubmatrix M.toMatrix H =
              (principalSubmatrix M.toMatrix K).submatrix emb emb := rfl
          rw [hsub_eq]
          exact hK_posDef.submatrix hemb_inj
        let eH : Fin H.card ≃ H :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
        rw [← Matrix.det_submatrix_equiv_self eH]
        exact (hH_posDef.submatrix eH.injective).det_pos
    let ℱpos : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun H : Finset (Fin n) ↦
        1 ≤ H.card ∧ H.card ≤ n - 1 ∧ 0 < (principalSubmatrix M.toMatrix H).det
    have hℱpos_ne : ℱpos.Nonempty := by
      refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
      · simp
      · simp; omega
      · let e1 : Fin 1 ≃ ({⟨0, by omega⟩} : Finset (Fin n)) :=
          ⟨fun _ ↦ ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩, fun _ ↦ 0,
            fun x ↦ by fin_cases x; rfl, fun ⟨x, hx⟩ ↦ by
              rw [Finset.mem_singleton] at hx
              exact Subtype.ext hx.symm⟩
        rw [← Matrix.det_submatrix_equiv_self e1, Matrix.det_unique]
        exact hdiag_pos ⟨0, by omega⟩
    let bound : Finset (Fin n) → ℝ := fun H ↦
      (principalSubmatrix M.toMatrix H).det /
        (2 * (1 + (fun x : H ↦ u x.1) ⬝ᵥ
          (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1))))
    have hbound_pos : ∀ H ∈ ℱpos, 0 < bound H := by
      intro H hH
      obtain ⟨_, hHn, hdetH⟩ := (Finset.mem_filter.mp hH).2
      have hMH_psd : (principalSubmatrix M.toMatrix H).PosSemidef :=
        mem_kPsdClosure_of_le hHn (Nat.sub_le _ _) hM H rfl
      let eH : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
      have hadj_psd :
          (Matrix.adjugate ((principalSubmatrix M.toMatrix H).submatrix eH eH)).PosSemidef :=
        adjugate_posSemidef_of_posSemidef (hMH_psd.submatrix eH)
      have hquad_nonneg : 0 ≤ (fun x : H ↦ u x.1) ⬝ᵥ
          (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1)) := by
        have hq := hadj_psd.dotProduct_mulVec_nonneg (fun a ↦ u (eH a).1)
        rw [star_trivial] at hq
        convert hq using 1
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [← Equiv.sum_comp eH]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Equiv.sum_comp eH]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hadj_ab :=
          congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eH
            (principalSubmatrix M.toMatrix H)) a) b
        rw [hadj_ab]
        rfl
      exact div_pos hdetH (by linarith)
    let ε : ℝ := ℱpos.inf' hℱpos_ne bound
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hℱpos_ne).mpr hbound_pos
    have hminus_det : ∀ H : Finset (Fin n), 1 ≤ H.card → H.card ≤ n - 1 →
        0 ≤ (principalSubmatrix (M - ε • U).toMatrix H).det := by
      intro H hH1 hHn
      have hsub_eq : principalSubmatrix (M - ε • U).toMatrix H =
          principalSubmatrix M.toMatrix H -
            ε • Matrix.vecMulVec (fun x : H ↦ u x.1) (fun x : H ↦ u x.1) := by
        ext a b
        simp [U, Uraw, Matrix.vecMulVec_apply]
      rw [hsub_eq, det_sub_smul_vecMulVec_self]
      rcases hH_cases H hH1 hHn with hpos | hzero
      · have hmem : H ∈ ℱpos := Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH1, hHn, hpos⟩
        have hle : ε ≤ bound H := Finset.inf'_le bound hmem
        have hMH_psd : (principalSubmatrix M.toMatrix H).PosSemidef :=
          mem_kPsdClosure_of_le hHn (Nat.sub_le _ _) hM H rfl
        let eH : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
        have hadj_psd :
            (Matrix.adjugate ((principalSubmatrix M.toMatrix H).submatrix eH eH)).PosSemidef :=
          adjugate_posSemidef_of_posSemidef (hMH_psd.submatrix eH)
        have hquad_nonneg : 0 ≤ (fun x : H ↦ u x.1) ⬝ᵥ
            (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1)) := by
          have hq := hadj_psd.dotProduct_mulVec_nonneg (fun a ↦ u (eH a).1)
          rw [star_trivial] at hq
          convert hq using 1
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [← Equiv.sum_comp eH]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Equiv.sum_comp eH]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hadj_ab :=
            congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eH
              (principalSubmatrix M.toMatrix H)) a) b
          rw [hadj_ab]
          rfl
        have hden_pos : 0 < 2 * (1 + (fun x : H ↦ u x.1) ⬝ᵥ
            (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1))) := by
          linarith
        have hmul_le : ε * (2 * (1 + (fun x : H ↦ u x.1) ⬝ᵥ
            (Matrix.adjugate (principalSubmatrix M.toMatrix H) *ᵥ (fun x : H ↦ u x.1)))) ≤
            (principalSubmatrix M.toMatrix H).det :=
          (le_div_iff₀ hden_pos).mp hle
        nlinarith
      · rw [hzero, mul_zero, sub_zero]
        exact (mem_kPsdClosure_of_le hHn (Nat.sub_le _ _) hM H rfl).det_nonneg
    have hminus_mem : M - ε • U ∈ kPsdClosure n (n - 1) := by
      suffices hall_psd : ∀ m : ℕ, m ≤ n - 1 → ∀ G : Finset (Fin n), G.card = m →
          (principalSubmatrix (M - ε • U).toMatrix G).PosSemidef from
        fun s hs ↦ hall_psd (n - 1) (le_refl _) s hs
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · intro _ G hG0
          have hG : G = ∅ := Finset.card_eq_zero.mp hG0
          subst hG
          refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
            ⟨by ext i; exact False.elim (Finset.notMem_empty i.1 i.2), fun x ↦ by simp⟩
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          intro hmn G hGm
          let eG : Fin (m' + 1) ≃ G :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hGm)).symm
          rw [← Matrix.posSemidef_submatrix_equiv eG]
          refine posSemidef_of_proper_principalSubmatrix_posSemidef_of_det_nonneg
            ((principalSubmatrix_isSymm (M - ε • U).isSymm_toMatrix G).submatrix eG)
            (fun u' hu' ↦ ?_) ?_
          · let G' : Finset (Fin n) := u'.image (fun a : Fin (m' + 1) ↦ (eG a).1)
            have hG'_card : G'.card = u'.card :=
              Finset.card_image_of_injective _ (fun a b h ↦ eG.injective (Subtype.ext h))
            let eG' : u' ≃ G' :=
              ⟨fun a ↦ ⟨(eG a.1).1, Finset.mem_image_of_mem _ a.2⟩,
               fun b ↦ ⟨eG.symm ⟨b.1, (Finset.mem_image.mp b.2).elim fun a ⟨_, ha⟩ ↦
                 ha ▸ (eG a).2⟩, by
                 rcases Finset.mem_image.mp b.2 with ⟨a, ha, hab⟩
                 have hsub : (⟨b.1, (Finset.mem_image.mp b.2).elim fun a' ⟨_, ha'⟩ ↦
                     ha' ▸ (eG a').2⟩ : G) = eG a := Subtype.ext hab.symm
                 rw [hsub, Equiv.symm_apply_apply]
                 exact ha⟩,
               fun a ↦ by ext; simp,
               fun b ↦ by ext; simp⟩
            have hsubG :
                principalSubmatrix
                  ((principalSubmatrix (M - ε • U).toMatrix G).submatrix eG eG) u' =
                (principalSubmatrix (M - ε • U).toMatrix G').submatrix eG' eG' := rfl
            rw [hsubG, Matrix.posSemidef_submatrix_equiv]
            exact ih G'.card (by omega) (by omega) G' rfl
          · rw [Matrix.det_submatrix_equiv_self]
            exact hminus_det G (by omega) (by omega)
    have hplus_mem : M + ε • U ∈ kPsdClosure n (n - 1) :=
      (kPsdClosure n (n - 1)).toPointedCone.smul_mem hε_pos.le hU_mem |>
        (kPsdClosure n (n - 1)).add_mem hM
    intro hex_ray
    obtain ⟨_, _, hdecomp⟩ := spansExtremeRay_iff.mp hex_ray
    have hhalf_minus : ((1 / 2 : ℝ) • (M - ε • U)) ∈ kPsdClosure n (n - 1) :=
      (kPsdClosure n (n - 1)).toPointedCone.smul_mem (by norm_num) hminus_mem
    have hhalf_plus : ((1 / 2 : ℝ) • (M + ε • U)) ∈ kPsdClosure n (n - 1) :=
      (kPsdClosure n (n - 1)).toPointedCone.smul_mem (by norm_num) hplus_mem
    have hsum_M : (1 / 2 : ℝ) • (M - ε • U) + (1 / 2 : ℝ) • (M + ε • U) = M := by
      ext i j
      simp
      ring
    obtain ⟨⟨r, _, hr_eq⟩, _⟩ := hdecomp _ hhalf_minus _ hhalf_plus hsum_M
    have hU0 : (r - 1 / 2) • M = (-((1 / 2 : ℝ) * ε)) • U := by
      ext i j
      have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hr_eq) i) j
      simp only [map_smul, map_sub, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h1 ⊢
      linarith
    have hU_mem_M : ∃ c : ℝ, c • M = U := by
      have hc0 : -((1 / 2 : ℝ) * ε) ≠ 0 := by nlinarith
      refine ⟨(-((1 / 2 : ℝ) * ε))⁻¹ * (r - 1 / 2), ?_⟩
      rw [mul_smul, hU0, inv_smul_smul₀ hc0]
    obtain ⟨c, hcM⟩ := hU_mem_M
    have hc_ne : c ≠ 0 := fun hc0 ↦ hU_ne (by rw [← hcM, hc0, zero_smul])
    have hM_rank : M.toMatrix.rank ≤ 1 := by
      have hM_eq : M.toMatrix = c⁻¹ • U.toMatrix := by
        have h1 := congrArg Matrix.SymmFrobenius.toMatrix hcM
        rw [map_smul] at h1
        rw [← h1, inv_smul_smul₀ hc_ne]
      have hU_rank : U.toMatrix.rank ≤ 1 := by
        rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        exact rank_vecMulVec_le_one u
      rw [hM_eq]
      exact (rank_smul_le c⁻¹ _).trans hU_rank
    have hK_le_M : n - 1 ≤ M.toMatrix.rank := by
      rw [← hK_rank]
      exact principalSubmatrix_rank_le M.toMatrix K
    omega

/-! ### 4. Proposition 9: Linearly Independent Null Vectors in the Corank-One Case -/

/-- **Proposition 9**: for `3 ≤ n`, suppose `M ∈ kPsdClosure n (n - 1)` has
all `(n - 1) × (n - 1)` principal submatrices of rank `n - 2` and `M.toMatrix.det < 0`. If
`A + B = M` with `A, B ∈ kPsdClosure n (n - 1)`, then there exist `n` linearly independent
vectors `v 0, ..., v (n - 1)` with `v i i = 0` whose restrictions to `J_i = {i}ᶜ` annihilate
`M_{J_i}`, `A_{J_i}`, and `B_{J_i}`, and every diagonal entry `M.toMatrix i i` is nonzero. -/
theorem exists_linearIndependent_nullVecs_of_add_eq {n : ℕ} (hn : 3 ≤ n)
    {M A B : Matrix.SymmFrobenius (Fin n)}
    (hM : M ∈ kPsdClosure n (n - 1))
    (hrank : ∀ i : Fin n, (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 2)
    (hdet : M.toMatrix.det < 0)
    (hA : A ∈ kPsdClosure n (n - 1)) (hB : B ∈ kPsdClosure n (n - 1))
    (hsum : A + B = M) :
    (∃ v : Fin n → Fin n → ℝ,
      LinearIndependent ℝ v ∧
      ∀ i : Fin n,
        v i i = 0 ∧
        (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ
          (fun j : ({i}ᶜ : Finset (Fin n)) ↦ v i j.1) = 0 ∧
        (principalSubmatrix A.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ
          (fun j : ({i}ᶜ : Finset (Fin n)) ↦ v i j.1) = 0 ∧
        (principalSubmatrix B.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ
          (fun j : ({i}ᶜ : Finset (Fin n)) ↦ v i j.1) = 0) ∧
    ∀ i : Fin n, M.toMatrix i i ≠ 0 := by
  have hdiag_ne : ∀ i : Fin n, M.toMatrix i i ≠ 0 := by
    intro i hii
    have hrow0 : ∀ j : Fin n, M.toMatrix i j = 0 :=
      apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure (by omega) (by omega) hM hii
    have hdet0 : M.toMatrix.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow0
    linarith
  have hw_ex : ∀ i : Fin n, ∃ w : ({i}ᶜ : Finset (Fin n)) → ℝ,
      Matrix.adjugate (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))) =
        Matrix.vecMulVec w w ∧
      (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ w = 0 := by
    intro i
    let J := ({i}ᶜ : Finset (Fin n))
    let eJ : Fin (n - 1) ≃ J :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_compl_singleton i)).symm
    have hMJ_psd : ((principalSubmatrix M.toMatrix J).submatrix eJ eJ).PosSemidef :=
      (hM J (card_compl_singleton i)).submatrix eJ
    have hMJ_rank : ((principalSubmatrix M.toMatrix J).submatrix eJ eJ).rank = (n - 1) - 1 := by
      rw [rank_submatrix_equiv, hrank i]
      omega
    obtain ⟨we, _, hwe_adj, hwe_null⟩ :=
      exists_vecMulVec_eq_adjugate_of_posSemidef (by omega : 1 ≤ n - 1) hMJ_psd hMJ_rank
    let w : J → ℝ := we ∘ eJ.symm
    refine ⟨w, ?_, ?_⟩
    · ext a b
      have hadj := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eJ
        (principalSubmatrix M.toMatrix J)) (eJ.symm a)) (eJ.symm b)
      rw [hwe_adj] at hadj
      simpa [w, Matrix.vecMulVec_apply] using hadj.symm
    · ext a
      have h0 := congrFun hwe_null (eJ.symm a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      rw [← Equiv.sum_comp eJ]
      convert h0 using 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [w]
  choose w hw_adj hw_null using hw_ex
  let v : Fin n → Fin n → ℝ :=
    fun i j ↦ if hj : j ∈ ({i}ᶜ : Finset (Fin n)) then w i ⟨j, hj⟩ else 0
  have hv_diag : ∀ i : Fin n, v i i = 0 := fun i ↦ by simp [v]
  have hv_restr : ∀ i : Fin n, (fun j : ({i}ᶜ : Finset (Fin n)) ↦ v i j.1) = w i := fun i ↦
    funext fun j ↦ by
      dsimp only [v]
      rw [dite_eq_left]
  have hv_AB : ∀ i : Fin n,
      (principalSubmatrix A.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ w i = 0 ∧
      (principalSubmatrix B.toMatrix ({i}ᶜ : Finset (Fin n))) *ᵥ w i = 0 := by
    intro i
    let J := ({i}ᶜ : Finset (Fin n))
    have hsumJ : principalSubmatrix A.toMatrix J + principalSubmatrix B.toMatrix J =
        principalSubmatrix M.toMatrix J := by
      rw [← principalSubmatrix_add, ← map_add, hsum]
    have hdot0 : w i ⬝ᵥ (principalSubmatrix A.toMatrix J *ᵥ w i) +
        w i ⬝ᵥ (principalSubmatrix B.toMatrix J *ᵥ w i) = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hsumJ, hw_null i, dotProduct_zero]
    have hAJ_psd : (principalSubmatrix A.toMatrix J).PosSemidef := hA J (card_compl_singleton i)
    have hBJ_psd : (principalSubmatrix B.toMatrix J).PosSemidef := hB J (card_compl_singleton i)
    have hAq : 0 ≤ w i ⬝ᵥ (principalSubmatrix A.toMatrix J *ᵥ w i) := by
      simpa only [star_trivial] using hAJ_psd.dotProduct_mulVec_nonneg (w i)
    have hBq : 0 ≤ w i ⬝ᵥ (principalSubmatrix B.toMatrix J *ᵥ w i) := by
      simpa only [star_trivial] using hBJ_psd.dotProduct_mulVec_nonneg (w i)
    refine ⟨hAJ_psd.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial]; linarith),
      hBJ_psd.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial]; linarith)⟩
  refine ⟨⟨v, ?_, fun i ↦ ⟨hv_diag i, by rw [hv_restr]; exact hw_null i,
    by rw [hv_restr]; exact (hv_AB i).1, by rw [hv_restr]; exact (hv_AB i).2⟩⟩, hdiag_ne⟩
  by_contra hdep
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of v
  have hV_rank_lt : V.rank < n := by
    refine lt_of_le_of_ne (by simpa using V.rank_le_card_width) fun hfull ↦ hdep ?_
    have hVT_full : Vᵀ.rank = n := by rwa [Matrix.rank_transpose]
    have hinj : Function.Injective Vᵀ.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective Vᵀ).mp (by rwa [Fintype.card_fin])
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h0 : Vᵀ *ᵥ g = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm, V] using congrFun hg j
    exact congrFun (hinj (h0.trans (Matrix.mulVec_zero Vᵀ).symm)) i
  set r : ℕ := V.rank
  obtain ⟨rows, cols, hrc⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl r)
  let ℱ : Finset (Finset (Fin n)) :=
    Finset.univ.image (fun t : Fin r ↦ ({rows t}ᶜ : Finset (Fin n)))
  have hℱ_card : ℱ.card < n := lt_of_le_of_lt Finset.card_image_le (by simpa using hV_rank_lt)
  have hℱ_size : ∀ J ∈ ℱ, J.card = n - 1 := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨t, _, rfl⟩
    exact card_compl_singleton (rows t)
  obtain ⟨k, hk⟩ := inter_compl_singleton_nonempty ℱ hℱ_size hℱ_card
  let mk : Fin n → ℝ := M.toMatrix.col k
  have hVm_rows : ∀ t : Fin r, (V *ᵥ mk) (rows t) = 0 := by
    intro t
    have hkt : k ∈ ({rows t}ᶜ : Finset (Fin n)) :=
      hk ({rows t}ᶜ) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have hsym : (principalSubmatrix M.toMatrix ({rows t}ᶜ : Finset (Fin n))).IsSymm :=
      principalSubmatrix_isSymm M.isSymm_toMatrix _
    have hcol_null : w (rows t) ⬝ᵥ (fun x : ({rows t}ᶜ : Finset (Fin n)) ↦ mk x.1) = 0 := by
      have h0 := congrFun (hw_null (rows t)) ⟨k, hkt⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := congrFun (congrFun hsym ⟨k, hkt⟩) x
      change w (rows t) x * (principalSubmatrix M.toMatrix ({rows t}ᶜ : Finset (Fin n)))ᵀ
        ⟨k, hkt⟩ x = _
      rw [hx, mul_comm]
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
    have hsplit : ∑ j : Fin n, v (rows t) j * mk j =
        v (rows t) (rows t) * mk (rows t) +
          ∑ j : ({rows t}ᶜ : Finset (Fin n)), v (rows t) j.1 * mk j.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (rows t)),
        ← Finset.compl_singleton, ← Finset.sum_coe_sort ({rows t}ᶜ)]
    rw [hsplit, hv_diag, zero_mul, zero_add]
    have hv_eq : ∑ j : ({rows t}ᶜ : Finset (Fin n)), v (rows t) j.1 * mk j.1 =
        w (rows t) ⬝ᵥ (fun x : ({rows t}ᶜ : Finset (Fin n)) ↦ mk x.1) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [v]
      rw [dite_eq_left]
    rw [hv_eq, hcol_null]
  have hVm_k : (V *ᵥ mk) k = 0 := by
    let Vr : Matrix (Fin r) (Fin n) ℝ := V.submatrix rows id
    have hVrT_rank : Vrᵀ.rank = r := by
      rw [Matrix.rank_transpose]
      refine le_antisymm (Matrix.rank_submatrix_le V rows id) ?_
      refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨Function.Embedding.refl _, cols, hrc⟩
    have hle : LinearMap.range Vrᵀ.mulVecLin ≤ LinearMap.range Vᵀ.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun i ↦ ∑ t : Fin r, if rows t = i then x t else 0, ?_⟩
      ext j
      simp only [Vr, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp
    have heq_sub : LinearMap.range Vrᵀ.mulVecLin = LinearMap.range Vᵀ.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      change Vrᵀ.rank = Vᵀ.rank
      rw [hVrT_rank, Matrix.rank_transpose]
    have hrow_in_range : Vᵀ *ᵥ Pi.single k 1 ∈ LinearMap.range Vrᵀ.mulVecLin := by
      rw [heq_sub]
      exact ⟨Pi.single k 1, rfl⟩
    obtain ⟨c, hc⟩ := hrow_in_range
    have hvk : (V *ᵥ mk) k = ∑ t : Fin r, c t * (V *ᵥ mk) (rows t) := by
      simp only [Matrix.mulVec, dotProduct]
      have hrow_eq : ∀ j : Fin n, V k j = ∑ t : Fin r, V (rows t) j * c t := fun j ↦ by
        have hcj := congrFun hc j
        rw [Matrix.mulVec_single_one] at hcj
        simp only [Vr, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq] at hcj
        exact hcj.symm
      simp_rw [hrow_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvk]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [hVm_rows t, mul_zero]
  have hwk_dot : w k ⬝ᵥ (fun x : ({k}ᶜ : Finset (Fin n)) ↦ M.toMatrix k x.1) = 0 := by
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, mk, Matrix.col_apply] at hVm_k
    have hsplit : ∑ j : Fin n, v k j * M.toMatrix j k =
        v k k * M.toMatrix k k +
          ∑ j : ({k}ᶜ : Finset (Fin n)), v k j.1 * M.toMatrix j.1 k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.compl_singleton, ← Finset.sum_coe_sort ({k}ᶜ)]
    rw [hsplit, hv_diag, zero_mul, zero_add] at hVm_k
    simp only [dotProduct]
    rw [← hVm_k]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [M.toMatrix_apply_comm k x.1]
    dsimp only [v]
    rw [dite_eq_left]
  have hdet_Jk : (principalSubmatrix M.toMatrix ({k}ᶜ : Finset (Fin n))).det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    rw [Fintype.card_coe, card_compl_singleton, hrank k] at hfull
    omega
  have hdetM := det_eq_mul_det_compl_sub_dotProduct_adjugate M.isSymm_toMatrix k
  rw [hdet_Jk, mul_zero, zero_sub, hw_adj k, Matrix.vecMulVec_mulVec, dotProduct_smul,
    op_smul_eq_smul, smul_eq_mul, hwk_dot, zero_mul, neg_zero] at hdetM
  linarith

/-! ### 5. Lemma 11: Connectivity of the Support Graph -/

/-- **Lemma 11**: if `M ∈ kPsdClosure n (n - 1)` satisfies
`M.toMatrix.det < 0`, then `supportGraph M` is connected. -/
theorem supportGraph_connected_of_det_neg {n : ℕ}
    {M : Matrix.SymmFrobenius (Fin n)} (hM : M ∈ kPsdClosure n (n - 1))
    (hdet : M.toMatrix.det < 0) :
    (supportGraph M).Connected := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Matrix.det_isEmpty] at hdet
      linarith
    · exact hpos
  let v₀ : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨v₀⟩
  by_contra hnot_conn
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun u ↦ (supportGraph M).Reachable v₀ u
  have hv₀C : v₀ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
  have hC_ne_univ : C ≠ Finset.univ := by
    intro huniv
    apply hnot_conn
    refine SimpleGraph.Connected.mk fun u w ↦ ?_
    have hu : (supportGraph M).Reachable v₀ u := by
      have hmem : u ∈ C := huniv ▸ Finset.mem_univ u
      exact (Finset.mem_filter.mp hmem).2
    have hw : (supportGraph M).Reachable v₀ w := by
      have hmem : w ∈ C := huniv ▸ Finset.mem_univ w
      exact (Finset.mem_filter.mp hmem).2
    exact hu.symm.trans hw
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
  have hC_lt : C.card < n := by
    calc C.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card ⟨Finset.subset_univ C, fun hsub ↦
            hC_ne_univ (Finset.Subset.antisymm (Finset.subset_univ C) hsub)⟩
      _ = n := Finset.card_fin n
  have hCc_lt : Cᶜ.card < n := by
    rw [Finset.compl_eq_univ_sdiff, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    omega
  have hcross : ∀ i ∈ C, ∀ j ∈ Cᶜ, M.toMatrix i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h ↦ Finset.mem_compl.mp hj (h ▸ hi)
    by_contra hne
    have hadj : (supportGraph M).Adj i j := ⟨hij, hne⟩
    have hi_reach : (supportGraph M).Reachable v₀ i := (Finset.mem_filter.mp hi).2
    have hreach : (supportGraph M).Reachable v₀ j := hi_reach.trans hadj.reachable
    exact Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hreach⟩)
  have hM_psd : M.toMatrix.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr M.isSymm_toMatrix, fun x ↦ ?_⟩
    rw [star_trivial]
    have hC_psd : (principalSubmatrix M.toMatrix C).PosSemidef :=
      mem_kPsdClosure_of_le (Nat.le_pred_of_lt hC_lt) (Nat.pred_le _) hM C rfl
    have hCc_psd : (principalSubmatrix M.toMatrix Cᶜ).PosSemidef :=
      mem_kPsdClosure_of_le (Nat.le_pred_of_lt hCc_lt) (Nat.pred_le _) hM Cᶜ rfl
    have hqC : 0 ≤ (fun a : C ↦ x a.1) ⬝ᵥ
        (principalSubmatrix M.toMatrix C *ᵥ fun a : C ↦ x a.1) := by
      simpa only [star_trivial] using hC_psd.dotProduct_mulVec_nonneg (fun a : C ↦ x a.1)
    have hqCc : 0 ≤ (fun a : (Cᶜ : Finset (Fin n)) ↦ x a.1) ⬝ᵥ
        (principalSubmatrix M.toMatrix Cᶜ *ᵥ fun a : (Cᶜ : Finset (Fin n)) ↦ x a.1) := by
      simpa only [star_trivial] using
        hCc_psd.dotProduct_mulVec_nonneg (fun a : (Cᶜ : Finset (Fin n)) ↦ x a.1)
    have hquad : x ⬝ᵥ (M.toMatrix *ᵥ x) =
        (fun a : C ↦ x a.1) ⬝ᵥ (principalSubmatrix M.toMatrix C *ᵥ fun a : C ↦ x a.1) +
        (fun a : (Cᶜ : Finset (Fin n)) ↦ x a.1) ⬝ᵥ
          (principalSubmatrix M.toMatrix Cᶜ *ᵥ fun a : (Cᶜ : Finset (Fin n)) ↦ x a.1) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_add_sum_compl C]
      congr 1
      · rw [← Finset.sum_coe_sort C]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort C]
        have hzero : ∑ j ∈ Cᶜ, x a.1 * (M.toMatrix a.1 j * x j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hcross a.1 a.2 j hj, zero_mul, mul_zero]
        rw [hzero, add_zero]
        rfl
      · rw [← Finset.sum_coe_sort Cᶜ]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_sum_compl C, ← Finset.sum_coe_sort Cᶜ]
        have hzero : ∑ j ∈ C, x a.1 * (M.toMatrix a.1 j * x j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [M.toMatrix_apply_comm a.1 j, hcross j hj a.1 a.2, zero_mul, mul_zero]
        rw [hzero, zero_add]
        rfl
    linarith
  linarith [hM_psd.det_nonneg]

/-! ### 6. Sufficiency of Theorem 1(3)(b) -/

private lemma reachable_prop {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop}
    {u v : Fin n} (h : G.Reachable u v) (hu : P u)
    (hstep : ∀ {a b : Fin n}, G.Adj a b → P a → P b) : P v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | @cons a b c hadj _ ih => exact ih (hstep hadj hu)

/-- **Sufficiency of Theorem 1(3)(b)**: for `3 ≤ n`, if
`M ∈ kPsdClosure n (n - 1)` has all `(n - 1) × (n - 1)` principal submatrices of rank `n - 2`
and `M.toMatrix.det < 0`, then `M` spans an extreme ray of `kPsdClosure n (n - 1)`. -/
theorem spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix.SymmFrobenius (Fin n)} (hM : M ∈ kPsdClosure n (n - 1))
    (hrank : ∀ i : Fin n, (principalSubmatrix M.toMatrix ({i}ᶜ : Finset (Fin n))).rank = n - 2)
    (hdet : M.toMatrix.det < 0) :
    SpansExtremeRay (kPsdClosure n (n - 1)) M := by
  have hM0 : M ≠ 0 := by
    intro h0
    subst h0
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hd : (0 : Matrix.SymmFrobenius (Fin n)).toMatrix = 0 := rfl
    rw [hd, Matrix.det_zero] at hdet
    linarith
  refine spansExtremeRay_iff_left.mpr ⟨hM, hM0, fun A hA B hB hsum ↦ ?_⟩
  obtain ⟨⟨v, hv_li, hv_null⟩, hdiag_ne⟩ :=
    exists_linearIndependent_nullVecs_of_add_eq hn hM hrank hdet hA hB hsum
  have horth : ∀ (X : Matrix.SymmFrobenius (Fin n)),
      (∀ j : Fin n, (principalSubmatrix X.toMatrix ({j}ᶜ : Finset (Fin n))) *ᵥ
        (fun k : ({j}ᶜ : Finset (Fin n)) ↦ v j k.1) = 0) →
      ∀ i j : Fin n, j ≠ i → v j ⬝ᵥ (X.toMatrix.row i) = 0 := by
    intro X hX i j hji
    have hiJ : i ∈ ({j}ᶜ : Finset (Fin n)) :=
      Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hji.symm)
    have h0 := congrFun (hX j) ⟨i, hiJ⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
    have hsplit : ∑ k : Fin n, v j k * X.toMatrix.row i k =
        v j j * X.toMatrix i j +
          ∑ k : ({j}ᶜ : Finset (Fin n)), v j k.1 * X.toMatrix i k.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.compl_singleton, ← Finset.sum_coe_sort ({j}ᶜ)]
      rfl
    rw [hsplit, (hv_null j).1, zero_mul, zero_add]
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change v j k.1 * X.toMatrix i k.1 = X.toMatrix i k.1 * v j k.1
    ring
  have hrow_prop : ∀ i j : Fin n,
      M.toMatrix i i * A.toMatrix i j = A.toMatrix i i * M.toMatrix i j := by
    intro i j
    let J := ({i}ᶜ : Finset (Fin n))
    let Li : (Fin n → ℝ) →ₗ[ℝ] (J → ℝ) :=
      { toFun := fun w q ↦ v q.1 ⬝ᵥ w
        map_add' := fun w₁ w₂ ↦ funext fun q ↦ dotProduct_add _ _ _
        map_smul' := fun c w ↦ funext fun q ↦ dotProduct_smul _ _ _ }
    have hLi_surj : Function.Surjective Li := by
      let Vsub : Matrix J (Fin n) ℝ := Matrix.of fun q : J ↦ v q.1
      have hli_sub : LinearIndependent ℝ (fun q : J ↦ v q.1) :=
        hv_li.comp Subtype.val Subtype.val_injective
      have hVsubT_inj : Function.Injective Vsubᵀ.mulVec := by
        refine LinearMap.ker_eq_bot.mp
          ((Submodule.eq_bot_iff (LinearMap.ker Vsubᵀ.mulVecLin)).mpr fun g hg ↦ funext fun q ↦ ?_)
        have hsum0 : ∑ q : J, g q • v q.1 = 0 := by
          ext k
          have hgk := congrFun hg k
          simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgk ⊢
          rw [← hgk]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change g q * v q.1 k = v q.1 k * g q
          ring
        exact Fintype.linearIndependent_iff.mp hli_sub g hsum0 q
      have hVsubT_rank : Vsubᵀ.rank = n - 1 := by
        have := (Matrix.rank_eq_card_iff_mulVec_injective Vsubᵀ).mpr hVsubT_inj
        rwa [Fintype.card_coe, card_compl_singleton] at this
      have hVsub_rank : Vsub.rank = n - 1 := by rwa [Matrix.rank_transpose] at hVsubT_rank
      have hrange : LinearMap.range Li = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        have h1 : Module.finrank ℝ (J → ℝ) = n - 1 := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl_singleton]
        rw [h1]
        exact hVsub_rank
      intro y
      have hy : y ∈ LinearMap.range Li := by rw [hrange]; trivial
      exact hy
    have hker_dim : Module.finrank ℝ (LinearMap.ker Li) = 1 := by
      have h := Li.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hLi_surj, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl_singleton,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      omega
    have hM_in_ker : M.toMatrix.row i ∈ LinearMap.ker Li := by
      rw [LinearMap.mem_ker]
      ext q
      exact horth M (fun k ↦ (hv_null k).2.1) i q.1
        (Finset.mem_singleton.not.mp (Finset.mem_compl.mp q.2))
    have hA_in_ker : A.toMatrix.row i ∈ LinearMap.ker Li := by
      rw [LinearMap.mem_ker]
      ext q
      exact horth A (fun k ↦ (hv_null k).2.2.1) i q.1
        (Finset.mem_singleton.not.mp (Finset.mem_compl.mp q.2))
    have hM_row_ne : M.toMatrix.row i ≠ 0 := fun h0 ↦
      hdiag_ne i (congrFun h0 i)
    have hspan_eq :
        Submodule.span ℝ ({M.toMatrix.row i} : Set (Fin n → ℝ)) = LinearMap.ker Li := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM_in_ker)) ?_
      rw [finrank_span_singleton hM_row_ne, hker_dim]
    have hA_mem_span : A.toMatrix.row i ∈
        Submodule.span ℝ ({M.toMatrix.row i} : Set (Fin n → ℝ)) := by
      rwa [hspan_eq]
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hA_mem_span
    have hα_ii : A.toMatrix i i = α * M.toMatrix i i := by
      simpa using (congrFun hα i).symm
    have hα_ij : A.toMatrix i j = α * M.toMatrix i j := by
      simpa using (congrFun hα j).symm
    rw [hα_ii, hα_ij]
    ring
  have hadj_diag : ∀ i j : Fin n, (supportGraph M).Adj i j →
      A.toMatrix i i * M.toMatrix j j = A.toMatrix j j * M.toMatrix i i := by
    intro i j hadj
    have h1 := hrow_prop i j
    have h2 := hrow_prop j i
    rw [A.toMatrix_apply_comm j i, M.toMatrix_apply_comm j i] at h2
    have hmul : (A.toMatrix i i * M.toMatrix j j) * M.toMatrix i j =
        (A.toMatrix j j * M.toMatrix i i) * M.toMatrix i j := by
      calc (A.toMatrix i i * M.toMatrix j j) * M.toMatrix i j
        _ = (A.toMatrix i i * M.toMatrix i j) * M.toMatrix j j := by ring
        _ = (M.toMatrix i i * A.toMatrix i j) * M.toMatrix j j := by rw [h1]
        _ = (A.toMatrix j j * M.toMatrix i j) * M.toMatrix i i := by rw [← h2]; ring
        _ = (A.toMatrix j j * M.toMatrix i i) * M.toMatrix i j := by ring
    exact mul_right_cancel₀ hadj.2 hmul
  have hconn := supportGraph_connected_of_det_neg hM hdet
  let i₀ : Fin n := ⟨0, by omega⟩
  let P : Fin n → Prop := fun w ↦
    A.toMatrix w w * M.toMatrix i₀ i₀ = A.toMatrix i₀ i₀ * M.toMatrix w w
  have hall_diag : ∀ i : Fin n, P i := by
    intro i
    refine reachable_prop (hconn i₀ i) (by simp [P]) fun {u w} hadj ih ↦ ?_
    have huw := hadj_diag u w hadj
    have hM_u_ne : M.toMatrix u u ≠ 0 := hdiag_ne u
    have hmul : (A.toMatrix w w * M.toMatrix i₀ i₀) * M.toMatrix u u =
        (A.toMatrix i₀ i₀ * M.toMatrix w w) * M.toMatrix u u := by
      calc (A.toMatrix w w * M.toMatrix i₀ i₀) * M.toMatrix u u
        _ = (A.toMatrix w w * M.toMatrix u u) * M.toMatrix i₀ i₀ := by ring
        _ = (A.toMatrix u u * M.toMatrix w w) * M.toMatrix i₀ i₀ := by rw [huw]
        _ = (A.toMatrix u u * M.toMatrix i₀ i₀) * M.toMatrix w w := by ring
        _ = (A.toMatrix i₀ i₀ * M.toMatrix u u) * M.toMatrix w w := by rw [ih]
        _ = (A.toMatrix i₀ i₀ * M.toMatrix w w) * M.toMatrix u u := by ring
    exact mul_right_cancel₀ hM_u_ne hmul
  let r : ℝ := A.toMatrix i₀ i₀ / M.toMatrix i₀ i₀
  have hr_nonneg : 0 ≤ r :=
    div_nonneg (diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hA i₀)
      (diag_nonneg_of_mem_kPsdClosure (by omega) (by omega) hM i₀)
  refine ⟨r, hr_nonneg, ?_⟩
  ext i j
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  have hi_diag : A.toMatrix i i = r * M.toMatrix i i := by
    have hd := hall_diag i
    simp only [r]
    rw [div_mul_eq_mul_div, eq_div_iff (hdiag_ne i₀)]
    linarith
  have hmul : M.toMatrix i i * A.toMatrix i j = M.toMatrix i i * (r * M.toMatrix i j) := by
    calc M.toMatrix i i * A.toMatrix i j
      _ = A.toMatrix i i * M.toMatrix i j := hrow_prop i j
      _ = (r * M.toMatrix i i) * M.toMatrix i j := by rw [hi_diag]
      _ = M.toMatrix i i * (r * M.toMatrix i j) := by ring
  exact (mul_left_cancel₀ (hdiag_ne i) hmul).symm

end Papers.arxiv_2405_01208
