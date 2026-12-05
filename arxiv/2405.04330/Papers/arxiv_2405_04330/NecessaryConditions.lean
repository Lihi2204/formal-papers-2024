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
public import Papers.arxiv_2405_04330.QRFactorization

import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

/-!
# Necessity of Near-Local Maximum Volume Pivoting (`arXiv:2405.04330`)

Formalizes the necessity theorems from Section 6 of Anil Damle, Silke Glas, Alex Townsend,
and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Rank existence witnesses `PartialLU.hk_le_rank` and `PartialQR.hk_le_rank`.
- GE necessity (`necessaryLU`, `thm.necessaryLU`, and `necessaryLU_rankRevealer`, `cor:GEfinal`).
- QR necessity (`necessaryQR`, `thm.necessaryQR2`, and `necessaryQR_rankRevealer`, `cor:QRfinal`).

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Rank, Singular Value Inverse, and Swap Helpers -/

section Helpers

/-- Any rank-`k` partial LU factorization witnesses `k ≤ A.rank`. -/
theorem PartialLU.hk_le_rank {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    k ≤ A.rank := by
  have hA11_pos : 0 < Matrix.matrixVolume F.A11 := by
    rw [Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hA11_det.ne_zero
  have hA11_rank : F.A11.rank = k := by
    rwa [Matrix.matrixVolume_pos_iff_rank, min_self] at hA11_pos
  have hsub_rank : F.A11.rank ≤ F.permuted.rank := by
    rw [PartialLU.A11_def]
    exact Matrix.rank_submatrix_le _ _ _
  have hperm_rank : F.permuted.rank ≤ A.rank := by
    rw [PartialLU.permuted_def]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

/-- Any rank-`k` partial QR factorization witnesses `k ≤ A.rank`. -/
theorem PartialQR.hk_le_rank {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    k ≤ A.rank := by
  have hR11_pos : 0 < Matrix.matrixVolume F.R11 := by
    rw [Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hR11_det.ne_zero
  have hR11_rank : F.R11.rank = k := by
    rwa [Matrix.matrixVolume_pos_iff_rank, min_self] at hR11_pos
  have hQR_rank : (F.Q1 * F.R11).rank = F.R11.rank := by
    have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
      simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
        using F.hQ1
    refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
    calc F.R11.rank = (F.Q1ᵀ * (F.Q1 * F.R11)).rank := by
          rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
      _ ≤ (F.Q1 * F.R11).rank := Matrix.rank_mul_le_right _ _
  have hsub_rank : (F.Q1 * F.R11).rank ≤ (A * F.colPerm.permMatrix ℝ).rank := by
    rw [← F.selectedCols_eq]
    exact Matrix.rank_submatrix_le _ _ _
  have hperm_rank : (A * F.colPerm.permMatrix ℝ).rank ≤ A.rank := Matrix.rank_mul_le_left _ _
  omega

/-- For an invertible `k × k` matrix (`k ≥ 1`), its smallest singular value `σ_{k-1}` is
positive. -/
theorem matrixSingularValue_last_pos_of_isUnit {k : ℕ} (hk : 1 ≤ k)
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : IsUnit N.det) :
    0 < Matrix.matrixSingularValue N (k - 1) := by
  have hvol : 0 < Matrix.matrixVolume N := by
    rw [Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr hN.ne_zero
  rw [Matrix.matrixVolume_def] at hvol
  let idx : Fin (min k k) := ⟨k - 1, by simp only [min_self]; omega⟩
  have hne : Matrix.matrixSingularValue N idx.1 ≠ 0 := by
    intro h0
    rw [Finset.prod_eq_zero (Finset.mem_univ idx) h0] at hvol
    exact hvol.ne' rfl
  exact lt_of_le_of_ne (Matrix.matrixSingularValue_nonneg N _) hne.symm

/-- For an invertible `k × k` matrix (`k ≥ 1`), `‖N⁻¹‖₂ = 1 / σ_{k-1}(N)`. -/
theorem l2OpNorm_inv_eq_inv_last_sv {k : ℕ} (hk : 1 ≤ k)
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : IsUnit N.det) :
    l2OpNorm N⁻¹ = 1 / Matrix.matrixSingularValue N (k - 1) := by
  rw [l2OpNorm_eq_matrixSingularValue_zero]
  let idx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hrev : (Fin.rev idx).1 = 0 := by simp [idx]; omega
  rw [← hrev, Matrix.matrixSingularValue_inv_eq_inv_rev hN idx, one_div]

private lemma update_headEmb_injective {k m : ℕ} (hk : k ≤ m) (i : Fin k) (j : Fin (m - k)) :
    Function.Injective (Function.update (headEmb hk) i (tailEmb hk j)) := by
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
    have hv := congrArg Fin.val hab
    simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
  · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
    have hv := congrArg Fin.val hab
    simp only [tailEmb_apply, headEmb_apply, Fin.val_castLE] at hv; omega
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact (headEmb hk).injective hab

private lemma exists_swap_index_of_sdiff_le_one {k m : ℕ} (hk : k ≤ m)
    (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hS : S.card = k)
    (hle : (S \ Finset.univ.image (fun i ↦ σ (headEmb hk i))).card ≤ 1)
    (hne : S ≠ Finset.univ.image (fun i ↦ σ (headEmb hk i))) :
    ∃ (i : Fin k) (j : Fin (m - k)),
      S = Finset.univ.image (fun a ↦ σ (Function.update (headEmb hk) i (tailEmb hk j) a)) := by
  let U := Finset.univ.image (fun i : Fin k ↦ σ (headEmb hk i))
  change (S \ U).card ≤ 1 at hle
  change S ≠ U at hne
  have hU_card : U.card = k := by
    have hinj : Function.Injective (fun i : Fin k ↦ σ (headEmb hk i)) :=
      σ.injective.comp (headEmb hk).injective
    dsimp only [U]
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hne_sdiff : (S \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      (by rw [hS, hU_card]))
  rcases hne_sdiff with ⟨r', hr'⟩
  have hsing_in : S \ U = {r'} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hr', fun z hz ↦ ?_⟩
    by_contra hzne
    have h2 : 2 ≤ (S \ U).card := Finset.one_lt_card.mpr ⟨z, hz, r', hr', hzne⟩
    omega
  have hcard_eq : (U \ S).card = (S \ U).card := by
    have hu := Finset.card_sdiff_add_card_inter U S
    have hs := Finset.card_sdiff_add_card_inter S U
    rw [Finset.inter_comm, hU_card] at hu
    rw [hS] at hs
    omega
  have h1 : (U \ S).card = 1 := by rw [hcard_eq, hsing_in, Finset.card_singleton]
  rcases Finset.card_eq_one.mp h1 with ⟨r, hr_eq⟩
  have hr : r ∈ U \ S := hr_eq ▸ Finset.mem_singleton_self r
  have hrU : r ∈ U := (Finset.mem_sdiff.mp hr).1
  rcases Finset.mem_image.mp hrU with ⟨i, _, hi_eq⟩
  have hr'U : r' ∉ U := (Finset.mem_sdiff.mp hr').2
  have hj_lt : k ≤ (σ.symm r').1 := by
    by_contra hlt
    push Not at hlt
    apply hr'U
    have heq : headEmb hk ⟨(σ.symm r').1, hlt⟩ = σ.symm r' := Fin.ext rfl
    exact Finset.mem_image.mpr
      ⟨⟨(σ.symm r').1, hlt⟩, Finset.mem_univ _, by rw [heq, σ.apply_symm_apply]⟩
  let j : Fin (m - k) := ⟨(σ.symm r').1 - k, by omega⟩
  have hj_eq : σ (tailEmb hk j) = r' := by
    have hext : tailEmb hk j = σ.symm r' := by
      ext
      change k + j.1 = (σ.symm r').1
      dsimp only [j]
      omega
    rw [hext, σ.apply_symm_apply]
  refine ⟨i, j, ?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hzS
    by_cases hzr' : z = r'
    · subst hzr'; exact ⟨i, by simp [hj_eq]⟩
    · have hzU : z ∈ U := by
        by_contra hzU'
        have hzmem : z ∈ S \ U := Finset.mem_sdiff.mpr ⟨hzS, hzU'⟩
        rw [hsing_in, Finset.mem_singleton] at hzmem
        exact hzr' hzmem
      rcases Finset.mem_image.mp hzU with ⟨a, _, ha_eq⟩
      refine ⟨a, ?_⟩
      have hai : a ≠ i := by
        rintro rfl
        have hrS : r ∉ S := (Finset.mem_sdiff.mp hr).2
        exact hrS (hi_eq ▸ ha_eq.symm ▸ hzS)
      rw [Function.update_of_ne hai]
      exact ha_eq
  · rintro ⟨a, rfl⟩
    by_cases hai : a = i
    · subst hai
      simpa [Function.update_self, hj_eq] using (Finset.mem_sdiff.mp hr').1
    · rw [Function.update_of_ne hai]
      have haU : σ (headEmb hk a) ∈ U := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      by_contra hnotS
      have hamem : σ (headEmb hk a) ∈ U \ S := Finset.mem_sdiff.mpr ⟨haU, hnotS⟩
      rw [hr_eq, Finset.mem_singleton, ← hi_eq] at hamem
      exact hai ((headEmb hk).injective (σ.injective hamem))

private lemma one_le_sq_add_mul {μ₁ μ₂ : ℝ} (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (ν : ℝ) :
    1 ≤ ν ^ 2 + μ₁ * μ₂ := by
  nlinarith [sq_nonneg ν]

private lemma sqrt_one_add_sq_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + x)]
  exact Real.sqrt_le_sqrt (by nlinarith)

end Helpers

/-! ### 2. GE Necessity (`thm.necessaryLU`, `cor:GEfinal`) -/

section GENecessity

/-- Two-parameter GE necessity theorem covering both `thm.necessaryLU` (`μ₁ = μ₂ = μ`) and
`cor:GEfinal` (`μ₁ = μ(1 + √(k(m-k))ν)(1 + √(k(n-k))ν)`, `μ₂ = μ`). -/
theorem necessaryLU_asym {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (hk : 1 ≤ k) {μ₁ μ₂ ν : ℝ} (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hν : 0 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ₁ * Matrix.matrixSingularValue F.A11 (k - 1))
    (h2 : l2OpNorm F.schur ≤ μ₂ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsGE F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (ν ^ 2 + μ₁ * μ₂) := by
  let I0 : Fin k ↪ Fin m := (headEmb F.hk_m).trans F.rowPerm.toEmbedding
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 := nodeOfEmb I0 J0
  have hu0_row : u0.1.1 = Finset.univ.image (fun a ↦ F.rowPerm (headEmb F.hk_m a)) := by
    ext x; simp [u0, nodeOfEmb_fst_val, I0]
  have hu0_col : u0.2.1 = Finset.univ.image (fun b ↦ F.colPerm.symm (headEmb F.hk_n b)) := by
    ext x; simp [u0, nodeOfEmb_snd_val, J0]
  have hA11_eq : A.submatrix I0 J0 = F.A11 := by
    ext a b
    simp [I0, J0, PartialLU.A11_def, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
  have hA11_det : IsUnit F.A11.det := F.hA11_det
  have hvol_pos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hA11_eq, Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr hA11_det.ne_zero
  have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.A11 := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hA11_eq]
  have hF_vol_pos : 0 < Matrix.matrixVolume F.A11 := hvol_u0 ▸ hvol_pos
  have hγ_ge1 : 1 ≤ ν ^ 2 + μ₁ * μ₂ := one_le_sq_add_mul hμ₁ hμ₂ ν
  have hν_le : ν ≤ ν ^ 2 + μ₁ * μ₂ := by
    have h12 : 1 ≤ μ₁ * μ₂ := one_le_mul_of_one_le_of_one_le hμ₁ hμ₂
    nlinarith [sq_nonneg (ν - 1 / 2)]
  have hsv_A_pos : 0 < Matrix.matrixSingularValue A (k - 1) := by
    have hFA := matrixSingularValue_last_pos_of_isUnit hk hA11_det
    have hle : Matrix.matrixSingularValue F.A11 (k - 1) ≤
        Matrix.matrixSingularValue A (k - 1) := by
      rw [← hA11_eq]
      exact Matrix.matrixSingularValue_submatrix_le A I0.injective J0.injective (k - 1)
    exact lt_of_lt_of_le hFA hle
  have hschur_div : l2OpNorm F.A11⁻¹ * l2OpNorm F.schur ≤ μ₁ * μ₂ := by
    rw [l2OpNorm_inv_eq_inv_last_sv hk hA11_det, one_div]
    have hsv_F_pos : 0 < Matrix.matrixSingularValue F.A11 (k - 1) :=
      matrixSingularValue_last_pos_of_isUnit hk hA11_det
    have hinv_le : (Matrix.matrixSingularValue F.A11 (k - 1))⁻¹ ≤
        μ₁ / Matrix.matrixSingularValue A (k - 1) := by
      rw [le_div_iff₀ hsv_A_pos, inv_mul_le_iff₀ hsv_F_pos, mul_comm]
      exact h1
    have hanti : Matrix.matrixSingularValue A k ≤ Matrix.matrixSingularValue A (k - 1) :=
      Matrix.matrixSingularValue_antitone A (Nat.sub_le k 1)
    have hmul := mul_le_mul hinv_le h2 (l2OpNorm_nonneg F.schur) (by positivity)
    refine hmul.trans ?_
    calc (μ₁ / Matrix.matrixSingularValue A (k - 1)) * (μ₂ * Matrix.matrixSingularValue A k)
        = (μ₁ * μ₂) * (Matrix.matrixSingularValue A k / Matrix.matrixSingularValue A (k - 1)) := by
          ring
      _ ≤ (μ₁ * μ₂) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hsv_A_pos).mpr hanti)
          (by positivity)
      _ = μ₁ * μ₂ := mul_one _
  refine ⟨hvol_pos, fun v hr hc ↦ ?_⟩
  rw [hu0_row] at hr
  rw [hu0_col] at hc
  have hvol_of_embs : ∀ (rowMap : Fin k → Fin m) (colMap : Fin k → Fin n)
      (hr_inj : Function.Injective rowMap) (hc_inj : Function.Injective colMap),
      v.1.1 = Finset.univ.image (fun a ↦ F.rowPerm (rowMap a)) →
      v.2.1 = Finset.univ.image (fun b ↦ F.colPerm.symm (colMap b)) →
      Matrix.matrixVolume (submatrixOf A v) =
        Matrix.matrixVolume (F.permuted.submatrix rowMap colMap) := by
    intro rowMap colMap hr_inj hc_inj hvr hvc
    let rEmb : Fin k ↪ Fin m := ⟨fun a ↦ F.rowPerm (rowMap a), F.rowPerm.injective.comp hr_inj⟩
    let cEmb : Fin k ↪ Fin n :=
      ⟨fun b ↦ F.colPerm.symm (colMap b), F.colPerm.symm.injective.comp hc_inj⟩
    have hv_eq : v = nodeOfEmb rEmb cEmb := Prod.ext (Subtype.ext hvr) (Subtype.ext hvc)
    have hsub : A.submatrix rEmb cEmb = F.permuted.submatrix rowMap colMap := by
      ext a b
      simp [rEmb, cEmb, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
    rw [hv_eq, matrixVolume_submatrixOf_nodeOfEmb, hsub]
  by_cases hrow_eq : v.1.1 = u0.1.1 <;> by_cases hcol_eq : v.2.1 = u0.2.1
  · have hv_eq : v = u0 := Prod.ext (Subtype.ext hrow_eq) (Subtype.ext hcol_eq)
    rw [hv_eq]
    exact le_mul_of_one_le_left hvol_pos.le hγ_ge1
  · obtain ⟨s, t, hvc⟩ := exists_swap_index_of_sdiff_le_one F.hk_n F.colPerm.symm v.2.1 v.2.2 hc
      (hu0_col ▸ hcol_eq)
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)
    have hc_inj : Function.Injective colMap := update_headEmb_injective F.hk_n s t
    have hvr : v.1.1 = Finset.univ.image (fun a ↦ F.rowPerm (headEmb F.hk_m a)) :=
      hrow_eq.trans hu0_row
    have hvol_v := hvol_of_embs (headEmb F.hk_m) colMap (headEmb F.hk_m).injective hc_inj hvr hvc
    have hcram := Matrix.inv_mul_submatrix_apply (A := F.permuted)
      (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det s (tailEmb F.hk_n t)
    have hlhs : ((F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹ *
        F.permuted.submatrix (headEmb F.hk_m) id) s (tailEmb F.hk_n t) =
        (F.A11⁻¹ * F.A12) s t := by
      simp only [PartialLU.A11_def, PartialLU.A12_def, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq]
    rw [hlhs] at hcram
    have hratio : Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume F.A11 =
        |(F.A11⁻¹ * F.A12) s t| := by
      rw [hvol_v, hcram, Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det,
        abs_div]
      rfl
    rw [hvol_u0, ← div_le_iff₀ hF_vol_pos, hratio]
    exact ((Matrix.abs_entry_le_entryMaxNorm _ s t).trans h3.2).trans hν_le
  · obtain ⟨i, j, hvr⟩ := exists_swap_index_of_sdiff_le_one F.hk_m F.rowPerm v.1.1 v.1.2 hr
      (hu0_row ▸ hrow_eq)
    let rowMap : Fin k → Fin m := Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j)
    have hr_inj : Function.Injective rowMap := update_headEmb_injective F.hk_m i j
    have hvc : v.2.1 = Finset.univ.image (fun b ↦ F.colPerm.symm (headEmb F.hk_n b)) :=
      hcol_eq.trans hu0_col
    have hvol_v := hvol_of_embs rowMap (headEmb F.hk_n) hr_inj (headEmb F.hk_n).injective hvr hvc
    have hcram := Matrix.submatrix_mul_inv_apply (A := F.permuted)
      (S := headEmb F.hk_m) (T := headEmb F.hk_n) F.hA11_det (tailEmb F.hk_m j) i
    have hlhs : (F.permuted.submatrix id (headEmb F.hk_n) *
        (F.permuted.submatrix (headEmb F.hk_m) (headEmb F.hk_n))⁻¹) (tailEmb F.hk_m j) i =
        (F.A21 * F.A11⁻¹) j i := by
      simp only [PartialLU.A11_def, PartialLU.A21_def, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq]
    rw [hlhs] at hcram
    have hratio : Matrix.matrixVolume (submatrixOf A v) / Matrix.matrixVolume F.A11 =
        |(F.A21 * F.A11⁻¹) j i| := by
      rw [hvol_v, hcram, Matrix.matrixVolume_eq_abs_det, Matrix.matrixVolume_eq_abs_det,
        abs_div]
      rfl
    rw [hvol_u0, ← div_le_iff₀ hF_vol_pos, hratio]
    exact ((Matrix.abs_entry_le_entryMaxNorm _ j i).trans h3.1).trans hν_le
  · obtain ⟨i, j, hvr⟩ := exists_swap_index_of_sdiff_le_one F.hk_m F.rowPerm v.1.1 v.1.2 hr
      (hu0_row ▸ hrow_eq)
    obtain ⟨s, t, hvc⟩ := exists_swap_index_of_sdiff_le_one F.hk_n F.colPerm.symm v.2.1 v.2.2 hc
      (hu0_col ▸ hcol_eq)
    let rowMap : Fin k → Fin m := Function.update (headEmb F.hk_m) i (tailEmb F.hk_m j)
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) s (tailEmb F.hk_n t)
    have hr_inj : Function.Injective rowMap := update_headEmb_injective F.hk_m i j
    have hc_inj : Function.Injective colMap := update_headEmb_injective F.hk_n s t
    have hvol_v := hvol_of_embs rowMap colMap hr_inj hc_inj hvr hvc
    rw [hvol_u0, ← div_le_iff₀ hF_vol_pos, hvol_v, vol_swap_row_col_ratio_eq F i s j t]
    have htri : |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i + F.A11⁻¹ s i * F.schur j t| ≤
        |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i| + |F.A11⁻¹ s i * F.schur j t| :=
      abs_add_le _ _
    have hterm1 : |(F.A11⁻¹ * F.A12) s t * (F.A21 * F.A11⁻¹) j i| ≤ ν ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ((Matrix.abs_entry_le_entryMaxNorm _ s t).trans h3.2)
        ((Matrix.abs_entry_le_entryMaxNorm _ j i).trans h3.1) (abs_nonneg _) hν
    have hterm2 : |F.A11⁻¹ s i * F.schur j t| ≤ μ₁ * μ₂ := by
      rw [abs_mul]
      have hAinv := (Matrix.abs_entry_le_entryMaxNorm F.A11⁻¹ s i).trans
        (entryMaxNorm_le_l2OpNorm F.A11⁻¹)
      have hSch := (Matrix.abs_entry_le_entryMaxNorm F.schur j t).trans
        (entryMaxNorm_le_l2OpNorm F.schur)
      exact (mul_le_mul hAinv hSch (abs_nonneg _) (l2OpNorm_nonneg _)).trans hschur_div
    exact htri.trans (add_le_add hterm1 hterm2)

/-- Nonnegative-`ν` variant of `thm.necessaryLU` (useful when `ν = 0`, as in `ex:FirstOne`). -/
theorem necessaryLU_of_nonneg {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 0 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ * Matrix.matrixSingularValue F.A11 (k - 1))
    (h2 : l2OpNorm F.schur ≤ μ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsGE F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (ν ^ 2 + μ ^ 2) := by
  have h := necessaryLU_asym F hk hμ hμ hν h1 h2 h3
  rwa [← sq] at h

/-- **All GE-based rank-revealers use near-local maximum volume pivoting (`thm.necessaryLU`)**:
if `σ_k(A) ≤ μ σ_k(A₁₁)`, `‖S(A₁₁)‖₂ ≤ μ σ_{k+1}(A)`, and `InterpolativeBoundsGE F ν`,
then `A₁₁` is a `(ν² + μ²)`-near-local maximum volume `k × k` submatrix of `A`. -/
theorem necessaryLU {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ * Matrix.matrixSingularValue F.A11 (k - 1))
    (h2 : l2OpNorm F.schur ≤ μ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsGE F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (ν ^ 2 + μ ^ 2) :=
  necessaryLU_of_nonneg F hk hμ (zero_le_one.trans hν) h1 h2 h3

/-- **GE necessity in terms of `F.approx` (`cor:GEfinal`)**: any partial LU factorization whose
rank-`k` approximation `F.approx` satisfies `IsRankRevealerApprox A F.approx k μ` and
`InterpolativeBoundsGE F ν` finds a `γ`-near-local maximum volume submatrix with
`γ ≤ ν² + μ² (1 + √(k(m-k)) ν)(1 + √(k(n-k)) ν)`. -/
theorem necessaryLU_rankRevealer {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hRR : IsRankRevealerApprox A F.approx k μ)
    (hinterp : InterpolativeBoundsGE F ν) (hν : 1 ≤ ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (ν ^ 2 + μ ^ 2 *
        (1 + Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν) *
        (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν)) := by
  rcases hRR with ⟨hμ, _, hlead_b, htrail_b⟩
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  let B := F.A21 * F.A11⁻¹
  let C := F.A11⁻¹ * F.A12
  have hB_l2 : l2OpNorm B ≤ Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν := by
    have h0 : l2OpNorm B ≤ Real.sqrt (((m - k : ℕ) : ℝ) * (k : ℝ)) * Matrix.entryMaxNorm B := by
      simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm B
    rw [mul_comm ((m - k : ℕ) : ℝ) (k : ℝ)] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hinterp.1 (Real.sqrt_nonneg _))
  have hC_l2 : l2OpNorm C ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by
    have h0 : l2OpNorm C ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
      simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
    exact h0.trans (mul_le_mul_of_nonneg_left hinterp.2 (Real.sqrt_nonneg _))
  have hLB : l2OpNorm (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B) ≤
      1 + Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν := by
    refine (l2OpNorm_mergeRows_one_le F.hk_m B).trans ?_
    refine (Real.sqrt_le_sqrt (add_le_add_right
      (pow_le_pow_left₀ (l2OpNorm_nonneg B) hB_l2 2) 1)).trans ?_
    exact sqrt_one_add_sq_le _ (by positivity)
  have hRC : l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) ≤
      1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by
    refine (l2OpNorm_mergeCols_one_le F.hk_n C).trans ?_
    refine (Real.sqrt_le_sqrt (add_le_add_right
      (pow_le_pow_left₀ (l2OpNorm_nonneg C) hC_l2 2) 1)).trans ?_
    exact sqrt_one_add_sq_le _ (by positivity)
  have hperm_app : F.rowPerm.permMatrix ℝ * F.approx * F.colPerm.permMatrix ℝ =
      mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B * F.A11 *
        mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C := by
    rw [F.approx_eq_lowRank]
    have hr : F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ = 1 := by
      rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    have hc : F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ = 1 := by
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    calc F.rowPerm.permMatrix ℝ * (F.rowPerm⁻¹.permMatrix ℝ *
          mergeRows F.hk_m 1 B * F.A11 * mergeCols F.hk_n 1 C *
          F.colPerm⁻¹.permMatrix ℝ) * F.colPerm.permMatrix ℝ
        = (F.rowPerm.permMatrix ℝ * F.rowPerm⁻¹.permMatrix ℝ) *
            (mergeRows F.hk_m 1 B * F.A11 * mergeCols F.hk_n 1 C) *
            (F.colPerm⁻¹.permMatrix ℝ * F.colPerm.permMatrix ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr, hc, Matrix.one_mul, Matrix.mul_one]
  have happ_sv : Matrix.matrixSingularValue F.approx (k - 1) ≤
      (1 + Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν) *
        (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν) *
        Matrix.matrixSingularValue F.A11 (k - 1) := by
    have hsv_eq : Matrix.matrixSingularValue F.approx (k - 1) =
        Matrix.matrixSingularValue
          (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B * F.A11 *
            mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) (k - 1) := by
      rw [← hperm_app, Matrix.matrixSingularValue_mul_orthogonal _
        (permMatrix_mem_orthogonalGroup F.colPerm),
        Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
    have hm1 := Matrix.matrixSingularValue_mul_le_l2OpNorm_right
      (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B * F.A11)
      (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) (k - 1)
    have hm2 := Matrix.matrixSingularValue_mul_le_l2OpNorm_left
      (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B) F.A11 (k - 1)
    change _ ≤ _ * l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) at hm1
    change _ ≤ l2OpNorm (mergeRows F.hk_m (1 : Matrix (Fin k) (Fin k) ℝ) B) * _ at hm2
    rw [hsv_eq]
    refine (hm1.trans (mul_le_mul_of_nonneg_right hm2 (l2OpNorm_nonneg _))).trans ?_
    have hmul := mul_le_mul hLB hRC (l2OpNorm_nonneg _) (by positivity)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hmul (Matrix.matrixSingularValue_nonneg _ _)
  let fac1 := 1 + Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν
  let fac2 := 1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν
  have hfac1 : 1 ≤ fac1 := by
    have hnn : 0 ≤ Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν := by positivity
    dsimp [fac1]; linarith
  have hfac2 : 1 ≤ fac2 := by
    have hnn : 0 ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by positivity
    dsimp [fac2]; linarith
  have hμ1 : 1 ≤ μ * fac1 * fac2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hμ hfac1) hfac2
  have hk_lt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  have hlead := (hlead_b (k - 1) hk_lt).1
  have h1 : Matrix.matrixSingularValue A (k - 1) ≤
      (μ * fac1 * fac2) * Matrix.matrixSingularValue F.A11 (k - 1) := by
    have hμ_pos : 0 < μ := by linarith
    have hlead' : Matrix.matrixSingularValue A (k - 1) ≤
        μ * Matrix.matrixSingularValue F.approx (k - 1) := by
      rwa [one_div_mul_eq_div, div_le_iff₀ hμ_pos, mul_comm _ μ] at hlead
    calc Matrix.matrixSingularValue A (k - 1)
        ≤ μ * Matrix.matrixSingularValue F.approx (k - 1) := hlead'
      _ ≤ μ * (fac1 * fac2 * Matrix.matrixSingularValue F.A11 (k - 1)) :=
          mul_le_mul_of_nonneg_left happ_sv hμ_pos.le
      _ = (μ * fac1 * fac2) * Matrix.matrixSingularValue F.A11 (k - 1) := by ring
  have h2 : l2OpNorm F.schur ≤ μ * Matrix.matrixSingularValue A k := by
    rw [← l2OpNorm_sub_approx_eq_schur F, l2OpNorm_eq_matrixSingularValue_zero]
    by_cases hk_mn : k < min m n
    · have hk0 : 0 < min m n - k := Nat.sub_pos_of_lt hk_mn
      simpa only [add_zero] using (htrail_b 0 hk0).2
    · have hmn : min m n ≤ k := not_lt.mp hk_mn
      have hA_rk : A.rank ≤ min m n :=
        le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
      have hA_sv0 : Matrix.matrixSingularValue A k = 0 :=
        Matrix.matrixSingularValue_eq_zero_of_rank_le A (hA_rk.trans hmn)
      have hS_zero : F.schur = 0 := by
        rcases min_le_iff.mp hmn with hm | hn
        · ext i _; exact Fin.elim0 ⟨i.1, by omega⟩
        · ext _ j; exact Fin.elim0 ⟨j.1, by omega⟩
      rw [← l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_sub_approx_eq_schur F, hS_zero,
        l2OpNorm_zero, hA_sv0, mul_zero]
  have hres := necessaryLU_asym F hk hμ1 hμ hν0 h1 h2 hinterp
  have heq : ν ^ 2 + (μ * fac1 * fac2) * μ = ν ^ 2 + μ ^ 2 * fac1 * fac2 := by ring
  rwa [heq] at hres

end GENecessity

/-! ### 3. QR Necessity (`thm.necessaryQR2`, `cor:QRfinal`) -/

section QRNecessity

/-- Two-parameter QR necessity theorem covering both `thm.necessaryQR2` (`μ₁ = μ₂ = μ`) and
`cor:QRfinal` (`μ₁ = μ(1 + √(k(n-k))ν)`, `μ₂ = μ`). -/
theorem necessaryQR_asym {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (hk : 1 ≤ k) {μ₁ μ₂ ν : ℝ} (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hν : 0 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ₁ * Matrix.matrixSingularValue F.R11 (k - 1))
    (h2 : l2OpNorm F.R22 ≤ μ₂ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsQR F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (Real.sqrt (ν ^ 2 + (μ₁ * μ₂) ^ 2)) := by
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 : SubmatrixNode m n m k := nodeOfEmb (Function.Embedding.refl (Fin m)) J0
  have hu0_row : u0.1.1 = Finset.univ := by ext x; simp [u0, nodeOfEmb_fst_val]
  have hu0_col : u0.2.1 = Finset.univ.image (fun b ↦ F.colPerm.symm (headEmb F.hk_n b)) := by
    ext x; simp [u0, nodeOfEmb_snd_val, J0]
  have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hvol_sel : Matrix.matrixVolume F.selectedCols = Matrix.matrixVolume F.R11 := by
    have hsq : Matrix.matrixVolume F.selectedCols ^ 2 = F.R11.det ^ 2 := by
      rw [F.selectedCols_eq, Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m]
      have hgr : (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11) = F.R11ᵀ * F.R11 := by
        calc (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11)
            = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * F.R11 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F.R11ᵀ * F.R11 := by rw [hQ1, Matrix.mul_one]
      rw [hgr, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← Real.sqrt_sq (Matrix.matrixVolume_nonneg _), hsq, Real.sqrt_sq_eq_abs,
      Matrix.matrixVolume_eq_abs_det]
  have hsel_eq_sub : A.submatrix id J0 = F.selectedCols := by
    ext a b
    change A a (F.colPerm.symm (headEmb F.hk_n b)) =
      (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b)
    have hmul : (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b) =
        ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a
          (headEmb F.hk_n b) := by
      rw [Matrix.permMatrix_one, Matrix.one_mul]
    rw [hmul, permMatrix_mul_mul_permMatrix_apply]
    rfl
  have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.selectedCols := by
    rw [matrixVolume_submatrixOf_nodeOfEmb]
    simpa [Function.Embedding.coe_refl] using congrArg Matrix.matrixVolume hsel_eq_sub
  have hvol_pos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [hvol_u0, hvol_sel, Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hR11_det.ne_zero
  have hF_vol_pos : 0 < Matrix.matrixVolume F.selectedCols := hvol_u0 ▸ hvol_pos
  have hγ_ge1 : 1 ≤ Real.sqrt (ν ^ 2 + (μ₁ * μ₂) ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h12 : 1 ≤ μ₁ * μ₂ := one_le_mul_of_one_le_of_one_le hμ₁ hμ₂
      nlinarith [sq_nonneg ν])
  have hsv_A_pos : 0 < Matrix.matrixSingularValue A (k - 1) := by
    have hFR := matrixSingularValue_last_pos_of_isUnit hk F.hR11_det
    have hR11_sel : Matrix.matrixSingularValue F.R11 (k - 1) =
        Matrix.matrixSingularValue F.selectedCols (k - 1) := by
      rw [F.selectedCols_eq, matrixSingularValue_isUnitaryCols_mul F.hQ1]
    have hle : Matrix.matrixSingularValue F.selectedCols (k - 1) ≤
        Matrix.matrixSingularValue A (k - 1) := by
      rw [← hsel_eq_sub]
      exact Matrix.matrixSingularValue_submatrix_le A Function.injective_id J0.injective (k - 1)
    exact lt_of_lt_of_le (hR11_sel ▸ hFR) hle
  have hratio_le : l2OpNorm F.R22 / Matrix.matrixSingularValue F.R11 (k - 1) ≤ μ₁ * μ₂ := by
    have hsv_R_pos : 0 < Matrix.matrixSingularValue F.R11 (k - 1) :=
      matrixSingularValue_last_pos_of_isUnit hk F.hR11_det
    have hinv_le : (Matrix.matrixSingularValue F.R11 (k - 1))⁻¹ ≤
        μ₁ / Matrix.matrixSingularValue A (k - 1) := by
      rw [le_div_iff₀ hsv_A_pos, inv_mul_le_iff₀ hsv_R_pos, mul_comm]
      exact h1
    have hanti : Matrix.matrixSingularValue A k ≤ Matrix.matrixSingularValue A (k - 1) :=
      Matrix.matrixSingularValue_antitone A (Nat.sub_le k 1)
    rw [div_eq_mul_inv]
    calc l2OpNorm F.R22 * (Matrix.matrixSingularValue F.R11 (k - 1))⁻¹
        ≤ (μ₂ * Matrix.matrixSingularValue A k) * (μ₁ / Matrix.matrixSingularValue A (k - 1)) :=
          mul_le_mul h2 hinv_le (inv_nonneg.mpr (Matrix.matrixSingularValue_nonneg _ _))
            (mul_nonneg (by linarith) (Matrix.matrixSingularValue_nonneg _ _))
      _ = (μ₁ * μ₂) * (Matrix.matrixSingularValue A k / Matrix.matrixSingularValue A (k - 1)) := by
          ring
      _ ≤ (μ₁ * μ₂) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hsv_A_pos).mpr hanti)
          (by positivity)
      _ = μ₁ * μ₂ := mul_one _
  refine ⟨hvol_pos, fun v _ hc ↦ ?_⟩
  rw [hu0_col] at hc
  by_cases hcol_eq : v.2.1 = u0.2.1
  · have hv_row : v.1.1 = Finset.univ := Finset.eq_univ_of_card v.1.1 (by simpa using v.1.2)
    have hv_eq : v = u0 := Prod.ext (Subtype.ext (hv_row.trans hu0_row.symm)) (Subtype.ext hcol_eq)
    rw [hv_eq]
    exact le_mul_of_one_le_left hvol_pos.le hγ_ge1
  · obtain ⟨i, j, hvc⟩ := exists_swap_index_of_sdiff_le_one F.hk_n F.colPerm.symm v.2.1 v.2.2 hc
      (hu0_col ▸ hcol_eq)
    let colMap : Fin k → Fin n := Function.update (headEmb F.hk_n) i (tailEmb F.hk_n j)
    have hcol_inj : Function.Injective colMap := update_headEmb_injective F.hk_n i j
    let cEmb : Fin k ↪ Fin n := ⟨fun b ↦ F.colPerm.symm (colMap b),
      F.colPerm.symm.injective.comp hcol_inj⟩
    have hv_row : v.1.1 = Finset.univ := Finset.eq_univ_of_card v.1.1 (by simpa using v.1.2)
    have hv_eq : v = nodeOfEmb (Function.Embedding.refl (Fin m)) cEmb := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hvc)
      ext x; simp [nodeOfEmb_fst_val, hv_row]
    have hBhat_eq : A.submatrix id cEmb = (A * F.colPerm.permMatrix ℝ).submatrix id colMap := by
      ext a b
      change A a (F.colPerm.symm (colMap b)) = (A * F.colPerm.permMatrix ℝ) a (colMap b)
      have hmul : (A * F.colPerm.permMatrix ℝ) a (colMap b) =
          ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a (colMap b) := by
        rw [Matrix.permMatrix_one, Matrix.one_mul]
      rw [hmul, permMatrix_mul_mul_permMatrix_apply]
      rfl
    have hvol_v : Matrix.matrixVolume (submatrixOf A v) =
        Matrix.matrixVolume ((A * F.colPerm.permMatrix ℝ).submatrix id colMap) := by
      rw [hv_eq, matrixVolume_submatrixOf_nodeOfEmb]
      simpa [Function.Embedding.coe_refl] using congrArg Matrix.matrixVolume hBhat_eq
    rw [hvol_u0, ← div_le_iff₀ hF_vol_pos, hvol_v, vol_swap_col_ratio_qr_eq F i j]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · rw [← sq_abs, sq, sq]
      have hij := (Matrix.abs_entry_le_entryMaxNorm (F.R11⁻¹ * F.R12) i j).trans h3
      exact mul_le_mul hij hij (abs_nonneg _) hν
    · have hinv_gram : |(F.R11ᵀ * F.R11)⁻¹ i i| ≤ l2OpNorm F.R11⁻¹ ^ 2 := by
        have h1 : (F.R11ᵀ * F.R11)⁻¹ = F.R11⁻¹ * (F.R11⁻¹)ᵀ := by
          rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
        rw [h1]
        have h2 := (Matrix.abs_entry_le_entryMaxNorm (F.R11⁻¹ * (F.R11⁻¹)ᵀ) i i).trans
          (entryMaxNorm_le_l2OpNorm (F.R11⁻¹ * (F.R11⁻¹)ᵀ))
        refine h2.trans ((l2OpNorm_mul_le F.R11⁻¹ (F.R11⁻¹)ᵀ).trans_eq ?_)
        rw [l2OpNorm_transpose, sq]
      have hgram_R22 : |(F.R22ᵀ * F.R22) j j| ≤ l2OpNorm F.R22 ^ 2 := by
        have h2 := (Matrix.abs_entry_le_entryMaxNorm (F.R22ᵀ * F.R22) j j).trans
          (entryMaxNorm_le_l2OpNorm (F.R22ᵀ * F.R22))
        refine h2.trans ((l2OpNorm_mul_le F.R22ᵀ F.R22).trans_eq ?_)
        rw [l2OpNorm_transpose, sq]
      have hsv_R_pos : 0 < Matrix.matrixSingularValue F.R11 (k - 1) :=
        matrixSingularValue_last_pos_of_isUnit hk F.hR11_det
      calc (F.R11ᵀ * F.R11)⁻¹ i i * (F.R22ᵀ * F.R22) j j
          ≤ |(F.R11ᵀ * F.R11)⁻¹ i i| * |(F.R22ᵀ * F.R22) j j| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ l2OpNorm F.R11⁻¹ ^ 2 * l2OpNorm F.R22 ^ 2 :=
            mul_le_mul hinv_gram hgram_R22 (abs_nonneg _) (by positivity)
        _ = (l2OpNorm F.R22 * l2OpNorm F.R11⁻¹) ^ 2 := by ring
        _ = (l2OpNorm F.R22 / Matrix.matrixSingularValue F.R11 (k - 1)) ^ 2 := by
            rw [l2OpNorm_inv_eq_inv_last_sv hk F.hR11_det, mul_one_div]
        _ ≤ (μ₁ * μ₂) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (l2OpNorm_nonneg _) hsv_R_pos.le) hratio_le 2

/-- Nonnegative-`ν` variant of `thm.necessaryQR2`. -/
theorem necessaryQR_of_nonneg {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 0 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ * Matrix.matrixSingularValue F.R11 (k - 1))
    (h2 : l2OpNorm F.R22 ≤ μ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsQR F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (Real.sqrt (ν ^ 2 + μ ^ 4)) := by
  have h := necessaryQR_asym F hk hμ hμ hν h1 h2 h3
  have heq : (μ * μ) ^ 2 = μ ^ 4 := by ring
  rwa [heq] at h

/-- **All QR rank-revealers find a near-local maximum volume submatrix (`thm.necessaryQR2`)**:
if `σ_k(A) ≤ μ σ_k(R₁₁)`, `‖R₂₂‖₂ ≤ μ σ_{k+1}(A)`, and `InterpolativeBoundsQR F ν`, then
the first `k` columns of `A * P` form a `√(ν² + μ⁴)`-near-local maximum volume submatrix. -/
theorem necessaryQR {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (h1 : Matrix.matrixSingularValue A (k - 1) ≤ μ * Matrix.matrixSingularValue F.R11 (k - 1))
    (h2 : l2OpNorm F.R22 ≤ μ * Matrix.matrixSingularValue A k)
    (h3 : InterpolativeBoundsQR F ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (Real.sqrt (ν ^ 2 + μ ^ 4)) :=
  necessaryQR_of_nonneg F hk hμ (zero_le_one.trans hν) h1 h2 h3

/-- **QR necessity in terms of `F.approx` (`cor:QRfinal`)**: any partial QR factorization whose
rank-`k` approximation `F.approx` satisfies `IsRankRevealerApprox A F.approx k μ` and
`InterpolativeBoundsQR F ν` finds a `γ`-near-local maximum volume column submatrix with
`γ ≤ √(ν² + (1 + √(k(n-k)) ν)² μ⁴)`. -/
theorem necessaryQR_rankRevealer {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k)
    (hk : 1 ≤ k) {μ ν : ℝ} (hRR : IsRankRevealerApprox A F.approx k μ)
    (hinterp : InterpolativeBoundsQR F ν) (hν : 1 ≤ ν) :
    IsNearLocalMaxVolSubmatrix A
      (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
      (Real.sqrt (ν ^ 2 + (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν) ^ 2 * μ ^ 4)) := by
  rcases hRR with ⟨hμ, _, hlead_b, htrail_b⟩
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  let C := F.R11⁻¹ * F.R12
  have hC_l2 : l2OpNorm C ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by
    have h0 : l2OpNorm C ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * Matrix.entryMaxNorm C := by
      simpa only [Fintype.card_fin] using l2OpNorm_le_sqrt_mul_entryMaxNorm C
    exact h0.trans (mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg _))
  have hRC : l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) ≤
      1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by
    refine (l2OpNorm_mergeCols_one_le F.hk_n C).trans ?_
    refine (Real.sqrt_le_sqrt (add_le_add_right
      (pow_le_pow_left₀ (l2OpNorm_nonneg C) hC_l2 2) 1)).trans ?_
    exact sqrt_one_add_sq_le _ (by positivity)
  have happ_sv : Matrix.matrixSingularValue F.approx (k - 1) ≤
      (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν) *
        Matrix.matrixSingularValue F.R11 (k - 1) := by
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
    have hperm : Matrix.matrixSingularValue F.approx (k - 1) =
        Matrix.matrixSingularValue
          (F.R11 * mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) (k - 1) := by
      rw [← Matrix.matrixSingularValue_mul_orthogonal F.approx
        (permMatrix_mem_orthogonalGroup F.colPerm), hfact,
        matrixSingularValue_isUnitaryCols_mul F.hQ1]
    have hm := Matrix.matrixSingularValue_mul_le_l2OpNorm_right F.R11
      (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) (k - 1)
    change _ ≤ _ * l2OpNorm (mergeCols F.hk_n (1 : Matrix (Fin k) (Fin k) ℝ) C) at hm
    rw [hperm, mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left hRC (Matrix.matrixSingularValue_nonneg _ _))
  let fac := 1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν
  have hfac : 1 ≤ fac := by
    have hnn : 0 ≤ Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν := by positivity
    dsimp [fac]; linarith
  have hμ1 : 1 ≤ μ * fac := one_le_mul_of_one_le_of_one_le hμ hfac
  have hk_lt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  have hlead := (hlead_b (k - 1) hk_lt).1
  have h1 : Matrix.matrixSingularValue A (k - 1) ≤
      (μ * fac) * Matrix.matrixSingularValue F.R11 (k - 1) := by
    have hμ_pos : 0 < μ := by linarith
    have hlead' : Matrix.matrixSingularValue A (k - 1) ≤
        μ * Matrix.matrixSingularValue F.approx (k - 1) := by
      rwa [one_div_mul_eq_div, div_le_iff₀ hμ_pos, mul_comm _ μ] at hlead
    calc Matrix.matrixSingularValue A (k - 1)
        ≤ μ * Matrix.matrixSingularValue F.approx (k - 1) := hlead'
      _ ≤ μ * (fac * Matrix.matrixSingularValue F.R11 (k - 1)) :=
          mul_le_mul_of_nonneg_left happ_sv hμ_pos.le
      _ = (μ * fac) * Matrix.matrixSingularValue F.R11 (k - 1) := by ring
  have h2 : l2OpNorm F.R22 ≤ μ * Matrix.matrixSingularValue A k := by
    obtain ⟨_, _, _, _, _, hres_op⟩ := F.partialCholesky_eq
    rw [← hres_op, l2OpNorm_eq_matrixSingularValue_zero]
    by_cases hk_mn : k < min m n
    · have hk0 : 0 < min m n - k := Nat.sub_pos_of_lt hk_mn
      simpa only [add_zero] using (htrail_b 0 hk0).2
    · have hmn : min m n ≤ k := not_lt.mp hk_mn
      have hA_rk : A.rank ≤ min m n :=
        le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
      have hA_sv0 : Matrix.matrixSingularValue A k = 0 :=
        Matrix.matrixSingularValue_eq_zero_of_rank_le A (hA_rk.trans hmn)
      have hR_zero : F.R22 = 0 := by
        rcases min_le_iff.mp hmn with hm | hn
        · ext i _; exact Fin.elim0 ⟨i.1, by omega⟩
        · ext _ j; exact Fin.elim0 ⟨j.1, by omega⟩
      rw [← l2OpNorm_eq_matrixSingularValue_zero, hres_op, hR_zero, l2OpNorm_zero, hA_sv0,
        mul_zero]
  have hres := necessaryQR_asym F hk hμ1 hμ hν0 h1 h2 hinterp
  have heq : (μ * fac * μ) ^ 2 = fac ^ 2 * μ ^ 4 := by ring
  rwa [heq] at hres

end QRNecessity

end Papers.arxiv_2405_04330
