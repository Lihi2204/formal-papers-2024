module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawe{\l} Pielasa, Matou\v{s}
   \v{S}afr\'anek, Anatoli Shatsila, "Exact values of generic subrank", arXiv:2408.07550 (v1),
   https://arxiv.org/abs/2408.07550v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite Polynomial Chart Cover and Upper Bounds on Subrank Loci

Formalizes the finite polynomial quotient-chart cover of `PiTensorProduct.coordSubrankLocus K n r`
(`GL_{n_t} / H_t × X_r`) over an arbitrary ground field `K`, yielding:

1. **Block lower-triangular stabilizer & slot factorization**: `ChartSlotTag`, `slotColEquiv`,
   `chartSlotMatrix`, `gl_chart_factorization`, and
   `glPiAction_blockLower_mem_subrankSupportSpace`.
2. **Finite chart parametrization & cover**: `ChartTag`, `ChartParam`, `card_chartParam`,
   `card_chartParam_of_le`, `chartPoly`, `chartEval`, `chartDetPoly`, `chartOpen`,
   `coordSubrankLocus_subset_iUnion_chartEval`, `stdChartTag`, and
   `stdChartEval_image_chartOpen_subset_coordSubrankLocus`.
3. **Zariski dimension and generic subrank upper bounds**: over any `[Field K] [Infinite K]`,
   `topologicalKrullDim_zariskiClosure_coordSubrankLocus_le`,
   `topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le`,
   `topologicalKrullDim_coordSubrankLocus_le`, `topologicalKrullDim_coordSubrankLocus_le_of_le`,
   `genericSubrank_le_of_gt`, and `genericSubrank_le_bound`.
4. **Standard-chart basepoint & Jacobian evaluation formulas**: `stdChartTensor`, `stdChartBase`,
   `stdChartBase_mem_chartOpen`, `pderiv_chartPoly_stdBase_T`, `pderiv_chartPoly_stdBase_A_left`,
   and `pderiv_chartPoly_stdBase_A_right`.

## Source correspondence

- `Theorem \ref{maincor}` and `HighOrderMainCor` (`Generic_subrank.tex`, lines 160–179):
  `genericSubrank_le_of_gt`, `genericSubrank_le_bound` (upper bound half over any infinite field).
- `Theorem \ref{dimension}` (`Generic_subrank.tex`, lines 185–188 and 618–636):
  `coordSubrankLocus_subset_iUnion_chartEval`, `card_chartParam`,
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le`, `stdChartBase`, and
  `pderiv_chartPoly_stdBase_*` (chart cover, dimension upper bound, and differential evaluation for
  the quotient map `\psi_r^{(n_1,\ldots,n_k)}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv240807550

/-! ### Block lower-triangular stabilizer and slot chart factorization -/

section SlotCharts

/-- Slot chart tag `(σ, π)` for `GL (Fin n) K` modulo its upper-`r`-block stabilizer:
`σ` splits rows into `r` free rows and `n - r` pivot rows, and `π c` picks a pivot row `1`
in each of the first `r` columns. -/
abbrev ChartSlotTag (n r : ℕ) : Type :=
  (Fin n ≃ Fin r ⊕ Fin (n - r)) × (Fin r → Fin r)

/-- Canonical column splitting `Fin r ⊕ Fin (n - r) ≃ Fin n` when `r ≤ n`. -/
def slotColEquiv (n r : ℕ) (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

/-- Unfolding identity for `slotColEquiv`. -/
theorem slotColEquiv_def (n r : ℕ) (hr : r ≤ n) :
    slotColEquiv n r hr = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr)) := rfl

@[simp]
theorem slotColEquiv_inl {n r : ℕ} (hr : r ≤ n) (a : Fin r) :
    slotColEquiv n r hr (Sum.inl a) = Fin.castLE hr a := by ext; simp [slotColEquiv]

@[simp]
theorem slotColEquiv_inr {n r : ℕ} (hr : r ≤ n) (b : Fin (n - r)) :
    slotColEquiv n r hr (Sum.inr b) = ⟨r + b.1, by omega⟩ := by ext; simp [slotColEquiv]

@[simp]
theorem slotColEquiv_symm_castLE {n r : ℕ} (hr : r ≤ n) (a : Fin r) :
    (slotColEquiv n r hr).symm (Fin.castLE hr a) = Sum.inl a :=
  (Equiv.symm_apply_eq _).mpr (slotColEquiv_inl hr a)

@[simp]
theorem slotColEquiv_symm_add {n r : ℕ} (hr : r ≤ n) (b : Fin (n - r)) (hb : r + b.1 < n) :
    (slotColEquiv n r hr).symm ⟨r + b.1, hb⟩ = Sum.inr b :=
  (Equiv.symm_apply_eq _).mpr (slotColEquiv_inr hr b)

/-- The `n × n` chart representative matrix `Ã` associated with a slot tag `(σ, π)` and free
entries `aL`, `aR`: the `σ`-permuted `Sum.inr` rows equal `[0 | I_{n - r}]`, and each `Sum.inl`
column `c : Fin r` has `1` at row `σ⁻¹ (Sum.inl (π c))`. -/
def chartSlotMatrix (R : Type*) [Zero R] [One R] {n r : ℕ} (hr : r ≤ n) (tag : ChartSlotTag n r)
    (aL : {p : Fin r × Fin r // p.1 ≠ tag.2 p.2} → R) (aR : Fin r × Fin (n - r) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ Sum.elim
    (fun a ↦ Sum.elim (fun c ↦ if h : a = tag.2 c then 1 else aL ⟨(a, c), h⟩)
      (fun b ↦ aR (a, b)) ((slotColEquiv n r hr).symm j))
    (fun a' ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if a' = b then 1 else 0)
      ((slotColEquiv n r hr).symm j)) (tag.1 i)

/-- Unfolding identity for `chartSlotMatrix`. -/
theorem chartSlotMatrix_def (R : Type*) [Zero R] [One R] {n r : ℕ} (hr : r ≤ n)
    (tag : ChartSlotTag n r) (aL : {p : Fin r × Fin r // p.1 ≠ tag.2 p.2} → R)
    (aR : Fin r × Fin (n - r) → R) :
    chartSlotMatrix R hr tag aL aR = Matrix.of fun i j ↦ Sum.elim
      (fun a ↦ Sum.elim (fun c ↦ if h : a = tag.2 c then 1 else aL ⟨(a, c), h⟩)
        (fun b ↦ aR (a, b)) ((slotColEquiv n r hr).symm j))
      (fun a' ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if a' = b then 1 else 0)
        ((slotColEquiv n r hr).symm j)) (tag.1 i) := rfl

@[simp]
theorem chartSlotMatrix_apply (R : Type*) [Zero R] [One R] {n r : ℕ} (hr : r ≤ n)
    (tag : ChartSlotTag n r) (aL : {p : Fin r × Fin r // p.1 ≠ tag.2 p.2} → R)
    (aR : Fin r × Fin (n - r) → R) (i j : Fin n) :
    chartSlotMatrix R hr tag aL aR i j =
      Sum.elim
        (fun a ↦ Sum.elim (fun c ↦ if h : a = tag.2 c then 1 else aL ⟨(a, c), h⟩)
          (fun b ↦ aR (a, b)) ((slotColEquiv n r hr).symm j))
        (fun a' ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if a' = b then 1 else 0)
          ((slotColEquiv n r hr).symm j))
        (tag.1 i) := rfl

private lemma det_submatrix_equiv_eq {K α β : Type*} [CommRing K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α K) (e : β ≃ α) :
    (A.submatrix e e).det = A.det :=
  Matrix.det_reindex_self e.symm A

private lemma exists_submatrix_right_det_ne_zero {K : Type*} [Field K] :
    ∀ (r n : ℕ), r ≤ n → ∀ (A : Matrix (Fin n) (Fin n) K), A.det ≠ 0 →
      ∃ f : Fin (n - r) ↪ Fin n, (A.submatrix f (fun b ↦ ⟨r + b.1, by omega⟩)).det ≠ 0
  | 0, n, _, A, hA => by
    refine ⟨(finCongr (Nat.sub_zero n)).toEmbedding, ?_⟩
    have hsub : A.submatrix (finCongr (Nat.sub_zero n)) (fun b ↦ ⟨0 + b.1, by omega⟩) =
        A.submatrix (finCongr (Nat.sub_zero n)) (finCongr (Nat.sub_zero n)) := by ext a b; simp
    change (A.submatrix (finCongr (Nat.sub_zero n)) (fun b ↦ ⟨0 + b.1, by omega⟩)).det ≠ 0
    rwa [hsub, det_submatrix_equiv_eq]
  | _ + 1, 0, hr, _, _ => by omega
  | r + 1, m + 1, hr, A, hA => by
    have hex : ∃ i₀ : Fin (m + 1), (A.submatrix i₀.succAbove Fin.succ).det ≠ 0 := by
      by_contra hall; push Not at hall; apply hA
      rw [Matrix.det_succ_column_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero]
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨f', hf'⟩ := exists_submatrix_right_det_ne_zero r m (by omega)
      (A.submatrix i₀.succAbove Fin.succ) hi₀
    have hcard : (m + 1) - (r + 1) = m - r := by omega
    let f : Fin ((m + 1) - (r + 1)) ↪ Fin (m + 1) :=
      (finCongr hcard).toEmbedding.trans
        (f'.trans ⟨i₀.succAbove, Fin.succAbove_right_injective⟩)
    refine ⟨f, ?_⟩
    have hsub : A.submatrix f (fun b ↦ ⟨(r + 1) + b.1, by omega⟩) =
        ((A.submatrix i₀.succAbove Fin.succ).submatrix f'
          (fun b ↦ ⟨r + b.1, by omega⟩)).submatrix (finCongr hcard) (finCongr hcard) := by
      ext a b; simp only [Matrix.submatrix_apply, f, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Function.Embedding.coeFn_mk, Fin.succ_mk]
      congr 1; apply Fin.ext; simp; omega
    rwa [hsub, det_submatrix_equiv_eq]

private lemma submatrix_mul_equiv {α β γ δ R : Type*} [Fintype β] [Fintype δ]
    [CommSemiring R] (A : Matrix α β R) (B : Matrix β γ R)
    (e₁ : δ → α) (e₂ : δ ≃ β) (e₃ : δ → γ) :
    (A * B).submatrix e₁ e₃ = (A.submatrix e₁ e₂) * (B.submatrix e₂ e₃) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂ fun k ↦ A (e₁ i) k * B k (e₃ j)).symm

private lemma det_submatrix_ne_zero_of_ne_zero {K α β : Type*} [Field K] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] {A : Matrix α α K} (hA : A.det ≠ 0)
    (e₁ e₂ : β ≃ α) : (A.submatrix e₁ e₂).det ≠ 0 := by
  have hre : A.submatrix e₁ e₂ =
      (A.submatrix e₁ e₁).submatrix id (e₂.trans e₁.symm) := by ext i j; simp
  rw [hre, Matrix.det_permute', det_submatrix_equiv_eq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂.trans e₁.symm)) with h | h <;> simp [h, hA]

/-- **Slot chart factorization**: any `A : GL (Fin n) K` factors as `Ã * G` where `Ã` is a
`chartSlotMatrix` with nonzero determinant for some `tag : ChartSlotTag n r`, and
`G : GL (Fin n) K` is block lower-triangular with diagonal top-left `r × r` block
(`G i j = 0` when `i < r, i ≠ j`). -/
theorem gl_chart_factorization {K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n)
    (A : GL (Fin n) K) :
    ∃ (tag : ChartSlotTag n r) (aL : {p : Fin r × Fin r // p.1 ≠ tag.2 p.2} → K)
      (aR : Fin r × Fin (n - r) → K) (G : GL (Fin n) K),
      (∀ i j : Fin n, (i : ℕ) < r → i ≠ j → (G : Matrix (Fin n) (Fin n) K) i j = 0) ∧
      (chartSlotMatrix K hr tag aL aR).det ≠ 0 ∧
      (A : Matrix (Fin n) (Fin n) K) =
        chartSlotMatrix K hr tag aL aR * (G : Matrix (Fin n) (Fin n) K) := by
  classical
  let Amat : Matrix (Fin n) (Fin n) K := A
  have hAdet : Amat.det ≠ 0 := A.det_ne_zero
  obtain ⟨f, hf⟩ := exists_submatrix_right_det_ne_zero r n hr Amat hAdet
  let S : Finset (Fin n) := Finset.univ.image f
  have hSc_card : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
      Finset.card_fin]; omega
  let eLeft : Fin r ≃ ↥(Sᶜ) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card])).symm
  let σInvFun : Fin r ⊕ Fin (n - r) → Fin n := Sum.elim (fun a ↦ (eLeft a).1) f
  have hσ_inj : Function.Injective σInvFun := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (eLeft.injective (Subtype.ext h))
    · exact absurd ((show (eLeft a₁).1 = f b₂ from h) ▸ Finset.mem_image_of_mem f
        (Finset.mem_univ b₂)) (Finset.mem_compl.mp (eLeft a₁).2)
    · exact absurd ((show (eLeft a₂).1 = f b₁ from h.symm) ▸ Finset.mem_image_of_mem f
        (Finset.mem_univ b₁)) (Finset.mem_compl.mp (eLeft a₂).2)
    · exact congrArg Sum.inr (f.injective h)
  let σ : Fin n ≃ Fin r ⊕ Fin (n - r) := (Equiv.ofBijective σInvFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, by simp; omega⟩)).symm
  let eCol := slotColEquiv n r hr
  let BR : Matrix (Fin (n - r)) (Fin (n - r)) K :=
    fun b₁ b₂ ↦ Amat (f b₁) (eCol (Sum.inr b₂))
  have hBR_det : BR.det ≠ 0 :=
    (show BR = Amat.submatrix f (fun b ↦ ⟨r + b.1, by omega⟩) by
      ext b₁ b₂; simp [BR, eCol]) ▸ hf
  let BRInv := BR⁻¹
  have hBR_mul : BR * BRInv = 1 := Matrix.mul_nonsing_inv BR (isUnit_iff_ne_zero.mpr hBR_det)
  have hBR_inv_mul : BRInv * BR = 1 := Matrix.nonsing_inv_mul BR (isUnit_iff_ne_zero.mpr hBR_det)
  let C : Matrix (Fin (n - r)) (Fin r) K := fun b a ↦ Amat (f b) (eCol (Sum.inl a))
  let H₁Blk := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 (-BRInv * C) BRInv
  let H₁ := H₁Blk.submatrix eCol.symm eCol.symm
  have hH₁_det : H₁.det ≠ 0 := by
    have hBRInv_det : BRInv.det ≠ 0 := fun hz ↦
      zero_ne_one (by simpa [Matrix.det_mul, hz] using congrArg Matrix.det hBR_mul : (0 : K) = 1)
    rwa [det_submatrix_equiv_eq H₁Blk eCol.symm, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
  let A₁ := Amat * H₁
  have hA₁_det : A₁.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hAdet hH₁_det
  let U₀ : Matrix (Fin r) (Fin r) K := fun i j ↦ Amat (σ.symm (Sum.inl i)) (eCol (Sum.inl j))
  let V₀ : Matrix (Fin r) (Fin (n - r)) K :=
    fun i b ↦ Amat (σ.symm (Sum.inl i)) (eCol (Sum.inr b))
  have hA_blk : Amat.submatrix σ.symm eCol = Matrix.fromBlocks U₀ V₀ C BR := by
    ext (i | b₁) (j | b₂) <;>
      simp [U₀, V₀, C, BR, show ∀ b, σ.symm (Sum.inr b) = f b from fun _ ↦ rfl,
        Matrix.fromBlocks]
  let U := U₀ + V₀ * (-BRInv * C); let V := V₀ * BRInv
  have hA₁_blk : A₁.submatrix σ.symm eCol = Matrix.fromBlocks U V 0 1 := by
    rw [show A₁ = Amat * H₁ from rfl, submatrix_mul_equiv Amat H₁ σ.symm eCol eCol,
      show H₁.submatrix eCol eCol = H₁Blk from by ext x y; simp [H₁], hA_blk]
    dsimp only [H₁Blk]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [U, V, ← Matrix.mul_assoc, hBR_mul]
  have hU_det : U.det ≠ 0 := by
    have hdet := det_submatrix_ne_zero_of_ne_zero hA₁_det σ.symm eCol
    rwa [hA₁_blk, Matrix.det_fromBlocks_zero₂₁ U V 1, Matrix.det_one, mul_one] at hdet
  have hcol_ne (c : Fin r) : ∃ i : Fin r, U i c ≠ 0 := by
    by_contra hall; push Not at hall; exact hU_det (Matrix.det_eq_zero_of_column_eq_zero c hall)
  choose π hπ using hcol_ne
  let d : Fin r → K := fun c ↦ U (π c) c
  let DInvBlk := Matrix.fromBlocks (Matrix.diagonal fun c ↦ (d c)⁻¹) 0 0
    (1 : Matrix (Fin (n - r)) (Fin (n - r)) K)
  let DInv := DInvBlk.submatrix eCol.symm eCol.symm; let Atilde := A₁ * DInv
  have hAtilde_blk : Atilde.submatrix σ.symm eCol =
      Matrix.fromBlocks (U * Matrix.diagonal fun c ↦ (d c)⁻¹) V 0 1 := by
    rw [show Atilde = A₁ * DInv from rfl, submatrix_mul_equiv A₁ DInv σ.symm eCol eCol,
      show DInv.submatrix eCol eCol = DInvBlk from by ext x y; simp [DInv], hA₁_blk]
    dsimp only [DInvBlk]; rw [Matrix.fromBlocks_multiply]; simp
  let tag : ChartSlotTag n r := (σ, π)
  let aL : {p : Fin r × Fin r // p.1 ≠ tag.2 p.2} → K :=
    fun p ↦ Atilde (σ.symm (Sum.inl p.1.1)) (eCol (Sum.inl p.1.2))
  let aR : Fin r × Fin (n - r) → K :=
    fun p ↦ Atilde (σ.symm (Sum.inl p.1)) (eCol (Sum.inr p.2))
  have hAtilde_eq : Atilde = chartSlotMatrix K hr tag aL aR := by
    ext i j; rw [chartSlotMatrix_apply]
    rcases hi : σ i with a | a' <;> rcases hj : eCol.symm j with c | b
    · by_cases hac : a = π c
      · subst hac; have hblk' := congrFun (congrFun hAtilde_blk (Sum.inl (π c))) (Sum.inl c)
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.mul_diagonal] at hblk'
        rw [σ.eq_symm_apply.mpr hi, eCol.symm_apply_eq.mp hj, hblk', mul_inv_cancel₀ (hπ c)]
        simp [tag]
      · simp [tag, hac, aL, σ.eq_symm_apply.mpr hi, eCol.symm_apply_eq.mp hj]
    · simp [tag, aR, σ.eq_symm_apply.mpr hi, eCol.symm_apply_eq.mp hj]
    · have hblk' := congrFun (congrFun hAtilde_blk (Sum.inr a')) (Sum.inl c)
      rw [σ.eq_symm_apply.mpr hi, eCol.symm_apply_eq.mp hj]; simpa using hblk'
    · have hblk' := congrFun (congrFun hAtilde_blk (Sum.inr a')) (Sum.inr b)
      rw [σ.eq_symm_apply.mpr hi, eCol.symm_apply_eq.mp hj]; simpa [Matrix.one_apply] using hblk'
  let GBlk := Matrix.fromBlocks (Matrix.diagonal d) 0 C BR
  let GMat := GBlk.submatrix eCol.symm eCol.symm
  have hG_det : GMat.det ≠ 0 := by
    rw [det_submatrix_equiv_eq GBlk eCol.symm, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ ↦ hπ c) hBR_det
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero GMat hG_det
  have hInv : H₁ * (DInv * GMat) = 1 := by
    have hblk_mul : H₁Blk * (DInvBlk * GBlk) = 1 := by
      have hDG : DInvBlk * GBlk = Matrix.fromBlocks 1 0 C BR := by
        dsimp only [DInvBlk, GBlk]; rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.diagonal_mul_diagonal, Matrix.zero_mul, Matrix.mul_zero, add_zero,
          zero_add, Matrix.one_mul]
        congr 1; rw [← Matrix.diagonal_one]; congr 1; funext c; exact inv_mul_cancel₀ (hπ c)
      rw [hDG]; dsimp only [H₁Blk]; rw [Matrix.fromBlocks_multiply]
      simp [hBR_inv_mul, Matrix.fromBlocks_one]
    have hsub := congrArg (fun M : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K ↦
      M.submatrix eCol.symm eCol.symm) hblk_mul
    rwa [submatrix_mul_equiv H₁Blk (DInvBlk * GBlk) eCol.symm eCol.symm eCol.symm,
      submatrix_mul_equiv DInvBlk GBlk eCol.symm eCol.symm eCol.symm,
      Matrix.submatrix_one_equiv] at hsub
  have hA_eq : Amat = Atilde * GMat := by
    rw [show Atilde = A₁ * DInv from rfl, show A₁ = Amat * H₁ from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, hInv, Matrix.mul_one]
  refine ⟨tag, aL, aR, G, fun i j hi hij ↦ ?_, hAtilde_eq ▸ fun hz ↦ hAdet <| by
      have h1 := congrArg Matrix.det hA_eq; rwa [Matrix.det_mul, hz, zero_mul] at h1,
    by simpa [G, Amat, hAtilde_eq] using hA_eq⟩
  have hi' : eCol.symm i = Sum.inl ⟨i.1, hi⟩ := by rw [Equiv.symm_apply_eq]; ext; simp [eCol]
  change GMat i j = 0; simp only [GMat, Matrix.submatrix_apply, hi', GBlk]
  rcases hj : eCol.symm j with a' | b
  · simp [show (⟨i.1, hi⟩ : Fin r) ≠ a' from
      fun heq ↦ hij (eCol.symm.injective (hi'.trans ((congrArg Sum.inl heq).trans hj.symm)))]
  · simp

/-- Block lower-triangular matrices with diagonal top-left `r × r` block preserve
`PiTensorProduct.subrankSupportSpace K n r hr` under `PiTensorProduct.glPiAction`. -/
theorem glPiAction_blockLower_mem_subrankSupportSpace {K : Type*} [Field K] {k r : ℕ}
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (G : ∀ t : Fin k, GL (Fin (n t)) K)
    (hG : ∀ t (i j : Fin (n t)), (i : ℕ) < r → i ≠ j →
      (G t : Matrix (Fin (n t)) (Fin (n t)) K) i j = 0)
    {T' : (∀ t, Fin (n t)) → K} (hT' : T' ∈ PiTensorProduct.subrankSupportSpace K n r hr) :
    PiTensorProduct.glPiAction K G T' ∈ PiTensorProduct.subrankSupportSpace K n r hr := by
  rw [PiTensorProduct.mem_subrankSupportSpace_iff] at hT' ⊢
  have hdiag (t : Fin k) (a : Fin r) : (G t : Matrix (Fin (n t)) (Fin (n t)) K)
      (Fin.castLE (hr t) a) (Fin.castLE (hr t) a) ≠ 0 := by
    let idx := Fin.castLE (hr t) a
    have hmul : ((G t : Matrix (Fin (n t)) (Fin (n t)) K) *
        ((G t)⁻¹ : GL (Fin (n t)) K)) idx idx = 1 := by simp
    rw [Matrix.mul_apply, Finset.sum_eq_single idx] at hmul
    · exact left_ne_zero_of_mul_eq_one hmul
    · intro j _ hji; rw [hG t idx j (by simp [idx, a.2]) hji.symm, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ idx)).elim
  have heval (x : Fin k → Fin r) : PiTensorProduct.glPiAction K G T'
      (fun t ↦ Fin.castLE (hr t) (x t)) = (∏ t, (G t : Matrix (Fin (n t)) (Fin (n t)) K)
        (Fin.castLE (hr t) (x t)) (Fin.castLE (hr t) (x t))) *
      T' (fun t ↦ Fin.castLE (hr t) (x t)) := by
    rw [PiTensorProduct.glPiAction_apply, Finset.sum_eq_single (fun t ↦ Fin.castLE (hr t) (x t))]
    · intro y _ hy; obtain ⟨t, ht⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ t)
        (hG t (Fin.castLE (hr t) (x t)) (y t) (by simp [(x t).2]) ht.symm), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  exact ⟨fun x hx ↦ by rw [heval x, hT'.1 x hx, mul_zero],
    fun a ↦ by
      rw [heval (fun _ ↦ a)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hdiag t a) (hT'.2 a)⟩

end SlotCharts

/-! ### Finite polynomial chart parametrization and cover of `coordSubrankLocus` -/

section ChartParametrization

/-- Finite tag indexing the polynomial chart cover of `coordSubrankLocus K n r`. -/
abbrev ChartTag (k r : ℕ) (n : Fin k → ℕ) : Type := ∀ t : Fin k, ChartSlotTag (n t) r

/-- Coordinate index type for the polynomial chart attached to `α : ChartTag k r n`:
the `r * n t - r` free entries of each `Ã_t`, together with the entries of `T'' ∈ X_r` outside
`[r]^k` and along the `[r]`-diagonal. -/
abbrev ChartParam (k r : ℕ) (n : Fin k → ℕ) (α : ChartTag k r n) : Type :=
  ((t : Fin k) × ({p : Fin r × Fin r // p.1 ≠ (α t).2 p.2} ⊕ (Fin r × Fin (n t - r)))) ⊕
    ({y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1} ⊕ Fin r)

private lemma card_slot_left (r : ℕ) (π : Fin r → Fin r) :
    Fintype.card {p : Fin r × Fin r // p.1 ≠ π p.2} + r = r * r := by
  classical
  let e : {p : Fin r × Fin r // p.1 ≠ π p.2} ≃ (j : Fin r) × {i : Fin r // i ≠ π j} :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hsub (j : Fin r) : Fintype.card {i : Fin r // i ≠ π j} + 1 = r := by
    have hc := Fintype.card_congr (Equiv.sumCompl (fun i : Fin r ↦ i = π j))
    rw [Fintype.card_sum, Fintype.card_fin] at hc; simpa [Fintype.card_unique, add_comm] using hc
  have hsum : (∑ j : Fin r, Fintype.card {i : Fin r // i ≠ π j}) + ∑ _j : Fin r, 1 =
      ∑ _j : Fin r, r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsub j
  simpa [Finset.sum_const, smul_eq_mul] using hsum

/-- Exact variable count of `ChartParam k r n α`:
`Fintype.card (ChartParam k r n α) + r ^ k + (k - 1) * r = (∏ t, n t) + r * ∑ t, n t`
whenever `1 ≤ k` and `∀ t, r ≤ n t`. -/
theorem card_chartParam {k r : ℕ} {n : Fin k → ℕ} (hk : 1 ≤ k) (hr : ∀ t, r ≤ n t)
    (α : ChartTag k r n) :
    Fintype.card (ChartParam k r n α) + r ^ k + (k - 1) * r = (∏ t, n t) + r * ∑ t, n t := by
  classical
  have hslot (t : Fin k) : Fintype.card ({p : Fin r × Fin r // p.1 ≠ (α t).2 p.2} ⊕
      (Fin r × Fin (n t - r))) + r = r * n t := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hL := card_slot_left r (α t).2
    have hmul : r * r + r * (n t - r) = r * n t := by rw [← mul_add, Nat.add_sub_of_le (hr t)]
    omega
  have hA : Fintype.card ((t : Fin k) × ({p : Fin r × Fin r // p.1 ≠ (α t).2 p.2} ⊕
      (Fin r × Fin (n t - r)))) + k * r = r * ∑ t, n t := by
    rw [Fintype.card_sigma]
    have hsum : (∑ t : Fin k, Fintype.card ({p : Fin r × Fin r // p.1 ≠ (α t).2 p.2} ⊕
        (Fin r × Fin (n t - r)))) + ∑ _t : Fin k, r = ∑ t : Fin k, r * n t := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ hslot t
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
    rwa [← Finset.mul_sum] at hsum
  have hT_comp :
      Fintype.card {y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1} + r ^ k = ∏ t, n t := by
    let eCore : {y : ∀ t : Fin k, Fin (n t) // ¬ ∃ t, r ≤ (y t).1} ≃ (Fin k → Fin r) :=
      ⟨fun y t ↦ ⟨(y.1 t).1, Nat.lt_of_not_le (not_exists.mp y.2 t)⟩,
        fun x ↦ ⟨fun t ↦ Fin.castLE (hr t) (x t), by push Not; intro t; exact (x t).2⟩,
        fun ⟨_, _⟩ ↦ by ext t; rfl, fun _ ↦ by ext t; rfl⟩
    have hsum := Fintype.card_congr
      (Equiv.sumCompl (fun y : ∀ t : Fin k, Fin (n t) ↦ ∃ t, r ≤ (y t).1))
    rw [Fintype.card_sum, Fintype.card_congr eCore, Fintype.card_fun, Fintype.card_pi] at hsum
    simpa [Fintype.card_fin] using hsum
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  have hk1 : k * r = (k - 1) * r + r := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
  omega

/-- Simplified variable count when `∑ t, n t ≤ r ^ (k - 1) + (k - 1)` and `1 ≤ k`:
`Fintype.card (ChartParam k r n α) = ∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)`. -/
theorem card_chartParam_of_le {k r : ℕ} {n : Fin k → ℕ} (hk : 1 ≤ k) (hr : ∀ t, r ≤ n t)
    (hsum : ∑ t, n t ≤ r ^ (k - 1) + (k - 1)) (α : ChartTag k r n) :
    Fintype.card (ChartParam k r n α) = ∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) := by
  have hcard := card_chartParam hk hr α
  have hpow : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
  have hmul : r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) + r * ∑ t, n t = r ^ k + (k - 1) * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsum, mul_add, hpow, mul_comm r (k - 1)]
  omega

/-- Coordinate index `∀ t, Fin (n t)` corresponding to a tensor chart parameter
`z : {y : ∀ t, Fin (n t) // ∃ t, r ≤ (y t).1} ⊕ Fin r`. -/
def chartSupportIndex {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    ({y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1} ⊕ Fin r) → ∀ t, Fin (n t)
  | Sum.inl y => y.1
  | Sum.inr a => fun t ↦ Fin.castLE (hr t) a

@[simp]
theorem chartSupportIndex_inl {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (y : {y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1}) :
    chartSupportIndex hr (Sum.inl y) = y.1 := rfl

@[simp]
theorem chartSupportIndex_inr {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (a : Fin r) :
    chartSupportIndex hr (Sum.inr a) = fun t ↦ Fin.castLE (hr t) a := rfl

/-- Polynomial entry of the support tensor `T'' ∈ X_r` in the chart `α`. -/
noncomputable def chartSupportPoly (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (y : ∀ t, Fin (n t)) :
    MvPolynomial (ChartParam k r n α) K := by
  classical
  exact if hy : ∃ t, r ≤ (y t).1 then MvPolynomial.X (Sum.inr (Sum.inl ⟨y, hy⟩))
    else if hd : ∃ a : Fin r, y = fun t ↦ Fin.castLE (hr t) a then
      MvPolynomial.X (Sum.inr (Sum.inr (Classical.choose hd)))
    else 0

/-- Polynomial entry `(i, j)` of the `t`-th slot matrix `Ã_t` in the chart `α`. -/
noncomputable def chartSlotPolyMatrix (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (t : Fin k) :
    Matrix (Fin (n t)) (Fin (n t)) (MvPolynomial (ChartParam k r n α) K) :=
  chartSlotMatrix (MvPolynomial (ChartParam k r n α) K) (hr t) (α t)
    (fun p ↦ MvPolynomial.X (Sum.inl ⟨t, Sum.inl p⟩))
    (fun p ↦ MvPolynomial.X (Sum.inl ⟨t, Sum.inr p⟩))

/-- The coordinate polynomial map `chartPoly K hr α x` parametrizing `(Ã_1 ⊗ ... ⊗ Ã_k) T''`
at coordinate `x : ∀ t, Fin (n t)` in chart `α`. -/
noncomputable def chartPoly (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (x : ∀ t, Fin (n t)) :
    MvPolynomial (ChartParam k r n α) K :=
  ∑ y : ∀ t, Fin (n t),
    (∏ t : Fin k, chartSlotPolyMatrix K hr α t (x t) (y t)) * chartSupportPoly K hr α y

/-- Unfolding identity for `chartPoly`. -/
theorem chartPoly_def (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (x : ∀ t, Fin (n t)) :
    chartPoly K hr α x = ∑ y : ∀ t, Fin (n t),
      (∏ t : Fin k, chartSlotPolyMatrix K hr α t (x t) (y t)) * chartSupportPoly K hr α y := rfl

/-- Evaluation of the chart polynomial map `chartPoly K hr α` at a parameter vector `u`. -/
noncomputable def chartEval (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K) :
    (∀ t, Fin (n t)) → K := fun x ↦ MvPolynomial.aeval u (chartPoly K hr α x)

/-- Unfolding identity for `chartEval`. -/
theorem chartEval_def (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K) :
    chartEval K hr α u = fun x ↦ MvPolynomial.aeval u (chartPoly K hr α x) := rfl

@[simp]
theorem chartEval_apply (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K)
    (x : ∀ t, Fin (n t)) :
    chartEval K hr α u x = MvPolynomial.aeval u (chartPoly K hr α x) := rfl

/-- Nonvanishing polynomial cutting out the invertible domain of chart `α`:
`(∏ t, det Ã_t) * ∏ a : Fin r, T''_{a,...,a}`. -/
noncomputable def chartDetPoly (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) : MvPolynomial (ChartParam k r n α) K :=
  (∏ t : Fin k, (chartSlotPolyMatrix K hr α t).det) *
    ∏ a : Fin r, MvPolynomial.X (Sum.inr (Sum.inr a))

/-- Basic open domain `{u | MvPolynomial.aeval u (chartDetPoly K hr α) ≠ 0}` of chart `α`. -/
def chartOpen (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (α : ChartTag k r n) : Set (ChartParam k r n α → K) :=
  {u | MvPolynomial.aeval u (chartDetPoly K hr α) ≠ 0}

@[simp, grind =]
theorem mem_chartOpen_iff (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K) :
    u ∈ chartOpen K hr α ↔ MvPolynomial.aeval u (chartDetPoly K hr α) ≠ 0 := Iff.rfl

private lemma chartSupportPoly_diag {K : Type*} [Field K] {k r : ℕ} (hk : 0 < k)
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (a : Fin r) :
    chartSupportPoly K hr α (fun t ↦ Fin.castLE (hr t) a) =
      MvPolynomial.X (Sum.inr (Sum.inr a)) := by
  classical
  have hno : ¬ ∃ t : Fin k, r ≤ (Fin.castLE (hr t) a).1 := by push Not; intro t; exact a.2
  have hd : ∃ b : Fin r, (fun t ↦ Fin.castLE (hr t) a) = fun t ↦ Fin.castLE (hr t) b :=
    ⟨a, rfl⟩
  simp only [chartSupportPoly, hno, ↓reduceDIte, hd]
  rw [(Fin.castLE_injective (hr ⟨0, hk⟩)
    (congrFun (Classical.choose_spec hd) ⟨0, hk⟩)).symm]

private lemma aeval_chartSlotPolyMatrix {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K) (t : Fin k) :
    (chartSlotPolyMatrix K hr α t).map (MvPolynomial.aeval u) = chartSlotMatrix K (hr t) (α t)
      (fun p ↦ u (Sum.inl ⟨t, Sum.inl p⟩)) (fun p ↦ u (Sum.inl ⟨t, Sum.inr p⟩)) := by
  ext i j; simp only [Matrix.map_apply, chartSlotPolyMatrix, chartSlotMatrix_apply]
  cases (α t).1 i <;> cases (slotColEquiv (n t) r (hr t)).symm j <;>
    simp [apply_dite (MvPolynomial.aeval u), apply_ite (MvPolynomial.aeval u)]

private lemma aeval_chartDetPoly {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (u : ChartParam k r n α → K) :
    MvPolynomial.aeval u (chartDetPoly K hr α) = (∏ t : Fin k, (chartSlotMatrix K (hr t) (α t)
      (fun p ↦ u (Sum.inl ⟨t, Sum.inl p⟩)) (fun p ↦ u (Sum.inl ⟨t, Sum.inr p⟩))).det) *
      ∏ a : Fin r, u (Sum.inr (Sum.inr a)) := by
  simp only [chartDetPoly, map_mul, map_prod, MvPolynomial.aeval_X]; congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← aeval_chartSlotPolyMatrix hr α u t]
  simp [Matrix.det_apply]

/-- **Finite polynomial chart cover**: for `2 ≤ k` and `hr : ∀ t, r ≤ n t`,
`PiTensorProduct.coordSubrankLocus K n r` is covered by the images of `chartOpen K hr α` under
`chartEval K hr α` as `α` ranges over the finite type `ChartTag k r n`. -/
theorem coordSubrankLocus_subset_iUnion_chartEval {K : Type*} [Field K] {k r : ℕ}
    (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    PiTensorProduct.coordSubrankLocus K n r ⊆
      ⋃ α : ChartTag k r n, chartEval K hr α '' chartOpen K hr α := by
  classical
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hk0 : 0 < k := by omega
  intro T hT
  rw [PiTensorProduct.mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
    at hT
  obtain ⟨A, T', hT', rfl⟩ := hT
  choose α aL aR G hG hdet hA using fun t : Fin k ↦ gl_chart_factorization (hr t) (A t)
  let Atilde : ∀ t : Fin k, GL (Fin (n t)) K := fun t ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (chartSlotMatrix K (hr t) (α t) (aL t) (aR t)) (hdet t)
  have hA_gl : A = Atilde * G := by ext t i j; simp [Atilde, hA t]
  let T'' := PiTensorProduct.glPiAction K G T'
  have hT''_mem := (PiTensorProduct.mem_subrankSupportSpace_iff).mp
    (glPiAction_blockLower_mem_subrankSupportSpace hr G hG hT')
  let u : ChartParam k r n α → K :=
    Sum.elim (fun ⟨t, w⟩ ↦ Sum.elim (aL t) (aR t) w)
      (Sum.elim (fun y ↦ T'' y.1) (fun a ↦ T'' fun t ↦ Fin.castLE (hr t) a))
  refine Set.mem_iUnion.mpr ⟨α, u, ?_, ?_⟩
  · rw [mem_chartOpen_iff, aeval_chartDetPoly]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hdet t)
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hT''_mem.2 a)
  rw [hA_gl, ← PiTensorProduct.glPiAction_mul]
  change _ = PiTensorProduct.glPiAction K Atilde T''
  ext x; rw [chartEval_apply, PiTensorProduct.glPiAction_apply]
  simp only [chartPoly, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hprod : (∏ t : Fin k, MvPolynomial.aeval u (chartSlotPolyMatrix K hr α t (x t) (y t))) =
      ∏ t : Fin k, (Atilde t : Matrix (Fin (n t)) (Fin (n t)) K) (x t) (y t) :=
    Finset.prod_congr rfl fun t _ ↦ by
      simpa [Atilde, u] using congrFun (congrFun (aeval_chartSlotPolyMatrix hr α u t) (x t)) (y t)
  rw [hprod]; congr 1
  by_cases hy : ∃ t, r ≤ (y t).1
  · simp [chartSupportPoly, hy, u]
  · have hy' : ∀ t, (y t).1 < r := by simpa [not_exists, not_le] using hy
    let z : Fin k → Fin r := fun t ↦ ⟨(y t).1, hy' t⟩
    have hy_eq : y = fun t ↦ Fin.castLE (hr t) (z t) := by ext t; rfl
    by_cases hd : ∃ a : Fin r, y = fun t ↦ Fin.castLE (hr t) a
    · obtain ⟨a, rfl⟩ := hd; rw [chartSupportPoly_diag hk0 hr α a, MvPolynomial.aeval_X]; rfl
    · rw [show T'' y = 0 from by
        rw [hy_eq] at hd ⊢
        exact hT''_mem.1 z fun hc ↦
          hd ⟨z ⟨0, hk0⟩, funext fun t ↦ by rw [hc t ⟨0, hk0⟩]⟩]
      simp [chartSupportPoly, hy, hd]

/-- Standard chart tag `(finSumFinEquiv.symm, id)` at every slot `t`. -/
def stdChartTag (k r : ℕ) (n : Fin k → ℕ) (hr : ∀ t, r ≤ n t) : ChartTag k r n :=
  fun t ↦ ((slotColEquiv (n t) r (hr t)).symm, id)

/-- Any chart image `chartEval K hr α '' chartOpen K hr α` lies inside `coordSubrankLocus K n r`
when `2 ≤ k`. -/
theorem chartEval_image_chartOpen_subset_coordSubrankLocus {K : Type*} [Field K] {k r : ℕ}
    (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) :
    chartEval K hr α '' chartOpen K hr α ⊆ PiTensorProduct.coordSubrankLocus K n r := by
  classical
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hk0 : 0 < k := by omega
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_chartOpen_iff, aeval_chartDetPoly] at hu
  let A : ∀ t : Fin k, GL (Fin (n t)) K := fun t ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
    (chartSlotMatrix K (hr t) (α t) (fun p ↦ u (Sum.inl ⟨t, Sum.inl p⟩))
      (fun p ↦ u (Sum.inl ⟨t, Sum.inr p⟩)))
    (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).1 t (Finset.mem_univ t))
  let T' : (∀ t, Fin (n t)) → K := fun y ↦ MvPolynomial.aeval u (chartSupportPoly K hr α y)
  have hT'_mem : T' ∈ PiTensorProduct.subrankSupportSpace K n r hr := by
    rw [PiTensorProduct.mem_subrankSupportSpace_iff]
    refine ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩
    · have hno : ¬ ∃ t : Fin k, r ≤ (x t).1 := by push Not; intro t; exact (x t).2
      have hnd : ¬ ∃ a : Fin r, (fun t ↦ Fin.castLE (hr t) (x t)) =
          fun t ↦ Fin.castLE (hr t) a := fun ⟨a, ha⟩ ↦ hx fun i j ↦
        (Fin.castLE_injective (hr i) (congrFun ha i)).trans
          (Fin.castLE_injective (hr j) (congrFun ha j)).symm
      simp [T', chartSupportPoly, hno, hnd]
    · simp only [T', chartSupportPoly_diag hk0 hr α a, MvPolynomial.aeval_X]
      exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 a (Finset.mem_univ a)
  rw [PiTensorProduct.mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  refine ⟨A, T', hT'_mem, ?_⟩
  ext x; rw [PiTensorProduct.glPiAction_apply, chartEval_apply]
  simp only [chartPoly, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  refine Finset.prod_congr rfl fun t _ ↦
    (congrFun (congrFun (aeval_chartSlotPolyMatrix hr α u t) (x t)) (y t)).symm

/-- On the standard chart `stdChartTag k r n hr`, `chartEval '' chartOpen ⊆ coordSubrankLocus`
when `2 ≤ k`. -/
theorem stdChartEval_image_chartOpen_subset_coordSubrankLocus {K : Type*} [Field K] {k r : ℕ}
    (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    chartEval K hr (stdChartTag k r n hr) '' chartOpen K hr (stdChartTag k r n hr) ⊆
      PiTensorProduct.coordSubrankLocus K n r :=
  chartEval_image_chartOpen_subset_coordSubrankLocus hk hr (stdChartTag k r n hr)

end ChartParametrization

/-! ### Zariski dimension and generic subrank upper bounds -/

section UpperBounds

/-- Over any infinite field `K`, for `2 ≤ k` and `∀ t, r ≤ n t`, the Zariski closure of
`coordSubrankLocus K n r` has topological Krull dimension at most
`∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r`. -/
theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_le {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    @topologicalKrullDim
        {T // T ∈ MvPolynomial.zariskiClosure K (PiTensorProduct.coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) ≤
      ((∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r : ℕ) : WithBot ℕ∞) := by
  classical
  let _ := AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))
  let Z (α : ChartTag k r n) : Set ((∀ t, Fin (n t)) → K) :=
    MvPolynomial.zariskiClosure K (Set.range (chartEval K hr α))
  have hZ_closed (α : ChartTag k r n) : IsClosed (Z α) := by
    rw [AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure]
    exact (MvPolynomial.zariskiClosure K).idempotent _
  have hcl_cov : MvPolynomial.zariskiClosure K (PiTensorProduct.coordSubrankLocus K n r) ⊆
      ⋃ α : ChartTag k r n, Z α := by
    rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
    exact closure_minimal ((coordSubrankLocus_subset_iUnion_chartEval hk hr).trans
      (Set.iUnion_mono fun α ↦ (Set.image_subset_range _ _).trans
        ((MvPolynomial.zariskiClosure K).le_closure _))) (isClosed_iUnion_of_finite hZ_closed)
  refine (AlgebraicGeometry.topologicalKrullDim_iUnion_le hZ_closed hcl_cov).trans
    (iSup_le fun α ↦ ?_)
  have hdim :=
    AlgebraicGeometry.topologicalKrullDim_zariskiClosure_range_poly_le (chartPoly K hr α)
  have hcard : Nat.card (ChartParam k r n α) =
      ∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r := by
    rw [Nat.card_eq_fintype_card]; have h := card_chartParam (by omega : 1 ≤ k) hr α; omega
  change @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K
    (Set.range fun u x ↦ MvPolynomial.aeval u (chartPoly K hr α x))} _ ≤ _ at hdim
  rwa [← hcard]

/-- Over any infinite field `K`, when `2 ≤ k`, `∀ t, r ≤ n t`, and
`∑ t, n t ≤ r ^ (k - 1) + (k - 1)`, the Zariski closure of `coordSubrankLocus K n r` has
topological Krull dimension at most `∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)`. -/
theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le {K : Type*} [Field K]
    [Infinite K] {k r : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hsum : ∑ t, n t ≤ r ^ (k - 1) + (k - 1)) :
    @topologicalKrullDim
        {T // T ∈ MvPolynomial.zariskiClosure K (PiTensorProduct.coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) ≤
      ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) := by
  have h1 := card_chartParam (by omega : 1 ≤ k) hr (stdChartTag k r n hr)
  have h2 := card_chartParam_of_le (by omega : 1 ≤ k) hr hsum (stdChartTag k r n hr)
  rw [show ∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) =
      ∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r by omega]
  exact topologicalKrullDim_zariskiClosure_coordSubrankLocus_le hk hr

/-- Over any infinite field `K`, for `2 ≤ k` and `∀ t, r ≤ n t`, `coordSubrankLocus K n r`
has topological Krull dimension at most `∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r`. -/
theorem topologicalKrullDim_coordSubrankLocus_le {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    @topologicalKrullDim {T // T ∈ PiTensorProduct.coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) ≤
      ((∏ t, n t + r * ∑ t, n t - r ^ k - (k - 1) * r : ℕ) : WithBot ℕ∞) :=
  (@AlgebraicGeometry.topologicalKrullDim_subspace_mono _
    (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))) _ _
    ((MvPolynomial.zariskiClosure K).le_closure _)).trans
    (topologicalKrullDim_zariskiClosure_coordSubrankLocus_le hk hr)

/-- Over any infinite field `K`, when `2 ≤ k`, `∀ t, r ≤ n t`, and
`∑ t, n t ≤ r ^ (k - 1) + (k - 1)`, `coordSubrankLocus K n r` has topological Krull dimension at
most `∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)`. -/
theorem topologicalKrullDim_coordSubrankLocus_le_of_le {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hsum : ∑ t, n t ≤ r ^ (k - 1) + (k - 1)) :
    @topologicalKrullDim {T // T ∈ PiTensorProduct.coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) ≤
      ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) :=
  (@AlgebraicGeometry.topologicalKrullDim_subspace_mono _
    (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))) _ _
    ((MvPolynomial.zariskiClosure K).le_closure _)).trans
    (topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le hk hr hsum)

/-- Over any infinite field `K`, if `2 ≤ k`, `0 < r`, and `∑ t, n t < r ^ (k - 1) + (k - 1)`,
then `coordSubrankLocus K n r` is not Zariski dense and `PiTensorProduct.genericSubrank K n < r`. -/
theorem genericSubrank_le_of_gt {K : Type*} [Field K] [Infinite K] {k r : ℕ} (hk : 2 ≤ k)
    (hr_pos : 0 < r) {n : Fin k → ℕ} (hlt : ∑ t, n t < r ^ (k - 1) + (k - 1)) :
    ¬ @Dense ((∀ t, Fin (n t)) → K)
        (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))
        (PiTensorProduct.coordSubrankLocus K n r) ∧
      PiTensorProduct.genericSubrank K n < r := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hnd : ¬ @Dense ((∀ t, Fin (n t)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))
      (PiTensorProduct.coordSubrankLocus K n r) := by
    by_cases hr : ∀ t, r ≤ n t
    · refine AlgebraicGeometry.not_dense_affineZariski_of_topologicalKrullDim_zariskiClosure_lt ?_
      refine (topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le hk hr hlt.le).trans_lt
        ?_
      have hcard : Nat.card (∀ t, Fin (n t)) = ∏ t, n t := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp [Fintype.card_fin]
      rw [hcard]; exact_mod_cast Nat.sub_lt
        (Finset.prod_pos fun t _ ↦ Nat.lt_of_lt_of_le hr_pos (hr t))
        (Nat.mul_pos hr_pos (Nat.sub_pos_of_lt hlt))
    · push Not at hr; obtain ⟨t₀, ht₀⟩ := hr
      rw [PiTensorProduct.coordSubrankLocus_eq_empty_of_lt hι t₀ ht₀]
      let _ := AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))
      exact fun hd ↦ (Set.univ_nonempty (α := (∀ t, Fin (n t)) → K)).ne_empty
        (by simpa using hd.closure_eq.symm)
  exact ⟨hnd,
    Nat.lt_of_not_le fun hle ↦ hnd ((PiTensorProduct.le_genericSubrank_iff hι n).mp hle)⟩

/-- **Generic subrank upper bound**: over any infinite field `K`, for `2 ≤ k` and
`∀ t, 1 ≤ n t`, `PiTensorProduct.genericSubrank K n ≤ n t` for every `t`, and
`(PiTensorProduct.genericSubrank K n) ^ (k - 1) + (k - 1) ≤ ∑ t, n t`. -/
theorem genericSubrank_le_bound {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ t, 1 ≤ n t) :
    (∀ t, PiTensorProduct.genericSubrank K n ≤ n t) ∧
      (PiTensorProduct.genericSubrank K n) ^ (k - 1) + (k - 1) ≤ ∑ t, n t := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  refine ⟨fun t ↦ PiTensorProduct.genericSubrank_le_dim hι n t, ?_⟩
  rcases Nat.eq_zero_or_pos (PiTensorProduct.genericSubrank K n) with h0 | hpos
  · rw [h0, zero_pow (by omega), zero_add]
    have hsum_ge : k ≤ ∑ t : Fin k, n t := by
      simpa using Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hn t
    omega
  · by_contra hlt; push Not at hlt; exact Nat.lt_irrefl _ (genericSubrank_le_of_gt hk hpos hlt).2

end UpperBounds

/-! ### Standard-chart basepoint and Jacobian evaluation formulas -/

section StdChartJacobian

/-- Base tensor `T₀(a) ∈ X_r` on `∀ t, Fin (n t)`: `1` on the `[r]`-diagonal, `a t s` on the
single-outlier slice `x[t ↦ r + s]`, and `0` elsewhere. -/
def stdChartTensor (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (y : ∀ t, Fin (n t)) : K :=
  if ∃ b : Fin r, y = fun t ↦ Fin.castLE (hr t) b then 1
  else
    ∑ t : Fin k,
      if ht : r ≤ (y t).1 ∧ ∀ j : Fin k, j ≠ t → (y j).1 < r then
        a t ⟨(y t).1 - r, by have := (y t).2; omega⟩ fun j ↦ ⟨(y j.1).1, ht.2 j.1 j.2⟩
      else 0

@[simp]
theorem stdChartTensor_diag {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (b : Fin r) : stdChartTensor K hr a (fun t ↦ Fin.castLE (hr t) b) = 1 := by
  simp [stdChartTensor, show ∃ b' : Fin r,
    (fun t ↦ Fin.castLE (hr t) b) = fun t ↦ Fin.castLE (hr t) b' from ⟨b, rfl⟩]

@[simp]
theorem stdChartTensor_core_eq_zero {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    {y : ∀ t, Fin (n t)} (hy : ∀ t, (y t).1 < r)
    (hnd : ¬ ∃ b : Fin r, y = fun t ↦ Fin.castLE (hr t) b) :
    stdChartTensor K hr a y = 0 := by
  simp only [stdChartTensor, hnd, ↓reduceIte]
  exact Finset.sum_eq_zero fun t _ ↦ by simp [not_le.mpr (hy t)]

@[simp]
theorem stdChartTensor_singleOutlier {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (t₀ : Fin k) (s : Fin (n t₀ - r)) (j : Fin k → Fin r) :
    stdChartTensor K hr a
        (Function.update (fun t ↦ Fin.castLE (hr t) (j t)) t₀ ⟨r + s.1, by omega⟩) =
      a t₀ s (fun t ↦ j t.1) := by
  let y := Function.update (fun t ↦ Fin.castLE (hr t) (j t)) t₀ ⟨r + s.1, by omega⟩
  change stdChartTensor K hr a y = _
  have hnd : ¬ ∃ b : Fin r, y = fun t ↦ Fin.castLE (hr t) b := by
    rintro ⟨b, hb⟩; have hv := congrArg Fin.val (congrFun hb t₀)
    simp only [y, Function.update_self, Fin.val_castLE] at hv; omega
  have ht₀ : r ≤ (y t₀).1 ∧ ∀ t : Fin k, t ≠ t₀ → (y t).1 < r :=
    ⟨by simp [y], fun t ht ↦ by simp [y, ht, (j t).2]⟩
  simp only [stdChartTensor, hnd, ↓reduceIte]
  rw [Finset.sum_eq_single t₀]
  · split_ifs; congr 1
    · ext; simp [y]
    · ext t; simp [y, t.2]
  · intro t _ htt₀
    have hnot : ¬ (r ≤ (y t).1 ∧ ∀ u, u ≠ t → (y u).1 < r) := fun h ↦ by
      have h0 := h.2 t₀ htt₀.symm; simp [y] at h0
    simp [hnot]
  · exact fun hmem ↦ (hmem (Finset.mem_univ t₀)).elim

/-- Standard-chart basepoint `(Ã_t = I_{n_t}, T'' = stdChartTensor K hr a)` in
`ChartParam k r n (stdChartTag k r n hr) → K`. -/
def stdChartBase (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K) :
    ChartParam k r n (stdChartTag k r n hr) → K
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl y) => stdChartTensor K hr a y.1
  | Sum.inr (Sum.inr _) => 1

/-- Unfolding identity for `stdChartBase`. -/
theorem stdChartBase_def (K : Type*) [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K) :
    stdChartBase K hr a = fun
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl y) => stdChartTensor K hr a y.1
      | Sum.inr (Sum.inr _) => 1 := rfl

private lemma chartSlotMatrix_stdChartTag_zero {K : Type*} [Field K] {n r : ℕ} (hr : r ≤ n) :
    chartSlotMatrix K hr ((slotColEquiv n r hr).symm, id) (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  ext i j; rw [chartSlotMatrix_apply, Matrix.one_apply]
  have heq : i = j ↔ (slotColEquiv n r hr).symm i = (slotColEquiv n r hr).symm j :=
    (slotColEquiv n r hr).symm.injective.eq_iff.symm
  simp only [heq]
  rcases (slotColEquiv n r hr).symm i with a | a' <;>
    rcases (slotColEquiv n r hr).symm j with c | b <;> simp

/-- Standard-chart basepoint `stdChartBase K hr a` lies in `chartOpen` of `stdChartTag`. -/
theorem stdChartBase_mem_chartOpen {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K) :
    stdChartBase K hr a ∈ chartOpen K hr (stdChartTag k r n hr) := by
  rw [mem_chartOpen_iff, aeval_chartDetPoly]
  have hslot (t : Fin k) : chartSlotMatrix K (hr t) (stdChartTag k r n hr t)
      (fun _ ↦ (0 : K)) (fun _ ↦ (0 : K)) = 1 := chartSlotMatrix_stdChartTag_zero (hr t)
  simp [stdChartBase, hslot]

private lemma eval_chartSlotPolyMatrix_stdBase {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (t : Fin k) (i j : Fin (n t)) :
    MvPolynomial.eval (stdChartBase K hr a)
        (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t i j) = if i = j then 1 else 0 := by
  rw [← MvPolynomial.aeval_eq_eval]
  have hm := congrFun (congrFun (aeval_chartSlotPolyMatrix hr (stdChartTag k r n hr)
    (stdChartBase K hr a) t) i) j
  rw [Matrix.map_apply] at hm
  rw [hm, show chartSlotMatrix K (hr t) (stdChartTag k r n hr t)
      (fun p ↦ stdChartBase K hr a (Sum.inl ⟨t, Sum.inl p⟩))
      (fun p ↦ stdChartBase K hr a (Sum.inl ⟨t, Sum.inr p⟩)) = 1 from
    chartSlotMatrix_stdChartTag_zero (hr t), Matrix.one_apply]

private lemma pderiv_prod_fin {R σ : Type*} [CommSemiring R] {k : ℕ}
    (f : Fin k → MvPolynomial σ R) (v : σ) : MvPolynomial.pderiv v (∏ t : Fin k, f t) =
      ∑ t : Fin k, (∏ u ∈ Finset.univ.erase t, f u) * MvPolynomial.pderiv v (f t) := by
  suffices h : ∀ s : Finset (Fin k), MvPolynomial.pderiv v (∏ t ∈ s, f t) =
      ∑ t ∈ s, (∏ u ∈ s.erase t, f u) * MvPolynomial.pderiv v (f t) from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Derivation.leibniz, ih, Finset.sum_insert has,
      Finset.erase_insert has, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hta : t ≠ a := fun h ↦ has (h ▸ ht)
    rw [Finset.erase_insert_of_ne hta.symm, Finset.prod_insert (by simp [has]), mul_assoc]

private lemma pderiv_chartSlotPolyMatrix_inr {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (t : Fin k) (i j : Fin (n t))
    (z : {y : ∀ s : Fin k, Fin (n s) // ∃ s, r ≤ (y s).1} ⊕ Fin r) :
    MvPolynomial.pderiv (Sum.inr z) (chartSlotPolyMatrix K hr α t i j) = 0 := by
  simp only [chartSlotPolyMatrix, chartSlotMatrix_apply]
  cases (α t).1 i <;> cases (slotColEquiv (n t) r (hr t)).symm j <;>
    simp [apply_ite (MvPolynomial.pderiv _), apply_dite (MvPolynomial.pderiv _)]

private lemma pderiv_chartSupportPoly_inl {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) (y : ∀ t, Fin (n t))
    (w : (t : Fin k) ×
      ({p : Fin r × Fin r // p.1 ≠ (α t).2 p.2} ⊕ (Fin r × Fin (n t - r)))) :
    MvPolynomial.pderiv (Sum.inl w) (chartSupportPoly K hr α y) = 0 := by
  classical
  dsimp only [chartSupportPoly]; split_ifs <;> simp

private lemma pderiv_chartSlotPolyMatrix_inl_ne {K : Type*} [Field K] {k r : ℕ}
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (α : ChartTag k r n) {t t₀ : Fin k}
    (htt₀ : t ≠ t₀) (i j : Fin (n t))
    (w : {p : Fin r × Fin r // p.1 ≠ (α t₀).2 p.2} ⊕ (Fin r × Fin (n t₀ - r))) :
    MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩) (chartSlotPolyMatrix K hr α t i j) = 0 := by
  simp only [chartSlotPolyMatrix, chartSlotMatrix_apply]
  cases (α t).1 i <;> cases (slotColEquiv (n t) r (hr t)).symm j <;>
    simp [apply_ite (MvPolynomial.pderiv _), apply_dite (MvPolynomial.pderiv _), htt₀]

private lemma chartSlotPolyMatrix_std_apply {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (t : Fin k) (i j : Fin (n t)) :
    chartSlotPolyMatrix K hr (stdChartTag k r n hr) t i j =
      Sum.elim
        (fun a ↦ Sum.elim
          (fun c ↦ if h : a = c then 1
            else MvPolynomial.X (Sum.inl ⟨t, Sum.inl ⟨(a, c), h⟩⟩))
          (fun b ↦ MvPolynomial.X (Sum.inl ⟨t, Sum.inr (a, b)⟩))
          ((slotColEquiv (n t) r (hr t)).symm j))
        (fun a' ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if a' = b then 1 else 0)
          ((slotColEquiv (n t) r (hr t)).symm j))
        ((slotColEquiv (n t) r (hr t)).symm i) := rfl

private lemma slotColEquiv_symm_eq_inl_iff {n r : ℕ} (hr : r ≤ n) (i : Fin n) (x : Fin r) :
    i = Fin.castLE hr x ↔ (slotColEquiv n r hr).symm i = Sum.inl x := by
  rw [← (slotColEquiv n r hr).symm.injective.eq_iff, slotColEquiv_symm_castLE]

private lemma slotColEquiv_symm_eq_inr_iff {n r : ℕ} (hr : r ≤ n) (j : Fin n)
    (s : Fin (n - r)) :
    j = ⟨r + s.1, by omega⟩ ↔ (slotColEquiv n r hr).symm j = Sum.inr s := by
  rw [← (slotColEquiv n r hr).symm.injective.eq_iff, slotColEquiv_symm_add hr s (by omega)]

private lemma pderiv_chartSlotPolyMatrix_std_left {K : Type*} [Field K] {k r : ℕ}
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (t : Fin k) (i j : Fin (n t))
    (p : {p : Fin r × Fin r // p.1 ≠ p.2}) :
    MvPolynomial.pderiv (Sum.inl ⟨t, Sum.inl p⟩)
        (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t i j) =
      if i = Fin.castLE (hr t) p.1.1 ∧ j = Fin.castLE (hr t) p.1.2 then 1 else 0 := by
  rw [chartSlotPolyMatrix_std_apply]
  rcases hi : (slotColEquiv (n t) r (hr t)).symm i with a | a' <;>
    rcases hj : (slotColEquiv (n t) r (hr t)).symm j with c | b
  · simp only [Sum.elim_inl, slotColEquiv_symm_eq_inl_iff (hr t), hi, hj, Sum.inl.injEq]
    by_cases hm : a = p.1.1 ∧ c = p.1.2
    · obtain ⟨rfl, rfl⟩ := hm; simp only [p.2, ↓reduceDIte]
      rw [show (⟨(p.1.1, p.1.2), p.2⟩ :
        {q : Fin r × Fin r // q.1 ≠ (stdChartTag k r n hr t).2 q.2}) = p from rfl]; simp
    · simp only [hm, ↓reduceIte]; split_ifs
      · simp
      · refine MvPolynomial.pderiv_X_of_ne fun h ↦ hm ?_
        have h' := congrArg (fun x : ChartParam k r n (stdChartTag k r n hr) ↦ match x with
          | Sum.inl ⟨_, Sum.inl q⟩ => some q.1 | _ => none) h
        simpa [Option.some.injEq, Prod.ext_iff] using h'
  · simp [slotColEquiv_symm_eq_inl_iff (hr t), hj, MvPolynomial.pderiv_X_of_ne]
  · simp [slotColEquiv_symm_eq_inl_iff (hr t), hi]
  · simp [slotColEquiv_symm_eq_inl_iff (hr t), hi, apply_ite (MvPolynomial.pderiv _)]

private lemma pderiv_chartSlotPolyMatrix_std_right {K : Type*} [Field K] {k r : ℕ}
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (t : Fin k) (i j : Fin (n t))
    (m : Fin r) (s : Fin (n t - r)) :
    MvPolynomial.pderiv (Sum.inl ⟨t, Sum.inr (m, s)⟩)
        (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t i j) =
      if i = Fin.castLE (hr t) m ∧ j = ⟨r + s.1, by omega⟩ then 1 else 0 := by
  rw [chartSlotPolyMatrix_std_apply]
  rcases hi : (slotColEquiv (n t) r (hr t)).symm i with a | a' <;>
    rcases hj : (slotColEquiv (n t) r (hr t)).symm j with c | b
  · simp [slotColEquiv_symm_eq_inr_iff (hr t), hj, apply_dite (MvPolynomial.pderiv _),
      MvPolynomial.pderiv_X_of_ne]
  · simp only [Sum.elim_inl, Sum.elim_inr, slotColEquiv_symm_eq_inl_iff (hr t),
      slotColEquiv_symm_eq_inr_iff (hr t), hi, hj, Sum.inl.injEq, Sum.inr.injEq]
    by_cases hm : a = m ∧ b = s
    · obtain ⟨rfl, rfl⟩ := hm; simp
    · simp only [hm, ↓reduceIte]; refine MvPolynomial.pderiv_X_of_ne fun h ↦ hm ?_
      have h' := congrArg (fun x : ChartParam k r n (stdChartTag k r n hr) ↦ match x with
        | Sum.inl ⟨_, Sum.inr (q₁, q₂)⟩ => some (q₁, q₂.1) | _ => none) h
      simp only [Option.some.injEq, Prod.ext_iff] at h'; exact ⟨h'.1, Fin.ext h'.2⟩
  · simp [slotColEquiv_symm_eq_inl_iff (hr t), hi]
  · simp [slotColEquiv_symm_eq_inl_iff (hr t), hi, apply_ite (MvPolynomial.pderiv _)]

/-- Exact Jacobian entry of `chartPoly` at `stdChartBase K hr a` with respect to any `T`-variable
(when `0 < k`): it equals `1` if `x = chartSupportIndex hr z` and `0` otherwise. -/
theorem pderiv_chartPoly_stdBase_T {K : Type*} [Field K] {k r : ℕ} (hk : 0 < k)
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (x : ∀ t, Fin (n t)) (z : {y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1} ⊕ Fin r) :
    MvPolynomial.eval (stdChartBase K hr a)
        (MvPolynomial.pderiv (Sum.inr z) (chartPoly K hr (stdChartTag k r n hr) x)) =
      if x = chartSupportIndex hr z then 1 else 0 := by
  classical
  have hprod_zero (y : ∀ t, Fin (n t)) : MvPolynomial.pderiv (Sum.inr z)
      (∏ t : Fin k, chartSlotPolyMatrix K hr (stdChartTag k r n hr) t (x t) (y t)) = 0 :=
    (pderiv_prod_fin _ _).trans <|
      Finset.sum_eq_zero fun t _ ↦ by rw [pderiv_chartSlotPolyMatrix_inr, mul_zero]
  simp only [chartPoly, map_sum, Derivation.leibniz, hprod_zero, mul_zero, add_zero, smul_eq_mul]
  have hpd_supp (y : ∀ t, Fin (n t)) :
      MvPolynomial.pderiv (Sum.inr z) (chartSupportPoly K hr (stdChartTag k r n hr) y) =
        if y = chartSupportIndex hr z then 1 else 0 := by
    by_cases hy_eq : y = chartSupportIndex hr z
    · subst hy_eq; simp only [↓reduceIte]; rcases z with ⟨y₀, hy₀⟩ | b
      · simp [chartSupportPoly, hy₀]
      · simp [chartSupportIndex_inr, chartSupportPoly_diag hk hr _ b]
    · simp only [hy_eq, ↓reduceIte]; dsimp only [chartSupportPoly]; split_ifs with hy hd
      · refine MvPolynomial.pderiv_X_of_ne fun h ↦ hy_eq ?_; cases h; rfl
      · refine MvPolynomial.pderiv_X_of_ne fun h ↦ hy_eq ?_
        cases h; exact Classical.choose_spec hd
      · exact map_zero _
  rw [Finset.sum_eq_single (chartSupportIndex hr z)]
  · simp only [hpd_supp, ↓reduceIte, mul_one, MvPolynomial.eval_prod,
      eval_chartSlotPolyMatrix_stdBase]
    by_cases hx : x = chartSupportIndex hr z
    · simp [hx]
    · simp only [hx, ↓reduceIte]; obtain ⟨t, ht⟩ := Function.ne_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro y _ hy; simp [hpd_supp y, hy]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

private lemma pderiv_chartPoly_stdBase_slot {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (x : ∀ t, Fin (n t)) (t₀ : Fin k)
    (w : {p : Fin r × Fin r // p.1 ≠ (stdChartTag k r n hr t₀).2 p.2} ⊕
      (Fin r × Fin (n t₀ - r)))
    (y₀ : Fin (n t₀)) (cond : Prop) [Decidable cond]
    (hpd : ∀ y : ∀ t, Fin (n t), MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩)
      (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t₀ (x t₀) (y t₀)) =
        if cond ∧ y t₀ = y₀ then 1 else 0) :
    MvPolynomial.eval (stdChartBase K hr a)
        (MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩) (chartPoly K hr (stdChartTag k r n hr) x)) =
      if cond then stdChartTensor K hr a (Function.update x t₀ y₀) else 0 := by
  classical
  have hprod_pd (y : ∀ t, Fin (n t)) : MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩)
        (∏ t : Fin k, chartSlotPolyMatrix K hr (stdChartTag k r n hr) t (x t) (y t)) =
      (∏ t ∈ Finset.univ.erase t₀,
          chartSlotPolyMatrix K hr (stdChartTag k r n hr) t (x t) (y t)) *
        MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩)
          (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t₀ (x t₀) (y t₀)) := by
    rw [pderiv_prod_fin, Finset.sum_eq_single t₀]
    · exact fun t _ htt₀ ↦ by
        rw [pderiv_chartSlotPolyMatrix_inl_ne hr (stdChartTag k r n hr) htt₀, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_univ t₀)).elim
  simp only [chartPoly, map_sum, Derivation.leibniz, pderiv_chartSupportPoly_inl, mul_zero,
    zero_add, smul_eq_mul, hprod_pd, MvPolynomial.eval_mul, MvPolynomial.eval_prod]
  by_cases hc : cond
  · simp only [hc, ↓reduceIte, true_and] at hpd ⊢
    rw [Finset.sum_eq_single (Function.update x t₀ y₀)]
    · have hrest : (∏ t ∈ Finset.univ.erase t₀, MvPolynomial.eval (stdChartBase K hr a)
          (chartSlotPolyMatrix K hr (stdChartTag k r n hr) t (x t)
            (Function.update x t₀ y₀ t))) = 1 := Finset.prod_eq_one fun t ht ↦ by
        simp [eval_chartSlotPolyMatrix_stdBase, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have hpd0 : MvPolynomial.eval (stdChartBase K hr a)
          (MvPolynomial.pderiv (Sum.inl ⟨t₀, w⟩) (chartSlotPolyMatrix K hr
            (stdChartTag k r n hr) t₀ (x t₀) (Function.update x t₀ y₀ t₀))) = 1 := by
        have hy0 := hpd (Function.update x t₀ y₀)
        simp only [Function.update_self, ↓reduceIte] at hy0
        rw [Function.update_self, hy0, map_one]
      have hsupp : MvPolynomial.eval (stdChartBase K hr a)
          (chartSupportPoly K hr (stdChartTag k r n hr) (Function.update x t₀ y₀)) =
            stdChartTensor K hr a (Function.update x t₀ y₀) := by
        dsimp only [chartSupportPoly]; split_ifs with hy hd
        · simp [stdChartBase]
        · have hten : stdChartTensor K hr a (Function.update x t₀ y₀) = 1 := by
            rw [Classical.choose_spec hd, stdChartTensor_diag]
          rw [hten]; simp [stdChartBase]
        · rw [stdChartTensor_core_eq_zero hr a (by simpa [not_exists, not_le] using hy) hd,
            map_zero]
      rw [hrest, hpd0, mul_one, hsupp, mul_one]
    · intro y _ hy; by_cases hyt₀ : y t₀ = y₀
      · obtain ⟨t, ht, hxt⟩ : ∃ t ∈ Finset.univ.erase t₀, x t ≠ y t := by
          by_contra hall; push Not at hall; apply hy; funext t; by_cases ht : t = t₀
          · subst ht; rw [Function.update_self, hyt₀]
          · rw [Function.update_of_ne ht]
            exact (hall t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)).symm
        rw [Finset.prod_eq_zero ht (by simp [eval_chartSlotPolyMatrix_stdBase, hxt]),
          zero_mul, mul_zero]
      · simp [hpd y, hyt₀]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · simp only [hc, false_and, ↓reduceIte] at hpd ⊢
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hpd y]

/-- Exact Jacobian entry of `chartPoly` at `stdChartBase K hr a` with respect to an `A`-left
variable `(t₀, p)` (`p.1 ≠ p.2`). -/
theorem pderiv_chartPoly_stdBase_A_left {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (x : ∀ t, Fin (n t)) (t₀ : Fin k) (p : {p : Fin r × Fin r // p.1 ≠ p.2}) :
    MvPolynomial.eval (stdChartBase K hr a)
        (MvPolynomial.pderiv (Sum.inl ⟨t₀, Sum.inl p⟩)
          (chartPoly K hr (stdChartTag k r n hr) x)) =
      if x t₀ = Fin.castLE (hr t₀) p.1.1 then
        stdChartTensor K hr a (Function.update x t₀ (Fin.castLE (hr t₀) p.1.2))
      else 0 :=
  pderiv_chartPoly_stdBase_slot hr a x t₀ (Sum.inl p) (Fin.castLE (hr t₀) p.1.2)
    (x t₀ = Fin.castLE (hr t₀) p.1.1)
    fun y ↦ pderiv_chartSlotPolyMatrix_std_left hr t₀ (x t₀) (y t₀) p

/-- Exact Jacobian entry of `chartPoly` at `stdChartBase K hr a` with respect to an `A`-right
variable `(t₀, (m, s))`. -/
theorem pderiv_chartPoly_stdBase_A_right {K : Type*} [Field K] {k r : ℕ} {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (x : ∀ t, Fin (n t)) (t₀ : Fin k) (m : Fin r) (s : Fin (n t₀ - r)) :
    MvPolynomial.eval (stdChartBase K hr a)
        (MvPolynomial.pderiv (Sum.inl ⟨t₀, Sum.inr (m, s)⟩)
          (chartPoly K hr (stdChartTag k r n hr) x)) =
      if x t₀ = Fin.castLE (hr t₀) m then
        stdChartTensor K hr a (Function.update x t₀ ⟨r + s.1, by omega⟩)
      else 0 :=
  pderiv_chartPoly_stdBase_slot hr a x t₀ (Sum.inr (m, s)) ⟨r + s.1, by omega⟩
    (x t₀ = Fin.castLE (hr t₀) m)
    fun y ↦ pderiv_chartSlotPolyMatrix_std_right hr t₀ (x t₀) (y t₀) m s

end StdChartJacobian

end Arxiv240807550
