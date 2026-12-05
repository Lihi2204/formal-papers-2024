module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.FirstApproximation
public import Papers.arxiv_2404_06999.MonodromyConjugation
public import Papers.arxiv_2404_06999.Orthogonalization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Approximate Diagonalization of the Conjugated Monodromy Operator

This module formalizes Section 4 and the unitary block-diagonalization step
of Theorem 1.2 of Treschev's *On quantum Floquet theorem*.

## Main declarations

* `Papers.arxiv_2404_06999.exists_unitary_diagonalization`: spectral diagonalization of a finite
  complex unitary matrix `U ∈ Matrix.unitaryGroup ι ℂ` by a unitary matrix `U_hat`.
* `Papers.arxiv_2404_06999.truncMatrix` and `Papers.arxiv_2404_06999.blockGramBound`:
  finite `(2N + 1) × (2N + 1)` truncation of an operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ and
  the column-Gram error bound.
* `Papers.arxiv_2404_06999.norm_truncMatrix_gram_sub_le`: column-Gram error estimate for a
  unitary operator `N` satisfying the remainder bound.
* `Papers.arxiv_2404_06999.sum_blockGramBound_mul_le`: discrete sub-convolution estimate
  (`Lemma 4.1`) for sufficiently large `N`.
* `Papers.arxiv_2404_06999.exists_unitary_block_outsideIn` and
  `Papers.arxiv_2404_06999.exists_unitary_block_approx`: unitary approximation of the
  `(2N + 1) × (2N + 1)` truncation (`Proposition 4.1`, and `Corollary 4.1`).
* `Papers.arxiv_2404_06999.boxEmbedCLM`, `Papers.arxiv_2404_06999.boxEmbedUnitary`,
  `Papers.arxiv_2404_06999.tildeM0`, and `Papers.arxiv_2404_06999.tildeMd`: extension of a
  finite unitary block to $\ell^2(\mathbb{Z}, \mathbb{C})$ and the modified leading operators
  $\tilde{\mathcal{M}}^{(0)}$ and $\tilde{\mathcal{M}}^{(d)}$.
* `approxDiag_of_unitary_conj_monodromy`: four-regime remainder bounds, compactness, and
  quantitative small-norm estimate for
  $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$ (`Theorem 1.2`).

## Source correspondence

* Column-Gram estimate: `blockGramBound`, `norm_truncMatrix_gram_sub_le`.
* Sub-convolution lemma (`Lemma 4.1`): `sum_blockGramBound_mul_le`.
* Unitary approximation (`Proposition 4.1`, `\label{prop:U}` and `Corollary 4.1`):
  `exists_unitary_block_outsideIn`, `exists_unitary_block_approx`.
* Finite-block unitary extension and conjugated decomposition (`Section 4.2`,
  and `Theorem 1.2`): `exists_unitary_diagonalization`, `boxEmbedUnitary`,
  `tildeM0`, `tildeMd`, `approxDiag_of_unitary_conj_monodromy`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Matrix Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Spectral diagonalization of finite complex unitary matrices -/

private lemma exists_orthonormalBasis_eigenvectors :
    ∀ (n : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (T : V ≃ₗᵢ[ℂ] V),
      ∃ (b : OrthonormalBasis (Fin n) ℂ V) (μ : Fin n → ℂ),
        (∀ i : Fin n, ‖μ i‖ = 1) ∧ ∀ i : Fin n, T (b i) = μ i • b i
  | 0, V, _, _, _, hfin, _ => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
    let v0 : Fin 0 → V := fun i ↦ Fin.elim0 i
    let b0 : OrthonormalBasis (Fin 0) ℂ V :=
      OrthonormalBasis.mk (v := v0) (orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i) fun x _ ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    refine ⟨b0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, V, _, _, _, hfin, T => by
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hfin]; exact Nat.succ_pos n)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue T.toLinearEquiv.toLinearMap
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ₀.exists_hasEigenvector
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let e₀ : V := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, inv_mul_cancel₀ hv₀_norm_pos.ne']
    have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
    have hTe₀ : T e₀ = μ₀ • e₀ := by
      have hTv₀ : T v₀ = μ₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
      calc
        T e₀ = ((‖v₀‖⁻¹ : ℝ) : ℂ) • T v₀ := T.map_smul _ _
        _ = ((‖v₀‖⁻¹ : ℝ) : ℂ) • (μ₀ • v₀) := by rw [hTv₀]
        _ = μ₀ • e₀ := smul_comm _ _ _
    have hμ₀_norm : ‖μ₀‖ = 1 := by
      have h1 : ‖T e₀‖ = 1 := by rw [T.norm_map, he₀_norm]
      rw [hTe₀, norm_smul, he₀_norm, mul_one] at h1
      exact h1
    have hμ₀_ne : μ₀ ≠ 0 := by intro h; simp [h] at hμ₀_norm
    let K : Submodule ℂ V := Submodule.span ℂ ({e₀} : Set V)
    let W : Submodule ℂ V := Kᗮ
    have he₀_mem_K : e₀ ∈ K := Submodule.mem_span_singleton_self e₀
    have hT_mem_W : ∀ w : W, T (w : V) ∈ W := by
      intro w
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_smul_left]
      have h_orth : ⟪e₀, (w : V)⟫_ℂ = 0 := K.inner_right_of_mem_orthogonal he₀_mem_K w.2
      have h_step : star μ₀ * ⟪e₀, T (w : V)⟫_ℂ = 0 := by
        calc
          star μ₀ * ⟪e₀, T (w : V)⟫_ℂ = ⟪μ₀ • e₀, T (w : V)⟫_ℂ := (inner_smul_left _ _ _).symm
          _ = ⟪T e₀, T (w : V)⟫_ℂ := by rw [hTe₀]
          _ = ⟪e₀, (w : V)⟫_ℂ := T.inner_map_map _ _
          _ = 0 := h_orth
      have h_inner : ⟪e₀, T (w : V)⟫_ℂ = 0 :=
        (mul_eq_zero.mp h_step).resolve_left (star_ne_zero.mpr hμ₀_ne)
      rw [h_inner, mul_zero]
    have hTsymm_mem_W : ∀ w : W, T.symm (w : V) ∈ W := by
      intro w
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_smul_left]
      have h_orth : ⟪e₀, (w : V)⟫_ℂ = 0 := K.inner_right_of_mem_orthogonal he₀_mem_K w.2
      have h_inner : ⟪e₀, T.symm (w : V)⟫_ℂ = 0 := by
        calc
          ⟪e₀, T.symm (w : V)⟫_ℂ = ⟪T e₀, T (T.symm (w : V))⟫_ℂ := (T.inner_map_map _ _).symm
          _ = ⟪μ₀ • e₀, (w : V)⟫_ℂ := by rw [hTe₀, T.apply_symm_apply]
          _ = star μ₀ * ⟪e₀, (w : V)⟫_ℂ := inner_smul_left _ _ _
          _ = 0 := by rw [h_orth, mul_zero]
      rw [h_inner, mul_zero]
    let T_W : W ≃ₗᵢ[ℂ] W :=
      { toLinearEquiv :=
          { toFun := fun w ↦ ⟨T (w : V), hT_mem_W w⟩
            map_add' := fun x y ↦ Subtype.ext (T.map_add _ _)
            map_smul' := fun c x ↦ Subtype.ext (T.map_smul _ _)
            invFun := fun w ↦ ⟨T.symm (w : V), hTsymm_mem_W w⟩
            left_inv := fun w ↦ Subtype.ext (T.symm_apply_apply _)
            right_inv := fun w ↦ Subtype.ext (T.apply_symm_apply _) }
        norm_map' := fun w ↦ T.norm_map (w : V) }
    have hfin_K : Module.finrank ℂ K = 1 := finrank_span_singleton he₀_ne
    have hfin_sum : Module.finrank ℂ K + Module.finrank ℂ W = Module.finrank ℂ V :=
      Submodule.finrank_add_finrank_orthogonal K
    have hfin_W : Module.finrank ℂ W = n := by omega
    obtain ⟨b_W, μ_W, hμ_W_norm, hTb_W⟩ := exists_orthonormalBasis_eigenvectors n hfin_W T_W
    let v_vec : Fin (n + 1) → V := Fin.cons e₀ (fun i ↦ (b_W i : V))
    have hv_orth : Orthonormal ℂ v_vec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [v_vec, inner_self_eq_norm_sq_to_K, he₀_norm]
      · simp only [v_vec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact K.inner_right_of_mem_orthogonal he₀_mem_K (b_W j').2
      · simp only [v_vec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
        rw [← inner_conj_symm, K.inner_right_of_mem_orthogonal he₀_mem_K (b_W i').2, map_zero]
      · simp only [v_vec, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp b_W.orthonormal) i' j'
    have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ V := by simp [hfin]
    have hsp : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range v_vec) :=
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
    let b : OrthonormalBasis (Fin (n + 1)) ℂ V := OrthonormalBasis.mk hv_orth hsp
    let μ : Fin (n + 1) → ℂ := Fin.cons μ₀ μ_W
    refine ⟨b, μ, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hμ₀_norm
      · exact hμ_W_norm i'
    · intro i
      have hbi : b i = v_vec i := congr_fun (OrthonormalBasis.coe_mk hv_orth hsp) i
      rw [hbi]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hTe₀
      · have hstep : T (b_W i' : V) = μ_W i' • (b_W i' : V) :=
          congr_arg Subtype.val (hTb_W i')
        simpa [v_vec, μ] using hstep

private noncomputable def unitaryMatrixToLIE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : ι, (U : Matrix ι ι ℂ) i j * x j)
      map_add' := fun x y ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  have hfy : ∀ (z : EuclideanSpace ℂ ι) (i : ι),
      (f z) i = ∑ j : ι, (U : Matrix ι ι ℂ) i j * z j := fun _ _ ↦ rfl
  have hinner : ∀ x y : EuclideanSpace ℂ ι, ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, hfy, map_sum, map_mul, starRingEnd_apply]
    calc
      ∑ i : ι, (∑ j : ι, (U : Matrix ι ι ℂ) i j * y j) *
          (∑ k : ι, star ((U : Matrix ι ι ℂ) i k) * star (x k))
        = ∑ j : ι, ∑ k : ι,
            ((∑ i : ι, star ((U : Matrix ι ι ℂ) i k) * (U : Matrix ι ι ℂ) i j) *
              (y j * star (x k))) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ j : ι, ∑ k : ι, ((if k = j then (1 : ℂ) else 0) * (y j * star (x k))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hgram := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff').mp U.2) k) j
            simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hgram
            rw [hgram]
      _ = ∑ j : ι, y j * star (x j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by simp
  (f.isometryOfInner hinner).toLinearIsometryEquiv rfl

/-- Spectral theorem for finite complex unitary matrices: every unitary matrix
`U ∈ Matrix.unitaryGroup ι ℂ` is unitarily diagonalizable by some `U_hat ∈ Matrix.unitaryGroup ι ℂ`
with unimodular eigenvalues `‖d j‖ = 1`. -/
theorem exists_unitary_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    ∃ (U_hat : Matrix.unitaryGroup ι ℂ) (d : ι → ℂ),
      (∀ j : ι, ‖d j‖ = 1) ∧
      (U_hat : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) * (U_hat : Matrix ι ι ℂ) =
        Matrix.diagonal d := by
  let b₀ := EuclideanSpace.basisFun ι ℂ
  let T := unitaryMatrixToLIE U
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨b_fin, μ_fin, hμ_norm, hTb_fin⟩ :=
    exists_orthonormalBasis_eigenvectors (Fintype.card ι) hfin T
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let b' : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b_fin.reindex e
  let d : ι → ℂ := fun j ↦ μ_fin (e.symm j)
  let U_hat_mat : Matrix ι ι ℂ := b₀.toBasis.toMatrix b'.toBasis
  have hU_hat_mem : U_hat_mat ∈ Matrix.unitaryGroup ι ℂ :=
    b₀.toMatrix_orthonormalBasis_mem_unitary b'
  refine ⟨⟨U_hat_mat, hU_hat_mem⟩, d, fun j ↦ hμ_norm (e.symm j), ?_⟩
  have h_mul : (U : Matrix ι ι ℂ) * U_hat_mat = U_hat_mat * Matrix.diagonal d := by
    ext j k
    have hTk : T (b' k) = d k • b' k := by
      simpa [b', d, OrthonormalBasis.reindex_apply] using hTb_fin (e.symm k)
    have hU_col : ∀ i : ι, U_hat_mat i k = (b' k) i := by
      intro i
      change (b₀.toBasis.repr (b' k)) i = (b' k).ofLp i
      simp [b₀]
    have hTk_coord : ((T (b' k)) j) = ∑ i : ι, (U : Matrix ι ι ℂ) j i * (b' k) i := rfl
    calc
      ((U : Matrix ι ι ℂ) * U_hat_mat) j k = ∑ i : ι, (U : Matrix ι ι ℂ) j i * U_hat_mat i k := by
          rw [Matrix.mul_apply]
      _ = ∑ i : ι, (U : Matrix ι ι ℂ) j i * (b' k) i := by simp_rw [hU_col]
      _ = (T (b' k)) j := hTk_coord.symm
      _ = (d k • b' k) j := by rw [hTk]
      _ = U_hat_mat j k * d k := by rw [PiLp.smul_apply, smul_eq_mul, hU_col, mul_comm]
      _ = (U_hat_mat * Matrix.diagonal d) j k := by simp [Matrix.mul_diagonal]
  have h_left_inv : U_hat_matᴴ * U_hat_mat = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hU_hat_mem
  calc
    U_hat_matᴴ * (U : Matrix ι ι ℂ) * U_hat_mat =
        U_hat_matᴴ * ((U : Matrix ι ι ℂ) * U_hat_mat) := Matrix.mul_assoc _ _ _
    _ = U_hat_matᴴ * (U_hat_mat * Matrix.diagonal d) := by rw [h_mul]
    _ = (U_hat_matᴴ * U_hat_mat) * Matrix.diagonal d := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal d := by rw [h_left_inv, Matrix.one_mul]

/-! ### 2. Column-Gram bound, Lemma 4.1, Proposition 4.1, and Corollary 4.1 -/

/-- The `(2N + 1) × (2N + 1)` finite-box truncation `(T_{jk})_{-N ≤ j, k ≤ N}` of a bounded
operator `T` on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
@[expose] noncomputable def truncMatrix (N : ℕ) (T : SeqL2 →L[ℂ] SeqL2) :
    Matrix (SymmBox N) (SymmBox N) ℂ :=
  Matrix.of fun j k ↦ seqMatrixEntry T j.1 k.1

@[simp, grind =]
lemma truncMatrix_apply (N : ℕ) (T : SeqL2 →L[ℂ] SeqL2) (j k : SymmBox N) :
    truncMatrix N T j k = seqMatrixEntry T j.1 k.1 := rfl

/-- Column-Gram error majorant $\varepsilon_{jk}$ from equation of Section 4.1:
$\varepsilon_{jk} = \frac{c^2 c_{\alpha-1} e^{-\beta|j-k|}}
{\langle j\rangle \langle k\rangle (N+1)^2 \langle j-k\rangle^{\alpha-1}}$. -/
noncomputable def blockGramBound (c : ℝ) (α N : ℕ) (β : ℝ) (j k : ℤ) : ℝ :=
  c ^ 2 * convConst ((α - 1 : ℕ) : ℝ) * Real.exp (-β * |(j - k : ℝ)|) /
    (japaneseBracket j * japaneseBracket k * (N + 1 : ℝ) ^ 2 *
      (japaneseBracket (j - k)) ^ (α - 1))

lemma blockGramBound_def (c : ℝ) (α N : ℕ) (β : ℝ) (j k : ℤ) :
    blockGramBound c α N β j k =
      c ^ 2 * convConst ((α - 1 : ℕ) : ℝ) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (N + 1 : ℝ) ^ 2 *
          (japaneseBracket (j - k)) ^ (α - 1)) := by rfl

lemma blockGramBound_nonneg (c : ℝ) (α N : ℕ) (β : ℝ) (j k : ℤ) :
    0 ≤ blockGramBound c α N β j k := by
  rw [blockGramBound_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg c) (convConst_nonneg _)) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (mul_nonneg (japaneseBracket_pos j).le (japaneseBracket_pos k).le)
      (sq_nonneg _)) (japaneseBracket_pow_pos _ _).le)

private lemma truncMatrix_conjTranspose_mul_eq_sub_tail (N : ℕ) (T : SeqL2 →L[ℂ] SeqL2)
    (hT : T ∈ unitary (SeqL2 →L[ℂ] SeqL2)) (j' j'' : SymmBox N) :
    ((truncMatrix N T)ᴴ * truncMatrix N T) j' j'' - (if j' = j'' then 1 else 0) =
      -∑' m : {m : ℤ // m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)},
        star (seqMatrixEntry T m.1 j'.1) * seqMatrixEntry T m.1 j''.1 := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h_unit : ContinuousLinearMap.adjoint T * T = 1 :=
    congr_arg Subtype.val (Unitary.star_mul_self ⟨T, hT⟩)
  have h_tsum :
      (∑' m : ℤ, star (seqMatrixEntry T m j'.1) * seqMatrixEntry T m j''.1) =
        if j' = j'' then 1 else 0 := by
    have h1 := congr_arg (fun S ↦ seqMatrixEntry S j'.1 j''.1) h_unit
    rw [seqMatrixEntry_mul, seqMatrixEntry_one] at h1
    simp_rw [seqMatrixEntry_adjoint] at h1
    simpa [Subtype.ext_iff] using h1
  have h_summable :
      Summable (fun m : ℤ ↦ star (seqMatrixEntry T m j'.1) * seqMatrixEntry T m j''.1) := by
    simpa [seqMatrixEntry_adjoint] using
      summable_seqMatrixEntry_comp (ContinuousLinearMap.adjoint T) T j'.1 j''.1
  have h_split := h_summable.sum_add_tsum_compl (s := s_N)
  have h_fin_eq :
      (∑ m ∈ s_N, star (seqMatrixEntry T m j'.1) * seqMatrixEntry T m j''.1) =
        ((truncMatrix N T)ᴴ * truncMatrix N T) j' j'' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, truncMatrix_apply]
    refine (Finset.sum_bij (fun (m : SymmBox N) _ ↦ m.1)
      (fun m _ ↦ Finset.mem_Icc.mpr (abs_le.mp m.2))
      (fun m₁ _ m₂ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, abs_le.mpr (Finset.mem_Icc.mp hm)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h_fin_eq, h_tsum] at h_split
  exact eq_neg_of_add_eq_zero_left (by linear_combination h_split)

/-- Column-Gram inner-product estimate: if `N_op` is unitary on
$\ell^2(\mathbb{Z}, \mathbb{C})$ and satisfies the remainder decay bound, then the
`(2N + 1) × (2N + 1)` truncation `W = truncMatrix N N_op` satisfies
`‖(Wᴴ * W) j' j'' - δ_{j'j''}‖ ≤ blockGramBound c α N β j'.1 j''.1`. -/
theorem norm_truncMatrix_gram_sub_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v h c : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 3 ≤ α) (hc : 0 ≤ c)
    (N_op : SeqL2 →L[ℂ] SeqL2) (hN_unit : N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2))
    (hN_rem : ∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    (N : ℕ) (j' j'' : SymmBox N) :
    ‖((truncMatrix N N_op)ᴴ * truncMatrix N N_op) j' j'' - if j' = j'' then 1 else 0‖ ≤
      blockGramBound c α N β j'.1 j''.1 := by
  rw [truncMatrix_conjTranspose_mul_eq_sub_tail N N_op hN_unit j' j'', norm_neg]
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hα2 : 2 ≤ α - 1 := by omega
  let majorant : ℤ → ℝ := fun m ↦
    (c ^ 2 / (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2)) *
      (Real.exp (-β * |(j'.1 - m : ℝ)| - β * |(m - j''.1 : ℝ)|) /
        ((japaneseBracket (j'.1 - m)) ^ (α - 1) * (japaneseBracket (m - j''.1)) ^ (α - 1)))
  have hmaj_sum : Summable majorant :=
    (summable_exp_japaneseBracket_pow hα2 hV.beta_nonneg j'.1 j''.1).mul_left _
  have h_ptwise : ∀ m : {m : ℤ // m ∉ s_N},
      ‖star (seqMatrixEntry N_op m.1 j'.1) * seqMatrixEntry N_op m.1 j''.1‖ ≤ majorant m.1 := by
    intro m
    have hm_gt : (N : ℤ) < |m.1| := by
      have hnot : ¬(|m.1| ≤ (N : ℤ)) := fun hle ↦ m.2 (Finset.mem_Icc.mpr (abs_le.mp hle))
      omega
    have hm_jb : (N + 1 : ℝ) ≤ japaneseBracket m.1 := by
      have hm_int : (N + 1 : ℤ) ≤ |m.1| := by omega
      have hm_real : (N + 1 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast hm_int
      linarith [japaneseBracket_def m.1]
    have hm_ne_j' : m.1 ≠ j'.1 := by
      have := j'.2; intro heq; rw [heq] at hm_gt; omega
    have hm_ne_neg_j' : m.1 ≠ -j'.1 := by
      have := j'.2; intro heq; rw [heq, abs_neg] at hm_gt; omega
    have hm_ne_j'' : m.1 ≠ j''.1 := by
      have := j''.2; intro heq; rw [heq] at hm_gt; omega
    have hm_ne_neg_j'' : m.1 ≠ -j''.1 := by
      have := j''.2; intro heq; rw [heq, abs_neg] at hm_gt; omega
    have h_entry_j' : seqMatrixEntry N_op m.1 j'.1 =
        seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) m.1 j'.1 := by
      simp [seqMatrixEntry_sub, hm_ne_j', hm_ne_neg_j']
    have h_entry_j'' : seqMatrixEntry N_op m.1 j''.1 =
        seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) m.1 j''.1 := by
      simp [seqMatrixEntry_sub, hm_ne_j'', hm_ne_neg_j'']
    have hb1 := h_entry_j' ▸ hN_rem m.1 j'.1
    have hb2 := h_entry_j'' ▸ hN_rem m.1 j''.1
    have h_comm1 : |(m.1 - j'.1 : ℝ)| = |(j'.1 - m.1 : ℝ)| := abs_sub_comm _ _
    have h_comm2 : japaneseBracket (m.1 - j'.1) = japaneseBracket (j'.1 - m.1) :=
      japaneseBracket_sub_comm m.1 j'.1
    rw [h_comm1, h_comm2] at hb1
    rw [norm_mul, norm_star]
    have hb1_nn : 0 ≤ c * Real.exp (-β * |(j'.1 - m.1 : ℝ)|) /
        (japaneseBracket m.1 * japaneseBracket j'.1 * (japaneseBracket (j'.1 - m.1)) ^ (α - 1)) :=
      div_nonneg (mul_nonneg hc (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
          (japaneseBracket_pow_pos _ _).le)
    refine (mul_le_mul hb1 hb2 (norm_nonneg _) hb1_nn).trans ?_
    have h_den_lhs_pos :
        0 < (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2) *
          ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) * (japaneseBracket (m.1 - j''.1)) ^ (α - 1)) :=
      mul_pos
        (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
        (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
    have h_den_le :
        (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2) *
          ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) * (japaneseBracket (m.1 - j''.1)) ^ (α - 1)) ≤
        (japaneseBracket m.1 * japaneseBracket j'.1 * (japaneseBracket (j'.1 - m.1)) ^ (α - 1)) *
          (japaneseBracket m.1 * japaneseBracket j''.1 *
            (japaneseBracket (m.1 - j''.1)) ^ (α - 1)) := by
      have hsq : (N + 1 : ℝ) ^ 2 ≤ (japaneseBracket m.1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_jb 2
      have hpos : 0 ≤ japaneseBracket j'.1 * japaneseBracket j''.1 *
          ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) * (japaneseBracket (m.1 - j''.1)) ^ (α - 1)) :=
        mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
          (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le)
      calc
        (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2) *
            ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) *
              (japaneseBracket (m.1 - j''.1)) ^ (α - 1))
          = ((N + 1 : ℝ) ^ 2) * (japaneseBracket j'.1 * japaneseBracket j''.1 *
              ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) *
                (japaneseBracket (m.1 - j''.1)) ^ (α - 1))) := by ring
        _ ≤ ((japaneseBracket m.1) ^ 2) * (japaneseBracket j'.1 * japaneseBracket j''.1 *
              ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) *
                (japaneseBracket (m.1 - j''.1)) ^ (α - 1))) :=
            mul_le_mul_of_nonneg_right hsq hpos
        _ = (japaneseBracket m.1 * japaneseBracket j'.1 *
              (japaneseBracket (j'.1 - m.1)) ^ (α - 1)) *
            (japaneseBracket m.1 * japaneseBracket j''.1 *
              (japaneseBracket (m.1 - j''.1)) ^ (α - 1)) := by ring
    have hexp_eq :
        Real.exp (-β * |(j'.1 - m.1 : ℝ)|) * Real.exp (-β * |(m.1 - j''.1 : ℝ)|) =
          Real.exp (-β * |(j'.1 - m.1 : ℝ)| - β * |(m.1 - j''.1 : ℝ)|) := by
      rw [← Real.exp_add]; ring_nf
    calc
      (c * Real.exp (-β * |(j'.1 - m.1 : ℝ)|) /
          (japaneseBracket m.1 * japaneseBracket j'.1 *
            (japaneseBracket (j'.1 - m.1)) ^ (α - 1))) *
        (c * Real.exp (-β * |(m.1 - j''.1 : ℝ)|) /
          (japaneseBracket m.1 * japaneseBracket j''.1 *
            (japaneseBracket (m.1 - j''.1)) ^ (α - 1)))
        = (c ^ 2 * Real.exp (-β * |(j'.1 - m.1 : ℝ)| - β * |(m.1 - j''.1 : ℝ)|)) /
            ((japaneseBracket m.1 * japaneseBracket j'.1 *
                (japaneseBracket (j'.1 - m.1)) ^ (α - 1)) *
              (japaneseBracket m.1 * japaneseBracket j''.1 *
                (japaneseBracket (m.1 - j''.1)) ^ (α - 1))) := by
            rw [div_mul_div_comm, ← hexp_eq]; ring
      _ ≤ (c ^ 2 * Real.exp (-β * |(j'.1 - m.1 : ℝ)| - β * |(m.1 - j''.1 : ℝ)|)) /
            ((japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2) *
              ((japaneseBracket (j'.1 - m.1)) ^ (α - 1) *
                (japaneseBracket (m.1 - j''.1)) ^ (α - 1))) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (sq_nonneg c) (Real.exp_pos _).le) h_den_lhs_pos h_den_le
      _ = majorant m.1 := by dsimp only [majorant]; rw [div_mul_div_comm]
  have hmaj_nn : ∀ m : ℤ, 0 ≤ majorant m := fun m ↦
    mul_nonneg
      (div_nonneg (sq_nonneg c)
        (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
          (by positivity)))
      (div_nonneg (Real.exp_pos _).le
        (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le))
  have h_sub_summable :
      Summable (fun m : {m : ℤ // m ∉ s_N} ↦
        star (seqMatrixEntry N_op m.1 j'.1) * seqMatrixEntry N_op m.1 j''.1) :=
    Summable.of_norm_bounded (hmaj_sum.subtype _) h_ptwise
  calc
    ‖∑' m : {m : ℤ // m ∉ s_N},
        star (seqMatrixEntry N_op m.1 j'.1) * seqMatrixEntry N_op m.1 j''.1‖
      ≤ ∑' m : {m : ℤ // m ∉ s_N},
          ‖star (seqMatrixEntry N_op m.1 j'.1) * seqMatrixEntry N_op m.1 j''.1‖ :=
        norm_tsum_le_tsum_norm h_sub_summable.norm
    _ ≤ ∑' m : {m : ℤ // m ∉ s_N}, majorant m.1 :=
        h_sub_summable.norm.tsum_le_tsum h_ptwise (hmaj_sum.subtype _)
    _ ≤ ∑' m : ℤ, majorant m :=
        Summable.tsum_subtype_le majorant {m : ℤ | m ∉ s_N} hmaj_nn hmaj_sum
    _ = (c ^ 2 / (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2)) *
          ∑' m : ℤ, Real.exp (-β * |(j'.1 - m : ℝ)| - β * |(m - j''.1 : ℝ)|) /
            ((japaneseBracket (j'.1 - m)) ^ (α - 1) * (japaneseBracket (m - j''.1)) ^ (α - 1)) :=
        tsum_mul_left
    _ ≤ (c ^ 2 / (japaneseBracket j'.1 * japaneseBracket j''.1 * (N + 1 : ℝ) ^ 2)) *
          (convConst ((α - 1 : ℕ) : ℝ) * Real.exp (-β * |(j'.1 - j''.1 : ℝ)|) /
            (japaneseBracket (j'.1 - j''.1)) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left
          (tsum_exp_japaneseBracket_pow_le hα2 hV.beta_nonneg j'.1 j''.1)
          (div_nonneg (sq_nonneg c)
            (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
              (by positivity)))
    _ = blockGramBound c α N β j'.1 j''.1 := by
        rw [blockGramBound_def, div_mul_div_comm]; ring

/-- Explicit threshold $N_0(c, \alpha)$ ensuring the sub-convolution, diagonal, and tail-sum
estimates for `blockGramBound` in Lemma 4.1 and Proposition 4.1. -/
noncomputable def blockApproxThreshold (c : ℝ) (α : ℕ) : ℕ :=
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  Nat.ceil (Real.sqrt (max (6 * K)
    (max (2 * K * convConst ((α - 1 : ℕ) : ℝ))
      (3 * K * (1 + 3 * convConst ((α - 1 : ℕ) : ℝ))))))

private lemma blockApproxThreshold_spec {c : ℝ} {α N : ℕ} (hN : blockApproxThreshold c α ≤ N) :
    let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
    6 * K ≤ (N + 1 : ℝ) ^ 2 ∧
    2 * K * convConst ((α - 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) ^ 2 ∧
    3 * K * (1 + 3 * convConst ((α - 1 : ℕ) : ℝ)) ≤ (N + 1 : ℝ) ^ 2 := by
  dsimp only
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  let M : ℝ := max (6 * K) (max (2 * K * convConst ((α - 1 : ℕ) : ℝ))
    (3 * K * (1 + 3 * convConst ((α - 1 : ℕ) : ℝ))))
  have hM0 : 0 ≤ M :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg c) (convConst_nonneg _)))
      (le_max_left _ _)
  have hN1 : Real.sqrt M ≤ (N + 1 : ℝ) := by
    have hceil : Real.sqrt M ≤ (N : ℝ) := (Nat.ceil_le).mp hN
    linarith
  have hM_le : M ≤ (N + 1 : ℝ) ^ 2 := by
    calc
      M = (Real.sqrt M) ^ 2 := (Real.sq_sqrt hM0).symm
      _ ≤ (N + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN1 2
  refine ⟨(le_max_left _ _).trans hM_le,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le⟩

/-- Lemma 4.1: for $N \ge N_0(c, \alpha)$, the column-Gram majorants
$\varepsilon_{jk} = \mathrm{blockGramBound}(c, \alpha, N, \beta, j, k)$ satisfy the discrete
sub-convolution inequality $\sum_{l = -N}^N \varepsilon_{jl} \varepsilon_{lk} \le
\frac{1}{2} \varepsilon_{jk}$. -/
theorem sum_blockGramBound_mul_le {c : ℝ} {α N : ℕ} {β : ℝ} (hα : 3 ≤ α) (hβ : 0 ≤ β)
    (hN : blockApproxThreshold c α ≤ N) (j k : SymmBox N) :
    ∑ l : SymmBox N, blockGramBound c α N β j.1 l.1 * blockGramBound c α N β l.1 k.1 ≤
      (1 / 2 : ℝ) * blockGramBound c α N β j.1 k.1 := by
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg c) (convConst_nonneg _)
  have hα2 : 2 ≤ α - 1 := by omega
  let term : ℤ → ℝ := fun l ↦
    Real.exp (-β * |(j.1 - l : ℝ)| - β * |(l - k.1 : ℝ)|) /
      ((japaneseBracket (j.1 - l)) ^ (α - 1) * (japaneseBracket (l - k.1)) ^ (α - 1))
  have hterm_nonneg : ∀ l : ℤ, 0 ≤ term l := fun l ↦
    div_nonneg (Real.exp_pos _).le
      (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le)
  have h_ptwise : ∀ l : SymmBox N,
      blockGramBound c α N β j.1 l.1 * blockGramBound c α N β l.1 k.1 ≤
        (K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4)) * term l.1 := by
    intro l
    rw [blockGramBound_def, blockGramBound_def]
    have hjb_sq : (1 : ℝ) ≤ (japaneseBracket l.1) ^ 2 := one_le_pow₀ (one_le_japaneseBracket l.1)
    have hexp_eq :
        Real.exp (-β * |(j.1 - l.1 : ℝ)|) * Real.exp (-β * |(l.1 - k.1 : ℝ)|) =
          Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|) := by
      rw [← Real.exp_add]; ring_nf
    have hden_pos :
        0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4 *
          ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
            (japaneseBracket (l.1 - k.1)) ^ (α - 1)) :=
      mul_pos
        (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
        (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
    calc
      (K * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
          (japaneseBracket j.1 * japaneseBracket l.1 * (N + 1 : ℝ) ^ 2 *
            (japaneseBracket (j.1 - l.1)) ^ (α - 1))) *
        (K * Real.exp (-β * |(l.1 - k.1 : ℝ)|) /
          (japaneseBracket l.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
            (japaneseBracket (l.1 - k.1)) ^ (α - 1)))
        = (K ^ 2 * Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|)) /
            ((japaneseBracket l.1) ^ 2 *
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4 *
                ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
                  (japaneseBracket (l.1 - k.1)) ^ (α - 1)))) := by
            rw [div_mul_div_comm, ← hexp_eq, sq]; ring
      _ ≤ (K ^ 2 * Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|)) /
            (1 * (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4 *
              ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
                (japaneseBracket (l.1 - k.1)) ^ (α - 1)))) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (sq_nonneg K) (Real.exp_pos _).le) (mul_pos zero_lt_one hden_pos)
              (mul_le_mul_of_nonneg_right hjb_sq hden_pos.le)
      _ = (K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4)) * term l.1 := by
            simp only [term]; field_simp [hden_pos.ne']
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h_sum_tsum : (∑ l : SymmBox N, term l.1) ≤ ∑' l : ℤ, term l := by
    have hsub : (∑ l : SymmBox N, term l.1) = ∑ l ∈ s_N, term l :=
      (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le]) term).symm
    rw [hsub]
    exact (summable_exp_japaneseBracket_pow hα2 hβ j.1 k.1).sum_le_tsum s_N
      (fun l _ ↦ hterm_nonneg l)
  have h_conv := tsum_exp_japaneseBracket_pow_le hα2 hβ j.1 k.1
  have h_thresh := (blockApproxThreshold_spec hN).2.1
  have hpref_nn : 0 ≤ K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4) :=
    div_nonneg (sq_nonneg K)
      (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
        (by positivity))
  calc
    ∑ l : SymmBox N, blockGramBound c α N β j.1 l.1 * blockGramBound c α N β l.1 k.1
      ≤ ∑ l : SymmBox N,
          (K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4)) * term l.1 :=
        Finset.sum_le_sum fun l _ ↦ h_ptwise l
    _ = (K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4)) *
          ∑ l : SymmBox N, term l.1 := (Finset.mul_sum _ _ _).symm
    _ ≤ (K ^ 2 / (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 4)) *
          (convConst ((α - 1 : ℕ) : ℝ) * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
            (japaneseBracket (j.1 - k.1)) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (h_sum_tsum.trans h_conv) hpref_nn
    _ = (K * convConst ((α - 1 : ℕ) : ℝ) / (N + 1 : ℝ) ^ 2) *
          blockGramBound c α N β j.1 k.1 := by
        have hNne : (N + 1 : ℝ) ≠ 0 := by positivity
        have hjb1 : japaneseBracket j.1 ≠ 0 := (japaneseBracket_pos _).ne'
        have hjb2 : japaneseBracket k.1 ≠ 0 := (japaneseBracket_pos _).ne'
        have hjb3 : (japaneseBracket (j.1 - k.1)) ^ (α - 1) ≠ 0 :=
          (japaneseBracket_pow_pos _ _).ne'
        rw [blockGramBound_def]
        field_simp [hNne, hjb1, hjb2, hjb3]
        dsimp only [K]; ring
    _ ≤ (1 / 2 : ℝ) * blockGramBound c α N β j.1 k.1 := by
        refine mul_le_mul_of_nonneg_right ?_ (blockGramBound_nonneg c α N β j.1 k.1)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

private lemma blockGramBound_diag_le {c : ℝ} {α N : ℕ} {β : ℝ}
    (hN : blockApproxThreshold c α ≤ N) (k : SymmBox N) :
    blockGramBound c α N β k.1 k.1 ≤ 1 / 6 := by
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg c) (convConst_nonneg _)
  have h_thresh := (blockApproxThreshold_spec hN).1
  rw [blockGramBound_def]
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one, japaneseBracket_zero, one_pow]
  have hjb : (1 : ℝ) ≤ (japaneseBracket k.1) ^ 2 := one_le_pow₀ (one_le_japaneseBracket k.1)
  calc
    K / (japaneseBracket k.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)
      ≤ K / (1 * (N + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left hK0 (by positivity)
          (by nlinarith [show (japaneseBracket k.1) ^ 2 =
            japaneseBracket k.1 * japaneseBracket k.1 by ring])
    _ = K / (N + 1 : ℝ) ^ 2 := by ring
    _ ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

private lemma tsum_inv_japaneseBracket_pow_le_convConst {n : ℕ} (hn : 2 ≤ n) :
    (∑' m : ℤ, 1 / (japaneseBracket m) ^ n) ≤ convConst (n : ℝ) := by
  rw [convConst_def]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + 1) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hsum_nonneg : 0 ≤ ∑' m : ℤ, 1 / (japaneseBracket m) ^ n :=
    tsum_nonneg fun m ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos m n).le
  simpa [Real.rpow_natCast] using le_mul_of_one_le_left hsum_nonneg h2

private lemma blockGramBound_tail_sum_le {c : ℝ} {α N : ℕ} {β : ℝ}
    (hα : 3 ≤ α) (hβ : 0 ≤ β) (hN : blockApproxThreshold c α ≤ N) (k : SymmBox N) :
    blockGramBound c α N β k.1 k.1 +
      ∑ j : SymmBox N,
        (if -|(k : ℤ)| ≤ (j : ℤ) ∧ (j : ℤ) < |(k : ℤ)| ∧ j ≠ k then
          2 * blockGramBound c α N β j.1 k.1 * (1 + blockGramBound c α N β j.1 j.1)
        else 0) ≤ 1 / 3 := by
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg c) (convConst_nonneg _)
  have hα2 : 2 ≤ α - 1 := by omega
  have h_ptwise : ∀ j : SymmBox N,
      blockGramBound c α N β j.1 k.1 ≤
        (K / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) := by
    intro j
    rw [blockGramBound_def]
    have hexp : Real.exp (-β * |(j.1 - k.1 : ℝ)|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (j.1 - k.1 : ℝ)])
    have hjb : (1 : ℝ) ≤ japaneseBracket j.1 * japaneseBracket k.1 :=
      one_le_mul_of_one_le_of_one_le (one_le_japaneseBracket j.1) (one_le_japaneseBracket k.1)
    have hden_rhs : 0 < 1 * (N + 1 : ℝ) ^ 2 * (japaneseBracket (j.1 - k.1)) ^ (α - 1) :=
      mul_pos (mul_pos zero_lt_one (by positivity)) (japaneseBracket_pow_pos _ _)
    calc
      K * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
          (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
            (japaneseBracket (j.1 - k.1)) ^ (α - 1))
        ≤ (K * 1) / (1 * (N + 1 : ℝ) ^ 2 * (japaneseBracket (j.1 - k.1)) ^ (α - 1)) :=
          div_le_div₀ (mul_nonneg hK0 zero_le_one)
            (mul_le_mul_of_nonneg_left hexp hK0) hden_rhs
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hjb (sq_nonneg _)) (japaneseBracket_pow_pos _ _).le)
      _ = (K / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) := by
          have hne_N : (N + 1 : ℝ) ≠ 0 := by positivity
          have hne_jb : (japaneseBracket (j.1 - k.1)) ^ (α - 1) ≠ 0 :=
            (japaneseBracket_pow_pos _ _).ne'
          field_simp [hne_N, hne_jb]
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h_sum_inv :
      (∑ j : SymmBox N, 1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) ≤
        convConst ((α - 1 : ℕ) : ℝ) := by
    have hsub : (∑ j : SymmBox N, 1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) =
        ∑ j ∈ s_N, 1 / (japaneseBracket (j - k.1)) ^ (α - 1) :=
      (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le])
        (fun j ↦ 1 / (japaneseBracket (j - k.1)) ^ (α - 1))).symm
    rw [hsub]
    have hsumm : Summable (fun j : ℤ ↦ 1 / (japaneseBracket (j - k.1)) ^ (α - 1)) :=
      (Equiv.subRight k.1).summable_iff.mpr (summable_inv_japaneseBracket_pow hα2)
    have htsum_eq : (∑' j : ℤ, 1 / (japaneseBracket (j - k.1)) ^ (α - 1)) =
        ∑' m : ℤ, 1 / (japaneseBracket m) ^ (α - 1) :=
      (Equiv.subRight k.1).tsum_eq (fun m ↦ 1 / (japaneseBracket m) ^ (α - 1))
    exact (hsumm.sum_le_tsum s_N fun _ _ ↦
        div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le).trans
      (htsum_eq ▸ tsum_inv_japaneseBracket_pow_le_convConst hα2)
  have h_tail :
      (∑ j : SymmBox N,
        if -|(k : ℤ)| ≤ (j : ℤ) ∧ (j : ℤ) < |(k : ℤ)| ∧ j ≠ k then
          2 * blockGramBound c α N β j.1 k.1 * (1 + blockGramBound c α N β j.1 j.1)
        else 0) ≤
        (K / (N + 1 : ℝ) ^ 2) * (3 * convConst ((α - 1 : ℕ) : ℝ)) := by
    calc
      (∑ j : SymmBox N,
          if -|(k : ℤ)| ≤ (j : ℤ) ∧ (j : ℤ) < |(k : ℤ)| ∧ j ≠ k then
            2 * blockGramBound c α N β j.1 k.1 * (1 + blockGramBound c α N β j.1 j.1)
          else 0)
        ≤ ∑ j : SymmBox N,
            2 * blockGramBound c α N β j.1 k.1 * (1 + blockGramBound c α N β j.1 j.1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (by positivity) (blockGramBound_nonneg _ _ _ _ _ _))
              (by linarith [blockGramBound_nonneg c α N β j.1 j.1])
      _ ≤ ∑ j : SymmBox N,
            3 * ((K / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := blockGramBound_diag_le (c := c) (α := α) (β := β) hN j
          have h2 := h_ptwise j
          have h3 := blockGramBound_nonneg c α N β j.1 k.1
          nlinarith
      _ = (K / (N + 1 : ℝ) ^ 2) *
            (3 * ∑ j : SymmBox N, 1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ (K / (N + 1 : ℝ) ^ 2) * (3 * convConst ((α - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sum_inv (by positivity))
            (by positivity)
  have hdiag_le : blockGramBound c α N β k.1 k.1 ≤ K / (N + 1 : ℝ) ^ 2 := by
    simpa [japaneseBracket_zero] using h_ptwise k
  have h_thresh := (blockApproxThreshold_spec hN).2.2
  calc
    blockGramBound c α N β k.1 k.1 +
        ∑ j : SymmBox N,
          (if -|(k : ℤ)| ≤ (j : ℤ) ∧ (j : ℤ) < |(k : ℤ)| ∧ j ≠ k then
            2 * blockGramBound c α N β j.1 k.1 * (1 + blockGramBound c α N β j.1 j.1)
          else 0)
      ≤ K / (N + 1 : ℝ) ^ 2 + (K / (N + 1 : ℝ) ^ 2) * (3 * convConst ((α - 1 : ℕ) : ℝ)) :=
        add_le_add hdiag_le h_tail
    _ = (3 * K * (1 + 3 * convConst ((α - 1 : ℕ) : ℝ))) / (3 * (N + 1 : ℝ) ^ 2) := by
        have hN_pos : (N + 1 : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hN_pos]
    _ ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- Proposition 4.1: for any sufficiently large $N \ge N_0(c, \alpha)$, the
`(2N + 1) × (2N + 1)` truncation `W = truncMatrix N N_op` admits a unitary approximation
`U ∈ Matrix.unitaryGroup (SymmBox N) ℂ` satisfying the outside-in column-weighted entrywise
estimate. -/
theorem exists_unitary_block_outsideIn {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v h c : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 3 ≤ α) (hc : 0 ≤ c)
    (N_op : SeqL2 →L[ℂ] SeqL2) (hN_unit : N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2))
    (hN_rem : ∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    {N : ℕ} (hN : blockApproxThreshold c α ≤ N) :
    ∃ U : Matrix.unitaryGroup (SymmBox N) ℂ,
      ∀ j k : SymmBox N,
        ‖(U : Matrix (SymmBox N) (SymmBox N) ℂ) j k - truncMatrix N N_op j k‖ ≤
          (4 * ∑ l : SymmBox N,
            if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) *
            ‖truncMatrix N N_op j k‖ +
          ∑ l : SymmBox N,
            if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
              4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖
            else 0 :=
  exists_unitary_outsideIn_approx N (truncMatrix N N_op)
    (fun j k ↦ blockGramBound c α N β j.1 k.1)
    (norm_truncMatrix_gram_sub_le hV hα hc N_op hN_unit hN_rem N)
    (sum_blockGramBound_mul_le hα hV.beta_nonneg hN)
    (blockGramBound_diag_le hN)
    (blockGramBound_tail_sum_le hα hV.beta_nonneg hN)

/-- Explicit constant $c_w(c_v, h, \alpha, c)$ governing the entrywise unitary approximation error
in Corollary 4.1. -/
noncomputable def blockApproxConst (c_v h c : ℝ) (α : ℕ) : ℝ :=
  let c_α1 : ℝ := convConst ((α - 1 : ℕ) : ℝ)
  let c_σ : ℝ := 16 * c ^ 2 * c_α1 * (c_α1 + convConst 2)
  let c_md : ℝ := 4 * Real.pi * c_v / h
  c_σ * (1 + c_md + c) + 4 * c ^ 2 * c_α1 * (1 + c_md * (2 : ℝ) ^ α + c * c_α1)

lemma blockApproxConst_nonneg {c_v h c : ℝ} (hc_v : 0 ≤ c_v) (hh : 0 < h) (hc : 0 ≤ c) (α : ℕ) :
    0 ≤ blockApproxConst c_v h c α := by
  dsimp only [blockApproxConst]
  have h1 : 0 ≤ convConst ((α - 1 : ℕ) : ℝ) := convConst_nonneg _
  have h2 : 0 ≤ convConst 2 := convConst_nonneg 2
  have h3 : 0 ≤ 4 * Real.pi * c_v / h := by positivity
  positivity

private lemma sigma_weight_bound {c : ℝ} {α N : ℕ} {β : ℝ} (hα : 3 ≤ α) (hβ : 0 ≤ β)
    (k : SymmBox N) :
    (4 * ∑ l : SymmBox N,
      if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) ≤
      (16 * c ^ 2 * convConst ((α - 1 : ℕ) : ℝ) *
        (convConst ((α - 1 : ℕ) : ℝ) + convConst 2)) /
        ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2) := by
  let K : ℝ := c ^ 2 * convConst ((α - 1 : ℕ) : ℝ)
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg c) (convConst_nonneg _)
  have hα2 : 2 ≤ α - 1 := by omega
  have h_ptwise : ∀ l : SymmBox N,
      (if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) ≤
        (4 * K / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
          (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) + 1 / (japaneseBracket l.1) ^ 2) := by
    intro l
    split_ifs with hlk
    · rw [blockGramBound_def]
      have hexp : Real.exp (-β * |(l.1 - k.1 : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (l.1 - k.1 : ℝ)])
      have h_num : K * Real.exp (-β * |(l.1 - k.1 : ℝ)|) ≤ K := by
        simpa using mul_le_mul_of_nonneg_left hexp hK0
      have h_inv_prod :
          1 / (japaneseBracket l.1 * japaneseBracket k.1 *
              (japaneseBracket (l.1 - k.1)) ^ (α - 1)) ≤
            (4 / (japaneseBracket k.1) ^ 2) *
              (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) +
                1 / (japaneseBracket l.1) ^ 2) := by
        by_cases hhalf : japaneseBracket k.1 ≤ 2 * japaneseBracket l.1
        · have h1 : 1 / japaneseBracket l.1 ≤ 2 / japaneseBracket k.1 := by
            rw [div_le_div_iff₀ (japaneseBracket_pos l.1) (japaneseBracket_pos k.1)]
            linarith
          calc
            1 / (japaneseBracket l.1 * japaneseBracket k.1 *
                (japaneseBracket (l.1 - k.1)) ^ (α - 1))
              = (1 / japaneseBracket l.1) * (1 / japaneseBracket k.1) *
                  (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) := by ring
            _ ≤ (2 / japaneseBracket k.1) * (1 / japaneseBracket k.1) *
                  (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1
                    (div_nonneg zero_le_one (japaneseBracket_pos _).le))
                  (div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le)
            _ ≤ (4 / (japaneseBracket k.1) ^ 2) *
                  (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) +
                    1 / (japaneseBracket l.1) ^ 2) := by
                have hnonneg1 : 0 ≤ 1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) :=
                  div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le
                have hnonneg2 : 0 ≤ 1 / (japaneseBracket l.1) ^ 2 :=
                  div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le
                have hnonneg3 : 0 ≤ 1 / (japaneseBracket k.1) ^ 2 :=
                  div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le
                calc
                  (2 / japaneseBracket k.1) * (1 / japaneseBracket k.1) *
                      (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1))
                    = 2 * (1 / (japaneseBracket k.1) ^ 2) *
                        (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) := by ring
                  _ ≤ 4 * (1 / (japaneseBracket k.1) ^ 2) *
                        (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) +
                          1 / (japaneseBracket l.1) ^ 2) := by nlinarith
                  _ = (4 / (japaneseBracket k.1) ^ 2) *
                        (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) +
                          1 / (japaneseBracket l.1) ^ 2) := by ring
        · push Not at hhalf
          have htri : japaneseBracket k.1 ≤ japaneseBracket l.1 + japaneseBracket (l.1 - k.1) := by
            have heq : k.1 = l.1 + (k.1 - l.1) := by ring
            rw [japaneseBracket_sub_comm l.1 k.1]
            conv_lhs => rw [heq]
            exact japaneseBracket_add_le l.1 (k.1 - l.1)
          have hdiff : japaneseBracket k.1 ≤ 2 * japaneseBracket (l.1 - k.1) := by linarith
          have hsq_diff : (japaneseBracket k.1) ^ 2 ≤ 4 * (japaneseBracket (l.1 - k.1)) ^ 2 := by
            nlinarith [japaneseBracket_pos k.1, japaneseBracket_pos (l.1 - k.1)]
          have hpow_diff : (japaneseBracket (l.1 - k.1)) ^ 2 ≤
              (japaneseBracket (l.1 - k.1)) ^ (α - 1) :=
            pow_le_pow_right₀ (one_le_japaneseBracket _) hα2
          have hjb_lk : japaneseBracket l.1 ≤ japaneseBracket k.1 :=
            japaneseBracket_mono_abs hlk
          have hsq_lk : (japaneseBracket l.1) ^ 2 ≤ japaneseBracket l.1 * japaneseBracket k.1 :=
            by nlinarith [japaneseBracket_pos l.1]
          have hden_rhs_pos : 0 < (japaneseBracket l.1) ^ 2 * ((japaneseBracket k.1) ^ 2 / 4) :=
            mul_pos (japaneseBracket_pow_pos _ 2)
              (div_pos (japaneseBracket_pow_pos _ 2) (by norm_num))
          calc
            1 / (japaneseBracket l.1 * japaneseBracket k.1 *
                (japaneseBracket (l.1 - k.1)) ^ (α - 1))
              ≤ 1 / ((japaneseBracket l.1) ^ 2 * ((japaneseBracket k.1) ^ 2 / 4)) := by
                refine div_le_div_of_nonneg_left zero_le_one hden_rhs_pos ?_
                have : (japaneseBracket k.1) ^ 2 / 4 ≤ (japaneseBracket (l.1 - k.1)) ^ (α - 1) :=
                  by linarith
                exact mul_le_mul hsq_lk this
                  (div_nonneg (japaneseBracket_pow_pos _ 2).le (by norm_num))
                  (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
            _ = (4 / (japaneseBracket k.1) ^ 2) * (1 / (japaneseBracket l.1) ^ 2) := by
                have hne1 : japaneseBracket k.1 ≠ 0 := japaneseBracket_ne_zero k.1
                have hne2 : japaneseBracket l.1 ≠ 0 := japaneseBracket_ne_zero l.1
                field_simp [hne1, hne2]
            _ ≤ (4 / (japaneseBracket k.1) ^ 2) *
                  (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) + 1 / (japaneseBracket l.1) ^ 2) :=
                mul_le_mul_of_nonneg_left (by
                  linarith [div_nonneg zero_le_one
                    (japaneseBracket_pow_pos (l.1 - k.1) (α - 1)).le])
                  (div_nonneg (by norm_num) (japaneseBracket_pow_pos _ 2).le)
      have hden_all :
          0 < japaneseBracket l.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
            (japaneseBracket (l.1 - k.1)) ^ (α - 1) :=
        mul_pos
          (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
          (japaneseBracket_pow_pos _ _)
      calc
        K * Real.exp (-β * |(l.1 - k.1 : ℝ)|) /
            (japaneseBracket l.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (l.1 - k.1)) ^ (α - 1))
          = (K * Real.exp (-β * |(l.1 - k.1 : ℝ)|) / (N + 1 : ℝ) ^ 2) *
              (1 / (japaneseBracket l.1 * japaneseBracket k.1 *
                (japaneseBracket (l.1 - k.1)) ^ (α - 1))) := by
              field_simp [hden_all.ne']
        _ ≤ (K / (N + 1 : ℝ) ^ 2) *
              ((4 / (japaneseBracket k.1) ^ 2) *
                (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) +
                  1 / (japaneseBracket l.1) ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right h_num (sq_nonneg _)) h_inv_prod
              (div_nonneg zero_le_one
                (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
                  (japaneseBracket_pow_pos _ _).le))
              (div_nonneg hK0 (sq_nonneg _))
        _ = (4 * K / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
              (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) + 1 / (japaneseBracket l.1) ^ 2) := by
            have hne_k : japaneseBracket k.1 ≠ 0 := japaneseBracket_ne_zero k.1
            have hne_N : (N + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne_k, hne_N]
    · exact mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hK0)
          (mul_nonneg (japaneseBracket_pow_pos _ 2).le (by positivity)))
        (add_nonneg (div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le)
          (div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le))
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsum1 :
      (∑ l : SymmBox N, 1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) ≤
        convConst ((α - 1 : ℕ) : ℝ) := by
    have hsub : (∑ l : SymmBox N, 1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) =
        ∑ l ∈ s_N, 1 / (japaneseBracket (l - k.1)) ^ (α - 1) :=
      (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le])
        (fun l ↦ 1 / (japaneseBracket (l - k.1)) ^ (α - 1))).symm
    rw [hsub]
    have hsumm : Summable (fun l : ℤ ↦ 1 / (japaneseBracket (l - k.1)) ^ (α - 1)) :=
      (Equiv.subRight k.1).summable_iff.mpr (summable_inv_japaneseBracket_pow hα2)
    have htsum_eq : (∑' l : ℤ, 1 / (japaneseBracket (l - k.1)) ^ (α - 1)) =
        ∑' m : ℤ, 1 / (japaneseBracket m) ^ (α - 1) :=
      (Equiv.subRight k.1).tsum_eq (fun m ↦ 1 / (japaneseBracket m) ^ (α - 1))
    exact (hsumm.sum_le_tsum s_N fun _ _ ↦
        div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le).trans
      (htsum_eq ▸ tsum_inv_japaneseBracket_pow_le_convConst hα2)
  have hsum2 : (∑ l : SymmBox N, 1 / (japaneseBracket l.1) ^ 2) ≤ convConst 2 := by
    have hsub : (∑ l : SymmBox N, 1 / (japaneseBracket l.1) ^ 2) =
        ∑ l ∈ s_N, 1 / (japaneseBracket l) ^ 2 :=
      (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le])
        (fun l ↦ 1 / (japaneseBracket l) ^ 2)).symm
    rw [hsub]
    exact ((summable_inv_japaneseBracket_pow le_rfl).sum_le_tsum s_N
      fun _ _ ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos _ _).le).trans
      (tsum_inv_japaneseBracket_pow_le_convConst le_rfl)
  calc
    4 * ∑ l : SymmBox N,
        (if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0)
      ≤ 4 * ∑ l : SymmBox N,
          (4 * K / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
            (1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1) + 1 / (japaneseBracket l.1) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ h_ptwise l) (by positivity)
    _ = (16 * K / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
          ((∑ l : SymmBox N, 1 / (japaneseBracket (l.1 - k.1)) ^ (α - 1)) +
            ∑ l : SymmBox N, 1 / (japaneseBracket l.1) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ (16 * K / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
          (convConst ((α - 1 : ℕ) : ℝ) + convConst 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2)
          (div_nonneg (mul_nonneg (by norm_num) hK0)
            (mul_nonneg (japaneseBracket_pow_pos _ 2).le (by positivity)))
    _ = (16 * c ^ 2 * convConst ((α - 1 : ℕ) : ℝ) *
          (convConst ((α - 1 : ℕ) : ℝ) + convConst 2)) /
          ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2) := by
        simp only [K]; ring

private lemma norm_seqMatrixEntry_monodromy_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v h c : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h)
    (_hα : 3 ≤ α) (N_op : SeqL2 →L[ℂ] SeqL2)
    (hN_rem : ∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    (j k : ℤ) :
    ‖seqMatrixEntry N_op j k‖ ≤
      (if j = k then 1 else 0) +
      (if j = -k then (4 * Real.pi * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket (j - k)) ^ α else 0) +
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hdecomp : seqMatrixEntry N_op j k =
      seqMatrixEntry (monodromyM0 h) j k + seqMatrixEntry (monodromyMd V hV h) j k +
        seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k := by
    simp [seqMatrixEntry_sub]
  have hm0 : ‖seqMatrixEntry (monodromyM0 h) j k‖ = if j = k then 1 else 0 := by
    rw [seqMatrixEntry_monodromyM0]
    split_ifs
    · have h1 : Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) =
          freePhase h (2 * Real.pi) k := by
        rw [freePhase_def]; norm_cast
      rw [h1, norm_freePhase hh]
    · simp
  have hmd : ‖seqMatrixEntry (monodromyMd V hV h) j k‖ ≤
      if j = -k then (4 * Real.pi * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket (j - k)) ^ α else 0 := by
    split_ifs with hjk
    · have h1 := norm_seqMatrixEntry_monodromyMdAt_le V hV hh (2 * Real.pi) j k
      rw [← monodromyMd_def, abs_of_pos Real.two_pi_pos] at h1
      refine h1.trans ?_
      refine div_le_div_of_nonneg_right ?_ (japaneseBracket_pow_pos _ α).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine div_le_div_of_nonneg_right ?_ hh.le
      nlinarith [Real.pi_pos, hV.cv_nonneg]
    · simp [seqMatrixEntry_monodromyMd, hjk]
  rw [hdecomp]
  calc
    ‖seqMatrixEntry (monodromyM0 h) j k + seqMatrixEntry (monodromyMd V hV h) j k +
        seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖
      ≤ ‖seqMatrixEntry (monodromyM0 h) j k + seqMatrixEntry (monodromyMd V hV h) j k‖ +
          ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ := norm_add_le _ _
    _ ≤ ‖seqMatrixEntry (monodromyM0 h) j k‖ + ‖seqMatrixEntry (monodromyMd V hV h) j k‖ +
          ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (if j = k then 1 else 0) +
          (if j = -k then (4 * Real.pi * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket (j - k)) ^ α else 0) +
          c * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) :=
        add_le_add (add_le_add (le_of_eq hm0) hmd) (hN_rem j k)

/-- Corollary 4.1: for $N \ge N_0(c, \alpha)$, the unitary approximation `U` from
Proposition 4.1 satisfies the uniform entrywise decay estimate
$\|U_{jk} - \mathcal{N}_{jk}\| \le \frac{c_w e^{-\beta|j-k|}}
{\langle j\rangle \langle k\rangle (N+1)^2 \langle j-k\rangle^{\alpha-1}}$. -/
theorem exists_unitary_block_approx {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v h c : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h)
    (hα : 3 ≤ α) (hc : 0 ≤ c)
    (N_op : SeqL2 →L[ℂ] SeqL2) (hN_unit : N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2))
    (hN_rem : ∀ j k : ℤ, ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      c * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    {N : ℕ} (hN : blockApproxThreshold c α ≤ N) :
    ∃ U : Matrix.unitaryGroup (SymmBox N) ℂ,
      ∀ j k : SymmBox N,
        ‖(U : Matrix (SymmBox N) (SymmBox N) ℂ) j k - seqMatrixEntry N_op j.1 k.1‖ ≤
          blockApproxConst c_v h c α * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
            (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (j.1 - k.1)) ^ (α - 1)) := by
  obtain ⟨U, hU⟩ := exists_unitary_block_outsideIn hV hα hc N_op hN_unit hN_rem hN
  refine ⟨U, fun j k ↦ ?_⟩
  let c_α1 : ℝ := convConst ((α - 1 : ℕ) : ℝ)
  let c_σ : ℝ := 16 * c ^ 2 * c_α1 * (c_α1 + convConst 2)
  let c_md : ℝ := 4 * Real.pi * c_v / h
  have hc_α1 : 0 ≤ c_α1 := convConst_nonneg _
  have hc_σ : 0 ≤ c_σ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hc_α1)
      (add_nonneg hc_α1 (convConst_nonneg 2))
  have hc_md : 0 ≤ c_md := div_nonneg (mul_nonneg (by positivity) hV.cv_nonneg) hh.le
  have hα2 : 2 ≤ α - 1 := by omega
  let W_wt : SymmBox N → SymmBox N → ℝ := fun a b ↦
    Real.exp (-β * |(a.1 - b.1 : ℝ)|) /
      (japaneseBracket a.1 * japaneseBracket b.1 * (N + 1 : ℝ) ^ 2 *
        (japaneseBracket (a.1 - b.1)) ^ (α - 1))
  have hW_wt_pos : ∀ a b : SymmBox N, 0 < W_wt a b := fun a b ↦
    div_pos (Real.exp_pos _)
      (mul_pos (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
        (japaneseBracket_pow_pos _ _))
  have h_sig :
      (4 * ∑ l : SymmBox N,
        if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) *
        ‖truncMatrix N N_op j k‖ ≤
        c_σ * (1 + c_md + c) * W_wt j k := by
    have h1 := sigma_weight_bound (c := c) (N := N) hα hV.beta_nonneg k
    have h2 := norm_seqMatrixEntry_monodromy_le hV hh hα N_op hN_rem j.1 k.1
    have hsig_nn : 0 ≤ c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2) :=
      div_nonneg hc_σ (mul_nonneg (japaneseBracket_pow_pos _ 2).le (by positivity))
    calc
      (4 * ∑ l : SymmBox N,
          if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) *
          ‖truncMatrix N N_op j k‖
        ≤ (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
            ((if j.1 = k.1 then 1 else 0) +
              (if j.1 = -k.1 then c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
                (japaneseBracket (j.1 - k.1)) ^ α else 0) +
              c * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
                (japaneseBracket j.1 * japaneseBracket k.1 *
                  (japaneseBracket (j.1 - k.1)) ^ (α - 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) hsig_nn
      _ = (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
            (if j.1 = k.1 then 1 else 0) +
          (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
            (if j.1 = -k.1 then c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
              (japaneseBracket (j.1 - k.1)) ^ α else 0) +
          (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
            (c * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
              (japaneseBracket j.1 * japaneseBracket k.1 *
                (japaneseBracket (j.1 - k.1)) ^ (α - 1))) := by ring
      _ ≤ c_σ * W_wt j k + c_σ * c_md * W_wt j k + c_σ * c * W_wt j k := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · split_ifs with hjk
            · have hjkeq : j = k := Subtype.ext hjk
              subst hjkeq
              simp only [W_wt, sub_self, abs_zero, mul_zero, Real.exp_zero, japaneseBracket_zero,
                one_pow, mul_one, sq]
              exact (div_eq_mul_one_div _ _).le
            · rw [mul_zero]
              exact mul_nonneg hc_σ (hW_wt_pos j k).le
          · split_ifs with hjk
            · have hjb : japaneseBracket j.1 = japaneseBracket k.1 := by
                rw [hjk, japaneseBracket_neg]
              have hpow : (japaneseBracket (j.1 - k.1)) ^ (α - 1) ≤
                  (japaneseBracket (j.1 - k.1)) ^ α :=
                pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
              have hnum_nn : 0 ≤ c_σ * c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|) :=
                mul_nonneg (mul_nonneg hc_σ hc_md) (Real.exp_pos _).le
              have hden_pos : 0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                  (japaneseBracket (j.1 - k.1)) ^ (α - 1) :=
                mul_pos
                  (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _))
                    (by positivity))
                  (japaneseBracket_pow_pos _ _)
              have hden_le :
                  japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                    (japaneseBracket (j.1 - k.1)) ^ (α - 1) ≤
                  japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                    (japaneseBracket (j.1 - k.1)) ^ α :=
                mul_le_mul_of_nonneg_left hpow
                  (mul_nonneg
                    (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
                    (by positivity))
              calc
                (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
                    (c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
                      (japaneseBracket (j.1 - k.1)) ^ α)
                  = (c_σ * c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
                      (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                        (japaneseBracket (j.1 - k.1)) ^ α) := by
                      rw [hjb, sq, div_mul_div_comm]; ring
                _ ≤ (c_σ * c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
                      (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                        (japaneseBracket (j.1 - k.1)) ^ (α - 1)) :=
                    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
                _ = c_σ * c_md * W_wt j k := by dsimp only [W_wt]; ring
            · rw [mul_zero]
              exact mul_nonneg (mul_nonneg hc_σ hc_md) (hW_wt_pos j k).le
          · have hsq : (1 : ℝ) ≤ (japaneseBracket k.1) ^ 2 :=
              one_le_pow₀ (one_le_japaneseBracket k.1)
            have hnum_nn : 0 ≤ c_σ * c * Real.exp (-β * |(j.1 - k.1 : ℝ)|) :=
              mul_nonneg (mul_nonneg hc_σ hc) (Real.exp_pos _).le
            have hden_pos : 0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                (japaneseBracket (j.1 - k.1)) ^ (α - 1) :=
              mul_pos
                (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
                (japaneseBracket_pow_pos _ _)
            calc
              (c_σ / ((japaneseBracket k.1) ^ 2 * (N + 1 : ℝ) ^ 2)) *
                  (c * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
                    (japaneseBracket j.1 * japaneseBracket k.1 *
                      (japaneseBracket (j.1 - k.1)) ^ (α - 1)))
                = (c_σ * c * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
                    ((japaneseBracket k.1) ^ 2 *
                      (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                        (japaneseBracket (j.1 - k.1)) ^ (α - 1))) := by
                    rw [div_mul_div_comm]; ring
              _ ≤ (c_σ * c * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
                    (1 * (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                      (japaneseBracket (j.1 - k.1)) ^ (α - 1))) :=
                  div_le_div_of_nonneg_left hnum_nn (mul_pos zero_lt_one hden_pos)
                    (mul_le_mul_of_nonneg_right hsq hden_pos.le)
              _ = c_σ * c * W_wt j k := by dsimp only [W_wt]; ring
      _ = c_σ * (1 + c_md + c) * W_wt j k := by ring
  have h_tail_1 :
      (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 * (if j.1 = l.1 then 1 else 0)) ≤
        4 * c ^ 2 * c_α1 * W_wt j k := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, blockGramBound_def]
      dsimp only [W_wt, c_α1]; ring_nf; exact le_rfl
    · intro l _ hlj
      have hne : j.1 ≠ l.1 := fun heq ↦ hlj (Subtype.ext heq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  let neg_j : SymmBox N := ⟨-j.1, by simpa [abs_neg] using j.2⟩
  have h_tail_2 :
      (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 *
        (if j.1 = -l.1 then c_md * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
          (japaneseBracket (j.1 - l.1)) ^ α else 0)) ≤
        4 * c ^ 2 * c_α1 * (c_md * (2 : ℝ) ^ α) * W_wt j k := by
    rw [Finset.sum_eq_single neg_j]
    · have h_eq_neg : j.1 = -neg_j.1 := by simp [neg_j]
      rw [show (if j.1 = -neg_j.1 then
          c_md * Real.exp (-β * |(j.1 - neg_j.1 : ℝ)|) /
            (japaneseBracket (j.1 - neg_j.1)) ^ α else 0) =
        c_md * Real.exp (-β * |(j.1 - neg_j.1 : ℝ)|) /
          (japaneseBracket (j.1 - neg_j.1)) ^ α by split_ifs; rfl]
      have hjb_neg : japaneseBracket neg_j.1 = japaneseBracket j.1 := by
        simp [neg_j]
      have hexp_tri :
          Real.exp (-β * |(neg_j.1 - k.1 : ℝ)|) * Real.exp (-β * |(j.1 - neg_j.1 : ℝ)|) ≤
            Real.exp (-β * |(j.1 - k.1 : ℝ)|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have habs : |(j.1 - k.1 : ℝ)| ≤ |(j.1 - neg_j.1 : ℝ)| + |(neg_j.1 - k.1 : ℝ)| := by
          rw [show (j.1 - k.1 : ℝ) = (j.1 - neg_j.1 : ℝ) + (neg_j.1 - k.1 : ℝ) by ring]
          exact abs_add_le _ _
        nlinarith [hV.beta_nonneg]
      have hsub_mul : japaneseBracket (j.1 - k.1) ≤
          japaneseBracket (j.1 - neg_j.1) * japaneseBracket (neg_j.1 - k.1) := by
        simpa [sub_add_sub_cancel] using
          japaneseBracket_add_le_mul (j.1 - neg_j.1) (neg_j.1 - k.1)
      have hpow_mul : (japaneseBracket (j.1 - k.1)) ^ (α - 1) ≤
          (japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) *
            (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (japaneseBracket_pos _).le hsub_mul (α - 1)
      have h_inv_le :
          1 / ((japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) *
            (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1)) ≤
          (2 : ℝ) ^ α / (japaneseBracket (j.1 - k.1)) ^ (α - 1) := by
        have h1 : 1 / ((japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) *
              (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1)) ≤
            1 / (japaneseBracket (j.1 - k.1)) ^ (α - 1) :=
          div_le_div_of_nonneg_left zero_le_one (japaneseBracket_pow_pos _ _) hpow_mul
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ α := one_le_pow₀ one_le_two
        exact h1.trans (div_le_div_of_nonneg_right h2 (japaneseBracket_pow_pos _ _).le)
      have h_pow_alpha : (japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) ≤
          (japaneseBracket (j.1 - neg_j.1)) ^ α :=
        pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
      have hden_jk : 0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 :=
        mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity)
      have hden_prod_pos :
          0 < (japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) *
            (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1) :=
        mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _)
      rw [blockGramBound_def, hjb_neg]
      calc
        4 * (c ^ 2 * c_α1 * Real.exp (-β * |(neg_j.1 - k.1 : ℝ)|) /
            (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1))) *
          (c_md * Real.exp (-β * |(j.1 - neg_j.1 : ℝ)|) /
            (japaneseBracket (j.1 - neg_j.1)) ^ α)
          = (4 * c ^ 2 * c_α1 * c_md *
              (Real.exp (-β * |(neg_j.1 - k.1 : ℝ)|) *
                Real.exp (-β * |(j.1 - neg_j.1 : ℝ)|))) /
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2) *
              (1 / ((japaneseBracket (j.1 - neg_j.1)) ^ α *
                (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1))) := by
              rw [mul_assoc 4, div_mul_div_comm, div_mul_div_comm]; ring
        _ ≤ (4 * c ^ 2 * c_α1 * c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2) *
              (1 / ((japaneseBracket (j.1 - neg_j.1)) ^ (α - 1) *
                (japaneseBracket (neg_j.1 - k.1)) ^ (α - 1))) := by
            refine mul_le_mul ?_ ?_ (div_nonneg zero_le_one
                (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le))
              (div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hden_jk.le)
            · exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_tri (by positivity)) hden_jk.le
            · exact div_le_div_of_nonneg_left zero_le_one hden_prod_pos
                (mul_le_mul_of_nonneg_right h_pow_alpha (japaneseBracket_pow_pos _ _).le)
        _ ≤ (4 * c ^ 2 * c_α1 * c_md * Real.exp (-β * |(j.1 - k.1 : ℝ)|)) /
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2) *
              ((2 : ℝ) ^ α / (japaneseBracket (j.1 - k.1)) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left h_inv_le
              (div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hden_jk.le)
        _ = 4 * c ^ 2 * c_α1 * (c_md * (2 : ℝ) ^ α) * W_wt j k := by
            dsimp only [W_wt]; rw [div_mul_div_comm]; ring
    · intro l _ hln
      have hne : j.1 ≠ -l.1 := fun heq ↦ hln (Subtype.ext (by dsimp only [neg_j]; omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ neg_j) hmem
  have h_tail_3 :
      (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 *
        (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
          (japaneseBracket j.1 * japaneseBracket l.1 *
            (japaneseBracket (j.1 - l.1)) ^ (α - 1)))) ≤
        4 * c ^ 2 * c_α1 * (c * c_α1) * W_wt j k := by
    let term : ℤ → ℝ := fun l ↦
      Real.exp (-β * |(j.1 - l : ℝ)| - β * |(l - k.1 : ℝ)|) /
        ((japaneseBracket (j.1 - l)) ^ (α - 1) * (japaneseBracket (l - k.1)) ^ (α - 1))
    have h_pt : ∀ l : SymmBox N,
        4 * blockGramBound c α N β l.1 k.1 *
          (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
            (japaneseBracket j.1 * japaneseBracket l.1 *
              (japaneseBracket (j.1 - l.1)) ^ (α - 1))) ≤
          (4 * c ^ 3 * c_α1 /
            (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)) * term l.1 := by
      intro l
      rw [blockGramBound_def]
      have hsq : (1 : ℝ) ≤ (japaneseBracket l.1) ^ 2 := one_le_pow₀ (one_le_japaneseBracket l.1)
      have hexp :
          Real.exp (-β * |(l.1 - k.1 : ℝ)|) * Real.exp (-β * |(j.1 - l.1 : ℝ)|) =
            Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|) := by
        rw [← Real.exp_add]; ring_nf
      have hden_pos :
          0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
            ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
              (japaneseBracket (l.1 - k.1)) ^ (α - 1)) :=
        mul_pos
          (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity))
          (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
      calc
        4 * (c ^ 2 * c_α1 * Real.exp (-β * |(l.1 - k.1 : ℝ)|) /
            (japaneseBracket l.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
              (japaneseBracket (l.1 - k.1)) ^ (α - 1))) *
          (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
            (japaneseBracket j.1 * japaneseBracket l.1 *
              (japaneseBracket (j.1 - l.1)) ^ (α - 1)))
          = (4 * c ^ 3 * c_α1 *
              Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|)) /
              ((japaneseBracket l.1) ^ 2 *
                (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                  ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
                    (japaneseBracket (l.1 - k.1)) ^ (α - 1)))) := by
              rw [mul_assoc 4, div_mul_div_comm, ← hexp, sq]
              ring
        _ ≤ (4 * c ^ 3 * c_α1 *
              Real.exp (-β * |(j.1 - l.1 : ℝ)| - β * |(l.1 - k.1 : ℝ)|)) /
              (1 * (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
                ((japaneseBracket (j.1 - l.1)) ^ (α - 1) *
                  (japaneseBracket (l.1 - k.1)) ^ (α - 1)))) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by positivity) (Real.exp_pos _).le) (mul_pos zero_lt_one hden_pos)
                (mul_le_mul_of_nonneg_right hsq hden_pos.le)
        _ = (4 * c ^ 3 * c_α1 /
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)) * term l.1 := by
              simp only [term]; field_simp [hden_pos.ne']
    let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hsum_le : (∑ l : SymmBox N, term l.1) ≤ ∑' l : ℤ, term l := by
      have hsub : (∑ l : SymmBox N, term l.1) = ∑ l ∈ s_N, term l :=
        (Finset.sum_subtype s_N (fun m ↦ by simp [s_N, abs_le]) term).symm
      rw [hsub]
      exact (summable_exp_japaneseBracket_pow hα2 hV.beta_nonneg j.1 k.1).sum_le_tsum s_N
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le)
    have hden_jk : 0 < japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 :=
      mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) (by positivity)
    calc
      ∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 *
          (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
            (japaneseBracket j.1 * japaneseBracket l.1 *
              (japaneseBracket (j.1 - l.1)) ^ (α - 1)))
        ≤ ∑ l : SymmBox N,
            (4 * c ^ 3 * c_α1 /
              (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)) * term l.1 :=
          Finset.sum_le_sum fun l _ ↦ h_pt l
      _ = (4 * c ^ 3 * c_α1 /
            (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)) *
            ∑ l : SymmBox N, term l.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * c ^ 3 * c_α1 /
            (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2)) *
            (c_α1 * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
              (japaneseBracket (j.1 - k.1)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (tsum_exp_japaneseBracket_pow_le hα2 hV.beta_nonneg j.1 k.1))
            (by positivity)
      _ = 4 * c ^ 2 * c_α1 * (c * c_α1) * W_wt j k := by
          dsimp only [W_wt]
          field_simp [hden_jk.ne', (japaneseBracket_pow_pos (j.1 - k.1) (α - 1)).ne']
  have h_tail_all :
      (∑ l : SymmBox N,
        if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
          4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖
        else 0) ≤
        4 * c ^ 2 * c_α1 * (1 + c_md * (2 : ℝ) ^ α + c * c_α1) * W_wt j k := by
    calc
      (∑ l : SymmBox N,
          if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
            4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖
          else 0)
        ≤ ∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (by positivity) (blockGramBound_nonneg _ _ _ _ _ _))
              (norm_nonneg _)
      _ ≤ ∑ l : SymmBox N,
            (4 * blockGramBound c α N β l.1 k.1 * (if j.1 = l.1 then 1 else 0) +
              4 * blockGramBound c α N β l.1 k.1 *
                (if j.1 = -l.1 then c_md * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                  (japaneseBracket (j.1 - l.1)) ^ α else 0) +
              4 * blockGramBound c α N β l.1 k.1 *
                (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                  (japaneseBracket j.1 * japaneseBracket l.1 *
                    (japaneseBracket (j.1 - l.1)) ^ (α - 1)))) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have h2 := norm_seqMatrixEntry_monodromy_le hV hh hα N_op hN_rem j.1 l.1
          have hnonneg : 0 ≤ 4 * blockGramBound c α N β l.1 k.1 :=
            mul_nonneg (by positivity) (blockGramBound_nonneg _ _ _ _ _ _)
          calc
            4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖
              ≤ 4 * blockGramBound c α N β l.1 k.1 *
                  ((if j.1 = l.1 then 1 else 0) +
                    (if j.1 = -l.1 then c_md * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                      (japaneseBracket (j.1 - l.1)) ^ α else 0) +
                    c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                      (japaneseBracket j.1 * japaneseBracket l.1 *
                        (japaneseBracket (j.1 - l.1)) ^ (α - 1))) :=
                mul_le_mul_of_nonneg_left h2 hnonneg
            _ = _ := by ring
      _ = (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 * (if j.1 = l.1 then 1 else 0)) +
            (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 *
              (if j.1 = -l.1 then c_md * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                (japaneseBracket (j.1 - l.1)) ^ α else 0)) +
            (∑ l : SymmBox N, 4 * blockGramBound c α N β l.1 k.1 *
              (c * Real.exp (-β * |(j.1 - l.1 : ℝ)|) /
                (japaneseBracket j.1 * japaneseBracket l.1 *
                  (japaneseBracket (j.1 - l.1)) ^ (α - 1)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 4 * c ^ 2 * c_α1 * W_wt j k +
            4 * c ^ 2 * c_α1 * (c_md * (2 : ℝ) ^ α) * W_wt j k +
            4 * c ^ 2 * c_α1 * (c * c_α1) * W_wt j k :=
          add_le_add (add_le_add h_tail_1 h_tail_2) h_tail_3
      _ = 4 * c ^ 2 * c_α1 * (1 + c_md * (2 : ℝ) ^ α + c * c_α1) * W_wt j k := by ring
  calc
    ‖(U : Matrix (SymmBox N) (SymmBox N) ℂ) j k - seqMatrixEntry N_op j.1 k.1‖
      ≤ (4 * ∑ l : SymmBox N,
          if |(l : ℤ)| ≤ |(k : ℤ)| then blockGramBound c α N β l.1 k.1 else 0) *
          ‖truncMatrix N N_op j k‖ +
        ∑ l : SymmBox N,
          if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
            4 * blockGramBound c α N β l.1 k.1 * ‖truncMatrix N N_op j l‖
          else 0 := hU j k
    _ ≤ c_σ * (1 + c_md + c) * W_wt j k +
          4 * c ^ 2 * c_α1 * (1 + c_md * (2 : ℝ) ^ α + c * c_α1) * W_wt j k :=
        add_le_add h_sig h_tail_all
    _ = blockApproxConst c_v h c α * Real.exp (-β * |(j.1 - k.1 : ℝ)|) /
          (japaneseBracket j.1 * japaneseBracket k.1 * (N + 1 : ℝ) ^ 2 *
            (japaneseBracket (j.1 - k.1)) ^ (α - 1)) := by
        dsimp only [blockApproxConst, W_wt, c_σ, c_md, c_α1]; ring

end Papers.arxiv_2404_06999
