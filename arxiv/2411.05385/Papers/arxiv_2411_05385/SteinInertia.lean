module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert J. Groenewald, Sanne ter Horst,
   Hugo J. Woerdeman, "Indefinite determinantal representations versus nonsingularities on the
   noncommutative d-torus", arXiv:2411.05385, https://arxiv.org/abs/2411.05385v1, DOI:
   https://doi.org/10.1016/j.laa.2025.04.024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05385.JContraction

/-!
# Stein Hermitian Inertia Invertibility and Structural $J$-Contractivity Equivalence

Proves Stein's Hermitian inertia invertibility theorem (`H - K H Kᴴ > 0` implies `IsUnit H` for
Hermitian `H`), $*$-congruence of invertible complex Hermitian matrices to diagonal signature
matrices, and the three-way characterization of matrices structurally similar to a strict
$J$-contraction via the Hermitian Stein subspace $\mathcal{W}_K$ and its orthogonal complement
$\mathcal{W}_K^\perp$.

## Main declarations

- `IsHermitian.isUnit_of_sub_conjTranspose_posDef`,
  `IsHermitian.exists_gl_mul_diagSignature_conjTranspose`: Stein's Hermitian inertia invertibility
  lemma and congruence of invertible Hermitian matrices to diagonal signature matrices.
- `tfae_exists_strictJContraction_hermSubspaceWK`,
  `exists_strictJContraction_iff_exists_mem_hermSubspaceWK_posDef`,
  `exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero`,
  `exists_isStructurallySimilar_strictJContraction_iff`,
  `tfae_isStructurallySimilar_strictJContraction`,
  `exists_strictJContraction_diagSignature_iff_blockDiagSignature`: equivalence of structural
  similarity to a strict $J$-contraction, $\mathcal{W}_K \cap \mathrm{PD} \neq \emptyset$,
  $\mathcal{W}_K^\perp \cap \mathrm{PSD} = \{0\}$, and block-diagonal signature generality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Sections 1–2:
- Line 147 (block-diagonal signature generality):
  `exists_strictJContraction_diagSignature_iff_blockDiagSignature`.
- Line 212 (Stein Hermitian inertia invertibility and spectral signature congruence):
  `IsHermitian.isUnit_of_sub_conjTranspose_posDef`,
  `IsHermitian.exists_gl_mul_diagSignature_conjTranspose`.
- `\label{P:Wequiv}` (lines 197–215): `tfae_exists_strictJContraction_hermSubspaceWK`,
  `exists_strictJContraction_iff_exists_mem_hermSubspaceWK_posDef`,
  `exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero`,
  `tfae_isStructurallySimilar_strictJContraction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. Stein's Hermitian Inertia Invertibility Lemma and Diagonal-Signature Congruence -/

section SteinInertia

private def coordSubmodule {n : Type*} (s : Finset n) : Submodule ℂ (n → ℂ) where
  carrier := {x : n → ℂ | ∀ i : n, i ∉ s → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c _ hx i hi := by simp [hx i hi]

private def coordSubmoduleEquiv {n : Type*} [DecidableEq n] (s : Finset n) :
    (s → ℂ) ≃ₗ[ℂ] coordSubmodule s where
  toFun f := ⟨fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0, fun i hi ↦ by simp [hi]⟩
  map_add' f g := by ext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c f := by ext i; by_cases hi : i ∈ s <;> simp [hi]
  invFun x j := x.1 j.1
  left_inv f := by ext ⟨i, hi⟩; simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, x.2 i hi]

private lemma finrank_coordSubmodule {n : Type*} (s : Finset n) :
    Module.finrank ℂ (coordSubmodule s) = s.card := by
  classical
  rw [(coordSubmoduleEquiv s).symm.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma re_dotProduct_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (ev : n → ℝ) (x : n → ℂ) :
    (star x ⬝ᵥ (Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ x)).re =
      ∑ i : n, ev i * Complex.normSq (x i) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  have hmul : star (x i) * ((ev i : ℂ) * x i) = (ev i : ℂ) * (star (x i) * x i) := by ring
  rw [hmul, hnorm, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- **Stein's Hermitian inertia invertibility theorem**: if `H` is a complex `n × n` Hermitian
matrix such that `H - K * H * Kᴴ` is positive definite for some `K : Matrix n n ℂ`, then `H` is
invertible (`IsUnit H`). -/
theorem IsHermitian.isUnit_of_sub_conjTranspose_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hpos : (H - K * H * Kᴴ).PosDef) : IsUnit H := by
  by_contra hnot
  let ev : n → ℝ := hH.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (ev i : ℂ))
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : Uᴴ * U = 1 := (hH.eigenvectorUnitary).2.1
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hH_spec : H = U * D * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  have hdet0 : H.det = 0 := by
    rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot
  rw [hH.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet0
  obtain ⟨i₀, -, hi₀⟩ := hdet0
  have hev0 : ev i₀ = 0 := Complex.ofReal_eq_zero.mp hi₀
  let K' : Matrix n n ℂ := Uᴴ * K * U
  have hconj : Uᴴ * (H - K * H * Kᴴ) * U = D - K' * D * K'ᴴ := by
    have h1 : Uᴴ * H * U = D := by
      rw [hH_spec, ← Matrix.mul_assoc Uᴴ (U * D) Uᴴ, ← Matrix.mul_assoc Uᴴ U D, hU_mul,
        Matrix.one_mul, Matrix.mul_assoc D Uᴴ U, hU_mul, Matrix.mul_one]
    have h2 : Uᴴ * (K * H * Kᴴ) * U = K' * D * K'ᴴ := by
      dsimp only [K']
      rw [hH_spec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  have hDpos : (D - K' * D * K'ᴴ).PosDef := by
    rw [← hconj, ← Matrix.star_eq_conjTranspose U]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit |>.mpr hpos
  let S_neg : Finset n := Finset.univ.filter (fun i ↦ ev i ≤ 0)
  let S_pos : Finset n := Finset.univ.filter (fun i ↦ 0 ≤ ev i)
  have hcard : Fintype.card n + 1 ≤ S_neg.card + S_pos.card := by
    have hunion : S_neg ∪ S_pos = Finset.univ := by
      ext i; simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact le_total (ev i) 0
    have hinter : 1 ≤ (S_neg ∩ S_pos).card := Finset.card_pos.mpr
      ⟨i₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev0.le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev0.ge⟩⟩⟩
    have hsum := Finset.card_union_add_card_inter S_neg S_pos
    rw [hunion, Finset.card_univ] at hsum
    omega
  have hV_nonpos {x : n → ℂ} (hx : x ∈ coordSubmodule S_neg) : (star x ⬝ᵥ (D *ᵥ x)).re ≤ 0 := by
    rw [re_dotProduct_diagonal_ofReal]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i ∈ S_neg
    · exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2 (Complex.normSq_nonneg _)
    · rw [hx i hi, map_zero, mul_zero]
  have hW_nonneg {y : n → ℂ} (hy : y ∈ coordSubmodule S_pos) : 0 ≤ (star y ⬝ᵥ (D *ᵥ y)).re := by
    rw [re_dotProduct_diagonal_ofReal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : i ∈ S_pos
    · exact mul_nonneg (Finset.mem_filter.mp hi).2 (Complex.normSq_nonneg _)
    · rw [hy i hi, map_zero, mul_zero]
  let T : (n → ℂ) →ₗ[ℂ] (n → ℂ) := Matrix.mulVecLin K'ᴴ
  have hT_neg {x : n → ℂ} (hx : x ∈ coordSubmodule S_neg) (hx0 : x ≠ 0) :
      (star (T x) ⬝ᵥ (D *ᵥ (T x))).re < 0 := by
    have hlt := IsStrictJContraction.re_dotProduct_mulVec_lt hDpos hx0
    exact lt_of_lt_of_le hlt (hV_nonpos hx)
  have hT_inj : Function.Injective (T.domRestrict (coordSubmodule S_neg)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hlt := hT_neg x.2 (fun h0 ↦ hx0 (Subtype.ext h0))
    have hTx : T x.1 = 0 := hx
    rw [hTx, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re] at hlt
    exact lt_irrefl 0 hlt
  have hmap_finrank : Module.finrank ℂ ((coordSubmodule S_neg).map T) = S_neg.card := by
    have hrng : (coordSubmodule S_neg).map T =
        LinearMap.range (T.domRestrict (coordSubmodule S_neg)) := by
      ext y; simp
    rw [hrng, LinearMap.finrank_range_of_inj hT_inj, finrank_coordSubmodule]
  have hinf : (coordSubmodule S_neg).map T ⊓ coordSubmodule S_pos = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    by_contra hy0
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [h0, map_zero])
    exact not_lt_of_ge (hW_nonneg hy) (hT_neg hx hx0)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    ((coordSubmodule S_neg).map T) (coordSubmodule S_pos)
  rw [hmap_finrank, finrank_coordSubmodule, hinf, finrank_bot, add_zero] at hdim
  have hsup_le : Module.finrank ℂ
      (((coordSubmodule S_neg).map T ⊔ coordSubmodule S_pos : Submodule ℂ (n → ℂ))) ≤
      Fintype.card n := by
    simpa only [Module.finrank_pi] using
      Submodule.finrank_le ((coordSubmodule S_neg).map T ⊔ coordSubmodule S_pos)
  omega

/-- Every invertible complex Hermitian matrix `H` is `*`-congruent to a diagonal signature matrix:
`H = S * J * Sᴴ` for some `S : Matrix.GeneralLinearGroup n ℂ` and `J : Matrix n n ℂ` with
`IsDiagSignature J`. -/
theorem IsHermitian.exists_gl_mul_diagSignature_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (hunit : IsUnit H) :
    ∃ (S : Matrix.GeneralLinearGroup n ℂ) (J : Matrix n n ℂ),
      IsDiagSignature J ∧ H = (S : Matrix n n ℂ) * J * (S : Matrix n n ℂ)ᴴ := by
  let ev : n → ℝ := hH.eigenvalues
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : U * Uᴴ = 1 := (hH.eigenvectorUnitary).2.2
  have hU_mul' : Uᴴ * U = 1 := (hH.eigenvectorUnitary).2.1
  have hdet_ne : H.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det H).mp hunit)
  rw [hH.det_eq_prod_eigenvalues] at hdet_ne
  have hev_ne (i : n) : ev i ≠ 0 := fun h0 ↦
    hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) (Complex.ofReal_eq_zero.mpr h0))
  let r : n → ℝ := fun i ↦ √(|ev i|)
  have hr_ne (i : n) : (r i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hev_ne i))).ne'
  let s : n → ℂ := fun i ↦ if 0 < ev i then 1 else -1
  let D_sqrt : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (r i : ℂ))
  let D_inv : Matrix n n ℂ := Matrix.diagonal (fun i ↦ ((r i : ℂ))⁻¹)
  have hD_mul : D_sqrt * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hr_ne i)
  have hD_mul' : D_inv * D_sqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hr_ne i)
  let S : Matrix.GeneralLinearGroup n ℂ := Units.mk (U * D_sqrt) (D_inv * Uᴴ)
    (by calc (U * D_sqrt) * (D_inv * Uᴴ) = U * (D_sqrt * D_inv) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_mul, Matrix.mul_one, hU_mul])
    (by calc (D_inv * Uᴴ) * (U * D_sqrt) = D_inv * (Uᴴ * U) * D_sqrt := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU_mul', Matrix.mul_one, hD_mul'])
  refine ⟨S, Matrix.diagonal s, isDiagSignature_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
  · by_cases h : 0 < ev i <;> simp [s, h]
  · have hD_herm : D_sqrtᴴ = D_sqrt := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
    have hmid : D_sqrt * Matrix.diagonal s * D_sqrt =
        Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      have hrr : (r i : ℂ) * (r i : ℂ) = ((|ev i| : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
      by_cases hpos : 0 < ev i
      · simp [s, hpos, hrr, abs_of_pos hpos]
      · have hneg : ev i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hev_ne i)
        have hcalc : (r i : ℂ) * (-1 : ℂ) * (r i : ℂ) = -((r i : ℂ) * (r i : ℂ)) := by ring
        simp only [s, hpos, ↓reduceIte, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        rw [hcalc, hrr, abs_of_neg hneg, Complex.ofReal_neg, neg_neg]
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    change H = (U * D_sqrt) * Matrix.diagonal s * (U * D_sqrt)ᴴ
    rw [Matrix.conjTranspose_mul, hD_herm]
    calc H = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := hspec
      _ = U * (D_sqrt * Matrix.diagonal s * D_sqrt) * Uᴴ := by rw [hmid]
      _ = (U * D_sqrt) * Matrix.diagonal s * (D_sqrt * Uᴴ) := by simp only [Matrix.mul_assoc]

end SteinInertia

/-! ### 2. Structural $J$-Contractivity and the Hermitian Stein Subspace $\mathcal{W}_K$ -/

section PropositionWequiv

variable {d N : ℕ} {n : Fin d → ℕ}

private lemma blockDiagMatrix_diagBlock_of_isDiag (hn : N = ∑ j : Fin d, n j)
    {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsDiag) :
    BlockScalar.blockDiagMatrix (partEquiv hn) (diagBlock hn J) = J := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := (partEquiv hn).surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (partEquiv hn).surjective y
  by_cases hij : i = j
  · subst hij; simp
  · rw [BlockScalar.blockDiagMatrix_apply_ne (partEquiv hn) _ hij]
    have hne : partEquiv hn ⟨i, a⟩ ≠ partEquiv hn ⟨j, b⟩ :=
      fun h ↦ hij (Sigma.mk.inj ((partEquiv hn).injective h)).1
    exact (hJ hne).symm

private lemma matrix_conj_stein_eq {A B J K : Matrix (Fin N) (Fin N) ℂ} (hAB : A * B = 1) :
    A * (J - (B * K * A) * J * (B * K * A)ᴴ) * Aᴴ =
      (A * J * Aᴴ) - K * (A * J * Aᴴ) * Kᴴ := by
  have hBA' : Bᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAB, Matrix.conjTranspose_one]
  have hleft : A * (B * K * A) = K * A := by
    rw [← Matrix.mul_assoc A (B * K) A, ← Matrix.mul_assoc A B K, hAB, Matrix.one_mul]
  have hright : (Aᴴ * (Kᴴ * Bᴴ)) * Aᴴ = Aᴴ * Kᴴ := by
    rw [Matrix.mul_assoc Aᴴ (Kᴴ * Bᴴ) Aᴴ, Matrix.mul_assoc Kᴴ Bᴴ Aᴴ, hBA', Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  congr 1
  rw [← Matrix.mul_assoc A ((B * K * A) * J) (Aᴴ * (Kᴴ * Bᴴ)),
    ← Matrix.mul_assoc A (B * K * A) J, hleft,
    Matrix.mul_assoc (K * A * J) (Aᴴ * (Kᴴ * Bᴴ)) Aᴴ, hright,
    Matrix.mul_assoc K A J, Matrix.mul_assoc K (A * J) (Aᴴ * Kᴴ),
    ← Matrix.mul_assoc (A * J) Aᴴ Kᴴ, ← Matrix.mul_assoc K (A * J * Aᴴ) Kᴴ]

private lemma gl_conj_stein_eq (G : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (J K : Matrix (Fin N) (Fin N) ℂ) :
    (G : Matrix (Fin N) (Fin N) ℂ) *
        (J - (((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
            (G : Matrix (Fin N) (Fin N) ℂ)) * J *
          (((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
            (G : Matrix (Fin N) (Fin N) ℂ))ᴴ) *
        (G : Matrix (Fin N) (Fin N) ℂ)ᴴ =
      ((G : Matrix (Fin N) (Fin N) ℂ) * J * (G : Matrix (Fin N) (Fin N) ℂ)ᴴ) -
        K * ((G : Matrix (Fin N) (Fin N) ℂ) * J * (G : Matrix (Fin N) (Fin N) ℂ)ᴴ) * Kᴴ :=
  matrix_conj_stein_eq (Units.mul_inv G)

private lemma exists_mem_hermSubspaceWK_posDef_of_blockDiagSignature
    (hn : N = ∑ j : Fin d, n j) {K : Matrix (Fin N) (Fin N) ℂ}
    (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ}
    (hJ : ∀ j : Fin d, IsSignatureMatrix (J j))
    (hK : IsStrictJContraction (BlockScalar.blockDiagMatrix (partEquiv hn) J)
      ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
          Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
        (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ))) :
    ∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef := by
  let G := BlockScalar.blockDiagGLHom (partEquiv hn) S
  let H : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ :=
    fun j ↦ (S j : Matrix _ _ ℂ) * J j * (S j : Matrix _ _ ℂ)ᴴ
  have hHerm (j : Fin d) : (H j).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ (IsSignatureMatrix.isHermitian (hJ j))
  have hH_blk : BlockScalar.blockDiagMatrix (partEquiv hn) H =
      (G : Matrix (Fin N) (Fin N) ℂ) * BlockScalar.blockDiagMatrix (partEquiv hn) J *
        (G : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    dsimp only [G, H]
    rw [BlockScalar.coe_blockDiagGLHom, BlockScalar.blockDiagMatrix_conjTranspose,
      ← BlockScalar.blockDiagMatrix_mul, ← BlockScalar.blockDiagMatrix_mul]
  let W : HermFrobenius (Fin N) :=
    hermBlockSteinMap hn K (fun j ↦ HermFrobenius.ofIsHermitian (H j) (hHerm j))
  refine ⟨W, ⟨fun j ↦ HermFrobenius.ofIsHermitian (H j) (hHerm j), rfl⟩, ?_⟩
  have hW : W.toMatrix =
      BlockScalar.blockDiagMatrix (partEquiv hn) H -
        K * BlockScalar.blockDiagMatrix (partEquiv hn) H * Kᴴ := by
    simp [W]
  rw [hW, hH_blk, ← gl_conj_stein_eq G (BlockScalar.blockDiagMatrix (partEquiv hn) J) K,
    ← Matrix.star_eq_conjTranspose (G : Matrix (Fin N) (Fin N) ℂ)]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff G.isUnit).mpr hK

private lemma exists_diagSignature_of_exists_mem_hermSubspaceWK_posDef
    (hn : N = ∑ j : Fin d, n j) {K : Matrix (Fin N) (Fin N) ℂ}
    (hW : ∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef) :
    ∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
      (J : Matrix (Fin N) (Fin N) ℂ),
      IsDiagSignature J ∧
        IsStrictJContraction J
          ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
              Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
            (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ)) := by
  obtain ⟨W, hWmem, hWpos⟩ := hW
  obtain ⟨H, hHerm, hWeq⟩ := (mem_hermSubspaceWK_iff_exists_isHermitian hn K).mp hWmem
  rw [hWeq] at hWpos
  have hH_herm : (BlockScalar.blockDiagMatrix (partEquiv hn) H).IsHermitian := by
    rw [Matrix.IsHermitian, BlockScalar.blockDiagMatrix_conjTranspose]
    congr 1; funext j; exact (hHerm j).eq
  have hH_unit : ∀ j : Fin d, IsUnit (H j) :=
    (isUnit_blockDiagMatrix_iff (partEquiv hn)).mp
      (IsHermitian.isUnit_of_sub_conjTranspose_posDef hH_herm hWpos)
  choose S J hJ hHJ using fun j ↦
    IsHermitian.exists_gl_mul_diagSignature_conjTranspose (hHerm j) (hH_unit j)
  let G := BlockScalar.blockDiagGLHom (partEquiv hn) S
  let J_mat := BlockScalar.blockDiagMatrix (partEquiv hn) J
  have hH_blk : BlockScalar.blockDiagMatrix (partEquiv hn) H =
      (G : Matrix (Fin N) (Fin N) ℂ) * J_mat * (G : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    dsimp only [G, J_mat]
    rw [BlockScalar.coe_blockDiagGLHom, BlockScalar.blockDiagMatrix_conjTranspose,
      ← BlockScalar.blockDiagMatrix_mul, ← BlockScalar.blockDiagMatrix_mul]
    congr 1; funext j; exact hHJ j
  refine ⟨S, J_mat, IsDiagSignature.blockDiagMatrix (partEquiv hn) hJ, ?_⟩
  rw [isStrictJContraction_iff]
  refine (Matrix.IsUnit.posDef_star_right_conjugate_iff G.isUnit).mp ?_
  rw [Matrix.star_eq_conjTranspose, gl_conj_stein_eq G J_mat K, ← hH_blk]
  exact hWpos

/-- Three-way characterization of structural similarity to a strict $J$-contraction along an
ordered partition `hn : N = ∑ j : Fin d, n j`:
1. There exist invertible diagonal blocks $S_j \in \mathrm{GL}_{n_j}(\mathbb{C})$ and a diagonal
   signature matrix $J$ such that $(\bigoplus_j S_j)^{-1} K (\bigoplus_j S_j)$ is a strict
   $J$-contraction.
2. The Hermitian Stein subspace $\mathcal{W}_K$ contains a positive definite matrix.
3. Every positive semidefinite matrix in $\mathcal{W}_K^\perp$ is zero. -/
theorem tfae_exists_strictJContraction_hermSubspaceWK (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    List.TFAE
      [∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
          (J : Matrix (Fin N) (Fin N) ℂ),
          IsDiagSignature J ∧
            IsStrictJContraction J
              ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                  Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
                (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ)),
        ∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef,
        ∀ L ∈ (hermSubspaceWK hn K)ᗮ, L.toMatrix.PosSemidef → L = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨S, J, hJ, hK⟩
    have hblk := blockDiagMatrix_diagBlock_of_isDiag hn (IsDiagSignature.isDiag hJ)
    have hJblk : ∀ j : Fin d, IsSignatureMatrix (diagBlock hn J j) :=
      (isSignatureMatrix_blockDiagMatrix_iff (partEquiv hn)).mp
        (hblk.symm ▸ IsDiagSignature.isSignatureMatrix hJ)
    exact exists_mem_hermSubspaceWK_posDef_of_blockDiagSignature hn S hJblk (hblk.symm ▸ hK)
  tfae_have 2 → 1 := exists_diagSignature_of_exists_mem_hermSubspaceWK_posDef hn
  tfae_have 2 ↔ 3 := exists_mem_hermSubspaceWK_posDef_iff hn K
  tfae_finish

/-- A matrix `K` can be block-diagonally conjugated to a strict `J`-contraction for a diagonal
signature matrix `J` if and only if `hermSubspaceWK hn K` contains a positive definite matrix. -/
theorem exists_strictJContraction_iff_exists_mem_hermSubspaceWK_posDef
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    (∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
        (J : Matrix (Fin N) (Fin N) ℂ),
        IsDiagSignature J ∧
          IsStrictJContraction J
            ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
              (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ))) ↔
      ∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef :=
  (tfae_exists_strictJContraction_hermSubspaceWK hn K).out 1 2

/-- A matrix `K` can be block-diagonally conjugated to a strict `J`-contraction for a diagonal
signature matrix `J` if and only if `(hermSubspaceWK hn K)ᗮ` contains no nonzero positive
semidefinite matrix. -/
theorem exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    (∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
        (J : Matrix (Fin N) (Fin N) ℂ),
        IsDiagSignature J ∧
          IsStrictJContraction J
            ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
              (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ))) ↔
      ∀ L ∈ (hermSubspaceWK hn K)ᗮ, L.toMatrix.PosSemidef → L = 0 :=
  (tfae_exists_strictJContraction_hermSubspaceWK hn K).out 1 3

/-- Equivalence between the `IsStructurallySimilar` existential formulation and the explicit
`Matrix.GeneralLinearGroup` block-conjugation formulation of strict `J`-contractivity. -/
theorem exists_isStructurallySimilar_strictJContraction_iff (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    (∃ K' : Matrix (Fin N) (Fin N) ℂ,
        IsStructurallySimilar hn K K' ∧
          ∃ J : Matrix (Fin N) (Fin N) ℂ, IsDiagSignature J ∧ IsStrictJContraction J K') ↔
      ∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
        (J : Matrix (Fin N) (Fin N) ℂ),
        IsDiagSignature J ∧
          IsStrictJContraction J
            ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
              (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ)) := by
  refine ⟨fun ⟨_, ⟨S, rfl⟩, J, hJ, hK⟩ ↦ ⟨S, J, hJ, hK⟩,
    fun ⟨S, J, hJ, hK⟩ ↦ ⟨_, ⟨S, rfl⟩, J, hJ, hK⟩⟩

/-- Three-way characterization of `IsStructurallySimilar` to a strict `J`-contraction via
`hermSubspaceWK` and `(hermSubspaceWK hn K)ᗮ`. -/
theorem tfae_isStructurallySimilar_strictJContraction (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    List.TFAE
      [∃ K' : Matrix (Fin N) (Fin N) ℂ,
          IsStructurallySimilar hn K K' ∧
            ∃ J : Matrix (Fin N) (Fin N) ℂ, IsDiagSignature J ∧ IsStrictJContraction J K',
        ∃ W ∈ hermSubspaceWK hn K, W.toMatrix.PosDef,
        ∀ L ∈ (hermSubspaceWK hn K)ᗮ, L.toMatrix.PosSemidef → L = 0] := by
  tfae_have 1 ↔ 2 := (exists_isStructurallySimilar_strictJContraction_iff hn K).trans
    (exists_strictJContraction_iff_exists_mem_hermSubspaceWK_posDef hn K)
  tfae_have 2 ↔ 3 := exists_mem_hermSubspaceWK_posDef_iff hn K
  tfae_finish

/-- Allowing `J` to be an arbitrary block-diagonal signature matrix along `hn` yields the exact
same class of matrices `K` as requiring `J` to be a diagonal signature matrix. -/
theorem exists_strictJContraction_diagSignature_iff_blockDiagSignature
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    (∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
        (J : Matrix (Fin N) (Fin N) ℂ),
        IsDiagSignature J ∧
          IsStrictJContraction J
            ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
              (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ))) ↔
      ∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
        (J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ),
        (∀ j : Fin d, IsSignatureMatrix (J j)) ∧
          IsStrictJContraction (BlockScalar.blockDiagMatrix (partEquiv hn) J)
            ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
              (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ)) := by
  refine ⟨fun ⟨S, J, hJ, hK⟩ ↦ ?_, fun ⟨S, J, hJ, hK⟩ ↦ ?_⟩
  · have hblk := blockDiagMatrix_diagBlock_of_isDiag hn (IsDiagSignature.isDiag hJ)
    have hJblk : ∀ j : Fin d, IsSignatureMatrix (diagBlock hn J j) :=
      (isSignatureMatrix_blockDiagMatrix_iff (partEquiv hn)).mp
        (hblk.symm ▸ IsDiagSignature.isSignatureMatrix hJ)
    exact ⟨S, diagBlock hn J, hJblk, hblk.symm ▸ hK⟩
  · exact exists_diagSignature_of_exists_mem_hermSubspaceWK_posDef hn
      (exists_mem_hermSubspaceWK_posDef_of_blockDiagSignature hn S hJ hK)

end PropositionWequiv

end Papers.arxiv_2411_05385
