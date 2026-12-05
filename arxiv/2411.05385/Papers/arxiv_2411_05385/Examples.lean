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

public import Papers.arxiv_2411_05385.NoncommDetRep

/-!
# Concrete Examples, Non-Uniqueness of Determinantal Representations, and Indefinite Witnesses

Formalizes the worked examples from Section 2 of Groenewald, ter Horst, and Woerdeman
(`arXiv:2411.05385`), together with a genuinely indefinite-$J$ intended-domain witness:
1. **Example 2.6** (lines 283–305): a $4 \times 4$ matrix $K$ and rank-$3$ element
   $L \in \mathcal{W}_K^\perp \cap \mathrm{PSD}$ whose unitary row-block factors $V_1, V_2 \in
   \mathrm{U}_3(\mathbb{C})$ admit no common nontrivial invariant subspace, yet $L$ is not an
   extreme-ray generator.
2. **Example 2.8** (`\label{ex}`, lines 313–338): the bivariate polynomial
   $p(z_1, z_2) = 1 - \frac{1}{4}(z_1^2 + z_2^2)$ (zero-free on $\overline{\mathbb{D}}^2$)
   represented both by a matrix $K$ that is not structurally similar to any strict $J$-contraction
   (with explicit $2 \times 2$ unitary root $(U_1, U_2)$ where $p(U_1, U_2) = 0$) and by a matrix
   $\widetilde{K}$ structurally similar via $S = \mathrm{diag}(1, 1, 1, \tfrac{3}{4})$ to a strict
   contraction (with
   $\det(I_8 - (\widetilde{K} \otimes I_2)(I_2 \otimes U_1 \oplus I_2 \otimes U_2)) = \frac{1}{4}$
   and $p(W_1, W_2) \neq 0$ for all unitary tuples of arbitrary size).
3. **Indefinite-$J$ intended-domain non-vacuity witness**: an explicit $2 \times 2$ strict
   $J$-contraction for the indefinite signature $J = \mathrm{diag}(1, -1)$ that is not a Euclidean
   contraction.

## Main declarations

- `example26BlockSizes`, `example26_hn`, `example26K`, `example26L`, `example26X`, `example26V1`,
  `example26V2`, `example26L_mem_hermOrthPsdCone`, `rank_example26L`,
  `example26_rowBlock_mul_unitary`, `not_exists_common_invariant_subspace_example26`,
  `not_isFaceOf_example26L`: Example 2.6 non-necessity counterexample.
- `example28BlockSizes`, `example28_hn`, `example28Poly`, `example28K`, `example28L`, `example28X`,
  `example28V1`, `example28V2`, `example28_isDetRep_K`, `example28Poly_ne_zero_on_closedBidisk`,
  `example28L_mem_hermOrthPsdCone`, `example28_not_isStructurallySimilar_strictJContraction`,
  `example28_ncDetRepEval_eq_zero`: first realization in Example 2.8.
- `example28KTilde`, `example28S`, `example28_isDetRep_KTilde`,
  `example28_isStrictContraction_conj_KTilde`, `example28_ncDetRepDet_KTilde_eq_quarter`,
  `example28_ncDetRepEval_KTilde_ne_zero`: second (strictly contractive) realization in
  Example 2.8.
- `indefiniteExampleBlockSizes`, `indefiniteExample_hn`, `indefiniteExampleJ`,
  `indefiniteExampleK`, `indefiniteExamplePoly`, `indefiniteExample_isDiagSignature`,
  `indefiniteExample_isStrictJContraction`, `indefiniteExample_not_isContraction`,
  `indefiniteExample_ncDetRepEval_ne_zero`: genuine indefinite-signature witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Section 2:
- Lines 283–305: `example26BlockSizes`, `example26K`, `example26L`, `example26X`, `example26V1`,
  `example26V2`, `not_exists_common_invariant_subspace_example26`, `not_isFaceOf_example26L`.
- `\label{ex}` (lines 313–338): `example28BlockSizes`, `example28Poly`, `example28K`,
  `example28L`, `example28X`, `example28V1`, `example28V2`, `example28_isDetRep_K`,
  `example28_not_isStructurallySimilar_strictJContraction`, `example28_ncDetRepEval_eq_zero`,
  `example28KTilde`, `example28S`, `example28_isDetRep_KTilde`,
  `example28_isStrictContraction_conj_KTilde`, `example28_ncDetRepDet_KTilde_eq_quarter`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. Example 2.6: Non-Necessity of Common Invariant Subspaces -/

section Example26

/-- Two-block partition $(3, 1)$ of $N = 4$ for the non-reversible invariant-subspace benchmark. -/
def example26BlockSizes : Fin 2 → ℕ := ![3, 1]

theorem example26BlockSizes_def : example26BlockSizes = ![3, 1] := rfl

/-- Partition sum identity $4 = 3 + 1$ for `example26BlockSizes`. -/
theorem example26_hn : 4 = ∑ j : Fin 2, example26BlockSizes j := by decide

/-- Benchmark $4 \times 4$ complex matrix $K$ whose dual cone $\mathcal{W}_K^\perp \cap
\mathrm{PSD}$ contains a reducible rank-$3$ element with no common nontrivial invariant subspace
for its unitary row-block factors. -/
noncomputable def example26K : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 3 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | 1, 1 => -1
    | 2, 2 => Complex.I
    | 2, 3 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | _, _ => 0

/-- Underlying $4 \times 4$ matrix of the rank-$3$ positive semidefinite benchmark element $L$. -/
def example26LMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 2 => 1
    | 3, 1 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- `example26LMat` is Hermitian. -/
theorem isHermitian_example26LMat : example26LMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example26LMat]

/-- Bundled Hermitian matrix $L \in \mathcal{H}_4$ for the $4 \times 4$ benchmark. -/
def example26L : Matrix.HermFrobenius (Fin 4) :=
  HermFrobenius.ofIsHermitian example26LMat isHermitian_example26LMat

@[simp, grind =]
theorem toMatrix_example26L : example26L.toMatrix = example26LMat := rfl

/-- Full-column-rank $4 \times 3$ Gram factor $X = [I_3; [0, 1, 0]]$ of `example26L`. -/
def example26X : Matrix (Fin 4) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 1 => 1
    | _, _ => 0

/-- Exact Gram factorization $L = X X^*$ for `example26L` and `example26X`. -/
theorem example26L_eq_mul_conjTranspose :
    example26L.toMatrix = example26X * example26Xᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example26LMat, example26X, Matrix.mul_apply, Fin.sum_univ_three]

/-- `example26L` is nonzero. -/
theorem example26L_ne_zero : example26L ≠ 0 := by
  intro h0
  have h00 : example26L.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
  simp [example26LMat] at h00

/-- First $3 \times 3$ unitary factor $V_1 = \mathrm{diag}(1, -1, -i) \in \mathrm{U}_3(\mathbb{C})$
for the $(3, 1)$ row-block factorization of `example26K` and `example26X`. -/
def example26V1 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | 2, 2 => -Complex.I
      | _, _ => 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Second $3 \times 3$ unitary factor $V_2 \in \mathrm{U}_3(\mathbb{C})$ (choosing $\alpha = \beta
= \gamma = 1$ and $t = 0$) satisfying $X_2 V_2 = Y_2$. -/
noncomputable def example26V2 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | 1, 2 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | 2, 2 => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | _, _ => 0, by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hsq] <;> norm_num⟩

private lemma partEquiv_example26_zero (a : Fin (example26BlockSizes 0)) :
    partEquiv example26_hn ⟨0, a⟩ =
      ⟨a.1, by have ha := a.2; simp [example26BlockSizes] at ha; omega⟩ := by
  apply Fin.ext
  simp [partEquiv_def]

private lemma partEquiv_example26_one (a : Fin (example26BlockSizes 1)) :
    partEquiv example26_hn ⟨1, a⟩ = 3 := by
  change Fin 1 at a; fin_cases a; decide

/-- Explicit row-block unitary factorization $(K^* X)_j = X_j V_j$ for $j \in \mathrm{Fin}\,2$
witnessed by `![example26V1, example26V2]`. -/
theorem example26_rowBlock_mul_unitary (j : Fin 2) :
    rowBlock example26_hn (example26Kᴴ * example26X) j =
      rowBlock example26_hn example26X j *
        (![example26V1, example26V2] j : Matrix (Fin 3) (Fin 3) ℂ) := by
  revert j
  rw [Fin.forall_fin_two]
  constructor
  · ext a b
    simp only [rowBlock_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
      partEquiv_example26_zero, Matrix.cons_val_zero, Matrix.conjTranspose_apply]
    change Fin 3 at a
    fin_cases a <;> fin_cases b <;> simp [example26K, example26X, example26V1]
  · ext a b
    simp only [rowBlock_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
      partEquiv_example26_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.conjTranspose_apply]
    fin_cases b <;> simp [example26K, example26X, example26V2]

/-- `example26L` belongs to the pointed cone `hermOrthPsdCone example26_hn example26K`. -/
theorem example26L_mem_hermOrthPsdCone :
    example26L ∈ hermOrthPsdCone example26_hn example26K := by
  rw [mem_hermOrthPsdCone_iff]
  refine ⟨(mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock example26_hn example26K
      example26L example26X example26L_eq_mul_conjTranspose).mpr
      ⟨![example26V1, example26V2], example26_rowBlock_mul_unitary⟩, ?_⟩
  rw [example26L_eq_mul_conjTranspose]
  exact posSemidef_self_mul_conjTranspose example26X

/-- `example26L.toMatrix` has rank $3$. -/
theorem rank_example26L : example26L.toMatrix.rank = 3 := by
  apply le_antisymm
  · rw [example26L_eq_mul_conjTranspose]
    exact (rank_mul_le_left example26X example26Xᴴ).trans
      (by simpa using example26X.rank_le_card_width)
  · rw [le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    refine ⟨emb, emb, ?_⟩
    have hsub : example26L.toMatrix.submatrix emb emb = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [emb, example26LMat]
    rw [hsub, Matrix.det_one]
    exact one_ne_zero

private lemma example26_basis_mem_of_V1_invariant
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin 3))}
    (hC0 : C.map (Matrix.toEuclideanLin (example26V1 : Matrix (Fin 3) (Fin 3) ℂ)) ≤ C)
    {x : EuclideanSpace ℂ (Fin 3)} (hx : x ∈ C) (k : Fin 3) (hxk : x.ofLp k ≠ 0) :
    EuclideanSpace.single k (1 : ℂ) ∈ C := by
  let u₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    Matrix.toEuclideanLin (example26V1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hu₀_coord (y : EuclideanSpace ℂ (Fin 3)) :
      (u₀ y).ofLp 0 = y.ofLp 0 ∧ (u₀ y).ofLp 1 = -y.ofLp 1 ∧
        (u₀ y).ofLp 2 = -Complex.I * y.ofLp 2 := by
    simp [u₀, example26V1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hy₁ : u₀ x ∈ C := hC0 ⟨x, hx, rfl⟩
  have hy₂ : u₀ (u₀ x) ∈ C := hC0 ⟨u₀ x, hy₁, rfl⟩
  obtain ⟨h10, h11, h12⟩ := hu₀_coord x
  obtain ⟨h20, h21, h22⟩ := hu₀_coord (u₀ x)
  rw [h10] at h20; rw [h11, neg_neg] at h21; rw [h12] at h22
  have h22' : (u₀ (u₀ x)).ofLp 2 = -x.ofLp 2 := by
    rw [h22]; linear_combination (x.ofLp 2) * Complex.I_sq
  have hz₂_eq : (2⁻¹ : ℂ) • (x - u₀ (u₀ x)) = (x.ofLp 2) • EuclideanSpace.single 2 (1 : ℂ) := by
    ext j; fin_cases j <;> simp [h20, h21, h22']; ring
  have hz₂_mem : (x.ofLp 2) • EuclideanSpace.single 2 (1 : ℂ) ∈ C :=
    hz₂_eq ▸ C.smul_mem (2⁻¹ : ℂ) (C.sub_mem hx hy₂)
  have hp_mem : (2⁻¹ : ℂ) • (x + u₀ (u₀ x)) ∈ C := C.smul_mem (2⁻¹ : ℂ) (C.add_mem hx hy₂)
  have hq_mem : u₀ x + Complex.I • ((x.ofLp 2) • EuclideanSpace.single 2 (1 : ℂ)) ∈ C :=
    C.add_mem hy₁ (C.smul_mem Complex.I hz₂_mem)
  have hz₀_eq : (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (x + u₀ (u₀ x)) +
      (u₀ x + Complex.I • ((x.ofLp 2) • EuclideanSpace.single 2 (1 : ℂ)))) =
      (x.ofLp 0) • EuclideanSpace.single 0 (1 : ℂ) := by
    ext j; fin_cases j <;> simp [h10, h11, h12, h20, h21, h22'] <;> ring
  have hz₁_eq : (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (x + u₀ (u₀ x)) -
      (u₀ x + Complex.I • ((x.ofLp 2) • EuclideanSpace.single 2 (1 : ℂ)))) =
      (x.ofLp 1) • EuclideanSpace.single 1 (1 : ℂ) := by
    ext j; fin_cases j <;> simp [h10, h11, h12, h20, h21, h22'] <;> ring
  have hzk_mem : (x.ofLp k) • EuclideanSpace.single k (1 : ℂ) ∈ C := by
    fin_cases k
    · exact hz₀_eq ▸ C.smul_mem (2⁻¹ : ℂ) (C.add_mem hp_mem hq_mem)
    · exact hz₁_eq ▸ C.smul_mem (2⁻¹ : ℂ) (C.sub_mem hp_mem hq_mem)
    · exact hz₂_mem
  simpa only [inv_smul_smul₀ hxk] using C.smul_mem (x.ofLp k)⁻¹ hzk_mem

/-- Universal non-existence of a common nontrivial invariant subspace for `example26K` and
`example26X`: for **every** unitary pair `V : Fin 2 → Matrix.unitaryGroup (Fin 3) ℂ`
satisfying `(K^* X)_j = X_j V_j`, no proper nonzero subspace
`C : Submodule ℂ (EuclideanSpace ℂ (Fin 3))` is invariant under both `V 0` and `V 1`. -/
theorem not_exists_common_invariant_subspace_example26
    (V : Fin 2 → Matrix.unitaryGroup (Fin 3) ℂ)
    (hV : ∀ j : Fin 2,
      rowBlock example26_hn (example26Kᴴ * example26X) j =
        rowBlock example26_hn example26X j * (V j : Matrix (Fin 3) (Fin 3) ℂ)) :
    ¬ ∃ C : Submodule ℂ (EuclideanSpace ℂ (Fin 3)),
        C ≠ ⊥ ∧ C ≠ ⊤ ∧
          ∀ j : Fin 2,
            C.map (Matrix.toEuclideanLin (V j : Matrix (Fin 3) (Fin 3) ℂ)) ≤ C := by
  rintro ⟨C, hC_bot, hC_top, hC_inv⟩
  have hV0 : (V 0 : Matrix (Fin 3) (Fin 3) ℂ) = (example26V1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h0 := (hV 0).symm.trans (example26_rowBlock_mul_unitary 0)
    ext a b
    have hab := congrFun (congrFun h0 ⟨a.1, by simp [example26BlockSizes]⟩) b
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rowBlock_apply, partEquiv_example26_zero,
      Matrix.cons_val_zero] at hab
    fin_cases a <;> simpa [example26X] using hab
  have hC0 : C.map (Matrix.toEuclideanLin (example26V1 : Matrix (Fin 3) (Fin 3) ℂ)) ≤ C := by
    rw [← hV0]; exact hC_inv 0
  have hV1_row (b : Fin 3) :
      (V 1 : Matrix (Fin 3) (Fin 3) ℂ) 1 b =
        if b = 1 then 0 else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    let a₀ : Fin (example26BlockSizes 1) := ⟨0, by decide⟩
    have h1 := congrFun (congrFun (hV 1) a₀) b
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, rowBlock_apply,
      partEquiv_example26_one, Matrix.conjTranspose_apply] at h1
    fin_cases b <;> simpa [example26K, example26X] using h1.symm
  let u₁ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hinv_sqrt2_ne : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  obtain ⟨v, hvC, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_bot
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 3, v.ofLp k ≠ 0 := by
    by_contra! hall; exact hv_ne (PiLp.ext fun k ↦ hall k)
  have he_k₀ := example26_basis_mem_of_V1_invariant hC0 hvC k₀ hk₀
  have hk₀_cases : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by fin_cases k₀ <;> simp
  have he₁ : EuclideanSpace.single 1 (1 : ℂ) ∈ C := by
    rcases hk₀_cases with rfl | rfl | rfl
    · refine example26_basis_mem_of_V1_invariant hC0 (hC_inv 1 ⟨_, he_k₀, rfl⟩) 1 ?_
      have hcoord : (u₁ (EuclideanSpace.single 0 (1 : ℂ))).ofLp 1 =
          (V 1 : Matrix (Fin 3) (Fin 3) ℂ) 1 0 := by
        simp [u₁]
      rw [hcoord, hV1_row 0]; exact hinv_sqrt2_ne
    · exact he_k₀
    · refine example26_basis_mem_of_V1_invariant hC0 (hC_inv 1 ⟨_, he_k₀, rfl⟩) 1 ?_
      have hcoord : (u₁ (EuclideanSpace.single 2 (1 : ℂ))).ofLp 1 =
          (V 1 : Matrix (Fin 3) (Fin 3) ℂ) 1 2 := by
        simp [u₁]
      rw [hcoord, hV1_row 2]; exact hinv_sqrt2_ne
  have hu₁_inj : Function.Injective u₁ := by
    intro x y hxy
    have hU : (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (V 1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (V 1).prop
    have h := congrArg (Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) hxy
    simpa only [u₁, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU, Matrix.toLpLin_one,
      LinearMap.id_apply] using h
  have hC_map_eq : C.map u₁ = C :=
    Submodule.eq_of_le_of_finrank_eq (hC_inv 1)
      (Submodule.equivMapOfInjective u₁ hu₁_inj C).finrank_eq.symm
  have he₁_map : EuclideanSpace.single 1 (1 : ℂ) ∈ C.map u₁ := by rwa [hC_map_eq]
  obtain ⟨w, hwC, hw_eq⟩ := Submodule.mem_map.mp he₁_map
  have hw_adj : w = Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
      (EuclideanSpace.single 1 (1 : ℂ)) := by
    have hU : (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (V 1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (V 1).prop
    simpa only [u₁, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU, Matrix.toLpLin_one,
      LinearMap.id_apply] using congrArg (Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)
      hw_eq
  have he₀ : EuclideanSpace.single 0 (1 : ℂ) ∈ C := by
    refine example26_basis_mem_of_V1_invariant hC0 hwC 0 ?_
    rw [hw_adj]
    have hcoord : (Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
        (EuclideanSpace.single 1 (1 : ℂ))).ofLp 0 =
        star ((V 1 : Matrix (Fin 3) (Fin 3) ℂ) 1 0) := by
      simp
    rw [hcoord, hV1_row 0]; exact star_ne_zero.mpr hinv_sqrt2_ne
  have he₂ : EuclideanSpace.single 2 (1 : ℂ) ∈ C := by
    refine example26_basis_mem_of_V1_invariant hC0 hwC 2 ?_
    rw [hw_adj]
    have hcoord : (Matrix.toEuclideanLin (V 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
        (EuclideanSpace.single 1 (1 : ℂ))).ofLp 2 =
        star ((V 1 : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
      simp
    rw [hcoord, hV1_row 2]; exact star_ne_zero.mpr hinv_sqrt2_ne
  refine hC_top (eq_top_iff.mpr fun z _ ↦ ?_)
  rw [show z = z.ofLp 0 • EuclideanSpace.single 0 (1 : ℂ) +
      z.ofLp 1 • EuclideanSpace.single 1 (1 : ℂ) +
      z.ofLp 2 • EuclideanSpace.single 2 (1 : ℂ) by
    ext j; fin_cases j <;> simp]
  exact C.add_mem (C.add_mem (C.smul_mem _ he₀) (C.smul_mem _ he₁)) (C.smul_mem _ he₂)

/-- Despite the absence of any common nontrivial invariant subspace for its unitary factors,
`example26L` does **not** generate an extreme ray of `hermOrthPsdCone example26_hn example26K`,
decomposing explicitly via $\mathrm{diag}(1, \tfrac{1}{2}, 0) + \mathrm{diag}(0, \tfrac{1}{2}, 1)$.
-/
theorem not_isFaceOf_example26L :
    ¬ (PointedCone.hull ℝ ({example26L} : Set (Matrix.HermFrobenius (Fin 4)))).IsFaceOf
      (hermOrthPsdCone example26_hn example26K) := by
  rw [isFaceOf_hull_singleton_hermOrthPsdCone_iff example26_hn example26K
    example26L_mem_hermOrthPsdCone]
  push Not
  let H₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![((1 : ℝ) : ℂ), ((2⁻¹ : ℝ) : ℂ), ((0 : ℝ) : ℂ)]
  let H₂ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![((0 : ℝ) : ℂ), ((2⁻¹ : ℝ) : ℂ), ((1 : ℝ) : ℂ)]
  have hH₁_psd : H₁.PosSemidef := PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
  have hH₂_psd : H₂.PosSemidef := PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
  have hXH₁_psd : (example26X * H₁ * example26Xᴴ).PosSemidef :=
    hH₁_psd.mul_mul_conjTranspose_same example26X
  have hXH₂_psd : (example26X * H₂ * example26Xᴴ).PosSemidef :=
    hH₂_psd.mul_mul_conjTranspose_same example26X
  let L₁ : HermFrobenius (Fin 4) := HermFrobenius.ofIsHermitian _ hXH₁_psd.isHermitian
  let L₂ : HermFrobenius (Fin 4) := HermFrobenius.ofIsHermitian _ hXH₂_psd.isHermitian
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hL₁_mem : L₁ ∈ hermOrthPsdCone example26_hn example26K := by
    refine ⟨?_, hXH₁_psd⟩
    change L₁ ∈ (hermSubspaceWK example26_hn example26K)ᗮ
    rw [mem_orthogonal_hermSubspaceWK_iff]
    intro j
    revert j
    rw [Fin.forall_fin_two]
    constructor
    · ext a b
      simp only [L₁, HermFrobenius.toMatrix_ofIsHermitian, diagBlock_apply, Matrix.sub_apply,
        Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
        Matrix.conjTranspose_apply, partEquiv_example26_zero]
      change Fin 3 at a b
      fin_cases a <;> fin_cases b <;> simp [example26K, example26X, H₁]
    · ext a b
      simp only [L₁, HermFrobenius.toMatrix_ofIsHermitian, diagBlock_apply, Matrix.sub_apply,
        Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
        Matrix.conjTranspose_apply, partEquiv_example26_one]
      simp [example26K, example26X, H₁, hsq]
  have hLsum : example26L = L₁ + L₂ := by
    apply HermFrobenius.toMatrix_injective
    have hHsum : H₁ + H₂ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂]; norm_num
    rw [map_add, HermFrobenius.toMatrix_ofIsHermitian, HermFrobenius.toMatrix_ofIsHermitian,
      ← Matrix.add_mul, ← Matrix.mul_add, hHsum, Matrix.mul_one, example26L_eq_mul_conjTranspose]
  have hL₂_mem : L₂ ∈ hermOrthPsdCone example26_hn example26K := by
    refine ⟨?_, hXH₂_psd⟩
    rw [eq_sub_of_add_eq' hLsum.symm]
    exact (hermSubspaceWK example26_hn example26K)ᗮ.sub_mem example26L_mem_hermOrthPsdCone.1
      hL₁_mem.1
  refine ⟨L₁, hL₁_mem, L₂, hL₂_mem, hLsum, fun hspan _ ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have h00 := congrFun (congrFun (congrArg HermFrobenius.toMatrix hc) 0) 0
  have h22 := congrFun (congrFun (congrArg HermFrobenius.toMatrix hc) 2) 2
  have hc00 : (c : ℂ) = 1 := by
    simpa [L₁, H₁, example26X, example26LMat, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.real_smul] using h00
  have hc22 : (c : ℂ) = 0 := by
    simpa [L₁, H₁, example26X, example26LMat, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.real_smul] using h22
  exact one_ne_zero (hc00.symm.trans hc22)

end Example26

/-! ### 2. Example 2.8: Two Representations of $1 - \frac{1}{4}(z_1^2 + z_2^2)$ -/

section Example28

/-- Two-block partition $(2, 2)$ of $N = 4$ in Example 2.8. -/
def example28BlockSizes : Fin 2 → ℕ := ![2, 2]

theorem example28BlockSizes_def : example28BlockSizes = ![2, 2] := rfl

/-- Partition sum identity $4 = 2 + 2$ for `example28BlockSizes`. -/
theorem example28_hn : 4 = ∑ j : Fin 2, example28BlockSizes j := by decide

/-- Bivariate polynomial $p(z_1, z_2) = 1 - \frac{1}{4}(z_1^2 + z_2^2)$ in Example 2.8. -/
noncomputable def example28Poly : MvPolynomial (Fin 2) ℂ :=
  1 - MvPolynomial.C (4⁻¹ : ℂ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

@[simp]
theorem eval_example28Poly (z : Fin 2 → ℂ) :
    MvPolynomial.eval z example28Poly = 1 - 4⁻¹ * (z 0 ^ 2 + z 1 ^ 2) := by
  simp [example28Poly]

theorem eval_zero_example28Poly : MvPolynomial.eval 0 example28Poly = 1 := by
  simp [example28Poly]

/-- `example28Poly` has no zeros on the closed bidisk $\overline{\mathbb{D}}^2$. -/
theorem example28Poly_ne_zero_on_closedBidisk {z : Fin 2 → ℂ}
    (hz0 : ‖z 0‖ ≤ 1) (hz1 : ‖z 1‖ ≤ 1) :
    MvPolynomial.eval z example28Poly ≠ 0 := by
  rw [eval_example28Poly, sub_ne_zero]
  intro heq
  have hnorm : ‖4⁻¹ * (z 0 ^ 2 + z 1 ^ 2)‖ < 1 := by
    calc ‖4⁻¹ * (z 0 ^ 2 + z 1 ^ 2)‖
        = ‖(4⁻¹ : ℂ)‖ * ‖z 0 ^ 2 + z 1 ^ 2‖ := norm_mul _ _
      _ ≤ ‖(4⁻¹ : ℂ)‖ * (‖z 0 ^ 2‖ + ‖z 1 ^ 2‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = 4⁻¹ * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by norm_num
      _ ≤ 4⁻¹ * (1 ^ 2 + 1 ^ 2) := by nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
      _ < 1 := by norm_num
  rw [← heq] at hnorm
  norm_num at hnorm

/-- First $4 \times 4$ matrix $K$ in Example 2.8, representing $p(z_1, z_2)$
commutatively without being structurally similar to a strict $J$-contraction. -/
noncomputable def example28K : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2⁻¹
    | 0, 3 => 2⁻¹
    | 1, 1 => -2⁻¹
    | 1, 2 => 2⁻¹
    | 2, 0 => 2⁻¹
    | 2, 3 => 2⁻¹
    | 3, 1 => -2⁻¹
    | 3, 2 => 2⁻¹
    | _, _ => 0

private lemma partEquiv_example28_zero (a : Fin (example28BlockSizes 0)) :
    partEquiv example28_hn ⟨0, a⟩ =
      ⟨a.1, by have ha := a.2; simp [example28BlockSizes] at ha; omega⟩ := by
  apply Fin.ext; simp [partEquiv_def]

private lemma partEquiv_example28_one (a : Fin (example28BlockSizes 1)) :
    partEquiv example28_hn ⟨1, a⟩ =
      ⟨a.1 + 2, by have ha := a.2; simp [example28BlockSizes] at ha; omega⟩ := by
  change Fin 2 at a
  fin_cases a <;> decide

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  ring

private lemma blockDiagMatrix_smul_one_example28 (z : Fin 2 → ℂ) (k j : Fin 4) :
    BlockScalar.blockDiagMatrix (partEquiv example28_hn)
      (fun l ↦ z l • (1 : Matrix (Fin (example28BlockSizes l))
        (Fin (example28BlockSizes l)) ℂ)) k j =
      if k = j then (if j.1 < 2 then z 0 else z 1) else 0 := by
  have hp00 : partEquiv example28_hn ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
  have hp01 : partEquiv example28_hn ⟨0, ⟨1, by decide⟩⟩ = 1 := by decide
  have hp10 : partEquiv example28_hn ⟨1, ⟨0, by decide⟩⟩ = 2 := by decide
  have hp11 : partEquiv example28_hn ⟨1, ⟨1, by decide⟩⟩ = 3 := by decide
  fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [← hp00, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp00, ← hp01, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp00, ← hp10, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp00, ← hp11, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp01, ← hp00, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp01, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp01, ← hp10, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp01, ← hp11, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp10, ← hp00, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp10, ← hp01, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp10, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp10, ← hp11, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp11, ← hp00, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp11, ← hp01, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
  · rw [← hp11, ← hp10, BlockScalar.blockDiagMatrix_apply_eq]; simp
  · rw [← hp11, BlockScalar.blockDiagMatrix_apply_eq]; simp

/-- `example28K` generates a commutative determinantal representation of `example28Poly`. -/
theorem example28_isDetRep_K : IsDetRep example28_hn example28Poly example28K := by
  intro z
  rw [eval_example28Poly, eval_zero_example28Poly, one_mul, detRepDet_def, det_fin_four]
  have hent (i j : Fin 4) :
      commPencil example28_hn example28K z i j =
        (if i = j then 1 else 0) -
          example28K i j * (if j.1 < 2 then z 0 else z 1) := by
    simp only [commPencil_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_four, blockDiagMatrix_smul_one_example28]
    fin_cases i <;> fin_cases j <;> simp
  simp only [hent]
  dsimp only [example28K, Matrix.of_apply]
  norm_num
  ring

/-- Underlying $4 \times 4$ matrix of $L = [I_2; I_2][I_2 \;\; I_2] \in \mathcal{W}_K^\perp \cap
\mathrm{PSD}$ in Example 2.8. -/
def example28LMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 2 | 1, 1 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 => 1
    | _, _ => 0

theorem isHermitian_example28LMat : example28LMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example28LMat]

/-- Bundled Hermitian matrix $L \in \mathcal{H}_4$ in Example 2.8. -/
def example28L : Matrix.HermFrobenius (Fin 4) :=
  HermFrobenius.ofIsHermitian example28LMat isHermitian_example28LMat

/-- $4 \times 2$ Gram factor $X = [I_2; I_2]$ of `example28L`. -/
def example28X : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 0 | 3, 1 => 1
    | _, _ => 0

theorem example28L_eq_mul_conjTranspose :
    example28L.toMatrix = example28X * example28Xᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example28L, example28LMat, example28X, Matrix.mul_apply, Fin.sum_univ_two]

theorem example28L_ne_zero : example28L ≠ 0 := by
  intro h0
  have h00 : example28L.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
  simp [example28L, example28LMat] at h00

/-- First $2 \times 2$ unitary factor $V_1 = \mathrm{diag}(1, -1)$ in Example 2.8. -/
def example28V1 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Second $2 \times 2$ unitary factor $V_2 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ in
Example 2.8. -/
def example28V2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem example28_rowBlock_mul_unitary (j : Fin 2) :
    rowBlock example28_hn (example28Kᴴ * example28X) j =
      rowBlock example28_hn example28X j *
        (![example28V1, example28V2] j : Matrix (Fin 2) (Fin 2) ℂ) := by
  revert j
  rw [Fin.forall_fin_two]
  constructor
  · ext a b
    simp only [rowBlock_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      partEquiv_example28_zero, Matrix.cons_val_zero, Matrix.conjTranspose_apply]
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;> simp [example28K, example28X, example28V1] <;> norm_num
  · ext a b
    simp only [rowBlock_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      partEquiv_example28_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.conjTranspose_apply]
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;> simp [example28K, example28X, example28V2] <;> norm_num

/-- `example28L` belongs to $\mathcal{W}_K^\perp \cap \mathrm{PSD}$ in Example 2.8. -/
theorem example28L_mem_hermOrthPsdCone :
    example28L ∈ hermOrthPsdCone example28_hn example28K := by
  rw [mem_hermOrthPsdCone_iff]
  refine ⟨(mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock example28_hn example28K
      example28L example28X example28L_eq_mul_conjTranspose).mpr
      ⟨![example28V1, example28V2], example28_rowBlock_mul_unitary⟩, ?_⟩
  rw [example28L_eq_mul_conjTranspose]
  exact posSemidef_self_mul_conjTranspose example28X

/-- `example28K` is **not** structurally similar to a strict $J$-contraction for any diagonal
signature matrix $J$. -/
theorem example28_not_isStructurallySimilar_strictJContraction :
    ¬ ∃ (S : ∀ j : Fin 2, Matrix.GeneralLinearGroup (Fin (example28BlockSizes j)) ℂ)
        (J : Matrix (Fin 4) (Fin 4) ℂ),
        IsDiagSignature J ∧
          IsStrictJContraction J
            ((((BlockScalar.blockDiagGLHom (partEquiv example28_hn) S)⁻¹ :
                Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
              example28K *
              (BlockScalar.blockDiagGLHom (partEquiv example28_hn) S :
                Matrix (Fin 4) (Fin 4) ℂ)) := by
  rw [exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero
    example28_hn example28K]
  push Not
  exact ⟨example28L, example28L_mem_hermOrthPsdCone.1, example28L_mem_hermOrthPsdCone.2,
    example28L_ne_zero⟩

/-- Evaluating `example28Poly` at the $2 \times 2$ unitary pair $(U_1, U_2) = (V_1^T, V_2^T)$
gives $p(U_1, U_2) = 0$. -/
theorem example28_ncDetRepEval_eq_zero :
    ncDetRepEval example28_hn example28Poly example28K
      (fun j ↦ (![example28V1, example28V2] j : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) = 0 :=
  ncDetRepEval_transpose_eq_zero_of_rowBlock_unitary example28_hn example28Poly example28K
    example28L_ne_zero example28X example28L_eq_mul_conjTranspose
    ![example28V1, example28V2] example28_rowBlock_mul_unitary

/-- Second $4 \times 4$ matrix $\widetilde{K}$ in Example 2.8, giving a strictly
contractive determinantal representation of the same polynomial $p(z_1, z_2)$. -/
noncomputable def example28KTilde : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2⁻¹
    | 0, 2 => 4⁻¹
    | 1, 1 => -2⁻¹
    | 1, 2 => -4⁻¹
    | 2, 3 => 1
    | 3, 0 => 4⁻¹
    | 3, 1 => 4⁻¹
    | 3, 2 => 4⁻¹
    | _, _ => 0

/-- `example28KTilde` also generates a commutative determinantal representation of `example28Poly`.
-/
theorem example28_isDetRep_KTilde : IsDetRep example28_hn example28Poly example28KTilde := by
  intro z
  rw [eval_example28Poly, eval_zero_example28Poly, one_mul, detRepDet_def, det_fin_four]
  have hent (i j : Fin 4) :
      commPencil example28_hn example28KTilde z i j =
        (if i = j then 1 else 0) -
          example28KTilde i j * (if j.1 < 2 then z 0 else z 1) := by
    simp only [commPencil_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_four, blockDiagMatrix_smul_one_example28]
    fin_cases i <;> fin_cases j <;> simp
  simp only [hent]
  dsimp only [example28KTilde, Matrix.of_apply]
  norm_num
  ring

/-- Block-1 factor $\mathrm{diag}(1, \tfrac{3}{4}) \in \mathrm{GL}_2(\mathbb{C})$ in Example 2.8. -/
noncomputable def example28S1 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  { val := Matrix.diagonal ![1, (3 : ℂ) / 4]
    inv := Matrix.diagonal ![1, (4 : ℂ) / 3]
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp }

/-- Block-diagonal similarity matrix $S = \mathrm{diag}(1, 1, 1, \tfrac{3}{4})$ in Example 2.8. -/
noncomputable def example28S : ∀ j : Fin 2,
    Matrix.GeneralLinearGroup (Fin (example28BlockSizes j)) ℂ
  | 0 => 1
  | 1 => example28S1

/-- After similarity by $S = \mathrm{diag}(1, 1, 1, \tfrac{3}{4})$, $S^{-1} \widetilde{K} S$ is a
strict contraction (`IsStrictContraction`), i.e. a strict $J$-contraction for $J = I_4$. -/
theorem example28_isStrictContraction_conj_KTilde :
    IsStrictContraction
      ((((BlockScalar.blockDiagGLHom (partEquiv example28_hn) example28S)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) * example28KTilde *
        (BlockScalar.blockDiagGLHom (partEquiv example28_hn) example28S :
          Matrix (Fin 4) (Fin 4) ℂ)) := by
  let G := BlockScalar.blockDiagGLHom (partEquiv example28_hn) example28S
  let K' : Matrix (Fin 4) (Fin 4) ℂ :=
    (((G⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
      example28KTilde * (G : Matrix (Fin 4) (Fin 4) ℂ))
  have hK'_entry (i j : Fin 4) :
      K' i j =
        match i, j with
        | 0, 0 => 2⁻¹
        | 0, 2 => 4⁻¹
        | 1, 1 => -2⁻¹
        | 1, 2 => -4⁻¹
        | 2, 3 => 3 / 4
        | 3, 0 => 3⁻¹
        | 3, 1 => 3⁻¹
        | 3, 2 => 3⁻¹
        | _, _ => 0 := by
    have hG (a b : Fin 4) :
        (G : Matrix (Fin 4) (Fin 4) ℂ) a b =
          if a = b then (if a = 3 then 3 / 4 else 1) else 0 := by
      have hp00 : partEquiv example28_hn ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
      have hp01 : partEquiv example28_hn ⟨0, ⟨1, by decide⟩⟩ = 1 := by decide
      have hp10 : partEquiv example28_hn ⟨1, ⟨0, by decide⟩⟩ = 2 := by decide
      have hp11 : partEquiv example28_hn ⟨1, ⟨1, by decide⟩⟩ = 3 := by decide
      dsimp only [G]
      rw [BlockScalar.coe_blockDiagGLHom]
      fin_cases a <;> fin_cases b
      · change BlockScalar.blockDiagMatrix _ _ 0 0 = _
        rw [← hp00, BlockScalar.blockDiagMatrix_apply_eq]; simp [example28S]
      · change BlockScalar.blockDiagMatrix _ _ 0 1 = _
        rw [← hp00, ← hp01, BlockScalar.blockDiagMatrix_apply_eq]; simp [example28S]
      · change BlockScalar.blockDiagMatrix _ _ 0 2 = _
        rw [← hp00, ← hp10, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 0 3 = _
        rw [← hp00, ← hp11, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 1 0 = _
        rw [← hp01, ← hp00, BlockScalar.blockDiagMatrix_apply_eq]; simp [example28S]
      · change BlockScalar.blockDiagMatrix _ _ 1 1 = _
        rw [← hp01, BlockScalar.blockDiagMatrix_apply_eq]; simp [example28S]
      · change BlockScalar.blockDiagMatrix _ _ 1 2 = _
        rw [← hp01, ← hp10, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 1 3 = _
        rw [← hp01, ← hp11, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 2 0 = _
        rw [← hp10, ← hp00, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 2 1 = _
        rw [← hp10, ← hp01, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 2 2 = _
        rw [← hp10, BlockScalar.blockDiagMatrix_apply_eq]
        change Matrix.diagonal ![1, (3 : ℂ) / 4] (0 : Fin 2) (0 : Fin 2) = _; simp
      · change BlockScalar.blockDiagMatrix _ _ 2 3 = _
        rw [← hp10, ← hp11, BlockScalar.blockDiagMatrix_apply_eq]
        change Matrix.diagonal ![1, (3 : ℂ) / 4] (0 : Fin 2) (1 : Fin 2) = _; simp
      · change BlockScalar.blockDiagMatrix _ _ 3 0 = _
        rw [← hp11, ← hp00, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 3 1 = _
        rw [← hp11, ← hp01, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]; simp
      · change BlockScalar.blockDiagMatrix _ _ 3 2 = _
        rw [← hp11, ← hp10, BlockScalar.blockDiagMatrix_apply_eq]
        change Matrix.diagonal ![1, (3 : ℂ) / 4] (1 : Fin 2) (0 : Fin 2) = _; simp
      · change BlockScalar.blockDiagMatrix _ _ 3 3 = _
        conv_lhs => rw [← hp11, BlockScalar.blockDiagMatrix_apply_eq]
        change Matrix.diagonal ![1, (3 : ℂ) / 4] (1 : Fin 2) (1 : Fin 2) = _; simp
    have hGinv (a b : Fin 4) :
        (((G⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ)) a b =
          if a = b then (if a = 3 then 4 / 3 else 1) else 0 := by
      have hmul : (((G⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ)) *
          (G : Matrix (Fin 4) (Fin 4) ℂ) = 1 := Units.inv_mul G
      have hab := congrFun (congrFun hmul a) b
      simp only [Matrix.mul_apply, Fin.sum_univ_four, hG, Matrix.one_apply] at hab
      fin_cases a <;> fin_cases b
      all_goals
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, coe_units_inv,
          Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero,
          zero_add] at hab ⊢
        first
        | exact hab
        | linear_combination (4 / 3 : ℂ) * hab
    simp only [K', Matrix.mul_apply, Fin.sum_univ_four, hG, hGinv, example28KTilde,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [isStrictContraction_iff]
  have hHerm : (1 - K' * K'ᴴ).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_four, hK'_entry]
    fin_cases i <;> fin_cases j <;> norm_num
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hquad :
      (star v ⬝ᵥ ((1 - K' * K'ᴴ) *ᵥ v)).re =
        (6 / 16 : ℝ) * Complex.normSq (v 0) +
        (6 / 16 : ℝ) * Complex.normSq (v 1) +
        (7 / 16 : ℝ) * Complex.normSq (v 2) +
        (1 / 6 : ℝ) * Complex.normSq (v 3) +
        (1 / 4 : ℝ) * Complex.normSq (v 0 - v 3) +
        (1 / 4 : ℝ) * Complex.normSq (v 1 + v 3) +
        (1 / 16 : ℝ) * Complex.normSq (v 0 + v 1) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Pi.star_apply, Matrix.conjTranspose_apply, hK'_entry, Complex.normSq_apply,
      Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im]
    norm_num
    ring
  rw [Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [hquad]
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, v k ≠ 0 := by
      by_contra! hall; exact hv (funext hall)
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    have h2 := Complex.normSq_nonneg (v 2)
    have h3 := Complex.normSq_nonneg (v 3)
    have ha := Complex.normSq_nonneg (v 0 - v 3)
    have hb := Complex.normSq_nonneg (v 1 + v 3)
    have hc := Complex.normSq_nonneg (v 0 + v 1)
    fin_cases k
    · have hp : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr hk; linarith
    · have hp : 0 < Complex.normSq (v 1) := Complex.normSq_pos.mpr hk; linarith
    · have hp : 0 < Complex.normSq (v 2) := Complex.normSq_pos.mpr hk; linarith
    · have hp : 0 < Complex.normSq (v 3) := Complex.normSq_pos.mpr hk; linarith
  · exact (Complex.conj_eq_iff_im.mp (hHerm.star_dotProduct_mulVec_comm v v)).symm

/-- Consequently, `example28KTilde` has no unitary roots of any matrix size $m \ge 1$. -/
theorem example28_ncDetRepEval_KTilde_ne_zero (m : ℕ) (hm : 1 ≤ m)
    (U : Fin 2 → Matrix.unitaryGroup (Fin m) ℂ) :
    ncDetRepEval example28_hn example28Poly example28KTilde
      (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0 := by
  have hp0 : MvPolynomial.eval 0 example28Poly ≠ 0 := by
    rw [eval_zero_example28Poly]
    exact one_ne_zero
  have htfae :=
    tfae_ncDetRepEval_ne_zero_isStructurallySimilar example28_hn hp0 example28_isDetRep_KTilde
  have h41 := htfae.out 4 1
  exact h41.mp ⟨example28S, 1, isDiagSignature_one,
    isStrictJContraction_one_iff.mpr example28_isStrictContraction_conj_KTilde⟩ m hm U

private def example28ReindexEquiv : (Fin 4 × Fin 2) ≃ Fin 4 ⊕ Fin 4 where
  toFun p :=
    match p.1, p.2 with
    | 0, 0 => Sum.inl 0
    | 0, 1 => Sum.inl 1
    | 1, 0 => Sum.inl 2
    | 1, 1 => Sum.inl 3
    | 2, 0 => Sum.inr 0
    | 2, 1 => Sum.inr 1
    | 3, 0 => Sum.inr 2
    | 3, 1 => Sum.inr 3
  invFun q :=
    match q with
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (0, 1)
    | Sum.inl 2 => (1, 0)
    | Sum.inl 3 => (1, 1)
    | Sum.inr 0 => (2, 0)
    | Sum.inr 1 => (2, 1)
    | Sum.inr 2 => (3, 0)
    | Sum.inr 3 => (3, 1)
  left_inv := by rintro ⟨x, r⟩; fin_cases x <;> fin_cases r <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

private noncomputable def example28BlockA : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![2⁻¹, 3 / 2, 3 / 2, 2⁻¹]

private noncomputable def example28BlockAInv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![2, 2 / 3, 2 / 3, 2]

private noncomputable def example28BlockB : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => -4⁻¹
    | 2, 1 | 3, 0 => 4⁻¹
    | _, _ => 0

private noncomputable def example28BlockC : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 2, 0 | 2, 2 => -4⁻¹
    | 3, 1 | 3, 3 => 4⁻¹
    | _, _ => 0

private noncomputable def example28BlockD : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
    | 0, 3 | 1, 2 => -1
    | 2, 1 | 3, 0 => -4⁻¹
    | _, _ => 0

/-- Explicit noncommutative determinant evaluation in Example 2.8: for
$(U_1, U_2) = (V_1^T, V_2^T)$ where `example28K` vanished, the strictly contractive representation
$\widetilde{K}$ satisfies
$\det(I_4 \otimes I_2 - (\widetilde{K} \otimes I_2)(I_2 \otimes U_1 \oplus I_2 \otimes U_2))
= \tfrac{1}{4}$. -/
theorem example28_ncDetRepDet_KTilde_eq_quarter :
    ncDetRepDet example28_hn example28KTilde
      (fun j ↦ (![example28V1, example28V2] j : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) = 4⁻¹ := by
  let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun j ↦ (![example28V1, example28V2] j : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
  have hs0 : ((partEquiv example28_hn).symm 0).1 = 0 := by decide
  have hs1 : ((partEquiv example28_hn).symm 1).1 = 0 := by decide
  have hs2 : ((partEquiv example28_hn).symm 2).1 = 1 := by decide
  have hs3 : ((partEquiv example28_hn).symm 3).1 = 1 := by decide
  have hpencil_entry (x y : Fin 4) (r s : Fin 2) :
      ncPencil example28_hn example28KTilde U (x, r) (y, s) =
        (if x = y ∧ r = s then 1 else 0) -
          example28KTilde x y *
            (if y.1 < 2 then (example28V1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ r s
             else (example28V2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ r s) := by
    simp only [ncPencil_def, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ncBlockDiag_apply, Fin.sum_univ_two,
      Fin.sum_univ_four]
    fin_cases x <;> fin_cases y <;> fin_cases r <;> fin_cases s <;>
      simp [U, hs0, hs1, hs2, hs3]
  have hblocks :
      (ncPencil example28_hn example28KTilde U).reindex
        example28ReindexEquiv example28ReindexEquiv =
        Matrix.fromBlocks example28BlockA example28BlockB example28BlockC example28BlockD := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
    all_goals
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      dsimp only [example28ReindexEquiv]
      rw [hpencil_entry]
      dsimp only [example28BlockA, example28BlockB, example28BlockC, example28BlockD,
        example28KTilde, example28V1, example28V2, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hAAinv : example28BlockA * example28BlockAInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example28BlockA, example28BlockAInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hAinvA : example28BlockAInv * example28BlockA = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example28BlockA, example28BlockAInv, Matrix.mul_apply, Fin.sum_univ_four]
  let : Invertible example28BlockA := ⟨example28BlockAInv, hAinvA, hAAinv⟩
  have hdetA : example28BlockA.det = 9 / 16 := by
    rw [det_fin_four]
    dsimp only [example28BlockA, Matrix.diagonal_apply]
    norm_num
  have hdetS :
      (example28BlockD - example28BlockC * ⅟example28BlockA * example28BlockB).det = 4 / 9 := by
    change (example28BlockD - example28BlockC * example28BlockAInv * example28BlockB).det = 4 / 9
    rw [det_fin_four]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, example28BlockAInv,
      example28BlockB, example28BlockC, example28BlockD, Matrix.of_apply, Matrix.diagonal_apply]
    norm_num
  rw [ncDetRepDet_def, ← Matrix.det_reindex_self example28ReindexEquiv
    (ncPencil example28_hn example28KTilde U), hblocks, Matrix.det_fromBlocks₁₁, hdetA, hdetS]
  norm_num

/-- Consequently, `ncDetRepEval` for `example28KTilde` at $(V_1^T, V_2^T)$ also equals
$\tfrac{1}{4}$. -/
theorem example28_ncDetRepEval_KTilde_eq_quarter :
    ncDetRepEval example28_hn example28Poly example28KTilde
      (fun j ↦ (![example28V1, example28V2] j : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) = 4⁻¹ := by
  rw [ncDetRepEval_def, eval_zero_example28Poly, one_mul,
    example28_ncDetRepDet_KTilde_eq_quarter]

end Example28

/-! ### 3. Genuine Indefinite-Signature Intended-Domain Witness -/

section IndefiniteWitness

/-- Two-block partition $(1, 1)$ of $N = 2$. -/
def indefiniteExampleBlockSizes : Fin 2 → ℕ := ![1, 1]

theorem indefiniteExample_hn : 2 = ∑ j : Fin 2, indefiniteExampleBlockSizes j := by decide

/-- Genuine indefinite diagonal signature matrix $J = \mathrm{diag}(1, -1)$. -/
def indefiniteExampleJ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- $2 \times 2$ matrix $K = \mathrm{diag}(0, 2)$ which is a strict $J$-contraction for
$J = \mathrm{diag}(1, -1)$ while failing to be a Euclidean contraction. -/
def indefiniteExampleK : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![0, 2]

/-- Polynomial $p(z_1, z_2) = 1 - 2 z_2$ represented by `indefiniteExampleK`. -/
noncomputable def indefiniteExamplePoly : MvPolynomial (Fin 2) ℂ :=
  1 - MvPolynomial.C (2 : ℂ) * MvPolynomial.X 1

/-- `indefiniteExampleJ` is a diagonal signature matrix. -/
theorem indefiniteExample_isDiagSignature : IsDiagSignature indefiniteExampleJ := by
  rw [indefiniteExampleJ, isDiagSignature_diagonal_iff]
  intro i; fin_cases i <;> simp

/-- `indefiniteExampleK` is a strict `indefiniteExampleJ`-contraction. -/
theorem indefiniteExample_isStrictJContraction :
    IsStrictJContraction indefiniteExampleJ indefiniteExampleK := by
  rw [isStrictJContraction_iff]
  have hdiag : indefiniteExampleJ - indefiniteExampleK * indefiniteExampleJ * indefiniteExampleKᴴ =
      Matrix.diagonal ![((1 : ℝ) : ℂ), ((3 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [indefiniteExampleJ, indefiniteExampleK, Complex.conj_ofNat]; norm_num
  rw [hdiag]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- `indefiniteExampleK` is **not** a contraction (`1 - K * Kᴴ` is indefinite). -/
theorem indefiniteExample_not_isContraction : ¬ IsContraction indefiniteExampleK := by
  intro hK
  have h1 := hK.dotProduct_mulVec_nonneg ![0, 1]
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.star_apply, Matrix.conjTranspose_apply, indefiniteExampleK,
    Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  norm_num at h1

/-- `indefiniteExampleK` generates a determinantal representation of `indefiniteExamplePoly`. -/
theorem indefiniteExample_isDetRep :
    IsDetRep indefiniteExample_hn indefiniteExamplePoly indefiniteExampleK := by
  intro z
  simp only [indefiniteExamplePoly, map_sub, map_one, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, detRepDet_def, commPencil_def,
    Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : BlockScalar.blockDiagMatrix (partEquiv indefiniteExample_hn)
      (fun j ↦ z j • (1 : Matrix (Fin (indefiniteExampleBlockSizes j))
        (Fin (indefiniteExampleBlockSizes j)) ℂ)) 0 0 = z 0 := by
    have hp0 : partEquiv indefiniteExample_hn ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
    rw [← hp0, BlockScalar.blockDiagMatrix_apply_eq]; simp [hp0]
  have h1 : BlockScalar.blockDiagMatrix (partEquiv indefiniteExample_hn)
      (fun j ↦ z j • (1 : Matrix (Fin (indefiniteExampleBlockSizes j))
        (Fin (indefiniteExampleBlockSizes j)) ℂ)) 1 1 = z 1 := by
    have hp1 : partEquiv indefiniteExample_hn ⟨1, ⟨0, by decide⟩⟩ = 1 := by decide
    rw [← hp1, BlockScalar.blockDiagMatrix_apply_eq]; simp [hp1]
  have h01 : BlockScalar.blockDiagMatrix (partEquiv indefiniteExample_hn)
      (fun j ↦ z j • (1 : Matrix (Fin (indefiniteExampleBlockSizes j))
        (Fin (indefiniteExampleBlockSizes j)) ℂ)) 0 1 = 0 := by
    have hp0 : partEquiv indefiniteExample_hn ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
    have hp1 : partEquiv indefiniteExample_hn ⟨1, ⟨0, by decide⟩⟩ = 1 := by decide
    rw [← hp0, ← hp1, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]
  have h10 : BlockScalar.blockDiagMatrix (partEquiv indefiniteExample_hn)
      (fun j ↦ z j • (1 : Matrix (Fin (indefiniteExampleBlockSizes j))
        (Fin (indefiniteExampleBlockSizes j)) ℂ)) 1 0 = 0 := by
    have hp0 : partEquiv indefiniteExample_hn ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
    have hp1 : partEquiv indefiniteExample_hn ⟨1, ⟨0, by decide⟩⟩ = 1 := by decide
    rw [← hp1, ← hp0, BlockScalar.blockDiagMatrix_apply_ne _ _ (by decide)]
  simp [h0, h1, h01, h10, indefiniteExampleK]

/-- By Theorem 1.2, `indefiniteExamplePoly` has no roots on the noncommutative $2$-torus for any
matrix size $m \ge 1$. -/
theorem indefiniteExample_ncDetRepEval_ne_zero (m : ℕ) (hm : 1 ≤ m)
    (U : Fin 2 → Matrix.unitaryGroup (Fin m) ℂ) :
    ncDetRepEval indefiniteExample_hn indefiniteExamplePoly indefiniteExampleK
      (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0 := by
  have hp0 : MvPolynomial.eval 0 indefiniteExamplePoly ≠ 0 := by
    simp [indefiniteExamplePoly]
  have htfae := tfae_ncDetRepEval_ne_zero_isStructurallySimilar indefiniteExample_hn
    hp0 indefiniteExample_isDetRep
  have h41 := htfae.out 4 1
  exact h41.mp ⟨1, indefiniteExampleJ, indefiniteExample_isDiagSignature, by
    simpa using indefiniteExample_isStrictJContraction⟩ m hm U

end IndefiniteWitness

end Papers.arxiv_2411_05385
