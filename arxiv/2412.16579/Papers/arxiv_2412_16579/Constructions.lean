module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Andrés Armario, Ronan Egan, Hadi
   Kharaghani, Padraig Ó Catháin, "A generalisation of bent vectors for Butson Hadamard
   matrices", arXiv:2412.16579v2, https://arxiv.org/abs/2412.16579, DOI:
   https://doi.org/10.1007/s12095-026-00922-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16579.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic

/-!
# Construction of Conjugate Self-Dual Bent Vectors

Formalization of Section 4 of *A generalisation of bent vectors for Butson Hadamard matrices*
(`arXiv:2412.16579v2`) on canonical carriers under standard Lean axioms:

1. **Tensor products**: row-major vectorization `Φ` (`Matrix.rowMajorVec` and `phiFinVec`),
   Kronecker closure of conjugate self-dual bent vectors, matrix-vector Kronecker identity
   `(A ⊗ₖ B)ᴴ *ᵥ Φ(M) = Φ(Aᴴ * M * B.map star)` (`prop_sd_fbh`), tensor-product corollaries
   (with sharp repair for the third part), and an explicit `BH(6, 3)` → `BH(36, 3)` witness.
2. **Bush-type and unbiased matrices**: `2^(2m)` bent vectors for `BH(4m², 4)` Bush-type
   matrices, `k^n` Butson Hadamard matrices with self-dual and conjugate self-dual bent vectors
   for odd `k` (with sharp repair of the diagonal-block scaling argument), and column bentness
   for unbiased Butson pairs (with counterexample to the non-Hermitian prose claim).
3. **Conjugate self-bent Butson matrices**: rank-1 Fourier projection blocks `Rₐ = rₐᴴ * rₐ`,
   block-circulant symmetric Bush-type matrices `Bₐ ∈ BH(p², p)`, conjugate self-duality of
   columns of `B_{(p-2)a}`, self-bentness at `p = 3`, and explicit `p = 3` verification.
4. **Errata counterexamples**: concrete disproofs using `B₁ ∈ BH(9, 3)` for the literal third
   part of the tensor-product corollary and the diagonal-block-scaling proof claim for odd `k`.
-/

public section

namespace Papers.arxiv_2412_16579

open Matrix Complex
open scoped Kronecker Pointwise

/-! ### 1. Bent Vectors for Tensor Products -/

section TensorProducts

/-- Row-major vectorization `Φ` of an `n × n` matrix as a length-`n * n` vector indexed by
`Fin (n * n)` via `finProdFinEquiv` (sending `(i, j)` to `i * n + j`). -/
def phiFinVec {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) : Fin (n * n) → R :=
  M.rowMajorVec ∘ finProdFinEquiv.symm

/-- Definitional unfolding of `phiFinVec`. -/
theorem phiFinVec_def {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    phiFinVec M = M.rowMajorVec ∘ finProdFinEquiv.symm := by rfl

@[simp, grind =] theorem phiFinVec_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n * n)) :
    phiFinVec M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [phiFinVec_def, Function.comp_apply, rowMajorVec_apply]

/-- Applying `phiFinVec M` at `finProdFinEquiv (i, j)` recovers `M i j`. -/
theorem phiFinVec_finProdFinEquiv {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : phiFinVec M (finProdFinEquiv (i, j)) = M i j := by
  simp

/-- Tensor (Kronecker) product of conjugate self-dual bent vectors is conjugate self-dual bent
for `H ⊗ₖ K`. -/
theorem isConjSelfDualBent_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {k : ℕ} {H : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {x : ι → ℂ} {y : κ → ℂ}
    (hx : IsConjSelfDualBent k H x) (hy : IsConjSelfDualBent k K y) :
    IsConjSelfDualBent k (H ⊗ₖ K) (fun ij ↦ x ij.1 * y ij.2) :=
  isConjSelfDualBent_iff.mpr
    ((isConjSelfDualBent_iff.mp hx).kronecker (isConjSelfDualBent_iff.mp hy))

/-- Action of `(A ⊗ₖ B)ᴴ` on the row-major vectorization `M.rowMajorVec`. -/
theorem prop_sd_fbh {m n p q R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [StarRing R]
    (A : Matrix m p R) (B : Matrix n q R) (M : Matrix m n R) :
    (A ⊗ₖ B)ᴴ *ᵥ M.rowMajorVec = (Aᴴ * M * B.map star).rowMajorVec :=
  Matrix.conjTranspose_kronecker_mulVec_rowMajorVec A B M

/-- Indexed `Fin (n * n)` form of `prop_sd_fbh` via `finProdFinEquiv`. -/
theorem prop_sd_fbh_fin {n : ℕ} {R : Type*} [CommSemiring R] [StarRing R]
    (A B M : Matrix (Fin n) (Fin n) R) :
    ((A ⊗ₖ B)ᴴ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ phiFinVec M =
      phiFinVec (Aᴴ * M * B.map star) := by
  ext k
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp]
  have h := congrFun (prop_sd_fbh A B M) (finProdFinEquiv.symm k)
  rw [Matrix.mulVec, dotProduct] at h
  simpa [phiFinVec_apply, rowMajorVec_apply] using h

private lemma conjTranspose_kronecker_eq {m n p q R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix m p R) (B : Matrix n q R) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [conjTranspose_apply, kroneckerMap_apply, star_mul, mul_comm]

private lemma card_prod_sqrt {ι : Type*} [Fintype ι] :
    (Real.sqrt (Fintype.card (ι × ι)) : ℂ) = Fintype.card ι := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

private lemma rowMajorVec_map_star {m n R : Type*} [Star R] (M : Matrix m n R) :
    (M.map star).rowMajorVec = star M.rowMajorVec := by
  ext ⟨i, j⟩; simp [rowMajorVec_apply]

/-- Corollary part 1: if `H ∈ BH(n, k)`, then `H.rowMajorVec` is conjugate self-dual
`(Hᴴ ⊗ₖ Hᴴ)`-bent. -/
theorem tensors_part1 {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) :
    IsConjSelfDualBent k (Hᴴ ⊗ₖ Hᴴ) H.rowMajorVec := by
  refine isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul
    (hH.conjTranspose.kronecker hH.conjTranspose)
    (fun ij ↦ by rw [rowMajorVec_apply]; exact hH.pow_eq_one ij.1 ij.2) (μ := 1) norm_one ?_)
  rw [← conjTranspose_kronecker_eq, prop_sd_fbh, hH.isHadamard.conjTranspose_mul,
    Matrix.smul_mul, Matrix.one_mul, rowMajorVec_smul, rowMajorVec_map_star, card_prod_sqrt,
    one_smul]

/-- Corollary part 2: if `H, M ∈ BH(n, k)` commute, then `M.rowMajorVec` is self-dual
`(H ⊗ₖ H.map star)`-bent. -/
theorem tensors_part2 {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {H M : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) (hM : M.IsButsonHadamard k)
    (hcomm : H * M = M * H) :
    IsSelfDualBent k (H ⊗ₖ H.map star) M.rowMajorVec := by
  refine isSelfDualBent_iff.mpr (.of_mulVec_eq_smul
    (hH.kronecker hH.map_star)
    (fun ij ↦ by rw [rowMajorVec_apply]; exact hM.pow_eq_one ij.1 ij.2) (μ := 1) norm_one ?_)
  have hkt : (Hᴴ ⊗ₖ Hᵀ)ᴴ = H ⊗ₖ H.map star := by
    rw [conjTranspose_kronecker_eq, conjTranspose_conjTranspose]; rfl
  have hmul : H * M * Hᴴ = (Fintype.card ι : ℂ) • M := by
    calc H * M * Hᴴ = M * H * Hᴴ := by rw [hcomm]
      _ = M * (H * Hᴴ) := Matrix.mul_assoc M H Hᴴ
      _ = M * ((Fintype.card ι : ℂ) • 1) := by rw [hH.isHadamard.mul_conjTranspose]
      _ = (Fintype.card ι : ℂ) • M := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [← hkt, prop_sd_fbh, conjTranspose_conjTranspose, show (Hᵀ).map star = Hᴴ from rfl, hmul,
    rowMajorVec_smul, card_prod_sqrt, one_smul]

/-- Sharp repair of Corollary part 3: if `H, M ∈ BH(n, k)` satisfy `H * Mᴴ = M * Hᴴ` and `M` is
symmetric, then `M.rowMajorVec` is conjugate self-dual `(H ⊗ₖ Hᵀ)ᴴ`-bent. (The literal claim for
`H ⊗ₖ Hᵀ` fails; see `tensors_part3_counterexample`.) -/
theorem tensors_part3 {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {H M : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) (hM : M.IsButsonHadamard k)
    (hamic : H * Mᴴ = M * Hᴴ) (hMsym : M.IsSymm) :
    IsConjSelfDualBent k (H ⊗ₖ Hᵀ)ᴴ M.rowMajorVec := by
  refine isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul
    (hH.kronecker hH.transpose).conjTranspose
    (fun ij ↦ by rw [rowMajorVec_apply]; exact hM.pow_eq_one ij.1 ij.2) (μ := 1) norm_one ?_)
  have hMconj : Mᴴ = M.map star := by
    ext i j; rw [conjTranspose_apply, hMsym.apply i j, Matrix.map_apply]
  have hmul : Hᴴ * M * Hᴴ = (Fintype.card ι : ℂ) • M.map star := by
    calc Hᴴ * M * Hᴴ = Hᴴ * (M * Hᴴ) := Matrix.mul_assoc Hᴴ M Hᴴ
      _ = Hᴴ * (H * Mᴴ) := by rw [hamic]
      _ = (Hᴴ * H) * Mᴴ := (Matrix.mul_assoc Hᴴ H Mᴴ).symm
      _ = ((Fintype.card ι : ℂ) • 1) * Mᴴ := by rw [hH.isHadamard.conjTranspose_mul]
      _ = (Fintype.card ι : ℂ) • Mᴴ := by rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (Fintype.card ι : ℂ) • M.map star := by rw [hMconj]
  rw [prop_sd_fbh, show (Hᵀ).map star = Hᴴ from rfl, hmul, rowMajorVec_smul,
    rowMajorVec_map_star, card_prod_sqrt, one_smul]

/-- Logarithmic phase matrix in `ZMod 3` for the `BH(6, 3)` Butson Hadamard matrix. -/
def bh63Log : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 2, 2;
     0, 1, 0, 2, 1, 2;
     0, 1, 2, 0, 2, 1;
     0, 2, 1, 2, 0, 1;
     0, 2, 2, 1, 1, 0]

/-- Definitional unfolding of `bh63Log`. -/
theorem bh63Log_def :
    bh63Log = !![0, 0, 0, 0, 0, 0;
                 0, 0, 1, 1, 2, 2;
                 0, 1, 0, 2, 1, 2;
                 0, 1, 2, 0, 2, 1;
                 0, 2, 1, 2, 0, 1;
                 0, 2, 2, 1, 1, 0] := by rfl

@[simp, grind =] theorem bh63Log_apply (i j : Fin 6) :
    bh63Log i j = !![0, 0, 0, 0, 0, 0;
                      0, 0, 1, 1, 2, 2;
                      0, 1, 0, 2, 1, 2;
                      0, 1, 2, 0, 2, 1;
                      0, 2, 1, 2, 0, 1;
                      0, 2, 2, 1, 1, 0] i j := by rfl

/-- Explicit complex `BH(6, 3)` matrix built from `bh63Log`. -/
noncomputable def bh63Matrix : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦ zetaRoot 3 ^ (bh63Log i j).val

/-- Definitional unfolding of `bh63Matrix`. -/
theorem bh63Matrix_def :
    bh63Matrix = Matrix.of fun i j ↦ zetaRoot 3 ^ (bh63Log i j).val := by rfl

@[simp, grind =] theorem bh63Matrix_apply (i j : Fin 6) :
    bh63Matrix i j = zetaRoot 3 ^ (bh63Log i j).val := by rfl

private lemma bh63Log_diff_card :
    ∀ i j : Fin 6, i ≠ j → ∀ c : ZMod 3,
      (Finset.univ.filter fun k : Fin 6 ↦ bh63Log i k - bh63Log j k = c).card = 2 := by
  decide

private lemma sum_stdAddChar_zmod (p : ℕ) [NeZero p] (hp : 1 < p) :
    ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
  have hne : (ZMod.stdAddChar (N := p)) ≠ 0 := by
    intro h
    have h1 := AddChar.ext_iff.mp h (1 : ZMod p)
    have hinj := ZMod.injective_stdAddChar (N := p) (h1.trans (AddChar.map_zero_eq_one _).symm)
    have : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero hinj
  rw [AddChar.sum_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- `bh63Matrix` is a Butson Hadamard matrix in `BH(6, 3)`. -/
theorem isButsonHadamard_bh63Matrix : bh63Matrix.IsButsonHadamard 3 := by
  refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun i j ↦ ?_) ?_
  · rw [bh63Matrix_apply, ← pow_mul, mul_comm _ 3, pow_mul, zetaRoot_pow_eq_one (by decide),
      one_pow]
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, bh63Matrix_apply,
      zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hterm : ∀ k : Fin 6,
        ZMod.stdAddChar (bh63Log i k) * star (ZMod.stdAddChar (bh63Log j k)) =
          ZMod.stdAddChar (bh63Log i k - bh63Log j k) := fun k ↦ by
      rw [star_eq_inv_of_pow_eq_one (by decide) ((pow_eq_one_iff_exists_zmod 3).mpr ⟨_, rfl⟩),
        ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp [Finset.card_univ, Fintype.card_fin]
    · simp only [hij, ↓reduceIte]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun k : Fin 6 ↦ bh63Log i k - bh63Log j k)
        (t := (Finset.univ : Finset (ZMod 3))) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ c : ZMod 3,
          (∑ k ∈ Finset.univ.filter (fun k : Fin 6 ↦ bh63Log i k - bh63Log j k = c),
            ZMod.stdAddChar (bh63Log i k - bh63Log j k)) = (2 : ℂ) * ZMod.stdAddChar c := by
        intro c
        calc (∑ k ∈ Finset.univ.filter (fun k : Fin 6 ↦ bh63Log i k - bh63Log j k = c),
                ZMod.stdAddChar (bh63Log i k - bh63Log j k))
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin 6 ↦ bh63Log i k - bh63Log j k = c),
                ZMod.stdAddChar c := Finset.sum_congr rfl fun k hk ↦ by
              rw [(Finset.mem_filter.mp hk).2]
          _ = (2 : ℂ) * ZMod.stdAddChar c := by
              rw [Finset.sum_const, bh63Log_diff_card i j hij c, nsmul_eq_mul]; norm_num
      simp_rw [hfib, ← Finset.mul_sum, sum_stdAddChar_zmod 3 (by decide), mul_zero]

/-- Existence of `BH(36, 3)` matrices admitting self-dual and conjugate self-dual bent vectors,
constructed from `bh63Matrix`. -/
theorem exists_bh36_3_selfDual_and_conjSelfDual :
    ∃ H₁ H₂ : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ,
      H₁.IsButsonHadamard 3 ∧ (∃ x, IsSelfDualBent 3 H₁ x) ∧
        H₂.IsButsonHadamard 3 ∧ (∃ y, IsConjSelfDualBent 3 H₂ y) :=
  ⟨bh63Matrix ⊗ₖ bh63Matrix.map star, bh63Matrixᴴ ⊗ₖ bh63Matrixᴴ,
    isButsonHadamard_bh63Matrix.kronecker isButsonHadamard_bh63Matrix.map_star,
    ⟨bh63Matrix.rowMajorVec,
      tensors_part2 isButsonHadamard_bh63Matrix isButsonHadamard_bh63Matrix rfl⟩,
    isButsonHadamard_bh63Matrix.conjTranspose.kronecker isButsonHadamard_bh63Matrix.conjTranspose,
    ⟨bh63Matrix.rowMajorVec, tensors_part1 isButsonHadamard_bh63Matrix⟩⟩

end TensorProducts

/-! ### 2. Many Bent Vectors from Bush-Type and Unbiased Matrices -/

section BushAndUnbiased

private lemma finite_pow_eq_one_vec {ι : Type*} [Finite ι] {k : ℕ} (hk : 0 < k) :
    {x : ι → ℂ | ∀ i, x i ^ k = 1}.Finite := by
  have : NeZero k := ⟨hk.ne'⟩
  have := Fintype.ofFinite ι
  refine (Set.finite_range (fun (v : ι → ZMod k) (i : ι) ↦
    (ZMod.stdAddChar (v i) : ℂ))).subset ?_
  intro x hx
  exact ⟨vecRootLog k x, funext fun i ↦ stdAddChar_vecRootLog hx i⟩

private lemma bushType_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {H : Matrix (ι × ι) (ι × ι) ℂ} (hH : IsBushType k H) (i a b : ι) :
    H (i, a) (i, b) = 1 := by
  have hsum : ∑ b' : ι, H (i, a) (i, b') = (Fintype.card ι : ℂ) := by
    simpa using (isBushType_iff_block_sums.mp hH).2.1 i i a
  have hnorm : ∀ b' : ι, ‖H (i, a) (i, b')‖ = 1 := fun b' ↦
    Complex.norm_eq_one_of_pow_eq_one (hH.isButson.pow_eq_one (i, a) (i, b'))
      hH.isButson.k_pos.ne'
  have hnonneg : ∀ b' ∈ (Finset.univ : Finset ι), 0 ≤ 1 - (H (i, a) (i, b')).re :=
    fun b' _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hnorm b'))
  have hsum_zero : ∑ b' : ι, (1 - (H (i, a) (i, b')).re) = 0 := by
    have hre := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hre,
      sub_self]
  have hre1 : (H (i, a) (i, b)).re = 1 := by
    have hb := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero b (Finset.mem_univ b)
    linarith
  have him0 : (H (i, a) (i, b)).im = 0 := by
    have hns : Complex.normSq (H (i, a) (i, b)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm b, one_pow]
    rw [Complex.normSq_apply, hre1, one_mul] at hns
    nlinarith
  exact Complex.ext hre1 him0

/-- A Bush-type `BH(4m², 4)` matrix admits at least `2^(2m)` self-dual `H`-bent vectors and at
least `2^(2m)` conjugate self-dual `(-H)`-bent vectors. -/
theorem bushType_four_card_bent {m : ℕ}
    {H : Matrix (Fin (2 * m) × Fin (2 * m)) (Fin (2 * m) × Fin (2 * m)) ℂ}
    (hH : IsBushType 4 H) :
    2 ^ (2 * m) ≤ {x | IsSelfDualBent 4 H x}.ncard ∧
      2 ^ (2 * m) ≤ {x | IsConjSelfDualBent 4 (-H) x}.ncard := by
  let vec : (Fin (2 * m) → Bool) → (Fin (2 * m) × Fin (2 * m) → ℂ) :=
    fun u p ↦ if u p.1 then Complex.I else -Complex.I
  have hinj : Function.Injective vec := by
    intro u v huv; ext i
    have hi := congrFun huv (i, i)
    dsimp only [vec] at hi
    cases hu : u i <;> cases hv : v i <;> simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hi
    · rfl
    · exact absurd hi (by norm_num [Complex.ext_iff])
    · exact absurd hi (by norm_num [Complex.ext_iff])
    · rfl
  have hpow : ∀ u p, vec u p ^ 4 = 1 := fun u p ↦ by
    dsimp only [vec]; split_ifs <;> norm_num [Complex.I_sq]
  have hmul : ∀ u, H *ᵥ vec u =
      (Real.sqrt (Fintype.card (Fin (2 * m) × Fin (2 * m))) : ℂ) • ((1 : ℂ) • vec u) := by
    intro u; ext ⟨i, a⟩
    rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, one_mul, card_prod_sqrt,
      Fintype.card_fin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin (2 * m),
        (∑ b : Fin (2 * m), H (i, a) (j, b) * vec u (j, b)) =
          if i = j then ((2 * m : ℕ) : ℂ) * vec u (j, a) else 0 := fun j ↦ by
      have hvec : ∀ b : Fin (2 * m), vec u (j, b) = vec u (j, a) := fun _ ↦ rfl
      simp_rw [hvec, ← Finset.sum_mul, (isBushType_iff_block_sums.mp hH).2.1 i j a,
        Fintype.card_fin]
      split_ifs <;> simp
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hstar : ∀ u, -(vec u) = star (vec u) := fun u ↦ by
    ext ⟨i, a⟩; dsimp only [vec]; simp only [Pi.neg_apply, Pi.star_apply]; split_ifs <;> simp
  have hsub₁ : Set.range vec ⊆ {x | IsSelfDualBent 4 H x} := by
    rintro _ ⟨u, rfl⟩
    exact isSelfDualBent_iff.mpr (.of_mulVec_eq_smul hH.isButson (hpow u) norm_one (hmul u))
  have hsub₂ : Set.range vec ⊆ {x | IsConjSelfDualBent 4 (-H) x} := by
    rintro _ ⟨u, rfl⟩
    refine isConjSelfDualBent_iff.mpr
      (.of_mulVec_eq_smul (hH.isButson.neg (by decide)) (hpow u) (μ := 1) norm_one ?_)
    rw [Matrix.neg_mulVec, hmul u, one_smul, ← smul_neg, hstar u, one_smul]
  have hfin₁ : {x | IsSelfDualBent 4 H x}.Finite :=
    (finite_pow_eq_one_vec (ι := Fin (2 * m) × Fin (2 * m)) (by decide)).subset fun x hx ↦
      (isSelfDualBent_iff.mp hx).isBent.pow_eq_one
  have hfin₂ : {x | IsConjSelfDualBent 4 (-H) x}.Finite :=
    (finite_pow_eq_one_vec (ι := Fin (2 * m) × Fin (2 * m)) (by decide)).subset fun x hx ↦
      (isConjSelfDualBent_iff.mp hx).isBent.pow_eq_one
  have hcard : (Set.range vec).ncard = 2 ^ (2 * m) := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hcard ▸ Set.ncard_le_ncard hsub₁ hfin₁, hcard ▸ Set.ncard_le_ncard hsub₂ hfin₂⟩

/-- A Bush-type `BH(4m², 4)` matrix over any finite index type `ι` of cardinality `2 * m` admits
at least `2^(2m)` self-dual `H`-bent vectors and at least `2^(2m)` conjugate self-dual
`(-H)`-bent vectors. -/
theorem bushType_four_card_bent_of_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {H : Matrix (ι × ι) (ι × ι) ℂ} (hH : IsBushType 4 H) :
    2 ^ (2 * m) ≤ {x | IsSelfDualBent 4 H x}.ncard ∧
      2 ^ (2 * m) ≤ {x | IsConjSelfDualBent 4 (-H) x}.ncard := by
  let vec : (ι → Bool) → (ι × ι → ℂ) := fun u p ↦ if u p.1 then Complex.I else -Complex.I
  have hinj : Function.Injective vec := by
    intro u v huv; ext i
    have hi := congrFun huv (i, i)
    dsimp only [vec] at hi
    cases hu : u i <;> cases hv : v i <;>
      simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hi
    · rfl
    · exact absurd hi (by norm_num [Complex.ext_iff])
    · exact absurd hi (by norm_num [Complex.ext_iff])
    · rfl
  have hpow : ∀ u p, vec u p ^ 4 = 1 := fun u p ↦ by
    dsimp only [vec]; split_ifs <;> norm_num [Complex.I_sq]
  have hmul : ∀ u, H *ᵥ vec u =
      (Real.sqrt (Fintype.card (ι × ι)) : ℂ) • ((1 : ℂ) • vec u) := by
    intro u; ext ⟨i, a⟩
    rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, one_mul, card_prod_sqrt,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner : ∀ j : ι,
        (∑ b : ι, H (i, a) (j, b) * vec u (j, b)) =
          if i = j then (Fintype.card ι : ℂ) * vec u (j, a) else 0 := fun j ↦ by
      have hvec : ∀ b : ι, vec u (j, b) = vec u (j, a) := fun _ ↦ rfl
      simp_rw [hvec, ← Finset.sum_mul, (isBushType_iff_block_sums.mp hH).2.1 i j a]
      split_ifs <;> simp
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hstar : ∀ u, -(vec u) = star (vec u) := fun u ↦ by
    ext ⟨i, a⟩; dsimp only [vec]; simp only [Pi.neg_apply, Pi.star_apply]; split_ifs <;> simp
  have hsub₁ : Set.range vec ⊆ {x | IsSelfDualBent 4 H x} := by
    rintro _ ⟨u, rfl⟩
    exact isSelfDualBent_iff.mpr (.of_mulVec_eq_smul hH.isButson (hpow u) norm_one (hmul u))
  have hsub₂ : Set.range vec ⊆ {x | IsConjSelfDualBent 4 (-H) x} := by
    rintro _ ⟨u, rfl⟩
    refine isConjSelfDualBent_iff.mpr
      (.of_mulVec_eq_smul (hH.isButson.neg (by decide)) (hpow u) (μ := 1) norm_one ?_)
    rw [Matrix.neg_mulVec, hmul u, one_smul, ← smul_neg, hstar u, one_smul]
  have hfin₁ : {x | IsSelfDualBent 4 H x}.Finite :=
    (finite_pow_eq_one_vec (ι := ι × ι) (by decide)).subset fun x hx ↦
      (isSelfDualBent_iff.mp hx).isBent.pow_eq_one
  have hfin₂ : {x | IsConjSelfDualBent 4 (-H) x}.Finite :=
    (finite_pow_eq_one_vec (ι := ι × ι) (by decide)).subset fun x hx ↦
      (isConjSelfDualBent_iff.mp hx).isBent.pow_eq_one
  have hncard : (Set.range vec).ncard = 2 ^ (2 * m) := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_bool, Nat.card_eq_fintype_card, hcard]
  exact ⟨hncard ▸ Set.ncard_le_ncard hsub₁ hfin₁, hncard ▸ Set.ncard_le_ncard hsub₂ hfin₂⟩

/-- Diagonal-block scaling of a block matrix `H` by `k`-th roots of unity `ζₖ ^ (u i).val`. -/
noncomputable def bushDiagScale {ι : Type*} [DecidableEq ι] (k : ℕ)
    (H : Matrix (ι × ι) (ι × ι) ℂ) (u : ι → ZMod k) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then zetaRoot k ^ (u p.1).val * H p q else H p q

/-- Definitional unfolding of `bushDiagScale`. -/
theorem bushDiagScale_def {ι : Type*} [DecidableEq ι] (k : ℕ)
    (H : Matrix (ι × ι) (ι × ι) ℂ) (u : ι → ZMod k) :
    bushDiagScale k H u =
      Matrix.of fun p q ↦ if p.1 = q.1 then zetaRoot k ^ (u p.1).val * H p q else H p q := by
  rfl

@[simp, grind =] theorem bushDiagScale_apply {ι : Type*} [DecidableEq ι] (k : ℕ)
    (H : Matrix (ι × ι) (ι × ι) ℂ) (u : ι → ZMod k) (p q : ι × ι) :
    bushDiagScale k H u p q =
      if p.1 = q.1 then zetaRoot k ^ (u p.1).val * H p q else H p q := by
  rfl

/-- Diagonal-block scaling of a Bush-type `BH(n², k)` matrix preserves `BH(n², k)`. -/
theorem isButsonHadamard_bushDiagScale {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {H : Matrix (ι × ι) (ι × ι) ℂ} (hH : IsBushType k H) (u : ι → ZMod k) :
    (bushDiagScale k H u).IsButsonHadamard k := by
  have hk_ne : k ≠ 0 := hH.isButson.k_pos.ne'
  refine IsButsonHadamard.of_mul_conjTranspose hH.isButson.k_pos (fun p q ↦ ?_) ?_
  · rw [bushDiagScale_apply]; split_ifs
    · rw [mul_pow, ← pow_mul, mul_comm _ k, pow_mul, zetaRoot_pow_eq_one hk_ne, one_pow,
        one_mul, hH.isButson.pow_eq_one]
    · exact hH.isButson.pow_eq_one p q
  · have hmul_eq : bushDiagScale k H u * (bushDiagScale k H u)ᴴ = H * Hᴴ := by
      ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i₁ = i₂
      · subst hij
        by_cases hj : i₁ = j
        · subst hj
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [bushDiagScale_apply, ↓reduceIte, star_mul]
          have hnorm : zetaRoot k ^ (u i₁).val * star (zetaRoot k ^ (u i₁).val) = 1 := by
            rw [RCLike.star_def, Complex.mul_conj', norm_pow, norm_zetaRoot hk_ne, one_pow,
              Complex.ofReal_one, one_pow]
          calc (zetaRoot k ^ (u i₁).val * H (i₁, a₁) (i₁, b)) *
                  (star (H (i₁, a₂) (i₁, b)) * star (zetaRoot k ^ (u i₁).val))
              = (zetaRoot k ^ (u i₁).val * star (zetaRoot k ^ (u i₁).val)) *
                  (H (i₁, a₁) (i₁, b) * star (H (i₁, a₂) (i₁, b))) := by ring
            _ = H (i₁, a₁) (i₁, b) * star (H (i₁, a₂) (i₁, b)) := by rw [hnorm, one_mul]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [bushDiagScale_apply, hj]
      · by_cases hj₁ : i₁ = j
        · subst hj₁
          have h0 : (∑ b : ι, H (i₁, a₁) (i₁, b) * star (H (i₂, a₂) (i₁, b))) = 0 := by
            have h1 : ∀ b : ι, H (i₁, a₁) (i₁, b) = 1 := fun b ↦ bushType_diag_eq_one hH i₁ a₁ b
            have hsum := (isBushType_iff_block_sums.mp hH).2.1 i₂ i₁ a₂
            rw [ite_eq_right_iff.mpr (fun (h : i₂ = i₁) ↦ absurd h.symm hij)] at hsum
            simp_rw [h1, one_mul, ← star_sum, hsum, star_zero]
          have h0' : (∑ b : ι, bushDiagScale k H u (i₁, a₁) (i₁, b) *
              star (bushDiagScale k H u (i₂, a₂) (i₁, b))) = 0 := by
            have hterm' : ∀ b : ι,
                bushDiagScale k H u (i₁, a₁) (i₁, b) *
                  star (bushDiagScale k H u (i₂, a₂) (i₁, b)) =
                  zetaRoot k ^ (u i₁).val * (H (i₁, a₁) (i₁, b) * star (H (i₂, a₂) (i₁, b))) :=
              fun b ↦ by
                rw [bushDiagScale_apply]; dsimp only
                rw [ite_eq_left_iff.mpr (fun (h : ¬ i₁ = i₁) ↦ absurd rfl h),
                  bushDiagScale_apply]; dsimp only
                rw [ite_eq_right_iff.mpr (fun (h : i₂ = i₁) ↦ absurd h.symm hij), mul_assoc]
            simp_rw [hterm', ← Finset.mul_sum, h0, mul_zero]
          rw [h0, h0']
        · by_cases hj₂ : i₂ = j
          · subst hj₂
            have h0 : (∑ b : ι, H (i₁, a₁) (i₂, b) * star (H (i₂, a₂) (i₂, b))) = 0 := by
              have h1 : ∀ b : ι, H (i₂, a₂) (i₂, b) = 1 :=
                fun b ↦ bushType_diag_eq_one hH i₂ a₂ b
              simp_rw [h1, star_one, mul_one,
                (isBushType_iff_block_sums.mp hH).2.1 i₁ i₂ a₁,
                ite_eq_right_iff.mpr (fun (h : i₁ = i₂) ↦ absurd h hij)]
            have h0' : (∑ b : ι, bushDiagScale k H u (i₁, a₁) (i₂, b) *
                star (bushDiagScale k H u (i₂, a₂) (i₂, b))) = 0 := by
              have hterm' : ∀ b : ι,
                  bushDiagScale k H u (i₁, a₁) (i₂, b) *
                    star (bushDiagScale k H u (i₂, a₂) (i₂, b)) =
                    (H (i₁, a₁) (i₂, b) * star (H (i₂, a₂) (i₂, b))) *
                      star (zetaRoot k ^ (u i₂).val) := fun b ↦ by
                rw [bushDiagScale_apply]; dsimp only
                rw [ite_eq_right_iff.mpr (fun (h : i₁ = i₂) ↦ absurd h hj₁),
                  bushDiagScale_apply]; dsimp only
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), star_mul]
                ring
              simp_rw [hterm', ← Finset.sum_mul, h0, zero_mul]
            rw [h0, h0']
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [bushDiagScale_apply, hj₁, hj₂]
    rw [hmul_eq, hH.isButson.isHadamard.mul_conjTranspose]

/-- For odd `k`, diagonal-block scaling `bushDiagScale k H u` admits the conjugate self-dual
bent vector `(i, a) ↦ ζₖ ^ ((u i).val * ((k - 1) / 2))`. (Note: the paper's proof claim that
`α = (k + 1) / 2` gives a self-dual bent vector fails in general; see
`bush_oddk_proof_counterexample`.) -/
theorem bushDiagScale_conjSelfDual {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_odd : Odd k) {H : Matrix (ι × ι) (ι × ι) ℂ} (hH : IsBushType k H) (u : ι → ZMod k) :
    IsConjSelfDualBent k (bushDiagScale k H u)
      (fun p ↦ zetaRoot k ^ ((u p.1).val * ((k - 1) / 2))) := by
  have : NeZero k := ⟨hk_odd.pos.ne'⟩
  let x : ι × ι → ℂ := fun p ↦ zetaRoot k ^ ((u p.1).val * ((k - 1) / 2))
  refine isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul (isButsonHadamard_bushDiagScale hH u)
    (fun p ↦ by
      rw [← pow_mul, mul_comm _ k, pow_mul, zetaRoot_pow_eq_one hk_odd.pos.ne', one_pow])
    (μ := 1) norm_one ?_)
  ext ⟨i, a⟩
  change (bushDiagScale k H u *ᵥ x) (i, a) =
    ((Real.sqrt (Fintype.card (ι × ι)) : ℂ) • ((1 : ℂ) • star x)) (i, a)
  rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, one_mul, card_prod_sqrt,
    Pi.star_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ j : ι, (∑ b : ι, bushDiagScale k H u (i, a) (j, b) * x (j, b)) =
      if i = j then (Fintype.card ι : ℂ) * (zetaRoot k ^ (u i).val * x (i, a)) else 0 :=
    fun j ↦ by
      have hx : ∀ b : ι, x (j, b) = x (j, a) := fun _ ↦ rfl
      simp_rw [hx, ← Finset.sum_mul]
      by_cases hij : i = j
      · subst hij
        have hdiag : ∀ b : ι, bushDiagScale k H u (i, a) (i, b) = zetaRoot k ^ (u i).val :=
          fun b ↦ by simp [bushDiagScale_apply, bushType_diag_eq_one hH i a b]
        rw [Finset.sum_congr rfl fun b _ ↦ hdiag b, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_assoc, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hoff : (∑ b : ι, bushDiagScale k H u (i, a) (j, b)) = 0 := by
          simp [bushDiagScale_apply, hij, (isBushType_iff_block_sums.mp hH).2.1 i j a]
        rw [hoff, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  dsimp only [x]
  rw [zetaRoot_pow_nat_eq_stdAddChar, zetaRoot_pow_nat_eq_stdAddChar, ← AddChar.map_add_eq_mul,
    star_eq_inv_of_pow_eq_one hk_odd.pos.ne' ((pow_eq_one_iff_exists_zmod k).mpr ⟨_, rfl⟩),
    ← AddChar.map_neg_eq_inv]
  congr 1
  rw [eq_neg_iff_add_eq_zero]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hodd : 1 + ((k - 1) / 2 : ℕ) + ((k - 1) / 2 : ℕ) = k := by
    obtain ⟨m, hm⟩ := hk_odd; omega
  calc u i + u i * ((k - 1) / 2 : ℕ) + u i * ((k - 1) / 2 : ℕ)
      = u i * (1 + ((k - 1) / 2 : ℕ) + ((k - 1) / 2 : ℕ) : ℕ) := by push_cast; ring
    _ = u i * (k : ZMod k) := by rw [hodd]
    _ = 0 := by rw [CharP.cast_eq_zero, mul_zero]

/-- If `k` is odd and `H` is a Bush-type `BH(n², k)` matrix, there exist at least `kⁿ` matrices
in `BH(n², k)` each admitting both a self-dual and a conjugate self-dual bent vector. -/
theorem bush_oddk {n k : ℕ} (hk_odd : Odd k)
    {H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hH : IsBushType k H) :
    k ^ n ≤ {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ |
      M.IsButsonHadamard k ∧ (∃ x, IsSelfDualBent k M x) ∧
        (∃ y, IsConjSelfDualBent k M y)}.ncard := by
  have : NeZero k := ⟨hk_odd.pos.ne'⟩
  let S : Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
    {M | M.IsButsonHadamard k ∧ (∃ x, IsSelfDualBent k M x) ∧
      (∃ y, IsConjSelfDualBent k M y)}
  have hS_fin : S.Finite := by
    let fromLog : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod k) →
        Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      fun L ↦ Matrix.of fun p q ↦ ZMod.stdAddChar (L p q)
    refine (Set.finite_range fromLog).subset ?_
    intro M hM
    refine ⟨butsonLog k M, ?_⟩
    ext p q
    simp only [fromLog, Matrix.of_apply, butsonLog_apply]
    exact stdAddChar_rootLog (hM.1.pow_eq_one p q)
  cases n with
  | zero =>
    have hx : IsSelfDualBent k H (fun _ ↦ 1) :=
      isSelfDualBent_iff.mpr (.of_mulVec_eq_smul hH.isButson (fun p ↦ Fin.elim0 p.1)
        (μ := 1) norm_one (by ext p; exact Fin.elim0 p.1))
    have hy : IsConjSelfDualBent k H (fun _ ↦ 1) :=
      isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul hH.isButson (fun p ↦ Fin.elim0 p.1)
        (μ := 1) norm_one (by ext p; exact Fin.elim0 p.1))
    have hH_mem : H ∈ S := ⟨hH.isButson, ⟨_, hx⟩, ⟨_, hy⟩⟩
    have hle := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hH_mem) hS_fin
    rw [Set.ncard_singleton] at hle
    rw [pow_zero]
    exact hle
  | succ m =>
    let w : (Fin m → ZMod k) → Fin (m + 1) → ZMod k := Fin.cases 0
    let D : (Fin m → ZMod k) →
        Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℂ :=
      fun v ↦ Matrix.diagonal (fun p ↦ zetaRoot k ^ (w v p.1).val)
    let M : ZMod k × (Fin m → ZMod k) →
        Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℂ :=
      fun cv ↦ zetaRoot k ^ cv.1.val • (D cv.2 * H * (D cv.2)ᴴ)
    have hM_entry : ∀ (c : ZMod k) (v : Fin m → ZMod k) (i a j b : Fin (m + 1)),
        M (c, v) (i, a) (j, b) =
          zetaRoot k ^ c.val * zetaRoot k ^ (w v i).val * H (i, a) (j, b) *
            star (zetaRoot k ^ (w v j).val) := fun c v i a j b ↦ by
      simp only [M, D, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.diagonal_mul,
        diagonal_conjTranspose, Matrix.mul_diagonal, Pi.star_apply]
      ring
    have hinj : Function.Injective M := by
      rintro ⟨c₁, v₁⟩ ⟨c₂, v₂⟩ heq
      have h00 := congrArg (fun A ↦ A (0, 0) (0, 0)) heq
      rw [hM_entry, hM_entry] at h00
      have hw0 : ∀ v, w v 0 = 0 := fun v ↦ rfl
      simp only [hw0, ZMod.val_zero, pow_zero, bushType_diag_eq_one hH 0 0 0, mul_one,
        star_one, zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val] at h00
      have hc : c₁ = c₂ := ZMod.injective_stdAddChar h00
      subst hc
      congr 1; ext j
      have hj0 := congrArg (fun A ↦ A (j.succ, 0) (0, 0)) heq
      rw [hM_entry, hM_entry] at hj0
      have hws : ∀ v, w v j.succ = v j := fun v ↦ rfl
      simp only [hw0, hws, ZMod.val_zero, pow_zero, star_one, mul_one] at hj0
      have hzc : zetaRoot k ^ c₁.val ≠ 0 :=
        pow_ne_zero _ (fun hz ↦ by
          have := zetaRoot_pow_eq_one hk_odd.pos.ne'; rw [hz, zero_pow hk_odd.pos.ne'] at this
          exact one_ne_zero this.symm)
      have hHnz : H (j.succ, 0) (0, 0) ≠ 0 :=
        fun hz ↦ by
          have := hH.isButson.pow_eq_one (j.succ, 0) (0, 0)
          rw [hz, zero_pow hk_odd.pos.ne'] at this
          exact one_ne_zero this.symm
      rw [mul_assoc, mul_assoc] at hj0
      have hv := mul_right_cancel₀ hHnz (mul_left_cancel₀ hzc hj0)
      rw [zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val,
        zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val] at hv
      exact ZMod.injective_stdAddChar hv
    have hmem : Set.range M ⊆ S := by
      rintro _ ⟨⟨c, v⟩, rfl⟩
      have hD : IsButsonMonomial k (D v) := by
        rw [isButsonMonomial_iff]
        refine ⟨hk_odd.pos, 1, fun p ↦ zetaRoot k ^ (w v p.1).val, fun p ↦ ?_, by simp [D]⟩
        have hp : (zetaRoot k ^ (w v p.1).val) ^ k = 1 := by
          rw [← pow_mul, mul_comm _ k, pow_mul, zetaRoot_pow_eq_one hk_odd.pos.ne', one_pow]
        have hn : ‖zetaRoot k ^ (w v p.1).val‖ = 1 :=
          Complex.norm_eq_one_of_pow_eq_one hp hk_odd.pos.ne'
        refine ⟨hp, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩ <;>
          [rw [RCLike.star_def, RCLike.conj_mul, hn, RCLike.ofReal_one, one_pow];
           rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hn, RCLike.ofReal_one, one_pow]]
      have hcpow : (zetaRoot k ^ c.val) ^ k = 1 := by
        rw [← pow_mul, mul_comm _ k, pow_mul, zetaRoot_pow_eq_one hk_odd.pos.ne', one_pow]
      have hcnorm : ‖zetaRoot k ^ c.val‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hcpow hk_odd.pos.ne'
      have hcu : zetaRoot k ^ c.val ∈ unitary ℂ := Unitary.mem_iff.mpr ⟨
        by rw [RCLike.star_def, RCLike.conj_mul, hcnorm, RCLike.ofReal_one, one_pow],
        by rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hcnorm, RCLike.ofReal_one, one_pow]⟩
      have hBH : (M (c, v)).IsButsonHadamard k :=
        (isButsonHadamard_monomial_act hH.isButson hD hD).smul hcu hcpow
      let ones : Fin (m + 1) × Fin (m + 1) → ℂ := fun _ ↦ 1
      have hmul_ones : M (c, v) *ᵥ ones =
          (Real.sqrt (Fintype.card (Fin (m + 1) × Fin (m + 1))) : ℂ) •
            (zetaRoot k ^ c.val • ones) := by
        ext ⟨i, a⟩
        rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, card_prod_sqrt,
          Fintype.card_fin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp_rw [hM_entry, ones, mul_one]
        have hsum_j : ∀ j : Fin (m + 1),
            (∑ b : Fin (m + 1), zetaRoot k ^ c.val * zetaRoot k ^ (w v i).val *
              H (i, a) (j, b) * star (zetaRoot k ^ (w v j).val)) =
              if i = j then
                zetaRoot k ^ c.val *
                  (zetaRoot k ^ (w v i).val * star (zetaRoot k ^ (w v i).val)) *
                  ((m + 1 : ℕ) : ℂ)
              else 0 := fun j ↦ by
          have hfac : ∀ b : Fin (m + 1),
              zetaRoot k ^ c.val * zetaRoot k ^ (w v i).val * H (i, a) (j, b) *
                star (zetaRoot k ^ (w v j).val) =
              (zetaRoot k ^ c.val * zetaRoot k ^ (w v i).val * star (zetaRoot k ^ (w v j).val)) *
                H (i, a) (j, b) := fun _ ↦ by ring
          simp_rw [hfac, ← Finset.mul_sum, (isBushType_iff_block_sums.mp hH).2.1 i j a,
            Fintype.card_fin]
          split_ifs with hij
          · subst hij; ring
          · simp
        simp only [hsum_j, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have huw : zetaRoot k ^ (w v i).val * star (zetaRoot k ^ (w v i).val) = 1 := by
          rw [RCLike.star_def, Complex.mul_conj', norm_pow, norm_zetaRoot hk_odd.pos.ne', one_pow,
            Complex.ofReal_one, one_pow]
        rw [huw, mul_one]; ring
      have hsd : IsSelfDualBent k (M (c, v)) ones :=
        isSelfDualBent_iff.mpr (.of_mulVec_eq_smul hBH (fun _ ↦ one_pow k) hcnorm hmul_ones)
      have hstar_ones : star ones = ones := by ext p; simp [ones]
      have hmul_ones' : M (c, v) *ᵥ ones =
          (Real.sqrt (Fintype.card (Fin (m + 1) × Fin (m + 1))) : ℂ) •
            (zetaRoot k ^ c.val • star ones) := by
        rw [hstar_ones]; exact hmul_ones
      have hcsd : IsConjSelfDualBent k (M (c, v)) ones :=
        isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul hBH (fun _ ↦ one_pow k) hcnorm hmul_ones')
      exact ⟨hBH, ⟨ones, hsd⟩, ⟨ones, hcsd⟩⟩
    have hcard : (Set.range M).ncard = k ^ (m + 1) := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, Nat.card_fun,
        Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, pow_succ']
    exact hcard ▸ Set.ncard_le_ncard hmem hS_fin

/-- If `k` is odd and `H` is a Bush-type `BH(|ι|², k)` matrix over any finite index type `ι`,
there exist at least `k ^ |ι|` matrices in `BH(|ι|², k)` each admitting both a self-dual and a
conjugate self-dual bent vector. -/
theorem bush_oddk_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_odd : Odd k) {H : Matrix (ι × ι) (ι × ι) ℂ} (hH : IsBushType k H) :
    k ^ Fintype.card ι ≤ {M : Matrix (ι × ι) (ι × ι) ℂ |
      M.IsButsonHadamard k ∧ (∃ x, IsSelfDualBent k M x) ∧
        (∃ y, IsConjSelfDualBent k M y)}.ncard := by
  have : NeZero k := ⟨hk_odd.pos.ne'⟩
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let ee : (ι × ι) ≃ (Fin n × Fin n) := Equiv.prodCongr e e
  let H' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := H.submatrix ee.symm ee.symm
  have hH' : IsBushType k H' := by
    refine isBushType_iff_block_sums.mpr
      ⟨(isButsonHadamard_submatrix_equiv_iff ee.symm ee.symm).mpr hH.isButson,
        fun i j a ↦ ?_, fun i j b ↦ ?_⟩
    · have hrow := (isBushType_iff_block_sums.mp hH).2.1 (e.symm i) (e.symm j) (e.symm a)
      rw [← e.symm.sum_comp] at hrow
      simpa [H', ee, e.symm.injective.eq_iff, Fintype.card_fin] using hrow
    · have hcol := (isBushType_iff_block_sums.mp hH).2.2 (e.symm i) (e.symm j) (e.symm b)
      rw [← e.symm.sum_comp] at hcol
      simpa [H', ee, e.symm.injective.eq_iff, Fintype.card_fin] using hcol
  let S' : Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
    {M' | M'.IsButsonHadamard k ∧ (∃ x, IsSelfDualBent k M' x) ∧
      (∃ y, IsConjSelfDualBent k M' y)}
  let S : Set (Matrix (ι × ι) (ι × ι) ℂ) :=
    {M | M.IsButsonHadamard k ∧ (∃ x, IsSelfDualBent k M x) ∧
      (∃ y, IsConjSelfDualBent k M y)}
  let φ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ → Matrix (ι × ι) (ι × ι) ℂ :=
    fun M' ↦ M'.submatrix ee ee
  have hφ_inj : Function.Injective φ := fun M₁ M₂ h ↦ by
    ext p q
    simpa [φ] using congrFun (congrFun h (ee.symm p)) (ee.symm q)
  have hφ_sub : φ '' S' ⊆ S := by
    rintro _ ⟨M', ⟨hM', ⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    have hφM' : (φ M').IsButsonHadamard k :=
      (isButsonHadamard_submatrix_equiv_iff ee ee).mpr hM'
    obtain ⟨μ₁, hμ₁, hmul₁⟩ := (isSelfDualBent_iff.mp hx).exists_unitary_smul
    have hsd : IsSelfDualBent k (φ M') (x ∘ ee) := by
      refine isSelfDualBent_iff.mpr (.of_mulVec_eq_smul hφM'
        (fun p ↦ (isSelfDualBent_iff.mp hx).isBent.pow_eq_one (ee p)) hμ₁ ?_)
      ext p
      have hp := congrFun hmul₁ (ee p)
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at hp ⊢
      rw [Fintype.card_congr ee]
      change (φ M' *ᵥ (x ∘ ee)) p =
        (Real.sqrt (Fintype.card (Fin n × Fin n)) : ℂ) * (μ₁ * x (ee p))
      rw [← hp, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← ee.sum_comp]
      rfl
    obtain ⟨μ₂, hμ₂, hmul₂⟩ := (isConjSelfDualBent_iff.mp hy).exists_unitary_smul
    have hcsd : IsConjSelfDualBent k (φ M') (y ∘ ee) := by
      refine isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul hφM'
        (fun p ↦ (isConjSelfDualBent_iff.mp hy).isBent.pow_eq_one (ee p)) hμ₂ ?_)
      ext p
      have hp := congrFun hmul₂ (ee p)
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, Pi.star_apply] at hp ⊢
      rw [Function.comp_apply, Fintype.card_congr ee, ← hp, Matrix.mulVec, dotProduct,
        Matrix.mulVec, dotProduct, ← ee.sum_comp]
      rfl
    exact ⟨hφM', ⟨x ∘ ee, hsd⟩, ⟨y ∘ ee, hcsd⟩⟩
  have hS_fin : S.Finite := by
    let fromLog : Matrix (ι × ι) (ι × ι) (ZMod k) → Matrix (ι × ι) (ι × ι) ℂ :=
      fun L ↦ Matrix.of fun p q ↦ ZMod.stdAddChar (L p q)
    refine (Set.finite_range fromLog).subset fun M hM ↦ ⟨butsonLog k M, ?_⟩
    ext p q
    simp only [fromLog, Matrix.of_apply, butsonLog_apply]
    exact stdAddChar_rootLog (hM.1.pow_eq_one p q)
  calc k ^ Fintype.card ι = k ^ n := rfl
    _ ≤ S'.ncard := bush_oddk hk_odd hH'
    _ = (φ '' S').ncard := (Set.ncard_image_of_injective S' hφ_inj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hφ_sub hS_fin

/-- For unbiased `BH(n, k)` matrices `H` and `K`, every column of `Kᴴ` is `H`-bent. -/
theorem unbiased_col_conjTranspose_isBent {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H K : Matrix n n ℂ} (hHK : IsUnbiasedButson k H K) (j : n) :
    IsBent k H (fun r ↦ Kᴴ r j) :=
  isBent_iff.mpr (hHK.isBentVector_col_conjTranspose j)

/-- If `H` and `K` are unbiased `BH(n, k)` matrices and `K` is Hermitian, every column of `K`
is `H`-bent. -/
theorem unbiased_col_isBent_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H K : Matrix n n ℂ} (hHK : IsUnbiasedButson k H K) (hK : K.IsHermitian) (j : n) :
    IsBent k H (fun r ↦ K r j) :=
  isBent_iff.mpr (hHK.isBentVector_col_of_isHermitian hK j)

/-- Counterexample to the literal prose claim that every column of `K` is `H`-bent for an
unbiased `BH(n², k)` pair `(H, K)` without Hermitianness: at `n = 2` (`4 = 2²`), `H` and `K`
are unbiased in `BH(4, 2)` (and `BH(4, 4)`), yet column `(0, 0)` of `K` is all ones, whose
`H`-transform has entry `0` at `(0, 1)`. -/
theorem unbiased_col_prose_counterexample :
    ∃ (H K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (j : Fin 2 × Fin 2),
      IsUnbiasedButson 2 H K ∧ IsUnbiasedButson 4 H K ∧
        ¬ IsBent 2 H (fun r ↦ K r j) ∧ ¬ IsBent 4 H (fun r ↦ K r j) := by
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ (-1 : ℂ) ^ (p.1.val * q.1.val + p.2.val * q.2.val)
  let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if q.1 = 1 ∧ q.2 = 1 then -H p q else H p q
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦
      if p = q then 1 else -((-1 : ℂ) ^ (p.1.val + p.2.val + q.1.val + q.2.val))
  have hBH2 : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ p q, M p q ^ 2 = 1) →
      (M * Mᴴ = (Fintype.card (Fin 2 × Fin 2) : ℂ) • 1) → M.IsButsonHadamard 2 :=
    fun M ↦ IsButsonHadamard.of_mul_conjTranspose (by decide)
  have hH : H.IsButsonHadamard 2 := hBH2 H
    (fun p q ↦ by dsimp [H]; rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [H, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  have hK : K.IsButsonHadamard 2 := hBH2 K
    (fun p q ↦ by
      dsimp [K, H]
      split_ifs <;>
        [ (rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num);
          (rw [← pow_mul, mul_comm, pow_mul]; norm_num) ])
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [K, H, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  have hL : L.IsButsonHadamard 2 := hBH2 L
    (fun p q ↦ by
      dsimp [L]; split_ifs <;> [norm_num; (rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num)])
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  have hunb2 : IsUnbiasedButson 2 H K := by
    refine ⟨hH, hK, 2, L, by norm_num [Fintype.card_prod], hL, ?_⟩
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [H, K, L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have hunb4 : IsUnbiasedButson 4 H K := by
    obtain ⟨z, L', hz, hL', hmul⟩ := hunb2.exists_factor
    exact ⟨hH.dvd_phase (by decide) (by decide), hK.dvd_phase (by decide) (by decide),
      z, L', hz, hL'.dvd_phase (by decide) (by decide), hmul⟩
  have hnot_norm : ‖(H *ᵥ fun r ↦ K r (0, 0)) (0, 1)‖ ≠
      Real.sqrt (Fintype.card (Fin 2 × Fin 2)) := by
    have h0 : (H *ᵥ fun r ↦ K r (0, 0)) (0, 1) = 0 := by
      simp [H, K, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h0, norm_zero, Fintype.card_prod, Fintype.card_fin]
    norm_num
  refine ⟨H, K, (0, 0), hunb2, hunb4, ?_, ?_⟩
  · intro hb; exact hnot_norm ((isBent_iff.mp hb).norm_mulVec (0, 1))
  · intro hb; exact hnot_norm ((isBent_iff.mp hb).norm_mulVec (0, 1))

end BushAndUnbiased

/-! ### 3. Conjugate Self-Bent Butson Matrices -/

section ConjugateSelfBent

/-- Rank-1 Fourier projection block `Rₐ = rₐᴴ * rₐ` where `rₐ` is the `a`-th row of `F(Cₚ)`. -/
noncomputable def fourierProjBlock (p : ℕ) (a : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  if hp : p = 0 then 0 else
    have : NeZero p := ⟨hp⟩
    Matrix.of fun i j ↦ ZMod.stdAddChar (a * (j - i))

/-- Definitional unfolding of `fourierProjBlock` for nonzero `p`. -/
theorem fourierProjBlock_def (p : ℕ) [NeZero p] (a : ZMod p) :
    fourierProjBlock p a = Matrix.of fun i j ↦ ZMod.stdAddChar (a * (j - i)) := by
  rw [fourierProjBlock, dite_eq_right (fun hp ↦ (NeZero.ne p hp).elim)]

@[simp, grind =] theorem fourierProjBlock_apply (p : ℕ) [NeZero p] (a i j : ZMod p) :
    fourierProjBlock p a i j = ZMod.stdAddChar (a * (j - i)) := by
  rw [fourierProjBlock_def, Matrix.of_apply]

private lemma fourierProjBlock_eq_outer (p : ℕ) [NeZero p] (a : ZMod p) :
    fourierProjBlock p a =
      (Matrix.of fun (_ : Fin 1) (j : ZMod p) ↦ fourierButsonMatrix p a j)ᴴ *
        Matrix.of fun (_ : Fin 1) (j : ZMod p) ↦ fourierButsonMatrix p a j := by
  ext i j
  rw [fourierProjBlock_apply, Matrix.mul_apply, Fin.sum_univ_one,
    conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, fourierButsonMatrix_apply,
    fourierButsonMatrix_apply,
    star_eq_inv_of_pow_eq_one (NeZero.ne p) ((pow_eq_one_iff_exists_zmod p).mpr ⟨_, rfl⟩),
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 1; ring

/-- Lemma part 1 (idempotent scaling): `Rₐ² = p • Rₐ`. -/
theorem fourierProjBlock_sq (p : ℕ) [NeZero p] (a : ZMod p) :
    fourierProjBlock p a ^ 2 = (p : ℂ) • fourierProjBlock p a := by
  rw [sq]; ext i j
  simp only [Matrix.mul_apply, fourierProjBlock_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ k : ZMod p,
      ZMod.stdAddChar (a * (k - i)) * ZMod.stdAddChar (a * (j - k)) =
        ZMod.stdAddChar (a * (j - i)) := fun k ↦ by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Lemma part 1 (rank): `(fourierProjBlock p a).rank = 1` whenever `[NeZero p]`. -/
theorem fourierProjBlock_rank (p : ℕ) [NeZero p] (a : ZMod p) :
    (fourierProjBlock p a).rank = 1 := by
  have hle : (fourierProjBlock p a).rank ≤ 1 := by
    rw [fourierProjBlock_eq_outer]
    calc ((Matrix.of fun (_ : Fin 1) (j : ZMod p) ↦ fourierButsonMatrix p a j)ᴴ *
            Matrix.of fun (_ : Fin 1) (j : ZMod p) ↦ fourierButsonMatrix p a j).rank
        ≤ (Matrix.of fun (_ : Fin 1) (j : ZMod p) ↦ fourierButsonMatrix p a j).rank :=
          Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
      _ = 1 := Fintype.card_fin 1
  have hpos : 0 < (fourierProjBlock p a).rank := by
    by_contra h0
    have hrank0 : (fourierProjBlock p a).rank = 0 := Nat.eq_zero_of_not_pos h0
    have hbot := (Submodule.finrank_eq_zero (R := ℂ)).mp hrank0
    have hmem : (fourierProjBlock p a).mulVecLin (Pi.single 0 1) ∈
        (fourierProjBlock p a).mulVecLin.range := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot, Matrix.mulVecLin_apply] at hmem
    have h00 := congrFun hmem 0
    simp [Matrix.mulVec_single, fourierProjBlock_apply] at h00
  omega

/-- Lemma part 2 (Hermitian): `(fourierProjBlock p a)ᴴ = fourierProjBlock p a`. -/
theorem fourierProjBlock_isHermitian (p : ℕ) [NeZero p] (a : ZMod p) :
    (fourierProjBlock p a)ᴴ = fourierProjBlock p a := by
  ext i j
  rw [conjTranspose_apply, fourierProjBlock_apply, fourierProjBlock_apply,
    star_eq_inv_of_pow_eq_one (NeZero.ne p) ((pow_eq_one_iff_exists_zmod p).mpr ⟨_, rfl⟩),
    ← AddChar.map_neg_eq_inv]
  congr 1; ring

/-- Lemma part 2 (transpose): `(fourierProjBlock p a)ᵀ = fourierProjBlock p (-a)`. -/
theorem fourierProjBlock_transpose (p : ℕ) [NeZero p] (a : ZMod p) :
    (fourierProjBlock p a)ᵀ = fourierProjBlock p (-a) := by
  ext i j
  rw [transpose_apply, fourierProjBlock_apply, fourierProjBlock_apply]
  congr 1; ring

/-- Lemma part 3 (orthogonality): `a ≠ b → Rₐ * R_b = 0`. -/
theorem fourierProjBlock_mul_of_ne (p : ℕ) [NeZero p] {a b : ZMod p} (hab : a ≠ b) :
    fourierProjBlock p a * fourierProjBlock p b = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hterm : ∀ k : ZMod p,
      fourierProjBlock p a i k * fourierProjBlock p b k j =
        ZMod.stdAddChar (b * j - a * i) * (ZMod.stdAddChar (N := p)).mulShift (a - b) k :=
    fun k ↦ by
      rw [fourierProjBlock_apply, fourierProjBlock_apply, AddChar.mulShift_apply,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hms : (ZMod.stdAddChar (N := p)).mulShift (a - b) ≠ 0 := by
    intro h
    have h1 := AddChar.ext_iff.mp h (1 : ZMod p)
    rw [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
    exact hab (sub_eq_zero.mp
      (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)))
  rw [AddChar.sum_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hms), mul_zero]

/-- Sum of all Fourier projection blocks equals `p • 1`. -/
theorem sum_fourierProjBlock (p : ℕ) [NeZero p] :
    ∑ a : ZMod p, fourierProjBlock p a = (p : ℂ) • 1 := by
  ext i j
  simp only [Matrix.sum_apply, fourierProjBlock_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hsum : (∑ a : ZMod p, ZMod.stdAddChar (a * (j - i))) =
      ∑ a : ZMod p, (ZMod.stdAddChar (N := p)).mulShift (j - i) a :=
    Finset.sum_congr rfl fun a _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
  have hms : (ZMod.stdAddChar (N := p)).mulShift (j - i) = 0 ↔ i = j := by
    rw [AddChar.eq_zero_iff]
    exact ⟨fun h ↦ by
      have h1 := h 1
      rw [AddChar.mulShift_apply, mul_one,
        ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact (eq_of_sub_eq_zero (ZMod.injective_stdAddChar h1)).symm, fun h a ↦ by simp [h]⟩
  simp only [hsum, AddChar.sum_eq_ite, hms]
  by_cases hij : i = j <;> simp [hij, ZMod.card]

/-- Lemma part 4 (basis identity): `∑ a, Rₐ² = (p² : ℕ) • 1`. -/
theorem sum_fourierProjBlock_sq (p : ℕ) [NeZero p] :
    ∑ a : ZMod p, fourierProjBlock p a ^ 2 = ((p ^ 2 : ℕ) : ℂ) • 1 := by
  simp_rw [fourierProjBlock_sq, ← Finset.smul_sum, sum_fourierProjBlock, smul_smul]
  congr 1; push_cast; ring

/-- Block-circulant matrix `Bₐ` with `(i, j)` block `R_{(j - i) * a}`. -/
noncomputable def bushButsonMatrix (p : ℕ) (a : ZMod p) :
    Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ :=
  Matrix.of fun p₁ p₂ ↦ fourierProjBlock p ((p₂.1 - p₁.1) * a) p₁.2 p₂.2

/-- Definitional unfolding of `bushButsonMatrix`. -/
theorem bushButsonMatrix_def (p : ℕ) (a : ZMod p) :
    bushButsonMatrix p a =
      Matrix.of fun p₁ p₂ ↦ fourierProjBlock p ((p₂.1 - p₁.1) * a) p₁.2 p₂.2 := by rfl

@[simp, grind =] theorem bushButsonMatrix_apply (p : ℕ) (a : ZMod p)
    (i r j s : ZMod p) :
    bushButsonMatrix p a (i, r) (j, s) = fourierProjBlock p ((j - i) * a) r s := by rfl

/-- `bushButsonMatrix p a` is symmetric. -/
theorem bushButsonMatrix_isSymm (p : ℕ) [NeZero p] (a : ZMod p) :
    (bushButsonMatrix p a).IsSymm := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [transpose_apply, bushButsonMatrix_apply, bushButsonMatrix_apply]
  have htr := congrFun (congrFun (fourierProjBlock_transpose p ((i - j) * a)) r) s
  rw [transpose_apply] at htr
  rw [htr, show -((i - j) * a) = (j - i) * a by ring]

/-- Entrywise star-conjugation of `Bₐ` equals `B_{-a}`. -/
theorem bushButsonMatrix_map_star (p : ℕ) [NeZero p] (a : ZMod p) :
    (bushButsonMatrix p a).map star = bushButsonMatrix p (-a) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [Matrix.map_apply, bushButsonMatrix_apply, bushButsonMatrix_apply,
    fourierProjBlock_apply, fourierProjBlock_apply,
    star_eq_inv_of_pow_eq_one (NeZero.ne p) ((pow_eq_one_iff_exists_zmod p).mpr ⟨_, rfl⟩),
    ← AddChar.map_neg_eq_inv]
  congr 1; ring

private lemma bushButsonMatrix_block_mul (p : ℕ) [NeZero p] {a b : ZMod p}
    (i j r s : ZMod p) :
    ((bushButsonMatrix p a * bushButsonMatrix p b) (i, r) (j, s)) =
      ∑ k : ZMod p,
        (fourierProjBlock p ((k - i) * a) * fourierProjBlock p ((j - k) * b)) r s := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [bushButsonMatrix_apply, bushButsonMatrix_apply]

/-- For prime `p` and `a ≠ 0`, `bushButsonMatrix p a` is a Bush-type `BH(p², p)` matrix. -/
theorem bushButsonMatrix_isBushType (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    IsBushType p (bushButsonMatrix p a) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have ha_unit : IsUnit a := Ne.isUnit ha
  refine isBushType_iff_block_sums.mpr ⟨?_, ?_, ?_⟩
  · refine IsButsonHadamard.of_mul_conjTranspose hp_pos (fun ⟨i, r⟩ ⟨j, s⟩ ↦ ?_) ?_
    · rw [bushButsonMatrix_apply, fourierProjBlock_apply, ← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
    · ext ⟨i, r⟩ ⟨j, s⟩
      have hconj : (bushButsonMatrix p a)ᴴ = bushButsonMatrix p (-a) := by
        ext ⟨i', r'⟩ ⟨j', s'⟩
        rw [conjTranspose_apply, bushButsonMatrix_apply, bushButsonMatrix_apply,
          fourierProjBlock_apply, fourierProjBlock_apply,
          star_eq_inv_of_pow_eq_one hp_pos.ne' ((pow_eq_one_iff_exists_zmod p).mpr ⟨_, rfl⟩),
          ← AddChar.map_neg_eq_inv]
        congr 1; ring
      rw [hconj, bushButsonMatrix_block_mul]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_prod, ZMod.card]
      have hterm : ∀ k : ZMod p,
          fourierProjBlock p ((k - i) * a) * fourierProjBlock p ((j - k) * (-a)) =
            if i = j then fourierProjBlock p ((k - i) * a) ^ 2 else 0 := fun k ↦ by
        have hsub : (j - k) * (-a) = (k - j) * a := by ring
        rw [hsub]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          refine fourierProjBlock_mul_of_ne p fun heq ↦ hij ?_
          have hsub0 : ((k - i) - (k - j)) * a = 0 * a := by
            rw [zero_mul]; linear_combination heq
          have hk0 := mul_right_cancel₀ ha hsub0
          linear_combination -hk0
      by_cases hij : i = j
      · subst hij
        simp only [hterm, ↓reduceIte, ← Matrix.sum_apply]
        have heq : (∑ k : ZMod p, fourierProjBlock p ((k - i) * a) ^ 2) =
            ∑ m : ZMod p, fourierProjBlock p m ^ 2 :=
          Fintype.sum_equiv
            { toFun := fun k ↦ (k - i) * a
              invFun := fun m ↦ m * a⁻¹ + i
              left_inv := fun k ↦ by simp [mul_assoc, mul_inv_cancel₀ ha]
              right_inv := fun m ↦ by simp [mul_assoc, inv_mul_cancel₀ ha] }
            _ _ (fun _ ↦ rfl)
        rw [heq, sum_fourierProjBlock_sq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hrs : r = s <;> simp [hrs, sq]
      · simp only [hterm, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), Matrix.zero_apply,
          Finset.sum_const_zero]
        have hne : (i, r) ≠ (j, s) := fun h ↦ hij (congrArg Prod.fst h)
        simp [hne]
  · intro i j r
    by_cases hij : i = j
    · subst hij
      simp [bushButsonMatrix_apply, fourierProjBlock_apply, ZMod.card]
    · simp only [bushButsonMatrix_apply, fourierProjBlock_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hne : (j - i) * a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hij)) ha
      have hms : (ZMod.stdAddChar (N := p)).mulShift ((j - i) * a) ≠ 0 := by
        intro h
        have h1 := AddChar.ext_iff.mp h 1
        rw [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
        exact hne (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
      have hsum : (∑ s : ZMod p, ZMod.stdAddChar ((j - i) * a * (s - r))) =
          ZMod.stdAddChar (-((j - i) * a * r)) *
            ∑ s : ZMod p, (ZMod.stdAddChar (N := p)).mulShift ((j - i) * a) s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hsum, AddChar.sum_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hms), mul_zero]
  · intro i j s
    by_cases hij : i = j
    · subst hij
      simp [bushButsonMatrix_apply, fourierProjBlock_apply, ZMod.card]
    · simp only [bushButsonMatrix_apply, fourierProjBlock_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hne : -((j - i) * a) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hij)) ha)
      have hms : (ZMod.stdAddChar (N := p)).mulShift (-((j - i) * a)) ≠ 0 := by
        intro h
        have h1 := AddChar.ext_iff.mp h 1
        rw [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
        exact hne (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
      have hsum : (∑ r : ZMod p, ZMod.stdAddChar ((j - i) * a * (s - r))) =
          ZMod.stdAddChar ((j - i) * a * s) *
            ∑ r : ZMod p, (ZMod.stdAddChar (N := p)).mulShift (-((j - i) * a)) r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hsum, AddChar.sum_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hms), mul_zero]

/-- `bushButsonMatrix p a` is a Butson Hadamard matrix in `BH(p², p)`. -/
theorem bushButsonMatrix_isButsonHadamard (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (bushButsonMatrix p a).IsButsonHadamard p :=
  (bushButsonMatrix_isBushType p ha).isButson

/-- Product identity `Bₐ * B_{-2a} = p • B_{2a} = p • (B_{-2a}).map star` for prime `p` and
`a ≠ 0`. -/
theorem bushButsonMatrix_mul_neg_two (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    bushButsonMatrix p a * bushButsonMatrix p (-2 * a) = (p : ℂ) • bushButsonMatrix p (2 * a) ∧
      bushButsonMatrix p a * bushButsonMatrix p (-2 * a) =
        (p : ℂ) • (bushButsonMatrix p (-2 * a)).map star := by
  have hmul : bushButsonMatrix p a * bushButsonMatrix p (-2 * a) =
      (p : ℂ) • bushButsonMatrix p (2 * a) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [bushButsonMatrix_block_mul, Matrix.smul_apply, smul_eq_mul, bushButsonMatrix_apply]
    have hsingle : ∀ k : ZMod p, k ≠ 2 * j - i →
        (fourierProjBlock p ((k - i) * a) * fourierProjBlock p ((j - k) * (-2 * a))) r s = 0 := by
      intro k hk
      have hne : (k - i) * a ≠ (j - k) * (-2 * a) := by
        intro heq
        have hdiff : (k - (2 * j - i)) * a = 0 * a := by
          rw [zero_mul]; linear_combination -heq
        exact hk (sub_eq_zero.mp (mul_right_cancel₀ ha hdiff))
      rw [fourierProjBlock_mul_of_ne p hne, Matrix.zero_apply]
    rw [Finset.sum_eq_single (2 * j - i) (fun k _ hk ↦ hsingle k hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hidx1 : (2 * j - i - i) * a = (j - i) * (2 * a) := by ring
    have hidx2 : (j - (2 * j - i)) * (-2 * a) = (j - i) * (2 * a) := by ring
    rw [hidx1, hidx2, ← sq, fourierProjBlock_sq, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hmul, ?_⟩
  rw [hmul, bushButsonMatrix_map_star, show -(-2 * a) = 2 * a by ring]

/-- For an odd prime `p` (`2 < p`) and `a ≠ 0`, every column of `B_{(p-2)a}` is a conjugate
self-dual `Bₐ`-bent vector. -/
theorem bushButsonMatrix_col_isConjSelfDualBent (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {a : ZMod p} (ha : a ≠ 0) (j : ZMod p × ZMod p) :
    IsConjSelfDualBent p (bushButsonMatrix p a)
      (fun r ↦ bushButsonMatrix p (((p - 2 : ℕ) : ZMod p) * a) r j) := by
  have hp2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hp.le, CharP.cast_eq_zero, zero_sub]; norm_num
  have hmul := (bushButsonMatrix_mul_neg_two p ha).2
  rw [← hp2] at hmul
  refine isConjSelfDualBent_iff.mpr (.of_mulVec_eq_smul (bushButsonMatrix_isButsonHadamard p ha)
    (fun r ↦ ?_) (μ := 1) norm_one ?_)
  · rw [bushButsonMatrix_apply, fourierProjBlock_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
  · have hsqrt : (Real.sqrt (Fintype.card (ZMod p × ZMod p)) : ℂ) = p := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    rw [hsqrt, one_smul]
    ext r
    have hr := congrFun (congrFun hmul r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hr

/-- At `p = 3`, for any `a ≠ 0 : ZMod 3`, `Bₐ` is conjugate self-bent: `Bₐ² = 3 • Bₐ.map star`,
and every column of `Bₐ` is conjugate self-dual `Bₐ`-bent. -/
theorem bushButsonMatrix_three_selfBent {a : ZMod 3} (ha : a ≠ 0) :
    bushButsonMatrix 3 a ^ 2 = (3 : ℂ) • (bushButsonMatrix 3 a).map star ∧
      ∀ j, IsConjSelfDualBent 3 (bushButsonMatrix 3 a) (fun r ↦ bushButsonMatrix 3 a r j) := by
  have hneg2 : (-2 : ZMod 3) = 1 := by decide
  have hmul := (bushButsonMatrix_mul_neg_two 3 ha).2
  rw [hneg2, one_mul, ← sq] at hmul
  refine ⟨hmul, fun j ↦ ?_⟩
  have hcol := bushButsonMatrix_col_isConjSelfDualBent 3 (by decide) ha j
  rwa [show ((3 - 2 : ℕ) : ZMod 3) = 1 by decide, one_mul] at hcol

/-- Explicit verification of the `p = 3, a = 1` blocks `R₀, R₁, R₂`, the membership
`B₁ ∈ BH(9, 3)`, and the conjugate self-bent identity `B₁² = 3 • B₁.map star`. -/
theorem example_third_root :
    let ζ : ℂ := zetaRoot 3
    let e := (ZMod.finEquiv 3).toEquiv
    (fourierProjBlock 3 0).submatrix e e = !![1, 1, 1; 1, 1, 1; 1, 1, 1] ∧
    (fourierProjBlock 3 1).submatrix e e = !![1, ζ, ζ ^ 2; ζ ^ 2, 1, ζ; ζ, ζ ^ 2, 1] ∧
    (fourierProjBlock 3 2).submatrix e e = !![1, ζ ^ 2, ζ; ζ, 1, ζ ^ 2; ζ ^ 2, ζ, 1] ∧
    (bushButsonMatrix 3 1).IsButsonHadamard 3 ∧
    bushButsonMatrix 3 1 ^ 2 = (3 : ℂ) • (bushButsonMatrix 3 1).map star := by
  have hζ1 : ZMod.stdAddChar (1 : ZMod 3) = zetaRoot 3 := by
    rw [← Nat.cast_one (R := ZMod 3), ← zetaRoot_pow_nat_eq_stdAddChar, pow_one]
  have hζ2 : ZMod.stdAddChar (2 : ZMod 3) = zetaRoot 3 ^ 2 := by
    rw [← Nat.cast_ofNat (n := 2) (R := ZMod 3), ← zetaRoot_pow_nat_eq_stdAddChar]
  have he0 : (ZMod.finEquiv 3) 0 = 0 := rfl
  have he1 : (ZMod.finEquiv 3) 1 = 1 := rfl
  have he2 : (ZMod.finEquiv 3) 2 = 2 := rfl
  have hm1 : (-1 : ZMod 3) = 2 := by decide
  have hm2 : (-2 : ZMod 3) = 1 := by decide
  have h2m1 : (2 : ZMod 3) - 1 = 1 := by decide
  have h1m2 : (1 : ZMod 3) - 2 = 2 := by decide
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  have h2n1 : (2 : ZMod 3) * ((2 : ZMod 3) - 1) = 2 := by decide
  have h2n2 : (2 : ZMod 3) * ((1 : ZMod 3) - 2) = 1 := by decide
  refine ⟨?_, ?_, ?_, bushButsonMatrix_isButsonHadamard 3 (by decide),
    (bushButsonMatrix_three_selfBent (a := 1) (by decide)).1⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [submatrix_apply, fourierProjBlock_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [submatrix_apply, fourierProjBlock_apply, he0, he1, he2, hm1, hm2, h2m1, h1m2,
        hζ1, hζ2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [submatrix_apply, fourierProjBlock_apply, he0, he1, he2, hm2, h22, h2n1, h2n2,
        hζ1, hζ2]

end ConjugateSelfBent

/-! ### 4. Section 4 Errata Counterexamples (`B₁ ∈ BH(9, 3)`) -/

section Section4ErrataCounterexamples

/-- Counterexample to the literal third part of the tensor-product corollary: taking
`H = M = bushButsonMatrix 3 1` (`B₁ ∈ BH(9, 3)`), we have `H ∈ BH(9, 3)`, `M ∈ BH(9, 3)`,
`H * Mᴴ = M * Hᴴ`, and `M` symmetric, yet `M.rowMajorVec` is not conjugate self-dual
`(H ⊗ₖ Hᵀ)`-bent (nor even bent), since `(B₁ ⊗ₖ B₁ᵀ) *ᵥ Φ(B₁) = Φ(27 • 1)` has `0` entry
at `((0, 0), (0, 1))`. -/
theorem tensors_part3_counterexample :
    let B₁ := bushButsonMatrix 3 (1 : ZMod 3)
    B₁.IsButsonHadamard 3 ∧ B₁ * B₁ᴴ = B₁ * B₁ᴴ ∧ B₁.IsSymm ∧
      ¬ IsConjSelfDualBent 3 (B₁ ⊗ₖ B₁ᵀ) B₁.rowMajorVec := by
  intro B₁
  have hBH := bushButsonMatrix_isButsonHadamard 3 (a := 1) (by decide)
  have hsym := bushButsonMatrix_isSymm 3 (1 : ZMod 3)
  refine ⟨hBH, rfl, hsym, fun hcsd ↦ ?_⟩
  have hsq := (bushButsonMatrix_three_selfBent (a := 1) (by decide)).1
  have hconj : B₁.map star = B₁ᴴ := by
    ext i j; rw [Matrix.map_apply, conjTranspose_apply]; exact congrArg star (hsym.apply j i)
  have hcube : B₁ * B₁ * B₁ = (27 : ℂ) • 1 := by
    calc B₁ * B₁ * B₁ = (B₁ ^ 2) * B₁ := by rw [sq]
      _ = ((3 : ℂ) • B₁.map star) * B₁ := by rw [hsq]
      _ = (3 : ℂ) • (B₁ᴴ * B₁) := by rw [hconj, Matrix.smul_mul]
      _ = (3 : ℂ) • ((Fintype.card (ZMod 3 × ZMod 3) : ℂ) • 1) := by
          rw [hBH.isHadamard.conjTranspose_mul]
      _ = (27 : ℂ) • 1 := by
          rw [Fintype.card_prod, ZMod.card, smul_smul]; norm_num
  have hkt : (B₁ᴴ ⊗ₖ B₁.map star)ᴴ = B₁ ⊗ₖ B₁ᵀ := by
    rw [conjTranspose_kronecker_eq, conjTranspose_conjTranspose]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kroneckerMap_apply, conjTranspose_apply]
  have hmul : (B₁ ⊗ₖ B₁ᵀ) *ᵥ B₁.rowMajorVec = ((27 : ℂ) • (1 : Matrix _ _ ℂ)).rowMajorVec := by
    rw [← hkt, prop_sd_fbh, conjTranspose_conjTranspose,
      show (B₁.map star).map star = B₁ from by ext i j; simp, hcube]
  have hnorm := (isConjSelfDualBent_iff.mp hcsd).isBent.norm_mulVec ((0, 0), (0, 1))
  rw [hmul, rowMajorVec_smul, Pi.smul_apply, smul_eq_mul, rowMajorVec_apply, Matrix.one_apply_ne
    (by decide), mul_zero, norm_zero, Fintype.card_prod, Fintype.card_prod, ZMod.card] at hnorm
  norm_num at hnorm

/-- Dephased counterexample to the literal third part of the tensor-product corollary: taking
`H = M ∈ BH(4, 8)` dephased at `0` and symmetric with `(2, 2)` entry `zetaRoot 8`, we have
`H * Hᴴ = H * Hᴴ` and `H.IsSymm`, yet `(H ⊗ₖ Hᵀ) *ᵥ H.rowMajorVec` has entry `4` at `(0, 0)`
and `4 * zetaRoot 8 ^ 3` at `(2, 2)`, contradicting `IsConjSelfDualBent 8 (H ⊗ₖ Hᵀ) H.rowMajorVec`
since `zetaRoot 8 ^ 4 ≠ 1`. -/
theorem tensors_part3_dephased_counterexample :
    let H : Matrix (Fin 4) (Fin 4) ℂ :=
      !![(1 : ℂ), 1, 1, 1;
         1, 1, -1, -1;
         1, -1, zetaRoot 8, -zetaRoot 8;
         1, -1, -zetaRoot 8, zetaRoot 8]
    H.IsButsonHadamard 8 ∧ IsDephasedAt 0 H ∧ H * Hᴴ = H * Hᴴ ∧ H.IsSymm ∧
      ¬ IsConjSelfDualBent 8 (H ⊗ₖ Hᵀ) H.rowMajorVec := by
  intro H
  have hprim : IsPrimitiveRoot (zetaRoot 8) 8 := isPrimitiveRoot_zetaRoot (by decide)
  have hζ8 : zetaRoot 8 ^ 8 = 1 := hprim.pow_eq_one
  have hζ4 : zetaRoot 8 ^ 4 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hζ_conj : zetaRoot 8 * star (zetaRoot 8) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', norm_zetaRoot (by decide)]
    norm_num
  have hζ_conj' : zetaRoot 8 * (starRingEnd ℂ) (zetaRoot 8) = 1 := hζ_conj
  have hBH : H.IsButsonHadamard 8 := by
    refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [H, neg_pow, hζ8, (by decide : Even 8).neg_one_pow]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_four, hζ_conj'] <;> norm_num
  have hdep : IsDephasedAt 0 H :=
    isDephasedAt_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [H], fun i ↦ by fin_cases i <;> simp [H]⟩
  have hsym : H.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  refine ⟨hBH, hdep, rfl, hsym, fun hcsd ↦ ?_⟩
  obtain ⟨μ, _hμ, hmul⟩ := (isConjSelfDualBent_iff.mp hcsd).exists_unitary_smul
  have hkt : (Hᴴ ⊗ₖ H.map star)ᴴ = H ⊗ₖ Hᵀ := by
    rw [conjTranspose_kronecker_eq, conjTranspose_conjTranspose]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kroneckerMap_apply, conjTranspose_apply]
  have hmul_row : (H ⊗ₖ Hᵀ) *ᵥ H.rowMajorVec = (H * H * H).rowMajorVec := by
    rw [← hkt, prop_sd_fbh, conjTranspose_conjTranspose,
      show (H.map star).map star = H from by ext i j; simp]
  have hsqrt : (Real.sqrt (Fintype.card (Fin 4 × Fin 4)) : ℂ) = 4 := by
    rw [Fintype.card_prod, Fintype.card_fin,
      show ((4 * 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hmul_row, hsqrt] at hmul
  have h00 := congrFun hmul (0, 0)
  have h22 := congrFun hmul (2, 2)
  rw [rowMajorVec_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, rowMajorVec_apply] at h00 h22
  have hH00 : (H * H * H) 0 0 = 4 := by
    simp [H, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hH22 : (H * H * H) 2 2 = 4 * zetaRoot 8 ^ 3 := by
    simp [H, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have h00_val : H 0 0 = 1 := rfl
  have h22_val : H 2 2 = zetaRoot 8 := rfl
  rw [hH00, h00_val, star_one, mul_one] at h00
  have hμ1 : μ = 1 :=
    mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h00.symm.trans (mul_one 4).symm)
  rw [hH22, h22_val, hμ1, one_mul] at h22
  have hζ3 : zetaRoot 8 ^ 3 = star (zetaRoot 8) :=
    mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h22
  have hpow4 : zetaRoot 8 ^ 4 = 1 := by
    calc zetaRoot 8 ^ 4 = zetaRoot 8 ^ 3 * zetaRoot 8 := by ring
      _ = star (zetaRoot 8) * zetaRoot 8 := by rw [hζ3]
      _ = zetaRoot 8 * star (zetaRoot 8) := mul_comm _ _
      _ = 1 := hζ_conj
  exact hζ4 hpow4

/-- Counterexample to the proof claim for odd `k` that
`x (i, a) = ζₖ ^ ((u i).val * ((k + 1) / 2))` is self-dual `(bushDiagScale k H u)`-bent:
at `k = 3`, `H = bushButsonMatrix 3 1`, `u = id`, `x (i, a) = ζ₃ ^ ((u i).val * 2)` is not
self-dual `(bushDiagScale 3 H u)`-bent. -/
theorem bush_oddk_proof_counterexample :
    let B₁ := bushButsonMatrix 3 (1 : ZMod 3)
    let u : ZMod 3 → ZMod 3 := id
    let x : ZMod 3 × ZMod 3 → ℂ := fun p ↦ zetaRoot 3 ^ ((u p.1).val * 2)
    IsBushType 3 B₁ ∧ (bushDiagScale 3 B₁ u).IsButsonHadamard 3 ∧
      ¬ IsSelfDualBent 3 (bushDiagScale 3 B₁ u) x := by
  intro B₁ u x
  have hB : IsBushType 3 B₁ := bushButsonMatrix_isBushType 3 (a := 1) (by decide)
  refine ⟨hB, isButsonHadamard_bushDiagScale hB u, fun hsd ↦ ?_⟩
  obtain ⟨μ, _hμ, hmul⟩ := (isSelfDualBent_iff.mp hsd).exists_unitary_smul
  have hsqrt : (Real.sqrt (Fintype.card (ZMod 3 × ZMod 3)) : ℂ) = 3 := by
    rw [Fintype.card_prod, ZMod.card]; norm_num
  rw [hsqrt] at hmul
  have hcalc : ∀ i : ZMod 3,
      (bushDiagScale 3 B₁ u *ᵥ x) (i, 0) =
        (3 : ℂ) * (zetaRoot 3 ^ (u i).val * x (i, 0)) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner : ∀ j : ZMod 3, (∑ b : ZMod 3, bushDiagScale 3 B₁ u (i, 0) (j, b) * x (j, b)) =
        if i = j then (3 : ℂ) * (zetaRoot 3 ^ (u i).val * x (i, 0)) else 0 := fun j ↦ by
      have hx : ∀ b : ZMod 3, x (j, b) = x (j, 0) := fun _ ↦ rfl
      simp_rw [hx, ← Finset.sum_mul]
      by_cases hij : i = j
      · subst hij
        have hdiag : ∀ b : ZMod 3, bushDiagScale 3 B₁ u (i, 0) (i, b) = zetaRoot 3 ^ (u i).val :=
          fun b ↦ by simp [bushDiagScale_apply, bushType_diag_eq_one hB i 0 b]
        rw [Finset.sum_congr rfl fun b _ ↦ hdiag b, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_assoc, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        norm_num
      · have hoff : (∑ b : ZMod 3, bushDiagScale 3 B₁ u (i, 0) (j, b)) = 0 := by
          simp [bushDiagScale_apply, hij, (isBushType_iff_block_sums.mp hB).2.1 i j 0]
        rw [hoff, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h0 := congrFun hmul (0, 0)
  have h1 := congrFun hmul (1, 0)
  rw [hcalc 0, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at h0
  rw [hcalc 1, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at h1
  have hx0 : x (0, 0) = 1 := by simp [x, u]
  have hx1_ne : x (1, 0) ≠ 0 := fun hz ↦ by
    have hp : x (1, 0) ^ 3 = 1 := by
      dsimp only [x]
      rw [← pow_mul, mul_comm _ 3, pow_mul, zetaRoot_pow_eq_one (by decide), one_pow]
    rw [hz, zero_pow (by decide)] at hp; exact one_ne_zero hp.symm
  have hμ1 : μ = 1 := by
    have h0' : (3 : ℂ) * 1 = (3 : ℂ) * μ := by
      simpa [u, hx0, mul_assoc] using h0
    exact mul_left_cancel₀ (by norm_num) h0'.symm
  have hζ1 : zetaRoot 3 = 1 := by
    have hv1 : (u 1).val = 1 := rfl
    rw [hv1, pow_one, hμ1] at h1
    exact mul_right_cancel₀ hx1_ne (mul_left_cancel₀ (by norm_num) h1)
  have hinj : (1 : ZMod 3) = 0 := ZMod.injective_stdAddChar (by
    rw [← Nat.cast_one (R := ZMod 3), ← zetaRoot_pow_nat_eq_stdAddChar, pow_one, hζ1,
      AddChar.map_zero_eq_one])
  exact absurd hinj (by decide)

end Section4ErrataCounterexamples

/-! ### 5. Non-Degenerate Joint-Hypothesis Witnesses -/

section Section4Witnesses

/-- Non-degenerate joint-hypothesis witness for `bushType_four_card_bent`: embedding a
`BH(4, 2)` Bush-type matrix into phase `4` produces a Bush-type `BH(4, 4)` matrix (`m = 1`). -/
theorem bushType_four_card_bent_witness :
    ∃ H : Matrix (Fin (2 * 1) × Fin (2 * 1)) (Fin (2 * 1) × Fin (2 * 1)) ℂ, IsBushType 4 H := by
  obtain ⟨H, hH⟩ := exists_isBushType_fin_two
  rcases isBushType_iff_block_sums.mp hH with ⟨hBH, hrow, hcol⟩
  exact ⟨H, isBushType_iff_block_sums.mpr ⟨hBH.dvd_phase (by decide) (by decide), hrow, hcol⟩⟩

/-- Non-degenerate joint-hypothesis witness for `bush_oddk`: `3` is odd and
`bushButsonMatrix 3 (1 : ZMod 3)` is a Bush-type `BH(9, 3)` matrix. -/
theorem bush_oddk_witness :
    Odd 3 ∧ IsBushType 3 (bushButsonMatrix 3 (1 : ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨⟨1, rfl⟩, bushButsonMatrix_isBushType 3 (a := 1) one_ne_zero⟩

/-- Non-degenerate joint-hypothesis witness for `pro_nonexisten_bentsequences`: the `BH(36, 3)`
tensor product matrix from `exists_bh36_3_selfDual_and_conjSelfDual` admits a bent vector with
`ordProj[2] 3 = 1`, `1 < ordProj[2] 36 = 4`, and `Nat.PrimeSelfConjugateMod 2 3`. -/
theorem pro_nonexisten_bentsequences_witness :
    ∃ (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) (x : (Fin 6 × Fin 6) → ℂ),
      IsBent 3 H x ∧ ordProj[2] 3 = 1 ∧
        1 < ordProj[2] (Fintype.card (Fin 6 × Fin 6)) ∧
        Nat.PrimeSelfConjugateMod 2 3 := by
  obtain ⟨H₁, _H₂, _hH₁, ⟨x, hx⟩, _⟩ := exists_bh36_3_selfDual_and_conjSelfDual
  have h3 : ordProj[2] 3 = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide), pow_zero]
  have h36 : 1 < ordProj[2] (Fintype.card (Fin 6 × Fin 6)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hle : 2 ≤ (6 * 6).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by decide)).mp (by decide)
    have hpow : 2 ^ 2 ≤ 2 ^ (6 * 6).factorization 2 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hsc : Nat.PrimeSelfConjugateMod 2 3 := by
    rw [Nat.primeSelfConjugateMod_iff]
    have hoc : ordCompl[2] 3 = 3 :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 3 Nat.prime_two).mpr (Or.inr (by decide))
    refine ⟨1, ?_⟩
    rw [hoc]
    decide
  exact ⟨H₁, x, isBent_iff.mpr (isSelfDualBent_iff.mp hx).isBent, h3, h36, hsc⟩

/-- Non-degenerate joint-hypothesis witness for `isConjSelfDualBent_kronecker`: tensoring
`kswBentVector 3 1` with itself on `Fin 2 → ZMod 3` yields conjugate self-dual bent vectors
of order `9` and phase `3`. -/
theorem isConjSelfDualBent_kronecker_witness :
    ∃ (H K : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ)
      (x y : (Fin 2 → ZMod 3) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧
        IsConjSelfDualBent 3 H x ∧ IsConjSelfDualBent 3 K y := by
  have hcsd : IsConjSelfDualBent 3 (sylvesterGenMatrix 3 (2 * 1)) (kswBentVector 3 1) :=
    isConjSelfDualBent_iff.mpr (ex_sd_bent 3 1)
  exact ⟨sylvesterGenMatrix 3 (2 * 1), sylvesterGenMatrix 3 (2 * 1),
    kswBentVector 3 1, kswBentVector 3 1,
    by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num, hcsd, hcsd⟩

/-- Non-degenerate joint-hypothesis witness for `tensors_part3`: `bh63Matrix ∈ BH(6, 3)` is
symmetric and satisfies `bh63Matrix * bh63Matrixᴴ = bh63Matrix * bh63Matrixᴴ`. -/
theorem tensors_part3_witness :
    ∃ H M : Matrix (Fin 6) (Fin 6) ℂ,
      H.IsButsonHadamard 3 ∧ M.IsButsonHadamard 3 ∧ H * Mᴴ = M * Hᴴ ∧ M.IsSymm :=
  ⟨bh63Matrix, bh63Matrix, isButsonHadamard_bh63Matrix, isButsonHadamard_bh63Matrix, rfl, by
    ext i j; rw [transpose_apply, bh63Matrix_apply, bh63Matrix_apply]
    congr 2; fin_cases i <;> fin_cases j <;> simp⟩

/-- Non-degenerate joint-hypothesis witness for `unbiased_col_conjTranspose_isBent` and
`unbiased_col_isBent_of_isHermitian`: an unbiased `BH(4, 2)` pair `(H, K)` with `K`
Hermitian. -/
theorem unbiased_col_witness :
    ∃ H K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsUnbiasedButson 2 H K ∧ K.IsHermitian := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let H₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    Matrix.of fun p q ↦ (-1 : ℤ) ^ (p.1.val * q.1.val + p.2.val * q.2.val)
  let K₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    Matrix.of fun p q ↦ if q.1 = 1 ∧ q.2 = 1 then -H₀ p q else H₀ p q
  let L₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun p q ↦
    if p = q then 1 else -((-1 : ℤ) ^ (p.1.val + p.2.val + q.1.val + q.2.val))
  have hconj : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      (M.map f)ᴴ = (Mᵀ).map f := fun M ↦ by ext p q; simp [f, conjTranspose_apply]
  have hBH : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      (∀ p q, M p q ^ 2 = 1) → (M * Mᵀ = 4 • 1) → (M.map f).IsButsonHadamard 2 := fun M hp hm ↦
    IsButsonHadamard.of_mul_conjTranspose (by decide)
      (fun p q ↦ by rw [Matrix.map_apply, ← map_pow, hp p q, map_one])
      (by rw [hconj]; ext p q; rw [← RingHom.map_matrix_mul, hm]
          by_cases hpq : p = q <;> simp [f, Fintype.card_prod, hpq])
  refine ⟨K₀.map f, H₀.map f, IsUnbiasedButson.symm ⟨hBH H₀ (by decide) (by decide),
    hBH K₀ (by decide) (by decide), 2, L₀.map f, by norm_num [Fintype.card_prod],
    hBH L₀ (by decide) (by decide), by
      rw [hconj]; ext p q
      rw [← RingHom.map_matrix_mul, show H₀ * K₀ᵀ = 2 • L₀ by decide]; simp [f]⟩,
    by rw [IsHermitian, hconj, show H₀ᵀ = H₀ by decide]⟩

end Section4Witnesses

end Papers.arxiv_2412_16579
